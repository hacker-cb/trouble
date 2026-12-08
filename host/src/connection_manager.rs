use core::cell::{Ref, RefCell, RefMut};
use core::future::poll_fn;
#[cfg(feature = "security")]
use core::future::Future;
use core::num::NonZeroU16;
use core::task::{Context, Poll};

#[cfg(feature = "per-connection-address")]
use bt_hci::param::AdvHandle;
use bt_hci::param::{AddrKind, BdAddr, ConnHandle, DisconnectReason, LeConnRole, Status};
use embassy_sync::blocking_mutex::raw::NoopRawMutex;
use embassy_sync::channel::Channel;
use embassy_sync::waitqueue::WakerRegistration;
#[cfg(feature = "security")]
use embassy_time::TimeoutError;

#[cfg(feature = "subrating")]
use crate::connection::SubratingParams;
use crate::connection::{ConnParams, Connection, ConnectionEvent, SecurityLevel};
#[cfg(not(feature = "security"))]
use crate::cursor::WriteCursor;
#[cfg(feature = "per-connection-address")]
use crate::host::AdvHandleState::{self, Advertising};
use crate::host::EventHandler;
use crate::pdu::Pdu;
use crate::prelude::sar::PacketReassembly;
#[cfg(feature = "security")]
use crate::security_manager::{SecurityEventData, SecurityManager};
#[cfg(not(feature = "security"))]
use crate::types::l2cap::{L2capHeader, L2CAP_CID_LE_U_SECURITY_MANAGER};
use crate::{config, Address, Error, Identity, PacketPool};

/// Resolvable private addresses used on a connection.
///
/// Holds the Resolvable Private Addresses (RPAs) for a connection that were
/// resolved by the controller.
#[cfg(feature = "security")]
#[derive(Debug, Default, Clone, Copy)]
#[cfg_attr(feature = "defmt", derive(defmt::Format))]
pub(crate) struct ResolvablePrivateAddrs {
    /// The local resolvable private address used on this connection, if any.
    pub(crate) local: Option<BdAddr>,
    /// The peer's resolvable private address used on this connection, if any.
    pub(crate) peer: Option<BdAddr>,
}

#[cfg(feature = "security")]
impl ResolvablePrivateAddrs {
    /// Create an empty `ResolvablePrivateAddrs` with no addresses set.
    pub(crate) const fn none() -> Self {
        Self {
            local: None,
            peer: None,
        }
    }
}

#[cfg(feature = "att-queued-writes")]
pub(crate) struct PrepareWriteState {
    pub(crate) handle: u16,
    pub(crate) offset: u16,
    pub(crate) len: u16,
    pub(crate) buf: [u8; config::PREPARE_WRITE_BUFFER_SIZE],
}

#[cfg(feature = "att-queued-writes")]
impl PrepareWriteState {
    const fn new() -> Self {
        Self {
            handle: 0,
            offset: 0,
            len: 0,
            buf: [0; config::PREPARE_WRITE_BUFFER_SIZE],
        }
    }

    fn queue(&mut self, handle: u16, offset: u16, value: &[u8]) -> Result<(), crate::att::AttErrorCode> {
        if self.handle == 0 {
            // Empty: start a new queued write
            self.handle = handle;
            self.offset = offset;
            self.len = 0;
        } else if self.handle != handle || u32::from(self.offset) + u32::from(self.len) != u32::from(offset) {
            return Err(crate::att::AttErrorCode::PREPARE_QUEUE_FULL);
        }

        let buf_offset = (offset - self.offset) as usize;
        let end = buf_offset + value.len();
        if end > self.buf.len() {
            return Err(crate::att::AttErrorCode::PREPARE_QUEUE_FULL);
        }

        self.buf[buf_offset..end].copy_from_slice(value);
        self.len = end as u16;
        Ok(())
    }

    fn clear(&mut self) {
        self.handle = 0;
        self.len = 0;
    }
}

struct State {
    central_waker: WakerRegistration,
    peripheral_waker: WakerRegistration,
    disconnect_waker: WakerRegistration,
    /// ACL data packets the controller can still take: its buffers, shared by every link
    /// (LE Read Buffer Size), less the packets of any link it holds.
    free_credits: usize,
    /// The number the next connection takes: a grant is matched to the connection it was taken
    /// on, whatever slot or handle a later one gets.
    next_generation: u32,
    #[cfg(feature = "security")]
    default_pairable: bool,
    #[cfg(feature = "security")]
    default_bondable: bool,
}

type EventChannel = Channel<NoopRawMutex, ConnectionEvent, { config::CONNECTION_EVENT_QUEUE_SIZE }>;
type GattChannel<P> = Channel<NoopRawMutex, Pdu<P>, { config::L2CAP_RX_QUEUE_SIZE }>;

pub(crate) struct ConnectionManager<'d, P: PacketPool> {
    state: RefCell<State>,
    connections: &'d RefCell<[ConnectionStorage<P::Packet>]>,
    #[cfg(feature = "per-connection-address")]
    adv_handles: &'d RefCell<[AdvHandleState]>,
    outbound: Channel<NoopRawMutex, (ConnHandle, Pdu<P::Packet>), { config::L2CAP_TX_QUEUE_SIZE }>,
    #[cfg(feature = "security")]
    pub(crate) security_manager: SecurityManager<'d>,
}

impl<P: PacketPool> Drop for ConnectionManager<'_, P> {
    fn drop(&mut self) {
        // The storage is borrowed from `HostResources` and would otherwise keep its pooled packets.
        for storage in self.connections.borrow_mut().iter_mut() {
            *storage = ConnectionStorage::new();
        }
    }
}

impl<'d, P: PacketPool> ConnectionManager<'d, P> {
    pub(crate) fn new(
        connections: &'d RefCell<[ConnectionStorage<P::Packet>]>,
        #[cfg(feature = "per-connection-address")] adv_handles: &'d RefCell<[AdvHandleState]>,
        #[cfg(feature = "security")] bond_storage: &'d RefCell<heapless::VecView<crate::BondInformation>>,
    ) -> Self {
        Self {
            state: RefCell::new(State {
                central_waker: WakerRegistration::new(),
                peripheral_waker: WakerRegistration::new(),
                disconnect_waker: WakerRegistration::new(),
                free_credits: 0,
                next_generation: 0,
                #[cfg(feature = "security")]
                default_pairable: true,
                #[cfg(feature = "security")]
                default_bondable: false,
            }),
            connections,
            #[cfg(feature = "per-connection-address")]
            adv_handles,
            outbound: Channel::new(),
            #[cfg(feature = "security")]
            security_manager: SecurityManager::new(bond_storage),
        }
    }

    pub(crate) fn connection(&self, index: u8) -> Ref<'_, ConnectionStorage<P::Packet>> {
        Ref::map(self.connections.borrow(), |x| &x[index as usize])
    }

    pub(crate) fn connection_mut(&self, index: u8) -> RefMut<'_, ConnectionStorage<P::Packet>> {
        RefMut::map(self.connections.borrow_mut(), |x| &mut x[index as usize])
    }

    fn connection_by_handle(&self, handle: ConnHandle) -> Option<Ref<'_, ConnectionStorage<P::Packet>>> {
        Ref::filter_map(self.connections.borrow(), |connections| {
            for storage in connections.iter() {
                if storage.handle == handle
                    && matches!(storage.state, ConnectionState::Connected | ConnectionState::Connecting)
                {
                    return Some(storage);
                }
            }
            None
        })
        .ok()
    }

    fn connection_by_handle_mut(&self, handle: ConnHandle) -> Option<RefMut<'_, ConnectionStorage<P::Packet>>> {
        RefMut::filter_map(self.connections.borrow_mut(), |connections| {
            for storage in connections.iter_mut() {
                if storage.handle == handle
                    && matches!(storage.state, ConnectionState::Connected | ConnectionState::Connecting)
                {
                    return Some(storage);
                }
            }
            None
        })
        .ok()
    }

    pub(crate) fn role(&self, index: u8) -> LeConnRole {
        self.connection(index).role
    }

    pub(crate) fn role_by_handle(&self, handle: ConnHandle) -> Option<LeConnRole> {
        self.connection_by_handle(handle).map(|connection| connection.role)
    }

    pub(crate) fn handle(&self, index: u8) -> ConnHandle {
        self.connection(index).handle
    }

    pub(crate) fn state(&self, index: u8) -> ConnectionState {
        self.connection(index).state
    }

    pub(crate) fn is_connected(&self, index: u8) -> bool {
        self.connection(index).state == ConnectionState::Connected
    }

    pub(crate) async fn next(&self, index: u8) -> ConnectionEvent {
        poll_fn(|cx| self.connection(index).events.poll_receive(cx)).await
    }

    #[cfg(feature = "gatt")]
    pub(crate) async fn next_gatt(&self, index: u8) -> Pdu<P::Packet> {
        poll_fn(|cx| self.connection(index).gatt.poll_receive(cx)).await
    }

    pub(crate) async fn post_event(&self, index: u8, event: ConnectionEvent) {
        poll_fn(|cx| self.connection(index).events.poll_ready_to_send(cx)).await;
        self.connection(index).events.try_send(event).unwrap();
    }

    /// A subrate factor of 1 means every connection event is used, the connection is not subrated.
    #[cfg(feature = "subrating")]
    fn subrating(subrate_factor: u16, continuation_number: u16) -> Option<SubratingParams> {
        (subrate_factor > 1).then_some(SubratingParams {
            subrate_factor,
            continuation_number,
        })
    }

    pub(crate) fn post_handle_event(&self, handle: ConnHandle, event: ConnectionEvent) -> Result<(), Error> {
        for entry in self.connections.borrow_mut().iter_mut() {
            if entry.state == ConnectionState::Connected && handle == entry.handle {
                match event {
                    ConnectionEvent::ConnectionParamsUpdated {
                        conn_interval,
                        peripheral_latency,
                        supervision_timeout,
                    } => {
                        // Changing the connection interval resets subrating.
                        #[cfg(feature = "subrating")]
                        if conn_interval != entry.params.conn_interval {
                            entry.subrating_params = None;
                        }
                        entry.params = ConnParams {
                            conn_interval,
                            peripheral_latency,
                            supervision_timeout,
                        }
                    }
                    // The subrate procedure leaves the connection interval alone.
                    #[cfg(feature = "subrating")]
                    ConnectionEvent::SubratingParamsUpdated {
                        subrate_factor,
                        peripheral_latency,
                        continuation_number,
                        supervision_timeout,
                    } => {
                        entry.params.peripheral_latency = peripheral_latency;
                        entry.params.supervision_timeout = supervision_timeout;
                        entry.subrating_params = Self::subrating(subrate_factor, continuation_number);
                    }
                    _ => {}
                }

                entry.events.try_send(event).map_err(|_| Error::OutOfMemory)?;
                return Ok(());
            }
        }
        Err(Error::NotFound)
    }

    #[cfg(feature = "gatt")]
    pub(crate) fn post_gatt(&self, handle: ConnHandle, pdu: Pdu<P::Packet>) -> Result<(), Error> {
        for entry in self.connections.borrow().iter() {
            if matches!(entry.state, ConnectionState::Connecting | ConnectionState::Connected) && handle == entry.handle
            {
                entry.gatt.try_send(pdu).map_err(|_| Error::OutOfMemory)?;
                return Ok(());
            }
        }
        Err(Error::NotFound)
    }

    #[cfg(feature = "gatt")]
    pub(crate) fn post_gatt_client(&self, handle: ConnHandle, pdu: Pdu<P::Packet>) -> Result<(), Error> {
        for entry in self.connections.borrow().iter() {
            if matches!(entry.state, ConnectionState::Connecting | ConnectionState::Connected) && handle == entry.handle
            {
                entry.gatt_client.try_send(pdu).map_err(|_| Error::OutOfMemory)?;
                return Ok(());
            }
        }
        Err(Error::NotFound)
    }

    #[cfg(feature = "gatt")]
    pub(crate) async fn next_gatt_client(&self, index: u8) -> Option<Pdu<P::Packet>> {
        poll_fn(|cx| {
            let mut connections = self.connections.borrow_mut();
            let storage = &mut connections[index as usize];
            storage.gatt_client_waker.register(cx.waker());
            match storage.gatt_client.poll_receive(cx) {
                core::task::Poll::Ready(pdu) => core::task::Poll::Ready(Some(pdu)),
                core::task::Poll::Pending if storage.state == ConnectionState::Disconnected => {
                    core::task::Poll::Ready(None)
                }
                core::task::Poll::Pending => core::task::Poll::Pending,
            }
        })
        .await
    }

    #[cfg(feature = "gatt")]
    pub(crate) async fn acquire_indication_slot(&self, index: u8) -> Result<(), Error> {
        poll_fn(|cx| {
            let mut connections = self.connections.borrow_mut();
            let storage = &mut connections[index as usize];
            if storage.state == ConnectionState::Disconnected {
                return Poll::Ready(Err(Error::Disconnected));
            }
            if !storage.indication_in_flight {
                storage.indication_in_flight = true;
                storage.indication_cfm_received = false;
                return Poll::Ready(Ok(()));
            }
            storage.indication_slot_waker.register(cx.waker());
            Poll::Pending
        })
        .await
    }

    #[cfg(feature = "gatt")]
    pub(crate) fn release_indication_slot(&self, index: u8) {
        let mut connections = self.connections.borrow_mut();
        let storage = &mut connections[index as usize];
        storage.indication_in_flight = false;
        storage.indication_cfm_received = false;
        storage.indication_slot_waker.wake();
    }

    #[cfg(feature = "gatt")]
    pub(crate) async fn wait_indication_confirmation(&self, index: u8) -> Result<(), Error> {
        poll_fn(|cx| {
            let mut connections = self.connections.borrow_mut();
            let storage = &mut connections[index as usize];
            if storage.indication_cfm_received {
                storage.indication_cfm_received = false;
                return Poll::Ready(Ok(()));
            }
            if storage.state == ConnectionState::Disconnected {
                return Poll::Ready(Err(Error::Disconnected));
            }
            storage.indication_cfm_waker.register(cx.waker());
            Poll::Pending
        })
        .await
    }

    #[cfg(feature = "gatt")]
    pub(crate) fn signal_indication_confirmation(&self, h: ConnHandle) {
        if let Some(mut entry) = self.connection_by_handle_mut(h) {
            entry.indication_cfm_received = true;
            entry.indication_cfm_waker.wake();
        }
    }

    pub(crate) fn peer_address(&self, index: u8) -> Address {
        self.connection(index).peer_identity.addr
    }

    pub(crate) fn peer_identity(&self, index: u8) -> Identity {
        self.connection(index).peer_identity
    }

    /// Records that advertising set `adv`, advertising as `addr`, made the connection `handle`.
    #[cfg(feature = "per-connection-address")]
    pub(crate) fn set_adv_source(&self, handle: ConnHandle, adv: AdvHandle, addr: Option<BdAddr>) {
        if let Some(mut storage) = self.connection_by_handle_mut(handle) {
            storage.adv_handle = Some(adv);
            storage.local_address = addr;
        }
        self.state.borrow_mut().peripheral_waker.wake();
    }

    pub(crate) fn params(&self, index: u8) -> ConnParams {
        self.connection(index).params
    }

    #[cfg(feature = "subrating")]
    pub(crate) fn subrating_params(&self, index: u8) -> Option<SubratingParams> {
        self.connection(index).subrating_params
    }

    pub(crate) fn set_att_mtu(&self, index: u8, mtu: u16) {
        self.connection_mut(index).att_mtu = NonZeroU16::new(mtu);
    }

    pub(crate) fn set_l2cap_listening(&self, index: u8, listening: bool) {
        self.connection_mut(index).l2cap_listening = listening;
    }

    pub(crate) fn request_disconnect(&self, index: u8, reason: DisconnectReason) {
        let entry = &mut self.connection_mut(index);
        if entry.state == ConnectionState::Connected {
            entry.state = ConnectionState::DisconnectRequest(reason);
            self.state.borrow_mut().disconnect_waker.wake();
        }
    }

    pub(crate) fn request_handle_disconnect(&self, handle: ConnHandle, reason: DisconnectReason) {
        if let Some(mut entry) = self.connection_by_handle_mut(handle) {
            match entry.state {
                ConnectionState::Connected => {
                    entry.state = ConnectionState::DisconnectRequest(reason);
                    self.state.borrow_mut().disconnect_waker.wake();
                }
                // Not accepted yet: `accept` still hands it out, as a link that is going, so
                // whoever waits for it learns of it — a connection that vanished before then
                // would leave an advertiser waiting for good, and the controller has stopped
                // advertising for the connection it made.
                ConnectionState::Connecting => {
                    entry.unaccepted = Unaccepted::Drop(reason);
                }
                _ => {}
            }
        }
    }

    pub(crate) fn poll_disconnecting<'m>(
        &'m self,
        cx: Option<&mut Context<'_>>,
    ) -> Poll<DisconnectRequest<'m, P::Packet>> {
        let mut state = self.state.borrow_mut();
        if let Some(cx) = cx {
            state.disconnect_waker.register(cx.waker());
        }
        core::mem::drop(state);
        for (idx, storage) in self.connections.borrow().iter().enumerate() {
            if let ConnectionState::DisconnectRequest(reason) = storage.state {
                return Poll::Ready(DisconnectRequest {
                    index: idx,
                    generation: storage.generation,
                    handle: storage.handle,
                    reason,
                    connections: self.connections,
                    state: &self.state,
                });
            }
        }
        Poll::Pending
    }

    pub(crate) fn get_connected_handle(&'d self, h: ConnHandle) -> Option<Connection<'d, P>> {
        for (index, storage) in self.connections.borrow_mut().iter_mut().enumerate() {
            if storage.handle == h && storage.state == ConnectionState::Connected {
                storage.inc_ref();
                return Some(Connection::new(index as u8, self));
            }
        }
        None
    }

    pub(crate) fn connections(&'d self) -> ConnectedIter<'d, P> {
        ConnectedIter {
            manager: self,
            index: 0,
            len: self.connections.as_ptr().len(),
        }
    }

    pub(crate) fn get_connection_by_peer_address(&'d self, peer_address: Address) -> Option<Connection<'d, P>> {
        for (index, storage) in self.connections.borrow_mut().iter_mut().enumerate() {
            if storage.state == ConnectionState::Connected && storage.peer_identity.match_address(&peer_address) {
                storage.inc_ref();
                return Some(Connection::new(index as u8, self));
            }
        }
        None
    }

    pub(crate) fn with_connected_handle<F: FnOnce(&mut ConnectionStorage<P::Packet>) -> Result<R, Error>, R>(
        &self,
        h: ConnHandle,
        f: F,
    ) -> Result<R, Error> {
        self.connection_by_handle_mut(h)
            .map(|mut c| f(&mut *c))
            .unwrap_or(Err(Error::Disconnected))
    }

    pub(crate) fn received(&self, h: ConnHandle) -> Result<(), Error> {
        self.with_connected_handle(h, |storage| {
            #[cfg(feature = "connection-metrics")]
            storage.metrics.received(1);
            Ok(())
        })
    }

    pub(crate) fn is_handle_connected(&self, h: ConnHandle) -> bool {
        self.with_connected_handle(h, |_storage| Ok(())).is_ok()
    }

    pub(crate) fn is_l2cap_listening(&self, h: ConnHandle) -> bool {
        self.with_connected_handle(h, |storage| Ok(storage.l2cap_listening))
            .unwrap_or(false)
    }

    pub(crate) fn reassembly<F: FnOnce(&mut PacketReassembly<P::Packet>) -> Result<R, Error>, R>(
        &self,
        h: ConnHandle,
        f: F,
    ) -> Result<R, Error> {
        self.with_connected_handle(h, |storage| f(&mut storage.reassembly))
    }

    pub(crate) fn disconnected(&self, h: ConnHandle, reason: Status) -> Result<(), Error> {
        let mut flushed = None;
        for storage in self.connections.borrow_mut().iter_mut() {
            if h == storage.handle && storage.state != ConnectionState::Disconnected {
                // Gone before `accept` handed it out: kept for `accept`, which hands it out
                // disconnected, rather than freed unseen (see `request_handle_disconnect`).
                // A central's connect waits for its own connection and gives up on its own; a
                // peripheral's advertiser has nothing else to wake it.
                let unaccepted = storage.state == ConnectionState::Connecting && storage.role == LeConnRole::Peripheral;
                // The controller flushed whatever it held of the link: its buffers are free again.
                flushed = Some(core::mem::take(&mut storage.held_credits));
                storage.disconnect(reason);
                if unaccepted {
                    storage.unaccepted = Unaccepted::Gone;
                    self.state.borrow_mut().peripheral_waker.wake();
                } else {
                    // A mark left from before is of no connection now: the slot is free.
                    storage.unaccepted = Unaccepted::No;
                }
                #[cfg(feature = "security")]
                self.security_manager.disconnect(storage);
                break;
            }
        }
        let Some(flushed) = flushed else {
            warn!("[link][disconnect] connection handle {:?} not found", h);
            return Err(Error::NotFound);
        };
        self.release_credits(flushed);
        Ok(())
    }

    pub(crate) fn connect(
        &self,
        handle: ConnHandle,
        peer_addr: Address,
        role: LeConnRole,
        params: ConnParams,
    ) -> Result<(), Error> {
        self.connect_with_rpas(
            handle,
            peer_addr,
            role,
            params,
            #[cfg(feature = "security")]
            ResolvablePrivateAddrs::none(),
        )
    }

    pub(crate) fn connect_with_rpas(
        &self,
        handle: ConnHandle,
        peer_addr: Address,
        role: LeConnRole,
        params: ConnParams,
        #[cfg(feature = "security")] resolvable_addrs: ResolvablePrivateAddrs,
    ) -> Result<(), Error> {
        let mut state = self.state.borrow_mut();
        let default_att_mtu = self.default_att_mtu();

        let mut connections = self.connections.borrow_mut();
        let free = |storage: &ConnectionStorage<P::Packet>| {
            ConnectionState::Disconnected == storage.state && storage.refcount == 0
        };
        // A slot whose connection went before it was accepted is taken last: `accept` has yet to
        // hand that one out.
        let slot = connections
            .iter()
            .position(|storage| free(storage) && storage.unaccepted == Unaccepted::No)
            .or_else(|| connections.iter().position(free));
        if let Some(idx) = slot {
            let storage = &mut connections[idx];
            state.next_generation = state.next_generation.wrapping_add(1);
            storage.generation = state.next_generation;
            storage.unaccepted = Unaccepted::No;
            storage.events.clear();
            storage.reassembly.clear();
            storage.state = ConnectionState::Connecting;
            // Nothing of the last connection's is in the controller any more.
            state.free_credits += core::mem::take(&mut storage.held_credits);
            storage.acl_send_locked = false;
            storage.att_mtu = None;
            storage.handle = handle;
            #[cfg(feature = "security")]
            let identity = self
                .security_manager
                .get_peer_bond_information(&peer_addr.into())
                .map(|bond| bond.identity)
                .unwrap_or(peer_addr.into());
            #[cfg(not(feature = "security"))]
            let identity = Identity::from(peer_addr);
            storage.peer_identity = identity;
            #[cfg(feature = "per-connection-address")]
            {
                storage.adv_handle = None;
                storage.local_address = None;
            }
            storage.role = role;
            storage.params = params;
            #[cfg(feature = "subrating")]
            {
                storage.subrating_params = None;
            }
            #[cfg(feature = "security")]
            {
                storage.bond_rejected = false;
                storage.smp_timeout = false;
                // Set here, as the link comes up: a Pairing Request can
                // arrive before the connection is accepted.
                storage.pairable = state.default_pairable;
                storage.bondable = state.default_bondable;
            }
            #[cfg(feature = "security")]
            {
                storage.resolvable_addrs = ResolvablePrivateAddrs {
                    // A private address the host resolved itself, the controller's resolving
                    // list not holding the bond (no privacy): kept as the controller would have
                    // reported it, since pairing (f5, f6) takes the address on the air. Only a
                    // resolvable private address: a public one whose bytes another bond's IRK
                    // happens to resolve would go to pairing as a random address.
                    peer: resolvable_addrs.peer.or((identity.addr != peer_addr
                        && peer_addr.kind == AddrKind::RANDOM
                        && peer_addr.addr.raw()[5] >> 6 == 0b01)
                        .then_some(peer_addr.addr)),
                    ..resolvable_addrs
                };
            }

            match role {
                LeConnRole::Central => {
                    state.central_waker.wake();
                }
                LeConnRole::Peripheral => {
                    state.peripheral_waker.wake();
                }
            }
            return Ok(());
        }
        warn!("[link][connect] no available slot found for handle {:?}", handle);
        Err(Error::NotFound)
    }

    pub(crate) fn poll_accept(
        &'d self,
        role: LeConnRole,
        peers: &[Address],
        cx: Option<&mut Context<'_>>,
    ) -> Poll<Connection<'d, P>> {
        let mut state = self.state.borrow_mut();
        if let Some(cx) = cx {
            match role {
                LeConnRole::Central => {
                    state.central_waker.register(cx.waker());
                }
                LeConnRole::Peripheral => {
                    state.peripheral_waker.register(cx.waker());
                }
            }
        }
        core::mem::drop(state);
        for (idx, storage) in self.connections.borrow_mut().iter_mut().enumerate() {
            // A connection not accepted yet, or one that went before it was (`disconnected`).
            let gone = storage.state == ConnectionState::Disconnected && storage.unaccepted == Unaccepted::Gone;
            if storage.state == ConnectionState::Connecting || gone {
                let handle = storage.handle;
                let r = storage.role;
                #[cfg(feature = "per-connection-address")]
                if r == LeConnRole::Peripheral && storage.adv_handle.is_none() {
                    let sets = self.adv_handles.borrow();
                    if sets.iter().any(|s| matches!(s, Advertising(_, Some(_)))) {
                        continue;
                    }
                }
                if r == role && (peers.is_empty() || peers.iter().any(|peer| storage.peer_identity.match_address(peer)))
                {
                    assert_eq!(storage.refcount, 0);
                    match core::mem::replace(&mut storage.unaccepted, Unaccepted::No) {
                        Unaccepted::No => storage.state = ConnectionState::Connected,
                        // The link goes as it is accepted: the caller gets it, and its
                        // `Disconnected` event follows.
                        Unaccepted::Drop(reason) => {
                            storage.state = ConnectionState::DisconnectRequest(reason);
                            self.state.borrow_mut().disconnect_waker.wake();
                        }
                        // Gone already: its `Disconnected` event is queued.
                        Unaccepted::Gone => {}
                    }
                    debug!("[link][poll_accept] connection accepted: state: {:?}", storage);
                    storage.inc_ref();
                    return Poll::Ready(Connection::new(idx as u8, self));
                }
            }
        }
        Poll::Pending
    }

    pub(crate) fn log_status(&self, verbose: bool) {
        for (idx, storage) in self.connections.borrow().iter().enumerate() {
            if verbose || storage.state != ConnectionState::Disconnected {
                debug!("[link][idx = {}] state = {:?}", idx, storage);
            }
        }
    }

    pub(crate) fn inc_ref(&self, index: u8) {
        self.connection_mut(index).inc_ref();
    }

    pub(crate) fn dec_ref(&self, index: u8) {
        self.connection_mut(index)
            .dec_ref(&mut self.state.borrow_mut().disconnect_waker);
    }

    pub(crate) async fn accept(&'d self, role: LeConnRole, peers: &[Address]) -> Connection<'d, P> {
        poll_fn(|cx| self.poll_accept(role, peers, Some(cx))).await
    }

    /// Whether connections made from now on start pairable.
    #[cfg(feature = "security")]
    pub(crate) fn set_default_pairable(&self, pairable: bool) {
        self.state.borrow_mut().default_pairable = pairable;
    }

    /// Whether connections made from now on start bondable.
    #[cfg(feature = "security")]
    pub(crate) fn set_default_bondable(&self, bondable: bool) {
        self.state.borrow_mut().default_bondable = bondable;
    }

    /// The controller's ACL data buffers, shared by every link.
    pub(crate) fn set_link_credits(&self, credits: usize) {
        self.state.borrow_mut().free_credits = credits;
        for storage in self.connections.borrow_mut().iter_mut() {
            storage.held_credits = 0;
        }
    }

    /// `packets` of the controller's buffers are free again: every link waiting for one may go.
    fn release_credits(&self, packets: usize) {
        release(&self.state, &mut self.connections.borrow_mut(), packets);
    }

    /// Takes `packets` of the controller's buffers for a link, where it has them free.
    fn take_credits(&self, packets: usize) -> bool {
        let mut state = self.state.borrow_mut();
        match state.free_credits.checked_sub(packets) {
            Some(free) => {
                state.free_credits = free;
                true
            }
            None => false,
        }
    }

    pub(crate) const fn default_att_mtu(&self) -> u16 {
        (P::MTU - 4) as u16
    }

    pub(crate) fn confirm_sent(&self, handle: ConnHandle, packets: usize) -> Result<(), Error> {
        let mut released = None;
        for storage in self.connections.borrow_mut().iter_mut() {
            match storage.state {
                // A link on its way out still has packets the controller reports as it sends them.
                ConnectionState::Connecting
                | ConnectionState::Connected
                | ConnectionState::DisconnectRequest(_)
                | ConnectionState::Disconnecting(_)
                    if handle == storage.handle =>
                {
                    let completed = packets.min(storage.held_credits);
                    storage.held_credits -= completed;
                    released = Some(completed);
                    break;
                }
                _ => {}
            }
        }
        let released = released.ok_or(Error::NotFound)?;
        // Every link may go on, not this one alone: the buffers are shared.
        self.release_credits(released);
        Ok(())
    }

    pub(crate) fn poll_acquire_acl_send_lock(
        &self,
        handle: ConnHandle,
        cx: Option<&mut Context<'_>>,
    ) -> Poll<Result<AclSendLock<'_, P>, Error>> {
        if let Some(mut storage) = self.connection_by_handle_mut(handle) {
            if !storage.acl_send_locked {
                storage.acl_send_locked = true;
                Poll::Ready(Ok(AclSendLock::new(handle, self)))
            } else {
                if let Some(cx) = cx {
                    storage.acl_send_lock_waker.register(cx.waker());
                }
                #[cfg(feature = "connection-metrics")]
                storage.metrics.blocked_send();

                Poll::Pending
            }
        } else {
            warn!("[link][poll_acquire_acl_send_lock] connection {:?} not found", handle);
            Poll::Ready(Err(Error::NotFound))
        }
    }

    pub(crate) fn get_att_mtu(&self, index: u8) -> u16 {
        self.connection(index).att_mtu()
    }

    pub(crate) fn is_att_mtu_exchanged(&self, index: u8) -> bool {
        self.connection(index).att_mtu.is_some()
    }

    pub(crate) async fn send(&self, index: u8, pdu: Pdu<P::Packet>) {
        let handle = self.connection(index).handle;
        self.outbound.send((handle, pdu)).await
    }

    pub(crate) fn try_send(&self, index: u8, pdu: Pdu<P::Packet>) -> Result<(), Error> {
        let handle = self.connection(index).handle;
        self.outbound.try_send((handle, pdu)).map_err(|_| Error::OutOfMemory)
    }

    pub(crate) fn try_outbound(&self, handle: ConnHandle, pdu: Pdu<P::Packet>) -> Result<(), Error> {
        self.outbound.try_send((handle, pdu)).map_err(|_| Error::OutOfMemory)
    }

    pub(crate) async fn outbound(&self) -> (ConnHandle, Pdu<P::Packet>) {
        self.outbound.receive().await
    }

    pub(crate) fn get_att_mtu_handle(&self, conn: ConnHandle) -> u16 {
        for storage in self.connections.borrow_mut().iter_mut() {
            match storage.state {
                ConnectionState::Connected if storage.handle == conn => {
                    return storage.att_mtu();
                }
                _ => {}
            }
        }
        self.default_att_mtu()
    }

    pub(crate) fn exchange_att_mtu(&self, conn: ConnHandle, mtu: u16) -> u16 {
        debug!("exchange_att_mtu: {}, current default: {}", mtu, self.default_att_mtu());
        let default_att_mtu = self.default_att_mtu();
        // Both states are live link-layer connections; the transition
        // to `Connected` is just the application polling `accept()` and
        // is unrelated to ATT activity. `handle_acl` already accepts
        // both via `connection_by_handle_mut`.
        for storage in self.connections.borrow_mut().iter_mut() {
            match storage.state {
                ConnectionState::Connecting | ConnectionState::Connected if storage.handle == conn => {
                    // The ATT_MTU is never below the default of 23, even if the peer sends less.
                    storage.att_mtu = NonZeroU16::new(default_att_mtu.min(mtu).max(23));
                    return storage.att_mtu();
                }
                _ => {}
            }
        }
        mtu
    }

    pub(crate) fn pass_key_confirm(&self, index: u8, confirm: bool) -> Result<(), Error> {
        #[cfg(feature = "security")]
        {
            let connection = self.connection(index);
            if connection.state == ConnectionState::Connected {
                self.security_manager
                    .handle_pass_key_confirm(confirm, self, &connection)
            } else {
                Err(Error::Disconnected)
            }
        }
        #[cfg(not(feature = "security"))]
        Err(Error::NotSupported)
    }

    pub(crate) fn pass_key_input(&self, index: u8, pass_key: u32) -> Result<(), Error> {
        #[cfg(feature = "security")]
        {
            let connection = self.connection(index);
            if connection.state == ConnectionState::Connected {
                self.security_manager.handle_pass_key_input(pass_key, self, &connection)
            } else {
                Err(Error::Disconnected)
            }
        }
        #[cfg(not(feature = "security"))]
        Err(Error::NotSupported)
    }

    pub(crate) fn request_security(&self, index: u8, user_initiated: bool) -> Result<(), Error> {
        #[cfg(feature = "security")]
        {
            let current_level = self.get_security_level(index)?;
            if current_level != SecurityLevel::NoEncryption {
                return Ok(());
            }
            self.security_manager
                .initiate(self, &self.connection(index), user_initiated)
        }
        #[cfg(not(feature = "security"))]
        Err(Error::NotSupported)
    }

    #[cfg(feature = "security")]
    pub(crate) fn is_bonded_peer(&self, index: u8) -> bool {
        let storage = self.connection(index);
        self.security_manager
            .get_peer_bond_information(&storage.peer_identity)
            .is_some_and(|b| b.is_bonded)
    }

    /// Request encryption with a bonded peer without waiting; returns the address to wait on, or `None` if already encrypted.
    #[cfg(feature = "security")]
    pub(crate) fn start_encryption(&self, index: u8) -> Result<Option<Address>, Error> {
        let address = {
            let storage = self.connection(index);
            if storage.state != ConnectionState::Connected {
                return Err(Error::Disconnected);
            } else if storage.security_level != SecurityLevel::NoEncryption {
                return Ok(None);
            }
            storage
                .resolvable_addrs
                .peer
                .map(|a| Address::new(AddrKind::RANDOM, a))
                .unwrap_or(storage.peer_identity.addr)
        };

        if !self.security_manager.is_pairing_in_progress(address) {
            self.request_security(index, false)?;
        }
        Ok(Some(address))
    }

    #[cfg(feature = "security")]
    pub(crate) async fn try_enable_encryption(&self, index: u8) -> Result<(), Error> {
        let Some(address) = self.start_encryption(index)? else {
            return Ok(());
        };
        match self.security_manager.wait_finished(address).await {
            Ok(()) => Ok(()),
            Err(Error::Busy) => {
                // Another connection is now pairing. Check if pairing succeeded first.
                if self.get_security_level(index)? != SecurityLevel::NoEncryption {
                    Ok(())
                } else {
                    Err(Error::Busy)
                }
            }
            Err(e) => Err(e),
        }
    }

    pub(crate) fn get_security_level(&self, index: u8) -> Result<SecurityLevel, Error> {
        let storage = self.connection(index);
        match storage.state {
            ConnectionState::Connected => {
                #[cfg(feature = "security")]
                {
                    Ok(storage.security_level)
                }
                #[cfg(not(feature = "security"))]
                Ok(SecurityLevel::NoEncryption)
            }
            _ => Err(Error::Disconnected),
        }
    }

    #[cfg(feature = "legacy-pairing")]
    pub(crate) fn get_encryption_key_len(&self, index: u8) -> Result<u8, Error> {
        let storage = self.connection(index);
        match storage.state {
            ConnectionState::Connected => Ok(storage.encryption_key_len),
            _ => Err(Error::Disconnected),
        }
    }

    pub(crate) fn get_bondable(&self, index: u8) -> Result<bool, Error> {
        let storage = self.connection(index);
        match storage.state {
            ConnectionState::Connected => {
                #[cfg(feature = "security")]
                {
                    Ok(storage.bondable)
                }
                #[cfg(not(feature = "security"))]
                Ok(false)
            }
            _ => Err(Error::Disconnected),
        }
    }

    pub(crate) fn get_pairable(&self, index: u8) -> Result<bool, Error> {
        let storage = self.connection(index);
        match storage.state {
            ConnectionState::Connected => {
                #[cfg(feature = "security")]
                {
                    Ok(storage.pairable)
                }
                #[cfg(not(feature = "security"))]
                Ok(false)
            }
            _ => Err(Error::Disconnected),
        }
    }

    pub(crate) fn set_pairable(&self, index: u8, pairable: bool) -> Result<(), Error> {
        #[cfg(feature = "security")]
        {
            let mut storage = self.connection_mut(index);
            match storage.state {
                ConnectionState::Connected => {
                    storage.pairable = pairable;
                    Ok(())
                }
                _ => Err(Error::Disconnected),
            }
        }
        #[cfg(not(feature = "security"))]
        Err(Error::NotSupported)
    }

    pub(crate) fn set_bondable(&self, index: u8, bondable: bool) -> Result<(), Error> {
        #[cfg(feature = "security")]
        {
            let mut storage = self.connection_mut(index);
            match storage.state {
                ConnectionState::Connected => {
                    storage.bondable = bondable;
                    Ok(())
                }
                _ => Err(Error::Disconnected),
            }
        }
        #[cfg(not(feature = "security"))]
        Err(Error::NotSupported)
    }

    #[cfg(feature = "security")]
    pub(crate) fn set_oob_available(&self, index: u8, available: bool) -> Result<(), Error> {
        let mut storage = self.connection_mut(index);
        match storage.state {
            ConnectionState::Connected => {
                storage.oob_available = available;
                Ok(())
            }
            _ => Err(Error::Disconnected),
        }
    }

    #[cfg(feature = "security")]
    pub(crate) fn provide_oob_data(
        &self,
        index: u8,
        local_oob: crate::security_manager::OobData,
        peer_oob: crate::security_manager::OobData,
    ) -> Result<(), Error> {
        let storage = self.connection(index);
        if storage.state == ConnectionState::Connected {
            self.security_manager
                .handle_oob_data_received(local_oob, peer_oob, self, &storage)
        } else {
            Err(Error::Disconnected)
        }
    }

    pub(crate) fn handle_security_channel(
        &self,
        handle: ConnHandle,
        pdu: Pdu<P::Packet>,
        event_handler: &dyn EventHandler,
    ) -> Result<(), Error> {
        #[cfg(feature = "security")]
        {
            for storage in self.connections.borrow().iter() {
                match storage.state {
                    // Also handle SMP while the connection is still `Connecting`.
                    // A central can send its Pairing Request as soon as the link is
                    // up, before the peripheral has `accept()`ed the connection; if
                    // we only match `Connected` here that packet is silently dropped
                    // and pairing never starts.
                    ConnectionState::Connected | ConnectionState::Connecting if storage.handle == handle => {
                        if storage.smp_timeout {
                            warn!("Ignoring security channel packet after SMP timeout");
                            return Ok(());
                        } else if let Err(error) = self.security_manager.handle_l2cap_command(pdu, self, storage) {
                            error!("Failed to handle security manager packet, {:?}", error);
                            return Err(error);
                        }
                        break;
                    }
                    _ => (),
                }
            }
        }
        #[cfg(not(feature = "security"))]
        {
            // A device that does not support pairing answers every SMP command with Pairing Failed,
            // reason Pairing Not Supported (Core 5.4, Vol 3, Part H, Section 3.3). The answer does not
            // depend on the PDU, so an empty PDU or a Pairing Failed gets it too.
            if self.connection_by_handle(handle).is_some() {
                // Pairing Failed command code, then reason Pairing Not Supported
                const PAIRING_NOT_SUPPORTED: [u8; 2] = [0x05, 0x05];
                let l2cap = L2capHeader {
                    channel: L2CAP_CID_LE_U_SECURITY_MANAGER,
                    length: PAIRING_NOT_SUPPORTED.len() as u16,
                };
                let mut packet = pdu.into_inner();
                let mut w = WriteCursor::new(packet.as_mut());
                w.write_hci(&l2cap)?;
                w.append(&PAIRING_NOT_SUPPORTED)?;
                let len = w.len();
                self.try_outbound(handle, Pdu::new(packet, len))?;
                warn!("[host] got security manager PDU but 'security' feature is not enabled.");
            }
        }
        Ok(())
    }

    pub(crate) fn handle_security_hci_event(&self, event: bt_hci::event::EventPacket) -> Result<(), Error> {
        #[cfg(feature = "security")]
        {
            self.security_manager.handle_hci_event(event, self)?;
        }
        Ok(())
    }

    pub(crate) fn handle_security_hci_le_event(&self, event: bt_hci::event::le::LeEventPacket) -> Result<(), Error> {
        #[cfg(feature = "security")]
        {
            self.security_manager.handle_hci_le_event(event, self)?;
        }
        Ok(())
    }

    /// Tells the link `handle` that its peer asked to encrypt with a long term key this host does
    /// not hold and was refused: it may be a bonded peer this host no longer recognises. A link
    /// already gone, or one whose event queue is full, is not told.
    #[cfg(feature = "security")]
    fn report_missing_ltk(&self, handle: ConnHandle) {
        let _ = self.with_connected_handle(handle, |storage| {
            storage
                .events
                .try_send(ConnectionEvent::LongTermKeyMissing)
                .map_err(|_| Error::OutOfMemory)
        });
    }

    #[cfg(feature = "security")]
    pub(crate) async fn handle_security_event<'h, C>(
        &self,
        host: &crate::host::BleHost<'h, C, P>,
        _event: crate::security_manager::SecurityEventData,
    ) -> Result<(), crate::BleHostError<C::Error>>
    where
        C: crate::ControllerCmdSync<bt_hci::cmd::le::LeLongTermKeyRequestReply>
            + crate::ControllerCmdSync<bt_hci::cmd::le::LeLongTermKeyRequestNegativeReply>
            + crate::ControllerCmdAsync<bt_hci::cmd::le::LeEnableEncryption>,
    {
        #[cfg(feature = "central")]
        use bt_hci::cmd::le::LeEnableEncryption;
        use bt_hci::cmd::le::{LeLongTermKeyRequestNegativeReply, LeLongTermKeyRequestReply};

        match _event {
            crate::security_manager::SecurityEventData::SendLongTermKey(handle, ediv, rand) => {
                let identity = self.connection_by_handle(handle).map(|x| x.peer_identity);
                if let Some(identity) = identity {
                    // Match EDIV/Rand against stored bonds to find the correct LTK.
                    // During active legacy pairing (STK phase), the STK is stored with EDIV=0, Rand=0.
                    let bond = self.security_manager.get_peer_bond_information(&identity);
                    #[cfg(not(feature = "legacy-pairing"))]
                    let ltk = bond.map(|b| b.ltk);
                    #[cfg(feature = "legacy-pairing")]
                    let ltk = bond.and_then(|b| {
                        if b.ediv == ediv && b.rand == rand {
                            Some(b.ltk)
                        } else {
                            None
                        }
                    });
                    if let Some(ltk) = ltk {
                        let _ = host
                            .command(LeLongTermKeyRequestReply::new(handle, ltk.to_le_bytes()))
                            .await?;
                    } else {
                        warn!("[host] Long term key request, no long term key");
                        host.command(LeLongTermKeyRequestNegativeReply::new(handle)).await?;
                        self.report_missing_ltk(handle);
                    }
                } else {
                    warn!("[host] Long term key request, unknown peer");
                    host.command(LeLongTermKeyRequestNegativeReply::new(handle)).await?;
                }
            }
            crate::security_manager::SecurityEventData::EnableEncryption(handle, bond_info) => {
                let role = self.connection_by_handle(handle).map(|x| x.role);
                if let Some(role) = role {
                    #[cfg(feature = "central")]
                    if LeConnRole::Central == role {
                        #[cfg(feature = "legacy-pairing")]
                        let (ediv, rand) = (bond_info.ediv, bond_info.rand);
                        #[cfg(not(feature = "legacy-pairing"))]
                        let (ediv, rand) = (0, [0; 8]);
                        host.async_command(LeEnableEncryption::new(handle, rand, ediv, bond_info.ltk.to_le_bytes()))
                            .await?;
                    }
                } else {
                    warn!("[host] Enable encryption failed, unknown peer")
                }
            }
            crate::security_manager::SecurityEventData::Timeout => {
                warn!("[host] Pairing timeout");
                if let Some(peer_address) = self.security_manager.peer_address() {
                    for (index, storage) in self.connections.borrow_mut().iter_mut().enumerate() {
                        if storage.state == ConnectionState::Connected
                            && storage.peer_identity.match_address(&peer_address)
                        {
                            storage.smp_timeout = true;
                            break;
                        }
                    }
                }
                self.security_manager.cancel_timeout();
            }
            crate::security_manager::SecurityEventData::TimerChange => (),
            #[cfg(feature = "security")]
            crate::security_manager::SecurityEventData::BondAdded(handle, identity) => {
                host.update_resolving_list(crate::host::ResolvingListUpdate::Add(identity));
                // Update the connection's stored peer identity to reflect the identity
                // address distributed during key exchange, which may differ from the
                // address seen at connection time (e.g. a temporary RPA).
                if let Some(mut connection) = self.connection_by_handle_mut(handle) {
                    connection.peer_identity = identity;
                }
            }
        }
        Ok(())
    }

    #[cfg(feature = "security")]
    pub(crate) fn poll_security_events(
        &self,
    ) -> impl Future<Output = Result<SecurityEventData, TimeoutError>> + use<'_, P> {
        self.security_manager.poll_events()
    }

    #[cfg(feature = "connection-metrics")]
    pub(crate) fn metrics<F: FnOnce(&Metrics) -> R, R>(&self, index: u8, f: F) -> R {
        f(&self.connection(index).metrics)
    }

    #[cfg(feature = "att-queued-writes")]
    pub(crate) fn prepare_write(
        &self,
        index: u8,
        handle: u16,
        offset: u16,
        value: &[u8],
    ) -> Result<(), crate::att::AttErrorCode> {
        self.connection_mut(index).prepare_write.queue(handle, offset, value)
    }

    #[cfg(feature = "att-queued-writes")]
    pub(crate) fn with_prepare_write<F, R>(&self, index: u8, f: F) -> R
    where
        F: FnOnce(&PrepareWriteState) -> R,
    {
        f(&self.connection(index).prepare_write)
    }

    #[cfg(feature = "att-queued-writes")]
    pub(crate) fn clear_prepare_write(&self, index: u8) {
        self.connection_mut(index).prepare_write.clear();
    }

    /// Whether `handle` is a connection and the controller can take `n` more packets — of any
    /// link: the buffers are shared.
    pub(crate) fn has_link_credits(&self, handle: ConnHandle, n: usize) -> bool {
        self.connection_by_handle(handle).is_some() && self.state.borrow().free_credits >= n
    }

    pub(crate) fn unlock_acl_send(&self, handle: ConnHandle) {
        if let Some(mut storage) = self.connection_by_handle_mut(handle) {
            if core::mem::replace(&mut storage.acl_send_locked, false) {
                storage.acl_send_lock_waker.wake();
            }
        }
    }

    /// Packets a grant took on `handle`'s connection `generation` and never sent. A connection
    /// that ended gave back what it held already; a later one on the same handle is not it.
    pub(crate) fn return_link_credits(&self, handle: ConnHandle, generation: u32, packets: usize) {
        let mut returned = 0;
        for storage in self.connections.borrow_mut().iter_mut() {
            if storage.handle == handle
                && storage.generation == generation
                && storage.state != ConnectionState::Disconnected
            {
                returned = packets.min(storage.held_credits);
                storage.held_credits -= returned;
                break;
            }
        }
        self.release_credits(returned);
    }
}

/// Iterator over currently connected connections.
pub struct ConnectedIter<'d, P: PacketPool> {
    manager: &'d ConnectionManager<'d, P>,
    index: usize,
    len: usize,
}

impl<'d, P: PacketPool> Iterator for ConnectedIter<'d, P> {
    type Item = Connection<'d, P>;

    fn next(&mut self) -> Option<Self::Item> {
        while self.index < self.len {
            let idx = self.index;
            self.index += 1;
            if self.manager.is_connected(idx as u8) {
                self.manager.inc_ref(idx as u8);
                return Some(Connection::new(idx as u8, self.manager));
            }
        }
        None
    }
}

pub struct DisconnectRequest<'a, P> {
    index: usize,
    generation: u32,
    handle: ConnHandle,
    reason: DisconnectReason,
    connections: &'a RefCell<[ConnectionStorage<P>]>,
    state: &'a RefCell<State>,
}

impl<P> DisconnectRequest<'_, P> {
    pub fn handle(&self) -> ConnHandle {
        self.handle
    }

    pub fn reason(&self) -> DisconnectReason {
        self.reason
    }

    pub fn confirm(self, force: bool) {
        let mut connections = self.connections.borrow_mut();
        let storage = &mut connections[self.index];
        // Only transition if still in DisconnectRequest. The HCI
        // disconnect_complete handler (`disconnected()`) may race ahead and
        // set state = Disconnected; in that case we must NOT overwrite it
        // back to Disconnecting, or the slot becomes unreusable
        // (`state == Disconnected && refcount == 0` is the reuse check).
        // Nor apply it to a later connection that took the slot meanwhile.
        if !matches!(storage.state, ConnectionState::DisconnectRequest(_)) || storage.generation != self.generation {
            return;
        }
        if force {
            // Gone without a Disconnection Complete: what the controller held of it is free.
            let held = core::mem::take(&mut storage.held_credits);
            storage.disconnect(Status::UNSPECIFIED);
            release(self.state, &mut connections, held);
        } else {
            storage.state = ConnectionState::Disconnecting(self.reason);
        }
    }
}
/// `packets` of the controller's buffers are free again: back to the pool, and every link waiting
/// for one may go.
fn release<P>(state: &RefCell<State>, connections: &mut [ConnectionStorage<P>], packets: usize) {
    if packets == 0 {
        return;
    }
    state.borrow_mut().free_credits += packets;
    for storage in connections.iter_mut() {
        storage.link_credit_waker.wake();
    }
}

/// What became of a connection before `accept` handed it out: it is handed out all the same,
/// so whoever waits for it learns of it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(feature = "defmt", derive(defmt::Format))]
pub(crate) enum Unaccepted {
    /// Nothing: accepted as connected.
    No,
    /// An inbound PDU of it was lost: it is disconnected as it is accepted.
    Drop(DisconnectReason),
    /// It disconnected: accepted as it is, its `Disconnected` event queued.
    Gone,
}

pub struct ConnectionStorage<P> {
    pub state: ConnectionState,
    pub handle: ConnHandle,
    pub role: LeConnRole,
    pub peer_identity: Identity,
    /// The advertising set that made this connection, from LE Advertising Set Terminated.
    #[cfg(feature = "per-connection-address")]
    pub adv_handle: Option<AdvHandle>,
    /// That advertising set's own random address: our address on this connection.
    #[cfg(feature = "per-connection-address")]
    pub local_address: Option<BdAddr>,
    pub params: ConnParams,
    #[cfg(feature = "subrating")]
    pub subrating_params: Option<SubratingParams>,
    pub att_mtu: Option<NonZeroU16>,
    /// ACL data packets of this link the controller holds: taken from the shared pool as they
    /// are sent, back as the controller reports them completed or the link ends.
    pub held_credits: usize,
    pub link_credit_waker: WakerRegistration,
    pub acl_send_locked: bool,
    pub acl_send_lock_waker: WakerRegistration,
    pub refcount: u8,
    /// Which connection this is, of every one the manager has held: a grant taken on one never
    /// returns packets to a later one, which may get the same handle.
    pub(crate) generation: u32,
    /// What became of the connection before `accept` handed it out.
    pub(crate) unaccepted: Unaccepted,
    #[cfg(feature = "connection-metrics")]
    pub metrics: Metrics,
    #[cfg(feature = "security")]
    pub security_level: SecurityLevel,
    #[cfg(feature = "security")]
    pub bondable: bool,
    #[cfg(feature = "security")]
    pub pairable: bool,
    #[cfg(feature = "security")]
    pub oob_available: bool,
    #[cfg(feature = "security")]
    pub bond_rejected: bool,
    #[cfg(feature = "security")]
    pub smp_timeout: bool,
    #[cfg(feature = "security")]
    pub resolvable_addrs: ResolvablePrivateAddrs,
    #[cfg(feature = "legacy-pairing")]
    pub encryption_key_len: u8,
    pub l2cap_listening: bool,
    pub events: EventChannel,
    pub reassembly: PacketReassembly<P>,
    #[cfg(feature = "gatt")]
    pub gatt: GattChannel<P>,
    #[cfg(feature = "gatt")]
    pub(crate) gatt_client: GattChannel<P>,
    #[cfg(feature = "gatt")]
    pub(crate) gatt_client_waker: WakerRegistration,
    #[cfg(feature = "gatt")]
    pub(crate) indication_in_flight: bool,
    #[cfg(feature = "gatt")]
    pub(crate) indication_slot_waker: WakerRegistration,
    #[cfg(feature = "gatt")]
    pub(crate) indication_cfm_received: bool,
    #[cfg(feature = "gatt")]
    pub(crate) indication_cfm_waker: WakerRegistration,
    #[cfg(feature = "att-queued-writes")]
    pub(crate) prepare_write: PrepareWriteState,
}

/// Connection metrics
#[cfg(feature = "connection-metrics")]
#[derive(Debug)]
pub struct Metrics {
    /// Number of ACL packets sent for this connection.
    pub num_sent: usize,
    /// Number of ACL packets received on this connection.
    pub num_received: usize,
    /// Time of last sent packet.
    pub last_sent: embassy_time::Instant,
    /// Time of last received packet.
    pub last_received: embassy_time::Instant,
    /// Number of times a sender was blocked from sending.
    pub blocked_sends: usize,
}

#[cfg(feature = "connection-metrics")]
impl Metrics {
    pub(crate) const fn new() -> Self {
        Self {
            num_sent: 0,
            num_received: 0,
            last_sent: embassy_time::Instant::MIN,
            last_received: embassy_time::Instant::MIN,
            blocked_sends: 0,
        }
    }
    pub(crate) fn sent(&mut self, num: usize) {
        self.num_sent = self.num_sent.wrapping_add(num);
        self.last_sent = embassy_time::Instant::now();
    }

    pub(crate) fn received(&mut self, num: usize) {
        self.num_received = self.num_received.wrapping_add(num);
        self.last_received = embassy_time::Instant::now();
    }

    pub(crate) fn blocked_send(&mut self) {
        self.blocked_sends = self.blocked_sends.wrapping_add(1);
    }

    pub(crate) fn reset(&mut self) {
        *self = Self::new();
    }
}

#[cfg(feature = "connection-metrics")]
#[cfg(feature = "defmt")]
impl defmt::Format for Metrics {
    fn format(&self, f: defmt::Formatter<'_>) {
        defmt::write!(
            f,
            "sent = {}, since_sent = {} ms, recvd = {}, since_recvd = {} ms, blocked sends = {}",
            self.num_sent,
            self.last_sent.elapsed().as_millis(),
            self.num_received,
            self.last_received.elapsed().as_millis(),
            self.blocked_sends,
        );
    }
}

impl<P> ConnectionStorage<P> {
    pub(crate) const fn new() -> ConnectionStorage<P> {
        ConnectionStorage {
            state: ConnectionState::Disconnected,
            handle: ConnHandle(0),
            role: LeConnRole::Central,
            peer_identity: Identity {
                addr: Address {
                    kind: AddrKind::PUBLIC,
                    addr: BdAddr([0; 6]),
                },
                #[cfg(feature = "security")]
                irk: None,
            },
            #[cfg(feature = "per-connection-address")]
            adv_handle: None,
            #[cfg(feature = "per-connection-address")]
            local_address: None,
            params: ConnParams::new(),
            #[cfg(feature = "subrating")]
            subrating_params: None,
            att_mtu: None,
            held_credits: 0,
            link_credit_waker: WakerRegistration::new(),
            acl_send_locked: false,
            acl_send_lock_waker: WakerRegistration::new(),
            refcount: 0,
            generation: 0,
            unaccepted: Unaccepted::No,
            #[cfg(feature = "connection-metrics")]
            metrics: Metrics::new(),
            #[cfg(feature = "security")]
            security_level: SecurityLevel::NoEncryption,
            #[cfg(feature = "security")]
            bond_rejected: false,
            #[cfg(feature = "security")]
            smp_timeout: false,
            #[cfg(feature = "security")]
            resolvable_addrs: ResolvablePrivateAddrs::none(),
            #[cfg(feature = "legacy-pairing")]
            encryption_key_len: 0,
            l2cap_listening: false,
            events: EventChannel::new(),
            #[cfg(feature = "gatt")]
            gatt: GattChannel::new(),
            #[cfg(feature = "gatt")]
            gatt_client: GattChannel::new(),
            #[cfg(feature = "gatt")]
            gatt_client_waker: WakerRegistration::new(),
            #[cfg(feature = "gatt")]
            indication_in_flight: false,
            #[cfg(feature = "gatt")]
            indication_slot_waker: WakerRegistration::new(),
            #[cfg(feature = "gatt")]
            indication_cfm_received: false,
            #[cfg(feature = "gatt")]
            indication_cfm_waker: WakerRegistration::new(),
            reassembly: PacketReassembly::new(),
            #[cfg(feature = "security")]
            bondable: false,
            #[cfg(feature = "security")]
            pairable: true,
            #[cfg(feature = "security")]
            oob_available: false,
            #[cfg(feature = "att-queued-writes")]
            prepare_write: PrepareWriteState::new(),
        }
    }

    pub(crate) fn disconnect(&mut self, reason: Status) {
        self.state = ConnectionState::Disconnected;
        self.reassembly.clear();
        self.acl_send_locked = false;
        self.link_credit_waker.wake();
        self.acl_send_lock_waker.wake();
        self.events.clear();
        let _ = self.events.try_send(ConnectionEvent::Disconnected { reason });
        #[cfg(feature = "gatt")]
        {
            self.gatt.clear();
            self.gatt_client.clear();
            self.gatt_client_waker.wake();
            self.indication_in_flight = false;
            self.indication_cfm_received = false;
            self.indication_slot_waker.wake();
            self.indication_cfm_waker.wake();
        }
        #[cfg(feature = "connection-metrics")]
        self.metrics.reset();
        #[cfg(feature = "security")]
        {
            self.security_level = SecurityLevel::NoEncryption;
            self.bondable = false;
            self.pairable = true;
        }
        #[cfg(feature = "att-queued-writes")]
        self.prepare_write.clear();
        self.l2cap_listening = false;
    }

    fn inc_ref(&mut self) {
        self.refcount = unwrap!(
            self.refcount.checked_add(1),
            "Too many references to the same connection"
        );
    }

    fn dec_ref(&mut self, waker: &mut WakerRegistration) {
        self.refcount = unwrap!(
            self.refcount.checked_sub(1),
            "bug: dropping a connection with refcount 0"
        );
        if self.refcount == 0 && self.state == ConnectionState::Connected {
            self.state = ConnectionState::DisconnectRequest(DisconnectReason::RemoteUserTerminatedConn);
            waker.wake();
        }
    }

    fn att_mtu(&self) -> u16 {
        // Default ATT MTU is 23
        self.att_mtu.map_or(23, |mtu| mtu.get())
    }
}

impl<P> core::fmt::Debug for ConnectionStorage<P> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let mut d = f.debug_struct("ConnectionStorage");
        let d = d
            .field("state", &self.state)
            .field("handle", &self.handle)
            .field("role", &self.role)
            .field("peer_identity", &self.peer_identity)
            .field("refcount", &self.refcount)
            .field("unaccepted", &self.unaccepted);
        #[cfg(feature = "connection-metrics")]
        let d = d.field("metrics", &self.metrics);
        d.finish()
    }
}

#[cfg(feature = "defmt")]
impl<P> defmt::Format for ConnectionStorage<P> {
    fn format(&self, f: defmt::Formatter<'_>) {
        defmt::write!(
            f,
            "state = {}, conn = {}, flow = {}",
            self.state,
            self.handle,
            self.held_credits,
        );

        defmt::write!(
            f,
            ", role = {}, peer = {}, ref = {}, sar = {}",
            self.role,
            self.peer_identity,
            self.refcount,
            self.reassembly,
        );

        #[cfg(feature = "connection-metrics")]
        defmt::write!(f, ", {}", self.metrics);
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
#[cfg_attr(feature = "defmt", derive(defmt::Format))]
pub enum ConnectionState {
    Disconnected,
    DisconnectRequest(DisconnectReason),
    Disconnecting(DisconnectReason),
    Connecting,
    Connected,
}

pub struct AclSendLock<'a, P: PacketPool> {
    handle: ConnHandle,
    manager: &'a ConnectionManager<'a, P>,
}

impl<'a, P: PacketPool> AclSendLock<'a, P> {
    fn new(handle: ConnHandle, manager: &'a ConnectionManager<'a, P>) -> Self {
        Self { handle, manager }
    }

    pub(crate) fn has_link_credits(&self, n_acl: usize) -> bool {
        self.manager.has_link_credits(self.handle, n_acl)
    }

    pub(crate) fn poll_request_to_send(
        &self,
        packets: usize,
        cx: Option<&mut Context<'_>>,
    ) -> Poll<Result<PacketGrant<'a, P>, Error>> {
        let Some(mut storage) = self.manager.connection_by_handle_mut(self.handle) else {
            return Poll::Ready(Err(Error::Disconnected));
        };

        if !matches!(storage.state, ConnectionState::Connecting | ConnectionState::Connected) {
            Poll::Ready(Err(Error::Disconnected))
        } else if self.manager.take_credits(packets) {
            // Held by this link until the controller reports them sent.
            storage.held_credits += packets;
            Poll::Ready(Ok(PacketGrant::new(
                self.handle,
                storage.generation,
                self.manager,
                packets,
            )))
        } else {
            #[cfg(feature = "connection-metrics")]
            storage.metrics.blocked_send();

            if let Some(cx) = cx {
                storage.link_credit_waker.register(cx.waker());
            }

            Poll::Pending
        }
    }
}

impl<P: PacketPool> Drop for AclSendLock<'_, P> {
    fn drop(&mut self) {
        self.manager.unlock_acl_send(self.handle);
    }
}

pub struct PacketGrant<'a, P: PacketPool> {
    handle: ConnHandle,
    generation: u32,
    manager: &'a ConnectionManager<'a, P>,
    packets: usize,
}

impl<'a, P: PacketPool> PacketGrant<'a, P> {
    fn new(handle: ConnHandle, generation: u32, manager: &'a ConnectionManager<'a, P>, packets: usize) -> Self {
        Self {
            handle,
            generation,
            manager,
            packets,
        }
    }

    pub(crate) fn confirm(&mut self, sent: usize) {
        self.packets = self.packets.saturating_sub(sent);
        #[cfg(feature = "connection-metrics")]
        {
            let generation = self.generation;
            if let Some(mut storage) = self
                .manager
                .connection_by_handle_mut(self.handle)
                .filter(|storage| storage.generation == generation)
            {
                storage.metrics.sent(sent);
            }
        }
    }
}

impl<P: PacketPool> Drop for PacketGrant<'_, P> {
    fn drop(&mut self) {
        if self.packets > 0 {
            self.manager
                .return_link_credits(self.handle, self.generation, self.packets);
        }
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    extern crate std;

    use std::boxed::Box;

    use bt_hci::param::{AddrKind, BdAddr};
    use embassy_futures::block_on;

    use crate::prelude::*;

    pub const ADDR_1: [u8; 6] = [0x11, 0x22, 0x33, 0x44, 0x55, 0x66];
    pub const ADDR_2: [u8; 6] = [0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff];

    pub fn setup() -> &'static ConnectionManager<'static, DefaultPacketPool> {
        let storage: &RefCell<[_]> = Box::leak(Box::new(RefCell::new([const { ConnectionStorage::new() }; 3])));
        #[cfg(feature = "security")]
        let bond_storage: &RefCell<heapless::VecView<_>> = Box::leak(Box::new(RefCell::new(heapless::Vec::<
            crate::security_manager::BondInformation,
            10,
        >::new())));
        let mgr = ConnectionManager::new(
            storage,
            #[cfg(feature = "per-connection-address")]
            Box::leak(Box::new(RefCell::new([]))),
            #[cfg(feature = "security")]
            bond_storage,
        );
        Box::leak(Box::new(mgr))
    }

    #[cfg(feature = "att-queued-writes")]
    #[test]
    fn queued_write_offset_near_u16_max() {
        let mut state = PrepareWriteState::new();
        state.queue(1, u16::MAX, &[1]).unwrap();
        // The next offset would be 0x10000: it does not match, and it must not overflow.
        assert!(state.queue(1, u16::MAX, &[2]).is_err());
        assert!(state.queue(1, 0, &[2]).is_err());
    }

    #[test]
    fn att_mtu_minimum() {
        let mgr = setup();
        unwrap!(mgr.connect(
            ConnHandle::new(7),
            Address::new(AddrKind::RANDOM, BdAddr::new(ADDR_1)),
            LeConnRole::Peripheral,
            ConnParams::new(),
        ));
        assert_eq!(mgr.exchange_att_mtu(ConnHandle::new(7), 0), 23);
        assert_eq!(mgr.exchange_att_mtu(ConnHandle::new(7), 1), 23);
        assert_eq!(mgr.exchange_att_mtu(ConnHandle::new(7), 22), 23);
        assert_eq!(mgr.exchange_att_mtu(ConnHandle::new(7), 23), 23);
        assert!(mgr.exchange_att_mtu(ConnHandle::new(7), 100) >= 23);
    }

    /// A long term key request the host refused for want of a key reaches the link's events; one
    /// for a link already gone is dropped.
    #[cfg(feature = "security")]
    #[test]
    fn a_refused_long_term_key_request_is_reported_to_the_link() {
        let mgr = setup();
        unwrap!(mgr.connect(
            ConnHandle::new(4),
            Address::new(AddrKind::RANDOM, BdAddr::new(ADDR_1)),
            LeConnRole::Peripheral,
            ConnParams::new(),
        ));
        mgr.report_missing_ltk(ConnHandle::new(4));
        let event =
            unwrap!(mgr.with_connected_handle(ConnHandle::new(4), |storage| Ok(storage.events.try_receive().ok())));
        assert!(matches!(event, Some(ConnectionEvent::LongTermKeyMissing)));
        // Nothing more, and nothing for a link that is not there.
        let event =
            unwrap!(mgr.with_connected_handle(ConnHandle::new(4), |storage| Ok(storage.events.try_receive().ok())));
        assert!(event.is_none());
        mgr.report_missing_ltk(ConnHandle::new(5));
    }

    #[test]
    fn a_pdu_lost_before_accept_drops_the_link_as_it_is_accepted() {
        let mgr = setup();
        unwrap!(mgr.connect(
            ConnHandle::new(3),
            Address::new(AddrKind::RANDOM, BdAddr::new(ADDR_1)),
            LeConnRole::Peripheral,
            ConnParams::new(),
        ));
        // The receive path lost an inbound PDU of the link (a full queue) before anyone
        // accepted it.
        mgr.request_handle_disconnect(ConnHandle::new(3), DisconnectReason::RemoteUserTerminatedConn);
        // Nothing goes before it is accepted ...
        assert!(mgr.poll_disconnecting(None).is_pending());
        // ... and `accept` still hands it out, as a link that is going.
        let Poll::Ready(conn) = mgr.poll_accept(LeConnRole::Peripheral, &[], None) else {
            panic!("expected the connection to be handed out");
        };
        assert_eq!(conn.handle(), ConnHandle::new(3));
        assert!(!conn.is_connected());
        let Poll::Ready(req) = mgr.poll_disconnecting(None) else {
            panic!("expected the link to be disconnected");
        };
        assert_eq!(req.handle(), ConnHandle::new(3));
        assert_eq!(req.reason(), DisconnectReason::RemoteUserTerminatedConn);
        req.confirm(false);
        unwrap!(mgr.disconnected(ConnHandle::new(3), Status::UNSPECIFIED));
        assert!(matches!(block_on(conn.next()), ConnectionEvent::Disconnected { .. }));
        drop(conn);
        // The slot is free for the next connection, which is accepted as connected.
        unwrap!(mgr.connect(
            ConnHandle::new(4),
            Address::new(AddrKind::RANDOM, BdAddr::new(ADDR_2)),
            LeConnRole::Peripheral,
            ConnParams::new(),
        ));
        let Poll::Ready(conn) = mgr.poll_accept(LeConnRole::Peripheral, &[], None) else {
            panic!("expected the next connection to be accepted");
        };
        assert!(conn.is_connected());
        assert!(mgr.poll_disconnecting(None).is_pending());
    }

    #[test]
    fn a_pdu_lost_after_accept_drops_the_link_at_once() {
        let mgr = setup();
        unwrap!(mgr.connect(
            ConnHandle::new(5),
            Address::new(AddrKind::RANDOM, BdAddr::new(ADDR_1)),
            LeConnRole::Peripheral,
            ConnParams::new(),
        ));
        let Poll::Ready(conn) = mgr.poll_accept(LeConnRole::Peripheral, &[], None) else {
            panic!("expected the connection to be accepted");
        };
        assert!(conn.is_connected());
        mgr.request_handle_disconnect(ConnHandle::new(5), DisconnectReason::RemoteUserTerminatedConn);
        let Poll::Ready(req) = mgr.poll_disconnecting(None) else {
            panic!("expected the link to be disconnected");
        };
        assert_eq!(req.handle(), ConnHandle::new(5));
    }

    #[test]
    fn a_connection_gone_before_accept_is_still_handed_out() {
        let mgr = setup();
        unwrap!(mgr.connect(
            ConnHandle::new(6),
            Address::new(AddrKind::RANDOM, BdAddr::new(ADDR_1)),
            LeConnRole::Peripheral,
            ConnParams::new(),
        ));
        // The central left before anyone accepted the connection.
        unwrap!(mgr.disconnected(ConnHandle::new(6), Status::UNSPECIFIED));
        // A new connection takes another slot: the first is kept for `accept`.
        unwrap!(mgr.connect(
            ConnHandle::new(7),
            Address::new(AddrKind::RANDOM, BdAddr::new(ADDR_2)),
            LeConnRole::Peripheral,
            ConnParams::new(),
        ));
        let Poll::Ready(gone) = mgr.poll_accept(LeConnRole::Peripheral, &[], None) else {
            panic!("expected the gone connection to be handed out");
        };
        assert_eq!(gone.handle(), ConnHandle::new(6));
        assert!(!gone.is_connected());
        assert!(matches!(block_on(gone.next()), ConnectionEvent::Disconnected { .. }));
        // Nothing to disconnect: it went already.
        assert!(mgr.poll_disconnecting(None).is_pending());
        let Poll::Ready(next) = mgr.poll_accept(LeConnRole::Peripheral, &[], None) else {
            panic!("expected the next connection to be accepted");
        };
        assert_eq!(next.handle(), ConnHandle::new(7));
        assert!(next.is_connected());
        drop(gone);
        drop(next);
    }

    #[test]
    fn a_slot_kept_for_accept_is_taken_when_no_other_is_free() {
        let mgr = setup();
        // Three slots: one kept for `accept`, two in use.
        for handle in 0..3 {
            unwrap!(mgr.connect(
                ConnHandle::new(handle),
                Address::new(AddrKind::RANDOM, BdAddr::new(ADDR_1)),
                LeConnRole::Peripheral,
                ConnParams::new(),
            ));
        }
        unwrap!(mgr.disconnected(ConnHandle::new(0), Status::UNSPECIFIED));
        // Nobody accepted it, and the controller made another connection: it takes the slot
        // rather than be refused.
        unwrap!(mgr.connect(
            ConnHandle::new(9),
            Address::new(AddrKind::RANDOM, BdAddr::new(ADDR_2)),
            LeConnRole::Peripheral,
            ConnParams::new(),
        ));
        let mut accepted = std::vec::Vec::new();
        while let Poll::Ready(conn) = mgr.poll_accept(LeConnRole::Peripheral, &[], None) {
            assert!(conn.is_connected());
            accepted.push(conn);
        }
        let mut handles: std::vec::Vec<_> = accepted.iter().map(|conn| conn.handle().raw()).collect();
        handles.sort_unstable();
        assert_eq!(handles, [1, 2, 9]);
    }

    /// Two accepted peripheral links, handles 1 and 2, the controller holding `buffers` ACL packets.
    fn two_links(
        buffers: usize,
    ) -> (
        &'static ConnectionManager<'static, DefaultPacketPool>,
        [Connection<'static, DefaultPacketPool>; 2],
    ) {
        let mgr = setup();
        mgr.set_link_credits(buffers);
        let mut conns = std::vec::Vec::new();
        for (handle, addr) in [(1, ADDR_1), (2, ADDR_2)] {
            unwrap!(mgr.connect(
                ConnHandle::new(handle),
                Address::new(AddrKind::RANDOM, BdAddr::new(addr)),
                LeConnRole::Peripheral,
                ConnParams::new(),
            ));
            let Poll::Ready(conn) = mgr.poll_accept(LeConnRole::Peripheral, &[], None) else {
                panic!("expected the connection to be accepted");
            };
            conns.push(conn);
        }
        let Ok(conns) = conns.try_into() else { unreachable!() };
        (mgr, conns)
    }

    /// Asks to send `packets` on `handle`: granted, or waiting for the controller's buffers.
    fn grant(
        mgr: &'static ConnectionManager<'static, DefaultPacketPool>,
        handle: u16,
        packets: usize,
    ) -> Option<PacketGrant<'static, DefaultPacketPool>> {
        let Poll::Ready(Ok(lock)) = mgr.poll_acquire_acl_send_lock(ConnHandle::new(handle), None) else {
            panic!("expected the send lock");
        };
        match lock.poll_request_to_send(packets, None) {
            Poll::Ready(Ok(grant)) => Some(grant),
            Poll::Pending => None,
            Poll::Ready(Err(e)) => panic!("unexpected {e:?}"),
        }
    }

    #[test]
    fn links_share_the_controllers_buffers() {
        // The controller takes 3 ACL packets, whatever link they are for.
        let (mgr, _conns) = two_links(3);
        let mut first = unwrap!(grant(mgr, 1, 3));
        first.confirm(3);
        // Link 1 holds every buffer: link 2 waits rather than overflow the controller.
        assert!(grant(mgr, 2, 1).is_none());
        assert!(!mgr.has_link_credits(ConnHandle::new(2), 1));
        // The controller sent one of link 1's: link 2 may send one.
        unwrap!(mgr.confirm_sent(ConnHandle::new(1), 1));
        let mut second = unwrap!(grant(mgr, 2, 1));
        second.confirm(1);
        assert!(grant(mgr, 1, 1).is_none());
    }

    #[test]
    fn a_link_that_goes_frees_what_the_controller_held_of_it() {
        let (mgr, _conns) = two_links(2);
        let mut first = unwrap!(grant(mgr, 1, 2));
        first.confirm(2);
        assert!(grant(mgr, 2, 1).is_none());
        // The controller flushes a link's packets as it disconnects, and reports none of them.
        unwrap!(mgr.disconnected(ConnHandle::new(1), Status::UNSPECIFIED));
        let mut second = unwrap!(grant(mgr, 2, 2));
        second.confirm(2);
    }

    #[test]
    fn a_grant_not_sent_returns_its_buffers() {
        let (mgr, _conns) = two_links(2);
        let mut first = unwrap!(grant(mgr, 1, 2));
        // One packet written; the rest of the grant is dropped unsent.
        first.confirm(1);
        drop(first);
        let mut second = unwrap!(grant(mgr, 2, 1));
        second.confirm(1);
        assert!(grant(mgr, 1, 1).is_none());
        // Completions never return more than a link holds.
        unwrap!(mgr.confirm_sent(ConnHandle::new(1), 5));
        unwrap!(grant(mgr, 2, 1)).confirm(1);
        assert!(grant(mgr, 1, 1).is_none());
    }

    #[test]
    fn a_link_dropped_without_a_disconnection_complete_frees_its_buffers() {
        let (mgr, _conns) = two_links(2);
        unwrap!(grant(mgr, 1, 2)).confirm(2);
        mgr.request_handle_disconnect(ConnHandle::new(1), DisconnectReason::RemoteUserTerminatedConn);
        let Poll::Ready(req) = mgr.poll_disconnecting(None) else {
            panic!("expected the link to be disconnected");
        };
        // The controller no longer knows the handle: the link is forced down, and no completion
        // or Disconnection Complete will report its packets.
        req.confirm(true);
        unwrap!(grant(mgr, 2, 2)).confirm(2);
    }

    #[test]
    fn a_link_on_its_way_out_returns_what_the_controller_sends() {
        let (mgr, _conns) = two_links(2);
        unwrap!(grant(mgr, 1, 2)).confirm(2);
        mgr.request_handle_disconnect(ConnHandle::new(1), DisconnectReason::RemoteUserTerminatedConn);
        assert!(grant(mgr, 2, 1).is_none());
        // Its packets go out before the link does.
        unwrap!(mgr.confirm_sent(ConnHandle::new(1), 2));
        unwrap!(grant(mgr, 2, 2)).confirm(2);
    }

    #[test]
    fn a_grant_outliving_its_link_leaves_the_next_on_its_handle_alone() {
        let (mgr, _conns) = two_links(2);
        let mut old = unwrap!(grant(mgr, 1, 2));
        old.confirm(1);
        // The link ends while the grant is still held; the controller hands its handle to a new
        // link, which sends one packet.
        unwrap!(mgr.disconnected(ConnHandle::new(1), Status::UNSPECIFIED));
        unwrap!(mgr.connect(
            ConnHandle::new(1),
            Address::new(AddrKind::RANDOM, BdAddr::new(ADDR_1)),
            LeConnRole::Peripheral,
            ConnParams::new(),
        ));
        let Poll::Ready(_new) = mgr.poll_accept(LeConnRole::Peripheral, &[], None) else {
            panic!("expected the new link to be accepted");
        };
        unwrap!(grant(mgr, 1, 1)).confirm(1);
        // The old grant's unsent packet goes back from nobody: the new link still holds its own.
        drop(old);
        unwrap!(grant(mgr, 2, 1)).confirm(1);
        assert!(grant(mgr, 2, 1).is_none());
    }

    #[test]
    fn a_centrals_connection_gone_before_accept_frees_its_slot() {
        let mgr = setup();
        unwrap!(mgr.connect(
            ConnHandle::new(4),
            Address::new(AddrKind::RANDOM, BdAddr::new(ADDR_1)),
            LeConnRole::Central,
            ConnParams::new(),
        ));
        unwrap!(mgr.disconnected(ConnHandle::new(4), Status::UNSPECIFIED));
        // A central's connect gives up on its own: nothing is kept for it.
        assert!(mgr.poll_accept(LeConnRole::Central, &[], None).is_pending());
    }

    #[test]
    fn peripheral_connection_established() {
        let mgr = setup();
        assert!(mgr.poll_accept(LeConnRole::Peripheral, &[], None).is_pending());

        unwrap!(mgr.connect(
            ConnHandle::new(0),
            Address::new(AddrKind::RANDOM, BdAddr::new(ADDR_1)),
            LeConnRole::Peripheral,
            ConnParams::new(),
        ));

        let Poll::Ready(handle) = mgr.poll_accept(LeConnRole::Peripheral, &[], None) else {
            panic!("expected connection to be accepted");
        };
        assert_eq!(handle.role(), LeConnRole::Peripheral);
        assert_eq!(
            handle.peer_address(),
            Address::new(AddrKind::RANDOM, BdAddr::new(ADDR_1))
        );

        handle.disconnect();
    }

    /// A bonded peer's private address the host resolved — the controller reporting it as it was
    /// on the air — is kept for pairing, and the connection names the bond's identity.
    #[cfg(feature = "security")]
    #[test]
    fn a_private_address_the_host_resolved_is_kept_for_pairing() {
        use crate::security_manager::{BondInformation, IdentityResolvingKey, LongTermKey};

        let mgr = setup();
        let irk = unwrap!(IdentityResolvingKey::new(0x0102_0304_0506_0708_090a_0b0c_0d0e_0f10));
        let identity = Identity {
            addr: Address::new(AddrKind::PUBLIC, BdAddr::new(ADDR_2)),
            irk: Some(irk),
        };
        unwrap!(mgr.security_manager.add_bond_information(BondInformation::new(
            identity,
            LongTermKey::new(0x55),
            SecurityLevel::Encrypted,
            true,
        )));
        let rpa = BdAddr::new(irk.generate_resolvable_address());

        unwrap!(mgr.connect(
            ConnHandle::new(0),
            Address::new(AddrKind::RANDOM, rpa),
            LeConnRole::Peripheral,
            ConnParams::new(),
        ));

        let storage = mgr.connection(0);
        assert_eq!(storage.peer_identity.addr, identity.addr);
        assert_eq!(storage.resolvable_addrs.peer, Some(rpa));
    }

    /// A peer that connects from its identity address, or with no bond, has no private address
    /// to keep.
    #[cfg(feature = "security")]
    #[test]
    fn an_identity_address_keeps_no_private_address() {
        use crate::security_manager::{BondInformation, IdentityResolvingKey, LongTermKey};

        let mgr = setup();
        let identity = Identity {
            addr: Address::new(AddrKind::PUBLIC, BdAddr::new(ADDR_2)),
            irk: IdentityResolvingKey::new(0x1234),
        };
        unwrap!(mgr.security_manager.add_bond_information(BondInformation::new(
            identity,
            LongTermKey::new(0x55),
            SecurityLevel::Encrypted,
            true,
        )));

        unwrap!(mgr.connect(
            ConnHandle::new(0),
            identity.addr,
            LeConnRole::Peripheral,
            ConnParams::new(),
        ));
        unwrap!(mgr.connect(
            ConnHandle::new(1),
            Address::new(AddrKind::RANDOM, BdAddr::new(ADDR_1)),
            LeConnRole::Peripheral,
            ConnParams::new(),
        ));

        assert_eq!(mgr.connection(0).peer_identity.addr, identity.addr);
        assert_eq!(mgr.connection(0).resolvable_addrs.peer, None);
        assert_eq!(mgr.connection(1).resolvable_addrs.peer, None);
    }

    /// A public address whose bytes a bond's IRK resolves is no private address: it is not kept
    /// for pairing as one.
    #[cfg(feature = "security")]
    #[test]
    fn a_public_address_an_irk_resolves_is_not_kept_as_private() {
        use crate::security_manager::{BondInformation, IdentityResolvingKey, LongTermKey};

        let mgr = setup();
        let irk = unwrap!(IdentityResolvingKey::new(0x0102_0304_0506_0708_090a_0b0c_0d0e_0f10));
        unwrap!(mgr.security_manager.add_bond_information(BondInformation::new(
            Identity {
                addr: Address::new(AddrKind::PUBLIC, BdAddr::new(ADDR_2)),
                irk: Some(irk),
            },
            LongTermKey::new(0x55),
            SecurityLevel::Encrypted,
            true,
        )));
        // The bytes of a private address the IRK makes, on the air as a public address.
        let public = Address::new(AddrKind::PUBLIC, BdAddr::new(irk.generate_resolvable_address()));

        unwrap!(mgr.connect(ConnHandle::new(0), public, LeConnRole::Peripheral, ConnParams::new()));

        assert_eq!(mgr.connection(0).resolvable_addrs.peer, None);
    }

    #[test]
    fn central_connection_established() {
        let mgr = setup();

        assert!(mgr.poll_accept(LeConnRole::Central, &[], None).is_pending());

        unwrap!(mgr.connect(
            ConnHandle::new(0),
            Address::new(AddrKind::RANDOM, BdAddr::new(ADDR_2)),
            LeConnRole::Central,
            ConnParams::new(),
        ));

        let Poll::Ready(handle) = mgr.poll_accept(LeConnRole::Central, &[], None) else {
            panic!("expected connection to be accepted");
        };
        assert_eq!(handle.role(), LeConnRole::Central);
        assert_eq!(
            handle.peer_address(),
            Address::new(AddrKind::RANDOM, BdAddr::new(ADDR_2))
        );
    }

    #[test]
    fn controller_disconnects_before_host() {
        let mgr = setup();

        unwrap!(mgr.connect(
            ConnHandle::new(3),
            Address::new(AddrKind::RANDOM, BdAddr::new(ADDR_1)),
            LeConnRole::Central,
            ConnParams::new(),
        ));

        unwrap!(mgr.connect(
            ConnHandle::new(2),
            Address::new(AddrKind::RANDOM, BdAddr::new(ADDR_2)),
            LeConnRole::Peripheral,
            ConnParams::new(),
        ));

        let Poll::Ready(central) = mgr.poll_accept(LeConnRole::Central, &[], None) else {
            panic!("expected connection to be accepted");
        };

        let Poll::Ready(peripheral) = mgr.poll_accept(LeConnRole::Peripheral, &[], None) else {
            panic!("expected connection to be accepted");
        };

        assert_eq!(ConnHandle::new(3), central.handle());
        assert_eq!(ConnHandle::new(2), peripheral.handle());

        // Disconnect request from us
        peripheral.disconnect();

        // Polling should return the disconnecting handle
        let Poll::Ready(req) = mgr.poll_disconnecting(None) else {
            panic!("expected connection to be accepted");
        };

        // If nothing happens, polling should behave the same way
        let Poll::Ready(req) = mgr.poll_disconnecting(None) else {
            panic!("expected connection to be accepted");
        };

        // Disconnection event from host arrives before we confirm
        unwrap!(mgr.disconnected(ConnHandle::new(2), Status::UNSPECIFIED));

        // This should be a noop
        req.confirm(false);

        // Polling should not return anything
        assert!(mgr.poll_disconnecting(None).is_pending());
    }

    #[test]
    fn controller_disconnects_after_host() {
        let mgr = setup();

        unwrap!(mgr.connect(
            ConnHandle::new(3),
            Address::new(AddrKind::RANDOM, BdAddr::new(ADDR_1)),
            LeConnRole::Central,
            ConnParams::new(),
        ));

        unwrap!(mgr.connect(
            ConnHandle::new(2),
            Address::new(AddrKind::RANDOM, BdAddr::new(ADDR_2)),
            LeConnRole::Peripheral,
            ConnParams::new(),
        ));

        let Poll::Ready(central) = mgr.poll_accept(LeConnRole::Central, &[], None) else {
            panic!("expected connection to be accepted");
        };

        let Poll::Ready(peripheral) = mgr.poll_accept(LeConnRole::Peripheral, &[], None) else {
            panic!("expected connection to be accepted");
        };

        assert_eq!(ConnHandle::new(3), central.handle());
        assert_eq!(ConnHandle::new(2), peripheral.handle());

        // Disconnect request from us
        peripheral.disconnect();

        // Polling should return the disconnecting handle
        let Poll::Ready(req) = mgr.poll_disconnecting(None) else {
            panic!("expected connection to be accepted");
        };

        // This should remove it from the list
        req.confirm(false);

        // Polling should not return anything
        assert!(mgr.poll_disconnecting(None).is_pending());

        // Disconnection event from host arrives before we confirm
        unwrap!(mgr.disconnected(ConnHandle::new(2), Status::UNSPECIFIED));

        // Check that we get an event
        use crate::connection::ConnectionEvent;
        assert!(matches!(
            block_on(peripheral.next()),
            ConnectionEvent::Disconnected {
                reason: Status::UNSPECIFIED
            }
        ));

        // Polling should not return anything
        assert!(mgr.poll_disconnecting(None).is_pending());
    }

    #[test]
    fn referenced_handle_not_reused() {
        let mgr = setup();

        assert!(mgr.poll_accept(LeConnRole::Peripheral, &[], None).is_pending());

        let handle = ConnHandle::new(42);
        unwrap!(mgr.connect(
            handle,
            Address::new(AddrKind::RANDOM, BdAddr::new(ADDR_1)),
            LeConnRole::Peripheral,
            ConnParams::new()
        ));

        let Poll::Ready(conn) = mgr.poll_accept(LeConnRole::Peripheral, &[], None) else {
            panic!("expected connection to be accepted");
        };
        assert_eq!(conn.role(), LeConnRole::Peripheral);
        assert_eq!(conn.peer_address(), Address::new(AddrKind::RANDOM, BdAddr::new(ADDR_1)));

        unwrap!(mgr.disconnected(handle, Status::UNSPECIFIED));

        // New incoming connection reusing handle
        let handle = ConnHandle::new(42);
        unwrap!(mgr.connect(
            handle,
            Address::new(AddrKind::RANDOM, BdAddr::new(ADDR_2)),
            LeConnRole::Peripheral,
            ConnParams::new()
        ));

        let Poll::Ready(conn2) = mgr.poll_accept(LeConnRole::Peripheral, &[], None) else {
            panic!("expected connection to be accepted");
        };

        // Ensure existing connection doesnt panic things
        assert_eq!(conn.handle(), ConnHandle::new(42));
        assert_eq!(conn.role(), LeConnRole::Peripheral);
        assert_eq!(conn.peer_address(), Address::new(AddrKind::RANDOM, BdAddr::new(ADDR_1)));
        assert!(!conn.is_connected());

        assert_eq!(conn2.handle(), ConnHandle::new(42));
        assert_eq!(conn2.role(), LeConnRole::Peripheral);
        assert_eq!(
            conn2.peer_address(),
            Address::new(AddrKind::RANDOM, BdAddr::new(ADDR_2))
        );
        assert!(conn2.is_connected());
    }

    #[test]
    fn disconnect_correct_handle() {
        let mgr = setup();

        assert!(mgr.poll_accept(LeConnRole::Peripheral, &[], None).is_pending());

        let handle = ConnHandle::new(42);
        unwrap!(mgr.connect(
            handle,
            Address::new(AddrKind::RANDOM, BdAddr::new(ADDR_1)),
            LeConnRole::Peripheral,
            ConnParams::new()
        ));

        let Poll::Ready(conn) = mgr.poll_accept(LeConnRole::Peripheral, &[], None) else {
            panic!("expected connection to be accepted");
        };
        assert_eq!(conn.role(), LeConnRole::Peripheral);
        assert_eq!(conn.peer_address(), Address::new(AddrKind::RANDOM, BdAddr::new(ADDR_1)));

        unwrap!(mgr.disconnected(handle, Status::UNSPECIFIED));

        // New incoming connection reusing handle
        let handle = ConnHandle::new(42);
        unwrap!(mgr.connect(
            handle,
            Address::new(AddrKind::RANDOM, BdAddr::new(ADDR_2)),
            LeConnRole::Peripheral,
            ConnParams::new()
        ));

        let Poll::Ready(conn2) = mgr.poll_accept(LeConnRole::Peripheral, &[], None) else {
            panic!("expected connection to be accepted");
        };

        assert_eq!(conn2.handle(), ConnHandle::new(42));
        assert_eq!(conn2.role(), LeConnRole::Peripheral);
        assert_eq!(
            conn2.peer_address(),
            Address::new(AddrKind::RANDOM, BdAddr::new(ADDR_2))
        );
        assert!(conn2.is_connected());

        unwrap!(mgr.disconnected(handle, Status::UNSPECIFIED));

        assert!(!conn2.is_connected());
    }

    #[test]
    fn disconnecting_iterator_invalid() {
        let mgr = setup();

        assert!(mgr.poll_accept(LeConnRole::Peripheral, &[], None).is_pending());

        unwrap!(mgr.connect(
            ConnHandle::new(3),
            Address::new(AddrKind::RANDOM, BdAddr::new(ADDR_1)),
            LeConnRole::Peripheral,
            ConnParams::new()
        ));

        let Poll::Ready(handle) = mgr.poll_accept(LeConnRole::Peripheral, &[], None) else {
            panic!("expected connection to be accepted");
        };
        assert_eq!(handle.role(), LeConnRole::Peripheral);
        assert_eq!(
            handle.peer_address(),
            Address::new(AddrKind::RANDOM, BdAddr::new(ADDR_1))
        );

        assert!(mgr.poll_disconnecting(None).is_pending());

        // Disconnect request from us
        drop(handle);

        // Polling should return the disconnecting handle
        let Poll::Ready(req) = mgr.poll_disconnecting(None) else {
            panic!("expected connection to be accepted");
        };

        //        unwrap!(mgr.disconnected(ConnHandle::new(3)));

        req.confirm(false);

        assert!(mgr.poll_disconnecting(None).is_pending());
    }

    #[test]
    fn controller_disconnect_force() {
        let mgr = setup();

        unwrap!(mgr.connect(
            ConnHandle::new(2),
            Address::new(AddrKind::RANDOM, BdAddr::new(ADDR_2)),
            LeConnRole::Peripheral,
            ConnParams::new(),
        ));

        let Poll::Ready(peripheral) = mgr.poll_accept(LeConnRole::Peripheral, &[], None) else {
            panic!("expected connection to be accepted");
        };

        // Disconnect request from us
        peripheral.disconnect();

        let Poll::Ready(req) = mgr.poll_disconnecting(None) else {
            panic!("expected connection to be accepted");
        };

        // Controller returned an error (e.g. UNKNOWN_CONN_IDENTIFIER) -> force disconnect
        req.confirm(true);

        // Polling should not return anything
        assert!(mgr.poll_disconnecting(None).is_pending());

        // Slot must now be immediately disconnected
        assert!(!mgr.is_handle_connected(ConnHandle::new(2)));

        // And peripheral.next() must receive Disconnected
        use crate::connection::ConnectionEvent;
        assert!(matches!(
            block_on(peripheral.next()),
            ConnectionEvent::Disconnected { .. }
        ));
    }

    #[test]
    fn failed_link_updates_reach_the_connection() {
        use embassy_time::Duration;

        use crate::connection::ConnectionEvent;

        let mgr = setup();
        unwrap!(mgr.connect(
            ConnHandle::new(4),
            Address::new(AddrKind::RANDOM, BdAddr::new(ADDR_1)),
            LeConnRole::Peripheral,
            ConnParams {
                conn_interval: Duration::from_millis(30),
                peripheral_latency: 0,
                supervision_timeout: Duration::from_secs(5),
            },
        ));
        let Poll::Ready(handle) = mgr.poll_accept(LeConnRole::Peripheral, &[], None) else {
            panic!("expected connection to be accepted");
        };

        unwrap!(mgr.post_handle_event(
            ConnHandle::new(4),
            ConnectionEvent::PhyUpdateFailed {
                status: Status::DIFFERENT_TRANSACTION_COLLISION
            }
        ));
        assert!(matches!(
            block_on(handle.next()),
            ConnectionEvent::PhyUpdateFailed {
                status: Status::DIFFERENT_TRANSACTION_COLLISION
            }
        ));

        unwrap!(mgr.post_handle_event(
            ConnHandle::new(4),
            ConnectionEvent::ConnectionParamsUpdateFailed {
                status: Status::UNACCEPTABLE_CONN_PARAMETERS
            }
        ));
        assert!(matches!(
            block_on(handle.next()),
            ConnectionEvent::ConnectionParamsUpdateFailed {
                status: Status::UNACCEPTABLE_CONN_PARAMETERS
            }
        ));
        // A failed update leaves the parameters as they were
        let params = handle.params();
        assert_eq!(params.conn_interval, Duration::from_millis(30));
        assert_eq!(params.supervision_timeout, Duration::from_secs(5));
    }

    #[test]
    fn nonexisting_handle_is_disconnected() {
        let mgr = setup();

        assert!(!mgr.is_handle_connected(ConnHandle::new(5)));

        unwrap!(mgr.connect(
            ConnHandle::new(3),
            Address::new(AddrKind::RANDOM, BdAddr::new(ADDR_1)),
            LeConnRole::Peripheral,
            ConnParams::new()
        ));

        assert!(mgr.is_handle_connected(ConnHandle::new(3)));

        let Poll::Ready(handle) = mgr.poll_accept(LeConnRole::Peripheral, &[], None) else {
            panic!("expected connection to be accepted");
        };

        assert!(mgr.is_handle_connected(ConnHandle::new(3)));

        handle.disconnect();

        assert!(!mgr.is_handle_connected(ConnHandle::new(3)));
    }
}
