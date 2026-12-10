//! Where the referee reads committed units from.

use alloc::collections::BTreeMap;

use daoli_wen_li::Xing;
use daoli_wen_ti::{FaceId, Law, Store, StoreView, Zi};

/// Read access to committed units by face.
///
/// The referee reads a unit's interior (hidden bodies, `In` items) as well as
/// its face, so it takes whole [`Zi`]s, not [`daoli_wen_ti::TanView`]s.
pub trait ZiSource {
    fn zi(&self, face: FaceId) -> Option<&Zi<Xing>>;
}

impl<'a> ZiSource for StoreView<'a, Xing> {
    fn zi(&self, face: FaceId) -> Option<&Zi<Xing>> {
        self.get(face)
    }
}

impl<L: Law<Xing>> ZiSource for Store<Xing, L> {
    fn zi(&self, face: FaceId) -> Option<&Zi<Xing>> {
        self.get(face)
    }
}

/// A detached copy of some units (e.g. a partial mirror of a store).
impl ZiSource for BTreeMap<FaceId, Zi<Xing>> {
    fn zi(&self, face: FaceId) -> Option<&Zi<Xing>> {
        self.get(&face)
    }
}
