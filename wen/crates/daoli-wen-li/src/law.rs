//! [`WenLiLaw`]: the Layer 1 law plugged into the `daoli-wen-ti` store.
//!
//! After the membrane's structural gates, every item of the candidate is
//! checked in order `0 .. n`: a structural pre-scan (references only to earlier
//! items, universe parameters in range, `SelfInd` only inside an inductive,
//! `Ind` only as an item body, `Fix` only under 运, face nodes naming only
//! `Out` items), then the signature is a type (a proposition for `Role::Lv`),
//! then the body has that type or, for an inductive, is admitted with it.

use alloc::vec::Vec;

use daoli_wen_ti::{
    Body, CandidateZi, Fuel, ItemIdx, ItemMeta, Law, LawId, Node, Reach, Role, StoreView, Wall,
};

use crate::check::Ctx;
use crate::level::{level_is_always_zero, MAX_LEVEL_DEPTH};
use crate::nbe::{Key, Li, Scope, Seg, R};
use crate::xing::Xing;
use crate::LiError;

/// The bytes hashed into [`WenLiLaw`]'s `LAW_ID`.
pub const LAW_TAG: &[u8] = b"WEN_LI_LAW_V1";

/// The dependent type theory of 理 as a `daoli-wen-ti` law.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct WenLiLaw;

/// A refusal: the item being checked (`None` for unit-wide checks) and why.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rejection {
    pub item: Option<ItemIdx>,
    pub error: LiError,
}

impl Law<Xing> for WenLiLaw {
    /// `SHA-256("WEN_LI_LAW_V1")`.
    const LAW_ID: LawId = LawId([
        0x30, 0xf7, 0x56, 0xcd, 0x8d, 0x3d, 0x21, 0xa0, 0x49, 0xcb, 0x14, 0xd9, 0x48, 0x30, 0x1c,
        0xe2, 0xb4, 0xc4, 0xca, 0x67, 0xb1, 0xe0, 0xbf, 0x5d, 0xe6, 0x32, 0x48, 0x01, 0x82, 0x15,
        0x66, 0x17,
    ]);
    type Reject = Rejection;

    fn admit(
        &self,
        view: &StoreView<'_, Xing>,
        cand: &CandidateZi<Xing>,
        fuel: &mut Fuel,
    ) -> Result<(), Rejection> {
        let unit = |error| Rejection { item: None, error };
        let scans = prescan(cand.nodes()).map_err(unit)?;
        face_refs(cand).map_err(unit)?;
        let mut li = Li::new(*view, cand, fuel);
        for (i, m) in cand.items().iter().enumerate() {
            let item = ItemIdx(i as u16);
            check_item(&mut li, item, m, &scans).map_err(|error| Rejection { item: Some(item), error })?;
        }
        Ok(())
    }
}

/// Per-node facts, bottom-up (children have smaller locals after sealing).
#[derive(Clone, Copy, Debug, Default)]
struct Scan {
    max_item: Option<u16>,
    max_param: Option<u16>,
    /// A `SelfInd` not bound by an enclosing `Ind`.
    self_free: bool,
    has_ind: bool,
    has_fix: bool,
}

fn prescan(nodes: &[Xing]) -> R<Vec<Scan>> {
    let mut out: Vec<Scan> = Vec::with_capacity(nodes.len());
    for n in nodes {
        let mut s = Scan::default();
        let mut missing = false;
        n.visit_locals(&mut |c| match out.get(c.0 as usize) {
            Some(k) => {
                s.max_item = s.max_item.max(k.max_item);
                s.max_param = s.max_param.max(k.max_param);
                s.self_free |= k.self_free;
                s.has_ind |= k.has_ind;
                s.has_fix |= k.has_fix;
            }
            None => missing = true,
        });
        if missing {
            return Err(LiError::NodeOutOfRange);
        }
        let levels: &[crate::Level] = match n {
            Xing::Sort(l) => core::slice::from_ref(l),
            Xing::SelfInd => {
                s.self_free = true;
                &[]
            }
            Xing::Fix { .. } => {
                s.has_fix = true;
                &[]
            }
            Xing::Ind { arity, .. } => {
                if s.has_ind {
                    return Err(LiError::IndNotAtRoot);
                }
                if out[arity.0 as usize].self_free {
                    return Err(LiError::SelfIndEscape);
                }
                s.self_free = false;
                s.has_ind = true;
                &[]
            }
            Xing::Ext { levels, .. } | Xing::ExtCtor { levels, .. } | Xing::ExtRec { levels, .. } => {
                levels
            }
            Xing::ItemRef { item, levels }
            | Xing::ItemCtor { item, levels, .. }
            | Xing::ItemRec { item, levels } => {
                s.max_item = s.max_item.max(Some(item.0));
                levels
            }
            _ => &[],
        };
        for l in levels {
            if !l.depth_within(MAX_LEVEL_DEPTH) {
                return Err(LiError::LevelTooDeep);
            }
            s.max_param = s.max_param.max(l.max_param());
        }
        out.push(s);
    }
    Ok(out)
}

/// 境: the face may name only `Out` items of its own unit.
fn face_refs(cand: &CandidateZi<Xing>) -> R<()> {
    for n in &cand.nodes()[..cand.face_len()] {
        let target = match n {
            Xing::ItemRef { item, .. } | Xing::ItemCtor { item, .. } | Xing::ItemRec { item, .. } => *item,
            _ => continue,
        };
        match cand.items().get(target.0 as usize) {
            Some(m) if m.reach == Reach::Out => {}
            Some(_) => return Err(LiError::FaceRefersInterior { target }),
            None => return Err(LiError::ItemOutOfRange),
        }
    }
    Ok(())
}

fn check_item(li: &mut Li<'_, '_>, item: ItemIdx, m: &ItemMeta, scans: &[Scan]) -> R<()> {
    let body = match m.body {
        Body::Shown(b) | Body::Hidden(b) => Some(b),
        Body::Posited => None,
    };
    let sig_scan = scans[m.sig.0 as usize];
    let body_scan = body.map(|b| scans[b.0 as usize]);
    let is_ind = body.map_or(false, |b| matches!(li.cand.nodes()[b.0 as usize], Xing::Ind { .. }));

    for s in core::iter::once(sig_scan).chain(body_scan) {
        if let Some(t) = s.max_item.filter(|t| *t >= item.0) {
            return Err(LiError::ForwardItemRef { target: ItemIdx(t) });
        }
        if let Some(p) = s.max_param.filter(|p| *p >= u16::from(m.univ_params)) {
            return Err(LiError::LevelParamOutOfRange { param: p, bound: m.univ_params as usize });
        }
        if s.self_free {
            return Err(LiError::SelfIndEscape);
        }
    }
    if sig_scan.has_ind || body_scan.map_or(false, |s| s.has_ind && !is_ind) {
        return Err(LiError::IndNotAtRoot);
    }
    let fix = sig_scan.has_fix || body_scan.map_or(false, |s| s.has_fix);
    if fix && !m.wall.contains(Wall::YUN) {
        return Err(LiError::FixOutsideYun);
    }
    if fix && m.role == Role::Lv && matches!(m.body, Body::Hidden(_)) {
        return Err(LiError::FixInHiddenLv);
    }
    if m.wall.is_pure_li() && m.body == Body::Posited {
        return Err(LiError::PositedUnderLi);
    }

    let cx = Ctx::new(Scope::new(Seg::Cand, None, None));
    let s = li.sort_of(&cx, m.sig)?;
    if m.role == Role::Lv && !level_is_always_zero(&s, li.fuel)? {
        return Err(LiError::LvNotProp);
    }
    let sig = li.eval_in(&cx, m.sig)?;
    match body {
        None => Ok(()),
        Some(b) if is_ind => {
            let key = Key { seg: Seg::Cand, item };
            let shown = matches!(m.body, Body::Shown(_));
            let (_, arity) = li.admit_ind(key, b, shown)?;
            if li.conv(0, arity, sig)? {
                Ok(())
            } else {
                Err(LiError::TypeMismatch)
            }
        }
        Some(b) => li.check(&cx, b, sig),
    }
}
