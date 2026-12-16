//! The coordinator's rule 8.18 decisions are about exact source declarations.
//! Compute candidate identities before consulting the decisions.
use super::{At, Faces};
use crate::{
    corpus::wen_dir,
    util::{parse_json, V},
};
use daoli_wen_dong::WenStore;
use daoli_wen_kernel as k;
use daoli_wen_skin::SkinSideTable;
use daoli_wen_ti::ItemIdx;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
};

pub(super) struct Ruling {
    pub carrier: At,
    pub reason: String,
    pub date: String,
    /// A face is law-relative. The reviewed source keys stay pinned on a new law.
    reviewed_face: Option<String>,
}

fn text<'a>(value: &'a V, key: &str) -> Result<&'a str, String> {
    value
        .get(key)
        .and_then(V::as_str)
        .filter(|s| !s.is_empty())
        .ok_or_else(|| format!("missing ruling field {key}"))
}

pub(super) fn load(store: &WenStore, table: &SkinSideTable) -> Result<BTreeMap<At, Ruling>, String> {
    let path = wen_dir().join("spec/kernel_migration_identified.json");
    let doc = parse_json(&fs::read_to_string(path).map_err(|e| e.to_string())?)?;
    let old_law = text(&doc, "old_law")?;
    let reviewed = text(&doc, "reviewed_law")?;
    let revision = doc
        .get("reviewed_revision")
        .and_then(V::as_u64)
        .ok_or("missing reviewed revision")?;
    let at_review = k::law::LAW.revision as u64 == revision;
    if at_review != (k::law::LAW.id().hex() == reviewed) {
        return Err("reviewed law ID disagrees with the linked revision".into());
    }
    let Some(V::Arr(pairs)) = doc.get("pairs") else {
        return Err("expected pairs in the reviewed list".into());
    };
    let mut rulings = BTreeMap::new();
    let mut seen = BTreeSet::new();
    for pair in pairs {
        let unit_id = text(pair, "unit")?;
        let unit = table
            .unit_by_id(unit_id)
            .ok_or_else(|| format!("missing reviewed unit {unit_id}"))?;
        let zi = store.get(unit.face).unwrap();
        if k::Digest(zi.law_id().0).hex() != old_law
            || k::Digest(unit.face.0).hex() != text(pair, "old_unit_face")?
            || k::Digest(unit.root.0).hex() != text(pair, "old_unit_root")?
        {
            return Err(format!("reviewed source identity changed in {unit_id}"));
        }
        let address = |role| -> Result<At, String> {
            let entry = pair.get(role).ok_or_else(|| format!("missing {role}"))?;
            let i = entry
                .get("item_index")
                .and_then(V::as_u64)
                .and_then(|n| u16::try_from(n).ok())
                .ok_or("invalid source index")?;
            let name = text(entry, "name")?;
            if table.item_by_name(name) != Some((unit.face, ItemIdx(i))) {
                return Err(format!("reviewed name {name} does not denote {unit_id}[{i}]"));
            }
            Ok(At::new(unit.face, ItemIdx(i)))
        };
        let carrier = address("carrier")?;
        let alias = address("alias")?;
        if carrier.item >= alias.item || !seen.insert(carrier) || !seen.insert(alias) {
            return Err(format!("overlapping or out-of-order identification in {unit_id}"));
        }
        let face = text(pair, "shared_face")?;
        rulings.insert(
            alias,
            Ruling {
                carrier,
                reason: text(pair, "reason")?.into(),
                date: text(pair, "ruling_date")?.into(),
                reviewed_face: at_review.then(|| face.to_owned()),
            },
        );
    }
    Ok(rulings)
}

impl Ruling {
    /// Public records must agree byte for byte even in the event of a hash collision.
    /// Return true when the old body is the forwarding proof to omit.
    pub fn check_candidate(
        &self,
        item: &k::Item,
        face: k::Digest,
        public: &[u8],
        carrier_public: &[u8],
    ) -> Result<bool, String> {
        if public != carrier_public {
            return Err("listed pair no longer has the same public bytes".into());
        }
        if self.reviewed_face.as_ref().is_some_and(|f| f != &face.hex()) {
            return Err("shared face differs from the reviewed face".into());
        }
        match item.kind {
            k::ItemKind::Definition {
                visibility: k::Visibility::Shown,
                ..
            } => Ok(false),
            k::ItemKind::Definition {
                visibility: k::Visibility::Hidden,
                discriminator: None,
                signature,
                body,
            } if forwards_to(item, signature, body, face) => Ok(true),
            _ => Err("only identical shown definitions and literal forwarding proofs can be aliases".into()),
        }
    }
}

/// Recognize λ x₁ … xₙ. carrier.{u₁ … uₘ} x₁ … xₙ literally.
fn forwards_to(item: &k::Item, mut ty: k::TermId, mut body: k::TermId, face: k::Digest) -> bool {
    let t = &item.terms;
    let mut n = 0;
    while let k::Node::Lam(dom, inner) = *t.get(body) {
        let k::Node::Pi(expected, cod) = *t.get(ty) else {
            return false;
        };
        if !k::same_term(t, dom, t, expected) {
            return false;
        }
        ty = cod;
        body = inner;
        n += 1;
    }
    for i in 0..n {
        let k::Node::App(head, arg) = *t.get(body) else {
            return false;
        };
        if t.get(arg) != &k::Node::Var(i) {
            return false;
        }
        body = head;
    }
    let k::Node::Ref {
        face: head,
        selector: k::Selector::Item,
        levels,
    } = t.get(body)
    else {
        return false;
    };
    *head == face
        && levels
            .iter()
            .cloned()
            .eq((0..item.universes).map(k::Level::Param))
}

/// A reviewed pair must still collide. No other old key may share its face.
pub(super) fn unreviewed_groups<'a>(
    faces: &Faces,
    pairs: impl Iterator<Item = (&'a At, &'a At)>,
) -> Result<Vec<(k::Digest, Vec<At>)>, String> {
    let mut approved = BTreeSet::new();
    for (alias, carrier) in pairs {
        match (faces.get(alias), faces.get(carrier)) {
            (Some(a), Some(b)) if a == b => {
                approved.insert((*carrier, *alias));
            }
            _ => {
                return Err(format!(
                    "missing reviewed collision between {carrier:?} and {alias:?}"
                ))
            }
        }
    }
    let mut by_face = BTreeMap::<_, Vec<_>>::new();
    for (&at, &face) in faces {
        by_face.entry(face).or_default().push(at);
    }
    Ok(by_face
        .into_iter()
        .filter(|(_, items)| match items.as_slice() {
            [_] => false,
            [a, b] => !approved.contains(&(*a, *b)) && !approved.contains(&(*b, *a)),
            _ => true,
        })
        .collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use daoli_wen_ti::{FaceId, ItemIdx};

    #[test]
    fn a_reviewed_pair_never_authorizes_a_third_declaration_or_a_missing_collision() {
        let at = |n| At::new(FaceId([9; 32]), ItemIdx(n));
        let (a, b, c) = (at(0), at(1), at(2));
        let f = k::Digest([1; 32]);
        let g = k::Digest([2; 32]);
        let mut faces = Faces::from([(a, f), (b, f), (c, g)]);
        let pairs = BTreeMap::from([(b, a)]);
        assert!(unreviewed_groups(&faces, pairs.iter()).unwrap().is_empty());
        assert_eq!(
            unreviewed_groups(&faces, BTreeMap::new().iter()).unwrap(),
            vec![(f, vec![a, b])]
        );
        faces.insert(c, f);
        assert_eq!(
            unreviewed_groups(&faces, pairs.iter()).unwrap(),
            vec![(f, vec![a, b, c])]
        );
        faces.insert(b, g);
        assert!(unreviewed_groups(&faces, pairs.iter()).is_err());
        faces.remove(&b);
        assert!(unreviewed_groups(&faces, pairs.iter()).is_err());
    }
}
