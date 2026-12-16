//! Independent reader. Old terms go through Dong's resolving, hash-consed desk
//! and wen-li's probes. New terms come from decoding the candidate bytes and
//! the kernel's derived constants. Neither path calls the converter.
use super::{iota, s, At, Faces};
use crate::util::J;
use daoli_wen_dong::{ask, Pool, Shape, Tm, WenStore};
use daoli_wen_kernel as k;
use daoli_wen_li::{Level, Xing};
use daoli_wen_ti::{Body, Fuel, Role, Wall};
use std::collections::{BTreeMap, BTreeSet};

fn read_level(l: &Level) -> k::Level {
    use k::Level as K;
    match l {
        Level::Param(i) => K::Param(u32::from(*i)),
        Level::Succ(a) => K::succ(read_level(a)),
        Level::Zero => K::Zero,
        Level::IMax(a, b) => K::imax(read_level(a), read_level(b)),
        Level::Max(a, b) => K::max(read_level(a), read_level(b)),
    }
}

/// Read one resolved old pool term, renaming only constants (never binders).
pub(super) fn read(pool: &Pool, root: Tm, faces: &Faces) -> Result<(k::Terms, k::TermId), String> {
    let mut terms = k::Terms::new();
    let mut ids = BTreeMap::new();
    let mut pending = vec![root];
    while let Some(t) = pending.pop() {
        if ids.contains_key(&t.index()) {
            continue;
        }
        let children = pool.children(t);
        if children.iter().any(|(c, _)| !ids.contains_key(&c.index())) {
            pending.push(t);
            pending.extend(children.into_iter().map(|(c, _)| c));
            continue;
        }
        let id = |c: Tm| ids[&c.index()];
        let reference = |at: &At, selector, ls: &[Level]| {
            Ok::<_, String>(k::Node::Ref {
                face: *faces
                    .get(at)
                    .ok_or_else(|| format!("missing old reference {at:?}"))?,
                selector,
                levels: ls.iter().map(read_level).collect(),
            })
        };
        let node = match pool.shape(t) {
            Shape::Const { at, levels } => reference(&at, k::Selector::Item, levels)?,
            Shape::Ctor { at, ctor, levels } => reference(&at, k::Selector::Ctor(ctor.into()), levels)?,
            Shape::Rec { at, levels } => reference(&at, k::Selector::Rec, levels)?,
            Shape::Sort(l) => k::Node::Sort(read_level(l)),
            Shape::Var(n) => k::Node::Var(n.into()),
            Shape::Pi { dom, cod } => k::Node::Pi(id(dom), id(cod)),
            Shape::Lam { dom, body } => k::Node::Lam(id(dom), id(body)),
            Shape::App { fun, arg } => k::Node::App(id(fun), id(arg)),
            Shape::Let { ty, val, body } => k::Node::Let(id(ty), id(val), id(body)),
            Shape::Fix { .. } => return Err("old term contains Fix".into()),
        };
        ids.insert(t.index(), terms.push(node));
    }
    Ok((terms, ids[&root.index()]))
}

pub(super) fn same(
    pool: &Pool,
    old: Tm,
    faces: &Faces,
    arena: &k::Terms,
    new: k::TermId,
) -> Result<(), String> {
    let (terms, root) = read(pool, old, faces)?;
    if k::same_term(&terms, root, arena, new) {
        Ok(())
    } else {
        Err(format!(
            "old {} / new {}",
            k::show_term(&terms, root),
            k::show_term(arena, new)
        ))
    }
}

struct Aspects {
    fields: J,
    equal: bool,
}
impl Aspects {
    fn new() -> Self {
        Self {
            fields: J::obj(),
            equal: true,
        }
    }
    fn record(&mut self, key: &str, result: Result<(), String>) {
        self.equal &= result.is_ok();
        self.fields
            .set(key, s(result.err().unwrap_or_else(|| "equal".into())));
    }
    fn check(&mut self, key: &str, yes: bool) {
        self.record(key, yes.then_some(()).ok_or_else(|| "different".into()));
    }
}

/// Read the labels from the admitted posit records selected by the new support set.
fn recorded_wall(env: &k::Environment, item: &k::Item) -> Result<Wall, String> {
    let wall = |label| match label {
        k::Label::Yan => Wall::YAN,
        k::Label::Yuan => Wall::YUAN,
        k::Label::Wen => Wall::WEN,
    };
    let mut joined = match item.kind {
        k::ItemKind::Posit { label, .. } => wall(label),
        _ => Wall::LI,
    };
    for face in &item.posits {
        // A posit's label is public and the same under any admitted root.
        let record = env
            .roots(face)
            .and_then(|roots| env.bytes_of(face, roots.first()?));
        let (public, hidden) = record.ok_or_else(|| format!("missing stored posit {face:?}"))?;
        let posit = k::decode(&public, &hidden, &env.limits()).map_err(|e| e.to_string())?;
        let k::ItemKind::Posit { label, .. } = posit.kind else {
            return Err(format!("support member {face:?} is not a posit"));
        };
        joined = joined.join(wall(label));
    }
    Ok(joined)
}

pub(super) fn item(
    store: &WenStore,
    env: &k::Environment,
    faces: &Faces,
    at: At,
    pinned_text: Option<&str>,
    item: &k::Item,
    support: &BTreeSet<At>,
    accepted: bool,
) -> (J, bool) {
    let zi = store.get(at.face).unwrap();
    let meta = &zi.items()[usize::from(at.item.0)];
    let mut pool = Pool::new();
    let mut a = Aspects::new();
    a.check("universes", item.universes == u32::from(meta.univ_params));
    let visibility = match meta.body {
        Body::Posited => None,
        Body::Shown(_) => Some(k::Visibility::Shown),
        Body::Hidden(_) => Some(k::Visibility::Hidden),
    };
    a.check("visibility", item.visibility() == visibility);
    let expected: Option<BTreeSet<_>> = support.iter().map(|at| faces.get(at).copied()).collect();
    a.check(
        "posit_set",
        expected
            .as_ref()
            .is_some_and(|v| v.iter().copied().eq(item.posits.iter().copied()))
            && (!accepted || env.posit_set(&faces[&at]) == Some(item.posits.as_slice())),
    );
    a.record(
        "wall",
        recorded_wall(env, item).and_then(|wall| {
            if wall == meta.wall {
                Ok(())
            } else {
                Err(format!(
                    "old wall {} / new wall {}",
                    meta.wall.bits(),
                    wall.bits()
                ))
            }
        }),
    );
    let disc = pinned_text.map(|text| {
        let mut bytes = k::law::D_DISC.to_vec();
        bytes.extend_from_slice(text.as_bytes());
        k::Digest::of(&bytes)
    });
    let old_body = match meta.body {
        Body::Shown(l) | Body::Hidden(l) => Some(l),
        Body::Posited => None,
    };
    let family = old_body.and_then(|l| match &zi.nodes()[l.0 as usize] {
        Xing::Ind {
            num_params,
            arity,
            ctor_tys,
            ..
        } => Some((usize::from(*num_params), *arity, ctor_tys.len())),
        _ => None,
    });
    let mut raw = |l, arena: &k::Terms, root| {
        let t = pool.graft_zi(zi, l).map_err(|e| e.to_string())?;
        same(&pool, t, faces, arena, root)
    };
    match &item.kind {
        k::ItemKind::Definition {
            signature,
            body,
            discriminator,
            ..
        } => {
            a.check("kind", old_body.is_some() && family.is_none());
            a.record("statement", raw(meta.sig, &item.terms, *signature));
            if let Some(l) = old_body {
                a.record("body", raw(l, &item.terms, *body));
            }
            // On hidden definitions the kernel checks precisely this proposition/data distinction.
            a.check(
                "discriminator",
                *discriminator == disc
                    && disc.is_some() == (visibility == Some(k::Visibility::Hidden) && meta.role != Role::Lv),
            );
        }
        k::ItemKind::Posit {
            signature,
            identifier,
            label,
        } => {
            a.check("kind", old_body.is_none());
            a.record("statement", raw(meta.sig, &item.terms, *signature));
            a.check("discriminator", Some(*identifier) == disc);
            a.check(
                "label",
                matches!(
                    (meta.wall.bits(), label),
                    (1, k::Label::Yan) | (2, k::Label::Yuan) | (4, k::Label::Wen)
                ),
            );
        }
        k::ItemKind::Family(f) => {
            a.check("kind", family.is_some());
            a.check("discriminator", disc.is_some() && f.discriminator == disc);
            let Some((p, mut arity, n)) = family else {
                return (a.fields, false);
            };
            if !accepted {
                a.record("derived", Err("unavailable: family not admitted".into()));
                return (a.fields, false);
            }
            let d = env
                .derived(&faces[&at])
                .expect("admitted family has derived constants");
            while let Xing::Pi { cod, .. } = zi.nodes()[arity.0 as usize] {
                arity = cod;
            }
            a.fields.set(
                "arity_telescope",
                s(if matches!(zi.nodes()[arity.0 as usize], Xing::Sort(_)) {
                    "literal"
                } else {
                    "reduced"
                }),
            );
            a.record("statement", raw(meta.sig, &d.terms, d.family_type));
            a.check("parameter_count", f.params.len() == p);
            a.check("constructor_count", d.ctor_types.len() == n);
            let mut fuel = Fuel::new(u64::MAX);
            let own_levels: Vec<_> = (0..u16::from(meta.univ_params)).map(Level::Param).collect();
            let rec_levels: Vec<_> = (0..d.rec_universes as u16).map(Level::Param).collect();
            let rec = pool.rec(at, &rec_levels);
            let rt = ask::type_of_closed(store.view(), &mut pool, rec, &mut fuel).map_err(|e| e.to_string());
            a.record(
                "recursor",
                rt.as_ref()
                    .map_err(Clone::clone)
                    .and_then(|rt| same(&pool, *rt, faces, &d.terms, d.rec_type.ok_or("missing recursor")?)),
            );
            let mut constructors = Vec::new();
            for c in 0..n {
                let mut aspects = Aspects::new();
                let ctor = pool.ctor(at, c as u16, &own_levels);
                let ct =
                    ask::type_of_closed(store.view(), &mut pool, ctor, &mut fuel).map_err(|e| e.to_string());
                aspects.record(
                    "type",
                    ct.as_ref().map_err(Clone::clone).and_then(|ct| {
                        same(
                            &pool,
                            *ct,
                            faces,
                            &d.terms,
                            *d.ctor_types.get(c).ok_or("missing constructor")?,
                        )
                    }),
                );
                let step = || {
                    let test = iota::Case {
                        at,
                        ctor: c,
                        params: p,
                        constructors: n,
                        family_universes: own_levels.len(),
                        rec_levels: &rec_levels,
                        rec_type: rt.clone()?,
                        ctor_type: ct?,
                    };
                    test.compare(store, env, &mut pool, faces)
                };
                aspects.record("iota", step());
                a.equal &= aspects.equal;
                constructors.push(aspects.fields);
            }
            a.fields.set("constructors", J::Arr(constructors));
        }
    }
    (a.fields, a.equal)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_wall_joins_referenced_labels_and_the_posits_own_label() {
        let mut env = k::Environment::new();
        let mut terms = k::Terms::new();
        let signature = terms.push(k::Node::Sort(k::Level::Zero));
        let posit = |label: k::Label| k::Item {
            universes: 0,
            terms: terms.clone(),
            kind: k::ItemKind::Posit {
                label,
                identifier: k::Digest::of(&[label.byte()]),
                signature,
            },
            posits: vec![],
        };
        let mut candidate = posit(k::Label::Wen);
        assert_eq!(recorded_wall(&env, &candidate).unwrap(), Wall::WEN);
        for label in [k::Label::Yan, k::Label::Yuan] {
            let (public, hidden) = posit(label).encode().unwrap();
            let v = env.admit(&public, &hidden, &mut k::Fuel::new(u64::MAX));
            assert_eq!(v.result, Ok(()));
            candidate.posits.push(v.face);
        }
        assert_eq!(
            recorded_wall(&env, &candidate).unwrap(),
            Wall::YAN.join(Wall::YUAN).join(Wall::WEN)
        );
        candidate.posits.push(k::Digest::of(b"absent"));
        assert!(recorded_wall(&env, &candidate).is_err());
    }
}
