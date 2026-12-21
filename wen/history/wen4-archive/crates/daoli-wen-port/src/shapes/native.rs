use super::erase::{Decl, Node, Reader, Source};
use super::*;
use crate::corpus::wen_dir;
use daoli_wen_li::{WenLiLaw, Xing};
use daoli_wen_skin::{admit_source, DualName, Skin, SkinSideTable};
use daoli_wen_ti::{Body, FaceId, Fuel, ItemIdx, ItemMeta, Local, Node as _, Role, Store, Zi};
use std::{collections::BTreeSet, fs};

type Key = (FaceId, ItemIdx);
struct Native<'a>(&'a Store<Xing, WenLiLaw>);

fn value(meta: &ItemMeta) -> Option<Local> {
    match meta.body {
        Body::Shown(l) | Body::Hidden(l) => Some(l),
        Body::Posited => None,
    }
}

fn kind(zi: &Zi<Xing>, m: &ItemMeta) -> &'static str {
    match value(m).map(|l| &zi.nodes()[l.0 as usize]) {
        Some(Xing::Ind { .. }) => "inductive",
        None => "posit",
        _ => match (m.role, m.body) {
            (Role::Lv, Body::Hidden(_)) => "theorem",
            (_, Body::Hidden(_)) => "opaque-def",
            _ => "def",
        },
    }
}

impl Source for Native<'_> {
    type N = (FaceId, Local);
    type K = Key;
    fn node(&self, (face, local): Self::N) -> Node<Self::N, Key> {
        let zi = self.0.get(face).unwrap();
        let n = |l: &Local| (face, *l);
        let ext = |i: &daoli_wen_ti::ImportIdx| {
            let imp = zi.imports()[i.0 as usize];
            (imp.face, imp.item)
        };
        let reference = |k, sel, ls: &[Level]| Node::Ref(k, sel, levels(ls.iter().map(level)));
        match &zi.nodes()[local.0 as usize] {
            Xing::Sort(l) => Node::Sort(level(l)),
            Xing::Var(i) => Node::Var((*i).into()),
            Xing::ItemRef { item, levels } => reference((face, *item), "item".into(), levels),
            Xing::Ext { import, levels } => reference(ext(import), "item".into(), levels),
            Xing::ItemCtor { item, ctor_idx, levels } => {
                reference((face, *item), format!("ctor-{ctor_idx}"), levels)
            }
            Xing::ExtCtor { import, ctor_idx, levels } => {
                reference(ext(import), format!("ctor-{ctor_idx}"), levels)
            }
            Xing::ItemRec { item, levels } => reference((face, *item), "rec".into(), levels),
            Xing::ExtRec { import, levels } => reference(ext(import), "rec".into(), levels),
            Xing::Pi { dom, cod } => Node::Pi(n(dom), n(cod)),
            Xing::App { fun, arg } => Node::App(n(fun), n(arg)),
            Xing::Lam { dom, body } => Node::Other("lam".into(), vec![n(dom), n(body)]),
            Xing::Let { ty, val, body } => Node::Other("let".into(), vec![n(ty), n(val), n(body)]),
            Xing::Fix { ty, body } => Node::Other("fix".into(), vec![n(ty), n(body)]),
            Xing::SelfInd => Node::SelfInd,
            Xing::Ind { .. } => panic!("nested inductive"),
        }
    }

    fn decl(&self, (face, item): Key) -> Decl<Self::N> {
        let zi = self.0.get(face).unwrap();
        let m = &zi.items()[item.0 as usize];
        let body = value(m).expect("posit in a family description requires a discriminator");
        let levels = m.univ_params.into();
        match &zi.nodes()[body.0 as usize] {
            Xing::Ind { num_params, arity, ctor_tys, .. } => Decl::Family {
                levels,
                params: (*num_params).into(),
                arity: (face, *arity),
                constructors: ctor_tys.iter().map(|&l| (face, l)).collect(),
            },
            _ => Decl::Def { levels, kind: kind(zi, m), ty: (face, m.sig), value: (face, body) },
        }
    }
}

fn uses(zi: &Zi<Xing>, meta: &ItemMeta) -> BTreeSet<Key> {
    let mut seen = BTreeSet::new();
    let mut items = BTreeSet::new();
    let mut stack = vec![meta.sig];
    stack.extend(value(meta));
    while let Some(l) = stack.pop() {
        if !seen.insert(l) {
            continue;
        }
        let node = &zi.nodes()[l.0 as usize];
        node.visit_locals(&mut |x| stack.push(x));
        node.visit_items(&mut |i| {
            items.insert((zi.face_hash(), i));
        });
        node.visit_imports(&mut |i| {
            let imp = zi.imports()[i.0 as usize];
            items.insert((imp.face, imp.item));
        });
    }
    items
}

fn names(n: &DualName) -> Vec<String> {
    vec![n.zh.clone(), n.en.clone()]
}

pub(super) fn collect(m: &mut Inventory) {
    let dir = wen_dir().join("wen-native");
    let mut files: Vec<_> = fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == "wenz"))
        .collect();
    files.sort();
    let mut store = Store::new(WenLiLaw);
    let mut table = SkinSideTable::new();
    let mut sources = BTreeMap::new();
    for path in files {
        let start = table.len();
        admit_source(
            &mut store,
            &mut table,
            &fs::read_to_string(&path).unwrap(),
            Skin::Zh,
            &mut Fuel::new(u64::MAX),
        )
        .unwrap_or_else(|e| panic!("{}: {e:?}", path.display()));
        for unit in &table.units()[start..] {
            sources
                .insert(unit.face, format!("wen/wen-native/{}", path.file_name().unwrap().to_str().unwrap()));
        }
    }
    let mut counts = BTreeMap::<Key, usize>::new();
    let mut reader = Reader::new(Native(&store), &mut m.descriptions);
    for unit in table.units() {
        let zi = store.get(unit.face).unwrap();
        assert_eq!(zi.root(), unit.root);
        assert_eq!(zi.items().len(), unit.items.len());
        for (i, (meta, ns)) in zi.items().iter().zip(&unit.items).enumerate() {
            for target in uses(zi, meta) {
                *counts.entry(target).or_default() += 1;
            }
            let k = kind(zi, meta);
            let mut row = obj([
                ("unit", text(&unit.id)),
                ("face", text(hex(&unit.face.0))),
                ("root", text(hex(&unit.root.0))),
                ("law", text(hex(&zi.law_id().0))),
                ("item_index", J::N(i as u64)),
                ("kind", text(k)),
                ("names", strings(&names(&ns.name))),
                ("wall", J::N(meta.wall.bits().into())),
            ]);
            if k == "inductive" {
                let shape = reader.key((unit.face, ItemIdx(i as u16)));
                m.members.push(Member {
                    library: "native",
                    source: sources[&unit.face].clone(),
                    location: format!("{}[{i}]", unit.id),
                    names: names(&ns.name),
                    ctors: ns.ctors.iter().map(|c| names(&c.name)).collect(),
                    users: BTreeMap::new(),
                    shape: shape.clone(),
                });
                row.set("family_group", text(shape));
            }
            m.rows.push(row);
        }
    }
    for member in &mut m.members {
        member.users.insert(
            "native",
            counts.get(&table.item_by_name(&member.names[0]).unwrap()).copied().unwrap_or(0),
        );
    }
}
