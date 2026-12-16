//! Encode the committed unit's syntax. No comparison code calls this reader.
use super::{At, Faces};
use daoli_wen_kernel as k;
use daoli_wen_li::{Level, Xing};
use daoli_wen_ti::{Body, ItemMeta, Local, Zi};
use std::collections::{BTreeMap, BTreeSet};

fn level(l: &Level) -> k::Level {
    match l {
        Level::Zero => k::Level::Zero,
        Level::Param(i) => k::Level::Param((*i).into()),
        Level::Succ(a) => k::Level::succ(level(a)),
        Level::Max(a, b) => k::Level::max(level(a), level(b)),
        Level::IMax(a, b) => k::Level::imax(level(a), level(b)),
    }
}

struct Writer<'a> {
    unit: &'a Zi<Xing>,
    faces: &'a Faces,
    terms: k::Terms,
    locals: BTreeMap<Local, k::TermId>,
}

impl Writer<'_> {
    fn node(&self, at: Local) -> &Xing {
        &self.unit.nodes()[at.0 as usize]
    }

    fn term(&mut self, at: Local) -> Result<k::TermId, String> {
        if let Some(id) = self.locals.get(&at) {
            return Ok(*id);
        }
        let own = |item| At::new(self.unit.face_hash(), item);
        let ext = |import: daoli_wen_ti::ImportIdx| {
            let i = self.unit.imports()[import.0 as usize];
            At::new(i.face, i.item)
        };
        let reference = |key, selector, levels: &[Level]| {
            let face = self
                .faces
                .get(&key)
                .copied()
                .ok_or_else(|| format!("dependency unavailable: {key:?}"))?;
            Ok::<_, String>(k::Node::Ref {
                face,
                selector,
                levels: levels.iter().map(level).collect(),
            })
        };
        use k::Selector::{Ctor, Item, Rec};
        let n = match self.node(at).clone() {
            Xing::Sort(s) => k::Node::Sort(level(&s)),
            Xing::Var(i) => k::Node::Var(i.into()),
            Xing::ItemRef { item, levels } => reference(own(item), Item, &levels)?,
            Xing::ItemRec { item, levels } => reference(own(item), Rec, &levels)?,
            Xing::ItemCtor {
                item,
                ctor_idx,
                levels,
            } => reference(own(item), Ctor(ctor_idx.into()), &levels)?,
            Xing::Ext { import, levels } => reference(ext(import), Item, &levels)?,
            Xing::ExtRec { import, levels } => reference(ext(import), Rec, &levels)?,
            Xing::ExtCtor {
                import,
                ctor_idx,
                levels,
            } => reference(ext(import), Ctor(ctor_idx.into()), &levels)?,
            Xing::Pi { dom, cod } => k::Node::Pi(self.term(dom)?, self.term(cod)?),
            Xing::Lam { dom, body } => k::Node::Lam(self.term(dom)?, self.term(body)?),
            Xing::App { fun, arg } => k::Node::App(self.term(fun)?, self.term(arg)?),
            Xing::Let { ty, val, body } => k::Node::Let(self.term(ty)?, self.term(val)?, self.term(body)?),
            x => return Err(format!("not a law-v1 term: {x:?}")),
        };
        let id = self.terms.push(n);
        self.locals.insert(at, id);
        Ok(id)
    }

    fn terms(&mut self, locals: &[Local]) -> Result<Vec<k::TermId>, String> {
        locals.iter().map(|&l| self.term(l)).collect()
    }
    fn telescope(&self, mut root: Local) -> (Vec<Local>, Local) {
        let mut domains = Vec::new();
        while let Xing::Pi { dom, cod } = self.node(root) {
            domains.push(*dom);
            root = *cod;
        }
        (domains, root)
    }
    // In the admitted old format only a literal SelfInd may introduce recursion.
    // Recover the indices only after checking every parameter that will disappear.
    fn indices(
        &mut self,
        mut tail: Local,
        p: usize,
        m: usize,
        depth: usize,
    ) -> Result<Option<Vec<k::TermId>>, String> {
        let mut args = Vec::new();
        while let Xing::App { fun, arg } = self.node(tail) {
            args.push(*arg);
            tail = *fun;
        }
        if self.node(tail) != &Xing::SelfInd {
            return Ok(None);
        }
        args.reverse();
        if args.len() != p + m
            || args[..p]
                .iter()
                .enumerate()
                .any(|(i, l)| !matches!(self.node(*l), Xing::Var(v) if usize::from(*v)==depth-1-i))
        {
            return Err("nonuniform self application".into());
        }
        self.terms(&args[p..]).map(Some)
    }

    fn family(
        &mut self,
        p: usize,
        arity: Local,
        ctors: &[Local],
        visibility: k::Visibility,
        disc: k::Digest,
    ) -> Result<k::Family, String> {
        let (doms, tail) = self.telescope(arity);
        let Xing::Sort(sort) = self.node(tail) else {
            return Err("family arity requires reduction to expose its telescope".into());
        };
        let sort = level(sort);
        let m = doms.len().checked_sub(p).ok_or("arity has too few parameters")?;
        let params = self.terms(&doms[..p])?;
        let indices = self.terms(&doms[p..])?;
        let mut constructors = Vec::new();
        for &ct in ctors {
            let (args, tail) = self.telescope(ct);
            let mut fields = Vec::new();
            for (i, &dom) in args
                .get(p..)
                .ok_or("missing constructor parameters")?
                .iter()
                .enumerate()
            {
                let (binders, result) = self.telescope(dom);
                let field = match self.indices(result, p, m, p + i + binders.len())? {
                    Some(indices) => k::Field::Recursive {
                        binders: self.terms(&binders)?,
                        indices,
                    },
                    None => k::Field::Ordinary(self.term(dom)?),
                };
                fields.push(field);
            }
            constructors.push(k::Constructor {
                fields,
                indices: self
                    .indices(tail, p, m, args.len())?
                    .ok_or("constructor does not return the family")?,
            });
        }
        Ok(k::Family {
            params,
            indices,
            sort,
            constructors,
            visibility,
            discriminator: Some(disc),
        })
    }
}

pub(super) fn item(
    unit: &Zi<Xing>,
    meta: &ItemMeta,
    pinned_text: Option<&str>,
    faces: &Faces,
    supports: &BTreeMap<k::Digest, BTreeSet<k::Digest>>,
) -> Result<k::Item, String> {
    let mut w = Writer {
        unit,
        faces,
        terms: k::Terms::new(),
        locals: BTreeMap::new(),
    };
    let disc = pinned_text.map(k::law::disc_from_text);
    let kind = match meta.body {
        Body::Posited => {
            let label = match meta.wall.bits() {
                1 => k::Label::Yan,
                2 => k::Label::Yuan,
                4 => k::Label::Wen,
                _ => return Err("posit requires one label".into()),
            };
            k::ItemKind::Posit {
                label,
                identifier: disc.ok_or("posit requires a pinned identifier")?,
                signature: w.term(meta.sig)?,
            }
        }
        Body::Shown(l) | Body::Hidden(l) => {
            let vis = if matches!(meta.body, Body::Hidden(_)) {
                k::Visibility::Hidden
            } else {
                k::Visibility::Shown
            };
            match &unit.nodes()[l.0 as usize] {
                Xing::Ind {
                    num_params,
                    arity,
                    ctor_tys,
                    ..
                } => k::ItemKind::Family(w.family(
                    (*num_params).into(),
                    *arity,
                    ctor_tys,
                    vis,
                    disc.ok_or("family requires a pinned discriminator")?,
                )?),
                _ => k::ItemKind::Definition {
                    visibility: vis,
                    signature: w.term(meta.sig)?,
                    body: w.term(l)?,
                    discriminator: disc,
                },
            }
        }
    };
    let mut item = k::Item {
        universes: meta.univ_params.into(),
        terms: w.terms,
        kind,
        posits: vec![],
    };
    let mut posits = BTreeSet::new();
    for face in item.referenced_faces() {
        posits.extend(
            supports
                .get(&face)
                .ok_or_else(|| format!("unknown dependency {face:?}"))?,
        );
    }
    item.posits = posits.into_iter().collect();
    Ok(item)
}
