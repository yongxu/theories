use super::erase::{Decl, Node, Reader, Source};
use super::*;
use crate::corpus::{is_prelude, primary_id, Corpus, Prelude};
use crate::translate::{decl_terms, kind_name};
use daoli_kernel_v2::{ConstId, DeclKindV2 as Kind, DeclV2, Env, Term};
use daoli_wen4_elab::{ast::TopDecl, elaborate_wen4_module_with_resolver, parse_module, ElabReport};
use std::{collections::BTreeSet, path::Path};

struct Kernel<'a>(&'a Env);

impl Kernel<'_> {
    fn owner(&self, id: ConstId) -> (ConstId, String) {
        match &self.0.get(id).unwrap().kind {
            Kind::Ctor(c) => (c.ind_id, format!("ctor-{}", c.ctor_idx)),
            Kind::Recursor(r) => (r.ind_id, "rec".into()),
            _ => (id, "item".into()),
        }
    }
}

impl<'a> Source for Kernel<'a> {
    type N = &'a Term;
    type K = ConstId;
    fn node(&self, t: &'a Term) -> Node<&'a Term, ConstId> {
        let lv = |l| level(&crate::translate::level(l).unwrap());
        match t {
            Term::Sort(l) => Node::Sort(lv(l)),
            Term::Var(i) => Node::Var(*i),
            Term::Const(id, ls) => {
                let (owner, sel) = self.owner(*id);
                Node::Ref(owner, sel, levels(ls.iter().map(lv)))
            }
            Term::Pi { dom, cod, .. } => Node::Pi(dom, cod),
            Term::App(f, a) => Node::App(f, a),
            Term::Lam { dom, body, .. } => Node::Other("lam".into(), vec![dom, body]),
            Term::Let { dom, val, body } => Node::Other("let".into(), vec![dom, val, body]),
            Term::Quote { meta_stratum, target_stratum, inner } => {
                Node::Other(format!("quote {meta_stratum} {target_stratum}"), vec![inner])
            }
        }
    }
    fn decl(&self, id: ConstId) -> Decl<&'a Term> {
        let d = self.0.get(id).unwrap();
        assert!(d.level_constraints.is_empty(), "constrained universe in family description");
        match &d.kind {
            Kind::Inductive(ind) => Decl::Family {
                levels: d.level_params,
                params: ind.num_params as usize,
                arity: &d.ty,
                constructors: ind.ctor_ids.iter().map(|c| &self.0.get(*c).unwrap().ty).collect(),
            },
            Kind::Def { val, .. } | Kind::Theorem { proof: val } => {
                Decl::Def { levels: d.level_params, kind: kind_name(d), ty: &d.ty, value: val }
            }
            _ => panic!("unsupported {} in a family description", kind_name(d)),
        }
    }
}

// Direct item edges only. Fold constructor/recursor references onto their
// family, count once per citing declaration and discard the family's own self.
fn referred_families(env: &Env, d: &DeclV2) -> BTreeSet<ConstId> {
    let mut ids = BTreeSet::new();
    let mut stack = decl_terms(env, d);
    match &d.kind {
        Kind::ExecDecl { exec_body } => stack.push(exec_body),
        Kind::PromotedExec { exec_body, val, rank_fn, descent_prop, descent_proof } => {
            stack.extend([exec_body, val, rank_fn, descent_prop, descent_proof])
        }
        Kind::StageOpen { from_stage, to_stage_ty, cert, .. } => {
            stack.extend([
                from_stage,
                to_stage_ty,
                &cert.proj_state,
                &cert.embed_state,
                &cert.section_prop,
                &cert.section_proof,
                &cert.gap_prop,
                &cert.gap_proof,
            ]);
            stack.extend(cert.gluing_prop.iter().chain(cert.gluing_proof.iter()));
        }
        Kind::AnalogyBridge { discarded_consts, .. } => ids.extend(discarded_consts),
        _ => (),
    }
    ids.extend(d.precond.refines_decl);
    while let Some(t) = stack.pop() {
        match t {
            Term::Sort(_) | Term::Var(_) => (),
            Term::Const(i, _) => {
                ids.insert(*i);
            }
            Term::Pi { dom, cod, .. } | Term::Lam { dom, body: cod, .. } => stack.extend([&**dom, &**cod]),
            Term::App(f, a) => stack.extend([&**f, &**a]),
            Term::Let { dom, val, body } => stack.extend([&**dom, &**val, &**body]),
            Term::Quote { inner, .. } => stack.push(inner),
        }
    }
    ids.into_iter()
        .filter_map(|i| {
            let target = match &env.get(i).unwrap().kind {
                Kind::Ctor(c) => c.ind_id,
                Kind::Recursor(r) => r.ind_id,
                Kind::Inductive(_) => i,
                _ => return None,
            };
            (target != d.id).then_some(target)
        })
        .collect()
}

// Names absent from ElabReport are recoverable from the parsed declaration
// that emitted each family. Check emission kind, arity and order at the join.
struct Surface {
    prefix: &'static str,
    name: Option<String>,
    ctors: Vec<String>,
}

fn surfaces(source: &str) -> Vec<Surface> {
    let mut out = Vec::new();
    for d in parse_module(source).unwrap() {
        match d {
            TopDecl::RecordCarrier { name, .. } => {
                out.push(Surface { prefix: "W4Rec_", name: Some(name), ctors: vec![] })
            }
            TopDecl::InductiveAdt { name, ctors } => out.push(Surface {
                prefix: "W4Adt_",
                name: Some(name),
                ctors: ctors.into_iter().map(|c| c.name).collect(),
            }),
            TopDecl::StageOpen { to_domain, .. } => {
                out.push(Surface { prefix: "W4StageUnit_", name: None, ctors: vec![] });
                out.push(Surface { prefix: "W4StageSigma_", name: Some(to_domain), ctors: vec![] });
            }
            _ => (),
        }
    }
    out
}

// Each slot is one primary declaration actually emitted by this module.
// A family slot holds its global inventory member number. Imported IDs can
// change between roots, so rebind slots in the loader's DFS order in each env.
type Slots = Vec<Option<usize>>;

struct Files<'a> {
    corpus: &'a Corpus,
    paths: BTreeMap<String, String>,
    prelude: BTreeMap<ConstId, usize>,
    own: BTreeMap<String, Slots>,
}

impl Files<'_> {
    fn add(&mut self, rel: &str, report: ElabReport, m: &mut Inventory) {
        let env = &report.env;
        let mut owners = self.prelude.clone();
        let mut ids = report.all_decls.iter().map(primary_id).filter(|i| !is_prelude(*i));
        for dep in &report.imported_modules {
            let path = self.paths[dep].clone();
            if !self.own.contains_key(&path) {
                let dep_report =
                    elaborate_wen4_module_with_resolver(&self.corpus.sources[&path], &self.corpus.resolver)
                        .unwrap();
                self.add(&path, dep_report, m);
            }
            for slot in &self.own[&path] {
                let id = ids.next().expect("import prefix too short");
                assert_eq!(slot.is_some(), matches!(env.get(id).unwrap().kind, Kind::Inductive(_)));
                if let Some(index) = slot {
                    owners.insert(id, *index);
                }
            }
        }
        let mut names = surfaces(&self.corpus.sources[rel]).into_iter();
        let mut slots = Vec::new();
        let mut reader = Reader::new(Kernel(env), &mut m.descriptions);
        for id in ids {
            let d = env.get(id).unwrap();
            let mut slot = None;
            if let Kind::Inductive(ind) = &d.kind {
                let src = names.next().expect("unmapped elaborator family");
                assert_eq!(d.name, format!("{}{id}", src.prefix), "{rel}");
                let mut aliases = vec![d.name.clone()];
                aliases.extend(src.name);
                let mut ctors: Vec<_> =
                    ind.ctor_ids.iter().map(|c| vec![env.get(*c).unwrap().name.clone()]).collect();
                if src.prefix == "W4Adt_" {
                    assert_eq!(ctors.len(), src.ctors.len());
                    for (c, alias) in ctors.iter_mut().zip(src.ctors) {
                        c.push(alias);
                    }
                }
                let index = m.members.len();
                slot = Some(index);
                owners.insert(id, index);
                m.members.push(Member {
                    library: "wen4",
                    source: format!("wen/{rel}"),
                    location: format!("const {id}"),
                    names: aliases,
                    ctors,
                    users: BTreeMap::new(),
                    shape: reader.key(id),
                });
            }
            for family in referred_families(env, d) {
                *m.members[owners[&family]].users.entry("wen4").or_default() += 1;
            }
            slots.push(slot);
        }
        assert!(names.next().is_none(), "missing source family in {rel}");
        m.files.insert(
            rel.into(),
            obj([
                ("own_items", J::N(slots.len() as u64)),
                ("own_families", J::N(slots.iter().flatten().count() as u64)),
            ]),
        );
        self.own.insert(rel.into(), slots);
    }
}

pub(super) fn collect(m: &mut Inventory) {
    let p = Prelude::install();
    let mut reader = Reader::new(Kernel(&p.env), &mut m.descriptions);
    let names = |id| {
        let mut v = vec![p.env.get(id).unwrap().name.clone()];
        v.extend(p.names.iter().filter(|(_, i)| **i == id).map(|(s, _)| s.clone()));
        v
    };
    let mut prelude = BTreeMap::new();
    for &id in &p.order {
        let d = p.env.get(id).unwrap();
        if let Kind::Inductive(ind) = &d.kind {
            prelude.insert(id, m.members.len());
            m.members.push(Member {
                library: "prelude",
                source: "wen/crates/daoli-wen4-elab/src/prelude.rs".into(),
                location: format!("const {id}"),
                names: names(id),
                ctors: ind.ctor_ids.iter().copied().map(names).collect(),
                users: BTreeMap::new(),
                shape: reader.key(id),
            });
        }
        for family in referred_families(&p.env, d) {
            *m.members[prelude[&family]].users.entry("prelude").or_default() += 1;
        }
    }
    let corpus = Corpus::load();
    let paths = corpus
        .sources
        .keys()
        .map(|r| (Path::new(r).file_stem().unwrap().to_str().unwrap().into(), r.clone()))
        .collect();
    let mut files = Files { corpus: &corpus, paths, prelude, own: BTreeMap::new() };
    for rel in corpus.sources.keys() {
        if files.own.contains_key(rel) {
            continue;
        }
        match corpus.elaborate(rel) {
            Some(Ok(report)) => files.add(rel, report, m),
            Some(Err(code)) => {
                m.files.insert(rel.clone(), obj([("error", text(code))]));
            }
            None => (),
        }
    }
}
