use super::render::{keep_levels, local, param, parameters, sort, universes, Graph, Render};
use super::{ident, Declaration, Export, ExportError, Face, Options, Result};
use daoli_wen_kernel::{
    Digest, Environment, Family, Field, Item, ItemKind, Node, TermId, Terms, Visibility, LAW,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

pub(super) fn generate(
    env: &Environment,
    faces: &BTreeMap<Digest, Face>,
    order: &[Digest],
    opt: &Options,
) -> Result<Export> {
    let graph = Graph::new(faces, order, env)?;
    let mut out = Export {
        source: format!("import Init\n\n-- Wen law {}\n", LAW.id().hex()),
        items: BTreeMap::new(),
        declarations: Vec::new(),
    };
    // All Wen binders are explicit, including unused premises. Preserve the
    // parameter/index split. The bootstrap option allows Sort-polymorphic
    // family headers through elaboration; Lean's kernel checks elimination.
    // Constructor injectivity theorems are outside the Wen selector interface
    // and can introduce extra axiom dependencies, so omit their generation.
    out.source.push_str(concat!(
        "set_option autoImplicit false\n",
        "set_option linter.unusedVariables false\n",
        "set_option inductive.autoPromoteIndices false\n",
        "set_option bootstrap.inductiveCheckResultingUniverse false\n",
        "set_option genInjectivity false\n",
        "noncomputable section\n\n",
    ));
    for &f in order {
        let face = &faces[&f];
        let item = face.chosen();
        let levels = parameters(item.universes)?;
        let r = Render {
            graph: &graph,
            needs: graph.selected_needs(f),
            levels: &levels,
        };
        let name = ident(&face.name)?;
        let public = graph.name(f);
        let us = universes(&levels)?;
        let binders = r.binders()?;
        let mut args = String::new();
        for i in 0..r.needs.len() {
            write!(args, " {}", param(i)).unwrap();
        }
        writeln!(
            out.source,
            "-- face {} root {}",
            f.hex(),
            face.selected.hex()
        )
        .unwrap();
        let (constructors, recursor) = match &item.kind {
            ItemKind::Family(fam) if fam.visibility == Visibility::Shown => {
                let ctors = (0..fam.constructors.len())
                    .map(|i| format!("{public}.c{i}"))
                    .collect();
                let rec = if graph.small.contains(&f) {
                    format!("WenElim.{name}.rec")
                } else {
                    format!("{public}.rec")
                };
                (ctors, Some(rec))
            }
            _ => (vec![], None),
        };
        out.items.insert(
            f,
            Declaration {
                root: face.selected,
                name: public.clone(),
                constructors,
                recursor,
                parameters: r.needs.to_vec(),
                references: item.referenced_faces(),
            },
        );
        // On a multi-root face the root token in the public declaration selects
        // an actual checked implementation. Changing only a comment would leave
        // Lean attesting the wrong witness.
        let private = face.roots.len() > 1
            || matches!(&item.kind,ItemKind::Family(fam) if fam.visibility==Visibility::Hidden);
        if private {
            out.source.push_str("namespace WenWitness\n");
            for (root, alt) in &face.roots {
                let id = format!("r_{}", root.hex());
                let r = Render {
                    needs: &graph.support[&(f, *root)],
                    ..r
                };
                let binders = r.binders()?;
                match &alt.kind {
                    ItemKind::Definition {
                        signature, body, ..
                    } => {
                        let ty = keep_levels(
                            r.term(&alt.terms, *signature, &[])?,
                            alt.universes,
                            &[&binders],
                        );
                        let body = r.term(&alt.terms, *body, &[])?;
                        writeln!(
                            out.source,
                            "private {} {id}{us}{binders} : {ty} := {body}",
                            keyword(alt)
                        )
                        .unwrap();
                    }
                    ItemKind::Family(fam) => {
                        family(&mut out, &r, alt, fam, &id, "WenWitness", true)?
                    }
                    ItemKind::Posit { .. } => unreachable!("posits have a fixed hidden part"),
                }
                out.declarations.push(format!("WenWitness.{id}"));
            }
            out.source.push_str("end WenWitness\n");
        }

        out.source.push_str("namespace WenGraph\n");
        let witness = format!("@_root_.WenWitness.r_{}{us}{args}", face.selected.hex());
        match &item.kind {
            ItemKind::Definition {
                signature, body, ..
            } => {
                let ty = keep_levels(
                    r.term(&item.terms, *signature, &[])?,
                    item.universes,
                    &[&binders],
                );
                let body = if private {
                    witness
                } else {
                    r.term(&item.terms, *body, &[])?
                };
                writeln!(
                    out.source,
                    "{} {name}{us}{binders} : {ty} := {body}",
                    keyword(item)
                )
                .unwrap();
            }
            ItemKind::Posit { signature, .. } => {
                let ty = keep_levels(
                    r.term(&item.terms, *signature, &[])?,
                    item.universes,
                    &[&binders],
                );
                writeln!(
                    out.source,
                    "def {name}{us}{binders} : {ty} := {}",
                    param(r.needs.len() - 1)
                )
                .unwrap();
            }
            ItemKind::Family(fam) if private => {
                let d = env.derived(&f).unwrap();
                let ty = keep_levels(
                    r.term(&d.terms, d.family_type, &[])?,
                    item.universes,
                    &[&binders],
                );
                writeln!(out.source, "opaque {name}{us}{binders} : {ty} := {witness}").unwrap();
                debug_assert_eq!(fam.visibility, Visibility::Hidden);
            }
            ItemKind::Family(fam) => family(&mut out, &r, item, fam, &name, "WenGraph", false)?,
        }
        out.declarations.push(public.clone());
        out.source.push_str("end WenGraph\n");
        if graph.small.contains(&f) {
            // Lean sometimes permits large elimination where Wen requires small
            // (e.g. an index determines a non-proof field). Ascribe the exact
            // Wen recursor type and let Lean infer the native motive universe.
            let d = env.derived(&f).unwrap();
            let ty = keep_levels(
                r.term(&d.terms, d.rec_type.unwrap(), &[])?,
                item.universes,
                &[&binders],
            );
            writeln!(out.source,"namespace WenElim.{name}\ndef rec{us}{binders} : {ty} := @_root_.{public}.rec{args}\nend WenElim.{name}").unwrap();
            out.declarations.push(format!("WenElim.{name}.rec"));
        }
        if let Some(fields) = opt.situations.get(&f) {
            situation(&mut out, &r, env, f, item, fields)?;
        }
        out.source.push('\n');
    }
    let units: BTreeSet<_> = opt.units.keys().chain(opt.unit_aliases.keys()).collect();
    for unit in units {
        let namespace = format!("WenUnit.{}", ident(unit)?);
        writeln!(out.source, "namespace {namespace}").unwrap();
        let mut members = opt.unit_aliases.get(unit).cloned().unwrap_or_default();
        for &f in opt.units.get(unit).into_iter().flatten() {
            let local = &faces[&f].name;
            if members
                .insert(local.clone(), f)
                .is_some_and(|prev| prev != f)
            {
                return Err(ExportError::Input(format!(
                    "duplicate Lean name {local:?} in unit {unit:?}"
                )));
            }
        }
        for (local, f) in members {
            let name = ident(&local)?;
            let decl = &out.items[&f];
            if local == faces[&f].name {
                writeln!(out.source, "export _root_.WenGraph ({name})").unwrap();
            } else {
                let us = universes(&parameters(faces[&f].chosen().universes)?)?;
                writeln!(out.source, "abbrev {name}{us} := @_root_.{}{us}", decl.name).unwrap();
                out.declarations.push(format!("{namespace}.{name}"));
            }
            if let Some(rec) = &decl.recursor {
                // Lean's export aliases a constant, not its subordinate names.
                // Make just the Wen selectors reachable through the unit.
                writeln!(out.source, "namespace {name}").unwrap();
                for ctor in &decl.constructors {
                    let (parent, leaf) = ctor.rsplit_once('.').unwrap();
                    writeln!(out.source, "export _root_.{parent} ({leaf})").unwrap();
                }
                let (parent, _) = rec.rsplit_once('.').unwrap();
                writeln!(out.source, "export _root_.{parent} (rec)\nend {name}").unwrap();
            }
        }
        writeln!(out.source, "end {namespace}").unwrap();
    }
    out.source.push_str("end\n");
    Ok(out)
}

fn keyword(item: &Item) -> &'static str {
    match item.kind {
        ItemKind::Definition {
            visibility: Visibility::Shown,
            ..
        } => "def",
        // Admission enforces SPEC §8.15: a hidden definition has a
        // discriminator iff its signature is not always a proposition.
        ItemKind::Definition {
            discriminator: None,
            ..
        } => "theorem",
        ItemKind::Definition { .. } => "opaque",
        _ => unreachable!(),
    }
}

fn domains(r: &Render, ts: &Terms, ids: &[TermId], ctx: &mut Vec<String>) -> Result<String> {
    let mut s = String::new();
    for &id in ids {
        let x = local(ctx.len());
        let ty = r.term(ts, id, ctx)?;
        write!(s, " ({x} : {ty})").unwrap();
        ctx.push(x);
    }
    Ok(s)
}

fn forall(binders: String, body: String) -> String {
    if binders.is_empty() {
        body
    } else {
        format!("(∀{binders}, {body})")
    }
}

fn family(
    out: &mut Export,
    r: &Render,
    item: &Item,
    fam: &Family,
    name: &str,
    ns: &str,
    private: bool,
) -> Result<()> {
    let ts = &item.terms;
    let mut params = Vec::new();
    let pars = domains(r, ts, &fam.params, &mut params)?;
    let inds = domains(r, ts, &fam.indices, &mut params.clone())?;
    let binders = r.binders()?;
    let result_sort = keep_levels(sort(&fam.sort)?, item.universes, &[&binders, &pars, &inds]);
    let ty = forall(inds, result_sort);
    writeln!(
        out.source,
        "{}inductive {name}{}{}{pars} : {ty} where",
        if private { "private " } else { "" },
        universes(r.levels)?,
        binders
    )
    .unwrap();
    let mut head = format!("@{name}");
    for i in 0..r.needs.len() {
        write!(head, " {}", param(i)).unwrap();
    }
    for p in &params {
        write!(head, " {p}").unwrap();
    }
    let result = |ids: &[TermId], ctx: &[String]| -> Result<String> {
        let mut s = head.clone();
        for &id in ids {
            write!(s, " {}", r.term(ts, id, ctx)?).unwrap();
        }
        Ok(format!("({s})"))
    };
    for (k, c) in fam.constructors.iter().enumerate() {
        let mut ctx = params.clone();
        let mut fields = String::new();
        for field in &c.fields {
            let ty = match field {
                Field::Ordinary(t) => r.term(ts, *t, &ctx)?,
                Field::Recursive { binders, indices } => {
                    let mut scope = ctx.clone();
                    let bs = domains(r, ts, binders, &mut scope)?;
                    forall(bs, result(indices, &scope)?)
                }
            };
            let x = local(ctx.len());
            write!(fields, " ({x} : {ty})").unwrap();
            ctx.push(x);
        }
        writeln!(
            out.source,
            "  | c{k}{fields} : {}",
            result(&c.indices, &ctx)?
        )
        .unwrap();
        out.declarations.push(format!("{ns}.{name}.c{k}"));
    }
    out.declarations.push(format!("{ns}.{name}.rec"));
    Ok(())
}

fn situation(
    out: &mut Export,
    r: &Render,
    env: &Environment,
    f: Digest,
    item: &Item,
    fields: &[String],
) -> Result<()> {
    let ItemKind::Definition { signature, .. } = item.kind else {
        return Err(ExportError::Input(
            "a situation needs a law definition".into(),
        ));
    };
    if keyword(item) == "opaque" {
        return Err(ExportError::Input(
            "an opaque data definition has no public computational equation".into(),
        ));
    }
    // These names are occupied by Lean's structure command. The generated
    // sizeOf helpers are numbered; reserve their prefix across field shapes.
    for field in fields {
        if matches!(
            field.as_str(),
            "mk" | "rec"
                | "recOn"
                | "casesOn"
                | "ctorIdx"
                | "noConfusion"
                | "noConfusionType"
                | "below"
                | "brecOn"
                | "ibelow"
                | "binductionOn"
        ) || field.starts_with("_sizeOf_")
        {
            return Err(ExportError::Input(format!(
                "situation field {field:?} conflicts with a Lean structure member"
            )));
        }
    }
    let names = fields
        .iter()
        .map(|s| ident(s))
        .collect::<Result<Vec<_>>>()?;
    if names.iter().collect::<BTreeSet<_>>().len() != names.len() {
        return Err(ExportError::Input("duplicate situation field".into()));
    }
    let mut sig = signature;
    let mut ts = &item.terms;
    let mut syntactic = 0;
    while let Node::Pi(_, b) = ts.get(sig) {
        syntactic += 1;
        sig = *b;
    }
    sig = signature;
    // The source can name a shown definition of a Pi type.
    let normalized;
    if fields.len() > syntactic {
        let mut refs = Terms::new();
        let law = refs.reference(f, daoli_wen_kernel::Selector::Item, r.levels.to_vec());
        normalized =
            env.type_of_closed(&refs, law, &mut daoli_wen_kernel::Fuel::new(10_000_000))?;
        ts = &normalized.0;
        sig = normalized.1;
    }
    let ns = format!("WenSituation.{}", ident(&r.graph.faces[&f].name)?);
    let us = universes(r.levels)?;
    let binders = r.binders()?;
    let args = (0..r.needs.len())
        .map(|i| format!(" {}", param(i)))
        .collect::<String>();
    let mut field_types = String::new();
    let mut domains = Vec::new();
    let mut locals = Vec::new();
    for name in &names {
        let Node::Pi(dom, cod) = ts.get(sig) else {
            return Err(ExportError::Input(
                "more situation fields than law binders".into(),
            ));
        };
        domains.push(*dom);
        writeln!(field_types, "  {name} : {}", r.term(ts, *dom, &locals)?).unwrap();
        locals.push(name.clone());
        sig = *cod;
    }
    let sort = keep_levels("Type _".into(), item.universes, &[&binders, &field_types]);
    writeln!(
        out.source,
        "namespace {ns}\nstructure Context{us}{binders} : {sort} where"
    )
    .unwrap();
    out.source.push_str(&field_types);
    // Native substitution sends the i-th free variable to the i-th projection.
    // The residual conclusion (and the lambda body, under any inner binders)
    // is rendered in that environment. The other side uses the public law.
    let fields: Vec<_> = names.iter().map(|n| format!("s.{n}")).collect();
    let conclusion = r.term(ts, sig, &fields)?;
    let mut applied = format!("@_root_.{}{us}{args}", r.graph.name(f));
    for arg in &fields {
        write!(applied, " {arg}").unwrap();
    }
    let s = format!("(s : @Context{us}{args})");
    writeln!(
        out.source,
        "def apply{us}{binders} {s} : {conclusion} := {applied}"
    )
    .unwrap();
    let face = &r.graph.faces[&f];
    let native = if face.roots.len() == 1 {
        specialized_path(r, item, &fields)?
    } else {
        // Each alternative specializes its own path. The public equation
        // selects the same witness as the public law, by the same root.
        let variables: Vec<_> = (0..fields.len()).map(local).collect();
        for (root, alt) in &face.roots {
            // Use this witness's own telescope. Context takes the selected
            // witness's posit instances, which may differ from this one's.
            let at = Render {
                needs: &r.graph.support[&(f, *root)],
                ..*r
            };
            let binders = at.binders()?;
            let mut premises = String::new();
            for (i, dom) in domains.iter().enumerate() {
                write!(
                    premises,
                    " ({} : {})",
                    local(i),
                    at.term(ts, *dom, &variables[..i])?
                )
                .unwrap();
            }
            let goal = at.term(ts, sig, &variables)?;
            let proof = specialized_path(&at, alt, &variables)?;
            let id = format!("sub_{}", root.hex());
            writeln!(
                out.source,
                "private theorem {id}{us}{binders}{premises} : {} := {proof}",
                keep_levels(goal, item.universes, &[&binders, &premises])
            )
            .unwrap();
            out.declarations.push(format!("{ns}.{id}"));
        }
        format!(
            "@sub_{}{us}{args} {}",
            face.selected.hex(),
            fields.join(" ")
        )
    };
    // For propositions the two type checks at the specialized conclusion carry
    // the evidence: Lean equates the proofs by proof irrelevance. For shown
    // data, rfl also checks the computed values.
    writeln!(out.source,"theorem commutes{us}{binders} {s} : ({native} : {conclusion}) = (@apply{us}{args} s) := rfl\nend {ns}").unwrap();
    for name in ["Context", "Context.mk", "Context.rec", "apply", "commutes"] {
        out.declarations.push(format!("{ns}.{name}"));
    }
    for name in names {
        out.declarations.push(format!("{ns}.Context.{name}"));
    }
    Ok(())
}

fn specialized_path(r: &Render, item: &Item, fields: &[String]) -> Result<String> {
    let ItemKind::Definition { body, .. } = item.kind else {
        unreachable!()
    };
    let mut path = body;
    for _ in fields {
        if let Node::Lam(_, b) = item.terms.get(path) {
            path = *b;
        } else {
            // The body is not eta-long (a bare constructor is one example).
            // Build the entire native application in the projection context
            // before translating; this also preserves Lean's explicit spine.
            let mut terms = item.terms.clone();
            path = body;
            for i in (0..fields.len()).rev() {
                let v = terms.var(i as u32);
                path = terms.app(path, v);
            }
            return r.term(&terms, path, fields);
        }
    }
    r.term(&item.terms, path, fields)
}
