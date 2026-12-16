//! Translation of the seven terms. The free de Bruijn context can hold field
//! projections as well as variables: substituting projections under a binder
//! then printing is capture-avoiding by construction.
use super::{ident, ExportError, Face, PositParameter, Result};
use daoli_wen_kernel::level::level_eq;
use daoli_wen_kernel::{Digest, Fuel, ItemKind, Level, Node, Selector, TermId, Terms};
use std::collections::BTreeMap;

// Implementation limit on expanding a shared term/level into Lean source.
const TEXT_LIMIT: usize = 32 << 20;

pub(super) fn parameters(n: u32) -> Result<Vec<Level>> {
    if n as u64 * 16 > TEXT_LIMIT as u64 {
        return Err(ExportError::Unsupported(
            "universe list exceeds Lean source size limit".into(),
        ));
    }
    Ok((0..n).map(Level::Param).collect())
}

fn level_text(level: &Level) -> Result<String> {
    enum Part<'a> {
        Visit(&'a Level),
        Text(&'static str),
    }
    use Part::*;
    let mut todo = vec![Visit(level)];
    let mut out = String::new();
    while let Some(part) = todo.pop() {
        match part {
            Text(s) => out.push_str(s),
            Visit(l) => match l {
                Level::Zero => out.push('0'),
                Level::Param(i) => out.push_str(&format!("u{i}")),
                Level::Succ(a) => {
                    out.push('(');
                    todo.extend([Text(" + 1)"), Visit(a)]);
                }
                Level::Max(a, b) | Level::IMax(a, b) => {
                    out.push_str(if matches!(l, Level::Max(..)) {
                        "(max "
                    } else {
                        "(imax "
                    });
                    todo.extend([Text(")"), Visit(b), Text(" "), Visit(a)]);
                }
            },
        }
        if out.len() > TEXT_LIMIT {
            return Err(ExportError::Unsupported(
                "level exceeds Lean source size limit".into(),
            ));
        }
    }
    Ok(out)
}

pub(super) fn universes(levels: &[Level]) -> Result<String> {
    if levels.is_empty() {
        return Ok(String::new());
    }
    Ok(format!(
        ".{{{}}}",
        levels
            .iter()
            .map(level_text)
            .collect::<Result<Vec<_>>>()?
            .join(", ")
    ))
}

pub(super) fn sort(l: &Level) -> Result<String> {
    Ok(format!("(Sort {})", level_text(l)?))
}

// Lean rejects an explicitly declared but unused universe. A type-level let
// mentions each level without changing conversion or adding a term parameter.
pub(super) fn keep_levels(ty: String, n: u32, telescope: &[&str]) -> String {
    if n == 0 {
        return ty;
    }
    // Inspect the actual printed type, including instantiated posit binders.
    // All source-provided names and de Bruijn locals are quoted components;
    // only unquoted tokens of the form uN denote our universe parameters.
    let mut used = vec![false; n as usize];
    for text in telescope
        .iter()
        .copied()
        .chain(std::iter::once(ty.as_str()))
    {
        for unquoted in text.split(['«', '»']).step_by(2) {
            for token in unquoted.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
                if let Some(i) = token
                    .strip_prefix('u')
                    .and_then(|s| s.parse::<usize>().ok())
                {
                    if let Some(flag) = used.get_mut(i) {
                        *flag = true;
                    }
                }
            }
        }
    }
    if used.iter().all(|u| *u) {
        return ty;
    }
    let mut s = String::from("(");
    for (i, used) in used.iter().enumerate() {
        if !used {
            s.push_str(&format!("let _ := Sort u{i}; "));
        }
    }
    s.push_str(&ty);
    s.push(')');
    s
}

fn instantiate(levels: &[Level], args: &[Level]) -> Result<Vec<Level>> {
    let mut fuel = Fuel::new(TEXT_LIMIT as u64);
    levels
        .iter()
        .map(|l| l.instantiate(args, &mut fuel).map_err(ExportError::from))
        .collect()
}

impl PositParameter {
    fn at(&self, args: &[Level]) -> Result<Self> {
        Ok(Self {
            face: self.face,
            levels: instantiate(&self.levels, args)?,
        })
    }
}

fn position(needs: &[PositParameter], key: &PositParameter) -> Result<Option<usize>> {
    for (i, n) in needs.iter().enumerate().filter(|(_, n)| n.face == key.face) {
        let mut same = true;
        for (a, b) in n.levels.iter().zip(&key.levels) {
            if !level_eq(a, b, &mut Fuel::new(TEXT_LIMIT as u64))? {
                same = false;
                break;
            }
        }
        if same {
            return Ok(Some(i));
        }
    }
    Ok(None)
}

pub(super) struct Graph<'a> {
    pub faces: &'a BTreeMap<Digest, Face>,
    pub support: BTreeMap<(Digest, Digest), Vec<PositParameter>>,
    pub small: std::collections::BTreeSet<Digest>,
}

impl<'a> Graph<'a> {
    pub fn new(
        faces: &'a BTreeMap<Digest, Face>,
        order: &[Digest],
        env: &daoli_wen_kernel::Environment,
    ) -> Result<Self> {
        let mut g = Self {
            faces,
            support: BTreeMap::new(),
            small: Default::default(),
        };
        for &f in order {
            let face = &faces[&f];
            for (&root, item) in &face.roots {
                let mut needs = Vec::new();
                // Decoded canonical arenas contain exactly the reachable nodes.
                for node in item.terms.nodes() {
                    if let Node::Ref {
                        face: d,
                        selector,
                        levels,
                    } = node
                    {
                        let args = g.family_levels(*d, *selector, levels);
                        for n in g.selected_needs(*d) {
                            let key = n.at(args)?;
                            if position(&needs, &key)?.is_none() {
                                needs.push(key);
                            }
                        }
                    }
                }
                // If Q depends on P, S(Q) strictly contains S(P). This
                // dependency order is independent of unrelated supplied roots.
                needs.sort_by_key(|n| (faces[&n.face].chosen().posits.len(), n.face));
                if matches!(item.kind, ItemKind::Posit { .. }) {
                    needs.push(PositParameter {
                        face: f,
                        levels: parameters(item.universes)?,
                    });
                }
                g.support.insert((f, root), needs);
            }
            let item = face.chosen();
            let shown_family = matches!(&item.kind, ItemKind::Family(fam) if fam.visibility == daoli_wen_kernel::Visibility::Shown);
            if shown_family && !env.derived(&f).unwrap().large {
                g.small.insert(f);
            }
        }
        Ok(g)
    }

    pub fn selected_needs(&self, face: Digest) -> &[PositParameter] {
        &self.support[&(face, self.faces[&face].selected)]
    }

    // Large recursors prepend a motive universe. Posits live at the family's levels.
    fn family_levels<'b>(&self, f: Digest, sel: Selector, levels: &'b [Level]) -> &'b [Level] {
        if sel == Selector::Rec && !self.small.contains(&f) {
            &levels[1..]
        } else {
            levels
        }
    }

    pub fn name(&self, f: Digest) -> String {
        format!("WenGraph.{}", ident(&self.faces[&f].name).unwrap())
    }
}

pub(super) fn param(i: usize) -> String {
    format!("«p#{i}»")
}
pub(super) fn local(i: usize) -> String {
    format!("«x#{i}»")
}

pub(super) struct Render<'a, 'g> {
    pub graph: &'a Graph<'g>,
    pub needs: &'a [PositParameter],
    pub levels: &'a [Level],
}

impl Render<'_, '_> {
    pub fn binders(&self) -> Result<String> {
        let mut text = String::new();
        for (i, need) in self.needs.iter().enumerate() {
            let item = self.graph.faces[&need.face].chosen();
            let ItemKind::Posit { signature, .. } = item.kind else {
                unreachable!()
            };
            let at = Render {
                levels: &need.levels,
                ..*self
            };
            let ty = at.term(&item.terms, signature, &[])?;
            text.push_str(&format!(" ({} : {ty})", param(i)));
        }
        Ok(text)
    }

    fn reference(&self, f: Digest, selector: Selector, written: &[Level]) -> Result<String> {
        let levels = instantiate(written, self.levels)?;
        let args = self.graph.family_levels(f, selector, &levels);
        let base = self.graph.name(f);
        let name = match selector {
            Selector::Item => base,
            Selector::Ctor(i) => format!("{base}.c{i}"),
            Selector::Rec if self.graph.small.contains(&f) => {
                format!("WenElim.{}.rec", ident(&self.graph.faces[&f].name)?)
            }
            Selector::Rec => format!("{base}.rec"),
        };
        let mut text = format!("@_root_.{name}{}", universes(&levels)?);
        for req in self.graph.selected_needs(f) {
            let key = req.at(args)?;
            let i = position(self.needs, &key)?.ok_or_else(|| {
                ExportError::Input(format!("missing abstracted posit {:?}", key.face))
            })?;
            if matches!(self.graph.faces[&f].chosen().kind, ItemKind::Posit { .. }) && req.face == f
            {
                return Ok(param(i));
            }
            text.push(' ');
            text.push_str(&param(i));
        }
        Ok(text)
    }

    pub fn term(&self, ts: &Terms, id: TermId, ctx: &[String]) -> Result<String> {
        enum Task {
            Term(TermId),
            Text(&'static str),
            Bind(String),
            Pop,
        }
        use Task::*;
        let mut todo = vec![Term(id)];
        let mut scope = ctx.to_vec();
        let mut out = String::new();
        while let Some(task) = todo.pop() {
            match task {
                Text(s) => out.push_str(s),
                Bind(x) => scope.push(x),
                Pop => {
                    scope.pop();
                }
                Term(t) => match ts.get(t) {
                    Node::Sort(l) => out.push_str(&sort(
                        &l.instantiate(self.levels, &mut Fuel::new(TEXT_LIMIT as u64))?,
                    )?),
                    Node::Var(i) => out.push_str(&scope[scope.len() - 1 - *i as usize]),
                    Node::Ref {
                        face,
                        selector,
                        levels,
                    } => {
                        out.push('(');
                        out.push_str(&self.reference(*face, *selector, levels)?);
                        out.push(')');
                    }
                    Node::App(..) => {
                        // Parenthesizing a partial application lets Lean reinsert
                        // implicit arguments. Keep @ and its entire spine together.
                        out.push('(');
                        todo.push(Text(")"));
                        let mut head = t;
                        while let Node::App(fun, arg) = ts.get(head) {
                            todo.extend([Term(*arg), Text(" ")]);
                            head = *fun;
                        }
                        if let Node::Ref {
                            face,
                            selector,
                            levels,
                        } = ts.get(head)
                        {
                            out.push_str(&self.reference(*face, *selector, levels)?);
                        } else {
                            todo.push(Term(head));
                        }
                    }
                    Node::Pi(a, b) | Node::Lam(a, b) => {
                        let x = local(scope.len());
                        let pi = matches!(ts.get(t), Node::Pi(..));
                        out.push_str(if pi { "(∀ (" } else { "(fun (" });
                        out.push_str(&x);
                        out.push_str(" : ");
                        todo.extend([
                            Text(")"),
                            Pop,
                            Term(*b),
                            Bind(x),
                            Text(if pi { "), " } else { ") => " }),
                            Term(*a),
                        ]);
                    }
                    Node::Let(ty, v, b) => {
                        let x = local(scope.len());
                        out.push_str(&format!("(let {x} : "));
                        todo.extend([
                            Text(")"),
                            Pop,
                            Term(*b),
                            Bind(x),
                            Text("; "),
                            Term(*v),
                            Text(" := "),
                            Term(*ty),
                        ]);
                    }
                },
            }
            if out.len() > TEXT_LIMIT {
                return Err(ExportError::Unsupported(
                    "term exceeds Lean source size limit".into(),
                ));
            }
        }
        Ok(out)
    }
}
