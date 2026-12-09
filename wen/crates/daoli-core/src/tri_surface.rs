//! Fuel-indexed, heap-continuation three-surface frontend. Spans are UTF-8 bytes.
use alloc::{
    string::{String, ToString},
    vec, vec::Vec, collections::BTreeMap, format,
};
use crate::{json::Value as V, rat::Rat};
mod lex;
mod semantics;
mod parser;
mod printer;
mod host;
use semantics::*;
#[derive(Clone,Copy,Debug,Default,PartialEq,Eq)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}
#[derive(Clone,Debug)]
pub struct Diagnostic {
    pub code: &'static str,
    pub span: Span,
    pub readings: Vec<V>,
}
type R<T> = core::result::Result<T, Diagnostic>;
fn err(code: &'static str, span: Span) -> Diagnostic {
    Diagnostic { code, span, readings: vec![] }
}
impl Diagnostic {
    pub fn wire(&self) -> V {
        V::object(&[("code", V::from(self.code)),
                        ("span",
                            V::Array(vec![V::number(self.span.start),V::number(self.span.end)])),
                        ("readings", V::Array(self.readings.clone()))])
    }
}
#[derive(Clone,Debug)]
struct Typed {
    ast: V,
    ty: V,
    span: Span,
    decl: V,
}
fn named(id: &str) -> V {
    V::object(&[("tag", V::from("NamedTy")), ("id", V::from(id))])
}
fn global(id: &str) -> V {
    wrap(V::object(&[("tag", V::from("Global")), ("id", V::from(id))]),
        &named("Type"))
}
fn wrap(node: V, ty: &V) -> V {
    V::object(&[("tag",
                        V::from(if *ty == named("Prop") {
                                "Prop"
                            } else { "Term" })), ("node", node)])
}
fn node(v: &V) -> &V { v.get("node").unwrap_or(&V::Null) }
fn opname(v: &V) -> &str {
    node(node(v).get("fn").unwrap_or(&V::Null)).str("id").unwrap_or("")
}
fn args(v: &V) -> Vec<(&str, &V)> {
    node(v).list("bindings").iter().filter_map(|b|
                Some((b.str("role")?, b.get("value")?))).collect()
}
fn make(op: &str, vs: Vec<(&str, Typed)>, ty: V, span: Span, decl: V)
    -> Typed {
    let bindings =
        vs.into_iter().map(|(r, v)|
                    V::object(&[("role", V::from(r)),
                                    ("value", v.ast)])).collect();
    let ast =
        wrap(V::object(&[("tag", V::from("Apply")), ("fn", global(op)),
                            ("bindings", V::Array(bindings))]), &ty);
    Typed { ast, ty, span, decl }
}
fn index(family: &str, indices: Vec<V>) -> V {
    V::object(&[("tag", V::from("IndexTy")), ("family", V::from(family)),
                    ("indices", V::Array(indices))])
}
fn function(ps: Vec<(&str, V)>, ret: V) -> V {
    V::object(&[("tag", V::from("FnTy")),
                    ("params",
                        V::Array(ps.into_iter().map(|(r, t)|
                                        V::object(&[("role", V::from(r)), ("ty", t)])).collect())),
                    ("ret", ret)])
}
fn pred(ty: V) -> V { function(vec![("subject",ty)], named("Prop")) }
fn classifier(ty: &V) -> bool {
    ty.str("id").is_some_and(|s| s.starts_with("Class."))
}
fn carrier(ty: &V) -> V {
    if classifier(ty) {
        named(&format!("Obj.{}",&ty.str("id").unwrap()[6..]))
    } else { ty.clone() }
}
fn param<'a>(ty: &'a V, role: &str) -> Option<&'a V> {
    ty.list("params").iter().find(|p|
                p.str("role") == Some(role)).and_then(|p| p.get("ty"))
}
fn unary(ty: &V) -> bool {
    ty.list("params").len() == 1 && ty.get("ret") == Some(&named("Prop"))
}
fn scale(ty: &V) -> Option<&V> {
    if matches!(ty.str("family"),Some("Quantity"|"Qty")) {
        ty.list("indices").first()
    } else { None }
}
fn num(ty: &V) -> bool {
    scale(ty).is_some() ||
        matches!(ty.str("id"),Some("Rat"|"Qty"|"Nat"|"Int"))
}
fn typed_global(id: &str, ty: V, span: Span, decl: V) -> Typed {
    let ast =
        wrap(V::object(&[("tag", V::from("Global")), ("id", V::from(id))]),
            &ty);
    Typed { ast, ty, span, decl }
}
struct World<'a> {
    scope: &'a V,
    names: BTreeMap<String, &'a V>,
    ids: BTreeMap<String, &'a V>,
}
impl<'a> World<'a> {
    fn new(scope: &'a V) -> R<Self> {
        let mut w =
            Self { scope, names: BTreeMap::new(), ids: BTreeMap::new() };
        for d in scope.list("declarations") {
            let id =
                d.str("id").ok_or_else(||
                            err("E-MANIFEST", Span::default()))?;
            if w.ids.insert(id.into(), d).is_some() {
                return Err(err("E-ALIAS-CONFLICT", Span::default()));
            }
            w.names.insert(id.into(), d);
            for a in d.list("aliases") {
                if a.str("namespace") == Some("glyph") {
                    let s = a.str("spelling").unwrap_or("");
                    if let Some(old) = w.names.insert(s.into(), d) {
                        if old != d {
                            return Err(err("E-ALIAS-CONFLICT", Span::default()));
                        }
                    }
                }
            }
        }
        w.validate()?;
        Ok(w)
    }
    fn validate(&self) -> R<()> {
        let fail = || err("E-MANIFEST", Span::default());
        let valid =
            |s: &str|
                !s.is_empty() &&
                    !s.chars().any(|c| c < ' ' || matches!(c,'«'|'»'));
        let mut aliases = BTreeMap::new();
        for d in self.scope.list("declarations") {
            let id = d.str("id").ok_or_else(fail)?;
            if !valid(id) || id.starts_with("core.") { return Err(fail()); }
            let ty = d.get("ty").ok_or_else(fail)?;
            if d.str("kind") == Some("proposition") && *ty != named("Prop") {
                return Err(fail());
            }
            if d.flag("changes_patient") && param(ty, "patient").is_none() {
                return Err(fail());
            }
            if let Some(theme) = d.str("theme") {
                if param(ty, theme).is_none() { return Err(fail()); }
            }
            let mut seen = Vec::new();
            for r in d.list("subject_views") {
                let r = r.string().ok_or_else(fail)?;
                if !matches!(r,"subject"|"agent"|"patient") ||
                            param(ty, r).is_none() || seen.contains(&r) {
                    return Err(fail());
                }
                seen.push(r);
            }
            if d.flag("gradable") &&
                    !matches!(d.str("kind"),Some("state"|"result_state")) {
                return Err(fail());
            }
            if let Some(t) = d.get("count_domain").filter(|v| **v != V::Null)
                {
                if !classifier(ty) || carrier(ty) != *t {
                    return Err(fail());
                }
            }
            for a in d.list("aliases") {
                let ns = a.str("namespace").ok_or_else(fail)?;
                let name = a.str("spelling").ok_or_else(fail)?;
                if !valid(ns) || !valid(name) { return Err(fail()); }
                if aliases.insert((ns, name), id).is_some_and(|old| old != id)
                    {
                    return Err(err("E-ALIAS-CONFLICT", Span::default()));
                }
            }
        }
        for e in self.scope.list("subtype_edges") {
            let es = e.array().map_err(|_| fail())?;
            if es.len() != 2 { return Err(fail()); }
            let a = es[0].string().ok_or_else(fail)?;
            let b = es[1].string().ok_or_else(fail)?;
            if self.fits(&named(b), &named(a)) { return Err(fail()); }
        }
        Ok(())
    }
    fn fits(&self, t: &V, w: &V) -> bool {
        if *w == V::Null || t == w { return true; }
        let (Some(t), Some(w)) =
            (t.str("id"), w.str("id")) else { return false };
        let mut todo = vec![t];
        let mut seen = Vec::new();
        while let Some(t) = todo.pop() {
            if t == w { return true; }
            if seen.contains(&t) { continue; }
            seen.push(t);
            for e in self.scope.list("subtype_edges") {
                if let Ok(a) = e.array() {
                    if a.first().and_then(V::string) == Some(t) {
                        if let Some(s) = a.get(1).and_then(V::string) {
                            todo.push(s);
                        }
                    }
                }
            }
        }
        false
    }
    fn lookup(&self, s: &str, span: Span) -> R<Typed> {
        let d =
            self.names.get(s).or_else(||
                            self.ids.get(s)).ok_or_else(||
                        err("E-UNKNOWN-NAME", span))?;
        Ok(typed_global(d.str("id").unwrap(),
                d.get("ty").cloned().unwrap_or(V::Null), span, (*d).clone()))
    }
}
pub fn byte_span_to_line_col(source: &str, span: Span) -> crate::Result<V> {
    fn point(s: &str, p: usize) -> crate::Result<(usize, usize)> {
        if p > s.len() || !s.is_char_boundary(p) { return Err("E-SPAN"); }
        let mut l = 1;
        let mut c = 1;
        for ch in s[..p].chars() {
            if ch == '\n' { l += 1; c = 1 } else { c += 1 }
        }
        Ok((l, c))
    }
    let (l, c) = point(source, span.start)?;
    let (el, ec) = point(source, span.end)?;
    Ok(V::object(&[("start_line", V::number(l)), ("start_col", V::number(c)),
                        ("end_line", V::number(el)), ("end_col", V::number(ec))]))
}
pub fn fuel_bound(source: &str) -> usize {
    source.len().saturating_mul(16).saturating_add(64)
}
fn parse_typed(source: &str, scope: &V, expected: &V, productive: bool,
    fuel: usize) -> R<Typed> {
    if fuel < fuel_bound(source) {
        return Err(err("E-LIMIT", Span::default()));
    }
    let w = World::new(scope)?;
    if *expected != V::Null { w.check_type(expected, &[])?; }
    let toks = lex::lex(source, &w, productive)?;
    parser::parse(&toks, &w, expected, fuel)
}
pub fn elaborate(source: &str, scope: &V, expected: &V, fuel: usize) -> R<V> {
    let w = World::new(scope)?;
    let t = parse_typed(source, scope, expected, false, fuel)?;
    let mut out = V::object(&[("ast", t.ast.clone()), ("type", t.ty)]);
    for style in ["math", "zh", "ascii"] {
        out.insert(style, V::String(printer::print(&t.ast, &w, style)?));
    }
    Ok(out)
}
/// The request contains source, scope (object), entry and optional input. Never reads expect.
pub fn execute(c: &V) -> V {
    match execute_inner(c) {
        Ok(v) => v,
        Err(e) => V::object(&[("error", e.wire())]),
    }
}
fn execute_inner(c: &V) -> R<V> {
    let scope = c.get("scope").unwrap_or(&V::Null);
    let src = c.str("source").unwrap_or("");
    let expected = c.get("expected_type").unwrap_or(&V::Null);
    let entry = c.str("entry").unwrap_or("expr");
    let input = c.get("input").unwrap_or(&V::Null);
    let fuel =
        c.get("fuel").and_then(|v| v.usize().ok()).unwrap_or(fuel_bound(src));
    if entry == "register" {
        let w = World::new(scope)?;
        for d in input.list("declarations") {
            for a in d.list("aliases") {
                if a.str("namespace") == Some("glyph") {
                    if let Some(old) =
                            w.names.get(a.str("spelling").unwrap_or("")) {
                        if old.str("id") != d.str("id") {
                            return Err(err("E-ALIAS-CONFLICT", Span::default()));
                        }
                    }
                }
            }
        }
        for s in input.list("spellings") {
            let default = lex::descriptor(s.str("text").unwrap_or(""));
            let old =
                scope.list("spellings").iter().find(|o|
                        o.str("namespace") == s.str("namespace") &&
                            o.str("text") == s.str("text"));
            if let Some(o) = old {
                if o != s {
                    return Err(err("E-ALIAS-CONFLICT", Span::default()));
                }
            } else if let Some((op, roles)) = default {
                if s.str("operator") != Some(op) ||
                        s.list("index_roles") !=
                            roles.iter().map(|r| V::from(*r)).collect::<Vec<_>>() {
                    return Err(err("E-ALIAS-CONFLICT", Span::default()));
                }
            }
        }
        return Ok(V::object(&[("registered", V::Bool(true))]));
    }
    let t = parse_typed(src, scope, expected, entry == "productive", fuel)?;
    if entry == "lower" {
        if input.flag("strict_body_match") &&
                input.get("target_obligation") != Some(&t.ast) {
            return Err(err("E-BODY-MISMATCH",
                        Span { start: 0, end: src.len() }));
        }
        return Ok(V::object(&[("obligation", t.ast)]));
    }
    if entry == "evaluate" {
        return Ok(V::object(&[("value",
                                    evaluate(&t.ast,
                                            input.get("valuation").unwrap_or(&V::Null))?)]));
    }
    let w = World::new(scope)?;
    let mut result = V::object(&[("ast", t.ast.clone()), ("type", t.ty)]);
    for style in ["math", "zh", "ascii"] {
        result.insert(style, V::String(printer::print(&t.ast, &w, style)?));
    }
    let mut out = V::object(&[("ok", result)]);
    if c.flag("host_lean_only") {
        out.insert("verdict", V::from(crate::target_b::DELEGATE));
        out.insert("lean4", V::String(host::lean(&t.ast)?));
    }
    Ok(out)
}
fn evaluate(ast: &V, valuation: &V) -> R<V> {
    let mut todo = vec![(ast,false)];
    let mut vals: Vec<V> = vec![];
    while let Some((a, ready)) = todo.pop() {
        let n = node(a);
        match n.str("tag") {
            Some("Rat") => vals.push(n.clone()),
            Some("Global") =>
                vals.push(valuation.get(n.str("id").unwrap_or("")).cloned().ok_or_else(||
                                err("E-UNSUPPORTED-LOWERING", Span::default()))?),
            Some("Apply") => {
                let av: Vec<_> =
                    args(a).into_iter().filter(|(k, _)|
                                *k != "scale").collect();
                if !ready {
                    todo.push((a, true));
                    for (_, v) in av.iter().rev() { todo.push((v, false)); }
                    continue;
                }
                let vs = vals.split_off(vals.len() - av.len());
                let op = opname(a);
                let x =
                    Rat::from_value(&vs[0]).map_err(|e|
                                err(e, Span::default()))?;
                let y =
                    vs.get(1).map(Rat::from_value).transpose().map_err(|e|
                                err(e, Span::default()))?;
                let sc =
                    args(a).iter().find(|(k, _)|
                                    *k ==
                                        "scale").map(|(_, v)|
                                node(v).str("id").unwrap_or("")).unwrap_or("");
                vals.push(match op {
                        "core.quantity" | "core.qty" => x.wire(),
                        "core.add" => x.add(y.as_ref().unwrap()).wire(),
                        "core.div" =>
                            x.div(y.as_ref().unwrap()).map_err(|e|
                                            err(e, Span::default()))?.wire(),
                        "core.eq" => V::Bool(x == y.unwrap()),
                        "core.le" =>
                            V::Bool(if sc == "natEqScale" {
                                    x == y.unwrap()
                                } else { x <= y.unwrap() }),
                        "core.gt" => V::Bool(sc != "natEqScale" && x > y.unwrap()),
                        "core.lt" => V::Bool(sc != "natEqScale" && x < y.unwrap()),
                        _ =>
                            return Err(err("E-UNSUPPORTED-LOWERING", Span::default())),
                    });
            }
            _ => return Err(err("E-UNSUPPORTED-LOWERING", Span::default())),
        }
    }
    vals.pop().ok_or_else(|| err("E-SYNTAX", Span::default()))
}

#[cfg(test)]
mod tests {
    use super::*;
    fn scope() -> V {
        crate::json::parse(r#"{"declarations":[{"id":"P","kind":"proposition","ty":{"tag":"NamedTy","id":"Prop"},"aliases":[]},{"id":"v0","kind":"proposition","ty":{"tag":"NamedTy","id":"Prop"},"aliases":[]}],"facets":[],"spellings":[],"subtype_edges":[],"topic":null,"binder_default":null}"#).unwrap()
    }
    #[test]
    fn fuel_exact_boundary() {
        let s = "P";
        assert!(elaborate(s,&scope(),&V::Null,fuel_bound(s)).is_ok());
        assert_eq!(elaborate(s,&scope(),&V::Null,fuel_bound(s)-1).unwrap_err().code,"E-LIMIT");
    }
    #[test]
    fn unicode_coordinates() {
        let s = "蜂😀\n蜜";
        let v = byte_span_to_line_col(s, Span { start: 3, end: 11 }).unwrap();
        assert_eq!(v.get("start_col"),Some(&V::number(2)));
        assert_eq!(v.get("end_line"),Some(&V::number(2)));
        assert_eq!(v.get("end_col"),Some(&V::number(2)));
        assert!(byte_span_to_line_col(s,Span{start:1,end:3}).is_err());
    }
    #[test]
    fn caps() {
        for s in
            ["(".repeat(5000) + "P" + &")".repeat(5000), "9".repeat(1025),
                    " ".repeat(1_048_577), "P ".repeat(65537)] {
            assert_eq!(elaborate(&s,&scope(),&V::Null,fuel_bound(&s)).unwrap_err().code,"E-LIMIT");
        }
    }
    #[test]
    fn pr1_fresh_names() {
        let v =
            elaborate("forall x : Prop, v0", &scope(), &V::Null,
                    10000).unwrap();
        assert_eq!(v.str("ascii"),Some("(forall v1 : Prop, v0)"));
    }
    #[test]
    fn pr2_no_type_directed_ambiguity() {
        let s = scope();
        let w = World::new(&s).unwrap();
        let a = w.lookup("P", Span::default()).unwrap();
        let cs =
            vec![(V::Array(vec![V::from("modify"),V::from("a"),V::Null]),a.clone()),(V::Array(vec![V::from("modify"),V::from("b"),V::Null]),a)];
        assert_eq!(choose(&w,cs,&named("Prop"),Span::default()).unwrap_err().code,"E-CONSTR-AMBIG");
    }
    #[test]
    fn pr3_explicit_roles() {
        let s = "ExactSummary(live:=P, live:=P, summary:=P)";
        assert_eq!(elaborate(s,&scope(),&V::Null,fuel_bound(s)).unwrap_err().code,"E-ROLE-DUP");
    }
    #[test]
    fn pr4_nonassociative() {
        let s = "P <-> P <-> P";
        assert_eq!(elaborate(s,&scope(),&V::Null,fuel_bound(s)).unwrap_err().code,"E-SYNTAX");
    }
    #[test]
    fn pr5_scale_needed() {
        let s = "0 <= 1";
        assert_eq!(elaborate(s,&scope(),&V::Null,fuel_bound(s)).unwrap_err().code,"E-SCALE");
    }
}

impl World<'_> {
    fn check_type(&self, ty: &V, env: &[(String, V)]) -> R<()> {
        let mut known: Vec<String> =
            ["Prop", "Type", "Scale", "Live", "Summary", "State", "Rel",
                                "Pred", "PredOp", "Nat", "Int", "Rat", "Qty", "Directed",
                                "EventDescription", "Obj.Bearer", "TentativeAction",
                                "IntensifiedState"].iter().map(|s| s.to_string()).collect();
        let mut families: Vec<String> =
            ["Quantity", "Qty", "Proof",
                                "Pair"].iter().map(|s| s.to_string()).collect();
        let mut scan: Vec<&V> =
            self.scope.list("declarations").iter().filter_map(|d|
                        d.get("ty")).collect();
        while let Some(v) = scan.pop() {
            if v.str("tag") == Some("NamedTy") {
                if let Some(id) = v.str("id") {
                    known.push(id.into());
                    if let Some(s) = id.strip_prefix("Class.") {
                        known.push(format!("Obj.{s}"));
                    }
                }
            }
            if let Some(f) = v.str("family") { families.push(f.into()); }
            match v {
                V::Object(m) => scan.extend(m.values()),
                V::Array(a) => scan.extend(a),
                _ => {}
            }
        }
        let mut todo = vec![ty];
        while let Some(t) = todo.pop() {
            match t.str("tag") {
                Some("NamedTy") => {
                    if !known.iter().any(|s| Some(s.as_str()) == t.str("id")) &&
                            !self.ids.get(t.str("id").unwrap_or("")).is_some_and(|d|
                                        d.get("ty") == Some(&named("Type"))) {
                        return Err(err("E-BINDER-TYPE", Span::default()));
                    }
                }
                Some("FnTy") => {
                    let ps = t.list("params");
                    if ps.is_empty() {
                        return Err(err("E-BINDER-TYPE", Span::default()));
                    }
                    for p in ps {
                        todo.push(p.get("ty").ok_or_else(||
                                        err("E-BINDER-TYPE", Span::default()))?);
                    }
                    todo.push(t.get("ret").ok_or_else(||
                                    err("E-BINDER-TYPE", Span::default()))?);
                }
                Some("IndexTy") => {
                    let f = t.str("family").unwrap_or("");
                    if !families.iter().any(|s| s == f) ||
                            t.list("indices").is_empty() {
                        return Err(err("E-BINDER-TYPE", Span::default()));
                    }
                    for idx in t.list("indices") {
                        let n = node(idx);
                        let it =
                            match n.str("tag") {
                                Some("Bound") => {
                                    let i =
                                        n.get("index").and_then(|v|
                                                    v.usize().ok()).unwrap_or(usize::MAX);
                                    env.get(env.len().wrapping_sub(i +
                                                            1)).map(|v|
                                                    v.1.clone()).ok_or_else(|| err("E-SCOPE", Span::default()))?
                                }
                                Some("Global") =>
                                    self.lookup(n.str("id").unwrap_or(""),
                                                    Span::default()).map(|v|
                                                    v.ty).map_err(|_| err("E-BINDER-TYPE", Span::default()))?,
                                _ => return Err(err("E-BINDER-TYPE", Span::default())),
                            };
                        if matches!(f,"Quantity"|"Qty") &&
                                (idx.str("tag") != Some("Term") || it != named("Scale")) {
                            return Err(err("E-BINDER-TYPE", Span::default()));
                        }
                    }
                }
                _ => return Err(err("E-BINDER-TYPE", Span::default())),
            }
        }
        Ok(())
    }
}
