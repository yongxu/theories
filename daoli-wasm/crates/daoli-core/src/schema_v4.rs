//! Version dispatch retains the complete envelope, including unknown metadata.
use alloc::{collections::BTreeSet, string::String, vec, vec::Vec};
use crate::{
    json::{self, Value},
    rat::Rat, Result,
};
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub enum Schema { Prc1, Prc2, Prc3, ImportManifest, }
pub fn dispatch(v: &Value) -> Result<Schema> {
    match v.str("schema_id") {
        Some("prc-zh-grammar-v1") => { version(v)?; Ok(Schema::Prc2) }
        Some("prc3-projection-audit-v1") => { version(v)?; Ok(Schema::Prc3) }
        Some(_) => Err("E-SCHEMA:UNKNOWN-VERSION"),
        None => {
            if v.get("decls").is_some() {
                return Err("E-SCHEMA-PRC1-DECLS-FORBIDDEN");
            }
            if v.get("entries").is_some() &&
                    v.str("schema_version") == Some("1.0.0") {
                Ok(Schema::ImportManifest)
            } else if v.get("declarations").is_some() {
                Ok(Schema::Prc1)
            } else { Err("E-SCHEMA:UNDISPATCHED") }
        }
    }
}
fn version(v: &Value) -> Result<()> {
    if v.at("version")?.usize()? != 1 {
        Err("E-SCHEMA:UNKNOWN-VERSION")
    } else { Ok(()) }
}
fn ids(v: &Value) -> Result<(usize, BTreeSet<String>)> {
    let ds = v.at("declarations")?.array()?;
    let mut set = BTreeSet::new();
    for d in ds {
        d.text("kind")?;
        if !set.insert(d.text("id")?.into()) {
            return Err("E-SCHEMA:DUPLICATE-ID");
        }
    }
    Ok((ds.len(), set))
}
pub fn roundtrip(v: &Value) -> Result<Value> {
    let schema = dispatch(v)?;
    validate_nodes(v)?;
    let out = json::parse(&json::stringify(v))?;
    if schema == Schema::Prc1 && ids(v)? != ids(&out)? {
        return Err("E-SCHEMA:DROPPED-DECLARATION");
    }
    Ok(out)
}
pub fn validate_nodes(root: &Value) -> Result<()> {
    let mut stack = vec![(root,0)];
    let mut fuel = 65536;
    while let Some((v, depth)) = stack.pop() {
        if fuel == 0 || depth > 256 { return Err("E-LIMIT"); }
        fuel -= 1;
        match v.str("tag") {
            Some("Rat") => { Rat::strict(v.text("num")?, v.text("den")?)?; }
            Some("Apply") if v.at("fn")?.str("tag") != Some("Term") =>
                return Err("E-SCHEMA:APPLY-FN-TERM"),
            Some("IndexTy") => {
                v.text("family")?;
                if v.at("indices")?.array()?.is_empty() {
                    return Err("E-SCHEMA:INDEX-EMPTY");
                }
            }
            Some("NamedTy" | "Global") => { v.text("id")?; }
            Some("Bound") => { v.at("index")?.usize()?; }
            Some("Term") => {
                if !matches!(v.at("node")?.str("tag"),Some("Global"|"Bound"|"Rat"|"Apply"|"Lam"|"Let"|"Match"|"BytesLit"))
                    {
                    return Err("E-SCHEMA:TERM-NODE");
                }
            }
            Some("Prop") => {
                if !matches!(v.at("node")?.str("tag"),Some("Global"|"Bound"|"Apply"|"Quant"|"Telescope"))
                    {
                    return Err("E-SCHEMA:PROP-NODE");
                }
            }
            Some("FnTy") => {
                let ps = v.at("params")?.array()?;
                if ps.is_empty() { return Err("E-SCHEMA:FN-PARAMS"); }
                let mut roles = BTreeSet::new();
                for p in ps {
                    if !roles.insert(p.text("role")?) {
                        return Err("E-SCHEMA:ROLE-DUP");
                    }
                    p.at("ty")?;
                }
                v.at("ret")?;
            }
            Some("InductiveDecl") => {
                v.text("id")?;
                v.at("params")?.array()?;
                v.at("constructors")?.array()?;
            }
            Some("BytesLit") => {
                for byte in v.at("bytes")?.array()? {
                    if byte.usize()? > 255 { return Err("E-SCHEMA:BYTE"); }
                }
            }
            Some("OfferDecl") if
                v.get("body").is_some() || v.get("lean_anchors").is_some() =>
                return Err("E-SCHEMA:OFFER-ISOLATION"),
            Some("FunctionDecl") => {
                v.text("id")?;
                v.at("params")?.array()?;
                v.at("ret")?;
                if !matches!(v.str("totality"),Some("total"|"partial")) {
                    return Err("E-SCHEMA:TOTALITY");
                }
                validate_phase4_expr(v.at("body")?, v.list("params").len())?;
            }
            _ => {}
        }
        if let Some(status) = v.str("verbal_status") {
            if !matches!(status,"KEPT"|"COARSENED"|"DROPPED"|"DEFAULT_FIXED"|"STRATUM_CROSSED")
                {
                return Err("E-SCHEMA:LOSS-STATUS");
            }
        }
        if let Some(turn) = v.str("turn_kind") {
            if !matches!(turn,"therefore"|"however"|"unless"|"therefore_ought")
                {
                return Err("E-SCHEMA:TURN-KIND");
            }
        }
        if let Some(effect) = v.get("effect") {
            if let Some(s) = effect.str("stratum") {
                if !matches!(s, "S1" | "S2" | "S3" | "U") {
                    return Err("E-SCHEMA:STRATUM");
                }
            }
            if effect.get("offers").is_some() {
                effect.at("offers")?.array()?;
            }
            if effect.get("eff_vars").is_some() {
                effect.at("eff_vars")?.array()?;
            }
        }
        match v {
            Value::Array(a) => stack.extend(a.iter().map(|x| (x, depth + 1))),
            Value::Object(m) =>
                stack.extend(m.values().map(|x| (x, depth + 1))),
            _ => {}
        }
    }
    Ok(())
}
/// Legacy default is Type 0. This is an elaboration view; the original wire is retained.
pub fn inductive_universe(v: &Value) -> Value {
    v.get("universe").cloned().unwrap_or_else(||
            Value::object(&[("tag", Value::from("Sort")),
                            ("level",
                                Value::object(&[("tag", Value::from("Succ")),
                                                ("of", Value::object(&[("tag", Value::from("Zero"))]))]))]))
}
pub fn logic_functions(hooks: &[Value]) -> Vec<&Value> {
    hooks.iter().filter(|v|
                v.str("tag") == Some("FunctionDecl") &&
                    v.str("totality") == Some("total")).collect()
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn no_loss() {
        let v =
            json::parse("{\"stage\":\"refute\",\"declarations\":[{\"id\":\"x\",\"kind\":\"law\",\"stratum\":\"S1/Std3\"}],\"metadata\":{\"x\":3}}").unwrap();
        assert_eq!(roundtrip(&v).unwrap(),v);
        assert_eq!(dispatch(&json::parse("{\"decls\":[]}").unwrap()),Err("E-SCHEMA-PRC1-DECLS-FORBIDDEN"));
    }
    #[test]
    fn type_zero() {
        assert_eq!(inductive_universe(&Value::Null).at("level").unwrap().str("tag"),Some("Succ"));
    }
    #[test]
    fn effect_stratum_s1_s2_s3_u_isolated() {
        for ok_stratum in ["S1", "S2", "S3", "U"] {
            let v = json::parse(&alloc::format!(
                "{{\"declarations\":[{{\"id\":\"x\",\"kind\":\"law\",\"stratum\":\"S1/Std3\"}}],\"effect\":{{\"stratum\":\"{ok_stratum}\",\"offers\":[],\"eff_vars\":[]}}}}"
            )).unwrap();
            assert!(roundtrip(&v).is_ok(), "stratum {ok_stratum} must validate");
        }
        let bad = json::parse("{\"declarations\":[{\"id\":\"x\",\"kind\":\"law\",\"stratum\":\"S1/Std3\"}],\"effect\":{\"stratum\":\"S4\",\"offers\":[]}}").unwrap();
        assert_eq!(roundtrip(&bad), Err("E-SCHEMA:STRATUM"));
    }
}

/// v4 executable syntax is retained even though only total definitions may enter logic.
/// Binder domains are outside their own scope; Let.body adds one binder, Match arms
/// add their explicit arity. Bytes are integer octets, never host strings/numbers.
pub fn validate_phase4_expr(root: &Value, initial_binders: usize)
    -> Result<()> {
    let mut todo = vec![(root,initial_binders,0usize)];
    let mut fuel = 65536;
    while let Some((v, binders, depth)) = todo.pop() {
        if fuel == 0 || depth > 256 { return Err("E-LIMIT"); }
        fuel -= 1;

        match v.str("tag") {
            Some("Term" | "Prop") =>
                todo.push((v.at("node")?, binders, depth + 1)),
            Some("Bound") => {
                if v.at("index")?.usize()? >= binders {
                    return Err("E-SCHEMA:BOUND-SCOPE");
                }
            }
            Some("Global") => { v.text("id")?; }
            Some("Rat") => { Rat::strict(v.text("num")?, v.text("den")?)?; }
            Some("BytesLit") => {
                for byte in v.at("bytes")?.array()? {
                    if byte.usize()? > 255 { return Err("E-SCHEMA:BYTE"); }
                }
            }
            Some("Lam") => {
                let ps = v.at("params")?.array()?;
                if ps.is_empty() { return Err("E-SCHEMA:LAM-PARAMS"); }
                for p in ps { p.text("role")?; p.at("ty")?; }
                todo.push((v.at("body")?, binders + ps.len(), depth + 1));
            }
            Some("Let") => {
                v.at("ty")?;
                todo.push((v.at("value")?, binders, depth + 1));
                todo.push((v.at("body")?, binders + 1, depth + 1));
            }
            Some("Match") => {
                todo.push((v.at("scrutinee")?, binders, depth + 1));
                let mut seen = BTreeSet::new();
                for arm in v.at("branches")?.array()? {
                    if !seen.insert(arm.text("constructor")?) {
                        return Err("E-SCHEMA:MATCH-DUPLICATE");
                    }
                    let arity = arm.at("arity")?.usize()?;
                    if arity > 256 { return Err("E-LIMIT"); }
                    todo.push((arm.at("body")?, binders + arity, depth + 1));
                }
            }
            Some("Apply") => {
                let f = v.at("fn")?;
                if f.str("tag") != Some("Term") {
                    return Err("E-SCHEMA:APPLY-FN-TERM");
                }
                todo.push((f, binders, depth + 1));
                let mut roles = BTreeSet::new();
                for b in v.at("bindings")?.array()? {
                    if !roles.insert(b.text("role")?) {
                        return Err("E-SCHEMA:ROLE-DUP");
                    }
                    todo.push((b.at("value")?, binders, depth + 1));
                }
            }
            Some("Quant") => {
                v.at("domain")?;
                v.at("universal")?.bool().ok_or("E-SCHEMA:BOOL")?;
                todo.push((v.at("body")?, binders + 1, depth + 1));
            }
            Some("Telescope") => {
                let mut n = binders;
                for p in v.at("premises")?.array()? {
                    todo.push((p.at("proposition")?, n, depth + 1));
                    if p.flag("binds_proof") { n += 1; }
                }
                todo.push((v.at("conclusion")?, n, depth + 1));
            }
            _ => { return Err("E-SCHEMA:EXPR-TAG"); }
        }
    }
    Ok(())
}

#[cfg(test)]
mod phase4_tests {
    use super::*;
    #[test]
    fn lexical_binders() {
        for s in
            [r#"{"tag":"Term","node":{"tag":"Lam","params":[{"role":"arg","ty":{"tag":"NamedTy","id":"Nat"}}],"body":{"tag":"Term","node":{"tag":"Bound","index":0}}}}"#,
                    r#"{"tag":"Term","node":{"tag":"BytesLit","bytes":[0,127,255]}}"#]
            {
            validate_phase4_expr(&json::parse(s).unwrap(), 0).unwrap();
        }
        assert_eq!(validate_phase4_expr(&json::parse(r#"{"tag":"Term","node":{"tag":"Bound","index":0}}"#).unwrap(),0),Err("E-SCHEMA:BOUND-SCOPE"));
    }
    #[test]
    fn malformed_apply() {
        let x =
            json::parse(r#"{"tag":"Apply","fn":{"tag":"Prop","node":{"tag":"Global","id":"p"}},"bindings":[]}"#).unwrap();
        assert_eq!(validate_phase4_expr(&x,0),Err("E-SCHEMA:APPLY-FN-TERM"));
    }
    #[test]
    fn disjoint_effects_and_offers() {
        let x =
            json::parse(r#"{"schema_id":"prc-zh-grammar-v1","version":1,"phase4b_hooks":[{"tag":"OfferDecl","id":"V","stratum":"S3"},{"tag":"FunctionDecl","id":"f","params":[],"ret":{"tag":"NamedTy","id":"Nat"},"totality":"partial","body":{"tag":"Term","node":{"tag":"Rat","num":"1","den":"1"}},"effect":{"stratum":"S2","offers":["V"],"eff_vars":["e"]}}],"scopes":{},"cases":[]}"#).unwrap();
        assert_eq!(roundtrip(&x).unwrap(),x);
        assert!(logic_functions(x.list("phase4b_hooks")).is_empty());
    }
}
