//! Finite evidence engines. Bounded passing checks never certify an eternal claim.
use alloc::{string::String, vec, vec::Vec};
use crate::{json::Value, rat::Rat, Result};
pub const REFUTED: &str = "REFUTED";
pub const WITNESS: &str = "WITNESS_FOUND";
pub const UNDECIDED: &str = "UNDECIDED_BOUNDED";
pub const DELEGATE: &str = "UNBOUNDED_DELEGATE_TO_LEAN";
const SCHEMA: &str = "COMPILE_ERROR:SCHEMA_INVALID";
pub fn verdict(s: &str) -> Value {
    Value::object(&[("verdict", Value::from(s)),
                    ("exit_code",
                        Value::number(if s == REFUTED {
                                3
                            } else if s.starts_with("COMPILE_ERROR:") ||
                                    s.starts_with("REJECTED_TAMPER:") {
                                4
                            } else { 0 }))])
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub enum Scalar { Bool(bool), Rat(Rat), Label(String), }
impl Scalar {
    pub fn decode(v: &Value) -> Result<Self> {
        match v {
            Value::Bool(b) => Ok(Self::Bool(*b)),
            Value::String(s) => Ok(Self::Label(s.clone())),
            _ => Ok(Self::Rat(Rat::from_value(v)?)),
        }
    }
    pub fn boolean(&self) -> Result<bool> {
        if let Self::Bool(b) = self { Ok(*b) } else { Err(SCHEMA) }
    }
    fn rat(&self) -> Result<&Rat> {
        if let Self::Rat(n) = self { Ok(n) } else { Err(SCHEMA) }
    }
    pub fn wire(&self) -> Value {
        match self {
            Self::Bool(b) => Value::Bool(*b),
            Self::Label(s) => Value::String(s.clone()),
            Self::Rat(r) => r.wire(),
        }
    }
}
/// Heap continuation evaluator, bounded by source-independent work fuel.
pub fn eval(expr: &Value, state: &Value) -> Result<Scalar> {
    let mut work = vec![(expr,false)];
    let mut values: Vec<Scalar> = Vec::new();
    let mut fuel = 65536;
    while let Some((e, ready)) = work.pop() {
        if fuel == 0 { return Err("E-LIMIT:FUEL"); }
        fuel -= 1;
        let op = e.text("op")?;
        if !ready {
            match op {
                "var" => {
                    values.push(Scalar::decode(state.at(e.text("name")?)?)?);
                    continue;
                }
                "const" => {
                    values.push(Scalar::decode(e.at("value")?)?);
                    continue;
                }
                "rat" => {
                    values.push(Scalar::Rat(Rat::strict(e.text("num")?,
                                    e.text("den")?)?));
                    continue;
                }
                _ => {}
            }
            work.push((e, true));
            if let Some(args) = e.get("args") {
                for a in args.array()?.iter().rev() { work.push((a, false)); }
            } else if let Some(a) = e.get("arg") {
                work.push((a, false));
            } else {
                work.push((e.at("right")?, false));
                work.push((e.at("left")?, false));
            }
            continue;
        }
        let count =
            if let Some(a) = e.get("args") {
                a.array()?.len()
            } else if e.get("arg").is_some() { 1 } else { 2 };
        if values.len() < count { return Err(SCHEMA); }
        let vs = values.split_off(values.len() - count);
        if (matches!(op,"not") && vs.len() != 1) ||
                (matches!(op,"imp"|"iff"|"eq"|"ne"|"lt"|"le"|"gt"|"ge") &&
                        vs.len() != 2) {
            return Err(SCHEMA);
        }
        let v =
            match op {
                "not" => Scalar::Bool(!vs[0].boolean()?),
                "and" | "or" => {
                    let mut b = op == "and";
                    for v in &vs {
                        let c = v.boolean()?;
                        b = if op == "and" { b && c } else { b || c };
                    }
                    Scalar::Bool(b)
                }
                "imp" => Scalar::Bool(!vs[0].boolean()? || vs[1].boolean()?),
                "iff" => Scalar::Bool(vs[0].boolean()? == vs[1].boolean()?),
                "eq" | "ne" => {
                    if core::mem::discriminant(&vs[0]) !=
                            core::mem::discriminant(&vs[1]) {
                        return Err(SCHEMA);
                    }
                    Scalar::Bool((vs[0] == vs[1]) == (op == "eq"))
                }
                "lt" | "le" | "gt" | "ge" => {
                    let a = vs[0].rat()?;
                    let b = vs[1].rat()?;
                    Scalar::Bool(match op {
                            "lt" => a < b,
                            "le" => a <= b,
                            "gt" => a > b,
                            _ => a >= b,
                        })
                }
                "add" | "sub" | "mul" | "div" | "min" | "max" => {
                    let mut r = vs.first().ok_or(SCHEMA)?.rat()?.clone();
                    for v in &vs[1..] {
                        let b = v.rat()?;
                        r =
                            match op {
                                "add" => r.add(b),
                                "sub" => r.sub(b),
                                "mul" => r.mul(b),
                                "div" => r.div(b)?,
                                "min" => r.min(b.clone()),
                                _ => r.max(b.clone()),
                            };
                    }
                    Scalar::Rat(r)
                }
                _ => return Err(SCHEMA),
            };
        values.push(v);
    }
    if values.len() != 1 { return Err(SCHEMA); }
    Ok(values.pop().unwrap())
}
fn holds(e: &Value, s: &Value) -> Result<bool> { eval(e, s)?.boolean() }
fn same_keys(a: &Value, b: &Value, keys: &[Value]) -> Result<bool> {
    for k in keys {
        let k = k.string().ok_or(SCHEMA)?;
        if Scalar::decode(a.at(k)?)? != Scalar::decode(b.at(k)?)? {
            return Ok(false);
        }
    }
    Ok(true)
}
fn kept(c: &Value, p: &Value) -> bool {
    c.str("profile") == Some("l2_lossless") ||
        p.str("verbal_status") == Some("KEPT")
}
fn all_prems(c: &Value, s: &Value, only_kept: bool, omit: Option<&str>)
    -> Result<bool> {
    for p in c.list("premises") {
        if p.str("id") == omit || (only_kept && !kept(c, p)) { continue; }
        if !holds(p.at("expr")?, s)? { return Ok(false); }
    }
    Ok(true)
}
fn keys(c: &Value) -> Vec<Value> {
    if c.str("profile") == Some("l2_lossless") {
        c.list("variables").iter().filter_map(|v|
                    v.get("name").cloned()).collect()
    } else if c.get("verbal_keys").is_some() {
        c.list("verbal_keys").to_vec()
    } else {
        c.list("variables").iter().filter(|v|
                        v.flag("in_verbal")).filter_map(|v|
                    v.get("name").cloned()).collect()
    }
}
fn hygiene(c: &Value) -> Result<()> {
    if c.flag("claimed_eternal_valid") {
        return Err("REJECTED_TAMPER:FORGED_ETERNAL_VALID");
    }
    if (c.str("stratum") == Some("S3") && !c.list("lean_anchors").is_empty())
            ||
            c.list("offers").iter().any(|o|
                    !o.list("lean_anchors").is_empty()) {
        return Err("REJECTED_TAMPER:STRATUM3_LEAN_ANCHOR_FORBIDDEN");
    }
    if matches!(c.str("stratum"),Some("S1/0ax"|"S1/Std3")) {
        if c.str("conclusion_stratum") == Some("S3") ||
                c.list("premises").iter().any(|p|
                        p.str("stratum") == Some("S3")) {
            return Err("COMPILE_ERROR:NORMATIVE_ENTAILMENT_FORBIDDEN");
        }
    }
    if c.flag("claimed_lossless") && c.str("profile") != Some("l2_lossless")
            &&
            (c.list("variables").iter().any(|v| !v.flag("in_verbal")) ||
                    c.list("premises").iter().any(|p| !kept(c, p))) {
        return Err("REJECTED_TAMPER:UNFAITHFUL_LOSS_LEDGER");
    }
    Ok(())
}
fn projection(c: &Value) -> Value {
    let k = keys(c);
    let mut ledger = Vec::new();
    for v in c.list("variables") {
        ledger.push(Value::object(&[("item_id",
                                Value::String(alloc::format!("var:{}",v.str("name").unwrap_or("")))),
                            ("status",
                                Value::from(if k.contains(v.get("name").unwrap_or(&Value::Null))
                                        {
                                        "KEPT"
                                    } else if v.flag("coarsened_in_verbal") {
                                        "COARSENED"
                                    } else { "DROPPED" }))]));
    }
    for p in c.list("premises") {
        ledger.push(Value::object(&[("item_id",
                                Value::String(alloc::format!("prem:{}",p.str("id").unwrap_or("")))),
                            ("status",
                                Value::from(if kept(c, p) {
                                        "KEPT"
                                    } else { p.str("verbal_status").unwrap_or("DROPPED") }))]));
    }
    Value::object(&[("resolved_verbal_keys", Value::Array(k)),
                    ("loss_ledger", Value::Array(ledger))])
}
pub fn audit(c: &Value) -> Value {
    match audit_inner(c) {
        Ok(mut v) => { v.insert("projection", projection(c)); v }
        Err(e) => verdict(e),
    }
}
fn audit_inner(c: &Value) -> Result<Value> {
    crate::schema_v4::validate_nodes(c).map_err(|_| SCHEMA)?;
    hygiene(c)?;
    let mode =
        if c.str("mode") == Some("tamper_check") {
            c.str("inner_mode").unwrap_or("situational_audit")
        } else { c.str("mode").unwrap_or("situational_audit") };
    if mode == "situation_confrontation" {
        let s = c.at("observed_situation")?;
        let mut hidden = false;
        let mut visible = false;
        for p in c.list("premises") {
            if !holds(p.at("expr")?, s)? {
                if kept(c, p) { visible = true } else { hidden = true }
            }
        }
        let model = holds(c.at("conclusion_expr")?, s)?;
        let real = c.get("real_holds").and_then(Value::bool);
        let (a, v) =
            if visible {
                ("ATTRIBUTION_VISIBLE_PREMISE_MISMATCH", REFUTED)
            } else if hidden {
                ("ATTRIBUTION_KER_PI_LANG", REFUTED)
            } else if model && real == Some(false) {
                ("ATTRIBUTION_KER_PI_MODEL_F1_DEFEAT", REFUTED)
            } else if !model && real == Some(false) {
                ("ATTRIBUTION_MODEL_PREDICTED_FAILURE", WITNESS)
            } else { ("ATTRIBUTION_CONSISTENT_NOT_ETERNAL", UNDECIDED) };
        let mut out = verdict(v);
        out.insert("attribution", Value::from(a));
        return Ok(out);
    }
    if c.flag("unbounded_carrier") {
        let mut out = verdict(DELEGATE);
        out.insert("situational_class", Value::from("ABLATION_UNDECIDED"));
        return Ok(out);
    }
    if let Some(cc) = c.get("crossed_context_check") {
        let cs = cc.list("contexts");
        let os = cc.list("options");
        if cs.len() < 2 || os.len() < 2 {
            return Err("REJECTED_TAMPER:DEGENERATE_SINGLETON_CARRIER");
        }
        let live = cc.at("live")?;
        let mut crossed = false;
        for c in cs {
            for d in cs {
                for a in os {
                    for b in os {
                        let cell =
                            |x: &Value, y: &Value| -> Result<bool>
                                {
                                    live.at(x.string().ok_or(SCHEMA)?)?.at(y.string().ok_or(SCHEMA)?)?.bool().ok_or(SCHEMA)
                                };
                        crossed |=
                            cell(c, a)? && !cell(c, b)? && cell(d, b)? && !cell(d, a)?;
                    }
                }
            }
        }
        let mut out = verdict(if crossed { REFUTED } else { UNDECIDED });
        out.insert("situational_class",
            Value::from(if crossed {
                    "SITUATIONAL_TYPE_2_CROSSED_CONTEXT"
                } else { "BENIGN_COMPRESSION" }));
        return Ok(out);
    }
    let f2 = c.get("firewall2_check");
    let states = f2.unwrap_or(c).list("states");
    if states.len() < 2 || states.iter().all(|s| s == &states[0]) {
        return Err("REJECTED_TAMPER:DEGENERATE_SINGLETON_CARRIER");
    }
    if states.len() > 4096 { return Err("E-LIMIT:STATES"); }
    if let Some(f) = f2 {
        let mut found = false;
        for s in states {
            found |=
                holds(f.at("law_expr")?, s)? &&
                    !holds(f.at("target_expr")?, s)?;
        }
        let mut out = verdict(if found { REFUTED } else { UNDECIDED });
        out.insert("situational_class",
            Value::from(if found {
                    "SITUATIONAL_TYPE_3_EVALUATIVE_F2"
                } else { "BENIGN_COMPRESSION" }));
        return Ok(out);
    }
    let k = keys(c);
    if mode == "discourse_chain_audit" {
        let steps = c.list("steps");
        let mut refuted = false;
        let mut undecided = false;
        let mut classes = Vec::new();
        let mut audits = Vec::new();
        for step in steps {
            for s in states {
                refuted |=
                    holds(step.at("pre_expr")?, s)? &&
                        !holds(step.at("post_expr")?, s)?;
            }
        }
        for t in c.list("turns") {
            let a =
                steps.iter().find(|s|
                                s.str("id") == t.str("from_step")).ok_or(SCHEMA)?;
            let b =
                steps.iter().find(|s|
                                s.str("id") == t.str("to_step")).ok_or(SCHEMA)?;
            let class =
                if t.str("turn_kind") == Some("therefore_ought") ||
                        (matches!(a.str("stratum"),Some("S1/0ax"|"S1/Std3"|"S2")) &&
                                b.str("stratum") == Some("S3")) {
                    refuted = true;
                    "FIREWALL2_SMUGGLING_TURN"
                } else if matches!(t.str("turn_kind"),Some("however"|"unless"))
                    {
                    let gate = t.get("gate_expr");
                    let concl =
                        t.get("turn_conclusion_expr").unwrap_or(a.at("post_expr")?);
                    let endpoint =
                        |s: &Value, own: &Value, other: &Value, positive: bool|
                            -> Result<bool>
                            {
                                Ok(holds(own.at("pre_expr")?, s)? &&
                                                    holds(own.at("post_expr")?, s)? &&
                                                !holds(other.at("post_expr")?, s)? &&
                                            holds(concl, s)? == positive &&
                                        match gate {
                                            Some(g) => holds(g, s)? == positive,
                                            None => true,
                                        })
                            };
                    let mut found = false;
                    for s in states {
                        if endpoint(s, a, b, true)? {
                            for ss in states {
                                if same_keys(s, ss, &k)? && endpoint(ss, b, a, false)? {
                                    found = true;
                                    break;
                                }
                            }
                        }
                    }
                    if found {
                        if gate.is_some() {
                            "GENUINE_REGIME_TURN"
                        } else { refuted = true; "UNSCOPED_CONTRADICTION" }
                    } else { undecided = true; "TURN_EVIDENCE_UNDECIDED" }
                } else {
                    let mut leak = false;
                    let mut deficit = false;
                    let mut end = false;
                    for s in states {
                        let pre1 = holds(a.at("pre_expr")?, s)?;
                        let post1 = holds(a.at("post_expr")?, s)?;
                        let pre2 = holds(b.at("pre_expr")?, s)?;
                        let post2 = holds(b.at("post_expr")?, s)?;
                        end |= pre1 && !post2;
                        deficit |= post1 && !pre2;
                        leak |= pre1 && post1 && !pre2 && !post2;
                    }
                    if deficit {
                        refuted = true;
                        if leak {
                            "SEAM_LEAK"
                        } else if end {
                            "TURN_EVIDENCE_UNDECIDED"
                        } else { "SEAM_DEFICIT_ONLY" }
                    } else { "SOUND_SEAM" }
                };
            classes.push(Value::from(class));
            audits.push(Value::object(&[("turn_id", t.at("id")?.clone()),
                                ("audit_class", Value::from(class))]));
        }
        let mut out =
            verdict(if refuted {
                    REFUTED
                } else if undecided { UNDECIDED } else { WITNESS });
        out.insert("turn_classes", Value::Array(classes));
        out.insert("turn_audits", Value::Array(audits));
        return Ok(out);
    }
    let concl = c.at("conclusion_expr")?;
    let mut split = None;
    for (i, a) in states.iter().enumerate() {
        if all_prems(c, a, true, None)? && holds(concl, a)? {
            for (j, b) in states.iter().enumerate() {
                if same_keys(a, b, &k)? && all_prems(c, b, true, None)? &&
                        !holds(concl, b)? {
                    split = Some((i, j));
                    break;
                }
            }
        }
        if split.is_some() { break; }
    }
    let mut ablation = Vec::new();
    for p in c.list("premises").iter().filter(|p| !kept(c, p)) {
        let mut essential = false;
        for a in states {
            if all_prems(c, a, false, p.str("id"))? &&
                        holds(p.at("expr")?, a)? && holds(concl, a)? {
                for b in states {
                    if same_keys(a, b, &k)? &&
                                    all_prems(c, b, false, p.str("id"))? &&
                                !holds(p.at("expr")?, b)? && !holds(concl, b)? {
                        essential = true;
                        break;
                    }
                }
            }
        }
        ablation.push(Value::object(&[("premise_id", p.at("id")?.clone()),
                            ("ablation_status",
                                Value::from(if essential {
                                        "SEPARATING_ESSENTIAL"
                                    } else { "REDUNDANT_WITHIN_BOUND" }))]));
    }
    let mut out = verdict(if split.is_some() { REFUTED } else { UNDECIDED });
    out.insert("situational_class",
        Value::from(if split.is_some() {
                "SITUATIONAL_TYPE_1_PREMISE"
            } else { "BENIGN_COMPRESSION" }));
    out.insert("ablation_report", Value::Array(ablation));
    if let Some((i, j)) = split {
        out.insert("fiber_split_witness",
            Value::object(&[("state_holds_index", Value::number(i)),
                            ("state_fails_index", Value::number(j))]));
    }
    Ok(out)
}
/// Universal box on a finite relation, and the greatest invariant subset.
pub fn modal_box(edges: &[(usize, usize)], p: &[bool]) -> Result<Vec<bool>> {
    let mut out = vec![true;p.len()];
    for &(a, b) in edges {
        if a >= p.len() || b >= p.len() { return Err("E-INDEX"); }
        out[a] &= p[b];
    }
    Ok(out)
}
pub fn gfp(edges: &[(usize, usize)], safe: &[bool]) -> Result<Vec<bool>> {
    let mut p = safe.to_vec();
    loop {
        let bx = modal_box(edges, &p)?;
        let next: Vec<bool> =
            p.iter().zip(bx).map(|(a, b)| *a && b).collect();
        if next == p { return Ok(p); }
        p = next;
    }
}
pub fn enriched_nonexpansive(before: &[Vec<Rat>], after: &[Vec<Rat>],
    map: &[usize]) -> Result<bool> {
    if before.len() != map.len() { return Err("E-INDEX"); }
    for i in 0..map.len() {
        for j in 0..map.len() {
            let x =
                after.get(map[i]).and_then(|r|
                                r.get(map[j])).ok_or("E-INDEX")?;
            let y = before[i].get(j).ok_or("E-INDEX")?;
            if x > y { return Ok(false); }
        }
    }
    Ok(true)
}
pub fn competing_clocks(c: &[Rat]) -> Result<bool> {
    if c.len() != 5 { return Err("E-SCHEMA:CLOCKS"); }
    let t = c[0].add(&c[1]);
    Ok(c.iter().all(|r| r.sign() >= 0) &&
            c[2..].iter().all(|limit| t < *limit))
}

pub use crate::finite::{cdcl, lasso, tarjan, SatResult};
pub use crate::certificate::{modal as modal_certificate, WitnessCert};

/// Exact two-component storage gate. Equality-scale order remains equality;
/// changing its sort to ordinary numeric order changes this test's meaning.
pub fn coupled_pair_scale(before: &[Rat], after: &[Rat], weights: &[Rat],
    bound: &Rat, equality_order: bool) -> Result<&'static str> {
    if before.len() != 2 || after.len() != 2 || weights.len() != 2 {
        return Err("E-SCHEMA:PAIR");
    }
    if before.iter().chain(after).chain(weights).chain(core::iter::once(bound)).any(|v|
                v.sign() < 0) {
        return Err("E-SCALE:NEGATIVE");
    }
    let start = before[0].mul(&weights[0]).add(&before[1].mul(&weights[1]));
    let end = after[0].mul(&weights[0]).add(&after[1].mul(&weights[1]));
    let le = |v: &Rat| if equality_order { v == bound } else { v <= bound };
    Ok(if le(&start) && !le(&end) { REFUTED } else { UNDECIDED })
}

#[cfg(test)]
mod finite_tests {
    use super::*;
    #[test]
    fn modal_and_greatest_fixed_point() {
        let edges = [(0, 1), (1, 2), (2, 2)];
        assert_eq!(modal_box(&edges, &[true, true, false]).unwrap(),
        vec![true, false, false]);
        assert_eq!(gfp(&edges, &[true, true, false]).unwrap(),
        vec![false, false, false]);
        assert!(modal_box(&[(0, 3)], &[true, true]).is_err());
    }
    #[test]
    fn enriched_exact_distance() {
        let before =
            vec![vec![Rat::zero(), Rat::integer(3)],
                vec![Rat::integer(3), Rat::zero()]];
        let mut after = before.clone();
        after[0][1] = Rat::integer(2);
        assert!(enriched_nonexpansive(&before, &after, &[0, 1]).unwrap());
        after[0][1] = Rat::integer(4);
        assert!(!enriched_nonexpansive(&before, &after, &[0, 1]).unwrap());
    }
    #[test]
    fn strict_clock_boundary() {
        assert!(!competing_clocks(&[1,1,2,3,4].map(Rat::integer)).unwrap());
        assert!(competing_clocks(&[1,1,3,3,4].map(Rat::integer)).unwrap());
    }
    #[test]
    fn coupled_pair_keeps_scale() {
        let one = Rat::integer(1);
        let zero = Rat::zero();
        assert_eq!(coupled_pair_scale(&[one.clone(),zero.clone()],
        &[zero.clone(),zero.clone()], &[one.clone(),one.clone()], &one,
        false).unwrap(), UNDECIDED);
        assert_eq!(coupled_pair_scale(&[one.clone(),zero.clone()],
        &[zero.clone(),zero], &[one.clone(),one.clone()], &one,
        true).unwrap(), REFUTED);
    }
}
