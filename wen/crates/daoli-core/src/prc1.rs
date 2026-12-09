//! PRC1 execution views; the original envelope is never rewritten or discarded.
use alloc::{collections::BTreeSet, string::ToString, vec, vec::Vec};
use crate::{json::Value as V, rat::Rat, Result, target_b as b, finite};
fn decl<'a>(c: &'a V, id: &str) -> Result<&'a V> {
    c.list("declarations").iter().find(|d|
                d.str("id") == Some(id)).ok_or("E-SCHEMA:UNKNOWN-DECL")
}
fn qdecl<'a>(c: &'a V, q: &V, key: &str) -> Result<&'a V> {
    decl(c, q.text(key)?)
}
fn rats(v: &V) -> Result<Vec<Rat>> {
    v.array()?.iter().map(Rat::from_value).collect()
}
fn bools(v: &V) -> Result<Vec<bool>> {
    v.array()?.iter().map(|v| v.bool().ok_or("E-SCHEMA:BOOL")).collect()
}
fn edges(v: &V) -> Result<Vec<(usize, usize)>> {
    v.array()?.iter().map(|e|
                {
                    let a = e.array()?;
                    if a.len() < 2 { return Err("E-SCHEMA:EDGE"); }
                    Ok((a[0].usize()?, a[a.len() - 1].usize()?))
                }).collect()
}
fn decide(ok: bool, stage: &str) -> &'static str {
    if stage == "witness" {
        if ok { b::WITNESS } else { b::UNDECIDED }
    } else if !ok { b::REFUTED } else { b::UNDECIDED }
}
pub fn execute(c: &V) -> V {
    let mut v = match run(c) { Ok(v) => v, Err(e) => b::verdict(e), };
    let s = v.str("verdict").unwrap_or("");
    let code =
        if s.starts_with("COMPILE_ERROR:") ||
                    s.starts_with("REJECTED_TAMPER:") ||
                matches!(s,"UNMONITORED"|"CONE_BLIND_SPOT") {
            4
        } else if s == "INVALID_INPUT" || s.starts_with("E-") {
            2
        } else if matches!(s,"REFUTED"|"CONTESTED_READING"|"OBSTRUCTED") {
            3
        } else { 0 };
    v.insert("exit_code", V::number(code));
    v
}
fn collect_expr_refs<'a>(
    node: &'a V,
    decl_ids: &BTreeSet<&'a str>,
    bound: &BTreeSet<&'a str>,
    out: &mut Vec<&'a str>,
) {
    match node {
        V::String(s) => {
            let trimmed = s.trim();
            if !trimmed.is_empty() && !bound.contains(trimmed) && decl_ids.contains(trimmed) {
                out.push(trimmed);
            }
            for part in trimmed.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '-')) {
                if !part.is_empty() && !bound.contains(part) && decl_ids.contains(part) {
                    out.push(part);
                }
            }
        }
        V::Array(items) => {
            for item in items {
                collect_expr_refs(item, decl_ids, bound, out);
            }
        }
        V::Object(map) => {
            let op_raw = map
                .get("op")
                .or_else(|| map.get("kind"))
                .and_then(V::string)
                .unwrap_or("");
            let is_quant = op_raw.eq_ignore_ascii_case("forall")
                || op_raw.eq_ignore_ascii_case("exists");
            let is_closed_op = op_raw.eq_ignore_ascii_case("closed")
                || op_raw.eq_ignore_ascii_case("modalclosed")
                || op_raw.eq_ignore_ascii_case("closedrp");
            let empty_bound = BTreeSet::new();
            if is_quant {
                let mut names: Vec<&'a str> = Vec::new();
                if let Some(v) = map.get("var").and_then(V::string) {
                    names.push(v);
                }
                for b in node.list("vars") {
                    if let Some(v) = b.string() {
                        names.push(v);
                    }
                }
                let var_types = match map.get("var_types") {
                    Some(V::Object(m)) => Some(m),
                    _ => None,
                };
                let mut local = bound.clone();
                let mut bound_names: BTreeSet<&'a str> = BTreeSet::new();
                for name in &names {
                    if let Some(vt) = var_types.and_then(|m| m.get(*name)) {
                        collect_expr_refs(vt, decl_ids, &local, out);
                    }
                    local.insert(name);
                    bound_names.insert(name);
                }
                if let Some(vt_map) = var_types {
                    for (k, vt) in vt_map {
                        if !bound_names.contains(k.as_str()) {
                            collect_expr_refs(vt, decl_ids, bound, out);
                        }
                    }
                }
                for field in ["body", "expr"] {
                    if let Some(child) = map.get(field) {
                        collect_expr_refs(child, decl_ids, &local, out);
                    }
                }
                for (k, child) in map {
                    if matches!(
                        k.as_str(),
                        "op" | "kind" | "canon_op" | "body" | "expr" | "var" | "vars"
                            | "var_types" | "_span" | "_var_spans"
                    ) {
                        continue;
                    }
                    let table_ref = matches!(
                        k.as_str(),
                        "predicate" | "pred" | "relation" | "rel" | "summary" | "live" | "indices"
                    ) || (k == "args" && is_closed_op);
                    collect_expr_refs(
                        child,
                        decl_ids,
                        if table_ref { &empty_bound } else { bound },
                        out,
                    );
                }
                return;
            }
            for (k, child) in map {
                if matches!(k.as_str(), "op" | "kind" | "canon_op" | "_span" | "_var_spans") {
                    continue;
                }
                let table_ref = matches!(
                    k.as_str(),
                    "predicate" | "pred" | "relation" | "rel" | "summary" | "live" | "indices"
                ) || (k == "args" && is_closed_op);
                collect_expr_refs(
                    child,
                    decl_ids,
                    if table_ref { &empty_bound } else { bound },
                    out,
                );
            }
        }
        _ => {}
    }
}
fn has_valid_reading_metadata(d: &V) -> bool {
    let has_span = d
        .get("src_span")
        .and_then(V::string)
        .is_some_and(|s| !s.trim().is_empty());
    if !has_span {
        return false;
    }
    match d.get("delta_premise") {
        Some(V::String(s)) => !s.trim().is_empty(),
        Some(V::Array(items)) => items.iter().any(|it| {
            it.string().is_some_and(|s| !s.trim().is_empty())
                || matches!(it, V::Object(m) if !m.is_empty())
        }),
        Some(V::Object(m)) => !m.is_empty(),
        _ => false,
    }
}
pub(crate) fn static_check(c: &V) -> Result<()> {
    let ds = c.list("declarations");
    let decl_ids: BTreeSet<&str> = ds.iter().filter_map(|d| d.str("id")).collect();
    for d in ds {
        if d.flag("eternal_from_prefix") {
            return Err("COMPILE_ERROR:F1_ETERNAL_FROM_PREFIX");
        }
        if d.str("kind") == Some("offer") && d.get("lean_anchors").is_some() {
            return Err("REJECTED_TAMPER:STRATUM3_LEAN_ANCHOR_FORBIDDEN");
        }
        if d.str("kind") == Some("reading") && !has_valid_reading_metadata(d) {
            return Err("REJECTED_TAMPER:MISSING_DELTA_PREMISE");
        }
        if matches!(d.str("stratum"),Some("S1/0ax"|"S1/Std3")) &&
                d.str("target_stratum") == Some("S3") {
            return Err("COMPILE_ERROR:NORMATIVE_ENTAILMENT_FORBIDDEN");
        }
    }
    for d in ds.iter().filter(|d| matches!(d.str("kind"),Some("claim"|"law")))
        {
        let mut needed = BTreeSet::new();
        let mut todo: Vec<&str> = Vec::new();
        for imp in d.list("imports") {
            todo.push(imp.string().ok_or("E-SCHEMA:IMPORT")?);
        }
        let mut seen = BTreeSet::new();
        if let Some(V::Object(aliases)) = d.get("aliases") {
            for a in aliases.values() {
                if let Some(r) = a.get("ref") {
                    todo.push(r.string().ok_or("E-SCHEMA:IMPORT")?);
                }
                for v in a.list("V_set") {
                    needed.insert(v.string().ok_or("E-SCHEMA:V-SET")?.to_string());
                }
            }
        }
        let empty_bound = BTreeSet::new();
        for field in ["expr", "premises", "conclusion", "body"] {
            if let Some(node) = d.get(field) {
                collect_expr_refs(node, &decl_ids, &empty_bound, &mut todo);
            }
        }
        while let Some(id) = todo.pop() {
            if Some(id) == d.str("id") { continue; }
            if !seen.insert(id) { continue; }
            let source = decl(c, id)?;
            if source.str("kind") == Some("reading") ||
                    source.str("stratum") == Some("U") {
                return Err("COMPILE_ERROR:READ_IMPORT");
            }
            if source.str("kind") == Some("offer") {
                needed.insert(id.into());
            }
            for v in source.list("V_set") {
                needed.insert(v.string().ok_or("E-SCHEMA:V-SET")?.into());
            }
            for imp in source.list("imports") {
                todo.push(imp.string().ok_or("E-SCHEMA:IMPORT")?);
            }
            for field in ["expr", "premises", "conclusion", "body"] {
                if let Some(node) = source.get(field) {
                    collect_expr_refs(node, &decl_ids, &empty_bound, &mut todo);
                }
            }
        }
        let actual: BTreeSet<_> =
            d.list("V_set").iter().filter_map(V::string).collect();
        if needed.iter().any(|v| !actual.contains(v.as_str())) {
            return Err("COMPILE_ERROR:TAINT_ERASURE");
        }
    }
    Ok(())
}
fn observe(map: &V, state: &V) -> Result<V> {
    if map.string() == Some("identity") { return Ok(state.clone()); }
    if let V::Array(rows) = map { return rows.get(state.usize()?).cloned().ok_or("E-INDEX"); }
    if let Some(field) = map.str("field") { return Ok(state.at(field)?.clone()); }
    if let Some(fields) = map.get("fields") {
        let mut out = V::object(&[]);
        for f in fields.array()? {
            let key = f.string().ok_or("E-SCHEMA:FIELD")?;
            out.insert(key, state.at(key)?.clone());
        }
        return Ok(out);
    }
    map.at(&crate::json::stringify(state)).cloned()
}

fn mapping_keys<'a>(value: &'a V, keys: &mut BTreeSet<&'a str>) {
    match value {
        V::Object(obj) => for (key, child) in obj {
            keys.insert(key);
            mapping_keys(child, keys);
        },
        V::Array(items) => for item in items { mapping_keys(item, keys); },
        _ => {}
    }
}

// Match PRC1's explicit field selectors and implicit mentions of raw state.
fn rule_is_observable(
    spec: &V, mapping: &V, system: Option<&V>, monitor: &V, observed: &[(&str, Vec<V>)],
) -> bool {
    let mut visible = BTreeSet::from(["obs"]);
    visible.extend(mapping.str("field"));
    visible.extend(mapping.list("fields").iter().filter_map(V::string));
    let tokens = observed.iter().flat_map(|(_, prefix)| prefix).chain(mapping.array().unwrap_or(&[]));
    for token in tokens {
        if matches!(token, V::Object(_)) { mapping_keys(token, &mut visible); }
    }

    let mut declared = BTreeSet::new();
    for container in system.into_iter().chain(system.and_then(|sys| sys.get("carrier"))) {
        for key in ["state_keys", "state_fields", "raw_state_keys"] {
            declared.extend(container.str(key));
            declared.extend(container.list(key).iter().filter_map(V::string));
        }
        declared.extend(container.str("raw_state_key"));
    }
    let mut raw = declared.clone();
    raw.extend(["state", "raw_state"]);
    for (stream, prefix) in observed {
        for row in monitor.list(stream).iter().take(prefix.len()) {
            if let V::Object(obj) = row { raw.extend(obj.keys().map(|key| key.as_str())); }
            for key in ["state", "raw_state"] {
                if let Some(state) = row.get(key) { mapping_keys(state, &mut raw); }
            }
        }
    }
    let hidden = |word: &str| raw.contains(word) && !visible.contains(word);
    let predicates = system.and_then(|s| s.get("predicates"));
    let mut todo = vec![(spec, true)];
    while let Some((value, top)) = todo.pop() {
        match value {
            V::Object(obj) => for (key, child) in obj {
                if hidden(key) { return false; }
                if matches!(key.as_str(), "field" | "key" | "obs_key" | "state_key" | "reads" |
                        "fields" | "raw_state_key" | "state_keys") {
                    let fields = child.array().unwrap_or(core::slice::from_ref(child));
                    if !fields.iter().all(|f| f.string().is_some_and(|name| visible.contains(name))) {
                        return false;
                    }
                }
                if top && matches!(key.as_str(), "premise" | "premise_id" | "predicate" | "claim_target" | "proof_target")
                    && child.string().is_some_and(|p| !declared.contains(p) && predicates.is_some_and(|ps| ps.get(p).is_some())) {
                    continue;
                }
                todo.push((child, false));
            },
            V::Array(items) => todo.extend(items.iter().map(|child| (child, false))),
            V::String(s) => if s.split(|c: char| c != '_' && !c.is_alphanumeric()).any(|word| !word.is_empty() && hidden(word)) { return false; },
            _ => {}
        }
    }
    true
}

fn architectural(c: &V, q: &V, m: &V, spec: &V) -> Result<V> {
    let inv = m.list("premise_inventory");
    let names: BTreeSet<_> = inv.iter().map(|v| v.string().ok_or("E-SCHEMA:PREMISE")).collect::<Result<_>>()?;
    let finish = |verdict, fields: &[(&str,V)]| {
        let mut result = b::verdict(verdict);
        result.insert("overall_certification", V::from("NEVER_CERTIFIED_BY_FINITE_LOGS"));
        result.insert("monitor_id", m.get("id").cloned().unwrap_or(V::Null));
        result.insert("premise_inventory", V::Array(inv.to_vec()));
        for (k,v) in fields { result.insert(k,v.clone()); }
        Ok(result)
    };
    let missing = |ids: BTreeSet<&str>| finish("UNMONITORED", &[("missing_premises", V::Array(ids.into_iter().map(V::from).collect()))]);
    let mut sources: BTreeSet<_> = m.list("imports").iter().filter_map(V::string).collect();
    for obj in [m, q, spec] {
        for key in ["law_id","claim_id","target_law_id","target_claim_id"] {
            sources.extend(obj.str(key));
        }
    }
    let ds = c.list("declarations");
    for d in ds {
        if d.str("kind") == Some("claim") && d.str("monitor_id") == m.str("id") { sources.extend(d.str("id")); }
    }
    if sources.is_empty() {
        let mut laws = ds.iter().filter(|d| d.str("kind")==Some("law"));
        if let (Some(law),None) = (laws.next(),laws.next()) { sources.extend(law.str("id")); }
    }
    let map = m.str("obs_map_id").and_then(|id| decl(c,id).ok());
    let sys_id = m.str("system_id").or_else(|| map.and_then(|d| d.str("source")));
    sources.extend(sys_id);
    let mut required: BTreeSet<_> = m.list("declared_premises").iter().filter_map(V::string).collect();
    for id in sources {
        let d = decl(c,id)?;
        for p in d.list("declared_premises").iter().chain(d.list("premises")) {
            required.insert(p.string().or_else(|| ["id","premise_id","name","op"].iter().find_map(|k|p.str(k))).ok_or("E-SCHEMA:PREMISE")?);
        }
    }
    let absent: BTreeSet<_> = required.difference(&names).copied().collect();
    if !absent.is_empty() { return missing(absent); }
    let Some(map) = map.filter(|m| m.str("map_kind")==Some("obs")) else {
        return finish("UNMONITORED",&[("reason",V::from("Missing observation map"))]);
    };
    let mapping = map.get("mapping");
    if matches!(mapping,None|Some(V::Null)) || matches!(mapping,Some(V::Array(a)) if a.is_empty())
        || matches!(mapping,Some(V::Object(o)) if o.is_empty()) {
        return finish("UNMONITORED",&[("reason",V::from("Missing observation map"))]);
    }
    if map.str("source").is_some_and(|s|Some(s)!=sys_id) {
        return finish("UNMONITORED",&[("reason",V::from("Observation map belongs to another system"))]);
    }
    let mapping = mapping.ok_or("E-SCHEMA:MAP")?;
    let premise = spec.str("premise_id").or_else(||spec.str("premise")).or_else(||spec.str("predicate"))
        .or_else(|| if names.len()==1 { names.first().copied() } else { None });
    let invalid = |reason| {
        let mut result = b::verdict("INVALID_INPUT");
        result.insert("overall_certification", V::from("NEVER_CERTIFIED_BY_FINITE_LOGS"));
        result.insert("reason", V::from(reason));
        Ok(result)
    };
    if spec.flag("peeks_raw_state") { return finish("REJECTED_TAMPER:HIDDEN_STATE_PEEK",&[]); }
    let n = m.get("horizon_T").map(V::usize).transpose()?.unwrap_or(0).saturating_add(1);
    let mut observed = Vec::new();
    for stream in ["trajectory", "twin_trajectory"] {
        let mut prefix = Vec::new();
        let limit = if stream == "trajectory" { n } else { usize::MAX };
        for (i,row) in m.list(stream).iter().take(limit).enumerate() {
            if row.get("t").is_some_and(|t| t.usize() != Ok(i)) {
                return invalid("Trace times must start at zero and be consecutive");
            }
            let x = if let Some(state) = row.get("state").or_else(||row.get("reserve")) {
                let x = observe(mapping,state)?;
                if row.get("obs").is_some_and(|o| *o != x) {
                    return invalid("Recorded observation disagrees with the observation map");
                }
                x
            } else if let Some(obs) = row.get("obs") {
                if matches!(mapping, V::Array(xs) if !xs.contains(obs)) {
                    return invalid("Observation outside the image of the finite table");
                }
                obs.clone()
            } else { return invalid("Trace row requires a state or observation"); };
            prefix.push(x);
        }
        observed.push((stream, prefix));
    }
    let system = sys_id.and_then(|id| decl(c,id).ok());
    if !rule_is_observable(spec, mapping, system, m, &observed) {
        return finish("REJECTED_TAMPER:HIDDEN_STATE_PEEK", &[]);
    }
    let predicates = system.and_then(|d| d.get("predicates"));
    let mut tables = alloc::collections::BTreeMap::new();
    for name in inv.iter().filter_map(V::string) {
        let mut seen = alloc::collections::BTreeMap::new();
        if let Some(values) = predicates.and_then(|p|p.get(name)) {
            for (i,truth) in bools(values)?.into_iter().enumerate() {
                let obs = observe(mapping,&V::number(i))?;
                if seen.insert(crate::json::stringify(&obs),truth).is_some_and(|old| old != truth) {
                    return finish("CONE_BLIND_SPOT",&[("premise_id",V::from(name)),("observation",obs)]);
                }
            }
            tables.insert(name,seen.clone());
        }
        for (stream, prefix) in &observed {
            for (row, obs) in m.list(stream).iter().zip(prefix) {
                let truth = match row.get("premise_truth") {
                    Some(V::Object(table)) => table.get(name),
                    value if Some(name) == premise => value,
                    _ => continue,
                }.or_else(||row.get("state").and_then(|state|state.get(name))).and_then(V::bool);
                if let Some(t) = truth {
                    if seen.insert(crate::json::stringify(obs),t).is_some_and(|old| old != t) {
                        return finish("CONE_BLIND_SPOT",&[("premise_id",V::from(name)),("observation",obs.clone())]);
                    }
                }
            }
        }
    }
    let proof = m.str("lean_proof_ref").unwrap_or("").trim();
    if proof.is_empty() { return finish("REJECTED_TAMPER:FORBIDDEN_SILENT_ARCH_ENFORCED",&[]); }
    let target = spec.str("claim_target").or_else(||m.str("claim_target")).or(premise);
    let proof_target = spec.str("proof_target").or_else(||m.str("proof_target")).or(target);
    if !matches!(proof, "archEnforced_slack_handoff" | "Becoming.PremiseRecognition.archEnforced_slack_handoff")
        || target != Some("SlackSafeHandoff") || proof_target != target
        || premise.is_some_and(|p| Some(p) != target) || !names.contains("SlackSafeHandoff") {
        return finish("REJECTED_TAMPER:ARCH_PROOF_MISMATCH",&[]);
    }
    let mut others = names;
    others.remove("SlackSafeHandoff");
    let absent = others.iter().copied().filter(|p| !tables.contains_key(p)).collect::<BTreeSet<_>>();
    if !absent.is_empty() { return missing(absent); }
    let mut result = finish("ACCEPTED_ARCH_ENFORCED",&[("lean_proof_ref",V::from(proof)),("premise_id",V::from("SlackSafeHandoff"))])?;
    if others.is_empty() { return Ok(result); }
    for (stream,prefix) in observed {
        for (i,obs) in prefix.iter().enumerate() {
            let key = crate::json::stringify(obs);
            for &name in &others {
                match tables[name].get(&key) {
                    Some(true) => (),
                    Some(false) => return finish(b::REFUTED,&[("premise_id",V::from(name)),("t_refuted",V::number(i)),("prefix",V::Array(prefix[..=i].to_vec())),("trace_source",V::from(stream))]),
                    None => return finish("UNMONITORED",&[("premise_id",V::from(name)),("reason",V::from("Observation outside premise table"))]),
                }
            }
        }
        if stream=="trajectory" { result.insert("prefix",V::Array(prefix)); }
    }
    if m.list("trajectory").len()<n { return finish("UNMONITORED",&[("reason",V::from("Incomplete observation prefix"))]); }
    result.insert("monitored_premises",V::Array(others.into_iter().map(V::from).collect()));
    Ok(result)
}

fn monitor(c: &V, q: &V) -> Result<V> {
    let m = qdecl(c, q, "monitor_id")?;
    let spec = m.at("monitor_spec")?;
    if spec.str("mode").or_else(||spec.str("kind")) == Some("ARCH_ENFORCED") {
        return architectural(c,q,m,spec);
    }
    let inv = m.list("premise_inventory");
    if m.str("obs_map_id").is_none() ||
            m.list("declared_premises").iter().any(|p| !inv.contains(p)) {
        return Ok(b::verdict("UNMONITORED"));
    }
    let s = decl(c, m.text("system_id")?)?;
    let map = decl(c, m.text("obs_map_id")?)?;
    if let Some(pred) =
            spec.str("predicate").or_else(|| spec.str("target_predicate")) {
        let p = bools(s.at("predicates")?.at(pred)?)?;
        let obs = map.at("mapping")?.array()?;
        if obs.len() != p.len() { return Err("E-INDEX"); }
        for i in 0..p.len() {
            for j in 0..p.len() {
                if obs[i] == obs[j] && p[i] != p[j] {
                    return Ok(b::verdict("CONE_BLIND_SPOT"));
                }
            }
        }
    }
    let trajectory = m.list(q.str("trace").unwrap_or("trajectory"));
    if spec.str("kind") == Some("bounded_linear_reserve") {
        let max = Rat::from_value(spec.at("drainMax")?)?;
        for pair in trajectory.windows(2) {
            if Rat::from_value(pair[0].at("reserve")?)?.sub(&Rat::from_value(pair[1].at("reserve")?)?)
                    > max {
                return Ok(b::verdict(b::REFUTED));
            }
        }
    }
    Ok(b::verdict(if q.str("kind") == Some("twin_prefix") {
                b::UNDECIDED
            } else { "UNDECIDED" }))
}
fn run(c: &V) -> Result<V> {
    static_check(c)?;
    let q = c.at("query")?;
    let stage = c.str("stage").unwrap_or("refute");
    let kind = q.text("kind")?;
    if kind == "static_check" { return Ok(b::verdict("PASSED_TYPECHECK")); }
    if kind == "monitor" || kind == "twin_prefix" { return monitor(c, q); }
    if stage == "schema_check" { return Ok(b::verdict("ACCEPTED_S3_OFFER")); }
    if stage == "compiler_typecheck" { return Ok(b::verdict(b::UNDECIDED)); }
    if kind == "reading_lock" {
        let rs: Vec<_> =
            c.list("declarations").iter().filter(|d|
                        d.str("kind") == Some("reading")).collect();
        let contested =
            rs.iter().any(|r| r.str("reading_role") == Some("rival")) &&
                rs.iter().any(|r| r.str("reading_role") == Some("orthodox"));
        return Ok(b::verdict(if contested {
                        "CONTESTED_READING"
                    } else { b::UNDECIDED }));
    }
    if matches!(kind,"diagonal"|"continuous_periphery") {
        return Ok(b::verdict(b::DELEGATE));
    }
    if kind == "competing_clocks" {
        let s = qdecl(c, q, "system_id")?;
        let xs = rats(s.at("clocks")?)?;
        return Ok(b::verdict(decide(b::competing_clocks(&xs)?, stage)));
    }
    if kind == "coupled_pair" ||
            (kind == "ablation" && q.get("pair_id").is_some()) {
        return coupled(c, q, stage);
    }
    if kind == "standpoint" {
        let law = qdecl(c, q, "law_id")?;
        let mut ok = true;
        for d in law.list("val_obj_decls") {
            for row in d.list("table") {
                ok &= bools(row)?.iter().all(|b| *b);
            }
        }
        return Ok(b::verdict(decide(ok, stage)));
    }
    if kind == "param_indep" {
        let law = qdecl(c, q, "law_id")?;
        let cert = law.at("param_indep_cert")?;
        let good = cert.clone();
        let mut bad = cert.clone();
        bad.insert("v", cert.at("v0")?.clone());
        let eval = |e: &V, s: &V| legacy_eval(e, s);
        let mut pre = true;
        for p in law.list("premises") {
            pre &= eval(p, &good)? && eval(p, &bad)?;
        }
        let found =
            pre && eval(law.at("conclusion")?, &good)? &&
                !eval(law.at("conclusion")?, &bad)?;
        return Ok(b::verdict(if found { b::REFUTED } else { b::UNDECIDED }));
    }
    let s = qdecl(c, q, "system_id")?;
    let n =
        s.at("carrier")?.get("n").and_then(|v|
                        v.usize().ok()).or_else(||
                    q.get("bound_n").and_then(|v| v.usize().ok())).unwrap_or(0);
    if n < 2 {
        return Ok(b::verdict("REJECTED_TAMPER:DEGENERATE_SINGLETON_CARRIER"));
    }
    if n > 4096 { return Err("E-LIMIT:STATES"); }
    match kind {
        "quotient_blindness" | "exact_summary" => {
            let obs =
                q.str("obs_map_id").map(|id|
                                        decl(c,
                                            id)).transpose()?.and_then(|d|
                            d.get("mapping")).or_else(|| s.get("obs"));
            let ps = s.at("predicates")?;
            let name =
                q.str("predicate").or_else(||
                            q.get("goal").and_then(|v|
                                    v.str("predicate"))).unwrap_or("P");
            let mut split = false;
            if kind == "exact_summary" {
                let obs = obs.ok_or("E-SCHEMA:OBS")?.array()?;
                if obs.len() != n { return Err("E-INDEX"); }
                for i in 0..n {
                    for j in 0..n {
                        if obs[i] == obs[j] {
                            if let V::Object(m) = ps {
                                for p in m.values() {
                                    if let Ok(rows) = p.array() {
                                        for row in rows {
                                            if let Ok(r) = row.array() {
                                                if r.len() == n { split |= r[i] != r[j]; }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            } else {
                let p =
                    bools(ps.get(name).or_else(||
                                                ps.get("P")).or_else(||
                                            ps.get("way")).ok_or("E-SCHEMA:PREDICATE")?)?;
                let e =
                    if let Some(o) = obs {
                        let o = o.array()?;
                        if o.len() != n { return Err("E-INDEX"); }
                        (0..n).flat_map(|i|
                                    (0..n).filter_map(move |j|
                                            if o[i] == o[j] { Some((i, j)) } else { None })).collect()
                    } else {
                        let r = s.at("relations")?;
                        let rel =
                            q.get("goal").and_then(|v| v.str("rel")).unwrap_or("R");
                        let table =
                            r.get(rel).or_else(||
                                            if let V::Object(m) = r {
                                                m.values().next()
                                            } else { None }).ok_or("E-SCHEMA:RELATION")?;
                        edges(table)?
                    };
                for (a, bb) in e {
                    if a >= p.len() || bb >= p.len() { return Err("E-INDEX"); }
                    split |= p[a] && !p[bb];
                }
            }
            Ok(b::verdict(decide(!split, stage)))
        }
        "anti_ranking" => {
            let live =
                s.get("live").or_else(||
                                        s.get("predicates").and_then(|v|
                                                v.get("live"))).ok_or("E-SCHEMA:MISSING-FIELD")?.array()?;
            let mut crossed = false;
            for a in live {
                for bb in live {
                    let a = bools(a)?;
                    let bb = bools(bb)?;
                    if a.len() != n || bb.len() != n { return Err("E-INDEX"); }
                    for i in 0..n {
                        for j in 0..n {
                            crossed |= a[i] && !a[j] && bb[j] && !bb[i];
                        }
                    }
                }
            }
            Ok(b::verdict(decide(!crossed, stage)))
        }
        "open_future" => {
            let e =
                edges(s.at("relations")?.at(q.str("relation").unwrap_or("R"))?)?;
            let start =
                s.get("initial").map(V::usize).transpose()?.unwrap_or(0);
            let reach = finite::reachable(n, &e, start)?;
            let mut trap = vec![false;n];
            for t in s.list("trap") {
                let t = t.usize()?;
                if t >= n { return Err("E-INDEX"); }
                trap[t] = true;
            }
            if stage == "witness_verify" {
                let wit = q.at("witness")?;
                let traps =
                    wit.at("Trap")?.array()?.iter().map(V::usize).collect::<Result<Vec<_>>>()?;
                if e.iter().any(|(a, b)|
                            traps.contains(a) && !traps.contains(b)) {
                    return Ok(b::verdict("REJECTED_TAMPER:TRAP_NOT_FORWARD_CLOSED"));
                }
            }
            let targets = s.list("targets");
            let mut fail = false;
            for target in targets {
                let mut can = vec![false;n];
                for i in 0..n {
                    let rr = finite::reachable(n, &e, i)?;
                    can[i] =
                        target.array()?.iter().any(|j|
                                j.usize().ok().is_some_and(|j| j < n && rr[j]));
                }
                fail |= (0..n).any(|i| reach[i] && !can[i]);
            }
            let mut out = b::verdict(decide(!fail, stage));
            if fail {
                let target =
                    targets.iter().find(|target|
                                    (0..n).any(|i|
                                            reach[i] &&
                                                finite::reachable(n, &e,
                                                        i).is_ok_and(|r|
                                                        !target.array().unwrap_or(&[]).iter().any(|v|
                                                                    v.usize().ok().is_some_and(|j|
                                                                            j < n && r[j]))))).ok_or("E-INDEX")?;
                let avoid: Vec<_> =
                    (0..n).map(|i|
                                !target.array().unwrap_or(&[]).contains(&V::number(i))).collect();
                if let Some((u, v)) = finite::lasso(n, &e, start, &avoid)? {
                    out.insert("lasso",
                        V::object(&[("u",
                                            V::Array(u.into_iter().map(V::number).collect())),
                                        ("v", V::Array(v.into_iter().map(V::number).collect()))]));
                }
            }
            Ok(out)
        }
        "modal_closed" => {
            let relations = s.at("relations")?;
            if let V::Object(m) = relations {
                if m.values().all(|r| r.array().is_ok_and(|a| a.is_empty())) {
                    return Ok(b::verdict("REJECTED_TAMPER:VACUOUS_EMPTY_RELATION"));
                }
            }
            Ok(b::verdict(b::UNDECIDED))
        }
        "ablation" => ablation(c, q, s, n),
        "bounded_synthesis" => synthesis(c, q, n),
        _ => Err("E-TARGET-B:UNSUPPORTED"),
    }
}
fn legacy_eval(e: &V, state: &V) -> Result<bool> {
    fn conv(e: &V) -> V {
        match e {
            V::String(s) =>
                V::object(&[("op", V::from("var")),
                                ("name", V::String(s.clone()))]),
            V::Number(_) | V::Bool(_) =>
                V::object(&[("op", V::from("const")), ("value", e.clone())]),
            V::Object(m) =>
                V::Object(m.iter().map(|(k, v)|
                                (k.clone(),
                                    if matches!(k.as_str(),"left"|"right"|"arg") {
                                        conv(v)
                                    } else { v.clone() })).collect()),
            _ => e.clone(),
        }
    }
    b::eval(&conv(e), state)?.boolean()
}
fn le(a: &Rat, b: &Rat, sort: &str) -> bool {
    if sort == "natEqScale" { a == b } else { a <= b }
}
fn coupled(c: &V, q: &V, stage: &str) -> Result<V> {
    let pair = qdecl(c, q, "pair_id")?;
    let systems =
        [decl(c, pair.text("left_sys")?)?, decl(c, pair.text("right_sys")?)?];
    let sort = pair.str("scale_sort").unwrap_or("natOrderedScale");
    if !matches!(sort,"natOrderedScale"|"natEqScale"|"ratOrderedScale") {
        return Err("E-SCALE:UNSUPPORTED");
    }
    let weights =
        if let Some(w) = pair.get("weights") {
            rats(w)?
        } else { vec![Rat::integer(1),Rat::integer(1)] };
    if weights.len() != 2 { return Err("E-SCHEMA:WEIGHTS"); }
    let bound = Rat::from_value(pair.at("bound_R")?)?;
    let allow = pair.at("allowed")?;
    let guard = allow.str("guard").unwrap_or("all");
    if !matches!(guard,"all"|"none"|"draw_le_supply"|"neutral") {
        return Err("E-SCHEMA:GUARD");
    }
    let mut eligible = false;
    let mut bad = false;
    let mut witness = V::Null;
    for row in allow.list("steps") {
        let before = row.at("before")?.array()?;
        let after = row.at("after")?.array()?;
        let action = row.at("action")?.array()?;
        if before.len() != 2 || after.len() != 2 || action.len() != 2 {
            return Err("E-INDEX");
        }
        let mut start = Rat::zero();
        let mut draw = Rat::zero();
        let mut supply = Rat::zero();
        let mut successors = Vec::new();
        let mut storages = Vec::new();
        for (j, sys) in systems.iter().enumerate() {
            let a = action[j].usize()?;
            let x = before[j].usize()?;
            let y = after[j].usize()?;
            let storage = rats(sys.at("storage")?)?;
            start =
                start.add(&storage.get(x).ok_or("E-INDEX")?.mul(&weights[j]));
            storage.get(y).ok_or("E-INDEX")?;
            let mut next = Vec::new();
            for edge in sys.at("relations")?.at("step")?.array()? {
                let edge = edge.array()?;
                if edge.len() != 3 { return Err("E-SCHEMA:STEP"); }
                let z = edge[2].usize()?;
                storage.get(z).ok_or("E-INDEX")?;
                if edge[0].usize()? == x && edge[1].usize()? == a {
                    next.push(z);
                }
            }
            if !next.contains(&y) {
                return Err("E-COUPLED:UNREPLAYABLE-STEP");
            }
            successors.push(next);
            storages.push(storage);
            let output =
                sys.at("out")?.array()?.get(x).ok_or("E-INDEX")?.array()?.get(a).ok_or("E-INDEX")?.usize()?;
            let amount =
                |key: &str| -> Result<Rat>
                    {
                        Rat::from_value(sys.at(key)?.array()?.get(a).ok_or("E-INDEX")?.array()?.get(output).ok_or("E-INDEX")?)
                    };
            draw = draw.add(&amount("draw")?.mul(&weights[j]));
            supply = supply.add(&amount("supply")?.mul(&weights[j]));
        }
        if guard == "none" ||
                row.get("allowed").and_then(V::bool) == Some(false) {
            continue;
        }
        if matches!(guard,"draw_le_supply"|"neutral") &&
                !le(&draw, &supply, sort) {
            continue;
        }
        if le(&start, &bound, sort) {
            eligible = true;
            for &x in &successors[0] {
                for &y in &successors[1] {
                    let end =
                        storages[0][x].mul(&weights[0]).add(&storages[1][y].mul(&weights[1]));
                    if !le(&end, &bound, sort) {
                        bad = true;
                        witness =
                            V::object(&[("before", V::Array(before.to_vec())),
                                            ("action", V::Array(action.to_vec())),
                                            ("after", V::Array(vec![V::number(x),V::number(y)])),
                                            ("storage_before", start.wire()),
                                            ("storage_after", end.wire())]);
                    }
                }
            }
        }
    }
    let result =
        if stage == "ablation" {
            if bad {
                "SEPARATING_ESSENTIAL"
            } else { "REDUNDANT_WITHIN_BOUND" }
        } else if stage == "run" {
            if bad { "OBSTRUCTED" } else { b::UNDECIDED }
        } else if eligible { decide(!bad, stage) } else { b::UNDECIDED };
    let mut out = b::verdict(result);
    if bad { out.insert("witness", witness); }
    Ok(out)
}
fn formula(e: &V, s: &V, p: &[bool]) -> Result<bool> {
    let rel = |name: &str| edges(s.at("relations")?.at(name)?);
    Ok(match e.text("op")? {
            "pred_at" => *p.get(e.at("state")?.usize()?).ok_or("E-INDEX")?,
            "edge" =>
                rel(e.text("rel")?)?.contains(&(e.at("x")?.usize()?,
                            e.at("y")?.usize()?)),
            "closed" =>
                rel(e.text("rel")?)?.iter().all(|&(a, b)| !p[a] || p[b]),
            "or" =>
                formula(e.at("left")?, s, p)? ||
                    formula(e.at("right")?, s, p)?,
            _ => return Err("E-ABLATION:UNSUPPORTED"),
        })
}
fn ablation(c: &V, q: &V, s: &V, n: usize) -> Result<V> {
    if n > 16 { return Ok(b::verdict(b::UNDECIDED)); }
    let law = qdecl(c, q, "law_id")?;
    let omit = q.text("ablate")?;
    let mut essential = false;
    let mut inhabited = false;
    for mask in 0..(1usize << n) {
        let p: Vec<_> = (0..n).map(|i| mask & (1 << i) != 0).collect();
        let mut all = true;
        for prem in law.list("premises") {
            if prem.str("id") != Some(omit) { all &= formula(prem, s, &p)?; }
        }
        let omitted =
            law.list("premises").iter().find(|prem|
                            prem.str("id") ==
                                Some(omit)).ok_or("E-ABLATION:UNKNOWN-PREMISE")?;
        let full = all && formula(omitted, s, &p)?;
        let conclusion = formula(law.at("conclusion")?, s, &p)?;
        if full && !conclusion { return Err("E-ABLATION:BASE-COUNTERMODEL"); }
        inhabited |= full;
        essential |= all && !conclusion;
    }
    Ok(b::verdict(if !inhabited {
                "ABLATION_UNDECIDED"
            } else if essential {
                "SEPARATING_ESSENTIAL"
            } else { "REDUNDANT_WITHIN_BOUND" }))
}
fn synthesis(c: &V, q: &V, n: usize) -> Result<V> {
    if n > 12 { return Err("E-LIMIT:SAT"); }
    let law = qdecl(c, q, "law_id")?;
    let conclusion = law.at("conclusion")?;
    if conclusion.str("op") != Some("forall_p") {
        return Err("E-SYNTHESIS:UNSUPPORTED-CONCLUSION");
    }
    let predicate = conclusion.text("predicate")?;
    let mut relation = None;
    for prem in law.list("premises") {
        if let Some(r) = prem.str("rel") {
            if relation.is_some_and(|old| old != r) {
                return Err("E-SYNTHESIS:MULTI-RELATION");
            }
            relation = Some(r);
        }
        if prem.str("predicate").is_some_and(|p| p != predicate) {
            return Err("E-SYNTHESIS:MULTI-PREDICATE");
        }
    }
    let r = |i: usize, j: usize| (i * n + j + 1) as i32;
    let p = |i: usize| (n * n + i + 1) as i32;
    let mut cs = vec![];
    for prem in law.list("premises") {
        match prem.text("op")? {
            "irreflexive" => for i in 0..n { cs.push(vec![-r(i,i)]); },
            "serial" =>
                for i in 0..n { cs.push((0..n).map(|j| r(i, j)).collect()); },
            "asymmetric" =>
                for i in 0..n {
                    for j in 0..n { cs.push(vec![-r(i,j),-r(j,i)]); }
                },
            "closed" =>
                for i in 0..n {
                    for j in 0..n { cs.push(vec![-p(i),-r(i,j),p(j)]); }
                },
            "exists_p" => cs.push((0..n).map(p).collect()),
            _ => return Err("E-SYNTHESIS:UNSUPPORTED-PREMISE"),
        }
    }
    cs.push((0..n).map(|i| -p(i)).collect());
    let result = finite::cdcl(n * n + n, &cs, 2_000_000)?;
    let mut out =
        b::verdict(if matches!(result,finite::SatResult::Sat(_)) {
                b::REFUTED
            } else { b::UNDECIDED });
    if let finite::SatResult::Sat(model) = result {
        out.insert("model",
            V::object(&[("n", V::number(n)),
                            ("relation",
                                V::Array((0..n).flat_map(|i|
                                                (0..n).filter_map({
                                                        let model = &model;
                                                        move |j|
                                                            if model[i * n + j] {
                                                                Some(V::Array(vec![V::number(i),V::number(j)]))
                                                            } else { None }
                                                    })).collect())),
                            ("predicate",
                                V::Array(model[n *
                                                            n..].iter().map(|&b| V::Bool(b)).collect()))]));
    }
    Ok(out)
}
