#![cfg(feature = "legacy-stack")]
//! Peers are opened read-only and are never compiled into production code.
use std::{fs, path::PathBuf};
use daoli_core::{
    json::{self, Value as V},
    tri_surface, schema_v4, target_b, prc1,
};
fn peer(train: &str, file: &str) -> PathBuf {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let promoted = format!("daoli/{file}");
    let empirical_tail = format!("empirical/guarded-alignment-runtime/guarded_alignment/{file}");
    let mirror_tail = format!("mirror/guarded_alignment/{file}");
    let tail = format!("experiments/guarded-alignment-runtime/guarded_alignment/{file}");
    [
        root.join(&promoted),
        root.join(&empirical_tail),
        root.join(&mirror_tail),
        root.join(&tail),
        root.join("..").join(train).join(&tail),
    ]
    .into_iter()
    .find(|p| p.exists())
    .expect("landed local oracle or frozen peer")
}
fn load(train: &str, file: &str) -> V {
    json::parse(&fs::read_to_string(peer(train, file)).unwrap()).unwrap()
}
#[test]
fn prc2_all_132() {
    let g = load("prc2-zh-grammar", "zh_grammar_golden_v1.json");
    let mut pure = 0;
    let mut host = 0;
    for c in g.list("cases") {
        let mut req = c.clone();
        req.insert("scope",
            g.at("scopes").unwrap().at(c.text("scope").unwrap()).unwrap().clone());
        let mut out = tri_surface::execute(&req);
        if c.flag("host_lean_only") {
            host += 1;
            assert_eq!(out.str("verdict"),Some(target_b::DELEGATE));
            if let V::Object(m) = &mut out {
                m.remove("verdict");
                m.remove("lean4");
            }
        } else { pure += 1; }
        assert_eq!(&out,c.at("expect").unwrap(),"{}",c.text("id").unwrap());
        if let Some(ok) = out.get("ok") {
            for style in ["math", "zh", "ascii"] {
                req.insert("source", ok.at(style).unwrap().clone());
                req.insert("entry", V::from("expr"));
                assert_eq!(tri_surface::execute(&req).get("ok").and_then(|v|v.get("ast")),ok.get("ast"),"{} {style}",c.text("id").unwrap());
            }
        }
    }
    assert_eq!((pure,host),(145,1));
}
#[test]
fn prc3_all_15() {
    let text =
        fs::read_to_string(peer("prc3-projection-audit",
                    "projection_audit_golden_v1.json")).unwrap();
    let rest = &text[text.find("\"cases\"").unwrap()..];
    let mut quoted = false;
    let mut escape = false;
    let mut depth = 0;
    let mut start = 0;
    let mut n = 0;
    for (i, b) in rest.bytes().enumerate() {
        if quoted {
            if escape {
                escape = false;
            } else if b == b'\\' {
                escape = true;
            } else if b == b'"' { quoted = false; }
            continue;
        }
        if b == b'"' {
            quoted = true;
        } else if b == b'{' {
            if depth == 0 { start = i; }
            depth += 1;
        } else if b == b'}' {
            if depth == 0 { break; }
            depth -= 1;
            if depth == 0 {
                let raw = &rest[start..=i];
                match json::parse(raw) {
                    Ok(c) => {
                        let out = target_b::audit(&c);
                        for k in
                            ["verdict", "exit_code", "situational_class", "attribution",
                                    "turn_classes"] {
                            if let Some(v) = c.get(&format!("expected_{k}")) {
                                assert_eq!(out.get(k),Some(v),"{} {k}",c.text("id").unwrap());
                            }
                        }
                    }
                    Err(e) => {
                        assert_eq!(e,"E-JSON:EXACT-NUMBER");
                        assert!(raw.contains("COMPILE_ERROR:FLOAT_FORBIDDEN"));
                    }
                }
                n += 1;
            }
        }
    }
    assert_eq!(n,15);
}
fn files(p: PathBuf, out: &mut Vec<PathBuf>) {
    for e in fs::read_dir(p).unwrap() {
        let p = e.unwrap().path();
        if p.is_dir() {
            files(p, out);
        } else if p.extension().is_some_and(|e| e == "json") { out.push(p); }
    }
}
#[test]
fn prc1_all_67_and_manifest() {
    let mut paths = vec![];
    files(peer("prc1-compiler", "prc_cases"), &mut paths);
    let mut n = 0;
    for p in paths {
        let g = json::parse(&fs::read_to_string(p).unwrap()).unwrap();
        let cases: Vec<_> =
            if let Some(V::Object(m)) = g.get("subcases") {
                m.values().collect()
            } else { vec![&g] };
        for c in cases {
            assert_eq!(schema_v4::roundtrip(c).unwrap(),*c);
            let out = prc1::execute(c);
            assert_eq!(out.get("verdict"),c.get("expected_verdict"),"{}",c.str("sub_id").unwrap_or(""));
            assert_eq!(out.get("exit_code"),c.get("expected_exit_code"));
            n += 1;
        }
    }
    assert_eq!(n,67);
    let m = load("prc1-compiler", "prc_import_manifest.json");
    assert_eq!(schema_v4::roundtrip(&m).unwrap(),m);
}

#[test]
fn dependent_function_domains_and_omitted_binders() {
    let g = load("prc2-zh-grammar", "zh_grammar_golden_v1.json");
    let scope = g.at("scopes").unwrap().at("math").unwrap();
    let head =
        "∀ m : Scale, ∀ f : FnType(arg:=Quantity[m], returns:=Prop), ";
    for (inferred, explicit) in
        [("∀ x, f(x)", "∀ x : Quantity[m], f(x)"),
                ("∀ x, ∀ unused : Live, f(x)",
                    "∀ x : Quantity[m], ∀ unused : Live, f(x)")] {
        let a =
            tri_surface::elaborate(&(head.to_owned() + inferred), scope,
                    &V::Null, 100_000).unwrap();
        let b =
            tri_surface::elaborate(&(head.to_owned() + explicit), scope,
                    &V::Null, 100_000).unwrap();
        assert_eq!(a.get("ast"), b.get("ast"));
        for style in ["math", "zh", "ascii"] {
            let text = a.text(style).unwrap();
            let c =
                tri_surface::elaborate(text, scope, &V::Null,
                        tri_surface::fuel_bound(text)).unwrap();
            assert_eq!(a.get("ast"), c.get("ast"));
        }
    }
}

#[test]
fn arch_enforced_requires_observable_rule_fields() {
    let source = r#"{
        "query":{"kind":"monitor","monitor_id":"monitor"},
        "declarations":[
            {"kind":"system","id":"sys","carrier":{"state_fields":["secret"]}},
            {"kind":"map","id":"map","source":"sys","map_kind":"obs","mapping":[{"sensor":{"reading":1}}]},
            {"kind":"monitor","id":"monitor","system_id":"sys","obs_map_id":"map",
             "premise_inventory":["SlackSafeHandoff"],"lean_proof_ref":"archEnforced_slack_handoff",
             "monitor_spec":{"mode":"ARCH_ENFORCED","peeks_raw_state":false,
                             "rules":[{"reads":["obs","reading"]}]}}
        ]}"#;
    let check = |case: &str| prc1::execute(&json::parse(case).unwrap());
    assert_eq!(check(source).str("verdict"), Some("ACCEPTED_ARCH_ENFORCED"));
    for rule in [r#""reads":["obs","missing"]"#, r#""expr":"inspect(secret)""#] {
        let result = check(&source.replace(r#""reads":["obs","reading"]"#, rule));
        assert_eq!(result.str("verdict"), Some("REJECTED_TAMPER:HIDDEN_STATE_PEEK"));
    }
}

#[test]
fn prc1_m4_p0_expr_refs_and_s3_reading_parity() {
    let check = |case: &str| prc1::execute(&json::parse(case).unwrap());

    let offer_expr = r#"{
        "schema_version":"prc-ir-v1","stage":"refute",
        "declarations":[
            {"id":"offer-1","kind":"offer","stratum":"S3","statement":"Keep future open"},
            {"id":"c1","kind":"claim","stratum":"S2","imports":[],"V_set":[],
             "expr":{"op":"and","args":["offer-1",true]}}
        ],
        "query":{"kind":"static_check","target":"c1"}
    }"#;
    let r1 = check(offer_expr);
    assert_eq!(r1.str("verdict"), Some("COMPILE_ERROR:TAINT_ERASURE"));
    assert_eq!(r1.at("exit_code").and_then(|v| v.usize()), Ok(4));

    let read_expr = r#"{
        "schema_version":"prc-ir-v1","stage":"refute",
        "declarations":[
            {"id":"read-1","kind":"reading","stratum":"U","src_span":"L1","delta_premise":["d1"],"reading_role":"orthodox"},
            {"id":"c1","kind":"claim","stratum":"S1/0ax","imports":[],"V_set":[],
             "expr":{"op":"not","arg":"read-1"}}
        ],
        "query":{"kind":"static_check","target":"c1"}
    }"#;
    let r2 = check(read_expr);
    assert_eq!(r2.str("verdict"), Some("COMPILE_ERROR:READ_IMPORT"));
    assert_eq!(r2.at("exit_code").and_then(|v| v.usize()), Ok(4));

    let empty_s3 = r#"{
        "schema_version":"prc-ir-v1","stage":"refute",
        "declarations":[{"id":"offer-1","kind":"offer","stratum":"S3","lean_anchors":[]}],
        "query":{"kind":"static_check","target":"offer-1"}
    }"#;
    assert_eq!(
        check(empty_s3).str("verdict"),
        Some("REJECTED_TAMPER:STRATUM3_LEAN_ANCHOR_FORBIDDEN")
    );

    let missing_delta = r#"{
        "schema_version":"prc-ir-v1","stage":"refute",
        "declarations":[{"id":"read-1","kind":"reading","stratum":"U","src_span":"L1","reading_role":"orthodox"}],
        "query":{"kind":"static_check","target":"read-1"}
    }"#;
    assert_eq!(
        check(missing_delta).str("verdict"),
        Some("REJECTED_TAMPER:MISSING_DELTA_PREMISE")
    );

    let bound_ok = r#"{
        "schema_version":"prc-ir-v1","stage":"refute",
        "declarations":[
            {"id":"offer-1","kind":"offer","stratum":"S3","statement":"Keep future open"},
            {"id":"c1","kind":"claim","stratum":"S1/0ax","imports":[],"V_set":[],
             "expr":{"op":"forall","var":"offer-1","body":{"op":"eq","left":"offer-1","right":"offer-1"}}}
        ],
        "query":{"kind":"static_check","target":"c1"}
    }"#;
    assert_eq!(check(bound_ok).str("verdict"), Some("PASSED_TYPECHECK"));

    // Opus adversarial P1-2 & P2 regressions: binder types, domain, var_types, lambda, reading src_span/delta_premise.
    for (label, expr) in [
        ("binders_type", r#"{"op":"forall","binders":[{"name":"x","type":"offer-1"}],"body":true}"#),
        ("forall_domain_shadow", r#"{"op":"forall","var":"offer-1","domain":"offer-1","body":true}"#),
        ("forall_var_types_shadow", r#"{"op":"forall","var":"offer-1","var_types":{"offer-1":"offer-1"},"body":true}"#),
        ("lambda_no_bind", r#"{"op":"lambda","var":"offer-1","body":"offer-1"}"#),
    ] {
        let case = format!(
            r#"{{"schema_version":"prc-ir-v1","stage":"refute","declarations":[{{"id":"offer-1","kind":"offer","stratum":"S3","statement":"Keep future open"}},{{"id":"c1","kind":"claim","stratum":"S2","imports":[],"V_set":[],"expr":{expr}}}],"query":{{"kind":"static_check","target":"c1"}}}}"#
        );
        let res = check(&case);
        assert_eq!(res.str("verdict"), Some("COMPILE_ERROR:TAINT_ERASURE"), "{label}");
        assert_eq!(res.at("exit_code").and_then(|v| v.usize()), Ok(4), "{label}");
    }

    let read_binders = r#"{
        "schema_version":"prc-ir-v1","stage":"refute",
        "declarations":[
            {"id":"read-1","kind":"reading","stratum":"U","src_span":"L1","delta_premise":["","d1"],"reading_role":"orthodox"},
            {"id":"c1","kind":"claim","stratum":"S1/0ax","imports":[],"V_set":[],
             "expr":{"op":"exists","binders":[{"name":"x","type":"read-1"}],"body":true}}
        ],
        "query":{"kind":"static_check","target":"c1"}
    }"#;
    assert_eq!(check(read_binders).str("verdict"), Some("COMPILE_ERROR:READ_IMPORT"));

    let missing_span = r#"{
        "schema_version":"prc-ir-v1","stage":"refute",
        "declarations":[{"id":"read-1","kind":"reading","stratum":"U","delta_premise":["d1"],"reading_role":"orthodox"}],
        "query":{"kind":"static_check","target":"read-1"}
    }"#;
    assert_eq!(check(missing_span).str("verdict"), Some("REJECTED_TAMPER:MISSING_DELTA_PREMISE"));
}
