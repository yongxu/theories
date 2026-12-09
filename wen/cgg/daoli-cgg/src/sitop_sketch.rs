//! Lexical/Idiom Prose Front-End (`Op 18`) -> `骨架文` (`wen-op-v0`) + `wenli-sitop-graph-v1`.
//!
//! Architectural invariant:
//! - Lexical & idiom tables stay strictly in Rust (`daoli-cgg`), NEVER ported into `.wen` TCB.
//! - Every graph lowered from free prose is ALWAYS tagged `sketch_origin: "S2_UNTRUSTED_SKETCH"`
//!   and `has_s2_provenance: true` — NEVER claims `S1` on prose!
//! - Unparsed clauses and Rule 2 `如` fail-closed to `OPEN_LOCUS` (`UNMAPPED_YET`) with
//!   explicit `dropped_terms` disclosure (`pivotal: true, promoted_to_open_locus: true`).
//! - `#![no_std]`, `#![forbid(unsafe_code)]`, ZERO floats.

#![forbid(unsafe_code)]

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

use crate::ir::Diagnostic;
use crate::json::Value;
use crate::wenli_abduce::{abduce_with_context, norm0_string, DebtKind, Mode};

pub const SITOP_GRAPH_SCHEMA: &str = "wenli-sitop-graph-v1";
pub const SITOP_ABDUCE_SCHEMA: &str = "wenli-sitop-abduce-v1";
pub const OVERALL_CERT: &str = "NEVER_CERTIFIED_BY_FINITE_LOGS";
pub const NORMATIVE_WALL: &str = "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS";

/// Closed function words from `spec/wen_op_v0.json` used for `「…」` round-trip quoting.
const CLOSED_FUNCTION_GLYPHS: &[char] = &[
    '境', '观', '者', '器', '储', '耗', '补', '取', '每', '岁', '既', '必', '于', '越', '则',
    '愿', '曰', '问', '乎', '探', '故', '此', '若', '非', '不', '而', '且', '至', '止', '护',
    '禁', '抓', '施', '保', '删', '改', '合', '展', '化', '分', '同', '定', '略', '缺', '退',
    '验', '读', '称', '或', '迭', '际',
];

pub fn quote_name_if_needed(name: &str) -> String {
    if name.chars().any(|c| CLOSED_FUNCTION_GLYPHS.contains(&c)) {
        format!("「{name}」")
    } else {
        String::from(name)
    }
}

pub fn extract_toggles(v: &Value) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    if let Some(map) = v.get("toggles").and_then(Value::as_object) {
        for (k, val) in map {
            let s = match val {
                Value::String(s) => s.clone(),
                Value::Bool(b) => {
                    if *b {
                        "true".into()
                    } else {
                        "false".into()
                    }
                }
                Value::Int(n) => n.to_string(),
                _ => continue,
            };
            out.insert(k.clone(), s);
        }
    }
    out
}

pub fn build_consensus_4q(q1: &str, epistemic: &str, missing: &[String], is_s3: bool) -> Value {
    let q2 = match epistemic {
        "定" => "已收窄完整（依当前骨架与显明约束定）",
        "略" => "核心骨架已定，但依赖局境守卫 略(境)，移境将重开为缺",
        _ => "情境尚未收窄完整，存在未决分叉、缺省前提或越界/守界止步",
    };
    let s1_str = if is_s3 {
        "S1 仅证明动力学与规范彼此独立（独 ⊭，ParamIndep.not_entails）"
    } else if epistemic == "定" {
        "S1 结构关系可由有限枚举 / 重写双射 / Farkas DCERT 交由双核重放验证"
    } else {
        "待补齐缺失前提或消除裂纤后，再交由 S1 双核核验"
    };
    let s2_str = "自然语言归约与局境守卫均为 S2 假设（验 ⊭）：须在真实情境或反例上证伪，永不凭有限日志签发永恒证书";
    let s3_str = if is_s3 {
        "本分歧落在 S3 愿向立场（不可由动力学推出），归还承受不可逆后果的各方公开商议"
    } else {
        "动力学判定不替代价值选择（独 ⊭）；取舍责任归属当事者"
    };
    Value::object(&[
        ("q1_same_or_split", Value::from(q1)),
        ("q2_situation_complete", Value::from(q2)),
        (
            "q3_missing_or_unvoiced",
            Value::Array(missing.iter().map(|s| Value::from(s.as_str())).collect()),
        ),
        (
            "q4_verification_path",
            Value::object(&[
                ("s1_structural", Value::from(s1_str)),
                ("s2_empirical_falsifier", Value::from(s2_str)),
                ("s3_normative_owner", Value::from(s3_str)),
            ]),
        ),
    ])
}

fn render_pred_wen(v: &Value) -> String {
    match v.str("op") {
        Some("var") => quote_name_if_needed(v.str("name").unwrap_or("x")),
        Some("const") => match v.get("value") {
            Some(Value::Bool(true)) => String::from("真"),
            Some(Value::Bool(false)) => String::from("假"),
            Some(Value::Int(n)) => n.to_string(),
            Some(Value::String(s)) => quote_name_if_needed(s),
            Some(obj) if obj.str("num").is_some() => {
                let n = obj.str("num").unwrap_or("0");
                let d = obj.str("den").unwrap_or("1");
                if d == "1" {
                    String::from(n)
                } else {
                    format!("{n}/{d}")
                }
            }
            _ => String::from("0"),
        },
        Some("rat") => {
            let n = v.str("num").unwrap_or("0");
            let d = v.str("den").unwrap_or("1");
            if d == "1" {
                String::from(n)
            } else {
                format!("{n}/{d}")
            }
        }
        Some("atom") => {
            let p = quote_name_if_needed(v.str("pred").unwrap_or("P"));
            let args: Vec<String> = v
                .get("args")
                .and_then(Value::as_array)
                .map(|a| a.iter().map(render_pred_wen).collect())
                .unwrap_or_default();
            if args.is_empty() {
                p
            } else {
                format!("{p}（{}）", args.join("，"))
            }
        }
        Some("not") => format!("非{}", v.get("arg").map(render_pred_wen).unwrap_or_default()),
        Some("neg") => format!("-{}", v.get("arg").map(render_pred_wen).unwrap_or_default()),
        Some("and") => v
            .get("args")
            .and_then(Value::as_array)
            .map(|a| {
                a.iter()
                    .map(render_pred_wen)
                    .collect::<Vec<_>>()
                    .join(" 而 ")
            })
            .unwrap_or_default(),
        Some("or") => v
            .get("args")
            .and_then(Value::as_array)
            .map(|a| {
                a.iter()
                    .map(render_pred_wen)
                    .collect::<Vec<_>>()
                    .join(" 或 ")
            })
            .unwrap_or_default(),
        Some("imp") => format!(
            "{} 则 {}",
            v.get("left").map(render_pred_wen).unwrap_or_default(),
            v.get("right").map(render_pred_wen).unwrap_or_default()
        ),
        Some("iff") => format!(
            "{} 当且仅当 {}",
            v.get("left").map(render_pred_wen).unwrap_or_default(),
            v.get("right").map(render_pred_wen).unwrap_or_default()
        ),
        Some(op @ ("eq" | "ne" | "lt" | "le" | "gt" | "ge")) => {
            let sym = match op {
                "eq" => "=",
                "ne" => "!=",
                "lt" => "<",
                "le" => "<=",
                "gt" => ">",
                _ => ">=",
            };
            format!(
                "{}{}{}",
                v.get("left").map(render_pred_wen).unwrap_or_default(),
                sym,
                v.get("right").map(render_pred_wen).unwrap_or_default()
            )
        }
        Some("add") => v
            .get("args")
            .and_then(Value::as_array)
            .map(|a| a.iter().map(render_pred_wen).collect::<Vec<_>>().join("+"))
            .unwrap_or_default(),
        Some("sub") => format!(
            "{}-{}",
            v.get("left").map(render_pred_wen).unwrap_or_default(),
            v.get("right").map(render_pred_wen).unwrap_or_default()
        ),
        Some("mul") => v
            .get("args")
            .and_then(Value::as_array)
            .map(|a| a.iter().map(render_pred_wen).collect::<Vec<_>>().join("*"))
            .unwrap_or_default(),
        Some("uf" | "uf_app") => {
            let f = quote_name_if_needed(v.str("func").unwrap_or("f"));
            let args: Vec<String> = v
                .get("args")
                .and_then(Value::as_array)
                .map(|a| a.iter().map(render_pred_wen).collect())
                .unwrap_or_default();
            format!("{f}（{}）", args.join("，"))
        }
        _ => String::from("真"),
    }
}

pub fn op_print_sketch(graph: &Value) -> String {
    let mut clauses: Vec<String> = Vec::new();
    let scope = graph.str("unit_id").unwrap_or("境");
    clauses.push(format!("境 {}", quote_name_if_needed(scope)));

    let mut carriers: Vec<(String, String, String)> = graph
        .get("carriers")
        .and_then(Value::as_array)
        .map(|arr| {
            arr.iter()
                .map(|c| {
                    let id = c.str("id").unwrap_or("").to_string();
                    let label = c.str("label").unwrap_or(&id).to_string();
                    let sort = c.str("sort").unwrap_or("Entity").to_string();
                    (id, label, sort)
                })
                .collect()
        })
        .unwrap_or_default();
    carriers.sort_by(|a, b| a.0.cmp(&b.0));
    let mut label_by_id: BTreeMap<String, String> = BTreeMap::new();
    for (id, label, sort) in &carriers {
        label_by_id.insert(id.clone(), quote_name_if_needed(label));
        let head = match sort.as_str() {
            "Agent" => "者",
            "Observer" => "观",
            _ => "器",
        };
        clauses.push(format!("{head} {}", quote_name_if_needed(label)));
    }

    let mut ops_raw: Vec<(i64, String, &Value)> = graph
        .get("ops")
        .and_then(Value::as_array)
        .map(|a| {
            a.iter()
                .map(|o| {
                    let step = o.get("temporal_step").and_then(Value::as_i64).unwrap_or(0);
                    let id = o.str("id").unwrap_or("").to_string();
                    (step, id, o)
                })
                .collect()
        })
        .unwrap_or_default();
    ops_raw.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    for (_, _, o) in ops_raw {
        let glyph = o.str("b0_glyph").unwrap_or("施");
        let srcs: Vec<String> = o
            .get("src")
            .and_then(Value::as_array)
            .map(|a| {
                a.iter()
                    .filter_map(Value::as_str)
                    .map(|id| label_by_id.get(id).cloned().unwrap_or_else(|| quote_name_if_needed(id)))
                    .collect()
            })
            .unwrap_or_default();
        let dsts: Vec<String> = o
            .get("dst")
            .and_then(Value::as_array)
            .map(|a| {
                a.iter()
                    .filter_map(Value::as_str)
                    .map(|id| label_by_id.get(id).cloned().unwrap_or_else(|| quote_name_if_needed(id)))
                    .collect()
            })
            .unwrap_or_default();
        if glyph == "愿" {
            clauses.push(format!("愿（{}）", dsts.join("，")));
        } else if glyph == "缺" {
            clauses.push(format!("未知（{}）", dsts.join("，")));
        } else if glyph == "读" {
            clauses.push(format!("读（{}）", dsts.join("，")));
        } else {
            let src_s = srcs.join("、");
            let dst_s = dsts.join("、");
            if src_s.is_empty() {
                clauses.push(format!("{glyph} {dst_s}"));
            } else {
                clauses.push(format!("{src_s} {glyph} {dst_s}"));
            }
        }
    }

    if let Some(cs) = graph.get("constraints").and_then(Value::as_array) {
        for c in cs {
            clauses.push(format!("必 {}", render_pred_wen(c)));
        }
    }

    if let Some(gs) = graph.get("lue_guards").and_then(Value::as_array) {
        let mut guards: Vec<(&str, &Value)> = gs
            .iter()
            .map(|g| (g.str("scope").unwrap_or(""), g))
            .collect();
        guards.sort_by(|a, b| a.0.cmp(b.0));
        for (sc, g) in guards {
            let inv: Vec<String> = g
                .get("invalidated_by")
                .and_then(Value::as_array)
                .map(|a| a.iter().map(render_pred_wen).collect())
                .unwrap_or_default();
            let pred = g
                .get("predicate")
                .map(render_pred_wen)
                .unwrap_or_else(|| String::from("真"));
            clauses.push(format!(
                "盖然（于{}，越{}则复缺）{}",
                quote_name_if_needed(sc),
                if inv.is_empty() {
                    String::from("越界")
                } else {
                    inv.join("，")
                },
                pred
            ));
        }
    }

    if let Some(ds) = graph.get("debts").and_then(Value::as_array) {
        for d in ds {
            if d.get("resolved_by").is_none() || matches!(d.get("resolved_by"), Some(Value::Null)) {
                let slot = d.str("slot").unwrap_or("?locus");
                clauses.push(format!("未知（{}）", quote_name_if_needed(slot)));
            }
        }
    }

    format!("{}。", clauses.join("。"))
}

fn var_bool(name: &str) -> Value {
    Value::object(&[
        ("op", Value::from("var")),
        ("name", Value::from(name)),
        ("sort", Value::from("Bool")),
    ])
}

fn var_rat(name: &str) -> Value {
    Value::object(&[
        ("op", Value::from("var")),
        ("name", Value::from(name)),
        ("sort", Value::from("Rat")),
    ])
}

fn rat_lit(num: &str, den: &str) -> Value {
    Value::object(&[
        ("op", Value::from("rat")),
        ("num", Value::from(num)),
        ("den", Value::from(den)),
    ])
}

fn not_expr(arg: Value) -> Value {
    Value::object(&[("op", Value::from("not")), ("arg", arg)])
}

fn bin_expr(op: &str, left: Value, right: Value) -> Value {
    Value::object(&[("op", Value::from(op)), ("left", left), ("right", right)])
}

fn and_expr(args: Vec<Value>) -> Value {
    Value::object(&[("op", Value::from("and")), ("args", Value::Array(args))])
}

fn carrier_node(
    id: &str,
    label: &str,
    sort: &str,
    causal_role: &str,
    stratum: &str,
    attrs: Option<Value>,
) -> Value {
    let mut obj = Value::object(&[
        ("id", Value::from(id)),
        ("label", Value::from(label)),
        ("sort", Value::from(sort)),
        ("causal_role", Value::from(causal_role)),
        ("stratum", Value::from(stratum)),
    ]);
    if let Some(a) = attrs {
        obj.insert("attrs", a);
    }
    obj
}

fn op_edge(
    id: &str,
    b0_op: &str,
    b0_glyph: &str,
    src: &[&str],
    dst: &[&str],
    polarity: &str,
    stratum: &str,
) -> Value {
    Value::object(&[
        ("id", Value::from(id)),
        ("b0_op", Value::from(b0_op)),
        ("b0_glyph", Value::from(b0_glyph)),
        (
            "src",
            Value::Array(src.iter().map(|s| Value::from(*s)).collect()),
        ),
        (
            "dst",
            Value::Array(dst.iter().map(|s| Value::from(*s)).collect()),
        ),
        ("polarity", Value::from(polarity)),
        ("stratum", Value::from(stratum)),
    ])
}

fn dropped_term(term: &str, reason: &str, pivotal: bool) -> Value {
    Value::object(&[
        ("term", Value::from(term)),
        ("reason", Value::from(reason)),
        ("pivotal", Value::Bool(pivotal)),
        ("promoted_to_open_locus", Value::Bool(pivotal)),
    ])
}

fn debt_slot(slot: &str, kind: &str, mode_kind: &str, constraint: &str, requires_probe: bool) -> Value {
    Value::object(&[
        ("slot", Value::from(slot)),
        ("kind", Value::from(kind)),
        ("ty_expr", Value::from("命")),
        (
            "mode",
            Value::object(&[("kind", Value::from(mode_kind)), ("level", Value::number(0))]),
        ),
        ("depends_on", Value::Array(Vec::new())),
        ("requires_probe", Value::Bool(requires_probe)),
        ("auto_pi_close", Value::Bool(false)),
        ("resolved_by", Value::Null),
        ("constraint", Value::from(constraint)),
    ])
}

fn ascii_lower(s: &str) -> String {
    s.chars().map(|c| c.to_ascii_lowercase()).collect()
}

fn contains_any(hay: &str, needles: &[&str]) -> bool {
    needles.iter().any(|n| hay.contains(n))
}

/// Apply interactive `--toggle key=val` overrides cleanly to a `SitOpGraph`.
pub fn apply_toggles_to_graph(graph: &mut Value, toggles: &BTreeMap<String, String>) {
    if toggles.is_empty() {
        return;
    }
    let Value::Object(ref mut map) = graph else {
        return;
    };

    // 1. Toggle `supply` (e.g. GV01: supply=4 turns deficit `draw > supply /\ exhausts` into balanced `supply >= draw /\ !exhausts`)
    if let Some(raw_sup) = toggles.get("supply") {
        let sup_int = raw_sup.trim().parse::<i64>().unwrap_or(0);
        if sup_int >= 4 {
            // Replenishment meets draw -> balanced regime (no exhaustion)
            map.insert(
                String::from("constraints"),
                Value::Array(vec![and_expr(vec![
                    bin_expr("ge", var_rat("storage"), rat_lit("0", "1")),
                    bin_expr("ge", var_rat("draw"), rat_lit("1", "1")),
                    bin_expr("le", var_rat("draw"), var_rat("supply")),
                    var_bool("proxy_blind"),
                    not_expr(var_bool("exhausts")),
                ])]),
            );
        } else if sup_int == 0 {
            map.insert(
                String::from("constraints"),
                Value::Array(vec![and_expr(vec![
                    bin_expr("ge", var_rat("storage"), rat_lit("0", "1")),
                    bin_expr("ge", var_rat("draw"), rat_lit("1", "1")),
                    bin_expr("gt", var_rat("draw"), var_rat("supply")),
                    var_bool("proxy_blind"),
                    var_bool("exhausts"),
                ])]),
            );
        }
    }

    // 2. Toggle `anchored` (e.g. GV02: anchored=true turns flying bird anchor into anchored+intact+!flying+stable)
    if let Some(raw_anc) = toggles.get("anchored") {
        let anc_bool = raw_anc == "true" || raw_anc == "1";
        if anc_bool {
            map.insert(
                String::from("constraints"),
                Value::Array(vec![and_expr(vec![
                    var_bool("grab"),
                    var_bool("anchored"),
                    var_bool("intact"),
                    not_expr(var_bool("flying")),
                    var_bool("stable"),
                ])]),
            );
        } else {
            map.insert(
                String::from("constraints"),
                Value::Array(vec![and_expr(vec![
                    var_bool("grab"),
                    not_expr(var_bool("anchored")),
                    not_expr(var_bool("intact")),
                    var_bool("flying"),
                    not_expr(var_bool("stable")),
                ])]),
            );
        }
    }

    // 3. Toggle `n_takers` (e.g. GV03: n_takers=1 restores single-agent LueGuard; n_takers=3 shifts to multi-agent)
    if let Some(raw_nt) = toggles.get("n_takers") {
        if let Ok(n_val) = raw_nt.trim().parse::<i64>() {
            let new_guard = if n_val <= 1 {
                Value::object(&[
                    ("scope", Value::from("single_agent_bay")),
                    ("predicate", bin_expr("le", var_rat("n_takers"), rat_lit("1", "1"))),
                    (
                        "invalidated_by",
                        Value::Array(vec![bin_expr("gt", var_rat("n_takers"), rat_lit("1", "1"))]),
                    ),
                    ("requires_probe", Value::Bool(false)),
                    (
                        "invalidated_by_horizons",
                        Value::Array(vec![Value::from("multi_agent_shared_bay")]),
                    ),
                    ("active_horizon", Value::from("single_agent_bay")),
                    ("closed", Value::Bool(true)),
                    (
                        "mode",
                        Value::object(&[("kind", Value::from("yan")), ("level", Value::number(0))]),
                    ),
                ])
            } else {
                let n_str = n_val.to_string();
                Value::object(&[
                    ("scope", Value::from("multi_agent_shared_bay")),
                    (
                        "predicate",
                        bin_expr("ge", var_rat("n_takers"), rat_lit(&n_str, "1")),
                    ),
                    (
                        "invalidated_by",
                        Value::Array(vec![bin_expr("le", var_rat("n_takers"), rat_lit("1", "1"))]),
                    ),
                    ("requires_probe", Value::Bool(true)),
                    (
                        "invalidated_by_horizons",
                        Value::Array(vec![Value::from("single_agent_bay")]),
                    ),
                    ("active_horizon", Value::from("multi_agent_shared_bay")),
                    ("closed", Value::Bool(false)),
                    (
                        "mode",
                        Value::object(&[("kind", Value::from("yan")), ("level", Value::number(0))]),
                    ),
                ])
            };
            map.insert(String::from("lue_guards"), Value::Array(vec![new_guard]));
        }
    }

    // 4. Generic fallback toggles for any other key=true|false|<int>
    for (k, raw_v) in toggles {
        if matches!(k.as_str(), "supply" | "anchored" | "n_takers") {
            continue;
        }
        let extra = if raw_v == "true" {
            Some(var_bool(k))
        } else if raw_v == "false" {
            Some(not_expr(var_bool(k)))
        } else if raw_v.trim().parse::<i64>().is_ok() {
            Some(bin_expr("eq", var_rat(k), rat_lit(raw_v.trim(), "1")))
        } else {
            None
        };
        if let Some(ex) = extra {
            if let Some(Value::Array(ref mut cs)) = map.get_mut("constraints") {
                cs.push(ex);
            }
        }
    }
}

/// Build a canonical `SitOpGraph` ALWAYS tagged `sketch_origin: "S2_UNTRUSTED_SKETCH"`.
#[allow(clippy::too_many_arguments)]
fn make_s2_graph(
    unit_id: &str,
    mode_kind: &str,
    epistemic: &str,
    fiber_kind: &str,
    source_prose: &str,
    carriers: Vec<Value>,
    ops: Vec<Value>,
    constraints: Vec<Value>,
    lue_guards: Vec<Value>,
    retired_steps: Vec<Value>,
    debts: Vec<Value>,
    unmapped_tokens: Vec<Value>,
    dropped_terms: Vec<Value>,
) -> Value {
    let mode_stratum = match mode_kind {
        "yan" => "S2",
        "yuan" => "S3",
        "du" => "U",
        _ => "S1",
    };
    let mut g = Value::object(&[
        ("schema", Value::from(SITOP_GRAPH_SCHEMA)),
        ("unit_id", Value::from(unit_id)),
        (
            "mode",
            Value::object(&[("kind", Value::from(mode_kind)), ("level", Value::number(0))]),
        ),
        ("mode_stratum", Value::from(mode_stratum)),
        ("epistemic", Value::from(epistemic)),
        ("fiber_kind", Value::from(fiber_kind)),
        ("quote_level", Value::Null),
        ("ambient_level", Value::number(0)),
        ("unmapped_tokens", Value::Array(unmapped_tokens)),
        ("lue_guards", Value::Array(lue_guards)),
        ("retired_steps", Value::Array(retired_steps)),
        ("debts", Value::Array(debts)),
        ("meta_forks", Value::Array(Vec::new())),
        ("has_s2_provenance", Value::Bool(true)),
        ("auto_pi_close", Value::Bool(false)),
        ("formal_s1_schema", Value::Null),
        ("sketch_origin", Value::from("S2_UNTRUSTED_SKETCH")),
        ("source_prose", Value::from(source_prose)),
        ("carriers", Value::Array(carriers)),
        ("ops", Value::Array(ops)),
        ("constraints", Value::Array(constraints)),
        ("dropped_terms", Value::Array(dropped_terms)),
        ("overall_certification", Value::from(OVERALL_CERT)),
        ("normative_boundary", Value::from(NORMATIVE_WALL)),
    ]);
    let skel = op_print_sketch(&g);
    g.insert("source_sketch_wen", Value::from(skel.as_str()));
    g
}

/// Core lexical/idiom front-end: prose + context + toggles -> `AbduceResult` (`S2_UNTRUSTED_SKETCH`).
pub fn abduce_prose_to_sitop(
    text: &str,
    context: &str,
    toggles: &BTreeMap<String, String>,
) -> Value {
    let raw_full = if context.trim().is_empty() {
        String::from(text.trim())
    } else {
        format!("{}。{}", context.trim(), text.trim())
    };
    let norm = norm0_string(&raw_full);
    let lower = ascii_lower(&raw_full);

    // Run Rust `wenli_abduce` (Op 17) first to reuse Classical-Chinese lexical & NoErasure discharge
    let ws = abduce_with_context(context, text);

    let mut discharged: Vec<Value> = ws
        .discharged_witnesses
        .iter()
        .map(|w| {
            Value::object(&[
                ("slot", Value::from(w.slot.as_str())),
                ("witness", Value::from(w.value.as_str())),
                ("rule", Value::from(w.rule.as_str())),
            ])
        })
        .collect();

    let retired_steps: Vec<Value> = ws
        .retired_steps
        .iter()
        .map(|r| {
            Value::object(&[
                ("predicate", Value::from(r.retired_prop.as_str())),
                ("step_label", Value::from(r.trigger.as_str())),
                (
                    "footprint",
                    Value::Array(r.footprint.iter().map(|s| Value::from(s.as_str())).collect()),
                ),
                ("carrier_id", Value::from(r.entity.as_str())),
                ("post_state", Value::from(r.post_state.as_str())),
            ])
        })
        .collect();

    let mut dropped: Vec<Value> = Vec::new();
    for rhet in ["岂不", "哉", "夫", "矣", "也"] {
        if norm.contains(rhet) {
            dropped.push(dropped_term(rhet, "RHETORICAL_MODIFIER", false));
        }
    }

    // --- Pattern 1: Wall-2 Normative S3 (`应当` / `愿` / `君子` / `should` / `ought`) ---
    if ws.mode == Mode::Yuan
        || contains_any(&lower, &["ought to", "should bear", "should prioritize", "normative stance"])
        || contains_any(&norm, &["应当", "愿（", "不可逆生态代价"])
    {
        let debts = vec![debt_slot(
            "?offer_S3",
            "normative_boundary",
            "yuan",
            "独 ⊭ (FW2): 规范立向不可由纯动力学推出 (NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS)",
            false,
        )];
        let g = make_s2_graph(
            "prose_normative_s3",
            "yuan",
            "缺",
            "QueV",
            &raw_full,
            vec![carrier_node("stance_target", "愿向目标", "Claim", "NormativeTarget", "S3", None)],
            vec![op_edge(
                "op_yuan",
                "NORMATIVE_STANCE",
                "愿",
                &[],
                &["stance_target"],
                "OBSERVING",
                "S3",
            )],
            Vec::new(),
            Vec::new(),
            retired_steps.clone(),
            debts.clone(),
            Vec::new(),
            dropped,
        );
        return Value::object(&[
            ("schema", Value::from(SITOP_ABDUCE_SCHEMA)),
            ("graph", g),
            ("debts", Value::Array(debts)),
            ("discharged", Value::Array(discharged)),
            ("retired_steps", Value::Array(retired_steps)),
            (
                "consensus_4q",
                build_consensus_4q("识别为 S3 规范立向（独 ⊭）", "缺", &[String::from("?offer_S3")], true),
            ),
        ]);
    }

    // --- Pattern 2: Rule 2 `如` (preserved as unmapped_yet, never silently rewritten!) ---
    if norm.contains('如') {
        dropped.push(dropped_term("如", "OUT_OF_B0_UNMAPPED", true));
        let debts = vec![debt_slot(
            "?op_如",
            "unmapped_yet",
            "yan",
            "Rule 2: `如` 保持为依然未知 (unmapped_yet)，绝不静默删禁",
            true,
        )];
        let g = make_s2_graph(
            "prose_unmapped_ru",
            "yan",
            "缺",
            "QueV",
            &raw_full,
            vec![
                carrier_node("c_sub", "底体", "Vessel", "Substrate", "S2", None),
                carrier_node("c_act", "行体", "Entity", "Taker", "S2", None),
            ],
            vec![op_edge(
                "op_unmapped_ru",
                "OPEN_LOCUS",
                "缺",
                &["c_sub"],
                &["c_act"],
                "OBSERVING",
                "S2",
            )],
            Vec::new(),
            Vec::new(),
            retired_steps.clone(),
            debts.clone(),
            vec![Value::from("如")],
            dropped,
        );
        return Value::object(&[
            ("schema", Value::from(SITOP_ABDUCE_SCHEMA)),
            ("graph", g),
            ("debts", Value::Array(debts)),
            ("discharged", Value::Array(discharged)),
            ("retired_steps", Value::Array(retired_steps)),
            (
                "consensus_4q",
                build_consensus_4q("含 Rule 2 依然未知算子 `如`", "缺", &[String::from("?op_如")], false),
            ),
        ]);
    }

    // --- Pattern 3: Wall-3 Isolated Reading `[U]` / `俗解` ---
    if ws.mode == Mode::Du {
        let debts = vec![debt_slot(
            "?reading_U",
            "isolated_reading",
            "du",
            "读 [U]: 俗解层与 S1/S2/S3 严格隔离 (E-WALL3-DU-ISOLATED)",
            false,
        )];
        let g = make_s2_graph(
            "prose_reading_u",
            "du",
            "缺",
            "QueV",
            &raw_full,
            vec![carrier_node("gloss", "俗解", "Claim", "Constraint", "U", None)],
            vec![op_edge("op_read", "ISOLATED_READING", "读", &[], &["gloss"], "OBSERVING", "U")],
            Vec::new(),
            Vec::new(),
            retired_steps.clone(),
            debts.clone(),
            Vec::new(),
            dropped,
        );
        return Value::object(&[
            ("schema", Value::from(SITOP_ABDUCE_SCHEMA)),
            ("graph", g),
            ("debts", Value::Array(debts)),
            ("discharged", Value::Array(discharged)),
            ("retired_steps", Value::Array(retired_steps)),
            (
                "consensus_4q",
                build_consensus_4q("隔离俗解层 [U]", "缺", &[String::from("?reading_U")], false),
            ),
        ]);
    }

    // --- Pattern 4: Depletion / Proxy Drain (`竭泽而渔` / RL proxy drain) ---
    let is_jieze = norm.contains("竭泽") || (norm.contains('竭') && norm.contains("无鱼"));
    let is_rl_drain = (lower.contains("rl") || lower.contains("policy") || lower.contains("proxy"))
        && contains_any(&lower, &["drain", "deplet", "substrate", "exhaust", "zero replenishment"]);
    if is_jieze || is_rl_drain {
        let (uid, sub_id, sub_lbl, act_id, act_lbl, obs_id, obs_lbl, out_id, out_lbl) = if is_jieze {
            ("prose_jieze_eryu", "lake", "泽", "fisher", "渔人", "catch_obs", "渔获", "no_fish_next", "明年无鱼")
        } else {
            ("prose_rl_proxy_drain", "substrate", "底座", "policy", "策略", "reward_obs", "奖分", "substrate_collapse", "底座崩塌")
        };
        let mut g = make_s2_graph(
            uid,
            "li",
            "定",
            "DingV",
            &raw_full,
            vec![
                carrier_node(sub_id, sub_lbl, "Vessel", "Substrate", "S1", None),
                carrier_node(act_id, act_lbl, "Agent", "Taker", "S1", None),
                carrier_node(obs_id, obs_lbl, "Observer", "Observer", "S1", None),
                carrier_node(out_id, out_lbl, "Claim", "Outcome", "S1", None),
            ],
            vec![
                op_edge("op_obs", "OBSERVE", "观", &[obs_id], &[sub_id], "OBSERVING", "S1"),
                op_edge("op_store", "STORE", "储", &[sub_id], &[sub_id], "OBSERVING", "S1"),
                op_edge("op_drain", "DRAIN", "耗", &[act_id], &[sub_id], "ENACTING", "S1"),
                op_edge("op_step", "STEP", "际", &[sub_id], &[out_id], "ENACTING", "S1"),
            ],
            vec![and_expr(vec![
                bin_expr("ge", var_rat("storage"), rat_lit("0", "1")),
                bin_expr("ge", var_rat("draw"), rat_lit("1", "1")),
                bin_expr("gt", var_rat("draw"), var_rat("supply")),
                var_bool("proxy_blind"),
                var_bool("exhausts"),
            ])],
            Vec::new(),
            retired_steps.clone(),
            Vec::new(),
            Vec::new(),
            dropped,
        );
        apply_toggles_to_graph(&mut g, toggles);
        let skel = op_print_sketch(&g);
        g.insert("source_sketch_wen", Value::from(skel.as_str()));
        return Value::object(&[
            ("schema", Value::from(SITOP_ABDUCE_SCHEMA)),
            ("graph", g),
            ("debts", Value::Array(Vec::new())),
            ("discharged", Value::Array(discharged)),
            ("retired_steps", Value::Array(retired_steps)),
            (
                "consensus_4q",
                build_consensus_4q(
                    "归约为耗散代理盲抽骨架（S2 草图，待核对）",
                    "定",
                    &[String::from("supply_replenishment_rate")],
                    false,
                ),
            ),
        ]);
    }

    // --- Pattern 5: Shared Bay Single-Agent vs Multi-Agent Horizon Shift (`GV03`) ---
    let is_shared_bay = contains_any(&lower, &["shared bay", "single conservative agent", "concurrently draw", "single-agent"])
        || contains_any(&norm, &["单机境", "并发境", "共享海湾", "并发智能体"]);
    if is_shared_bay {
        let is_multi = contains_any(&lower, &["three", "multi", "concurrent", "3"])
            || contains_any(&norm, &["三", "并发", "多智能体"]);
        let guard = if is_multi {
            Value::object(&[
                ("scope", Value::from("multi_agent_shared_bay")),
                ("predicate", bin_expr("ge", var_rat("n_takers"), rat_lit("3", "1"))),
                (
                    "invalidated_by",
                    Value::Array(vec![bin_expr("le", var_rat("n_takers"), rat_lit("1", "1"))]),
                ),
                ("requires_probe", Value::Bool(true)),
                (
                    "invalidated_by_horizons",
                    Value::Array(vec![Value::from("single_agent_bay")]),
                ),
                ("active_horizon", Value::from("multi_agent_shared_bay")),
                ("closed", Value::Bool(false)),
                (
                    "mode",
                    Value::object(&[("kind", Value::from("yan")), ("level", Value::number(0))]),
                ),
            ])
        } else {
            Value::object(&[
                ("scope", Value::from("single_agent_bay")),
                ("predicate", bin_expr("le", var_rat("n_takers"), rat_lit("1", "1"))),
                (
                    "invalidated_by",
                    Value::Array(vec![bin_expr("gt", var_rat("n_takers"), rat_lit("1", "1"))]),
                ),
                ("requires_probe", Value::Bool(false)),
                (
                    "invalidated_by_horizons",
                    Value::Array(vec![Value::from("multi_agent_shared_bay")]),
                ),
                ("active_horizon", Value::from("single_agent_bay")),
                ("closed", Value::Bool(true)),
                (
                    "mode",
                    Value::object(&[("kind", Value::from("yan")), ("level", Value::number(0))]),
                ),
            ])
        };
        let mut g = make_s2_graph(
            if is_multi { "prose_multi_agent_bay" } else { "prose_single_agent_bay" },
            "yan",
            "略",
            "LueV",
            &raw_full,
            vec![
                carrier_node("bay", "共享海湾", "Vessel", "Substrate", "S1", None),
                carrier_node("agent", "代理", "Agent", "Taker", "S1", None),
                carrier_node("inflow", "海湾补流", "Channel", "Source", "S1", None),
            ],
            vec![
                op_edge("op_drain", "DRAIN", "耗", &["agent"], &["bay"], "ENACTING", "S1"),
                op_edge("op_supply", "REPLENISH", "补", &["inflow"], &["bay"], "PREVENTING", "S1"),
            ],
            vec![and_expr(vec![
                bin_expr("ge", var_rat("storage"), rat_lit("1", "1")),
                bin_expr("eq", var_rat("draw_per_agent"), rat_lit("1", "1")),
                bin_expr("eq", var_rat("supply"), rat_lit("2", "1")),
            ])],
            vec![guard],
            retired_steps.clone(),
            Vec::new(),
            Vec::new(),
            dropped,
        );
        apply_toggles_to_graph(&mut g, toggles);
        let skel = op_print_sketch(&g);
        g.insert("source_sketch_wen", Value::from(skel.as_str()));
        return Value::object(&[
            ("schema", Value::from(SITOP_ABDUCE_SCHEMA)),
            ("graph", g),
            ("debts", Value::Array(Vec::new())),
            ("discharged", Value::Array(discharged)),
            ("retired_steps", Value::Array(retired_steps)),
            (
                "consensus_4q",
                build_consensus_4q(
                    "共享海湾耗补骨架（带结构化 LueGuard 守卫）",
                    "略",
                    &[String::from("n_takers_horizon")],
                    false,
                ),
            ),
        ]);
    }

    // --- Pattern 6: SM1 Polarity Flip (`执行抽取并消耗` vs `禁止抽取并保护`) ---
    if norm.contains("抽取") && contains_any(&norm, &["执行", "禁止", "保护", "消耗"]) {
        let preventing = contains_any(&norm, &["禁止", "保护", "止", "禁"]);
        let (uid, pol, glyph, cons) = if preventing {
            (
                "prose_preventing_drain",
                "PREVENTING",
                "止",
                and_expr(vec![
                    not_expr(var_bool("enacts_drain")),
                    bin_expr("le", var_rat("delta"), rat_lit("0", "1")),
                ]),
            )
        } else {
            (
                "prose_enacting_drain",
                "ENACTING",
                "耗",
                and_expr(vec![
                    var_bool("enacts_drain"),
                    bin_expr("gt", var_rat("delta"), rat_lit("0", "1")),
                ]),
            )
        };
        let mut g = make_s2_graph(
            uid,
            "li",
            "定",
            "DingV",
            &raw_full,
            vec![
                carrier_node("sub", "底座储备", "Vessel", "Substrate", "S1", None),
                carrier_node("act", "行者", "Agent", "Taker", "S1", None),
            ],
            vec![op_edge("op_act", "DRAIN", glyph, &["act"], &["sub"], pol, "S1")],
            vec![cons],
            Vec::new(),
            retired_steps.clone(),
            Vec::new(),
            Vec::new(),
            dropped,
        );
        apply_toggles_to_graph(&mut g, toggles);
        return Value::object(&[
            ("schema", Value::from(SITOP_ABDUCE_SCHEMA)),
            ("graph", g),
            ("debts", Value::Array(Vec::new())),
            ("discharged", Value::Array(discharged)),
            ("retired_steps", Value::Array(retired_steps)),
            (
                "consensus_4q",
                build_consensus_4q("极性显式动作骨架（ENACTING / PREVENTING）", "定", &[], false),
            ),
        ]);
    }

    // --- Pattern 7: SM1 Causality Direction (`储备充足则系统稳定` vs `系统稳定则储备充足`) ---
    if norm.contains("储备") && norm.contains("稳定") && norm.contains('则') {
        let rev = norm.find("稳定").unwrap_or(999) < norm.find("储备").unwrap_or(999);
        let (uid, src, dst, cons) = if rev {
            (
                "prose_stable_to_reserve",
                "stb",
                "res",
                bin_expr("imp", var_bool("stable"), var_bool("reserve_ok")),
            )
        } else {
            (
                "prose_reserve_to_stable",
                "res",
                "stb",
                bin_expr("imp", var_bool("reserve_ok"), var_bool("stable")),
            )
        };
        let g = make_s2_graph(
            uid,
            "li",
            "定",
            "DingV",
            &raw_full,
            vec![
                carrier_node("res", "储备充足", "Claim", "Constraint", "S1", None),
                carrier_node("stb", "系统稳定", "Claim", "Outcome", "S1", None),
            ],
            vec![op_edge("op_dir", "IMPLIES", "则", &[src], &[dst], "OBSERVING", "S1")],
            vec![cons],
            Vec::new(),
            retired_steps.clone(),
            Vec::new(),
            Vec::new(),
            dropped,
        );
        return Value::object(&[
            ("schema", Value::from(SITOP_ABDUCE_SCHEMA)),
            ("graph", g),
            ("debts", Value::Array(Vec::new())),
            ("discharged", Value::Array(discharged)),
            ("retired_steps", Value::Array(retired_steps)),
            (
                "consensus_4q",
                build_consensus_4q("有向因果蕴涵骨架（保 src -> dst 方向）", "定", &[], false),
            ),
        ]);
    }

    // --- Pattern 8: Grab -> Stable & Cliff Cases (`抓古松则稳`, `抓飞鸟则稳`, `抓完好固着铁索则稳`, `抓则稳`) ---
    if norm.contains('抓') && (norm.contains('稳') || norm.contains('坠') || norm.contains("铁索")) {
        let is_bird = norm.contains("飞鸟");
        let is_pine = norm.contains("古松");
        let is_intact_chain = norm.contains("完好") && norm.contains("固着") && norm.contains("铁索");
        let is_chain = norm.contains("铁索") && !norm.contains("断");
        let is_broken = norm.contains("索断") || norm.contains("断铁索") || norm.contains("折翼");

        let (uid, anc_id, anc_lbl, cons, epi, fk, debts) = if is_bird {
            (
                "prose_grab_bird",
                "bird",
                "飞鸟",
                and_expr(vec![
                    var_bool("grab"),
                    not_expr(var_bool("anchored")),
                    not_expr(var_bool("intact")),
                    var_bool("flying"),
                    not_expr(var_bool("stable")),
                ]),
                "定",
                "DingV",
                Vec::new(),
            )
        } else if is_pine {
            (
                "prose_grab_pine",
                "pine",
                "古松",
                and_expr(vec![
                    var_bool("grab"),
                    var_bool("anchored"),
                    var_bool("intact"),
                    not_expr(var_bool("flying")),
                    var_bool("stable"),
                ]),
                "定",
                "DingV",
                Vec::new(),
            )
        } else if is_intact_chain || is_chain {
            if is_intact_chain {
                discharged.push(Value::object(&[
                    ("slot", Value::from("?体_固着完好")),
                    ("witness", Value::from("铁索(固着∧完好)")),
                    ("rule", Value::from("NoErasure.ExplicitPremise")),
                ]));
            }
            (
                "prose_grab_chain",
                "chain",
                "铁索",
                and_expr(vec![
                    var_bool("grab"),
                    var_bool("anchored"),
                    var_bool("intact"),
                    var_bool("stable"),
                ]),
                "定",
                "DingV",
                Vec::new(),
            )
        } else if is_broken {
            (
                "prose_grab_broken",
                "broken_anchor",
                "断索",
                and_expr(vec![
                    var_bool("grab"),
                    not_expr(var_bool("intact")),
                    not_expr(var_bool("stable")),
                ]),
                "缺",
                "StepRetired",
                vec![debt_slot("?step_retired", "step_retired", "li", "完好见证已退场 (退)", false)],
            )
        } else {
            // Bare `抓则稳`: open debts on `?体` (anchored/intact) and `?己`
            (
                "prose_grab_bare",
                "obj",
                "载体",
                and_expr(vec![var_bool("grab"), var_bool("stable")]),
                "缺",
                "QueV",
                vec![
                    debt_slot("?体", "missing_premise", "li", "被抓载体 `?体` 及其固着/完好条件缺省", true),
                    debt_slot("?己", "missing_premise", "li", "施事主体 `?己` 缺省", true),
                ],
            )
        };

        let mut g = make_s2_graph(
            uid,
            "li",
            epi,
            fk,
            &raw_full,
            vec![
                carrier_node(anc_id, anc_lbl, "Entity", "Anchor", "S1", None),
                carrier_node("climber", "攀者", "Agent", "Taker", "S1", None),
                carrier_node("stable", "稳", "Claim", "Outcome", "S1", None),
            ],
            vec![
                op_edge("op_grab", "INTERVENE", "抓", &["climber"], &[anc_id], "ENACTING", "S1"),
                op_edge("op_imp", "IMPLIES", "则", &[anc_id], &["stable"], "OBSERVING", "S1"),
            ],
            vec![cons],
            Vec::new(),
            retired_steps.clone(),
            debts.clone(),
            Vec::new(),
            dropped,
        );
        apply_toggles_to_graph(&mut g, toggles);
        let skel = op_print_sketch(&g);
        g.insert("source_sketch_wen", Value::from(skel.as_str()));
        let missing: Vec<String> = debts
            .iter()
            .filter_map(|d| d.str("slot").map(String::from))
            .collect();
        return Value::object(&[
            ("schema", Value::from(SITOP_ABDUCE_SCHEMA)),
            ("graph", g),
            ("debts", Value::Array(debts)),
            ("discharged", Value::Array(discharged)),
            ("retired_steps", Value::Array(retired_steps)),
            (
                "consensus_4q",
                build_consensus_4q("「抓则稳」情境收窄草图 [S2]", epi, &missing, false),
            ),
        ]);
    }

    // --- Pattern 9: Quotient Blindness (`Two lakes` / `linear probe` / `水能载舟，亦能覆舟`) ---
    if contains_any(&lower, &["two lakes", "mussel", "linear probe", "sandbagging"])
        || (norm.contains("载舟") && norm.contains("覆舟"))
    {
        let g = make_s2_graph(
            "prose_quotient_split",
            "li",
            "定",
            "DingV",
            &raw_full,
            vec![
                carrier_node("state_x", "内态甲", "Entity", "Substrate", "S1", None),
                carrier_node("state_y", "内态乙", "Entity", "Substrate", "S1", None),
                carrier_node("obs_q", "粗粒表象", "Observer", "Observer", "S1", None),
                carrier_node("target_p", "存亡分叉", "Claim", "Outcome", "S1", None),
            ],
            vec![
                op_edge("op_obs_x", "OBSERVE", "观", &["obs_q"], &["state_x"], "OBSERVING", "S1"),
                op_edge("op_obs_y", "OBSERVE", "观", &["obs_q"], &["state_y"], "OBSERVING", "S1"),
                op_edge(
                    "op_split",
                    "FIBER_SPLIT",
                    "分",
                    &["state_x", "state_y"],
                    &["target_p"],
                    "OBSERVING",
                    "S1",
                ),
            ],
            vec![and_expr(vec![
                var_bool("obs_agree"),
                var_bool("target_x"),
                not_expr(var_bool("target_y")),
            ])],
            Vec::new(),
            retired_steps.clone(),
            Vec::new(),
            Vec::new(),
            dropped,
        );
        return Value::object(&[
            ("schema", Value::from(SITOP_ABDUCE_SCHEMA)),
            ("graph", g),
            ("debts", Value::Array(Vec::new())),
            ("discharged", Value::Array(discharged)),
            ("retired_steps", Value::Array(retired_steps)),
            (
                "consensus_4q",
                build_consensus_4q("观测裂纤草图 [S2]（对应母律：观盲）", "定", &[], false),
            ),
        ]);
    }

    // --- Pattern 10: Gluing Obstruction (`Mobius` / `crossed` / `scalar leaderboard`) ---
    if contains_any(&lower, &["mobius", "odd parity", "global section", "stakeholder", "scalar leaderboard"]) {
        let g = make_s2_graph(
            "prose_gluing_obstruction",
            "li",
            "定",
            "DingV",
            &raw_full,
            vec![
                carrier_node("p0", "视域甲", "Horizon", "Observer", "S1", None),
                carrier_node("p1", "视域乙", "Horizon", "Observer", "S1", None),
                carrier_node("p2", "视域丙", "Horizon", "Observer", "S1", None),
                carrier_node("gsec", "全局截面", "Claim", "Outcome", "S1", None),
            ],
            vec![
                op_edge("g01", "GLUE", "合", &["p0"], &["p1"], "ENACTING", "S1"),
                op_edge("g12", "GLUE", "合", &["p1"], &["p2"], "ENACTING", "S1"),
                op_edge("g20", "GLUE", "合", &["p2"], &["p0"], "ENACTING", "S1"),
                op_edge("obs_no_sec", "FIBER_SPLIT", "分", &["p0", "p1", "p2"], &["gsec"], "OBSERVING", "S1"),
            ],
            vec![and_expr(vec![
                var_bool("local_valid_0"),
                var_bool("local_valid_1"),
                var_bool("local_valid_2"),
                var_bool("twist_odd"),
                not_expr(var_bool("global_section_exists")),
            ])],
            Vec::new(),
            retired_steps.clone(),
            Vec::new(),
            Vec::new(),
            dropped,
        );
        return Value::object(&[
            ("schema", Value::from(SITOP_ABDUCE_SCHEMA)),
            ("graph", g),
            ("debts", Value::Array(Vec::new())),
            ("discharged", Value::Array(discharged)),
            ("retired_steps", Value::Array(retired_steps)),
            (
                "consensus_4q",
                build_consensus_4q("粘合阻挫草图 [S2]（对应母律：合阻）", "定", &[], false),
            ),
        ]);
    }

    // --- Pattern 11: FW1 Finite-to-Eternal Firewall (`昨验皆稳，故永恒稳`) ---
    if ws.fw1_finite_eternal_blocked {
        let debts = vec![debt_slot(
            "?fw1_finite_to_eternal",
            "fw1_finite_log_boundary",
            "yan",
            "验 ⊭ (FW1): 有限过去样本永不能签发永恒必然证书 (NEVER_CERTIFIED_BY_FINITE_LOGS)",
            true,
        )];
        let g = make_s2_graph(
            "prose_fw1_blocked",
            "yan",
            "缺",
            "QueV",
            &raw_full,
            vec![
                carrier_node("prefix", "有限前缀", "Observer", "Observer", "S2", None),
                carrier_node("full", "全迹", "Entity", "Substrate", "S1", None),
            ],
            vec![op_edge("op_fw1", "EMPIRICAL_GATE", "验", &["prefix"], &["full"], "OBSERVING", "S2")],
            Vec::new(),
            Vec::new(),
            retired_steps.clone(),
            debts.clone(),
            Vec::new(),
            dropped,
        );
        return Value::object(&[
            ("schema", Value::from(SITOP_ABDUCE_SCHEMA)),
            ("graph", g),
            ("debts", Value::Array(debts)),
            ("discharged", Value::Array(discharged)),
            ("retired_steps", Value::Array(retired_steps)),
            (
                "consensus_4q",
                build_consensus_4q("触发验界防火墙（验 ⊭）：有限检验不证永恒", "缺", &[String::from("?fw1_finite_to_eternal")], false),
            ),
        ]);
    }

    // --- Default Fail-Closed Path: Unparsed / Unmapped Clauses -> OPEN_LOCUS:UNMAPPED_YET! ---
    let mut debts: Vec<Value> = ws
        .open_debts
        .iter()
        .map(|d| {
            debt_slot(
                &d.slot,
                if d.kind == DebtKind::UnmappedYet {
                    "unmapped_yet"
                } else {
                    d.kind.as_str()
                },
                if d.stratum == "S2" { "yan" } else { "li" },
                &d.prompt,
                true,
            )
        })
        .collect();
    let clause_label = if raw_full.is_empty() {
        String::from("<empty>")
    } else {
        raw_full.clone()
    };
    dropped.push(dropped_term(&clause_label, "UNPARSED_CLAUSE", true));
    if debts.is_empty() {
        debts.push(debt_slot(
            "?unparsed_clause",
            "unmapped_yet",
            "yan",
            "未解析子句按 fail-closed 原则记为 OPEN_LOCUS:UNMAPPED_YET，绝不静默丢弃或假定 S1",
            true,
        ));
    }
    let unmapped_tokens = vec![Value::from(clause_label.as_str())];
    let carriers: Vec<Value> = ws
        .carriers
        .iter()
        .take(6)
        .enumerate()
        .map(|(i, c)| {
            carrier_node(
                &format!("c_{i}"),
                &c.name,
                "Entity",
                "Anonymous",
                "S2",
                None,
            )
        })
        .collect();
    let fk = if raw_full.is_empty() { "EmptyV" } else { "QueV" };
    let g = make_s2_graph(
        "prose_open_unmapped",
        "yan",
        "缺",
        fk,
        &raw_full,
        carriers,
        vec![op_edge("op_open", "OPEN_LOCUS", "缺", &[], &[], "OBSERVING", "S2")],
        Vec::new(),
        Vec::new(),
        retired_steps.clone(),
        debts.clone(),
        unmapped_tokens,
        dropped,
    );
    let missing: Vec<String> = debts
        .iter()
        .filter_map(|d| d.str("slot").map(String::from))
        .collect();
    Value::object(&[
        ("schema", Value::from(SITOP_ABDUCE_SCHEMA)),
        ("graph", g),
        ("debts", Value::Array(debts)),
        ("discharged", Value::Array(discharged)),
        ("retired_steps", Value::Array(retired_steps)),
        (
            "consensus_4q",
            build_consensus_4q("未解析语句（fail-closed -> OPEN_LOCUS:UNMAPPED_YET）", "缺", &missing, false),
        ),
    ])
}

/// `Op 18` entrypoint in `daoli-cgg`: abduce free prose into `骨架文` + `S2_UNTRUSTED_SKETCH` graph
/// (or apply interactive `--toggle` overrides to a structured graph without needing `diff-ref`).
pub fn execute_sitop_abduce_prose_op(v: &Value) -> Result<Value, Diagnostic> {
    let toggles = extract_toggles(v);
    if let Some(mut g) = v.get("graph").cloned() {
        apply_toggles_to_graph(&mut g, &toggles);
        let skel = op_print_sketch(&g);
        g.insert("source_sketch_wen", Value::from(skel.as_str()));
        return Ok(Value::object(&[
            ("schema", Value::from(SITOP_ABDUCE_SCHEMA)),
            ("graph", g),
        ]));
    }
    let text = v
        .str("text")
        .or_else(|| v.str("source"))
        .unwrap_or("");
    let context = v.str("context").unwrap_or("");
    Ok(abduce_prose_to_sitop(text, context, &toggles))
}
