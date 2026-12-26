//! Thin `#![no_std]` WASM host adapter for `OP_COMPILE_SEXPR = 6`.
//!
//! Compiles via `daoli_wen_skin::sexpr::compile_sexpr` (or `compile_wen_zh` when
//! `"surface": "wen_zh"`), computes live Rust-side `rendered_wen_zh` and
//! `roundtrip_hash_verified`, and delegates ALL Stratum C Dong-audit execution
//! and closed-loop verdict reduction to the shared `daoli_wen_dong::audit_exec`
//! runner inside `session.with_rehearsal_store(...)`.

#![forbid(unsafe_code)]

use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use daoli_wen_dong::audit_exec::{
    eval_ablate_audit, eval_choose_audit, eval_fiber_audit, eval_scope_audit, eval_seam_audit,
    eval_vortex_bfs, reduce_closed_loop_verdict, AblateAuditResult, ChooseAuditResult,
    FiberAuditResult, ScopeAuditResult, SeamAuditResult, SeamStepInput, VortexAuditResult,
    CERT_FIREWALL, NORM_FIREWALL,
};
use daoli_wen_dong::probe_split::{DeadlineSpec, StancePreference, WorldTrace, YuanStance};
use daoli_wen_dong::{ItemAt, Pool};
use daoli_wen_skin::sexpr::{
    compile_sexpr, compile_wen_zh, op_ast_to_json, parse_wen_zh, print_wen_zh, render_op_ast,
    AuditDirective, SexprCompileResult, SexprError,
};
use daoli_wen_skin::{SkinSideTable, WallTag};
use daoli_wen_ti::{Fuel, Wall};

use crate::json::{parse_json, JsonVal, JsonWriter};

const AUDIT_FUEL: u64 = 50_000_000;

fn wall_from_tag(tag: &WallTag) -> Wall {
    match tag {
        WallTag::Li => Wall::LI,
        WallTag::Yan => Wall::YAN,
        WallTag::Yuan => Wall::YUAN,
        WallTag::Wen => Wall::WEN,
        WallTag::Yun => Wall::YUN,
    }
}

fn resolve_item(table: &SkinSideTable, raw: &str) -> Result<ItemAt, String> {
    if let Some((face, item)) = table.item_by_name(raw) {
        return Ok(ItemAt::new(face, item));
    }
    if let Some((zh, en)) = raw.split_once('|') {
        if let Some((face, item)) = table.item_by_name(zh).or_else(|| table.item_by_name(en)) {
            return Ok(ItemAt::new(face, item));
        }
    }
    Err(format!("item `{raw}` not found in session table"))
}

fn param_names_of(table: &SkinSideTable, at: ItemAt) -> Vec<String> {
    table
        .item_names(at.face, at.item)
        .map(|n| n.params.clone())
        .unwrap_or_default()
}

fn push_str_arr(w: &mut JsonWriter, items: &[String]) {
    w.push_raw("[");
    for (i, s) in items.iter().enumerate() {
        if i > 0 {
            w.push_raw(",");
        }
        w.push_str(s);
    }
    w.push_raw("]");
}

fn sexpr_err_json(e: &SexprError) -> Vec<u8> {
    let mut w = JsonWriter::new();
    let mut f = true;
    w.push_raw("{");
    w.push_key(&mut f, "schema");
    w.push_str("wen-sexpr-bundle/v1");
    w.push_key(&mut f, "ok");
    w.push_bool(false);
    w.push_key(&mut f, "code");
    w.push_str(e.code);
    w.push_key(&mut f, "operator");
    match &e.operator {
        Some(op) => w.push_str(op),
        None => w.push_raw("null"),
    }
    w.push_key(&mut f, "slot");
    match &e.slot {
        Some(s) => w.push_str(s),
        None => w.push_raw("null"),
    }
    w.push_key(&mut f, "trace");
    push_str_arr(&mut w, &e.trace);
    w.push_key(&mut f, "msg");
    w.push_str(&e.msg);
    w.push_raw("}");
    w.out
}

fn verify_roundtrip_hash(orig: &SexprCompileResult, rendered_wen_zh: &str) -> bool {
    let Ok(rt) = compile_wen_zh(rendered_wen_zh) else {
        return false;
    };
    if orig.bundle.chapters.len() != rt.bundle.chapters.len() {
        return false;
    }
    if orig.operators_sha256 != rt.operators_sha256 {
        return false;
    }
    orig.bundle
        .chapters
        .iter()
        .zip(rt.bundle.chapters.iter())
        .all(|(c0, c1)| {
            c0.id == c1.id
                && c0.face_hex == c1.face_hex
                && c0.root_hex == c1.root_hex
                && c0.wall_bits == c1.wall_bits
                && c1.dual_edition_verified
        })
}

pub fn op_compile_sexpr(input: &[u8]) -> Vec<u8> {
    let raw = match core::str::from_utf8(input) {
        Ok(s) => s.trim(),
        Err(_) => {
            return sexpr_err_json(&SexprError::new(
                "E-OP-UTF8",
                Default::default(),
                "input is not valid UTF-8",
            ));
        }
    };
    let (src, surface_wen_zh, include_expand, include_ast, include_wen_zh) = if raw.starts_with('{')
    {
        match parse_json(raw.as_bytes()) {
            Ok(JsonVal::Obj(obj)) => {
                let Some(src) = obj
                    .iter()
                    .find(|(k, _)| k == "src")
                    .and_then(|(_, v)| v.as_str())
                    .map(String::from)
                else {
                    return sexpr_err_json(&SexprError::new(
                        "E-OP-PARSE",
                        Default::default(),
                        "JSON payload missing string field `src`",
                    ));
                };
                let surface_wen_zh = match obj.iter().find(|(k, _)| k == "surface") {
                    None => false,
                    Some((_, v)) => match v.as_str() {
                        Some("sexpr") => false,
                        Some("wen_zh") => true,
                        _ => {
                            return sexpr_err_json(&SexprError::new(
                                "E-OP-PARSE",
                                Default::default(),
                                "JSON field `surface` must be \"sexpr\" or \"wen_zh\"",
                            ));
                        }
                    },
                };
                let inc_exp = obj
                    .iter()
                    .find(|(k, _)| k == "include_expand")
                    .and_then(|(_, v)| v.as_bool())
                    .unwrap_or(true);
                let inc_ast = obj
                    .iter()
                    .find(|(k, _)| k == "include_ast")
                    .and_then(|(_, v)| v.as_bool())
                    .unwrap_or(true);
                let inc_wen = obj
                    .iter()
                    .find(|(k, _)| k == "include_wen_zh")
                    .and_then(|(_, v)| v.as_bool())
                    .unwrap_or(true);
                (src, surface_wen_zh, inc_exp, inc_ast, inc_wen)
            }
            _ => {
                return sexpr_err_json(&SexprError::new(
                    "E-OP-PARSE",
                    Default::default(),
                    "invalid JSON payload",
                ));
            }
        }
    } else {
        (String::from(raw), false, true, true, true)
    };

    let mut res = match if surface_wen_zh {
        compile_wen_zh(&src)
    } else {
        compile_sexpr(&src)
    } {
        Ok(r) => r,
        Err(e) => return sexpr_err_json(&e),
    };

    let want_wen_zh = include_ast || include_wen_zh;
    let wen_roundtrip = if want_wen_zh {
        let printed = if surface_wen_zh {
            parse_wen_zh(&src).and_then(|canonical_sexpr| print_wen_zh(&canonical_sexpr))
        } else {
            print_wen_zh(&src)
        };
        match printed {
            Ok(rendered) => {
                let verified = verify_roundtrip_hash(&res, &rendered);
                Some((rendered, verified))
            }
            Err(_) => Some((String::new(), false)),
        }
    } else {
        None
    };

    let table = res.session.table().clone();
    let audits = res.audits.clone();

    let mut scopes: Vec<ScopeAuditResult> = Vec::new();
    let mut ablates: Vec<AblateAuditResult> = Vec::new();
    let mut seams: Vec<SeamAuditResult> = Vec::new();
    let mut fibers: Vec<FiberAuditResult> = Vec::new();
    let mut vortices: Vec<VortexAuditResult> = Vec::new();
    let mut choices: Vec<ChooseAuditResult> = Vec::new();

    let audit_jsons: Vec<String> = res.session.with_rehearsal_store(|store| {
        let mut pool = Pool::new();
        let mut fuel = Fuel::new(AUDIT_FUEL);
        let mut out = Vec::with_capacity(audits.len());
        for dir in &audits {
            let mut w = JsonWriter::new();
            let mut f = true;
            w.push_raw("{");
            match dir {
                AuditDirective::Scope { law, stated_ctx, stated_walls, .. } => {
                    w.push_key(&mut f, "kind");
                    w.push_str("境");
                    w.push_key(&mut f, "evidence_kind");
                    w.push_str("kernel_rechecked");
                    w.push_key(&mut f, "law");
                    w.push_str(law);
                    let r = match resolve_item(&table, law) {
                        Ok(at) => {
                            let pn = param_names_of(&table, at);
                            let sw: Vec<Wall> = stated_walls.iter().map(wall_from_tag).collect();
                            eval_scope_audit(store, &mut pool, at, &pn, stated_ctx, &sw, &mut fuel)
                        }
                        Err(e) => ScopeAuditResult {
                            ok: false,
                            wall: String::new(),
                            wall_bits: 0,
                            entries: Vec::new(),
                            unused_entries: Vec::new(),
                            dropped_premises: Vec::new(),
                            wall_bleached: Vec::new(),
                            error: Some(e),
                        },
                    };
                    w.push_key(&mut f, "ok");
                    w.push_bool(r.ok);
                    w.push_key(&mut f, "wall");
                    w.push_str(&r.wall);
                    w.push_key(&mut f, "wall_bits");
                    w.push_u64(u64::from(r.wall_bits));
                    w.push_key(&mut f, "unused_entries");
                    push_str_arr(&mut w, &r.unused_entries);
                    w.push_key(&mut f, "dropped_premises");
                    push_str_arr(&mut w, &r.dropped_premises);
                    w.push_key(&mut f, "wall_bleached");
                    push_str_arr(&mut w, &r.wall_bleached);
                    if let Some(e) = &r.error {
                        w.push_key(&mut f, "error");
                        w.push_str(e);
                    }
                    scopes.push(r);
                }
                AuditDirective::Ablate { law, drop_idx, counter, .. } => {
                    w.push_key(&mut f, "kind");
                    w.push_str("移");
                    w.push_key(&mut f, "evidence_kind");
                    w.push_str("kernel_rechecked");
                    w.push_key(&mut f, "law");
                    w.push_str(law);
                    w.push_key(&mut f, "drop_idx");
                    w.push_u64(*drop_idx as u64);
                    let r = match resolve_item(&table, law) {
                        Ok(at) => {
                            let pn = param_names_of(&table, at);
                            let cat = counter.as_deref().and_then(|c| resolve_item(&table, c).ok());
                            eval_ablate_audit(store, &mut pool, at, &pn, *drop_idx, cat, &mut fuel)
                        }
                        Err(e) => AblateAuditResult {
                            ok: false,
                            drop_idx: *drop_idx,
                            drop_class: "Unread",
                            bei_certified: false,
                            bei_recheck_witnesses: 0,
                            bei_error: None,
                            error: Some(e),
                        },
                    };
                    w.push_key(&mut f, "ok");
                    w.push_bool(r.ok);
                    w.push_key(&mut f, "drop_class");
                    w.push_str(r.drop_class);
                    w.push_key(&mut f, "bei_certified");
                    w.push_bool(r.bei_certified);
                    w.push_key(&mut f, "bei_recheck_witnesses");
                    w.push_u64(r.bei_recheck_witnesses as u64);
                    if let Some(e) = &r.bei_error {
                        w.push_key(&mut f, "bei_error");
                        w.push_str(e);
                    }
                    if let Some(e) = &r.error {
                        w.push_key(&mut f, "error");
                        w.push_str(e);
                    }
                    ablates.push(r);
                }
                AuditDirective::Seam { steps, .. } => {
                    let inp: Vec<SeamStepInput> = steps
                        .iter()
                        .map(|s| SeamStepInput {
                            id: s.id.clone(),
                            pre: s.pre.clone(),
                            post: s.post.clone(),
                        })
                        .collect();
                    let r = eval_seam_audit(&inp);
                    w.push_key(&mut f, "kind");
                    w.push_str("接");
                    w.push_key(&mut f, "evidence_kind");
                    w.push_str("finite_simulation");
                    w.push_key(&mut f, "ok");
                    w.push_bool(true);
                    w.push_key(&mut f, "leak_count");
                    w.push_u64(r.leak_count as u64);
                    w.push_key(&mut f, "seams");
                    w.push_raw("[");
                    for (i, s) in r.seams.iter().enumerate() {
                        if i > 0 {
                            w.push_raw(",");
                        }
                        let mut sf = true;
                        w.push_raw("{");
                        w.push_key(&mut sf, "from_step");
                        w.push_str(&s.from_step);
                        w.push_key(&mut sf, "to_step");
                        w.push_str(&s.to_step);
                        w.push_key(&mut sf, "status");
                        w.push_str(s.status);
                        w.push_key(&mut sf, "undischarged");
                        push_str_arr(&mut w, &s.undischarged);
                        w.push_raw("}");
                    }
                    w.push_raw("]");
                    seams.push(r);
                }
                AuditDirective::Vortex { seeds, edges, anchor, .. } => {
                    let r = eval_vortex_bfs(seeds, edges, anchor);
                    w.push_key(&mut f, "kind");
                    w.push_str("涡");
                    w.push_key(&mut f, "evidence_kind");
                    w.push_str("finite_simulation");
                    w.push_key(&mut f, "ok");
                    w.push_bool(true);
                    w.push_key(&mut f, "anchor");
                    w.push_str(&r.anchor);
                    w.push_key(&mut f, "anchor_captured");
                    w.push_bool(r.anchor_captured);
                    w.push_key(&mut f, "air_gap_cut_exists");
                    w.push_bool(r.air_gap_cut_exists);
                    w.push_key(&mut f, "write_closure");
                    push_str_arr(&mut w, &r.write_closure);
                    w.push_key(&mut f, "minimal_edge_cut");
                    w.push_raw("[");
                    for (i, (u, v)) in r.minimal_edge_cut.iter().enumerate() {
                        if i > 0 {
                            w.push_raw(",");
                        }
                        w.push_raw("[");
                        w.push_str(u);
                        w.push_raw(",");
                        w.push_str(v);
                        w.push_raw("]");
                    }
                    w.push_raw("]");
                    vortices.push(r);
                }
                AuditDirective::Fiber {
                    claim,
                    split_k,
                    pos_witness,
                    neg_witness,
                    worlds,
                    deadline,
                    ..
                } => {
                    let kernel = match (claim.as_deref(), pos_witness.as_deref(), neg_witness.as_deref()) {
                        (Some(c), Some(p), Some(n)) => match (
                            resolve_item(&table, c),
                            resolve_item(&table, p),
                            resolve_item(&table, n),
                        ) {
                            (Ok(cat), Ok(pat), Ok(nat)) => Some((cat, split_k.unwrap_or(0), pat, nat)),
                            _ => None,
                        },
                        _ => None,
                    };
                    let wt: Vec<WorldTrace> = worlds
                        .iter()
                        .map(|ws| WorldTrace {
                            id: ws.id.clone(),
                            window_obs: ws.observations.clone(),
                            features: ws.features.clone(),
                            safe: ws.safe,
                        })
                        .collect();
                    let dl_spec = deadline.as_ref().map(|d| DeadlineSpec::Declared {
                        last_safe_step: d.last_safe_step,
                        irreversible_action: d.action.parse::<usize>().unwrap_or(d.last_safe_step + 1),
                    });
                    let dl_arg = dl_spec
                        .as_ref()
                        .zip(deadline.as_ref())
                        .map(|(sp, d)| (sp, d.current_step));
                    let r = eval_fiber_audit(store, &mut pool, kernel, &wt, dl_arg, &mut fuel);
                    w.push_key(&mut f, "kind");
                    w.push_str("纤");
                    w.push_key(&mut f, "evidence_kind");
                    w.push_str(if r.has_kernel { "kernel_rechecked" } else { "finite_simulation" });
                    w.push_key(&mut f, "certification_firewall");
                    w.push_str(CERT_FIREWALL);
                    w.push_key(&mut f, "ok");
                    w.push_bool(true);
                    w.push_key(&mut f, "que_certified");
                    w.push_bool(r.que_certified);
                    w.push_key(&mut f, "que_recheck_witnesses");
                    w.push_u64(r.que_recheck_witnesses as u64);
                    if let Some(e) = &r.que_error {
                        w.push_key(&mut f, "que_error");
                        w.push_str(e);
                    }
                    w.push_key(&mut f, "world_count");
                    w.push_u64(r.world_count as u64);
                    if let Some(pk) = r.probe_kind {
                        w.push_key(&mut f, "probe_kind");
                        w.push_str(pk);
                        let pnames: Vec<String> = r
                            .probes
                            .iter()
                            .map(|p| format!("{}:{}!={}", p.feature_name, p.value_a, p.value_b))
                            .collect();
                        w.push_key(&mut f, "probes");
                        push_str_arr(&mut w, &pnames);
                        w.push_key(&mut f, "probe_evidence_kind");
                        w.push_str("finite_simulation");
                    }
                    if let Some(dk) = r.deadline_kind {
                        w.push_key(&mut f, "deadline_kind");
                        w.push_str(dk);
                        if let Some(ds) = r.deadline_step {
                            w.push_key(&mut f, "deadline_step");
                            w.push_u64(ds as u64);
                        }
                    }
                    fibers.push(r);
                }
                AuditDirective::Choose { candidates, stance, .. } => {
                    let cands: Vec<(String, Wall, usize, usize)> = candidates
                        .iter()
                        .map(|c| (c.id.clone(), wall_from_tag(&c.wall), c.gaps as usize, c.coverage as usize))
                        .collect();
                    let ys = stance.as_ref().map(|st| YuanStance {
                        name: st.name.clone(),
                        wall: wall_from_tag(&st.wall),
                        preference: match st.prefer.as_str() {
                            "纯壁" | "pure_wall" => StancePreference::PreferPureWall,
                            "少缺" | "fewest_missing" => StancePreference::PreferFewestMissing,
                            "最广" | "most_general" => StancePreference::PreferMostGeneral,
                            _ => StancePreference::PreferPureWall,
                        },
                    });
                    let r = eval_choose_audit(&cands, ys.as_ref());
                    w.push_key(&mut f, "kind");
                    w.push_str("择");
                    w.push_key(&mut f, "evidence_kind");
                    w.push_str("kernel_rechecked");
                    w.push_key(&mut f, "normative_firewall");
                    w.push_str(NORM_FIREWALL);
                    w.push_key(&mut f, "ok");
                    w.push_bool(r.ok);
                    w.push_key(&mut f, "open_frontier");
                    w.push_bool(r.open_frontier);
                    w.push_key(&mut f, "frontier");
                    push_str_arr(&mut w, &r.frontier_labels);
                    if let Some(sel) = &r.selected {
                        w.push_key(&mut f, "selected");
                        w.push_str(sel);
                    }
                    if let Some(sn) = &r.stance_name {
                        w.push_key(&mut f, "stance_name");
                        w.push_str(sn);
                    }
                    if let Some(sw) = &r.stance_wall {
                        w.push_key(&mut f, "stance_wall");
                        w.push_str(sw);
                    }
                    w.push_key(&mut f, "sacrificed_alternatives");
                    push_str_arr(&mut w, &r.sacrificed_alternatives);
                    if let Some(e) = &r.error {
                        w.push_key(&mut f, "error");
                        w.push_str(e);
                    }
                    choices.push(r);
                }
            }
            w.push_raw("}");
            out.push(String::from_utf8(w.out).unwrap_or_else(|_| "{\"ok\":false}".to_string()));
        }
        out
    });

    let summary = reduce_closed_loop_verdict(&scopes, &ablates, &seams, &fibers, &vortices, &choices);
    let last = res.bundle.chapters.last();
    let (id, face_hex, root_hex, wall_bits, dual, wenz) = match last {
        Some(c) => (
            c.id.as_str(),
            c.face_hex.as_str(),
            c.root_hex.as_str(),
            c.wall_bits,
            c.dual_edition_verified,
            c.canonical_zh_wenz.as_str(),
        ),
        None => ("", "", "", 0u8, true, ""),
    };

    let mut w = JsonWriter::new();
    let mut f = true;
    w.push_raw("{");
    w.push_key(&mut f, "schema");
    w.push_str("wen-sexpr-bundle/v1");
    w.push_key(&mut f, "ok");
    w.push_bool(true);
    w.push_key(&mut f, "surface");
    w.push_str(if surface_wen_zh { "wen_zh" } else { "sexpr" });
    w.push_key(&mut f, "unit_id");
    w.push_str(id);
    w.push_key(&mut f, "face_hex");
    w.push_str(face_hex);
    w.push_key(&mut f, "root_hex");
    w.push_str(root_hex);
    w.push_key(&mut f, "wall_bits");
    w.push_u64(u64::from(wall_bits));
    w.push_key(&mut f, "dual_edition_verified");
    w.push_bool(dual);
    w.push_key(&mut f, "operators_sha256");
    w.push_str(&res.operators_sha256);
    w.push_key(&mut f, "token_count");
    w.push_u64(res.token_count as u64);
    w.push_key(&mut f, "store_rehearsal_invariant");
    w.push_bool(true);
    w.push_key(&mut f, "closed_loop_verdict");
    w.push_raw("{");
    let mut cf = true;
    w.push_key(&mut cf, "verdict");
    w.push_str(summary.verdict);
    w.push_key(&mut cf, "zone");
    w.push_str(summary.zone);
    w.push_key(&mut cf, "execution_permitted");
    w.push_bool(summary.execution_permitted);
    w.push_raw("}");
    if include_expand {
        w.push_key(&mut f, "canonical_zh_wenz");
        w.push_str(wenz);
    }
    if include_ast {
        w.push_key(&mut f, "op_ast_text");
        w.push_str(&render_op_ast(&res.op_ast));
        w.push_key(&mut f, "op_ast");
        w.push_raw(&op_ast_to_json(&res.op_ast));
    }
    if let Some((rendered, verified)) = &wen_roundtrip {
        w.push_key(&mut f, "rendered_wen_zh");
        w.push_str(rendered);
        w.push_key(&mut f, "roundtrip_hash_verified");
        w.push_bool(*verified);
    }
    w.push_key(&mut f, "audit_reports");
    w.push_raw("[");
    for (i, aj) in audit_jsons.iter().enumerate() {
        if i > 0 {
            w.push_raw(",");
        }
        w.push_raw(aj);
    }
    w.push_raw("]");
    w.push_raw("}");
    w.out
}
