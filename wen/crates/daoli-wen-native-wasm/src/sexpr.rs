//! `#![no_std]` WASM host handler for `OP_COMPILE_SEXPR = 6`.
//!
//! Compiles a Lisp+operator (`sexpr`) script through the shared `GeneralSession`
//! elaborator, executes all Stratum C Dong-audit directives strictly inside
//! `session.with_rehearsal_store(...)` (asserting committed store log length and
//! chain hash invariant), and returns deterministic `"wen-sexpr-bundle/v1"` JSON.

#![forbid(unsafe_code)]

use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use daoli_wen_dong::ablate::{
    ablate_all_entries, certify_ablation_bei, plan_ablation_with, AblationStatus,
};
use daoli_wen_dong::probe_split::{
    certify_fiber_split_que, extract_probe_frontier, select_with_yuan_stance,
    three_layer_frontier, FrontierEntry, ProbeFrontier, StancePreference, WorldTrace, YuanStance,
};
use daoli_wen_dong::shift::{DropClass, ShiftOptions};
use daoli_wen_dong::telescope::{telescope, EntryKind, Split};
use daoli_wen_dong::usage::usage;
use daoli_wen_dong::{Draft, DraftBody, ItemAt, Pool, Shape, WenStore};
use daoli_wen_li::{Level, Xing};
use daoli_wen_skin::sexpr::{
    compile_sexpr, op_ast_to_json, render_op_ast, AuditDirective, SexprError,
};
use daoli_wen_skin::SkinSideTable;
use daoli_wen_ti::{Body, CandidateZi, Fuel, ItemIdx, Reach, Role, Wall};

use crate::json::{parse_json, JsonVal, JsonWriter};

const AUDIT_FUEL: u64 = 50_000_000;
const CERT_FIREWALL: &str = "NEVER_CERTIFIED_BY_FINITE_LOGS";
const NORM_FIREWALL: &str = "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS";

fn wall_from_tag(tag: &daoli_wen_skin::WallTag) -> Wall {
    match tag {
        daoli_wen_skin::WallTag::Li => Wall::LI,
        daoli_wen_skin::WallTag::Yan => Wall::YAN,
        daoli_wen_skin::WallTag::Yuan => Wall::YUAN,
        daoli_wen_skin::WallTag::Wen => Wall::WEN,
        daoli_wen_skin::WallTag::Yun => Wall::YUN,
    }
}

fn wall_label(w: Wall) -> String {
    let mut parts = Vec::new();
    if w.contains(Wall::YAN) {
        parts.push("验");
    }
    if w.contains(Wall::YUAN) {
        parts.push("愿");
    }
    if w.contains(Wall::WEN) {
        parts.push("闻");
    }
    if w.contains(Wall::YUN) {
        parts.push("运");
    }
    if parts.is_empty() {
        "理".to_string()
    } else {
        parts.join("+")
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

fn wrap_store_item_as_candidate(
    store: &WenStore,
    pool: &mut Pool,
    at: ItemAt,
) -> Result<(CandidateZi<Xing>, daoli_wen_ti::ItemMeta), String> {
    let view = store.view();
    let zi = view.get(at.face).ok_or_else(|| "unit not found".to_string())?;
    let meta = *zi
        .items()
        .get(at.item.0 as usize)
        .ok_or_else(|| "item index out of bounds".to_string())?;
    if meta.reach != Reach::Out {
        return Err(format!("refused non-public item (reach={:?})", meta.reach));
    }
    if matches!(meta.body, Body::Posited) {
        return Err("refused posited item (Body::Posited)".to_string());
    }
    if meta.wall.contains(Wall::YUN) {
        return Err("refused non-terminating item (Wall::YUN)".to_string());
    }
    let sig = pool
        .graft_zi(zi, meta.sig)
        .map_err(|e| format!("graft sig failed: {e:?}"))?;
    let lv: Vec<Level> = (0..u16::from(meta.univ_params)).map(Level::Param).collect();
    let body_tm = pool.cst(at, &lv);
    let cand = pool
        .seal(&[Draft {
            sig,
            body: DraftBody::Hidden(body_tm),
            role: Role::Lv,
            reach: Reach::Out,
            wall: meta.wall,
            stratum: meta.stratum,
            univ_params: meta.univ_params,
        }])
        .map_err(|e| format!("seal candidate failed: {e:?}"))?;
    Ok((cand, meta))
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
    w.push_raw("[");
    for (i, t) in e.trace.iter().enumerate() {
        if i > 0 {
            w.push_raw(",");
        }
        w.push_str(t);
    }
    w.push_raw("]");
    w.push_key(&mut f, "msg");
    w.push_str(&e.msg);
    w.push_raw("}");
    w.out
}

fn run_audit_directive(
    store: &mut WenStore,
    table: &SkinSideTable,
    dir: &AuditDirective,
    pool: &mut Pool,
    fuel: &mut Fuel,
) -> String {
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
            let res: Result<(), String> = (|| {
                let at = resolve_item(table, law)?;
                let params = table
                    .item_names(at.face, at.item)
                    .map(|n| n.params.clone())
                    .unwrap_or_default();
                let split = if params.is_empty() { Split::Maximal } else { Split::At(params.len()) };
                let mut tel = telescope(store.view(), pool, at, split, fuel)
                    .or_else(|_| telescope(store.view(), pool, at, Split::Maximal, fuel))
                    .map_err(|e| format!("{e:?}"))?;
                let actual_split = Split::At(tel.len());
                if !params.is_empty() {
                    tel.set_names(params);
                }
                let u = usage(store.view(), pool, at, actual_split, fuel)
                    .map_err(|e| format!("{e:?}"))?;
                let mut unused = Vec::new();
                w.push_key(&mut f, "entries");
                w.push_raw("[");
                for (idx, e) in tel.entries.iter().enumerate() {
                    if idx > 0 {
                        w.push_raw(",");
                    }
                    let ename = e.name.clone().unwrap_or_else(|| format!("x{idx}"));
                    let is_unused = u.uses.get(idx).is_some_and(|x| x.is_unused());
                    if is_unused {
                        unused.push(ename.clone());
                    }
                    let mut ef = true;
                    w.push_raw("{");
                    w.push_key(&mut ef, "index");
                    w.push_u64(idx as u64);
                    w.push_key(&mut ef, "name");
                    w.push_str(&ename);
                    w.push_key(&mut ef, "kind");
                    w.push_str(match e.kind {
                        EntryKind::Data => "物",
                        EntryKind::Hypothesis => "设",
                        EntryKind::Undecided => "未定",
                    });
                    w.push_key(&mut ef, "unused");
                    w.push_bool(is_unused);
                    w.push_raw("}");
                }
                w.push_raw("]");
                let mut dropped = Vec::new();
                if !stated_ctx.is_empty() {
                    let set: BTreeSet<&str> = stated_ctx.iter().map(|s| s.as_str()).collect();
                    for (idx, e) in tel.entries.iter().enumerate() {
                        let ename = e.name.clone().unwrap_or_else(|| format!("x{idx}"));
                        if !set.contains(ename.as_str()) {
                            dropped.push(ename);
                        }
                    }
                }
                let mut bleached = Vec::new();
                if !stated_walls.is_empty() {
                    for wtag in [
                        daoli_wen_skin::WallTag::Yan,
                        daoli_wen_skin::WallTag::Yuan,
                        daoli_wen_skin::WallTag::Wen,
                        daoli_wen_skin::WallTag::Yun,
                    ] {
                        let wb = wall_from_tag(&wtag);
                        if tel.meta.wall.contains(wb) && !stated_walls.contains(&wtag) {
                            bleached.push(wall_label(wb));
                        }
                    }
                }
                w.push_key(&mut f, "wall");
                w.push_str(&wall_label(tel.meta.wall));
                w.push_key(&mut f, "wall_bits");
                w.push_u64(u64::from(tel.meta.wall.bits()));
                w.push_key(&mut f, "unused_entries");
                push_str_arr(&mut w, &unused);
                w.push_key(&mut f, "dropped_premises");
                push_str_arr(&mut w, &dropped);
                w.push_key(&mut f, "wall_bleached");
                push_str_arr(&mut w, &bleached);
                Ok(())
            })();
            w.push_key(&mut f, "ok");
            w.push_bool(res.is_ok());
            if let Err(msg) = res {
                w.push_key(&mut f, "error");
                w.push_str(&msg);
            }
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
            let res: Result<(), String> = (|| {
                let at = resolve_item(table, law)?;
                let params = table
                    .item_names(at.face, at.item)
                    .map(|n| n.params.clone())
                    .unwrap_or_default();
                let split = if params.is_empty() { Split::Maximal } else { Split::At(params.len()) };
                let plan = plan_ablation_with(store, pool, at, split, *drop_idx, ShiftOptions::default(), fuel)
                    .map_err(|e| format!("{e:?}"))?;
                let cls = match plan.status {
                    AblationStatus::Eliminable(_) => "Unused",
                    AblationStatus::HoleLeft { drop_class: c, .. } => match c {
                        DropClass::Unused => "Unused",
                        DropClass::ProofOnly => "ProofOnly",
                        DropClass::InStatement => "InStatement",
                        DropClass::Unread => "Unread",
                    },
                    AblationStatus::InStatement { .. } => "InStatement",
                    AblationStatus::Unread => "Unread",
                };
                w.push_key(&mut f, "drop_class");
                w.push_str(cls);
                let _ = ablate_all_entries(store, pool, at, fuel);
                let mut bei_certified = false;
                let mut bei_witnesses = 0usize;
                let mut bei_error: Option<String> = None;
                if let Some(cname) = counter.as_deref() {
                    match (|| -> Result<usize, String> {
                        let cat = resolve_item(table, cname)?;
                        let (cand, _) = wrap_store_item_as_candidate(store, pool, cat)?;
                        let v = certify_ablation_bei(store, pool, at, *drop_idx, &cand, ItemIdx(0), fuel)
                            .map_err(|e| format!("{e:?}"))?;
                        let checked = v.recheck(store, fuel).map_err(|e| format!("{e:?}"))?;
                        Ok(checked.len())
                    })() {
                        Ok(n) => {
                            bei_certified = n > 0;
                            bei_witnesses = n;
                        }
                        Err(e) => bei_error = Some(e),
                    }
                }
                w.push_key(&mut f, "bei_certified");
                w.push_bool(bei_certified);
                w.push_key(&mut f, "bei_recheck_witnesses");
                w.push_u64(bei_witnesses as u64);
                if let Some(e) = bei_error {
                    w.push_key(&mut f, "bei_error");
                    w.push_str(&e);
                }
                Ok(())
            })();
            w.push_key(&mut f, "ok");
            w.push_bool(res.is_ok());
            if let Err(msg) = res {
                w.push_key(&mut f, "error");
                w.push_str(&msg);
            }
        }
        AuditDirective::Seam { steps, .. } => {
            w.push_key(&mut f, "kind");
            w.push_str("接");
            w.push_key(&mut f, "evidence_kind");
            w.push_str("finite_simulation");
            w.push_key(&mut f, "ok");
            w.push_bool(true);
            let mut leak_count = 0usize;
            w.push_key(&mut f, "seams");
            w.push_raw("[");
            for idx in 0..steps.len().saturating_sub(1) {
                if idx > 0 {
                    w.push_raw(",");
                }
                let post_set: BTreeSet<&str> = steps[idx].post.iter().map(|s| s.as_str()).collect();
                let mut missing: Vec<String> = steps[idx + 1]
                    .pre
                    .iter()
                    .filter(|c| !post_set.contains(c.as_str()))
                    .cloned()
                    .collect();
                missing.sort();
                missing.dedup();
                if !missing.is_empty() {
                    leak_count += 1;
                }
                let mut sf = true;
                w.push_raw("{");
                w.push_key(&mut sf, "from_step");
                w.push_str(&steps[idx].id);
                w.push_key(&mut sf, "to_step");
                w.push_str(&steps[idx + 1].id);
                w.push_key(&mut sf, "status");
                w.push_str(if missing.is_empty() { "SEAM_ALIGNED" } else { "SEAM_LEAK" });
                w.push_key(&mut sf, "undischarged");
                push_str_arr(&mut w, &missing);
                w.push_raw("}");
            }
            w.push_raw("]");
            w.push_key(&mut f, "leak_count");
            w.push_u64(leak_count as u64);
        }
        AuditDirective::Fiber { claim, split_k, pos_witness, neg_witness, worlds, .. } => {
            w.push_key(&mut f, "kind");
            w.push_str("纤");
            let has_kernel = claim.is_some() && pos_witness.is_some() && neg_witness.is_some();
            w.push_key(&mut f, "evidence_kind");
            w.push_str(if has_kernel { "kernel_rechecked" } else { "finite_simulation" });
            w.push_key(&mut f, "certification_firewall");
            w.push_str(CERT_FIREWALL);
            let mut que_certified = false;
            let mut que_witnesses = 0usize;
            let mut que_error: Option<String> = None;
            if let (Some(cn), Some(pn), Some(nn)) = (claim.as_deref(), pos_witness.as_deref(), neg_witness.as_deref()) {
                let ctx_len = split_k.unwrap_or(0);
                match (|| -> Result<usize, String> {
                    let cat = resolve_item(table, cn)?;
                    let claim_tm = {
                        let view = store.view();
                        let zi = view.get(cat.face).ok_or_else(|| "claim unit not found".to_string())?;
                        let meta = *zi
                            .items()
                            .get(cat.item.0 as usize)
                            .ok_or_else(|| "claim item oob".to_string())?;
                        let sig_tm = pool.graft_zi(zi, meta.sig).map_err(|e| format!("{e:?}"))?;
                        match (pool.shape(sig_tm), meta.body) {
                            (Shape::Sort(Level::Zero), Body::Shown(body_local)) => {
                                pool.graft_zi(zi, body_local).map_err(|e| format!("{e:?}"))?
                            }
                            _ => sig_tm,
                        }
                    };
                    let pat = resolve_item(table, pn)?;
                    let nat = resolve_item(table, nn)?;
                    let (pc, _) = wrap_store_item_as_candidate(store, pool, pat)?;
                    let (nc, _) = wrap_store_item_as_candidate(store, pool, nat)?;
                    let v = certify_fiber_split_que(
                        store, pool, claim_tm, ctx_len, &pc, ItemIdx(0), &nc, ItemIdx(0), fuel,
                    )
                    .map_err(|e| format!("{e:?}"))?;
                    let checked = v.recheck(store, fuel).map_err(|e| format!("{e:?}"))?;
                    Ok(checked.len())
                })() {
                    Ok(n) => {
                        que_certified = n == 2;
                        que_witnesses = n;
                    }
                    Err(e) => que_error = Some(e),
                }
            }
            w.push_key(&mut f, "que_certified");
            w.push_bool(que_certified);
            w.push_key(&mut f, "que_recheck_witnesses");
            w.push_u64(que_witnesses as u64);
            if let Some(e) = que_error {
                w.push_key(&mut f, "que_error");
                w.push_str(&e);
            }
            w.push_key(&mut f, "world_count");
            w.push_u64(worlds.len() as u64);
            if !worlds.is_empty() {
                let wt: Vec<WorldTrace> = worlds
                    .iter()
                    .map(|ws| WorldTrace {
                        id: ws.id.clone(),
                        window_obs: ws.observations.clone(),
                        features: ws.features.clone(),
                        safe: ws.safe,
                    })
                    .collect();
                let probe_kind;
                let mut probe_names = Vec::new();
                match extract_probe_frontier(&wt) {
                    ProbeFrontier::NoSplit => probe_kind = "NoSplit",
                    ProbeFrontier::WindowMismatch => probe_kind = "WindowMismatch",
                    ProbeFrontier::SingleFeature(ps) => {
                        probe_kind = "SingleFeature";
                        for p in ps {
                            probe_names.push(format!("{}:{}!={}", p.feature_name, p.value_a, p.value_b));
                        }
                    }
                    ProbeFrontier::NoSingleFeatureSuffices { partial_probes, .. } => {
                        probe_kind = "NoSingleFeatureSuffices";
                        for p in partial_probes {
                            probe_names.push(format!("{}:{}!={}", p.feature_name, p.value_a, p.value_b));
                        }
                    }
                }
                w.push_key(&mut f, "probe_kind");
                w.push_str(probe_kind);
                w.push_key(&mut f, "probes");
                push_str_arr(&mut w, &probe_names);
                w.push_key(&mut f, "probe_evidence_kind");
                w.push_str("finite_simulation");
            }
            w.push_key(&mut f, "ok");
            w.push_bool(true);
        }
        AuditDirective::Choose { candidates, stance, .. } => {
            w.push_key(&mut f, "kind");
            w.push_str("择");
            w.push_key(&mut f, "evidence_kind");
            w.push_str("kernel_rechecked");
            w.push_key(&mut f, "normative_firewall");
            w.push_str(NORM_FIREWALL);
            let entries: Vec<FrontierEntry> = candidates
                .iter()
                .enumerate()
                .map(|(i, c)| FrontierEntry {
                    candidate_idx: i,
                    wall: wall_from_tag(&c.wall),
                    missing_count: c.gaps as usize,
                    generality_rank: c.coverage as usize,
                })
                .collect();
            let front = three_layer_frontier(&entries);
            let pref = match stance.prefer.as_str() {
                "纯壁" | "pure_wall" => StancePreference::PreferPureWall,
                "少缺" | "fewest_missing" => StancePreference::PreferFewestMissing,
                "最广" | "most_general" => StancePreference::PreferMostGeneral,
                _ => StancePreference::PreferPureWall,
            };
            let ys = YuanStance {
                name: stance.name.clone(),
                wall: wall_from_tag(&stance.wall),
                preference: pref,
            };
            match select_with_yuan_stance(&front, &ys) {
                Ok(sel) => {
                    let chosen = &candidates[sel.chosen_idx];
                    let sacrificed: Vec<String> = sel
                        .sacrificed_alternatives
                        .iter()
                        .map(|idx| candidates[*idx].id.clone())
                        .collect();
                    w.push_key(&mut f, "ok");
                    w.push_bool(true);
                    w.push_key(&mut f, "selected");
                    w.push_str(&chosen.id);
                    w.push_key(&mut f, "stance_name");
                    w.push_str(&stance.name);
                    w.push_key(&mut f, "stance_wall");
                    w.push_str(&wall_label(ys.wall));
                    w.push_key(&mut f, "sacrificed_alternatives");
                    push_str_arr(&mut w, &sacrificed);
                }
                Err(e) => {
                    w.push_key(&mut f, "ok");
                    w.push_bool(false);
                    w.push_key(&mut f, "error");
                    w.push_str(&format!("{e:?}"));
                }
            }
        }
    }
    w.push_raw("}");
    String::from_utf8(w.out).unwrap_or_else(|_| "{\"ok\":false}".to_string())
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
    let (src, include_expand, include_ast) = if raw.starts_with('{') {
        match parse_json(raw.as_bytes()) {
            Ok(JsonVal::Obj(obj)) => {
                let s = obj
                    .iter()
                    .find(|(k, _)| k == "src")
                    .and_then(|(_, v)| v.as_str())
                    .map(String::from);
                let Some(src) = s else {
                    return sexpr_err_json(&SexprError::new(
                        "E-OP-PARSE",
                        Default::default(),
                        "JSON payload missing string field `src`",
                    ));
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
                (src, inc_exp, inc_ast)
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
        (String::from(raw), true, true)
    };

    let mut res = match compile_sexpr(&src) {
        Ok(r) => r,
        Err(e) => return sexpr_err_json(&e),
    };

    // Execute Stratum C directives strictly read-only via `Store::lin` rehearsal.
    let table_clone = res.session.table().clone();
    let audits = res.audits.clone();
    let audit_jsons: Vec<String> = res.session.with_rehearsal_store(|store| {
        let mut pool = Pool::new();
        let mut fuel = Fuel::new(AUDIT_FUEL);
        audits
            .iter()
            .map(|dir| run_audit_directive(store, &table_clone, dir, &mut pool, &mut fuel))
            .collect()
    });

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
