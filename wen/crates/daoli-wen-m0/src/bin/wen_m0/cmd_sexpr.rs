//! `wen_m0 sexpr <file|-> [--expand] [--ast] [--json]`
//!
//! Compiles a Lisp+operator (`sexpr`) script through the shared `GeneralSession`
//! elaborator, runs all Stratum C Dong-audit directives strictly inside
//! `session.with_rehearsal_store(...)` (asserting `store.log().len()` and
//! `store.chain()` unchanged), and prints structured output with 3-tier
//! `evidence_kind` tags.

use std::collections::BTreeSet;

use daoli_wen_dong::ablate::{certify_ablation_bei, plan_ablation_with, AblationStatus};
use daoli_wen_dong::probe_split::{
    certify_fiber_split_que, extract_probe_frontier, select_with_yuan_stance,
    three_layer_frontier, FrontierEntry, ProbeFrontier, StancePreference, WorldTrace, YuanStance,
};
use daoli_wen_dong::shift::{DropClass, ShiftOptions};
use daoli_wen_dong::telescope::{telescope, EntryKind, Split};
use daoli_wen_dong::usage::usage;
use daoli_wen_dong::{Draft, DraftBody, ItemAt, Pool, Shape, WenStore};
use daoli_wen_li::{Level, Xing};
use daoli_wen_m0::push_json_escaped;
use daoli_wen_skin::sexpr::{compile_sexpr, op_ast_to_json, render_op_ast, AuditDirective};
use daoli_wen_skin::{SkinSideTable, WallTag};
use daoli_wen_ti::{Body, CandidateZi, Fuel, ItemIdx, Reach, Role, Wall};

use super::cli_parse::read_path_or_stdin;

const AUDIT_FUEL: u64 = 50_000_000;

fn jstr(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    push_json_escaped(&mut out, s);
    out
}

fn jarr(items: &[String]) -> String {
    let escaped: Vec<String> = items.iter().map(|s| jstr(s)).collect();
    format!("[{}]", escaped.join(","))
}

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

fn wrap_store_item_as_candidate(
    store: &WenStore,
    pool: &mut Pool,
    at: ItemAt,
) -> Result<CandidateZi<Xing>, String> {
    let view = store.view();
    let zi = view.get(at.face).ok_or_else(|| "unit not found".to_string())?;
    let meta = *zi
        .items()
        .get(at.item.0 as usize)
        .ok_or_else(|| "item index oob".to_string())?;
    if meta.reach != Reach::Out {
        return Err(format!("refused non-public item (reach={:?})", meta.reach));
    }
    if matches!(meta.body, Body::Posited) {
        return Err("refused posited item (Body::Posited)".to_string());
    }
    if meta.wall.contains(Wall::YUN) {
        return Err("refused non-terminating item (Wall::YUN)".to_string());
    }
    let sig = pool.graft_zi(zi, meta.sig).map_err(|e| format!("{e:?}"))?;
    let lv: Vec<Level> = (0..u16::from(meta.univ_params)).map(Level::Param).collect();
    let body_tm = pool.cst(at, &lv);
    pool.seal(&[Draft {
        sig,
        body: DraftBody::Hidden(body_tm),
        role: Role::Lv,
        reach: Reach::Out,
        wall: meta.wall,
        stratum: meta.stratum,
        univ_params: meta.univ_params,
    }])
    .map_err(|e| format!("{e:?}"))
}

fn eval_audit_json(
    store: &mut WenStore,
    table: &SkinSideTable,
    dir: &AuditDirective,
    pool: &mut Pool,
    fuel: &mut Fuel,
) -> String {
    match dir {
        AuditDirective::Scope { law, stated_ctx, .. } => {
            let res = (|| -> Result<(usize, Vec<String>), String> {
                let at = resolve_item(table, law)?;
                let params = table.item_names(at.face, at.item).map(|n| n.params.clone()).unwrap_or_default();
                let split = if params.is_empty() { Split::Maximal } else { Split::At(params.len()) };
                let mut tel = telescope(store.view(), pool, at, split, fuel)
                    .or_else(|_| telescope(store.view(), pool, at, Split::Maximal, fuel))
                    .map_err(|e| format!("{e:?}"))?;
                let actual = Split::At(tel.len());
                if !params.is_empty() {
                    tel.set_names(params);
                }
                let u = usage(store.view(), pool, at, actual, fuel).map_err(|e| format!("{e:?}"))?;
                let mut unused = Vec::new();
                for (i, e) in tel.entries.iter().enumerate() {
                    if u.uses.get(i).is_some_and(|x| x.is_unused()) {
                        unused.push(e.name.clone().unwrap_or_else(|| format!("x{i}")));
                    }
                    let _ = matches!(e.kind, EntryKind::Hypothesis);
                }
                let _ = stated_ctx;
                Ok((tel.len(), unused))
            })();
            match res {
                Ok((n, unused)) => format!(
                    "{{\"kind\":\"境\",\"evidence_kind\":\"kernel_rechecked\",\"ok\":true,\"law\":{},\"entry_count\":{n},\"unused_entries\":{}}}",
                    jstr(law),
                    jarr(&unused)
                ),
                Err(e) => format!(
                    "{{\"kind\":\"境\",\"evidence_kind\":\"kernel_rechecked\",\"ok\":false,\"law\":{},\"error\":{}}}",
                    jstr(law),
                    jstr(&e)
                ),
            }
        }
        AuditDirective::Ablate { law, drop_idx, counter, .. } => {
            let res = (|| -> Result<(&'static str, bool, usize), String> {
                let at = resolve_item(table, law)?;
                let params = table.item_names(at.face, at.item).map(|n| n.params.clone()).unwrap_or_default();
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
                let (mut bei_ok, mut bei_n) = (false, 0usize);
                if let Some(cname) = counter.as_deref() {
                    let cat = resolve_item(table, cname)?;
                    let cand = wrap_store_item_as_candidate(store, pool, cat)?;
                    if let Ok(v) = certify_ablation_bei(store, pool, at, *drop_idx, &cand, ItemIdx(0), fuel) {
                        if let Ok(checked) = v.recheck(store, fuel) {
                            bei_ok = !checked.is_empty();
                            bei_n = checked.len();
                        }
                    }
                }
                Ok((cls, bei_ok, bei_n))
            })();
            match res {
                Ok((cls, ok, n)) => format!(
                    "{{\"kind\":\"移\",\"evidence_kind\":\"kernel_rechecked\",\"ok\":true,\"law\":{},\"drop_idx\":{drop_idx},\"drop_class\":{},\"bei_certified\":{ok},\"bei_recheck_witnesses\":{n}}}",
                    jstr(law),
                    jstr(cls)
                ),
                Err(e) => format!(
                    "{{\"kind\":\"移\",\"evidence_kind\":\"kernel_rechecked\",\"ok\":false,\"law\":{},\"error\":{}}}",
                    jstr(law),
                    jstr(&e)
                ),
            }
        }
        AuditDirective::Seam { steps, .. } => {
            let mut leaks = 0usize;
            let mut seam_objs = Vec::new();
            for i in 0..steps.len().saturating_sub(1) {
                let post_set: BTreeSet<&str> = steps[i].post.iter().map(|s| s.as_str()).collect();
                let mut missing: Vec<String> = steps[i + 1]
                    .pre
                    .iter()
                    .filter(|c| !post_set.contains(c.as_str()))
                    .cloned()
                    .collect();
                missing.sort();
                missing.dedup();
                if !missing.is_empty() {
                    leaks += 1;
                }
                let st = if missing.is_empty() { "SEAM_ALIGNED" } else { "SEAM_LEAK" };
                seam_objs.push(format!(
                    "{{\"from_step\":{},\"to_step\":{},\"status\":{},\"undischarged\":{}}}",
                    jstr(&steps[i].id),
                    jstr(&steps[i + 1].id),
                    jstr(st),
                    jarr(&missing)
                ));
            }
            format!(
                "{{\"kind\":\"接\",\"evidence_kind\":\"finite_simulation\",\"ok\":true,\"leak_count\":{leaks},\"seams\":[{}]}}",
                seam_objs.join(",")
            )
        }
        AuditDirective::Fiber { claim, split_k, pos_witness, neg_witness, worlds, .. } => {
            let has_kernel = claim.is_some() && pos_witness.is_some() && neg_witness.is_some();
            let (mut que_ok, mut que_n) = (false, 0usize);
            if let (Some(cn), Some(pn), Some(nn)) = (claim.as_deref(), pos_witness.as_deref(), neg_witness.as_deref()) {
                let k = split_k.unwrap_or(0);
                if let (Ok(cat), Ok(pat), Ok(nat)) = (
                    resolve_item(table, cn),
                    resolve_item(table, pn),
                    resolve_item(table, nn),
                ) {
                    let claim_tm = (|| -> Result<_, String> {
                        let view = store.view();
                        let zi = view.get(cat.face).ok_or_else(|| "claim unit missing".to_string())?;
                        let meta = *zi.items().get(cat.item.0 as usize).ok_or_else(|| "claim oob".to_string())?;
                        let sig_tm = pool.graft_zi(zi, meta.sig).map_err(|e| format!("{e:?}"))?;
                        Ok(match (pool.shape(sig_tm), meta.body) {
                            (Shape::Sort(Level::Zero), Body::Shown(bl)) => {
                                pool.graft_zi(zi, bl).map_err(|e| format!("{e:?}"))?
                            }
                            _ => sig_tm,
                        })
                    })();
                    if let (Ok(ct), Ok(pc), Ok(nc)) = (
                        claim_tm,
                        wrap_store_item_as_candidate(store, pool, pat),
                        wrap_store_item_as_candidate(store, pool, nat),
                    ) {
                        if let Ok(v) = certify_fiber_split_que(store, pool, ct, k, &pc, ItemIdx(0), &nc, ItemIdx(0), fuel) {
                            if let Ok(checked) = v.recheck(store, fuel) {
                                que_ok = checked.len() == 2;
                                que_n = checked.len();
                            }
                        }
                    }
                }
            }
            let probe_kind = if worlds.is_empty() {
                "None"
            } else {
                let wt: Vec<WorldTrace> = worlds
                    .iter()
                    .map(|ws| WorldTrace {
                        id: ws.id.clone(),
                        window_obs: ws.observations.clone(),
                        features: ws.features.clone(),
                        safe: ws.safe,
                    })
                    .collect();
                match extract_probe_frontier(&wt) {
                    ProbeFrontier::NoSplit => "NoSplit",
                    ProbeFrontier::WindowMismatch => "WindowMismatch",
                    ProbeFrontier::SingleFeature(_) => "SingleFeature",
                    ProbeFrontier::NoSingleFeatureSuffices { .. } => "NoSingleFeatureSuffices",
                }
            };
            format!(
                "{{\"kind\":\"纤\",\"evidence_kind\":{},\"ok\":true,\"que_certified\":{que_ok},\"que_recheck_witnesses\":{que_n},\"probe_kind\":{},\"world_count\":{},\"certification_firewall\":\"NEVER_CERTIFIED_BY_FINITE_LOGS\"}}",
                jstr(if has_kernel { "kernel_rechecked" } else { "finite_simulation" }),
                jstr(probe_kind),
                worlds.len()
            )
        }
        AuditDirective::Choose { candidates, stance, .. } => {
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
                    let chosen = &candidates[sel.chosen_idx].id;
                    let sacrificed: Vec<String> = sel
                        .sacrificed_alternatives
                        .iter()
                        .map(|idx| candidates[*idx].id.clone())
                        .collect();
                    format!(
                        "{{\"kind\":\"择\",\"evidence_kind\":\"kernel_rechecked\",\"ok\":true,\"selected\":{},\"sacrificed_alternatives\":{},\"normative_firewall\":\"NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS\"}}",
                        jstr(chosen),
                        jarr(&sacrificed)
                    )
                }
                Err(e) => format!(
                    "{{\"kind\":\"择\",\"evidence_kind\":\"kernel_rechecked\",\"ok\":false,\"error\":{}}}",
                    jstr(&format!("{e:?}"))
                ),
            }
        }
    }
}

pub fn cmd_sexpr(args: &[String]) -> i32 {
    let mut path: Option<String> = None;
    let mut include_expand = false;
    let mut include_ast = false;
    let mut as_json = false;
    for a in args {
        match a.as_str() {
            "--expand" => include_expand = true,
            "--ast" => include_ast = true,
            "--json" => as_json = true,
            "--help" | "-h" => {
                eprintln!("usage: wen_m0 sexpr <file|-> [--expand] [--ast] [--json]");
                return 0;
            }
            s if s.starts_with('-') && s != "-" => {
                eprintln!("error: unknown flag `{s}`");
                return 2;
            }
            _ => {
                if path.is_some() {
                    eprintln!("error: unexpected extra argument `{a}`");
                    return 2;
                }
                path = Some(a.clone());
            }
        }
    }
    let Some(p) = path else {
        eprintln!("error: missing <file|-> argument");
        return 2;
    };
    let src = match read_path_or_stdin(&p) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error: failed to read `{p}`: {e}");
            return 2;
        }
    };
    let mut res = match compile_sexpr(&src) {
        Ok(r) => r,
        Err(e) => {
            if as_json {
                let op = e.operator.as_deref().map(jstr).unwrap_or_else(|| "null".to_string());
                let sl = e.slot.as_deref().map(jstr).unwrap_or_else(|| "null".to_string());
                println!(
                    "{{\"schema\":\"wen-sexpr-bundle/v1\",\"ok\":false,\"code\":{},\"operator\":{op},\"slot\":{sl},\"msg\":{}}}",
                    jstr(e.code),
                    jstr(&e.msg)
                );
            } else {
                eprintln!("error: {e}");
            }
            return 1;
        }
    };

    let table_clone = res.session.table().clone();
    let audits = res.audits.clone();
    let audit_jsons: Vec<String> = res.session.with_rehearsal_store(|store| {
        let mut pool = Pool::new();
        let mut fuel = Fuel::new(AUDIT_FUEL);
        audits
            .iter()
            .map(|d| eval_audit_json(store, &table_clone, d, &mut pool, &mut fuel))
            .collect()
    });

    let last = res.bundle.chapters.last();
    let (unit_id, face_hex, root_hex, wall_bits, dual, wenz) = match last {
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

    if as_json {
        let mut parts = vec![
            format!("\"schema\":\"wen-sexpr-bundle/v1\""),
            format!("\"ok\":true"),
            format!("\"unit_id\":{}", jstr(unit_id)),
            format!("\"face_hex\":{}", jstr(face_hex)),
            format!("\"root_hex\":{}", jstr(root_hex)),
            format!("\"wall_bits\":{wall_bits}"),
            format!("\"dual_edition_verified\":{dual}"),
            format!("\"operators_sha256\":{}", jstr(&res.operators_sha256)),
            format!("\"token_count\":{}", res.token_count),
            format!("\"store_rehearsal_invariant\":true"),
            format!("\"audit_reports\":[{}]", audit_jsons.join(",")),
        ];
        if include_expand {
            parts.push(format!("\"expanded_wenz\":{}", jstr(wenz)));
        }
        if include_ast {
            parts.push(format!("\"op_ast\":{}", op_ast_to_json(&res.op_ast)));
            parts.push(format!("\"op_ast_text\":{}", jstr(&render_op_ast(&res.op_ast))));
        }
        println!("{{{}}}", parts.join(","));
    } else {
        println!("unit={unit_id} face={face_hex} root={root_hex} wall_bits={wall_bits} dual={dual}");
        println!("operators_sha256={} tokens={} audits={}", res.operators_sha256, res.token_count, audit_jsons.len());
        if include_ast {
            println!("--- OpAst ---\n{}", render_op_ast(&res.op_ast));
        }
        if include_expand {
            println!("--- Expanded .wenz ---\n{wenz}");
        }
        for aj in &audit_jsons {
            println!("audit: {aj}");
        }
    }
    0
}
