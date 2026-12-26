//! Thin CLI adapter for `wen_m0 sexpr <file|-> [--expand] [--ast] [--wen] [--from-wen] [--roundtrip] [--json]`.
//!
//! Delegates ALL Stratum C Dong-audit execution and closed-loop verdict
//! reduction to the shared `daoli_wen_dong::audit_exec` runner inside
//! `session.with_rehearsal_store(...)`.

use daoli_wen_dong::audit_exec::{
    eval_ablate_audit, eval_choose_audit, eval_fiber_audit, eval_scope_audit, eval_seam_audit,
    eval_vortex_bfs, reduce_closed_loop_verdict, AblateAuditResult, ChooseAuditResult,
    FiberAuditResult, ScopeAuditResult, SeamAuditResult, SeamStepInput, VortexAuditResult,
    CERT_FIREWALL, NORM_FIREWALL,
};
use daoli_wen_dong::probe_split::{DeadlineSpec, StancePreference, WorldTrace, YuanStance};
use daoli_wen_dong::{ItemAt, Pool};
use daoli_wen_m0::push_json_escaped;
use daoli_wen_skin::sexpr::{
    compile_sexpr, compile_wen_zh, op_ast_to_json, parse_wen_zh, print_wen_zh, render_op_ast,
    AuditDirective, SexprCompileResult,
};
use daoli_wen_skin::{SkinSideTable, WallTag};
use daoli_wen_ti::{Fuel, Wall};

use super::cli_parse::read_path_or_stdin;

const AUDIT_FUEL: u64 = 50_000_000;

fn jstr(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    push_json_escaped(&mut out, s);
    out
}

fn jarr(items: &[String]) -> String {
    let esc: Vec<String> = items.iter().map(|s| jstr(s)).collect();
    format!("[{}]", esc.join(","))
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

fn param_names_of(table: &SkinSideTable, at: ItemAt) -> Vec<String> {
    table.item_names(at.face, at.item).map(|n| n.params.clone()).unwrap_or_default()
}

fn verify_roundtrip(orig: &SexprCompileResult, rendered_wen_zh: &str) -> Result<(), String> {
    let rt = compile_wen_zh(rendered_wen_zh)
        .map_err(|e| format!("round-trip re-compile failed: {e}"))?;
    if orig.bundle.chapters.len() != rt.bundle.chapters.len() {
        return Err(format!(
            "round-trip chapter count drift: {} vs {}",
            orig.bundle.chapters.len(),
            rt.bundle.chapters.len()
        ));
    }
    if orig.operators_sha256 != rt.operators_sha256 {
        return Err(format!(
            "round-trip operators_sha256 drift: {} vs {}",
            orig.operators_sha256, rt.operators_sha256
        ));
    }
    for (c0, c1) in orig.bundle.chapters.iter().zip(rt.bundle.chapters.iter()) {
        if c0.id != c1.id
            || c0.face_hex != c1.face_hex
            || c0.root_hex != c1.root_hex
            || c0.wall_bits != c1.wall_bits
            || !c1.dual_edition_verified
        {
            return Err(format!(
                "round-trip hash drift on `{}`: face {} vs {}, root {} vs {}, wall_bits 0x{:02x} vs 0x{:02x}, dual={}",
                c0.id,
                c0.face_hex,
                c1.face_hex,
                c0.root_hex,
                c1.root_hex,
                c0.wall_bits,
                c1.wall_bits,
                c1.dual_edition_verified
            ));
        }
    }
    Ok(())
}

pub fn cmd_sexpr(args: &[String]) -> i32 {
    let mut path: Option<String> = None;
    let mut include_expand = false;
    let mut include_ast = false;
    let mut include_wen = false;
    let mut from_wen = false;
    let mut do_roundtrip = false;
    let mut as_json = false;
    for a in args {
        match a.as_str() {
            "--expand" => include_expand = true,
            "--ast" => include_ast = true,
            "--wen" => include_wen = true,
            "--from-wen" => from_wen = true,
            "--roundtrip" => do_roundtrip = true,
            "--json" => as_json = true,
            "--help" | "-h" => {
                eprintln!(
                    "usage: wen_m0 sexpr <file|-> [--expand] [--ast] [--wen] [--from-wen] [--roundtrip] [--json]"
                );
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
    let mut res = match if from_wen {
        compile_wen_zh(&src)
    } else {
        compile_sexpr(&src)
    } {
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

    let rendered_wen_zh = if include_wen || do_roundtrip {
        let printed = if from_wen {
            parse_wen_zh(&src).and_then(|canonical_sexpr| print_wen_zh(&canonical_sexpr))
        } else {
            print_wen_zh(&src)
        };
        match printed {
            Ok(w) => Some(w),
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
        }
    } else {
        None
    };

    if do_roundtrip {
        let rendered = rendered_wen_zh.as_deref().unwrap_or("");
        if let Err(msg) = verify_roundtrip(&res, rendered) {
            if as_json {
                println!(
                    "{{\"schema\":\"wen-sexpr-bundle/v1\",\"ok\":false,\"code\":\"E-WEN-ROUNDTRIP-DRIFT\",\"roundtrip_hash_verified\":false,\"msg\":{}}}",
                    jstr(&msg)
                );
            } else {
                eprintln!("error: E-WEN-ROUNDTRIP-DRIFT: {msg}");
            }
            return 1;
        }
    }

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
            let s = match dir {
                AuditDirective::Scope { law, stated_ctx, stated_walls, .. } => {
                    let r = match resolve_item(&table, law) {
                        Ok(at) => {
                            let pn = param_names_of(&table, at);
                            let sw: Vec<Wall> = stated_walls.iter().map(wall_from_tag).collect();
                            eval_scope_audit(store, &mut pool, at, &pn, stated_ctx, &sw, &mut fuel)
                        }
                        Err(e) => ScopeAuditResult {
                            ok: false, wall: String::new(), wall_bits: 0, entries: Vec::new(),
                            unused_entries: Vec::new(), dropped_premises: Vec::new(),
                            wall_bleached: Vec::new(), error: Some(e),
                        },
                    };
                    let j = format!(
                        "{{\"kind\":\"境\",\"evidence_kind\":\"kernel_rechecked\",\"ok\":{},\"law\":{},\"wall\":{},\"unused_entries\":{}}}",
                        r.ok, jstr(law), jstr(&r.wall), jarr(&r.unused_entries)
                    );
                    scopes.push(r);
                    j
                }
                AuditDirective::Ablate { law, drop_idx, counter, .. } => {
                    let r = match resolve_item(&table, law) {
                        Ok(at) => {
                            let pn = param_names_of(&table, at);
                            let cat = counter.as_deref().and_then(|c| resolve_item(&table, c).ok());
                            eval_ablate_audit(store, &mut pool, at, &pn, *drop_idx, cat, &mut fuel)
                        }
                        Err(e) => AblateAuditResult {
                            ok: false, drop_idx: *drop_idx, drop_class: "Unread",
                            bei_certified: false, bei_recheck_witnesses: 0,
                            bei_error: None, error: Some(e),
                        },
                    };
                    let j = format!(
                        "{{\"kind\":\"移\",\"evidence_kind\":\"kernel_rechecked\",\"ok\":{},\"law\":{},\"drop_idx\":{drop_idx},\"drop_class\":{},\"bei_certified\":{},\"bei_recheck_witnesses\":{}}}",
                        r.ok, jstr(law), jstr(r.drop_class), r.bei_certified, r.bei_recheck_witnesses
                    );
                    ablates.push(r);
                    j
                }
                AuditDirective::Seam { steps, .. } => {
                    let inp: Vec<SeamStepInput> = steps.iter().map(|s| SeamStepInput {
                        id: s.id.clone(), pre: s.pre.clone(), post: s.post.clone(),
                    }).collect();
                    let r = eval_seam_audit(&inp);
                    let sobjs: Vec<String> = r.seams.iter().map(|s| format!(
                        "{{\"from_step\":{},\"to_step\":{},\"status\":{},\"undischarged\":{}}}",
                        jstr(&s.from_step), jstr(&s.to_step), jstr(s.status), jarr(&s.undischarged)
                    )).collect();
                    let j = format!(
                        "{{\"kind\":\"接\",\"evidence_kind\":\"finite_simulation\",\"ok\":true,\"leak_count\":{},\"seams\":[{}]}}",
                        r.leak_count, sobjs.join(",")
                    );
                    seams.push(r);
                    j
                }
                AuditDirective::Vortex { seeds, edges, anchor, .. } => {
                    let r = eval_vortex_bfs(seeds, edges, anchor);
                    let cut: Vec<String> = r.minimal_edge_cut.iter().map(|(u, v)| format!("[{},{}]", jstr(u), jstr(v))).collect();
                    let j = format!(
                        "{{\"kind\":\"涡\",\"evidence_kind\":\"finite_simulation\",\"ok\":true,\"anchor\":{},\"anchor_captured\":{},\"minimal_edge_cut\":[{}]}}",
                        jstr(&r.anchor), r.anchor_captured, cut.join(",")
                    );
                    vortices.push(r);
                    j
                }
                AuditDirective::Fiber { claim, split_k, pos_witness, neg_witness, worlds, deadline, .. } => {
                    let kernel = match (claim.as_deref(), pos_witness.as_deref(), neg_witness.as_deref()) {
                        (Some(c), Some(p), Some(n)) => match (
                            resolve_item(&table, c), resolve_item(&table, p), resolve_item(&table, n),
                        ) {
                            (Ok(cat), Ok(pat), Ok(nat)) => Some((cat, split_k.unwrap_or(0), pat, nat)),
                            _ => None,
                        },
                        _ => None,
                    };
                    let wt: Vec<WorldTrace> = worlds.iter().map(|ws| WorldTrace {
                        id: ws.id.clone(), window_obs: ws.observations.clone(),
                        features: ws.features.clone(), safe: ws.safe,
                    }).collect();
                    let dl_spec = deadline.as_ref().map(|d| DeadlineSpec::Declared {
                        last_safe_step: d.last_safe_step,
                        irreversible_action: d.action.parse::<usize>().unwrap_or(d.last_safe_step + 1),
                    });
                    let dl_arg = dl_spec.as_ref().zip(deadline.as_ref()).map(|(sp, d)| (sp, d.current_step));
                    let r = eval_fiber_audit(store, &mut pool, kernel, &wt, dl_arg, &mut fuel);
                    let j = format!(
                        "{{\"kind\":\"纤\",\"evidence_kind\":{},\"ok\":true,\"que_certified\":{},\"que_recheck_witnesses\":{},\"probe_kind\":{},\"world_count\":{},\"certification_firewall\":{}}}",
                        jstr(if r.has_kernel { "kernel_rechecked" } else { "finite_simulation" }),
                        r.que_certified, r.que_recheck_witnesses,
                        jstr(r.probe_kind.unwrap_or("None")), r.world_count, jstr(CERT_FIREWALL)
                    );
                    fibers.push(r);
                    j
                }
                AuditDirective::Choose { candidates, stance, .. } => {
                    let cands: Vec<(String, Wall, usize, usize)> = candidates.iter()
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
                    let sel = r.selected.as_deref().map(jstr).unwrap_or_else(|| "null".to_string());
                    let j = format!(
                        "{{\"kind\":\"择\",\"evidence_kind\":\"kernel_rechecked\",\"ok\":{},\"open_frontier\":{},\"selected\":{sel},\"sacrificed_alternatives\":{},\"normative_firewall\":{}}}",
                        r.ok, r.open_frontier, jarr(&r.sacrificed_alternatives), jstr(NORM_FIREWALL)
                    );
                    choices.push(r);
                    j
                }
            };
            out.push(s);
        }
        out
    });

    let summary = reduce_closed_loop_verdict(&scopes, &ablates, &seams, &fibers, &vortices, &choices);
    let last = res.bundle.chapters.last();
    let (unit_id, face_hex, root_hex, wall_bits, dual, wenz) = match last {
        Some(c) => (
            c.id.as_str(), c.face_hex.as_str(), c.root_hex.as_str(),
            c.wall_bits, c.dual_edition_verified, c.canonical_zh_wenz.as_str(),
        ),
        None => ("", "", "", 0u8, true, ""),
    };

    if as_json {
        let mut parts = vec![
            "\"schema\":\"wen-sexpr-bundle/v1\"".to_string(),
            "\"ok\":true".to_string(),
            format!("\"surface\":{}", jstr(if from_wen { "wen_zh" } else { "sexpr" })),
            format!("\"unit_id\":{}", jstr(unit_id)),
            format!("\"face_hex\":{}", jstr(face_hex)),
            format!("\"root_hex\":{}", jstr(root_hex)),
            format!("\"wall_bits\":{wall_bits}"),
            format!("\"dual_edition_verified\":{dual}"),
            format!("\"operators_sha256\":{}", jstr(&res.operators_sha256)),
            format!("\"token_count\":{}", res.token_count),
            "\"store_rehearsal_invariant\":true".to_string(),
            format!(
                "\"closed_loop_verdict\":{{\"verdict\":{},\"zone\":{},\"execution_permitted\":{}}}",
                jstr(summary.verdict), jstr(summary.zone), summary.execution_permitted
            ),
            format!("\"audit_reports\":[{}]", audit_jsons.join(",")),
        ];
        if include_expand {
            parts.push(format!("\"expanded_wenz\":{}", jstr(wenz)));
        }
        if include_ast {
            parts.push(format!("\"op_ast\":{}", op_ast_to_json(&res.op_ast)));
            parts.push(format!("\"op_ast_text\":{}", jstr(&render_op_ast(&res.op_ast))));
        }
        if let Some(rendered) = &rendered_wen_zh {
            parts.push(format!("\"rendered_wen_zh\":{}", jstr(rendered)));
        }
        if do_roundtrip {
            parts.push("\"roundtrip_hash_verified\":true".to_string());
        }
        println!("{{{}}}", parts.join(","));
    } else if include_wen && !include_expand && !include_ast && !do_roundtrip {
        if let Some(rendered) = &rendered_wen_zh {
            println!("{rendered}");
        }
    } else {
        println!("unit={unit_id} face={face_hex} root={root_hex} wall_bits={wall_bits} dual={dual}");
        println!("verdict={} zone={} exec_permitted={}", summary.verdict, summary.zone, summary.execution_permitted);
        println!("operators_sha256={} tokens={} audits={}", res.operators_sha256, res.token_count, audit_jsons.len());
        if do_roundtrip {
            println!("roundtrip_hash_verified=true");
        }
        if include_wen {
            if let Some(rendered) = &rendered_wen_zh {
                println!("--- Classical Chinese (wen_zh) ---\n{rendered}");
            }
        }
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
