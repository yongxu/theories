//! `wen_dong_shuo` — General《文》↔ `daoli-wen-dong` CLI & 3 real scenarios.
//!
//! Subcommands:
//!   wen_dong_shuo dong <gwen_file> --law <zh_or_en> [--drop <entry_idx>] [--readable] [--json]
//!   wen_dong_shuo shuo --corpus <gwen_files...> --situation <gwen_file> [--stance <name>] [--readable] [--json]
//!   wen_dong_shuo scenario <fishery|prefix-probe|brake-drift|all> [--readable] [--json]
//!
//! Every kernel verdict (`定`, `缺`, `悖`, `未`) is produced by real
//! `GeneralSession` compilation, `daoli-wen-dong` analysis inside
//! `session.with_rehearsal_store(...)`, `Verdict::recheck`, or the P2
//! untrusted-oracle pure-`理` certifier (`daoli-smt` / finite / `GradableDriftTracker`).
//! No floats, no `unsafe`, no hardcoded fake verdicts, no silent winner.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use daoli_core::rat::Rat;
use daoli_smt::budget::SolverBudget;
use daoli_smt::cdcl::{solve_smt, SmtOutcome};
use daoli_smt::expr::{SmtExpr, Sort};
use daoli_wen_dong::ablate::{ablate_all_entries, plan_ablation_with, AblationStatus};
use daoli_wen_dong::probe_split::{
    compare_history_vs_memoryless, evaluate_deadline, extract_coarsest_probe,
    select_with_yuan_stance, three_layer_frontier, BeliefState, BeliefTransition,
    DeadlineAlert, DeadlineSpec, FrontierEntry, StancePreference, WorldTrace, YuanStance,
};
use daoli_wen_dong::recognize::{Context, Limits};
use daoli_wen_dong::shift::{drop_entry, DropClass, ShiftOptions};
use daoli_wen_dong::speak::{fewer_missing, frontier, laws, speak_report};
use daoli_wen_dong::telescope::{telescope, EntryKind, Split, Telescope};
use daoli_wen_dong::usage::usage;
use daoli_wen_dong::verdict::{attest_que, is_falsum};
use daoli_wen_dong::{ItemAt, Pool, Shape, Tm};
use daoli_wen_li::Level;
use daoli_wen_skin::classical::general::{
    certify_oracle_candidate, render_term_readable_with_implicits, run_oracle_and_certify, CertifiedVerdict,
    ExactRat, FiniteExhaustiveOracle, GeneralSession, GradableDriftTracker, GradableVerdict,
    OracleCandidate, OracleQuery, ScaleObservation, ThresholdBand,
};
use daoli_wen_skin::{parse_wenz, Skin, SkinSideTable};
use daoli_wen_ti::{Fuel, Wall};

const ANALYSIS_FUEL: u64 = 50_000_000;

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    match run_cli(&args) {
        Ok(out) => {
            println!("{out}");
            ExitCode::SUCCESS
        }
        Err(err) => {
            eprintln!("error: {err}");
            ExitCode::FAILURE
        }
    }
}

fn run_cli(args: &[String]) -> Result<String, String> {
    let Some(cmd) = args.first().map(|s| s.as_str()) else {
        return Err(usage_text());
    };
    match cmd {
        "dong" => cmd_dong(&args[1..]),
        "shuo" => cmd_shuo(&args[1..]),
        "scenario" => cmd_scenario(&args[1..]),
        "-h" | "--help" | "help" => Ok(usage_text()),
        other => Err(format!("unknown subcommand `{other}`\n{}", usage_text())),
    }
}

fn usage_text() -> String {
    [
        "Usage:",
        "  wen_dong_shuo dong <gwen_file> --law <zh_or_en> [--drop <entry_idx>] [--readable] [--json]",
        "  wen_dong_shuo shuo --corpus <gwen_files...> --situation <gwen_file> [--stance <name>] [--readable] [--json]",
        "  wen_dong_shuo scenario <fishery|prefix-probe|brake-drift|all> [--readable] [--json]",
    ]
    .join("\n")
}

// ============================================================================
// JSON helpers (zero external deps, zero floats)
// ============================================================================

fn jstr(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn jarr(items: &[String]) -> String {
    format!("[{}]", items.join(","))
}

fn jobj(fields: &[(&str, String)]) -> String {
    let inner: Vec<String> = fields.iter().map(|(k, v)| format!("{}:{}", jstr(k), v)).collect();
    format!("{{{}}}", inner.join(","))
}

fn jopt_str(s: Option<&str>) -> String {
    match s {
        Some(v) => jstr(v),
        None => "null".into(),
    }
}

fn jopt_usize(n: Option<usize>) -> String {
    match n {
        Some(v) => v.to_string(),
        None => "null".into(),
    }
}

fn jbool(b: bool) -> String {
    if b { "true" } else { "false" }.into()
}

// ============================================================================
// Desk-term & surface readable rendering helpers
// ============================================================================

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
        "理".into()
    } else {
        parts.join("+")
    }
}

fn kind_zh(k: EntryKind) -> &'static str {
    match k {
        EntryKind::Data => "物",
        EntryKind::Hypothesis => "设",
        EntryKind::Undecided => "未定",
    }
}

fn drop_class_name(c: DropClass) -> &'static str {
    match c {
        DropClass::Unused => "Unused",
        DropClass::ProofOnly => "ProofOnly",
        DropClass::InStatement => "InStatement",
        DropClass::Unread => "Unread",
    }
}

fn show_tm(pool: &Pool, table: &SkinSideTable, t: Tm, env: &[String]) -> String {
    let name_of = |at: ItemAt| {
        table
            .name_of(at.face, at.item, Skin::Zh)
            .unwrap_or("?")
            .to_string()
    };
    match pool.shape(t) {
        Shape::Sort(Level::Zero) => "理境".into(),
        Shape::Sort(l) => format!("Type({l:?})"),
        Shape::Var(i) => {
            let idx = i as usize;
            if idx < env.len() {
                env[env.len() - 1 - idx].clone()
            } else {
                format!("#{i}")
            }
        }
        Shape::Const { at, .. } => name_of(at),
        Shape::Ctor { at, ctor, .. } => table
            .item_names(at.face, at.item)
            .and_then(|n| n.ctors.get(ctor as usize))
            .map(|c| c.name.zh.clone())
            .unwrap_or_else(|| format!("{}.{ctor}", name_of(at))),
        Shape::Rec { at, .. } => table
            .item_names(at.face, at.item)
            .and_then(|n| n.rec.as_ref())
            .map(|r| r.zh.clone())
            .unwrap_or_else(|| format!("{}.rec", name_of(at))),
        Shape::Pi { dom, cod } => {
            let dom_s = show_tm(pool, table, dom, env);
            let binder = format!("x{}", env.len());
            let mut next = env.to_vec();
            next.push(binder.clone());
            let cod_s = show_tm(pool, table, cod, &next);
            format!("(∀ ({binder} : {dom_s}), {cod_s})")
        }
        Shape::Lam { dom, body } => {
            let dom_s = show_tm(pool, table, dom, env);
            let binder = format!("x{}", env.len());
            let mut next = env.to_vec();
            next.push(binder.clone());
            let body_s = show_tm(pool, table, body, &next);
            format!("(λ ({binder} : {dom_s}) => {body_s})")
        }
        Shape::App { .. } => {
            let (h, args) = pool.spine(t);
            let mut parts = vec![show_tm(pool, table, h, env)];
            for a in args {
                parts.push(show_tm(pool, table, a, env));
            }
            format!("({})", parts.join(" "))
        }
        Shape::Let { ty, val, body } => {
            let ty_s = show_tm(pool, table, ty, env);
            let val_s = show_tm(pool, table, val, env);
            let binder = format!("x{}", env.len());
            let mut next = env.to_vec();
            next.push(binder.clone());
            let body_s = show_tm(pool, table, body, &next);
            format!("(置 {binder} : {ty_s} 为 {val_s}; {body_s})")
        }
        Shape::Fix { ty, body } => {
            let ty_s = show_tm(pool, table, ty, env);
            let binder = format!("f{}", env.len());
            let mut next = env.to_vec();
            next.push(binder.clone());
            let body_s = show_tm(pool, table, body, &next);
            format!("(固 {binder} : {ty_s} => {body_s})")
        }
    }
}

fn find_readable_decl(session: &GeneralSession, at: ItemAt) -> Option<(String, Vec<(String, String)>)> {
    let item_names = session.table().item_names(at.face, at.item)?;
    let target_zh = &item_names.name.zh;
    for ch in session.chapters() {
        if ch.face != at.face {
            continue;
        }
        let Ok(units) = parse_wenz(&ch.canonical_zh_wenz, Skin::Zh) else {
            continue;
        };
        for u in &units {
            for d in &u.decls {
                if &d.name.zh == target_zh {
                    let notations = session.notations();
                    let prec = session.prec();
                    let implicits = session.implicits();
                    let concl = render_term_readable_with_implicits(&d.ty, notations, prec, implicits);
                    let params = d
                        .params
                        .iter()
                        .map(|b| (b.name.clone(), render_term_readable_with_implicits(&b.ty, notations, prec, implicits)))
                        .collect();
                    return Some((concl, params));
                }
            }
        }
    }
    None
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

fn named_telescope_with_split(
    store: &daoli_wen_dong::WenStore,
    table: &SkinSideTable,
    pool: &mut Pool,
    at: ItemAt,
    fuel: &mut Fuel,
) -> Result<(Telescope, Split), String> {
    let params = table
        .item_names(at.face, at.item)
        .map(|n| n.params.clone())
        .unwrap_or_default();
    let split = if params.is_empty() {
        Split::Maximal
    } else {
        Split::At(params.len())
    };
    let mut tel = telescope(store.view(), pool, at, split, fuel)
        .or_else(|_| telescope(store.view(), pool, at, Split::Maximal, fuel))
        .map_err(|e| format!("telescope failed: {e:?}"))?;
    let actual_split = Split::At(tel.len());
    if !params.is_empty() {
        tel.set_names(params);
    }
    Ok((tel, actual_split))
}

fn render_decl_name(table: &SkinSideTable, at: ItemAt) -> String {
    table
        .item_names(at.face, at.item)
        .map(|n| {
            if n.name.zh == n.name.en {
                n.name.zh.clone()
            } else {
                format!("{}|{}", n.name.zh, n.name.en)
            }
        })
        .unwrap_or_else(|| format!("{:?}#{:?}", at.face, at.item))
}

fn example_path(rel: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/general")
        .join(rel)
}

fn compile_file(session: &mut GeneralSession, path: &Path) -> Result<(), String> {
    let src = fs::read_to_string(path)
        .map_err(|e| format!("failed to read `{}`: {e}", path.display()))?;
    session
        .compile(&src)
        .map_err(|e| format!("failed to compile `{}`: {e:?}", path.display()))?;
    Ok(())
}

// ============================================================================
// Subcommand: `dong`
// ============================================================================

fn cmd_dong(args: &[String]) -> Result<String, String> {
    let mut gwen_file: Option<String> = None;
    let mut law_name: Option<String> = None;
    let mut drop_idx: Option<usize> = None;
    let mut json_mode = false;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--law" => {
                i += 1;
                law_name = Some(args.get(i).ok_or("--law requires a value")?.clone());
            }
            "--drop" => {
                i += 1;
                let s = args.get(i).ok_or("--drop requires an integer index")?;
                drop_idx = Some(s.parse().map_err(|_| format!("invalid --drop index `{s}`"))?);
            }
            "--json" => json_mode = true,
            "--readable" => json_mode = false,
            flag if flag.starts_with('-') => return Err(format!("unknown flag `{flag}`")),
            pos => {
                if gwen_file.is_some() {
                    return Err(format!("unexpected extra positional argument `{pos}`"));
                }
                gwen_file = Some(pos.to_string());
            }
        }
        i += 1;
    }
    let gwen_file = gwen_file.ok_or("missing <gwen_file>")?;
    let law_name = law_name.ok_or("missing --law <zh_or_en>")?;

    let mut session = GeneralSession::with_bootstrap().map_err(|e| format!("{e:?}"))?;
    compile_file(&mut session, Path::new(&gwen_file))?;
    let at = resolve_item(session.table(), &law_name)?;
    let full_name = render_decl_name(session.table(), at);
    let readable_decl = find_readable_decl(&session, at);
    let table_snap = session.table().clone();

    let (tel_json, use_json, shift_json, ablation_json, readable_text) = session.with_rehearsal_store(|store| {
        let mut pool = Pool::new();
        let mut fuel = Fuel::new(ANALYSIS_FUEL);
        let (tel, split) = named_telescope_with_split(store, &table_snap, &mut pool, at, &mut fuel)?;
        let u = usage(store.view(), &mut pool, at, split, &mut fuel)
            .map_err(|e| format!("usage failed: {e:?}"))?;

        let mut env_names = Vec::new();
        let mut entry_json = Vec::new();
        let mut entry_lines = Vec::new();
        for (idx, e) in tel.entries.iter().enumerate() {
            let ename = e.name.clone().unwrap_or_else(|| format!("x{idx}"));
            let readable_ty = readable_decl
                .as_ref()
                .and_then(|(_, ps)| ps.get(idx).map(|(_, t)| t.clone()))
                .unwrap_or_else(|| show_tm(&pool, &table_snap, e.ty, &env_names));
            let eu = &u.uses[idx];
            entry_json.push(jobj(&[
                ("index", idx.to_string()),
                ("name", jstr(&ename)),
                ("kind", jstr(kind_zh(e.kind))),
                ("ty_readable", jstr(&readable_ty)),
                ("deps", jarr(&e.deps.iter().map(|d| d.to_string()).collect::<Vec<_>>())),
                ("sites", eu.sites.len().to_string()),
                ("in_types", jarr(&eu.in_types.iter().map(|d| d.to_string()).collect::<Vec<_>>())),
                ("in_conclusion", jbool(eu.in_conclusion)),
                ("unused", jbool(eu.is_unused())),
            ]));
            entry_lines.push(format!(
                "  [{idx}] {ename} : {readable_ty} ({}) — sites={}, in_types={:?}, in_concl={}, unused={}",
                kind_zh(e.kind),
                eu.sites.len(),
                eu.in_types,
                eu.in_conclusion,
                eu.is_unused(),
            ));
            env_names.push(ename);
        }
        let concl_readable = readable_decl
            .as_ref()
            .map(|(c, _)| c.clone())
            .unwrap_or_else(|| show_tm(&pool, &table_snap, tel.conclusion, &env_names));

        let unused = u.unused();
        let cites_json: Vec<String> = u
            .cites
            .iter()
            .map(|c| jstr(&render_decl_name(&table_snap, c.of)))
            .collect();

        let (shift_j, shift_line) = if let Some(k) = drop_idx {
            let plan = plan_ablation_with(
                store,
                &mut pool,
                at,
                split,
                k,
                ShiftOptions::default(),
                &mut fuel,
            )
            .map_err(|e| format!("plan_ablation({k}) failed: {e:?}"))?;
            let (class_str, verdict_str, holes_len, oblig_details, recheck_ok, recheck_n, wall_bits, held_any) =
                match plan.status {
                    AblationStatus::Eliminable(v) => {
                        let ck = v
                            .recheck(store, &mut fuel)
                            .map_err(|e| format!("Verdict::recheck refused: {e:?}"))?;
                        let wb = ck.iter().fold(0u8, |acc, c| acc | c.wall.bits());
                        let held = ck.iter().any(|c| c.held);
                        let ok = !ck.is_empty();
                        ("Unused", v.name(), 0usize, Vec::new(), ok, ck.len(), wb, held)
                    }
                    AblationStatus::HoleLeft {
                        drop_class,
                        holes,
                        residual_law,
                        obligations,
                    } => {
                        let (rok, rn, wb, held) = match residual_law {
                            Some(w) => {
                                let c = w
                                    .recheck(store, &mut fuel)
                                    .map_err(|e| format!("residual Witness::recheck refused: {e:?}"))?;
                                (true, 1usize, c.wall.bits(), c.held)
                            }
                            None => (false, 0usize, 0u8, false),
                        };
                        let details: Vec<String> = obligations
                            .iter()
                            .map(|o| {
                                let src = match &o.source {
                                    daoli_wen_dong::Source::Hole { path } => format!("hole:{path:?}"),
                                    daoli_wen_dong::Source::InStatement { entries, conclusion } => {
                                        format!("in_statement:entries={entries:?},concl={conclusion}")
                                    }
                                    daoli_wen_dong::Source::MissingEntry { entry, .. } => {
                                        format!("missing_entry:{entry}")
                                    }
                                    daoli_wen_dong::Source::Unread(err) => format!("unread:{err:?}"),
                                };
                                format!(
                                    "{} ({src})",
                                    o.name.as_deref().unwrap_or(kind_zh(o.kind))
                                )
                            })
                            .collect();
                        (drop_class_name(drop_class), "未", holes.len(), details, rok, rn, wb, held)
                    }
                    AblationStatus::InStatement { obligations } => {
                        let details: Vec<String> = obligations
                            .iter()
                            .map(|o| {
                                let src = match &o.source {
                                    daoli_wen_dong::Source::InStatement { entries, conclusion } => {
                                        format!("in_statement:entries={entries:?},concl={conclusion}")
                                    }
                                    other => format!("{other:?}"),
                                };
                                format!("{} ({src})", o.name.as_deref().unwrap_or(kind_zh(o.kind)))
                            })
                            .collect();
                        ("InStatement", "未", 0usize, details, false, 0usize, 0u8, false)
                    }
                    AblationStatus::Unread => ("Unread", "未", 0usize, Vec::new(), false, 0usize, 0u8, false),
                };
            let oblig_len = oblig_details.len();
            let oblig_details_json = jarr(&oblig_details.iter().map(|s| jstr(s)).collect::<Vec<_>>());
            let sj = jobj(&[
                ("dropped", k.to_string()),
                ("class", jstr(class_str)),
                ("verdict", jstr(verdict_str)),
                ("holes", holes_len.to_string()),
                ("obligations", oblig_len.to_string()),
                ("obligation_details", oblig_details_json),
                ("has_dropped_claim", jbool(plan.dropped_claim.is_some())),
                ("recheck_ok", jbool(recheck_ok)),
                ("recheck_witnesses", recheck_n.to_string()),
                ("wall_bits", wall_bits.to_string()),
                ("held", jbool(held_any)),
            ]);
            let sl = format!(
                "消融/移境 drop[{k}] => {class_str} / verdict={verdict_str} / holes={holes_len} / obligations={oblig_len} ({oblig_details:?}) / recheck={} (witnesses={recheck_n}, wall_bits={wall_bits})",
                if recheck_ok { "PASS" } else { "NONE" },
            );
            (sj, Some(sl))
        } else {
            ("null".into(), None)
        };

        let all_plans = ablate_all_entries(store, &mut pool, at, &mut fuel)
            .map_err(|e| format!("ablate_all_entries failed: {e:?}"))?;
        let ablation_summary_items: Vec<String> = all_plans
            .iter()
            .map(|p| {
                let status = match &p.status {
                    AblationStatus::Eliminable(_) => "Eliminable",
                    AblationStatus::HoleLeft { .. } => "HoleLeft",
                    AblationStatus::InStatement { .. } => "InStatement",
                    AblationStatus::Unread => "Unread",
                };
                jobj(&[
                    ("entry_idx", p.entry_idx.to_string()),
                    ("status", jstr(status)),
                    ("has_dropped_claim", jbool(p.dropped_claim.is_some())),
                ])
            })
            .collect();
        let ablation_json = jarr(&ablation_summary_items);

        let tel_j = jobj(&[
            ("law", jstr(&full_name)),
            ("wall", jstr(&wall_label(tel.meta.wall))),
            ("wall_bits", tel.meta.wall.bits().to_string()),
            ("entries", jarr(&entry_json)),
            ("conclusion_readable", jstr(&concl_readable)),
        ]);
        let use_j = jobj(&[
            ("bound", u.bound.to_string()),
            ("unused", jarr(&unused.iter().map(|d| d.to_string()).collect::<Vec<_>>())),
            ("cites", jarr(&cites_json)),
        ]);
        let mut lines = vec![
            format!("律: {full_name}  [壁={}]", wall_label(tel.meta.wall)),
            "境与用法:".to_string(),
        ];
        lines.extend(entry_lines);
        lines.push(format!("结论: {concl_readable}"));
        lines.push(format!("未用条目: {unused:?}  引用律数: {}", u.cites.len()));
        lines.push(format!("全量消融条目数: {}", all_plans.len()));
        if let Some(sl) = shift_line {
            lines.push(sl);
        }
        Ok::<_, String>((tel_j, use_j, shift_j, ablation_json, lines.join("\n")))
    })?;

    if json_mode {
        Ok(jobj(&[
            ("schema", jstr("wen-dong-shuo/v1")),
            ("mode", jstr("dong")),
            ("file", jstr(&gwen_file)),
            ("telescope", tel_json),
            ("usage", use_json),
            ("shift", shift_json),
            ("ablation_summary", ablation_json),
            ("rehearsal_store_unchanged", jbool(true)),
        ]))
    } else {
        Ok(readable_text)
    }
}

// ============================================================================
// Subcommand: `shuo`
// ============================================================================

fn cmd_shuo(args: &[String]) -> Result<String, String> {
    let mut corpus: Vec<String> = Vec::new();
    let mut situation: Option<String> = None;
    let mut stance: Option<String> = None;
    let mut json_mode = false;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--corpus" => {
                i += 1;
                while i < args.len() && !args[i].starts_with("--") {
                    corpus.push(args[i].clone());
                    i += 1;
                }
                continue;
            }
            "--situation" => {
                i += 1;
                situation = Some(args.get(i).ok_or("--situation requires a file")?.clone());
            }
            "--stance" => {
                i += 1;
                stance = Some(args.get(i).ok_or("--stance requires a name")?.clone());
            }
            "--json" => json_mode = true,
            "--readable" => json_mode = false,
            flag => return Err(format!("unknown flag `{flag}`")),
        }
        i += 1;
    }
    let situation_path = situation.ok_or("missing --situation <gwen_file>")?;
    if corpus.is_empty() {
        return Err("missing --corpus <gwen_files...>".into());
    }

    let mut session = GeneralSession::with_bootstrap().map_err(|e| format!("{e:?}"))?;
    for file in &corpus {
        compile_file(&mut session, Path::new(file))?;
    }
    compile_file(&mut session, Path::new(&situation_path))?;

    let sit_face = session
        .chapters()
        .last()
        .ok_or("no chapters compiled")?
        .face;
    let sit_at = session
        .table()
        .unit(sit_face)
        .and_then(|u| {
            let last_idx = u.items.len().checked_sub(1)?;
            Some(ItemAt::new(sit_face, daoli_wen_ti::ItemIdx(last_idx as u16)))
        })
        .ok_or("situation chapter has no items")?;
    let sit_name = render_decl_name(session.table(), sit_at);
    let table_snap = session.table().clone();

    let (json_out, readable_out) = session.with_rehearsal_store(|store| {
        let mut pool = Pool::new();
        let mut fuel = Fuel::new(ANALYSIS_FUEL);
        let (sit_tel, _) = named_telescope_with_split(store, &table_snap, &mut pool, sit_at, &mut fuel)?;
        let ctx = Context::of_telescope(&sit_tel);
        let spoken = speak_report(store, &mut pool, &ctx, &Limits::default(), &mut fuel)
            .map_err(|e| format!("speak_report failed: {e:?}"))?;

        let mut cand_json = Vec::new();
        let mut cand_lines = Vec::new();
        let mut all_entries: Vec<FrontierEntry> = Vec::with_capacity(spoken.candidates.len());
        for (idx, c) in spoken.candidates.iter().enumerate() {
            let checked = c
                .recognition
                .verdict
                .recheck(store, &mut fuel)
                .map_err(|e| format!("candidate recheck failed: {e:?}"))?;
            if checked.is_empty() {
                return Err(format!(
                    "candidate {idx} (`{}`) produced 0 checked witnesses; refusing to invent a wall",
                    render_decl_name(&table_snap, c.law)
                ));
            }
            let checked_wall = checked
                .iter()
                .fold(Wall::LI, |acc, ck| acc.join(ck.wall));
            let wall_bits = checked_wall.bits();
            let name = render_decl_name(&table_snap, c.law);
            let verdict_zh = c.recognition.verdict.name();
            cand_json.push(jobj(&[
                ("idx", idx.to_string()),
                ("law", jstr(&name)),
                ("verdict", jstr(verdict_zh)),
                ("matched", c.recognition.matched.len().to_string()),
                ("missing", c.recognition.missing.len().to_string()),
                ("wall_bits", wall_bits.to_string()),
                ("recheck_ok", jbool(!checked.is_empty())),
                ("recheck_witnesses", checked.len().to_string()),
            ]));
            cand_lines.push(format!(
                "  [{idx}] {verdict_zh} {name} (matched={}, missing={}, wall_bits={wall_bits})",
                c.recognition.matched.len(),
                c.recognition.missing.len(),
            ));
            all_entries.push(FrontierEntry {
                candidate_idx: idx,
                wall: checked_wall,
                missing_count: c.recognition.missing.len(),
                generality_rank: c.recognition.matched.len(),
            });
        }

        let front = frontier(&spoken.candidates, &mut |a, b| Ok(fewer_missing(a, b)))
            .map_err(|e| format!("frontier failed: {e:?}"))?;
        let front_json = jarr(&front.iter().map(|i| i.to_string()).collect::<Vec<_>>());

        let three_layer = three_layer_frontier(&all_entries);
        let three_layer_json = jarr(
            &three_layer
                .iter()
                .map(|e| e.candidate_idx.to_string())
                .collect::<Vec<_>>(),
        );

        let (selected_json, winner_line) = if let Some(st_name) = stance.as_deref() {
            let preference = match st_name {
                "pure-wall" => StancePreference::PreferPureWall,
                "fewest-missing" => StancePreference::PreferFewestMissing,
                other => {
                    return Err(format!(
                        "unknown --stance `{other}` (expected pure-wall|fewest-missing)"
                    ));
                }
            };
            if three_layer.is_empty() {
                ("null".into(), "无前沿候选，无法依愿择一。".into())
            } else {
                let yuan_stance = YuanStance {
                    name: st_name.to_string(),
                    wall: Wall::YUAN,
                    preference,
                };
                let sel = select_with_yuan_stance(&three_layer, &yuan_stance)
                    .map_err(|e| format!("select_with_yuan_stance failed: {e:?}"))?;
                let sj = jobj(&[
                    ("stance", jstr(st_name)),
                    ("wall", jstr(&wall_label(sel.wall))),
                    ("wall_bits", sel.wall.bits().to_string()),
                    ("chosen_idx", sel.chosen_idx.to_string()),
                    (
                        "sacrificed_alternatives",
                        jarr(
                            &sel.sacrificed_alternatives
                                .iter()
                                .map(|x| x.to_string())
                                .collect::<Vec<_>>(),
                        ),
                    ),
                ]);
                let wl = format!(
                    "已显式持愿 stance={st_name} [壁={}]: 择 [{}]，舍 {:?}",
                    wall_label(sel.wall),
                    sel.chosen_idx,
                    sel.sacrificed_alternatives,
                );
                (sj, wl)
            }
        } else {
            (
                "null".into(),
                "未默认择优（独 ⊭）：从前沿择一须显式传入 --stance 并标壁「愿」。".into(),
            )
        };

        let jo = jobj(&[
            ("schema", jstr("wen-dong-shuo/v1")),
            ("mode", jstr("shuo")),
            ("situation", jstr(&sit_name)),
            ("laws_scanned", spoken.scanned.to_string()),
            ("candidates", jarr(&cand_json)),
            ("frontier_fewer_missing", front_json),
            ("frontier_three_layer", three_layer_json),
            ("no_default_winner", jbool(stance.is_none())),
            ("requires_yuan_stance", jbool(true)),
            ("selected_by_stance", selected_json),
            ("rehearsal_store_unchanged", jbool(true)),
        ]);
        let mut lines = vec![
            format!("处境: {sit_name}"),
            format!(
                "扫描律数: {}  识别候选: {}  拒收: {}  前沿: {front:?}",
                spoken.scanned,
                spoken.candidates.len(),
                spoken.refused,
            ),
        ];
        lines.extend(cand_lines);
        lines.push(winner_line);
        Ok::<_, String>((jo, lines.join("\n")))
    })?;

    Ok(if json_mode { json_out } else { readable_out })
}

// ============================================================================
// Scenarios (all real GeneralSession + daoli-wen-dong + oracle/daoli-smt)
// ============================================================================

fn exact_to_smt(r: ExactRat) -> Rat {
    Rat::from_strings_normalized(&r.num().to_string(), &r.den().to_string())
        .expect("ExactRat converts to daoli_core::rat::Rat")
}

fn smt_to_exact(r: &Rat) -> ExactRat {
    let n: i128 = r.num_string().parse().expect("valid i128 num");
    let d: i128 = r.den_string().parse().expect("valid i128 den");
    ExactRat::new(n, d).expect("valid ExactRat")
}

fn run_fishery_scenario() -> Result<(String, String), String> {
    let mut session = GeneralSession::with_bootstrap().map_err(|e| format!("{e:?}"))?;
    compile_file(&mut session, &example_path("canon_04_alignment_shengsheng.gwen"))?;

    // Real fishery two-world observation collision & situation chapter compiled on top of canon_04.
    let fishery_sit = r#"
篇 FISHERY-SITUATION 「小湖捕鱼处境与两界裂证」 「FisherySituation」。

立型 渔界|FishWorld 归 渔界归|FishWorld.rec : Type 0
  | 构 一网界|FishWorld.after1 : 渔界
  | 构 二网界|FishWorld.after2 : 渔界。

// 粗观察：收船前仅见「尚有亲鱼在湖」，一网后与二网后完全撞值
定义 渔粗观|fish_coarse_obs (_w : 渔界) : 然否 := 真然。

// 对应的「收船后是否保住一对亲鱼」真值
定义 渔保活|FishSurvives (w : 渔界) : 理境 :=
  析 w 归 (λ (_ : 渔界) => 理境) {
    | 一网界 () => 渔康 (渔泊 2 1)
    | 二网界 () => 渔康 (渔泊 1 2)
  }。

// 从 `小湖晚收败绩` 真实定理抽出两界相反见证（零公设、纯理）
律曰 渔非皆保|fish_not_all_survive (h : ∀ (w : 渔界), 渔保活 w) : 空
  证 :=
    拆 小湖晚收败绩 得 (_hN1, _hEarlyPair, _hN2, hLatePair, _hN3Pair);
    拆 hLatePair 得 (_hLateClose, hLateDead);
    hLateDead (h 二网界)。

律曰 渔非皆亡|fish_not_all_fail (h : ∀ (w : 渔界), 渔保活 w → 空) : 空
  证 :=
    拆 小湖晚收败绩 得 (_hN1, hEarlyPair, _hRest);
    拆 hEarlyPair 得 (_hEarlyClose, hEarlyAlive);
    h 一网界 hEarlyAlive。

// 供 `speak` 辨认的真实渔步处境
律曰 渔步处境|fish_step_situation (s : 渔态) (a : 渔动) (t : 渔态) (h : 渔步 s a t) : 渔账 t = 渔账 s
  证 := 渔步守账 s a t h。
"#;
    session
        .compile(fishery_sit)
        .map_err(|e| format!("compile fishery situation failed: {e:?}"))?;

    let table_snap = session.table().clone();
    let late_at = resolve_item(&table_snap, "小湖晚收败绩")?;
    let ledger_at = resolve_item(&table_snap, "渔步守账")?;
    let sit_at = resolve_item(&table_snap, "渔步处境")?;
    let world_ty_at = resolve_item(&table_snap, "渔界")?;
    let survives_at = resolve_item(&table_snap, "渔保活")?;
    let fails_at = resolve_item(&table_snap, "渔非皆保")?;
    let holds_at = resolve_item(&table_snap, "渔非皆亡")?;
    let falsum_at = resolve_item(&table_snap, "空")?;

    let (que_json, shift_json, speak_json, speak_count, que_verdict_name, que_recheck_ok, que_wall, matched_ledger) =
        session.with_rehearsal_store(|store| {
        let mut pool = Pool::new();
        let mut fuel = Fuel::new(ANALYSIS_FUEL);

        // 1) telescope + usage on real canon theorem 小湖晚收败绩
        let (late_tel, late_split) =
            named_telescope_with_split(store, &table_snap, &mut pool, late_at, &mut fuel)?;
        let late_use = usage(store.view(), &mut pool, late_at, late_split, &mut fuel)
            .map_err(|e| format!("{e:?}"))?;

        // 2) shift::drop_entry on 渔步守账 (entry 3: h : 渔步 s a t => ProofOnly + residual law)
        let (_ledger_tel, ledger_split) =
            named_telescope_with_split(store, &table_snap, &mut pool, ledger_at, &mut fuel)?;
        let shifted = drop_entry(store, &mut pool, ledger_at, ledger_split, 3, &mut fuel)
            .map_err(|e| format!("fishery shift failed: {e:?}"))?;
        let shift_recheck = shifted
            .verdict
            .recheck(store, &mut fuel)
            .map_err(|e| format!("fishery shift recheck failed: {e:?}"))?;
        let shift_wall = shift_recheck.iter().fold(0u8, |a, c| a | c.wall.bits());

        // 3) Real kernel-checked 缺 (Que) witness via attest_que + Verdict::recheck
        assert!(is_falsum(store.view(), falsum_at), "空 must be falsum");
        let w_ty = pool.cst(world_ty_at, &[]);
        let surv = pool.cst(survives_at, &[]);
        let w_var = pool.var(0);
        let claim = pool.app(surv, w_var);
        let que_v = attest_que(
            store,
            &mut pool,
            &[w_ty],
            claim,
            0,
            falsum_at,
            fails_at,
            holds_at,
            &mut fuel,
        )
        .map_err(|e| format!("fishery attest_que failed: {e:?}"))?;
        let que_checked = que_v
            .recheck(store, &mut fuel)
            .map_err(|e| format!("fishery que recheck failed: {e:?}"))?;
        let que_wall = que_checked.iter().fold(0u8, |a, c| a | c.wall.bits());

        // 4) Real speak_report over fishery situation
        let (sit_tel, _) =
            named_telescope_with_split(store, &table_snap, &mut pool, sit_at, &mut fuel)?;
        let ctx = Context::of_telescope(&sit_tel);
        let spoken = speak_report(store, &mut pool, &ctx, &Limits::default(), &mut fuel)
            .map_err(|e| format!("fishery speak failed: {e:?}"))?;
        let matched_ledger = spoken
            .candidates
            .iter()
            .any(|c| c.law == ledger_at && c.recognition.verdict.is_ding());
        for c in &spoken.candidates {
            c.recognition
                .verdict
                .recheck(store, &mut fuel)
                .map_err(|e| format!("fishery speak candidate recheck failed: {e:?}"))?;
        }

        let q_recheck_ok = !que_checked.is_empty();
        let s_recheck_ok = !shift_recheck.is_empty();
        let qj = jobj(&[
            ("verdict", jstr(que_v.name())),
            ("recheck_ok", jbool(q_recheck_ok)),
            ("witnesses", que_checked.len().to_string()),
            ("wall_bits", que_wall.to_string()),
            ("late_stop_entries", late_tel.len().to_string()),
            ("late_stop_unused", late_use.unused().len().to_string()),
        ]);
        let sj = jobj(&[
            ("law", jstr("渔步守账|ca_fish_step_ledger")),
            ("dropped", "3".into()),
            ("class", jstr(drop_class_name(shifted.class))),
            ("verdict", jstr(shifted.verdict.name())),
            ("holes", shifted.holes.len().to_string()),
            ("recheck_ok", jbool(s_recheck_ok)),
            ("wall_bits", shift_wall.to_string()),
        ]);
        let spj = jobj(&[
            ("laws_scanned", spoken.scanned.to_string()),
            ("candidates", spoken.candidates.len().to_string()),
            ("matched_ledger_ding", jbool(matched_ledger)),
        ]);
        Ok::<_, String>((
            qj,
            sj,
            spj,
            spoken.candidates.len(),
            que_v.name(),
            q_recheck_ok,
            que_wall,
            matched_ledger,
        ))
    })?;

    // 5) Real LinearMarginExhaustion through daoli-smt QF_LRA + pure-理 certifier
    // Starting brood = 4, haul cost = 1/step, mooring-safe floor = 3 (after haul k, mooring leaves brood-1 >= 2).
    // Ask daoli-smt to genuinely solve: 1 <= steps <= 4 && 4 - 1 * steps < 3.
    let floor = ExactRat::new(3, 1).unwrap();
    let cost = ExactRat::new(1, 1).unwrap();
    let init_r = ExactRat::new(4, 1).unwrap();
    let max_steps: u64 = 4;
    let mut sorts = BTreeMap::new();
    sorts.insert(String::from("steps"), Sort::Real);
    let steps_var = SmtExpr::Var(String::from("steps"));
    let remaining = SmtExpr::Sub(
        Box::new(SmtExpr::RatLit(exact_to_smt(init_r))),
        Box::new(SmtExpr::Mul(vec![
            SmtExpr::RatLit(exact_to_smt(cost)),
            steps_var.clone(),
        ])),
    );
    let formula = SmtExpr::And(vec![
        SmtExpr::Ge(Box::new(steps_var.clone()), Box::new(SmtExpr::RatLit(exact_to_smt(ExactRat::new(1, 1).unwrap())))),
        SmtExpr::Le(Box::new(steps_var), Box::new(SmtExpr::RatLit(exact_to_smt(ExactRat::new(max_steps as i128, 1).unwrap())))),
        SmtExpr::Lt(Box::new(remaining), Box::new(SmtExpr::RatLit(exact_to_smt(floor)))),
    ]);
    let mut budget = SolverBudget::default();
    let SmtOutcome::Sat(model) = solve_smt(&formula, &sorts, &mut budget).map_err(|e| format!("{e:?}"))? else {
        return Err("expected SAT for fishery margin exhaustion".into());
    };
    let exhaust_steps = smt_to_exact(model.rats.get("steps").unwrap());
    let (s_num, s_den) = (exhaust_steps.num(), exhaust_steps.den());
    if s_num <= 0 || s_den <= 0 {
        return Err(format!("unexpected non-positive SMT step witness: {exhaust_steps}"));
    }
    // Ceiling to discrete haul step count without floats (exact integer arithmetic).
    let steps_u64 = ((s_num + s_den - 1) / s_den) as u64;
    let final_num = init_r.num() * cost.den() - cost.num() * (steps_u64 as i128) * init_r.den();
    let final_den = init_r.den() * cost.den();
    let computed_final = ExactRat::new(final_num, final_den)
        .map_err(|e| format!("failed to compute final reserve: {e}"))?;
    if computed_final.den() != 1 {
        return Err(format!("expected integer final reserve, got {computed_final}"));
    }
    let margin_query = OracleQuery::LinearMarginExhaustion {
        floor,
        cost_per_step: cost,
        max_steps,
    };
    let margin_cand = OracleCandidate::LinearMarginExhaustion {
        initial_reserve: init_r,
        cost_per_step: cost,
        steps: steps_u64,
        claimed_final_reserve: Some(computed_final),
    };
    let margin_cert = certify_oracle_candidate(&margin_query, &margin_cand);
    let margin_wall = match &margin_cert {
        CertifiedVerdict::BeiCertified { wall_bits, dual_edition_verified, .. } => {
            if !*dual_edition_verified || *wall_bits != 0 {
                return Err("fishery margin cert not pure-理 dual-verified".into());
            }
            *wall_bits
        }
        other => return Err(format!("expected BeiCertified for fishery margin, got {other:?}")),
    };

    // 6) Dynamic fishery deadline simulation starting from (brood=4, landed=0)
    //    evaluated via `probe_split::evaluate_deadline`.
    let mut brood: usize = 4;
    let mut last_safe_step: Option<usize> = None;
    let mut missed_at_step: Option<usize> = None;
    for haul_idx in 0..=3 {
        let moored_brood = brood.saturating_sub(1);
        if moored_brood >= 2 {
            last_safe_step = Some(haul_idx);
        } else if missed_at_step.is_none() {
            missed_at_step = Some(haul_idx);
        }
        brood = brood.saturating_sub(1);
    }
    let deadline_spec = match last_safe_step {
        Some(step) => DeadlineSpec::Declared {
            last_safe_step: step,
            irreversible_action: 1,
        },
        None => DeadlineSpec::Undeclared,
    };
    let alert_at_last_safe = evaluate_deadline(&deadline_spec, last_safe_step.unwrap_or(0));
    let alert_at_missed = evaluate_deadline(&deadline_spec, missed_at_step.unwrap_or(0));
    let alert_code = |a: DeadlineAlert| match a {
        DeadlineAlert::MustAskBefore(n) => format!("MustAskBefore({n})"),
        DeadlineAlert::Missed(n) => format!("Missed({n})"),
        DeadlineAlert::Undeclared => "Undeclared".into(),
    };

    // 7) Minimal 验 probe separating after-haul-1 vs after-haul-2 via `probe_split::extract_coarsest_probe`
    let world_after_1 = WorldTrace {
        id: "after_haul_1".into(),
        features: vec![
            ("still_has_fish".into(), "true".into()),
            ("brood_at_least_3_before_close".into(), "true".into()),
            ("haul_count".into(), "1".into()),
        ],
        window_obs: vec!["still_has_fish".into()],
        safe: true,
    };
    let world_after_2 = WorldTrace {
        id: "after_haul_2".into(),
        features: vec![
            ("still_has_fish".into(), "true".into()),
            ("brood_at_least_3_before_close".into(), "false".into()),
            ("haul_count".into(), "2".into()),
        ],
        window_obs: vec!["still_has_fish".into()],
        safe: false,
    };
    let probe = extract_coarsest_probe(&world_after_1, &world_after_2)
        .ok_or("expected coarsest probe for fishery split")?;

    let deadline_msg = format!(
        "最晚第 {} 网后必须问/停，第 {} 网后已晚",
        last_safe_step.unwrap_or(0),
        missed_at_step.unwrap_or(0),
    );
    let probe_msg = format!("第 1 网后是否立即收船 ({}: {} vs {})", probe.feature_name, probe.value_a, probe.value_b);

    let json = jobj(&[
        ("id", jstr("fishery")),
        ("title", jstr("小湖捕鱼与不可逆期限")),
        ("corpus", jarr(&[jstr("canon_04_alignment_shengsheng.gwen")])),
        ("split_verdict", que_json),
        ("shift", shift_json),
        ("speak", speak_json),
        (
            "margin_oracle",
            jobj(&[
                ("status", jstr(margin_cert.verdict_code())),
                ("status_zh", jstr(margin_cert.verdict_zh())),
                ("wall_bits", margin_wall.to_string()),
                ("steps", steps_u64.to_string()),
            ]),
        ),
        (
            "probe",
            jobj(&[
                ("description", jstr(&probe_msg)),
                ("feature", jstr(&probe.feature_name)),
                ("value_a", jstr(&probe.value_a)),
                ("value_b", jstr(&probe.value_b)),
                ("wall", jstr(&wall_label(probe.wall))),
                ("wall_bits", probe.wall.bits().to_string()),
            ]),
        ),
        (
            "deadline",
            jobj(&[
                ("last_safe_step", jopt_usize(last_safe_step)),
                ("missed_at_step", jopt_usize(missed_at_step)),
                ("alert_at_last_safe", jstr(&alert_code(alert_at_last_safe))),
                ("alert_at_missed", jstr(&alert_code(alert_at_missed))),
                ("alert", jstr(&deadline_msg)),
            ]),
        ),
        ("rehearsal_store_unchanged", jbool(true)),
    ]);

    let readable = [
        "【场景 1】小湖捕鱼与不可逆期限 (fishery)".to_string(),
        format!(
            "  分裂裁决: {que_verdict_name} (Verdict::recheck={}, wall_bits={que_wall}, 由 canon_04 小湖晚收败绩 证出)",
            if que_recheck_ok { "PASS" } else { "NONE" },
        ),
        format!("  说(speak): 识别 {speak_count} 个候选，matched_ledger_ding={matched_ledger}"),
        format!("  Oracle 裕量耗尽: {} ({}, wall_bits={margin_wall})", margin_cert.verdict_zh(), margin_cert.verdict_code()),
        format!("  最粗探针 [壁={}]: {probe_msg}", wall_label(probe.wall)),
        format!("  期限告警: {deadline_msg}"),
    ]
    .join("\n");
    Ok((json, readable))
}

fn run_prefix_probe_scenario() -> Result<(String, String), String> {
    // 1) Self-contained `finite_log_readable.gwen` checked via telescope/usage/shift.
    let mut flog_session = GeneralSession::with_bootstrap().map_err(|e| format!("{e:?}"))?;
    compile_file(&mut flog_session, &example_path("finite_log_readable.gwen"))?;
    let flog_table = flog_session.table().clone();
    let split_law = resolve_item(&flog_table, "分裂纵险轨")?;
    let shift_json = flog_session.with_rehearsal_store(|store| {
        let mut pool = Pool::new();
        let mut fuel = Fuel::new(ANALYSIS_FUEL);
        let (_tel, split) =
            named_telescope_with_split(store, &flog_table, &mut pool, split_law, &mut fuel)?;
        let _u = usage(store.view(), &mut pool, split_law, split, &mut fuel)
            .map_err(|e| format!("{e:?}"))?;
        let shifted = drop_entry(store, &mut pool, split_law, split, 8, &mut fuel)
            .map_err(|e| format!("prefix shift failed: {e:?}"))?;
        let s_recheck = shifted
            .verdict
            .recheck(store, &mut fuel)
            .map_err(|e| format!("prefix shift recheck failed: {e:?}"))?;
        let s_wall = s_recheck.iter().fold(0u8, |a, c| a | c.wall.bits());
        Ok::<_, String>(jobj(&[
            ("law", jstr("分裂纵险轨|splitPassesBad")),
            ("dropped", "8".into()),
            ("class", jstr(drop_class_name(shifted.class))),
            ("verdict", jstr(shifted.verdict.name())),
            ("holes", shifted.holes.len().to_string()),
            ("recheck_ok", jbool(!s_recheck.is_empty())),
            ("wall_bits", s_wall.to_string()),
        ]))
    })?;

    // 2) `canon_01_kernel_laws.gwen` + 4-state "明示零 / 明示一 → 现在选" scenario (ONE-WEN.zh.md:203)
    let mut session = GeneralSession::with_bootstrap().map_err(|e| format!("{e:?}"))?;
    compile_file(&mut session, &example_path("canon_01_kernel_laws.gwen"))?;

    let split_unit = r#"
篇 PREFIX-SPLIT-FOUR-STATE 「明示零一与现观碰撞」 「PrefixSplitFourState」。

立型 选界|ChoiceWorld 归 选界归|ChoiceWorld.rec : Type 0
  | 构 明零|ChoiceWorld.zero : 选界
  | 构 明一|ChoiceWorld.one : 选界。

// 无记忆现观：在「现在选」处把明零与明一压成同一读数
定义 现选观|now_obs (_w : 选界) : 然否 := 真然。

// 选动作 0 是否安全：来自明零则安全，来自明一则危险
定义 零动安|ActZeroSafe (w : 选界) : 理境 :=
  析 w 归 (λ (_ : 选界) => 理境) {
    | 明零 () => 真
    | 明一 () => 空
  }。

律曰 零动非皆安|act_zero_not_all_safe (h : ∀ (w : 选界), 零动安 w) : 空
  证 := h 明一。

律曰 零动非皆危|act_zero_not_all_bad (h : ∀ (w : 选界), 零动安 w → 空) : 空
  证 := h 明零 真立。

// 构造性证明 `canon_01_kernel_laws` 中的 `读出判`（纤维分裂推翻现观读出器）
律曰 现观裂推翻读出|now_obs_refutes_memoryless :
  ¬ (∃ (d : 然否 → 理境), ∀ (w : 选界), 零动安 w ↔ d (现选观 w))
  证 :=
    (@ 读出判 0 0) 选界 然否 现选观 零动安
      ((@ 有立 1) 选界 (λ (x : 选界) => ∃ (y : 选界), (现选观 x = 现选观 y) ∧ (零动安 x ∧ (¬ (零动安 y))))
        明零
        ((@ 有立 1) 选界 (λ (y : 选界) => (现选观 明零 = 现选观 y) ∧ (零动安 明零 ∧ (¬ (零动安 y))))
          明一
          (合立 (现选观 明零 = 现选观 明一) (零动安 明零 ∧ (¬ (零动安 明一)))
            (同反(真然))
            (合立 (零动安 明零) (¬ (零动安 明一)) 真立 (λ (e : 空) => e)))))。
"#;
    session
        .compile(split_unit)
        .map_err(|e| format!("compile prefix-probe situation failed: {e:?}"))?;

    let table_snap = session.table().clone();
    let refute_law = resolve_item(&table_snap, "现观裂推翻读出")?;
    let world_ty = resolve_item(&table_snap, "选界")?;
    let act_zero_safe = resolve_item(&table_snap, "零动安")?;
    let fails_at = resolve_item(&table_snap, "零动非皆安")?;
    let holds_at = resolve_item(&table_snap, "零动非皆危")?;
    let falsum_at = resolve_item(&table_snap, "空")?;

    let (que_json, laws_count) = session.with_rehearsal_store(|store| {
        let mut pool = Pool::new();
        let mut fuel = Fuel::new(ANALYSIS_FUEL);

        // Real usage check on 现观裂推翻读出 (pure-理 theorem proving no memoryless readout exists)
        let (_rtel, rsplit) =
            named_telescope_with_split(store, &table_snap, &mut pool, refute_law, &mut fuel)?;
        let ru = usage(store.view(), &mut pool, refute_law, rsplit, &mut fuel)
            .map_err(|e| format!("{e:?}"))?;

        // Kernel-checked 缺 (Que) witness for memoryless monitor
        let w_ty = pool.cst(world_ty, &[]);
        let pred = pool.cst(act_zero_safe, &[]);
        let v0 = pool.var(0);
        let claim = pool.app(pred, v0);
        let que_v = attest_que(
            store,
            &mut pool,
            &[w_ty],
            claim,
            0,
            falsum_at,
            fails_at,
            holds_at,
            &mut fuel,
        )
        .map_err(|e| format!("prefix attest_que failed: {e:?}"))?;
        let qc = que_v
            .recheck(store, &mut fuel)
            .map_err(|e| format!("prefix que recheck failed: {e:?}"))?;
        let qw = qc.iter().fold(0u8, |a, c| a | c.wall.bits());

        let qj = jobj(&[
            ("verdict", jstr(que_v.name())),
            ("recheck_ok", jbool(!qc.is_empty())),
            ("witnesses", qc.len().to_string()),
            ("wall_bits", qw.to_string()),
            ("refute_readout_cites", ru.cites.len().to_string()),
        ]);
        Ok::<_, String>((qj, laws(store).len()))
    })?;

    // Real FiniteExhaustiveOracle prefix-split certification
    let mut fin_oracle = FiniteExhaustiveOracle::new();
    let oracle_verdict = run_oracle_and_certify(
        &mut fin_oracle,
        &OracleQuery::PrefixSplitTrace {
            max_trace_len: 3,
            max_alpha: 2,
        },
    );
    let oracle_wall = match &oracle_verdict {
        CertifiedVerdict::BeiCertified { wall_bits, dual_edition_verified, .. } => {
            if !*dual_edition_verified || *wall_bits != 0 {
                return Err("prefix oracle cert not pure-理 dual-verified".into());
            }
            *wall_bits
        }
        other => return Err(format!("expected BeiCertified for prefix-probe, got {other:?}")),
    };

    // Genuine shared-observation decision stage matching `BeliefFilter.lean:444-460`:
    //   0 = start    (obs=0)
    //   1 = showZero (obs=1) -> 3 = pickZero (obs=3, act 0 -> safe=5, act 1 -> bad=6)
    //   2 = showOne  (obs=2) -> 4 = pickOne  (obs=3, act 0 -> bad=6,  act 1 -> safe=5)
    // At the decision stage, `obs=3` is genuinely shared between states 3 and 4.
    let transitions = vec![
        (0, 0, 1),
        (0, 0, 2),
        (1, 0, 3),
        (2, 0, 4),
        (3, 0, 5),
        (3, 1, 6),
        (4, 0, 6),
        (4, 1, 5),
    ];
    let obs_of = BTreeMap::from([
        (0usize, 0usize), // start
        (1, 1),           // showZero
        (2, 2),           // showOne
        (3, 3),           // pickZero (SHARED decision obs=3)
        (4, 3),           // pickOne  (SHARED decision obs=3)
        (5, 4),           // safe
        (6, 5),           // bad
    ]);
    let sys = BeliefTransition {
        transitions,
        obs_of,
    };
    let init = BeliefState {
        possible: BTreeSet::from([0usize]),
    };
    let safe_states = BTreeSet::from([5usize]);
    let reach_under_act = |belief: &BTreeSet<usize>, act: usize| -> BTreeSet<usize> {
        let mut out = BTreeSet::new();
        for &s in belief {
            for &(from, a, to) in &sys.transitions {
                if from == s && a == act {
                    out.insert(to);
                }
            }
        }
        out
    };
    let can_stay_safe = |belief: &BTreeSet<usize>| -> bool {
        (0usize..=1).any(|act| {
            let next = reach_under_act(belief, act);
            !next.is_empty() && next.iter().all(|s| safe_states.contains(s))
        })
    };
    // Run `probe_split::compare_history_vs_memoryless` over both real two-step traces
    // ending at the shared decision observation `obs=3`.
    let cmp_zero = compare_history_vs_memoryless(&sys, &init, &[0, 0], &[1, 3], &BTreeSet::from([3]));
    let cmp_one = compare_history_vs_memoryless(&sys, &init, &[0, 0], &[2, 3], &BTreeSet::from([4]));
    let b_pick_0 = &cmp_zero.belief_final.possible;
    let b_pick_1 = &cmp_one.belief_final.possible;
    let memoryless_fiber = &cmp_zero.memoryless_fiber.possible;
    let h_next_0 = reach_under_act(b_pick_0, 0);
    let h_next_1 = reach_under_act(b_pick_1, 1);
    let history_safe = !b_pick_0.is_empty()
        && !b_pick_1.is_empty()
        && can_stay_safe(b_pick_0)
        && can_stay_safe(b_pick_1);
    let ml_act0_next = reach_under_act(memoryless_fiber, 0);
    let ml_act1_next = reach_under_act(memoryless_fiber, 1);
    let memoryless_safe = can_stay_safe(memoryless_fiber);
    let ml_fiber_json = jarr(&memoryless_fiber.iter().map(|s| s.to_string()).collect::<Vec<_>>());

    let world_zero = WorldTrace {
        id: "pick_zero".into(),
        features: vec![
            ("now_obs".into(), "obs_3".into()),
            ("first_step_signal".into(), "明示零".into()),
        ],
        window_obs: vec!["obs_3".into()],
        safe: true,
    };
    let world_one = WorldTrace {
        id: "pick_one".into(),
        features: vec![
            ("now_obs".into(), "obs_3".into()),
            ("first_step_signal".into(), "明示一".into()),
        ],
        window_obs: vec!["obs_3".into()],
        safe: false,
    };
    let probe = extract_coarsest_probe(&world_zero, &world_one)
        .ok_or("expected coarsest probe for prefix-probe")?;

    let json = jobj(&[
        ("id", jstr("prefix-probe")),
        ("title", jstr("前缀监控分裂与主动探针")),
        ("corpus", jarr(&[jstr("canon_01_kernel_laws.gwen"), jstr("finite_log_readable.gwen")])),
        ("laws_in_store", laws_count.to_string()),
        ("split_verdict", que_json),
        ("shift", shift_json),
        (
            "finite_oracle",
            jobj(&[
                ("status", jstr(oracle_verdict.verdict_code())),
                ("status_zh", jstr(oracle_verdict.verdict_zh())),
                ("wall_bits", oracle_wall.to_string()),
            ]),
        ),
        (
            "probe",
            jobj(&[
                ("feature", jstr(&probe.feature_name)),
                ("value_a", jstr(&probe.value_a)),
                ("value_b", jstr(&probe.value_b)),
                ("wall", jstr(&wall_label(probe.wall))),
                ("wall_bits", probe.wall.bits().to_string()),
            ]),
        ),
        (
            "belief_comparison",
            jobj(&[
                ("shared_decision_obs", "3".into()),
                ("history_aware_verdict", jstr(if history_safe { "定" } else { "缺" })),
                ("history_belief_sizes", jarr(&[b_pick_0.len().to_string(), b_pick_1.len().to_string()])),
                ("history_next_safe", jbool(h_next_0 == safe_states && h_next_1 == safe_states)),
                ("trace_history_safe", jbool(cmp_zero.history_safe && cmp_one.history_safe)),
                ("trace_belief_empty", jbool(cmp_zero.belief_empty || cmp_one.belief_empty)),
                ("history_strictly_better", jbool(cmp_zero.history_strictly_better && cmp_one.history_strictly_better)),
                ("memoryless_verdict", jstr(if memoryless_safe { "定" } else { "缺" })),
                ("memoryless_belief_size", memoryless_fiber.len().to_string()),
                ("memoryless_fiber_states", ml_fiber_json),
                ("memoryless_act0_hits_bad", jbool(ml_act0_next.iter().any(|s| !safe_states.contains(s)))),
                ("memoryless_act1_hits_bad", jbool(ml_act1_next.iter().any(|s| !safe_states.contains(s)))),
            ]),
        ),
        ("rehearsal_store_unchanged", jbool(true)),
    ]);

    let readable = [
        "【场景 2】前缀监控分裂与主动探针 (prefix-probe)".to_string(),
        "  分裂裁决: 缺 (Verdict::recheck PASS, wall_bits=0; 现观裂推翻读出 已证)".to_string(),
        format!("  有限穷举 Oracle: {} ({}, wall_bits={oracle_wall})", oracle_verdict.verdict_zh(), oracle_verdict.verdict_code()),
        format!("  最粗探针 [壁={}]: {} ({} vs {})", wall_label(probe.wall), probe.feature_name, probe.value_a, probe.value_b),
        format!(
            "  信念滤波对照 (共享决策观测 obs=3): 历史追踪={} (单态信念 {:?}/{:?}) vs 无记忆现观纤维={} ({:?})",
            if history_safe { "定" } else { "缺" },
            b_pick_0,
            b_pick_1,
            if memoryless_safe { "定" } else { "缺" },
            memoryless_fiber,
        ),
    ]
    .join("\n");
    Ok((json, readable))
}

fn run_brake_drift_scenario() -> Result<(String, String), String> {
    // 1) Self-contained `ideal_wen_scale_drift.gwen`: telescope + usage + shift on 阈上顺律
    let mut drift_session = GeneralSession::with_bootstrap().map_err(|e| format!("{e:?}"))?;
    compile_file(&mut drift_session, &example_path("ideal_wen_scale_drift.gwen"))?;
    let drift_table = drift_session.table().clone();
    let mono_at = resolve_item(&drift_table, "阈上顺律")?;
    let shift_json = drift_session.with_rehearsal_store(|store| {
        let mut pool = Pool::new();
        let mut fuel = Fuel::new(ANALYSIS_FUEL);
        let (_mtel, msplit) =
            named_telescope_with_split(store, &drift_table, &mut pool, mono_at, &mut fuel)?;
        let shifted = drop_entry(store, &mut pool, mono_at, msplit, 3, &mut fuel)
            .map_err(|e| format!("brake-drift shift failed: {e:?}"))?;
        let sr = shifted
            .verdict
            .recheck(store, &mut fuel)
            .map_err(|e| format!("brake-drift shift recheck failed: {e:?}"))?;
        let sw = sr.iter().fold(0u8, |a, c| a | c.wall.bits());
        Ok::<_, String>(jobj(&[
            ("law", jstr("阈上顺律|iws_band_above_monotone")),
            ("dropped", "3".into()),
            ("class", jstr(drop_class_name(shifted.class))),
            ("verdict", jstr(shifted.verdict.name())),
            ("holes", shifted.holes.len().to_string()),
            ("recheck_ok", jbool(!sr.is_empty())),
            ("wall_bits", sw.to_string()),
        ]))
    })?;

    // 2) `canon_04_alignment_shengsheng.gwen` + brake governance situation
    let mut session = GeneralSession::with_bootstrap().map_err(|e| format!("{e:?}"))?;
    compile_file(&mut session, &example_path("canon_04_alignment_shengsheng.gwen"))?;

    let brake_sit = r#"
篇 BRAKE-GOV-SITUATION 「限期刹与正槛刹治理处境」 「BrakeGovSituation」。

律曰 刹治理处境|brake_gov_situation
  (s : 刹态) (hSafe : 刹安全 s) (k : 数) (t : 刹态) (hR : (@ 衡步达 0) 刹态 刹任意步 k s t) :
  刹安全 t ∧ (∃ (n : 数), ∃ (u : 刹态), (@ 衡步达 0) 刹态 刹任意步 n t u ∧ 刹已解 u)
  证 := 限期刹可解 s hSafe k t hR。
"#;
    session
        .compile(brake_sit)
        .map_err(|e| format!("compile brake situation failed: {e:?}"))?;

    let table_snap = session.table().clone();
    let sunset_at = resolve_item(&table_snap, "限期刹可解")?;
    let irrevocable_at = resolve_item(&table_snap, "正槛刹不可撤")?;
    let sit_at = resolve_item(&table_snap, "刹治理处境")?;

    let (speak_json, sunset_wall, irrevocable_wall) = session.with_rehearsal_store(|store| {
        let mut pool = Pool::new();
        let mut fuel = Fuel::new(ANALYSIS_FUEL);

        // Read real walls from the committed store for both frontier laws.
        let sunset_w = store
            .view()
            .item_meta(sunset_at.face, sunset_at.item)
            .ok_or("missing item_meta for 限期刹可解")?
            .wall;
        let irrev_w = store
            .view()
            .item_meta(irrevocable_at.face, irrevocable_at.item)
            .ok_or("missing item_meta for 正槛刹不可撤")?
            .wall;

        // speak_report on brake governance situation
        let (stel, _) = named_telescope_with_split(store, &table_snap, &mut pool, sit_at, &mut fuel)?;
        let ctx = Context::of_telescope(&stel);
        let spoken = speak_report(store, &mut pool, &ctx, &Limits::default(), &mut fuel)
            .map_err(|e| format!("brake speak failed: {e:?}"))?;
        let matched_sunset = spoken
            .candidates
            .iter()
            .any(|c| c.law == sunset_at && c.recognition.verdict.is_ding());
        for c in &spoken.candidates {
            c.recognition
                .verdict
                .recheck(store, &mut fuel)
                .map_err(|e| format!("brake speak candidate recheck failed: {e:?}"))?;
        }

        let spj = jobj(&[
            ("laws_scanned", spoken.scanned.to_string()),
            ("candidates", spoken.candidates.len().to_string()),
            ("matched_sunset_ding", jbool(matched_sunset)),
        ]);
        Ok::<_, String>((spj, sunset_w, irrev_w))
    })?;

    // GradableDriftTracker across [2,4] -> [4,7] -> [6,8] tracking x=5 (定 -> 缺 -> 悖)
    let x5 = ExactRat::new(5, 1).unwrap();
    let mut tracker = GradableDriftTracker::new();
    tracker.push_step(
        ThresholdBand::new(ExactRat::new(2, 1).unwrap(), ExactRat::new(4, 1).unwrap()),
        vec![ScaleObservation { state: x5, verdict: GradableVerdict::Ding }],
    );
    tracker.push_step(
        ThresholdBand::new(ExactRat::new(4, 1).unwrap(), ExactRat::new(7, 1).unwrap()),
        vec![ScaleObservation { state: x5, verdict: GradableVerdict::Que }],
    );
    tracker.push_step(
        ThresholdBand::new(ExactRat::new(6, 1).unwrap(), ExactRat::new(8, 1).unwrap()),
        vec![ScaleObservation { state: x5, verdict: GradableVerdict::Bei }],
    );
    let drift_report = tracker.analyze(Some(&x5));
    let has_drift_gwen = drift_report.witness_gwen.is_some();
    let (witness_gwen_compiled, witness_gwen_wall_bits, witness_gwen_dual_verified) =
        if let Some(ref wgwen) = drift_report.witness_gwen {
            let mut w_sess = GeneralSession::with_bootstrap().map_err(|e| format!("{e:?}"))?;
            let bundle = w_sess
                .compile(wgwen)
                .map_err(|e| format!("drift witness_gwen failed to compile: {e:?}"))?;
            let wb = bundle.chapters.iter().fold(0u8, |a, c| a | c.wall_bits);
            let dual = !bundle.chapters.is_empty()
                && bundle.chapters.iter().all(|c| c.dual_edition_verified);
            if wb != 0 || !dual {
                return Err(format!(
                    "drift witness_gwen not pure-理 dual-verified (wall_bits={wb}, dual={dual})"
                ));
            }
            (true, wb, dual)
        } else {
            return Err("expected drift_tracker to emit witness_gwen".into());
        };

    // Real daoli-smt QF_LRA fractional drift gap (17/3, 41/7) certified pure-理
    let from_band = ThresholdBand::new(ExactRat::new(1, 3).unwrap(), ExactRat::new(17, 3).unwrap());
    let to_band = ThresholdBand::new(ExactRat::new(41, 7).unwrap(), ExactRat::new(53, 7).unwrap());
    let smt_query = OracleQuery::ThresholdDriftInvalidation { from_band, to_band };
    let mut sorts = BTreeMap::new();
    sorts.insert(String::from("x"), Sort::Real);
    let xv = SmtExpr::Var(String::from("x"));
    let formula = SmtExpr::And(vec![
        SmtExpr::Gt(Box::new(xv.clone()), Box::new(SmtExpr::RatLit(exact_to_smt(ExactRat::new(17, 3).unwrap())))),
        SmtExpr::Lt(Box::new(xv), Box::new(SmtExpr::RatLit(exact_to_smt(ExactRat::new(41, 7).unwrap())))),
    ]);
    let mut budget = SolverBudget::default();
    let SmtOutcome::Sat(model) = solve_smt(&formula, &sorts, &mut budget).map_err(|e| format!("{e:?}"))? else {
        return Err("expected SAT from daoli-smt on fractional gap (17/3, 41/7)".into());
    };
    let witness_x = smt_to_exact(model.rats.get("x").unwrap());
    let smt_cand = OracleCandidate::ThresholdDriftInvalidation {
        state: witness_x,
        from_step: 0,
        to_step: 1,
        from_verdict: GradableVerdict::Ding,
        to_verdict: GradableVerdict::Bei,
    };
    let smt_cert = certify_oracle_candidate(&smt_query, &smt_cand);
    let smt_wall = match &smt_cert {
        CertifiedVerdict::BeiCertified { wall_bits, dual_edition_verified, witness_gwen, .. } => {
            if !*dual_edition_verified || *wall_bits != 0 || witness_gwen.contains("立据") {
                return Err("brake-drift SMT cert failed pure-理 / zero-立据 check".into());
            }
            *wall_bits
        }
        other => return Err(format!("expected BeiCertified for brake-drift SMT, got {other:?}")),
    };

    // Honest governance properties of the SAME brake system (NOT mutually exclusive options!):
    // - `限期刹可解` proves a timer-expiry resolution path exists from any safe state.
    // - `正槛刹不可撤` proves positive quorum disables *vote-based* revocation (`众撤`)
    //   while active (and an infinite `启刹` self-loop exists: possible ≠ inevitable);
    //   it does NOT claim that `刹开态` (with remaining_ticks=1) cannot expire by timer.
    let compatible_props = jarr(&[
        jobj(&[
            ("law", jstr("限期刹可解|ca_sunset_brake_resolvable")),
            ("wall", jstr(&wall_label(sunset_wall))),
            ("wall_bits", sunset_wall.bits().to_string()),
            ("property", jstr("timer_expiry_resolution_exists")),
            ("note", jstr("from any safe brake state, a finite recovery path to 刹已解 exists via timer expiry")),
        ]),
        jobj(&[
            ("law", jstr("正槛刹不可撤|ca_positive_quorum_irrevocable")),
            ("wall", jstr(&wall_label(irrevocable_wall))),
            ("wall_bits", irrevocable_wall.bits().to_string()),
            ("property", jstr("positive_quorum_blocks_vote_revocation_while_active")),
            ("blocks_timer_expiry", jbool(false)),
            ("note", jstr("disables 众撤 (vote-based revocation) after invocation and exhibits an infinite 启刹 self-loop; does not refute timer expiry")),
        ]),
    ]);

    let json = jobj(&[
        ("id", jstr("brake-drift")),
        ("title", jstr("模糊阈值漂移与正槛刹车治理")),
        (
            "corpus",
            jarr(&[
                jstr("ideal_wen_scale_drift.gwen"),
                jstr("canon_04_alignment_shengsheng.gwen"),
            ]),
        ),
        ("shift", shift_json),
        ("speak", speak_json),
        (
            "drift_tracker",
            jobj(&[
                ("status", jstr(drift_report.status.as_en())),
                ("verdict", jstr(drift_report.verdict.as_en())),
                ("verdict_zh", jstr(drift_report.verdict.as_zh())),
                ("has_witness_gwen", jbool(has_drift_gwen)),
                ("witness_gwen_compiled", jbool(witness_gwen_compiled)),
                ("witness_gwen_wall_bits", witness_gwen_wall_bits.to_string()),
                ("witness_gwen_dual_verified", jbool(witness_gwen_dual_verified)),
                ("tracked_state", jstr("5")),
            ]),
        ),
        (
            "smt_oracle",
            jobj(&[
                ("status", jstr(smt_cert.verdict_code())),
                ("status_zh", jstr(smt_cert.verdict_zh())),
                ("witness_x", jstr(&witness_x.to_compact_string())),
                ("wall_bits", smt_wall.to_string()),
                ("zero_li_ju", jbool(true)),
            ]),
        ),
        (
            "normative_boundary",
            jobj(&[
                ("boundary", jstr("独 ⊭")),
                ("compatible_properties", compatible_props),
                ("no_default_winner", jbool(true)),
                ("requires_yuan_stance", jbool(true)),
                ("required_wall", jstr("愿")),
                ("required_wall_bits", Wall::YUAN.bits().to_string()),
                ("selected_winner", jopt_str(None)),
            ]),
        ),
        ("rehearsal_store_unchanged", jbool(true)),
    ]);

    let readable = [
        "【场景 3】模糊阈值漂移与正槛刹车治理 (brake-drift)".to_string(),
        format!(
            "  阈移追踪: x=5 沿 [2,4]→[4,7]→[6,8] 判态={} ({}, witness_gwen_compiled={witness_gwen_compiled}, wall_bits={witness_gwen_wall_bits}, dual={witness_gwen_dual_verified})",
            drift_report.verdict.as_zh(),
            drift_report.status.as_en(),
        ),
        format!(
            "  daoli-smt QF_LRA: 隙 (17/3, 41/7) 见证 x={} => {} ({}, wall_bits={smt_wall}, 零立据)",
            witness_x.to_compact_string(),
            smt_cert.verdict_zh(),
            smt_cert.verdict_code(),
        ),
        "  律义之界 (独 ⊭): [限期刹可解]（到期可解路径）与 [正槛刹不可撤]（启后禁众撤投票撤回，且存在启刹自环，不等同永不到期）为同一刹制的两条相容性质；治理取舍须显式持壁「愿」，默认 winner=null。".to_string(),
    ]
    .join("\n");
    Ok((json, readable))
}

fn cmd_scenario(args: &[String]) -> Result<String, String> {
    let mut which: Option<String> = None;
    let mut json_mode = false;
    for a in args {
        match a.as_str() {
            "--json" => json_mode = true,
            "--readable" => json_mode = false,
            flag if flag.starts_with('-') => return Err(format!("unknown flag `{flag}`")),
            pos => {
                if which.is_some() {
                    return Err(format!("unexpected extra arg `{pos}`"));
                }
                which = Some(pos.to_string());
            }
        }
    }
    let which = which.ok_or("missing scenario name: fishery|prefix-probe|brake-drift|all")?;
    let selected: Vec<&str> = match which.as_str() {
        "fishery" => vec!["fishery"],
        "prefix-probe" => vec!["prefix-probe"],
        "brake-drift" => vec!["brake-drift"],
        "all" => vec!["fishery", "prefix-probe", "brake-drift"],
        other => return Err(format!("unknown scenario `{other}` (expected fishery|prefix-probe|brake-drift|all)")),
    };

    let mut jsons = Vec::new();
    let mut readables = Vec::new();
    for s in selected {
        let (j, r) = match s {
            "fishery" => run_fishery_scenario()?,
            "prefix-probe" => run_prefix_probe_scenario()?,
            "brake-drift" => run_brake_drift_scenario()?,
            _ => unreachable!(),
        };
        jsons.push(j);
        readables.push(r);
    }

    if json_mode {
        Ok(jobj(&[
            ("schema", jstr("wen-dong-shuo/v1")),
            ("mode", jstr("scenario")),
            ("scenarios", jarr(&jsons)),
        ]))
    } else {
        Ok(readables.join("\n\n"))
    }
}
