//! `wen_m0 dong-audit <spec.json|-> [--json]`
//!
//! Runs zero-float kernel rehearsal over `.gwen` corpora via `GeneralSession`,
//! `daoli-wen-dong` (`telescope` / `usage` / `ablate` / `certify_ablation_bei` /
//! `certify_fiber_split_que` / `extract_probe_frontier` / `evaluate_deadline` /
//! `three_layer_frontier` / `select_with_yuan_stance`), and `Store::lin`
//! verification (`Verdict::recheck`), emitting schema `"wen-dong-audit/v1"`.
//!
//! Critical soundness rule: when wrapping a store-resident item into a fresh
//! `CandidateZi<Xing>` for untrusted certification, inspect the store's own
//! `ItemMeta` FIRST and reject `Reach::In`, `Body::Posited`, and `Wall::YUN`
//! so `DraftBody::Hidden` can never mask a posited or non-terminating item.

use std::path::Path;

use daoli_wen_dong::ablate::{ablate_all_entries, certify_ablation_bei, plan_ablation_with, AblationStatus};
use daoli_wen_dong::probe_split::{
    certify_fiber_split_que, evaluate_deadline, extract_probe_frontier, select_with_yuan_stance,
    three_layer_frontier, CoarseProbe, DeadlineAlert, DeadlineSpec, FrontierEntry, ProbeFrontier,
    StancePreference, WorldTrace, YuanStance,
};
use daoli_wen_dong::shift::{dropped_claim, DropClass, ShiftOptions};
use daoli_wen_dong::telescope::{telescope, EntryKind, Split, Telescope};
use daoli_wen_dong::usage::usage;
use daoli_wen_dong::{Draft, DraftBody, ItemAt, Pool, Shape, Tm, WenStore};
use daoli_wen_li::{Level, Xing};
use daoli_wen_m0::{
    parse_dong_audit_request_json, push_json_escaped, DongAuditDeadlineSpec,
    DongAuditFiberSplitSpec, DongAuditLawSpec, DongAuditStancePreference,
    DongAuditYuanFrontierSpec,
};
use daoli_wen_skin::classical::general::{render_term_readable_with_implicits, GeneralSession};
use daoli_wen_skin::{parse_wenz, Skin, SkinSideTable};
use daoli_wen_ti::{Body, CandidateZi, Fuel, ItemIdx, Reach, Role, Wall};

use super::cli_parse::read_path_or_stdin;

const ANALYSIS_FUEL: u64 = 50_000_000;

fn jstr(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    push_json_escaped(&mut out, s);
    out
}

fn jbool(b: bool) -> String {
    if b { "true" } else { "false" }.to_string()
}

fn jarr(items: &[String]) -> String {
    format!("[{}]", items.join(","))
}

fn jobj(fields: &[(&str, String)]) -> String {
    let inner: Vec<String> = fields.iter().map(|(k, v)| format!("{}:{}", jstr(k), v)).collect();
    format!("{{{}}}", inner.join(","))
}

fn jopt_usize(v: Option<usize>) -> String {
    match v {
        Some(n) => n.to_string(),
        None => "null".to_string(),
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

fn wall_from_bits_strict(bits: u8) -> Result<Wall, String> {
    if bits > 0x0f {
        return Err(format!("wall_bits {bits} out of range 0..=15"));
    }
    let mut w = Wall::LI;
    if bits & Wall::YAN.bits() != 0 {
        w = w.join(Wall::YAN);
    }
    if bits & Wall::YUAN.bits() != 0 {
        w = w.join(Wall::YUAN);
    }
    if bits & Wall::WEN.bits() != 0 {
        w = w.join(Wall::WEN);
    }
    if bits & Wall::YUN.bits() != 0 {
        w = w.join(Wall::YUN);
    }
    Ok(w)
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
        Shape::Sort(Level::Zero) => "理境".to_string(),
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

fn find_readable_decl(
    session: &GeneralSession,
    at: ItemAt,
) -> Option<(String, Vec<(String, String)>)> {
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
                    let concl =
                        render_term_readable_with_implicits(&d.ty, notations, prec, implicits);
                    let params = d
                        .params
                        .iter()
                        .map(|b| {
                            (
                                b.name.clone(),
                                render_term_readable_with_implicits(
                                    &b.ty, notations, prec, implicits,
                                ),
                            )
                        })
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

fn named_telescope_with_split(
    store: &WenStore,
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

fn identity_levels(n: u8) -> Vec<Level> {
    (0..u16::from(n)).map(Level::Param).collect()
}

/// Safely wrap a store-resident compiled item into a fresh untrusted
/// `CandidateZi<Xing>` after strictly checking the store's own `ItemMeta`.
/// Refuses `Reach::In`, `Body::Posited`, and `Wall::YUN` so `DraftBody::Hidden`
/// can never mask a posited or non-terminating item.
fn wrap_store_item_as_candidate(
    store: &WenStore,
    pool: &mut Pool,
    at: ItemAt,
) -> Result<(CandidateZi<Xing>, daoli_wen_ti::ItemMeta), String> {
    let view = store.view();
    let zi = view
        .get(at.face)
        .ok_or_else(|| format!("unit not found for item {at:?}"))?;
    let meta = *zi
        .items()
        .get(at.item.0 as usize)
        .ok_or_else(|| format!("item index out of bounds for {at:?}"))?;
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
        .map_err(|e| format!("failed to graft item signature: {e:?}"))?;
    let body_tm = pool.cst(at, &identity_levels(meta.univ_params));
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
        .map_err(|e| format!("failed to seal candidate unit: {e:?}"))?;
    Ok((cand, meta))
}

fn run_dong_section(
    store: &mut WenStore,
    table_snap: &SkinSideTable,
    readable_decl: Option<&(String, Vec<(String, String)>)>,
    spec: &DongAuditLawSpec,
    pool: &mut Pool,
    fuel: &mut Fuel,
) -> Result<String, String> {
    let at = resolve_item(table_snap, &spec.law)?;
    let full_name = render_decl_name(table_snap, at);
    let (tel, split) = named_telescope_with_split(store, table_snap, pool, at, fuel)?;
    let u = usage(store.view(), pool, at, split, fuel)
        .map_err(|e| format!("usage failed: {e:?}"))?;

    let mut env_names = Vec::new();
    let mut entry_json = Vec::new();
    for (idx, e) in tel.entries.iter().enumerate() {
        let ename = e.name.clone().unwrap_or_else(|| format!("x{idx}"));
        let readable_ty = readable_decl
            .and_then(|(_, ps)| ps.get(idx).map(|(_, t)| t.clone()))
            .unwrap_or_else(|| show_tm(pool, table_snap, e.ty, &env_names));
        let eu = &u.uses[idx];
        entry_json.push(jobj(&[
            ("index", idx.to_string()),
            ("name", jstr(&ename)),
            ("kind", jstr(kind_zh(e.kind))),
            ("ty_readable", jstr(&readable_ty)),
            (
                "deps",
                jarr(&e.deps.iter().map(|d| d.to_string()).collect::<Vec<_>>()),
            ),
            ("sites", eu.sites.len().to_string()),
            (
                "in_types",
                jarr(&eu.in_types.iter().map(|d| d.to_string()).collect::<Vec<_>>()),
            ),
            ("in_conclusion", jbool(eu.in_conclusion)),
            ("unused", jbool(eu.is_unused())),
        ]));
        env_names.push(ename);
    }
    let concl_readable = readable_decl
        .map(|(c, _)| c.clone())
        .unwrap_or_else(|| show_tm(pool, table_snap, tel.conclusion, &env_names));
    let unused = u.unused();
    let cites_json: Vec<String> = u
        .cites
        .iter()
        .map(|c| jstr(&render_decl_name(table_snap, c.of)))
        .collect();

    let shift_json = if let Some(k) = spec.drop_idx {
        let opts = ShiftOptions {
            inline_interior: spec.inline_interior,
        };
        let plan = plan_ablation_with(store, pool, at, split, k, opts, fuel)
            .map_err(|e| format!("plan_ablation({k}) failed: {e:?}"))?;
        let (class_str, verdict_str, holes_len, oblig_details, recheck_ok, recheck_n, wall_bits, held_any) =
            match plan.status {
                AblationStatus::Eliminable(v) => {
                    let ck = v
                        .recheck(store, fuel)
                        .map_err(|e| format!("Verdict::recheck refused: {e:?}"))?;
                    let wb = ck.iter().fold(0u8, |acc, c| acc | c.wall.bits());
                    let held = ck.iter().any(|c| c.held);
                    ("Unused", v.name(), 0usize, Vec::new(), !ck.is_empty(), ck.len(), wb, held)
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
                                .recheck(store, fuel)
                                .map_err(|e| format!("residual Witness::recheck refused: {e:?}"))?;
                            (true, 1usize, c.wall.bits(), c.held)
                        }
                        None => (false, 0usize, 0u8, false),
                    };
                    let details: Vec<String> = obligations
                        .iter()
                        .map(|o| format!("{}", o.name.as_deref().unwrap_or(kind_zh(o.kind))))
                        .collect();
                    (
                        drop_class_name(drop_class),
                        "未",
                        holes.len(),
                        details,
                        rok,
                        rn,
                        wb,
                        held,
                    )
                }
                AblationStatus::InStatement { obligations } => {
                    let details: Vec<String> = obligations
                        .iter()
                        .map(|o| format!("{}", o.name.as_deref().unwrap_or(kind_zh(o.kind))))
                        .collect();
                    ("InStatement", "未", 0usize, details, false, 0usize, 0u8, false)
                }
                AblationStatus::Unread => ("Unread", "未", 0usize, Vec::new(), false, 0usize, 0u8, false),
            };
        let oblig_len = oblig_details.len();
        jobj(&[
            ("dropped", k.to_string()),
            ("class", jstr(class_str)),
            ("verdict", jstr(verdict_str)),
            ("holes", holes_len.to_string()),
            ("obligations", oblig_len.to_string()),
            (
                "obligation_details",
                jarr(&oblig_details.iter().map(|s| jstr(s)).collect::<Vec<_>>()),
            ),
            ("has_dropped_claim", jbool(plan.dropped_claim.is_some())),
            ("recheck_ok", jbool(recheck_ok)),
            ("recheck_witnesses", recheck_n.to_string()),
            ("wall_bits", wall_bits.to_string()),
            ("held", jbool(held_any)),
        ])
    } else {
        "null".to_string()
    };

    let all_plans = ablate_all_entries(store, pool, at, fuel)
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
        (
            "unused",
            jarr(&unused.iter().map(|d| d.to_string()).collect::<Vec<_>>()),
        ),
        ("cites", jarr(&cites_json)),
    ]);

    let dong_projection_payload = jobj(&[
        ("schema", jstr("wen-dong-shuo/v1")),
        ("mode", jstr("dong")),
        ("telescope", tel_j),
        ("usage", use_j),
        ("shift", shift_json.clone()),
        ("ablation_summary", ablation_json.clone()),
        ("rehearsal_store_unchanged", jbool(true)),
    ]);

    let ablation_bei = match (spec.drop_idx, spec.counter_item.as_deref()) {
        (Some(k), Some(counter_name)) => {
            let res: Result<(bool, usize, u8), String> = (|| {
                let counter_at = resolve_item(table_snap, counter_name)?;
                let (counter_cand, _meta) =
                    wrap_store_item_as_candidate(store, pool, counter_at)?;
                let verdict =
                    certify_ablation_bei(store, pool, at, k, &counter_cand, ItemIdx(0), fuel)
                        .map_err(|e| format!("{e:?}"))?;
                let checked = verdict
                    .recheck(store, fuel)
                    .map_err(|e| format!("recheck failed: {e:?}"))?;
                let wb = checked.iter().fold(0u8, |acc, c| acc | c.wall.bits());
                Ok((!checked.is_empty(), checked.len(), wb))
            })();
            match res {
                Ok((rok, rn, wb)) => jobj(&[
                    ("attempted", jbool(true)),
                    ("certified", jbool(rok)),
                    ("verdict", jstr(if rok { "悖" } else { "未" })),
                    ("recheck_ok", jbool(rok)),
                    ("recheck_witnesses", rn.to_string()),
                    ("wall_bits", wb.to_string()),
                    ("error", "null".to_string()),
                ]),
                Err(msg) => jobj(&[
                    ("attempted", jbool(true)),
                    ("certified", jbool(false)),
                    ("verdict", jstr("未")),
                    ("recheck_ok", jbool(false)),
                    ("recheck_witnesses", "0".to_string()),
                    ("wall_bits", "0".to_string()),
                    ("error", jstr(&msg)),
                ]),
            }
        }
        _ => jobj(&[
            ("attempted", jbool(false)),
            ("certified", jbool(false)),
            ("verdict", jstr("未")),
            ("recheck_ok", jbool(false)),
            ("recheck_witnesses", "0".to_string()),
            ("wall_bits", "0".to_string()),
            ("error", "null".to_string()),
        ]),
    };

    Ok(jobj(&[
        ("law", jstr(&full_name)),
        ("drop_idx", jopt_usize(spec.drop_idx)),
        ("dong_projection_payload", dong_projection_payload),
        ("ablation_bei", ablation_bei),
    ]))
}

fn serialize_probe(p: &CoarseProbe) -> String {
    jobj(&[
        ("feature_name", jstr(&p.feature_name)),
        ("value_a", jstr(&p.value_a)),
        ("value_b", jstr(&p.value_b)),
        ("wall", jstr(&wall_label(p.wall))),
        ("wall_bits", p.wall.bits().to_string()),
        (
            "distinguishes_all_opposite_pairs",
            jbool(p.distinguishes_all_opposite_pairs),
        ),
    ])
}

fn run_fiber_split_section(
    store: &mut WenStore,
    table_snap: &SkinSideTable,
    spec: &DongAuditFiberSplitSpec,
    pool: &mut Pool,
    fuel: &mut Fuel,
) -> Result<String, String> {
    let kernel_que = if let Some(ks) = &spec.kernel_split {
        let res: Result<(usize, u8), String> = (|| {
            let claim_tm = match (&ks.claim_item, &ks.claim_law, ks.claim_drop_idx) {
                (Some(cname), _, _) => {
                    let cat = resolve_item(table_snap, cname)?;
                    let view = store.view();
                    let zi = view
                        .get(cat.face)
                        .ok_or_else(|| format!("claim unit not found for `{cname}`"))?;
                    let meta = *zi
                        .items()
                        .get(cat.item.0 as usize)
                        .ok_or_else(|| format!("claim item out of bounds for `{cname}`"))?;
                    let sig_tm = pool
                        .graft_zi(zi, meta.sig)
                        .map_err(|e| format!("failed to graft claim sig: {e:?}"))?;
                    // If `claim_item` is a transparent `定义 P : 理境 := <prop>`,
                    // `certify_fiber_split_que` needs `<prop>` rather than `理境`.
                    match (pool.shape(sig_tm), meta.body) {
                        (Shape::Sort(Level::Zero), Body::Shown(body_local)) => pool
                            .graft_zi(zi, body_local)
                            .map_err(|e| format!("failed to graft claim prop body: {e:?}"))?,
                        _ => sig_tm,
                    }
                }
                (None, Some(law_name), Some(k)) => {
                    let lat = resolve_item(table_snap, law_name)?;
                    let (tel, _) = named_telescope_with_split(store, table_snap, pool, lat, fuel)?;
                    dropped_claim(pool, &tel, k, fuel)
                        .map_err(|e| format!("dropped_claim failed: {e:?}"))?
                        .statement
                }
                _ => return Err("invalid kernel_split claim specification".to_string()),
            };
            let pos_at = resolve_item(table_snap, &ks.pos_item)?;
            let neg_at = resolve_item(table_snap, &ks.neg_item)?;
            let (pos_cand, _) = wrap_store_item_as_candidate(store, pool, pos_at)?;
            let (neg_cand, _) = wrap_store_item_as_candidate(store, pool, neg_at)?;
            let verdict = certify_fiber_split_que(
                store,
                pool,
                claim_tm,
                ks.context_len,
                &pos_cand,
                ItemIdx(0),
                &neg_cand,
                ItemIdx(0),
                fuel,
            )
            .map_err(|e| format!("{e:?}"))?;
            let checked = verdict
                .recheck(store, fuel)
                .map_err(|e| format!("recheck failed: {e:?}"))?;
            let wb = checked.iter().fold(0u8, |acc, c| acc | c.wall.bits());
            Ok((checked.len(), wb))
        })();
        match res {
            Ok((rn, wb)) => jobj(&[
                ("attempted", jbool(true)),
                ("certified", jbool(rn == 2)),
                ("verdict", jstr(if rn == 2 { "缺" } else { "未" })),
                ("recheck_ok", jbool(rn == 2)),
                ("recheck_witnesses", rn.to_string()),
                ("wall_bits", wb.to_string()),
                ("context_len", ks.context_len.to_string()),
                ("error", "null".to_string()),
            ]),
            Err(msg) => jobj(&[
                ("attempted", jbool(true)),
                ("certified", jbool(false)),
                ("verdict", jstr("未")),
                ("recheck_ok", jbool(false)),
                ("recheck_witnesses", "0".to_string()),
                ("wall_bits", "0".to_string()),
                ("context_len", ks.context_len.to_string()),
                ("error", jstr(&msg)),
            ]),
        }
    } else {
        jobj(&[
            ("attempted", jbool(false)),
            ("certified", jbool(false)),
            ("verdict", jstr("未")),
            ("recheck_ok", jbool(false)),
            ("recheck_witnesses", "0".to_string()),
            ("wall_bits", "0".to_string()),
            ("context_len", "0".to_string()),
            ("error", "null".to_string()),
        ])
    };

    let probe_frontier = if !spec.worlds.is_empty() {
        let worlds: Vec<WorldTrace> = spec
            .worlds
            .iter()
            .map(|w| WorldTrace {
                id: w.id.clone(),
                features: w.features.clone(),
                window_obs: w.window_obs.clone(),
                safe: w.safe,
            })
            .collect();
        match extract_probe_frontier(&worlds) {
            ProbeFrontier::NoSplit => jobj(&[
                ("kind", jstr("NoSplit")),
                ("probes", "[]".to_string()),
                ("unseparated_pairs", "0".to_string()),
            ]),
            ProbeFrontier::WindowMismatch => jobj(&[
                ("kind", jstr("WindowMismatch")),
                ("probes", "[]".to_string()),
                ("unseparated_pairs", "0".to_string()),
            ]),
            ProbeFrontier::SingleFeature(probes) => {
                let ps: Vec<String> = probes.iter().map(serialize_probe).collect();
                jobj(&[
                    ("kind", jstr("SingleFeature")),
                    ("probes", jarr(&ps)),
                    ("unseparated_pairs", "0".to_string()),
                ])
            }
            ProbeFrontier::NoSingleFeatureSuffices {
                unseparated_pairs,
                partial_probes,
            } => {
                let ps: Vec<String> = partial_probes.iter().map(serialize_probe).collect();
                jobj(&[
                    ("kind", jstr("NoSingleFeatureSuffices")),
                    ("probes", jarr(&ps)),
                    ("unseparated_pairs", unseparated_pairs.to_string()),
                ])
            }
        }
    } else {
        "null".to_string()
    };

    let deadline_alert = match &spec.deadline {
        None => "null".to_string(),
        Some(DongAuditDeadlineSpec::Undeclared { current_step }) => {
            let alert = evaluate_deadline(&DeadlineSpec::Undeclared, *current_step);
            let kind = match alert {
                DeadlineAlert::Undeclared => "Undeclared",
                DeadlineAlert::MustAskBefore(_) => "MustAskBefore",
                DeadlineAlert::Missed(_) => "Missed",
            };
            jobj(&[
                ("kind", jstr(kind)),
                ("step", "null".to_string()),
                ("irreversible_action", "null".to_string()),
            ])
        }
        Some(DongAuditDeadlineSpec::Declared {
            last_safe_step,
            irreversible_action,
            current_step,
        }) => {
            let alert = evaluate_deadline(
                &DeadlineSpec::Declared {
                    last_safe_step: *last_safe_step,
                    irreversible_action: 0,
                },
                *current_step,
            );
            let (kind, step) = match alert {
                DeadlineAlert::MustAskBefore(s) => ("MustAskBefore", Some(s)),
                DeadlineAlert::Missed(s) => ("Missed", Some(s)),
                DeadlineAlert::Undeclared => ("Undeclared", None),
            };
            jobj(&[
                ("kind", jstr(kind)),
                ("step", jopt_usize(step)),
                ("irreversible_action", jstr(irreversible_action)),
            ])
        }
    };

    Ok(jobj(&[
        ("kernel_que", kernel_que),
        ("probe_frontier", probe_frontier),
        ("deadline_alert", deadline_alert),
    ]))
}

fn run_yuan_frontier_section(
    store: &WenStore,
    table_snap: &SkinSideTable,
    spec: &DongAuditYuanFrontierSpec,
) -> Result<String, String> {
    let view = store.view();
    let mut entries = Vec::with_capacity(spec.candidates.len());
    for (idx, c) in spec.candidates.iter().enumerate() {
        let wall = if let Some(item_name) = &c.item_name {
            let at = resolve_item(table_snap, item_name)?;
            let meta = view
                .item_meta(at.face, at.item)
                .ok_or_else(|| format!("missing metadata for item `{item_name}`"))?;
            if let Some(wb) = c.wall_bits {
                if wb != meta.wall.bits() {
                    return Err(format!(
                        "wall mismatch for candidate `{}`: caller declared wall_bits={wb}, store has {}",
                        c.label,
                        meta.wall.bits()
                    ));
                }
            }
            meta.wall
        } else {
            let wb = c
                .wall_bits
                .ok_or_else(|| format!("candidate `{}` missing both item_name and wall_bits", c.label))?;
            wall_from_bits_strict(wb)?
        };
        entries.push(FrontierEntry {
            candidate_idx: idx,
            wall,
            missing_count: c.missing_obligations,
            generality_rank: c.generality_rank,
        });
    }

    let front = three_layer_frontier(&entries);
    let serialize_entry = |e: &FrontierEntry| -> String {
        let label = &spec.candidates[e.candidate_idx].label;
        jobj(&[
            ("candidate_idx", e.candidate_idx.to_string()),
            ("label", jstr(label)),
            ("wall", jstr(&wall_label(e.wall))),
            ("wall_bits", e.wall.bits().to_string()),
            ("missing_obligations", e.missing_count.to_string()),
            ("generality_rank", e.generality_rank.to_string()),
        ])
    };
    let frontier_json = jarr(&front.iter().map(serialize_entry).collect::<Vec<_>>());

    let (selected_json, sacrificed_json, stance_error_json) = if let Some(s) = &spec.stance {
        let stance_wall = wall_from_bits_strict(s.wall_bits)?;
        let pref = match s.preference {
            DongAuditStancePreference::PureWall => StancePreference::PreferPureWall,
            DongAuditStancePreference::FewestMissing => StancePreference::PreferFewestMissing,
            DongAuditStancePreference::MostGeneral => StancePreference::PreferMostGeneral,
        };
        let stance = YuanStance {
            name: s.name.clone(),
            wall: stance_wall,
            preference: pref,
        };
        match select_with_yuan_stance(&front, &stance) {
            Ok(sel) => {
                let chosen = &entries[sel.chosen_idx];
                let chosen_label = &spec.candidates[sel.chosen_idx].label;
                let sj = jobj(&[
                    ("candidate_idx", sel.chosen_idx.to_string()),
                    ("label", jstr(chosen_label)),
                    ("stance_name", jstr(&sel.stance.name)),
                    ("wall", jstr(&wall_label(sel.wall))),
                    ("wall_bits", sel.wall.bits().to_string()),
                    ("missing_obligations", chosen.missing_count.to_string()),
                    ("generality_rank", chosen.generality_rank.to_string()),
                ]);
                let sac: Vec<String> = sel
                    .sacrificed_alternatives
                    .iter()
                    .map(|idx| serialize_entry(&entries[*idx]))
                    .collect();
                (sj, jarr(&sac), "null".to_string())
            }
            Err(err) => ("null".to_string(), "[]".to_string(), jstr(&format!("{err:?}"))),
        }
    } else {
        ("null".to_string(), "[]".to_string(), "null".to_string())
    };

    Ok(jobj(&[
        ("no_default_winner", jbool(true)),
        ("requires_yuan_stance", jbool(true)),
        ("frontier", frontier_json),
        ("selected", selected_json),
        ("sacrificed_alternatives", sacrificed_json),
        ("stance_error", stance_error_json),
    ]))
}

pub(crate) fn cmd_dong_audit(rest: &[String]) -> i32 {
    if rest.is_empty() {
        eprintln!("error: dong-audit expects <spec.json|-> [--json]");
        return 2;
    }
    let spec_arg = &rest[0];
    for arg in &rest[1..] {
        if arg != "--json" {
            eprintln!("error: unknown argument `{arg}` for dong-audit");
            return 2;
        }
    }

    let raw = match read_path_or_stdin(spec_arg) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error: {e}");
            return 1;
        }
    };
    let req = match parse_dong_audit_request_json(&raw) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("error: invalid dong-audit request: {e:?}");
            return 1;
        }
    };

    let mut session = match GeneralSession::with_bootstrap() {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error: GeneralSession bootstrap failed: {e:?}");
            return 1;
        }
    };

    for file in &req.corpus_files {
        let src = match std::fs::read_to_string(Path::new(file)) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("error: failed to read corpus file `{file}`: {e}");
                return 1;
            }
        };
        if let Err(e) = session.compile(&src) {
            eprintln!("error: failed to compile corpus file `{file}`: {e:?}");
            return 1;
        }
    }

    for (idx, src) in req.inline_gwen.iter().enumerate() {
        if let Err(e) = session.compile(src) {
            eprintln!("error: failed to compile inline_gwen[{idx}]: {e:?}");
            return 1;
        }
    }

    let readable_decl = req.dong.as_ref().and_then(|d| {
        let at = resolve_item(session.table(), &d.law).ok()?;
        find_readable_decl(&session, at)
    });
    let table_snap = session.table().clone();
    let log_before = session.store().log().len();
    let chain_before = session.store().chain();

    let result = session.with_rehearsal_store(|store| {
        let mut pool = Pool::new();
        let mut fuel = Fuel::new(ANALYSIS_FUEL);

        let dong_json = match &req.dong {
            Some(d) => run_dong_section(
                store,
                &table_snap,
                readable_decl.as_ref(),
                d,
                &mut pool,
                &mut fuel,
            )?,
            None => "null".to_string(),
        };
        let fiber_split_json = match &req.fiber_split {
            Some(fs) => run_fiber_split_section(store, &table_snap, fs, &mut pool, &mut fuel)?,
            None => "null".to_string(),
        };
        let yuan_frontier_json = match &req.yuan_frontier {
            Some(yf) => run_yuan_frontier_section(store, &table_snap, yf)?,
            None => "null".to_string(),
        };

        Ok::<_, String>((dong_json, fiber_split_json, yuan_frontier_json))
    });

    let (dong_json, fiber_split_json, yuan_frontier_json) = match result {
        Ok(v) => v,
        Err(e) => {
            eprintln!("error: {e}");
            return 1;
        }
    };

    let unchanged =
        session.store().log().len() == log_before && session.store().chain() == chain_before;
    let corpus_json = jarr(
        &req.corpus_files
            .iter()
            .map(|p| jstr(p))
            .collect::<Vec<_>>(),
    );
    let out = jobj(&[
        ("schema", jstr("wen-dong-audit/v1")),
        ("corpus_files", corpus_json),
        ("rehearsal_store_unchanged", jbool(unchanged)),
        ("dong", dong_json),
        ("fiber_split", fiber_split_json),
        ("yuan_frontier", yuan_frontier_json),
    ]);
    println!("{out}");
    if unchanged { 0 } else { 1 }
}
