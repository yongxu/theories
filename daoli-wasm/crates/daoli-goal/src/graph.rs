//! Multi-module `引` goal-graph decoder and reachable-cone declaration pruner.
//!
//! Independently mirrors `daoli-elab`'s topological ordering, FW2 import taint
//! monotonicity, and `USER_ID_FLOOR = 40` `ConstId` allocation while skipping
//! proof bodies (`证 ...` / `by { ... }`) and pruning the emitted entry bundle
//! to the exact `ConstId` cone reachable from `root_id`.

use alloc::{
    collections::{BTreeMap, BTreeSet},
    format,
    string::String,
    vec,
    vec::Vec,
};
use daoli_kernel::{
    encode_dcert, CertBundle, ConstId, DeclInput, Env, KernelBudget, TaintEffect, Term,
};

use crate::lex::{tokenize, Sym, Tok};
use crate::types::{is_guitu_sym, stub_eff, Dec, GoalError, GuituEntry};

/// First `ConstId` available to user declarations (the prelude owns `1..=35`).
pub const USER_ID_FLOOR: ConstId = 40;
/// Bound on the number of modules in one graph.
pub const MAX_MODULES: usize = 256;

struct ParsedModule {
    toks: Vec<Tok>,
    imports: Vec<(String, Option<TaintEffect>)>,
    is_reading: bool,
}

struct ModuleExports {
    decls: Vec<DeclInput>,
    names: BTreeMap<String, ConstId>,
    imps: BTreeMap<ConstId, usize>,
    offers: BTreeSet<String>,
    readings: BTreeSet<String>,
    taint: TaintEffect,
    is_reading: bool,
}

fn decl_key(d: &DeclInput) -> ConstId {
    match d {
        DeclInput::Def { id, .. } | DeclInput::Thm { id, .. } => *id,
        DeclInput::Inductive(ind) => ind.id,
        DeclInput::Offer { id, .. } | DeclInput::Reading { id, .. } => *id,
    }
}

fn collect_term_const_ids(root: &Term, out: &mut Vec<ConstId>) {
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        match node {
            Term::Sort(_) | Term::Var(_) => {}
            Term::Const(cid, _, _) => out.push(*cid),
            Term::Pi { dom, cod, .. } => {
                stack.push(cod);
                stack.push(dom);
            }
            Term::Lam { dom, body, .. } => {
                stack.push(body);
                stack.push(dom);
            }
            Term::App(f, a) => {
                stack.push(a);
                stack.push(f);
            }
            Term::Let { dom, val, body } => {
                stack.push(body);
                stack.push(val);
                stack.push(dom);
            }
        }
    }
}

/// Prune `decls` to the exact `ConstId` cone reachable from `root_id`
/// (`Const` / `Ind` / `Ctor` / `Rec`), preserving original topological order.
pub fn prune_bundle_to_root(root_id: ConstId, decls: &[DeclInput]) -> Vec<DeclInput> {
    let mut id_to_idx: BTreeMap<ConstId, usize> = BTreeMap::new();
    for (idx, d) in decls.iter().enumerate() {
        match d {
            DeclInput::Def { id, .. }
            | DeclInput::Thm { id, .. }
            | DeclInput::Offer { id, .. }
            | DeclInput::Reading { id, .. } => {
                id_to_idx.insert(*id, idx);
            }
            DeclInput::Inductive(ind) => {
                id_to_idx.insert(ind.id, idx);
                for c in &ind.ctors {
                    id_to_idx.insert(c.id, idx);
                }
                id_to_idx.insert(ind.rec_id, idx);
            }
        }
    }

    let Some(&root_idx) = id_to_idx.get(&root_id) else {
        return Vec::new();
    };

    let mut keep = vec![false; decls.len()];
    let mut queue = vec![root_idx];
    keep[root_idx] = true;
    let mut head = 0usize;
    let mut refs = Vec::new();

    while head < queue.len() {
        let idx = queue[head];
        head += 1;
        refs.clear();
        match &decls[idx] {
            DeclInput::Def { ty, val, .. } => {
                collect_term_const_ids(ty, &mut refs);
                collect_term_const_ids(val, &mut refs);
            }
            DeclInput::Thm { ty, proof, .. } => {
                collect_term_const_ids(ty, &mut refs);
                collect_term_const_ids(proof, &mut refs);
            }
            DeclInput::Inductive(ind) => {
                collect_term_const_ids(&ind.ty, &mut refs);
                for c in &ind.ctors {
                    collect_term_const_ids(&c.ty, &mut refs);
                }
            }
            DeclInput::Offer { .. } | DeclInput::Reading { .. } => {}
        }
        for &cid in &refs {
            if let Some(&dep_idx) = id_to_idx.get(&cid) {
                if !keep[dep_idx] {
                    keep[dep_idx] = true;
                    queue.push(dep_idx);
                }
            }
        }
    }

    decls
        .iter()
        .enumerate()
        .filter(|(i, _)| keep[*i])
        .map(|(_, d)| d.clone())
        .collect()
}

fn new_dec(toks: Vec<Tok>, next_id: ConstId) -> Dec {
    Dec {
        toks,
        pos: 0,
        depth: 0,
        env: Env::new(),
        names: BTreeMap::new(),
        imps: BTreeMap::new(),
        offers: BTreeSet::new(),
        readings: BTreeSet::new(),
        domains: Vec::new(),
        domain_lps: Vec::new(),
        domain_scopes: Vec::new(),
        decls: Vec::new(),
        next_id,
        own_taint: TaintEffect::clean_s1(),
        budget: KernelBudget::default(),
    }
}

fn is_scan_decl_head(dec: &Dec, idx: usize) -> bool {
    dec.is_decl_head_ideal(idx)
        || matches!(
            dec.toks.get(idx),
            Some(Tok::Id(w)) if matches!(w.as_str(), "引" | "import" | "导入" | "止")
        )
}

fn scan_module_header(toks: Vec<Tok>) -> Result<ParsedModule, GoalError> {
    let mut dec = new_dec(toks, USER_ID_FLOOR);
    dec.check_balanced_brackets()?;

    let mut imports: Vec<(String, Option<TaintEffect>)> = Vec::new();
    let mut is_reading = false;

    while *dec.peek() != Tok::Eof {
        while dec.eat_s(Sym::Semi) || dec.eat_s(Sym::Period) {}
        if *dec.peek() == Tok::Eof {
            break;
        }
        if dec.eat_id(&["引", "import", "导入"]) {
            let dep = dec.exp_id()?;
            let ack = if dec.eat_s(Sym::LS) {
                let eff = dec.parse_eff(&[]).map_err(|e| {
                    if e.code == "E-ELAB-UNKNOWN-IDENT" {
                        GoalError::new(
                            "E-FW2-TAINT-DROP",
                            "import acknowledgment cannot mention effect variables",
                        )
                    } else {
                        e
                    }
                })?;
                if !eff.eff_vars.is_empty() {
                    return Err(GoalError::new(
                        "E-FW2-TAINT-DROP",
                        "import acknowledgment cannot mention effect variables",
                    ));
                }
                dec.exp_s(Sym::RS)?;
                Some(eff)
            } else {
                None
            };
            if !imports.iter().any(|(n, _)| n == &dep) {
                imports.push((dep, ack));
            }
            continue;
        }
        if dec.eat_id(&["reading", "读"]) {
            is_reading = true;
        } else {
            dec.bump();
        }
        let mut d = 0usize;
        while *dec.peek() != Tok::Eof {
            if d == 0
                && (*dec.peek() == Tok::S(Sym::Semi)
                    || *dec.peek() == Tok::S(Sym::Period)
                    || is_scan_decl_head(&dec, dec.pos))
            {
                break;
            }
            if d == 0 && matches!(dec.peek(), Tok::Id(w) if matches!(w.as_str(), "by" | "证" | "以证")) {
                let _ = dec.skip_body()?;
                break;
            }
            match dec.bump() {
                Tok::S(Sym::LP | Sym::LB | Sym::LS | Sym::DotLB | Sym::AtLB | Sym::LAngle) => {
                    d += 1;
                }
                Tok::S(Sym::RP | Sym::RB | Sym::RS | Sym::RAngle) => {
                    d = d.saturating_sub(1);
                }
                _ => {}
            }
        }
    }

    Ok(ParsedModule {
        toks: dec.toks,
        imports,
        is_reading,
    })
}

fn topo_order(
    entry: &str,
    parsed: &BTreeMap<String, ParsedModule>,
) -> Result<Vec<String>, GoalError> {
    let mut color: BTreeMap<String, u8> = BTreeMap::new();
    let mut order = Vec::new();
    let mut stack: Vec<(String, usize)> = Vec::new();
    color.insert(String::from(entry), 1);
    stack.push((String::from(entry), 0));
    while let Some((name, idx)) = stack.last().cloned() {
        let deps = &parsed[&name].imports;
        if idx < deps.len() {
            stack.last_mut().unwrap().1 += 1;
            let dep = deps[idx].0.clone();
            match color.get(&dep).copied().unwrap_or(0) {
                0 => {
                    color.insert(dep.clone(), 1);
                    stack.push((dep, 0));
                }
                1 => {
                    let start = stack.iter().position(|(n, _)| *n == dep).unwrap_or(0);
                    let mut path: Vec<String> =
                        stack[start..].iter().map(|(n, _)| n.clone()).collect();
                    path.push(dep);
                    return Err(GoalError::new(
                        "E-MODULE-CYCLE",
                        format!("引 import cycle: {}", path.join(" -> ")),
                    ));
                }
                _ => {}
            }
        } else {
            stack.pop();
            color.insert(name.clone(), 2);
            order.push(name);
        }
    }
    Ok(order)
}

pub fn encode_goal_graph(
    entry: &str,
    modules: &BTreeMap<String, String>,
) -> Result<Vec<u8>, GoalError> {
    encode_goal_graph_with_guitu(entry, modules, &[])
}

pub fn encode_goal_graph_with_guitu(
    entry: &str,
    modules: &BTreeMap<String, String>,
    guitu: &[GuituEntry],
) -> Result<Vec<u8>, GoalError> {
    for g in guitu {
        if !is_guitu_sym(&g.symbol)
            || g.register.is_empty()
            || g.role.is_empty()
            || g.dep_tier.is_empty()
        {
            return Err(GoalError::new("E-GUITU-MISSING", g.symbol.clone()));
        }
        if g.expr.is_empty() {
            return Err(GoalError::new("E-GUITU-UNANCHORED", g.symbol.clone()));
        }
        stub_eff(g)?;
    }

    // 1. Tokenize and scan the import closure of `entry`.
    let mut parsed: BTreeMap<String, ParsedModule> = BTreeMap::new();
    let mut work = vec![String::from(entry)];
    while let Some(name) = work.pop() {
        if parsed.contains_key(&name) {
            continue;
        }
        if parsed.len() >= MAX_MODULES {
            return Err(GoalError::new("E-LIMIT:MODULES", "module limit exceeded"));
        }
        let src = modules.get(&name).ok_or_else(|| {
            GoalError::new(
                "E-MODULE-UNKNOWN",
                format!("引 module '{}' not found in module map", name),
            )
        })?;
        let pm = scan_module_header(tokenize(src)?)?;
        for (dep, _) in &pm.imports {
            if !parsed.contains_key(dep) {
                work.push(dep.clone());
            }
        }
        parsed.insert(name, pm);
    }

    // 2. Topological order with cycle detection.
    let order = topo_order(entry, &parsed)?;

    // 3. Independently decode each module in topological order with running ConstId floor.
    let mut exports: BTreeMap<String, ModuleExports> = BTreeMap::new();
    let mut floor: ConstId = USER_ID_FLOOR;

    for name in &order {
        let pm = parsed.remove(name).ok_or_else(|| {
            GoalError::new(
                "E-MODULE-UNKNOWN",
                format!("引 module '{}' missing after topological sort", name),
            )
        })?;
        let is_entry = name == entry;
        let is_reading = pm.is_reading;
        let mut dec = new_dec(pm.toks, floor);
        let mut seen: BTreeSet<ConstId> = BTreeSet::new();
        let mut import_taint = TaintEffect::clean_s1();

        for (dep, ack_t) in &pm.imports {
            let ex = exports.get(dep).ok_or_else(|| {
                GoalError::new(
                    "E-MODULE-UNKNOWN",
                    format!("引 module '{}' not decoded", dep),
                )
            })?;
            let reading_import = ex.is_reading || ack_t.as_ref().is_some_and(|t| t.is_reading_u());
            if reading_import && !is_reading {
                return Err(GoalError::new(
                    "E-READ-IMPORT",
                    format!(
                        "[U] reading module '{}' imported into non-reading module '{}'",
                        dep, name
                    ),
                ));
            }
            if let Some(t) = ack_t {
                if ex.is_reading && !t.is_reading_u() {
                    return Err(GoalError::new(
                        "E-FW2-TAINT-DROP",
                        format!("引 {} acknowledges {:?}, lowering a [U] reading module", dep, t.stratum),
                    ));
                }
                if !t.is_reading_u() && !ex.taint.le_taint(t) {
                    return Err(GoalError::new(
                        "E-FW2-TAINT-DROP",
                        format!(
                            "引 {} acknowledges {:?} below the module's own taint {:?}",
                            dep, t, ex.taint
                        ),
                    ));
                }
                if !t.is_reading_u() {
                    import_taint = import_taint.join(t)?;
                }
            }
            if !ex.is_reading {
                import_taint = import_taint.join(&ex.taint)?;
            }

            for d in &ex.decls {
                let key = decl_key(d);
                if seen.insert(key) {
                    let mut kb = KernelBudget::default();
                    dec.env.add_decl(d.clone(), &mut kb)?;
                    dec.decls.push(d.clone());
                } else if let Some(prev) = dec.decls.iter().find(|p| decl_key(p) == key) {
                    if prev != d {
                        return Err(GoalError::new(
                            "E-ELAB-TYPE-MISMATCH",
                            format!("conflicting declaration #{} across imports of '{}'", key, name),
                        ));
                    }
                }
            }
            for (k, v) in &ex.names {
                dec.names.insert(k.clone(), *v);
            }
            for (k, v) in &ex.imps {
                dec.imps.insert(*k, *v);
            }
            for k in &ex.offers {
                dec.offers.insert(k.clone());
            }
            if is_reading {
                for k in &ex.readings {
                    dec.readings.insert(k.clone());
                }
            }
        }

        let root_opt = dec.compile_module(guitu, true, is_entry)?;
        floor = floor.max(dec.next_id);
        let taint = import_taint.join(&dec.own_taint)?;

        if is_entry {
            let root_id = root_opt.ok_or_else(|| {
                GoalError::new(
                    "E-CERT-ROOT-MISMATCH",
                    format!("entry module '{}' contains no theorem or definition root", entry),
                )
            })?;
            let pruned = prune_bundle_to_root(root_id, &dec.decls);
            return Ok(encode_dcert(
                &CertBundle {
                    root_id,
                    decls: pruned,
                },
                &mut dec.budget,
            )?);
        }

        exports.insert(
            name.clone(),
            ModuleExports {
                decls: dec.decls,
                names: dec.names,
                imps: dec.imps,
                offers: dec.offers,
                readings: if is_reading { dec.readings } else { BTreeSet::new() },
                taint,
                is_reading,
            },
        );
    }

    Err(GoalError::new(
        "E-CERT-ROOT-MISMATCH",
        "entry module was not decoded",
    ))
}
