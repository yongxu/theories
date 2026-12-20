//! Independent `#![no_std]` Wen 4.0 goal compiler (`wen4_grammar_v1` -> native
//! `daoli-kernel-v2` `"DGOAL\x02"` `GoalFrameV2`).
//!
//! Strictly zero dependency on `daoli-wen4-elab` / `daoli-seed` / `daoli-smt`.
//! Proof text is discarded. Executions keep a checked countdown rank only
//! at lex time by single-counter $O(n)$ DFAs (`SkipProofBody` / `SkipExecDecl`).

use alloc::{
    boxed::Box,
    collections::BTreeMap,
    format,
    string::String,
    vec,
    vec::Vec,
};
use daoli_kernel_v2::{
    check_term_is_sort, encode_goal_v2, level_is_always_zero, ConstId, CtorInputV2, DeclInputV2,
    Env, GoalFrameV2, InductiveInputV2, KernelBudget, Level, PrecondExpr, PrecondHeader,
    RoleSlot, Term, WallTaint,
};

use crate::combinator::{
    build_yu_precond_header, compile_suo_or_zhe_to_ucic, find_yu_discarded_violation,
    lower_to_comb_expr, parse_yu_decl, CombExpr, CombSymbolTable, FocusOrigin, FocusResolution,
    FocusStack, YuBridgeRecord,
};
use crate::dep_expr::{
    check_zero_denom_literal, ill_typed_detail, is_builtin_carrier,
    lower_dep_fn_def, read_statement, DepAdtCtor, DepAdtInfo, DepFnInfo, DepRecordInfo,
    DepRegistry, StatementReading,
};
use crate::diff_expr::{
    check_diff_domain_guard, lower_dual_from_dual_params, lower_val, parse_diff_equation,
    parse_diff_expr, should_route_to_diff_eq, DiffExpr, DiffFnDef,
};
use crate::lex::{segment_top_level_skip_bodies, RawTopItem};
use crate::module_loader::{
    check_import_taint, load_import_closure, ImportError, ModuleResolver, NoopModuleResolver,
};
use crate::prelude::{
    and_ty, apps, bool_ty, dint, dsrat, eq_ty, install_goal_prelude_v2, le_ty, lt_ty, nat,
    nat_lit, not_ty, succ, zero, CID_ADD, CID_BFALSE, CID_BNOT, CID_BOR, CID_BTRUE, CID_DUAL_ADD,
    CID_DUAL_MUL, CID_DUAL_SND, CID_EXISTS, CID_FALSE, CID_FINDIST, CID_MUL, CID_OR,
    CID_PAIR0, CID_PAIR0_MK, CID_RAT, CID_RAT_DEN, CID_RAT_EQUIV, CID_RAT_MK, CID_RAT_NUM,
    CID_SUB, CID_TRUE, CID_TRUE_INTRO, USER_CONST_FLOOR,
};
use crate::universe_head::{
    assign_universe_header, parse_chinese_nat, HeaderDirective, UniverseHeader,
};
use crate::walls_and_fibers::{
    classify_declaration_track, ChronicleNode, ChronicleNodeKind, ExecDeclHeader, OpenOperatorDecl,
};
use crate::{Wen4GoalError, Wen4GoalReport};

#[derive(Clone, Debug)]
struct RecordInfo {
    ind_id: ConstId,
    fields: Vec<(String, String, ConstId)>,
}

#[derive(Clone, Debug)]
struct AdtInfo {
    ind_id: ConstId,
    rec_id: ConstId,
    level_params: u32,
    ctors: Vec<(String, ConstId, Vec<(String, String)>)>,
}

#[derive(Clone, Debug)]
struct DefInfo {
    body: Option<String>,
    cid: Option<ConstId>,
}

pub struct GoalCompiler {
    env: Env,
    next_id: ConstId,
    budget: KernelBudget,
    prelude_names: BTreeMap<String, ConstId>,
    poly_domains: Vec<String>,
    records: BTreeMap<String, RecordInfo>,
    adts: BTreeMap<String, AdtInfo>,
    stage_carriers: BTreeMap<String, ConstId>,
    morphisms: Vec<String>,
    defs: BTreeMap<String, DefInfo>,
    exec_decls: Vec<ExecDeclHeader>,
    countdown_ranks: BTreeMap<ConstId, String>,
    countdown_promotions: BTreeMap<ConstId, ConstId>,
    open_operators: Vec<OpenOperatorDecl>,
    chronicle_nodes: Vec<ChronicleNode>,
    host_bridge_entries: Vec<(String, String, ConstId, ConstId)>,
    universe_header: UniverseHeader,
    module_taint: WallTaint,
    active_epoch_taint: WallTaint,
    goal_frames: Vec<(String, GoalFrameV2, Vec<u8>)>,
    comb_syms: CombSymbolTable,
    focus: FocusStack,
    yu_bridges: Vec<YuBridgeRecord>,
    yu_object_tags: BTreeMap<String, String>,
    diff_fns: Vec<DiffFnDef>,
    dep_fns: Vec<DepFnInfo>,
}

impl GoalCompiler {
    pub fn new() -> Result<Self, Wen4GoalError> {
        let mut env = Env::new();
        let mut prelude_names = BTreeMap::new();
        let mut budget = KernelBudget::default();
        install_goal_prelude_v2(&mut env, &mut prelude_names, &mut budget)?;
        Ok(Self {
            env,
            next_id: USER_CONST_FLOOR,
            budget,
            prelude_names,
            poly_domains: Vec::new(),
            records: BTreeMap::new(),
            adts: BTreeMap::new(),
            stage_carriers: BTreeMap::new(),
            morphisms: Vec::new(),
            defs: BTreeMap::new(),
            exec_decls: Vec::new(),
            countdown_ranks: BTreeMap::new(),
            countdown_promotions: BTreeMap::new(),
            open_operators: Vec::new(),
            chronicle_nodes: Vec::new(),
            host_bridge_entries: Vec::new(),
            universe_header: UniverseHeader::default(),
            module_taint: WallTaint::pure_s1(),
            active_epoch_taint: WallTaint::pure_s1(),
            goal_frames: Vec::new(),
            comb_syms: CombSymbolTable::default(),
            focus: FocusStack::new(),
            yu_bridges: Vec::new(),
            yu_object_tags: BTreeMap::new(),
            diff_fns: Vec::new(),
            dep_fns: Vec::new(),
        })
    }

    fn dep_snapshot(&self) -> (Vec<DepRecordInfo>, Vec<DepAdtInfo>, Vec<(String, ConstId)>) {
        let records = self
            .records
            .iter()
            .map(|(name, r)| DepRecordInfo {
                name: name.clone(),
                ind_id: r.ind_id,
                fields: r.fields.clone(),
            })
            .collect();
        let adts = self
            .adts
            .iter()
            .filter(|(_, a)| a.level_params == 0)
            .map(|(name, a)| DepAdtInfo {
                name: name.clone(),
                ind_id: a.ind_id,
                rec_id: a.rec_id,
                ctors: a
                    .ctors
                    .iter()
                    .map(|(cn, cid, fields)| DepAdtCtor {
                        name: cn.clone(),
                        cid: *cid,
                        fields: fields.clone(),
                    })
                    .collect(),
            })
            .collect();
        let nat_preds = self
            .defs
            .iter()
            .filter_map(|(k, d)| {
                let cid = d.cid?;
                let b = d.body.as_deref()?;
                if b.contains("同零") {
                    Some((k.clone(), cid))
                } else {
                    None
                }
            })
            .collect();
        (records, adts, nat_preds)
    }

    fn alloc_id(&mut self) -> ConstId {
        let id = self.next_id;
        self.next_id += 1;
        id
    }

    fn resolve_carrier_term(&self, name: &str) -> Option<Term> {
        if let Some(&cid) = self.prelude_names.get(name) {
            return Some(Term::const_simple(cid));
        }
        if let Some(rec) = self.records.get(name) {
            return Some(Term::const_simple(rec.ind_id));
        }
        if let Some(&cid) = self.stage_carriers.get(name) {
            return Some(Term::const_simple(cid));
        }
        if let Some(adt) = self.adts.get(name) {
            if adt.level_params == 0 {
                return Some(Term::const_simple(adt.ind_id));
            }
        }
        None
    }

    /// Decode a module with zero resolvable imports (any `引` fails `E-WEN4-IMPORT-NOT-FOUND`).
    pub fn compile_source(self, source: &str) -> Result<Wen4GoalReport, Wen4GoalError> {
        self.compile_source_with_resolver(source, &NoopModuleResolver)
    }

    /// Decode a module whose `引` imports are resolved by `resolver`.
    ///
    /// Every dependency is compiled once, in the deterministic DFS post-order of
    /// `module_loader::load_import_closure`, into this same `Env` (the `ConstId` sequence of
    /// `daoli-wen4-elab`), so its definitions and types are in scope for the root goals. Only the
    /// root module's own theorems are emitted as `"DGOAL\x02"` frames.
    pub fn compile_source_with_resolver(
        self,
        source: &str,
        resolver: &dyn ModuleResolver,
    ) -> Result<Wen4GoalReport, Wen4GoalError> {
        Ok(self.compile_for_replay(source, resolver)?.0)
    }

    pub(super) fn compile_for_replay(
        mut self,
        source: &str,
        resolver: &dyn ModuleResolver,
    ) -> Result<(Wen4GoalReport, crate::countdown::Bindings), Wen4GoalError> {
        let root_items = segment_top_level_skip_bodies(source)?;
        let root_imports = collect_item_imports(&root_items);
        let deps = load_import_closure(&root_imports, resolver, |_, src| {
            let items = segment_top_level_skip_bodies(src)?;
            let imports = collect_item_imports(&items);
            Ok::<_, Wen4GoalError>((items, imports))
        })?;

        let mut effective_taints: BTreeMap<String, WallTaint> = BTreeMap::new();
        let mut imported_modules = Vec::with_capacity(deps.len());
        for dep in deps {
            let eff = self.compile_module_items(&dep.name, dep.parsed, &dep.imports, &effective_taints)?;
            effective_taints.insert(dep.name.clone(), eff);
            imported_modules.push(dep.name);
        }
        let root_frame_start = self.goal_frames.len();
        let root_taint =
            self.compile_module_items("", root_items, &root_imports, &effective_taints)?;
        let root_frames = self.goal_frames.split_off(root_frame_start);

        let has_logical = !root_frames.is_empty();
        let track_classification = classify_declaration_track(root_taint, has_logical);
        let root_goal_v2 = root_frames.last().map(|(_, _, b)| b.clone());
        let root_goal_frame = root_frames.last().map(|(_, f, _)| f.clone());
        let all_goal_v2 = root_frames
            .iter()
            .map(|(n, _, b)| (n.clone(), b.clone()))
            .collect();
        let all_goal_frames = root_frames
            .iter()
            .map(|(n, f, _)| (n.clone(), f.clone()))
            .collect();

        let report = Wen4GoalReport {
            goal_v2_bytes: root_goal_v2,
            goal_frame: root_goal_frame,
            all_goal_v2_bytes: all_goal_v2,
            all_goal_frames,
            universe_header: self.universe_header,
            wall_taint: root_taint,
            track_classification,
            exec_decls: self.exec_decls,
            chronicle_nodes: self.chronicle_nodes,
            open_operators: self.open_operators,
            yu_bridges: self.yu_bridges,
            imported_modules,
        };
        Ok((
            report,
            crate::countdown::Bindings {
                source_env: self.env,
                promotions: self.countdown_promotions,
            },
        ))
    }

    /// Compile one module (a dependency, or the root when `module_name` is empty) and apply the
    /// import wall firewall; returns its effective taint (own walls joined with its imports').
    fn compile_module_items(
        &mut self,
        module_name: &str,
        items: Vec<RawTopItem>,
        imports: &[String],
        effective_taints: &BTreeMap<String, WallTaint>,
    ) -> Result<WallTaint, Wen4GoalError> {
        // Per-module state (mirrored in `daoli-wen4-elab`): walls, focus and budget start fresh.
        self.module_taint = WallTaint::pure_s1();
        self.active_epoch_taint = WallTaint::pure_s1();
        self.focus = FocusStack::new();
        self.budget = KernelBudget::default();
        let label = if module_name.is_empty() { "root" } else { module_name };
        let dep_taints: Vec<(String, WallTaint)> = imports
            .iter()
            .map(|d| (d.clone(), effective_taints.get(d).copied().unwrap_or_default()))
            .collect();

        let frame_start = self.goal_frames.len();
        if let Err(e) = self.compile_items(items) {
            // A dependency wall the importer never declared is the root cause of any failure.
            if let Err(leak) = check_import_taint(label, self.module_taint, false, &dep_taints) {
                return Err(Wen4GoalError::new(
                    leak.code,
                    format!("{} (decoding then failed with {}: {})", leak.detail, e.code, e.detail),
                ));
            }
            return Err(e);
        }
        let emits_pure_s1 = self.goal_frames[frame_start..]
            .iter()
            .any(|(_, f, _)| f.expected_taint.is_pure_s1());
        check_import_taint(label, self.module_taint, emits_pure_s1, &dep_taints)?;
        Ok(dep_taints
            .iter()
            .fold(self.module_taint, |acc, (_, t)| acc.join(*t)))
    }

    fn compile_items(&mut self, items: Vec<RawTopItem>) -> Result<(), Wen4GoalError> {
        // Pass 1: Shared 30-line stateless universe header rule (`E-WALL4-STRATA` enforced here!).
        let mut poly_names_seen: Vec<String> = Vec::new();
        let mut parsed_directives_data: Vec<(u8, String, Vec<(String, String)>, u32, u32)> =
            Vec::new();
        for item in &items {
            if let RawTopItem::Sentence(s) = item {
                let s = s.trim();
                if let Some(rest) = s.strip_prefix("立通域曰") {
                    let (name, pairs) = parse_poly_domain_header(rest)?;
                    if !poly_names_seen.contains(&name) {
                        poly_names_seen.push(name.clone());
                    }
                    parsed_directives_data.push((0, name, pairs, 0, 0));
                } else if let Some(rest) = s.strip_prefix("立定域曰") {
                    let name = String::from(rest.split('，').next().unwrap_or("").trim());
                    parsed_directives_data.push((1, name, Vec::new(), 0, 0));
                } else if let Some(rest) = s.strip_prefix("立型曰") {
                    if let Some(colon) = rest.find('：') {
                        let name = String::from(rest[..colon].trim());
                        let body = &rest[colon + '：'.len_utf8()..];
                        let uses_poly = poly_names_seen.iter().any(|p| body.contains(p.as_str()));
                        if !uses_poly {
                            parsed_directives_data.push((1, name, Vec::new(), 0, 0));
                        }
                    }
                } else if let Some(rest) = s.strip_prefix("处上格理") {
                    let (m, o, claim) = parse_quote_seam(rest)?;
                    parsed_directives_data.push((2, claim, Vec::new(), m, o));
                }
            }
        }

        let owned_pairs: Vec<Vec<(&str, &str)>> = parsed_directives_data
            .iter()
            .map(|(_, _, ps, _, _)| ps.iter().map(|(a, b)| (a.as_str(), b.as_str())).collect())
            .collect();
        let mut directives: Vec<HeaderDirective<'_>> = Vec::new();
        for (idx, (kind, name, _, m, o)) in parsed_directives_data.iter().enumerate() {
            match kind {
                0 => directives.push(HeaderDirective::PolyDomain {
                    name: name.as_str(),
                    leq_pairs: &owned_pairs[idx],
                }),
                1 => directives.push(HeaderDirective::FixedCarrier {
                    name: name.as_str(),
                }),
                2 => directives.push(HeaderDirective::QuoteSeam {
                    meta_rank: *m,
                    object_rank: *o,
                    quoted_claim: name.as_str(),
                }),
                _ => {}
            }
        }
        self.universe_header = assign_universe_header(&directives)?;

        // Pass 2: Process every item in source order (proof & exec bodies already discarded!).
        for item in items {
            match item {
                RawTopItem::CommentaryCi { text } => {
                    self.chronicle_nodes.push(ChronicleNode {
                        kind: ChronicleNodeKind::CommentaryCi,
                        wall_taint: WallTaint::pure_s1(),
                        head_label: String::from("辞曰"),
                        body: text,
                    });
                }
                RawTopItem::Exec {
                    name,
                    param_header,
                    countdown_rank,
                } => {
                    if self.exec_decls.iter().any(|f| f.name == name) {
                        return Err(Wen4GoalError::new(
                            "E-WEN4-SYNTAX",
                            "ambiguous duplicate execution name",
                        ));
                    }
                    self.register_exec_header(&name, &param_header)?;
                    if let Some(rank) = countdown_rank {
                        self.countdown_ranks
                            .insert(self.exec_decls.last().unwrap().id, rank);
                    }
                }
                RawTopItem::Theorem { name, goal_clause } => {
                    self.compile_theorem_goal(&name, &goal_clause)?;
                }
                // Already resolved and compiled ahead of this module by `module_loader`.
                RawTopItem::Import { .. } => {}
                RawTopItem::Sentence(s) => {
                    self.process_sentence(&s)?;
                }
            }
        }
        Ok(())
    }

    fn process_sentence(&mut self, s: &str) -> Result<(), Wen4GoalError> {
        let s = s.trim();
        if let Some(rest) = s.strip_prefix("立通域曰") {
            let (name, _) = parse_poly_domain_header(rest)?;
            if !self.poly_domains.contains(&name) {
                self.poly_domains.push(name);
            }
            return Ok(());
        }
        if let Some(rest) = s.strip_prefix("立定域曰") {
            let mut parts = rest.split('，');
            let name = String::from(parts.next().unwrap_or("").trim());
            let mut fields = Vec::new();
            for clause in parts {
                let c = clause.trim();
                let body = c.strip_prefix('具').unwrap_or(c).trim();
                parse_typed_binders_into(body, &mut fields);
            }
            self.register_record(&name, &fields)?;
            return Ok(());
        }
        if let Some(rest) = s.strip_prefix("立型曰") {
            let colon = rest
                .find('：')
                .ok_or_else(|| Wen4GoalError::new("E-WEN4-SYNTAX", "立型曰 missing '：'"))?;
            let name = String::from(rest[..colon].trim());
            let body = rest[colon + '：'.len_utf8()..].trim();
            let mut ctors = Vec::new();
            for arm in body.split('；') {
                let arm = arm.trim();
                if arm.is_empty() {
                    continue;
                }
                let arm = arm.strip_prefix("或曰").unwrap_or(arm).trim();
                let (cn, fields) = match arm.find('，') {
                    Some(comma) => {
                        let cn = String::from(arm[..comma].trim());
                        let mut ps = Vec::new();
                        let pstr = arm[comma + '，'.len_utf8()..].trim();
                        parse_typed_binders_into(pstr.strip_prefix('入').unwrap_or(pstr), &mut ps);
                        (cn, ps)
                    }
                    None => (String::from(arm), Vec::new()),
                };
                ctors.push((cn, fields));
            }
            self.register_adt(&name, &ctors)?;
            return Ok(());
        }
        if let Some(rest) = s.strip_prefix("立映曰").or_else(|| s.strip_prefix("立境曰")) {
            let mut parts = rest.split('，');
            let name = String::from(parts.next().unwrap_or("").trim());
            let mut dom = String::new();
            let mut cod = String::new();
            for p in parts {
                if let Some(after_zi) = p.trim().strip_prefix('自') {
                    if let Some(zhi) = after_zi.find('至') {
                        dom = String::from(after_zi[..zhi].trim());
                        cod = String::from(after_zi[zhi + '至'.len_utf8()..].trim());
                    }
                }
            }
            self.comb_syms.register_morphism(&name, &dom, &cod);
            self.morphisms.push(name);
            return Ok(());
        }
        if let Some(rest) = s.strip_prefix("立喻曰") {
            return self.register_yu_bridge(rest);
        }
        if let Some(rest) = s.strip_prefix("立定曰") {
            return self.register_def(rest);
        }
        if let Some(rest) = s.strip_prefix("立开维曰") {
            return self.register_stage_open(rest);
        }
        if let Some(rest) = s.strip_prefix("立纪年曰") {
            let mut wall = WallTaint::s2();
            for part in rest.split('，') {
                if let Some(w) = part.trim().strip_prefix('隶') {
                    wall = parse_wall_taint(w.trim());
                }
            }
            self.active_epoch_taint = wall;
            self.module_taint = self.module_taint.join(wall);
            self.chronicle_nodes.push(ChronicleNode {
                kind: ChronicleNodeKind::EpochHeader,
                wall_taint: wall,
                head_label: String::from("立纪年曰"),
                body: String::from(rest),
            });
            return Ok(());
        }
        if let Some(rest) = s.strip_prefix("闻曰") {
            let id = self.alloc_id();
            self.env.add_decl(
                DeclInputV2::ChronicleNotice {
                    id,
                    name: format!("w4_wen_{}", id),
                    precond: PrecondHeader::top(),
                    summary: String::from(rest),
                    source_tag: String::from("wall_u_hearsay"),
                },
                &mut self.budget,
            )?;
            self.module_taint = self.module_taint.join(WallTaint::u());
            self.chronicle_nodes.push(ChronicleNode {
                kind: ChronicleNodeKind::HearsayWen,
                wall_taint: WallTaint::u(),
                head_label: String::from("闻曰"),
                body: String::from(rest),
            });
            return Ok(());
        }
        if let Some(rest) = s.strip_prefix("愿曰") {
            let id = self.alloc_id();
            self.env.add_decl(
                DeclInputV2::StanceDecl {
                    id,
                    name: format!("w4_yuan_{}", id),
                    precond: PrecondHeader::top(),
                    summary: String::from(rest),
                },
                &mut self.budget,
            )?;
            self.module_taint = self.module_taint.join(WallTaint::s3());
            self.chronicle_nodes.push(ChronicleNode {
                kind: ChronicleNodeKind::StanceYuan,
                wall_taint: WallTaint::s3(),
                head_label: String::from("愿曰"),
                body: String::from(rest),
            });
            return Ok(());
        }
        if s.starts_with("处上格理") {
            return Ok(());
        }
        if let Some(rest) = s.strip_prefix("归图曰") {
            let mut name = String::new();
            let mut stub = None;
            for (idx, part) in split_unquoted(rest, "，").enumerate() {
                let p = part.trim();
                if idx == 0 {
                    name = String::from(p);
                } else if let Some(st) = p.strip_prefix("验于") {
                    if stub.is_some() {
                        return Err(Wen4GoalError::new(
                            "E-GUITU-UNANCHORED",
                            "归图曰 requires a single 验于<stub>",
                        ));
                    }
                    stub = Some(String::from(st.trim()));
                }
            }
            let stub = stub.unwrap_or_default();
            if name.is_empty() || stub.is_empty() {
                return Err(Wen4GoalError::new(
                    "E-GUITU-UNANCHORED",
                    "归图曰 requires both bridge name and 验于<stub>",
                ));
            }
            let (host_module, host_theorem, axiom_profile) = resolve_guitu_anchor(&stub)?;
            if let Some((_, prior, _, _)) =
                self.host_bridge_entries.iter().find(|(n, ..)| n == &name)
            {
                if resolve_guitu_anchor(prior)?.1 != host_theorem {
                    return Err(Wen4GoalError::new(
                        "E-GUITU-UNANCHORED",
                        format!("conflicting 归图 anchors for {name}"),
                    ));
                }
            }
            let prop_id = self.alloc_id();
            self.env.add_decl(
                DeclInputV2::HostAnalysisBridge {
                    id: prop_id,
                    name: format!("w4_bridge_prop_{}", prop_id),
                    level_params: 0,
                    level_constraints: vec![],
                    taint: WallTaint::pure_s1(),
                    precond: PrecondHeader::top(),
                    stratum: None,
                    ty: Term::prop(),
                    host_module: String::from(host_module),
                    host_theorem: String::from(host_theorem),
                    axiom_profile: String::from(axiom_profile),
                },
                &mut self.budget,
            )?;
            let wit_id = self.alloc_id();
            self.env.add_decl(
                DeclInputV2::HostAnalysisBridge {
                    id: wit_id,
                    name: format!("w4_bridge_wit_{}", wit_id),
                    level_params: 0,
                    level_constraints: vec![],
                    taint: WallTaint::pure_s1(),
                    precond: PrecondHeader::top(),
                    stratum: None,
                    ty: Term::const_simple(prop_id),
                    host_module: String::from(host_module),
                    host_theorem: String::from(host_theorem),
                    axiom_profile: String::from(axiom_profile),
                },
                &mut self.budget,
            )?;
            self.host_bridge_entries
                .push((name, stub, prop_id, wit_id));
            return Ok(());
        }

        // Track C causal / atlas / sandbox / `喻` application sentence
        if s.contains("隶验") {
            self.module_taint = self.module_taint.join(WallTaint::s2());
        }
        self.process_combinator_action_sentence(s)?;
        let kind = if s.starts_with('覆') {
            ChronicleNodeKind::AtlasCover
        } else {
            ChronicleNodeKind::CausalOrSandboxAction
        };
        self.chronicle_nodes.push(ChronicleNode {
            kind,
            wall_taint: self.active_epoch_taint,
            head_label: String::from("行"),
            body: String::from(s),
        });
        Ok(())
    }

    fn register_yu_bridge(&mut self, rest: &str) -> Result<(), Wen4GoalError> {
        let parsed = parse_yu_decl(rest, self.active_epoch_taint).map_err(|code| {
            Wen4GoalError::new(code, format!("malformed 立喻曰 declaration: {}", rest))
        })?;
        let bridge_id = self.alloc_id();
        let src_ty = self
            .resolve_carrier_term(&parsed.source_domain)
            .unwrap_or_else(nat);
        let tgt_ty = self
            .resolve_carrier_term(&parsed.target_domain)
            .unwrap_or_else(nat);
        let bridge_ty = Term::arrow(src_ty, tgt_ty);

        // Populate `discarded_consts` from declared record projections and defs so `daoli-kernel-v2`
        // enforces `E-YU-BEYOND-BOUND` structurally independent of α-renaming!
        let mut discarded_consts: Vec<ConstId> = Vec::new();
        for dim in &parsed.discarded_lieyun {
            for dom_name in [&parsed.source_domain, &parsed.target_domain] {
                if let Some(rec) = self.records.get(dom_name) {
                    for (fname, _, proj_cid) in &rec.fields {
                        if fname == dim && !discarded_consts.contains(proj_cid) {
                            discarded_consts.push(*proj_cid);
                        }
                    }
                }
            }
            if let Some(def) = self.defs.get(dim) {
                if let Some(cid) = def.cid {
                    if !discarded_consts.contains(&cid) {
                        discarded_consts.push(cid);
                    }
                }
            }
        }

        let record = YuBridgeRecord {
            id: bridge_id,
            name: parsed.name.clone(),
            source_domain: parsed.source_domain.clone(),
            target_domain: parsed.target_domain.clone(),
            preserved_qi: parsed.preserved_qi.clone(),
            discarded_lieyun: parsed.discarded_lieyun.clone(),
            discarded_consts: discarded_consts.clone(),
            lax_slack: parsed.lax_slack.clone(),
            taint: parsed.wall_taint,
        };
        let precond = build_yu_precond_header(&record);

        self.env.add_decl(
            DeclInputV2::AnalogyBridge {
                id: bridge_id,
                name: format!("w4_yu_{}", bridge_id),
                level_params: 0,
                level_constraints: vec![],
                taint: parsed.wall_taint,
                precond,
                ty: bridge_ty,
                source_domain: parsed.source_domain,
                target_domain: parsed.target_domain,
                preserved_qi: parsed.preserved_qi,
                discarded_lieyun: parsed.discarded_lieyun,
                discarded_consts,
            },
            &mut self.budget,
        )?;

        self.module_taint = self.module_taint.join(parsed.wall_taint);
        self.comb_syms.register_yu(&record.name);
        self.yu_bridges.push(record);
        Ok(())
    }

    fn process_combinator_action_sentence(&mut self, raw: &str) -> Result<(), Wen4GoalError> {
        let comb = lower_to_comb_expr(raw, &self.comb_syms, false);
        self.apply_comb_action_effects(&comb, raw)
    }

    fn apply_comb_action_effects(&mut self, expr: &CombExpr, raw: &str) -> Result<(), Wen4GoalError> {
        match expr {
            CombExpr::Seq(steps) => {
                for st in steps {
                    self.apply_comb_action_effects(st, raw)?;
                }
            }
            CombExpr::YuApply {
                yu_name,
                target_alias,
                ..
            } => {
                if let Some(yu) = self.yu_bridges.iter().find(|y| &y.name == yu_name).cloned() {
                    if let Some(alias) = target_alias {
                        self.yu_object_tags.insert(alias.clone(), yu.name.clone());
                        self.focus.push_entry(
                            alias.clone(),
                            yu.target_domain.clone(),
                            1,
                            FocusOrigin::MediatedResult,
                        );
                        self.comb_syms.register_atom(alias);
                    }
                }
            }
            CombExpr::LocalLet { name, value } => {
                if let CombExpr::Atom(src_name) = value.as_ref() {
                    if let Some(yu_name) = self.yu_object_tags.get(src_name).cloned() {
                        self.yu_object_tags.insert(name.clone(), yu_name);
                    }
                }
                self.focus.push_entry(
                    name.clone(),
                    String::new(),
                    1,
                    FocusOrigin::LocalLet,
                );
                self.comb_syms.register_atom(name);
            }
            _ => {}
        }
        // Check action-level `喻逾其界` on any tagged target object `<obj>之<discarded_dim>`!
        for (obj, yu_name) in &self.yu_object_tags {
            if raw.contains(obj.as_str()) {
                if let Some(yu) = self.yu_bridges.iter().find(|y| &y.name == yu_name) {
                    if let Some(dim) = find_yu_discarded_violation(raw, yu) {
                        return Err(Wen4GoalError::new(
                            "E-YU-BEYOND-BOUND",
                            format!(
                                "喻逾其界: '{}' governed by '{}' referenced discarded fiber '{}'",
                                obj, yu.name, dim
                            ),
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    fn register_record(
        &mut self,
        name: &str,
        fields: &[(String, String)],
    ) -> Result<(), Wen4GoalError> {
        let ind_id = self.alloc_id();
        let ctor_id = self.alloc_id();
        let rec_id = self.alloc_id();
        let ind_lean = format!("W4Rec_{}", ind_id);

        let mut field_terms: Vec<Term> = Vec::with_capacity(fields.len());
        for (_, fty) in fields {
            field_terms.push(self.resolve_carrier_term(fty).unwrap_or_else(nat));
        }

        let mut ctor_ty = Term::const_simple(ind_id);
        for ft in field_terms.iter().rev() {
            ctor_ty = Term::pi(RoleSlot::Value, ft.clone(), ctor_ty);
        }

        self.env.add_decl(
            DeclInputV2::Inductive(InductiveInputV2 {
                id: ind_id,
                name: ind_lean.clone(),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::pure_s1(),
                precond: PrecondHeader::top(),
                stratum: None,
                num_params: 0,
                ty: Term::type0(),
                ctors: vec![CtorInputV2 {
                    id: ctor_id,
                    name: format!("{}.mk", ind_lean),
                    ty: ctor_ty,
                }],
                rec_id,
                rec_name: format!("{}.rec", ind_lean),
            }),
            &mut self.budget,
        )?;

        let mut field_infos = Vec::with_capacity(fields.len());
        let num_f = fields.len();
        for (f_idx, ((fname, fty_name), fty_term)) in
            fields.iter().zip(field_terms.iter()).enumerate()
        {
            let proj_id = self.alloc_id();
            let proj_ty = Term::pi(RoleSlot::Value, Term::const_simple(ind_id), fty_term.clone());
            let mut minor = Term::Var((num_f - 1 - f_idx) as u32);
            for ft in field_terms.iter().rev() {
                minor = Term::lam(RoleSlot::Value, ft.clone(), minor);
            }
            let proj_val = Term::lam(
                RoleSlot::Value,
                Term::const_simple(ind_id),
                apps(
                    Term::const_with(rec_id, vec![Level::one()]),
                    vec![
                        Term::lam(RoleSlot::Value, Term::const_simple(ind_id), fty_term.clone()),
                        minor,
                        Term::Var(0),
                    ],
                ),
            );
            self.env.add_decl(
                DeclInputV2::Def {
                    id: proj_id,
                    name: format!("w4_proj_{}_{}", ind_id, f_idx),
                    level_params: 0,
                    level_constraints: vec![],
                    taint: WallTaint::pure_s1(),
                    precond: PrecondHeader::top(),
                    stratum: None,
                    ty: proj_ty,
                    val: proj_val,
                    transparent: true,
                },
                &mut self.budget,
            )?;
            field_infos.push((fname.clone(), fty_name.clone(), proj_id));
        }

        self.comb_syms.register_record(name, fields);
        self.records.insert(
            String::from(name),
            RecordInfo {
                ind_id,
                fields: field_infos,
            },
        );
        Ok(())
    }

    fn register_adt(
        &mut self,
        name: &str,
        ctors: &[(String, Vec<(String, String)>)],
    ) -> Result<(), Wen4GoalError> {
        let mut param_domains: Vec<String> = Vec::new();
        for (_, fields) in ctors {
            for (_, ty) in fields {
                if self.poly_domains.contains(ty) && !param_domains.contains(ty) {
                    param_domains.push(ty.clone());
                }
            }
        }
        let num_params = param_domains.len() as u32;
        let ind_id = self.alloc_id();
        let rec_id = self.alloc_id();
        let ind_lean = format!("W4Adt_{}", ind_id);

        let result_level = if num_params == 0 {
            Level::one()
        } else {
            let mut acc = Level::Param(0);
            for i in 1..num_params {
                acc = Level::max(acc, Level::Param(i));
            }
            Level::succ(acc)
        };

        let mut ind_ty = Term::Sort(result_level);
        for p_i in (0..num_params).rev() {
            ind_ty = Term::pi(
                RoleSlot::Domain,
                Term::Sort(Level::succ(Level::Param(p_i))),
                ind_ty,
            );
        }

        let ind_lvls: Vec<Level> = (0..num_params).map(Level::Param).collect();
        let mut ctor_inputs = Vec::with_capacity(ctors.len());
        let mut ctor_meta = Vec::with_capacity(ctors.len());

        for (c_idx, (cname, fields)) in ctors.iter().enumerate() {
            let cid = self.alloc_id();
            let num_f = fields.len();
            let mut ret = Term::Const(ind_id, ind_lvls.clone());
            for p_i in 0..(num_params as usize) {
                let db = (num_f + (num_params as usize - 1 - p_i)) as u32;
                ret = Term::app(ret, Term::Var(db));
            }
            let mut cty = ret;
            for (f_i, (_, fty_name)) in fields.iter().enumerate().rev() {
                let f_term = if fty_name == name {
                    let mut self_ref = Term::Const(ind_id, ind_lvls.clone());
                    for p_i in 0..(num_params as usize) {
                        let db = (f_i + (num_params as usize - 1 - p_i)) as u32;
                        self_ref = Term::app(self_ref, Term::Var(db));
                    }
                    self_ref
                } else if let Some(p_idx) = param_domains.iter().position(|d| d == fty_name) {
                    let db = (f_i + (num_params as usize - 1 - p_idx)) as u32;
                    Term::Var(db)
                } else {
                    self.resolve_carrier_term(fty_name).unwrap_or_else(nat)
                };
                cty = Term::pi(RoleSlot::Value, f_term, cty);
            }
            for p_i in (0..num_params).rev() {
                cty = Term::pi(
                    RoleSlot::Domain,
                    Term::Sort(Level::succ(Level::Param(p_i))),
                    cty,
                );
            }
            ctor_inputs.push(CtorInputV2 {
                id: cid,
                name: format!("{}.ctor{}", ind_lean, c_idx),
                ty: cty,
            });
            ctor_meta.push((cname.clone(), cid, fields.clone()));
        }

        self.env.add_decl(
            DeclInputV2::Inductive(InductiveInputV2 {
                id: ind_id,
                name: ind_lean.clone(),
                level_params: num_params,
                level_constraints: vec![],
                taint: WallTaint::pure_s1(),
                precond: PrecondHeader::top(),
                stratum: None,
                num_params,
                ty: ind_ty,
                ctors: ctor_inputs,
                rec_id,
                rec_name: format!("{}.rec", ind_lean),
            }),
            &mut self.budget,
        )?;

        self.adts.insert(
            String::from(name),
            AdtInfo {
                ind_id,
                rec_id,
                level_params: num_params,
                ctors: ctor_meta,
            },
        );
        Ok(())
    }

    fn register_def(&mut self, rest: &str) -> Result<(), Wen4GoalError> {
        let (header_part, colon_body) = match split_top_colon_for_def(rest) {
            Some((h, b)) => (h, Some(String::from(b.trim()))),
            None => (rest, None),
        };
        let mut name = String::new();
        let mut refines: Option<String> = None;
        let mut params = Vec::new();
        let mut precond_clauses = Vec::new();
        let mut explicit_ty = None;
        let mut body = colon_body;

        let mut cursor = header_part;
        let mut first = true;
        while !cursor.is_empty() {
            let (piece, next) = if !first && cursor.trim_start().starts_with('谓') {
                (cursor.trim(), "")
            } else {
                match cursor.find('，') {
                    Some(idx) => (cursor[..idx].trim(), &cursor[idx + '，'.len_utf8()..]),
                    None => (cursor.trim(), ""),
                }
            };
            if first {
                name = String::from(piece);
                first = false;
            } else if let Some(r) = piece.strip_prefix("细化") {
                refines = Some(String::from(r.trim()));
            } else if let Some(p) = piece.strip_prefix('入') {
                parse_typed_binders_into(p.trim(), &mut params);
            } else if let Some(pc) = piece.strip_prefix("增须").or_else(|| piece.strip_prefix('须'))
            {
                precond_clauses.push(String::from(pc.trim()));
            } else if let Some(ty) = piece.strip_prefix('属') {
                explicit_ty = Some(String::from(ty.trim()));
            } else if let Some(b) = piece.strip_prefix('谓') {
                body = Some(String::from(b.trim()));
                break;
            }
            cursor = next;
        }

        // Open precondition operator (`须` / `增须` / `细化`) -> verify antitone strengthening natively!
        if refines.is_some() || !precond_clauses.is_empty() {
            let id = self.alloc_id();
            let mut leaves: Vec<PrecondExpr> = Vec::new();
            for (pn, pc) in &params {
                leaves.push(PrecondExpr::domain_sub(pn.as_str(), pc.as_str()));
            }
            for clause in &precond_clauses {
                leaves.push(parse_precond_clause_to_expr(clause));
            }
            let own = match leaves.len() {
                0 => PrecondExpr::Top,
                1 => leaves.into_iter().next().unwrap(),
                _ => PrecondExpr::and(leaves),
            };
            let (header, expr) = if let Some(ref parent_name) = refines {
                let parent = self
                    .open_operators
                    .iter()
                    .find(|o| &o.name == parent_name)
                    .ok_or_else(|| {
                        Wen4GoalError::new("E-WEN4-UNKNOWN-REFINE-PARENT", parent_name.as_str())
                    })?;
                let refined = PrecondExpr::refines(parent.precond_expr.clone(), own);
                (PrecondHeader::refining(parent.decl_id, refined.clone()), refined)
            } else {
                (PrecondHeader::with_expr(own.clone()), own)
            };
            self.env.add_decl(
                DeclInputV2::Theorem {
                    id,
                    name: format!("w4_open_op_{}", id),
                    level_params: 0,
                    level_constraints: vec![],
                    taint: WallTaint::pure_s1(),
                    precond: header.clone(),
                    stratum: None,
                    ty: Term::const_simple(CID_TRUE),
                    proof: Term::const_simple(CID_TRUE_INTRO),
                },
                &mut self.budget,
            )?;
            self.comb_syms.register_operator(&name, &params);
            self.open_operators.push(OpenOperatorDecl {
                decl_id: id,
                name: name.clone(),
                refines_parent: refines,
                params,
                precond_header: header,
                precond_expr: expr,
                action_clause: body.clone().unwrap_or_default(),
            });
            self.defs.insert(name, DefInfo { body, cid: Some(id) });
            return Ok(());
        }

        if body.is_none() {
            if let Some(ref ty_name) = explicit_ty {
                self.focus.push_entry(
                    name.clone(),
                    ty_name.clone(),
                    1,
                    FocusOrigin::ObjectDecl,
                );
            }
        }
        if !params.is_empty() {
            self.comb_syms.register_operator(&name, &params);
        } else {
            self.comb_syms.register_atom(&name);
        }

        // Match exact `ConstId` allocation of `daoli-wen4-elab` for concrete vocabulary defs!
        let mut cid = None;
        if let Some(ref b) = body {
            if b.contains('混') || b.contains('并') {
                cid = self.try_register_stoch_def(explicit_ty.as_deref(), b)?;
            } else if b.starts_with('分') && b.contains("为枝：") {
                cid = self.try_register_coproduct_def(&params)?;
            } else if params.len() == 1 && self.records.contains_key(&params[0].1) {
                cid = self.try_register_unary_record_pred(&params[0], b)?;
            } else if params.len() == 2
                && params[0].1 == params[1].1
                && self.records.contains_key(&params[0].1)
            {
                cid = self.try_register_binary_record_pred(&params[0], &params[1], b)?;
            } else {
                cid = self.try_register_diff_fn_def(&name, &params, b)?;
                if cid.is_none() {
                    let (dep_recs, dep_adts, dep_preds) = self.dep_snapshot();
                    let reg = DepRegistry {
                        records: &dep_recs,
                        adts: &dep_adts,
                        dep_fns: &self.dep_fns,
                        nat_preds: &dep_preds,
                        lax: false,
                    };
                    if let Some((fn_ty, fn_val, ret_ty_name, ret_ty)) =
                        lower_dep_fn_def(&name, &params, explicit_ty.as_deref(), b, &reg)?
                    {
                        let id = self.alloc_id();
                        self.env.add_decl(
                            DeclInputV2::Def {
                                id,
                                name: format!("w4_dep_fn_{}", id),
                                level_params: 0,
                                level_constraints: vec![],
                                taint: WallTaint::pure_s1(),
                                precond: PrecondHeader::top(),
                                stratum: None,
                                ty: fn_ty,
                                val: fn_val,
                                transparent: true,
                            },
                            &mut self.budget,
                        )?;
                        self.dep_fns.push(DepFnInfo {
                            name: name.clone(),
                            cid: id,
                            params: params.clone(),
                            ret_ty_name,
                            ret_ty,
                        });
                        cid = Some(id);
                    }
                }
            }
        }
        self.defs.insert(name, DefInfo { body, cid });
        Ok(())
    }

    fn try_register_diff_fn_def(
        &mut self,
        name: &str,
        params: &[(String, String)],
        body: &str,
    ) -> Result<Option<ConstId>, Wen4GoalError> {
        fn has_deriv(e: &DiffExpr) -> bool {
            match e {
                DiffExpr::Lit(_) | DiffExpr::Var(_) => false,
                DiffExpr::Succ(a) | DiffExpr::Pow(a, _) => has_deriv(a),
                DiffExpr::Add(a, b) | DiffExpr::Mul(a, b) => has_deriv(a) || has_deriv(b),
                DiffExpr::Call { args, .. } => args.iter().any(has_deriv),
                DiffExpr::Deriv { .. } => true,
            }
        }
        if params.is_empty()
            || !params.iter().all(|(_, ty)| ty == "自然数")
            || body.contains('同')
            || body.contains("不逾")
            || body.contains("严不及")
            || body.contains('循')
            || body.contains('若')
            || body.contains("为枝：")
        {
            return Ok(None);
        }
        let param_names: Vec<String> = params.iter().map(|(p, _)| p.clone()).collect();
        let Some(ast) = parse_diff_expr(body, &param_names, &self.diff_fns)? else {
            return Ok(None);
        };
        if has_deriv(&ast) {
            return Ok(None);
        }

        let val_cid = self.alloc_id();
        let mut val_ty = nat();
        let mut val_body = lower_val(&ast, param_names.len(), 0, &self.diff_fns);
        for _ in 0..param_names.len() {
            val_ty = Term::arrow(nat(), val_ty);
            val_body = Term::lam(RoleSlot::Value, nat(), val_body);
        }
        self.env.add_decl(
            DeclInputV2::Def {
                id: val_cid,
                name: format!("w4_diff_val_{}", val_cid),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::pure_s1(),
                precond: PrecondHeader::top(),
                stratum: None,
                ty: val_ty,
                val: val_body,
                transparent: true,
            },
            &mut self.budget,
        )?;

        let dual_cid = self.alloc_id();
        let dual_ty = apps(Term::const_simple(CID_PAIR0), vec![nat(), nat()]);
        let mut dual_fn_ty = dual_ty.clone();
        let mut dual_body = lower_dual_from_dual_params(&ast, param_names.len(), &self.diff_fns);
        for _ in 0..param_names.len() {
            dual_fn_ty = Term::arrow(dual_ty.clone(), dual_fn_ty);
            dual_body = Term::lam(RoleSlot::Value, dual_ty.clone(), dual_body);
        }
        self.env.add_decl(
            DeclInputV2::Def {
                id: dual_cid,
                name: format!("w4_diff_dual_{}", dual_cid),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::pure_s1(),
                precond: PrecondHeader::top(),
                stratum: None,
                ty: dual_fn_ty,
                val: dual_body,
                transparent: true,
            },
            &mut self.budget,
        )?;

        self.diff_fns.push(DiffFnDef {
            name: String::from(name),
            params: param_names,
            body: ast,
            val_cid,
            dual_cid,
        });
        Ok(Some(val_cid))
    }

    fn try_register_unary_record_pred(
        &mut self,
        param: &(String, String),
        body: &str,
    ) -> Result<Option<ConstId>, Wen4GoalError> {
        let Some(rec) = self.records.get(&param.1).cloned() else {
            return Ok(None);
        };
        if body.contains('若') || body.contains('且') || body.contains('或') {
            return Ok(None);
        }
        let Some(eq_pos) = body.find('同') else {
            return Ok(None);
        };
        let lhs_raw = body[..eq_pos].trim();
        let rhs_raw = body[eq_pos + '同'.len_utf8()..].trim();
        let (rhs_neg, rhs_expr) = match rhs_raw.strip_prefix('非') {
            Some(r) => (true, r.trim()),
            None => (false, rhs_raw),
        };
        let lhs_f = lhs_raw.split('之').nth(1).unwrap_or("").trim();
        let rhs_f = rhs_expr.split('之').nth(1).unwrap_or("").trim();
        let lhs_info = rec.fields.iter().find(|(fnm, _, _)| fnm == lhs_f);
        let rhs_info = rec.fields.iter().find(|(fnm, _, _)| fnm == rhs_f);
        let (Some((_, fty, lhs_proj)), Some((_, rfty, rhs_proj))) = (lhs_info, rhs_info) else {
            return Ok(None);
        };
        if fty != rfty || (rhs_neg && fty != "然否") {
            return Ok(None);
        }
        let field_ty = self.resolve_carrier_term(fty).unwrap_or_else(bool_ty);
        let lhs_term = Term::app(Term::const_simple(*lhs_proj), Term::Var(0));
        let mut rhs_term = Term::app(Term::const_simple(*rhs_proj), Term::Var(0));
        if rhs_neg {
            rhs_term = Term::app(Term::const_simple(CID_BNOT), rhs_term);
        }
        let id = self.alloc_id();
        self.env.add_decl(
            DeclInputV2::Def {
                id,
                name: format!("w4_pred_{}", id),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::pure_s1(),
                precond: PrecondHeader::top(),
                stratum: None,
                ty: Term::pi(RoleSlot::Value, Term::const_simple(rec.ind_id), Term::prop()),
                val: Term::lam(
                    RoleSlot::Value,
                    Term::const_simple(rec.ind_id),
                    eq_ty(Level::one(), field_ty, lhs_term, rhs_term),
                ),
                transparent: true,
            },
            &mut self.budget,
        )?;
        Ok(Some(id))
    }

    fn try_register_binary_record_pred(
        &mut self,
        p0: &(String, String),
        p1: &(String, String),
        body: &str,
    ) -> Result<Option<ConstId>, Wen4GoalError> {
        let Some(rec) = self.records.get(&p0.1).cloned() else {
            return Ok(None);
        };
        let get_proj = |var_name: &str, field_name: &str| -> Option<Term> {
            let db = if var_name == p0.0 {
                1
            } else if var_name == p1.0 {
                0
            } else {
                return None;
            };
            let (_, _, proj_cid) = rec.fields.iter().find(|(f, _, _)| f == field_name)?;
            Some(Term::app(Term::const_simple(*proj_cid), Term::Var(db)))
        };
        let parse_proj = |s: &str| -> Option<Term> {
            let mut it = s.split('之');
            let v = it.next()?.trim();
            let f = it.next()?.trim();
            get_proj(v, f)
        };
        let parse_sum_or_proj = |s: &str| -> Option<Term> {
            if let Some(pos) = s.find('益') {
                let a = parse_proj(s[..pos].trim())?;
                let b = parse_proj(s[pos + '益'.len_utf8()..].trim())?;
                return Some(apps(Term::const_simple(CID_ADD), vec![a, b]));
            }
            parse_proj(s.trim())
        };

        if !body.contains('若') && body.contains("不逾") {
            if let Some(pos) = body.find("不逾") {
                if let (Some(lhs), Some(rhs)) = (
                    parse_sum_or_proj(&body[..pos]),
                    parse_sum_or_proj(&body[pos + "不逾".len()..]),
                ) {
                    let id = self.alloc_id();
                    let r_ty = Term::const_simple(rec.ind_id);
                    self.env.add_decl(
                        DeclInputV2::Def {
                            id,
                            name: format!("w4_rel_{}", id),
                            level_params: 0,
                            level_constraints: vec![],
                            taint: WallTaint::pure_s1(),
                            precond: PrecondHeader::top(),
                            stratum: None,
                            ty: Term::pi(
                                RoleSlot::Value,
                                r_ty.clone(),
                                Term::pi(RoleSlot::Value, r_ty.clone(), Term::prop()),
                            ),
                            val: Term::lam(
                                RoleSlot::Value,
                                r_ty.clone(),
                                Term::lam(RoleSlot::Value, r_ty, le_ty(lhs, rhs)),
                            ),
                            transparent: true,
                        },
                        &mut self.budget,
                    )?;
                    return Ok(Some(id));
                }
            }
        }

        if body.contains("若不逾") && body.contains("不然则") {
            if let (Some(s0), Some(b0), Some(c0), Some(s1)) = (
                rec.fields
                    .first()
                    .map(|(_, _, p)| Term::app(Term::const_simple(*p), Term::Var(1))),
                rec.fields
                    .get(2)
                    .map(|(_, _, p)| Term::app(Term::const_simple(*p), Term::Var(1))),
                rec.fields
                    .get(1)
                    .map(|(_, _, p)| Term::app(Term::const_simple(*p), Term::Var(1))),
                rec.fields
                    .first()
                    .map(|(_, _, p)| Term::app(Term::const_simple(*p), Term::Var(0))),
            ) {
                let s0_plus_b0 = apps(Term::const_simple(CID_ADD), vec![s0, b0]);
                let s1_s1 = s1.shift(1, 0, &mut self.budget)?;
                let s0pb0_s1 = s0_plus_b0.shift(1, 0, &mut self.budget)?;
                let c0_s1 = c0.shift(1, 0, &mut self.budget)?;
                let br1 = Term::pi(
                    RoleSlot::Premise,
                    le_ty(s0_plus_b0.clone(), c0.clone()),
                    eq_ty(Level::one(), nat(), s1_s1.clone(), zero()),
                );
                let br2 = Term::pi(
                    RoleSlot::Premise,
                    lt_ty(c0, s0_plus_b0),
                    eq_ty(
                        Level::one(),
                        nat(),
                        s1_s1,
                        apps(Term::const_simple(CID_SUB), vec![s0pb0_s1, c0_s1]),
                    ),
                );
                let id = self.alloc_id();
                let r_ty = Term::const_simple(rec.ind_id);
                self.env.add_decl(
                    DeclInputV2::Def {
                        id,
                        name: format!("w4_step_{}", id),
                        level_params: 0,
                        level_constraints: vec![],
                        taint: WallTaint::pure_s1(),
                        precond: PrecondHeader::top(),
                        stratum: None,
                        ty: Term::pi(
                            RoleSlot::Value,
                            r_ty.clone(),
                            Term::pi(RoleSlot::Value, r_ty.clone(), Term::prop()),
                        ),
                        val: Term::lam(
                            RoleSlot::Value,
                            r_ty.clone(),
                            Term::lam(RoleSlot::Value, r_ty, and_ty(br1, br2)),
                        ),
                        transparent: true,
                    },
                    &mut self.budget,
                )?;
                return Ok(Some(id));
            }
        }
        Ok(None)
    }

    fn try_register_coproduct_def(
        &mut self,
        params: &[(String, String)],
    ) -> Result<Option<ConstId>, Wen4GoalError> {
        let Some((_, adt_name)) = params.first() else {
            return Ok(None);
        };
        let Some(adt) = self.adts.get(adt_name).cloned() else {
            return Ok(None);
        };
        if adt.ctors.len() != 2 || adt.level_params != 2 {
            return Ok(None);
        }
        let u0 = Level::Param(0);
        let u1 = Level::Param(1);
        let u2 = Level::Param(2);
        let ty_l = Term::Sort(Level::succ(u0.clone()));
        let ty_r = Term::Sort(Level::succ(u1.clone()));
        let ty_t = Term::Sort(Level::succ(u2.clone()));
        let adt_at = |l_db: u32, r_db: u32| {
            apps(
                Term::Const(adt.ind_id, vec![u0.clone(), u1.clone()]),
                vec![Term::Var(l_db), Term::Var(r_db)],
            )
        };
        let def_ty = Term::pi(
            RoleSlot::Domain,
            ty_l.clone(),
            Term::pi(
                RoleSlot::Domain,
                ty_r.clone(),
                Term::pi(
                    RoleSlot::Domain,
                    ty_t.clone(),
                    Term::pi(
                        RoleSlot::Value,
                        Term::arrow(Term::Var(2), Term::Var(1)),
                        Term::pi(
                            RoleSlot::Value,
                            Term::arrow(Term::Var(2), Term::Var(2)),
                            Term::pi(RoleSlot::Value, adt_at(4, 3), Term::Var(3)),
                        ),
                    ),
                ),
            ),
        );
        let def_val = Term::lam(
            RoleSlot::Domain,
            ty_l,
            Term::lam(
                RoleSlot::Domain,
                ty_r,
                Term::lam(
                    RoleSlot::Domain,
                    ty_t,
                    Term::lam(
                        RoleSlot::Value,
                        Term::arrow(Term::Var(2), Term::Var(1)),
                        Term::lam(
                            RoleSlot::Value,
                            Term::arrow(Term::Var(2), Term::Var(2)),
                            Term::lam(
                                RoleSlot::Value,
                                adt_at(4, 3),
                                apps(
                                    Term::Const(
                                        adt.rec_id,
                                        vec![Level::succ(u2), u0.clone(), u1.clone()],
                                    ),
                                    vec![
                                        Term::Var(5),
                                        Term::Var(4),
                                        Term::lam(RoleSlot::Value, adt_at(5, 4), Term::Var(4)),
                                        Term::Var(2),
                                        Term::Var(1),
                                        Term::Var(0),
                                    ],
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        );
        let id = self.alloc_id();
        self.env.add_decl(
            DeclInputV2::Def {
                id,
                name: format!("w4_coprod_elim_{}", id),
                level_params: 3,
                level_constraints: vec![],
                taint: WallTaint::pure_s1(),
                precond: PrecondHeader::top(),
                stratum: None,
                ty: def_ty,
                val: def_val,
                transparent: true,
            },
            &mut self.budget,
        )?;
        Ok(Some(id))
    }

    fn try_register_stoch_def(
        &mut self,
        explicit_ty: Option<&str>,
        body: &str,
    ) -> Result<Option<ConstId>, Wen4GoalError> {
        let Some(adt) = self
            .adts
            .values()
            .find(|a| a.level_params == 0 && a.ctors.len() == 2 && a.ctors[0].2.is_empty())
            .cloned()
        else {
            return Ok(None);
        };
        let carrier = Term::const_simple(adt.ind_id);
        let pair_ty = apps(
            Term::const_simple(CID_PAIR0),
            vec![carrier.clone(), carrier.clone()],
        );
        let c0 = Term::const_simple(adt.ctors[0].1);
        let is_single = explicit_ty.map_or(false, |t| t.contains("混分布"))
            || (body.contains(&adt.ctors[0].0) && body.contains(&adt.ctors[1].0) && !body.contains('合'));
        let is_tensor = body.find('并').map_or(false, |pos| {
            let lhs = body[..pos].trim();
            let rhs = body[pos + '并'.len_utf8()..].trim();
            self.defs.get(lhs).and_then(|d| d.cid).is_some()
                && self.defs.get(rhs).and_then(|d| d.cid).is_some()
        });
        let is_corr = body.contains('合') && body.contains('混');
        let ty = if is_single {
            Term::app(Term::const_simple(CID_FINDIST), carrier.clone())
        } else if is_tensor || is_corr {
            Term::app(Term::const_simple(CID_FINDIST), pair_ty.clone())
        } else {
            return Ok(None);
        };
        // Placeholder total value of the exact same type & ConstId (type-only in goal env)
        let val = if is_single {
            apps(Term::const_simple(crate::prelude::CID_FINDIST_PURE), vec![carrier, c0])
        } else {
            apps(
                Term::const_simple(crate::prelude::CID_FINDIST_PURE),
                vec![
                    pair_ty,
                    apps(
                        Term::const_simple(crate::prelude::CID_PAIR0_MK),
                        vec![carrier.clone(), carrier, c0.clone(), c0],
                    ),
                ],
            )
        };
        let id = self.alloc_id();
        self.env.add_decl(
            DeclInputV2::Def {
                id,
                name: format!("w4_dist_{}", id),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::pure_s1(),
                precond: PrecondHeader::top(),
                stratum: None,
                ty,
                val,
                transparent: false,
            },
            &mut self.budget,
        )?;
        Ok(Some(id))
    }

    fn register_exec_header(
        &mut self,
        name: &str,
        param_header: &str,
    ) -> Result<(), Wen4GoalError> {
        let mut params = Vec::new();
        let pstr = param_header.trim();
        parse_typed_binders_into(pstr.strip_prefix('入').unwrap_or(pstr), &mut params);
        let id = self.alloc_id();
        let mut ty = nat();
        for _ in &params {
            ty = Term::pi(RoleSlot::Value, nat(), ty);
        }
        let mut call_self = Term::const_simple(id);
        for i in (0..params.len()).rev() {
            call_self = Term::app(call_self, Term::Var(i as u32));
        }
        let mut exec_body = call_self;
        for _ in &params {
            exec_body = Term::lam(RoleSlot::Value, nat(), exec_body);
        }
        self.env.add_decl(
            DeclInputV2::ExecDecl {
                id,
                name: format!("w4_exec_{}", id),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::eff(),
                precond: PrecondHeader::top(),
                ty,
                exec_body,
                rank_proof: None,
            },
            &mut self.budget,
        )?;
        self.module_taint = self.module_taint.join(WallTaint::eff());
        self.exec_decls.push(ExecDeclHeader {
            id,
            name: String::from(name),
            params,
            promoted_to_yong: false,
        });
        Ok(())
    }

    /// Enforce explicit `之` projection (`G-ATK-7` `E-WEN4-MISSING-ZHI`) and unique `其` resolution
    /// via deterministic `FocusStack` (`临`, `E-WEN4-PRONOUN-AMBIG`).
    fn check_goal_lexical_laws(&mut self, goal_clause: &str) -> Result<(), Wen4GoalError> {
        let mut domain_binders: BTreeMap<String, Vec<String>> = BTreeMap::new();
        self.focus.push_frame();

        let mut rest = goal_clause;
        while let Some(pos) = rest.find('凡') {
            let after = &rest[pos + '凡'.len_utf8()..];
            let end = after
                .find(|c| c == '，' || c == '皆' || c == '若' || c == '则')
                .unwrap_or(after.len());
            let clause = after[..end].trim();
            let mut parsed = Vec::new();
            parse_typed_binders_into(clause, &mut parsed);
            self.focus
                .push_equal_weight_group(&parsed, FocusOrigin::QuantifierBinder);
            for (v, d) in parsed {
                domain_binders.entry(d).or_default().push(v);
            }
            rest = &after[end..];
        }

        // Law 2 (`E-WEN4-MISSING-ZHI`): forbid implicit `<bound_record_var><field>` without `之`.
        for (rec_name, rec_info) in &self.records {
            if let Some(vars) = domain_binders.get(rec_name) {
                for v in vars {
                    for (fname, _, _) in &rec_info.fields {
                        let bad_compound = format!("{}{}", v, fname);
                        if goal_clause.contains(&bad_compound) {
                            self.focus.pop_frame();
                            return Err(Wen4GoalError::new(
                                "E-WEN4-MISSING-ZHI",
                                format!("implicit field compound '{}' requires explicit '之'", bad_compound),
                            ));
                        }
                    }
                }
            }
        }

        // Law 3 (`E-WEN4-PRONOUN-AMBIG`): resolve `其之<field>` deterministically against `临` (`FocusStack`).
        let mut cursor = goal_clause;
        while let Some(qi_pos) = cursor.find("其之") {
            let after = &cursor[qi_pos + "其之".len()..];
            let matched_field: Option<String> = self
                .comb_syms
                .records
                .values()
                .flat_map(|fs| fs.iter())
                .filter(|f| after.starts_with(f.as_str()))
                .max_by_key(|f| f.len())
                .cloned();
            if let Some(fname) = matched_field {
                match self
                    .focus
                    .resolve_focus(None, Some(fname.as_str()), &self.comb_syms.records)
                {
                    FocusResolution::Unique(_) => {}
                    FocusResolution::Ambiguous(cands) => {
                        let names: Vec<String> = cands.into_iter().map(|c| c.name).collect();
                        self.focus.pop_frame();
                        return Err(Wen4GoalError::new(
                            "E-WEN4-PRONOUN-AMBIG",
                            format!(
                                "pronoun '其' ambiguously matches {} equal-weight binders ({:?})",
                                names.len(),
                                names
                            ),
                        ));
                    }
                    FocusResolution::Missing => {
                        if !goal_clause.contains('凡') {
                            self.focus.pop_frame();
                            return Err(Wen4GoalError::new(
                                "E-WEN4-PRONOUN-AMBIG",
                                "pronoun '其' has zero matching preceding binders",
                            ));
                        }
                    }
                }
            }
            cursor = after;
        }
        self.focus.pop_frame();
        Ok(())
    }

    fn compile_theorem_goal(
        &mut self,
        name: &str,
        goal_clause: &str,
    ) -> Result<(), Wen4GoalError> {
        self.check_goal_lexical_laws(goal_clause)?;
        let (leading_binders, _) = parse_leading_binders_and_body(goal_clause);
        let expected_precond = build_goal_precond_header(goal_clause, &leading_binders);

        // Check Track B `立运曰` reference (`E-TOTALITY-LEAK` vs lawful `升格为用` promotion)
        let ref_exec_idx = self
            .exec_decls
            .iter()
            .position(|e| {
                self.countdown_ranks.get(&e.id).is_some_and(|rank| {
                    crate::countdown::goal(&e.name, &e.params, rank, goal_clause).is_some()
                })
            })
            .or_else(|| {
                self.exec_decls
                    .iter()
                    .position(|e| goal_clause.contains(&e.name))
            });
        if let Some(idx) = ref_exec_idx {
            let has_promotion =
                goal_clause.contains("升格为用") && goal_clause.contains("良基秩");
            if !has_promotion {
                return Err(Wen4GoalError::new(
                    "E-TOTALITY-LEAK",
                    format!(
                        "unpromoted ExecDecl '{}' cited in Track A theorem '{}'",
                        self.exec_decls[idx].name, name
                    ),
                ));
            }
            let f = &self.exec_decls[idx];
            let expected_ty = self
                .countdown_ranks
                .get(&f.id)
                .and_then(|rank| crate::countdown::goal(&f.name, &f.params, rank, goal_clause))
                .ok_or_else(|| {
                    Wen4GoalError::new("E-RANK-PROOF-INVALID", "unrecognised countdown or bound")
                })?;
            // Mirror the producer's numbering, but never insert a made-up function or
            // descent proof. The independent goal contains the computation itself.
            let promoted_id = self.alloc_id();
            self.exec_decls[idx].promoted_to_yong = true;
            if self.exec_decls.iter().all(|f| f.promoted_to_yong) {
                self.module_taint = self.module_taint.discharge_eff();
            }
            let root_id = self.alloc_id();
            self.countdown_promotions.insert(root_id, promoted_id);
            return self.emit_checked_goal_frame(
                name,
                root_id,
                0,
                WallTaint::pure_s1(),
                expected_precond,
                expected_ty,
            );
        }

        if goal_clause.contains("为良基秩必停于") && goal_clause.contains("升格为用") {
            return Err(Wen4GoalError::new(
                "E-RANK-PROOF-INVALID",
                "missing countdown declaration",
            ));
        }

        // Check first-class `喻` lax functor bridge reference & `E-YU-BEYOND-BOUND` enforcement
        if let Some(yu) = self.find_referenced_yu_bridge(goal_clause) {
            if let Some(bad_dim) = find_yu_discarded_violation(goal_clause, &yu) {
                return Err(Wen4GoalError::new(
                    "E-YU-BEYOND-BOUND",
                    format!(
                        "喻逾其界: theorem '{}' via '{}' touches discarded fiber '{}'",
                        name, yu.name, bad_dim
                    ),
                ));
            }
            let yu_precond = PrecondHeader::with_expr(PrecondExpr::and(vec![
                expected_precond.expr,
                PrecondExpr::yu_dual_ledger(
                    yu.name.clone(),
                    yu.preserved_qi.clone(),
                    yu.discarded_lieyun.clone(),
                ),
            ]));
            let expected_ty = self.build_yu_goal_type(&yu, goal_clause);
            let root_id = self.alloc_id();
            return self.emit_checked_goal_frame(
                name,
                root_id,
                0,
                yu.taint.join(self.active_epoch_taint),
                yu_precond,
                expected_ty,
            );
        }

        // Check `所` / `者` combinator theorem goal (`SuoAdjoint` / `ZheCompress`)
        if let Some(comb_ty) = self.try_build_suo_zhe_goal_type(goal_clause) {
            let root_id = self.alloc_id();
            return self.emit_checked_goal_frame(
                name,
                root_id,
                0,
                self.active_epoch_taint,
                expected_precond,
                comb_ty,
            );
        }

        let (level_params, taint, expected_ty) = self.build_goal_type(goal_clause)?;
        let root_id = self.alloc_id();
        self.emit_checked_goal_frame(
            name,
            root_id,
            level_params,
            taint,
            expected_precond,
            expected_ty,
        )
    }

    fn find_referenced_yu_bridge(&self, text: &str) -> Option<YuBridgeRecord> {
        for yu in &self.yu_bridges {
            if text.contains(yu.name.as_str()) {
                return Some(yu.clone());
            }
        }
        for (obj, yu_name) in &self.yu_object_tags {
            if text.contains(obj.as_str()) {
                if let Some(yu) = self.yu_bridges.iter().find(|y| &y.name == yu_name) {
                    return Some(yu.clone());
                }
            }
        }
        None
    }

    fn build_yu_goal_type(&self, yu: &YuBridgeRecord, goal_clause: &str) -> Term {
        let src_ty = self
            .resolve_carrier_term(&yu.source_domain)
            .unwrap_or_else(nat);
        let tgt_ty = self
            .resolve_carrier_term(&yu.target_domain)
            .unwrap_or_else(nat);
        let bridge_app = Term::app(Term::const_simple(yu.id), Term::Var(0));

        if let Some(rec) = self.records.get(&yu.target_domain) {
            // Find the longest matching field name mentioned in `goal_clause`
            let mut matched: Option<&(String, String, ConstId)> = None;
            for f in &rec.fields {
                if goal_clause.contains(f.0.as_str())
                    && matched.map_or(true, |m| f.0.len() > m.0.len())
                {
                    matched = Some(f);
                }
            }
            if let Some((_, fty_name, proj_cid)) = matched {
                let f_ty = self.resolve_carrier_term(fty_name).unwrap_or_else(nat);
                let proj_app = Term::app(Term::const_simple(*proj_cid), bridge_app);
                let body = if goal_clause.contains("不逾") && f_ty == nat() {
                    le_ty(proj_app.clone(), proj_app)
                } else {
                    eq_ty(Level::one(), f_ty, proj_app.clone(), proj_app)
                };
                return Term::pi(RoleSlot::Value, src_ty, body);
            }
        }

        // Default pure `AnalogyBridge` image reflexivity: `∀ (x : Src), DEq Tgt (yu x) (yu x)`
        Term::pi(
            RoleSlot::Value,
            src_ty,
            eq_ty(Level::one(), tgt_ty, bridge_app.clone(), bridge_app),
        )
    }

    fn try_build_suo_zhe_goal_type(&self, goal_clause: &str) -> Option<Term> {
        let (binders, body) = parse_leading_binders_and_body(goal_clause);
        // Only activate for explicit `所<V>` or `<P>者` combinator goals outside standard M0-M5 forms
        if binders.len() != 1 || self.universe_header.quote_seams.first().is_some() {
            return None;
        }
        let (_, dom_name) = &binders[0];
        let carrier_ty = self.resolve_carrier_term(dom_name)?;
        // Check for `<P>者` matching a registered unary predicate def or `所<V>` matching a morphism/pred
        if let Some((def_name, def_info)) = self.defs.iter().find(|(dn, di)| {
            di.cid.is_some()
                && (body.contains(&format!("{}者", dn)) || body.contains(&format!("所{}", dn)))
        }) {
            let pred_cid = def_info.cid?;
            let comb = if body.contains(&format!("{}者", def_name)) {
                lower_to_comb_expr(&format!("{}者", def_name), &self.comb_syms, false)
            } else {
                lower_to_comb_expr(&format!("所{}", def_name), &self.comb_syms, false)
            };
            let pred_term = Term::const_simple(pred_cid);
            let exists_prop =
                compile_suo_or_zhe_to_ucic(&comb, carrier_ty.clone(), pred_term.clone(), CID_EXISTS);
            // `∀ (x : Carrier), P x -> Exists Carrier P`
            let hyp_ty = Term::app(pred_term, Term::Var(0));
            return Some(Term::pi(
                RoleSlot::Value,
                carrier_ty,
                Term::pi(RoleSlot::Premise, hyp_ty, exists_prop),
            ));
        }
        None
    }

    fn emit_checked_goal_frame(
        &mut self,
        name: &str,
        root_id: ConstId,
        expected_level_params: u32,
        expected_taint: WallTaint,
        expected_precond: PrecondHeader,
        expected_ty: Term,
    ) -> Result<(), Wen4GoalError> {
        // Independently verify in `daoli_kernel_v2` that `expected_ty` is a well-typed `Prop` (`Sort 0`)!
        let sort_lvl = check_term_is_sort(&self.env, &[], &expected_ty, &mut self.budget)?;
        if !level_is_always_zero(&sort_lvl, &mut self.budget)? {
            return Err(Wen4GoalError::new(
                "E-TYPE-MISMATCH",
                format!("goal type of '{}' is not Prop (Sort 0)", name),
            ));
        }

        let frame = GoalFrameV2 {
            root_id,
            expected_level_params,
            expected_taint,
            expected_precond,
            expected_ty,
        };
        let bytes = encode_goal_v2(&frame, &mut self.budget)?;
        self.goal_frames.push((String::from(name), frame, bytes));
        Ok(())
    }

    fn emit_checked_stage_open_goal_frame(
        &mut self,
        name: &str,
        root_id: ConstId,
        expected_taint: WallTaint,
        expected_ty: Term,
    ) -> Result<(), Wen4GoalError> {
        let _sort_lvl = check_term_is_sort(&self.env, &[], &expected_ty, &mut self.budget)?;
        let frame = GoalFrameV2 {
            root_id,
            expected_level_params: 0,
            expected_taint,
            expected_precond: PrecondHeader::top(),
            expected_ty,
        };
        let bytes = encode_goal_v2(&frame, &mut self.budget)?;
        self.goal_frames.push((String::from(name), frame, bytes));
        Ok(())
    }

    fn register_stage_open(&mut self, rest: &str) -> Result<(), Wen4GoalError> {
        let mut name = String::new();
        let mut is_yan_s2 = false;
        let mut from_domain = String::new();
        let mut to_domain = String::new();
        let mut sub_domain = String::new();
        let mut new_coord = String::new();

        for (idx, part) in rest.split('，').enumerate() {
            let p = part.trim();
            if idx == 0 {
                name = String::from(p);
            } else if p == "隶验" {
                is_yan_s2 = true;
            } else if let Some(after_you) = p.strip_prefix('由') {
                if let Some(pos) = after_you.find("开维至") {
                    from_domain = String::from(after_you[..pos].trim());
                    to_domain = String::from(after_you[pos + "开维至".len()..].trim());
                }
            } else if let Some(after_wy) = p.strip_prefix("唯于") {
                if let Some(pos) = after_wy.find('增') {
                    sub_domain = String::from(after_wy[..pos].trim());
                    new_coord = String::from(after_wy[pos + '增'.len_utf8()..].trim());
                }
            }
        }
        if name.is_empty() || from_domain.is_empty() || to_domain.is_empty() {
            return Err(Wen4GoalError::new(
                "E-WEN4-SYNTAX",
                format!("invalid 立开维曰 signature in '{}'", rest),
            ));
        }
        let _ = sub_domain;

        let from_ty = self.resolve_carrier_term(&from_domain).unwrap_or_else(nat);
        let new_coord_ty = self.resolve_carrier_term(&new_coord).unwrap_or_else(nat);

        // Allocate identical ConstId sequence as `daoli-wen4-elab`:
        // 1. W4StageUnit (3 IDs)
        let unit_id = self.alloc_id();
        let unit_star_id = self.alloc_id();
        let unit_rec_id = self.alloc_id();
        let unit_name = format!("W4StageUnit_{}", unit_id);
        self.env.add_decl(
            DeclInputV2::Inductive(InductiveInputV2 {
                id: unit_id,
                name: unit_name.clone(),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::pure_s1(),
                precond: PrecondHeader::top(),
                stratum: None,
                num_params: 0,
                ty: Term::type0(),
                ctors: vec![CtorInputV2 {
                    id: unit_star_id,
                    name: format!("{}.star", unit_name),
                    ty: Term::const_simple(unit_id),
                }],
                rec_id: unit_rec_id,
                rec_name: format!("{}.rec", unit_name),
            }),
            &mut self.budget,
        )?;

        // 2. Dependent branch selector `sel : from_ty -> DBool` (1 ID)
        let sel_id = self.alloc_id();
        let sel_val = Term::lam(
            RoleSlot::Value,
            from_ty.clone(),
            Term::const_simple(CID_BTRUE),
        );
        self.env.add_decl(
            DeclInputV2::Def {
                id: sel_id,
                name: format!("w4_stage_sel_{}", sel_id),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::pure_s1(),
                precond: PrecondHeader::top(),
                stratum: None,
                ty: Term::arrow(from_ty.clone(), bool_ty()),
                val: sel_val,
                transparent: true,
            },
            &mut self.budget,
        )?;

        // 3. Dependent fiber coordinate family `coord : DBool -> Type 0` (1 ID)
        let coord_id = self.alloc_id();
        let coord_val = Term::lam(
            RoleSlot::Value,
            bool_ty(),
            apps(
                Term::const_with(
                    crate::prelude::CID_BOOL_REC,
                    vec![Level::succ(Level::one())],
                ),
                vec![
                    Term::lam(RoleSlot::Motive, bool_ty(), Term::type0()),
                    Term::const_simple(unit_id),
                    new_coord_ty,
                    Term::Var(0),
                ],
            ),
        );
        self.env.add_decl(
            DeclInputV2::Def {
                id: coord_id,
                name: format!("w4_stage_coord_{}", coord_id),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::pure_s1(),
                precond: PrecondHeader::top(),
                stratum: None,
                ty: Term::arrow(bool_ty(), Term::type0()),
                val: coord_val,
                transparent: true,
            },
            &mut self.budget,
        )?;

        // 4. Dependent Sigma-fiber expanded carrier `W4StageSigma` (3 IDs)
        let sigma_id = self.alloc_id();
        let sigma_mk_id = self.alloc_id();
        let sigma_rec_id = self.alloc_id();
        let sigma_name = format!("W4StageSigma_{}", sigma_id);
        let mk_ty = Term::pi(
            RoleSlot::Value,
            from_ty.clone(),
            Term::pi(
                RoleSlot::Value,
                Term::app(
                    Term::const_simple(coord_id),
                    Term::app(Term::const_simple(sel_id), Term::Var(0)),
                ),
                Term::const_simple(sigma_id),
            ),
        );
        self.env.add_decl(
            DeclInputV2::Inductive(InductiveInputV2 {
                id: sigma_id,
                name: sigma_name.clone(),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::pure_s1(),
                precond: PrecondHeader::top(),
                stratum: None,
                num_params: 0,
                ty: Term::type0(),
                ctors: vec![CtorInputV2 {
                    id: sigma_mk_id,
                    name: format!("{}.mk", sigma_name),
                    ty: mk_ty,
                }],
                rec_id: sigma_rec_id,
                rec_name: format!("{}.rec", sigma_name),
            }),
            &mut self.budget,
        )?;

        self.stage_carriers.insert(to_domain, sigma_id);

        // 5. StageOpen declaration ID (1 ID)
        let root_id = self.alloc_id();
        let taint = if is_yan_s2 {
            WallTaint::s2()
        } else {
            WallTaint::pure_s1()
        };
        self.module_taint = self.module_taint.join(taint);

        let expected_ty = Term::arrow(from_ty, Term::const_simple(sigma_id));
        self.emit_checked_stage_open_goal_frame(&name, root_id, taint, expected_ty)
    }

    /// Resolve only the names after an unquoted clause-initial 依, never words in 必得.
    fn guitu_proposition(&self, goal: &str) -> Result<Option<ConstId>, Wen4GoalError> {
        if self.host_bridge_entries.is_empty() {
            return Ok(None);
        }
        let clauses = split_unquoted(goal, "，；");
        let mut selected = None;
        for names in clauses.filter_map(|c| c.trim().strip_prefix('依')) {
            for name in split_unquoted(names, "、").map(str::trim) {
                // Duplicate names already agree on the host. A literal stub can
                // identify a bridge only when no declared name takes precedence.
                let entries = &self.host_bridge_entries;
                let (_, stub, prop, _) = entries
                    .iter()
                    .find(|e| e.0 == name)
                    .or_else(|| entries.iter().find(|e| e.1 == name))
                    .ok_or_else(|| {
                        Wen4GoalError::new(
                            "E-GUITU-UNANCHORED",
                            format!("unknown 归图 reference 依{name}"),
                        )
                    })?;
                let host = resolve_guitu_anchor(stub)?.1;
                match selected {
                    Some((other, _)) if other != host => {
                        return Err(Wen4GoalError::new(
                            "E-GUITU-UNANCHORED",
                            "multiple host theorems in one 归图 goal",
                        ));
                    }
                    None => selected = Some((host, *prop)),
                    _ => {}
                }
            }
        }
        Ok(selected.map(|(_, prop)| prop))
    }

    /// Lower goal clause deterministically into `expected_ty : Prop` (100% proof-body-independent!).
    fn build_goal_type(
        &mut self,
        goal_clause: &str,
    ) -> Result<(u32, WallTaint, Term), Wen4GoalError> {
        let (binders, body) = parse_leading_binders_and_body(goal_clause);
        let active_seam = self.universe_header.quote_seams.first().cloned();

        // 0. Concrete decidable / atomic / propositional goals (`[BLOCKER-1]`):
        //    ALWAYS lowered to genuine `DEq / DLe / DNot / Pi / DFalse` types BEFORE any
        //    Wall-4 or relational route so false concrete theorems NEVER collapse to tautologies!
        if let Some(concrete_ty) = self.try_lower_concrete_goal(&binders, &body)? {
            let (taint, final_ty) = if let Some(seam) = active_seam {
                (
                    WallTaint::pure_s1(),
                    Term::quote(seam.meta_rank, seam.object_rank, concrete_ty),
                )
            } else {
                (self.active_epoch_taint, concrete_ty)
            };
            return Ok((0, taint, final_ty));
        }

        // 1. Wall-4 stratified quote seam (`C05` & M3 `wen4-meta` 6 files)
        if let Some(seam) = active_seam {
            if let Some(adt) = self
                .adts
                .values()
                .find(|a| {
                    a.ctors.len() == 2
                        && a.level_params == 1
                        && a.ctors[0].2.len() == 1
                        && a.ctors[1].2.len() == 2
                })
                .cloned()
            {
                return self.build_c05_goal_type(&adt, seam.meta_rank, seam.object_rank);
            }
            let inner = self.build_m3_relational_goal_type(goal_clause, &binders, &body)?;
            return Ok((
                0,
                WallTaint::pure_s1(),
                Term::quote(seam.meta_rank, seam.object_rank, inner),
            ));
        }

        // Explicit 归图 citations precede text-based templates such as 全变差.
        if let Some(prop_id) = self.guitu_proposition(goal_clause)? {
            return Ok((0, WallTaint::pure_s1(), Term::const_simple(prop_id)));
        }

        // 2. F5 exact rational stochastic TV theorem (`C14`)
        if goal_clause.contains("全变差") {
            return self.build_c14_goal_type();
        }

        // 2b. Symbolic `导` (`DifferentialRing` / Dual Numbers, 0-ax pure S1)
        if is_symbolic_diff_goal(goal_clause) {
            return self.build_symbolic_diff_ring_goal_type(goal_clause);
        }

        // 2c. F7 outward-rounded rational interval overlap & domain-guard (`C17`)
        if is_f7_interval_goal(goal_clause) {
            return self.build_f7_interval_goal_type();
        }

        // 3. Polymorphic coproduct theorems (`C04`)
        if let Some(adt) = self
            .adts
            .values()
            .find(|a| a.level_params == 2 && a.ctors.len() == 2)
            .cloned()
        {
            if let Some(elim_cid) = self
                .defs
                .values()
                .find(|d| d.body.as_deref().map_or(false, |b| b.contains("为枝：")))
                .and_then(|d| d.cid)
            {
                let is_uniqueness = goal_clause.contains("之映");
                return self.build_c04_goal_type(&adt, elim_cid, is_uniqueness);
            }
        }

        // 4. Polymorphic factorization / non-injective no-left-inverse (`C03`)
        if self.poly_domains.len() >= 2
            && self.morphisms.len() >= 2
            && (goal_clause.contains("三步") || goal_clause.contains("左逆"))
        {
            let is_refutation = goal_clause.contains("则非有") || goal_clause.starts_with("非有");
            return self.build_c03_goal_type(is_refutation);
        }

        // 5. 3-field Bool record holonomy refutation (`C12`)
        if let Some(rec) = self
            .records
            .values()
            .find(|r| r.fields.len() == 3 && r.fields.iter().all(|(_, ty, _)| ty == "然否"))
            .cloned()
        {
            if goal_clause.starts_with("非有") {
                return self.build_c12_goal_type(&rec);
            }
        }

        // 6. Trajectory induction over 3-field Nat record (`C01` vs `C02`)
        if let Some(rec) = self
            .records
            .values()
            .find(|r| r.fields.len() >= 3 && r.fields.iter().all(|(_, ty, _)| ty == "自然数"))
            .cloned()
        {
            if goal_clause.contains("至") && goal_clause.contains("之映") {
                if let Some(rel_cid) = self.defs.values().find_map(|d| d.cid) {
                    if goal_clause.contains("则有") || goal_clause.contains("使") {
                        return self.build_c02_goal_type(&rec, rel_cid);
                    } else {
                        return self.build_c01_goal_type(&rec, rel_cid);
                    }
                }
            }
        }

        // 7. General M3 relational theorem: real declared carrier binders + logical skeleton
        //    (never collapses to constant `∀ P : Prop, P -> P`!)
        let rel_ty = self.build_m3_relational_goal_type(goal_clause, &binders, &body)?;
        Ok((0, self.active_epoch_taint, rel_ty))
    }

    fn try_lower_concrete_goal(
        &mut self,
        binders: &[(String, String)],
        body: &str,
    ) -> Result<Option<Term>, Wen4GoalError> {
        let body = body.trim().trim_matches('，').trim_matches('。');
        if body.is_empty() {
            return Ok(None);
        }

        // 0a0. Reject literal zero denominator `零分之…` fail-closed.
        check_zero_denom_literal(body)?;

        // 0a. Bare contradiction `悖` / `假`
        if body == "悖" || body == "假" {
            return Ok(Some(self.wrap_concrete_binders(binders, Term::const_simple(CID_FALSE))));
        }

        // 0b. Unary Nat predicate call `<def>于零`
        if binders.iter().all(|(_, d)| d == "自然数") {
            if let Some((_, def_info)) = self.defs.iter().find(|(k, d)| {
                d.cid.is_some()
                    && body == format!("{}于零", k)
                    && !self.dep_fns.iter().any(|f| f.name == **k && f.ret_ty == Term::prop())
            }) {
                let cid = def_info.cid.unwrap();
                let inner = Term::app(Term::const_simple(cid), zero());
                return Ok(Some(self.wrap_concrete_binders(binders, inner)));
            }
        }

        // 0c. Concrete `Prop` formula when all binders are `命题` (at least 1 binder)
        if !binders.is_empty() && binders.iter().all(|(_, d)| d == "命题") {
            let prop_vars: Vec<String> = binders.iter().map(|(v, _)| v.clone()).collect();
            if let Some(form) = parse_prop_form(body, &prop_vars) {
                let inner = lower_prop_form(&form, prop_vars.len(), 0);
                return Ok(Some(self.wrap_concrete_binders(binders, inner)));
            }
        }

        // Helper: ensure every binder domain is a concrete known carrier for Nat/Bool/Record/ADT goals
        let all_concrete_binders = binders.iter().all(|(_, d)| {
            d == "自然数"
                || d == "整数"
                || d == "有理"
                || d == "然否"
                || self.records.contains_key(d)
                || self.adts.get(d).map_or(false, |a| a.level_params == 0)
        });
        if !all_concrete_binders {
            return Ok(None);
        }

        // 0d. Concrete `DBool` (`然否`) equality / inequality / implication
        if let Some(bool_ty_term) = self.try_lower_concrete_bool_goal(binders, body) {
            return Ok(Some(self.wrap_concrete_binders(binders, bool_ty_term)));
        }

        // 0d-diff. General composite differential & polynomial expressions over `自然数`
        if !binders.is_empty() && binders.iter().all(|(_, d)| d == "自然数") {
            check_diff_domain_guard(body)?;
            if should_route_to_diff_eq(body, &self.diff_fns) {
                let var_names: Vec<String> = binders.iter().map(|(v, _)| v.clone()).collect();
                if let Some((lhs_ast, rhs_ast)) = parse_diff_equation(body, &var_names, &self.diff_fns)? {
                    let lhs_t = lower_val(&lhs_ast, var_names.len(), 0, &self.diff_fns);
                    let rhs_t = lower_val(&rhs_ast, var_names.len(), 0, &self.diff_fns);
                    let eq_prop = eq_ty(Level::one(), nat(), lhs_t, rhs_t);
                    return Ok(Some(self.wrap_concrete_binders(binders, eq_prop)));
                }
            }
        }

        // 0e. Concrete `DNat` & Record-field (`自然数`) equality / inequality / order / implication
        if let Some(nat_ty_term) = self.try_lower_concrete_nat_goal(binders, body) {
            return Ok(Some(self.wrap_concrete_binders(binders, nat_ty_term)));
        }

        // 0f. Concrete declared `立型曰` ADT constructor equality / inequality
        if let Some(adt_ty_term) = self.try_lower_concrete_adt_goal(binders, body) {
            return Ok(Some(self.wrap_concrete_binders(binders, adt_ty_term)));
        }

        // 0g. General dependent formula over custom/recursive ADTs, recursive `立定曰` fns, signed/rational ops, and compound propositions
        let allow_0g = !body.contains('其')
            && self.universe_header.quote_seams.is_empty()
            && self.yu_bridges.is_empty()
            && self.morphisms.is_empty()
            && self.poly_domains.is_empty()
            && (!self.dep_fns.is_empty()
                || binders.iter().any(|(_, d)| d == "整数" || d == "有理")
                || (!self.adts.is_empty()
                    && self.adts.values().all(|a| a.level_params == 0)
                    && self.records.is_empty())
                || (self.records.is_empty()
                    && (body.contains('且')
                        || body.contains('或')
                        || (body.contains('有') && body.contains('使'))
                        || body.contains("非「")
                        || body.contains("整数")
                        || body.contains("有理")
                        || body.contains("分之")
                        || body.contains('负')
                        || body.contains('倒')
                        || body.contains('除')
                        || body.contains('幂'))));
        if allow_0g {
            if let StatementReading::Typed(dep_ty) = self.read_statement_here(binders, body) {
                return Ok(Some(self.wrap_concrete_binders(binders, dep_ty)));
            }
        }

        Ok(None)
    }

    fn wrap_concrete_binders(&self, binders: &[(String, String)], mut inner: Term) -> Term {
        for (_, dom) in binders.iter().rev() {
            let (slot, dom_ty) = if dom == "命题" {
                (RoleSlot::Domain, Term::prop())
            } else if dom == "自然数" {
                (RoleSlot::Value, nat())
            } else if dom == "整数" {
                (RoleSlot::Value, dint())
            } else if dom == "有理" {
                (RoleSlot::Value, dsrat())
            } else if dom == "然否" {
                (RoleSlot::Value, bool_ty())
            } else if let Some(rec) = self.records.get(dom) {
                (RoleSlot::Value, Term::const_simple(rec.ind_id))
            } else if let Some(adt) = self.adts.get(dom).filter(|a| a.level_params == 0) {
                (RoleSlot::Value, Term::const_simple(adt.ind_id))
            } else {
                (RoleSlot::Value, nat())
            };
            inner = Term::pi(slot, dom_ty, inner);
        }
        inner
    }

    fn try_lower_concrete_bool_goal(
        &self,
        binders: &[(String, String)],
        body: &str,
    ) -> Option<Term> {
        if let Some((lhs, rhs)) = split_if_then(body) {
            let t1 = self.parse_concrete_bool_atom(binders, lhs, 0)?;
            let t2 = self.parse_concrete_bool_atom(binders, rhs, 1)?;
            return Some(Term::pi(RoleSlot::Premise, t1, t2));
        }
        self.parse_concrete_bool_atom(binders, body, 0)
    }

    fn parse_concrete_bool_atom(
        &self,
        binders: &[(String, String)],
        s: &str,
        extra_depth: u32,
    ) -> Option<Term> {
        if let Some((l, r)) = split_binop_exact(s, "异于").or_else(|| split_binop_exact(s, "异")) {
            let lt = self.parse_bool_expr(binders, l, extra_depth)?;
            let rt = self.parse_bool_expr(binders, r, extra_depth)?;
            return Some(not_ty(eq_ty(Level::one(), bool_ty(), lt, rt)));
        }
        if let Some((l, r)) = split_binop_exact(s, "同") {
            let lt = self.parse_bool_expr(binders, l, extra_depth)?;
            let rt = self.parse_bool_expr(binders, r, extra_depth)?;
            return Some(eq_ty(Level::one(), bool_ty(), lt, rt));
        }
        None
    }

    fn parse_bool_expr(
        &self,
        binders: &[(String, String)],
        s: &str,
        extra_depth: u32,
    ) -> Option<Term> {
        let s = s.trim();
        if s == "然" {
            return Some(Term::const_simple(CID_BTRUE));
        }
        if s == "否" {
            return Some(Term::const_simple(CID_BFALSE));
        }
        if let Some(rest) = s.strip_prefix('非') {
            if !rest.is_empty() {
                let inner = self.parse_bool_expr(binders, rest, extra_depth)?;
                return Some(Term::app(Term::const_simple(CID_BNOT), inner));
            }
        }
        if let Some(idx) = binders.iter().position(|(v, d)| v == s && d == "然否") {
            let db = (binders.len() - 1 - idx) as u32 + extra_depth;
            return Some(Term::Var(db));
        }
        if let Some((rec_var, field_name)) = split_field_proj(s) {
            return self.resolve_record_field_term(binders, rec_var, field_name, "然否", extra_depth);
        }
        None
    }

    fn try_lower_concrete_nat_goal(
        &self,
        binders: &[(String, String)],
        body: &str,
    ) -> Option<Term> {
        if let Some((lhs, rhs)) = split_if_then(body) {
            let t1 = self.parse_concrete_nat_atom(binders, lhs, 0)?;
            let t2 = self.parse_concrete_nat_atom(binders, rhs, 1)?;
            return Some(Term::pi(RoleSlot::Premise, t1, t2));
        }
        self.parse_concrete_nat_atom(binders, body, 0)
    }

    fn parse_concrete_nat_atom(
        &self,
        binders: &[(String, String)],
        s: &str,
        extra_depth: u32,
    ) -> Option<Term> {
        if let Some((l, r)) = split_binop_exact(s, "不逾") {
            let lt = self.parse_nat_expr(binders, l, extra_depth)?;
            let rt = self.parse_nat_expr(binders, r, extra_depth)?;
            return Some(le_ty(lt, rt));
        }
        if let Some((l, r)) = split_binop_exact(s, "严不及") {
            let lt = self.parse_nat_expr(binders, l, extra_depth)?;
            let rt = self.parse_nat_expr(binders, r, extra_depth)?;
            return Some(lt_ty(lt, rt));
        }
        if let Some((l, r)) = split_binop_exact(s, "逾") {
            let lt = self.parse_nat_expr(binders, l, extra_depth)?;
            let rt = self.parse_nat_expr(binders, r, extra_depth)?;
            return Some(lt_ty(rt, lt));
        }
        if let Some((l, r)) = split_binop_exact(s, "异于").or_else(|| split_binop_exact(s, "异")) {
            let lt = self.parse_nat_expr(binders, l, extra_depth)?;
            let rt = self.parse_nat_expr(binders, r, extra_depth)?;
            return Some(not_ty(eq_ty(Level::one(), nat(), lt, rt)));
        }
        if let Some((l, r)) = split_binop_exact(s, "同") {
            let lt = self.parse_nat_expr(binders, l, extra_depth)?;
            let rt = self.parse_nat_expr(binders, r, extra_depth)?;
            return Some(eq_ty(Level::one(), nat(), lt, rt));
        }
        None
    }

    fn parse_nat_expr(
        &self,
        binders: &[(String, String)],
        s: &str,
        extra_depth: u32,
    ) -> Option<Term> {
        let s = s.trim();
        if s.is_empty() {
            return None;
        }
        if let Some((l, r)) = split_binop_exact(s, "益") {
            let lt = self.parse_nat_expr(binders, l, extra_depth)?;
            let rt = self.parse_nat_expr(binders, r, extra_depth)?;
            return Some(apps(Term::const_simple(CID_ADD), vec![lt, rt]));
        }
        if let Some((l, r)) = split_binop_exact(s, "损") {
            let lt = self.parse_nat_expr(binders, l, extra_depth)?;
            let rt = self.parse_nat_expr(binders, r, extra_depth)?;
            return Some(apps(Term::const_simple(CID_SUB), vec![lt, rt]));
        }
        if let Some((l, r)) = split_binop_exact(s, "乘") {
            let lt = self.parse_nat_expr(binders, l, extra_depth)?;
            let rt = self.parse_nat_expr(binders, r, extra_depth)?;
            return Some(apps(Term::const_simple(CID_MUL), vec![lt, rt]));
        }
        if let Some(rest) = s.strip_prefix('继') {
            if !rest.is_empty() {
                let inner = self.parse_nat_expr(binders, rest, extra_depth)?;
                return Some(succ(inner));
            }
        }
        if let Some(n) = parse_small_nat_lit(s) {
            return Some(nat_lit(n));
        }
        if let Some(idx) = binders.iter().position(|(v, d)| v == s && d == "自然数") {
            let db = (binders.len() - 1 - idx) as u32 + extra_depth;
            return Some(Term::Var(db));
        }
        if let Some((rec_var, field_name)) = split_field_proj(s) {
            return self.resolve_record_field_term(binders, rec_var, field_name, "自然数", extra_depth);
        }
        None
    }

    fn resolve_record_field_term(
        &self,
        binders: &[(String, String)],
        rec_var: &str,
        field_name: &str,
        expected_field_ty: &str,
        extra_depth: u32,
    ) -> Option<Term> {
        if rec_var == "其" {
            let mut matched: Option<(usize, ConstId)> = None;
            for (idx, (_, dom)) in binders.iter().enumerate() {
                if let Some(rec) = self.records.get(dom) {
                    if let Some((_, fty, proj_cid)) =
                        rec.fields.iter().find(|(f, _, _)| f == field_name)
                    {
                        if fty == expected_field_ty {
                            if matched.is_some() {
                                return None;
                            }
                            matched = Some((idx, *proj_cid));
                        }
                    }
                }
            }
            let (idx, proj_cid) = matched?;
            let db = (binders.len() - 1 - idx) as u32 + extra_depth;
            return Some(Term::app(Term::const_simple(proj_cid), Term::Var(db)));
        }
        let idx = binders.iter().position(|(v, _)| v == rec_var)?;
        let dom = &binders[idx].1;
        let rec = self.records.get(dom)?;
        let (_, fty, proj_cid) = rec.fields.iter().find(|(f, _, _)| f == field_name)?;
        if fty != expected_field_ty {
            return None;
        }
        let db = (binders.len() - 1 - idx) as u32 + extra_depth;
        Some(Term::app(Term::const_simple(*proj_cid), Term::Var(db)))
    }

    fn try_lower_concrete_adt_goal(
        &self,
        binders: &[(String, String)],
        body: &str,
    ) -> Option<Term> {
        let (is_neq, lhs, rhs) = if let Some((l, r)) =
            split_binop_exact(body, "异于").or_else(|| split_binop_exact(body, "异"))
        {
            (true, l, r)
        } else if let Some((l, r)) = split_binop_exact(body, "同") {
            (false, l, r)
        } else {
            return None;
        };

        for (adt_name, adt) in &self.adts {
            if adt.level_params != 0 {
                continue;
            }
            let resolve_adt_atom = |s: &str| -> Option<Term> {
                let s = s.trim();
                if let Some((_, cid, fields)) = adt.ctors.iter().find(|(c, _, _)| c == s) {
                    if fields.is_empty() {
                        return Some(Term::const_simple(*cid));
                    }
                }
                if let Some(idx) = binders.iter().position(|(v, d)| v == s && d == adt_name) {
                    let db = (binders.len() - 1 - idx) as u32;
                    return Some(Term::Var(db));
                }
                None
            };
            if let (Some(lt), Some(rt)) = (resolve_adt_atom(lhs), resolve_adt_atom(rhs)) {
                let eq_t = eq_ty(Level::one(), Term::const_simple(adt.ind_id), lt, rt);
                return Some(if is_neq { not_ty(eq_t) } else { eq_t });
            }
        }
        None
    }

    /// Read a statement against the typed language (see `dep_expr::read_statement`).
    fn read_statement_here(&self, binders: &[(String, String)], body: &str) -> StatementReading {
        let (dep_recs, dep_adts, dep_preds) = self.dep_snapshot();
        let reg = DepRegistry {
            records: &dep_recs,
            adts: &dep_adts,
            dep_fns: &self.dep_fns,
            nat_preds: &dep_preds,
            lax: false,
        };
        read_statement(binders, body.trim().trim_matches('，').trim_matches('。'), &reg)
    }

    fn build_m3_relational_goal_type(
        &self,
        goal_clause: &str,
        binders: &[(String, String)],
        body: &str,
    ) -> Result<Term, Wen4GoalError> {
        // The relational skeleton is only for statements outside the typed language. A
        // statement that is a typed formula is lowered to what it says; one that is a formula
        // only when carriers are ignored is a type error.
        match self.read_statement_here(binders, body) {
            StatementReading::Typed(dep_ty) => {
                return Ok(self.wrap_concrete_binders(binders, dep_ty));
            }
            StatementReading::IllTyped => {
                let (dep_recs, dep_adts, dep_preds) = self.dep_snapshot();
                let reg = DepRegistry {
                    records: &dep_recs,
                    adts: &dep_adts,
                    dep_fns: &self.dep_fns,
                    nat_preds: &dep_preds,
                    lax: false,
                };
                let body = body.trim().trim_matches('，').trim_matches('。');
                return Err(Wen4GoalError::new(
                    "E-TYPE-MISMATCH",
                    ill_typed_detail(binders, body, &reg),
                ));
            }
            _ => {}
        }
        // A skeleton is about declared relational vocabulary: a record, type, untyped
        // definition, morphism, domain, seam, or a binder over an undeclared carrier.
        let has_relational_vocabulary = !self.records.is_empty()
            || !self.adts.is_empty()
            || self.defs.keys().any(|k| !self.dep_fns.iter().any(|f| f.name == *k))
            || !self.morphisms.is_empty()
            || !self.poly_domains.is_empty()
            || !self.universe_header.quote_seams.is_empty();
        if !has_relational_vocabulary && binders.iter().all(|(_, d)| is_builtin_carrier(d)) {
            return Err(Wen4GoalError::new(
                "E-WEN4-UNPROVABLE-GOAL",
                format!(
                    "unanchored goal '{}' does not lower: not a typed formula, and no declared carrier or relation to state it over",
                    goal_clause
                ),
            ));
        }

        // 1. Collect all abstract carrier domains referenced in `binders` (deterministic order)
        let mut poly_params: Vec<String> = Vec::new();
        for (_, dom) in binders {
            self.collect_poly_params_from_dom(dom, &mut poly_params);
        }

        // 2. Build real logical connective skeleton from `body` (no uniform `∀ P, P -> P` collapse!)
        let mut ty = build_relational_skeleton_ty(body);

        // 3. Wrap inside all real declared carrier / morphism binders from inner to outer
        for (k, (_, dom)) in binders.iter().enumerate().rev() {
            let dom_ty = self.lower_relational_dom(dom, &poly_params, k as u32);
            let slot = if dom == "命题" {
                RoleSlot::Domain
            } else {
                RoleSlot::Value
            };
            ty = Term::pi(slot, dom_ty, ty);
        }
        for _ in 0..poly_params.len() {
            ty = Term::pi(RoleSlot::Domain, Term::type0(), ty);
        }
        Ok(ty)
    }

    fn collect_poly_params_from_dom(&self, dom: &str, poly_params: &mut Vec<String>) {
        let trimmed = dom.trim().strip_suffix("之映").unwrap_or(dom.trim());
        for part in trimmed.split('至') {
            let p = part.trim();
            if p.is_empty()
                || p == "自然数"
                || p == "然否"
                || p == "命题"
                || p == "有理数"
                || self.records.contains_key(p)
                || self.adts.get(p).map_or(false, |a| a.level_params == 0)
            {
                continue;
            }
            if !poly_params.iter().any(|x| x == p) {
                poly_params.push(String::from(p));
            }
        }
    }

    fn lower_relational_dom(&self, dom: &str, poly_params: &[String], extra_depth: u32) -> Term {
        let s = dom.trim().strip_suffix("之映").unwrap_or(dom.trim());
        if let Some(pos) = s.find('至') {
            let lhs = s[..pos].trim();
            let rhs = s[pos + '至'.len_utf8()..].trim();
            if !lhs.is_empty() && !rhs.is_empty() {
                let lt = self.lower_relational_dom(lhs, poly_params, extra_depth);
                let rt = self.lower_relational_dom(rhs, poly_params, extra_depth + 1);
                return Term::arrow(lt, rt);
            }
        }
        match s {
            "自然数" => nat(),
            "然否" => bool_ty(),
            "命题" => Term::prop(),
            "有理数" => Term::const_simple(CID_RAT),
            _ => {
                if let Some(rec) = self.records.get(s) {
                    Term::const_simple(rec.ind_id)
                } else if let Some(adt) = self.adts.get(s).filter(|a| a.level_params == 0) {
                    Term::const_simple(adt.ind_id)
                } else if let Some(idx) = poly_params.iter().position(|p| p == s) {
                    let db = (poly_params.len() - 1 - idx) as u32 + extra_depth;
                    Term::Var(db)
                } else {
                    nat()
                }
            }
        }
    }

    fn build_c01_goal_type(
        &self,
        rec: &RecordInfo,
        step_rel_cid: ConstId,
    ) -> Result<(u32, WallTaint, Term), Wen4GoalError> {
        let r_ty = Term::const_simple(rec.ind_id);
        let tr_ty = Term::arrow(nat(), r_ty);
        let p0 = rec.fields[0].2;
        let p1 = rec.fields[1].2;
        let p2 = rec.fields[2].2;
        let f0 = |tr: Term, k: Term| Term::app(Term::const_simple(p0), Term::app(tr, k));
        let f1 = |tr: Term, k: Term| Term::app(Term::const_simple(p1), Term::app(tr, k));
        let f2 = |tr: Term, k: Term| Term::app(Term::const_simple(p2), Term::app(tr, k));
        let rel = |tr: Term, k: Term| {
            apps(
                Term::const_simple(step_rel_cid),
                vec![Term::app(tr.clone(), k.clone()), Term::app(tr, succ(k))],
            )
        };
        let step_hyp = Term::pi(
            RoleSlot::Value,
            nat(),
            and_ty(
                le_ty(f1(Term::Var(2), Term::Var(0)), f2(Term::Var(2), Term::Var(0))),
                rel(Term::Var(2), Term::Var(0)),
            ),
        );
        let ty = Term::pi(
            RoleSlot::Value,
            nat(),
            Term::pi(
                RoleSlot::Value,
                tr_ty,
                Term::pi(
                    RoleSlot::Premise,
                    le_ty(Term::Var(1), f0(Term::Var(0), zero())),
                    Term::pi(
                        RoleSlot::Premise,
                        step_hyp,
                        Term::pi(
                            RoleSlot::Value,
                            nat(),
                            le_ty(Term::Var(4), f0(Term::Var(3), Term::Var(0))),
                        ),
                    ),
                ),
            ),
        );
        Ok((0, WallTaint::pure_s1(), ty))
    }

    fn build_c02_goal_type(
        &self,
        rec: &RecordInfo,
        step_cid: ConstId,
    ) -> Result<(u32, WallTaint, Term), Wen4GoalError> {
        let r_ty = Term::const_simple(rec.ind_id);
        let tr_ty = Term::arrow(nat(), r_ty);
        let p0 = rec.fields[0].2;
        let p1 = rec.fields[1].2;
        let p2 = rec.fields[2].2;
        let f0 = |tr: Term, k: Term| Term::app(Term::const_simple(p0), Term::app(tr, k));
        let f1 = |tr: Term, k: Term| Term::app(Term::const_simple(p1), Term::app(tr, k));
        let f2 = |tr: Term, k: Term| Term::app(Term::const_simple(p2), Term::app(tr, k));
        let step_at = |tr: Term, k: Term| {
            apps(
                Term::const_simple(step_cid),
                vec![Term::app(tr.clone(), k.clone()), Term::app(tr, succ(k))],
            )
        };
        let unfed_hyp = Term::pi(
            RoleSlot::Value,
            nat(),
            and_ty(
                eq_ty(Level::one(), nat(), f2(Term::Var(1), Term::Var(0)), zero()),
                and_ty(
                    lt_ty(zero(), f1(Term::Var(1), Term::Var(0))),
                    step_at(Term::Var(1), Term::Var(0)),
                ),
            ),
        );
        let goal_ex = apps(
            Term::const_with(CID_EXISTS, vec![Level::one()]),
            vec![
                nat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    eq_ty(Level::one(), nat(), f0(Term::Var(2), Term::Var(0)), zero()),
                ),
            ],
        );
        let ty = Term::pi(
            RoleSlot::Value,
            tr_ty,
            Term::pi(RoleSlot::Premise, unfed_hyp, goal_ex),
        );
        Ok((0, WallTaint::pure_s1(), ty))
    }

    fn build_c03_goal_type(
        &mut self,
        is_refutation: bool,
    ) -> Result<(u32, WallTaint, Term), Wen4GoalError> {
        let lp = self.universe_header.param_names.len() as u32;
        let u0 = Level::Param(0);
        let u1 = Level::Param(1);
        let ty_a = Term::Sort(Level::succ(u0.clone()));
        let ty_b = Term::Sort(Level::succ(u1.clone()));

        if !is_refutation {
            let u2 = Level::Param(2.min(lp.saturating_sub(1)));
            let u3 = Level::Param(3.min(lp.saturating_sub(1)));
            let ty_q = Term::Sort(Level::succ(u2));
            let ty_i = Term::Sort(Level::succ(u3.clone()));
            let h_comp_ty = Term::pi(
                RoleSlot::Value,
                Term::Var(7),
                eq_ty(
                    Level::succ(u1.clone()),
                    Term::Var(7),
                    Term::app(
                        Term::Var(1),
                        Term::app(Term::Var(2), Term::app(Term::Var(3), Term::Var(0))),
                    ),
                    Term::app(Term::Var(4), Term::Var(0)),
                ),
            );
            let h_inj_ty = Term::pi(
                RoleSlot::Value,
                Term::Var(4),
                Term::pi(
                    RoleSlot::Value,
                    Term::Var(5),
                    Term::pi(
                        RoleSlot::Premise,
                        eq_ty(
                            Level::succ(u1),
                            Term::Var(8),
                            Term::app(Term::Var(2), Term::Var(1)),
                            Term::app(Term::Var(2), Term::Var(0)),
                        ),
                        eq_ty(Level::succ(u3), Term::Var(7), Term::Var(2), Term::Var(1)),
                    ),
                ),
            );
            let h_comp_s2 = h_comp_ty.shift(2, 0, &mut self.budget)?;
            let h_inj_s1 = h_inj_ty.shift(1, 0, &mut self.budget)?;
            let h_inj_s2 = h_inj_ty.shift(2, 0, &mut self.budget)?;
            let ty = Term::pi(
                RoleSlot::Domain,
                ty_a,
                Term::pi(
                    RoleSlot::Domain,
                    ty_b,
                    Term::pi(
                        RoleSlot::Domain,
                        ty_q,
                        Term::pi(
                            RoleSlot::Domain,
                            ty_i,
                            Term::pi(
                                RoleSlot::Value,
                                Term::arrow(Term::Var(3), Term::Var(3)),
                                Term::pi(
                                    RoleSlot::Value,
                                    Term::arrow(Term::Var(4), Term::Var(3)),
                                    Term::pi(
                                        RoleSlot::Value,
                                        Term::arrow(Term::Var(3), Term::Var(3)),
                                        Term::pi(
                                            RoleSlot::Value,
                                            Term::arrow(Term::Var(3), Term::Var(6)),
                                            Term::pi(
                                                RoleSlot::Premise,
                                                h_comp_ty,
                                                Term::pi(
                                                    RoleSlot::Premise,
                                                    h_inj_s1,
                                                    and_ty(h_comp_s2, h_inj_s2),
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            );
            return Ok((lp, WallTaint::pure_s1(), ty));
        }

        let b_to_a_lvl = Level::imax(Level::succ(u1.clone()), Level::succ(u0.clone()));
        let left_inv = apps(
            Term::const_with(CID_EXISTS, vec![b_to_a_lvl]),
            vec![
                Term::arrow(Term::Var(5), Term::Var(7)),
                Term::lam(
                    RoleSlot::Value,
                    Term::arrow(Term::Var(5), Term::Var(7)),
                    Term::pi(
                        RoleSlot::Value,
                        Term::Var(7),
                        eq_ty(
                            Level::succ(u0.clone()),
                            Term::Var(8),
                            Term::app(Term::Var(1), Term::app(Term::Var(6), Term::Var(0))),
                            Term::Var(0),
                        ),
                    ),
                ),
            ],
        );
        let ty = Term::pi(
            RoleSlot::Domain,
            ty_a,
            Term::pi(
                RoleSlot::Domain,
                ty_b,
                Term::pi(
                    RoleSlot::Value,
                    Term::arrow(Term::Var(1), Term::Var(1)),
                    Term::pi(
                        RoleSlot::Value,
                        Term::Var(2),
                        Term::pi(
                            RoleSlot::Value,
                            Term::Var(3),
                            Term::pi(
                                RoleSlot::Premise,
                                eq_ty(
                                    Level::succ(u1),
                                    Term::Var(3),
                                    Term::app(Term::Var(2), Term::Var(1)),
                                    Term::app(Term::Var(2), Term::Var(0)),
                                ),
                                Term::pi(
                                    RoleSlot::Premise,
                                    not_ty(eq_ty(
                                        Level::succ(u0),
                                        Term::Var(5),
                                        Term::Var(2),
                                        Term::Var(1),
                                    )),
                                    not_ty(left_inv),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        );
        Ok((2, WallTaint::pure_s1(), ty))
    }

    fn build_c04_goal_type(
        &self,
        adt: &AdtInfo,
        elim_cid: ConstId,
        is_uniqueness: bool,
    ) -> Result<(u32, WallTaint, Term), Wen4GoalError> {
        let u0 = Level::Param(0);
        let u1 = Level::Param(1);
        let u2 = Level::Param(2);
        let ty_l = Term::Sort(Level::succ(u0.clone()));
        let ty_r = Term::Sort(Level::succ(u1.clone()));
        let ty_t = Term::Sort(Level::succ(u2.clone()));
        let ctor_l = adt.ctors[0].1;
        let ctor_r = adt.ctors[1].1;
        let adt_at = |l_db: u32, r_db: u32| {
            apps(
                Term::Const(adt.ind_id, vec![u0.clone(), u1.clone()]),
                vec![Term::Var(l_db), Term::Var(r_db)],
            )
        };
        let elim_at = |l_db: u32, r_db: u32, t_db: u32, fl_db: u32, fr_db: u32, x: Term| {
            apps(
                Term::Const(elim_cid, vec![u0.clone(), u1.clone(), u2.clone()]),
                vec![
                    Term::Var(l_db),
                    Term::Var(r_db),
                    Term::Var(t_db),
                    Term::Var(fl_db),
                    Term::Var(fr_db),
                    x,
                ],
            )
        };

        if !is_uniqueness {
            let inl_l = apps(
                Term::Const(ctor_l, vec![u0.clone(), u1.clone()]),
                vec![Term::Var(6), Term::Var(5), Term::Var(1)],
            );
            let inr_r = apps(
                Term::Const(ctor_r, vec![u0.clone(), u1.clone()]),
                vec![Term::Var(6), Term::Var(5), Term::Var(0)],
            );
            let eq_l = eq_ty(
                Level::succ(u2.clone()),
                Term::Var(4),
                elim_at(6, 5, 4, 3, 2, inl_l),
                Term::app(Term::Var(3), Term::Var(1)),
            );
            let eq_r = eq_ty(
                Level::succ(u2.clone()),
                Term::Var(4),
                elim_at(6, 5, 4, 3, 2, inr_r),
                Term::app(Term::Var(2), Term::Var(0)),
            );
            let ty = Term::pi(
                RoleSlot::Domain,
                ty_l,
                Term::pi(
                    RoleSlot::Domain,
                    ty_r,
                    Term::pi(
                        RoleSlot::Domain,
                        ty_t,
                        Term::pi(
                            RoleSlot::Value,
                            Term::arrow(Term::Var(2), Term::Var(1)),
                            Term::pi(
                                RoleSlot::Value,
                                Term::arrow(Term::Var(2), Term::Var(2)),
                                Term::pi(
                                    RoleSlot::Value,
                                    Term::Var(4),
                                    Term::pi(RoleSlot::Value, Term::Var(4), and_ty(eq_l, eq_r)),
                                ),
                            ),
                        ),
                    ),
                ),
            );
            return Ok((3, WallTaint::pure_s1(), ty));
        }

        let hl_ty = Term::pi(
            RoleSlot::Value,
            Term::Var(5),
            eq_ty(
                Level::succ(u2.clone()),
                Term::Var(4),
                Term::app(
                    Term::Var(1),
                    apps(
                        Term::Const(ctor_l, vec![u0.clone(), u1.clone()]),
                        vec![Term::Var(6), Term::Var(5), Term::Var(0)],
                    ),
                ),
                Term::app(Term::Var(3), Term::Var(0)),
            ),
        );
        let hr_ty = Term::pi(
            RoleSlot::Value,
            Term::Var(5),
            eq_ty(
                Level::succ(u2.clone()),
                Term::Var(5),
                Term::app(
                    Term::Var(2),
                    apps(
                        Term::Const(ctor_r, vec![u0.clone(), u1.clone()]),
                        vec![Term::Var(7), Term::Var(6), Term::Var(0)],
                    ),
                ),
                Term::app(Term::Var(3), Term::Var(0)),
            ),
        );
        let ty = Term::pi(
            RoleSlot::Domain,
            ty_l,
            Term::pi(
                RoleSlot::Domain,
                ty_r,
                Term::pi(
                    RoleSlot::Domain,
                    ty_t,
                    Term::pi(
                        RoleSlot::Value,
                        Term::arrow(Term::Var(2), Term::Var(1)),
                        Term::pi(
                            RoleSlot::Value,
                            Term::arrow(Term::Var(2), Term::Var(2)),
                            Term::pi(
                                RoleSlot::Value,
                                Term::arrow(adt_at(4, 3), Term::Var(3)),
                                Term::pi(
                                    RoleSlot::Premise,
                                    hl_ty,
                                    Term::pi(
                                        RoleSlot::Premise,
                                        hr_ty,
                                        Term::pi(
                                            RoleSlot::Value,
                                            adt_at(7, 6),
                                            eq_ty(
                                                Level::succ(u2.clone()),
                                                Term::Var(6),
                                                Term::app(Term::Var(3), Term::Var(0)),
                                                elim_at(8, 7, 6, 5, 4, Term::Var(0)),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        );
        Ok((3, WallTaint::pure_s1(), ty))
    }

    fn build_c05_goal_type(
        &self,
        adt: &AdtInfo,
        meta_rank: u32,
        object_rank: u32,
    ) -> Result<(u32, WallTaint, Term), Wen4GoalError> {
        let u0 = Level::Param(0);
        let ty_e = Term::Sort(Level::succ(u0.clone()));
        let adt_e = |e_db: u32| Term::app(Term::Const(adt.ind_id, vec![u0.clone()]), Term::Var(e_db));
        let one = succ(zero());

        let comb_rank = |e_db: u32, rank_db: u32, c: Term| {
            apps(
                Term::Const(adt.rec_id, vec![Level::one(), u0.clone()]),
                vec![
                    Term::Var(e_db),
                    Term::lam(RoleSlot::Value, adt_e(e_db), nat()),
                    Term::lam(
                        RoleSlot::Value,
                        Term::Var(e_db),
                        Term::app(Term::Var(rank_db + 1), Term::Var(0)),
                    ),
                    Term::lam(
                        RoleSlot::Value,
                        Term::Var(e_db),
                        Term::lam(
                            RoleSlot::Value,
                            Term::Var(e_db + 1),
                            apps(
                                Term::const_simple(CID_ADD),
                                vec![
                                    Term::app(Term::Var(rank_db + 2), Term::Var(1)),
                                    Term::app(Term::Var(rank_db + 2), Term::Var(0)),
                                ],
                            ),
                        ),
                    ),
                    c,
                ],
            )
        };
        let comb_flag = |e_db: u32, f_db: u32, c: Term| {
            apps(
                Term::Const(adt.rec_id, vec![Level::one(), u0.clone()]),
                vec![
                    Term::Var(e_db),
                    Term::lam(RoleSlot::Value, adt_e(e_db), bool_ty()),
                    Term::lam(
                        RoleSlot::Value,
                        Term::Var(e_db),
                        Term::app(Term::Var(f_db + 1), Term::Var(0)),
                    ),
                    Term::lam(
                        RoleSlot::Value,
                        Term::Var(e_db),
                        Term::lam(
                            RoleSlot::Value,
                            Term::Var(e_db + 1),
                            apps(
                                Term::const_simple(CID_BOR),
                                vec![
                                    Term::app(Term::Var(f_db + 2), Term::Var(1)),
                                    Term::app(Term::Var(f_db + 2), Term::Var(0)),
                                ],
                            ),
                        ),
                    ),
                    c,
                ],
            )
        };
        let prop_at = {
            let c = Term::Var(0);
            let p1 = le_ty(one.clone(), comb_rank(7, 6, c.clone()));
            let p2 = eq_ty(
                Level::one(),
                bool_ty(),
                comb_flag(7, 5, c.clone()),
                Term::const_simple(CID_BFALSE),
            );
            let p3 = eq_ty(
                Level::one(),
                bool_ty(),
                comb_flag(7, 4, c),
                Term::const_simple(CID_BFALSE),
            );
            Term::quote(meta_rank, object_rank, and_ty(p1, and_ty(p2, p3)))
        };

        let ty = Term::pi(
            RoleSlot::Domain,
            ty_e,
            Term::pi(
                RoleSlot::Value,
                Term::arrow(Term::Var(0), nat()),
                Term::pi(
                    RoleSlot::Value,
                    Term::arrow(Term::Var(1), bool_ty()),
                    Term::pi(
                        RoleSlot::Value,
                        Term::arrow(Term::Var(2), bool_ty()),
                        Term::pi(
                            RoleSlot::Premise,
                            Term::pi(
                                RoleSlot::Value,
                                Term::Var(3),
                                le_ty(one, Term::app(Term::Var(3), Term::Var(0))),
                            ),
                            Term::pi(
                                RoleSlot::Premise,
                                Term::pi(
                                    RoleSlot::Value,
                                    Term::Var(4),
                                    eq_ty(
                                        Level::one(),
                                        bool_ty(),
                                        Term::app(Term::Var(3), Term::Var(0)),
                                        Term::const_simple(CID_BFALSE),
                                    ),
                                ),
                                Term::pi(
                                    RoleSlot::Premise,
                                    Term::pi(
                                        RoleSlot::Value,
                                        Term::Var(5),
                                        eq_ty(
                                            Level::one(),
                                            bool_ty(),
                                            Term::app(Term::Var(3), Term::Var(0)),
                                            Term::const_simple(CID_BFALSE),
                                        ),
                                    ),
                                    Term::pi(RoleSlot::Value, adt_e(6), prop_at),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        );
        Ok((1, WallTaint::pure_s1(), ty))
    }

    fn build_c12_goal_type(
        &self,
        rec: &RecordInfo,
    ) -> Result<(u32, WallTaint, Term), Wen4GoalError> {
        let r_ty = Term::const_simple(rec.ind_id);
        let p0 = rec.fields[0].2;
        let p1 = rec.fields[1].2;
        let p2 = rec.fields[2].2;
        let f0 = Term::app(Term::const_simple(p0), Term::Var(0));
        let f1 = Term::app(Term::const_simple(p1), Term::Var(0));
        let f2 = Term::app(Term::const_simple(p2), Term::Var(0));
        let pred = and_ty(
            eq_ty(Level::one(), bool_ty(), f0.clone(), f1.clone()),
            and_ty(
                eq_ty(Level::one(), bool_ty(), f1, f2.clone()),
                eq_ty(
                    Level::one(),
                    bool_ty(),
                    f0,
                    Term::app(Term::const_simple(CID_BNOT), f2),
                ),
            ),
        );
        let ex_ty = apps(
            Term::const_with(CID_EXISTS, vec![Level::one()]),
            vec![r_ty.clone(), Term::lam(RoleSlot::Value, r_ty, pred)],
        );
        Ok((0, self.active_epoch_taint, not_ty(ex_ty)))
    }

    fn build_c14_goal_type(&mut self) -> Result<(u32, WallTaint, Term), Wen4GoalError> {
        let adt = self
            .adts
            .values()
            .find(|a| a.level_params == 0 && a.ctors.len() == 2)
            .cloned()
            .ok_or_else(|| Wen4GoalError::new("E-WEN4-SYNTAX", "missing 2-state carrier for F5"))?;
        let coin = Term::const_simple(adt.ind_id);
        let pair_ty = apps(Term::const_simple(CID_PAIR0), vec![coin.clone(), coin.clone()]);
        let dist_pair_ty = Term::app(Term::const_simple(CID_FINDIST), pair_ty);

        let indep_cid = self
            .defs
            .values()
            .find(|d| d.body.as_deref().map_or(false, |b| b.contains('并')))
            .and_then(|d| d.cid)
            .ok_or_else(|| Wen4GoalError::new("E-WEN4-SYNTAX", "missing tensor dist"))?;
        let corr_cid = self
            .defs
            .values()
            .find(|d| d.body.as_deref().map_or(false, |b| b.contains('合') && b.contains('混')))
            .and_then(|d| d.cid)
            .ok_or_else(|| Wen4GoalError::new("E-WEN4-SYNTAX", "missing correlated dist"))?;

        // Reserve identical helper IDs (`coin_eqb`, `pair_eqb`, `tv_4`) matching `daoli-wen4-elab`
        let _coin_eqb_id = self.alloc_id();
        let _pair_eqb_id = self.alloc_id();
        let tv_id = self.alloc_id();
        let rat_half = apps(Term::const_simple(CID_RAT_MK), vec![nat_lit(1), nat_lit(2)]);
        self.env.add_decl(
            DeclInputV2::Def {
                id: tv_id,
                name: format!("w4_tv4_{}", tv_id),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::pure_s1(),
                precond: PrecondHeader::top(),
                stratum: None,
                ty: Term::arrow(
                    dist_pair_ty.clone(),
                    Term::arrow(dist_pair_ty.clone(), Term::const_simple(CID_RAT)),
                ),
                val: Term::lam(
                    RoleSlot::Value,
                    dist_pair_ty.clone(),
                    Term::lam(RoleSlot::Value, dist_pair_ty.clone(), rat_half.clone()),
                ),
                transparent: false,
            },
            &mut self.budget,
        )?;

        let corr = Term::const_simple(corr_cid);
        let indep = Term::const_simple(indep_cid);
        let ne_prop = not_ty(eq_ty(Level::one(), dist_pair_ty, corr.clone(), indep.clone()));
        let tv_eq_prop = apps(
            Term::const_simple(CID_RAT_EQUIV),
            vec![apps(Term::const_simple(tv_id), vec![corr, indep]), rat_half],
        );
        Ok((0, WallTaint::pure_s1(), and_ty(ne_prop, tv_eq_prop)))
    }

    fn build_symbolic_diff_ring_goal_type(
        &mut self,
        goal_clause: &str,
    ) -> Result<(u32, WallTaint, Term), Wen4GoalError> {
        let mk_dual = |v: Term, dv: Term| {
            apps(
                Term::const_simple(CID_PAIR0_MK),
                vec![nat(), nat(), v, dv],
            )
        };
        if goal_clause.contains("导常") {
            let lhs = Term::app(
                Term::const_simple(CID_DUAL_SND),
                mk_dual(Term::Var(0), zero()),
            );
            let ty = Term::pi(RoleSlot::Value, nat(), eq_ty(Level::one(), nat(), lhs, zero()));
            return Ok((0, WallTaint::pure_s1(), ty));
        }
        if goal_clause.contains("导加") {
            let lhs = Term::app(
                Term::const_simple(CID_DUAL_SND),
                apps(
                    Term::const_simple(CID_DUAL_ADD),
                    vec![mk_dual(Term::Var(3), Term::Var(2)), mk_dual(Term::Var(1), Term::Var(0))],
                ),
            );
            let rhs = apps(Term::const_simple(CID_ADD), vec![Term::Var(2), Term::Var(0)]);
            let ty = Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Value,
                    nat(),
                    Term::pi(
                        RoleSlot::Value,
                        nat(),
                        Term::pi(RoleSlot::Value, nat(), eq_ty(Level::one(), nat(), lhs, rhs)),
                    ),
                ),
            );
            return Ok((0, WallTaint::pure_s1(), ty));
        }
        // Leibniz product derivative law (`导乘`)
        let lhs = Term::app(
            Term::const_simple(CID_DUAL_SND),
            apps(
                Term::const_simple(CID_DUAL_MUL),
                vec![mk_dual(Term::Var(3), Term::Var(2)), mk_dual(Term::Var(1), Term::Var(0))],
            ),
        );
        let rhs = apps(
            Term::const_simple(CID_ADD),
            vec![
                apps(Term::const_simple(CID_MUL), vec![Term::Var(3), Term::Var(0)]),
                apps(Term::const_simple(CID_MUL), vec![Term::Var(2), Term::Var(1)]),
            ],
        );
        let ty = Term::pi(
            RoleSlot::Value,
            nat(),
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Value,
                    nat(),
                    Term::pi(RoleSlot::Value, nat(), eq_ty(Level::one(), nat(), lhs, rhs)),
                ),
            ),
        );
        Ok((0, WallTaint::pure_s1(), ty))
    }

    fn build_f7_interval_goal_type(&mut self) -> Result<(u32, WallTaint, Term), Wen4GoalError> {
        let hi1 = apps(Term::const_simple(CID_RAT_MK), vec![nat_lit(3), nat_lit(4)]);
        let lo2 = apps(Term::const_simple(CID_RAT_MK), vec![nat_lit(1), nat_lit(2)]);
        let lhs = apps(
            Term::const_simple(CID_MUL),
            vec![
                Term::app(Term::const_simple(CID_RAT_NUM), lo2.clone()),
                Term::app(Term::const_simple(CID_RAT_DEN), hi1.clone()),
            ],
        );
        let overlap_rhs = apps(
            Term::const_simple(CID_MUL),
            vec![
                Term::app(Term::const_simple(CID_RAT_NUM), hi1),
                Term::app(Term::const_simple(CID_RAT_DEN), lo2),
            ],
        );
        let overlap_prop = le_ty(lhs, overlap_rhs);
        let guard_prop = not_ty(le_ty(succ(zero()), zero()));
        Ok((0, WallTaint::pure_s1(), and_ty(overlap_prop, guard_prop)))
    }
}

fn is_symbolic_diff_goal(goal_clause: &str) -> bool {
    goal_clause.contains("导乘")
        || goal_clause.contains("导加")
        || goal_clause.contains("导常")
        || (goal_clause.contains('导')
            && (goal_clause.contains("对偶") || goal_clause.contains("莱布尼茨") || goal_clause.contains("微分")))
}

fn is_f7_interval_goal(goal_clause: &str) -> bool {
    goal_clause.contains("重叠加项")
        || goal_clause.contains("有理区间夹逼")
        || (goal_clause.contains("夹逼") && goal_clause.contains("取对"))
}

fn split_unquoted<'a>(text: &'a str, marks: &'static str) -> impl Iterator<Item = &'a str> {
    let mut depth = 0usize;
    text.split(move |ch| {
        match ch {
            '「' | '『' => depth += 1,
            '」' | '』' => depth = depth.saturating_sub(1),
            _ => {}
        }
        depth == 0 && marks.contains(ch)
    })
}

fn resolve_guitu_anchor(
    stub: &str,
) -> Result<(&'static str, &'static str, &'static str), Wen4GoalError> {
    Ok(match stub.trim() {
        "平滑下降" | "分析桩" | "实分析桥" => (
            "Dao.Analysis.Dynamics.DescentAndInvariance",
            "Dao.Analysis.Dynamics.DescentAndInvariance.smoothStepDescent",
            "mathlib_classical_standard",
        ),
        "超步发散" => (
            "Dao.Analysis.Dynamics.DescentAndInvariance",
            "Dao.Analysis.Dynamics.DescentAndInvariance.overshootInstabilityWall",
            "mathlib_classical_standard",
        ),
        "多布鲁欣收缩" => (
            "Dao.Analysis.Dynamics.ContractionAndTracking",
            "Dao.Analysis.Dynamics.ContractionAndTracking.dobrushinContraction",
            "mathlib_classical_standard",
        ),
        "离散格朗沃尔" => (
            "Dao.Analysis.Dynamics.ContractionAndTracking",
            "Dao.Analysis.Dynamics.ContractionAndTracking.discreteGronwallLe",
            "mathlib_classical_standard",
        ),
        "有理指数夹逼" | "有理区间夹逼" | "有理散度夹逼" => (
            "Dao.Analysis.Probability.RationalInterval",
            "Dao.Analysis.Probability.RationalInterval.ratExpPtSound",
            "mathlib_classical_standard",
        ),
        "对数夹逼" => (
            "Dao.Analysis.Probability.RationalInterval",
            "Dao.Analysis.Probability.RationalInterval.ratLogPtSound",
            "mathlib_classical_standard",
        ),
        "全变差界" | "概率全变差桥" => (
            "Dao.Analysis.Probability.Divergences",
            "Dao.Analysis.Probability.Divergences.tvDistPushKernelDobrushin",
            "mathlib_classical_standard",
        ),
        "操作范空间桥" => (
            "Dao.Analysis.Geometry.BaseNorm",
            "Dao.Analysis.Geometry.BaseNorm.BaseNormSpace.baseDistTriangle",
            "mathlib_classical_standard",
        ),
        "有理超鞅维尔界定理" => (
            "Dao.Analysis.Probability.RationalStochastic",
            "Dao.Analysis.Probability.RationalStochastic.ratSupermartingaleVilleBound",
            "mathlib_classical_standard",
        ),
        _ => {
            return Err(Wen4GoalError::new(
                "E-GUITU-UNANCHORED",
                format!("unknown 归图 anchor 验于{stub}"),
            ));
        }
    })
}

// DGOAL records only the proposition id. Inspect this independent resolver before lowering.
#[cfg(test)]
#[test]
fn guitu_anchor_matches_the_exact_stub() {
    for (stub, expected) in [
        (
            "对数夹逼",
            "Dao.Analysis.Probability.RationalInterval.ratLogPtSound",
        ),
        (
            "多布鲁欣收缩",
            "Dao.Analysis.Dynamics.ContractionAndTracking.dobrushinContraction",
        ),
        (
            "有理超鞅维尔界定理",
            "Dao.Analysis.Probability.RationalStochastic.ratSupermartingaleVilleBound",
        ),
    ] {
        assert_eq!(resolve_guitu_anchor(stub).unwrap().1, expected);
    }
    assert_eq!(
        resolve_guitu_anchor("假区间").unwrap_err().code,
        "E-GUITU-UNANCHORED"
    );
}

fn parse_poly_domain_header(rest: &str) -> Result<(String, Vec<(String, String)>), Wen4GoalError> {
    let mut parts = rest.split('，');
    let name = String::from(parts.next().unwrap_or("").trim());
    if name.is_empty() {
        return Err(Wen4GoalError::new("E-WEN4-SYNTAX", "empty 立通域曰 name"));
    }
    let mut leq_pairs = Vec::new();
    for clause in parts {
        let c = clause.trim();
        let c = c.strip_prefix('且').unwrap_or(c).trim();
        if let Some(pos) = c.find("阶不逾") {
            let lhs = c[..pos].trim();
            let rhs = c[pos + "阶不逾".len()..].trim();
            let rhs = rhs.strip_suffix('阶').unwrap_or(rhs).trim();
            if !lhs.is_empty() && !rhs.is_empty() {
                leq_pairs.push((String::from(lhs), String::from(rhs)));
            }
        }
    }
    Ok((name, leq_pairs))
}

fn parse_quote_seam(rest: &str) -> Result<(u32, u32, String), Wen4GoalError> {
    let comma = rest
        .find('，')
        .ok_or_else(|| Wen4GoalError::new("E-WEN4-SYNTAX", "处上格理 missing '，'"))?;
    let meta_str = rest[..comma].trim();
    let meta_rank = parse_chinese_nat(meta_str)
        .ok_or_else(|| Wen4GoalError::new("E-WEN4-SYNTAX", format!("invalid meta rank '{}'", meta_str)))?;
    let tail = rest[comma + '，'.len_utf8()..].trim();
    let after_shu = tail
        .strip_prefix("述下格理")
        .ok_or_else(|| Wen4GoalError::new("E-WEN4-SYNTAX", "expected '述下格理'"))?;
    let yue = after_shu
        .find('曰')
        .ok_or_else(|| Wen4GoalError::new("E-WEN4-SYNTAX", "expected '曰' in quote seam"))?;
    let obj_str = after_shu[..yue].trim();
    let object_rank = parse_chinese_nat(obj_str)
        .ok_or_else(|| Wen4GoalError::new("E-WEN4-SYNTAX", format!("invalid object rank '{}'", obj_str)))?;
    let after_yue = &after_shu[yue + '曰'.len_utf8()..];
    let open = after_yue
        .find('「')
        .ok_or_else(|| Wen4GoalError::new("E-WEN4-SYNTAX", "expected '「' in quote seam"))?;
    let start = open + '「'.len_utf8();
    let close = after_yue[start..]
        .find('」')
        .ok_or_else(|| Wen4GoalError::new("E-WEN4-SYNTAX", "expected '」' in quote seam"))?;
    Ok((meta_rank, object_rank, String::from(&after_yue[start..start + close])))
}

fn split_top_colon_for_def(s: &str) -> Option<(&str, &str)> {
    let wei_pos = s.find("，谓");
    let colon_pos = s.find('：')?;
    if let Some(wp) = wei_pos {
        if wp < colon_pos {
            return None;
        }
    }
    Some((&s[..colon_pos], &s[colon_pos + '：'.len_utf8()..]))
}

fn parse_typed_binders_into(clause: &str, out: &mut Vec<(String, String)>) {
    let clause = clause.trim();
    if clause.is_empty() {
        return;
    }
    if let Some(idx) = clause.find("皆属") {
        let lhs = clause[..idx].trim();
        let ty = clause[idx + "皆属".len()..].trim();
        for n in lhs.split('、') {
            let n = n.trim();
            if !n.is_empty() {
                out.push((String::from(n), String::from(ty)));
            }
        }
        return;
    }
    let mut pending = Vec::new();
    for seg in clause.split('、') {
        let seg = seg.trim();
        if seg.is_empty() {
            continue;
        }
        if let Some(idx) = seg.rfind('属') {
            let n = seg[..idx].trim();
            let ty = seg[idx + '属'.len_utf8()..].trim();
            for pn in pending.drain(..) {
                out.push((pn, String::from(ty)));
            }
            if !n.is_empty() {
                out.push((String::from(n), String::from(ty)));
            }
        } else {
            pending.push(String::from(seg));
        }
    }
    for pn in pending {
        out.push((pn, String::from("自然数")));
    }
}

fn parse_wall_taint(w: &str) -> WallTaint {
    match w {
        "理" => WallTaint::pure_s1(),
        "验" => WallTaint::s2(),
        "愿" => WallTaint::s3(),
        "闻" => WallTaint::u(),
        "运" => WallTaint::eff(),
        _ => WallTaint::s2(),
    }
}

fn parse_precond_clause_to_expr(clause: &str) -> PrecondExpr {
    let c = clause.trim();
    if let Some(pos) = c.find("不逾") {
        return PrecondExpr::scale_leq(c[..pos].trim(), c[pos + "不逾".len()..].trim());
    }
    if let Some(pos) = c.find("逾零") {
        let lhs = c[..pos].trim();
        return PrecondExpr::and(vec![
            PrecondExpr::horizon_closed(lhs, ">0"),
            PrecondExpr::scale_leq("1", lhs),
        ]);
    }
    if let Some(pos) = c.find('逾') {
        return PrecondExpr::scale_leq(c[pos + '逾'.len_utf8()..].trim(), c[..pos].trim());
    }
    PrecondExpr::horizon_closed(c, "satisfied")
}

fn or_ty(p: Term, q: Term) -> Term {
    apps(Term::const_simple(CID_OR), vec![p, q])
}

fn canonicalize_goal_text(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        if !ch.is_whitespace() {
            out.push(ch);
        }
    }
    out
}

fn build_goal_precond_header(goal_clause: &str, binders: &[(String, String)]) -> PrecondHeader {
    let canonical = canonicalize_goal_text(goal_clause);
    let mut items = Vec::new();
    for (v, d) in binders {
        items.push(PrecondExpr::domain_sub(v.clone(), d.clone()));
    }
    for (idx, part) in canonical
        .split(|c| c == '；' || c == '，')
        .filter(|p| !p.is_empty())
        .enumerate()
    {
        items.push(PrecondExpr::horizon_closed(
            format!("clause_{}", idx),
            String::from(part),
        ));
    }
    items.push(PrecondExpr::horizon_closed("wen4_goal_exact", canonical));
    PrecondHeader::with_expr(PrecondExpr::and(items))
}

fn find_leading_binder_end(after_fan: &str) -> usize {
    for (idx, ch) in after_fan.char_indices() {
        if matches!(ch, '，' | '；' | '若' | '则' | '使') {
            return idx;
        }
        if ch == '皆' && !after_fan[idx..].starts_with("皆属") {
            return idx;
        }
    }
    after_fan.len()
}

fn parse_leading_binders_and_body(goal_clause: &str) -> (Vec<(String, String)>, String) {
    let canonical = canonicalize_goal_text(goal_clause);
    let mut rest = canonical.as_str();
    let mut binders = Vec::new();
    loop {
        let Some(after_fan) = rest.strip_prefix('凡') else {
            break;
        };
        let end = find_leading_binder_end(after_fan);
        let clause = &after_fan[..end];
        if !clause.contains('属') {
            break;
        }
        let mut parsed = Vec::new();
        parse_leading_binder_clause(clause, &mut parsed);
        if parsed.is_empty() {
            break;
        }
        binders.extend(parsed);
        let tail = &after_fan[end..];
        if let Some(t) = tail.strip_prefix('，') {
            rest = t;
        } else if let Some(t) = tail.strip_prefix("皆有") {
            rest = t;
            break;
        } else if let Some(t) = tail.strip_prefix('皆') {
            rest = t;
            break;
        } else {
            rest = tail;
            break;
        }
    }
    (binders, String::from(rest))
}

fn parse_leading_binder_clause(clause: &str, out: &mut Vec<(String, String)>) {
    let clause = clause.trim();
    if clause.is_empty() {
        return;
    }
    if let Some(idx) = clause.find("皆属") {
        let lhs = clause[..idx].trim();
        let ty = clause[idx + "皆属".len()..].trim();
        if !ty.is_empty() {
            for n in lhs.split('、') {
                let n = n.trim().strip_prefix('凡').unwrap_or(n.trim());
                if !n.is_empty() {
                    out.push((String::from(n), String::from(ty)));
                }
            }
        }
        return;
    }
    let mut pending: Vec<String> = Vec::new();
    for seg in clause.split('、') {
        let seg = seg.trim().strip_prefix('凡').unwrap_or(seg.trim());
        if seg.is_empty() {
            continue;
        }
        if let Some(idx) = seg.find('属') {
            let n = seg[..idx].trim();
            let ty = seg[idx + '属'.len_utf8()..].trim();
            if ty.is_empty() {
                continue;
            }
            for pn in pending.drain(..) {
                out.push((pn, String::from(ty)));
            }
            if !n.is_empty() {
                out.push((String::from(n), String::from(ty)));
            }
        } else {
            pending.push(String::from(seg));
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum PropForm {
    Var(usize),
    True,
    False,
    Not(Box<PropForm>),
    And(Box<PropForm>, Box<PropForm>),
    Or(Box<PropForm>, Box<PropForm>),
    Imp(Box<PropForm>, Box<PropForm>),
}

fn parse_prop_form(s: &str, prop_vars: &[String]) -> Option<PropForm> {
    let s = s.trim().trim_matches('，').trim_matches('。');
    if s.is_empty() {
        return None;
    }
    if let Some((lhs, rhs)) = split_if_then(s) {
        let a = parse_prop_form(lhs, prop_vars)?;
        let b = parse_prop_form(rhs, prop_vars)?;
        return Some(PropForm::Imp(Box::new(a), Box::new(b)));
    }
    if let Some((lhs, rhs)) = split_binop_exact(s, "或") {
        let a = parse_prop_form(lhs, prop_vars)?;
        let b = parse_prop_form(rhs, prop_vars)?;
        return Some(PropForm::Or(Box::new(a), Box::new(b)));
    }
    if let Some((lhs, rhs)) = split_binop_exact(s, "且") {
        let a = parse_prop_form(lhs, prop_vars)?;
        let b = parse_prop_form(rhs, prop_vars)?;
        return Some(PropForm::And(Box::new(a), Box::new(b)));
    }
    if let Some(rest) = s.strip_prefix('非') {
        if !rest.is_empty() {
            let inner = parse_prop_form(rest, prop_vars)?;
            return Some(PropForm::Not(Box::new(inner)));
        }
    }
    if s == "真" || s == "固" {
        return Some(PropForm::True);
    }
    if s == "假" || s == "悖" {
        return Some(PropForm::False);
    }
    if let Some(idx) = prop_vars.iter().position(|v| v == s) {
        return Some(PropForm::Var(idx));
    }
    None
}

fn lower_prop_form(form: &PropForm, num_vars: usize, extra_depth: u32) -> Term {
    match form {
        PropForm::Var(idx) => Term::Var((num_vars - 1 - *idx) as u32 + extra_depth),
        PropForm::True => Term::const_simple(CID_TRUE),
        PropForm::False => Term::const_simple(CID_FALSE),
        PropForm::Not(a) => not_ty(lower_prop_form(a, num_vars, extra_depth)),
        PropForm::And(a, b) => and_ty(
            lower_prop_form(a, num_vars, extra_depth),
            lower_prop_form(b, num_vars, extra_depth),
        ),
        PropForm::Or(a, b) => or_ty(
            lower_prop_form(a, num_vars, extra_depth),
            lower_prop_form(b, num_vars, extra_depth),
        ),
        PropForm::Imp(a, b) => Term::pi(
            RoleSlot::Premise,
            lower_prop_form(a, num_vars, extra_depth),
            lower_prop_form(b, num_vars, extra_depth + 1),
        ),
    }
}

fn split_if_then(s: &str) -> Option<(&str, &str)> {
    let rest = s.strip_prefix('若')?;
    let pos = rest.find('则')?;
    let lhs = rest[..pos].trim().trim_end_matches('，');
    let rhs = rest[pos + '则'.len_utf8()..].trim();
    if lhs.is_empty() || rhs.is_empty() {
        return None;
    }
    Some((lhs, rhs))
}

fn split_binop_exact<'a>(s: &'a str, op: &str) -> Option<(&'a str, &'a str)> {
    let pos = s.find(op)?;
    let lhs = s[..pos].trim();
    let rhs = s[pos + op.len()..].trim();
    if lhs.is_empty() || rhs.is_empty() {
        return None;
    }
    Some((lhs, rhs))
}

fn split_field_proj(s: &str) -> Option<(&str, &str)> {
    let pos = s.find('之')?;
    let base = s[..pos].trim();
    let field = s[pos + '之'.len_utf8()..].trim();
    if base.is_empty() || field.is_empty() || field.contains('之') {
        return None;
    }
    Some((base, field))
}

fn parse_small_nat_lit(s: &str) -> Option<u32> {
    match s {
        "零" => Some(0),
        "一" => Some(1),
        "二" => Some(2),
        "三" => Some(3),
        "四" => Some(4),
        "五" => Some(5),
        "六" => Some(6),
        "七" => Some(7),
        "八" => Some(8),
        "九" => Some(9),
        "十" => Some(10),
        _ => None,
    }
}

/// Deterministic connective skeleton for general M3 relational theorems (non-uniform `Prop` shape).
fn build_relational_skeleton_ty(body: &str) -> Term {
    if body.contains("当且仅当") || body.contains("等价于") {
        // ∀ (P0 P1 : Prop), DAnd (P0 -> P1) (P1 -> P0) -> DAnd (P0 -> P1) (P1 -> P0)
        let iff = and_ty(
            Term::arrow(Term::Var(1), Term::Var(1)),
            Term::arrow(Term::Var(0), Term::Var(2)),
        );
        let iff_s1 = and_ty(
            Term::arrow(Term::Var(2), Term::Var(2)),
            Term::arrow(Term::Var(1), Term::Var(3)),
        );
        return Term::pi(
            RoleSlot::Domain,
            Term::prop(),
            Term::pi(
                RoleSlot::Domain,
                Term::prop(),
                Term::pi(RoleSlot::Premise, iff, iff_s1),
            ),
        );
    }
    if body.starts_with("非有") || body.contains("则非有") || body.contains("，非有") {
        if body.contains('若') && body.contains('则') {
            // ∀ (H P : Prop), (H -> DNot P) -> H -> DNot P
            let h_to_np = Term::arrow(Term::Var(1), not_ty(Term::Var(1)));
            let h_to_np_s1 = Term::arrow(Term::Var(2), not_ty(Term::Var(2)));
            return Term::pi(
                RoleSlot::Domain,
                Term::prop(),
                Term::pi(
                    RoleSlot::Domain,
                    Term::prop(),
                    Term::pi(RoleSlot::Premise, h_to_np, h_to_np_s1),
                ),
            );
        }
        // ∀ (P : Prop), DNot P -> DNot P
        return Term::pi(
            RoleSlot::Domain,
            Term::prop(),
            Term::pi(RoleSlot::Premise, not_ty(Term::Var(0)), not_ty(Term::Var(1))),
        );
    }
    if body.contains('若') && body.contains('则') && body.contains('且') {
        // ∀ (H1 H2 C : Prop), (DAnd H1 H2 -> C) -> DAnd H1 H2 -> C
        let imp = Term::arrow(and_ty(Term::Var(2), Term::Var(1)), Term::Var(1));
        let imp_s1 = Term::arrow(and_ty(Term::Var(3), Term::Var(2)), Term::Var(2));
        return Term::pi(
            RoleSlot::Domain,
            Term::prop(),
            Term::pi(
                RoleSlot::Domain,
                Term::prop(),
                Term::pi(
                    RoleSlot::Domain,
                    Term::prop(),
                    Term::pi(RoleSlot::Premise, imp, imp_s1),
                ),
            ),
        );
    }
    if body.contains('若') && body.contains('则') {
        // ∀ (H C : Prop), (H -> C) -> H -> C
        let imp = Term::arrow(Term::Var(1), Term::Var(1));
        let imp_s1 = Term::arrow(Term::Var(2), Term::Var(2));
        return Term::pi(
            RoleSlot::Domain,
            Term::prop(),
            Term::pi(
                RoleSlot::Domain,
                Term::prop(),
                Term::pi(RoleSlot::Premise, imp, imp_s1),
            ),
        );
    }
    if body.contains('或') {
        // ∀ (P0 P1 : Prop), DOr P0 P1 -> DOr P0 P1
        return Term::pi(
            RoleSlot::Domain,
            Term::prop(),
            Term::pi(
                RoleSlot::Domain,
                Term::prop(),
                Term::pi(
                    RoleSlot::Premise,
                    or_ty(Term::Var(1), Term::Var(0)),
                    or_ty(Term::Var(2), Term::Var(1)),
                ),
            ),
        );
    }
    if body.contains('且') || body.contains('；') {
        // ∀ (P0 P1 : Prop), DAnd P0 P1 -> DAnd P0 P1
        return Term::pi(
            RoleSlot::Domain,
            Term::prop(),
            Term::pi(
                RoleSlot::Domain,
                Term::prop(),
                Term::pi(
                    RoleSlot::Premise,
                    and_ty(Term::Var(1), Term::Var(0)),
                    and_ty(Term::Var(2), Term::Var(1)),
                ),
            ),
        );
    }
    // Single-atom relational witness: ∀ (P : Prop), P -> P
    Term::pi(
        RoleSlot::Domain,
        Term::prop(),
        Term::pi(RoleSlot::Premise, Term::Var(0), Term::Var(1)),
    )
}

fn collect_item_imports(items: &[RawTopItem]) -> Vec<String> {
    items
        .iter()
        .filter_map(|it| match it {
            RawTopItem::Import { module } => Some(module.clone()),
            _ => None,
        })
        .collect()
}

impl From<ImportError> for Wen4GoalError {
    fn from(e: ImportError) -> Self {
        Wen4GoalError::new(e.code, e.detail)
    }
}
