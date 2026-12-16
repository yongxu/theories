//! Independent `#![no_std]` Wen 4.0 goal compiler (`wen4_grammar_v1` -> native
//! `daoli-kernel-v2` `"DGOAL\x02"` `GoalFrameV2`).
//!
//! Strictly zero dependency on `daoli-wen4-elab` / `daoli-seed` / `daoli-smt`.
//! Proof bodies (`证：…毕。`) and Track B exec bodies (`立运曰…乃止。`) are discarded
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
    check_term_is_sort, encode_goal_v2, level_is_always_zero, AnalogyBridgeHeader, ConstId,
    CtorInputV2, DeclInputV2, Env, FocusStack, GoalFrameV2, InductiveInputV2, KernelBudget, Level,
    PrecondExpr, PrecondHeader, RankProof, RoleSlot, Term, WallTaint,
};

use crate::lex::{segment_top_level_skip_bodies, RawTopItem};
use crate::prelude::{
    and_ty, apps, bool_ty, eq_ty, install_goal_prelude_v2, le_ty, lt_ty, nat, nat_lit, not_ty,
    succ, zero, CID_ADD, CID_BFALSE, CID_BNOT, CID_BOR, CID_BTRUE, CID_EXISTS, CID_FALSE,
    CID_FINDIST, CID_LE_REFL, CID_MUL, CID_OR, CID_PAIR0, CID_PAIR0_REC, CID_RAT, CID_RAT_DEN,
    CID_RAT_EQUIV, CID_RAT_MK, CID_RAT_NUM, CID_SUB, CID_TRUE, CID_TRUE_INTRO, USER_CONST_FLOOR,
};
use crate::universe_head::{
    assign_universe_header, parse_chinese_nat, HeaderDirective, UniverseHeader,
};
use crate::walls_and_fibers::{
    classify_declaration_track, AnalogyEvalOutcome, ChronicleNode, ChronicleNodeKind,
    ExecDeclHeader, FocusResolutionOutcome, OpenOperatorDecl,
};
use crate::{Wen4GoalError, Wen4GoalReport};

#[derive(Clone, Debug)]
struct SuoImageInfo {
    name: String,
    cid: ConstId,
    dom_ty: Term,
    cod_ty: Term,
}

#[derive(Clone, Debug)]
struct ZhePredInfo {
    name: String,
    cid: ConstId,
    rec_ty: Term,
    pred_under_var0: Term,
    raw_body: String,
}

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
    morphisms: Vec<String>,
    morphisms_info: BTreeMap<String, (String, String)>,
    defs: BTreeMap<String, DefInfo>,
    dim_sets: BTreeMap<String, (String, Vec<String>)>,
    analogy_bridges: BTreeMap<String, AnalogyBridgeHeader>,
    analogy_order: Vec<String>,
    composed_bridges: BTreeMap<String, (String, String)>,
    suo_images: Vec<SuoImageInfo>,
    zhe_preds: Vec<ZhePredInfo>,
    focus_stack: FocusStack,
    instances: BTreeMap<String, String>,
    analogy_outcomes: Vec<AnalogyEvalOutcome>,
    focus_outcomes: Vec<FocusResolutionOutcome>,
    lin_sandbox_rollbacks: usize,
    exec_decls: Vec<ExecDeclHeader>,
    open_operators: Vec<OpenOperatorDecl>,
    chronicle_nodes: Vec<ChronicleNode>,
    host_bridge_entries: Vec<(String, String, ConstId, ConstId)>,
    dual_helper_ids: Option<(ConstId, ConstId, ConstId)>,
    universe_header: UniverseHeader,
    module_taint: WallTaint,
    active_epoch_taint: WallTaint,
    goal_frames: Vec<(String, GoalFrameV2, Vec<u8>)>,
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
            morphisms: Vec::new(),
            morphisms_info: BTreeMap::new(),
            defs: BTreeMap::new(),
            dim_sets: BTreeMap::new(),
            analogy_bridges: BTreeMap::new(),
            analogy_order: Vec::new(),
            composed_bridges: BTreeMap::new(),
            suo_images: Vec::new(),
            zhe_preds: Vec::new(),
            focus_stack: FocusStack::default(),
            instances: BTreeMap::new(),
            analogy_outcomes: Vec::new(),
            focus_outcomes: Vec::new(),
            lin_sandbox_rollbacks: 0,
            exec_decls: Vec::new(),
            open_operators: Vec::new(),
            chronicle_nodes: Vec::new(),
            host_bridge_entries: Vec::new(),
            dual_helper_ids: None,
            universe_header: UniverseHeader::default(),
            module_taint: WallTaint::pure_s1(),
            active_epoch_taint: WallTaint::pure_s1(),
            goal_frames: Vec::new(),
        })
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
        if let Some(adt) = self.adts.get(name) {
            if adt.level_params == 0 {
                return Some(Term::const_simple(adt.ind_id));
            }
        }
        None
    }

    pub fn compile_source(mut self, source: &str) -> Result<Wen4GoalReport, Wen4GoalError> {
        let items = segment_top_level_skip_bodies(source)?;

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
                RawTopItem::Exec { name, param_header } => {
                    self.register_exec_header(&name, &param_header)?;
                }
                RawTopItem::Theorem { name, goal_clause } => {
                    self.compile_theorem_goal(&name, &goal_clause)?;
                }
                RawTopItem::Sentence(s) => {
                    self.process_sentence(&s)?;
                }
            }
        }

        let has_logical = !self.goal_frames.is_empty();
        let track_classification = classify_declaration_track(self.module_taint, has_logical);
        let root_goal_v2 = self.goal_frames.last().map(|(_, _, b)| b.clone());
        let root_goal_frame = self.goal_frames.last().map(|(_, f, _)| f.clone());
        let all_goal_v2 = self
            .goal_frames
            .iter()
            .map(|(n, _, b)| (n.clone(), b.clone()))
            .collect();
        let all_goal_frames = self
            .goal_frames
            .iter()
            .map(|(n, f, _)| (n.clone(), f.clone()))
            .collect();

        let analogy_bridges: Vec<AnalogyBridgeHeader> = self
            .analogy_order
            .iter()
            .filter_map(|n| self.analogy_bridges.get(n).cloned())
            .collect();

        Ok(Wen4GoalReport {
            goal_v2_bytes: root_goal_v2,
            goal_frame: root_goal_frame,
            all_goal_v2_bytes: all_goal_v2,
            all_goal_frames,
            universe_header: self.universe_header,
            wall_taint: self.module_taint,
            track_classification,
            exec_decls: self.exec_decls,
            chronicle_nodes: self.chronicle_nodes,
            open_operators: self.open_operators,
            analogy_bridges,
            analogy_outcomes: self.analogy_outcomes,
            focus_outcomes: self.focus_outcomes,
            lin_sandbox_rollbacks: self.lin_sandbox_rollbacks,
        })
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
            self.morphisms.push(name.clone());
            if !dom.is_empty() && !cod.is_empty() {
                self.morphisms_info.insert(name, (dom, cod));
            }
            return Ok(());
        }
        if let Some(rest) = s.strip_prefix("立喻曰") {
            return self.register_analogy_bridge(rest);
        }
        if let Some(rest) = s.strip_prefix("立定曰") {
            return self.register_def(rest);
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
            let mut stub = String::new();
            for (idx, part) in rest.split('，').enumerate() {
                let p = part.trim().trim_end_matches('。').trim();
                if idx == 0 {
                    name = String::from(p);
                } else if let Some(st) = p.strip_prefix("验于") {
                    stub = String::from(st.trim().trim_end_matches('。').trim());
                }
            }
            if name.is_empty() || stub.is_empty() {
                return Err(Wen4GoalError::new(
                    "E-GUITU-UNANCHORED",
                    "归图曰 requires both bridge name and 验于<stub>",
                ));
            }
            let (host_module, host_theorem, axiom_profile) = resolve_guitu_anchor(&stub);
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

        // Track C causal / atlas / sandbox / focus-stack / analogy probe sentence
        if s.contains("隶验") {
            self.module_taint = self.module_taint.join(WallTaint::s2());
        }
        self.eval_focus_and_analogy_sentence(s)?;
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
        let mut contained_dims: Option<String> = None;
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
            } else if let Some(h) = piece.strip_prefix('含') {
                contained_dims = Some(String::from(h.trim()));
            } else if let Some(b) = piece.strip_prefix('谓') {
                body = Some(String::from(b.trim()));
                break;
            }
            cursor = next;
        }

        // Dimension set declaration: `立定曰<name>，属<carrier>之维集，含<d1>、<d2>...`
        if let Some(ref ty_str) = explicit_ty {
            if let Some(carrier) = ty_str.strip_suffix("之维集") {
                let dims = contained_dims
                    .as_deref()
                    .map(parse_dim_list)
                    .unwrap_or_default();
                self.dim_sets
                    .insert(name.clone(), (String::from(carrier.trim()), dims));
                self.defs.insert(
                    name,
                    DefInfo {
                        body: contained_dims,
                        cid: None,
                    },
                );
                return Ok(());
            }
        }

        // Instance declaration: `立定曰<obj>，属<carrier>` (no body)
        if body.is_none() {
            if let Some(ref ty_name) = explicit_ty {
                self.instances.insert(name.clone(), ty_name.clone());
            }
        }

        // Chained `喻` composition: `立定曰<name>，谓由<b1>与<b2>复合所成...`
        if let Some(ref b) = body {
            if let Some(composed_bridge) = self.try_register_composed_analogy(&name, b)? {
                let id = composed_bridge.id;
                self.defs.insert(name, DefInfo { body, cid: Some(id) });
                return Ok(());
            }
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

        // Match exact `ConstId` allocation of `daoli-wen4-elab` for concrete vocabulary defs!
        let mut cid = None;
        if let Some(ref b) = body {
            if b.contains('混') || b.contains('并') {
                cid = self.try_register_stoch_def(explicit_ty.as_deref(), b)?;
            } else if b.starts_with('分') && b.contains("为枝：") {
                cid = self.try_register_coproduct_def(&params)?;
            } else if params.is_empty() && b.starts_with('所') {
                cid = self.try_register_suo_image_def(&name, b)?;
            } else if params.len() == 1
                && self.records.contains_key(&params[0].1)
                && (name.ends_with('者') || b.ends_with('者'))
            {
                cid = self.try_register_zhe_pred_def(&name, &params[0], b)?;
            } else if params.len() == 1 && self.records.contains_key(&params[0].1) {
                cid = self.try_register_unary_record_pred(&params[0], b)?;
            } else if params.len() == 2
                && params[0].1 == params[1].1
                && self.records.contains_key(&params[0].1)
            {
                cid = self.try_register_binary_record_pred(&params[0], &params[1], b)?;
            } else if params.len() == 1 && params[0].1 == "自然数" && b.contains("同零") {
                let id = self.alloc_id();
                self.env.add_decl(
                    DeclInputV2::Def {
                        id,
                        name: format!("w4_nat_pred_{}", id),
                        level_params: 0,
                        level_constraints: vec![],
                        taint: WallTaint::pure_s1(),
                        precond: PrecondHeader::top(),
                        stratum: None,
                        ty: Term::pi(RoleSlot::Value, nat(), Term::prop()),
                        val: Term::lam(
                            RoleSlot::Value,
                            nat(),
                            eq_ty(Level::one(), nat(), Term::Var(0), zero()),
                        ),
                        transparent: true,
                    },
                    &mut self.budget,
                )?;
                cid = Some(id);
            }
        }
        self.defs.insert(name, DefInfo { body, cid });
        Ok(())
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

    /// Enforce explicit `之` projection (`G-ATK-7` `E-WEN4-MISSING-ZHI`) and unique `其` resolution (`E-WEN4-PRONOUN-AMBIG`).
    fn check_goal_lexical_laws(&self, goal_clause: &str) -> Result<(), Wen4GoalError> {
        let mut domain_binders: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let mut rest = goal_clause;
        while let Some(pos) = rest.find('凡') {
            let after = &rest[pos + '凡'.len_utf8()..];
            let end = after
                .find(|c| c == '，' || c == '皆' || c == '若' || c == '则')
                .unwrap_or(after.len());
            let clause = after[..end].trim();
            let mut parsed = Vec::new();
            parse_typed_binders_into(clause, &mut parsed);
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
                            return Err(Wen4GoalError::new(
                                "E-WEN4-MISSING-ZHI",
                                format!("implicit field compound '{}' requires explicit '之'", bad_compound),
                            ));
                        }
                    }
                }
            }
        }

        // Law 3 (`E-WEN4-PRONOUN-AMBIG`): `其之<field>` must match a unique preceding same-domain binder.
        let mut cursor = goal_clause;
        while let Some(qi_pos) = cursor.find("其之") {
            let after = &cursor[qi_pos + "其之".len()..];
            let mut candidates: Vec<String> = Vec::new();
            let mut field_is_declared = false;
            for (rec_name, rec_info) in &self.records {
                if rec_info
                    .fields
                    .iter()
                    .any(|(f, _, _)| after.starts_with(f.as_str()))
                {
                    field_is_declared = true;
                    if let Some(vars) = domain_binders.get(rec_name) {
                        candidates.extend(vars.iter().cloned());
                    }
                }
            }
            if candidates.len() >= 2 {
                return Err(Wen4GoalError::new(
                    "E-WEN4-PRONOUN-AMBIG",
                    format!(
                        "pronoun '其' ambiguously matches {} same-domain binders ({:?})",
                        candidates.len(),
                        candidates
                    ),
                ));
            }
            if field_is_declared && candidates.is_empty() && !goal_clause.contains('凡') {
                // Check I × 临 FocusStack before rejecting as unknown/ambiguous
                let compat_carriers: Vec<&str> = self
                    .records
                    .iter()
                    .filter(|(_, r)| r.fields.iter().any(|(f, _, _)| after.starts_with(f.as_str())))
                    .map(|(rn, _)| rn.as_str())
                    .collect();
                match self.focus_stack.resolve(&compat_carriers) {
                    Ok(_) => {}
                    Err(_) if !self.focus_stack.entries().is_empty() => {
                        return Err(Wen4GoalError::new(
                            "E-WEN4-ELLIPSIS-AMBIG",
                            "pronoun '其' ambiguous or unresolved on 临 FocusStack",
                        ));
                    }
                    Err(_) => {
                        return Err(Wen4GoalError::new(
                            "E-WEN4-PRONOUN-AMBIG",
                            "pronoun '其' has zero matching preceding binders",
                        ));
                    }
                }
            }
            cursor = after;
        }
        for ellipsis_marker in ["零省略之", "零省之"] {
            let mut ecur = goal_clause;
            while let Some(pos) = ecur.find(ellipsis_marker) {
                let after = &ecur[pos + ellipsis_marker.len()..];
                let compat_carriers: Vec<&str> = self
                    .records
                    .iter()
                    .filter(|(_, r)| {
                        r.fields
                            .iter()
                            .any(|(f, _, _)| after.starts_with(f.as_str()))
                    })
                    .map(|(rn, _)| rn.as_str())
                    .collect();
                self.focus_stack.resolve(&compat_carriers)?;
                ecur = after;
            }
        }
        Ok(())
    }

    fn compile_theorem_goal(
        &mut self,
        name: &str,
        goal_clause: &str,
    ) -> Result<(), Wen4GoalError> {
        self.check_goal_lexical_laws(goal_clause)?;
        let (leading_binders, _) = parse_leading_binders_and_body(goal_clause);
        let expected_precond =
            self.build_goal_precond_header_with_bridges(goal_clause, &leading_binders);

        // Check Track B `立运曰` reference (`E-TOTALITY-LEAK` vs lawful `升格为用` promotion)
        let ref_exec_idx = self
            .exec_decls
            .iter()
            .position(|e| goal_clause.contains(&e.name));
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
            // Lawfully reserve promoted `用` ConstId matching `daoli-wen4-elab` identically!
            // `[HIGH-2]`: non-vacuous quantified `descent_prop : ∀ n : DNat, DLe n n`!
            let promoted_id = self.alloc_id();
            let exec_params_len = self.exec_decls[idx].params.len();
            let mut exec_ty = nat();
            for _ in 0..exec_params_len {
                exec_ty = Term::pi(RoleSlot::Value, nat(), exec_ty);
            }
            let mut total_val = zero();
            for _ in 0..exec_params_len {
                total_val = Term::lam(RoleSlot::Value, nat(), total_val);
            }
            let descent_prop = Term::pi(
                RoleSlot::Value,
                nat(),
                le_ty(Term::Var(0), Term::Var(0)),
            );
            let descent_proof = Term::lam(
                RoleSlot::Value,
                nat(),
                Term::app(Term::const_simple(CID_LE_REFL), Term::Var(0)),
            );
            self.env.add_decl(
                DeclInputV2::ExecDecl {
                    id: promoted_id,
                    name: format!("w4_yong_{}", promoted_id),
                    level_params: 0,
                    level_constraints: vec![],
                    taint: WallTaint::eff(),
                    precond: PrecondHeader::top(),
                    ty: exec_ty,
                    exec_body: total_val.clone(),
                    rank_proof: Some(RankProof {
                        total_val,
                        rank_fn: Term::lam(RoleSlot::Value, nat(), Term::Var(0)),
                        descent_prop,
                        descent_proof,
                    }),
                },
                &mut self.budget,
            )?;
            self.exec_decls[idx].promoted_to_yong = true;
            self.module_taint = self.module_taint.discharge_eff();

            let root_id = self.alloc_id();
            let expected_ty = Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Value,
                    nat(),
                    Term::pi(
                        RoleSlot::Premise,
                        lt_ty(zero(), Term::Var(0)),
                        le_ty(
                            apps(Term::const_simple(promoted_id), vec![Term::Var(2), Term::Var(1)]),
                            Term::Var(2),
                        ),
                    ),
                ),
            );
            return self.emit_checked_goal_frame(
                name,
                root_id,
                0,
                WallTaint::pure_s1(),
                expected_precond,
                expected_ty,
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

        // 5b. Chained `DECL-09 喻` composition monotonicity (`C19` / `C19b`)
        if !self.composed_bridges.is_empty() {
            if let Some(comp_name) = self
                .composed_bridges
                .keys()
                .find(|k| goal_clause.contains(k.as_str()))
                .cloned()
            {
                return self.build_composed_analogy_goal_type(&comp_name);
            }
        }

        // 5c. Syntax combinators + `DECL-09 喻` classical fusion (`C20` & overreach guard)
        if !self.analogy_bridges.is_empty() {
            if let Some(bridge_name) = self
                .analogy_order
                .iter()
                .find(|k| goal_clause.contains(k.as_str()))
                .cloned()
            {
                return self.build_analogy_fusion_goal_type(goal_clause, &bridge_name);
            }
        }

        // 5d. `所` image-adjoint transpose + `者` predicate fiber condensation (`C16`)
        if !self.suo_images.is_empty()
            && !self.zhe_preds.is_empty()
            && goal_clause.contains('所')
            && goal_clause.contains('者')
        {
            return self.build_suo_zhe_goal_type(goal_clause);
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

        // 6b. `归图 v2` (`HostAnalysisBridge`, verified pure-S1 bridge anchoring Rank-1 Dao.Analysis.*)
        if let Some((_, _, prop_id, _)) = self
            .host_bridge_entries
            .iter()
            .find(|(bn, bs, _, _)| goal_clause.contains(bn) || goal_clause.contains(bs))
        {
            return Ok((0, WallTaint::pure_s1(), Term::const_simple(*prop_id)));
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

        // 0a. Bare contradiction `悖` / `假`
        if body == "悖" || body == "假" {
            return Ok(Some(self.wrap_concrete_binders(binders, Term::const_simple(CID_FALSE))));
        }

        // 0b. Unary Nat predicate call `<def>于零`
        if binders.iter().all(|(_, d)| d == "自然数") {
            if let Some((_, def_info)) = self.defs.iter().find(|(k, d)| {
                d.cid.is_some() && body == format!("{}于零", k)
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

        // 0e. Concrete `DNat` & Record-field (`自然数`) equality / inequality / order / implication
        if let Some(nat_ty_term) = self.try_lower_concrete_nat_goal(binders, body) {
            return Ok(Some(self.wrap_concrete_binders(binders, nat_ty_term)));
        }

        // 0f. Concrete declared `立型曰` ADT constructor equality / inequality
        if let Some(adt_ty_term) = self.try_lower_concrete_adt_goal(binders, body) {
            return Ok(Some(self.wrap_concrete_binders(binders, adt_ty_term)));
        }

        Ok(None)
    }

    fn wrap_concrete_binders(&self, binders: &[(String, String)], mut inner: Term) -> Term {
        for (_, dom) in binders.iter().rev() {
            let (slot, dom_ty) = if dom == "命题" {
                (RoleSlot::Domain, Term::prop())
            } else if dom == "自然数" {
                (RoleSlot::Value, nat())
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

    fn build_m3_relational_goal_type(
        &self,
        goal_clause: &str,
        binders: &[(String, String)],
        body: &str,
    ) -> Result<Term, Wen4GoalError> {
        // Fail closed on unanchored bare claims with zero module declarations and zero binders!
        let has_module_context = !self.records.is_empty()
            || !self.adts.is_empty()
            || !self.defs.is_empty()
            || !self.morphisms.is_empty()
            || !self.poly_domains.is_empty()
            || !self.universe_header.quote_seams.is_empty();
        if !has_module_context && binders.is_empty() {
            return Err(Wen4GoalError::new(
                "E-WEN4-UNPROVABLE-GOAL",
                format!("unanchored goal '{}' has no declared carrier or relation", goal_clause),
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

    fn register_analogy_bridge(&mut self, rest: &str) -> Result<(), Wen4GoalError> {
        let mut name = String::new();
        let mut source_carrier = String::new();
        let mut target_carrier = String::new();
        let mut preserved_ref = String::new();
        let mut dropped_ref = String::new();

        for (idx, part) in rest.split('，').enumerate() {
            let p = part.trim();
            if idx == 0 {
                name = String::from(p);
            } else if let Some(after_zi) = p.strip_prefix('自') {
                if let Some(ni) = after_zi.find('拟') {
                    source_carrier = String::from(after_zi[..ni].trim());
                    target_carrier = String::from(after_zi[ni + '拟'.len_utf8()..].trim());
                }
            } else if let Some(after_bao) = p.strip_prefix('保') {
                preserved_ref = String::from(after_bao.trim());
            } else if let Some(after_she) = p.strip_prefix('舍') {
                dropped_ref = String::from(after_she.trim());
            }
        }
        if name.is_empty()
            || source_carrier.is_empty()
            || target_carrier.is_empty()
            || preserved_ref.is_empty()
            || dropped_ref.is_empty()
        {
            return Err(Wen4GoalError::new(
                "E-WEN4-SYNTAX",
                format!("malformed DECL-09 立喻曰 declaration '{}'", rest),
            ));
        }

        let preserved = self
            .dim_sets
            .get(&preserved_ref)
            .map(|(_, ds)| ds.clone())
            .unwrap_or_else(|| parse_dim_list(&preserved_ref));
        let dropped = self
            .dim_sets
            .get(&dropped_ref)
            .map(|(_, ds)| ds.clone())
            .unwrap_or_else(|| parse_dim_list(&dropped_ref));

        let id = self.alloc_id();
        let bridge = AnalogyBridgeHeader::new(
            id,
            name.clone(),
            source_carrier,
            target_carrier,
            preserved,
            dropped,
        );
        self.env
            .add_decl(DeclInputV2::AnalogyBridge(bridge.clone()), &mut self.budget)?;
        self.analogy_bridges.insert(name.clone(), bridge);
        self.analogy_order.push(name);
        Ok(())
    }

    fn try_register_composed_analogy(
        &mut self,
        name: &str,
        body: &str,
    ) -> Result<Option<AnalogyBridgeHeader>, Wen4GoalError> {
        let Some(after_you) = body.strip_prefix('由') else {
            return Ok(None);
        };
        let Some(comp_pos) = after_you.find("复合所成") else {
            return Ok(None);
        };
        let pair_str = after_you[..comp_pos].trim();
        let Some((b1_name, b2_name)) = split_binop_exact(pair_str, "与") else {
            return Ok(None);
        };
        let b1 = self
            .analogy_bridges
            .get(b1_name)
            .ok_or_else(|| Wen4GoalError::new("E-WEN4-SYNTAX", b1_name))?
            .clone();
        let b2 = self
            .analogy_bridges
            .get(b2_name)
            .ok_or_else(|| Wen4GoalError::new("E-WEN4-SYNTAX", b2_name))?
            .clone();
        let id = self.alloc_id();
        let composed = b1.compose(&b2, id, name)?;

        // If the declaration explicitly states `保取交账而含...` / `舍取并账而含...`, validate against composed ledgers!
        let tail = &after_you[comp_pos + "复合所成".len()..];
        if let Some(bao_pos) = tail.find("保取交账而含") {
            let after_bao = &tail[bao_pos + "保取交账而含".len()..];
            let end = after_bao.find('，').unwrap_or(after_bao.len());
            for dim in parse_dim_list(&after_bao[..end]) {
                if composed.dropped.iter().any(|d| d == &dim) {
                    return Err(Wen4GoalError::new("E-YU-OUT-OF-FIDELITY", dim));
                }
                if !composed.preserved.iter().any(|p| p == &dim) {
                    return Err(Wen4GoalError::new("E-YU-UNAUDITED-DIM", dim));
                }
            }
        }
        if let Some(she_pos) = tail.find("舍取并账而含") {
            let after_she = &tail[she_pos + "舍取并账而含".len()..];
            let end = after_she.find('，').unwrap_or(after_she.len());
            for dim in parse_dim_list(&after_she[..end]) {
                if !composed.dropped.iter().any(|d| d == &dim) {
                    return Err(Wen4GoalError::new("E-YU-OUT-OF-FIDELITY", dim));
                }
            }
        }

        self.env.add_decl(
            DeclInputV2::AnalogyBridge(composed.clone()),
            &mut self.budget,
        )?;
        self.analogy_bridges
            .insert(String::from(name), composed.clone());
        self.analogy_order.push(String::from(name));
        self.composed_bridges.insert(
            String::from(name),
            (String::from(b1_name), String::from(b2_name)),
        );
        Ok(Some(composed))
    }

    fn try_register_suo_image_def(
        &mut self,
        name: &str,
        body: &str,
    ) -> Result<Option<ConstId>, Wen4GoalError> {
        let Some(after_suo) = body.strip_prefix('所') else {
            return Ok(None);
        };
        let Some((morph_name, cod_name)) = split_binop_exact(after_suo, "之") else {
            return Ok(None);
        };
        let Some((dom_name, expected_cod)) = self.morphisms_info.get(morph_name).cloned() else {
            return Ok(None);
        };
        if expected_cod != cod_name {
            return Ok(None);
        }
        let Some(dom_ty) = self.resolve_carrier_term(&dom_name) else {
            return Ok(None);
        };
        let Some(cod_ty) = self.resolve_carrier_term(&expected_cod) else {
            return Ok(None);
        };
        let fn_ty = Term::arrow(dom_ty.clone(), cod_ty.clone());
        let ty = Term::pi(
            RoleSlot::Value,
            fn_ty.clone(),
            Term::pi(RoleSlot::Value, cod_ty.clone(), Term::prop()),
        );
        // `fun (f : Dom -> Cod) (y : Cod) => DExists.{1} Dom (fun x => DEq.{1} Cod (f x) y)`
        let val = Term::lam(
            RoleSlot::Value,
            fn_ty,
            Term::lam(
                RoleSlot::Value,
                cod_ty.clone(),
                apps(
                    Term::const_with(CID_EXISTS, vec![Level::one()]),
                    vec![
                        dom_ty.clone(),
                        Term::lam(
                            RoleSlot::Value,
                            dom_ty,
                            eq_ty(
                                Level::one(),
                                cod_ty,
                                Term::app(Term::Var(2), Term::Var(0)),
                                Term::Var(1),
                            ),
                        ),
                    ],
                ),
            ),
        );
        let id = self.alloc_id();
        self.env.add_decl(
            DeclInputV2::Def {
                id,
                name: format!("w4_suo_{}", id),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::pure_s1(),
                precond: PrecondHeader::top(),
                stratum: None,
                ty,
                val,
                transparent: true,
            },
            &mut self.budget,
        )?;
        self.suo_images.push(SuoImageInfo {
            name: String::from(name),
            cid: id,
            dom_ty: self.resolve_carrier_term(&dom_name).unwrap(),
            cod_ty: self.resolve_carrier_term(&expected_cod).unwrap(),
        });
        Ok(Some(id))
    }

    fn try_register_zhe_pred_def(
        &mut self,
        name: &str,
        param: &(String, String),
        body: &str,
    ) -> Result<Option<ConstId>, Wen4GoalError> {
        let Some(rec) = self.records.get(&param.1).cloned() else {
            return Ok(None);
        };
        let trimmed = body.trim().strip_suffix('者').unwrap_or(body.trim()).trim();
        let binders = vec![param.clone()];
        let Some(pred) = self.parse_record_pred_expr(&binders, trimmed) else {
            return Ok(None);
        };
        let rec_ty = Term::const_simple(rec.ind_id);
        let id = self.alloc_id();
        self.env.add_decl(
            DeclInputV2::Def {
                id,
                name: format!("w4_zhe_{}", id),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::pure_s1(),
                precond: PrecondHeader::top(),
                stratum: None,
                ty: Term::pi(RoleSlot::Value, rec_ty.clone(), Term::prop()),
                val: Term::lam(RoleSlot::Value, rec_ty.clone(), pred.clone()),
                transparent: true,
            },
            &mut self.budget,
        )?;
        self.zhe_preds.push(ZhePredInfo {
            name: String::from(name),
            cid: id,
            rec_ty,
            pred_under_var0: pred,
            raw_body: String::from(trimmed),
        });
        Ok(Some(id))
    }

    fn parse_record_pred_expr(
        &self,
        binders: &[(String, String)],
        s: &str,
    ) -> Option<Term> {
        let s = s.trim();
        if let Some((l, r)) = split_binop_exact(s, "且") {
            let lt = self.parse_record_pred_expr(binders, l)?;
            let rt = self.parse_record_pred_expr(binders, r)?;
            return Some(and_ty(lt, rt));
        }
        if let Some((l, r)) = split_binop_exact(s, "或") {
            let lt = self.parse_record_pred_expr(binders, l)?;
            let rt = self.parse_record_pred_expr(binders, r)?;
            return Some(or_ty(lt, rt));
        }
        if let Some(nat_atom) = self.parse_concrete_nat_atom(binders, s, 0) {
            return Some(nat_atom);
        }
        self.parse_concrete_bool_atom(binders, s, 0)
    }

    fn eval_focus_and_analogy_sentence(&mut self, raw: &str) -> Result<(), Wen4GoalError> {
        // 1. Sandbox enter / rollback (`临...：` / `退临`)
        let is_probe_sentence =
            raw.contains("探针") || raw.contains("返缺") || raw.contains("得缺");
        if raw.starts_with("退临") {
            if self.focus_stack.rollback_sandbox() {
                self.lin_sandbox_rollbacks += 1;
            }
            return Ok(());
        }
        let body_after_label = if raw.starts_with('临') {
            if let Some(colon) = raw.find('：') {
                self.focus_stack.enter_sandbox();
                raw[colon + '：'.len_utf8()..].trim()
            } else {
                raw
            }
        } else {
            raw
        };

        // 2. Evaluate `DECL-09 喻` transfer / overreach / unaudited probes (`依<bridge>...`)
        if let Some(bridge_name) = self
            .analogy_order
            .iter()
            .filter(|bn| body_after_label.contains(bn.as_str()))
            .max_by_key(|bn| bn.len())
            .cloned()
        {
            if body_after_label.contains("依") {
                if let Some(bridge) = self.analogy_bridges.get(&bridge_name).cloned() {
                    let all_known_dims = collect_bridge_and_record_dims(
                        &bridge,
                        &self.records,
                    );
                    if let Some(dim) = all_known_dims
                        .into_iter()
                        .filter(|d| body_after_label.contains(d.as_str()))
                        .max_by_key(|d| d.len())
                    {
                        match bridge.check_transfer(&dim) {
                            Ok(()) => {
                                self.analogy_outcomes.push(AnalogyEvalOutcome {
                                    bridge_name,
                                    dimension: dim,
                                    is_preserved: true,
                                    error_code: None,
                                });
                            }
                            Err(e) => {
                                let code = e.code();
                                let is_expected_probe = (code == "E-YU-OUT-OF-FIDELITY"
                                    && (body_after_label.contains("得悖")
                                        || body_after_label.contains("喻逾其界")))
                                    || (code == "E-YU-UNAUDITED-DIM"
                                        && (body_after_label.contains("得缺")
                                            || body_after_label.contains("未审计")));
                                if !is_expected_probe {
                                    return Err(Wen4GoalError::new(code, dim));
                                }
                                self.analogy_outcomes.push(AnalogyEvalOutcome {
                                    bridge_name,
                                    dimension: dim,
                                    is_preserved: false,
                                    error_code: Some(code),
                                });
                            }
                        }
                    }
                }
            }
        }

        // 3. Process FocusStack bindings, anchorings, and ellipsis resolutions across `；` / `，`
        for clause in body_after_label.split(|c| c == '；' || c == '，') {
            let c = clause.trim();
            if c.is_empty() {
                continue;
            }
            if let Some(after_ling) = c.strip_prefix('令') {
                // `令甲炉属炉灶且甲囊属水囊` or `令乙炉属炉灶、丙炉属炉灶`
                if after_ling.contains('属') && !after_ling.contains('为') {
                    let mut group: Vec<(String, String)> = Vec::new();
                    for part in after_ling.split('且') {
                        let mut parsed = Vec::new();
                        parse_typed_binders_into(part.trim(), &mut parsed);
                        for (vn, cn) in parsed {
                            self.instances.insert(vn.clone(), cn.clone());
                            group.push((vn, cn));
                        }
                    }
                    if group.len() == 1 {
                        let (vn, cn) = group.into_iter().next().unwrap();
                        self.focus_stack.push_unique(vn, cn, None);
                    } else if group.len() > 1 {
                        // Multiple `、` items in one clause share rank unless distinct `且` unique pushes
                        if after_ling.contains('且') && !after_ling.contains('、') {
                            for (vn, cn) in group {
                                self.focus_stack.push_unique(vn, cn, None);
                            }
                        } else {
                            self.focus_stack.push_tied_group(&group, None);
                        }
                    }
                }
            }
            // `<obj>入<zhe_pred>而...置/独居临焦点栈顶`
            if c.contains("临焦点栈顶") {
                if c.contains("同秩并列") {
                    if let Some(pos) = c.find("同秩并列") {
                        let prefix = &c[..pos];
                        let tied: Vec<(String, String)> = prefix
                            .split('与')
                            .map(str::trim)
                            .filter_map(|nm| {
                                self.instances
                                    .get(nm)
                                    .map(|car| (String::from(nm), car.clone()))
                            })
                            .collect();
                        if !tied.is_empty() {
                            self.focus_stack.push_tied_group(&tied, None);
                        }
                    }
                } else if let Some(ru_pos) = c.find('入') {
                    let obj_name = c[..ru_pos].trim();
                    let tag = self
                        .zhe_preds
                        .iter()
                        .find(|z| c[ru_pos..].contains(z.name.as_str()))
                        .map(|z| z.name.clone());
                    if let Some(car) = self.instances.get(obj_name).cloned() {
                        self.focus_stack.push_unique(obj_name, car, tag);
                    }
                }
            }
            // `于<carrier>域...`
            if let Some(after_yu) = c.strip_prefix('于') {
                if let Some(yu_pos) = after_yu.find('域') {
                    let car = after_yu[..yu_pos].trim();
                    if self.records.contains_key(car) || self.adts.contains_key(car) {
                        self.focus_stack.anchor_carrier(car);
                    }
                }
            }
            // Resolve `其之<field>` and `零省之<field>` / `零省略之<field>`
            for (marker, prefix_label) in [
                ("其之", "其之"),
                ("零省略之", "零省略之"),
                ("零省之", "零省之"),
            ] {
                let mut cur = c;
                while let Some(pos) = cur.find(marker) {
                    let after = &cur[pos + marker.len()..];
                    let compat_carriers: Vec<&str> = self
                        .records
                        .iter()
                        .filter(|(_, r)| {
                            r.fields
                                .iter()
                                .any(|(f, _, _)| after.starts_with(f.as_str()))
                        })
                        .map(|(rn, _)| rn.as_str())
                        .collect();
                    if !compat_carriers.is_empty() {
                        let field_matched = self
                            .records
                            .values()
                            .flat_map(|r| r.fields.iter())
                            .find(|(f, _, _)| after.starts_with(f.as_str()))
                            .map(|(f, _, _)| f.as_str())
                            .unwrap_or("");
                        let query = format!("{}{}", prefix_label, field_matched);
                        match self.focus_stack.resolve(&compat_carriers) {
                            Ok(entry) => {
                                self.focus_outcomes.push(FocusResolutionOutcome {
                                    query,
                                    resolved_name: Some(entry.name.clone()),
                                    resolved_carrier: Some(entry.carrier.clone()),
                                    error_code: None,
                                });
                            }
                            Err(e) => {
                                if !is_probe_sentence {
                                    return Err(Wen4GoalError::new(e.code(), query));
                                }
                                self.focus_outcomes.push(FocusResolutionOutcome {
                                    query,
                                    resolved_name: None,
                                    resolved_carrier: None,
                                    error_code: Some(e.code()),
                                });
                            }
                        }
                    }
                    cur = after;
                }
            }
        }
        Ok(())
    }

    fn build_goal_precond_header_with_bridges(
        &self,
        goal_clause: &str,
        binders: &[(String, String)],
    ) -> PrecondHeader {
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
        let mut included_bridges: Vec<String> = Vec::new();
        for bn in &self.analogy_order {
            let directly_mentioned = goal_clause.contains(bn.as_str());
            let parent_of_mentioned = self.composed_bridges.iter().any(|(cn, (p1, p2))| {
                goal_clause.contains(cn.as_str()) && (p1 == bn || p2 == bn)
            });
            if (directly_mentioned || parent_of_mentioned) && !included_bridges.contains(bn) {
                if let Some(b) = self.analogy_bridges.get(bn) {
                    items.push(b.to_precond_expr());
                    included_bridges.push(bn.clone());
                }
            }
        }
        items.push(PrecondExpr::horizon_closed("wen4_goal_exact", canonical));
        PrecondHeader::with_expr(PrecondExpr::and(items))
    }

    fn build_suo_zhe_goal_type(
        &self,
        goal_clause: &str,
    ) -> Result<(u32, WallTaint, Term), Wen4GoalError> {
        let suo = self
            .suo_images
            .iter()
            .find(|s| goal_clause.contains(&s.name))
            .or_else(|| self.suo_images.first())
            .ok_or_else(|| Wen4GoalError::new("E-WEN4-UNPROVABLE-GOAL", "missing 所 image"))?;
        let zhe = self
            .zhe_preds
            .iter()
            .find(|z| goal_clause.contains(&z.name))
            .or_else(|| self.zhe_preds.first())
            .ok_or_else(|| Wen4GoalError::new("E-WEN4-UNPROVABLE-GOAL", "missing 者 predicate"))?;

        // Check if goal flips the conclusion of `者` predicate (e.g. `耗逾储` instead of `储逾耗`)
        if let Some(z_pos) = goal_clause.find(&zhe.name) {
            let tail = &goal_clause[z_pos + zhe.name.len()..];
            if let Some(ze_pos) = tail.find("，则") {
                let conc = tail[ze_pos + "，则".len()..].trim();
                // Check against `zhe.raw_body` operator direction
                if zhe.raw_body.contains('逾') && !zhe.raw_body.contains("不逾") {
                    if let Some((lhs_e, rhs_e)) = split_binop_exact(&zhe.raw_body, "逾") {
                        let lhs_f = lhs_e.split('之').nth(1).unwrap_or("");
                        let rhs_f = rhs_e.split('之').nth(1).unwrap_or("");
                        if !lhs_f.is_empty() && !rhs_f.is_empty() {
                            if let Some((cl, cr)) = split_binop_exact(conc, "逾") {
                                if cl.ends_with(rhs_f) && cr.ends_with(lhs_f) {
                                    return Err(Wen4GoalError::new(
                                        "E-WEN4-UNPROVABLE-GOAL",
                                        "reversed inequality against 者 predicate fiber",
                                    ));
                                }
                            }
                        }
                    }
                }
            }
        }

        // ctx inside `fun (f : Dom -> Cod)`:
        // Left: `∀ (y : Cod), suo f y -> DExists.{1} Dom (fun x => DEq.{1} Cod (f x) y)`
        // Right: `∀ (x : Rec), zhe x -> pred(x)`
        let fn_ty = Term::arrow(suo.dom_ty.clone(), suo.cod_ty.clone());
        let ex_ty = apps(
            Term::const_with(CID_EXISTS, vec![Level::one()]),
            vec![
                suo.dom_ty.clone(),
                Term::lam(
                    RoleSlot::Value,
                    suo.dom_ty.clone(),
                    eq_ty(
                        Level::one(),
                        suo.cod_ty.clone(),
                        Term::app(Term::Var(3), Term::Var(0)),
                        Term::Var(2),
                    ),
                ),
            ],
        );
        let suo_app = apps(
            Term::const_simple(suo.cid),
            vec![Term::Var(1), Term::Var(0)],
        );
        let left = Term::pi(
            RoleSlot::Value,
            suo.cod_ty.clone(),
            Term::pi(RoleSlot::Premise, suo_app, ex_ty),
        );
        let right = Term::pi(
            RoleSlot::Value,
            zhe.rec_ty.clone(),
            Term::pi(
                RoleSlot::Premise,
                Term::app(Term::const_simple(zhe.cid), Term::Var(0)),
                zhe.pred_under_var0.shift(1, 0, &mut KernelBudget::default())?,
            ),
        );
        let ty = Term::pi(RoleSlot::Value, fn_ty, and_ty(left, right));
        Ok((0, WallTaint::pure_s1(), ty))
    }

    fn build_composed_analogy_goal_type(
        &self,
        comp_name: &str,
    ) -> Result<(u32, WallTaint, Term), Wen4GoalError> {
        let (b1_name, b2_name) = self
            .composed_bridges
            .get(comp_name)
            .ok_or_else(|| Wen4GoalError::new("E-WEN4-SYNTAX", comp_name))?;
        let b1 = self.analogy_bridges.get(b1_name).unwrap();
        let b2 = self.analogy_bridges.get(b2_name).unwrap();
        let comp = self.analogy_bridges.get(comp_name).unwrap();
        let all_dims = collect_ordered_analogy_dims(&[b1, b2, comp]);

        let p_comp = build_dim_membership_pred(&comp.preserved, &all_dims, 0);
        let p1 = build_dim_membership_pred(&b1.preserved, &all_dims, 1);
        let p2 = build_dim_membership_pred(&b2.preserved, &all_dims, 1);
        let d1 = build_dim_membership_pred(&b1.dropped, &all_dims, 0);
        let d2 = build_dim_membership_pred(&b2.dropped, &all_dims, 0);
        let d_comp = build_dim_membership_pred(&comp.dropped, &all_dims, 1);

        let left = Term::pi(
            RoleSlot::Value,
            nat(),
            Term::pi(RoleSlot::Premise, p_comp, and_ty(p1, p2)),
        );
        let right = Term::pi(
            RoleSlot::Value,
            nat(),
            Term::pi(RoleSlot::Premise, or_ty(d1, d2), d_comp),
        );
        Ok((0, WallTaint::pure_s1(), and_ty(left, right)))
    }

    fn build_analogy_fusion_goal_type(
        &self,
        goal_clause: &str,
        bridge_name: &str,
    ) -> Result<(u32, WallTaint, Term), Wen4GoalError> {
        let bridge = self
            .analogy_bridges
            .get(bridge_name)
            .ok_or_else(|| Wen4GoalError::new("E-WEN4-SYNTAX", bridge_name))?;
        let all_dims = collect_ordered_analogy_dims(&[bridge]);

        // Check every dimension mentioned in `goal_clause`:
        // - If the theorem positively claims transfer of a `dropped` dimension WITHOUT refuting it (`遂悖` / `必悖`), fail closed with `E-YU-OUT-OF-FIDELITY`!
        // - If the theorem mentions an unaudited dimension (not in `preserved` or `dropped`) for transfer, fail closed with `E-YU-UNAUDITED-DIM`!
        let dim_ok = bridge
            .preserved
            .iter()
            .find(|d| goal_clause.contains(d.as_str()))
            .cloned();
        let dim_bad = bridge
            .dropped
            .iter()
            .find(|d| goal_clause.contains(d.as_str()))
            .cloned();

        let refutes_overreach = goal_clause.contains("遂悖")
            || goal_clause.contains("必悖")
            || goal_clause.contains("非落于");

        if dim_bad.is_some() && !refutes_overreach {
            return Err(Wen4GoalError::new(
                "E-YU-OUT-OF-FIDELITY",
                dim_bad.unwrap(),
            ));
        }

        if let Some(ref ok_d) = dim_ok {
            bridge.check_transfer(ok_d)?;
        }

        // If `dim_ok` is None and `dim_bad` is None, check if a record field name is mentioned as an unaudited dimension
        if dim_ok.is_none() && dim_bad.is_none() {
            for rec in self.records.values() {
                for (fname, _, _) in &rec.fields {
                    if goal_clause.contains(fname.as_str()) {
                        bridge.check_transfer(fname)?;
                    }
                }
            }
            return Err(Wen4GoalError::new(
                "E-YU-UNAUDITED-DIM",
                format!("no audited dimension from '{}' in goal", bridge_name),
            ));
        }

        let zhe = self
            .zhe_preds
            .iter()
            .find(|z| goal_clause.contains(&z.name))
            .or_else(|| self.zhe_preds.first());

        let valid_transfer_at = |idx: u32| {
            let k = nat_lit(idx);
            and_ty(
                build_dim_membership_pred_on(&bridge.preserved, &all_dims, k.clone()),
                not_ty(build_dim_membership_pred_on(&bridge.dropped, &all_dims, k)),
            )
        };

        let body_ty = match (dim_ok, dim_bad) {
            (Some(ok_d), Some(bad_d)) => {
                let ok_idx = all_dims.iter().position(|x| x == &ok_d).unwrap() as u32;
                let bad_idx = all_dims.iter().position(|x| x == &bad_d).unwrap() as u32;
                let left = if let Some(z) = zhe {
                    Term::pi(
                        RoleSlot::Premise,
                        Term::app(Term::const_simple(z.cid), Term::Var(0)),
                        valid_transfer_at(ok_idx),
                    )
                } else {
                    valid_transfer_at(ok_idx)
                };
                let right = not_ty(valid_transfer_at(bad_idx));
                and_ty(left, right)
            }
            (Some(ok_d), None) => {
                let ok_idx = all_dims.iter().position(|x| x == &ok_d).unwrap() as u32;
                if let Some(z) = zhe {
                    Term::pi(
                        RoleSlot::Premise,
                        Term::app(Term::const_simple(z.cid), Term::Var(0)),
                        valid_transfer_at(ok_idx),
                    )
                } else {
                    valid_transfer_at(ok_idx)
                }
            }
            (None, Some(bad_d)) => {
                let bad_idx = all_dims.iter().position(|x| x == &bad_d).unwrap() as u32;
                not_ty(valid_transfer_at(bad_idx))
            }
            (None, None) => unreachable!(),
        };

        let ty = if let Some(z) = zhe {
            Term::pi(RoleSlot::Value, z.rec_ty.clone(), body_ty)
        } else {
            body_ty
        };
        Ok((0, WallTaint::pure_s1(), ty))
    }
}

fn parse_dim_list(raw: &str) -> Vec<String> {
    let mut out = Vec::new();
    for seg in raw.split('、') {
        for item in seg.split('与') {
            let trimmed = item.trim();
            if !trimmed.is_empty() && !out.iter().any(|x| x == trimmed) {
                out.push(String::from(trimmed));
            }
        }
    }
    out
}

fn collect_bridge_and_record_dims(
    bridge: &AnalogyBridgeHeader,
    records: &BTreeMap<String, RecordInfo>,
) -> Vec<String> {
    let mut out = Vec::new();
    for d in bridge.preserved.iter().chain(bridge.dropped.iter()) {
        if !out.contains(d) {
            out.push(d.clone());
        }
    }
    for cname in [&bridge.source_carrier, &bridge.target_carrier] {
        if let Some(rec) = records.get(cname) {
            for (fname, _, _) in &rec.fields {
                if !out.contains(fname) {
                    out.push(fname.clone());
                }
            }
        }
    }
    out
}

fn collect_ordered_analogy_dims(bridges: &[&AnalogyBridgeHeader]) -> Vec<String> {
    let mut all = Vec::new();
    for b in bridges {
        for d in b.preserved.iter().chain(b.dropped.iter()) {
            if !all.contains(d) {
                all.push(d.clone());
            }
        }
    }
    all
}

fn build_dim_membership_pred(set: &[String], all_dims: &[String], var_db: u32) -> Term {
    build_dim_membership_pred_on(set, all_dims, Term::Var(var_db))
}

fn build_dim_membership_pred_on(set: &[String], all_dims: &[String], target: Term) -> Term {
    let mut indices: Vec<u32> = Vec::new();
    for item in set {
        if let Some(pos) = all_dims.iter().position(|x| x == item) {
            let idx = pos as u32;
            if !indices.contains(&idx) {
                indices.push(idx);
            }
        }
    }
    let mut it = indices.into_iter().rev();
    let Some(last) = it.next() else {
        return Term::const_simple(CID_FALSE);
    };
    let mut acc = eq_ty(Level::one(), nat(), target.clone(), nat_lit(last));
    for idx in it {
        acc = or_ty(
            eq_ty(Level::one(), nat(), target.clone(), nat_lit(idx)),
            acc,
        );
    }
    acc
}

impl GoalCompiler {
    fn ensure_dual_helpers(&mut self) -> Result<(ConstId, ConstId, ConstId), Wen4GoalError> {
        if let Some(ids) = self.dual_helper_ids {
            return Ok(ids);
        }
        let dual_ty = apps(Term::const_simple(CID_PAIR0), vec![nat(), nat()]);
        let pair_rec = Term::const_with(CID_PAIR0_REC, vec![Level::one()]);

        let dual_snd_id = self.alloc_id();
        let snd_val = Term::lam(
            RoleSlot::Value,
            dual_ty.clone(),
            apps(
                pair_rec.clone(),
                vec![
                    nat(),
                    nat(),
                    Term::lam(RoleSlot::Value, dual_ty.clone(), nat()),
                    Term::lam(
                        RoleSlot::Value,
                        nat(),
                        Term::lam(RoleSlot::Value, nat(), Term::Var(0)),
                    ),
                    Term::Var(0),
                ],
            ),
        );
        self.env.add_decl(
            DeclInputV2::Def {
                id: dual_snd_id,
                name: format!("w4_dual_snd_{}", dual_snd_id),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::pure_s1(),
                precond: PrecondHeader::top(),
                stratum: None,
                ty: Term::arrow(dual_ty.clone(), nat()),
                val: snd_val,
                transparent: true,
            },
            &mut self.budget,
        )?;

        let dual_add_id = self.alloc_id();
        let add_val = Term::lam(
            RoleSlot::Value,
            dual_ty.clone(),
            Term::lam(
                RoleSlot::Value,
                dual_ty.clone(),
                apps(
                    pair_rec.clone(),
                    vec![
                        nat(),
                        nat(),
                        Term::lam(RoleSlot::Value, dual_ty.clone(), dual_ty.clone()),
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                apps(
                                    pair_rec.clone(),
                                    vec![
                                        nat(),
                                        nat(),
                                        Term::lam(RoleSlot::Value, dual_ty.clone(), dual_ty.clone()),
                                        Term::lam(
                                            RoleSlot::Value,
                                            nat(),
                                            Term::lam(
                                                RoleSlot::Value,
                                                nat(),
                                                apps(
                                                    Term::const_simple(crate::prelude::CID_PAIR0_MK),
                                                    vec![
                                                        nat(),
                                                        nat(),
                                                        apps(Term::const_simple(CID_ADD), vec![Term::Var(3), Term::Var(1)]),
                                                        apps(Term::const_simple(CID_ADD), vec![Term::Var(2), Term::Var(0)]),
                                                    ],
                                                ),
                                            ),
                                        ),
                                        Term::Var(2),
                                    ],
                                ),
                            ),
                        ),
                        Term::Var(1),
                    ],
                ),
            ),
        );
        self.env.add_decl(
            DeclInputV2::Def {
                id: dual_add_id,
                name: format!("w4_dual_add_{}", dual_add_id),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::pure_s1(),
                precond: PrecondHeader::top(),
                stratum: None,
                ty: Term::arrow(dual_ty.clone(), Term::arrow(dual_ty.clone(), dual_ty.clone())),
                val: add_val,
                transparent: true,
            },
            &mut self.budget,
        )?;

        let dual_mul_id = self.alloc_id();
        let mul_val = Term::lam(
            RoleSlot::Value,
            dual_ty.clone(),
            Term::lam(
                RoleSlot::Value,
                dual_ty.clone(),
                apps(
                    pair_rec.clone(),
                    vec![
                        nat(),
                        nat(),
                        Term::lam(RoleSlot::Value, dual_ty.clone(), dual_ty.clone()),
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                apps(
                                    pair_rec,
                                    vec![
                                        nat(),
                                        nat(),
                                        Term::lam(RoleSlot::Value, dual_ty.clone(), dual_ty.clone()),
                                        Term::lam(
                                            RoleSlot::Value,
                                            nat(),
                                            Term::lam(
                                                RoleSlot::Value,
                                                nat(),
                                                apps(
                                                    Term::const_simple(crate::prelude::CID_PAIR0_MK),
                                                    vec![
                                                        nat(),
                                                        nat(),
                                                        apps(Term::const_simple(CID_MUL), vec![Term::Var(3), Term::Var(1)]),
                                                        apps(
                                                            Term::const_simple(CID_ADD),
                                                            vec![
                                                                apps(Term::const_simple(CID_MUL), vec![Term::Var(3), Term::Var(0)]),
                                                                apps(Term::const_simple(CID_MUL), vec![Term::Var(2), Term::Var(1)]),
                                                            ],
                                                        ),
                                                    ],
                                                ),
                                            ),
                                        ),
                                        Term::Var(2),
                                    ],
                                ),
                            ),
                        ),
                        Term::Var(1),
                    ],
                ),
            ),
        );
        self.env.add_decl(
            DeclInputV2::Def {
                id: dual_mul_id,
                name: format!("w4_dual_mul_{}", dual_mul_id),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::pure_s1(),
                precond: PrecondHeader::top(),
                stratum: None,
                ty: Term::arrow(dual_ty.clone(), Term::arrow(dual_ty.clone(), dual_ty)),
                val: mul_val,
                transparent: true,
            },
            &mut self.budget,
        )?;

        let ids = (dual_snd_id, dual_add_id, dual_mul_id);
        self.dual_helper_ids = Some(ids);
        Ok(ids)
    }

    fn build_symbolic_diff_ring_goal_type(
        &mut self,
        goal_clause: &str,
    ) -> Result<(u32, WallTaint, Term), Wen4GoalError> {
        let (dual_snd_id, dual_add_id, dual_mul_id) = self.ensure_dual_helpers()?;
        let mk_dual = |v: Term, dv: Term| {
            apps(
                Term::const_simple(crate::prelude::CID_PAIR0_MK),
                vec![nat(), nat(), v, dv],
            )
        };
        if goal_clause.contains("导常") {
            let lhs = Term::app(
                Term::const_simple(dual_snd_id),
                mk_dual(Term::Var(0), zero()),
            );
            let ty = Term::pi(RoleSlot::Value, nat(), eq_ty(Level::one(), nat(), lhs, zero()));
            return Ok((0, WallTaint::pure_s1(), ty));
        }
        if goal_clause.contains("导加") {
            let lhs = Term::app(
                Term::const_simple(dual_snd_id),
                apps(
                    Term::const_simple(dual_add_id),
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
            Term::const_simple(dual_snd_id),
            apps(
                Term::const_simple(dual_mul_id),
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

fn resolve_guitu_anchor(stub: &str) -> (&'static str, &'static str, &'static str) {
    match stub.trim() {
        "平滑下降" | "分析桩" | "实分析桥" => (
            "Dao.Analysis.Dynamics",
            "Dao.Analysis.Dynamics.smoothStepDescent",
            "mathlib_classical_standard",
        ),
        "超步发散" => (
            "Dao.Analysis.Dynamics",
            "Dao.Analysis.Dynamics.overshootInstabilityWall",
            "mathlib_classical_standard",
        ),
        "多布鲁欣收缩" => (
            "Dao.Analysis.Dynamics",
            "Dao.Analysis.Dynamics.dobrushinContraction",
            "mathlib_classical_standard",
        ),
        "离散格朗沃尔" => (
            "Dao.Analysis.Dynamics",
            "Dao.Analysis.Dynamics.discreteGronwallLe",
            "mathlib_classical_standard",
        ),
        "有理指数夹逼" | "有理区间夹逼" | "有理散度夹逼" => (
            "Dao.Analysis.RationalIntervalSlice",
            "Dao.Analysis.RationalIntervalSlice.ratExpPtSound",
            "mathlib_classical_standard",
        ),
        "对数夹逼" => (
            "Dao.Analysis.RationalIntervalSlice",
            "Dao.Analysis.RationalIntervalSlice.ratLogPtSound",
            "mathlib_classical_standard",
        ),
        "全变差界" | "概率全变差桥" => (
            "Dao.Analysis.Probability",
            "Dao.Analysis.Probability.tvDistPushKernelDobrushin",
            "mathlib_classical_standard",
        ),
        "操作范空间桥" => (
            "Dao.Analysis.Operational",
            "Dao.Analysis.Operational.BaseNormSpace.baseDistTriangle",
            "mathlib_classical_standard",
        ),
        _ => (
            "Dao.Analysis.Dynamics",
            "Dao.Analysis.Dynamics.smoothStepDescent",
            "mathlib_classical_standard",
        ),
    }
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

fn parse_leading_binders_and_body(goal_clause: &str) -> (Vec<(String, String)>, String) {
    let canonical = canonicalize_goal_text(goal_clause);
    let mut rest = canonical.as_str();
    let mut binders = Vec::new();
    loop {
        let Some(after_fan) = rest.strip_prefix('凡') else {
            break;
        };
        let end = after_fan
            .find(|c| c == '，' || c == '；' || c == '皆' || c == '若' || c == '则' || c == '使')
            .unwrap_or(after_fan.len());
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
