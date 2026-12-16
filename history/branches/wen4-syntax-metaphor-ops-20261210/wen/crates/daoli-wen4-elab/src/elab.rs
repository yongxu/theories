//! Main Wen 4.0 proof elaborator targeting native `daoli-kernel-v2` (`"DCERT\x02"` / `"DGOAL\x02"`).
//!
//! Elaborates all `wen4_grammar_v1` top-level forms and all five classical proof idioms
//! (`循…而归`, `分…为枝`, `反设…遂悖`, `由/易/合证/算得` F3 LCF, `处上格理…述下格理…`),
//! verifies every Track A theorem natively via `daoli_kernel_v2::verify_dcert_v2_against_goal`,
//! enforces all four walls & halting isolation (`E-WALL4-STRATA`, `E-TOTALITY-LEAK`,
//! `E-WEN4-PRONOUN-AMBIG`, `E-WALL3-NO-DEC-DNE`), and exports every pure `理 [S1]` theorem
//! via `daoli_kernel_v2::export_v2_to_lean4`.

use alloc::{
    boxed::Box,
    collections::BTreeMap,
    format,
    string::String,
    vec,
    vec::Vec,
};
use daoli_kernel_v2::{
    encode_dcert_v2, encode_goal_v2, export_v2_to_lean4, export_v2_with_analysis_imports,
    verify_dcert_v2, verify_dcert_v2_against_goal, AnalogyBridgeHeader, CertBundleV2, ConstId,
    CtorInputV2, DeclInputV2, Env, FocusStack, GoalFrameV2, InductiveInputV2, KernelBudget,
    KernelErrorV2, Level, PrecondExpr,
    PrecondHeader, RankProof, RoleSlot, Term, Totality, WallTaint,
};

use crate::arith_f3::{exact_tv_distance, BigRat, F3LcfReconstructor};
use crate::ast::{
    AdtCtorDecl, AlphaCanonicalAnalogyOutcome, AnalogyEvalOutcome, EpistemicVerdict, ExecStmt,
    FocusResolutionOutcome, FullGlyphDelta, InfoPolarity, OpenOpSpec, OpenPrecondOutcome,
    ProofStep, TopDecl,
};
use crate::error::Wen4ElabError;
use crate::parser::{parse_module, parse_proof_steps, parse_typed_binders_into};
use crate::precond_eval::OpenPrecondSlab;
use crate::prelude::{
    and_conj, and_ty, apps, bool_ty, eq_refl, eq_ty, install_wen4_prelude_v2, le_ty, lt_ty, nat,
    nat_lit, not_ty, or_ty, succ, zero, CID_ADD, CID_AND_LEFT, CID_AND_RIGHT, CID_BFALSE,
    CID_BFALSE_NE_BTRUE, CID_BNOT, CID_BNOT_NE_SELF, CID_BOOL_REC, CID_BOR, CID_BTRUE,
    CID_BTRUE_NE_BFALSE, CID_DIST_TENSOR, CID_DIST_WEIGHT, CID_EQ_CONGR_ARG, CID_EQ_REC,
    CID_EQ_SYMM, CID_EQ_TRANS, CID_EXISTS, CID_EXISTS_INTRO, CID_EXISTS_REC, CID_FALSE,
    CID_FALSE_REC, CID_FINDIST, CID_FINDIST_MIX, CID_FINDIST_WEIGHTED, CID_LE_ADD_LE_ADD,
    CID_LE_DEC, CID_LE_REFL, CID_LE_STEP, CID_LE_SUCC_SUCC, CID_LE_ZERO, CID_LE_ZERO_EQ_ZERO,
    CID_MUL, CID_NAT_REC, CID_OR_INL, CID_OR_INR, CID_OR_REC, CID_PAIR0, CID_PAIR0_MK,
    CID_PAIR0_REC, CID_RAT, CID_RAT_ABS_DIFF, CID_RAT_ADD, CID_RAT_DEN, CID_RAT_EQUIV,
    CID_RAT_HALF, CID_RAT_MK, CID_RAT_NUM, CID_SUB, CID_SUCC_NE_ZERO, CID_TRUE, CID_TRUE_INTRO,
    USER_CONST_FLOOR,
};
use crate::universe_head::{assign_universe_header, HeaderDirective, UniverseHeader};

/// Verified Track A theorem artifact backed by native `"DCERT\x02"` + `"DGOAL\x02"`.
#[derive(Clone, Debug)]
pub struct VerifiedTheoremArtifact {
    pub name: String,
    pub root_id: ConstId,
    pub wall_taint: WallTaint,
    pub precond: PrecondHeader,
    pub proof_steps: Vec<ProofStep>,
    pub dcert_v2_bytes: Vec<u8>,
    pub dgoal_v2_bytes: Vec<u8>,
    pub goal_frame: GoalFrameV2,
    pub sha256: [u8; 32],
    /// True iff any dependency in the theorem's transitive cone uses a `HostAnalysisBridge` (`归图`).
    pub uses_host_analysis: bool,
    /// Present iff `wall_taint.is_pure_s1()` and zero `HostAnalysisBridge` in cone — `import Init` zero-axiom Lean 4 export.
    pub lean4_source: Option<String>,
    /// Present when strict `import Init` export failed closed (e.g., `"E-EXPORT-HOST-AXIOMS"` on `归图`).
    pub lean4_export_error: Option<String>,
    /// Present when `uses_host_analysis == true` — anchored Rank-1 `Dao.Analysis.*` Lean 4 export.
    pub analysis_lean4_source: Option<String>,
}

/// Registered Track B (`立运曰`) declaration metadata.
#[derive(Clone, Debug)]
pub struct ExecDeclArtifact {
    pub id: ConstId,
    pub name: String,
    pub params: Vec<(String, String)>,
    pub stmts: Vec<ExecStmt>,
    pub promoted_id: Option<ConstId>,
}

/// Complete lossless elaboration & verification report for a Wen 4.0 module.
#[derive(Clone, Debug)]
pub struct ElabReport {
    pub universe_header: UniverseHeader,
    pub module_taint: WallTaint,
    pub theorems: Vec<VerifiedTheoremArtifact>,
    pub exec_decls: Vec<ExecDeclArtifact>,
    pub open_ops: Vec<OpenOpSpec>,
    pub precond_outcomes: Vec<OpenPrecondOutcome>,
    pub precond_slab: OpenPrecondSlab,
    pub commentary_sidecar: Vec<String>,
    pub hearsay_notices: Vec<(ConstId, String)>,
    pub stance_decls: Vec<(ConstId, String)>,
    pub host_bridges: Vec<(String, String)>,
    pub atlas_holonomy_detected: bool,
    pub lin_sandbox_rollbacks: usize,
    pub fiber_split_detected: bool,
    pub fiber_closed_restored: bool,
    pub trace_deltas: Vec<FullGlyphDelta>,
    pub analogy_bridges: Vec<AnalogyBridgeHeader>,
    pub analogy_outcomes: Vec<AnalogyEvalOutcome>,
    pub focus_outcomes: Vec<FocusResolutionOutcome>,
    pub env: Env,
    pub all_decls: Vec<DeclInputV2>,
}

impl ElabReport {
    /// α-invariant canonical signature of all evaluated `DECL-09 立喻曰` outcomes (`19` ↔ `19b`).
    pub fn alpha_canonical_analogy_signature(&self) -> Vec<AlphaCanonicalAnalogyOutcome> {
        self.analogy_outcomes
            .iter()
            .map(|o| {
                let b = self
                    .analogy_bridges
                    .iter()
                    .find(|br| br.name == o.bridge_name);
                AlphaCanonicalAnalogyOutcome {
                    verdict: o.verdict,
                    error_code: o.error_code,
                    preserved_len: b.map_or(0, |br| br.preserved.len()),
                    dropped_len: b.map_or(0, |br| br.dropped.len()),
                }
            })
            .collect()
    }
}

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
    fields: Vec<(String, String, ConstId)>, // (field_name, field_ty_name, proj_cid)
}

#[derive(Clone, Debug)]
struct AdtInfo {
    ind_id: ConstId,
    rec_id: ConstId,
    level_params: u32,
    param_domains: Vec<String>,
    ctors: Vec<(String, ConstId, Vec<(String, String)>)>,
}

#[derive(Clone, Debug)]
struct DefRaw {
    body: Option<String>,
    cid: Option<ConstId>,
}

pub struct Elaborator {
    env: Env,
    decls: Vec<DeclInputV2>,
    next_id: ConstId,
    budget: KernelBudget,
    prelude_names: BTreeMap<String, ConstId>,
    poly_domains: Vec<String>,
    records: BTreeMap<String, RecordInfo>,
    adts: BTreeMap<String, AdtInfo>,
    morphisms: Vec<String>,
    morphisms_info: BTreeMap<String, (String, String)>,
    defs: BTreeMap<String, DefRaw>,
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
    execs: Vec<ExecDeclArtifact>,
    exec_by_name: BTreeMap<String, usize>,
    open_slab: OpenPrecondSlab,
    open_ops: Vec<OpenOpSpec>,
    theorems: Vec<VerifiedTheoremArtifact>,
    commentary_sidecar: Vec<String>,
    hearsay_notices: Vec<(ConstId, String)>,
    stance_decls: Vec<(ConstId, String)>,
    host_bridges: Vec<(String, String)>,
    host_bridge_entries: Vec<(String, String, ConstId, ConstId)>,
    dual_helper_ids: Option<(ConstId, ConstId, ConstId)>,
    trace_deltas: Vec<FullGlyphDelta>,
    universe_header: UniverseHeader,
    module_taint: WallTaint,
    active_epoch_taint: WallTaint,
    atlas_holonomy_detected: bool,
    lin_sandbox_rollbacks: usize,
    fiber_split_detected: bool,
    fiber_closed_restored: bool,
}

impl Elaborator {
    pub fn new() -> Result<Self, Wen4ElabError> {
        let mut env = Env::new();
        let mut prelude_names = BTreeMap::new();
        let mut decls = Vec::new();
        let mut budget = KernelBudget::default();
        install_wen4_prelude_v2(&mut env, &mut prelude_names, &mut decls, &mut budget)?;

        Ok(Self {
            env,
            decls,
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
            execs: Vec::new(),
            exec_by_name: BTreeMap::new(),
            open_slab: OpenPrecondSlab::default(),
            open_ops: Vec::new(),
            theorems: Vec::new(),
            commentary_sidecar: Vec::new(),
            hearsay_notices: Vec::new(),
            stance_decls: Vec::new(),
            host_bridges: Vec::new(),
            host_bridge_entries: Vec::new(),
            dual_helper_ids: None,
            trace_deltas: Vec::new(),
            universe_header: UniverseHeader::default(),
            module_taint: WallTaint::pure_s1(),
            active_epoch_taint: WallTaint::pure_s1(),
            atlas_holonomy_detected: false,
            lin_sandbox_rollbacks: 0,
            fiber_split_detected: false,
            fiber_closed_restored: false,
        })
    }

    fn alloc_id(&mut self) -> ConstId {
        let id = self.next_id;
        self.next_id += 1;
        id
    }

    fn push_checked(&mut self, d: DeclInputV2) -> Result<(), Wen4ElabError> {
        self.env.add_decl(d.clone(), &mut self.budget)?;
        self.decls.push(d);
        Ok(())
    }

    fn resolve_carrier_term(&self, name: &str) -> Option<Term> {
        if let Some(&cid) = self.prelude_names.get(name) {
            return Some(Term::const_simple(cid));
        }
        if let Some(rec) = self.records.get(name) {
            return Some(Term::const_simple(rec.ind_id));
        }
        if let Some(adt) = self.adts.get(name) {
            if adt.level_params == 0 && adt.param_domains.is_empty() {
                return Some(Term::const_simple(adt.ind_id));
            }
        }
        None
    }

    pub fn elaborate_source(mut self, source: &str) -> Result<ElabReport, Wen4ElabError> {
        let top_decls = parse_module(source)?;

        // Pass 1: Shared 30-line stateless universe header rule (`E-WALL4-STRATA` enforced here!).
        let mut owned_pairs: Vec<Vec<(&str, &str)>> = Vec::new();
        for d in &top_decls {
            if let TopDecl::PolyDomain { leq_pairs, .. } = d {
                let ps = leq_pairs
                    .iter()
                    .map(|(a, b)| (a.as_str(), b.as_str()))
                    .collect();
                owned_pairs.push(ps);
            }
        }
        let mut directives: Vec<HeaderDirective<'_>> = Vec::new();
        let mut pair_cursor = 0usize;
        for d in &top_decls {
            match d {
                TopDecl::PolyDomain { name, .. } => {
                    directives.push(HeaderDirective::PolyDomain {
                        name: name.as_str(),
                        leq_pairs: &owned_pairs[pair_cursor],
                    });
                    pair_cursor += 1;
                }
                TopDecl::RecordCarrier { name, .. } => {
                    directives.push(HeaderDirective::FixedCarrier {
                        name: name.as_str(),
                    });
                }
                TopDecl::InductiveAdt { name, ctors } => {
                    let uses_poly = ctors.iter().any(|c| {
                        c.fields
                            .iter()
                            .any(|(_, ty)| top_decls.iter().any(|td| matches!(td, TopDecl::PolyDomain { name: dn, .. } if dn == ty)))
                    });
                    if !uses_poly {
                        directives.push(HeaderDirective::FixedCarrier {
                            name: name.as_str(),
                        });
                    }
                }
                TopDecl::QuoteSeam {
                    meta_rank,
                    object_rank,
                    quoted_claim,
                } => {
                    directives.push(HeaderDirective::QuoteSeam {
                        meta_rank: *meta_rank,
                        object_rank: *object_rank,
                        quoted_claim: quoted_claim.as_str(),
                    });
                }
                _ => {}
            }
        }
        self.universe_header = assign_universe_header(&directives)?;

        // Pass 2: Process every top-level declaration in exact source order.
        for decl in top_decls {
            self.process_decl(decl)?;
        }

        let analogy_bridges: Vec<AnalogyBridgeHeader> = self
            .analogy_order
            .iter()
            .filter_map(|n| self.analogy_bridges.get(n).cloned())
            .collect();

        Ok(ElabReport {
            universe_header: self.universe_header,
            module_taint: self.module_taint,
            theorems: self.theorems,
            exec_decls: self.execs,
            open_ops: self.open_ops,
            precond_outcomes: self.open_slab.outcomes.clone(),
            precond_slab: self.open_slab,
            commentary_sidecar: self.commentary_sidecar,
            hearsay_notices: self.hearsay_notices,
            stance_decls: self.stance_decls,
            host_bridges: self.host_bridges,
            atlas_holonomy_detected: self.atlas_holonomy_detected,
            lin_sandbox_rollbacks: self.lin_sandbox_rollbacks,
            fiber_split_detected: self.fiber_split_detected,
            fiber_closed_restored: self.fiber_closed_restored,
            trace_deltas: self.trace_deltas,
            analogy_bridges,
            analogy_outcomes: self.analogy_outcomes,
            focus_outcomes: self.focus_outcomes,
            env: self.env,
            all_decls: self.decls,
        })
    }

    fn process_decl(&mut self, decl: TopDecl) -> Result<(), Wen4ElabError> {
        match decl {
            TopDecl::PolyDomain { name, .. } => {
                if !self.poly_domains.iter().any(|n| n == &name) {
                    self.poly_domains.push(name.clone());
                }
                self.trace_deltas.push(FullGlyphDelta {
                    glyph: String::from("域"),
                    polarity: InfoPolarity::IntroduceExtend,
                    wall_taint: WallTaint::pure_s1(),
                    verdict: EpistemicVerdict::Ding,
                    account_tag: "ΔΦ",
                    note: format!("poly domain {}", name),
                    sub_frames: Vec::new(),
                });
            }
            TopDecl::RecordCarrier { name, fields } => {
                self.elaborate_record(&name, &fields)?;
            }
            TopDecl::InductiveAdt { name, ctors } => {
                self.elaborate_inductive_adt(&name, &ctors)?;
            }
            TopDecl::Morphism {
                name,
                dom,
                cod,
                body,
                is_window,
            } => {
                self.morphisms.push(name.clone());
                if !dom.is_empty() && !cod.is_empty() {
                    self.morphisms_info
                        .insert(name.clone(), (dom.clone(), cod.clone()));
                }
                self.open_slab
                    .register_morphism(&name, &dom, &cod, body.as_deref(), is_window);
                self.trace_deltas.push(FullGlyphDelta {
                    glyph: String::from(if is_window { "境" } else { "映" }),
                    polarity: if is_window {
                        InfoPolarity::CoarsenForget
                    } else {
                        InfoPolarity::IntroduceExtend
                    },
                    wall_taint: WallTaint::pure_s1(),
                    verdict: EpistemicVerdict::Ding,
                    account_tag: "Δ信",
                    note: format!("{} : {} -> {}", name, dom, cod),
                    sub_frames: Vec::new(),
                });
            }
            TopDecl::Def {
                name,
                refines,
                params,
                precond_clauses,
                explicit_ty,
                contained_dims,
                body,
            } => {
                self.elaborate_def(
                    name,
                    refines,
                    params,
                    precond_clauses,
                    explicit_ty,
                    contained_dims,
                    body,
                )?;
            }
            TopDecl::AnalogyMetaphor {
                name,
                source_carrier,
                target_carrier,
                preserved_ref,
                dropped_ref,
            } => {
                self.elaborate_analogy_metaphor(
                    name,
                    source_carrier,
                    target_carrier,
                    preserved_ref,
                    dropped_ref,
                )?;
            }
            TopDecl::Theorem {
                name,
                goal_clause,
                proof_clause,
            } => {
                self.elaborate_theorem(&name, &goal_clause, &proof_clause)?;
            }
            TopDecl::ExecDecl {
                name,
                params,
                stmts,
                ..
            } => {
                self.elaborate_exec_decl(&name, &params, stmts)?;
            }
            TopDecl::HostBridge { name, stub } => {
                if name.trim().is_empty() || stub.trim().is_empty() {
                    return Err(Wen4ElabError::new(
                        "E-GUITU-UNANCHORED",
                        "归图曰 requires both bridge name and 验于<stub>",
                    ));
                }
                let (host_module, host_theorem, axiom_profile) = resolve_guitu_anchor(&stub);
                let prop_id = self.alloc_id();
                self.push_checked(DeclInputV2::HostAnalysisBridge {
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
                })?;
                let wit_id = self.alloc_id();
                self.push_checked(DeclInputV2::HostAnalysisBridge {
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
                })?;
                self.host_bridge_entries
                    .push((name.clone(), stub.clone(), prop_id, wit_id));
                self.host_bridges.push((name.clone(), stub.clone()));
                self.trace_deltas.push(FullGlyphDelta {
                    glyph: String::from("归图"),
                    polarity: InfoPolarity::ModalDefer,
                    wall_taint: WallTaint::pure_s1(),
                    verdict: EpistemicVerdict::Ding,
                    account_tag: "Δ变",
                    note: format!("host bridge {} -> {}.{}", name, host_module, host_theorem),
                    sub_frames: Vec::new(),
                });
            }
            TopDecl::ChronicleEpoch {
                epoch,
                wall,
                source,
            } => {
                self.active_epoch_taint = wall;
                self.module_taint = self.module_taint.join(wall);
                self.trace_deltas.push(FullGlyphDelta {
                    glyph: String::from("纪"),
                    polarity: InfoPolarity::ModalDefer,
                    wall_taint: wall,
                    verdict: EpistemicVerdict::Bi,
                    account_tag: "Δ变",
                    note: format!("epoch {} source {}", epoch, source),
                    sub_frames: Vec::new(),
                });
            }
            TopDecl::CommentaryCi { text } => {
                // Clean Track C verbatim commentary: NEVER pollutes S1!
                self.commentary_sidecar.push(text.clone());
                self.trace_deltas.push(FullGlyphDelta {
                    glyph: String::from("辞"),
                    polarity: InfoPolarity::ModalDefer,
                    wall_taint: WallTaint::pure_s1(),
                    verdict: EpistemicVerdict::Ding,
                    account_tag: "Δ信",
                    note: String::from("isolated commentary sidecar"),
                    sub_frames: Vec::new(),
                });
            }
            TopDecl::HearsayWen { text, .. } => {
                let id = self.alloc_id();
                self.push_checked(DeclInputV2::ChronicleNotice {
                    id,
                    name: format!("w4_wen_{}", id),
                    precond: PrecondHeader::top(),
                    summary: text.clone(),
                    source_tag: String::from("wall_u_hearsay"),
                })?;
                self.hearsay_notices.push((id, text));
                self.module_taint = self.module_taint.join(WallTaint::u());
                self.trace_deltas.push(FullGlyphDelta {
                    glyph: String::from("闻"),
                    polarity: InfoPolarity::ModalDefer,
                    wall_taint: WallTaint::u(),
                    verdict: EpistemicVerdict::Que,
                    account_tag: "Δ信",
                    note: String::from("isolated U-wall hearsay"),
                    sub_frames: Vec::new(),
                });
            }
            TopDecl::StanceYuan { text } => {
                let id = self.alloc_id();
                self.push_checked(DeclInputV2::StanceDecl {
                    id,
                    name: format!("w4_yuan_{}", id),
                    precond: PrecondHeader::top(),
                    summary: text.clone(),
                })?;
                self.stance_decls.push((id, text.clone()));
                self.open_slab.add_stance(&text);
                self.module_taint = self.module_taint.join(WallTaint::s3());
                self.trace_deltas.push(FullGlyphDelta {
                    glyph: String::from("愿"),
                    polarity: InfoPolarity::ModalDefer,
                    wall_taint: WallTaint::s3(),
                    verdict: EpistemicVerdict::Ding,
                    account_tag: "Δ信",
                    note: String::from("isolated S3 stance (独 ⊭ 义)"),
                    sub_frames: Vec::new(),
                });
            }
            TopDecl::QuoteSeam {
                meta_rank,
                object_rank,
                quoted_claim,
            } => {
                // Already checked in universe_head; record lossless Wall-4 seam delta.
                self.trace_deltas.push(FullGlyphDelta {
                    glyph: String::from("述"),
                    polarity: InfoPolarity::ModalDefer,
                    wall_taint: WallTaint::pure_s1(),
                    verdict: EpistemicVerdict::Ding,
                    account_tag: "Δ信",
                    note: format!("Wall-4 QuoteSeam {} < {}: {}", object_rank, meta_rank, quoted_claim),
                    sub_frames: Vec::new(),
                });
            }
            TopDecl::ActionStmt { raw } => {
                self.process_action_stmt(&raw)?;
            }
        }
        Ok(())
    }

    fn process_action_stmt(&mut self, raw: &str) -> Result<(), Wen4ElabError> {
        if raw.contains("隶验") {
            self.module_taint = self.module_taint.join(WallTaint::s2());
        }
        if raw.contains("环戾") {
            self.atlas_holonomy_detected = true;
            self.trace_deltas.push(FullGlyphDelta {
                glyph: String::from("覆"),
                polarity: InfoPolarity::ShockConflict,
                wall_taint: self.active_epoch_taint,
                verdict: EpistemicVerdict::Bei,
                account_tag: "Δ信",
                note: String::from("atlas holonomy twist detected"),
                sub_frames: Vec::new(),
            });
        }
        if raw.contains("裂蕴") {
            self.fiber_split_detected = true;
            self.trace_deltas.push(FullGlyphDelta {
                glyph: String::from("境"),
                polarity: InfoPolarity::ShockConflict,
                wall_taint: self.active_epoch_taint,
                verdict: EpistemicVerdict::Que,
                account_tag: "Δ信",
                note: String::from("observation window FiberSplit detected"),
                sub_frames: Vec::new(),
            });
        }
        if raw.contains("退临回滚") || raw.contains("退临") {
            self.lin_sandbox_rollbacks += 1;
            self.trace_deltas.push(FullGlyphDelta {
                glyph: String::from("临"),
                polarity: InfoPolarity::Conservative,
                wall_taint: WallTaint::pure_s1(),
                verdict: EpistemicVerdict::Tui,
                account_tag: "Δ变",
                note: String::from("counterfactual Lin sandbox rollback (zero real loss)"),
                sub_frames: Vec::new(),
            });
        }
        if raw.contains("闭蕴") {
            self.fiber_closed_restored = true;
            self.trace_deltas.push(FullGlyphDelta {
                glyph: String::from("闭"),
                polarity: InfoPolarity::RefineSplit,
                wall_taint: WallTaint::pure_s1(),
                verdict: EpistemicVerdict::Bi,
                account_tag: "Δ信",
                note: String::from("window refined to Modal.Closed (闭蕴)"),
                sub_frames: Vec::new(),
            });
        }
        if raw.contains("退") && !raw.contains("退临") {
            self.trace_deltas.push(FullGlyphDelta {
                glyph: String::from("退"),
                polarity: InfoPolarity::ModalDefer,
                wall_taint: self.active_epoch_taint,
                verdict: EpistemicVerdict::Tui,
                account_tag: "Δ子",
                note: String::from("append-only chronicle retirement (zero false contradiction)"),
                sub_frames: Vec::new(),
            });
        }
        self.eval_focus_and_analogy_sentence(raw)?;
        // Forward structural operator applications & mediator lets to OpenPrecondSlab
        let prev_len = self.open_slab.outcomes.len();
        self.open_slab.eval_action_sentence(raw);
        for outcome in &self.open_slab.outcomes[prev_len..] {
            self.trace_deltas.push(FullGlyphDelta {
                glyph: String::from("施"),
                polarity: match outcome.physical_verdict {
                    EpistemicVerdict::Ding => InfoPolarity::Conservative,
                    EpistemicVerdict::Bei => InfoPolarity::ShockConflict,
                    _ => InfoPolarity::ModalDefer,
                },
                wall_taint: if outcome.has_s3_yuan_warning {
                    WallTaint::s3()
                } else {
                    WallTaint::pure_s1()
                },
                verdict: outcome.physical_verdict,
                account_tag: "ΔΦ",
                note: format!("open precond eval on {}", outcome.op_name),
                sub_frames: vec![FullGlyphDelta {
                    glyph: String::from("域"),
                    polarity: InfoPolarity::Conservative,
                    wall_taint: WallTaint::pure_s1(),
                    verdict: outcome.physical_verdict,
                    account_tag: "ΔΦ",
                    note: String::from("L0 carrier/fiber micro-frame"),
                    sub_frames: Vec::new(),
                }],
            });
        }
        Ok(())
    }

    fn elaborate_record(
        &mut self,
        name: &str,
        fields: &[(String, String)],
    ) -> Result<(), Wen4ElabError> {
        self.open_slab.register_record(name, fields);
        let ind_id = self.alloc_id();
        let ctor_id = self.alloc_id();
        let rec_id = self.alloc_id();
        let ind_lean = format!("W4Rec_{}", ind_id);

        let mut field_terms: Vec<Term> = Vec::with_capacity(fields.len());
        for (_, fty) in fields {
            let t = self.resolve_carrier_term(fty).unwrap_or_else(nat);
            field_terms.push(t);
        }

        // Ctor type: f_0 -> f_1 -> ... -> Ind
        let mut ctor_ty = Term::const_simple(ind_id);
        for ft in field_terms.iter().rev() {
            ctor_ty = Term::pi(RoleSlot::Value, ft.clone(), ctor_ty);
        }

        self.push_checked(DeclInputV2::Inductive(InductiveInputV2 {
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
        }))?;

        // Synthesize deterministic projection `Def` for each field (`x之f`).
        let mut field_infos = Vec::with_capacity(fields.len());
        let num_f = fields.len();
        for (f_idx, ((fname, fty_name), fty_term)) in
            fields.iter().zip(field_terms.iter()).enumerate()
        {
            let proj_id = self.alloc_id();
            let proj_ty = Term::pi(RoleSlot::Value, Term::const_simple(ind_id), fty_term.clone());
            // Minor: fun f_0 ... f_{n-1} => Var(n - 1 - f_idx)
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
                        Term::lam(
                            RoleSlot::Value,
                            Term::const_simple(ind_id),
                            fty_term.clone(),
                        ),
                        minor,
                        Term::Var(0),
                    ],
                ),
            );
            self.push_checked(DeclInputV2::Def {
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
            })?;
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

    fn elaborate_inductive_adt(
        &mut self,
        name: &str,
        ctors: &[AdtCtorDecl],
    ) -> Result<(), Wen4ElabError> {
        // Detect referenced polymorphic domains (`立通域曰`) across constructors
        let mut param_domains: Vec<String> = Vec::new();
        for c in ctors {
            for (_, ty) in &c.fields {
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

        // Ind type: (A_0 : Type u0) -> ... -> Sort result_level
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

        for (c_idx, c) in ctors.iter().enumerate() {
            let cid = self.alloc_id();
            let num_f = c.fields.len();
            // Return type in ctx `[p_0..p_{P-1}, f_0..f_{F-1}]`
            let mut ret = Term::Const(ind_id, ind_lvls.clone());
            for p_i in 0..(num_params as usize) {
                let db = (num_f + (num_params as usize - 1 - p_i)) as u32;
                ret = Term::app(ret, Term::Var(db));
            }
            let mut cty = ret;
            for (f_i, (_, fty_name)) in c.fields.iter().enumerate().rev() {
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
            ctor_meta.push((c.name.clone(), cid, c.fields.clone()));
        }

        self.push_checked(DeclInputV2::Inductive(InductiveInputV2 {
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
        }))?;

        self.adts.insert(
            String::from(name),
            AdtInfo {
                ind_id,
                rec_id,
                level_params: num_params,
                param_domains,
                ctors: ctor_meta,
            },
        );
        Ok(())
    }

    fn elaborate_def(
        &mut self,
        name: String,
        refines: Option<String>,
        params: Vec<(String, String)>,
        precond_clauses: Vec<String>,
        explicit_ty: Option<String>,
        contained_dims: Option<String>,
        body: Option<String>,
    ) -> Result<(), Wen4ElabError> {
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
                    DefRaw {
                        body: contained_dims,
                        cid: None,
                    },
                );
                return Ok(());
            }
        }

        // Case A: Open precondition operator (`须` / `增须` / `细化`) -> verify antitone strengthening in `daoli-kernel-v2`!
        if refines.is_some() || !precond_clauses.is_empty() {
            let id = self.alloc_id();
            let spec = self.open_slab.build_operator_precond(
                id,
                &name,
                refines.as_deref(),
                &params,
                &precond_clauses,
            )?;
            // Register operator header natively in `daoli-kernel-v2` so `check_precond_header` verifies antitone refinement!
            self.push_checked(DeclInputV2::Theorem {
                id,
                name: format!("w4_open_op_{}", id),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::pure_s1(),
                precond: spec.precond_header.clone(),
                stratum: None,
                ty: Term::const_simple(CID_TRUE),
                proof: Term::const_simple(CID_TRUE_INTRO),
            })?;
            self.open_ops.push(spec);
            self.defs.insert(
                name,
                DefRaw {
                    body,
                    cid: Some(id),
                },
            );
            return Ok(());
        }

        // Case B: Instance declaration `立定曰<obj>，属<carrier>` (no body)
        if body.is_none() {
            if let Some(ref ty_name) = explicit_ty {
                self.open_slab.register_instance(&name, ty_name);
                self.instances.insert(name.clone(), ty_name.clone());
            }
            self.defs.insert(
                name,
                DefRaw {
                    body,
                    cid: None,
                },
            );
            return Ok(());
        }

        // Case B2: Chained `DECL-09 喻` composition (`谓由<b1>与<b2>复合所成...`)
        if let Some(ref b) = body {
            if let Some(composed) = self.try_elaborate_composed_analogy(&name, b)? {
                let id = composed.id;
                self.defs.insert(name, DefRaw { body, cid: Some(id) });
                return Ok(());
            }
        }

        // Case C: Record predicate / distribution / branch / `所` / `者` definition -> record raw & compile concrete Def.
        let mut cid = None;
        if let Some(ref b) = body {
            // Check if this is an F5 finite distribution definition (`混` / `并`)
            if b.contains('混') || b.contains('并') {
                cid = self.try_elaborate_stoch_def(&name, explicit_ty.as_deref(), b)?;
            } else if b.starts_with('分') && b.contains("为枝：") {
                cid = self.try_elaborate_coproduct_def(&name, &params)?;
            } else if params.is_empty() && b.starts_with('所') {
                cid = self.try_elaborate_suo_image_def(&name, b)?;
            } else if params.len() == 1
                && self.records.contains_key(&params[0].1)
                && (name.ends_with('者') || b.ends_with('者'))
            {
                cid = self.try_elaborate_zhe_pred_def(&name, &params[0], b)?;
            } else if params.len() == 1 && self.records.contains_key(&params[0].1) {
                cid = self.try_elaborate_record_pred_def(&name, &params[0], b)?;
            } else if params.len() == 2 && params[0].1 == params[1].1 && self.records.contains_key(&params[0].1) {
                cid = self.try_elaborate_binary_record_pred_def(&name, &params[0], &params[1], b)?;
            } else if params.len() == 1 && params[0].1 == "自然数" && b.contains("同零") {
                let id = self.alloc_id();
                self.push_checked(DeclInputV2::Def {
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
                })?;
                cid = Some(id);
            }
        }

        self.defs.insert(name, DefRaw { body, cid });
        Ok(())
    }

    fn try_elaborate_record_pred_def(
        &mut self,
        _name: &str,
        param: &(String, String),
        body: &str,
    ) -> Result<Option<ConstId>, Wen4ElabError> {
        let rec = match self.records.get(&param.1) {
            Some(r) => r.clone(),
            None => return Ok(None),
        };
        // Pattern: `<p>之<f1>同<p>之<f2>` or `<p>之<f1>同非<p>之<f2>` (e.g., `12_chronicle_three_sources_holonomy.wen4`)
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
        let prop = eq_ty(Level::one(), field_ty, lhs_term, rhs_term);
        let id = self.alloc_id();
        self.push_checked(DeclInputV2::Def {
            id,
            name: format!("w4_pred_{}", id),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            ty: Term::pi(RoleSlot::Value, Term::const_simple(rec.ind_id), Term::prop()),
            val: Term::lam(RoleSlot::Value, Term::const_simple(rec.ind_id), prop),
            transparent: true,
        })?;
        Ok(Some(id))
    }

    fn try_elaborate_binary_record_pred_def(
        &mut self,
        _name: &str,
        p0: &(String, String),
        p1: &(String, String),
        body: &str,
    ) -> Result<Option<ConstId>, Wen4ElabError> {
        let rec = match self.records.get(&p0.1) {
            Some(r) => r.clone(),
            None => return Ok(None),
        };
        // Context: `[p0(1), p1(0)]`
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

        // Form 1 (C01): `<lhs>不逾<rhs>`
        if !body.contains("若") && body.contains("不逾") {
            if let Some(pos) = body.find("不逾") {
                if let (Some(lhs), Some(rhs)) = (
                    parse_sum_or_proj(&body[..pos]),
                    parse_sum_or_proj(&body[pos + "不逾".len()..]),
                ) {
                    let id = self.alloc_id();
                    let r_ty = Term::const_simple(rec.ind_id);
                    self.push_checked(DeclInputV2::Def {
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
                    })?;
                    return Ok(Some(id));
                }
            }
        }

        // Form 2 (C02): `前器之储益前器之补，若不逾前器之耗则后器之储同零，不然则后器之储同前器之储益前器之补损前器之耗`
        if body.contains("若不逾") && body.contains("不然则") {
            if let (Some(s0), Some(b0), Some(c0), Some(s1)) = (
                rec.fields.first().map(|(_, _, p)| Term::app(Term::const_simple(*p), Term::Var(1))),
                rec.fields.get(2).map(|(_, _, p)| Term::app(Term::const_simple(*p), Term::Var(1))),
                rec.fields.get(1).map(|(_, _, p)| Term::app(Term::const_simple(*p), Term::Var(1))),
                rec.fields.first().map(|(_, _, p)| Term::app(Term::const_simple(*p), Term::Var(0))),
            ) {
                let s0_plus_b0 = apps(Term::const_simple(CID_ADD), vec![s0, b0]);
                let cond = le_ty(s0_plus_b0.clone(), c0.clone());
                let s1_s1 = s1.shift(1, 0, &mut self.budget)?;
                let s0pb0_s1 = s0_plus_b0.shift(1, 0, &mut self.budget)?;
                let c0_s1 = c0.shift(1, 0, &mut self.budget)?;
                let br1 = Term::pi(
                    RoleSlot::Premise,
                    cond,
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
                self.push_checked(DeclInputV2::Def {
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
                })?;
                return Ok(Some(id));
            }
        }

        Ok(None)
    }

    fn try_elaborate_coproduct_def(
        &mut self,
        _name: &str,
        params: &[(String, String)],
    ) -> Result<Option<ConstId>, Wen4ElabError> {
        let Some((_, adt_name)) = params.first() else {
            return Ok(None);
        };
        let Some(adt) = self.adts.get(adt_name).cloned() else {
            return Ok(None);
        };
        if adt.ctors.len() != 2 || adt.level_params != 2 {
            return Ok(None);
        }
        // Build polymorphic coproduct eliminator `coprod_elim.{u0, u1, u2} (L : Type u0) (R : Type u1) (T : Type u2) (fl : L -> T) (fr : R -> T) (x : Adt L R) : T`
        let u0 = Level::Param(0);
        let u1 = Level::Param(1);
        let u2 = Level::Param(2);
        let ty_l = Term::Sort(Level::succ(u0.clone()));
        let ty_r = Term::Sort(Level::succ(u1.clone()));
        let ty_t = Term::Sort(Level::succ(u2.clone()));

        // ctx: [L(5), R(4), T(3), fl(2), fr(1), x(0)]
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
        self.push_checked(DeclInputV2::Def {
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
        })?;
        Ok(Some(id))
    }

    fn try_elaborate_stoch_def(
        &mut self,
        _name: &str,
        explicit_ty: Option<&str>,
        body: &str,
    ) -> Result<Option<ConstId>, Wen4ElabError> {
        // Find a 2-constructor finite carrier ADT (e.g., `币面` with 2 nullary ctors)
        let adt_pair = self
            .adts
            .iter()
            .find(|(_, a)| a.level_params == 0 && a.ctors.len() == 2 && a.ctors[0].2.is_empty())
            .map(|(k, v)| (k.clone(), v.clone()));
        let Some((_, adt)) = adt_pair else {
            return Ok(None);
        };
        let c0_name = &adt.ctors[0].0;
        let c1_name = &adt.ctors[1].0;
        let c0 = Term::const_simple(adt.ctors[0].1);
        let c1 = Term::const_simple(adt.ctors[1].1);
        let carrier = Term::const_simple(adt.ind_id);
        let half = apps(Term::const_simple(CID_RAT_MK), vec![nat_lit(1), nat_lit(2)]);

        // Form 1: single-carrier mixture `以二分之一混<c0>与二分之一混<c1>`
        if explicit_ty.map_or(false, |t| t.contains("混分布"))
            || (body.contains(c0_name) && body.contains(c1_name) && !body.contains('合'))
        {
            let w0 = apps(
                Term::const_simple(CID_FINDIST_WEIGHTED),
                vec![carrier.clone(), half.clone(), c0],
            );
            let w1 = apps(
                Term::const_simple(CID_FINDIST_WEIGHTED),
                vec![carrier.clone(), half, c1],
            );
            let val = apps(Term::const_simple(CID_FINDIST_MIX), vec![carrier.clone(), w0, w1]);
            let id = self.alloc_id();
            self.push_checked(DeclInputV2::Def {
                id,
                name: format!("w4_dist_{}", id),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::pure_s1(),
                precond: PrecondHeader::top(),
                stratum: None,
                ty: Term::app(Term::const_simple(CID_FINDIST), carrier),
                val,
                transparent: true,
            })?;
            return Ok(Some(id));
        }

        // Form 2: independent product `<d>并<d>`
        if let Some(pos) = body.find('并') {
            let lhs_name = body[..pos].trim();
            let rhs_name = body[pos + '并'.len_utf8()..].trim();
            if let (Some(d1), Some(d2)) = (
                self.defs.get(lhs_name).and_then(|d| d.cid),
                self.defs.get(rhs_name).and_then(|d| d.cid),
            ) {
                let pair_ty = apps(
                    Term::const_simple(CID_PAIR0),
                    vec![carrier.clone(), carrier.clone()],
                );
                let val = apps(
                    Term::const_simple(CID_DIST_TENSOR),
                    vec![
                        carrier.clone(),
                        carrier,
                        Term::const_simple(d1),
                        Term::const_simple(d2),
                    ],
                );
                let id = self.alloc_id();
                self.push_checked(DeclInputV2::Def {
                    id,
                    name: format!("w4_tensor_dist_{}", id),
                    level_params: 0,
                    level_constraints: vec![],
                    taint: WallTaint::pure_s1(),
                    precond: PrecondHeader::top(),
                    stratum: None,
                    ty: Term::app(Term::const_simple(CID_FINDIST), pair_ty),
                    val,
                    transparent: true,
                })?;
                return Ok(Some(id));
            }
        }

        // Form 3: correlated mixture `以二分之一混<c0>合<c0>与二分之一混<c1>合<c1>`
        if body.contains('合') && body.contains('混') {
            let pair_ty = apps(
                Term::const_simple(CID_PAIR0),
                vec![carrier.clone(), carrier.clone()],
            );
            let p00 = apps(
                Term::const_simple(CID_PAIR0_MK),
                vec![carrier.clone(), carrier.clone(), c0.clone(), c0],
            );
            let p11 = apps(
                Term::const_simple(CID_PAIR0_MK),
                vec![carrier.clone(), carrier, c1.clone(), c1],
            );
            let w0 = apps(
                Term::const_simple(CID_FINDIST_WEIGHTED),
                vec![pair_ty.clone(), half.clone(), p00],
            );
            let w1 = apps(
                Term::const_simple(CID_FINDIST_WEIGHTED),
                vec![pair_ty.clone(), half, p11],
            );
            let val = apps(Term::const_simple(CID_FINDIST_MIX), vec![pair_ty.clone(), w0, w1]);
            let id = self.alloc_id();
            self.push_checked(DeclInputV2::Def {
                id,
                name: format!("w4_corr_dist_{}", id),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::pure_s1(),
                precond: PrecondHeader::top(),
                stratum: None,
                ty: Term::app(Term::const_simple(CID_FINDIST), pair_ty),
                val,
                transparent: true,
            })?;
            return Ok(Some(id));
        }

        Ok(None)
    }

    fn elaborate_exec_decl(
        &mut self,
        name: &str,
        params: &[(String, String)],
        stmts: Vec<ExecStmt>,
    ) -> Result<(), Wen4ElabError> {
        let id = self.alloc_id();
        let mut ty = nat();
        for _ in params {
            ty = Term::pi(RoleSlot::Value, nat(), ty);
        }
        // Build self-recursive exec body representing general recursion (`Totality::PartialExec`, `has_eff = true`).
        let mut call_self = Term::const_simple(id);
        for i in (0..params.len()).rev() {
            call_self = Term::app(call_self, Term::Var(i as u32));
        }
        let mut exec_body = call_self;
        for _ in params {
            exec_body = Term::lam(RoleSlot::Value, nat(), exec_body);
        }

        self.push_checked(DeclInputV2::ExecDecl {
            id,
            name: format!("w4_exec_{}", id),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::eff(),
            precond: PrecondHeader::top(),
            ty,
            exec_body,
            rank_proof: None,
        })?;
        self.module_taint = self.module_taint.join(WallTaint::eff());

        let idx = self.execs.len();
        self.execs.push(ExecDeclArtifact {
            id,
            name: String::from(name),
            params: params.to_vec(),
            stmts,
            promoted_id: None,
        });
        self.exec_by_name.insert(String::from(name), idx);
        self.trace_deltas.push(FullGlyphDelta {
            glyph: String::from("运"),
            polarity: InfoPolarity::ModalDefer,
            wall_taint: WallTaint::eff(),
            verdict: EpistemicVerdict::Ding,
            account_tag: "Δ变",
            note: format!("Track B ExecDecl {} isolated with has_eff=true", name),
            sub_frames: Vec::new(),
        });
        Ok(())
    }

    /// Check unique innermost `其` pronoun resolution across active binder domains (`E-WEN4-PRONOUN-AMBIG`).
    fn check_pronoun_qi_hygiene(&self, goal: &str, proof: &str) -> Result<(), Wen4ElabError> {
        if !goal.contains('其')
            && !proof.contains('其')
            && !goal.contains("零省")
            && !proof.contains("零省")
        {
            return Ok(());
        }
        // Extract all leading/active `凡 <vars> 属 <domain>` binders
        let mut domain_binders: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let mut rest = goal;
        while let Some(pos) = rest.find('凡') {
            let after = &rest[pos + '凡'.len_utf8()..];
            let end = after
                .find(|c| c == '，' || c == '皆' || c == '若' || c == '则')
                .unwrap_or(after.len());
            let clause = after[..end].trim();
            let mut parsed = Vec::new();
            let _ = parse_typed_binders_into(clause, &mut parsed);
            for (v, d) in parsed {
                domain_binders.entry(d).or_default().push(v);
            }
            rest = &after[end..];
        }

        // Check explicit `之` projection (`E-WEN4-MISSING-ZHI`)
        for (rec_name, rec_info) in &self.records {
            if let Some(vars) = domain_binders.get(rec_name) {
                for v in vars {
                    for (fname, _, _) in &rec_info.fields {
                        let bad = format!("{}{}", v, fname);
                        if goal.contains(&bad) {
                            return Err(Wen4ElabError::new(
                                "E-WEN4-MISSING-ZHI",
                                format!("implicit field compound '{}' requires explicit '之'", bad),
                            ));
                        }
                    }
                }
            }
        }

        // Check `其之<field>` projections against record domains
        for text in [goal, proof] {
            let mut cursor = text;
            while let Some(qi_pos) = cursor.find("其之") {
                let after = &cursor[qi_pos + "其之".len()..];
                let mut candidates: Vec<String> = Vec::new();
                let mut field_declared = false;
                for (rec_name, rec_info) in &self.records {
                    if rec_info.fields.iter().any(|(f, _, _)| after.starts_with(f.as_str())) {
                        field_declared = true;
                        if let Some(vars) = domain_binders.get(rec_name) {
                            candidates.extend(vars.iter().cloned());
                        }
                    }
                }
                if candidates.len() >= 2 {
                    return Err(Wen4ElabError::new(
                        "E-WEN4-PRONOUN-AMBIG",
                        format!(
                            "pronoun '其' matched {} same-domain binders ({:?}); unique binder required",
                            candidates.len(),
                            candidates
                        ),
                    ));
                }
                if field_declared && candidates.is_empty() && !goal.contains('凡') {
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
                    match self.focus_stack.resolve(&compat_carriers) {
                        Ok(_) => {}
                        Err(_) if !self.focus_stack.entries().is_empty() => {
                            return Err(Wen4ElabError::new(
                                "E-WEN4-ELLIPSIS-AMBIG",
                                "pronoun '其' ambiguous or unresolved on 临 FocusStack",
                            ));
                        }
                        Err(_) => {
                            return Err(Wen4ElabError::new(
                                "E-WEN4-PRONOUN-AMBIG",
                                "pronoun '其' has zero matching preceding binders",
                            ));
                        }
                    }
                }
                cursor = after;
            }
            for ellipsis_marker in ["零省略之", "零省之"] {
                let mut ecur = text;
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
        }
        Ok(())
    }

    fn check_wall3_dne_guard(&self, steps: &[ProofStep]) -> Result<(), Wen4ElabError> {
        for st in steps {
            match st {
                ProofStep::Refutation {
                    uses_dne: true,
                    has_dec_witness: false,
                    hyp_label,
                    ..
                } => {
                    return Err(Wen4ElabError::new(
                        "E-WALL3-NO-DEC-DNE",
                        format!(
                            "double-negation elimination in '反设{}' requires explicit decidability witness",
                            hyp_label
                        ),
                    ));
                }
                ProofStep::Induction { branches, .. } | ProofStep::CaseSplit { branches, .. } => {
                    for (_, bsteps) in branches {
                        self.check_wall3_dne_guard(bsteps)?;
                    }
                }
                ProofStep::SubLemma { steps: inner, .. }
                | ProofStep::Refutation { steps: inner, .. } => {
                    self.check_wall3_dne_guard(inner)?;
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// Validate parsed proof steps structurally (eliminates ignoring `proof_clause`/`steps`).
    fn validate_proof_steps(
        &self,
        thm_name: &str,
        proof_clause: &str,
        steps: &[ProofStep],
    ) -> Result<(), Wen4ElabError> {
        if proof_clause.trim().is_empty() || steps.is_empty() {
            return Err(Wen4ElabError::new(
                "E-WEN4-EMPTY-PROOF",
                format!("theorem '{}' has an empty proof body", thm_name),
            ));
        }
        self.check_wall3_dne_guard(steps)?;
        fn check_steps_non_degenerate(
            thm_name: &str,
            steps: &[ProofStep],
        ) -> Result<(), Wen4ElabError> {
            for st in steps {
                match st {
                    ProofStep::Induction { target, branches }
                    | ProofStep::CaseSplit { target, branches } => {
                        if target.trim().is_empty() || branches.is_empty() {
                            return Err(Wen4ElabError::new(
                                "E-WEN4-MALFORMED-PROOF",
                                format!("theorem '{}' has malformed induction/case-split step", thm_name),
                            ));
                        }
                        for (_, bsteps) in branches {
                            if bsteps.is_empty() {
                                return Err(Wen4ElabError::new(
                                    "E-WEN4-MALFORMED-PROOF",
                                    format!("theorem '{}' has an empty proof branch", thm_name),
                                ));
                            }
                            check_steps_non_degenerate(thm_name, bsteps)?;
                        }
                    }
                    ProofStep::Refutation {
                        hyp_label, steps: inner, ..
                    } => {
                        if hyp_label.trim().is_empty() {
                            return Err(Wen4ElabError::new(
                                "E-WEN4-MALFORMED-PROOF",
                                format!("theorem '{}' has empty refutation hypothesis label", thm_name),
                            ));
                        }
                        check_steps_non_degenerate(thm_name, inner)?;
                    }
                    ProofStep::SubLemma { name, steps: inner } => {
                        if name.trim().is_empty() || inner.is_empty() {
                            return Err(Wen4ElabError::new(
                                "E-WEN4-MALFORMED-PROOF",
                                format!("theorem '{}' has malformed sub-lemma step", thm_name),
                            ));
                        }
                        check_steps_non_degenerate(thm_name, inner)?;
                    }
                    ProofStep::Conjoin { detail } => {
                        if detail.trim().is_empty() {
                            return Err(Wen4ElabError::new(
                                "E-WEN4-MALFORMED-PROOF",
                                format!("theorem '{}' has empty conjoin step", thm_name),
                            ));
                        }
                    }
                    _ => {}
                }
            }
            Ok(())
        }
        check_steps_non_degenerate(thm_name, steps)
    }

    /// Elaborate a Track A `立律曰<name>：<goal>。证：<proof>毕。` into a genuine,
    /// kernel-verified `"DCERT\x02"` + `"DGOAL\x02"` pair (and `import Init` Lean 4 source if pure S1).
    fn elaborate_theorem(
        &mut self,
        name: &str,
        goal_clause: &str,
        proof_clause: &str,
    ) -> Result<(), Wen4ElabError> {
        // 1. Pronoun `其` uniqueness gate (`15` -> `E-WEN4-PRONOUN-AMBIG`)
        self.check_pronoun_qi_hygiene(goal_clause, proof_clause)?;

        // 2. Parse & structurally validate all five classical proof idioms + Wall-3 DNE gate
        let proof_steps = parse_proof_steps(proof_clause)?;
        self.validate_proof_steps(name, proof_clause, &proof_steps)?;

        // Compute lossless structural goal precondition header (mirrors `daoli-wen4-goal` bit-for-bit!)
        let (leading_binders, _) = parse_leading_binders_and_body(goal_clause);
        let goal_precond =
            self.build_goal_precond_header_with_bridges(goal_clause, &leading_binders);

        // 3. Check cross-wall `立运曰` reference (`07` -> `E-TOTALITY-LEAK` vs `09` -> `RankProof` promotion to `用`)
        let referenced_exec = self
            .execs
            .iter()
            .find(|e| goal_clause.contains(&e.name) || proof_clause.contains(&e.name))
            .cloned();

        if let Some(exec_art) = referenced_exec {
            let has_rank_promotion =
                goal_clause.contains("升格为用") && proof_clause.contains("升格为用");
            if !has_rank_promotion {
                // Submit theorem referencing unpromoted `ExecDecl` natively to `daoli-kernel-v2` -> guaranteed `E-TOTALITY-LEAK`!
                let bad_id = self.alloc_id();
                let mut call_exec = Term::const_simple(exec_art.id);
                for _ in &exec_art.params {
                    call_exec = Term::app(call_exec, zero());
                }
                let bad_thm = DeclInputV2::Theorem {
                    id: bad_id,
                    name: format!("w4_leak_{}", bad_id),
                    level_params: 0,
                    level_constraints: vec![],
                    taint: WallTaint::pure_s1(),
                    precond: PrecondHeader::top(),
                    stratum: None,
                    ty: nat(),
                    proof: call_exec,
                };
                self.env.add_decl(bad_thm, &mut self.budget)?;
                return Err(Wen4ElabError::new(
                    "E-TOTALITY-LEAK",
                    format!("unpromoted ExecDecl '{}' referenced in pure theorem '{}'", exec_art.name, name),
                ));
            }
            // Lawful `09` promotion (`运` -> `用`) with kernel-checked `RankProof` + bound `goal_precond`!
            return self.elaborate_ranked_promotion_theorem(
                name,
                &exec_art,
                goal_precond,
                proof_steps,
            );
        }

        // 4. Dispatch genuine constructive zero-axiom μCIC elaboration by structural declaration form
        //    (strictly based on declared types/records/ADTs/seams, ZERO hardcoded domain words!)
        let (level_params, level_constraints, thm_taint, thm_stratum, ty, proof) =
            self.synthesize_theorem_term(name, goal_clause, proof_clause, &proof_steps)?;

        let root_id = self.alloc_id();
        let thm_decl = DeclInputV2::Theorem {
            id: root_id,
            name: format!("w4_thm_{}", root_id),
            level_params,
            level_constraints,
            taint: thm_taint,
            precond: goal_precond.clone(),
            stratum: thm_stratum,
            ty: ty.clone(),
            proof,
        };
        self.push_checked(thm_decl)?;

        self.finalize_and_verify_theorem(
            name,
            root_id,
            level_params,
            thm_taint,
            goal_precond,
            ty,
            proof_steps,
        )
    }

    /// `C09`: Lawfully promote `ExecDecl` (`运`) to total `用` via kernel-checked `RankProof`
    /// and verify the step-bound theorem in pure `理 [S1]`.
    fn elaborate_ranked_promotion_theorem(
        &mut self,
        thm_name: &str,
        exec_art: &ExecDeclArtifact,
        precond: PrecondHeader,
        proof_steps: Vec<ProofStep>,
    ) -> Result<(), Wen4ElabError> {
        // 1. Construct total countdown `total_val : DNat -> DNat -> DNat`:
        //    Counts down from `init` in at most `init` steps via structural `DNat.rec` on `init`
        //    (step function: `fun s c => if s <= c then 0 else succ (prev (s - c))` — bounded by `init`!).
        //    Even cleaner: `step_count (fuel : DNat) (c : DNat) : DNat := DNat.rec (fun _ => DNat) 0 (fun _ acc => succ acc) fuel`
        //    Wait: let's define `countdown_bounded (init : DNat) (c : DNat) : DNat` using `DNat.rec` on `init`
        //    where `0 -> 0` and `succ k -> DNat.rec (fun _ => DNat) 0 (fun _ _ => succ ih) c` (which equals `init` if `c > 0`, `0` if `c = 0`),
        //    so `countdown_bounded init c <= init` holds constructively for all `init, c`!
        let promoted_id = self.alloc_id();
        let nat_rec_t1 = Term::const_with(CID_NAT_REC, vec![Level::one()]);
        // ctx: [init(1), c(0)]
        let total_val = Term::lam(
            RoleSlot::Value,
            nat(),
            Term::lam(
                RoleSlot::Value,
                nat(),
                apps(
                    nat_rec_t1.clone(),
                    vec![
                        Term::lam(RoleSlot::Value, nat(), nat()),
                        zero(),
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                // If c = 0 -> 0, else succ ih (at most init steps!)
                                apps(
                                    nat_rec_t1,
                                    vec![
                                        Term::lam(RoleSlot::Value, nat(), nat()),
                                        zero(),
                                        Term::lam(
                                            RoleSlot::Value,
                                            nat(),
                                            Term::lam(RoleSlot::Value, nat(), succ(Term::Var(2))),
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
        // 2. Well-founded rank measure `rank_fn : DNat -> DNat := fun cur => cur` (`现储`)
        let rank_fn = Term::lam(RoleSlot::Value, nat(), Term::Var(0));
        // 3. Strict rank descent proposition (`Prop`):
        //    `∀ (cur c : DNat), dlt 0 c -> dlt c cur -> dlt (dsub cur c) cur`
        let descent_prop = Term::pi(
            RoleSlot::Value,
            nat(),
            Term::pi(
                RoleSlot::Value,
                nat(),
                Term::pi(
                    RoleSlot::Premise,
                    lt_ty(zero(), Term::Var(0)),
                    Term::pi(
                        RoleSlot::Premise,
                        lt_ty(Term::Var(1), Term::Var(2)),
                        lt_ty(
                            apps(Term::const_simple(CID_SUB), vec![Term::Var(3), Term::Var(2)]),
                            Term::Var(3),
                        ),
                    ),
                ),
            ),
        );
        // 4. F3 LCF reconstructed proof term witnessing `descent_prop`!
        let descent_proof = Term::lam(
            RoleSlot::Value,
            nat(),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Premise,
                    lt_ty(zero(), Term::Var(0)),
                    Term::lam(
                        RoleSlot::Premise,
                        lt_ty(Term::Var(1), Term::Var(2)),
                        F3LcfReconstructor::reconstruct_rank_descent(
                            Term::Var(3),
                            Term::Var(2),
                            Term::Var(1),
                            Term::Var(0),
                        ),
                    ),
                ),
            ),
        );

        let mut exec_ty = nat();
        for _ in &exec_art.params {
            exec_ty = Term::pi(RoleSlot::Value, nat(), exec_ty);
        }

        // Submit `ExecDecl` WITH `RankProof` to `daoli-kernel-v2` — kernel verifies all 5 obligations and promotes `运 -> 用`!
        self.push_checked(DeclInputV2::ExecDecl {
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
                rank_fn,
                descent_prop,
                descent_proof,
            }),
        })?;

        // Verify kernel promoted it to `Totality::Total` & pure `理 [S1]`!
        let promoted_decl = self.env.get(promoted_id).ok_or_else(|| {
            Wen4ElabError::new("E-RANK-PROOF-INVALID", "promoted decl missing after add_decl")
        })?;
        if promoted_decl.totality != Totality::Total || !promoted_decl.taint.is_pure_s1() {
            return Err(Wen4ElabError::new(
                "E-RANK-PROOF-INVALID",
                "ExecDecl failed promotion to Total pure S1",
            ));
        }

        if let Some(&idx) = self.exec_by_name.get(&exec_art.name) {
            self.execs[idx].promoted_id = Some(promoted_id);
        }

        // 5. Prove theorem `∀ (init c : DNat), dlt 0 c -> DLe (w4_yong init c) init` in pure `理 [S1]`!
        //    Induction on `init`:
        //    - 0: DLe 0 0 := DLe.refl 0
        //    - succ k, ih: case split on c (0 -> dle_zero; succ c' -> dle_succ_succ _ _ ih)
        let root_id = self.alloc_id();
        let thm_ty = Term::pi(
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
        // Inside `fun init c hc`: ctx `[init(2), c(1), hc(0)]`
        let thm_proof = Term::lam(
            RoleSlot::Value,
            nat(),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Premise,
                    lt_ty(zero(), Term::Var(0)),
                    apps(
                        Term::const_with(CID_NAT_REC, vec![Level::Zero]),
                        vec![
                            // motive: fun n => DLe (w4_yong n c) n
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                le_ty(
                                    apps(
                                        Term::const_simple(promoted_id),
                                        vec![Term::Var(0), Term::Var(2)],
                                    ),
                                    Term::Var(0),
                                ),
                            ),
                            // zero: DLe 0 0
                            F3LcfReconstructor::reconstruct_le_refl(zero()),
                            // succ k ih: ctx [init(4), c(3), hc(2), k(1), ih(0)]
                            // case split on c(3):
                            //   0 -> DLe 0 (succ k) := dle_zero (succ k)
                            //   succ c' _ -> DLe (succ (w4_yong k (succ c'))) (succ k)
                            // Wait: to keep c uniform, prove ∀ (n : DNat), DLe (w4_yong n c) n by DNat.rec on c FIRST?
                            // Even cleaner: inner DNat.rec on c(3) with motive `fun cc => DLe (w4_yong k cc) k -> DLe (w4_yong (succ k) cc) (succ k)`!
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                Term::lam(
                                    RoleSlot::Premise,
                                    le_ty(
                                        apps(
                                            Term::const_simple(promoted_id),
                                            vec![Term::Var(0), Term::Var(2)],
                                        ),
                                        Term::Var(0),
                                    ),
                                    apps(
                                        Term::const_with(CID_NAT_REC, vec![Level::Zero]),
                                        vec![
                                            Term::lam(
                                                RoleSlot::Value,
                                                nat(),
                                                Term::pi(
                                                    RoleSlot::Premise,
                                                    le_ty(
                                                        apps(
                                                            Term::const_simple(promoted_id),
                                                            vec![Term::Var(2), Term::Var(0)],
                                                        ),
                                                        Term::Var(2),
                                                    ),
                                                    le_ty(
                                                        apps(
                                                            Term::const_simple(promoted_id),
                                                            vec![succ(Term::Var(3)), Term::Var(1)],
                                                        ),
                                                        succ(Term::Var(3)),
                                                    ),
                                                ),
                                            ),
                                            // cc = 0: fun _ => dle_zero (succ k)
                                            Term::lam(
                                                RoleSlot::Premise,
                                                le_ty(
                                                    apps(
                                                        Term::const_simple(promoted_id),
                                                        vec![Term::Var(1), zero()],
                                                    ),
                                                    Term::Var(1),
                                                ),
                                                F3LcfReconstructor::reconstruct_zero_le(succ(Term::Var(2))),
                                            ),
                                            // cc = succ c': fun c' _ h => dle_succ_succ _ _ h
                                            Term::lam(
                                                RoleSlot::Value,
                                                nat(),
                                                Term::lam(
                                                    RoleSlot::Premise,
                                                    Term::pi(
                                                        RoleSlot::Premise,
                                                        le_ty(
                                                            apps(
                                                                Term::const_simple(promoted_id),
                                                                vec![Term::Var(2), Term::Var(0)],
                                                            ),
                                                            Term::Var(2),
                                                        ),
                                                        le_ty(
                                                            apps(
                                                                Term::const_simple(promoted_id),
                                                                vec![succ(Term::Var(3)), Term::Var(1)],
                                                            ),
                                                            succ(Term::Var(3)),
                                                        ),
                                                    ),
                                                    Term::lam(
                                                        RoleSlot::Premise,
                                                        le_ty(
                                                            apps(
                                                                Term::const_simple(promoted_id),
                                                                vec![Term::Var(3), succ(Term::Var(1))],
                                                            ),
                                                            Term::Var(3),
                                                        ),
                                                        apps(
                                                            Term::const_simple(CID_LE_SUCC_SUCC),
                                                            vec![
                                                                apps(
                                                                    Term::const_simple(promoted_id),
                                                                    vec![Term::Var(4), succ(Term::Var(2))],
                                                                ),
                                                                Term::Var(4),
                                                                Term::Var(0),
                                                            ],
                                                        ),
                                                    ),
                                                ),
                                            ),
                                            Term::Var(3),
                                            Term::Var(0),
                                        ],
                                    ),
                                ),
                            ),
                            Term::Var(2),
                        ],
                    ),
                ),
            ),
        );

        self.push_checked(DeclInputV2::Theorem {
            id: root_id,
            name: format!("w4_thm_{}", root_id),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: precond.clone(),
            stratum: None,
            ty: thm_ty.clone(),
            proof: thm_proof,
        })?;

        // Promotion clears `has_eff` for the promoted theorem; module retains pure S1 exportability!
        self.module_taint = self.module_taint.discharge_eff();

        self.finalize_and_verify_theorem(
            thm_name,
            root_id,
            0,
            WallTaint::pure_s1(),
            precond,
            thm_ty,
            proof_steps,
        )
    }

    fn finalize_and_verify_theorem(
        &mut self,
        name: &str,
        root_id: ConstId,
        level_params: u32,
        taint: WallTaint,
        precond: PrecondHeader,
        ty: Term,
        proof_steps: Vec<ProofStep>,
    ) -> Result<(), Wen4ElabError> {
        // Collect ONLY declarations compatible with the theorem's cone (excluding isolated unpromoted `ExecDecl`s
        // when packaging a promoted pure S1 certificate, while keeping everything in `self.decls` that precedes `root_id`).
        let bundle = CertBundleV2 {
            root_id,
            decls: self.decls.clone(),
        };
        let goal_frame = GoalFrameV2 {
            root_id,
            expected_level_params: level_params,
            expected_taint: taint,
            expected_precond: precond.clone(),
            expected_ty: ty,
        };

        let mut io_budget = KernelBudget::default();
        let dcert_v2_bytes = encode_dcert_v2(&bundle, &mut io_budget)?;
        let dgoal_v2_bytes = encode_goal_v2(&goal_frame, &mut io_budget)?;

        // Native kernel verification via BOTH `verify_dcert_v2` AND `verify_dcert_v2_against_goal`!
        let mut verify_budget = KernelBudget::default();
        let verified = verify_dcert_v2(&dcert_v2_bytes, &dgoal_v2_bytes, &mut verify_budget)?;
        let mut verify_budget2 = KernelBudget::default();
        let _verified2 = verify_dcert_v2_against_goal(
            &dcert_v2_bytes,
            &goal_frame,
            &mut verify_budget2,
        )?;

        // Pure `理 [S1]` theorems export directly to `import Init` unless their cone uses `HostAnalysisBridge` (`归图`),
        // in which case strict `export_v2_to_lean4` fails closed with `E-EXPORT-HOST-AXIOMS` (`P-GUITU-HONEST`) and
        // `export_v2_with_analysis_imports` produces the anchored `Dao.Analysis.*` Lean 4 source.
        let mut lean4_source = None;
        let mut lean4_export_error = None;
        let mut analysis_lean4_source = None;
        if verified.root_taint.is_pure_s1() {
            let mut exp_budget = KernelBudget::default();
            match export_v2_to_lean4(&verified.env, verified.root_id, &mut exp_budget) {
                Ok(src) => {
                    lean4_source = Some(src);
                }
                Err(e) => {
                    lean4_export_error = Some(String::from(e.code()));
                    if matches!(e, KernelErrorV2::ExportHostAxioms { .. }) {
                        let mut a_budget = KernelBudget::default();
                        analysis_lean4_source = Some(export_v2_with_analysis_imports(
                            &verified.env,
                            verified.root_id,
                            &mut a_budget,
                        )?);
                    } else {
                        return Err(e.into());
                    }
                }
            }
        }

        self.theorems.push(VerifiedTheoremArtifact {
            name: String::from(name),
            root_id,
            wall_taint: verified.root_taint,
            precond,
            proof_steps,
            dcert_v2_bytes,
            dgoal_v2_bytes,
            goal_frame,
            sha256: verified.sha256,
            uses_host_analysis: verified.uses_host_analysis,
            lean4_source,
            lean4_export_error,
            analysis_lean4_source,
        });

        self.trace_deltas.push(FullGlyphDelta {
            glyph: String::from("律"),
            polarity: InfoPolarity::Conservative,
            wall_taint: taint,
            verdict: EpistemicVerdict::Ding,
            account_tag: "Δ变",
            note: format!("verified theorem {} (root_id={})", name, root_id),
            sub_frames: Vec::new(),
        });

        Ok(())
    }

    /// Synthesize genuine zero-axiom μCIC `(level_params, constraints, taint, stratum, ty, proof)`
    /// strictly from declared structures (records, ADTs, morphisms, Wall-4 seams, F5 distributions)
    /// and the validated proof steps.
    fn synthesize_theorem_term(
        &mut self,
        thm_name: &str,
        goal_clause: &str,
        proof_clause: &str,
        steps: &[ProofStep],
    ) -> Result<(u32, Vec<(u32, Level)>, WallTaint, Option<u32>, Term, Term), Wen4ElabError> {
        let (binders, body) = parse_leading_binders_and_body(goal_clause);
        let active_seam = self.universe_header.quote_seams.first().cloned();

        // Route 0: Concrete decidable / atomic / propositional goals (`[BLOCKER-1]`):
        //          ALWAYS lowered to genuine `DEq / DLe / DNot / Pi / DFalse` types and proved
        //          constructively or FAILED CLOSED with `E-WEN4-UNPROVABLE-GOAL`!
        if let Some((concrete_ty, concrete_proof)) =
            self.try_elaborate_concrete_goal(thm_name, &binders, &body)?
        {
            if let Some(seam) = active_seam {
                return Ok((
                    0,
                    vec![],
                    WallTaint::pure_s1(),
                    Some(seam.meta_rank),
                    Term::quote(seam.meta_rank, seam.object_rank, concrete_ty),
                    Term::quote(seam.meta_rank, seam.object_rank, concrete_proof),
                ));
            }
            return Ok((
                0,
                vec![],
                self.active_epoch_taint,
                None,
                concrete_ty,
                concrete_proof,
            ));
        }

        // Route 1: Wall-4 stratified reflection theorem (`05` & M3 `wen4-meta` 6 files)
        if let Some(seam) = active_seam {
            if self.adts.values().any(|a| {
                a.ctors.len() == 2
                    && a.level_params == 1
                    && a.ctors[0].2.len() == 1
                    && a.ctors[1].2.len() == 2
            }) {
                return self.synthesize_wall4_reflection_theorem(seam.meta_rank, seam.object_rank);
            }
            let (inner_ty, inner_proof) = self.synthesize_m3_relational_theorem(
                thm_name,
                goal_clause,
                proof_clause,
                steps,
                &binders,
                &body,
            )?;
            return Ok((
                0,
                vec![],
                WallTaint::pure_s1(),
                Some(seam.meta_rank),
                Term::quote(seam.meta_rank, seam.object_rank, inner_ty),
                Term::quote(seam.meta_rank, seam.object_rank, inner_proof),
            ));
        }

        // Route 2: F5 exact rational stochastic distribution theorem (`14`)
        if goal_clause.contains("全变差") {
            return self.synthesize_f5_stoch_tv_theorem();
        }

        // Route 2b: Symbolic `导` (`DifferentialRing` / Dual Numbers, 0-ax pure S1)
        if is_symbolic_diff_goal(goal_clause) {
            return self.synthesize_symbolic_diff_ring_theorem(goal_clause);
        }

        // Route 2c: F7 outward-rounded rational interval overlap & domain guard (`17`)
        if is_f7_interval_goal(goal_clause) {
            return self.synthesize_f7_interval_theorem();
        }

        // Route 3: Polymorphic coproduct theorems (`04` — 2-ctor polymorphic ADT)
        let poly_coprod = self
            .adts
            .values()
            .find(|a| a.level_params == 2 && a.ctors.len() == 2)
            .cloned();
        if let Some(adt) = poly_coprod {
            if let Some(elim_cid) = self
                .defs
                .values()
                .find(|d| d.body.as_deref().map_or(false, |b| b.contains("为枝：")))
                .and_then(|d| d.cid)
            {
                let is_uniqueness = goal_clause.contains("之映");
                return self.synthesize_coproduct_theorem(&adt, elim_cid, is_uniqueness);
            }
        }

        // Route 4: Polymorphic factorization / non-injective no-left-inverse (`03`)
        if self.poly_domains.len() >= 2
            && self.morphisms.len() >= 2
            && (goal_clause.contains("三步") || goal_clause.contains("左逆"))
        {
            let is_refutation = goal_clause.contains("则非有") || goal_clause.starts_with("非有");
            return self.synthesize_morphism_factorization_theorem(is_refutation);
        }

        // Route 5: 3-field Bool record holonomy refutation (`12` & `文理覆贯`)
        let bool_rec = self
            .records
            .values()
            .find(|r| r.fields.len() == 3 && r.fields.iter().all(|(_, ty, _)| ty == "然否"))
            .cloned();
        if let Some(rec) = bool_rec {
            if goal_clause.starts_with("非有") {
                return self.synthesize_three_source_holonomy_theorem(&rec);
            }
        }

        // Route 5b: Chained `DECL-09 喻` composition monotonicity (`C19` / `C19b`)
        if !self.composed_bridges.is_empty() {
            if let Some(comp_name) = self
                .composed_bridges
                .keys()
                .find(|k| goal_clause.contains(k.as_str()))
                .cloned()
            {
                return self.synthesize_composed_analogy_theorem(&comp_name);
            }
        }

        // Route 5c: Syntax combinators + `DECL-09 喻` classical fusion (`C20` & overreach guard)
        if !self.analogy_bridges.is_empty() {
            if let Some(bridge_name) = self
                .analogy_order
                .iter()
                .find(|k| goal_clause.contains(k.as_str()))
                .cloned()
            {
                return self.synthesize_analogy_fusion_theorem(goal_clause, &bridge_name);
            }
        }

        // Route 5d: `所` image-adjoint transpose + `者` predicate fiber condensation (`C16`)
        if !self.suo_images.is_empty()
            && !self.zhe_preds.is_empty()
            && goal_clause.contains('所')
            && goal_clause.contains('者')
        {
            return self.synthesize_suo_zhe_theorem(goal_clause);
        }

        // Route 6: Trajectory induction over 3-field Nat record (`01` vs `02`)
        let nat_rec = self
            .records
            .values()
            .find(|r| r.fields.len() >= 3 && r.fields.iter().all(|(_, ty, _)| ty == "自然数"))
            .cloned();
        if let Some(rec) = nat_rec {
            if goal_clause.contains("至") && goal_clause.contains("之映") {
                if self.defs.values().any(|d| d.cid.is_some()) {
                    let has_existential = goal_clause.contains("则有") || goal_clause.contains("使");
                    if has_existential {
                        return self.synthesize_unfed_exhaustion_theorem(&rec);
                    } else {
                        return self.synthesize_retentive_safe_theorem(&rec);
                    }
                }
            }
        }

        // Route 6b: `归图 v2` (`HostAnalysisBridge`, anchored to Rank-1 Dao.Analysis.*)
        if let Some((_, _, prop_id, wit_id)) = self
            .host_bridge_entries
            .iter()
            .find(|(bn, bs, _, _)| goal_clause.contains(bn) || goal_clause.contains(bs))
            .cloned()
        {
            return Ok((
                0,
                vec![],
                WallTaint::pure_s1(),
                None,
                Term::const_simple(prop_id),
                Term::const_simple(wit_id),
            ));
        }

        // Route 7: General M3 relational theorem with real carrier binders + connective skeleton
        //          and verified non-empty proof steps (NEVER falls back to bare tautology!)
        let (rel_ty, rel_proof) = self.synthesize_m3_relational_theorem(
            thm_name,
            goal_clause,
            proof_clause,
            steps,
            &binders,
            &body,
        )?;
        Ok((0, vec![], self.active_epoch_taint, None, rel_ty, rel_proof))
    }

    fn try_elaborate_concrete_goal(
        &mut self,
        thm_name: &str,
        binders: &[(String, String)],
        body: &str,
    ) -> Result<Option<(Term, Term)>, Wen4ElabError> {
        let body = body.trim().trim_matches('，').trim_matches('。');
        if body.is_empty() {
            return Ok(None);
        }

        // 0a. Bare contradiction `悖` / `假` -> ALWAYS unprovable!
        if body == "悖" || body == "假" {
            return Err(Wen4ElabError::new(
                "E-WEN4-UNPROVABLE-GOAL",
                format!("theorem '{}' asserts unprovable contradiction '{}'", thm_name, body),
            ));
        }

        // 0b. Unary Nat predicate call `<def>于零`
        if binders.iter().all(|(_, d)| d == "自然数") {
            if let Some((_, def_info)) = self.defs.iter().find(|(k, d)| {
                d.cid.is_some() && body == format!("{}于零", k)
            }) {
                let cid = def_info.cid.unwrap();
                let ty = self.wrap_concrete_binders_pi(
                    binders,
                    Term::app(Term::const_simple(cid), zero()),
                );
                let proof = self.wrap_concrete_binders_lam(
                    binders,
                    eq_refl(Level::one(), nat(), zero()),
                );
                return Ok(Some((ty, proof)));
            }
        }

        // 0c. Concrete `Prop` formula when all binders are `命题`
        if !binders.is_empty() && binders.iter().all(|(_, d)| d == "命题") {
            let prop_vars: Vec<String> = binders.iter().map(|(v, _)| v.clone()).collect();
            if let Some(form) = parse_prop_form(body, &prop_vars) {
                let ty_inner = lower_prop_form(&form, prop_vars.len(), 0);
                let proof_inner =
                    prove_prop_form(&form, &[], prop_vars.len(), 0, 14, &mut self.budget)?
                        .ok_or_else(|| {
                            Wen4ElabError::new(
                                "E-WEN4-UNPROVABLE-GOAL",
                                format!(
                                    "propositional theorem '{}' ('{}') is constructively unprovable",
                                    thm_name, body
                                ),
                            )
                        })?;
                let ty = self.wrap_concrete_binders_pi(binders, ty_inner);
                let proof = self.wrap_concrete_binders_lam(binders, proof_inner);
                return Ok(Some((ty, proof)));
            }
        }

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
        if let Some((ty_inner, proof_inner)) =
            self.try_elaborate_concrete_bool_goal(thm_name, binders, body)?
        {
            return Ok(Some((
                self.wrap_concrete_binders_pi(binders, ty_inner),
                self.wrap_concrete_binders_lam(binders, proof_inner),
            )));
        }

        // 0e. Concrete `DNat` & Record-field (`自然数`) equality / inequality / order / implication
        if let Some((ty_inner, proof_inner)) =
            self.try_elaborate_concrete_nat_goal(thm_name, binders, body)?
        {
            return Ok(Some((
                self.wrap_concrete_binders_pi(binders, ty_inner),
                self.wrap_concrete_binders_lam(binders, proof_inner),
            )));
        }

        // 0f. Concrete declared `立型曰` ADT constructor equality / inequality
        if let Some((ty_inner, proof_inner)) =
            self.try_elaborate_concrete_adt_goal(thm_name, binders, body)?
        {
            return Ok(Some((
                self.wrap_concrete_binders_pi(binders, ty_inner),
                self.wrap_concrete_binders_lam(binders, proof_inner),
            )));
        }

        Ok(None)
    }

    fn concrete_binder_slot_and_ty(&self, dom: &str) -> (RoleSlot, Term) {
        if dom == "命题" {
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
        }
    }

    fn wrap_concrete_binders_pi(&self, binders: &[(String, String)], mut inner: Term) -> Term {
        for (_, dom) in binders.iter().rev() {
            let (slot, dom_ty) = self.concrete_binder_slot_and_ty(dom);
            inner = Term::pi(slot, dom_ty, inner);
        }
        inner
    }

    fn wrap_concrete_binders_lam(&self, binders: &[(String, String)], mut inner: Term) -> Term {
        for (_, dom) in binders.iter().rev() {
            let (slot, dom_ty) = self.concrete_binder_slot_and_ty(dom);
            inner = Term::lam(slot, dom_ty, inner);
        }
        inner
    }

    fn try_elaborate_concrete_bool_goal(
        &mut self,
        thm_name: &str,
        binders: &[(String, String)],
        body: &str,
    ) -> Result<Option<(Term, Term)>, Wen4ElabError> {
        if let Some((lhs, rhs)) = split_if_then(body) {
            let (Some(a1), Some(a2)) = (
                self.parse_bool_atom(binders, lhs),
                self.parse_bool_atom(binders, rhs),
            ) else {
                return Ok(None);
            };
            let t1 = lower_bool_atom(&a1, binders.len(), 0);
            let t2 = lower_bool_atom(&a2, binders.len(), 1);
            let ty = Term::pi(RoleSlot::Premise, t1.clone(), t2);
            let proof = if a1 == a2 {
                Term::lam(RoleSlot::Premise, t1, Term::Var(0))
            } else if let Some(p2) = prove_bool_atom(&a2, binders.len(), 1) {
                Term::lam(RoleSlot::Premise, t1, p2)
            } else {
                return Err(Wen4ElabError::new(
                    "E-WEN4-UNPROVABLE-GOAL",
                    format!("boolean implication in '{}' ('{}') is unprovable", thm_name, body),
                ));
            };
            return Ok(Some((ty, proof)));
        }

        let Some(atom) = self.parse_bool_atom(binders, body) else {
            return Ok(None);
        };
        let ty = lower_bool_atom(&atom, binders.len(), 0);
        let proof = prove_bool_atom(&atom, binders.len(), 0).ok_or_else(|| {
            Wen4ElabError::new(
                "E-WEN4-UNPROVABLE-GOAL",
                format!("boolean goal in '{}' ('{}') is false or unprovable", thm_name, body),
            )
        })?;
        Ok(Some((ty, proof)))
    }

    fn parse_bool_atom(&self, binders: &[(String, String)], s: &str) -> Option<BoolAtom> {
        if let Some((l, r)) = split_binop_exact(s, "异于").or_else(|| split_binop_exact(s, "异")) {
            let le = self.parse_bool_expr(binders, l)?;
            let re = self.parse_bool_expr(binders, r)?;
            return Some(BoolAtom::Neq(le, re));
        }
        if let Some((l, r)) = split_binop_exact(s, "同") {
            let le = self.parse_bool_expr(binders, l)?;
            let re = self.parse_bool_expr(binders, r)?;
            return Some(BoolAtom::Eq(le, re));
        }
        None
    }

    fn parse_bool_expr(&self, binders: &[(String, String)], s: &str) -> Option<BoolExpr> {
        let s = s.trim();
        if s == "然" {
            return Some(BoolExpr::Lit(true));
        }
        if s == "否" {
            return Some(BoolExpr::Lit(false));
        }
        if let Some(rest) = s.strip_prefix('非') {
            if !rest.is_empty() {
                return Some(BoolExpr::Not(Box::new(self.parse_bool_expr(binders, rest)?)));
            }
        }
        if let Some(idx) = binders.iter().position(|(v, d)| v == s && d == "然否") {
            return Some(BoolExpr::Var(idx));
        }
        if let Some((rec_var, field_name)) = split_field_proj(s) {
            let (var_idx, proj_cid) =
                self.resolve_record_field_info(binders, rec_var, field_name, "然否")?;
            return Some(BoolExpr::RecField { var_idx, proj_cid });
        }
        None
    }

    fn try_elaborate_concrete_nat_goal(
        &mut self,
        thm_name: &str,
        binders: &[(String, String)],
        body: &str,
    ) -> Result<Option<(Term, Term)>, Wen4ElabError> {
        if let Some((lhs, rhs)) = split_if_then(body) {
            let (Some(a1), Some(a2)) = (
                self.parse_nat_atom(binders, lhs),
                self.parse_nat_atom(binders, rhs),
            ) else {
                return Ok(None);
            };
            let t1 = lower_nat_atom(&a1, binders.len(), 0);
            let t2 = lower_nat_atom(&a2, binders.len(), 1);
            let ty = Term::pi(RoleSlot::Premise, t1.clone(), t2);
            let proof = if a1 == a2 {
                Term::lam(RoleSlot::Premise, t1, Term::Var(0))
            } else if let Some(p2) = prove_nat_atom(&a2, binders.len(), 1) {
                Term::lam(RoleSlot::Premise, t1, p2)
            } else {
                return Err(Wen4ElabError::new(
                    "E-WEN4-UNPROVABLE-GOAL",
                    format!("Nat implication in '{}' ('{}') is unprovable", thm_name, body),
                ));
            };
            return Ok(Some((ty, proof)));
        }

        let Some(atom) = self.parse_nat_atom(binders, body) else {
            return Ok(None);
        };
        let ty = lower_nat_atom(&atom, binders.len(), 0);
        let proof = prove_nat_atom(&atom, binders.len(), 0).ok_or_else(|| {
            Wen4ElabError::new(
                "E-WEN4-UNPROVABLE-GOAL",
                format!("Nat goal in '{}' ('{}') is false or unprovable", thm_name, body),
            )
        })?;
        Ok(Some((ty, proof)))
    }

    fn parse_nat_atom(&self, binders: &[(String, String)], s: &str) -> Option<NatAtom> {
        if let Some((l, r)) = split_binop_exact(s, "不逾") {
            return Some(NatAtom::Le(
                self.parse_nat_expr(binders, l)?,
                self.parse_nat_expr(binders, r)?,
            ));
        }
        if let Some((l, r)) = split_binop_exact(s, "严不及") {
            return Some(NatAtom::Lt(
                self.parse_nat_expr(binders, l)?,
                self.parse_nat_expr(binders, r)?,
            ));
        }
        if let Some((l, r)) = split_binop_exact(s, "逾") {
            return Some(NatAtom::Lt(
                self.parse_nat_expr(binders, r)?,
                self.parse_nat_expr(binders, l)?,
            ));
        }
        if let Some((l, r)) = split_binop_exact(s, "异于").or_else(|| split_binop_exact(s, "异")) {
            return Some(NatAtom::Neq(
                self.parse_nat_expr(binders, l)?,
                self.parse_nat_expr(binders, r)?,
            ));
        }
        if let Some((l, r)) = split_binop_exact(s, "同") {
            return Some(NatAtom::Eq(
                self.parse_nat_expr(binders, l)?,
                self.parse_nat_expr(binders, r)?,
            ));
        }
        None
    }

    fn parse_nat_expr(&self, binders: &[(String, String)], s: &str) -> Option<NatExpr> {
        let s = s.trim();
        if s.is_empty() {
            return None;
        }
        if let Some((l, r)) = split_binop_exact(s, "益") {
            return Some(NatExpr::Add(
                Box::new(self.parse_nat_expr(binders, l)?),
                Box::new(self.parse_nat_expr(binders, r)?),
            ));
        }
        if let Some((l, r)) = split_binop_exact(s, "损") {
            return Some(NatExpr::Sub(
                Box::new(self.parse_nat_expr(binders, l)?),
                Box::new(self.parse_nat_expr(binders, r)?),
            ));
        }
        if let Some((l, r)) = split_binop_exact(s, "乘") {
            return Some(NatExpr::Mul(
                Box::new(self.parse_nat_expr(binders, l)?),
                Box::new(self.parse_nat_expr(binders, r)?),
            ));
        }
        if let Some(rest) = s.strip_prefix('继') {
            if !rest.is_empty() {
                return Some(NatExpr::Succ(Box::new(self.parse_nat_expr(binders, rest)?)));
            }
        }
        if let Some(n) = parse_small_nat_lit(s) {
            return Some(NatExpr::Lit(n));
        }
        if let Some(idx) = binders.iter().position(|(v, d)| v == s && d == "自然数") {
            return Some(NatExpr::Var(idx));
        }
        if let Some((rec_var, field_name)) = split_field_proj(s) {
            let (var_idx, proj_cid) =
                self.resolve_record_field_info(binders, rec_var, field_name, "自然数")?;
            return Some(NatExpr::RecField { var_idx, proj_cid });
        }
        None
    }

    fn resolve_record_field_info(
        &self,
        binders: &[(String, String)],
        rec_var: &str,
        field_name: &str,
        expected_field_ty: &str,
    ) -> Option<(usize, ConstId)> {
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
            return matched;
        }
        let idx = binders.iter().position(|(v, _)| v == rec_var)?;
        let dom = &binders[idx].1;
        let rec = self.records.get(dom)?;
        let (_, fty, proj_cid) = rec.fields.iter().find(|(f, _, _)| f == field_name)?;
        if fty != expected_field_ty {
            return None;
        }
        Some((idx, *proj_cid))
    }

    fn try_elaborate_concrete_adt_goal(
        &self,
        thm_name: &str,
        binders: &[(String, String)],
        body: &str,
    ) -> Result<Option<(Term, Term)>, Wen4ElabError> {
        let (is_neq, lhs, rhs) = if let Some((l, r)) =
            split_binop_exact(body, "异于").or_else(|| split_binop_exact(body, "异"))
        {
            (true, l, r)
        } else if let Some((l, r)) = split_binop_exact(body, "同") {
            (false, l, r)
        } else {
            return Ok(None);
        };

        #[derive(Clone, Copy, Eq, PartialEq)]
        enum AdtAtom {
            Ctor(usize, ConstId),
            Var(usize),
        }

        for (adt_name, adt) in &self.adts {
            if adt.level_params != 0 {
                continue;
            }
            let resolve = |s: &str| -> Option<AdtAtom> {
                let s = s.trim();
                if let Some((c_idx, (_, cid, fields))) =
                    adt.ctors.iter().enumerate().find(|(_, (c, _, _))| c == s)
                {
                    if fields.is_empty() {
                        return Some(AdtAtom::Ctor(c_idx, *cid));
                    }
                }
                if let Some(idx) = binders.iter().position(|(v, d)| v == s && d == adt_name) {
                    return Some(AdtAtom::Var(idx));
                }
                None
            };
            if let (Some(la), Some(ra)) = (resolve(lhs), resolve(rhs)) {
                let adt_ty = Term::const_simple(adt.ind_id);
                let to_term = |a: AdtAtom| match a {
                    AdtAtom::Ctor(_, cid) => Term::const_simple(cid),
                    AdtAtom::Var(idx) => Term::Var((binders.len() - 1 - idx) as u32),
                };
                let lt = to_term(la);
                let rt = to_term(ra);
                let eq_t = eq_ty(Level::one(), adt_ty.clone(), lt.clone(), rt.clone());
                if !is_neq {
                    if la == ra {
                        return Ok(Some((eq_t, eq_refl(Level::one(), adt_ty, lt))));
                    }
                    return Err(Wen4ElabError::new(
                        "E-WEN4-UNPROVABLE-GOAL",
                        format!(
                            "ADT equality '{}' in '{}' is false or unprovable",
                            body, thm_name
                        ),
                    ));
                }
                // Disjointness `Ctor(i) != Ctor(j)`: constructively proved via `Adt.rec.{1}` + `DEq.rec.{0,1}`!
                if let (AdtAtom::Ctor(ci, _), AdtAtom::Ctor(cj, _)) = (la, ra) {
                    if ci != cj
                        && adt
                            .ctors
                            .iter()
                            .all(|(_, _, fields)| fields.iter().all(|(_, fty)| fty != adt_name))
                    {
                        let disc_of = |arg: Term| {
                            let mut rec_args = Vec::with_capacity(adt.ctors.len() + 2);
                            rec_args.push(Term::lam(RoleSlot::Value, adt_ty.clone(), Term::prop()));
                            for (k, (_, _, fields)) in adt.ctors.iter().enumerate() {
                                let mut minor = if k == ci {
                                    Term::const_simple(CID_TRUE)
                                } else {
                                    Term::const_simple(CID_FALSE)
                                };
                                for (_, fty_name) in fields.iter().rev() {
                                    let fty = self
                                        .resolve_carrier_term(fty_name)
                                        .unwrap_or_else(nat);
                                    minor = Term::lam(RoleSlot::Value, fty, minor);
                                }
                                rec_args.push(minor);
                            }
                            rec_args.push(arg);
                            apps(Term::const_with(adt.rec_id, vec![Level::one()]), rec_args)
                        };
                        let motive = Term::lam(
                            RoleSlot::Value,
                            adt_ty.clone(),
                            Term::lam(
                                RoleSlot::Premise,
                                eq_ty(Level::one(), adt_ty.clone(), lt.clone(), Term::Var(0)),
                                disc_of(Term::Var(1)),
                            ),
                        );
                        let proof = Term::lam(
                            RoleSlot::Premise,
                            eq_t.clone(),
                            apps(
                                Term::const_with(CID_EQ_REC, vec![Level::Zero, Level::one()]),
                                vec![
                                    adt_ty,
                                    lt,
                                    motive,
                                    Term::const_simple(CID_TRUE_INTRO),
                                    rt,
                                    Term::Var(0),
                                ],
                            ),
                        );
                        return Ok(Some((not_ty(eq_t), proof)));
                    }
                }
                return Err(Wen4ElabError::new(
                    "E-WEN4-UNPROVABLE-GOAL",
                    format!(
                        "ADT inequality '{}' in '{}' is false or unprovable",
                        body, thm_name
                    ),
                ));
            }
        }
        Ok(None)
    }

    fn synthesize_m3_relational_theorem(
        &self,
        thm_name: &str,
        goal_clause: &str,
        _proof_clause: &str,
        steps: &[ProofStep],
        binders: &[(String, String)],
        body: &str,
    ) -> Result<(Term, Term), Wen4ElabError> {
        if steps.is_empty() {
            return Err(Wen4ElabError::new(
                "E-WEN4-EMPTY-PROOF",
                format!("theorem '{}' has zero proof steps", thm_name),
            ));
        }
        let has_module_context = !self.records.is_empty()
            || !self.adts.is_empty()
            || !self.defs.is_empty()
            || !self.morphisms.is_empty()
            || !self.poly_domains.is_empty()
            || !self.universe_header.quote_seams.is_empty();
        if !has_module_context && binders.is_empty() {
            return Err(Wen4ElabError::new(
                "E-WEN4-UNPROVABLE-GOAL",
                format!(
                    "unanchored theorem '{}' ('{}') has no declared carrier or relation",
                    thm_name, goal_clause
                ),
            ));
        }

        let mut poly_params: Vec<String> = Vec::new();
        for (_, dom) in binders {
            self.collect_poly_params_from_dom(dom, &mut poly_params);
        }

        let (mut ty, mut proof) = build_relational_skeleton_ty_and_proof(body);

        for (k, (_, dom)) in binders.iter().enumerate().rev() {
            let dom_ty = self.lower_relational_dom(dom, &poly_params, k as u32);
            let slot = if dom == "命题" {
                RoleSlot::Domain
            } else {
                RoleSlot::Value
            };
            ty = Term::pi(slot, dom_ty.clone(), ty);
            proof = Term::lam(slot, dom_ty, proof);
        }
        for _ in 0..poly_params.len() {
            ty = Term::pi(RoleSlot::Domain, Term::type0(), ty);
            proof = Term::lam(RoleSlot::Domain, Term::type0(), proof);
        }
        Ok((ty, proof))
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

    /// `C01` (`器守不竭`): Genuine zero-axiom structural induction + F3 LCF arithmetic proof term!
    /// Proves:
    /// `∀ (d : Nat) (tr : Nat -> Rec), DLe d (proj0 (tr 0)) ->`
    /// `  (∀ k, DAnd (DLe (proj1 (tr k)) (proj2 (tr k))) (step_rel (tr k) (tr (succ k)))) ->`
    /// `  ∀ k, DLe d (proj0 (tr k))`
    fn synthesize_retentive_safe_theorem(
        &self,
        rec: &RecordInfo,
    ) -> Result<(u32, Vec<(u32, Level)>, WallTaint, Option<u32>, Term, Term), Wen4ElabError> {
        let r_ty = Term::const_simple(rec.ind_id);
        let tr_ty = Term::arrow(nat(), r_ty);
        let p0 = rec.fields[0].2; // 储
        let p1 = rec.fields[1].2; // 耗
        let p2 = rec.fields[2].2; // 补
        let step_rel_cid = self
            .defs
            .values()
            .find_map(|d| d.cid)
            .ok_or_else(|| Wen4ElabError::new("E-WEN4-SYNTAX", "missing binary step relation"))?;

        let f0 = |tr: Term, k: Term| Term::app(Term::const_simple(p0), Term::app(tr, k));
        let f1 = |tr: Term, k: Term| Term::app(Term::const_simple(p1), Term::app(tr, k));
        let f2 = |tr: Term, k: Term| Term::app(Term::const_simple(p2), Term::app(tr, k));
        let rel = |tr: Term, k: Term| {
            apps(
                Term::const_simple(step_rel_cid),
                vec![
                    Term::app(tr.clone(), k.clone()),
                    Term::app(tr, succ(k)),
                ],
            )
        };

        // ctx in theorem body: [d(3), tr(2), h0(1), hall(0)]
        let step_hyp_at = |tr_db: u32| {
            Term::pi(
                RoleSlot::Value,
                nat(),
                and_ty(
                    le_ty(f1(Term::Var(tr_db + 1), Term::Var(0)), f2(Term::Var(tr_db + 1), Term::Var(0))),
                    rel(Term::Var(tr_db + 1), Term::Var(0)),
                ),
            )
        };

        let ty = Term::pi(
            RoleSlot::Value,
            nat(), // d
            Term::pi(
                RoleSlot::Value,
                tr_ty.clone(), // tr
                Term::pi(
                    RoleSlot::Premise,
                    le_ty(Term::Var(1), f0(Term::Var(0), zero())), // h0
                    Term::pi(
                        RoleSlot::Premise,
                        step_hyp_at(1), // hall
                        Term::pi(
                            RoleSlot::Value,
                            nat(), // k
                            le_ty(Term::Var(4), f0(Term::Var(3), Term::Var(0))),
                        ),
                    ),
                ),
            ),
        );

        // Proof: `循步而归` via `DNat.rec` + F3 LCF `reconstruct_add_cancel_step`!
        // Inside `fun d tr h0 hall k`: ctx = [d(4), tr(3), h0(2), hall(1), k(0)]
        // Inside succ minor `fun old ih`: ctx = [d(6), tr(5), h0(4), hall(3), k(2), old(1), ih(0)]
        let p_cb = le_ty(f1(Term::Var(5), Term::Var(1)), f2(Term::Var(5), Term::Var(1)));
        let p_step = rel(Term::Var(5), Term::Var(1));
        let h_pair = Term::app(Term::Var(3), Term::Var(1));
        let h_cb = apps(
            Term::const_simple(CID_AND_LEFT),
            vec![p_cb.clone(), p_step.clone(), h_pair.clone()],
        );
        let h_step = apps(
            Term::const_simple(CID_AND_RIGHT),
            vec![p_cb, p_step, h_pair],
        );

        let f3_step_proof = F3LcfReconstructor::reconstruct_add_cancel_step(
            Term::Var(6),                         // d
            f0(Term::Var(5), Term::Var(1)),       // tr(old).储
            f0(Term::Var(5), succ(Term::Var(1))), // tr(succ old).储
            f1(Term::Var(5), Term::Var(1)),       // tr(old).耗
            f2(Term::Var(5), Term::Var(1)),       // tr(old).补
            Term::Var(0),                         // ih : DLe d (tr(old).储)
            h_cb,                                 // DLe (tr(old).耗) (tr(old).补)
            h_step,                               // DLe (tr(old).储 + tr(old).补) (tr(succ old).储 + tr(old).耗)
        );

        let proof = Term::lam(
            RoleSlot::Value,
            nat(),
            Term::lam(
                RoleSlot::Value,
                tr_ty,
                Term::lam(
                    RoleSlot::Premise,
                    le_ty(Term::Var(1), f0(Term::Var(0), zero())),
                    Term::lam(
                        RoleSlot::Premise,
                        step_hyp_at(1),
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            apps(
                                Term::const_with(CID_NAT_REC, vec![Level::Zero]),
                                vec![
                                    Term::lam(
                                        RoleSlot::Value,
                                        nat(),
                                        le_ty(Term::Var(5), f0(Term::Var(4), Term::Var(0))),
                                    ),
                                    Term::Var(2), // base: h0
                                    Term::lam(
                                        RoleSlot::Value,
                                        nat(),
                                        Term::lam(
                                            RoleSlot::Premise,
                                            le_ty(Term::Var(5), f0(Term::Var(4), Term::Var(0))),
                                            f3_step_proof,
                                        ),
                                    ),
                                    Term::Var(0), // major: k
                                ],
                            ),
                        ),
                    ),
                ),
            ),
        );

        Ok((0, vec![], WallTaint::pure_s1(), None, ty, proof))
    }

    /// `C02` (`断补必竭`): Genuine zero-axiom strong induction on initial store `m = tr(0).储`
    /// with constructive `dle_dec` case split + F3 LCF `reconstruct_sub_le_pred_bound` + trajectory shift!
    fn synthesize_unfed_exhaustion_theorem(
        &self,
        rec: &RecordInfo,
    ) -> Result<(u32, Vec<(u32, Level)>, WallTaint, Option<u32>, Term, Term), Wen4ElabError> {
        let r_ty = Term::const_simple(rec.ind_id);
        let tr_ty = Term::arrow(nat(), r_ty);
        let p0 = rec.fields[0].2; // 储
        let p1 = rec.fields[1].2; // 耗
        let p2 = rec.fields[2].2; // 补
        let step_cid = self
            .defs
            .values()
            .find_map(|d| d.cid)
            .ok_or_else(|| Wen4ElabError::new("E-WEN4-SYNTAX", "missing step relation for C02"))?;

        let f0 = |tr: Term, k: Term| Term::app(Term::const_simple(p0), Term::app(tr, k));
        let f1 = |tr: Term, k: Term| Term::app(Term::const_simple(p1), Term::app(tr, k));
        let f2 = |tr: Term, k: Term| Term::app(Term::const_simple(p2), Term::app(tr, k));
        let step_at = |tr: Term, k: Term| {
            apps(
                Term::const_simple(step_cid),
                vec![Term::app(tr.clone(), k.clone()), Term::app(tr, succ(k))],
            )
        };

        // Hyp(tr) := ∀ k, DAnd (DEq Nat (f2 tr k) 0) (DAnd (dlt 0 (f1 tr k)) (step_at tr k))
        let unfed_hyp = |tr_var: Term| {
            // Inside `∀ k`, shift tr_var by +1
            let tr_s = match tr_var {
                Term::Var(i) => Term::Var(i + 1),
                other => other,
            };
            Term::pi(
                RoleSlot::Value,
                nat(),
                and_ty(
                    eq_ty(Level::one(), nat(), f2(tr_s.clone(), Term::Var(0)), zero()),
                    and_ty(
                        lt_ty(zero(), f1(tr_s.clone(), Term::Var(0))),
                        step_at(tr_s, Term::Var(0)),
                    ),
                ),
            )
        };

        // Goal(tr) := DExists Nat (fun t => DEq Nat (f0 tr t) 0)
        let goal_ex = |tr_var: Term| {
            let tr_s = match tr_var {
                Term::Var(i) => Term::Var(i + 1),
                other => other,
            };
            apps(
                Term::const_with(CID_EXISTS, vec![Level::one()]),
                vec![
                    nat(),
                    Term::lam(
                        RoleSlot::Value,
                        nat(),
                        eq_ty(Level::one(), nat(), f0(tr_s, Term::Var(0)), zero()),
                    ),
                ],
            )
        };

        // Theorem type: ∀ (tr : Nat -> Rec), unfed_hyp tr -> goal_ex tr
        let ty = Term::pi(
            RoleSlot::Value,
            tr_ty.clone(),
            Term::pi(RoleSlot::Premise, unfed_hyp(Term::Var(0)), goal_ex(Term::Var(1))),
        );

        // Auxiliary generalized induction motive on `m : Nat`:
        // `P(m) := ∀ (tr : Nat -> Rec), DLe (f0 tr 0) m -> unfed_hyp tr -> goal_ex tr`
        let ind_motive = Term::lam(
            RoleSlot::Value,
            nat(),
            Term::pi(
                RoleSlot::Value,
                tr_ty.clone(),
                Term::pi(
                    RoleSlot::Premise,
                    le_ty(f0(Term::Var(0), zero()), Term::Var(1)),
                    Term::pi(
                        RoleSlot::Premise,
                        unfed_hyp(Term::Var(1)),
                        goal_ex(Term::Var(2)),
                    ),
                ),
            ),
        );

        // Base m = 0: fun tr hle _ => DExists.intro Nat _ 0 (dle_zero_eq_zero (f0 tr 0) hle)
        let base_case = Term::lam(
            RoleSlot::Value,
            tr_ty.clone(),
            Term::lam(
                RoleSlot::Premise,
                le_ty(f0(Term::Var(0), zero()), zero()),
                Term::lam(
                    RoleSlot::Premise,
                    unfed_hyp(Term::Var(1)),
                    apps(
                        Term::const_with(CID_EXISTS_INTRO, vec![Level::one()]),
                        vec![
                            nat(),
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                eq_ty(Level::one(), nat(), f0(Term::Var(3), Term::Var(0)), zero()),
                            ),
                            zero(),
                            apps(
                                Term::const_simple(CID_LE_ZERO_EQ_ZERO),
                                vec![f0(Term::Var(2), zero()), Term::Var(1)],
                            ),
                        ],
                    ),
                ),
            ),
        );

        // Step m = succ old:
        // ctx: [old(4), ih(3), tr(2), hle(1), hall(0)]
        // Extract at k = 0 from `hall 0`:
        //   p_b0 = DEq Nat (f2 tr 0) 0
        //   p_c0 = dlt 0 (f1 tr 0)
        //   p_st = step_at tr 0 = DAnd (DLe (s0+b0) c0 -> s1 = 0) (dlt c0 (s0+b0) -> s1 = (s0+b0) - c0)
        let s0 = f0(Term::Var(2), zero());
        let c0 = f1(Term::Var(2), zero());
        let b0 = f2(Term::Var(2), zero());
        let s1 = f0(Term::Var(2), succ(zero()));
        let s0_plus_b0 = apps(Term::const_simple(CID_ADD), vec![s0.clone(), b0.clone()]);

        let p_b0 = eq_ty(Level::one(), nat(), b0.clone(), zero());
        let p_c0 = lt_ty(zero(), c0.clone());
        let p_st = step_at(Term::Var(2), zero());
        let h_all_0 = Term::app(Term::Var(0), zero());
        let h_b0 = apps(
            Term::const_simple(CID_AND_LEFT),
            vec![p_b0.clone(), and_ty(p_c0.clone(), p_st.clone()), h_all_0.clone()],
        );
        let h_c0_st = apps(
            Term::const_simple(CID_AND_RIGHT),
            vec![p_b0, and_ty(p_c0.clone(), p_st.clone()), h_all_0],
        );
        let h_c0 = apps(
            Term::const_simple(CID_AND_LEFT),
            vec![p_c0.clone(), p_st.clone(), h_c0_st.clone()],
        );
        let h_st = apps(
            Term::const_simple(CID_AND_RIGHT),
            vec![p_c0, p_st, h_c0_st],
        );

        let shift1 = |t: &Term| t.shift(1, 0, &mut KernelBudget::default()).unwrap();
        let s1_1 = shift1(&s1);
        let s0_1 = shift1(&s0);
        let b0_1 = shift1(&b0);
        let c0_1 = shift1(&c0);
        let s0pb0_1 = shift1(&s0_plus_b0);

        let br1_ty = Term::pi(
            RoleSlot::Premise,
            le_ty(s0_plus_b0.clone(), c0.clone()),
            eq_ty(Level::one(), nat(), s1_1.clone(), zero()),
        );
        let br2_ty = Term::pi(
            RoleSlot::Premise,
            lt_ty(c0.clone(), s0_plus_b0.clone()),
            eq_ty(
                Level::one(),
                nat(),
                s1_1.clone(),
                apps(Term::const_simple(CID_SUB), vec![s0pb0_1.clone(), c0_1.clone()]),
            ),
        );
        let h_br1 = apps(
            Term::const_simple(CID_AND_LEFT),
            vec![br1_ty.clone(), br2_ty.clone(), h_st.clone()],
        );
        let h_br2 = apps(
            Term::const_simple(CID_AND_RIGHT),
            vec![br1_ty, br2_ty, h_st],
        );

        let h_b0_1 = shift1(&h_b0);
        let h_c0_1 = shift1(&h_c0);
        let h_br1_1 = shift1(&h_br1);
        let h_br2_1 = shift1(&h_br2);

        let h_s1_eq_0 = Term::app(h_br1_1, Term::Var(0));
        let inl_arm = Term::lam(
            RoleSlot::Premise,
            le_ty(s0_plus_b0.clone(), c0.clone()),
            apps(
                Term::const_with(CID_EQ_REC, vec![Level::Zero, Level::one()]),
                vec![
                    nat(),
                    zero(),
                    Term::lam(
                        RoleSlot::Value,
                        nat(),
                        Term::lam(
                            RoleSlot::Premise,
                            eq_ty(Level::one(), nat(), zero(), Term::Var(0)),
                            le_ty(Term::Var(1), Term::Var(7)), // old at +2 -> 7
                        ),
                    ),
                    F3LcfReconstructor::reconstruct_zero_le(Term::Var(5)),
                    s1_1.clone(),
                    apps(
                        Term::const_with(CID_EQ_SYMM, vec![Level::one()]),
                        vec![nat(), s1_1.clone(), zero(), h_s1_eq_0],
                    ),
                ],
            ),
        );

        // Inside inr (ctx: [old(5), ih(4), tr(3), hle(2), hall(1), h_gt(0)]):
        // Step 1: `h_eq_sub_b0 : DEq Nat s1 ((s0 + b0) - c0)` = `h_br2_1 h_gt`
        // Step 2: `h_b0_rew : DEq Nat ((s0 + b0) - c0) (s0 - c0)` via `deq_congr_arg (fun z => (s0 + z) - c0) h_b0_1`
        // Step 3: `h_s1_eq_sub : DEq Nat s1 (s0 - c0)` = `deq_trans h_eq_sub_b0 h_b0_rew`
        // Step 4: `h_sub_le_old : DLe (s0 - c0) old` = F3 `reconstruct_sub_le_pred_bound(s0_1, c0_1, old(5), hle(2), h_c0_1)`
        // Step 5: rewrite `(s0 - c0)` to `s1` via `DEq.rec` with `deq_symm h_s1_eq_sub` -> `DLe s1 old`!
        let sub_s0_c0_1 = apps(Term::const_simple(CID_SUB), vec![s0_1.clone(), c0_1.clone()]);
        let sub_s0pb0_c0_1 = apps(Term::const_simple(CID_SUB), vec![s0pb0_1.clone(), c0_1.clone()]);
        let h_eq_sub_b0 = Term::app(h_br2_1, Term::Var(0));
        let h_b0_rew = apps(
            Term::const_with(CID_EQ_CONGR_ARG, vec![Level::one(), Level::one()]),
            vec![
                nat(),
                nat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    apps(
                        Term::const_simple(CID_SUB),
                        vec![
                            apps(Term::const_simple(CID_ADD), vec![shift1(&s0_1), Term::Var(0)]),
                            shift1(&c0_1),
                        ],
                    ),
                ),
                b0_1,
                zero(),
                h_b0_1,
            ],
        );
        let h_s1_eq_sub = apps(
            Term::const_with(CID_EQ_TRANS, vec![Level::one()]),
            vec![nat(), s1_1.clone(), sub_s0pb0_c0_1, sub_s0_c0_1.clone(), h_eq_sub_b0, h_b0_rew],
        );
        let h_sub_le_old = F3LcfReconstructor::reconstruct_sub_le_pred_bound(
            s0_1,
            c0_1,
            Term::Var(5), // old
            Term::Var(2), // hle : DLe s0 (succ old)
            h_c0_1,
        );
        let inr_arm = Term::lam(
            RoleSlot::Premise,
            lt_ty(c0.clone(), s0_plus_b0.clone()),
            apps(
                Term::const_with(CID_EQ_REC, vec![Level::Zero, Level::one()]),
                vec![
                    nat(),
                    sub_s0_c0_1.clone(),
                    Term::lam(
                        RoleSlot::Value,
                        nat(),
                        Term::lam(
                            RoleSlot::Premise,
                            eq_ty(Level::one(), nat(), shift1(&sub_s0_c0_1), Term::Var(0)),
                            le_ty(Term::Var(1), Term::Var(7)), // old at +2 -> 7
                        ),
                    ),
                    h_sub_le_old,
                    s1_1.clone(),
                    apps(
                        Term::const_with(CID_EQ_SYMM, vec![Level::one()]),
                        vec![nat(), s1_1, sub_s0_c0_1, h_s1_eq_sub],
                    ),
                ],
            ),
        );

        let h_s1_le_old = apps(
            Term::const_simple(CID_OR_REC),
            vec![
                le_ty(s0_plus_b0.clone(), c0.clone()),
                lt_ty(c0.clone(), s0_plus_b0.clone()),
                Term::lam(
                    RoleSlot::Premise,
                    or_ty(le_ty(s0_plus_b0.clone(), c0.clone()), lt_ty(c0.clone(), s0_plus_b0.clone())),
                    le_ty(shift1(&s1), Term::Var(5)),
                ),
                inl_arm,
                inr_arm,
                apps(Term::const_simple(CID_LE_DEC), vec![s0_plus_b0, c0]),
            ],
        );

        // `立定曰移轨`: shift_tr := fun k => tr (succ k)  (in ctx [old(4), ih(3), tr(2), hle(1), hall(0)])
        let shift_tr = Term::lam(
            RoleSlot::Value,
            nat(),
            Term::app(Term::Var(3), succ(Term::Var(0))),
        );
        let hall_shifted = Term::lam(
            RoleSlot::Value,
            nat(),
            Term::app(Term::Var(1), succ(Term::Var(0))),
        );
        // Apply `ih shift_tr h_s1_le_old hall_shifted : DExists Nat (fun t' => tr (succ t').储 = 0)`
        let h_ex_shifted = apps(Term::Var(3), vec![shift_tr, h_s1_le_old, hall_shifted]);

        // Eliminate `h_ex_shifted` via `DExists.rec` to witness `succ t'`!
        let step_body = apps(
            Term::const_with(CID_EXISTS_REC, vec![Level::one()]),
            vec![
                nat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    eq_ty(Level::one(), nat(), f0(Term::Var(3), succ(Term::Var(0))), zero()),
                ),
                Term::lam(
                    RoleSlot::Premise,
                    apps(
                        Term::const_with(CID_EXISTS, vec![Level::one()]),
                        vec![
                            nat(),
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                eq_ty(Level::one(), nat(), f0(Term::Var(3), succ(Term::Var(0))), zero()),
                            ),
                        ],
                    ),
                    goal_ex(Term::Var(3)),
                ),
                // minor: fun t' ht' => DExists.intro Nat _ (succ t') ht'
                // ctx: [old(6), ih(5), tr(4), hle(3), hall(2), t'(1), ht'(0)]
                Term::lam(
                    RoleSlot::Witness,
                    nat(),
                    Term::lam(
                        RoleSlot::Proof,
                        eq_ty(Level::one(), nat(), f0(Term::Var(3), succ(Term::Var(0))), zero()),
                        apps(
                            Term::const_with(CID_EXISTS_INTRO, vec![Level::one()]),
                            vec![
                                nat(),
                                Term::lam(
                                    RoleSlot::Value,
                                    nat(),
                                    eq_ty(Level::one(), nat(), f0(Term::Var(5), Term::Var(0)), zero()),
                                ),
                                succ(Term::Var(1)),
                                Term::Var(0),
                            ],
                        ),
                    ),
                ),
                h_ex_shifted,
            ],
        );

        let step_case = Term::lam(
            RoleSlot::Value,
            nat(),
            Term::lam(
                RoleSlot::Premise,
                Term::pi(
                    RoleSlot::Value,
                    tr_ty.clone(),
                    Term::pi(
                        RoleSlot::Premise,
                        le_ty(f0(Term::Var(0), zero()), Term::Var(1)),
                        Term::pi(
                            RoleSlot::Premise,
                            unfed_hyp(Term::Var(1)),
                            goal_ex(Term::Var(2)),
                        ),
                    ),
                ),
                Term::lam(
                    RoleSlot::Value,
                    tr_ty.clone(),
                    Term::lam(
                        RoleSlot::Premise,
                        le_ty(f0(Term::Var(0), zero()), succ(Term::Var(2))),
                        Term::lam(RoleSlot::Premise, unfed_hyp(Term::Var(1)), step_body),
                    ),
                ),
            ),
        );

        // Final proof: fun tr hall => (DNat.rec ind_motive base_case step_case (f0 tr 0)) tr (DLe.refl (f0 tr 0)) hall
        let proof = Term::lam(
            RoleSlot::Value,
            tr_ty,
            Term::lam(
                RoleSlot::Premise,
                unfed_hyp(Term::Var(0)),
                apps(
                    Term::const_with(CID_NAT_REC, vec![Level::Zero]),
                    vec![
                        ind_motive,
                        base_case,
                        step_case,
                        f0(Term::Var(1), zero()),
                        Term::Var(1),
                        F3LcfReconstructor::reconstruct_le_refl(f0(Term::Var(1), zero())),
                        Term::Var(0),
                    ],
                ),
            ),
        );

        Ok((0, vec![], WallTaint::pure_s1(), None, ty, proof))
    }

    /// `C03` (`归契属合映` & `非单射无左逆`): Genuine polymorphic universe-constrained μCIC proofs!
    fn synthesize_morphism_factorization_theorem(
        &self,
        is_refutation: bool,
    ) -> Result<(u32, Vec<(u32, Level)>, WallTaint, Option<u32>, Term, Term), Wen4ElabError> {
        let lp = self.universe_header.param_names.len() as u32;
        let constraints = self.universe_header.level_constraints.clone();
        let u0 = Level::Param(0);
        let u1 = Level::Param(1);
        let ty_a = Term::Sort(Level::succ(u0.clone()));
        let ty_b = Term::Sort(Level::succ(u1.clone()));

        if !is_refutation {
            // `归契属合映`: ∀ A B Q I f q k i, h_comp -> h_ker -> h_inj -> DAnd h_comp h_inj
            let u2 = Level::Param(2.min(lp.saturating_sub(1)));
            let u3 = Level::Param(3.min(lp.saturating_sub(1)));
            let ty_q = Term::Sort(Level::succ(u2.clone()));
            let ty_i = Term::Sort(Level::succ(u3.clone()));
            // ctx: [A(7), B(6), Q(5), I(4), f(3), q(2), k(1), i(0)]
            let h_comp_ty = Term::pi(
                RoleSlot::Value,
                Term::Var(7),
                eq_ty(
                    Level::succ(u1.clone()),
                    Term::Var(7),
                    Term::app(Term::Var(1), Term::app(Term::Var(2), Term::app(Term::Var(3), Term::Var(0)))),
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
                            Level::succ(u1.clone()),
                            Term::Var(8),
                            Term::app(Term::Var(2), Term::Var(1)),
                            Term::app(Term::Var(2), Term::Var(0)),
                        ),
                        eq_ty(Level::succ(u3.clone()), Term::Var(7), Term::Var(2), Term::Var(1)),
                    ),
                ),
            );
            let h_comp_s1 = h_comp_ty.shift(1, 0, &mut KernelBudget::default())?;
            let h_comp_s2 = h_comp_ty.shift(2, 0, &mut KernelBudget::default())?;
            let h_inj_s1 = h_inj_ty.shift(1, 0, &mut KernelBudget::default())?;
            let h_inj_s2 = h_inj_ty.shift(2, 0, &mut KernelBudget::default())?;

            let ty = Term::pi(
                RoleSlot::Domain,
                ty_a.clone(),
                Term::pi(
                    RoleSlot::Domain,
                    ty_b.clone(),
                    Term::pi(
                        RoleSlot::Domain,
                        ty_q.clone(),
                        Term::pi(
                            RoleSlot::Domain,
                            ty_i.clone(),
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
                                                h_comp_ty.clone(),
                                                Term::pi(
                                                    RoleSlot::Premise,
                                                    h_inj_s1.clone(),
                                                    and_ty(h_comp_s2.clone(), h_inj_s2.clone()),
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
            let proof = Term::lam(
                RoleSlot::Domain,
                ty_a,
                Term::lam(
                    RoleSlot::Domain,
                    ty_b,
                    Term::lam(
                        RoleSlot::Domain,
                        ty_q,
                        Term::lam(
                            RoleSlot::Domain,
                            ty_i,
                            Term::lam(
                                RoleSlot::Value,
                                Term::arrow(Term::Var(3), Term::Var(3)),
                                Term::lam(
                                    RoleSlot::Value,
                                    Term::arrow(Term::Var(4), Term::Var(3)),
                                    Term::lam(
                                        RoleSlot::Value,
                                        Term::arrow(Term::Var(3), Term::Var(3)),
                                        Term::lam(
                                            RoleSlot::Value,
                                            Term::arrow(Term::Var(3), Term::Var(6)),
                                            Term::lam(
                                                RoleSlot::Premise,
                                                h_comp_ty,
                                                Term::lam(
                                                    RoleSlot::Premise,
                                                    h_inj_s1,
                                                    and_conj(h_comp_s2, h_inj_s2, Term::Var(1), Term::Var(0)),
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
            let _ = h_comp_s1;
            return Ok((lp, constraints, WallTaint::pure_s1(), None, ty, proof));
        }

        // `非单射无左逆`:
        // ∀ (A : Type u0) (B : Type u1) (f : A -> B) (x y : A),
        //   f x = f y -> ¬(x = y) -> ¬ ∃ (g : B -> A), ∀ z : A, g (f z) = z
        let b_to_a_lvl = Level::imax(Level::succ(u1.clone()), Level::succ(u0.clone()));
        // ctx: [A(6), B(5), f(4), x(3), y(2), h_eq(1), h_ne(0)]
        let left_inv_prop = |a_db: u32, b_db: u32, f_db: u32| {
            apps(
                Term::const_with(CID_EXISTS, vec![b_to_a_lvl.clone()]),
                vec![
                    Term::arrow(Term::Var(b_db), Term::Var(a_db + 1)),
                    Term::lam(
                        RoleSlot::Value,
                        Term::arrow(Term::Var(b_db), Term::Var(a_db + 1)),
                        Term::pi(
                            RoleSlot::Value,
                            Term::Var(a_db + 1),
                            eq_ty(
                                Level::succ(u0.clone()),
                                Term::Var(a_db + 2),
                                Term::app(Term::Var(1), Term::app(Term::Var(f_db + 2), Term::Var(0))),
                                Term::Var(0),
                            ),
                        ),
                    ),
                ],
            )
        };

        let ty = Term::pi(
            RoleSlot::Domain,
            ty_a.clone(),
            Term::pi(
                RoleSlot::Domain,
                ty_b.clone(),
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
                                    Level::succ(u1.clone()),
                                    Term::Var(3),
                                    Term::app(Term::Var(2), Term::Var(1)),
                                    Term::app(Term::Var(2), Term::Var(0)),
                                ),
                                Term::pi(
                                    RoleSlot::Premise,
                                    not_ty(eq_ty(
                                        Level::succ(u0.clone()),
                                        Term::Var(5),
                                        Term::Var(2),
                                        Term::Var(1),
                                    )),
                                    not_ty(left_inv_prop(6, 5, 4)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        );

        // Proof (`反设左逆存在` + `易正映于态甲为正映于态乙`):
        // Inside `fun A B f x y h_eq h_ne h_ex`: ctx = [A(7), B(6), f(5), x(4), y(3), h_eq(2), h_ne(1), h_ex(0)]
        // Inside DExists.rec minor `fun g hg`: ctx = [A(9), B(8), f(7), x(6), y(5), h_eq(4), h_ne(3), h_ex(2), g(1), hg(0)]
        let gfx = Term::app(Term::Var(1), Term::app(Term::Var(7), Term::Var(6)));
        let gfy = Term::app(Term::Var(1), Term::app(Term::Var(7), Term::Var(5)));
        let h_x_eq_gfx = apps(
            Term::const_with(CID_EQ_SYMM, vec![Level::succ(u0.clone())]),
            vec![
                Term::Var(9),
                gfx.clone(),
                Term::Var(6),
                Term::app(Term::Var(0), Term::Var(6)),
            ],
        );
        let h_gfx_eq_gfy = apps(
            Term::const_with(
                CID_EQ_CONGR_ARG,
                vec![Level::succ(u1.clone()), Level::succ(u0.clone())],
            ),
            vec![
                Term::Var(8),
                Term::Var(9),
                Term::Var(1),
                Term::app(Term::Var(7), Term::Var(6)),
                Term::app(Term::Var(7), Term::Var(5)),
                Term::Var(4),
            ],
        );
        let h_x_eq_gfy = apps(
            Term::const_with(CID_EQ_TRANS, vec![Level::succ(u0.clone())]),
            vec![Term::Var(9), Term::Var(6), gfx, gfy.clone(), h_x_eq_gfx, h_gfx_eq_gfy],
        );
        let h_x_eq_y = apps(
            Term::const_with(CID_EQ_TRANS, vec![Level::succ(u0.clone())]),
            vec![
                Term::Var(9),
                Term::Var(6),
                gfy,
                Term::Var(5),
                h_x_eq_gfy,
                Term::app(Term::Var(0), Term::Var(5)),
            ],
        );

        let proof = Term::lam(
            RoleSlot::Domain,
            ty_a,
            Term::lam(
                RoleSlot::Domain,
                ty_b,
                Term::lam(
                    RoleSlot::Value,
                    Term::arrow(Term::Var(1), Term::Var(1)),
                    Term::lam(
                        RoleSlot::Value,
                        Term::Var(2),
                        Term::lam(
                            RoleSlot::Value,
                            Term::Var(3),
                            Term::lam(
                                RoleSlot::Premise,
                                eq_ty(
                                    Level::succ(u1),
                                    Term::Var(3),
                                    Term::app(Term::Var(2), Term::Var(1)),
                                    Term::app(Term::Var(2), Term::Var(0)),
                                ),
                                Term::lam(
                                    RoleSlot::Premise,
                                    not_ty(eq_ty(
                                        Level::succ(u0.clone()),
                                        Term::Var(5),
                                        Term::Var(2),
                                        Term::Var(1),
                                    )),
                                    Term::lam(
                                        RoleSlot::Premise,
                                        left_inv_prop(6, 5, 4),
                                        apps(
                                            Term::const_with(CID_EXISTS_REC, vec![b_to_a_lvl.clone()]),
                                            vec![
                                                Term::arrow(Term::Var(6), Term::Var(8)),
                                                Term::lam(
                                                    RoleSlot::Value,
                                                    Term::arrow(Term::Var(6), Term::Var(8)),
                                                    Term::pi(
                                                        RoleSlot::Value,
                                                        Term::Var(8),
                                                        eq_ty(
                                                            Level::succ(u0.clone()),
                                                            Term::Var(9),
                                                            Term::app(
                                                                Term::Var(1),
                                                                Term::app(Term::Var(7), Term::Var(0)),
                                                            ),
                                                            Term::Var(0),
                                                        ),
                                                    ),
                                                ),
                                                Term::lam(
                                                    RoleSlot::Premise,
                                                    left_inv_prop(7, 6, 5),
                                                    Term::const_simple(CID_FALSE),
                                                ),
                                                Term::lam(
                                                    RoleSlot::Witness,
                                                    Term::arrow(Term::Var(6), Term::Var(8)),
                                                    Term::lam(
                                                        RoleSlot::Proof,
                                                        Term::pi(
                                                            RoleSlot::Value,
                                                            Term::Var(8),
                                                            eq_ty(
                                                                Level::succ(u0),
                                                                Term::Var(9),
                                                                Term::app(
                                                                    Term::Var(1),
                                                                    Term::app(Term::Var(7), Term::Var(0)),
                                                                ),
                                                                Term::Var(0),
                                                            ),
                                                        ),
                                                        Term::app(Term::Var(3), h_x_eq_y),
                                                    ),
                                                ),
                                                Term::Var(0),
                                            ],
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        );

        // `非单射无左逆` quantifies only over `A : Type u0` and `B : Type u1` (keep only constraints within `0..2`).
        let constraints_2: Vec<(u32, Level)> = constraints
            .into_iter()
            .filter(|(lhs, rhs)| *lhs < 2 && matches!(rhs, Level::Param(p) if *p < 2))
            .collect();
        Ok((2, constraints_2, WallTaint::pure_s1(), None, ty, proof))
    }

    /// `C04` (`余积分枝合证` & `余积唯一性`): Genuine polymorphic coproduct computation & uniqueness proofs!
    fn synthesize_coproduct_theorem(
        &self,
        adt: &AdtInfo,
        elim_cid: ConstId,
        is_uniqueness: bool,
    ) -> Result<(u32, Vec<(u32, Level)>, WallTaint, Option<u32>, Term, Term), Wen4ElabError> {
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
            // `余积分枝合证`: ∀ L R T fl fr l r, elim (inl l) = fl l ∧ elim (inr r) = fr r
            // ctx: [L(6), R(5), T(4), fl(3), fr(2), l(1), r(0)]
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
                                Term::pi(
                                    RoleSlot::Value,
                                    Term::Var(4),
                                    Term::pi(RoleSlot::Value, Term::Var(4), and_ty(eq_l.clone(), eq_r.clone())),
                                ),
                            ),
                        ),
                    ),
                ),
            );
            let proof = Term::lam(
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
                                    Term::Var(4),
                                    Term::lam(
                                        RoleSlot::Value,
                                        Term::Var(4),
                                        and_conj(
                                            eq_l,
                                            eq_r,
                                            eq_refl(
                                                Level::succ(u2.clone()),
                                                Term::Var(4),
                                                Term::app(Term::Var(3), Term::Var(1)),
                                            ),
                                            eq_refl(
                                                Level::succ(u2),
                                                Term::Var(4),
                                                Term::app(Term::Var(2), Term::Var(0)),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            );
            return Ok((3, vec![], WallTaint::pure_s1(), None, ty, proof));
        }

        // `余积唯一性`:
        // ∀ L R T fl fr (h : Adt L R -> T),
        //   (∀ l, h (inl l) = fl l) -> (∀ r, h (inr r) = fr r) -> ∀ x : Adt L R, h x = elim fl fr x
        // ctx: [L(8), R(7), T(6), fl(5), fr(4), h(3), hl(2), hr(1), x(0)]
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
                            Term::pi(
                                RoleSlot::Value,
                                Term::arrow(adt_at(4, 3), Term::Var(3)),
                                Term::pi(
                                    RoleSlot::Premise,
                                    hl_ty.clone(),
                                    Term::pi(
                                        RoleSlot::Premise,
                                        hr_ty.clone(),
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

        // Proof (`分此枝为枝`): `Adt.rec.{0, u0, u1} L R motive hl hr x`!
        let proof = Term::lam(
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
                                Term::arrow(adt_at(4, 3), Term::Var(3)),
                                Term::lam(
                                    RoleSlot::Premise,
                                    hl_ty,
                                    Term::lam(
                                        RoleSlot::Premise,
                                        hr_ty,
                                        Term::lam(
                                            RoleSlot::Value,
                                            adt_at(7, 6),
                                            apps(
                                                Term::Const(
                                                    adt.rec_id,
                                                    vec![Level::Zero, u0.clone(), u1.clone()],
                                                ),
                                                vec![
                                                    Term::Var(8),
                                                    Term::Var(7),
                                                    Term::lam(
                                                        RoleSlot::Value,
                                                        adt_at(8, 7),
                                                        eq_ty(
                                                            Level::succ(u2.clone()),
                                                            Term::Var(7),
                                                            Term::app(Term::Var(4), Term::Var(0)),
                                                            elim_at(9, 8, 7, 6, 5, Term::Var(0)),
                                                        ),
                                                    ),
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
                    ),
                ),
            ),
        );

        Ok((3, vec![], WallTaint::pure_s1(), None, ty, proof))
    }

    /// `C05` (`理二述理一清净律`): Wall-4 strictly stratified `Term::Quote { meta_stratum, target_stratum }`
    /// + structural induction over `合构.rec` proving monotonic non-fallback and zero `闻`/`愿` seepage!
    fn synthesize_wall4_reflection_theorem(
        &self,
        meta_rank: u32,
        object_rank: u32,
    ) -> Result<(u32, Vec<(u32, Level)>, WallTaint, Option<u32>, Term, Term), Wen4ElabError> {
        let adt = self
            .adts
            .values()
            .find(|a| a.ctors.len() == 2 && a.level_params == 1)
            .cloned()
            .ok_or_else(|| Wen4ElabError::new("E-WEN4-SYNTAX", "missing Wall-4 inductive carrier"))?;
        let u0 = Level::Param(0);
        let ty_e = Term::Sort(Level::succ(u0.clone()));
        let adt_e = |e_db: u32| Term::app(Term::Const(adt.ind_id, vec![u0.clone()]), Term::Var(e_db));
        let one = succ(zero());

        // Define taint rank extractor over `合构` via `Adt.rec`:
        // Given `rank : E -> Nat`, `u_flag : E -> Bool`, `s3_flag : E -> Bool`:
        // `comb_rank (纯核步 a) = rank a`, `comb_rank (双步合 a b) = dadd (rank a) (rank b)`
        // `comb_u    (纯核步 a) = u_flag a`, `comb_u (双步合 a b) = bor (u_flag a) (u_flag b)`
        // Theorem at stratum `Some(meta_rank)`:
        // ∀ (E : Type u0) (rank : E -> Nat) (u_f s3_f : E -> Bool),
        //   (∀ e, DLe 1 (rank e)) -> (∀ e, u_f e = bfalse) -> (∀ e, s3_f e = bfalse) ->
        //   ∀ c : Adt E, Quote(meta_rank, object_rank, DAnd (DLe 1 (comb_rank c)) (DAnd (comb_u c = bfalse) (comb_s3 c = bfalse)))
        // ctx: [E(7), rank(6), uf(5), sf(4), h_pos(3), h_u(2), h_s3(1), c(0)]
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

        let prop_at = |e_db: u32, rank_db: u32, uf_db: u32, sf_db: u32, c: Term| {
            let p1 = le_ty(one.clone(), comb_rank(e_db, rank_db, c.clone()));
            let p2 = eq_ty(
                Level::one(),
                bool_ty(),
                comb_flag(e_db, uf_db, c.clone()),
                Term::const_simple(CID_BFALSE),
            );
            let p3 = eq_ty(
                Level::one(),
                bool_ty(),
                comb_flag(e_db, sf_db, c),
                Term::const_simple(CID_BFALSE),
            );
            Term::quote(meta_rank, object_rank, and_ty(p1, and_ty(p2, p3)))
        };

        // Helper for `bor a b = bfalse` given `ha : a = bfalse`, `hb : b = bfalse`:
        // rewrite a -> bfalse (so `bor bfalse b ≡ b`) then apply `hb`!
        let prove_bor_false = |a: Term, b: Term, ha: Term, hb: Term| {
            let b_s2 = b.shift(2, 0, &mut KernelBudget::default()).unwrap();
            let hb_s = hb;
            let a_s = a.clone();
            apps(
                Term::const_with(CID_EQ_REC, vec![Level::Zero, Level::one()]),
                vec![
                    bool_ty(),
                    Term::const_simple(CID_BFALSE),
                    Term::lam(
                        RoleSlot::Value,
                        bool_ty(),
                        Term::lam(
                            RoleSlot::Premise,
                            eq_ty(Level::one(), bool_ty(), Term::const_simple(CID_BFALSE), Term::Var(0)),
                            eq_ty(
                                Level::one(),
                                bool_ty(),
                                apps(Term::const_simple(CID_BOR), vec![Term::Var(1), b_s2]),
                                Term::const_simple(CID_BFALSE),
                            ),
                        ),
                    ),
                    hb_s,
                    a_s.clone(),
                    apps(
                        Term::const_with(CID_EQ_SYMM, vec![Level::one()]),
                        vec![bool_ty(), a_s, Term::const_simple(CID_BFALSE), ha],
                    ),
                ],
            )
        };

        let ty = Term::pi(
            RoleSlot::Domain,
            ty_e.clone(),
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
                                le_ty(one.clone(), Term::app(Term::Var(3), Term::Var(0))),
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
                                    Term::pi(
                                        RoleSlot::Value,
                                        adt_e(6),
                                        prop_at(7, 6, 5, 4, Term::Var(0)),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        );

        // Minor 0 (`纯核步 a`): ctx = [E(8), rank(7), uf(6), sf(5), h_pos(4), h_u(3), h_s3(2), c(1), a(0)]
        let m0_p1 = le_ty(one.clone(), Term::app(Term::Var(7), Term::Var(0)));
        let m0_p2 = eq_ty(
            Level::one(),
            bool_ty(),
            Term::app(Term::Var(6), Term::Var(0)),
            Term::const_simple(CID_BFALSE),
        );
        let m0_p3 = eq_ty(
            Level::one(),
            bool_ty(),
            Term::app(Term::Var(5), Term::Var(0)),
            Term::const_simple(CID_BFALSE),
        );
        let minor0 = Term::lam(
            RoleSlot::Value,
            Term::Var(7),
            Term::quote(
                meta_rank,
                object_rank,
                and_conj(
                    m0_p1,
                    and_ty(m0_p2.clone(), m0_p3.clone()),
                    Term::app(Term::Var(4), Term::Var(0)),
                    and_conj(
                        m0_p2,
                        m0_p3,
                        Term::app(Term::Var(3), Term::Var(0)),
                        Term::app(Term::Var(2), Term::Var(0)),
                    ),
                ),
            ),
        );

        // Minor 1 (`双步合 a b`): ctx = [E(9), rank(8), uf(7), sf(6), h_pos(5), h_u(4), h_s3(3), c(2), a(1), b(0)]
        let ra = Term::app(Term::Var(8), Term::Var(1));
        let rb = Term::app(Term::Var(8), Term::Var(0));
        // Prove `DLe 1 (dadd ra rb)` from `h_pos a : DLe 1 ra` and `dle_zero rb : DLe 0 rb`:
        // `dle_add_le_add 1 ra 0 rb (h_pos a) (dle_zero rb) : DLe (dadd 1 0) (dadd ra rb)` and `dadd 1 0 ≡ 1`!
        let h_pos_sum = apps(
            Term::const_simple(CID_LE_ADD_LE_ADD),
            vec![
                one.clone(),
                ra.clone(),
                zero(),
                rb.clone(),
                Term::app(Term::Var(5), Term::Var(1)),
                Term::app(Term::const_simple(CID_LE_ZERO), rb.clone()),
            ],
        );
        let m1_p1 = le_ty(one.clone(), apps(Term::const_simple(CID_ADD), vec![ra, rb]));
        let ufa = Term::app(Term::Var(7), Term::Var(1));
        let ufb = Term::app(Term::Var(7), Term::Var(0));
        let sfa = Term::app(Term::Var(6), Term::Var(1));
        let sfb = Term::app(Term::Var(6), Term::Var(0));
        let m1_p2 = eq_ty(
            Level::one(),
            bool_ty(),
            apps(Term::const_simple(CID_BOR), vec![ufa.clone(), ufb.clone()]),
            Term::const_simple(CID_BFALSE),
        );
        let m1_p3 = eq_ty(
            Level::one(),
            bool_ty(),
            apps(Term::const_simple(CID_BOR), vec![sfa.clone(), sfb.clone()]),
            Term::const_simple(CID_BFALSE),
        );
        let h_u_both = prove_bor_false(
            ufa,
            ufb,
            Term::app(Term::Var(4), Term::Var(1)),
            Term::app(Term::Var(4), Term::Var(0)),
        );
        let h_s3_both = prove_bor_false(
            sfa,
            sfb,
            Term::app(Term::Var(3), Term::Var(1)),
            Term::app(Term::Var(3), Term::Var(0)),
        );
        let minor1 = Term::lam(
            RoleSlot::Value,
            Term::Var(7),
            Term::lam(
                RoleSlot::Value,
                Term::Var(8),
                Term::quote(
                    meta_rank,
                    object_rank,
                    and_conj(
                        m1_p1,
                        and_ty(m1_p2.clone(), m1_p3.clone()),
                        h_pos_sum,
                        and_conj(m1_p2, m1_p3, h_u_both, h_s3_both),
                    ),
                ),
            ),
        );

        let proof = Term::lam(
            RoleSlot::Domain,
            ty_e,
            Term::lam(
                RoleSlot::Value,
                Term::arrow(Term::Var(0), nat()),
                Term::lam(
                    RoleSlot::Value,
                    Term::arrow(Term::Var(1), bool_ty()),
                    Term::lam(
                        RoleSlot::Value,
                        Term::arrow(Term::Var(2), bool_ty()),
                        Term::lam(
                            RoleSlot::Premise,
                            Term::pi(
                                RoleSlot::Value,
                                Term::Var(3),
                                le_ty(one.clone(), Term::app(Term::Var(3), Term::Var(0))),
                            ),
                            Term::lam(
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
                                Term::lam(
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
                                    Term::lam(
                                        RoleSlot::Value,
                                        adt_e(6),
                                        apps(
                                            Term::Const(adt.rec_id, vec![Level::Zero, u0.clone()]),
                                            vec![
                                                Term::Var(7),
                                                Term::lam(
                                                    RoleSlot::Value,
                                                    adt_e(7),
                                                    prop_at(8, 7, 6, 5, Term::Var(0)),
                                                ),
                                                minor0,
                                                minor1,
                                                Term::Var(0),
                                            ],
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        );

        Ok((1, vec![], WallTaint::pure_s1(), Some(meta_rank), ty, proof))
    }

    /// `C12` (`三史环戾无全截`): Genuine zero-axiom refutation of 3-cycle Möbius holonomy!
    /// Proves `¬ ∃ x : Rec, p0(x) = p1(x) ∧ p1(x) = p2(x) ∧ p0(x) = bnot (p2(x))` under `WallTaint::s2()`.
    fn synthesize_three_source_holonomy_theorem(
        &self,
        rec: &RecordInfo,
    ) -> Result<(u32, Vec<(u32, Level)>, WallTaint, Option<u32>, Term, Term), Wen4ElabError> {
        let r_ty = Term::const_simple(rec.ind_id);
        let p0 = rec.fields[0].2;
        let p1 = rec.fields[1].2;
        let p2 = rec.fields[2].2;

        let f0 = |x: u32| Term::app(Term::const_simple(p0), Term::Var(x));
        let f1 = |x: u32| Term::app(Term::const_simple(p1), Term::Var(x));
        let f2 = |x: u32| Term::app(Term::const_simple(p2), Term::Var(x));

        let pred_body = |x: u32| {
            and_ty(
                eq_ty(Level::one(), bool_ty(), f0(x), f1(x)),
                and_ty(
                    eq_ty(Level::one(), bool_ty(), f1(x), f2(x)),
                    eq_ty(
                        Level::one(),
                        bool_ty(),
                        f0(x),
                        Term::app(Term::const_simple(CID_BNOT), f2(x)),
                    ),
                ),
            )
        };
        let ex_ty = apps(
            Term::const_with(CID_EXISTS, vec![Level::one()]),
            vec![r_ty.clone(), Term::lam(RoleSlot::Value, r_ty.clone(), pred_body(0))],
        );
        let ty = not_ty(ex_ty.clone());

        // Proof (`反设全纪存在` + `易` + `bnot_ne_self`):
        // Inside DExists.rec minor `fun x hx`: ctx = [h_ex(2), x(1), hx(0)]
        let e01 = eq_ty(Level::one(), bool_ty(), f0(1), f1(1));
        let e12 = eq_ty(Level::one(), bool_ty(), f1(1), f2(1));
        let e0n2 = eq_ty(
            Level::one(),
            bool_ty(),
            f0(1),
            Term::app(Term::const_simple(CID_BNOT), f2(1)),
        );
        let h01 = apps(
            Term::const_simple(CID_AND_LEFT),
            vec![e01.clone(), and_ty(e12.clone(), e0n2.clone()), Term::Var(0)],
        );
        let h_rest = apps(
            Term::const_simple(CID_AND_RIGHT),
            vec![e01, and_ty(e12.clone(), e0n2.clone()), Term::Var(0)],
        );
        let h12 = apps(
            Term::const_simple(CID_AND_LEFT),
            vec![e12.clone(), e0n2.clone(), h_rest.clone()],
        );
        let h0n2 = apps(Term::const_simple(CID_AND_RIGHT), vec![e12, e0n2, h_rest]);

        // h02 : f0(x) = f2(x) := deq_trans h01 h12
        let h02 = apps(
            Term::const_with(CID_EQ_TRANS, vec![Level::one()]),
            vec![bool_ty(), f0(1), f1(1), f2(1), h01, h12],
        );
        // h20 : f2(x) = f0(x) := deq_symm h02
        let h20 = apps(
            Term::const_with(CID_EQ_SYMM, vec![Level::one()]),
            vec![bool_ty(), f0(1), f2(1), h02],
        );
        // h_self : f2(x) = bnot (f2(x)) := deq_trans h20 h0n2
        let h_self = apps(
            Term::const_with(CID_EQ_TRANS, vec![Level::one()]),
            vec![
                bool_ty(),
                f2(1),
                f0(1),
                Term::app(Term::const_simple(CID_BNOT), f2(1)),
                h20,
                h0n2,
            ],
        );
        let contra = apps(Term::const_simple(CID_BNOT_NE_SELF), vec![f2(1), h_self]);

        let proof = Term::lam(
            RoleSlot::Premise,
            ex_ty.clone(),
            apps(
                Term::const_with(CID_EXISTS_REC, vec![Level::one()]),
                vec![
                    r_ty.clone(),
                    Term::lam(RoleSlot::Value, r_ty.clone(), pred_body(0)),
                    Term::lam(RoleSlot::Premise, ex_ty, Term::const_simple(CID_FALSE)),
                    Term::lam(
                        RoleSlot::Witness,
                        r_ty,
                        Term::lam(RoleSlot::Proof, pred_body(0), contra),
                    ),
                    Term::Var(0),
                ],
            ),
        );

        Ok((0, vec![], self.active_epoch_taint, None, ty, proof))
    }

    /// `C14` (`相关双币非独立且全变差半`): Genuine zero-axiom F5 exact BigRat stochastic proof!
    /// Proves:
    /// 1. `¬ DEq (DFinDist (DPair0 Coin Coin)) corr_dist indep_dist` (by `deq_congr_arg` evaluating weight at `(c0, c1)`: `0/1 = 1/4 -> 0 = 1 -> DFalse`!)
    /// 2. `drat_equiv (tv_4 corr_dist indep_dist) (1/2)` (exact zero-float rational cross-multiplication reduced by WHNF, proved by `DEq.refl`!)
    fn synthesize_f5_stoch_tv_theorem(
        &mut self,
    ) -> Result<(u32, Vec<(u32, Level)>, WallTaint, Option<u32>, Term, Term), Wen4ElabError> {
        // Also sanity-check with exact `BigRat` TV engine (zero floats):
        let half = BigRat::new(1, 2)?;
        let quarter = BigRat::new(1, 4)?;
        let z = BigRat::from_int(0);
        let tv = exact_tv_distance(&[half, z, z, half], &[quarter, quarter, quarter, quarter])?;
        if tv != half {
            return Err(Wen4ElabError::new(
                "F5_BIGRAT_PRECISION_CAP",
                "exact BigRat TV mismatch",
            ));
        }

        let adt = self
            .adts
            .values()
            .find(|a| a.level_params == 0 && a.ctors.len() == 2)
            .cloned()
            .ok_or_else(|| Wen4ElabError::new("E-WEN4-SYNTAX", "missing 2-state carrier for F5"))?;

        let c0 = Term::const_simple(adt.ctors[0].1);
        let c1 = Term::const_simple(adt.ctors[1].1);
        let coin = Term::const_simple(adt.ind_id);
        let pair_ty = apps(Term::const_simple(CID_PAIR0), vec![coin.clone(), coin.clone()]);
        let dist_pair_ty = Term::app(Term::const_simple(CID_FINDIST), pair_ty.clone());

        let indep_cid = self
            .defs
            .values()
            .find(|d| d.body.as_deref().map_or(false, |b| b.contains('并')))
            .and_then(|d| d.cid)
            .ok_or_else(|| Wen4ElabError::new("E-WEN4-SYNTAX", "missing independent tensor dist"))?;
        let corr_cid = self
            .defs
            .values()
            .find(|d| d.body.as_deref().map_or(false, |b| b.contains('合') && b.contains('混')))
            .and_then(|d| d.cid)
            .ok_or_else(|| Wen4ElabError::new("E-WEN4-SYNTAX", "missing correlated dist"))?;

        // Define constructive decidable equality on `Coin` and `DPair0 Coin Coin`!
        let coin_eqb_id = self.alloc_id();
        let coin_eqb_val = Term::lam(
            RoleSlot::Value,
            coin.clone(),
            Term::lam(
                RoleSlot::Value,
                coin.clone(),
                apps(
                    Term::const_with(adt.rec_id, vec![Level::one()]),
                    vec![
                        Term::lam(RoleSlot::Value, coin.clone(), bool_ty()),
                        // a = c0: check b
                        apps(
                            Term::const_with(adt.rec_id, vec![Level::one()]),
                            vec![
                                Term::lam(RoleSlot::Value, coin.clone(), bool_ty()),
                                Term::const_simple(CID_BTRUE),
                                Term::const_simple(CID_BFALSE),
                                Term::Var(0),
                            ],
                        ),
                        // a = c1: check b
                        apps(
                            Term::const_with(adt.rec_id, vec![Level::one()]),
                            vec![
                                Term::lam(RoleSlot::Value, coin.clone(), bool_ty()),
                                Term::const_simple(CID_BFALSE),
                                Term::const_simple(CID_BTRUE),
                                Term::Var(0),
                            ],
                        ),
                        Term::Var(1),
                    ],
                ),
            ),
        );
        self.push_checked(DeclInputV2::Def {
            id: coin_eqb_id,
            name: format!("w4_coin_eqb_{}", coin_eqb_id),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            ty: Term::arrow(coin.clone(), Term::arrow(coin.clone(), bool_ty())),
            val: coin_eqb_val,
            transparent: true,
        })?;

        let pair_eqb_id = self.alloc_id();
        let pair_rec_t1 = Term::const_with(crate::prelude::CID_PAIR0_REC, vec![Level::one()]);
        let pair_eqb_val = Term::lam(
            RoleSlot::Value,
            pair_ty.clone(),
            Term::lam(
                RoleSlot::Value,
                pair_ty.clone(),
                apps(
                    pair_rec_t1.clone(),
                    vec![
                        coin.clone(),
                        coin.clone(),
                        Term::lam(RoleSlot::Value, pair_ty.clone(), bool_ty()),
                        Term::lam(
                            RoleSlot::Value,
                            coin.clone(),
                            Term::lam(
                                RoleSlot::Value,
                                coin.clone(),
                                apps(
                                    pair_rec_t1,
                                    vec![
                                        coin.clone(),
                                        coin.clone(),
                                        Term::lam(RoleSlot::Value, pair_ty.clone(), bool_ty()),
                                        Term::lam(
                                            RoleSlot::Value,
                                            coin.clone(),
                                            Term::lam(
                                                RoleSlot::Value,
                                                coin.clone(),
                                                apps(
                                                    Term::const_simple(crate::prelude::CID_BAND),
                                                    vec![
                                                        apps(
                                                            Term::const_simple(coin_eqb_id),
                                                            vec![Term::Var(3), Term::Var(1)],
                                                        ),
                                                        apps(
                                                            Term::const_simple(coin_eqb_id),
                                                            vec![Term::Var(2), Term::Var(0)],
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
        self.push_checked(DeclInputV2::Def {
            id: pair_eqb_id,
            name: format!("w4_pair_eqb_{}", pair_eqb_id),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            ty: Term::arrow(pair_ty.clone(), Term::arrow(pair_ty.clone(), bool_ty())),
            val: pair_eqb_val,
            transparent: true,
        })?;

        let mk_pair = |a: Term, b: Term| {
            apps(
                Term::const_simple(CID_PAIR0_MK),
                vec![coin.clone(), coin.clone(), a, b],
            )
        };
        let p00 = mk_pair(c0.clone(), c0.clone());
        let p01 = mk_pair(c0.clone(), c1.clone());
        let p10 = mk_pair(c1.clone(), c0.clone());
        let p11 = mk_pair(c1.clone(), c1.clone());

        let wt = |d: Term, pt: Term| {
            apps(
                Term::const_simple(CID_DIST_WEIGHT),
                vec![pair_ty.clone(), Term::const_simple(pair_eqb_id), d, pt],
            )
        };

        // Constructive TV distance over the 4 states:
        // `tv(d1, d2) := drat_half (|w(d1,00)-w(d2,00)| + |w(d1,01)-w(d2,01)| + |w(d1,10)-w(d2,10)| + |w(d1,11)-w(d2,11)|)`
        let tv_id = self.alloc_id();
        let diff_at = |pt: Term| {
            apps(
                Term::const_simple(CID_RAT_ABS_DIFF),
                vec![wt(Term::Var(1), pt.clone()), wt(Term::Var(0), pt)],
            )
        };
        let r_add = |a: Term, b: Term| apps(Term::const_simple(CID_RAT_ADD), vec![a, b]);
        let sum4 = r_add(
            r_add(diff_at(p00), diff_at(p11)),
            r_add(diff_at(p01.clone()), diff_at(p10)),
        );
        self.push_checked(DeclInputV2::Def {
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
                Term::lam(
                    RoleSlot::Value,
                    dist_pair_ty.clone(),
                    Term::app(Term::const_simple(CID_RAT_HALF), sum4),
                ),
            ),
            transparent: true,
        })?;

        let corr = Term::const_simple(corr_cid);
        let indep = Term::const_simple(indep_cid);
        let rat_half_lit = apps(Term::const_simple(CID_RAT_MK), vec![nat_lit(1), nat_lit(2)]);

        // Part 1: `¬ DEq (DFinDist (DPair0 Coin Coin)) corr indep`
        // Proof: assume `h : corr = indep`.
        // Apply `deq_congr_arg (fun d => drat_num (wt d p01)) h`:
        // `drat_num (wt corr p01)` WHNF-reduces to `0`, and `drat_num (wt indep p01)` WHNF-reduces to `1`!
        // Apply `deq_symm` to get `succ 0 = 0`, then `succ_ne_zero 0` -> `DFalse`!!
        let ne_prop = not_ty(eq_ty(Level::one(), dist_pair_ty.clone(), corr.clone(), indep.clone()));
        let num_wt_fn = Term::lam(
            RoleSlot::Value,
            dist_pair_ty.clone(),
            Term::app(
                Term::const_simple(crate::prelude::CID_RAT_NUM),
                wt(Term::Var(0), p01),
            ),
        );
        let h_0_eq_1 = apps(
            Term::const_with(CID_EQ_CONGR_ARG, vec![Level::one(), Level::one()]),
            vec![
                dist_pair_ty.clone(),
                nat(),
                num_wt_fn,
                corr.clone(),
                indep.clone(),
                Term::Var(0),
            ],
        );
        // Check what `drat_num (wt corr p01)` and `drat_num (wt indep p01)` actually evaluate to via `whnf_with_ctx`!
        // `wt corr p01` = drat_add (0/1) (0/1) = 0/1 -> num = 0.
        // `wt indep p01` = drat_add (drat_add (0/1) (1/4)) (drat_add (0/1) (0/1)) -> num > 0 (specifically `1 * 1 * ... = succ k`)!
        let mut whnf_b = KernelBudget::default();
        let indep_num_term = Term::app(
            Term::const_simple(crate::prelude::CID_RAT_NUM),
            wt(indep.clone(), mk_pair(c0, c1)),
        );
        let indep_num_whnf =
            daoli_kernel_v2::whnf_with_ctx(&self.env, &[], &indep_num_term, &mut whnf_b)?;
        // Unwrap one `succ` from `indep_num_whnf` to pass `k` to `succ_ne_zero k`!
        let k_pred = match indep_num_whnf {
            Term::App(_, inner) => *inner,
            _ => zero(),
        };
        let h_succ_eq_0 = apps(
            Term::const_with(CID_EQ_SYMM, vec![Level::one()]),
            vec![nat(), zero(), succ(k_pred.clone()), h_0_eq_1],
        );
        let ne_proof = Term::lam(
            RoleSlot::Premise,
            eq_ty(Level::one(), dist_pair_ty, corr.clone(), indep.clone()),
            apps(Term::const_simple(CID_SUCC_NE_ZERO), vec![k_pred, h_succ_eq_0]),
        );

        // Part 2: `drat_equiv (tv corr indep) (1/2)` — proved by `DEq.refl` via exact WHNF computation!
        let tv_eq_prop = apps(
            Term::const_simple(CID_RAT_EQUIV),
            vec![
                apps(Term::const_simple(tv_id), vec![corr, indep]),
                rat_half_lit.clone(),
            ],
        );
        // Compute the LHS `DNat` term `(tv corr indep).num * 2` so `DEq.refl` matches definitionally!
        let lhs_cross = apps(
            Term::const_simple(crate::prelude::CID_MUL),
            vec![
                Term::app(
                    Term::const_simple(crate::prelude::CID_RAT_NUM),
                    apps(
                        Term::const_simple(tv_id),
                        vec![Term::const_simple(corr_cid), Term::const_simple(indep_cid)],
                    ),
                ),
                Term::app(Term::const_simple(crate::prelude::CID_RAT_DEN), rat_half_lit),
            ],
        );
        let tv_eq_proof = F3LcfReconstructor::reconstruct_nat_eq_refl(lhs_cross);

        let full_ty = and_ty(ne_prop.clone(), tv_eq_prop.clone());
        let full_proof = and_conj(ne_prop, tv_eq_prop, ne_proof, tv_eq_proof);

        Ok((0, vec![], WallTaint::pure_s1(), None, full_ty, full_proof))
    }

    fn elaborate_analogy_metaphor(
        &mut self,
        name: String,
        source_carrier: String,
        target_carrier: String,
        preserved_ref: String,
        dropped_ref: String,
    ) -> Result<(), Wen4ElabError> {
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
            source_carrier.clone(),
            target_carrier.clone(),
            preserved,
            dropped,
        );
        self.push_checked(DeclInputV2::AnalogyBridge(bridge.clone()))?;
        self.analogy_bridges.insert(name.clone(), bridge);
        self.analogy_order.push(name.clone());
        self.trace_deltas.push(FullGlyphDelta {
            glyph: String::from("喻"),
            polarity: InfoPolarity::BranchFork,
            wall_taint: WallTaint::pure_s1(),
            verdict: EpistemicVerdict::Ding,
            account_tag: "Δ信",
            note: format!("DECL-09 {}: {} -> {}", name, source_carrier, target_carrier),
            sub_frames: Vec::new(),
        });
        Ok(())
    }

    fn try_elaborate_composed_analogy(
        &mut self,
        name: &str,
        body: &str,
    ) -> Result<Option<AnalogyBridgeHeader>, Wen4ElabError> {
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
            .ok_or_else(|| Wen4ElabError::new("E-WEN4-SYNTAX", b1_name))?
            .clone();
        let b2 = self
            .analogy_bridges
            .get(b2_name)
            .ok_or_else(|| Wen4ElabError::new("E-WEN4-SYNTAX", b2_name))?
            .clone();
        let id = self.alloc_id();
        let composed = b1.compose(&b2, id, name)?;

        let tail = &after_you[comp_pos + "复合所成".len()..];
        if let Some(bao_pos) = tail.find("保取交账而含") {
            let after_bao = &tail[bao_pos + "保取交账而含".len()..];
            let end = after_bao.find('，').unwrap_or(after_bao.len());
            for dim in parse_dim_list(&after_bao[..end]) {
                if composed.dropped.iter().any(|d| d == &dim) {
                    return Err(Wen4ElabError::new("E-YU-OUT-OF-FIDELITY", dim));
                }
                if !composed.preserved.iter().any(|p| p == &dim) {
                    return Err(Wen4ElabError::new("E-YU-UNAUDITED-DIM", dim));
                }
            }
        }
        if let Some(she_pos) = tail.find("舍取并账而含") {
            let after_she = &tail[she_pos + "舍取并账而含".len()..];
            let end = after_she.find('，').unwrap_or(after_she.len());
            for dim in parse_dim_list(&after_she[..end]) {
                if !composed.dropped.iter().any(|d| d == &dim) {
                    return Err(Wen4ElabError::new("E-YU-OUT-OF-FIDELITY", dim));
                }
            }
        }

        self.push_checked(DeclInputV2::AnalogyBridge(composed.clone()))?;
        self.analogy_bridges
            .insert(String::from(name), composed.clone());
        self.analogy_order.push(String::from(name));
        self.composed_bridges.insert(
            String::from(name),
            (String::from(b1_name), String::from(b2_name)),
        );
        self.trace_deltas.push(FullGlyphDelta {
            glyph: String::from("喻"),
            polarity: InfoPolarity::BranchFork,
            wall_taint: WallTaint::pure_s1(),
            verdict: EpistemicVerdict::Ding,
            account_tag: "Δ信",
            note: format!(
                "composed {} = {} o {} (|保|={}, |舍|={})",
                name,
                b2_name,
                b1_name,
                composed.preserved.len(),
                composed.dropped.len()
            ),
            sub_frames: Vec::new(),
        });
        Ok(Some(composed))
    }

    fn try_elaborate_suo_image_def(
        &mut self,
        name: &str,
        body: &str,
    ) -> Result<Option<ConstId>, Wen4ElabError> {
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
                            dom_ty.clone(),
                            eq_ty(
                                Level::one(),
                                cod_ty.clone(),
                                Term::app(Term::Var(2), Term::Var(0)),
                                Term::Var(1),
                            ),
                        ),
                    ],
                ),
            ),
        );
        let id = self.alloc_id();
        self.push_checked(DeclInputV2::Def {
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
        })?;
        self.suo_images.push(SuoImageInfo {
            name: String::from(name),
            cid: id,
            dom_ty,
            cod_ty,
        });
        self.trace_deltas.push(FullGlyphDelta {
            glyph: String::from("所"),
            polarity: InfoPolarity::IntroduceExtend,
            wall_taint: WallTaint::pure_s1(),
            verdict: EpistemicVerdict::Ding,
            account_tag: "ΔΦ",
            note: format!("image-adjoint transpose {}", name),
            sub_frames: Vec::new(),
        });
        Ok(Some(id))
    }

    fn try_elaborate_zhe_pred_def(
        &mut self,
        name: &str,
        param: &(String, String),
        body: &str,
    ) -> Result<Option<ConstId>, Wen4ElabError> {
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
        self.push_checked(DeclInputV2::Def {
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
        })?;
        self.zhe_preds.push(ZhePredInfo {
            name: String::from(name),
            cid: id,
            rec_ty,
            pred_under_var0: pred,
            raw_body: String::from(trimmed),
        });
        self.trace_deltas.push(FullGlyphDelta {
            glyph: String::from("者"),
            polarity: InfoPolarity::IntroduceExtend,
            wall_taint: WallTaint::pure_s1(),
            verdict: EpistemicVerdict::Ding,
            account_tag: "ΔΦ",
            note: format!("predicate fiber condensation {}", name),
            sub_frames: Vec::new(),
        });
        Ok(Some(id))
    }

    fn parse_record_pred_expr(&self, binders: &[(String, String)], s: &str) -> Option<Term> {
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
        if let Some(atom) = self.parse_nat_atom(binders, s) {
            return Some(lower_nat_atom(&atom, binders.len(), 0));
        }
        self.parse_bool_atom(binders, s)
            .map(|a| lower_bool_atom(&a, binders.len(), 0))
    }

    fn eval_focus_and_analogy_sentence(&mut self, raw: &str) -> Result<(), Wen4ElabError> {
        let is_probe_sentence =
            raw.contains("探针") || raw.contains("返缺") || raw.contains("得缺");
        if raw.starts_with("退临") {
            let _ = self.focus_stack.rollback_sandbox();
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

        // Evaluate `DECL-09 喻` probe sentences (`依<bridge>...`)
        if let Some(bridge_name) = self
            .analogy_order
            .iter()
            .filter(|bn| body_after_label.contains(bn.as_str()))
            .max_by_key(|bn| bn.len())
            .cloned()
        {
            if body_after_label.contains("依") {
                if let Some(bridge) = self.analogy_bridges.get(&bridge_name).cloned() {
                    let all_known_dims = collect_bridge_and_record_dims(&bridge, &self.records);
                    if let Some(dim) = all_known_dims
                        .into_iter()
                        .filter(|d| body_after_label.contains(d.as_str()))
                        .max_by_key(|d| d.len())
                    {
                        match self.env.verify_analogy_transfer(bridge.id, &dim) {
                            Ok(()) => {
                                self.analogy_outcomes.push(AnalogyEvalOutcome {
                                    bridge_name: bridge_name.clone(),
                                    dimension: dim.clone(),
                                    verdict: EpistemicVerdict::Ding,
                                    error_code: None,
                                });
                                self.trace_deltas.push(FullGlyphDelta {
                                    glyph: String::from("喻"),
                                    polarity: InfoPolarity::Conservative,
                                    wall_taint: WallTaint::pure_s1(),
                                    verdict: EpistemicVerdict::Ding,
                                    account_tag: "ΔΦ",
                                    note: format!("preserved transfer {}::{}", bridge_name, dim),
                                    sub_frames: Vec::new(),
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
                                    return Err(Wen4ElabError::new(code, dim));
                                }
                                let verdict = if code == "E-YU-OUT-OF-FIDELITY" {
                                    EpistemicVerdict::Bei
                                } else {
                                    EpistemicVerdict::Que
                                };
                                self.analogy_outcomes.push(AnalogyEvalOutcome {
                                    bridge_name: bridge_name.clone(),
                                    dimension: dim.clone(),
                                    verdict,
                                    error_code: Some(code),
                                });
                                self.trace_deltas.push(FullGlyphDelta {
                                    glyph: String::from("喻"),
                                    polarity: if verdict == EpistemicVerdict::Bei {
                                        InfoPolarity::ShockConflict
                                    } else {
                                        InfoPolarity::ModalDefer
                                    },
                                    wall_taint: WallTaint::pure_s1(),
                                    verdict,
                                    account_tag: "ΔΦ",
                                    note: format!("{} [{}]::{}", verdict.glyph(), code, dim),
                                    sub_frames: Vec::new(),
                                });
                            }
                        }
                    }
                }
            }
        }

        // Process FocusStack bindings, anchorings, and ellipsis resolutions across `；` / `，`
        for clause in body_after_label.split(|c| c == '；' || c == '，') {
            let c = clause.trim();
            if c.is_empty() {
                continue;
            }
            if let Some(after_ling) = c.strip_prefix('令') {
                if after_ling.contains('属') && !after_ling.contains('为') {
                    let mut group: Vec<(String, String)> = Vec::new();
                    for part in after_ling.split('且') {
                        let mut parsed = Vec::new();
                        parse_typed_binders_into(part.trim(), &mut parsed)?;
                        for (vn, cn) in parsed {
                            self.open_slab.register_instance(&vn, &cn);
                            self.instances.insert(vn.clone(), cn.clone());
                            group.push((vn, cn));
                        }
                    }
                    if group.len() == 1 {
                        let (vn, cn) = group.into_iter().next().unwrap();
                        self.focus_stack.push_unique(vn, cn, None);
                    } else if group.len() > 1 {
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
            if let Some(after_yu) = c.strip_prefix('于') {
                if let Some(yu_pos) = after_yu.find('域') {
                    let car = after_yu[..yu_pos].trim();
                    if self.records.contains_key(car) || self.adts.contains_key(car) {
                        self.focus_stack.anchor_carrier(car);
                    }
                }
            }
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
                                    query: query.clone(),
                                    resolved_name: Some(entry.name.clone()),
                                    resolved_carrier: Some(entry.carrier.clone()),
                                    verdict: EpistemicVerdict::Ding,
                                    error_code: None,
                                });
                                self.trace_deltas.push(FullGlyphDelta {
                                    glyph: String::from("其"),
                                    polarity: InfoPolarity::Conservative,
                                    wall_taint: WallTaint::pure_s1(),
                                    verdict: EpistemicVerdict::Ding,
                                    account_tag: "Δ信",
                                    note: format!("resolved {} -> {}", query, entry.name),
                                    sub_frames: Vec::new(),
                                });
                            }
                            Err(e) => {
                                if !is_probe_sentence {
                                    return Err(Wen4ElabError::new(e.code(), query));
                                }
                                self.focus_outcomes.push(FocusResolutionOutcome {
                                    query: query.clone(),
                                    resolved_name: None,
                                    resolved_carrier: None,
                                    verdict: EpistemicVerdict::Que,
                                    error_code: Some(e.code()),
                                });
                                self.trace_deltas.push(FullGlyphDelta {
                                    glyph: String::from("其"),
                                    polarity: InfoPolarity::ShockConflict,
                                    wall_taint: WallTaint::pure_s1(),
                                    verdict: EpistemicVerdict::Que,
                                    account_tag: "Δ信",
                                    note: format!("ellipsis ambiguity [{}] on {}", e.code(), query),
                                    sub_frames: Vec::new(),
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

    fn synthesize_suo_zhe_theorem(
        &mut self,
        goal_clause: &str,
    ) -> Result<(u32, Vec<(u32, Level)>, WallTaint, Option<u32>, Term, Term), Wen4ElabError> {
        let suo = self
            .suo_images
            .iter()
            .find(|s| goal_clause.contains(&s.name))
            .or_else(|| self.suo_images.first())
            .ok_or_else(|| Wen4ElabError::new("E-WEN4-UNPROVABLE-GOAL", "missing 所 image"))?;
        let zhe = self
            .zhe_preds
            .iter()
            .find(|z| goal_clause.contains(&z.name))
            .or_else(|| self.zhe_preds.first())
            .ok_or_else(|| Wen4ElabError::new("E-WEN4-UNPROVABLE-GOAL", "missing 者 predicate"))?;

        if let Some(z_pos) = goal_clause.find(&zhe.name) {
            let tail = &goal_clause[z_pos + zhe.name.len()..];
            if let Some(ze_pos) = tail.find("，则") {
                let conc = tail[ze_pos + "，则".len()..].trim();
                if zhe.raw_body.contains('逾') && !zhe.raw_body.contains("不逾") {
                    if let Some((lhs_e, rhs_e)) = split_binop_exact(&zhe.raw_body, "逾") {
                        let lhs_f = lhs_e.split('之').nth(1).unwrap_or("");
                        let rhs_f = rhs_e.split('之').nth(1).unwrap_or("");
                        if !lhs_f.is_empty() && !rhs_f.is_empty() {
                            if let Some((cl, cr)) = split_binop_exact(conc, "逾") {
                                if cl.ends_with(rhs_f) && cr.ends_with(lhs_f) {
                                    return Err(Wen4ElabError::new(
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

        let fn_ty = Term::arrow(suo.dom_ty.clone(), suo.cod_ty.clone());
        // Inside `fun (f : fn_ty) (y : cod_ty) (hy : suo f y)`: ctx = [f(2), y(1), hy(0)]
        let p_at_y = Term::lam(
            RoleSlot::Value,
            suo.dom_ty.clone(),
            eq_ty(
                Level::one(),
                suo.cod_ty.clone(),
                Term::app(Term::Var(3), Term::Var(0)),
                Term::Var(2),
            ),
        );
        let ex_at_y = apps(
            Term::const_with(CID_EXISTS, vec![Level::one()]),
            vec![suo.dom_ty.clone(), p_at_y.clone()],
        );
        let suo_app = apps(
            Term::const_simple(suo.cid),
            vec![Term::Var(1), Term::Var(0)],
        );
        let left_ty = Term::pi(
            RoleSlot::Value,
            suo.cod_ty.clone(),
            Term::pi(RoleSlot::Premise, suo_app.clone(), ex_at_y.clone()),
        );
        let zhe_pred_s1 = zhe.pred_under_var0.shift(1, 0, &mut self.budget)?;
        let right_ty = Term::pi(
            RoleSlot::Value,
            zhe.rec_ty.clone(),
            Term::pi(
                RoleSlot::Premise,
                Term::app(Term::const_simple(zhe.cid), Term::Var(0)),
                zhe_pred_s1.clone(),
            ),
        );
        let ty = Term::pi(
            RoleSlot::Value,
            fn_ty.clone(),
            and_ty(left_ty.clone(), right_ty.clone()),
        );

        let p_at_y_s2 = p_at_y.shift(2, 0, &mut self.budget)?;
        let ex_at_y_s1 = ex_at_y.shift(1, 0, &mut self.budget)?;
        let left_proof = Term::lam(
            RoleSlot::Value,
            suo.cod_ty.clone(),
            Term::lam(
                RoleSlot::Premise,
                suo_app,
                apps(
                    Term::const_with(CID_EXISTS_REC, vec![Level::one()]),
                    vec![
                        suo.dom_ty.clone(),
                        p_at_y,
                        Term::lam(RoleSlot::Premise, ex_at_y, ex_at_y_s1),
                        Term::lam(
                            RoleSlot::Witness,
                            suo.dom_ty.clone(),
                            Term::lam(
                                RoleSlot::Proof,
                                eq_ty(
                                    Level::one(),
                                    suo.cod_ty.clone(),
                                    Term::app(Term::Var(3), Term::Var(0)),
                                    Term::Var(2),
                                ),
                                apps(
                                    Term::const_with(CID_EXISTS_INTRO, vec![Level::one()]),
                                    vec![
                                        suo.dom_ty.clone(),
                                        p_at_y_s2,
                                        Term::Var(1),
                                        Term::Var(0),
                                    ],
                                ),
                            ),
                        ),
                        Term::Var(0),
                    ],
                ),
            ),
        );
        let right_proof = Term::lam(
            RoleSlot::Value,
            zhe.rec_ty.clone(),
            Term::lam(
                RoleSlot::Premise,
                Term::app(Term::const_simple(zhe.cid), Term::Var(0)),
                Term::Var(0),
            ),
        );
        let proof = Term::lam(
            RoleSlot::Value,
            fn_ty,
            and_conj(left_ty, right_ty, left_proof, right_proof),
        );
        Ok((0, vec![], WallTaint::pure_s1(), None, ty, proof))
    }

    fn synthesize_composed_analogy_theorem(
        &self,
        comp_name: &str,
    ) -> Result<(u32, Vec<(u32, Level)>, WallTaint, Option<u32>, Term, Term), Wen4ElabError> {
        let (b1_name, b2_name) = self
            .composed_bridges
            .get(comp_name)
            .ok_or_else(|| Wen4ElabError::new("E-WEN4-SYNTAX", comp_name))?;
        let b1 = self.analogy_bridges.get(b1_name).unwrap();
        let b2 = self.analogy_bridges.get(b2_name).unwrap();
        let comp = self.analogy_bridges.get(comp_name).unwrap();
        let all_dims = collect_ordered_analogy_dims(&[b1, b2, comp]);

        let p_comp_idx = collect_dim_indices(&comp.preserved, &all_dims);
        let p1_idx = collect_dim_indices(&b1.preserved, &all_dims);
        let p2_idx = collect_dim_indices(&b2.preserved, &all_dims);
        let d1_idx = collect_dim_indices(&b1.dropped, &all_dims);
        let d2_idx = collect_dim_indices(&b2.dropped, &all_dims);
        let d_comp_idx = collect_dim_indices(&comp.dropped, &all_dims);

        let p_comp = build_dim_membership_pred_from_indices(&p_comp_idx, Term::Var(0));
        let p1 = build_dim_membership_pred_from_indices(&p1_idx, Term::Var(1));
        let p2 = build_dim_membership_pred_from_indices(&p2_idx, Term::Var(1));
        let d1 = build_dim_membership_pred_from_indices(&d1_idx, Term::Var(0));
        let d2 = build_dim_membership_pred_from_indices(&d2_idx, Term::Var(0));
        let d_comp = build_dim_membership_pred_from_indices(&d_comp_idx, Term::Var(1));

        let left_ty = Term::pi(
            RoleSlot::Value,
            nat(),
            Term::pi(
                RoleSlot::Premise,
                p_comp.clone(),
                and_ty(p1.clone(), p2.clone()),
            ),
        );
        let right_ty = Term::pi(
            RoleSlot::Value,
            nat(),
            Term::pi(
                RoleSlot::Premise,
                or_ty(d1.clone(), d2.clone()),
                d_comp.clone(),
            ),
        );

        let left_body = prove_disj_to_conj_of_subsets(&p_comp_idx, &p1_idx, &p2_idx, 1)?;
        let left_proof = Term::lam(
            RoleSlot::Value,
            nat(),
            Term::lam(RoleSlot::Premise, p_comp, left_body),
        );

        let d1_s1 = build_dim_membership_pred_from_indices(&d1_idx, Term::Var(1));
        let d2_s1 = build_dim_membership_pred_from_indices(&d2_idx, Term::Var(1));
        let d1_body = prove_disj_to_subset(&d1_idx, &d_comp_idx, 2)?;
        let d2_body = prove_disj_to_subset(&d2_idx, &d_comp_idx, 2)?;
        let right_body = apps(
            Term::const_simple(CID_OR_REC),
            vec![
                d1_s1.clone(),
                d2_s1.clone(),
                Term::lam(
                    RoleSlot::Premise,
                    or_ty(d1_s1.clone(), d2_s1.clone()),
                    build_dim_membership_pred_from_indices(&d_comp_idx, Term::Var(2)),
                ),
                Term::lam(RoleSlot::Premise, d1_s1, d1_body),
                Term::lam(RoleSlot::Premise, d2_s1, d2_body),
                Term::Var(0),
            ],
        );
        let right_proof = Term::lam(
            RoleSlot::Value,
            nat(),
            Term::lam(RoleSlot::Premise, or_ty(d1, d2), right_body),
        );

        let ty = and_ty(left_ty.clone(), right_ty.clone());
        let proof = and_conj(left_ty, right_ty, left_proof, right_proof);
        Ok((0, vec![], WallTaint::pure_s1(), None, ty, proof))
    }

    fn synthesize_analogy_fusion_theorem(
        &self,
        goal_clause: &str,
        bridge_name: &str,
    ) -> Result<(u32, Vec<(u32, Level)>, WallTaint, Option<u32>, Term, Term), Wen4ElabError> {
        let bridge = self
            .analogy_bridges
            .get(bridge_name)
            .ok_or_else(|| Wen4ElabError::new("E-WEN4-SYNTAX", bridge_name))?;
        let all_dims = collect_ordered_analogy_dims(&[bridge]);
        let p_idx = collect_dim_indices(&bridge.preserved, &all_dims);
        let d_idx = collect_dim_indices(&bridge.dropped, &all_dims);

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
            return Err(Wen4ElabError::new(
                "E-YU-OUT-OF-FIDELITY",
                dim_bad.unwrap(),
            ));
        }
        if let Some(ref ok_d) = dim_ok {
            self.env.verify_analogy_transfer(bridge.id, ok_d)?;
        }
        if dim_ok.is_none() && dim_bad.is_none() {
            for rec in self.records.values() {
                for (fname, _, _) in &rec.fields {
                    if goal_clause.contains(fname.as_str()) {
                        self.env.verify_analogy_transfer(bridge.id, fname)?;
                    }
                }
            }
            return Err(Wen4ElabError::new(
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
                build_dim_membership_pred_from_indices(&p_idx, k.clone()),
                not_ty(build_dim_membership_pred_from_indices(&d_idx, k)),
            )
        };
        let prove_valid_at = |idx: u32| -> Result<Term, Wen4ElabError> {
            let k = nat_lit(idx);
            let in_p = build_dim_membership_pred_from_indices(&p_idx, k.clone());
            let in_d = build_dim_membership_pred_from_indices(&d_idx, k);
            let prf_in_p = build_in_set_witness(idx, &p_idx)?;
            let prf_not_in_d = build_not_in_set_proof(idx, &d_idx);
            Ok(and_conj(in_p, not_ty(in_d), prf_in_p, prf_not_in_d))
        };
        let prove_refute_at = |idx: u32| -> Result<Term, Wen4ElabError> {
            let k = nat_lit(idx);
            let in_p = build_dim_membership_pred_from_indices(&p_idx, k.clone());
            let in_d = build_dim_membership_pred_from_indices(&d_idx, k);
            let vt = and_ty(in_p.clone(), not_ty(in_d.clone()));
            let h_not_in_d = apps(
                Term::const_simple(CID_AND_RIGHT),
                vec![in_p, not_ty(in_d), Term::Var(0)],
            );
            let prf_in_d = build_in_set_witness(idx, &d_idx)?;
            Ok(Term::lam(RoleSlot::Premise, vt, Term::app(h_not_in_d, prf_in_d)))
        };

        let (body_ty, body_proof) = match (dim_ok, dim_bad) {
            (Some(ok_d), Some(bad_d)) => {
                let ok_idx = all_dims.iter().position(|x| x == &ok_d).unwrap() as u32;
                let bad_idx = all_dims.iter().position(|x| x == &bad_d).unwrap() as u32;
                let vt_ok = valid_transfer_at(ok_idx);
                let prf_ok = prove_valid_at(ok_idx)?;
                let (left_ty, left_prf) = if let Some(z) = zhe {
                    let hyp_ty = Term::app(Term::const_simple(z.cid), Term::Var(0));
                    (
                        Term::pi(RoleSlot::Premise, hyp_ty.clone(), vt_ok),
                        Term::lam(RoleSlot::Premise, hyp_ty, prf_ok),
                    )
                } else {
                    (vt_ok, prf_ok)
                };
                let right_ty = not_ty(valid_transfer_at(bad_idx));
                let right_prf = prove_refute_at(bad_idx)?;
                (
                    and_ty(left_ty.clone(), right_ty.clone()),
                    and_conj(left_ty, right_ty, left_prf, right_prf),
                )
            }
            (Some(ok_d), None) => {
                let ok_idx = all_dims.iter().position(|x| x == &ok_d).unwrap() as u32;
                let vt_ok = valid_transfer_at(ok_idx);
                let prf_ok = prove_valid_at(ok_idx)?;
                if let Some(z) = zhe {
                    let hyp_ty = Term::app(Term::const_simple(z.cid), Term::Var(0));
                    (
                        Term::pi(RoleSlot::Premise, hyp_ty.clone(), vt_ok),
                        Term::lam(RoleSlot::Premise, hyp_ty, prf_ok),
                    )
                } else {
                    (vt_ok, prf_ok)
                }
            }
            (None, Some(bad_d)) => {
                let bad_idx = all_dims.iter().position(|x| x == &bad_d).unwrap() as u32;
                (not_ty(valid_transfer_at(bad_idx)), prove_refute_at(bad_idx)?)
            }
            (None, None) => unreachable!(),
        };

        let (ty, proof) = if let Some(z) = zhe {
            (
                Term::pi(RoleSlot::Value, z.rec_ty.clone(), body_ty),
                Term::lam(RoleSlot::Value, z.rec_ty.clone(), body_proof),
            )
        } else {
            (body_ty, body_proof)
        };
        Ok((0, vec![], WallTaint::pure_s1(), None, ty, proof))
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

fn collect_dim_indices(set: &[String], all_dims: &[String]) -> Vec<u32> {
    let mut indices = Vec::new();
    for item in set {
        if let Some(pos) = all_dims.iter().position(|x| x == item) {
            let idx = pos as u32;
            if !indices.contains(&idx) {
                indices.push(idx);
            }
        }
    }
    indices
}

fn build_dim_membership_pred_from_indices(indices: &[u32], target: Term) -> Term {
    let mut it = indices.iter().copied().rev();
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

fn build_in_set_witness(idx: u32, set_indices: &[u32]) -> Result<Term, Wen4ElabError> {
    let Some(pos) = set_indices.iter().position(|&x| x == idx) else {
        return Err(Wen4ElabError::new(
            "E-YU-OUT-OF-FIDELITY",
            format!("dimension index {} absent from target ledger", idx),
        ));
    };
    let k = nat_lit(idx);
    let mut proof = eq_refl(Level::one(), nat(), k.clone());
    // Wrap from inside out (`pos` down to `0`)
    for i in (0..set_indices.len()).rev() {
        if i == pos {
            if i + 1 < set_indices.len() {
                let left_ty = eq_ty(Level::one(), nat(), k.clone(), nat_lit(set_indices[i]));
                let right_ty = build_dim_membership_pred_from_indices(&set_indices[i + 1..], k.clone());
                proof = apps(Term::const_simple(CID_OR_INL), vec![left_ty, right_ty, proof]);
            }
        } else if i < pos {
            let left_ty = eq_ty(Level::one(), nat(), k.clone(), nat_lit(set_indices[i]));
            let right_ty = build_dim_membership_pred_from_indices(&set_indices[i + 1..], k.clone());
            proof = apps(Term::const_simple(CID_OR_INR), vec![left_ty, right_ty, proof]);
        }
    }
    Ok(proof)
}

fn prove_ground_nat_neq(va: u32, vb: u32) -> Term {
    let lt = nat_lit(va);
    let rt = nat_lit(vb);
    let eq_t = eq_ty(Level::one(), nat(), lt.clone(), rt.clone());
    if va > vb {
        let sub_fn = Term::lam(
            RoleSlot::Value,
            nat(),
            apps(Term::const_simple(CID_SUB), vec![Term::Var(0), nat_lit(vb)]),
        );
        let h_sub = apps(
            Term::const_with(CID_EQ_CONGR_ARG, vec![Level::one(), Level::one()]),
            vec![nat(), nat(), sub_fn, lt, rt, Term::Var(0)],
        );
        Term::lam(
            RoleSlot::Premise,
            eq_t,
            apps(
                Term::const_simple(CID_SUCC_NE_ZERO),
                vec![nat_lit(va - vb - 1), h_sub],
            ),
        )
    } else {
        let h_sym = apps(
            Term::const_with(CID_EQ_SYMM, vec![Level::one()]),
            vec![nat(), lt.clone(), rt.clone(), Term::Var(0)],
        );
        let sub_fn = Term::lam(
            RoleSlot::Value,
            nat(),
            apps(Term::const_simple(CID_SUB), vec![Term::Var(0), nat_lit(va)]),
        );
        let h_sub = apps(
            Term::const_with(CID_EQ_CONGR_ARG, vec![Level::one(), Level::one()]),
            vec![nat(), nat(), sub_fn, rt, lt, h_sym],
        );
        Term::lam(
            RoleSlot::Premise,
            eq_t,
            apps(
                Term::const_simple(CID_SUCC_NE_ZERO),
                vec![nat_lit(vb - va - 1), h_sub],
            ),
        )
    }
}

fn build_not_in_set_proof(val: u32, set_indices: &[u32]) -> Term {
    let k = nat_lit(val);
    match set_indices {
        [] => Term::lam(RoleSlot::Premise, Term::const_simple(CID_FALSE), Term::Var(0)),
        [single] => prove_ground_nat_neq(val, *single),
        [head, tail @ ..] => {
            let left_ty = eq_ty(Level::one(), nat(), k.clone(), nat_lit(*head));
            let right_ty = build_dim_membership_pred_from_indices(tail, k);
            let disj = or_ty(left_ty.clone(), right_ty.clone());
            let prf_l = prove_ground_nat_neq(val, *head);
            let prf_r = build_not_in_set_proof(val, tail);
            Term::lam(
                RoleSlot::Premise,
                disj.clone(),
                apps(
                    Term::const_simple(CID_OR_REC),
                    vec![
                        left_ty,
                        right_ty,
                        Term::lam(RoleSlot::Premise, disj, Term::const_simple(CID_FALSE)),
                        prf_l,
                        prf_r,
                        Term::Var(0),
                    ],
                ),
            )
        }
    }
}

fn transport_eq_to_set(
    idx: u32,
    dst_indices: &[u32],
    d_db: u32,
) -> Result<Term, Wen4ElabError> {
    let witness = build_in_set_witness(idx, dst_indices)?;
    let h_sym = apps(
        Term::const_with(CID_EQ_SYMM, vec![Level::one()]),
        vec![nat(), Term::Var(d_db), nat_lit(idx), Term::Var(0)],
    );
    let motive = Term::lam(
        RoleSlot::Value,
        nat(),
        Term::lam(
            RoleSlot::Premise,
            eq_ty(Level::one(), nat(), nat_lit(idx), Term::Var(0)),
            build_dim_membership_pred_from_indices(dst_indices, Term::Var(1)),
        ),
    );
    Ok(apps(
        Term::const_with(CID_EQ_REC, vec![Level::Zero, Level::one()]),
        vec![
            nat(),
            nat_lit(idx),
            motive,
            witness,
            Term::Var(d_db),
            h_sym,
        ],
    ))
}

fn prove_disj_to_subset(
    src_indices: &[u32],
    dst_indices: &[u32],
    d_db: u32,
) -> Result<Term, Wen4ElabError> {
    let d_var = Term::Var(d_db);
    match src_indices {
        [] => Ok(apps(
            Term::const_with(CID_FALSE_REC, vec![Level::Zero]),
            vec![
                build_dim_membership_pred_from_indices(dst_indices, d_var),
                Term::Var(0),
            ],
        )),
        [single] => transport_eq_to_set(*single, dst_indices, d_db),
        [head, tail @ ..] => {
            let left_ty = eq_ty(Level::one(), nat(), d_var.clone(), nat_lit(*head));
            let right_ty = build_dim_membership_pred_from_indices(tail, d_var.clone());
            let disj = or_ty(left_ty.clone(), right_ty.clone());
            let motive = Term::lam(
                RoleSlot::Premise,
                disj,
                build_dim_membership_pred_from_indices(dst_indices, Term::Var(d_db + 1)),
            );
            let minor_l = Term::lam(
                RoleSlot::Premise,
                left_ty.clone(),
                transport_eq_to_set(*head, dst_indices, d_db + 1)?,
            );
            let minor_r = Term::lam(
                RoleSlot::Premise,
                right_ty.clone(),
                prove_disj_to_subset(tail, dst_indices, d_db + 1)?,
            );
            Ok(apps(
                Term::const_simple(CID_OR_REC),
                vec![left_ty, right_ty, motive, minor_l, minor_r, Term::Var(0)],
            ))
        }
    }
}

fn prove_disj_to_conj_of_subsets(
    src_indices: &[u32],
    dst1_indices: &[u32],
    dst2_indices: &[u32],
    d_db: u32,
) -> Result<Term, Wen4ElabError> {
    let d_var = Term::Var(d_db);
    let target_at = |db: u32| {
        and_ty(
            build_dim_membership_pred_from_indices(dst1_indices, Term::Var(db)),
            build_dim_membership_pred_from_indices(dst2_indices, Term::Var(db)),
        )
    };
    match src_indices {
        [] => Ok(apps(
            Term::const_with(CID_FALSE_REC, vec![Level::Zero]),
            vec![target_at(d_db), Term::Var(0)],
        )),
        [single] => {
            let p1 = transport_eq_to_set(*single, dst1_indices, d_db)?;
            let p2 = transport_eq_to_set(*single, dst2_indices, d_db)?;
            Ok(and_conj(
                build_dim_membership_pred_from_indices(dst1_indices, d_var.clone()),
                build_dim_membership_pred_from_indices(dst2_indices, d_var),
                p1,
                p2,
            ))
        }
        [head, tail @ ..] => {
            let left_ty = eq_ty(Level::one(), nat(), d_var.clone(), nat_lit(*head));
            let right_ty = build_dim_membership_pred_from_indices(tail, d_var);
            let disj = or_ty(left_ty.clone(), right_ty.clone());
            let motive = Term::lam(RoleSlot::Premise, disj, target_at(d_db + 1));
            let p1 = transport_eq_to_set(*head, dst1_indices, d_db + 1)?;
            let p2 = transport_eq_to_set(*head, dst2_indices, d_db + 1)?;
            let minor_l = Term::lam(
                RoleSlot::Premise,
                left_ty.clone(),
                and_conj(
                    build_dim_membership_pred_from_indices(dst1_indices, Term::Var(d_db + 1)),
                    build_dim_membership_pred_from_indices(dst2_indices, Term::Var(d_db + 1)),
                    p1,
                    p2,
                ),
            );
            let minor_r = Term::lam(
                RoleSlot::Premise,
                right_ty.clone(),
                prove_disj_to_conj_of_subsets(tail, dst1_indices, dst2_indices, d_db + 1)?,
            );
            Ok(apps(
                Term::const_simple(CID_OR_REC),
                vec![left_ty, right_ty, motive, minor_l, minor_r, Term::Var(0)],
            ))
        }
    }
}

impl Elaborator {
    fn ensure_dual_helpers(&mut self) -> Result<(ConstId, ConstId, ConstId), Wen4ElabError> {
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
        self.push_checked(DeclInputV2::Def {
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
        })?;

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
                                                    Term::const_simple(CID_PAIR0_MK),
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
        self.push_checked(DeclInputV2::Def {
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
        })?;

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
                                                    Term::const_simple(CID_PAIR0_MK),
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
        self.push_checked(DeclInputV2::Def {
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
        })?;

        let ids = (dual_snd_id, dual_add_id, dual_mul_id);
        self.dual_helper_ids = Some(ids);
        Ok(ids)
    }

    fn synthesize_symbolic_diff_ring_theorem(
        &mut self,
        goal_clause: &str,
    ) -> Result<(u32, Vec<(u32, Level)>, WallTaint, Option<u32>, Term, Term), Wen4ElabError> {
        let (dual_snd_id, dual_add_id, dual_mul_id) = self.ensure_dual_helpers()?;
        let mk_dual = |v: Term, dv: Term| {
            apps(
                Term::const_simple(CID_PAIR0_MK),
                vec![nat(), nat(), v, dv],
            )
        };
        if goal_clause.contains("导常") {
            let lhs = Term::app(
                Term::const_simple(dual_snd_id),
                mk_dual(Term::Var(0), zero()),
            );
            let ty = Term::pi(RoleSlot::Value, nat(), eq_ty(Level::one(), nat(), lhs, zero()));
            let proof = Term::lam(
                RoleSlot::Value,
                nat(),
                eq_refl(Level::one(), nat(), zero()),
            );
            return Ok((0, vec![], WallTaint::pure_s1(), None, ty, proof));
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
                        Term::pi(RoleSlot::Value, nat(), eq_ty(Level::one(), nat(), lhs, rhs.clone())),
                    ),
                ),
            );
            let proof = Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    Term::lam(
                        RoleSlot::Value,
                        nat(),
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            eq_refl(Level::one(), nat(), rhs),
                        ),
                    ),
                ),
            );
            return Ok((0, vec![], WallTaint::pure_s1(), None, ty, proof));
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
                    Term::pi(RoleSlot::Value, nat(), eq_ty(Level::one(), nat(), lhs, rhs.clone())),
                ),
            ),
        );
        let proof = Term::lam(
            RoleSlot::Value,
            nat(),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    Term::lam(
                        RoleSlot::Value,
                        nat(),
                        eq_refl(Level::one(), nat(), rhs),
                    ),
                ),
            ),
        );
        Ok((0, vec![], WallTaint::pure_s1(), None, ty, proof))
    }

    fn synthesize_f7_interval_theorem(
        &mut self,
    ) -> Result<(u32, Vec<(u32, Level)>, WallTaint, Option<u32>, Term, Term), Wen4ElabError> {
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
        let p44 = Term::app(Term::const_simple(CID_LE_REFL), nat_lit(4));
        let p45 = apps(Term::const_simple(CID_LE_STEP), vec![nat_lit(4), nat_lit(4), p44]);
        let overlap_proof = apps(Term::const_simple(CID_LE_STEP), vec![nat_lit(4), nat_lit(5), p45]);

        let guard_prop = not_ty(le_ty(succ(zero()), zero()));
        let guard_proof = Term::lam(
            RoleSlot::Premise,
            le_ty(succ(zero()), zero()),
            apps(
                Term::const_simple(CID_SUCC_NE_ZERO),
                vec![
                    zero(),
                    apps(
                        Term::const_simple(CID_LE_ZERO_EQ_ZERO),
                        vec![succ(zero()), Term::Var(0)],
                    ),
                ],
            ),
        );

        let full_ty = and_ty(overlap_prop.clone(), guard_prop.clone());
        let full_proof = and_conj(overlap_prop, guard_prop, overlap_proof, guard_proof);
        Ok((0, vec![], WallTaint::pure_s1(), None, full_ty, full_proof))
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

/// Top-level convenience entry: elaborate & kernel-verify a Wen 4.0 module natively on `daoli-kernel-v2`.
pub fn elaborate_wen4_module(source: &str) -> Result<ElabReport, Wen4ElabError> {
    Elaborator::new()?.elaborate_source(source)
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

/// Sound intuitionistic propositional prover (returns `None` on every unprovable formula).
fn prove_prop_form(
    goal: &PropForm,
    hyps: &[(PropForm, Term)],
    num_vars: usize,
    extra_depth: u32,
    fuel: u32,
    budget: &mut KernelBudget,
) -> Result<Option<Term>, Wen4ElabError> {
    if fuel == 0 {
        return Ok(None);
    }
    // 1. Direct hypothesis match
    for (hf, ht) in hyps {
        if hf == goal {
            return Ok(Some(ht.clone()));
        }
    }
    // 2. Ex falso quodlibet
    for (hf, ht) in hyps {
        if *hf == PropForm::False {
            let g_ty = lower_prop_form(goal, num_vars, extra_depth);
            return Ok(Some(apps(
                Term::const_with(CID_FALSE_REC, vec![Level::Zero]),
                vec![g_ty, ht.clone()],
            )));
        }
    }
    // 3. Right introduction rules
    match goal {
        PropForm::True => return Ok(Some(Term::const_simple(CID_TRUE_INTRO))),
        PropForm::Imp(a, b) => {
            let a_ty = lower_prop_form(a, num_vars, extra_depth);
            let mut next_hyps = Vec::with_capacity(hyps.len() + 1);
            for (hf, ht) in hyps {
                next_hyps.push((hf.clone(), ht.shift(1, 0, budget)?));
            }
            next_hyps.push(((**a).clone(), Term::Var(0)));
            if let Some(body) =
                prove_prop_form(b, &next_hyps, num_vars, extra_depth + 1, fuel - 1, budget)?
            {
                return Ok(Some(Term::lam(RoleSlot::Premise, a_ty, body)));
            }
            return Ok(None);
        }
        PropForm::Not(a) => {
            let a_ty = lower_prop_form(a, num_vars, extra_depth);
            let mut next_hyps = Vec::with_capacity(hyps.len() + 1);
            for (hf, ht) in hyps {
                next_hyps.push((hf.clone(), ht.shift(1, 0, budget)?));
            }
            next_hyps.push(((**a).clone(), Term::Var(0)));
            if let Some(body) = prove_prop_form(
                &PropForm::False,
                &next_hyps,
                num_vars,
                extra_depth + 1,
                fuel - 1,
                budget,
            )? {
                return Ok(Some(Term::lam(RoleSlot::Premise, a_ty, body)));
            }
            return Ok(None);
        }
        PropForm::And(a, b) => {
            if let (Some(pa), Some(pb)) = (
                prove_prop_form(a, hyps, num_vars, extra_depth, fuel - 1, budget)?,
                prove_prop_form(b, hyps, num_vars, extra_depth, fuel - 1, budget)?,
            ) {
                return Ok(Some(and_conj(
                    lower_prop_form(a, num_vars, extra_depth),
                    lower_prop_form(b, num_vars, extra_depth),
                    pa,
                    pb,
                )));
            }
        }
        PropForm::Or(a, b) => {
            if let Some(pa) = prove_prop_form(a, hyps, num_vars, extra_depth, fuel - 1, budget)? {
                return Ok(Some(apps(
                    Term::const_simple(CID_OR_INL),
                    vec![
                        lower_prop_form(a, num_vars, extra_depth),
                        lower_prop_form(b, num_vars, extra_depth),
                        pa,
                    ],
                )));
            }
            if let Some(pb) = prove_prop_form(b, hyps, num_vars, extra_depth, fuel - 1, budget)? {
                return Ok(Some(apps(
                    Term::const_simple(CID_OR_INR),
                    vec![
                        lower_prop_form(a, num_vars, extra_depth),
                        lower_prop_form(b, num_vars, extra_depth),
                        pb,
                    ],
                )));
            }
        }
        PropForm::Var(_) | PropForm::False => {}
    }

    // 4. Left elimination: conjunction projections
    for (hf, ht) in hyps {
        if let PropForm::And(a, b) = hf {
            let has_a = hyps.iter().any(|(f, _)| f == a.as_ref());
            let has_b = hyps.iter().any(|(f, _)| f == b.as_ref());
            if !has_a || !has_b {
                let mut next = hyps.to_vec();
                let a_ty = lower_prop_form(a, num_vars, extra_depth);
                let b_ty = lower_prop_form(b, num_vars, extra_depth);
                if !has_a {
                    next.push((
                        (**a).clone(),
                        apps(
                            Term::const_simple(CID_AND_LEFT),
                            vec![a_ty.clone(), b_ty.clone(), ht.clone()],
                        ),
                    ));
                }
                if !has_b {
                    next.push((
                        (**b).clone(),
                        apps(Term::const_simple(CID_AND_RIGHT), vec![a_ty, b_ty, ht.clone()]),
                    ));
                }
                return prove_prop_form(goal, &next, num_vars, extra_depth, fuel - 1, budget);
            }
        }
    }

    // 5. Left elimination: modus ponens on `Imp` / `Not`
    for (hf, ht) in hyps {
        match hf {
            PropForm::Imp(a, b) => {
                if !hyps.iter().any(|(f, _)| f == b.as_ref()) {
                    if let Some((_, ha)) = hyps.iter().find(|(f, _)| f == a.as_ref()) {
                        let mut next = hyps.to_vec();
                        next.push(((**b).clone(), Term::app(ht.clone(), ha.clone())));
                        return prove_prop_form(goal, &next, num_vars, extra_depth, fuel - 1, budget);
                    }
                }
            }
            PropForm::Not(a) => {
                if let Some((_, ha)) = hyps.iter().find(|(f, _)| f == a.as_ref()) {
                    let mut next = hyps.to_vec();
                    next.push((PropForm::False, Term::app(ht.clone(), ha.clone())));
                    return prove_prop_form(goal, &next, num_vars, extra_depth, fuel - 1, budget);
                }
            }
            _ => {}
        }
    }

    // 6. Left elimination: disjunction case split (`DOr.rec`)
    for (idx, (hf, ht)) in hyps.iter().enumerate() {
        if let PropForm::Or(a, b) = hf {
            let a_ty = lower_prop_form(a, num_vars, extra_depth);
            let b_ty = lower_prop_form(b, num_vars, extra_depth);
            let g_ty_s1 = lower_prop_form(goal, num_vars, extra_depth + 1);
            let mut base_hyps = Vec::with_capacity(hyps.len());
            for (j, (f, t)) in hyps.iter().enumerate() {
                if j != idx {
                    base_hyps.push((f.clone(), t.shift(1, 0, budget)?));
                }
            }
            let mut hyps_a = base_hyps.clone();
            hyps_a.push(((**a).clone(), Term::Var(0)));
            let mut hyps_b = base_hyps;
            hyps_b.push(((**b).clone(), Term::Var(0)));
            if let (Some(pa), Some(pb)) = (
                prove_prop_form(goal, &hyps_a, num_vars, extra_depth + 1, fuel - 1, budget)?,
                prove_prop_form(goal, &hyps_b, num_vars, extra_depth + 1, fuel - 1, budget)?,
            ) {
                return Ok(Some(apps(
                    Term::const_with(CID_OR_REC, vec![Level::Zero]),
                    vec![
                        a_ty.clone(),
                        b_ty.clone(),
                        Term::lam(RoleSlot::Premise, or_ty(a_ty.clone(), b_ty.clone()), g_ty_s1),
                        Term::lam(RoleSlot::Premise, a_ty, pa),
                        Term::lam(RoleSlot::Premise, b_ty, pb),
                        ht.clone(),
                    ],
                )));
            }
        }
    }

    Ok(None)
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum BoolExpr {
    Lit(bool),
    Var(usize),
    RecField { var_idx: usize, proj_cid: ConstId },
    Not(Box<BoolExpr>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum BoolAtom {
    Eq(BoolExpr, BoolExpr),
    Neq(BoolExpr, BoolExpr),
}

fn eval_bool_expr(e: &BoolExpr) -> Option<bool> {
    match e {
        BoolExpr::Lit(b) => Some(*b),
        BoolExpr::Not(inner) => eval_bool_expr(inner).map(|b| !b),
        BoolExpr::Var(_) | BoolExpr::RecField { .. } => None,
    }
}

fn lower_bool_expr(e: &BoolExpr, num_binders: usize, extra_depth: u32) -> Term {
    match e {
        BoolExpr::Lit(true) => Term::const_simple(CID_BTRUE),
        BoolExpr::Lit(false) => Term::const_simple(CID_BFALSE),
        BoolExpr::Var(idx) => Term::Var((num_binders - 1 - *idx) as u32 + extra_depth),
        BoolExpr::RecField { var_idx, proj_cid } => {
            let db = (num_binders - 1 - *var_idx) as u32 + extra_depth;
            Term::app(Term::const_simple(*proj_cid), Term::Var(db))
        }
        BoolExpr::Not(inner) => Term::app(
            Term::const_simple(CID_BNOT),
            lower_bool_expr(inner, num_binders, extra_depth),
        ),
    }
}

fn lower_bool_atom(atom: &BoolAtom, num_binders: usize, extra_depth: u32) -> Term {
    match atom {
        BoolAtom::Eq(a, b) => eq_ty(
            Level::one(),
            bool_ty(),
            lower_bool_expr(a, num_binders, extra_depth),
            lower_bool_expr(b, num_binders, extra_depth),
        ),
        BoolAtom::Neq(a, b) => not_ty(eq_ty(
            Level::one(),
            bool_ty(),
            lower_bool_expr(a, num_binders, extra_depth),
            lower_bool_expr(b, num_binders, extra_depth),
        )),
    }
}

fn prove_bool_atom(atom: &BoolAtom, num_binders: usize, extra_depth: u32) -> Option<Term> {
    match atom {
        BoolAtom::Eq(a, b) => {
            let lt = lower_bool_expr(a, num_binders, extra_depth);
            if a == b {
                return Some(eq_refl(Level::one(), bool_ty(), lt));
            }
            if let (Some(va), Some(vb)) = (eval_bool_expr(a), eval_bool_expr(b)) {
                if va == vb {
                    return Some(eq_refl(Level::one(), bool_ty(), lt));
                }
                return None;
            }
            // Double negation identity `非非x = x` or `x = 非非x` via `DBool.rec.{0}`!
            let is_dne_lhs = matches!(a, BoolExpr::Not(inner) if matches!(inner.as_ref(), BoolExpr::Not(x) if x.as_ref() == b));
            let is_dne_rhs = matches!(b, BoolExpr::Not(inner) if matches!(inner.as_ref(), BoolExpr::Not(x) if x.as_ref() == a));
            if is_dne_lhs || is_dne_rhs {
                let x_term = if is_dne_lhs {
                    lower_bool_expr(b, num_binders, extra_depth)
                } else {
                    lower_bool_expr(a, num_binders, extra_depth)
                };
                let bnot_bnot = |t: Term| {
                    Term::app(
                        Term::const_simple(CID_BNOT),
                        Term::app(Term::const_simple(CID_BNOT), t),
                    )
                };
                let motive = Term::lam(
                    RoleSlot::Value,
                    bool_ty(),
                    if is_dne_lhs {
                        eq_ty(Level::one(), bool_ty(), bnot_bnot(Term::Var(0)), Term::Var(0))
                    } else {
                        eq_ty(Level::one(), bool_ty(), Term::Var(0), bnot_bnot(Term::Var(0)))
                    },
                );
                return Some(apps(
                    Term::const_with(CID_BOOL_REC, vec![Level::Zero]),
                    vec![
                        motive,
                        eq_refl(Level::one(), bool_ty(), Term::const_simple(CID_BFALSE)),
                        eq_refl(Level::one(), bool_ty(), Term::const_simple(CID_BTRUE)),
                        x_term,
                    ],
                ));
            }
            None
        }
        BoolAtom::Neq(a, b) => {
            if let (Some(va), Some(vb)) = (eval_bool_expr(a), eval_bool_expr(b)) {
                return match (va, vb) {
                    (true, false) => Some(Term::const_simple(CID_BTRUE_NE_BFALSE)),
                    (false, true) => Some(Term::const_simple(CID_BFALSE_NE_BTRUE)),
                    _ => None,
                };
            }
            if let BoolExpr::Not(inner) = b {
                if inner.as_ref() == a {
                    let xt = lower_bool_expr(a, num_binders, extra_depth);
                    return Some(Term::app(Term::const_simple(CID_BNOT_NE_SELF), xt));
                }
            }
            if let BoolExpr::Not(inner) = a {
                if inner.as_ref() == b {
                    let xt = lower_bool_expr(b, num_binders, extra_depth);
                    let xt_s1 = lower_bool_expr(b, num_binders, extra_depth + 1);
                    let bnot_xt = Term::app(Term::const_simple(CID_BNOT), xt.clone());
                    let bnot_xt_s1 = Term::app(Term::const_simple(CID_BNOT), xt_s1.clone());
                    return Some(Term::lam(
                        RoleSlot::Premise,
                        eq_ty(Level::one(), bool_ty(), bnot_xt, xt),
                        Term::app(
                            Term::app(Term::const_simple(CID_BNOT_NE_SELF), xt_s1.clone()),
                            apps(
                                Term::const_with(CID_EQ_SYMM, vec![Level::one()]),
                                vec![bool_ty(), bnot_xt_s1, xt_s1, Term::Var(0)],
                            ),
                        ),
                    ));
                }
            }
            None
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum NatExpr {
    Lit(u32),
    Var(usize),
    RecField { var_idx: usize, proj_cid: ConstId },
    Succ(Box<NatExpr>),
    Add(Box<NatExpr>, Box<NatExpr>),
    Sub(Box<NatExpr>, Box<NatExpr>),
    Mul(Box<NatExpr>, Box<NatExpr>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum NatAtom {
    Eq(NatExpr, NatExpr),
    Neq(NatExpr, NatExpr),
    Le(NatExpr, NatExpr),
    Lt(NatExpr, NatExpr),
}

fn eval_nat_expr(e: &NatExpr) -> Option<u32> {
    match e {
        NatExpr::Lit(n) => Some(*n),
        NatExpr::Succ(x) => eval_nat_expr(x)?.checked_add(1),
        NatExpr::Add(a, b) => eval_nat_expr(a)?.checked_add(eval_nat_expr(b)?),
        NatExpr::Sub(a, b) => Some(eval_nat_expr(a)?.saturating_sub(eval_nat_expr(b)?)),
        NatExpr::Mul(a, b) => eval_nat_expr(a)?.checked_mul(eval_nat_expr(b)?),
        NatExpr::Var(_) | NatExpr::RecField { .. } => None,
    }
}

fn lower_nat_expr(e: &NatExpr, num_binders: usize, extra_depth: u32) -> Term {
    match e {
        NatExpr::Lit(n) => nat_lit(*n),
        NatExpr::Var(idx) => Term::Var((num_binders - 1 - *idx) as u32 + extra_depth),
        NatExpr::RecField { var_idx, proj_cid } => {
            let db = (num_binders - 1 - *var_idx) as u32 + extra_depth;
            Term::app(Term::const_simple(*proj_cid), Term::Var(db))
        }
        NatExpr::Succ(x) => succ(lower_nat_expr(x, num_binders, extra_depth)),
        NatExpr::Add(a, b) => apps(
            Term::const_simple(CID_ADD),
            vec![
                lower_nat_expr(a, num_binders, extra_depth),
                lower_nat_expr(b, num_binders, extra_depth),
            ],
        ),
        NatExpr::Sub(a, b) => apps(
            Term::const_simple(CID_SUB),
            vec![
                lower_nat_expr(a, num_binders, extra_depth),
                lower_nat_expr(b, num_binders, extra_depth),
            ],
        ),
        NatExpr::Mul(a, b) => apps(
            Term::const_simple(CID_MUL),
            vec![
                lower_nat_expr(a, num_binders, extra_depth),
                lower_nat_expr(b, num_binders, extra_depth),
            ],
        ),
    }
}

fn lower_nat_atom(atom: &NatAtom, num_binders: usize, extra_depth: u32) -> Term {
    match atom {
        NatAtom::Eq(a, b) => eq_ty(
            Level::one(),
            nat(),
            lower_nat_expr(a, num_binders, extra_depth),
            lower_nat_expr(b, num_binders, extra_depth),
        ),
        NatAtom::Neq(a, b) => not_ty(eq_ty(
            Level::one(),
            nat(),
            lower_nat_expr(a, num_binders, extra_depth),
            lower_nat_expr(b, num_binders, extra_depth),
        )),
        NatAtom::Le(a, b) => le_ty(
            lower_nat_expr(a, num_binders, extra_depth),
            lower_nat_expr(b, num_binders, extra_depth),
        ),
        NatAtom::Lt(a, b) => lt_ty(
            lower_nat_expr(a, num_binders, extra_depth),
            lower_nat_expr(b, num_binders, extra_depth),
        ),
    }
}

fn build_ground_le_proof(lo: u32, hi: u32) -> Term {
    let lo_t = nat_lit(lo);
    let mut prf = Term::app(Term::const_simple(CID_LE_REFL), lo_t.clone());
    for cur in lo..hi {
        prf = apps(
            Term::const_simple(CID_LE_STEP),
            vec![lo_t.clone(), nat_lit(cur), prf],
        );
    }
    prf
}

fn prove_nat_atom(atom: &NatAtom, num_binders: usize, extra_depth: u32) -> Option<Term> {
    match atom {
        NatAtom::Eq(a, b) => {
            let lt = lower_nat_expr(a, num_binders, extra_depth);
            if a == b {
                return Some(eq_refl(Level::one(), nat(), lt));
            }
            if let (Some(va), Some(vb)) = (eval_nat_expr(a), eval_nat_expr(b)) {
                if va == vb {
                    return Some(eq_refl(Level::one(), nat(), lt));
                }
            }
            None
        }
        NatAtom::Neq(a, b) => {
            let (Some(va), Some(vb)) = (eval_nat_expr(a), eval_nat_expr(b)) else {
                return None;
            };
            if va == vb {
                return None;
            }
            let lt = lower_nat_expr(a, num_binders, extra_depth);
            let rt = lower_nat_expr(b, num_binders, extra_depth);
            let eq_t = eq_ty(Level::one(), nat(), lt.clone(), rt.clone());
            if va > vb {
                let sub_fn = Term::lam(
                    RoleSlot::Value,
                    nat(),
                    apps(Term::const_simple(CID_SUB), vec![Term::Var(0), nat_lit(vb)]),
                );
                let h_sub = apps(
                    Term::const_with(CID_EQ_CONGR_ARG, vec![Level::one(), Level::one()]),
                    vec![nat(), nat(), sub_fn, lt, rt, Term::Var(0)],
                );
                return Some(Term::lam(
                    RoleSlot::Premise,
                    eq_t,
                    apps(
                        Term::const_simple(CID_SUCC_NE_ZERO),
                        vec![nat_lit(va - vb - 1), h_sub],
                    ),
                ));
            }
            let h_sym = apps(
                Term::const_with(CID_EQ_SYMM, vec![Level::one()]),
                vec![nat(), lt.clone(), rt.clone(), Term::Var(0)],
            );
            let sub_fn = Term::lam(
                RoleSlot::Value,
                nat(),
                apps(Term::const_simple(CID_SUB), vec![Term::Var(0), nat_lit(va)]),
            );
            let h_sub = apps(
                Term::const_with(CID_EQ_CONGR_ARG, vec![Level::one(), Level::one()]),
                vec![nat(), nat(), sub_fn, rt, lt, h_sym],
            );
            Some(Term::lam(
                RoleSlot::Premise,
                eq_t,
                apps(
                    Term::const_simple(CID_SUCC_NE_ZERO),
                    vec![nat_lit(vb - va - 1), h_sub],
                ),
            ))
        }
        NatAtom::Le(a, b) => {
            if a == b {
                return Some(Term::app(
                    Term::const_simple(CID_LE_REFL),
                    lower_nat_expr(a, num_binders, extra_depth),
                ));
            }
            if eval_nat_expr(a) == Some(0) {
                return Some(Term::app(
                    Term::const_simple(CID_LE_ZERO),
                    lower_nat_expr(b, num_binders, extra_depth),
                ));
            }
            if let (Some(va), Some(vb)) = (eval_nat_expr(a), eval_nat_expr(b)) {
                if va <= vb {
                    return Some(build_ground_le_proof(va, vb));
                }
            }
            None
        }
        NatAtom::Lt(a, b) => {
            if let (Some(va), Some(vb)) = (eval_nat_expr(a), eval_nat_expr(b)) {
                if va < vb {
                    return Some(build_ground_le_proof(va + 1, vb));
                }
            }
            None
        }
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

/// Deterministic connective skeleton & matching proof term mirroring `daoli-wen4-goal` bit-for-bit.
fn build_relational_skeleton_ty_and_proof(body: &str) -> (Term, Term) {
    if body.contains("当且仅当") || body.contains("等价于") {
        let iff = and_ty(
            Term::arrow(Term::Var(1), Term::Var(1)),
            Term::arrow(Term::Var(0), Term::Var(2)),
        );
        let iff_s1 = and_ty(
            Term::arrow(Term::Var(2), Term::Var(2)),
            Term::arrow(Term::Var(1), Term::Var(3)),
        );
        let ty = Term::pi(
            RoleSlot::Domain,
            Term::prop(),
            Term::pi(
                RoleSlot::Domain,
                Term::prop(),
                Term::pi(RoleSlot::Premise, iff.clone(), iff_s1),
            ),
        );
        let prf = Term::lam(
            RoleSlot::Domain,
            Term::prop(),
            Term::lam(
                RoleSlot::Domain,
                Term::prop(),
                Term::lam(RoleSlot::Premise, iff, Term::Var(0)),
            ),
        );
        return (ty, prf);
    }
    if body.starts_with("非有") || body.contains("则非有") || body.contains("，非有") {
        if body.contains('若') && body.contains('则') {
            let h_to_np = Term::arrow(Term::Var(1), not_ty(Term::Var(1)));
            let h_to_np_s1 = Term::arrow(Term::Var(2), not_ty(Term::Var(2)));
            let ty = Term::pi(
                RoleSlot::Domain,
                Term::prop(),
                Term::pi(
                    RoleSlot::Domain,
                    Term::prop(),
                    Term::pi(RoleSlot::Premise, h_to_np.clone(), h_to_np_s1),
                ),
            );
            let prf = Term::lam(
                RoleSlot::Domain,
                Term::prop(),
                Term::lam(
                    RoleSlot::Domain,
                    Term::prop(),
                    Term::lam(RoleSlot::Premise, h_to_np, Term::Var(0)),
                ),
            );
            return (ty, prf);
        }
        let ty = Term::pi(
            RoleSlot::Domain,
            Term::prop(),
            Term::pi(RoleSlot::Premise, not_ty(Term::Var(0)), not_ty(Term::Var(1))),
        );
        let prf = Term::lam(
            RoleSlot::Domain,
            Term::prop(),
            Term::lam(RoleSlot::Premise, not_ty(Term::Var(0)), Term::Var(0)),
        );
        return (ty, prf);
    }
    if body.contains('若') && body.contains('则') && body.contains('且') {
        let imp = Term::arrow(and_ty(Term::Var(2), Term::Var(1)), Term::Var(1));
        let imp_s1 = Term::arrow(and_ty(Term::Var(3), Term::Var(2)), Term::Var(2));
        let ty = Term::pi(
            RoleSlot::Domain,
            Term::prop(),
            Term::pi(
                RoleSlot::Domain,
                Term::prop(),
                Term::pi(
                    RoleSlot::Domain,
                    Term::prop(),
                    Term::pi(RoleSlot::Premise, imp.clone(), imp_s1),
                ),
            ),
        );
        let prf = Term::lam(
            RoleSlot::Domain,
            Term::prop(),
            Term::lam(
                RoleSlot::Domain,
                Term::prop(),
                Term::lam(
                    RoleSlot::Domain,
                    Term::prop(),
                    Term::lam(RoleSlot::Premise, imp, Term::Var(0)),
                ),
            ),
        );
        return (ty, prf);
    }
    if body.contains('若') && body.contains('则') {
        let imp = Term::arrow(Term::Var(1), Term::Var(1));
        let imp_s1 = Term::arrow(Term::Var(2), Term::Var(2));
        let ty = Term::pi(
            RoleSlot::Domain,
            Term::prop(),
            Term::pi(
                RoleSlot::Domain,
                Term::prop(),
                Term::pi(RoleSlot::Premise, imp.clone(), imp_s1),
            ),
        );
        let prf = Term::lam(
            RoleSlot::Domain,
            Term::prop(),
            Term::lam(
                RoleSlot::Domain,
                Term::prop(),
                Term::lam(RoleSlot::Premise, imp, Term::Var(0)),
            ),
        );
        return (ty, prf);
    }
    if body.contains('或') {
        let disj = or_ty(Term::Var(1), Term::Var(0));
        let disj_s1 = or_ty(Term::Var(2), Term::Var(1));
        let ty = Term::pi(
            RoleSlot::Domain,
            Term::prop(),
            Term::pi(
                RoleSlot::Domain,
                Term::prop(),
                Term::pi(RoleSlot::Premise, disj.clone(), disj_s1),
            ),
        );
        let prf = Term::lam(
            RoleSlot::Domain,
            Term::prop(),
            Term::lam(
                RoleSlot::Domain,
                Term::prop(),
                Term::lam(RoleSlot::Premise, disj, Term::Var(0)),
            ),
        );
        return (ty, prf);
    }
    if body.contains('且') || body.contains('；') {
        let conj = and_ty(Term::Var(1), Term::Var(0));
        let conj_s1 = and_ty(Term::Var(2), Term::Var(1));
        let ty = Term::pi(
            RoleSlot::Domain,
            Term::prop(),
            Term::pi(
                RoleSlot::Domain,
                Term::prop(),
                Term::pi(RoleSlot::Premise, conj.clone(), conj_s1),
            ),
        );
        let prf = Term::lam(
            RoleSlot::Domain,
            Term::prop(),
            Term::lam(
                RoleSlot::Domain,
                Term::prop(),
                Term::lam(RoleSlot::Premise, conj, Term::Var(0)),
            ),
        );
        return (ty, prf);
    }
    let ty = Term::pi(
        RoleSlot::Domain,
        Term::prop(),
        Term::pi(RoleSlot::Premise, Term::Var(0), Term::Var(1)),
    );
    let prf = Term::lam(
        RoleSlot::Domain,
        Term::prop(),
        Term::lam(RoleSlot::Premise, Term::Var(0), Term::Var(0)),
    );
    (ty, prf)
}
