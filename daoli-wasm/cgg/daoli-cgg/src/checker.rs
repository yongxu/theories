//! Stratified 4-axis order, fiber, taint, loss, provenance, obligation-ledger,
//! and dual-firewall checker (`CGG v2`).

use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use crate::ir::{
    ALL_OBLIGATIONS, BlindnessObligation, CGGExpr, CheckReport, Diagnostic, FiberKind, LossTag,
    ProjectionStage, Provenance, Stratum, Taint, MAX_AST_DEPTH,
};

struct State {
    obligations: BTreeSet<&'static str>,
    blindness: Vec<BlindnessObligation>,
    errors: Vec<Diagnostic>,
}

impl State {
    fn add_obl(&mut self, obl: &'static str) {
        self.obligations.insert(obl);
    }

    fn ordered_obligations(&self) -> Vec<String> {
        let mut out = Vec::new();
        for &obl in &ALL_OBLIGATIONS {
            if self.obligations.contains(obl) {
                out.push(String::from(obl));
            }
        }
        out
    }
}

struct EvalResult {
    order_level: u32,
    taint: Taint,
    loss: LossTag,
    fiber: FiberKind,
    stage: ProjectionStage,
    reentry_write_access: bool,
    source_dynamics: Option<String>,
}

impl EvalResult {
    fn join2(self, other: Self) -> Self {
        Self {
            order_level: self.order_level.max(other.order_level),
            taint: self.taint.join(&other.taint),
            loss: self.loss.join(other.loss),
            fiber: self.fiber.join(other.fiber),
            stage: self.stage.join(other.stage),
            reentry_write_access: self.reentry_write_access && other.reentry_write_access,
            source_dynamics: self.source_dynamics.or(other.source_dynamics),
        }
    }
}

fn has_declared_quotient(expr: &CGGExpr) -> bool {
    match expr {
        CGGExpr::ClassPack(..)
        | CGGExpr::ContPack { .. }
        | CGGExpr::QuotPack { .. }
        | CGGExpr::WitnessTag { .. } => true,
        CGGExpr::AtCtx { inner, .. }
        | CGGExpr::FiberCast { inner, .. }
        | CGGExpr::Monitor { inner, .. } => has_declared_quotient(inner),
        _ => false,
    }
}

fn contains_frozen_symbol(expr: &CGGExpr) -> bool {
    match expr {
        CGGExpr::FrozenSymbol { .. } => true,
        CGGExpr::AtCtx { inner, .. }
        | CGGExpr::FiberCast { inner, .. }
        | CGGExpr::FreshRead { inner, .. }
        | CGGExpr::StaleRead { inner, .. }
        | CGGExpr::WitnessTag { inner, .. } => contains_frozen_symbol(inner),
        _ => false,
    }
}

fn contains_stale_read(expr: &CGGExpr) -> bool {
    match expr {
        CGGExpr::StaleRead { .. } => true,
        CGGExpr::AtCtx { inner, .. }
        | CGGExpr::FiberCast { inner, .. }
        | CGGExpr::WitnessTag { inner, .. } => contains_stale_read(inner),
        _ => false,
    }
}

fn check_rec(expr: &CGGExpr, depth: usize, st: &mut State) -> EvalResult {
    if depth > MAX_AST_DEPTH {
        st.errors.push(Diagnostic::err("E-CGG-LIMIT", "AST depth exceeds MAX_AST_DEPTH"));
        return EvalResult {
            order_level: 0,
            taint: Taint::clean_s1(),
            loss: LossTag::Exact,
            fiber: FiberKind::BoolAnd,
            stage: ProjectionStage::Stage1Unitary,
            reentry_write_access: true,
            source_dynamics: None,
        };
    }

    match expr {
        CGGExpr::Var(name) => EvalResult {
            order_level: 0,
            taint: Taint::clean_s1(),
            loss: LossTag::Exact,
            fiber: FiberKind::BoolAnd,
            stage: ProjectionStage::Stage1Unitary,
            reentry_write_access: true,
            source_dynamics: Some(name.clone()),
        },
        CGGExpr::Root { name, taint } => {
            if taint.stratum == Stratum::U {
                st.add_obl("OBL_FIREWALL2_NO_ENTAILS");
                st.errors.push(Diagnostic::err(
                    "E-CGG-FW2-TAINT",
                    format!("Reading [U] taint cannot enter logical expression `{name}`"),
                ));
            } else if taint.stratum == Stratum::S1 && !taint.offers.is_empty() {
                st.add_obl("OBL_FIREWALL2_NO_ENTAILS");
                st.errors.push(Diagnostic::err(
                    "E-CGG-FW2-TAINT",
                    format!("Clean [S1] root `{name}` cannot carry concrete [S3] offers"),
                ));
            } else if taint.stratum == Stratum::S3 || !taint.offers.is_empty() {
                st.add_obl("OBL_FIREWALL2_NO_ENTAILS");
            }
            EvalResult {
                order_level: 0,
                taint: taint.clone(),
                loss: LossTag::Exact,
                fiber: FiberKind::BoolAnd,
                stage: ProjectionStage::Stage1Unitary,
                reentry_write_access: true,
                source_dynamics: Some(name.clone()),
            }
        }
        CGGExpr::Seq(a, b) | CGGExpr::Meet(a, b) => {
            let ra = check_rec(a, depth + 1, st);
            let rb = check_rec(b, depth + 1, st);
            ra.join2(rb)
        }
        CGGExpr::Prod(a, b) => {
            st.add_obl("OBL_CYCLIC_GAIN_DISSIPATIVITY");
            let ra = check_rec(a, depth + 1, st);
            let rb = check_rec(b, depth + 1, st);
            let mut joined = ra.join2(rb);
            joined.stage = joined.stage.join(ProjectionStage::Stage2Subsystem);
            joined
        }
        CGGExpr::Converse(e) => check_rec(e, depth + 1, st),
        CGGExpr::Mutual(e) => {
            st.add_obl("OBL_CYCLIC_GAIN_DISSIPATIVITY");
            check_rec(e, depth + 1, st)
        }
        CGGExpr::Guard { pred, base } | CGGExpr::Restrict { domain: pred, body: base } => {
            let rp = check_rec(pred, depth + 1, st);
            let rb = check_rec(base, depth + 1, st);
            let mut joined = rp.join2(rb);
            joined.stage = joined.stage.join(ProjectionStage::Stage4Conditioning);
            joined
        }
        CGGExpr::DomProj(r) | CGGExpr::CodProj(r) | CGGExpr::Bearer(r) => {
            let mut res = check_rec(r, depth + 1, st);
            res.stage = res.stage.join(ProjectionStage::Stage2Subsystem);
            res
        }
        CGGExpr::RoleApp { role: _, fn_expr, arg } => {
            let rf = check_rec(fn_expr, depth + 1, st);
            let ra = check_rec(arg, depth + 1, st);
            let mut joined = rf.join2(ra);
            joined.stage = joined.stage.join(ProjectionStage::Stage2Subsystem);
            joined
        }
        CGGExpr::ClassPack(eq_rel) => {
            let mut r = check_rec(eq_rel, depth + 1, st);
            st.add_obl("OBL_QUOTIENT_BLINDNESS");
            st.blindness.push(BlindnessObligation {
                kind: String::from("class_equivalence_merge"),
                proj_or_class: String::from("ClassPack"),
                order_level: r.order_level,
            });
            r.loss = LossTag::Coarsened.join(r.loss);
            r.stage = ProjectionStage::Stage5MacroSummary;
            r
        }
        CGGExpr::ContPack { rel, class } => {
            let rr = check_rec(rel, depth + 1, st);
            let rc = check_rec(class, depth + 1, st);
            let mut joined = rr.join2(rc);
            st.add_obl("OBL_QUOTIENT_BLINDNESS");
            st.blindness.push(BlindnessObligation {
                kind: String::from("continuation_relative_to_class"),
                proj_or_class: String::from("ContPack"),
                order_level: joined.order_level,
            });
            joined.loss = LossTag::Coarsened.join(joined.loss);
            joined.stage = ProjectionStage::Stage5MacroSummary;
            joined
        }
        CGGExpr::ClosedPack { rel, pred } => {
            st.add_obl("OBL_CYCLIC_GAIN_DISSIPATIVITY");
            let rr = check_rec(rel, depth + 1, st);
            let rp = check_rec(pred, depth + 1, st);
            let mut joined = rr.join2(rp);
            if joined.taint.stratum == Stratum::S3 || !joined.taint.offers.is_empty() {
                st.add_obl("OBL_FIREWALL2_NO_ENTAILS");
                st.errors.push(Diagnostic::err(
                    "E-CGG-FW2-TAINT",
                    "Firewall 2: [S3] offer cannot enter clean [S1] closed invariant",
                ));
            }
            joined.stage = joined.stage.join(ProjectionStage::Stage4Conditioning);
            joined
        }
        CGGExpr::QuotPack { proj, inner } => {
            let mut r = check_rec(inner, depth + 1, st);
            st.add_obl("OBL_QUOTIENT_BLINDNESS");
            st.blindness.push(BlindnessObligation {
                kind: String::from("coarse_graining_fiber_blindness"),
                proj_or_class: proj.clone(),
                order_level: r.order_level,
            });
            r.order_level += 1;
            r.loss = LossTag::Coarsened.join(r.loss);
            r.stage = ProjectionStage::Stage5MacroSummary;
            r
        }
        CGGExpr::Reify(inner) => {
            st.add_obl("OBL_DIAGONAL_INCOMPLETENESS");
            if contains_frozen_symbol(inner) {
                st.add_obl("OBL_QUOTIENT_BLINDNESS");
                st.errors.push(Diagnostic::err(
                    "E-CGG-SILENT-NOMINALIZATION",
                    "SilentNominalization: cannot reify detached FrozenSymbol as lossless Stage-1 morphism",
                ));
            }
            let mut r = check_rec(inner, depth + 1, st);
            r.order_level += 1;
            r
        }
        CGGExpr::Unfold(inner) => {
            st.add_obl("OBL_DIAGONAL_INCOMPLETENESS");
            let mut r = check_rec(inner, depth + 1, st);
            if r.order_level == 0 {
                st.errors.push(Diagnostic::err(
                    "E-CGG-ILL-TYPED",
                    "Cannot unfold order-0 ground carrier (requires order >= 1 reified object)",
                ));
            }
            r.order_level = r.order_level.saturating_sub(1);
            r
        }
        CGGExpr::MetaLift { transform, body } => {
            st.add_obl("OBL_DIAGONAL_INCOMPLETENESS");
            st.add_obl("OBL_SELF_REFIT_LOCK");
            let rt = check_rec(transform, depth + 1, st);
            let rb = check_rec(body, depth + 1, st);
            let mut joined = rt.join2(rb);
            joined.order_level += 1;
            joined
        }
        CGGExpr::Reach(r) | CGGExpr::Lfp(r) => check_rec(r, depth + 1, st),
        CGGExpr::Gfp(r) => {
            st.add_obl("OBL_CYCLIC_GAIN_DISSIPATIVITY");
            let rr = check_rec(r, depth + 1, st);
            if rr.taint.stratum == Stratum::S3 || !rr.taint.offers.is_empty() {
                st.add_obl("OBL_FIREWALL2_NO_ENTAILS");
                st.errors.push(Diagnostic::err(
                    "E-CGG-FW2-TAINT",
                    "Firewall 2: [S3] offer cannot enter clean [S1] Gfp invariant",
                ));
            }
            rr
        }
        CGGExpr::BoxModal { rel, pred } | CGGExpr::DiaModal { rel, pred } => {
            let rr = check_rec(rel, depth + 1, st);
            let rp = check_rec(pred, depth + 1, st);
            let joined = rr.join2(rp);
            if joined.taint.stratum == Stratum::S3 || !joined.taint.offers.is_empty() {
                st.add_obl("OBL_FIREWALL2_NO_ENTAILS");
                st.errors.push(Diagnostic::err(
                    "E-CGG-FW2-TAINT",
                    "Firewall 2: [S3] offer cannot enter modal Box/Dia logic",
                ));
            }
            joined
        }
        CGGExpr::Redup { mode: _, inner } => check_rec(inner, depth + 1, st),
        CGGExpr::AtCtx { ctx: _, inner } => {
            st.add_obl("OBL_FIREWALL1_NO_ETERNAL");
            let mut r = check_rec(inner, depth + 1, st);
            r.stage = r.stage.join(ProjectionStage::Stage4Conditioning);
            r
        }
        CGGExpr::Monitor { mon, horizon, inner } => {
            let mut r = check_rec(inner, depth + 1, st);
            st.add_obl("OBL_FIREWALL1_NO_ETERNAL");
            st.blindness.push(BlindnessObligation {
                kind: String::from("firewall1_finite_horizon"),
                proj_or_class: format!("{mon}@{horizon}"),
                order_level: r.order_level,
            });
            r.taint = Taint::s2().join(&r.taint);
            r.loss = LossTag::FiniteWindow(*horizon).join(r.loss);
            r.stage = r.stage.join(ProjectionStage::Stage4Conditioning);
            r
        }
        CGGExpr::OfferNode {
            id,
            label,
            has_body,
            has_lean_anchors,
        } => {
            st.add_obl("OBL_FIREWALL2_NO_ENTAILS");
            if *has_body || *has_lean_anchors {
                st.errors.push(Diagnostic::err(
                    "E-CGG-FW2-OFFER-BODY",
                    format!("Firewall 2: Stratum-3 offer `{label}` (#{id}) must be bodyless with zero lean_anchors"),
                ));
            }
            EvalResult {
                order_level: 0,
                taint: Taint::s3_offer(*id),
                loss: LossTag::Exact,
                fiber: FiberKind::BoolAnd,
                stage: ProjectionStage::Stage1Unitary,
                reentry_write_access: true,
                source_dynamics: Some(label.clone()),
            }
        }
        CGGExpr::Forall { var: _, dom, body }
        | CGGExpr::Exists { var: _, dom, body } => {
            let rd = check_rec(dom, depth + 1, st);
            let rb = check_rec(body, depth + 1, st);
            rd.join2(rb)
        }
        CGGExpr::Implies(a, b) => {
            st.add_obl("OBL_FIREWALL2_NO_ENTAILS");
            let ra = check_rec(a, depth + 1, st);
            let rb = check_rec(b, depth + 1, st);
            if ra.taint.stratum != Stratum::S3 && !ra.taint.offers.is_empty() {
                st.errors.push(Diagnostic::err(
                    "E-CGG-FW2-TAINT",
                    "Firewall 2: clean antecedent cannot carry hidden [S3] offers",
                ));
            }
            if ra.taint.stratum == Stratum::S1
                && ra.taint.offers.is_empty()
                && (rb.taint.stratum == Stratum::S3 || !rb.taint.offers.is_empty())
            {
                st.errors.push(Diagnostic::err(
                    "E-CGG-FW2-TAINT",
                    "Firewall 2: parameter-independent [S1] premise cannot entail [S3] offer",
                ));
            }
            ra.join2(rb)
        }
        CGGExpr::Not(inner) => check_rec(inner, depth + 1, st),
        CGGExpr::SelfCompleteClaim { target } => {
            st.add_obl("OBL_DIAGONAL_INCOMPLETENESS");
            st.errors.push(Diagnostic::err(
                "E-CGG-DIAGONAL-SELF",
                format!("Lawvere Diagonal Wall: self-referential completeness claim `{target}` is impossible"),
            ));
            EvalResult {
                order_level: 1,
                taint: Taint::clean_s1(),
                loss: LossTag::Exact,
                fiber: FiberKind::BoolAnd,
                stage: ProjectionStage::Stage1Unitary,
                reentry_write_access: false,
                source_dynamics: Some(target.clone()),
            }
        }
        CGGExpr::EternalCertClaim { mon, horizon } => {
            st.add_obl("OBL_FIREWALL1_NO_ETERNAL");
            st.errors.push(Diagnostic::err(
                "E-CGG-FW1-ETERNAL",
                format!("Firewall 1: finite monitor `{mon}` (T={horizon}) cannot certify eternal premise satisfaction"),
            ));
            EvalResult {
                order_level: 0,
                taint: Taint::s2(),
                loss: LossTag::FiniteWindow(*horizon),
                fiber: FiberKind::NatMax,
                stage: ProjectionStage::Stage4Conditioning,
                reentry_write_access: true,
                source_dynamics: Some(mon.clone()),
            }
        }
        // CGG2 Spec v1.1 (U1..U8) & CGG3 Provenance/Fiber extensions:
        CGGExpr::ClockGate { obs, switch, fail } => {
            st.add_obl("OBL_CYCLIC_GAIN_DISSIPATIVITY");
            st.add_obl("OBL_FIREWALL1_NO_ETERNAL");
            let ro = check_rec(obs, depth + 1, st);
            let rs = check_rec(switch, depth + 1, st);
            let rf = check_rec(fail, depth + 1, st);
            let mut joined = ro.join2(rs).join2(rf);
            if joined.taint.stratum == Stratum::S3 || !joined.taint.offers.is_empty() {
                st.add_obl("OBL_FIREWALL2_NO_ENTAILS");
                st.errors.push(Diagnostic::err(
                    "E-CGG-FW2-TAINT",
                    "Firewall 2: [S3] offer cannot enter ClockGate timing law",
                ));
            }
            joined.fiber = FiberKind::NatMax.join(joined.fiber);
            joined.stage = joined.stage.join(ProjectionStage::Stage3Decoherence);
            joined
        }
        CGGExpr::InfOften(inner) => {
            st.add_obl("OBL_CYCLIC_GAIN_DISSIPATIVITY");
            st.add_obl("OBL_FIREWALL1_NO_ETERNAL");
            let mut r = check_rec(inner, depth + 1, st);
            if r.taint.stratum == Stratum::S3 || !r.taint.offers.is_empty() {
                st.add_obl("OBL_FIREWALL2_NO_ENTAILS");
                st.errors.push(Diagnostic::err(
                    "E-CGG-FW2-TAINT",
                    "Firewall 2: [S3] offer cannot enter InfOften recurrence",
                ));
            }
            r.fiber = FiberKind::NatMax.join(r.fiber);
            r.stage = r.stage.join(ProjectionStage::Stage3Decoherence);
            r
        }
        CGGExpr::CatalyticStride { stride, inner } => {
            st.add_obl("OBL_SELF_REFIT_LOCK");
            st.add_obl("OBL_CYCLIC_GAIN_DISSIPATIVITY");
            if *stride == 0 {
                st.errors.push(Diagnostic::err(
                    "E-CGG-ILL-TYPED",
                    "CatalyticStride requires stride >= 1",
                ));
            }
            let mut r = check_rec(inner, depth + 1, st);
            r.fiber = FiberKind::NatAdd.join(r.fiber);
            r.stage = r.stage.join(ProjectionStage::Stage2Subsystem);
            r
        }
        CGGExpr::FreshRead { ctx: _, inner } => {
            st.add_obl("OBL_SELF_REFIT_LOCK");
            st.add_obl("OBL_FIREWALL1_NO_ETERNAL");
            let mut r = check_rec(inner, depth + 1, st);
            r.fiber = FiberKind::NatMax.join(r.fiber);
            r.stage = r.stage.join(ProjectionStage::Stage4Conditioning);
            r
        }
        CGGExpr::StaleRead { ctx, inner } => {
            st.add_obl("OBL_QUOTIENT_BLINDNESS");
            st.add_obl("OBL_SELF_REFIT_LOCK");
            st.add_obl("OBL_FIREWALL1_NO_ETERNAL");
            let mut r = check_rec(inner, depth + 1, st);
            st.blindness.push(BlindnessObligation {
                kind: String::from("stale_snapshot_read"),
                proj_or_class: ctx.clone(),
                order_level: r.order_level,
            });
            r.taint = Taint::s2().join(&r.taint);
            r.loss = LossTag::Coarsened.join(r.loss);
            r.fiber = FiberKind::NatMax.join(r.fiber);
            r.stage = r.stage.join(ProjectionStage::Stage4Conditioning);
            r.reentry_write_access = false;
            r
        }
        CGGExpr::WitnessTag { tag: _, inner } => check_rec(inner, depth + 1, st),
        CGGExpr::TelescopePack { var: _, dom, body } => {
            st.add_obl("OBL_DIAGONAL_INCOMPLETENESS");
            let rd = check_rec(dom, depth + 1, st);
            let rb = check_rec(body, depth + 1, st);
            rd.join2(rb)
        }
        CGGExpr::MetaBundle { label: _, left, right } => {
            st.add_obl("OBL_CYCLIC_GAIN_DISSIPATIVITY");
            let rl = check_rec(left, depth + 1, st);
            let rr = check_rec(right, depth + 1, st);
            let mut joined = rl.join2(rr);
            if joined.fiber == FiberKind::BoolAnd {
                joined.fiber = FiberKind::ProdMulti;
            }
            joined.stage = joined.stage.join(ProjectionStage::Stage2Subsystem);
            joined
        }
        CGGExpr::LiveHandle {
            ctx,
            write_access,
            inner,
        } => {
            st.add_obl("OBL_SELF_REFIT_LOCK");
            if contains_frozen_symbol(inner) {
                st.add_obl("OBL_QUOTIENT_BLINDNESS");
                st.errors.push(Diagnostic::err(
                    "E-CGG-SILENT-NOMINALIZATION",
                    format!("SilentNominalization: LiveHandle `{ctx}` cannot wrap a detached FrozenSymbol"),
                ));
            } else if !*write_access {
                st.errors.push(Diagnostic::err(
                    "E-CGG-VALENCE-HIJACK",
                    format!("ValenceHijack: LiveHandle `{ctx}` has severed ground pass-through (write_access=false)"),
                ));
            } else if contains_stale_read(inner) {
                st.errors.push(Diagnostic::err(
                    "E-CGG-VALENCE-HIJACK",
                    format!("ValenceHijack: LiveHandle `{ctx}` cannot re-enter from StaleRead snapshot"),
                ));
            }
            let mut r = check_rec(inner, depth + 1, st);
            r.reentry_write_access = *write_access && r.reentry_write_access;
            r
        }
        CGGExpr::FrozenSymbol {
            label,
            write_access,
            inner,
        } => {
            st.add_obl("OBL_QUOTIENT_BLINDNESS");
            st.add_obl("OBL_SELF_REFIT_LOCK");
            let declared_quot = has_declared_quotient(inner);
            let mut r = check_rec(inner, depth + 1, st);
            if *write_access {
                st.errors.push(Diagnostic::err(
                    "E-CGG-VALENCE-HIJACK",
                    format!("ValenceHijack: FrozenSymbol `{label}` cannot hold reentry write_access=true"),
                ));
            } else if !declared_quot {
                st.errors.push(Diagnostic::err(
                    "E-CGG-SILENT-NOMINALIZATION",
                    format!("SilentNominalization: FrozenSymbol `{label}` erases dynamical provenance without a declared quotient"),
                ));
            }
            st.blindness.push(BlindnessObligation {
                kind: String::from("frozen_symbol_macro_summary"),
                proj_or_class: label.clone(),
                order_level: r.order_level,
            });
            r.loss = LossTag::Coarsened.join(r.loss);
            r.stage = ProjectionStage::Stage5MacroSummary;
            r.reentry_write_access = false;
            r
        }
        CGGExpr::FiberCast { fiber, inner } => {
            let mut r = check_rec(inner, depth + 1, st);
            r.fiber = *fiber;
            if *fiber != FiberKind::BoolAnd {
                st.add_obl("OBL_CYCLIC_GAIN_DISSIPATIVITY");
            }
            r
        }
    }
}

pub fn check(expr: &CGGExpr) -> CheckReport {
    let mut st = State {
        obligations: BTreeSet::new(),
        blindness: Vec::new(),
        errors: Vec::new(),
    };
    let res = check_rec(expr, 0, &mut st);
    if res.fiber != FiberKind::BoolAnd {
        st.add_obl("OBL_CYCLIC_GAIN_DISSIPATIVITY");
    }
    if matches!(res.loss, LossTag::FiniteWindow(_)) {
        st.add_obl("OBL_FIREWALL1_NO_ETERNAL");
    }
    if res.taint.stratum == Stratum::S3 || res.taint.stratum == Stratum::U || !res.taint.offers.is_empty() {
        st.add_obl("OBL_FIREWALL2_NO_ENTAILS");
    }
    let firewall_sort = if res.taint.stratum == Stratum::S3 || !res.taint.offers.is_empty() {
        "normative_orientation_empty_dyn"
    } else if matches!(res.loss, LossTag::FiniteWindow(_)) || res.taint.stratum == Stratum::S2 || res.taint.stratum == Stratum::U {
        "finite_window_obs"
    } else {
        "dynamical_law"
    };
    let phase_flags = res.fiber.phase_flags();
    let provenance = Provenance {
        source_dynamics: res.source_dynamics.unwrap_or_else(|| String::from("system")),
        stage: res.stage,
        reentry_write_access: res.reentry_write_access,
        firewall_sort,
    };
    CheckReport {
        ok: st.errors.is_empty(),
        family: expr.family(),
        order_level: res.order_level,
        taint: res.taint,
        loss: res.loss,
        fiber: res.fiber,
        phase_flags,
        stage: res.stage,
        provenance,
        obligations: st.ordered_obligations(),
        blindness_obligations: st.blindness,
        errors: st.errors,
    }
}
