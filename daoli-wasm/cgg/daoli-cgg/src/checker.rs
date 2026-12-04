//! Stratified order, taint, loss, blindness-obligation, and dual-firewall checker.

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use crate::ir::{
    BlindnessObligation, CGGExpr, CheckReport, Diagnostic, LossTag, Stratum, Taint, MAX_AST_DEPTH,
};

struct State {
    blindness: Vec<BlindnessObligation>,
    errors: Vec<Diagnostic>,
}

struct EvalResult {
    order_level: u32,
    taint: Taint,
    loss: LossTag,
}

fn check_rec(expr: &CGGExpr, depth: usize, st: &mut State) -> EvalResult {
    if depth > MAX_AST_DEPTH {
        st.errors.push(Diagnostic::err("E-CGG-LIMIT", "AST depth exceeds MAX_AST_DEPTH"));
        return EvalResult {
            order_level: 0,
            taint: Taint::clean_s1(),
            loss: LossTag::Exact,
        };
    }

    match expr {
        CGGExpr::Var(_) => EvalResult {
            order_level: 0,
            taint: Taint::clean_s1(),
            loss: LossTag::Exact,
        },
        CGGExpr::Root { name, taint } => {
            if taint.stratum == Stratum::U {
                st.errors.push(Diagnostic::err(
                    "E-CGG-FW2-TAINT",
                    format!("Reading [U] taint cannot enter logical expression `{name}`"),
                ));
            } else if taint.stratum == Stratum::S1 && !taint.offers.is_empty() {
                st.errors.push(Diagnostic::err(
                    "E-CGG-FW2-TAINT",
                    format!("Clean [S1] root `{name}` cannot carry concrete [S3] offers"),
                ));
            }
            EvalResult {
                order_level: 0,
                taint: taint.clone(),
                loss: LossTag::Exact,
            }
        }
        CGGExpr::Seq(a, b) | CGGExpr::Meet(a, b) | CGGExpr::Prod(a, b) => {
            let ra = check_rec(a, depth + 1, st);
            let rb = check_rec(b, depth + 1, st);
            EvalResult {
                order_level: ra.order_level.max(rb.order_level),
                taint: ra.taint.join(&rb.taint),
                loss: ra.loss.join(rb.loss),
            }
        }
        CGGExpr::Converse(e) | CGGExpr::Mutual(e) => check_rec(e, depth + 1, st),
        CGGExpr::Guard { pred, base } | CGGExpr::Restrict { domain: pred, body: base } => {
            let rp = check_rec(pred, depth + 1, st);
            let rb = check_rec(base, depth + 1, st);
            EvalResult {
                order_level: rp.order_level.max(rb.order_level),
                taint: rp.taint.join(&rb.taint),
                loss: rp.loss.join(rb.loss),
            }
        }
        CGGExpr::DomProj(r) | CGGExpr::CodProj(r) | CGGExpr::Bearer(r) => {
            check_rec(r, depth + 1, st)
        }
        CGGExpr::RoleApp { role: _, fn_expr, arg } => {
            let rf = check_rec(fn_expr, depth + 1, st);
            let ra = check_rec(arg, depth + 1, st);
            EvalResult {
                order_level: rf.order_level.max(ra.order_level),
                taint: rf.taint.join(&ra.taint),
                loss: rf.loss.join(ra.loss),
            }
        }
        CGGExpr::ClassPack(eq_rel) => {
            let r = check_rec(eq_rel, depth + 1, st);
            st.blindness.push(BlindnessObligation {
                kind: String::from("class_equivalence_merge"),
                proj_or_class: String::from("ClassPack"),
                order_level: r.order_level,
            });
            EvalResult {
                order_level: r.order_level,
                taint: r.taint,
                loss: LossTag::Coarsened.join(r.loss),
            }
        }
        CGGExpr::ContPack { rel, class } => {
            let rr = check_rec(rel, depth + 1, st);
            let rc = check_rec(class, depth + 1, st);
            let lvl = rr.order_level.max(rc.order_level);
            st.blindness.push(BlindnessObligation {
                kind: String::from("continuation_relative_to_class"),
                proj_or_class: String::from("ContPack"),
                order_level: lvl,
            });
            EvalResult {
                order_level: lvl,
                taint: rr.taint.join(&rc.taint),
                loss: LossTag::Coarsened.join(rr.loss.join(rc.loss)),
            }
        }
        CGGExpr::ClosedPack { rel, pred } => {
            let rr = check_rec(rel, depth + 1, st);
            let rp = check_rec(pred, depth + 1, st);
            let joined = rr.taint.join(&rp.taint);
            if joined.stratum == Stratum::S3 || !joined.offers.is_empty() {
                st.errors.push(Diagnostic::err(
                    "E-CGG-FW2-TAINT",
                    "Firewall 2: [S3] offer cannot enter clean [S1] closed invariant",
                ));
            }
            EvalResult {
                order_level: rr.order_level.max(rp.order_level),
                taint: joined,
                loss: rr.loss.join(rp.loss),
            }
        }
        CGGExpr::QuotPack { proj, inner } => {
            let r = check_rec(inner, depth + 1, st);
            st.blindness.push(BlindnessObligation {
                kind: String::from("coarse_graining_fiber_blindness"),
                proj_or_class: proj.clone(),
                order_level: r.order_level,
            });
            EvalResult {
                order_level: r.order_level + 1,
                taint: r.taint,
                loss: LossTag::Coarsened.join(r.loss),
            }
        }
        CGGExpr::Reify(inner) => {
            let r = check_rec(inner, depth + 1, st);
            EvalResult {
                order_level: r.order_level + 1,
                taint: r.taint,
                loss: r.loss,
            }
        }
        CGGExpr::Unfold(inner) => {
            let r = check_rec(inner, depth + 1, st);
            if r.order_level == 0 {
                st.errors.push(Diagnostic::err(
                    "E-CGG-ILL-TYPED",
                    "Cannot unfold order-0 ground carrier (requires order >= 1 reified object)",
                ));
            }
            EvalResult {
                order_level: r.order_level.saturating_sub(1),
                taint: r.taint,
                loss: r.loss,
            }
        }
        CGGExpr::MetaLift { transform, body } => {
            let rt = check_rec(transform, depth + 1, st);
            let rb = check_rec(body, depth + 1, st);
            EvalResult {
                order_level: rt.order_level.max(rb.order_level) + 1,
                taint: rt.taint.join(&rb.taint),
                loss: rt.loss.join(rb.loss),
            }
        }
        CGGExpr::Reach(r) | CGGExpr::Lfp(r) => check_rec(r, depth + 1, st),
        CGGExpr::Gfp(r) => {
            let rr = check_rec(r, depth + 1, st);
            if rr.taint.stratum == Stratum::S3 || !rr.taint.offers.is_empty() {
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
            let joined = rr.taint.join(&rp.taint);
            if joined.stratum == Stratum::S3 || !joined.offers.is_empty() {
                st.errors.push(Diagnostic::err(
                    "E-CGG-FW2-TAINT",
                    "Firewall 2: [S3] offer cannot enter modal Box/Dia logic",
                ));
            }
            EvalResult {
                order_level: rr.order_level.max(rp.order_level),
                taint: joined,
                loss: rr.loss.join(rp.loss),
            }
        }
        CGGExpr::Redup { mode: _, inner } => check_rec(inner, depth + 1, st),
        CGGExpr::AtCtx { ctx: _, inner } => check_rec(inner, depth + 1, st),
        CGGExpr::Monitor { mon, horizon, inner } => {
            let r = check_rec(inner, depth + 1, st);
            st.blindness.push(BlindnessObligation {
                kind: String::from("firewall1_finite_horizon"),
                proj_or_class: format!("{mon}@{horizon}"),
                order_level: r.order_level,
            });
            EvalResult {
                order_level: r.order_level,
                taint: Taint::s2().join(&r.taint),
                loss: LossTag::FiniteWindow(*horizon).join(r.loss),
            }
        }
        CGGExpr::OfferNode {
            id,
            label,
            has_body,
            has_lean_anchors,
        } => {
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
            }
        }
        CGGExpr::Forall { var: _, dom, body }
        | CGGExpr::Exists { var: _, dom, body } => {
            let rd = check_rec(dom, depth + 1, st);
            let rb = check_rec(body, depth + 1, st);
            EvalResult {
                order_level: rd.order_level.max(rb.order_level),
                taint: rd.taint.join(&rb.taint),
                loss: rd.loss.join(rb.loss),
            }
        }
        CGGExpr::Implies(a, b) => {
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
            EvalResult {
                order_level: ra.order_level.max(rb.order_level),
                taint: ra.taint.join(&rb.taint),
                loss: ra.loss.join(rb.loss),
            }
        }
        CGGExpr::Not(inner) => check_rec(inner, depth + 1, st),
        CGGExpr::SelfCompleteClaim { target } => {
            st.errors.push(Diagnostic::err(
                "E-CGG-DIAGONAL-SELF",
                format!("Lawvere Diagonal Wall: self-referential completeness claim `{target}` is impossible"),
            ));
            EvalResult {
                order_level: 1,
                taint: Taint::clean_s1(),
                loss: LossTag::Exact,
            }
        }
        CGGExpr::EternalCertClaim { mon, horizon } => {
            st.errors.push(Diagnostic::err(
                "E-CGG-FW1-ETERNAL",
                format!("Firewall 1: finite monitor `{mon}` (T={horizon}) cannot certify eternal premise satisfaction"),
            ));
            EvalResult {
                order_level: 0,
                taint: Taint::s2(),
                loss: LossTag::FiniteWindow(*horizon),
            }
        }
    }
}

pub fn check(expr: &CGGExpr) -> CheckReport {
    let mut st = State {
        blindness: Vec::new(),
        errors: Vec::new(),
    };
    let res = check_rec(expr, 0, &mut st);
    CheckReport {
        ok: st.errors.is_empty(),
        family: expr.family(),
        order_level: res.order_level,
        taint: res.taint,
        loss: res.loss,
        blindness_obligations: st.blindness,
        errors: st.errors,
    }
}
