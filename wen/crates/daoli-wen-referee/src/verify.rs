//! Kernel-v2 parity: DCERTv2 certificates checked against face-band goals, and
//! the gated Lean 4 export.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec::Vec;

use daoli_kernel_v2::dcert::verify_dcert_v2_against_goal_with;
use daoli_kernel_v2::{
    check_term_is_sort, encode_dcert_v2, export_v2_to_lean4, is_def_eq_with_ctx,
    level_is_always_zero, CertBundleV2, ConstId, Env, GoalFrameV2, KernelBudget,
    KernelErrorV2, Level, PrecondHeader, Term, VerifiedCertV2, WallTaint,
};
use daoli_wen_li::Xing;
use daoli_wen_ti::{FaceId, ItemIdx, Reach, Role};

use crate::error::RefereeError;
use crate::linearize::{fetch, linearize_with, measure, InductiveSignature, Limits, Linearization, Tr};
use crate::names::SymbolNames;
use crate::source::ZiSource;

/// A generous kernel budget: far above the kernel's defaults for steps and
/// traversals, the kernel's own native depth bound kept.
pub fn generous_budget() -> KernelBudget {
    KernelBudget {
        max_steps: 500_000_000,
        steps: 0,
        max_traversals: 4_000_000_000,
        traversals: 0,
        max_level_branches: 1 << 20,
        level_branches: 0,
        max_depth: KernelBudget::default().max_depth,
    }
}

/// The goal an `Out` item's **face** states: its signature read from the face
/// band alone (face nodes, face imports, `Out` items), at its universe arity,
/// pure `理 [S1]`, no precondition.
pub fn face_goal<S: ZiSource + ?Sized>(
    src: &S,
    linear: &Linearization,
    face: FaceId,
    item: ItemIdx,
) -> Result<GoalFrameV2, RefereeError> {
    let zi = fetch(src, face)?;
    let meta = zi
        .items()
        .get(item.0 as usize)
        .ok_or(RefereeError::TargetItemMissing { face, item })?;
    if meta.reach != Reach::Out {
        return Err(RefereeError::TargetNotOut { face, item });
    }
    let ic = linear.consts(face, item).ok_or(RefereeError::TargetItemMissing { face, item })?;
    let band: &[Xing] = zi
        .nodes()
        .get(..zi.face_len())
        .ok_or(RefereeError::GoalOutsideFace { face, item })?;
    let m = measure(face, band)?;
    let tr = Tr {
        face,
        zi,
        nodes: band,
        import_limit: zi.face_import_count(),
        face_only: true,
        m: &m,
        items: &linear.items,
        limits: &linear.limits,
    };
    Ok(GoalFrameV2 {
        root_id: ic.id,
        expected_level_params: u32::from(meta.univ_params),
        expected_taint: WallTaint::pure_s1(),
        expected_precond: PrecondHeader::top(),
        expected_ty: tr.term(meta.sig, item, None)?,
    })
}

/// Encode the whole linearization as one `DCERT\x02` rooted at `goal.root_id`,
/// check the inductive signatures, and verify the root against the face goal.
fn certify(
    linear: &Linearization,
    goal: &GoalFrameV2,
    budget: &mut KernelBudget,
) -> Result<(Vec<u8>, VerifiedCertV2), RefereeError> {
    let bundle = CertBundleV2 { root_id: goal.root_id, decls: linear.decls.clone() };
    let bytes = encode_dcert_v2(&bundle, budget)?;
    let verified = verify_dcert_v2_against_goal_with(&bytes, goal, budget, |env, budget| {
        check_signatures(env, &linear.sig_checks, budget)
    })?;
    if verified.root_id != goal.root_id {
        return Err(RefereeError::RootMismatch { expected: goal.root_id, got: verified.root_id });
    }
    // The kernel's pure badge: pure root taint, no host analysis, and a pure cone (no
    // `HostAnalysisBridge`, no uninhabited `AnalogyBridge`), decided once by the verifier.
    if !verified.is_pure_badge() {
        return Err(RefereeError::ImpureRoot { id: verified.root_id });
    }
    Ok((bytes, verified))
}

fn check_signatures(
    env: &Env,
    checks: &[InductiveSignature],
    budget: &mut KernelBudget,
) -> Result<(), RefereeError> {
    if checks.is_empty() {
        return Ok(());
    }
    let positions: BTreeMap<ConstId, usize> =
        env.decl_order().iter().enumerate().map(|(pos, &id)| (id, pos)).collect();
    for InductiveSignature { id, sig, role } in checks {
        let mismatch = RefereeError::SignatureMismatch { id: *id };
        let d = env.get(*id).ok_or(mismatch.clone())?;
        // The separate signature is itself a closed type (as daoli-wen-li checks), before it
        // is compared with the admitted arity: definitional equality alone can erase an
        // ill-typed part (`let x : Nat := Type in Type` ζ-reduces to `Type`). A budget error
        // passes through; any other failure is a signature mismatch.
        //
        // daoli-wen-li checks it in the environment before the item, with the item's level
        // parameters in scope. `env` holds the whole unit, so first require that the
        // signature names only declarations admitted strictly before the item and only level
        // parameters below the item's count. Admission only appends and every admitted
        // declaration's cone is earlier still, so on such a term checking in the whole
        // environment is checking in the prefix.
        if !sig_within_prefix(&positions, *id, d.level_params, sig, budget)? {
            return Err(mismatch);
        }
        let sort = match check_term_is_sort(env, &[], sig, budget) {
            Ok(sort) => sort,
            Err(e) if is_budget_error(&e) => return Err(e.into()),
            Err(_) => return Err(mismatch),
        };
        if *role == Role::Lv && !level_is_always_zero(&sort, budget)? {
            return Err(mismatch);
        }
        if !is_def_eq_with_ctx(env, &[], &d.ty, sig, budget)? {
            return Err(mismatch);
        }
    }
    Ok(())
}

fn is_budget_error(e: &KernelErrorV2) -> bool {
    matches!(
        e,
        KernelErrorV2::BudgetStepsExceeded
            | KernelErrorV2::BudgetTraversalsExceeded
            | KernelErrorV2::BudgetDepthExceeded
            | KernelErrorV2::BudgetLevelBranchesExceeded
    )
}

/// True iff every constant `sig` names was admitted strictly before `item` in `env`'s
/// declaration order, and every universe level in it is in scope of `level_params`.
fn sig_within_prefix(
    positions: &BTreeMap<ConstId, usize>,
    item: ConstId,
    level_params: u32,
    sig: &Term,
    budget: &mut KernelBudget,
) -> Result<bool, RefereeError> {
    let Some(item_pos) = positions.get(&item) else {
        return Ok(false);
    };
    let level_ok = |l: &Level, budget: &mut KernelBudget| -> Result<bool, RefereeError> {
        match l.check_scope(level_params, budget) {
            Ok(()) => Ok(true),
            Err(e) if is_budget_error(&e) => Err(e.into()),
            Err(_) => Ok(false),
        }
    };
    let mut stack: Vec<&Term> = Vec::new();
    stack.push(sig);
    while let Some(node) = stack.pop() {
        budget.charge_traversal()?;
        match node {
            Term::Sort(l) => {
                if !level_ok(l, budget)? {
                    return Ok(false);
                }
            }
            Term::Var(_) => {}
            Term::Const(c, lvls) => {
                if !positions.get(c).is_some_and(|pos| pos < item_pos) {
                    return Ok(false);
                }
                for l in lvls {
                    if !level_ok(l, budget)? {
                        return Ok(false);
                    }
                }
            }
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
            Term::Quote { inner, .. } => stack.push(inner),
        }
    }
    Ok(true)
}

/// One item verified by the frozen kernel.
#[derive(Clone, Debug)]
pub struct RefereeVerdict {
    pub face: FaceId,
    pub item: ItemIdx,
    pub root_id: ConstId,
    pub root_name: String,
    pub linear: Linearization,
    /// The face-band goal the certificate was checked against.
    pub goal: GoalFrameV2,
    /// The `DCERT\x02` certificate bytes.
    pub cert_bytes: Vec<u8>,
    pub verified: VerifiedCertV2,
}

impl RefereeVerdict {
    /// The zero-axiom `import Init` Lean 4 export of the root's cone.
    pub fn export_lean4(&self) -> Result<String, RefereeError> {
        export_pure_li_to_lean4(&self.verified.env, self.root_id)
    }
}

/// [`referee_verify_zi_with`] under [`Limits::default`].
pub fn referee_verify_zi<S: ZiSource + ?Sized>(
    src: &S,
    face: FaceId,
    item: ItemIdx,
    names: Option<&SymbolNames>,
) -> Result<RefereeVerdict, RefereeError> {
    referee_verify_zi_with(src, face, item, names, &Limits::default())
}

/// Linearize `face`'s cone and have kernel-v2 verify the certificate whose root
/// is `(face, item)` against the item's face-band goal.
pub fn referee_verify_zi_with<S: ZiSource + ?Sized>(
    src: &S,
    face: FaceId,
    item: ItemIdx,
    names: Option<&SymbolNames>,
    limits: &Limits,
) -> Result<RefereeVerdict, RefereeError> {
    let linear = linearize_with(src, &[face], names, limits)?;
    let goal = face_goal(src, &linear, face, item)?;
    let (cert_bytes, verified) = certify(&linear, &goal, &mut generous_budget())?;
    let root_name = linear
        .consts(face, item)
        .map(|c| c.name.clone())
        .ok_or(RefereeError::TargetItemMissing { face, item })?;
    Ok(RefereeVerdict { face, item, root_id: goal.root_id, root_name, linear, goal, cert_bytes, verified })
}

/// One `Out` item of a target unit, verified against its face goal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ItemGoal {
    pub face: FaceId,
    pub item: ItemIdx,
    pub id: ConstId,
    pub name: String,
}

/// Every `Out` item of every target unit, verified in one certificate.
#[derive(Clone, Debug)]
pub struct ConeVerdict {
    pub linear: Linearization,
    /// The certificate root: the last `Out` item of the last target.
    pub root_id: ConstId,
    pub cert_bytes: Vec<u8>,
    pub verified: VerifiedCertV2,
    pub goals: Vec<ItemGoal>,
}

impl ConeVerdict {
    /// The Lean 4 export of one verified item's cone.
    pub fn export_lean4(&self, face: FaceId, item: ItemIdx) -> Result<String, RefereeError> {
        let id = self
            .goals
            .iter()
            .find(|g| g.face == face && g.item == item)
            .map(|g| g.id)
            .ok_or(RefereeError::TargetItemMissing { face, item })?;
        export_pure_li_to_lean4(&self.verified.env, id)
    }
}

/// Linearize the cone of `targets` and verify **every** `Out` item of every
/// target against its face goal: the last one as the certificate root, the
/// others against the same kernel-checked environment (same universe arity,
/// pure taint, definitionally equal type).
pub fn verify_unit_cone<S: ZiSource + ?Sized>(
    src: &S,
    targets: &[FaceId],
    names: Option<&SymbolNames>,
) -> Result<ConeVerdict, RefereeError> {
    verify_unit_cone_with(src, targets, names, &Limits::default())
}

/// [`verify_unit_cone`] with caller-supplied linearization limits.
pub fn verify_unit_cone_with<S: ZiSource + ?Sized>(
    src: &S,
    targets: &[FaceId],
    names: Option<&SymbolNames>,
    limits: &Limits,
) -> Result<ConeVerdict, RefereeError> {
    let linear = linearize_with(src, targets, names, limits)?;
    let mut seen = BTreeSet::new();
    let mut goals = Vec::new();
    for &face in targets {
        if !seen.insert(face) {
            continue;
        }
        let zi = fetch(src, face)?;
        for (i, m) in zi.items().iter().enumerate() {
            if m.reach == Reach::Out {
                let item = ItemIdx(i as u16);
                goals.push((face, item, face_goal(src, &linear, face, item)?));
            }
        }
    }
    let (_, _, root_goal) = goals.last().ok_or(RefereeError::EmptyTargets)?;
    let mut budget = generous_budget();
    let (cert_bytes, verified) = certify(&linear, root_goal, &mut budget)?;
    let root_id = root_goal.root_id;

    let mut out = Vec::with_capacity(goals.len());
    for (face, item, g) in &goals {
        let d = verified.env.get(g.root_id).ok_or(RefereeError::SignatureMismatch { id: g.root_id })?;
        if d.level_params != g.expected_level_params
            || !d.taint.is_pure_s1()
            || d.uses_host_analysis
            || !is_def_eq_with_ctx(&verified.env, &[], &d.ty, &g.expected_ty, &mut budget)?
        {
            return Err(RefereeError::SignatureMismatch { id: g.root_id });
        }
        out.push(ItemGoal { face: *face, item: *item, id: g.root_id, name: d.name.clone() });
    }
    Ok(ConeVerdict { linear, root_id, cert_bytes, verified, goals: out })
}

/// Run kernel-v2's `import Init` exporter on a verified environment, drop its
/// leading banner comment so the text starts with `import Init`, and gate it:
/// no other import, no `axiom`/`sorry`/`admit` token, no `axiom ` or `sorry`
/// substring anywhere.
pub fn export_pure_li_to_lean4(env: &Env, root: ConstId) -> Result<String, RefereeError> {
    let raw = export_v2_to_lean4(env, root, &mut generous_budget())?;
    let start = raw
        .find("import Init")
        .ok_or(RefereeError::ExportRejected("no `import Init` header"))?;
    let banner_only = raw[..start]
        .lines()
        .all(|l| l.trim().is_empty() || l.trim_start().starts_with("--"));
    if !banner_only {
        return Err(RefereeError::ExportRejected("code before `import Init`"));
    }
    let src = String::from(&raw[start..]);
    lean_gate(&src)?;
    Ok(src)
}

fn lean_gate(src: &str) -> Result<(), RefereeError> {
    if !src.starts_with("import Init\n") {
        return Err(RefereeError::ExportRejected("header is not `import Init`"));
    }
    if src.contains("axiom ") || src.contains("sorry") {
        return Err(RefereeError::ExportRejected("axiom or sorry"));
    }
    for line in src.lines().skip(1) {
        let t = line.trim();
        if t.starts_with("import ") {
            return Err(RefereeError::ExportRejected("import other than Init"));
        }
        let bad = t
            .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .any(|tok| matches!(tok, "axiom" | "sorry" | "admit"));
        if bad {
            return Err(RefereeError::ExportRejected("axiom, sorry or admit"));
        }
    }
    Ok(())
}
