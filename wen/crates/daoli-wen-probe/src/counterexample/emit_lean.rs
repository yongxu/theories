//! Self-contained zero-axiom (`#[]`) `Init`-only Lean 4 emitter for
//! synthesized counterexamples.

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::{
    BrokenDiscreteNoetherWitness, CounterexampleFamily, LeakyCarrierExpansionWitness,
    NonCommutingGeneratorsWitness, NonSymmetricMonoidOrbitWitness,
    PrefixSplitMonitorFailureWitness, WitnessPayload,
};

// ============================================================================
// Self-contained zero-axiom (`#[]`) `Init`-only Lean 4 emitter
// ============================================================================

fn emit_lean_inductive(name: &str, prefix: &str, n: usize) -> String {
    let mut s = format!("inductive {name} where\n");
    for i in 0..n {
        s.push_str(&format!("  | {prefix}{i}\n"));
    }
    s
}

fn emit_lean_ctor_fn(
    name: &str,
    dom_ty: &str,
    dom_pref: &str,
    cod_ty: &str,
    cod_pref: &str,
    vals: &[usize],
) -> String {
    let mut s = format!("def {name} : {dom_ty} → {cod_ty}\n");
    for (i, v) in vals.iter().enumerate() {
        s.push_str(&format!("  | .{dom_pref}{i} => .{cod_pref}{v}\n"));
    }
    s
}

fn emit_lean_bool_fn(name: &str, dom_ty: &str, dom_pref: &str, vals: &[bool]) -> String {
    let mut s = format!("def {name} : {dom_ty} → Bool\n");
    for (i, &v) in vals.iter().enumerate() {
        let lit = if v { "true" } else { "false" };
        s.push_str(&format!("  | .{dom_pref}{i} => {lit}\n"));
    }
    s
}

/// Emit a self-contained zero-axiom (`#[]`) `Init`-only Lean 4 witness snippet.
pub fn emit_lean(_family: CounterexampleFamily, witness: &WitnessPayload) -> String {
    match witness {
        WitnessPayload::NonSymmetricMonoidOrbit(w) => emit_lean_monoid_orbit(w),
        WitnessPayload::LeakyCarrierExpansion(w) => emit_lean_leaky_expansion(w),
        WitnessPayload::PrefixSplitMonitorFailure(w) => emit_lean_prefix_split(w),
        WitnessPayload::NonCommutingGeneratorsBreakConservation(w) => {
            emit_lean_non_commuting(w)
        }
        WitnessPayload::BrokenDiscreteNoether(w) => emit_lean_broken_noether(w),
    }
}

fn emit_lean_monoid_orbit(w: &NonSymmetricMonoidOrbitWitness) -> String {
    let n = w.carrier_size;
    let ty_def = emit_lean_inductive("State", "s", n);
    let f_def = emit_lean_ctor_fn("monoidStep", "State", "s", "State", "s", &w.step_fn);
    let closed_def = emit_lean_bool_fn("monoidClosed", "State", "s", &w.closed_set);
    let mut closed_arms = String::new();
    for (i, &in_c) in w.closed_set.iter().enumerate() {
        if in_c {
            closed_arms.push_str(&format!("  | .s{i}, _ => rfl\n"));
        } else {
            closed_arms.push_str(&format!("  | .s{i}, h => Bool.noConfusion h\n"));
        }
    }
    format!(
        "/- Synthesized minimal counterexample: NonSymmetricMonoidOrbit (n = {n}) -/\n\
         namespace DaoCeMonoidOrbit\n\n\
         {ty_def}\n\
         {f_def}\n\
         def monoidIter : Nat → State → State\n\
           | 0, x => x\n\
           | k + 1, x => monoidStep (monoidIter k x)\n\n\
         {closed_def}\n\
         theorem monoidClosedStep : ∀ s : State, monoidClosed s = true → monoidClosed (monoidStep s) = true\n\
         {closed_arms}\n\
         theorem monoidClosedIter : ∀ k : Nat, ∀ s : State, monoidClosed s = true → monoidClosed (monoidIter k s) = true\n\
           | 0, _, hs => hs\n\
           | k + 1, s, hs => monoidClosedStep (monoidIter k s) (monoidClosedIter k s hs)\n\n\
         theorem monoidOrbitForward : monoidIter {} .s{} = .s{} := rfl\n\n\
         theorem monoidOrbitBackwardUnreach : ∀ k : Nat, monoidIter k .s{} ≠ .s{} := by\n  \
           intro k hk\n  \
           have h := monoidClosedIter k .s{} rfl\n  \
           rw [hk] at h\n  \
           exact Bool.noConfusion h\n\n\
         theorem monoidNoLeftInv : ¬ ∃ inv : State → State, ∀ z : State, inv (monoidStep z) = z := by\n  \
           intro ⟨inv, hinv⟩\n  \
           have ha : inv (monoidStep .s{}) = .s{} := hinv .s{}\n  \
           have hb : inv (monoidStep .s{}) = .s{} := hinv .s{}\n  \
           exact State.noConfusion (ha.symm.trans hb)\n\n\
         theorem monoidOrbitAsymmWitness :\n    \
             (monoidIter {} .s{} = .s{}) ∧\n    \
             (∀ k : Nat, monoidIter k .s{} ≠ .s{}) ∧\n    \
             (¬ ∃ inv : State → State, ∀ z : State, inv (monoidStep z) = z) :=\n  \
           ⟨monoidOrbitForward, monoidOrbitBackwardUnreach, monoidNoLeftInv⟩\n\n\
         end DaoCeMonoidOrbit\n",
        w.forward_steps, w.src, w.dst,
        w.dst, w.src, w.dst,
        w.collision_a, w.collision_a, w.collision_a,
        w.collision_b, w.collision_b, w.collision_b,
        w.forward_steps, w.src, w.dst,
        w.dst, w.src,
    )
}

fn emit_lean_leaky_expansion(w: &LeakyCarrierExpansionWitness) -> String {
    let old_n = w.old_size;
    let new_n = w.new_size;
    let embed_vals: Vec<usize> = (0..old_n).collect();
    let old_pred: Vec<bool> = w.pred[..old_n].to_vec();
    let old_ty = emit_lean_inductive("OldState", "o", old_n);
    let exp_ty = emit_lean_inductive("ExpState", "e", new_n);
    let embed_def = emit_lean_ctor_fn("leakyEmbed", "OldState", "o", "ExpState", "e", &embed_vals);
    let old_step_def = emit_lean_ctor_fn("leakyOldStep", "OldState", "o", "OldState", "o", &w.old_step_fn);
    let exp_step_def = emit_lean_ctor_fn("leakyExpStep", "ExpState", "e", "ExpState", "e", &w.step_fn);
    let old_pred_def = emit_lean_bool_fn("leakyOldSafe", "OldState", "o", &old_pred);
    let exp_pred_def = emit_lean_bool_fn("leakyExpSafe", "ExpState", "e", &w.pred);
    let mut inv_arms = String::new();
    let mut guard_arms = String::new();
    for i in 0..old_n {
        inv_arms.push_str(&format!("  | .o{i}, _ => rfl\n"));
        guard_arms.push_str(&format!("  | .o{i} => rfl\n"));
    }
    format!(
        "/- Synthesized minimal counterexample: LeakyCarrierExpansion (old = {old_n}, new = {new_n}) -/\n\
         namespace DaoCeLeakyExpansion\n\n\
         {old_ty}\n\
         {exp_ty}\n\
         {embed_def}\n\
         {old_step_def}\n\
         {exp_step_def}\n\
         {old_pred_def}\n\
         {exp_pred_def}\n\
         def leakyIter {{α : Type}} (step : α → α) : Nat → α → α\n\
           | 0, x => x\n\
           | k + 1, x => step (leakyIter step k x)\n\n\
         theorem leakyOldInvariant : ∀ x : OldState, leakyOldSafe x = true → leakyOldSafe (leakyOldStep x) = true\n\
         {inv_arms}\n\
         theorem leakyOldAlwaysSafe : ∀ k : Nat, leakyOldSafe (leakyIter leakyOldStep k .o{}) = true\n\
           | 0 => rfl\n\
           | k + 1 => leakyOldInvariant _ (leakyOldAlwaysSafe k)\n\n\
         theorem leakyGuardPreservedOnOld : ∀ x : OldState, leakyExpSafe (leakyEmbed x) = leakyOldSafe x\n\
         {guard_arms}\n\
         theorem leakyBackEdgeWitness : leakyExpStep .e{} = leakyEmbed .o{} := rfl\n\n\
         theorem leakyExpansionBreaksViability :\n\
             leakyExpSafe (leakyExpStep (leakyEmbed .o{})) = false := rfl\n\n\
         end DaoCeLeakyExpansion\n",
        w.leak_src, w.bad_new, w.back_dst, w.leak_src,
    )
}

fn emit_lean_prefix_split(w: &PrefixSplitMonitorFailureWitness) -> String {
    let sym_ty = emit_lean_inductive("Sym", "a", w.alphabet_size);
    let mut pref_fields = String::new();
    let mut trace_fields = String::new();
    let mut match_vars = String::new();
    let mut pref_args = String::new();
    let mut eq_expr = String::new();
    let mut t1_args = String::new();
    let mut t2_args = String::new();
    for i in 0..w.prefix_len {
        pref_fields.push_str(&format!(" (p{i} : Sym)"));
        pref_args.push_str(&format!(" x{i}"));
    }
    let mut pref_match_vars = String::new();
    for i in 0..w.trace_len {
        trace_fields.push_str(&format!(" (s{i} : Sym)"));
        if i > 0 {
            match_vars.push(' ');
            pref_match_vars.push(' ');
        }
        match_vars.push_str(&format!("x{i}"));
        if i < w.prefix_len {
            pref_match_vars.push_str(&format!("x{i}"));
        } else {
            pref_match_vars.push('_');
        }
        t1_args.push_str(&format!(" .a{}", w.t1[i]));
        t2_args.push_str(&format!(" .a{}", w.t2[i]));
    }
    for i in (0..w.trace_len).rev() {
        let term = format!("symEq x{i} .a{}", w.t1[i]);
        if eq_expr.is_empty() {
            eq_expr = term;
        } else {
            eq_expr = format!("boolAnd ({term}) ({eq_expr})");
        }
    }
    let mut sym_eq_def = String::from("def symEq : Sym → Sym → Bool\n");
    for i in 0..w.alphabet_size {
        for j in 0..w.alphabet_size {
            let lit = if i == j { "true" } else { "false" };
            sym_eq_def.push_str(&format!("  | .a{i}, .a{j} => {lit}\n"));
        }
    }
    format!(
        "/- Synthesized minimal counterexample: PrefixSplitMonitorFailure (len = {}, alpha = {}, prefix = {}) -/\n\
         namespace DaoCePrefixSplit\n\n\
         {sym_ty}\n\
         {sym_eq_def}\n\
         def boolAnd : Bool → Bool → Bool\n\
           | true, b => b\n\
           | false, _ => false\n\n\
         inductive Prefix where\n\
           | mk{pref_fields}\n\n\
         inductive Trace where\n\
           | mk{trace_fields}\n\n\
         def prefixOf : Trace → Prefix\n  \
           | .mk {pref_match_vars} => .mk{pref_args}\n\n\
         def traceSafe : Trace → Bool\n  \
           | .mk {match_vars} => {eq_expr}\n\n\
         def traceOne : Trace := .mk{t1_args}\n\
         def traceTwo : Trace := .mk{t2_args}\n\n\
         theorem prefixSplitSamePrefix : prefixOf traceOne = prefixOf traceTwo := rfl\n\n\
         theorem prefixSplitOppositeSafety : traceSafe traceOne = true ∧ traceSafe traceTwo = false :=\n  \
           ⟨rfl, rfl⟩\n\n\
         theorem noExactPrefixCertificate :\n    \
             ¬ ∃ cert : Prefix → Bool, ∀ t : Trace, cert (prefixOf t) = traceSafe t := by\n  \
           intro ⟨cert, hcert⟩\n  \
           have h1 := hcert traceOne\n  \
           have h2 := hcert traceTwo\n  \
           rw [prefixSplitSamePrefix] at h1\n  \
           exact Bool.noConfusion (h1.symm.trans h2)\n\n\
         end DaoCePrefixSplit\n",
        w.trace_len, w.alphabet_size, w.prefix_len,
    )
}

fn emit_lean_non_commuting(w: &NonCommutingGeneratorsWitness) -> String {
    let n = w.carrier_size;
    let ty_def = emit_lean_inductive("State", "s", n);
    let f_def = emit_lean_ctor_fn("ncGenF", "State", "s", "State", "s", &w.gen_f);
    let g_def = emit_lean_ctor_fn("ncGenG", "State", "s", "State", "s", &w.gen_g);
    let obs_def = emit_lean_bool_fn("ncObs", "State", "s", &w.obs);
    let mut conserves_arms = String::new();
    for i in 0..n {
        conserves_arms.push_str(&format!("  | .s{i} => rfl\n"));
    }
    format!(
        "/- Synthesized minimal counterexample: NonCommutingGeneratorsBreakConservation (n = {n}) -/\n\
         namespace DaoCeNonCommuting\n\n\
         {ty_def}\n\
         {f_def}\n\
         {g_def}\n\
         {obs_def}\n\
         theorem ncObsNonConst : ncObs .s{} ≠ ncObs .s{} := fun h => Bool.noConfusion h\n\n\
         theorem ncGenFConservesObs : ∀ s : State, ncObs (ncGenF s) = ncObs s\n\
         {conserves_arms}\n\
         theorem ncGensDoNotCommute :\n\
             ncGenF (ncGenG .s{}) ≠ ncGenG (ncGenF .s{}) := fun h => State.noConfusion h\n\n\
         theorem ncGenGBreaksObs :\n\
             ncObs (ncGenG .s{}) ≠ ncObs .s{} := fun h => Bool.noConfusion h\n\n\
         theorem ncObsNonCommWitness :\n\
             ncObs (ncGenF (ncGenG .s{})) ≠ ncObs (ncGenG (ncGenF .s{})) := fun h => Bool.noConfusion h\n\n\
         end DaoCeNonCommuting\n",
        w.obs_a, w.obs_b,
        w.non_comm_x, w.non_comm_x,
        w.break_x, w.break_x,
        w.obs_non_comm_x, w.obs_non_comm_x,
    )
}

fn emit_lean_broken_noether(w: &BrokenDiscreteNoetherWitness) -> String {
    let n = w.group_order;
    let p = w.period;
    let elem_ty = emit_lean_inductive("Elem", "e", n);
    let slot_ty = emit_lean_inductive("Slot", "p", p);
    let mut zadd_def = String::from("def zAdd : Elem → Elem → Elem\n");
    for i in 0..n {
        for j in 0..n {
            zadd_def.push_str(&format!("  | .e{i}, .e{j} => .e{}\n", (i + j) % n));
        }
    }
    let next_vals: Vec<usize> = (0..p).map(|i| (i + 1) % p).collect();
    let slot_next_def = emit_lean_ctor_fn("slotNext", "Slot", "p", "Slot", "p", &next_vals);
    let d1_def = emit_lean_ctor_fn("noetherD1Slot", "Slot", "p", "Elem", "e", &w.d1);
    let d2_def = emit_lean_ctor_fn("noetherD2Slot", "Slot", "p", "Elem", "e", &w.d2);
    let mut el_arms = String::new();
    for i in 0..p {
        el_arms.push_str(&format!("  | .p{i} => rfl\n"));
    }
    format!(
        "/- Synthesized minimal counterexample: BrokenDiscreteNoether (n = {n}, period = {p}, shift = {}) -/\n\
         namespace DaoCeBrokenNoether\n\n\
         {elem_ty}\n\
         {slot_ty}\n\
         {zadd_def}\n\
         {slot_next_def}\n\
         def slotOf : Nat → Slot\n\
           | 0 => .p0\n\
           | k + 1 => slotNext (slotOf k)\n\n\
         {d1_def}\n\
         {d2_def}\n\
         def noetherD1 (t : Nat) : Elem := noetherD1Slot (slotOf t)\n\
         def noetherD2 (t : Nat) : Elem := noetherD2Slot (slotOf t)\n\n\
         theorem discreteElSlot : ∀ s : Slot, zAdd (noetherD2Slot s) (noetherD1Slot (slotNext s)) = .e0\n\
         {el_arms}\n\
         theorem discreteElHolds : ∀ t : Nat, zAdd (noetherD2 t) (noetherD1 (t + 1)) = .e0 :=\n\
           fun t => discreteElSlot (slotOf t)\n\n\
         theorem stepSymmetryBroken : zAdd (noetherD1 {}) (noetherD2 {}) ≠ .e0 :=\n\
           fun h => Elem.noConfusion h\n\n\
         theorem noetherChargeNotConserved : noetherD2 1 ≠ noetherD2 0 :=\n\
           fun h => Elem.noConfusion h\n\n\
         end DaoCeBrokenNoether\n",
        w.shift, w.sym_break_t, w.sym_break_t,
    )
}
