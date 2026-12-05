import CompositionalDepth.KarchmerWigderson
import CompositionalDepth.KRWPotentialAndTilting
import CompositionalDepth.NegationSeamsAndPhaseTransition
import CompositionalDepth.NaturalProofsAndMetaFirewall
import Becoming.FinitePrefixFirewall
import OperationalSpace.Base

namespace CompositionalDepth

open Becoming.FinitePrefixFirewall ProbabilityCore.DonskerVaradhan

/-- The observations include both endpoints, from size zero through size T. -/
def prefixOf {α : Type*} (T : Nat) (tr : Nat → α) : List α :=
  List.ofFn (fun i : Fin (T + 1) => tr i.val)

def switchAfter {α : Type*} (T : Nat) (before after : α) (t : Nat) : α :=
  if t ≤ T then before else after

theorem prefixOf_switchAfter {α : Type*} (T : Nat) (before after : α) :
    prefixOf T (fun _ => before) = prefixOf T (switchAfter T before after) := by
  unfold prefixOf
  congr 1
  funext i
  simp [switchAfter, Nat.le_of_lt_succ i.isLt]

/-- A trace may record depth divided by a chosen scale. The measured property
is the lower bound at every size for the specified threshold. -/
theorem finite_depth_prefix_cannot_certify_asymptotic_krw (T : Nat) (c : ℝ)
    (cert : (Nat → ℝ) → Prop)
    (closed : Becoming.Kernel.Modal.Closed (fun a b => prefixOf T a = prefixOf T b) cert) :
    ¬ ((∀ tr, (∀ t, c < tr t) → cert tr) ∧ (∀ tr, cert tr → ∀ t, c < tr t)) := by
  apply (agree_refutes_exact_classifier (Agree := fun a b => prefixOf T a = prefixOf T b)
    (TailProp := fun tr => ∀ t, c < tr t) (prefixOf_switchAfter T (c + 1) c)
    (fun _ => lt_add_one c) ?_ cert closed).2.2
  intro h
  simpa [switchAfter] using h (T + 1)

theorem sound_prefix_monitor_passes_asymptotic_collapse (T : Nat) (c : ℝ)
    (refutes : List ℝ → Bool)
    (sound : ∀ tr, (∀ t, c < tr t) → refutes (prefixOf T tr) = false) :
    refutes (prefixOf T (switchAfter T (c + 1) c)) = false ∧
      switchAfter T (c + 1) c (T + 1) = c :=
  ⟨sound_prefix_monitor_passes_bad prefixOf T
    (prefixOf_switchAfter T (c + 1) c) (fun _ => lt_add_one c) refutes sound,
    if_neg (Nat.not_succ_le_self T)⟩

/-- Advantage readings live in [0,1]. Each nontrivial security budget admits
both a permanently secure reading and a delayed unit advantage. -/
abbrev Advantage := Set.Icc (0 : ℝ) 1

theorem finite_prf_audit_prefix_cannot_certify_asymptotic_security (T : Nat) (ε : ℝ)
    (lo : 0 ≤ ε) (hi : ε < 1) (cert : (Nat → Advantage) → Prop)
    (closed : Becoming.Kernel.Modal.Closed (fun a b => prefixOf T a = prefixOf T b) cert) :
    ¬ ((∀ tr, (∀ n, (tr n : ℝ) ≤ ε) → cert tr) ∧ (∀ tr, cert tr → ∀ n, (tr n : ℝ) ≤ ε)) := by
  let zero : Advantage := ⟨0, le_rfl, zero_le_one⟩
  let one : Advantage := ⟨1, zero_le_one, le_rfl⟩
  apply (agree_refutes_exact_classifier (Agree := fun a b => prefixOf T a = prefixOf T b)
    (TailProp := fun tr : Nat → Advantage => ∀ n, (tr n : ℝ) ≤ ε)
    (prefixOf_switchAfter T zero one) (fun _ => lo) ?_ cert closed).2.2
  intro h
  exact hi.not_ge (by simpa [switchAfter, one] using h (T + 1))

/-- The canonical chain supplies the useful, large truth-table test in the
Razborov–Rudich argument for the very same bounded circuit family. -/
theorem chain_test_natural_proofs_gap {n r : Nat} (hn : 1 ≤ n)
    (window : 4 * (2 ^ r - 1) < n) {κ : Type} [Fintype κ] [Nonempty κ]
    (C : κ → NegCircuit n) (budget : ∀ k, (C k).negCount ≤ r)
    (Dist : TruthTableProp n → Prop) (test : Dist (chainDistinguisher n r)) :
    0 < vacuumGap n r ∧ familyAcceptProb (fun k => (C k).eval) (chainDistinguisher n r) = 0 ∧
      vacuumGap n r ≤ distinguishAdvantage (fun k => (C k).eval) (chainDistinguisher n r) ∧
      ∀ ε < vacuumGap n r, ¬ IsPRFSecure (fun k => (C k).eval) Dist ε := by
  let Model : BoolFn n → Prop := fun f => ∃ circuit : NegCircuit n, circuit.negCount ≤ r ∧ circuit.eval = f
  have useful : IsUsefulAgainst Model (chainDistinguisher n r) := by
    rintro _ ⟨circuit, cost, rfl⟩
    exact decide_eq_false (no_prf_below_log_negations n r hn |>.1 circuit cost)
  have large : IsLarge (chainDistinguisher n r) (vacuumGap n r) := by
    have eq := uniform_chain_restriction n (fun b => decide (2 ^ r - 1 < bitChainDecreases b))
    simp only [decide_eq_true_eq] at eq
    simpa only [IsLarge, uniformAcceptProb, chainDistinguisher, decide_eq_true_eq,
      canonChain, ofFn_chainDecreases] using (uniform_chain_tail n r hn).trans_eq eq.symm
  have pos := ((vacuum_window_vs_prf_ceiling_dichotomy n hn).1 r window).1
  exact ⟨pos, razborov_rudich_breaks_prf (F := fun k => (C k).eval)
    (fun k => ⟨C k, budget k, rfl⟩) test useful large pos.le⟩

structure CompositionalDepthSystem where
  width : Nat
  formula : DeMorganFormula width
  negBudget : Nat
  prior : Fin 4 → ℝ
  loss : Fin 4 → ℝ

structure CompositionalDepthLaw (d : CompositionalDepthSystem) : Prop where
  parityCost : (∀ x, d.formula.eval x = parity d.width x) ∧ d.width * d.width ≤ d.formula.leaves
  tilt : (∑ u, d.prior u * d.loss u) < riskSensitiveValue Finset.univ d.prior d.loss 1 ∧
    riskSensitiveValue Finset.univ d.prior d.loss 1 ≤ riskSensitiveValue Finset.univ d.prior d.loss 2 ∧
    riskSensitiveValue Finset.univ d.prior d.loss 2 < 4
  inverter : (∀ x i, (fischerInverter d.width).eval x i = !(x i)) ∧
    (fischerInverter d.width).negCount = Nat.clog 2 (d.width + 1) ∧
    (fischerInverter d.width).size ≤ 24 * (d.width + 1) ^ 3
  vacuum : 0 < vacuumGap d.width d.negBudget
  breaksPRF : ∀ {κ : Type} [Fintype κ] [Nonempty κ] (C : κ → NegCircuit d.width),
    (∀ k, (C k).negCount ≤ d.negBudget) → ∀ Dist, Dist (chainDistinguisher d.width d.negBudget) →
      ∀ ε < vacuumGap d.width d.negBudget, ¬ IsPRFSecure (fun k => (C k).eval) Dist ε
  refutation : ∃ Λ v steps, ExtResProof (initialLedger (phpCNF d.width)) ((d.width+1)*d.width) Λ v steps ∧
    steps ≤ 20*d.width^4 ∧ ∅ ∈ Λ

noncomputable def compositionalDepthWitness {Pos F : Type} (p : Pos) (f : F) :
    OperationalSpace.MetaethicalFirewallWitness Pos F CompositionalDepthSystem where
  Law := CompositionalDepthLaw
  d := ⟨2, krw_parity_two_threshold.1.1.choose, 0, skewPrior, skewLoss⟩
  holds := {
    parityCost := ⟨krw_parity_two_threshold.1.1.choose_spec.2,
      (parity_formula_leaves_quadratic (by decide : 1 ≤ 2) _ krw_parity_two_threshold.1.1.choose_spec.2).1⟩
    tilt := kw_dv_monotone_theta_witness.2
    inverter := fischer_poly_inverter_exists 2
    vacuum := ((vacuum_window_vs_prf_ceiling_dichotomy 2 (by decide)).1 0 (by decide)).1
    breaksPRF := fun C budget Dist test => (chain_test_natural_proofs_gap
      (by decide : 1 ≤ 2) (by decide : 4 * (2 ^ 0 - 1) < 2) C budget Dist test).2.2.2
    refutation := php_extRes_poly_refutation 2 }
  p := p
  f := f
  adverseEval := fun _ t _ => t ≠ 0
  notUnrestricted := fun hall => hall (p, 0, f) rfl

theorem compositional_depth_firewall_not_entails {Pos F : Type} (p : Pos) (f : F) :
    let w := compositionalDepthWitness p f
    ¬ (∀ d' (sig : Pos → Nat → F → Prop), w.Law d' → Becoming.Unrestricted sig) ∧
      ¬ Becoming.Unrestricted w.adverseEval :=
  OperationalSpace.metaethical_firewall_universal (compositionalDepthWitness p f)

theorem compositional_depth_cannot_entail_target {V : Type*} (target : V → Prop)
    (v₀ : V) (fails : ¬ target v₀) : ¬ (∀ d v, CompositionalDepthLaw d → target v) :=
  Becoming.Kernel.Modal.ParamIndep.cannot_entail (law := fun d (_ : V) => CompositionalDepthLaw d)
    (fun _ _ _ h => h) (v := v₀) (compositionalDepthWitness () ()).holds fails

end CompositionalDepth
