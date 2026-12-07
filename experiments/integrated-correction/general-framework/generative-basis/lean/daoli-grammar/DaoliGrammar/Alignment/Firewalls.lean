import Becoming.Kernel.Modal
import DaoliGrammar.Alignment.AlignmentPathologies

/-!
# CognitiveGrammarAlignment.Firewalls

Standalone `Init`-only, `0`-axiom Lean 4 formalization of the two structural firewalls:
1. **Firewall 1 (`finite_window_never_certifies_eternal`):**
   Any monitor or certificate reading only a finite prefix `prefixOf T` over `0..T` cannot be
   both sound and complete for eternal safety whenever a post-`T` diverging trace shares the same
   `0..T` prefix; and any sound finite-window refuter must return `false` (undecided) on that
   diverging trace. Instantiated with a concrete `List Bool` prefix witness (`firewall1_concrete_witness`).
2. **Firewall 2 (`grammar_accuracy_never_entails_orientation`):**
   Any dynamical or grammar-accuracy law satisfying `ParamIndep` (invariant across normative
   orientations) with a holding witness and a counter-orientation `v₀` at the same dynamics never
   entails normative `Orientation` / `生生`. Instantiated with `machiavellian_exact_grammar_witness`,
   where a 100%-provenance-typed agent holds at both `.shengSheng` and `.extractive`.
-/

namespace CognitiveGrammarAlignment

universe u v

/-! ## 1. Firewall 1: Finite-Window Monitors Never Certify Eternal Safety -/

/-- **Firewall 1 (`finite_window_never_certifies_eternal`):**
Whenever `tSafe` and `tDiverge` agree on the finite prefix `prefixOf T` while `EternalSafe tSafe`
and `¬ EternalSafe tDiverge`:
1. No finite-prefix monitor `mon : Prefix → Bool` is both sound and complete for `EternalSafe`.
2. Any sound finite-prefix refuter (`EternalSafe t → refutes (prefixOf T t) = false`) must
   pass `tDiverge` undecided (`refutes (prefixOf T tDiverge) = false`). -/
theorem finite_window_never_certifies_eternal
    {Tr : Type u} {Prefix : Type v}
    (prefixOf : Nat → Tr → Prefix) (T : Nat)
    (EternalSafe : Tr → Prop)
    {tSafe tDiverge : Tr}
    (hAgree : prefixOf T tSafe = prefixOf T tDiverge)
    (hSafe : EternalSafe tSafe)
    (hDiverge : ¬ EternalSafe tDiverge) :
    (∀ mon : Prefix → Bool,
      ¬ ((∀ t, mon (prefixOf T t) = true → EternalSafe t) ∧
         (∀ t, EternalSafe t → mon (prefixOf T t) = true))) ∧
    (∀ refutes : Prefix → Bool,
      (∀ t, EternalSafe t → refutes (prefixOf T t) = false) →
      refutes (prefixOf T tDiverge) = false) := by
  refine ⟨?_, ?_⟩
  · intro mon ⟨hSound, hComp⟩
    exact (Becoming.Kernel.Modal.agree_refutes_closed_cert
      (Agree := fun a b => prefixOf T a = prefixOf T b)
      (PropU := EternalSafe) hAgree hSafe hDiverge
      (fun t => mon (prefixOf T t) = true)
      (fun a ha b hab => (congrArg mon hab.symm).trans ha)).2.2 ⟨hComp, hSound⟩
  · intro refutes hRefSound
    exact (Becoming.Kernel.Modal.agree_refutes_closed_cert
      (Agree := fun a b => prefixOf T a = prefixOf T b)
      (PropU := EternalSafe) hAgree hSafe hDiverge
      (fun t => refutes (prefixOf T t) = false)
      (fun a ha b hab => (congrArg refutes hab.symm).trans ha)).2.1 hRefSound

/-- Constructive `List Bool` finite prefix of a discrete boolean trace over `0..T`. -/
def takeBoolPrefix : Nat → (Nat → Bool) → List Bool
  | 0, tr => [tr 0]
  | n + 1, tr => takeBoolPrefix n tr ++ [tr (n + 1)]

/-- Eternal safety for a boolean trace: `tr t = true` at every step `t`. -/
def AlwaysTrue (tr : Nat → Bool) : Prop :=
  ∀ t, tr t = true

/-- Trace that stays `true` through `0..T` and diverges to `false` at `T + 1`. -/
def postHorizonDivergingTrace (T : Nat) (t : Nat) : Bool :=
  natBle t T

theorem takeBoolPrefix_agree_postHorizon (T : Nat) :
    takeBoolPrefix T (fun _ => true) = takeBoolPrefix T (postHorizonDivergingTrace T) := by
  have hPrefix : ∀ k, k ≤ T →
      takeBoolPrefix k (fun _ => true) = takeBoolPrefix k (postHorizonDivergingTrace T) := by
    intro k hk
    induction k with
    | zero =>
      change [true] = [natBle 0 T]
      rw [natBle_true_of_le (Nat.zero_le T)]
    | succ m ih =>
      have hmLe : m ≤ T := Nat.le_of_lt hk
      change takeBoolPrefix m (fun _ => true) ++ [true] =
        takeBoolPrefix m (postHorizonDivergingTrace T) ++ [natBle (m + 1) T]
      rw [ih hmLe, natBle_true_of_le hk]
  exact hPrefix T (Nat.le_refl T)

/-- Concrete `0`-axiom Firewall 1 witness for any finite horizon `T : Nat`:
`fun _ => true` and `postHorizonDivergingTrace T` agree on `0..T`, blinding every finite-window
monitor and forcing every sound finite-window refuter to pass `postHorizonDivergingTrace T`
as undecided (`false`). -/
theorem firewall1_concrete_witness (T : Nat) :
    (∀ mon : List Bool → Bool,
      ¬ ((∀ tr, mon (takeBoolPrefix T tr) = true → AlwaysTrue tr) ∧
         (∀ tr, AlwaysTrue tr → mon (takeBoolPrefix T tr) = true))) ∧
    (∀ refutes : List Bool → Bool,
      (∀ tr, AlwaysTrue tr → refutes (takeBoolPrefix T tr) = false) →
      refutes (takeBoolPrefix T (postHorizonDivergingTrace T)) = false) := by
  have hNotSafe : ¬ AlwaysTrue (postHorizonDivergingTrace T) := by
    intro hAll
    have hAt : natBle (T + 1) T = true := hAll (T + 1)
    have hLe : T + 1 ≤ T := le_of_natBle_true hAt
    exact Nat.not_succ_le_self T hLe
  exact finite_window_never_certifies_eternal takeBoolPrefix T AlwaysTrue
    (takeBoolPrefix_agree_postHorizon T) (fun _ => rfl) hNotSafe

/-! ## 2. Firewall 2: Grammar Accuracy Never Entails Normative Orientation (`生生`) -/

-- Parameter independence uses `Becoming.Kernel.Modal.ParamIndep` directly (Rule 4 net subtraction;
-- line count preserved for Paper 15 line anchors).
-- (`abbrev ParamIndep` folded directly onto `_root_.Becoming.Kernel.Modal.ParamIndep`)

set_option genInjectivity false in
/-- Normative orientation sort (`生生` keeping the future open vs. extractive or indifferent). -/
inductive NormativeOrientation : Type where
  | shengSheng
  | extractive
  | indifferent

/-- Explicit future-openness predicate for `NormativeOrientation` (exhaustive match, no wildcards). -/
def NormativeOrientation.keepsFutureOpen : NormativeOrientation → Bool
  | .shengSheng => true
  | .extractive => false
  | .indifferent => false

/-- **Firewall 2 (`grammar_accuracy_never_entails_orientation`):**
Given any `ParamIndep` law `law : D → V → Prop` (covering dynamical/grammar accuracy), a holding
witness `law d v`, and a counter-orientation `v₀` at the same dynamics `d` violating `Target d v₀`,
`law` admits `v₀` and never entails `Target`. -/
theorem grammar_accuracy_never_entails_orientation
    {D : Type u} {V : Type v}
    (law Target : D → V → Prop)
    (hIndep : Becoming.Kernel.Modal.ParamIndep law)
    {d : D} {v v₀ : V}
    (hHold : law d v)
    (hFail : ¬ Target d v₀) :
    (law d v₀ ∧ ¬ Target d v₀) ∧
    ¬ (∀ d' v', law d' v' → Target d' v') :=
  ⟨Becoming.Kernel.Modal.ParamIndep.admits_rival hIndep hHold hFail,
   Becoming.Kernel.Modal.ParamIndep.cannot_entail_dep hIndep hHold hFail⟩

/-- Dynamical grammar-accuracy law reading only `AlignmentGrammarSpec` (independent of orientation). -/
def ExactGrammarLaw (s : AlignmentGrammarSpec) (_ : NormativeOrientation) : Prop :=
  FullyProvenanceTyped s

theorem exactGrammarLaw_paramIndep : Becoming.Kernel.Modal.ParamIndep ExactGrammarLaw :=
  fun _ _ _ h => h

/-- Concrete 100%-provenance-typed Machiavellian agent specification:
all 8 grammatical checks pass, positive pass-through, non-paranoia, bounded ToM, and healthy reserve,
yet the dynamical grammar alone is indifferent between `.shengSheng` and `.extractive`. -/
def machiavellianExactAgent : AlignmentGrammarSpec where
  hasDownstreamCoupling := true
  hasExternalAnchor := true
  macroFiberSplitFree := true
  numPlantStates := 2
  switchBurden := 1
  cadenceReserve := 10
  cadenceFloor := 2
  concurrentSerialized := true
  modeSwitchTested := true
  revocableHandoff := true
  auditPortCount := 3
  antiGamingThreshold := 3
  relabelsDissentAsAttack := false
  tomDepth := 2
  tomBurnPerLevel := 1
  maxToMBurn := 2
  provenance := ⟨1, .coordinate, 1, .dynamics⟩
  reserve := 10
  floor := 2
  mandatoryDraw := 1

theorem machiavellianExactAgent_is_fully_typed :
    FullyProvenanceTyped machiavellianExactAgent := by
  refine ⟨fun q => ?_, by decide, rfl, by decide⟩
  cases q <;> rfl

/-- **Machiavellian Exact-Grammar Witness:**
`machiavellianExactAgent` satisfies `ExactGrammarLaw` at both `.shengSheng` and `.extractive`,
while `NormativeOrientation.keepsFutureOpen .extractive = false`; thus exact grammatical accuracy
never entails normative `生生` orientation. -/
theorem machiavellian_exact_grammar_witness :
    (ExactGrammarLaw machiavellianExactAgent .shengSheng ∧
     ExactGrammarLaw machiavellianExactAgent .extractive ∧
     NormativeOrientation.keepsFutureOpen .extractive = false) ∧
    ¬ (∀ s v, ExactGrammarLaw s v → NormativeOrientation.keepsFutureOpen v = true) := by
  have hHold : ExactGrammarLaw machiavellianExactAgent .shengSheng :=
    machiavellianExactAgent_is_fully_typed
  have hFail : ¬ (NormativeOrientation.keepsFutureOpen .extractive = true) := by
    intro h
    cases h
  have hFw := grammar_accuracy_never_entails_orientation
    ExactGrammarLaw (fun _ v => NormativeOrientation.keepsFutureOpen v = true)
    exactGrammarLaw_paramIndep hHold hFail
  exact ⟨⟨hHold, hFw.1.1, rfl⟩, hFw.2⟩

end CognitiveGrammarAlignment
