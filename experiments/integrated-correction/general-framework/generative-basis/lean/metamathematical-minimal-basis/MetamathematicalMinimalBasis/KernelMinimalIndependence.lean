import Init
import Becoming.Kernel.Modal
import Becoming.Kernel.Diagonal
import Becoming.FinitePrefixFirewall

/-!
# Metamathematical Minimal Basis: Strict Independence of the Seven Mother Pillars

AI-written (Row `MMB1`, 7 December 2026). Pure `0`-axiom (`[]`, including zero `propext`,
zero `Classical.choice`, zero `Quot.sound`), `Init`-based metamathematical independence proof
for the seven structural pillars of the `Becoming` mother basis, importing only `Init` and the
invariant core modules `Becoming.Kernel.Modal`, `Becoming.Kernel.Diagonal`, and
`Becoming.FinitePrefixFirewall` (strictly disjoint from `KD1`-refactored modules).

## The Seven Irreducible Mother Pillars (`KernelPillarModel`)

1. **(P1) Modal Closure / Invariance (`PillarModalClosure`):**
   `m.inv m.initState ∧ Becoming.Kernel.Modal.Closed m.step m.inv`.
2. **(P2) Dissipative Balance Conservation (`PillarDissipativeBalance`):**
   Paired-additive storage balance along every transition `m.step x y`:
   `m.storage y + m.outRate x y ≤ m.storage x + m.inRate x y`.
3. **(P3) Finite-Counting Turnaround Deadline (`PillarTurnaroundDeadline`):**
   Discrete headroom starts strictly above `m.floor` and drops to or below `m.floor` at an
   explicit finite turnaround cut step `t ≤ m.turnBound` (while remaining above `m.floor`
   strictly prior to `t`).
4. **(P4) Local-to-Global Gluing Consistency (`PillarGluingConsistency`):**
   Parity-cycle gluing (`Becoming.Gluing.Cycle`-style): an `m.cycleLen`-step cycle with edge
   polarities `m.cyclePol` and closing polarity `m.cycleClose` admits a global context-free
   assignment `v : Nat → Bool`, constructively characterized by `cyclePolarity = false`
   (`cycle_gluing_iff_even`).
5. **(P5) Open Diagonal Unfolding (`PillarOpenDiagonal`):**
   `Becoming.Kernel.Diagonal.Moves (@Eq Bool) m.diagMove ∧`
   `Becoming.Kernel.Diagonal.Unfolds (@Eq Bool) m.diagMove m.stageFam`, guaranteeing never-closing
   diagonal gaps and non-return to earlier expressive scopes (`pillar5_never_returns`).
6. **(P6) Finite-Prefix Non-Certification (`PillarFinitePrefixNonCert`, `验 ⊭`):**
   Existence of two `Nat → Bool` trajectories sharing identical finite-prefix summary
   `m.prefixRead m.prefixHorizon` while splitting `m.EternalSafe`, refuting every sound
   prefix monitor (`pillar6_refutes_sound_monitor`, via `Becoming.FinitePrefixFirewall`).
7. **(P7) Evaluative Parametric Independence (`PillarEvaluativeIndep`, `独 ⊭`):**
   `Becoming.Kernel.Modal.ParamIndep m.dynLaw` together with a dynamical witness and rival
   counter-evaluation, proving `¬ (∀ d v, m.dynLaw d v → m.normTarget v)`
   (`pillar7_cannot_entail_normative`).

## Main Result (`kernel_seven_pillars_strictly_independent`)

Constructs an explicit finite inhabited model `model_all_holds` satisfying all seven pillars
simultaneously (`AllSevenPillarsHold model_all_holds`), together with seven explicit inhabited
finite countermodels `model_missing_P1` .. `model_missing_P7` each satisfying six pillars while
refuting the target pillar (`StrictSevenPillarIndependence`). This proves zero hidden logical
redundancy across the seven-pillar basis.

## Scope & Limitations (Rule 2)

Not proved and outside this formalization: empirical adequacy of any concrete physical,
biological, or neural system to `KernelPillarModel`; completeness of these seven axioms for all
downstream L2/L3 real-analytic theorems; or independence over restricted sub-classes of models
where extra coupling axioms are imposed by hand.
-/

namespace MetamathematicalMinimalBasis
namespace KernelMinimalIndependence

open Becoming.Kernel.Modal
open Becoming.Kernel.Diagonal
open Becoming.FinitePrefixFirewall

/-! ## 1. Self-Contained `Init`-Only Parity Cycle Gluing Helpers -/

/-- Boolean parity addition (`false` = even / equal, `true` = odd / differ). -/
def xorBool : Bool → Bool → Bool
  | false, b => b
  | true, b => !b

/-- Cumulative parity of `f 0, ..., f (n - 1)`. -/
def oddOverCount : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xorBool (f n) (oddOverCount n f)

/-- Total parity polarity of a cycle of `n + 1` claims (`0..n`). -/
def cyclePolarity (n : Nat) (pol : Nat → Bool) (close : Bool) : Bool :=
  xorBool close (oddOverCount n pol)

/-- Global context-free satisfaction of a cycle of equal (`false`) and differ (`true`) edges. -/
def CycleConsistent (n : Nat) (pol : Nat → Bool) (close : Bool) (v : Nat → Bool) : Prop :=
  (∀ k, k < n → xorBool (v k) (v (k + 1)) = pol k) ∧ xorBool (v n) (v 0) = close

theorem xorBool_self : ∀ b : Bool, xorBool b b = false
  | false => rfl
  | true => rfl

theorem xorBool_false : ∀ b : Bool, xorBool b false = b
  | false => rfl
  | true => rfl

theorem xorBool_telescope : ∀ a b c : Bool,
    xorBool (xorBool b c) (xorBool a b) = xorBool a c
  | false, false, false => rfl
  | false, false, true => rfl
  | false, true, false => rfl
  | false, true, true => rfl
  | true, false, false => rfl
  | true, false, true => rfl
  | true, true, false => rfl
  | true, true, true => rfl

theorem xorBool_cross : ∀ a b : Bool, xorBool (xorBool b a) (xorBool a b) = false
  | false, false => rfl
  | false, true => rfl
  | true, false => rfl
  | true, true => rfl

theorem xorBool_returns : ∀ a p : Bool, xorBool a (xorBool p a) = p
  | false, false => rfl
  | false, true => rfl
  | true, false => rfl
  | true, true => rfl

theorem xorBool_eq_of_false : ∀ c p : Bool, xorBool c p = false → p = c
  | false, false, _ => rfl
  | false, true, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h
  | true, true, _ => rfl

theorem oddOverCount_congr {f g : Nat → Bool} :
    ∀ {n : Nat}, (∀ k, k < n → f k = g k) → oddOverCount n f = oddOverCount n g
  | 0, _ => rfl
  | n + 1, h =>
    have hHead : f n = g n := h n (Nat.lt_succ_self n)
    have hTail : oddOverCount n f = oddOverCount n g :=
      oddOverCount_congr (fun k hk => h k (Nat.lt_succ_of_lt hk))
    show xorBool (f n) (oddOverCount n f) = xorBool (g n) (oddOverCount n g) from
      (congrArg (xorBool · (oddOverCount n f)) hHead).trans (congrArg (xorBool (g n)) hTail)

theorem oddOverCount_telescope (v : Nat → Bool) :
    ∀ n : Nat, oddOverCount n (fun k => xorBool (v k) (v (k + 1))) = xorBool (v 0) (v n)
  | 0 => (xorBool_self (v 0)).symm
  | n + 1 =>
    (congrArg (xorBool (xorBool (v n) (v (n + 1)))) (oddOverCount_telescope v n)).trans
      (xorBool_telescope (v 0) (v n) (v (n + 1)))

/-- Canonical cycle walk starting from `v 0 = false`. -/
def walkCycle (pol : Nat → Bool) (k : Nat) : Bool :=
  oddOverCount k pol

theorem walkCycle_meets_prefix (pol : Nat → Bool) (k : Nat) :
    xorBool (walkCycle pol k) (walkCycle pol (k + 1)) = pol k :=
  xorBool_returns (oddOverCount k pol) (pol k)

theorem walkCycle_meets_close {n : Nat} {pol : Nat → Bool} {close : Bool}
    (hEven : cyclePolarity n pol close = false) :
    xorBool (walkCycle pol n) (walkCycle pol 0) = close :=
  (xorBool_false (oddOverCount n pol)).trans (xorBool_eq_of_false close (oddOverCount n pol) hEven)

/-- **Constructive Parity-Cycle Gluing Dichotomy (`cycle_gluing_iff_even`, `0` axioms):**
A parity cycle admits a global context-free assignment iff its net polarity is even (`false`). -/
theorem cycle_gluing_iff_even (n : Nat) (pol : Nat → Bool) (close : Bool) :
    (∃ v : Nat → Bool, CycleConsistent n pol close v) ↔ cyclePolarity n pol close = false :=
  ⟨fun ⟨v, hEdges, hClose⟩ =>
     have hCount : oddOverCount n pol = xorBool (v 0) (v n) :=
       (oddOverCount_congr (fun k hk => (hEdges k hk).symm)).trans (oddOverCount_telescope v n)
     have hPol : cyclePolarity n pol close =
         xorBool (xorBool (v n) (v 0)) (xorBool (v 0) (v n)) :=
       (congrArg (xorBool · (oddOverCount n pol)) hClose.symm).trans
         (congrArg (xorBool (xorBool (v n) (v 0))) hCount)
     hPol.trans (xorBool_cross (v 0) (v n)),
   fun hEven =>
     ⟨walkCycle pol, fun k _ => walkCycle_meets_prefix pol k, walkCycle_meets_close hEven⟩⟩

/-! ## 2. Seven-Pillar Mother Basis Model & Pillar Definitions -/

set_option genInjectivity false in
/-- Structural model interface carrying the components of the seven mother-basis pillars. -/
structure KernelPillarModel where
  State : Type
  initState : State
  step : State → State → Prop
  inv : State → Prop
  storage : State → Nat
  inRate : State → State → Nat
  outRate : State → State → Nat
  headroom : Nat → Nat
  floor : Nat
  turnBound : Nat
  cycleLen : Nat
  cyclePol : Nat → Bool
  cycleClose : Bool
  diagMove : Bool → Bool
  stageFam : Nat → Nat → Nat → Bool
  PrefixCode : Type
  prefixHorizon : Nat
  prefixRead : Nat → (Nat → Bool) → PrefixCode
  EternalSafe : (Nat → Bool) → Prop
  Dyn : Type
  Eval : Type
  dynWitness : Dyn
  evalWitness : Eval
  evalRival : Eval
  dynLaw : Dyn → Eval → Prop
  normTarget : Eval → Prop

/-- (P1) Modal Closure / Invariance (`Becoming.Kernel.Modal.Closed`). -/
def PillarModalClosure (m : KernelPillarModel) : Prop :=
  m.inv m.initState ∧ Closed m.step m.inv

/-- (P2) Dissipative Balance Conservation along every step. -/
def PillarDissipativeBalance (m : KernelPillarModel) : Prop :=
  ∀ x y, m.step x y → m.storage y + m.outRate x y ≤ m.storage x + m.inRate x y

/-- (P3) Finite-Counting Turnaround Deadline (`CutAt`-style discrete headroom drop). -/
def PillarTurnaroundDeadline (m : KernelPillarModel) : Prop :=
  m.floor < m.headroom 0 ∧
    ∃ t, t ≤ m.turnBound ∧ m.headroom t ≤ m.floor ∧ ∀ s, s < t → m.floor < m.headroom s

/-- (P4) Local-to-Global Gluing Consistency (`Becoming.Gluing` parity-free cycle). -/
def PillarGluingConsistency (m : KernelPillarModel) : Prop :=
  ∃ v : Nat → Bool, CycleConsistent m.cycleLen m.cyclePol m.cycleClose v

/-- (P5) Open Diagonal Unfolding (`Becoming.Kernel.Diagonal`-style never-closing extension). -/
def PillarOpenDiagonal (m : KernelPillarModel) : Prop :=
  Moves (@Eq Bool) m.diagMove ∧ Unfolds (@Eq Bool) m.diagMove m.stageFam

/-- (P6) Finite-Prefix Non-Certification (`验 ⊭`, `FinitePrefixFirewall`). -/
def PillarFinitePrefixNonCert (m : KernelPillarModel) : Prop :=
  ∃ tGood tBad : Nat → Bool,
    m.prefixRead m.prefixHorizon tGood = m.prefixRead m.prefixHorizon tBad ∧
      m.EternalSafe tGood ∧ ¬ m.EternalSafe tBad

/-- (P7) Evaluative Parametric Independence (`独 ⊭`, `Modal.ParamIndep`). -/
def PillarEvaluativeIndep (m : KernelPillarModel) : Prop :=
  ParamIndep m.dynLaw ∧ m.dynLaw m.dynWitness m.evalWitness ∧ ¬ m.normTarget m.evalRival

/-! ## 3. Core Bridge Theorems Connecting Pillars to Kernel Modules -/

/-- Pillar 4 holds iff the model's cycle polarity is even (`false`). -/
theorem pillar4_iff_even_cycle (m : KernelPillarModel) :
    PillarGluingConsistency m ↔ cyclePolarity m.cycleLen m.cyclePol m.cycleClose = false :=
  cycle_gluing_iff_even m.cycleLen m.cyclePol m.cycleClose

/-- Pillar 5 entails non-return and novelty of diagonal gaps across all stages (`Diagonal.Unfolds`). -/
theorem pillar5_never_returns {m : KernelPillarModel} (h5 : PillarOpenDiagonal m) (n k : Nat) :
    (¬ Says (@Eq Bool) (m.stageFam n) (gap m.diagMove (m.stageFam (n + k)))) ∧
      (¬ ∀ g, Says (@Eq Bool) (m.stageFam (n + 1 + k)) g → Says (@Eq Bool) (m.stageFam n) g) :=
  ⟨h5.2.gap_new h5.1 n k, h5.2.never_returns h5.1 n k⟩

/-- Pillar 6 refutes every sound finite-prefix Boolean monitor and exact prefix-closed classifier
via `Becoming.FinitePrefixFirewall`. -/
theorem pillar6_refutes_sound_monitor {m : KernelPillarModel} (h6 : PillarFinitePrefixNonCert m) :
    (∀ (monitor : m.PrefixCode → Bool),
        (∀ t, m.EternalSafe t → monitor (m.prefixRead m.prefixHorizon t) = false) →
        ∃ tBad, ¬ m.EternalSafe tBad ∧ monitor (m.prefixRead m.prefixHorizon tBad) = false) ∧
      (∀ cert : (Nat → Bool) → Prop,
        Closed (fun a b => m.prefixRead m.prefixHorizon a = m.prefixRead m.prefixHorizon b) cert →
        ¬ ((∀ t, m.EternalSafe t → cert t) ∧ (∀ t, cert t → m.EternalSafe t))) :=
  match h6 with
  | ⟨_, tBad, hAgree, hYes, hNo⟩ =>
    ⟨fun monitor hSound =>
       ⟨tBad, hNo, sound_prefix_monitor_passes_bad m.prefixRead m.prefixHorizon hAgree hYes monitor hSound⟩,
     fun cert hClosed =>
       (agree_refutes_exact_classifier (U := Nat → Bool)
         (Agree := fun a b => m.prefixRead m.prefixHorizon a = m.prefixRead m.prefixHorizon b)
         hAgree hYes hNo cert hClosed).2.2⟩

/-- Pillar 7 proves dynamical laws cannot entail the normative target (`ParamIndep.cannot_entail`). -/
theorem pillar7_cannot_entail_normative {m : KernelPillarModel} (h7 : PillarEvaluativeIndep m) :
    ¬ (∀ d v, m.dynLaw d v → m.normTarget v) :=
  h7.1.cannot_entail h7.2.1 h7.2.2

/-! ## 4. Named Witness Structures (`Gate 3b`-Compliant) -/

/-- Named witness that all seven mother-basis pillars hold simultaneously on `m`. -/
structure AllSevenPillarsHold (m : KernelPillarModel) : Prop where
  p1 : PillarModalClosure m
  p2 : PillarDissipativeBalance m
  p3 : PillarTurnaroundDeadline m
  p4 : PillarGluingConsistency m
  p5 : PillarOpenDiagonal m
  p6 : PillarFinitePrefixNonCert m
  p7 : PillarEvaluativeIndep m

/-- Separating countermodel witness: P1 fails while P2..P7 hold. -/
structure MissingOnlyP1 (m : KernelPillarModel) : Prop where
  refutes_p1 : ¬ PillarModalClosure m
  p2 : PillarDissipativeBalance m
  p3 : PillarTurnaroundDeadline m
  p4 : PillarGluingConsistency m
  p5 : PillarOpenDiagonal m
  p6 : PillarFinitePrefixNonCert m
  p7 : PillarEvaluativeIndep m

/-- Separating countermodel witness: P2 fails while P1, P3..P7 hold. -/
structure MissingOnlyP2 (m : KernelPillarModel) : Prop where
  p1 : PillarModalClosure m
  refutes_p2 : ¬ PillarDissipativeBalance m
  p3 : PillarTurnaroundDeadline m
  p4 : PillarGluingConsistency m
  p5 : PillarOpenDiagonal m
  p6 : PillarFinitePrefixNonCert m
  p7 : PillarEvaluativeIndep m

/-- Separating countermodel witness: P3 fails while P1, P2, P4..P7 hold. -/
structure MissingOnlyP3 (m : KernelPillarModel) : Prop where
  p1 : PillarModalClosure m
  p2 : PillarDissipativeBalance m
  refutes_p3 : ¬ PillarTurnaroundDeadline m
  p4 : PillarGluingConsistency m
  p5 : PillarOpenDiagonal m
  p6 : PillarFinitePrefixNonCert m
  p7 : PillarEvaluativeIndep m

/-- Separating countermodel witness: P4 fails while P1..P3, P5..P7 hold. -/
structure MissingOnlyP4 (m : KernelPillarModel) : Prop where
  p1 : PillarModalClosure m
  p2 : PillarDissipativeBalance m
  p3 : PillarTurnaroundDeadline m
  refutes_p4 : ¬ PillarGluingConsistency m
  p5 : PillarOpenDiagonal m
  p6 : PillarFinitePrefixNonCert m
  p7 : PillarEvaluativeIndep m

/-- Separating countermodel witness: P5 fails while P1..P4, P6, P7 hold. -/
structure MissingOnlyP5 (m : KernelPillarModel) : Prop where
  p1 : PillarModalClosure m
  p2 : PillarDissipativeBalance m
  p3 : PillarTurnaroundDeadline m
  p4 : PillarGluingConsistency m
  refutes_p5 : ¬ PillarOpenDiagonal m
  p6 : PillarFinitePrefixNonCert m
  p7 : PillarEvaluativeIndep m

/-- Separating countermodel witness: P6 fails while P1..P5, P7 hold. -/
structure MissingOnlyP6 (m : KernelPillarModel) : Prop where
  p1 : PillarModalClosure m
  p2 : PillarDissipativeBalance m
  p3 : PillarTurnaroundDeadline m
  p4 : PillarGluingConsistency m
  p5 : PillarOpenDiagonal m
  refutes_p6 : ¬ PillarFinitePrefixNonCert m
  p7 : PillarEvaluativeIndep m

/-- Separating countermodel witness: P7 fails while P1..P6 hold. -/
structure MissingOnlyP7 (m : KernelPillarModel) : Prop where
  p1 : PillarModalClosure m
  p2 : PillarDissipativeBalance m
  p3 : PillarTurnaroundDeadline m
  p4 : PillarGluingConsistency m
  p5 : PillarOpenDiagonal m
  p6 : PillarFinitePrefixNonCert m
  refutes_p7 : ¬ PillarEvaluativeIndep m

/-! ## 5. Explicit Finite Inhabited Models (`model_all_holds` and `model_missing_P1`..`P7`) -/

/-- Canonical finite inhabited model satisfying all seven pillars simultaneously. -/
def model_all_holds : KernelPillarModel where
  State := Bool
  initState := false
  step := fun a b => a = false ∧ b = true
  inv := fun _ => True
  storage := fun (s : Bool) => cond s 0 1
  inRate := fun _ _ => 0
  outRate := fun _ _ => 1
  headroom := fun t => match t with
    | 0 => 1
    | _ + 1 => 0
  floor := 0
  turnBound := 1
  cycleLen := 2
  cyclePol := fun _ => false
  cycleClose := false
  diagMove := fun b => !b
  stageFam := unfolding
  PrefixCode := Bool
  prefixHorizon := 1
  prefixRead := fun _ t => t 0
  EternalSafe := fun t => ∀ n, t n = true
  Dyn := Unit
  Eval := Bool
  dynWitness := ()
  evalWitness := true
  evalRival := false
  dynLaw := fun _ _ => True
  normTarget := fun v => v = true

/-- Countermodel violating only P1 (`Modal Closure`): `inv` holds at `false` and breaks at `true`. -/
def model_missing_P1 : KernelPillarModel :=
  { model_all_holds with inv := fun s => s = false }

/-- Countermodel violating only P2 (`Dissipative Balance`): `storage true = 2` on `0` inflow. -/
def model_missing_P2 : KernelPillarModel :=
  { model_all_holds with storage := fun (s : Bool) => cond s 2 0 }

/-- Countermodel violating only P3 (`Turnaround Deadline`): headroom remains constant at `1 > 0`. -/
def model_missing_P3 : KernelPillarModel :=
  { model_all_holds with headroom := fun _ => 1 }

/-- Countermodel violating only P4 (`Gluing Consistency`): frustrated 3-cycle of differ edges. -/
def model_missing_P4 : KernelPillarModel :=
  { model_all_holds with cyclePol := fun _ => true, cycleClose := true }

/-- Countermodel violating only P5 (`Open Diagonal`): identity endomap with static family. -/
def model_missing_P5 : KernelPillarModel :=
  { model_all_holds with diagMove := fun b => b, stageFam := fun _ _ _ => false }

/-- Countermodel violating only P6 (`Finite-Prefix Non-Certification`): horizon-1 exact property. -/
def model_missing_P6 : KernelPillarModel :=
  { model_all_holds with EternalSafe := fun t => t 0 = true }

/-- Countermodel violating only P7 (`Evaluative Independence`): `dynLaw` restricts `Eval` to `true`. -/
def model_missing_P7 : KernelPillarModel :=
  { model_all_holds with dynLaw := fun _ v => v = true }

/-! ## 6. Verification of `model_all_holds` and Pairwise Separating Refutations -/

theorem model_all_holds_p1 : PillarModalClosure model_all_holds :=
  ⟨trivial, fun _ _ _ _ => trivial⟩

theorem model_all_holds_p2 : PillarDissipativeBalance model_all_holds :=
  fun _ _ ⟨hx, hy⟩ => hx.symm ▸ hy.symm ▸ Nat.le_refl 1

theorem model_all_holds_p3 : PillarTurnaroundDeadline model_all_holds :=
  ⟨Nat.zero_lt_one,
   ⟨1, Nat.le_refl 1, Nat.le_refl 0, fun s hs => match s, hs with
     | 0, _ => Nat.zero_lt_one
     | _ + 1, hs => absurd hs (Nat.not_lt_of_le (Nat.succ_le_succ (Nat.zero_le _)))⟩⟩

theorem model_all_holds_p4 : PillarGluingConsistency model_all_holds :=
  ⟨fun _ => false, fun _ _ => rfl, rfl⟩

theorem model_all_holds_p5 : PillarOpenDiagonal model_all_holds :=
  ⟨flip_moves, unfolding_unfolds⟩

theorem model_all_holds_p6 : PillarFinitePrefixNonCert model_all_holds :=
  ⟨fun _ => true,
   fun n => match n with | 0 => true | _ + 1 => false,
   rfl,
   fun _ => rfl,
   fun hAll => Bool.noConfusion (hAll 1)⟩

theorem model_all_holds_p7 : PillarEvaluativeIndep model_all_holds :=
  ⟨fun _ _ _ _ => trivial, trivial, fun h => Bool.noConfusion h⟩

/-- Explicit proof that all seven pillars hold simultaneously on `model_all_holds`. -/
theorem model_all_holds_satisfies_all : AllSevenPillarsHold model_all_holds where
  p1 := model_all_holds_p1
  p2 := model_all_holds_p2
  p3 := model_all_holds_p3
  p4 := model_all_holds_p4
  p5 := model_all_holds_p5
  p6 := model_all_holds_p6
  p7 := model_all_holds_p7

theorem model_missing_P1_refutes : ¬ PillarModalClosure model_missing_P1 :=
  fun ⟨hInit, hClosed⟩ =>
    Bool.noConfusion (hClosed false hInit true ⟨rfl, rfl⟩)

theorem model_missing_P2_refutes : ¬ PillarDissipativeBalance model_missing_P2 :=
  fun hBal => Nat.not_succ_le_zero 2 (hBal false true ⟨rfl, rfl⟩)

theorem model_missing_P3_refutes : ¬ PillarTurnaroundDeadline model_missing_P3 :=
  fun ⟨_, ⟨_, _, hLe, _⟩⟩ => Nat.not_succ_le_zero 0 hLe

theorem model_missing_P4_refutes : ¬ PillarGluingConsistency model_missing_P4 :=
  fun hGlue =>
    have hEven : cyclePolarity 2 (fun _ => true) true = false :=
      (pillar4_iff_even_cycle model_missing_P4).mp hGlue
    Bool.noConfusion hEven

theorem model_missing_P5_refutes : ¬ PillarOpenDiagonal model_missing_P5 :=
  fun ⟨hMoves, _⟩ => hMoves true rfl

theorem model_missing_P6_refutes : ¬ PillarFinitePrefixNonCert model_missing_P6 :=
  fun ⟨_, _, hAgree, hYes, hNo⟩ =>
    hNo (hAgree.symm.trans hYes)

theorem model_missing_P7_refutes : ¬ PillarEvaluativeIndep model_missing_P7 :=
  fun ⟨hInd, hWitness, _⟩ =>
    Bool.noConfusion (hInd () true false hWitness)

theorem model_missing_P1_witness : MissingOnlyP1 model_missing_P1 where
  refutes_p1 := model_missing_P1_refutes
  p2 := model_all_holds_p2
  p3 := model_all_holds_p3
  p4 := model_all_holds_p4
  p5 := model_all_holds_p5
  p6 := model_all_holds_p6
  p7 := model_all_holds_p7

theorem model_missing_P2_witness : MissingOnlyP2 model_missing_P2 where
  p1 := model_all_holds_p1
  refutes_p2 := model_missing_P2_refutes
  p3 := model_all_holds_p3
  p4 := model_all_holds_p4
  p5 := model_all_holds_p5
  p6 := model_all_holds_p6
  p7 := model_all_holds_p7

theorem model_missing_P3_witness : MissingOnlyP3 model_missing_P3 where
  p1 := model_all_holds_p1
  p2 := model_all_holds_p2
  refutes_p3 := model_missing_P3_refutes
  p4 := model_all_holds_p4
  p5 := model_all_holds_p5
  p6 := model_all_holds_p6
  p7 := model_all_holds_p7

theorem model_missing_P4_witness : MissingOnlyP4 model_missing_P4 where
  p1 := model_all_holds_p1
  p2 := model_all_holds_p2
  p3 := model_all_holds_p3
  refutes_p4 := model_missing_P4_refutes
  p5 := model_all_holds_p5
  p6 := model_all_holds_p6
  p7 := model_all_holds_p7

theorem model_missing_P5_witness : MissingOnlyP5 model_missing_P5 where
  p1 := model_all_holds_p1
  p2 := model_all_holds_p2
  p3 := model_all_holds_p3
  p4 := model_all_holds_p4
  refutes_p5 := model_missing_P5_refutes
  p6 := model_all_holds_p6
  p7 := model_all_holds_p7

theorem model_missing_P6_witness : MissingOnlyP6 model_missing_P6 where
  p1 := model_all_holds_p1
  p2 := model_all_holds_p2
  p3 := model_all_holds_p3
  p4 := model_all_holds_p4
  p5 := model_all_holds_p5
  refutes_p6 := model_missing_P6_refutes
  p7 := model_all_holds_p7

theorem model_missing_P7_witness : MissingOnlyP7 model_missing_P7 where
  p1 := model_all_holds_p1
  p2 := model_all_holds_p2
  p3 := model_all_holds_p3
  p4 := model_all_holds_p4
  p5 := model_all_holds_p5
  p6 := model_all_holds_p6
  refutes_p7 := model_missing_P7_refutes

/-- **Master Independence Witness (`StrictSevenPillarIndependence`):**
Named `Prop` structure certifying simultaneous consistency (`model_all_holds`) and all seven
separating countermodels (`model_missing_P1` .. `model_missing_P7`). -/
structure StrictSevenPillarIndependence : Prop where
  all_hold : AllSevenPillarsHold model_all_holds
  missing_p1 : MissingOnlyP1 model_missing_P1
  missing_p2 : MissingOnlyP2 model_missing_P2
  missing_p3 : MissingOnlyP3 model_missing_P3
  missing_p4 : MissingOnlyP4 model_missing_P4
  missing_p5 : MissingOnlyP5 model_missing_P5
  missing_p6 : MissingOnlyP6 model_missing_P6
  missing_p7 : MissingOnlyP7 model_missing_P7

/-- **Strict Logical Independence of the Seven Mother-Basis Pillars
(`kernel_seven_pillars_strictly_independent`, `0` axioms):**
Every subset of six pillars fails to entail the seventh, while all seven are jointly consistent
in an inhabited finite model. -/
theorem kernel_seven_pillars_strictly_independent : StrictSevenPillarIndependence where
  all_hold := model_all_holds_satisfies_all
  missing_p1 := model_missing_P1_witness
  missing_p2 := model_missing_P2_witness
  missing_p3 := model_missing_P3_witness
  missing_p4 := model_missing_P4_witness
  missing_p5 := model_missing_P5_witness
  missing_p6 := model_missing_P6_witness
  missing_p7 := model_missing_P7_witness

end KernelMinimalIndependence
end MetamathematicalMinimalBasis
