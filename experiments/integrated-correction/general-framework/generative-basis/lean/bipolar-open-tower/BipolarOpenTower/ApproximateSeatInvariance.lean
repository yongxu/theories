import Becoming.Prelude
import Becoming.CoreHelpers
import GenerativeCore
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.Enriched
import Becoming.Grammar

/-!
# Approximate Seat Invariance & Lax Simulation (`BipolarOpenTower.ApproxSeat`)

AI-written (Row BOT1, 7 December 2026). Pure `0`-axiom, `Init`-only L1/L3 module
depending only on precompiled `0`-axiom `Becoming` modules (zero `Mathlib`, zero `propext`,
zero `Classical.choice`, zero `Quot.sound`, zero `sorry`).

Packages bidirectional/absorbing `Becoming.Kernel.Enriched.VSimulation` (`ApproxSeatSim`) over
an `OrderedScale V`:
1. Zero-excursion limit (`approxSeat_zero_recovers_exact_bisim`, `approxSeat_two_way_recovers_weihe`,
   `approxSeat_endo_zero_in_weihe`) recovers exact forward/backward step simulation and
   compatibility with `Becoming.Grammar.«位核»` and `Becoming.Grammar.«核»`.
2. Absorbing-radius transfer (`approxSeat_absorbing_preserves_gfp`, `approxSeat_absorbing_closed`,
   `approxSeat_trace_within_radius`) lifts `Modal.Gfp` viability across bounded excursion tubes
   via `VSimulation.absorbing_radius_transfer`.
3. Supercritical drift witnesses (`supercritical_drift_escapes_seat_tube`,
   `supercritical_gain_cannot_close_tube`) exhibit an explicit `Nat` witness (`gain r := r + 1`)
   escaping any finite `radius` in `radius + 1` steps and refuting `ScaleTube` closure.

Not proved and outside the scope of this formalism: empirical calibration of `near`, `gain`, or
`radius` on physical or neural substrates, or normative selection among viable seat trajectories.
-/

namespace BipolarOpenTower.ApproxSeat

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.Kernel.Enriched

universe u v w z q

/-! ## 1. Bidirectional Absorbing Seat Simulation (`ApproxSeatSim`) -/

/-- Bidirectional `V`-enriched lax simulation between processes `P` and `R` equipped with an
absorbing excursion threshold `radius : V`. -/
structure ApproxSeatSim {V : Type u} (M : OrderedScale V)
    {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    (P : Process S A) (R : Process Q B) where
  fwd : VSimulation M P R
  bwd : VSimulation M R P
  radius : V
  fwd_absorb : ∀ {r : V}, M.le r radius → M.le (fwd.gain r) radius
  bwd_absorb : ∀ {r : V}, M.le r radius → M.le (bwd.gain r) radius

/-- Time-reversed process obtained by reversing step direction. -/
def revProcess {S : Type v} {A : Type w} (P : Process S A) : Process S A where
  step s a t := P.step t a s

/-- Disjoint-sum unlabeled step relation combining `P` and `R`. -/
def sumStepRel {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    (P : Process S A) (R : Process Q B) : Becoming.«际» (S ⊕ Q) :=
  fun u v => match u with
    | .inl s => match v with
      | .inl s' => procStepRel P s s'
      | .inr _ => False
    | .inr q => match v with
      | .inl _ => False
      | .inr q' => procStepRel R q q'

/-- Symmetric cross-process relation induced by `EqRel : S → Q → Prop` on `S ⊕ Q`. -/
def sumCross {S : Type v} {Q : Type z} (EqRel : S → Q → Prop) : Becoming.«际» (S ⊕ Q) :=
  fun u v => match u with
    | .inl s => match v with
      | .inl _ => False
      | .inr q => EqRel s q
    | .inr q => match v with
      | .inl s => EqRel s q
      | .inr _ => False

theorem sumCross_symm {S : Type v} {Q : Type z} (EqRel : S → Q → Prop) :
    Becoming.«则» (sumCross EqRel) (Becoming.«逆» (sumCross EqRel)) :=
  fun u v huv => match u with
    | .inl _ => match v with
      | .inl _ => False.elim huv
      | .inr _ => huv
    | .inr _ => match v with
      | .inl _ => huv
      | .inr _ => False.elim huv

theorem sumStepRel_rev_to_converse {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    (P : Process S A) (R : Process Q B) (u v : S ⊕ Q)
    (h : sumStepRel (revProcess P) (revProcess R) u v) :
    Becoming.«逆» (sumStepRel P R) u v :=
  match u with
  | .inl _ => match v with
    | .inl _ => h
    | .inr _ => False.elim h
  | .inr _ => match v with
    | .inl _ => False.elim h
    | .inr _ => h

theorem sumStepRel_converse_to_rev {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    (P : Process S A) (R : Process Q B) (u v : S ⊕ Q)
    (h : Becoming.«逆» (sumStepRel P R) u v) :
    sumStepRel (revProcess P) (revProcess R) u v :=
  match u with
  | .inl _ => match v with
    | .inl _ => h
    | .inr _ => False.elim h
  | .inr _ => match v with
    | .inl _ => False.elim h
    | .inr _ => h

/-! ## 2. Zero-Excursion Bisimulation & `Becoming.Grammar.«位核»` Recovery -/

/-- **Zero-Excursion Bisimulation Recovery (`approxSeat_zero_recovers_exact_bisim`, `0` axioms):**
When zero-excursion proximity characterizes `EqRel` and both gains fix `M.zero`, `ApproxSeatSim`
recovers exact forward/backward step simulation and `Becoming.Grammar.«有常»` constancy on the
disjoint sum `S ⊕ Q`. -/
theorem approxSeat_zero_recovers_exact_bisim {V : Type u} {M : OrderedScale V}
    {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    {P : Process S A} {R : Process Q B} (sim : ApproxSeatSim M P R)
    (EqRel : S → Q → Prop)
    (hFwdZero : ∀ s q, sim.fwd.near s q M.zero ↔ EqRel s q)
    (hBwdZero : ∀ q s, sim.bwd.near q s M.zero ↔ EqRel s q)
    (hGainFwd : sim.fwd.gain M.zero = M.zero)
    (hGainBwd : sim.bwd.gain M.zero = M.zero) :
    (∀ s a s' q, P.step s a s' → EqRel s q → ∃ b q', R.step q b q' ∧ EqRel s' q') ∧
    (∀ q b q' s, R.step q b q' → EqRel s q → ∃ a s', P.step s a s' ∧ EqRel s' q') ∧
    Becoming.«有常» (sumStepRel P R) (sumCross EqRel) := by
  have hFwdStep : ∀ s a s' q, P.step s a s' → EqRel s q →
      ∃ b q', R.step q b q' ∧ EqRel s' q' := by
    intro s a s' q hStep hEq
    match sim.fwd.step_sim hStep ((hFwdZero s q).mpr hEq) with
    | ⟨b, q', hStepR, hNear'⟩ =>
      exact ⟨b, q', hStepR,
        (hFwdZero s' q').mp (Eq.subst (motive := fun r => sim.fwd.near s' q' r) hGainFwd hNear')⟩
  have hBwdStep : ∀ q b q' s, R.step q b q' → EqRel s q →
      ∃ a s', P.step s a s' ∧ EqRel s' q' := by
    intro q b q' s hStep hEq
    match sim.bwd.step_sim hStep ((hBwdZero q s).mpr hEq) with
    | ⟨a, s', hStepP, hNear'⟩ =>
      exact ⟨a, s', hStepP,
        (hBwdZero q' s').mp (Eq.subst (motive := fun r => sim.bwd.near q' s' r) hGainBwd hNear')⟩
  have hConst : Becoming.«有常» (sumStepRel P R) (sumCross EqRel) := by
    apply (Becoming.«有常之逐点» (sumStepRel P R) (sumCross EqRel)).mpr
    intro u u' hCross v hStep
    match u with
    | .inl s =>
      match u' with
      | .inl _ => exact False.elim hCross
      | .inr q =>
        match v with
        | .inr _ => exact False.elim hStep
        | .inl s' =>
          match hStep with
          | ⟨a, hStepP⟩ =>
            match hFwdStep s a s' q hStepP hCross with
            | ⟨b, q', hStepR, hEq'⟩ => exact ⟨.inr q', ⟨b, hStepR⟩, hEq'⟩
    | .inr q =>
      match u' with
      | .inr _ => exact False.elim hCross
      | .inl s =>
        match v with
        | .inl _ => exact False.elim hStep
        | .inr q' =>
          match hStep with
          | ⟨b, hStepR⟩ =>
            match hBwdStep q b q' s hStepR hCross with
            | ⟨a, s', hStepP, hEq'⟩ => exact ⟨.inl s', ⟨a, hStepP⟩, hEq'⟩
  exact ⟨hFwdStep, hBwdStep, hConst⟩

/-- Any coarse relation `E` containing `sumCross EqRel` embeds zero-excursion exact bisimulation
directly into the forward core `Becoming.Grammar.«核»`. -/
theorem approxSeat_zero_in_core {V : Type u} {M : OrderedScale V}
    {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    {P : Process S A} {R : Process Q B} (sim : ApproxSeatSim M P R)
    (EqRel : S → Q → Prop) (E : Becoming.«际» (S ⊕ Q))
    (hSub : Becoming.«则» (sumCross EqRel) E)
    (hFwdZero : ∀ s q, sim.fwd.near s q M.zero ↔ EqRel s q)
    (hBwdZero : ∀ q s, sim.bwd.near q s M.zero ↔ EqRel s q)
    (hGainFwd : sim.fwd.gain M.zero = M.zero)
    (hGainBwd : sim.bwd.gain M.zero = M.zero)
    {s : S} {q : Q} (hEq : EqRel s q) :
    Becoming.«核» (sumStepRel P R) E (.inl s) (.inr q) :=
  ⟨sumCross EqRel, hSub, sumCross_symm EqRel,
   (approxSeat_zero_recovers_exact_bisim sim EqRel hFwdZero hBwdZero hGainFwd hGainBwd).2.2, hEq⟩

/-- **Two-Way Zero-Excursion Recovery of `Becoming.Grammar.«位核»` (`approxSeat_two_way_recovers_weihe`, `0` axioms):**
When both forward-time and reverse-time `ApproxSeatSim` collapse to `EqRel` at zero excursion,
every `EqRel`-related pair `(.inl s, .inr q)` sits in the two-way core `Becoming.Grammar.«位核»`
under any enclosing relation `E`. -/
theorem approxSeat_two_way_recovers_weihe {V : Type u} {M : OrderedScale V}
    {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    {P : Process S A} {R : Process Q B}
    (fwdSim : ApproxSeatSim M P R)
    (pastSim : ApproxSeatSim M (revProcess P) (revProcess R))
    (EqRel : S → Q → Prop) (E : Becoming.«际» (S ⊕ Q))
    (hSub : Becoming.«则» (sumCross EqRel) E)
    (hFwdZero : ∀ s q, fwdSim.fwd.near s q M.zero ↔ EqRel s q)
    (hBwdZero : ∀ q s, fwdSim.bwd.near q s M.zero ↔ EqRel s q)
    (hGainFwd : fwdSim.fwd.gain M.zero = M.zero)
    (hGainBwd : fwdSim.bwd.gain M.zero = M.zero)
    (hPastFwdZero : ∀ s q, pastSim.fwd.near s q M.zero ↔ EqRel s q)
    (hPastBwdZero : ∀ q s, pastSim.bwd.near q s M.zero ↔ EqRel s q)
    (hPastGainFwd : pastSim.fwd.gain M.zero = M.zero)
    (hPastGainBwd : pastSim.bwd.gain M.zero = M.zero)
    {s : S} {q : Q} (hEq : EqRel s q) :
    Becoming.«位核» (sumStepRel P R) E (.inl s) (.inr q) := by
  have hConstFwd : Becoming.«有常» (sumStepRel P R) (sumCross EqRel) :=
    (approxSeat_zero_recovers_exact_bisim fwdSim EqRel hFwdZero hBwdZero hGainFwd hGainBwd).2.2
  have hConstRev : Becoming.«有常» (sumStepRel (revProcess P) (revProcess R)) (sumCross EqRel) :=
    (approxSeat_zero_recovers_exact_bisim pastSim EqRel hPastFwdZero hPastBwdZero hPastGainFwd hPastGainBwd).2.2
  have hConstPast : Becoming.«有常» (Becoming.«逆» (sumStepRel P R)) (sumCross EqRel) := by
    apply (Becoming.«有常之逐点» (Becoming.«逆» (sumStepRel P R)) (sumCross EqRel)).mpr
    intro u u' hCross v hRev
    match (Becoming.«有常之逐点» (sumStepRel (revProcess P) (revProcess R)) (sumCross EqRel)).mp
        hConstRev u u' hCross v (sumStepRel_converse_to_rev P R u v hRev) with
    | ⟨v', hStepRev', hCross'⟩ =>
      exact ⟨v', sumStepRel_rev_to_converse P R u' v' hStepRev', hCross'⟩
  exact ⟨sumCross EqRel, hSub, sumCross_symm EqRel, hConstFwd, hConstPast, hEq⟩

/-- Single-carrier specialization landing directly in `Becoming.Grammar.«位核» (procStepRel P) E`. -/
theorem approxSeat_endo_zero_in_weihe {V : Type u} {M : OrderedScale V}
    {S : Type v} {A : Type w} {P : Process S A}
    (fwdSim : VSimulation M P P)
    (pastSim : VSimulation M (revProcess P) (revProcess P))
    (EqRel E : Becoming.«际» S)
    (hSub : Becoming.«则» EqRel E)
    (hSymm : Becoming.«则» EqRel (Becoming.«逆» EqRel))
    (hFwdZero : ∀ s q, fwdSim.near s q M.zero ↔ EqRel s q)
    (hGainFwd : fwdSim.gain M.zero = M.zero)
    (hPastZero : ∀ s q, pastSim.near s q M.zero ↔ EqRel s q)
    (hPastGain : pastSim.gain M.zero = M.zero)
    {s q : S} (hEq : EqRel s q) :
    Becoming.«位核» (procStepRel P) E s q := by
  have hConstFwd : Becoming.«有常» (procStepRel P) EqRel := by
    apply (Becoming.«有常之逐点» (procStepRel P) EqRel).mpr
    intro u u' hu v ⟨a, hStep⟩
    match fwdSim.step_sim hStep ((hFwdZero u u').mpr hu) with
    | ⟨b, v', hStep', hNear'⟩ =>
      exact ⟨v', ⟨b, hStep'⟩,
        (hFwdZero v v').mp (Eq.subst (motive := fun r => fwdSim.near v v' r) hGainFwd hNear')⟩
  have hConstPast : Becoming.«有常» (Becoming.«逆» (procStepRel P)) EqRel := by
    apply (Becoming.«有常之逐点» (Becoming.«逆» (procStepRel P)) EqRel).mpr
    intro u u' hu v ⟨a, hStep⟩
    match pastSim.step_sim (s := u) (s' := v) (q := u') (a := a) (r := M.zero)
        hStep ((hPastZero u u').mpr hu) with
    | ⟨b, v', hStep', hNear'⟩ =>
      exact ⟨v', ⟨b, hStep'⟩,
        (hPastZero v v').mp (Eq.subst (motive := fun r => pastSim.near v v' r) hPastGain hNear')⟩
  exact ⟨EqRel, hSub, hSymm, hConstFwd, hConstPast, hEq⟩

/-! ## 3. Absorbing-Radius Transfer & Eternal `Modal.Gfp` Viability -/

/-- Any `R`-closed predicate `K` lifts along an absorbing `ApproxSeatSim` to a `P`-closed band
via `VSimulation.absorbing_closed`. -/
theorem approxSeat_absorbing_closed {V : Type u} {M : OrderedScale V}
    {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    {P : Process S A} {R : Process Q B} (sim : ApproxSeatSim M P R)
    {K : Q → Prop} (hClosedR : Closed (procStepRel R) K) :
    Closed (procStepRel P) (fun s => ∃ q, K q ∧ sim.fwd.near s q sim.radius) :=
  sim.fwd.absorbing_closed sim.fwd_absorb hClosedR

/-- Any finite `Trace P` starting within `r₀ ≤ sim.radius` stays tracked within `sim.radius`. -/
theorem approxSeat_trace_within_radius {V : Type u} {M : OrderedScale V}
    {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    {P : Process S A} {R : Process Q B} (sim : ApproxSeatSim M P R)
    {s s' : S} {as : List A} {q : Q} {r₀ : V}
    (hTr : Trace P s as s') (hNear : sim.fwd.near s q r₀) (hr₀ : M.le r₀ sim.radius) :
    ∃ (bs : List B) (q' : Q), bs.length = as.length ∧ Trace R q bs q' ∧
      sim.fwd.near s' q' sim.radius :=
  match sim.fwd.trace_sim hTr hNear with
  | ⟨bs, q', hLen, hTrR, hNear'⟩ =>
    ⟨bs, q', hLen, hTrR,
      sim.fwd.near_mono
        (iterMap_le_of_absorb M sim.fwd_absorb as.length hr₀)
        hNear'⟩

/-- **Absorbing-Radius `Modal.Gfp` Transfer (`approxSeat_absorbing_preserves_gfp`, `0` axioms):**
Whenever `gain r ≤ radius` for `r ≤ radius`, an `R`-viable `Modal.Gfp` invariant lifts to `P`
via `VSimulation.absorbing_radius_transfer`. -/
theorem approxSeat_absorbing_preserves_gfp {V : Type u} {M : OrderedScale V}
    {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    {P : Process S A} {R : Process Q B} (sim : ApproxSeatSim M P R)
    {guardS : S → Prop} {guardQ : Q → Prop}
    (hGuardTransfer : ∀ s q, guardQ q → sim.fwd.near s q sim.radius → guardS s)
    {s : S} {q : Q} {r₀ : V}
    (hq : Gfp (guardBoxOp (procStepRel R) guardQ) q)
    (hNear : sim.fwd.near s q r₀) (hr₀ : M.le r₀ sim.radius) :
    Gfp (guardBoxOp (procStepRel P) guardS) s ∧
    (∀ s', (∃ as, Trace P s as s') → guardS s') :=
  sim.fwd.absorbing_radius_transfer sim.fwd_absorb hGuardTransfer hq hNear hr₀

/-- Backward absorbing-radius `Modal.Gfp` transfer from `P` to `R`. -/
theorem approxSeat_absorbing_preserves_gfp_bwd {V : Type u} {M : OrderedScale V}
    {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    {P : Process S A} {R : Process Q B} (sim : ApproxSeatSim M P R)
    {guardS : S → Prop} {guardQ : Q → Prop}
    (hGuardTransfer : ∀ q s, guardS s → sim.bwd.near q s sim.radius → guardQ q)
    {q : Q} {s : S} {r₀ : V}
    (hs : Gfp (guardBoxOp (procStepRel P) guardS) s)
    (hNear : sim.bwd.near q s r₀) (hr₀ : M.le r₀ sim.radius) :
    Gfp (guardBoxOp (procStepRel R) guardQ) q ∧
    (∀ q', (∃ bs, Trace R q bs q') → guardQ q') :=
  sim.bwd.absorbing_radius_transfer sim.bwd_absorb hGuardTransfer hs hNear hr₀

/-! ## 4. Supercritical Drift Escape Witness over `Nat` -/

/-- Directed subtraction quasi-metric on `Nat` over `natOrderedScale`. -/
def natSubDist : QuasiDist natOrderedScale Nat where
  d x y := x - y
  refl x := Nat.sub_self x
  tri x y z := CoreHelpers.sub_le_add_sub_nat x y z

/-- Deterministic unit-action `Process Nat Unit` generated by `f : Nat → Nat`. -/
def unitStepProc (f : Nat → Nat) : Process Nat Unit where
  step s _ t := t = f s

theorem sub_succ_le_sub_add_one (s q : Nat) : (s + 1) - q ≤ (s - q) + 1 :=
  Nat.le_trans (CoreHelpers.sub_le_add_sub_nat (s + 1) s q)
    (Nat.le_of_eq ((congrArg (· + (s - q)) (succ_sub_self s)).trans (Nat.add_comm 1 (s - q))))

/-- Explicit `Nat` `VSimulation` with supercritical gain `gain r := r + 1`. -/
def supercriticalDriftVSim :
    VSimulation natOrderedScale (unitStepProc (· + 1)) (unitStepProc id) where
  near s q r := natSubDist.d s q ≤ r
  gain r := r + 1
  near_mono hLe hNear := Nat.le_trans hNear hLe
  gain_mono hLe := Nat.succ_le_succ hLe
  step_sim := fun {s _ _ q _} hStep hNear =>
    ⟨(), q, rfl,
      Nat.le_trans
        (Eq.subst (motive := fun t => t - q ≤ (s - q) + 1) hStep.symm (sub_succ_le_sub_add_one s q))
        (Nat.succ_le_succ hNear)⟩

/-- Action list of length `n` over `Unit`. -/
def unitActionList : Nat → List Unit
  | 0 => []
  | n + 1 => () :: unitActionList n

theorem unitActionList_length : ∀ n : Nat, (unitActionList n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (unitActionList_length n)

theorem iterMap_succ_eq : ∀ (n x : Nat), iterMap (· + 1) n x = x + n
  | 0, x => (Nat.add_zero x).symm
  | n + 1, x => (iterMap_succ_eq n (x + 1)).trans (Nat.succ_add x n)

theorem driftTrace : ∀ (n x : Nat),
    Trace (unitStepProc (· + 1)) x (unitActionList n) (iterMap (· + 1) n x)
  | 0, x => .nil x
  | n + 1, x => .cons rfl (driftTrace n (x + 1))

/-- **Supercritical Drift Escape Witness (`supercritical_drift_escapes_seat_tube`, `0` axioms):**
Under `supercriticalDriftVSim` (`gain r := r + 1`), starting inside the band (`near 0 0 0`),
the `radius + 1`-step trajectory reaches `s' = radius + 1`, escaping both the seat tube
(`¬ near s' 0 radius`) and the absorbing radius bound (`radius < iterMap gain as.length 0`). -/
theorem supercritical_drift_escapes_seat_tube (radius : Nat) :
    ∃ (as : List Unit) (s' : Nat),
      Trace (unitStepProc (· + 1)) 0 as s' ∧
      ¬ supercriticalDriftVSim.near s' 0 radius ∧
      radius < iterMap supercriticalDriftVSim.gain as.length 0 := by
  have hState : iterMap (· + 1) (radius + 1) 0 = radius + 1 :=
    (iterMap_succ_eq (radius + 1) 0).trans (Nat.zero_add (radius + 1))
  have hNotNear : ¬ supercriticalDriftVSim.near (iterMap (· + 1) (radius + 1) 0) 0 radius := by
    intro hNear
    have hLe : radius + 1 ≤ radius :=
      Eq.subst (motive := fun t => t - 0 ≤ radius) hState hNear
    exact Nat.not_succ_le_self radius hLe
  have hGainEsc : radius < iterMap supercriticalDriftVSim.gain (unitActionList (radius + 1)).length 0 := by
    have hEqLen : iterMap supercriticalDriftVSim.gain (unitActionList (radius + 1)).length 0 =
        radius + 1 :=
      (congrArg (fun k => iterMap supercriticalDriftVSim.gain k 0) (unitActionList_length (radius + 1))).trans hState
    exact Eq.subst (motive := fun t => radius < t) hEqLen.symm (Nat.lt_succ_self radius)
  exact ⟨unitActionList (radius + 1), iterMap (· + 1) (radius + 1) 0,
    driftTrace (radius + 1) 0, hNotNear, hGainEsc⟩

/-- Any supercritical gain satisfying `radius + 1 ≤ gain radius` cannot satisfy `ScaleTube`'s
absorbing closure condition `gain radius + ε ≤ radius`. -/
theorem supercritical_gain_cannot_close_tube {gain : Nat → Nat} {radius ε : Nat}
    (hSuper : radius + 1 ≤ gain radius) :
    ¬ (gain radius + ε ≤ radius) :=
  fun hClose =>
    Nat.not_succ_le_self radius (Nat.le_trans hSuper (Nat.le_trans (Nat.le_add_right _ _) hClose))

/-- Explicit affine supercritical witness `gain r := 2 * r + 1` also cannot close any `ScaleTube`. -/
theorem supercritical_double_gain_cannot_close_tube (radius ε : Nat) :
    ¬ ((2 * radius + 1) + ε ≤ radius) :=
  supercritical_gain_cannot_close_tube (gain := fun r => 2 * r + 1)
    (Nat.succ_le_succ
      (Eq.subst (motive := fun t => radius ≤ t) (Naturals.two_mul radius).symm
        (Nat.le_add_left radius radius)))

end BipolarOpenTower.ApproxSeat
