import GenerativeViability.ReserveCoupledReadingTheory

/-!
# Reserve-Coupled Reading Witnesses, Frontier 2 & OrderedEcologySpec (`GenerativeViability.ReserveCoupledReadingWitnesses`)

Split leaf for `GenerativeViability.ReserveCoupledReading`: `coupledEcology_fin3_witness`,
Frontier 2 interoceptive salience, and Pillar I `OrderedEcologySpec`.
-/

namespace GenerativeViability.ReserveCoupledReading

open Becoming
open Becoming.EndogenousHeadroomDP
open GenerativeViability.Core

theorem coupledEcology_fin3_witness :
    let streamOf : Fin 3 → ThoughtStream := fun c =>
      match c.val with
      | 0 => ⟨1, 1, 5, 4⟩
      | 1 => ⟨1, 1, 9, 8⟩
      | _ => ⟨1, 1, 9, 8⟩
    let p : CoupledEcologyParams (Fin 3) :=
      ⟨xs3, streamOf, 2, 3, 2,
        fun c => match c.val with | 0 => 2 | 1 => 3 | _ => 7,
        fun c => match c.val with | 0 => 4 | _ => 8,
        fun _ => 3, 2⟩
    let pTight : CoupledEcologyParams (Fin 3) :=
      ⟨xs3, streamOf, 2, 3, 2,
        fun c => match c.val with | 0 => 2 | 1 => 3 | _ => 7,
        fun c => match c.val with | 0 => 2 | 1 => 3 | _ => 7,
        fun _ => 3, 2⟩
    -- At high reserve res₀ = 6 (> 2 + 2 = 4), constructive schedule preserves Viability.Kernel & Keeps:
    (∃ s_good : Nat → Option (Fin 3),
      Viability.Kernel (coupledEcologyProcess p s_good) (fun st => p.floor ≤ st.res)
        (initCoupledEcologyState 6) ∧
      (∀ c, c ∈ p.cs → ReadingSchedule.Keeps s_good some c 1
        (p.streamOf c).driftPerStep (p.streamOf c).errorMargin)) ∧
    -- At low reserve res₀ = 4 (≤ 4), poolCapOf drops to 1 and (2, 3, 7) is unschedulable:
    (poolCapOf p 4 = 1 ∧
     (¬ ∃ s : Nat → Option (Fin 3),
       ReadingSchedule.Within s (some f3_0) (attnWindowOf p 4 f3_0) ∧
       ReadingSchedule.Within s (some f3_1) (attnWindowOf p 4 f3_1) ∧
       ReadingSchedule.Within s (some f3_2) (attnWindowOf p 4 f3_2)) ∧
     -- Any missed schedule feeds unhandled drift and crashes res < floor:
     (coupledEcologyOrbit p (fun _ => some f3_0) 4 8).res = 0 ∧
     (coupledEcologyOrbit p (fun _ => some f3_0) 4 8).res < p.floor ∧
     -- Under tight grace (2, 3, 7), EVERY single-reader schedule crashes:
     (∀ s : Nat → Option (Fin 3),
       (∃ t : Nat, (coupledEcologyOrbit pTight s 4 t).res < pTight.floor) ∧
       ¬ Viability.Kernel (coupledEcologyProcess pTight s) (fun st => pTight.floor ≤ st.res)
           (initCoupledEcologyState 4))) := by
  intro streamOf p pTight
  have hCoup := bidirectional_material_attentional_coupling p (by decide) (by decide)
  let q : Fin 3 → Nat := fun c => match c.val with | 0 => 2 | _ => 1
  have hHalf := ReadingSchedule.half_suffices (cs := xs3) (a := attnWindowOf p 6) (q := q) (D := 2)
    (fun c hc => by
      rcases ListTests.mem_cons_iff.mp hc with rfl | h1
      · decide
      · rcases ListTests.mem_cons_iff.mp h1 with rfl | h2
        · decide
        · rw [ListTests.mem_singleton_iff.mp h2]; decide)
    (fun c hc => by
      rcases ListTests.mem_cons_iff.mp hc with rfl | h1
      · decide
      · rcases ListTests.mem_cons_iff.mp h1 with rfl | h2
        · decide
        · rw [ListTests.mem_singleton_iff.mp h2]; decide)
    (by decide)
  obtain ⟨s_good, hs_good⟩ := hHalf
  have hA1 := hCoup.1 s_good 6 1 (by decide) (by decide) (fun c hc => by
    refine ⟨?_, ?_, hs_good c hc, ?_⟩
    · rcases ListTests.mem_cons_iff.mp hc with rfl | h1
      · decide
      · rcases ListTests.mem_cons_iff.mp h1 with rfl | h2
        · decide
        · rw [ListTests.mem_singleton_iff.mp h2]; decide
    · rcases ListTests.mem_cons_iff.mp hc with rfl | h1
      · decide
      · rcases ListTests.mem_cons_iff.mp h1 with rfl | h2
        · decide
        · rw [ListTests.mem_singleton_iff.mp h2]; decide
    · rcases ListTests.mem_cons_iff.mp hc with rfl | h1
      · decide
      · rcases ListTests.mem_cons_iff.mp h1 with rfl | h2
        · decide
        · rw [ListTests.mem_singleton_iff.mp h2]; decide)
  have hB2 := hCoup.2.2.2 4 7 f3_0 f3_1 f3_2 (by decide) (.head _) (.tail _ (.head _))
    (.tail _ (.tail _ (.head _))) (by decide) (by decide) (by decide) rfl rfl rfl
  have hTightCoup := bidirectional_material_attentional_coupling pTight (by decide) (by decide)
  have hTightB2 := (hTightCoup.2.2.2 4 7 f3_0 f3_1 f3_2 (by decide) (.head _) (.tail _ (.head _))
    (.tail _ (.tail _ (.head _))) (by decide) (by decide) (by decide) rfl rfl rfl).2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨⟨s_good, hA1.2.1, hA1.2.2⟩, rfl, hB2.1, by decide, by decide, hTightB2⟩

/-! ## 5. Frontier 2 — Endogenous Interoceptive Salience vs. Panic Cascade -/

theorem interoceptive_salience_preempts_silent_breach
    (routineWin urgentWin warnMargin floor level₀ routineGap lag drift : Nat)
    (hFloor : 0 < floor)
    (hWarn : level₀ ≤ floor + warnMargin)
    (hRoutineMiss : level₀ < floor + (routineGap + lag) * drift)
    (hUrgentMargin : floor + (urgentWin + lag) * drift ≤ level₀) :
    interoceptiveSalience warnMargin floor level₀ = true ∧
    effectiveAttnWindow routineWin urgentWin warnMargin floor level₀ = urgentWin ∧
    level₀ - (routineGap + lag) * drift < floor ∧
    (∀ j : Nat, j ≤ effectiveAttnWindow routineWin urgentWin warnMargin floor level₀ →
      floor ≤ level₀ - (j + lag) * drift) := by
  have hSal : interoceptiveSalience warnMargin floor level₀ = true :=
    (CoreHelpers.natBle_true_iff _ _).mpr hWarn
  have hEff : effectiveAttnWindow routineWin urgentWin warnMargin floor level₀ = urgentWin := by
    unfold effectiveAttnWindow
    rw [hSal, if_pos rfl]
  have hBreach : level₀ - (routineGap + lag) * drift < floor := by
    cases Nat.lt_or_ge (level₀ - (routineGap + lag) * drift) floor with
    | inl hLt => exact hLt
    | inr hGe => exact absurd (add_le_of_pos_le_sub hFloor hGe) (Nat.not_le_of_lt hRoutineMiss)
  refine ⟨hSal, hEff, hBreach, fun j hj => ?_⟩
  rw [hEff] at hj
  have hMul : (j + lag) * drift ≤ (urgentWin + lag) * drift :=
    Nat.mul_le_mul_right drift (Nat.add_le_add_right hj lag)
  have hSum : floor + (j + lag) * drift ≤ level₀ :=
    Nat.le_trans (Nat.add_le_add_left hMul floor) hUrgentMargin
  exact Naturals.le_sub_of_add_le (Nat.add_comm floor _ ▸ hSum)

theorem unbounded_salience_panic_vs_graded_triage (M : Nat) (hLarge : 7 ≤ M) :
    ((3 * M + 2 * M + 6 < 6 * M) ∧
      ∀ s : Nat → Fin 3,
        ¬ (ReadingSchedule.Within s f3_0 (effectiveAttnWindow 8 2 10 2 5) ∧
           ReadingSchedule.Within s f3_1 (effectiveAttnWindow 8 3 10 2 6) ∧
           ReadingSchedule.Within s f3_2 (effectiveAttnWindow 16 M 10 2 9))) ∧
    (let streamOf : Fin 3 → ThoughtStream := fun c =>
       match c.val with
       | 0 => ⟨1, 1, 5, effectiveAttnWindow 8 4 3 2 5⟩
       | 1 => ⟨1, 1, 9, effectiveAttnWindow 8 3 3 2 6⟩
       | _ => ⟨1, 1, 9, effectiveAttnWindow 8 M 3 2 9⟩
     Viability.Kernel
       (SharedPoolProcess
         (innerMetabolicStep 4 (total xs3 (fun c => (streamOf c).metabolicDraw))))
       (fun r => 6 ≤ r ∧ 2 ≤ r) 6 ∧
     ∃ s : Nat → Option (Fin 3),
       (∀ c, c ∈ xs3 → ReadingSchedule.Within s (some c) (streamOf c).attnWindow) ∧
       (∀ c, c ∈ xs3 →
         ReadingSchedule.Keeps s some c 1 (streamOf c).driftPerStep (streamOf c).errorMargin)) := by
  have hPanic0 : effectiveAttnWindow 8 2 10 2 5 = 2 := rfl
  have hPanic1 : effectiveAttnWindow 8 3 10 2 6 = 3 := rfl
  have hPanic2 : effectiveAttnWindow 16 M 10 2 9 = M := rfl
  refine ⟨⟨(ReadingSchedule.two_three_room hLarge).2.2.2, fun s => ?_⟩, ?_⟩
  · rw [hPanic0, hPanic1, hPanic2]
    exact ReadingSchedule.no_two_three (s := s) (x := f3_0) (y := f3_1) (z := f3_2)
      (by decide) (by decide) (by decide) M
  · let streamClean : Fin 3 → ThoughtStream := fun c =>
      match c.val with
      | 0 => ⟨1, 1, 5, 4⟩
      | 1 => ⟨1, 1, 9, 8⟩
      | _ => ⟨1, 1, 9, 8⟩
    let q : Fin 3 → Nat := fun c => match c.val with | 0 => 2 | _ => 1
    change Viability.Kernel
        (SharedPoolProcess
          (innerMetabolicStep 4 (total xs3 (fun c => (streamClean c).metabolicDraw))))
        (fun r => 6 ≤ r ∧ 2 ≤ r) 6 ∧
      ∃ s : Nat → Option (Fin 3),
        (∀ c, c ∈ xs3 → ReadingSchedule.Within s (some c) (streamClean c).attnWindow) ∧
        (∀ c, c ∈ xs3 →
          ReadingSchedule.Keeps s some c 1 (streamClean c).driftPerStep (streamClean c).errorMargin)
    refine constructive_inner_ecology_viable xs3 streamClean q 2 1 2 6 4
      (by decide) (by decide) ?_ ?_ (by decide) ?_
    · intro c hc
      rcases ListTests.mem_cons_iff.mp hc with rfl | hc1
      · decide
      · rcases ListTests.mem_cons_iff.mp hc1 with rfl | hc2
        · decide
        · rw [ListTests.mem_singleton_iff.mp hc2]; decide
    · intro c hc
      rcases ListTests.mem_cons_iff.mp hc with rfl | hc1
      · decide
      · rcases ListTests.mem_cons_iff.mp hc1 with rfl | hc2
        · decide
        · rw [ListTests.mem_singleton_iff.mp hc2]; decide
    · intro c hc
      rcases ListTests.mem_cons_iff.mp hc with rfl | hc1
      · decide
      · rcases ListTests.mem_cons_iff.mp hc1 with rfl | hc2
        · decide
        · rw [ListTests.mem_singleton_iff.mp hc2]; decide

/-! ## 8a. Parametric Cross-Substrate Pillar I (`OrderedEcologySpec`) -/

structure OrderedEcologySpec (V : Type) where
  scale : Viability.OrderedScale V
  floor : V
  renewal : V
  metabDraw : V
  driftDraw : V
  stepRes : V → V → V → V
  iterAdd : Nat → V → V
  add_comm : ∀ a b : V, scale.add a b = scale.add b a
  add_assoc : ∀ a b c : V, scale.add (scale.add a b) c = scale.add a (scale.add b c)
  iterAdd_zero : ∀ d : V, iterAdd 0 d = scale.zero
  iterAdd_succ : ∀ n : Nat, ∀ d : V, iterAdd (n + 1) d = scale.add (iterAdd n d) d
  step_preserves : ∀ r b renew draw : V,
    scale.le draw renew → scale.le b r → scale.le b (stepRes r renew draw)
  step_drain_bound : ∀ r renew draw delta : V,
    scale.le floor (stepRes r renew draw) →
    scale.le (scale.add renew delta) draw →
    scale.le (scale.add (stepRes r renew draw) delta) r
  archimedean_breach : ∀ res₀ delta : V,
    ¬ scale.le delta scale.zero →
    ∃ n : Nat, ¬ scale.le (scale.add floor (iterAdd n delta)) res₀

def ecologyStep {V : Type} (spec : OrderedEcologySpec V) (r : V) : V :=
  spec.stepRes r spec.renewal (spec.scale.add spec.metabDraw spec.driftDraw)

def ecologyProcess {V : Type} (spec : OrderedEcologySpec V) : Generative.Process V Unit :=
  Viability.disturbed (fun r (_ : Unit) => ecologyStep spec r) (fun _ => True)

def ecologyOrbit {V : Type} (spec : OrderedEcologySpec V) (res₀ : V) : Nat → V
  | 0 => res₀
  | t + 1 => ecologyStep spec (ecologyOrbit spec res₀ t)

theorem ecologyOrbit_shift {V : Type} (spec : OrderedEcologySpec V) (res₀ : V) :
    ∀ t : Nat, ecologyOrbit spec res₀ (t + 1) = ecologyOrbit spec (ecologyStep spec res₀) t
  | 0 => rfl
  | t + 1 => congrArg (ecologyStep spec) (ecologyOrbit_shift spec res₀ t)

theorem kernel_ecologyOrbit {V : Type} (spec : OrderedEcologySpec V) (guard : V → Prop) :
    ∀ (t : Nat) (res₀ : V),
      Viability.Kernel (ecologyProcess spec) guard res₀ →
      guard (ecologyOrbit spec res₀ t)
  | 0, _, hK => (Viability.kernel_step_iff.mp hK).1
  | t + 1, res₀, hK => by
    rw [ecologyOrbit_shift]
    exact kernel_ecologyOrbit spec guard t (ecologyStep spec res₀)
      ((Viability.kernel_step_iff.mp hK).2 () _ ⟨trivial, rfl⟩)

theorem scale_ecology_viable_kernel {V : Type} (spec : OrderedEcologySpec V) (res₀ : V)
    (hInit : spec.scale.le spec.floor res₀)
    (hBal : spec.scale.le (spec.scale.add spec.metabDraw spec.driftDraw) spec.renewal) :
    Viability.Kernel (ecologyProcess spec) (fun r => spec.scale.le spec.floor r) res₀ ∧
    (∀ t : Nat, spec.scale.le spec.floor (ecologyOrbit spec res₀ t)) := by
  let cert : Viability.Certificate (ecologyProcess spec)
      (fun r => spec.scale.le spec.floor r) (fun r => spec.scale.le spec.floor r) :=
    ⟨fun _ hr => hr, fun r _ _ hStep hr => by
      rcases hStep with ⟨_, rfl⟩
      exact spec.step_preserves r spec.floor spec.renewal
        (spec.scale.add spec.metabDraw spec.driftDraw) hBal hr⟩
  have hK := cert.kernel hInit
  exact ⟨hK, fun t => kernel_ecologyOrbit spec (fun r => spec.scale.le spec.floor r) t res₀ hK⟩

theorem scale_ecology_drain_accumulates {V : Type} (spec : OrderedEcologySpec V) (res₀ delta : V)
    (hDrain : spec.scale.le (spec.scale.add spec.renewal delta)
      (spec.scale.add spec.metabDraw spec.driftDraw)) :
    ∀ n : Nat,
      (∀ t : Nat, t ≤ n → spec.scale.le spec.floor (ecologyOrbit spec res₀ t)) →
      spec.scale.le (spec.scale.add (ecologyOrbit spec res₀ n) (spec.iterAdd n delta)) res₀
  | 0, _ => by
    rw [spec.iterAdd_zero, spec.scale.add_zero]
    exact spec.scale.le_refl res₀
  | n + 1, hAll => by
    have hPrev := scale_ecology_drain_accumulates spec res₀ delta hDrain n
      (fun t ht => hAll t (Nat.le_trans ht (Nat.le_succ n)))
    have hStepBound : spec.scale.le
        (spec.scale.add (ecologyOrbit spec res₀ (n + 1)) delta)
        (ecologyOrbit spec res₀ n) :=
      spec.step_drain_bound (ecologyOrbit spec res₀ n) spec.renewal
        (spec.scale.add spec.metabDraw spec.driftDraw) delta
        (hAll (n + 1) (Nat.le_refl _)) hDrain
    have hAssoc : spec.scale.add (ecologyOrbit spec res₀ (n + 1)) (spec.iterAdd (n + 1) delta) =
        spec.scale.add (spec.scale.add (ecologyOrbit spec res₀ (n + 1)) delta) (spec.iterAdd n delta) := by
      rw [spec.iterAdd_succ, spec.add_comm (spec.iterAdd n delta) delta, ← spec.add_assoc]
    rw [hAssoc]
    exact spec.scale.le_trans
      (spec.scale.add_le_add hStepBound (spec.scale.le_refl (spec.iterAdd n delta))) hPrev

theorem scale_ecology_overload_breaches {V : Type} (spec : OrderedEcologySpec V)
    (res₀ delta : V) (hPos : ¬ spec.scale.le delta spec.scale.zero)
    (hDrain : spec.scale.le (spec.scale.add spec.renewal delta)
      (spec.scale.add spec.metabDraw spec.driftDraw)) :
    ¬ (∀ t : Nat, spec.scale.le spec.floor (ecologyOrbit spec res₀ t)) ∧
    ¬ Viability.Kernel (ecologyProcess spec) (fun r => spec.scale.le spec.floor r) res₀ := by
  have hNotAll : ¬ (∀ t : Nat, spec.scale.le spec.floor (ecologyOrbit spec res₀ t)) := by
    intro hAll
    obtain ⟨n, hn⟩ := spec.archimedean_breach res₀ delta hPos
    have hAcc := scale_ecology_drain_accumulates spec res₀ delta hDrain n (fun t _ => hAll t)
    have hFl := spec.scale.le_trans
      (spec.scale.add_le_add (hAll n) (spec.scale.le_refl (spec.iterAdd n delta))) hAcc
    exact hn hFl
  exact ⟨hNotAll, fun hK => hNotAll (fun t =>
    kernel_ecologyOrbit spec (fun r => spec.scale.le spec.floor r) t res₀ hK)⟩

def findScaleBreachAux {V : Type} (spec : OrderedEcologySpec V) (leBool : V → V → Bool)
    (res₀ : V) : Nat → Option Nat
  | 0 => if leBool spec.floor res₀ then none else some 0
  | n + 1 =>
    match findScaleBreachAux spec leBool res₀ n with
    | some t => some t
    | none => if leBool spec.floor (ecologyOrbit spec res₀ (n + 1)) then none else some (n + 1)

theorem findScaleBreachAux_some {V : Type} (spec : OrderedEcologySpec V)
    (leBool : V → V → Bool) (hLeBool : ∀ a b, leBool a b = true ↔ spec.scale.le a b)
    (res₀ : V) :
    ∀ n t : Nat, findScaleBreachAux spec leBool res₀ n = some t →
      t ≤ n ∧ ¬ spec.scale.le spec.floor (ecologyOrbit spec res₀ t)
  | 0, t, h => by
    unfold findScaleBreachAux at h
    cases hB : leBool spec.floor res₀ with
    | true => rw [hB, if_pos rfl] at h; exact nomatch h
    | false =>
      rw [hB, if_neg (fun ht => Bool.noConfusion ht)] at h
      have ht0 : 0 = t := Option.some.inj h
      subst ht0
      exact ⟨Nat.le_refl 0, fun hLe => Bool.noConfusion ((hLeBool _ _).mpr hLe ▸ hB)⟩
  | n + 1, t, h => by
    unfold findScaleBreachAux at h
    cases hPrev : findScaleBreachAux spec leBool res₀ n with
    | some t0 =>
      rw [hPrev] at h
      have htEq : t0 = t := Option.some.inj h
      subst htEq
      have hRec := findScaleBreachAux_some spec leBool hLeBool res₀ n t0 hPrev
      exact ⟨Nat.le_trans hRec.1 (Nat.le_succ n), hRec.2⟩
    | none =>
      rw [hPrev] at h
      cases hB : leBool spec.floor (ecologyOrbit spec res₀ (n + 1)) with
      | true => rw [hB, if_pos rfl] at h; exact nomatch h
      | false =>
        rw [hB, if_neg (fun ht => Bool.noConfusion ht)] at h
        have htEq : n + 1 = t := Option.some.inj h
        subst htEq
        exact ⟨Nat.le_refl _, fun hLe => Bool.noConfusion ((hLeBool _ _).mpr hLe ▸ hB)⟩

theorem findScaleBreachAux_none {V : Type} (spec : OrderedEcologySpec V)
    (leBool : V → V → Bool) (hLeBool : ∀ a b, leBool a b = true ↔ spec.scale.le a b)
    (res₀ : V) :
    ∀ n : Nat, findScaleBreachAux spec leBool res₀ n = none →
      ∀ t : Nat, t ≤ n → spec.scale.le spec.floor (ecologyOrbit spec res₀ t)
  | 0, h, t, ht => by
    unfold findScaleBreachAux at h
    cases hB : leBool spec.floor res₀ with
    | false => rw [hB, if_neg (fun ht => Bool.noConfusion ht)] at h; exact nomatch h
    | true =>
      have ht0 : t = 0 := Nat.le_zero.mp ht
      subst ht0
      exact (hLeBool _ _).mp hB
  | n + 1, h, t, ht => by
    unfold findScaleBreachAux at h
    cases hPrev : findScaleBreachAux spec leBool res₀ n with
    | some t0 => rw [hPrev] at h; exact nomatch h
    | none =>
      rw [hPrev] at h
      cases hB : leBool spec.floor (ecologyOrbit spec res₀ (n + 1)) with
      | false => rw [hB, if_neg (fun ht => Bool.noConfusion ht)] at h; exact nomatch h
      | true =>
        cases Nat.lt_or_ge t (n + 1) with
        | inl hLt =>
          exact findScaleBreachAux_none spec leBool hLeBool res₀ n hPrev t (Nat.le_of_lt_succ hLt)
        | inr hGe =>
          have htEq : t = n + 1 := Nat.le_antisymm ht hGe
          subst htEq
          exact (hLeBool _ _).mp hB

theorem scale_ecology_overload_breaches_within {V : Type} (spec : OrderedEcologySpec V)
    (leBool : V → V → Bool) (hLeBool : ∀ a b, leBool a b = true ↔ spec.scale.le a b)
    (res₀ delta : V) (n : Nat)
    (hN : ¬ spec.scale.le (spec.scale.add spec.floor (spec.iterAdd n delta)) res₀)
    (hDrain : spec.scale.le (spec.scale.add spec.renewal delta)
      (spec.scale.add spec.metabDraw spec.driftDraw)) :
    ∃ t : Nat, t ≤ n ∧ ¬ spec.scale.le spec.floor (ecologyOrbit spec res₀ t) := by
  cases hF : findScaleBreachAux spec leBool res₀ n with
  | some t => exact ⟨t, findScaleBreachAux_some spec leBool hLeBool res₀ n t hF⟩
  | none =>
    have hAll := findScaleBreachAux_none spec leBool hLeBool res₀ n hF
    have hAcc := scale_ecology_drain_accumulates spec res₀ delta hDrain n hAll
    exact absurd (spec.scale.le_trans
      (spec.scale.add_le_add (hAll n (Nat.le_refl n)) (spec.scale.le_refl (spec.iterAdd n delta)))
      hAcc) hN

def natEcologySpec (floor renewal metabDraw driftDraw : Nat) (hFloor : 0 < floor) :
    OrderedEcologySpec Nat where
  scale := Viability.natOrderedScale
  floor := floor
  renewal := renewal
  metabDraw := metabDraw
  driftDraw := driftDraw
  stepRes r renew draw := (r + renew) - draw
  iterAdd n d := n * d
  add_comm := Nat.add_comm
  add_assoc := Nat.add_assoc
  iterAdd_zero d := Nat.zero_mul d
  iterAdd_succ n d := Nat.succ_mul n d
  step_preserves r b renew draw hBal hb :=
    Naturals.le_sub_of_add_le (Nat.add_comm b draw ▸ Nat.add_le_add hb hBal)
  step_drain_bound r renew draw delta hFl hDr := by
    have hPos : 0 < (r + renew) - draw := Nat.lt_of_lt_of_le hFloor hFl
    have hDrawLe : draw ≤ r + renew := by
      cases Nat.lt_or_ge (r + renew) draw with
      | inl hLt =>
        rw [sub_eq_zero_of_le (Nat.le_of_lt hLt)] at hPos
        exact absurd hPos (Nat.lt_irrefl 0)
      | inr hOk => exact hOk
    have hSum : ((r + renew) - draw + delta) + renew ≤ r + renew := by
      rw [Nat.add_assoc ((r + renew) - draw) delta renew, Nat.add_comm delta renew]
      exact Nat.le_trans (Nat.add_le_add_left hDr ((r + renew) - draw))
        (Nat.le_of_eq (Naturals.sub_add_cancel hDrawLe))
    have hCancel : ∀ a b k : Nat, a + k ≤ b + k → a ≤ b := by
      intro a b k h
      induction k with
      | zero => exact h
      | succ k ih => exact ih (Nat.le_of_succ_le_succ h)
    exact hCancel _ _ renew hSum
  archimedean_breach res₀ delta hPos := by
    have hDeltaPos : 0 < delta := by
      cases Nat.lt_or_ge 0 delta with
      | inl hLt => exact hLt
      | inr hGe => exact absurd hGe hPos
    refine ⟨res₀ + 1, fun hLe => ?_⟩
    have hMul : res₀ + 1 ≤ (res₀ + 1) * delta :=
      Nat.le_trans (Nat.le_of_eq (Nat.mul_one (res₀ + 1)).symm)
        (Nat.mul_le_mul_left (res₀ + 1) hDeltaPos)
    have hLt : res₀ < floor + (res₀ + 1) * delta :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self res₀) (Nat.le_trans hMul (Nat.le_add_left _ floor))
    exact Nat.not_le_of_lt hLt hLe

theorem nat_ecology_via_ordered_spec
    (floor res₀ renewal metabDraw driftDraw : Nat) (hFloor : 0 < floor) :
    let spec := natEcologySpec floor renewal metabDraw driftDraw hFloor
    (floor ≤ res₀ → metabDraw + driftDraw ≤ renewal →
      Viability.Kernel (ecologyProcess spec) (fun r => floor ≤ r) res₀ ∧
      ∀ t : Nat, floor ≤ ecologyOrbit spec res₀ t) ∧
    (renewal < metabDraw + driftDraw →
      ¬ (∀ t : Nat, floor ≤ ecologyOrbit spec res₀ t) ∧
      ¬ Viability.Kernel (ecologyProcess spec) (fun r => floor ≤ r) res₀) := by
  intro spec
  refine ⟨fun hInit hBal => scale_ecology_viable_kernel spec res₀ hInit hBal,
    fun hDrain => ?_⟩
  let delta := (metabDraw + driftDraw) - renewal
  have hPos : 0 < delta := SupportGated.sub_pos_of_lt hDrain
  have hNotLe : ¬ (delta ≤ 0) := Nat.not_le_of_gt hPos
  have hEq : renewal + delta = metabDraw + driftDraw :=
    Naturals.add_sub_of_le (Nat.le_of_lt hDrain)
  exact scale_ecology_overload_breaches spec res₀ delta hNotLe (Nat.le_of_eq hEq)


end GenerativeViability.ReserveCoupledReading
