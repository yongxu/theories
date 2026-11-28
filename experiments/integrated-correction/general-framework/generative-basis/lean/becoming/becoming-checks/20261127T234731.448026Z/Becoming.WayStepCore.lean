import Becoming.RegimeMargin

/-!
# WayStepCore: shared single-step, generation, and course primitives on ways and levels

AI-written (Explanatory Compression Wave 4, 28 November 2026).

Extracted below `Becoming.WayUnderARule`, `Becoming.LineOnAStock`, `Becoming.PacedStock`, and
`Becoming.StockFlowCore` so that unit-way step mechanics, generations, courses, decidable
continuation guards, and drawdown step bounds compile directly on `Becoming.RegimeMargin`
without pulling `TurningInTime`, `GuardedStep`, `RuleCapture`, `SelectionTerm`, or
`ReadingsPersist`.

Every declaration preserves its exact fully qualified name under `Becoming.WayUnderARule` or
`Becoming.LineOnAStock`, exact signature, exact attributes, and empty axiom report.
-/

namespace Becoming

namespace WayUnderARule

variable {U R : Type}

/-! ## 0. Shared single-step primitives on ways and levels -/

/-- The way after a single-rule step at level `x`: each unit in turn leaves its kids where `x`
meets its need, and nothing where it does not. -/
def stepAfter (need : U → Nat) (kids : U → List U) : List U → Nat → List U
  | [], _ => []
  | u :: w, x => cond (decide (need u ≤ x)) (kids u) [] ++ stepAfter need kids w x

attribute [simp] stepAfter

/-- What a way takes: the total of its units' uses (`Becoming.total`, the total of `Prelude`). -/
abbrev taken (use : U → Nat) (w : List U) : Nat := total w use

/-- The level after a single-rule step: `RegimeMargin.step` under what every unit present takes. -/
def stepLeft (giving : Nat → Nat) (use : U → Nat) (w : List U) (x : Nat) : Nat :=
  RegimeMargin.step giving (taken use w) x

/-- Some unit of a way has its need met at the level. -/
abbrev stepGoes (need : U → Nat) (s : List U × Nat) : Prop := ∃ u, u ∈ s.1 ∧ need u ≤ s.2

/-- The kids of every unit of a way, in order: the way after a step at which every need is met. -/
def allKids (kids : U → List U) : List U → List U
  | [] => []
  | u :: w => kids u ++ allKids kids w

attribute [simp] allKids

/-- The `n`-th generation of a way with no level in it: the kids of the kids … of its units. -/
def generation (kids : U → List U) : Nat → List U → List U
  | 0, w => w
  | n + 1, w => allKids kids (generation kids n w)

/-- Every unit of every single-rule generation of `w` needs something. -/
abbrev stepNeeding (need : U → Nat) (kids : U → List U) (w : List U) : Prop :=
  ∀ n u, u ∈ generation kids n w → 0 < need u

/-- A configuration of a way and level from which what its way takes holds: the way is not empty,
every unit's need is met at the level, and the level is at or above what the way takes and `y` of
it. -/
abbrev Holds (need use : U → Nat) (y : Nat → Nat) (s : List U × Nat) : Prop :=
  s.1 ≠ [] ∧ (∀ u, u ∈ s.1 → need u ≤ s.2) ∧ taken use s.1 + y (taken use s.1) ≤ s.2

/-- The regime at a way `w`: giving short of what `w` takes below `y` of it, meeting it from there
up to `hi`, and the step under it keeping the level within `hi`. -/
abbrev Regime (giving : Nat → Nat) (use : U → Nat) (y : Nat → Nat) (hi : Nat) (w : List U) : Prop :=
  RegimeMargin.Short giving (taken use w) (y (taken use w)) ∧
    RegimeMargin.Meets giving (taken use w) (y (taken use w)) hi ∧
    RegimeMargin.Keeps giving (taken use w) hi

/-- Every unit with `S` in `w` needs at most `m`. -/
abbrev Below (need : U → Nat) (S : U → Prop) (m : Nat) (w : List U) : Prop :=
  ∀ u, u ∈ w → S u → need u ≤ m

theorem mem_cond {a : U} {l : List U} : ∀ {b : Bool}, a ∈ cond b l [] → b = true ∧ a ∈ l
  | true, m => ⟨rfl, m⟩
  | false, m => nomatch m

theorem mem_cond_of {a : U} {l : List U} : ∀ {b : Bool}, b = true → a ∈ l → a ∈ cond b l []
  | true, _, m => m

/-- At a level, either every unit of a way has its need met, or some unit's need is above it. -/
theorem met_or_unmet (need : U → Nat) (z : Nat) :
    ∀ w : List U, (∀ u, u ∈ w → need u ≤ z) ∨ ∃ u, u ∈ w ∧ z < need u :=
  fun w => gather_listed (D := fun u => need u ≤ z) w
    (fun u mem k => (Nat.lt_or_ge z (need u)).elim (fun lt => .inr ⟨u, mem, lt⟩) k) Or.inl

/-- Whether some unit of a way has its need met at `x`, computed along the way. -/
def anyMet (need : U → Nat) (x : Nat) : List U → Bool
  | [] => false
  | u :: w => decide (need u ≤ x) || anyMet need x w

theorem anyMet_iff (need : U → Nat) (x : Nat) :
    ∀ w : List U, anyMet need x w = true ↔ ∃ u, u ∈ w ∧ need u ≤ x
  | [] => ⟨fun h => absurd h Bool.false_ne_true, fun ⟨_, m, _⟩ => nomatch m⟩
  | v :: w => by
    show (decide (need v ≤ x) || anyMet need x w) = true ↔ _
    cases hv : decide (need v ≤ x) with
    | true => exact ⟨fun _ => ⟨v, .head w, of_decide_eq_true hv⟩, fun _ => rfl⟩
    | false =>
      exact (anyMet_iff need x w).trans
        ⟨fun ⟨u, m, le⟩ => ⟨u, .tail v m, le⟩,
         fun ⟨u, m, le⟩ => by
          cases m with
          | head => exact absurd (hv.symm.trans (decide_eq_true le)) Bool.false_ne_true
          | tail _ m' => exact ⟨u, m', le⟩⟩

/-- Whether some unit's need is met at `(w, x)` is decided, by `anyMet`. -/
instance stepGoesDecidable (need : U → Nat) (s : List U × Nat) : Decidable (stepGoes need s) :=
  decidable_of_iff (anyMet need s.2 s.1 = true) (anyMet_iff need s.2 s.1)

/-- A list that is not empty has a member. -/
theorem mem_of_ne_nil : ∀ {l : List U}, l ≠ [] → ∃ v, v ∈ l
  | [], ne => absurd rfl ne
  | v :: l, _ => ⟨v, .head l⟩

/-- A step under a draw at least the level leaves nothing, with nothing given from nothing. -/
theorem step_zero {giving : Nat → Nat} {H x : Nat} (nothing : RegimeMargin.FromNothing giving)
    (le : x ≤ H) : RegimeMargin.step giving H x = 0 := by
  show x - H + giving (x - H) = 0
  rw [sub_eq_zero_of_le le]
  exact (Nat.zero_add _).trans nothing

/-- Below `H + y`, a step lowers the level or leaves nothing: `TurningInTime.held_above`
contraposed. -/
theorem step_lowers {giving : Nat → Nat} {H y D z : Nat} (short : RegimeMargin.Short giving H y)
    (nothing : RegimeMargin.FromNothing giving) (more : H ≤ D) (below : z < H + y) :
    RegimeMargin.step giving D z = 0 ∨ RegimeMargin.step giving D z < z :=
  (Nat.lt_or_ge (RegimeMargin.step giving D z) z).elim .inr fun ge => match z, below, ge with
    | 0, _, _ => .inl (step_zero nothing (Nat.zero_le D))
    | _ + 1, below, ge => absurd (TurningInTime.held_above nothing short more (Nat.succ_pos _) ge)
        (Nat.not_le_of_gt below)

section BaseStep

variable {need : U → Nat} {kids : U → List U}

/-- The way after a step is `List.flatMap` of what each unit leaves. -/
theorem after_flatMap (x : Nat) :
    ∀ w : List U, stepAfter need kids w x = w.flatMap fun u => cond (decide (need u ≤ x)) (kids u) []
  | [] => rfl
  | u :: w => congrArg (cond (decide (need u ≤ x)) (kids u) [] ++ ·) (after_flatMap x w)

/-- A unit is in the way after a step at `x` exactly where it is a kid of a unit of the way whose
need `x` meets. -/
theorem mem_after_iff {x : Nat} {v : U} {w : List U} :
    v ∈ stepAfter need kids w x ↔ ∃ u, u ∈ w ∧ need u ≤ x ∧ v ∈ kids u :=
  (Eq.subst (motive := fun l => v ∈ l ↔ ∃ u, u ∈ w ∧ v ∈ cond (decide (need u ≤ x)) (kids u) [])
      (after_flatMap x w).symm ListTests.mem_flatMap_iff).trans
    ⟨fun ⟨u, mu, mc⟩ => match mem_cond mc with
      | ⟨e, mk⟩ => ⟨u, mu, of_decide_eq_true e, mk⟩,
     fun ⟨u, mu, le, mk⟩ => ⟨u, mu, mem_cond_of (decide_eq_true le) mk⟩⟩

/-- Where every unit's need is met at `x`, the way after a step is all the kids. -/
theorem after_of_met {x : Nat} :
    ∀ {w : List U}, (∀ u, u ∈ w → need u ≤ x) → stepAfter need kids w x = allKids kids w
  | [], _ => rfl
  | u :: w, met =>
    (congrArg (fun b => cond b (kids u) [] ++ stepAfter need kids w x)
        (decide_eq_true (met u (.head w)))).trans
      (congrArg (kids u ++ ·) (after_of_met fun v m => met v (.tail u m)))

/-- All the kids of a way are `List.flatMap kids` of it. -/
theorem allKids_flatMap : ∀ w : List U, allKids kids w = w.flatMap kids
  | [] => rfl
  | u :: w => congrArg (kids u ++ ·) (allKids_flatMap w)

/-- A unit is among all the kids of a way exactly where it is a kid of a unit of the way. -/
theorem mem_allKids_iff {v : U} {w : List U} : v ∈ allKids kids w ↔ ∃ u, u ∈ w ∧ v ∈ kids u :=
  Eq.subst (motive := fun l => v ∈ l ↔ ∃ u, u ∈ w ∧ v ∈ kids u) (allKids_flatMap w).symm
    ListTests.mem_flatMap_iff

/-- A unit of the way at step `k` of a single-rule course is a unit of the `k`-th generation of the
start's way. -/
theorem mem_generation {giving : Nat → Nat} {use : U → Nat} (s : List U × Nat) :
    ∀ k u,
      u ∈ (Law.orbit (TurningInTime.pair (stepAfter need kids) (stepLeft giving use)) s k).1 →
        u ∈ generation kids k s.1
  | 0, _, m => m
  | k + 1, _, m =>
    match (mem_after_iff (need := need) (kids := kids)
        (w := (Law.orbit (TurningInTime.pair (stepAfter need kids) (stepLeft giving use)) s k).1)
        (x := (Law.orbit (TurningInTime.pair (stepAfter need kids) (stepLeft giving use)) s k).2)).mp m with
    | ⟨p, mp, _, mk⟩ => mem_allKids_iff.mpr ⟨p, mem_generation s k p mp, mk⟩

end BaseStep

/-! ## 1. Multi-rule step, course, and continuation guard -/

/-- The way and the rule after a step at level `x`: the way is `stepAfter` under the kids of the
rule in force, and the rule is `next` of the way present before the step and the rule in force. -/
def after (need : U → Nat) (kids : R → U → List U) (next : List U → R → R) (p : List U × R)
    (x : Nat) : List U × R :=
  (stepAfter need (kids p.2) p.1 x, next p.1 p.2)

/-- The level after a step: `stepLeft` at the way; the rule is not read. -/
def left (giving : Nat → Nat) (use : U → Nat) (p : List U × R) (x : Nat) : Nat :=
  stepLeft giving use p.1 x

/-- The pair's step: the way and rule after a step and the level after it
(`TurningInTime.pair`). -/
abbrev step (need : U → Nat) (kids : R → U → List U) (next : List U → R → R)
    (giving : Nat → Nat) (use : U → Nat) : (List U × R) × Nat → (List U × R) × Nat :=
  TurningInTime.pair (after need kids next) (left giving use)

/-- The course: the pair's orbit from `s`. -/
abbrev course (need : U → Nat) (kids : R → U → List U) (next : List U → R → R)
    (giving : Nat → Nat) (use : U → Nat) (s : (List U × R) × Nat) : Nat → (List U × R) × Nat :=
  Law.orbit (step need kids next giving use) s

/-- Some unit of the way has its need met at the level: `stepGoes` at the way and the level. -/
def Goes (need : U → Nat) (s : (List U × R) × Nat) : Prop :=
  stepGoes need (s.1.1, s.2)

/-- Whether some unit's need is met is decided: `stepGoesDecidable`. -/
instance goesDecidable (need : U → Nat) (s : (List U × R) × Nat) : Decidable (Goes need s) :=
  stepGoesDecidable need (s.1.1, s.2)

end WayUnderARule

namespace LineOnAStock

variable {U : Type}

/-! ## 2. Single-rule way and stock primitives -/

/-- The way after a step at level `x`: each unit in turn leaves its kids where `x` meets its need,
and nothing where it does not (`WayUnderARule.stepAfter`). -/
abbrev after (need : U → Nat) (kids : U → List U) : List U → Nat → List U :=
  WayUnderARule.stepAfter need kids

/-- What a way takes: the total of its units' uses (`WayUnderARule.taken`). -/
abbrev taken (use : U → Nat) (w : List U) : Nat := WayUnderARule.taken use w

/-- The level after a step: `RegimeMargin.step` under what every unit present at the step takes
(`WayUnderARule.stepLeft`). -/
abbrev left (giving : Nat → Nat) (use : U → Nat) (w : List U) (x : Nat) : Nat :=
  WayUnderARule.stepLeft giving use w x

/-- Some unit of the way has its need met at the level (`WayUnderARule.stepGoes`). -/
abbrev Goes (need : U → Nat) (s : List U × Nat) : Prop := WayUnderARule.stepGoes need s

/-- The pair's step: the way after a step and the level after it (`TurningInTime.pair`). -/
abbrev step (need : U → Nat) (kids : U → List U) (giving : Nat → Nat) (use : U → Nat) :
    List U × Nat → List U × Nat :=
  TurningInTime.pair (after need kids) (left giving use)

/-- The course: the pair's orbit from `s`. -/
abbrev course (need : U → Nat) (kids : U → List U) (giving : Nat → Nat) (use : U → Nat)
    (s : List U × Nat) : Nat → List U × Nat :=
  Law.orbit (step need kids giving use) s

/-- The kids of every unit of a way, in order (`WayUnderARule.allKids`). -/
abbrev allKids (kids : U → List U) : List U → List U := WayUnderARule.allKids kids

/-- The `n`-th generation of a way with no level in it (`WayUnderARule.generation`). -/
abbrev generation (kids : U → List U) : Nat → List U → List U := WayUnderARule.generation kids

/-- A configuration from which what its way takes holds (`WayUnderARule.Holds`). -/
abbrev Holds (need use : U → Nat) (y : Nat → Nat) (s : List U × Nat) : Prop :=
  WayUnderARule.Holds need use y s

/-- The regime at a way `w` (`WayUnderARule.Regime`). -/
abbrev Regime (giving : Nat → Nat) (use : U → Nat) (y : Nat → Nat) (hi : Nat) (w : List U) : Prop :=
  WayUnderARule.Regime giving use y hi w

/-- Every unit of every generation of `w` needs something (`WayUnderARule.stepNeeding`). -/
abbrev Needing (need : U → Nat) (kids : U → List U) (w : List U) : Prop :=
  WayUnderARule.stepNeeding need kids w

theorem mem_cond {a : U} {l : List U} : ∀ {b : Bool}, a ∈ cond b l [] → b = true ∧ a ∈ l :=
  WayUnderARule.mem_cond

theorem mem_cond_of {a : U} {l : List U} : ∀ {b : Bool}, b = true → a ∈ l → a ∈ cond b l [] :=
  WayUnderARule.mem_cond_of

/-- At a level, either every unit of a way has its need met, or some unit's need is above it. -/
theorem met_or_unmet (need : U → Nat) (z : Nat) :
    ∀ w : List U, (∀ u, u ∈ w → need u ≤ z) ∨ ∃ u, u ∈ w ∧ z < need u :=
  WayUnderARule.met_or_unmet need z

/-- Whether some unit of a way has its need met at `x`, computed along the way. -/
abbrev anyMet (need : U → Nat) (x : Nat) : List U → Bool := WayUnderARule.anyMet need x

theorem anyMet_iff (need : U → Nat) (x : Nat) :
    ∀ w : List U, anyMet need x w = true ↔ ∃ u, u ∈ w ∧ need u ≤ x :=
  WayUnderARule.anyMet_iff need x

/-- Whether some unit's need is met is decided (`WayUnderARule.stepGoesDecidable`). -/
instance goesDecidable (need : U → Nat) (s : List U × Nat) : Decidable (Goes need s) :=
  WayUnderARule.stepGoesDecidable need s

/-- A list that is not empty has a member. -/
theorem mem_of_ne_nil : ∀ {l : List U}, l ≠ [] → ∃ v, v ∈ l :=
  WayUnderARule.mem_of_ne_nil

section Step

variable {need : U → Nat} {kids : U → List U}

/-- The way after a step is `List.flatMap` of what each unit leaves. -/
theorem after_flatMap (x : Nat) :
    ∀ w : List U, after need kids w x = w.flatMap fun u => cond (decide (need u ≤ x)) (kids u) [] :=
  WayUnderARule.after_flatMap x

/-- **Who is in the next way.** A unit is in the way after a step at `x` exactly where it is a kid of
a unit of the way whose need `x` meets. -/
theorem mem_after_iff {x : Nat} {v : U} {w : List U} :
    v ∈ after need kids w x ↔ ∃ u, u ∈ w ∧ need u ≤ x ∧ v ∈ kids u :=
  WayUnderARule.mem_after_iff

/-- Where every unit's need is met at `x`, the way after a step is all the kids. -/
theorem after_of_met {x : Nat} :
    ∀ {w : List U}, (∀ u, u ∈ w → need u ≤ x) → after need kids w x = allKids kids w :=
  WayUnderARule.after_of_met

/-- All the kids of a way are `List.flatMap kids` of it. -/
theorem allKids_flatMap : ∀ w : List U, allKids kids w = w.flatMap kids :=
  WayUnderARule.allKids_flatMap

/-- A unit is among all the kids of a way exactly where it is a kid of a unit of the way. -/
theorem mem_allKids_iff {v : U} {w : List U} : v ∈ allKids kids w ↔ ∃ u, u ∈ w ∧ v ∈ kids u :=
  WayUnderARule.mem_allKids_iff

/-- The `n`-th generation is `allKids` taken `n` times. -/
theorem generation_orbit (w : List U) : ∀ n, generation kids n w = Law.orbit (allKids kids) w n
  | 0 => rfl
  | n + 1 => congrArg (allKids kids) (generation_orbit w n)

/-- Where every unit has kids, every generation of a way with a member has a member. -/
theorem generation_mem (some : ∀ u, kids u ≠ []) {v : U} {w : List U} (mv : v ∈ w) :
    ∀ n, ∃ u, u ∈ generation kids n w
  | 0 => ⟨v, mv⟩
  | n + 1 => match generation_mem some mv n with
    | ⟨u, mu⟩ => match mem_of_ne_nil (some u) with
      | ⟨c, mc⟩ => ⟨c, mem_allKids_iff.mpr ⟨u, mu, mc⟩⟩

/-- A unit of the way at step `k` of any course is a unit of the `k`-th generation of the start's
way. -/
theorem mem_generation {giving : Nat → Nat} {use : U → Nat} (s : List U × Nat) :
    ∀ k u, u ∈ (course need kids giving use s k).1 → u ∈ generation kids k s.1 :=
  WayUnderARule.mem_generation s

end Step

/-- A step under a draw at least the level leaves nothing, with nothing given from nothing. -/
theorem step_zero {giving : Nat → Nat} {H x : Nat} (nothing : RegimeMargin.FromNothing giving)
    (le : x ≤ H) : RegimeMargin.step giving H x = 0 :=
  WayUnderARule.step_zero nothing le

/-- **Below `H + y`, a step lowers the level or leaves nothing.** With giving short of `H` below `y`
(`short`), nothing given from nothing (`nothing`), a draw `D` at least `H` (`more`) and a level `z`
below `H + y` (`below`): the step under `D` leaves nothing, or less than `z`. `TurningInTime.held_above`
contraposed (`WayUnderARule.step_lowers`); `WayOfUnits.step_falls` is this. -/
theorem step_lowers {giving : Nat → Nat} {H y D z : Nat} (short : RegimeMargin.Short giving H y)
    (nothing : RegimeMargin.FromNothing giving) (more : H ≤ D) (below : z < H + y) :
    RegimeMargin.step giving D z = 0 ∨ RegimeMargin.step giving D z < z :=
  WayUnderARule.step_lowers short nothing more below

section All

variable {need : U → Nat} {kids : U → List U} {use : U → Nat} {giving : Nat → Nat}

/-- **While every need is met, the course is the course as it was under `allKids`.** Under any `need`,
`kids`, giving and use, from any start: where at every step before `n` every unit's need is met, the
course at step `n` is the orbit of `TurningInTime.asItWas (allKids kids)` under the same level step.
By `after_of_met`, step by step. -/
theorem course_asItWas {s : List U × Nat} :
    ∀ n, (∀ j, j < n → ∀ u, u ∈ (course need kids giving use s j).1 →
        need u ≤ (course need kids giving use s j).2) →
      course need kids giving use s n = Law.orbit (TurningInTime.asItWas (allKids kids)
        (fun w x => RegimeMargin.step giving (taken use w) x)) s n
  | 0, _ => rfl
  | n + 1, met =>
    (congrArg (fun z => (z, left giving use (course need kids giving use s n).1
        (course need kids giving use s n).2)) (after_of_met (met n (Nat.lt_succ_self n)))).trans
      (congrArg (TurningInTime.asItWas (allKids kids) (fun w x => RegimeMargin.step giving (taken use w) x))
        (course_asItWas n fun j lt => met j (Nat.lt_succ_of_lt lt)))

/-- While every need is met, the way at step `n` is the `n`-th generation: `course_asItWas` with
`TurningInTime.asItWas_way`. -/
theorem way_while_met {w : List U} {x n : Nat}
    (met : ∀ j, j < n → ∀ u, u ∈ (course need kids giving use (w, x) j).1 →
      need u ≤ (course need kids giving use (w, x) j).2) :
    (course need kids giving use (w, x) n).1 = generation kids n w :=
  (congrArg Prod.fst (course_asItWas n met)).trans
    ((TurningInTime.asItWas_way _ _ (w, x) n).trans (generation_orbit w n).symm)

/-- **On a course that goes on, what the way takes is less than the level.** With nothing given from
nothing (`nothing`) and every unit of every generation of the start's way needing something
(`needs`), under any `kids`: where some unit's need is met at step `n + 1`, what the way takes at step
`n` is less than the level there. A draw at or above the level leaves nothing (`step_zero`), which
meets no need. -/
theorem taken_below (nothing : RegimeMargin.FromNothing giving) {s : List U × Nat}
    (needs : Needing need kids s.1) {n : Nat}
    (goes : Goes need (course need kids giving use s (n + 1))) :
    taken use (course need kids giving use s n).1 < (course need kids giving use s n).2 :=
  (Nat.lt_or_ge (taken use (course need kids giving use s n).1)
      (course need kids giving use s n).2).elim id fun ge =>
    match goes with
    | ⟨u, mu, le⟩ => absurd (Nat.le_trans le (Nat.le_of_eq (step_zero nothing ge)))
        (Nat.not_le_of_gt (needs (n + 1) u (mem_generation s (n + 1) u mu)))

end All

end LineOnAStock

end Becoming
