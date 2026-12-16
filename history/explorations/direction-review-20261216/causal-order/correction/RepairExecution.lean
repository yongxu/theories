import Presentation

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

/-- Admission rule `b` applied to `D`: keeps one-step transitions whose newly seen events
are permitted by `b`. -/
def restrict {S E : Type u} {D : System S}
    (H : Presentation D E) (b : E → Prop) : System S :=
  { root := D.root, step := fun x y => D.step x y ∧ ∀ e, H.seen y e → ¬ H.seen x e → b e }

/-- State `y` is reachable from `x` in `D` and every event added between `x` and `y` satisfies `b`. -/
def Supported {S E : Type u} {D : System S}
    (H : Presentation D E) (x : S) (b : E → Prop) (y : S) : Prop :=
  D.Reach x y ∧ ∀ e, H.seen y e → ¬ H.seen x e → b e

/-- Reachability in the restricted system coincides with `Supported`. -/
theorem reach_iff {S E : Type u} {D : System S}
    (H : Presentation D E) (x : S) (b : E → Prop) (y : S) :
    (restrict H b).Reach x y ↔ Supported H x b y := by
  constructor
  · intro h
    induction h with
    | refl =>
      exact ⟨Reach.refl x, fun _ hxe hnxe => False.elim (hnxe hxe)⟩
    | tail _ hstep ih =>
      refine ⟨Reach.tail ih.1 hstep.1, fun e hve hnxe => ?_⟩
      exact Classical.byContradiction fun hnbe =>
        hnbe (hstep.2 e hve fun hue => hnbe (ih.2 e hue hnxe))
  · rintro ⟨hxy, hallow⟩
    revert hallow
    induction hxy with
    | refl =>
      intro _
      exact Reach.refl x
    | tail hxu hstep ih =>
      intro hallow
      exact Reach.tail
        (ih fun e hue hnxe =>
          hallow e ((H.reach_iff _ _).mp (Reach.ofStep hstep) e hue) hnxe)
        ⟨hstep, fun e hve hnue =>
          hallow e hve fun hxe => hnue ((H.reach_iff _ _).mp hxu e hxe)⟩

/-- Any `D`-step between two `Supported` states is a valid step of `restrict H b`. -/
theorem restrict_step_of_supported {S E : Type u} {D : System S} {H : Presentation D E}
    {x y z : S} {b : E → Prop}
    (hy : Supported H x b y) (hz : Supported H x b z) (hstep : D.step y z) :
    (restrict H b).step y z :=
  ⟨hstep, fun e hze hnye =>
    hz.2 e hze fun hxe => hnye ((H.reach_iff x y).mp hy.1 e hxe)⟩

/-- Any `D`-reachability between two `Supported` states lifts to `restrict H b`. -/
theorem restrict_reach_of_supported {S E : Type u} {D : System S} {H : Presentation D E}
    {x y z : S} {b : E → Prop}
    (hy : Supported H x b y) (hz : Supported H x b z) (hyz : D.Reach y z) :
    (restrict H b).Reach y z :=
  (reach_iff H y b z).mpr
    ⟨hyz, fun e hze hnye =>
      hz.2 e hze fun hxe => hnye ((H.reach_iff x y).mp hy.1 e hxe)⟩

/-- `goal` holds at `x` and at every state reachable from `x` in `R`. -/
def Lasts {S : Type u} (R : System S) (goal : S → Prop) (x : S) : Prop :=
  ∀ y, R.Reach x y → goal y

theorem Lasts.along {S : Type u} {R : System S} {goal : S → Prop} {x y : S}
    (hx : Lasts R goal x) (hxy : R.Reach x y) : Lasts R goal y :=
  fun z hyz => hx z (hxy.trans hyz)

/-- Well-founded inevitability: regardless of scheduling in `R`, execution reaches `done`
without deadlocking beforehand. -/
inductive Sure {S : Type u} (R : System S) (done : S → Prop) : S → Prop where
  | hit {s : S} : done s → Sure R done s
  | more {s : S} : (∃ t, R.step s t) → (∀ t, R.step s t → Sure R done t) → Sure R done s

theorem Sure.step {S : Type u} {R : System S} {done : S → Prop}
    (hclosed : ∀ {u v : S}, done u → R.step u v → done v)
    {x y : S} (hx : Sure R done x) (hxy : R.step x y) : Sure R done y := by
  cases hx with
  | hit hdone => exact Sure.hit (hclosed hdone hxy)
  | more _ hnext => exact hnext y hxy

theorem Sure.along {S : Type u} {R : System S} {done : S → Prop}
    (hclosed : ∀ {u v : S}, done u → R.step u v → done v)
    {x y : S} (hx : Sure R done x) (hxy : R.Reach x y) : Sure R done y := by
  induction hxy with
  | refl => exact hx
  | tail _ hstep ih => exact Sure.step hclosed ih hstep

theorem Sure.reaches {S : Type u} {R : System S} {done : S → Prop} {x : S}
    (hx : Sure R done x) : ∃ w, done w ∧ R.Reach x w := by
  induction hx with
  | hit hdone =>
    exact ⟨_, hdone, Reach.refl _⟩
  | more hstep _ ih =>
    rcases hstep with ⟨t, hst⟩
    rcases ih t hst with ⟨w, hdw, htw⟩
    exact ⟨w, hdw, (Reach.ofStep hst).trans htw⟩

theorem Sure.no_endless {S : Type u} {R : System S} {done : S → Prop} {x : S}
    (hx : Sure R done x) (f : Nat → S) (hf0 : f 0 = x)
    (hchain : ∀ n, ¬ done (f n) ∧ R.step (f n) (f (n + 1))) : False := by
  revert f hf0 hchain
  induction hx with
  | hit hdone =>
    intro f hf0 hchain
    exact (hchain 0).1 (hf0.symm ▸ hdone)
  | more _ _ ih =>
    intro f hf0 hchain
    exact ih (f 1) (hf0 ▸ (hchain 0).2) (fun n => f (n + 1)) rfl (fun n => hchain (n + 1))

/-- Under admission rule `b`, execution from `x` stays in `safe` and inevitably reaches a state
from which `goal` holds permanently under the same rule `b`. -/
def Wins {S E : Type u} {D : System S}
    (H : Presentation D E) (x : S) (safe goal : S → Prop) (b : E → Prop) : Prop :=
  (∀ y, (restrict H b).Reach x y → safe y) ∧ Sure (restrict H b) (Lasts (restrict H b) goal) x

/-- State `z` lies at or above some witness in `W` in `D`. -/
def Above {S : Type u} (D : System S) (W : S → Prop) (z : S) : Prop :=
  ∃ w, W w ∧ D.Reach w z

/-- There exists an infinite `D`-step chain remaining inside `region`. -/
def Endless {S : Type u} (D : System S) (region : S → Prop) : Prop :=
  ∃ f : Nat → S, ∀ n, region (f n) ∧ D.step (f n) (f (n + 1))

/-- Intrinsic characterization of a winning admission rule on a reachable zone `Z`
via a stabilization frontier `W`. -/
structure Test {S : Type u} (D : System S) (Z safe goal W : S → Prop) : Prop where
  keep : ∀ y, Z y → safe y
  stable : ∀ y, Z y → Above D W y → goal y
  extend : ∀ y, Z y → ¬ Above D W y → ∃ w, W w ∧ D.Reach y w
  ends : ¬ Endless D (fun y => Z y ∧ ¬ Above D W y)

private theorem reach_eq_or_exists_step {S : Type u} {R : System S} {y w : S}
    (hyw : R.Reach y w) : y = w ∨ ∃ t, R.step y t := by
  induction hyw with
  | refl => exact Or.inl rfl
  | tail _ hstep ih =>
    rcases ih with rfl | h
    · exact Or.inr ⟨_, hstep⟩
    · exact Or.inr h

/-- Sufficiency: a frontier `W` inside `Supported H x b` satisfying `Test` guarantees `Wins`. -/
theorem wins_of_test {S E : Type u} {D : System S} {H : Presentation D E}
    {x : S} {b : E → Prop} {safe goal W : S → Prop}
    (inc : ∀ w, W w → Supported H x b w)
    (test : Test D (Supported H x b) safe goal W) :
    Wins H x safe goal b := by
  refine ⟨fun y hy => test.keep y ((reach_iff H x b y).mp hy), ?_⟩
  let R := restrict H b
  let done := Lasts R goal
  let Bad : S → Prop := fun y => Supported H x b y ∧ ¬ Sure R done y
  have hnotAbove : ∀ {y : S}, Bad y → ¬ Above D W y := by
    rintro y ⟨hySup, hnySure⟩ ⟨w, hWw, hwy⟩
    apply hnySure
    apply Sure.hit
    intro z hyz
    have hxz : R.Reach x z := ((reach_iff H x b y).mpr hySup).trans hyz
    have hzSup : Supported H x b z := (reach_iff H x b z).mp hxz
    have hDyz : D.Reach y z := ((reach_iff H y b z).mp hyz).1
    exact test.stable z hzSup ⟨w, hWw, hwy.trans hDyz⟩
  have hstepBad : ∀ y : { y : S // Bad y }, ∃ t : { y : S // Bad y }, D.step y.val t.val := by
    rintro ⟨y, hyBad⟩
    have hnAbove : ¬ Above D W y := hnotAbove hyBad
    rcases test.extend y hyBad.1 hnAbove with ⟨w, hWw, hDyw⟩
    have hRyw : R.Reach y w := restrict_reach_of_supported hyBad.1 (inc w hWw) hDyw
    have hhasStep : ∃ t, R.step y t := by
      rcases reach_eq_or_exists_step hRyw with rfl | hst
      · exact False.elim (hnAbove ⟨_, hWw, Reach.refl _⟩)
      · exact hst
    have hbadNext : ∃ t, R.step y t ∧ ¬ Sure R done t :=
      Classical.byContradiction fun hno =>
        hyBad.2 (Sure.more hhasStep fun t hyt =>
          Classical.byContradiction fun hnt => hno ⟨t, hyt, hnt⟩)
    rcases hbadNext with ⟨t, hyt, hnt⟩
    have htSup : Supported H x b t :=
      (reach_iff H x b t).mp (Reach.tail ((reach_iff H x b y).mpr hyBad.1) hyt)
    exact ⟨⟨t, ⟨htSup, hnt⟩⟩, hyt.1⟩
  apply Classical.byContradiction
  intro hnSure
  have hxBad : Bad x :=
    ⟨⟨Reach.refl x, fun _ hxe hnxe => False.elim (hnxe hxe)⟩, hnSure⟩
  rcases Classical.axiomOfChoice hstepBad with ⟨next, hnext⟩
  let g : Nat → { y : S // Bad y } :=
    Nat.rec (motive := fun _ => { y : S // Bad y }) ⟨x, hxBad⟩ (fun _ cur => next cur)
  exact test.ends
    ⟨fun n => (g n).val, fun n => ⟨⟨(g n).property.1, hnotAbove (g n).property⟩, hnext (g n)⟩⟩

/-- Necessity: any winning admission rule `b` admits a stabilization frontier `W` inside
`Supported H x b` satisfying `Test`. -/
theorem test_of_wins {S E : Type u} {D : System S} {H : Presentation D E}
    {x : S} {b : E → Prop} {safe goal : S → Prop}
    (win : Wins H x safe goal b) :
    ∃ W : S → Prop, (∀ w, W w → Supported H x b w) ∧ Test D (Supported H x b) safe goal W := by
  let R := restrict H b
  let done := Lasts R goal
  let W : S → Prop := fun w => Supported H x b w ∧ done w
  have hclosed : ∀ {u v : S}, done u → R.step u v → done v :=
    fun hdone hstep => Lasts.along hdone (Reach.ofStep hstep)
  refine ⟨W, fun _ hw => hw.1, ?_⟩
  refine
    { keep := fun y hy => win.1 y ((reach_iff H x b y).mpr hy)
      stable := ?_
      extend := ?_
      ends := ?_ }
  · rintro y hy ⟨w, hw, hwy⟩
    exact hw.2 y (restrict_reach_of_supported hw.1 hy hwy)
  · intro y hy _
    have hxy : R.Reach x y := (reach_iff H x b y).mpr hy
    have hySure : Sure R done y := Sure.along hclosed win.2 hxy
    rcases Sure.reaches hySure with ⟨w, hwDone, hyw⟩
    exact ⟨w, ⟨(reach_iff H x b w).mp (hxy.trans hyw), hwDone⟩, ((reach_iff H y b w).mp hyw).1⟩
  · rintro ⟨f, hf⟩
    have hx0 : R.Reach x (f 0) := (reach_iff H x b (f 0)).mpr (hf 0).1.1
    have hSure0 : Sure R done (f 0) := Sure.along hclosed win.2 hx0
    refine Sure.no_endless hSure0 f rfl fun n => ⟨?_, ?_⟩
    · intro hdone
      exact (hf n).1.2 ⟨f n, ⟨(hf n).1.1, hdone⟩, Reach.refl (f n)⟩
    · exact restrict_step_of_supported (hf n).1.1 (hf (n + 1)).1.1 (hf n).2

end Intrinsic.Repair
