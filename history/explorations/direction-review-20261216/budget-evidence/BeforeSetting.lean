import BudgetSignal
import AttachedBits
import LongGuarantee

/-! One read is booked. A signal may determine its setting. The number
of attempts is disclosed after measurement, before choosing a script. -/
set_option autoImplicit false
namespace InTime
open Composite JointDecision.Attempts LateRead
noncomputable section
variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {S : Type}

/-- Each long-case plan must actually succeed for every history and
every outcome of positive conditional probability. -/
def secure (d : Two G) (short long : Set S) (k r : ℝ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (M : S → Fixed Y) (f g : S → Y → Plan G),
    (∀ t ∈ long, coversTwo d (M t) k (g t)) ∧
    ∀ s ∈ short, ∀ t ∈ long, r ≤ mixed d (M s) (M t) k (f s) (g t)

theorem noPromise (fr : d.Free) {k : ℝ} (lo : 0 ≤ k) (lt : k < 1)
    (short long : Set S) (hl : long.Nonempty) (r : ℝ) :
    ¬ secure d short long k r := by
  rintro ⟨Y, inst, M, f, g, safe, _⟩
  obtain ⟨t, ht⟩ := hl
  have h := timely fr _ _ (safe t ht) 1
  rw [noisy fr _ lo lt] at h
  contradiction

open Classical in
theorem secureValue (fr : d.Free) (short long : Set S) (hs : short.Nonempty) (hl : long.Nonempty) :
    IsGreatest {r | secure d short long 1 r}
      (if separated short long then 5/6 else 23/30) := by
  split
  · next sep =>
    constructor
    · obtain ⟨f, _, ef⟩ := knownExact fr 1 true
      obtain ⟨g, win, eg⟩ := knownExact fr 1 false
      refine ⟨Fin 3, inferInstance, fun s => if s ∈ short then meter true else meter false,
        fun _ => f, fun _ => g, ?_, ?_⟩
      · intro t ht
        simp only [if_neg (show t ∉ short from fun h => sep t h ht)]
        intro o i pos
        rw [← winIff, show wins d 2 (g o) = targets false o from win o]
        have mem := (possibleIff ..).mpr pos
        rw [exclude] at mem
        exact mem
      · intro s a t b
        simp only [if_pos a, if_neg (show t ∉ short from fun h => sep t h b)]
        norm_num [slots] at ef eg
        norm_num [mixed, ef, eg]
    · rintro r ⟨Y, inst, M, f, g, _, ok⟩
      obtain ⟨s, a⟩ := hs
      obtain ⟨t, b⟩ := hl
      exact (ok s a t b).trans ((earlyUpper fr _ _ zero_le_one le_rfl _ _).trans
        (by norm_num [informed]))
  · next collision =>
    constructor
    · obtain ⟨f, g, safe, _, eq⟩ := guardedExact fr
      exact ⟨Fin 3, inferInstance, fun _ => meter false, fun _ => f, fun _ => g,
        fun _ _ => safe, fun _ _ _ _ => eq.ge⟩
    · rintro r ⟨Y, inst, M, f, g, safe, ok⟩
      obtain ⟨s, a, b⟩ : ∃ s, s ∈ short ∧ s ∈ long :=
        Classical.byContradiction fun h => collision fun s a b => h ⟨s, a, b⟩
      exact (ok s a s b).trans (guardedBound fr _ _ _ (safe s b))

theorem bitsReady (j : Nat) :
    separated (signals bits j 1) (signals bits j 0) ↔ 3 ≤ j :=
  (separatesAt j).trans (hearingCost j)

/-- Slot 0 is before delivery. The latest setting slot is 3. The
observation then consumes slot 4 at either deadline, 5 or 6. -/
theorem beforeSetting (fr : d.Free) (j : Fin 4) {k : ℝ} (lo : 0 ≤ k) (hi : k ≤ 1) :
    IsGreatest {r | feasible d (signals bits j 1) (signals bits j 0) k r}
      (if 3 ≤ j.val then informed k else optimum k) := by
  have h := signalValue fr _ _ (observed bits j 1) (observed bits j 0) lo hi
  simpa only [bitsReady] using h

theorem safeAtSetting (fr : d.Free) (j : Fin 4) :
    IsGreatest {r | secure d (signals bits j 1) (signals bits j 0) 1 r}
      (if 3 ≤ j.val then 5/6 else 23/30) := by
  simpa only [bitsReady] using secureValue fr _ _ (observed bits j 1) (observed bits j 0)

theorem beforeThird (fr : d.Free) {X : Type} (tags : Tags X) {j : Nat} (early : j < 3)
    {k : ℝ} (lo : 0 ≤ k) (hi : k ≤ 1) :
    IsGreatest {r | feasible d (signals tags j 1) (signals tags j 0) k r} (optimum k) ∧
    IsGreatest {r | secure d (signals tags j 1) (signals tags j 0) 1 r} (23/30) := by
  obtain ⟨s, a, b⟩ := earlyCollision tags early
  have meet : ¬ separated (signals tags j 1) (signals tags j 0) := fun sep => sep s a b
  simpa only [if_neg meet] using And.intro
    (signalValue fr _ _ (observed tags j 1) (observed tags j 0) lo hi)
    (secureValue fr _ _ (observed tags j 1) (observed tags j 0))

end
end InTime
