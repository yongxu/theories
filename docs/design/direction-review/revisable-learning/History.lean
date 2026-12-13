import Release
import Becoming.Boundaries

/-! Relate the old presentation and closure laws to the same moving field. -/
namespace Release
open Generative NondualCore Becoming

/-- A readout may follow the entire changing field. It does not feed back
into the dynamics. This restriction matters for the equivalence below. -/
def withNames {D : Type} (describe : Field → D) (s : Field) (p q : Int) (n : Nat) :=
  ∃ w t, Trace (presentedProcess line describe) (present describe (add s p)) w
    (present describe t) ∧ q ∈ w ∧ w.length ≤ n

theorem samePaths {D : Type} (describe : Field → D) (s : Field) (p q : Int) (n : Nat) :
    withNames describe s p q n ↔ Reaches s p q n := by
  have eq (w : List Int) (t : Field) :
      Trace (presentedProcess line describe) (present describe (add s p)) w
        (present describe t) ↔ Trace line (add s p) w t :=
    presented_trace_exact line describe _ _ w
  constructor
  · rintro ⟨w,t,h,hit,len⟩
    exact ⟨w,t,(eq w t).mp h,hit,len⟩
  · rintro ⟨w,t,h,hit,len⟩
    exact ⟨w,t,(eq w t).mpr h,hit,len⟩

/-- Each pair refers to a separate experiment on the same resting field. -/
def linked (s : Field) (p q : Int) := ∃ n, Reaches s p q n

theorem linkedIff {s : Field} (r : Rest s) (p q : Int) :
    linked s p q ↔ Full s p q := by
  constructor
  · rintro ⟨n,path⟩
    exact ((reachesIff r p q n).mp path).2
  · intro full
    exact ⟨(p-q).toNat + (q-p).toNat + 1, (reachesIff r p q _).mpr ⟨by omega,full⟩⟩

/-- The least old boundary containing p for this derived relation. The
isolated point is included even when no release can begin there. -/
theorem region {s : Field} (r : Rest s) (p q : Int) :
    WithinClosure (linked s) p q ↔ p = q ∨ Full s p q := by
  constructor
  · intro inside
    have b : Boundary (linked s) p (fun i => p = i ∨ Full s p i) := by
      refine ⟨?_,Or.inl rfl⟩
      intro i j prior step
      have next := (linkedIff r i j).mp step
      right
      rcases prior with rfl | full
      · exact next
      intro k h
      by_cases e : Between p i k
      · exact full k e
      · exact next k (by unfold Between at *; omega)
    exact b.holds inside
  · rintro (rfl | full)
    · exact WithinClosure.refl p
    · exact WithinClosure.of_rel ((linkedIff r p q).mpr full)

/-- A finite horizon for a single perturbation is not closed under
concatenating independently prepared perturbations. -/
theorem oneExperiment :
    let all : Field := fun _ => 1
    Reaches all 0 1 2 ∧ Reaches all 1 2 2 ∧ ¬ Reaches all 0 2 2 ∧ Reaches all 0 2 3 := by
  intro all
  have r : Rest all := fun _ => by decide
  have f (p q : Int) : Full all p q := fun _ _ => rfl
  exact ⟨(reachesIff r _ _ _).mpr ⟨by decide,f _ _⟩,
    (reachesIff r _ _ _).mpr ⟨by decide,f _ _⟩,
    fun h => (by have := ((reachesIff r _ _ _).mp h).1; omega),
    (reachesIff r _ _ _).mpr ⟨by decide,f _ _⟩⟩

def before : Field := fun i => if i = -2 ∨ i = 2 then 0 else 1
def later : Field := fun i => if i = 0 then 0 else 1

theorem firstOnly (p : Int) (t : Field) (h : line.step (add before 0) p t) :
    p = 0 ∧ t 0 = 0 ∧ t (-1) = 2 ∧ t 1 = 2 := by
  obtain ⟨ready,rfl⟩ := h
  have e : p = 0 := by
    unfold add before unit at ready
    (repeat' split at ready) <;> omega
  subst p
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- A second release at the origin needs both returns. After the first
three moves it is enabled by the two contributions together. -/
theorem together :
    let x := give (add before 0) 0
    give x (-1) 0 = 1 ∧ give x 1 0 = 1 ∧ give (give x (-1)) 1 0 = 2 ∧
    Trace line (add before 0) [0,-1,1,0] later := by
  intro x
  refine ⟨rfl,rfl,rfl,.cons ⟨by decide,rfl⟩ (.cons ⟨by decide,rfl⟩
    (.cons ⟨by decide,rfl⟩ (.cons ⟨by decide,?_⟩ (.nil _))))⟩
  funext i
  by_cases close : -2 ≤ i ∧ i ≤ 2
  · have cases5 : i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases cases5 with rfl | rfl | rfl | rfl | rfl <;> rfl
  · have far (j : Int) (b : -1 ≤ j ∧ j ≤ 1) (s : Field) : give s j i = s i := by
      unfold give unit
      (repeat' split) <;> omega
    rw [far 0 (by decide),far 1 (by decide),far (-1) (by decide),far 0 (by decide)]
    unfold later add before unit
    (repeat' split) <;> omega

theorem rests : Rest before ∧ Rest later := by
  constructor <;> intro i
  · unfold before
    split <;> decide
  · unfold later
    split <;> decide

/-- Ask the identical question of the fields at the two ends of the path.
The new separation also opens contacts on both flanks. -/
theorem regrouped :
    linked before (-1) 1 ∧ ¬ linked later (-1) 1 ∧
    ¬ linked before (-1) (-3) ∧ linked later (-1) (-3) ∧
    ¬ linked before 1 3 ∧ linked later 1 3 := by
  simp only [linkedIff rests.1,linkedIff rests.2]
  refine ⟨?_,fun h => ?_,fun h => ?_,?_,fun h => ?_,?_⟩
  · intro i h
    unfold Between at h
    unfold before
    split <;> omega
  · have : (0 : Int) = 1 := h 0 (.inl (by decide))
    omega
  · exact (by decide : before (-2) ≠ 1) (h (-2) (.inr (by decide)))
  · intro i h
    unfold Between at h
    unfold later
    split <;> omega
  · have : (0 : Int) = 1 := h 2 (.inl (by decide))
    omega
  · intro i h
    unfold Between at h
    unfold later
    split <;> omega

/-- Every order which runs until there is nothing to do consists of four
moves and yields this same field. A scheduler can always pause earlier. -/
theorem resolved {w : List Int} {t : Field} (h : Trace line (add before 0) w t) :
    w.length ≤ 4 ∧ (Rest t ↔ w.length = 4) ∧ (Rest t → t = later) := by
  have run : Trace line (add before 0) [0,-1,1,0] later := together.2.2.2
  have bound : w.length ≤ 4 := finite h run rests.2
  refine ⟨bound,⟨?_,?_⟩,fun r => sameRest h run r rests.2⟩
  · intro r
    exact Nat.le_antisymm bound (finite run h r)
  · intro len i
    have init (j : Int) : 0 ≤ add before 0 j := by
      have := (rests.1 j).1
      unfold add unit
      split <;> omega
    refine ⟨nonnegative h init i,?_⟩
    by_cases ready : 2 ≤ t i
    · have longer : Trace line (add before 0) (w ++ [i]) (give t i) :=
        trace_append_iff.mpr ⟨t,h,.cons ⟨ready,rfl⟩ (.nil _)⟩
      have impossible : (w ++ [i]).length ≤ 4 := finite longer run rests.2
      rw [List.length_append,List.length_singleton] at impossible
      omega
    · omega

/-- A cut derived for one addition is not a wall. From the very same
resting endpoint two additions allow an event no single addition can. -/
theorem acrossAgain {w : List Int} {t : Field} (h : Trace line (add before 0) w t)
    (rest : Rest t) :
    (∀ p, ¬ linked t p 0) ∧
    ∃ z, Trace line (add (add t (-1)) 1) [-1,1,0] z := by
  have e := (resolved h).2.2 rest
  subst t
  constructor
  · intro p reach
    have : (0 : Int) = 1 := (linkedIff rests.2 p 0).mp reach 0 (by unfold Between; omega)
    omega
  · exact ⟨_,.cons ⟨by decide,rfl⟩ (.cons ⟨by decide,rfl⟩
      (.cons ⟨by decide,rfl⟩ (.nil _)))⟩

end Release
