import FutureEvents

/-!
# No universal finite bound on how many events must be checked together

For each k, use the proper subsets of k+2 positions, with one addition
per step. This family only proves sharpness. All possibility queries
below concern events reconstructed from the relation itself.
-/

namespace JointLoss

open Intrinsic Intrinsic.System Possibility

private theorem dropOne {A B : Type} (f : A → Option B) {a : A} (ha : f a = none)
    {xs : List A} (mem : a ∈ xs) : (xs.filterMap f).length < xs.length := by
  induction xs with
  | nil => nomatch mem
  | cons x xs ih =>
    rw [List.filterMap_cons]
    cases mem with
    | head =>
      rw [ha]
      exact Nat.lt_succ_of_le (List.length_filterMap_le _ _)
    | tail _ m =>
      cases f x with
      | none => exact Nat.lt_succ_of_le (List.length_filterMap_le _ _)
      | some _ => exact Nat.succ_lt_succ (ih m)

private theorem size {n : Nat} (xs : List (Fin n)) (all : ∀ x, x ∈ xs) :
    n ≤ xs.length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    let f : Fin (k+1) → Option (Fin k) := Fin.cases none some
    have all' (x : Fin k) : x ∈ xs.filterMap f :=
      List.mem_filterMap.mpr ⟨x.succ,all _,rfl⟩
    exact Nat.lt_of_le_of_lt (ih _ all') (dropOne f (a := 0) rfl (all _))

variable (k : Nat)

abbrev Tag := Fin (k+2)
abbrev State := {p : Tag k → Prop // ∃ x, ¬ p x}

def sys : System (State k) where
  root := ⟨fun _ => False,0,id⟩
  step x y := Adds x.val y.val

def view : Presentation (sys k) (Tag k) where
  net := ⟨fun _ _ => False,fun _ h => h,fun h _ => h⟩
  seen x := x.val
  empty _ h := h
  finite _ := ⟨List.finRange _,fun e _ => List.mem_finRange e⟩
  ext h := Subtype.ext (funext fun x => propext (h x))
  visible i := by
    have diff : ∃ j : Tag k, j ≠ i := by
      by_cases h : i = 0
      · exact ⟨Fin.succ (0 : Fin (k+1)),h.symm ▸ Fin.succ_ne_zero _⟩
      · exact ⟨0,Ne.symm h⟩
    exact ⟨⟨fun x => x = i,diff⟩,rfl⟩
  down _ := fun _ _ h => h.elim
  realize x U sub _ := by
    obtain ⟨i,hi⟩ := x.property
    exact ⟨⟨U,i,fun h => hi (sub _ h)⟩,fun _ => Iff.rfl⟩
  step_iff _ _ := Iff.rfl

def first : State k :=
  ⟨fun i => i = 0,Fin.succ (0 : Fin (k+1)),Fin.succ_ne_zero _⟩

def origin (e : (sys k).Event) : State k := e.val

noncomputable def name (e : (sys k).Event) : Tag k :=
  Classical.choose ((view k).event_surjective e)

theorem seen (s : State k) (e : (sys k).Event) :
    s.val (name k e) ↔ (sys k).Present s e := by
  have h := (view k).seen_iff_present s (name k e)
  rwa [show (view k).event (name k e) = e from
    Classical.choose_spec ((view k).event_surjective e)] at h

/-- All short questions are still attainable, including ones that
mention the newly realized event. -/
theorem small (xs : List (sys k).Event) (len : xs.length ≤ k) :
    Can (sys k) (origin k) (first k) xs := by
  let all := (0 : Tag k) :: xs.map (name k)
  have absent : ∃ t, t ∉ all := by
    apply Classical.byContradiction
    intro none
    have bound := size all (fun x => Classical.byContradiction (fun h => none ⟨x,h⟩))
    unfold all at bound
    rw [List.length_cons,List.length_map] at bound
    omega
  let s : State k := ⟨fun t => t ∈ all,absent⟩
  refine ⟨s,((view k).reach_iff _ _).mpr ?_,?_⟩
  · intro i h
    change i = 0 at h
    exact h.symm ▸ (show (0 : Tag k) ∈ all from .head _)
  · intro e h
    exact (seen k s e).mp (.tail _ (List.mem_map.mpr ⟨e,h,rfl⟩))

noncomputable def rest : List (sys k).Event :=
  (List.finRange (k+1)).map (fun i => (view k).event i.succ)

/-- One genuine transition preserves every question up to size k,
but destroys this particular combination of size k+1. -/
theorem lost :
    (sys k).step (sys k).root (first k) ∧ (rest k).length = k+1 ∧
      Can (sys k) (origin k) (sys k).root (rest k) ∧
      ¬ Can (sys k) (origin k) (first k) (rest k) := by
  refine ⟨⟨0,id,fun i => ⟨Or.inr,fun h => h.elim False.elim id⟩⟩,?_,?_,?_⟩
  · unfold rest
    rw [List.length_map,List.length_finRange]
  · let s : State k := ⟨fun i => i ≠ 0,0,fun h => h rfl⟩
    refine ⟨s,(view k).laws.rooted _,?_⟩
    intro e m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact ((view k).seen_iff_present s i.succ).mp (Fin.succ_ne_zero _)
  · rintro ⟨s,reach,all⟩
    obtain ⟨i,missing⟩ := s.property
    apply missing
    cases i using Fin.cases with
    | zero => exact ((view k).reach_iff _ _).mp reach _ rfl
    | succ j =>
      apply ((view k).seen_iff_present _ _).mpr
      exact all _ (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩)

theorem narrowed : ¬ Keeps (sys k) (sys k).root (first k) := by
  intro keep
  have covers := (keepsTests (FutureEvents.basis (view k).laws) (.refl _)).mp keep
  exact (lost k).2.2.2 (covers _ (lost k).2.2.1)

/-- Both directions for each detection budget, not just the failure below it. -/
theorem threshold (n : Nat) : Detects (sys k) (origin k) n ↔ k+1 ≤ n := by
  constructor
  · intro det
    have split := lost k
    exact Nat.lt_of_not_ge fun few => split.2.2.2
      (det (.refl _) split.1 _ split.2.2.1 (fun xs _ len => small k xs (Nat.le_trans len few)))
  · intro budget
    apply (FutureEvents.arityIff (view k).laws n).mpr
    classical
    intro xs tests
    let enum := (List.finRange (k+2)).map (view k).event
    let part := enum.filter (fun e => decide (e ∈ xs))
    have sub : part ⊆ xs := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
    have len : part.length ≤ n+1 := by
      apply Nat.le_trans (List.length_filter_le _ _)
      unfold enum
      rw [List.length_map,List.length_finRange]
      exact Nat.succ_le_succ budget
    obtain ⟨s,start,all⟩ := tests part sub len
    refine ⟨s,start,?_⟩
    intro e m
    obtain ⟨i,hi⟩ := (view k).event_surjective e
    exact all _ (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨i,List.mem_finRange _,hi⟩,decide_eq_true m⟩)

#print axioms seen
#print axioms small
#print axioms lost
#print axioms narrowed
#print axioms threshold

end JointLoss
