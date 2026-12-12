import BranchingWindow

/-! A word is exact when equal readings match all its possible endpoint readings.
Intermediate observations are not part of this test. -/

namespace WordScales

open Dao.Core.Unfolding Dao.Core.JointKernel

universe u v w z k
variable {S : Type u} {A : Type v} {O : Type w} {C : Type z} {K : Type k}

def Exact (P : Process S A) (q : S → O) (w : List A) : Prop :=
  ∀ s t, q s = q t → ∀ v, Trace P t w v → ∃ u, Trace P s w u ∧ q u = q v

theorem exactNil (P : Process S A) (q : S → O) : Exact P q [] := by
  intro s t eq v tr
  cases tr
  exact ⟨s,.nil s,eq⟩

theorem exactAppend {P : Process S A} {q : S → O} {v w : List A}
    (left : Exact P q v) (right : Exact P q w) : Exact P q (v ++ w) := by
  intro s t eq u tr
  obtain ⟨m,pre,post⟩ := traceAppendIff.mp tr
  obtain ⟨n,pre',eq'⟩ := left s t eq m pre
  obtain ⟨j,post',ej⟩ := right n m eq' u post
  exact ⟨j,traceAppendIff.mpr ⟨n,pre',post'⟩,ej⟩

theorem allExactIff (P : Process S A) (q : S → O) :
    (∀ w, Exact P q w) ↔ FiberLift P q := by
  constructor
  · intro all s t eq a v step
    obtain ⟨u, tr, hu⟩ := all [a] s t eq v (traceSingletonIff.mpr step)
    exact ⟨u,traceSingletonIff.mp tr,hu⟩
  · intro lift w
    induction w with
    | nil => exact exactNil P q
    | cons a w ih =>
      apply exactAppend (v := [a]) _ ih
      intro s t eq v tr
      obtain ⟨u, hu, same⟩ := lift s t eq a v (traceSingletonIff.mp tr)
      exact ⟨u,traceSingletonIff.mpr hu,same⟩

/-- A deterministic total process records the action word and preserves one bit. -/
def recorder (A : Type v) : Process (List A × Bool) A :=
  ⟨fun s a t => t = (s.1 ++ [a], s.2)⟩

theorem recorderTrace (s t : List A × Bool) (w : List A) :
    Trace (recorder A) s w t ↔ t = (s.1 ++ w, s.2) := by
  induction w generalizing s with
  | nil => rw [traceNilIff, List.append_nil]; exact eq_comm
  | cons a w ih =>
    rw [traceConsIff]
    constructor
    · rintro ⟨m, hm, tail⟩
      change m = (s.1 ++ [a], s.2) at hm
      subst m
      simpa only [List.append_assoc, List.singleton_append] using (ih _).mp tail
    · intro h
      refine ⟨(s.1 ++ [a],s.2), rfl, (ih _).mpr ?_⟩
      simpa only [List.append_assoc, List.singleton_append] using h

/-- Classical membership is enough; the language need not be decidable. -/
noncomputable def recordWindow (L : List A → Prop) (s : List A × Bool) : List A × Bool := by
  classical
  exact (s.1, if L s.1 then false else s.2)

/-- Every submonoid of words is the entire exact-word language of this window. -/
theorem realize (L : List A → Prop) (nil : L [])
    (append : ∀ v w, L v → L w → L (v ++ w)) (w : List A) :
    Exact (recorder A) (recordWindow L) w ↔ L w := by
  classical
  constructor
  · intro ex
    have init : recordWindow L ([],false) = recordWindow L ([],true) := by
      simp [recordWindow,nil]
    obtain ⟨m, hm, eq⟩ := ex ([],false) ([],true) init (w,true)
      ((recorderTrace _ _ _).mpr rfl)
    have endp := (recorderTrace _ _ _).mp hm
    subst m
    by_cases hw : L w
    · exact hw
    · simp [recordWindow,hw] at eq
  · intro hw ⟨v,b⟩ ⟨z,d⟩ eq t tr
    have wordEq : v = z := congrArg Prod.fst eq
    subst z
    obtain rfl := (recorderTrace _ _ _).mp tr
    refine ⟨(v ++ w,b), (recorderTrace _ _ _).mpr rfl, ?_⟩
    by_cases hv : L v
    · simp [recordWindow, append v w hv hw]
    · have bits := congrArg Prod.snd eq
      simp [recordWindow,hv] at bits
      cases bits
      rfl

/-- Treat each chosen word as a single action, retaining all actual endpoints. -/
def wordProcess (P : Process S A) (words : K → List A) : Process S K :=
  ⟨fun s k t => Trace P s (words k) t⟩

theorem liftIffWords (P : Process S A) (words : K → List A) (q : S → O) :
    FiberLift (wordProcess P words) q ↔ ∀ k, Exact P q (words k) :=
  ⟨fun lift k s t eq v tr => lift s t eq k v tr,
   fun all s t eq k v tr => all k s t eq v tr⟩

/-- The generated window is exact at each selected scale. Every other window
reading the atoms and exact at those scales refines it. -/
theorem coarsestWordWindow (P : Process S A) (words : K → List A) (ask : C → S → Prop)
    (fin : BranchingWindow.ImageFinite (wordProcess P words)) :
    let win := BranchingWindow.window (wordProcess P words) ask
    (∀ k, Exact P win (words k)) ∧
    (∀ (q : S → O), (∀ s t, q s = q t → ∀ c, ask c s ↔ ask c t) →
      (∀ k, Exact P q (words k)) → ∀ s t, q s = q t → win s = win t) := by
  constructor
  · exact (liftIffWords _ _ _).mp (BranchingWindow.windowFiberLift _ _ fin)
  · intro q reads exactWords s t eq
    exact BranchingWindow.coarsest _ _ q ((liftIffWords _ _ _).mpr exactWords) reads eq

#print axioms exactNil
#print axioms exactAppend
#print axioms allExactIff
#print axioms realize
#print axioms coarsestWordWindow

end WordScales
