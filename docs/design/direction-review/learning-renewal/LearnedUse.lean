import ShortContext
import LearnedWords

/-!
What do the words of a learner come to distinguish? Give the existing
prediction learner a finite collection of pieces and exact answers to
short tests of the reference. No vocabulary of effects is supplied.
-/
namespace LearnedUse
open Dao.Analysis.Probability LearnedWords TwoReadings ShortContext
open scoped Classical
noncomputable section

private theorem pointIff (p q : Prop) :
    diracDist (decide p) = diracDist (decide q) ↔ (p ↔ q) := by
  constructor
  · intro e
    have g := congrArg (fun d : FinDist Bool => d.w true) e
    by_cases hp : p <;> by_cases hq : q <;> simp [diracDist, hp, hq] at g ⊢
  · intro h; rw [propext h]

variable {I X J : Type} [DecidableEq I]
    (raw : I → X → Prop) (ref : X → Prop)

/-- At first all pieces have one name. -/
def initial : Vocabulary J := ⟨Unit, inferInstance, fun _ => ()⟩

def once (t : (I → X) × X) : Option (Write I X raw ref) → (I → X) × X
  | none => t
  | some a => Reference.step raw ref t a

def reads (t : (I → X) × X) (q : Option (Write I X raw ref) × I) : Prop :=
  Reference.answers q.2 (once raw ref t q.1)

private theorem inspectIff (x y : (I → X) × X) :
    inspect raw ref x y ↔ ∀ q, reads raw ref x q ↔ reads raw ref y q := by
  constructor
  · rintro ⟨h,k⟩ ⟨_ | a,i⟩
    · exact h i
    · exact k a i
  · intro h; exact ⟨fun i => h (none,i), fun a i => h (some a,i)⟩

variable (s : (I → X) × X) (pieces : J → List (Write I X raw ref))

/-- Predict the comparison at the end of this piece, or one write later. -/
def atStart (q : Option (Write I X raw ref) × I) : FinKernel J Bool :=
  fun j => diracDist (decide (reads raw ref ((pieces j).foldl (Reference.step raw ref) s) q))

/-- Also allow one write before applying the same piece. -/
def inUse (q : Option (Write I X raw ref) × Option (Write I X raw ref) × I) :
    FinKernel J Bool :=
  atStart raw ref (once raw ref s q.1) pieces q.2

private theorem checkIff (i j : J) :
    (∀ q, atStart raw ref s pieces q i = atStart raw ref s pieces q j) ↔
      inspect raw ref ((pieces i).foldl (Reference.step raw ref) s)
        ((pieces j).foldl (Reference.step raw ref) s) := by
  rw [inspectIff]
  exact forall_congr' fun _ => pointIff _ _

private theorem useIff (i j : J) :
    (∀ q, inUse raw ref s pieces q i = inUse raw ref s pieces q j) ↔
      asRule (Reference.step raw ref) Reference.answers s (pieces i) (pieces j) := by
  refine Iff.trans ?_ (shortIff raw ref s (pieces i) (pieces j)).symm
  constructor
  · intro h
    exact ⟨(checkIff raw ref s pieces i j).mp (fun q => h (none,q)),
      fun a => (checkIff raw ref _ pieces i j).mp (fun q => h (some a,q))⟩
  · rintro ⟨h,k⟩ ⟨_ | a,q⟩
    · exact (checkIff raw ref s pieces i j).mpr h q
    · exact (checkIff raw ref _ pieces i j).mpr (k a) q

variable [Fintype J]

/-- Every adequate two-stage refinement gives exactly the two readings,
on pieces of positive mass. The second starts from the first vocabulary. -/
theorem classify {μ : FinDist J} {n m : ℕ} {v w : Vocabulary J}
    (a : Lessons μ (atStart raw ref s pieces) initial n v)
    (b : Adequate μ (atStart raw ref s pieces) v)
    (c : Lessons μ (inUse raw ref s pieces) v m w)
    (d : Adequate μ (inUse raw ref s pieces) w)
    {i j : J} (hi : 0 < μ.w i) (hj : 0 < μ.w j) :
    (v.say i = v.say j ↔ asRecord (Reference.step raw ref) Reference.answers s (pieces i) (pieces j)) ∧
    (w.say i = w.say j ↔ asRule (Reference.step raw ref) Reference.answers s (pieces i) (pieces j)) := by
  have base : v.say i = v.say j ↔
      asRecord (Reference.step raw ref) Reference.answers s (pieces i) (pieces j) := by
    unfold asRecord
    rw [oneAfter, ← checkIff raw ref s pieces i j]
    exact (meaning a b hi hj).trans ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  refine ⟨base, (meaning c d hi hj).trans ?_⟩
  exact ⟨fun h => (useIff raw ref s pieces i j).mp h.2,
    fun h => ⟨base.mpr (h []), (useIff raw ref s pieces i j).mpr h⟩⟩

/-- Such a course of lessons exists. This is not an algorithm for finding
a disagreement among infinitely many questions. -/
theorem courses (μ : FinDist J) :
    ∃ n v m w, Lessons μ (atStart raw ref s pieces) initial n v ∧
      Adequate μ (atStart raw ref s pieces) v ∧
      Lessons μ (inUse raw ref s pieces) v m w ∧
      Adequate μ (inUse raw ref s pieces) w := by
  obtain ⟨n,v,a,b⟩ := finish μ (atStart raw ref s pieces) initial
  obtain ⟨m,w,c,d⟩ := finish μ (inUse raw ref s pieces) v
  exact ⟨n,v,m,w,a,b,c,d⟩

/-- A row of the table requires three presented pieces: both operands and
the actual concatenation. Their names alone need not supply such a witness. -/
def row (μ : FinDist J) (w : Vocabulary J) (x y z : w.Word) : Prop :=
  ∃ i j k, 0 < μ.w i ∧ 0 < μ.w j ∧ 0 < μ.w k ∧ pieces i ++ pieces j = pieces k ∧
    w.say i = x ∧ w.say j = y ∧ w.say k = z

/-- The partial table on learned words has exactly the witnessed rows,
independent of which examples give a row. It can be empty. This does not
give a faithful action on the finite sample. -/
theorem table {μ : FinDist J} {n m : ℕ} {v w : Vocabulary J}
    (a : Lessons μ (atStart raw ref s pieces) initial n v)
    (b : Adequate μ (atStart raw ref s pieces) v)
    (c : Lessons μ (inUse raw ref s pieces) v m w)
    (d : Adequate μ (inUse raw ref s pieces) w) :
    ∃ join : w.Word → w.Word → Option w.Word,
      ∀ x y z, join x y = some z ↔ row raw ref pieces μ w x y z := by
  obtain ⟨N, name, act, same, cat⟩ := ruleNames (Reference.step raw ref) Reference.answers s
  have eq {i j : J} (hi : 0 < μ.w i) (hj : 0 < μ.w j) :
      w.say i = w.say j ↔ name (pieces i) = name (pieces j) :=
    (classify raw ref s pieces a b c d hi hj).2.trans (same _ _).symm
  have unique {x y z z' : w.Word} (r : row raw ref pieces μ w x y z)
      (r' : row raw ref pieces μ w x y z') : z = z' := by
    obtain ⟨i,j,k,hi,hj,hk,cat₁,rfl,rfl,rfl⟩ := r
    obtain ⟨i',j',k',hi',hj',hk',cat₂,ex,ey,rfl⟩ := r'
    apply (eq hk hk').mpr
    rw [← cat₁, ← cat₂, ← cat, ← cat, (eq hi' hi).mp ex, (eq hj' hj).mp ey]
  refine ⟨fun x y => if h : ∃ z, row raw ref pieces μ w x y z
      then some (Classical.choose h) else none, ?_⟩
  intro x y z
  dsimp only
  split
  next h =>
    exact ⟨fun e => by rw [← Option.some.inj e]; exact Classical.choose_spec h,
      fun r => congrArg some (unique (Classical.choose_spec h) r)⟩
  next h => exact ⟨(fun e => by cases e), fun r => False.elim (h ⟨z,r⟩)⟩

#print axioms classify
#print axioms table
#print axioms courses

end
end LearnedUse
