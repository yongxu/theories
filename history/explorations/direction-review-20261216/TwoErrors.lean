import PeakLabels
import BranchChoices

/-!
# Two wrong readings determine the comparison of all later uses

At any common interior rate, the most and least likely words under
each origin have a strict order. The two remaining words have equal
mass. Normalize by the noiseless decoder. Only the destination of the
two-error word remains to be specified. No physical assumptions on
the four-origin experiment are needed here.
-/

namespace TwoErrors

open GapProbe AdaptiveTrials NoisyTrials TwoQuestions BranchChoices

def read (p : Plan) (w : Word) : Method :=
  if raw p .reverse = w then .reverse
  else if raw p .delay = w then .delay
  else if raw p .hold = w then .hold
  else .pass

def flipped (p : Plan) (i : Method) : Word :=
  let x := !(get p.first i)
  (x,!(get (p.second x) i))

def wrong (p : Plan) (i : Method) := read p (flipped p i)

variable {p r : Plan} {q : ℝ}

theorem reads (f : full p) : Function.LeftInverse (read p) (raw p) := by
  intro i
  unfold read
  split
  · exact f ‹_›
  split
  · exact f ‹_›
  split
  · exact f ‹_›
  cases i <;> first | rfl | contradiction

theorem onto (f : full p) : Function.Surjective (raw p) := by
  have encode (w : Word) : raw late (usingFixed w) = w := by
    rcases w with ⟨a,b⟩
    cases a <;> cases b <;> rfl
  have inj : Function.Injective (fun w => raw p (usingFixed w)) :=
    fun _ _ e => (encode _).symm.trans ((congrArg (raw late) (f e)).trans (encode _))
  intro w
  obtain ⟨x,e⟩ := Finite.injective_iff_surjective.mp inj w
  exact ⟨usingFixed x,e⟩

def label (f : full p) : Method ≃ Word where
  toFun := raw p
  invFun := read p
  left_inv := reads f
  right_inv w := by
    obtain ⟨i,rfl⟩ := onto f w
    rw [reads f i]

theorem decoded (f : full p) (i : Method) :
    raw p (wrong p i) = flipped p i :=
  (label f).right_inv _

theorem diff (p : Plan) (i : Method) : raw p i ≠ flipped p i := by
  intro e
  have x : get p.first i = !(get p.first i) := congrArg Prod.fst e
  cases z : get p.first i <;> rw [z] at x <;> contradiction

theorem table (q : ℝ) (p : Plan) (i : Method) (w : Word) :
    mass q p i w =
      if w = raw p i then (1-q)^2 else if w = flipped p i then q^2 else q*(1-q) := by
  rcases w with ⟨x,y⟩
  unfold mass raw flipped
  generalize get p.first i = z
  cases z <;> cases x <;> cases y <;>
    cases l : get (p.second true) i <;> cases k : get (p.second false) i <;>
      simp [bit,l,k] <;> ring

theorem scores (h : full p) (q : ℝ) (i j : Method) :
    mass q p i (raw p j) =
      if j = i then (1-q)^2 else if j = wrong p i then q^2 else q*(1-q) := by
  simp only [table,← decoded h i,h.eq_iff]

private theorem high (hi : q < 1/2) (p : Plan) (i : Method) :
    0 < mass q p i (raw p i) := by
  rw [table,if_pos rfl]
  exact pow_pos (by linarith) _

private theorem same (q : ℝ) (p r : Plan) (i : Method) :
    mass q p i (raw p i) = mass q r i (raw r i) := by
  rw [table,table,if_pos rfl,if_pos rfl]

private theorem top (lo : 0 < q) (hi : q < 1/2) (p : Plan) (i : Method)
    (w : Word) (d : w ≠ raw p i) : mass q p i w < mass q p i (raw p i) := by
  rw [table,if_neg d,table,if_pos rfl]
  have u : q < 1-q := by linarith
  have g := mul_lt_mul_of_pos_right u (lo.trans u)
  split
  · rw [sq,sq]
    exact (mul_lt_mul_of_pos_left u lo).trans g
  · rw [sq]
    exact g

theorem necessary (lo : 0 < q) (hi : q < 1/2) (g : full r)
    (sim : Simulates q p r) : full p := by
  obtain ⟨K,h⟩ := sim
  exact PeakLabels.necessary (c := raw p) (b := label g) (u := mass q p) (v := mass q r)
    (high hi p) (top lo hi p) (same q p r) h

theorem exact (lo : 0 < q) (hi : q < 1/2) (f : full p) (g : full r) :
    Simulates q p r ↔ wrong p = wrong r := by
  have l : q^2 < q*(1-q) := by
    rw [sq]
    exact mul_lt_mul_of_pos_left (by linarith) lo
  unfold Simulates
  rw [PeakLabels.exact (a := label f) (b := label g) (u := mass q p) (v := mass q r)
    (high hi p) (top lo hi p) (same q p r)]
  change (∀ i j, mass q p i (raw p j) = mass q r i (raw r j)) ↔ _
  simp_rw [scores f,scores g]
  constructor
  · intro k
    funext i
    have ne : wrong p i ≠ i := by
      intro y
      have w := decoded f i
      rw [y] at w
      exact diff p i w
    have v := k i (wrong p i)
    rw [if_neg ne,if_pos rfl,if_neg ne] at v
    by_contra bad
    rw [if_neg bad] at v
    exact l.ne v
  · intro e
    rw [e]
    exact fun _ _ => rfl

#print axioms reads
#print axioms onto
#print axioms decoded
#print axioms table
#print axioms scores
#print axioms necessary
#print axioms exact

end TwoErrors
