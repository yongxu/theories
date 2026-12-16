import OneName

/-!
# How costly is losing the ability to recognize one origin?

Four equally likely origins. In two noisy binary trials, ask only
whether the true origin is D. The first question and both second
questions can be arbitrary binary functions. We first bound all
decoders by counting how many transcripts are accepted as D. Only
a singleton acceptance of the noiseless D word can improve on the
bound attained by two different balanced tests.
-/

namespace DelayDecision

open NoisyTrials BranchChoices TwoErrors GapProbe Method OneName
open AdaptiveTrials ProbeReport Dao.Analysis.ActionValue
noncomputable section

def high (q : ℝ) := (1-q)^2
def mid (q : ℝ) := q*(1-q)
def low (q : ℝ) := q^2
def others (p : Plan) (q : ℝ) (w : Word) :=
  mass q p reverse w + mass q p hold w + mass q p pass w
def advantage (p : Plan) (q : ℝ) (w : Word) := mass q p delay w - others p q w
def gain (p : Plan) (q : ℝ) (s : Finset Word) := ∑ w ∈ s, advantage p q w

variable {p : Plan} {q : ℝ}

private theorem order (h : Rate q) :
    0 ≤ low q ∧ low q ≤ mid q ∧ mid q ≤ high q := by
  have k : q ≤ 1-q := by linarith only [h.2]
  unfold low mid high
  rw [sq,sq]
  exact ⟨mul_nonneg h.1 h.1,mul_le_mul_of_nonneg_left k h.1,
    mul_le_mul_of_nonneg_right k (h.1.trans k)⟩

private theorem total (h : Rate q) (p : Plan) :
    ∑ w, others p q w = 3 := by
  have one (i) : ∑ w, mass q p i w = 1 := (NoisyTrials.report h p i).sumEqOne
  unfold others
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,one,one,one]
  norm_num

theorem best (h : Rate q) (p : Plan) :
    IsGreatest {s : ℝ | ∃ a : Finset Word, s = gain p q a} (4 * isD p q - 3) := by
  let preferred : Finset Word := Finset.univ.filter fun w => others p q w < mass q p delay w
  have scaled : 4 * isD p q = value (others p q) (mass q p delay) := by
    change 4 * (value (others p q) (mass q p delay) / 4) = _
    ring
  have withDecision (a : Finset Word) :
      score (others p q) (mass q p delay) (fun w => decide (w ∈ a)) = 3 + gain p q a := by
    have term (w : Word) :
        (if decide (w ∈ a) then mass q p delay w else others p q w) =
          others p q w + (if w ∈ a then advantage p q w else 0) := by
      by_cases k : w ∈ a <;> simp [k,advantage]
    unfold score
    simp only [term,Finset.sum_add_distrib,total h,← Finset.sum_filter]
    simp [gain]
  constructor
  · refine ⟨preferred,?_⟩
    have k := withDecision preferred
    have e : (fun w => decide (w ∈ preferred)) = choose (others p q) (mass q p delay) := by
      funext w
      simp [preferred,choose]
    rw [e,scoreChoose] at k
    linarith only [scaled,k]
  · rintro _ ⟨a,rfl⟩
    have k := scoreLeValue (others p q) (mass q p delay) (fun w => decide (w ∈ a))
    rw [withDecision] at k
    linarith only [scaled,k]

private theorem row (h : Rate q) (p : Plan) (s : Finset Word) (i : Method) :
    s.card * mid q - (mid q - low q) ≤ ∑ w ∈ s, mass q p i w ∧
    ∑ w ∈ s, mass q p i w ≤ s.card * mid q + (high q - mid q) := by
  obtain ⟨_,a,b⟩ := order h
  have upper (w : Word) : mass q p i w ≤ mid q + if w = raw p i then high q-mid q else 0 := by
    rw [table]
    change (if w = raw p i then high q else if w = flipped p i then low q else mid q) ≤ _
    split_ifs <;> linarith
  have lower (w : Word) : mid q - (if w = flipped p i then mid q-low q else 0) ≤ mass q p i w := by
    rw [table]
    change _ ≤ if w = raw p i then high q else if w = flipped p i then low q else mid q
    split_ifs <;> linarith
  have y := Finset.sum_le_sum (s := s) (fun w _ => upper w)
  have z := Finset.sum_le_sum (s := s) (fun w _ => lower w)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
    Finset.sum_ite_eq'] at y z
  constructor
  · split at z <;> linarith
  · split at y <;> linarith

private theorem far (h : Rate q) (p : Plan) (w : Word) (other : w ≠ raw p delay) :
    advantage p q w ≤ max 0 (high q - 2 * mid q - low q) := by
  obtain ⟨_,a,b⟩ := order h
  have bottom (i : Method) : low q ≤ mass q p i w := by
    rw [table]
    change _ ≤ if w = raw p i then high q else if w = flipped p i then low q else mid q
    split_ifs <;> linarith
  have up : mass q p delay w ≤ mid q := by
    rw [table,if_neg other]
    split
    · exact a
    · exact le_rfl
  have enough : mid q - 3*low q ≤ max 0 (high q - 2*mid q - low q) := by
    rcases le_total q (1/4) with x|x
    · apply le_trans _ (le_max_right _ _)
      unfold high mid low
      nlinarith only [mul_nonneg (show 0 ≤ 1-2*q by linarith) (show 0 ≤ 1-3*q by linarith)]
    · apply le_trans _ (le_max_left _ _)
      unfold mid low
      nlinarith only [mul_nonneg h.1 (show 0 ≤ 4*q-1 by linarith)]
  unfold advantage others
  linarith only [up,enough,bottom reverse,bottom hold,bottom pass]

theorem ceiling (h : Rate q) (p : Plan) {c : ℝ} (v : 0 ≤ c)
    (b : high q - 2*mid q - low q ≤ c) (one : advantage p q (raw p delay) ≤ c) :
    isD p q ≤ (3+c)/4 := by
  obtain ⟨s,e⟩ := (best h p).1
  suffices gain p q s ≤ c by linarith only [e,this]
  rcases lt_trichotomy s.card 1 with zero|single|more
  · have k : s = ∅ := Finset.card_eq_zero.mp (by omega)
    simpa [gain,k] using v
  · obtain ⟨w,rfl⟩ := Finset.card_eq_one.mp single
    rw [gain,Finset.sum_singleton]
    by_cases t : w = raw p delay
    · rwa [t]
    · exact (far h p w t).trans (max_le v b)
  · have k : (2:ℝ) ≤ s.card := by exact_mod_cast (show 2 ≤ s.card by omega)
    have z := (order h).1
    have n := mul_le_mul_of_nonneg_right k (z.trans (order h).2.1)
    unfold gain advantage others
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib]
    linarith only [n,b,z,(row h p s delay).2,(row h p s reverse).1,
      (row h p s hold).1,(row h p s pass).1]

#print axioms best
#print axioms ceiling

end
end DelayDecision
