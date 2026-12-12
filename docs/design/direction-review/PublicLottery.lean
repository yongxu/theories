import KeepUses

/-!
# Can an independent public lottery replace the missing lamp column?

Fix a full target and an interior noise level. Choose any test tree
using an independent finite lottery, disclose the draw, and allow any
stochastic recoding depending on it. If the final words have exactly
the target law for each origin, then every positive-probability draw
already permits simulation by itself. The component trees need not
be full a priori. No uniform prior on the origins is required.
-/

namespace PublicLottery

open GapProbe NoisyTrials BranchChoices TwoQuestions ProbeMenu KeepUses
open Dao.Analysis.Probability Dao.Analysis.ActionValue TwoErrors
noncomputable section

variable {I : Type} [Fintype I] {q : ℝ} {m : Menu}

def produces (q : ℝ) (μ : FinDist I) (p : I → Plan) (K : I → FinKernel Word Word)
    (r : Plan) :=
  ∀ i y, ∑ a, μ.w a * through (K a) (mass q (p a) i) y = mass q r i y

def simulate (m : Menu) (q : ℝ) (r : Plan) :=
  ∃ (J : Type) (_ : Fintype J) (μ : FinDist J) (p : J → Plan)
    (K : J → FinKernel Word Word), (∀ a, permits m (p a)) ∧ produces q μ p K r

def coversAll (m : Menu) (q : ℝ) :=
  ∀ r, permits LampOrder.ordered r → full r → simulate m q r

private def weight (μ : FinDist I) (K : I → FinKernel Word Word)
    (y : Word) (e : I × Word) := μ.w e.1 * (K e.1 e.2).w y

variable {μ : FinDist I} {p : I → Plan} {K : I → FinKernel Word Word} {r : Plan}

private theorem nn (y : Word) (e : I × Word) : 0 ≤ weight μ K y e :=
  mul_nonneg (μ.nonneg _) ((K _ _).nonneg _)

private theorem total (μ : FinDist I) (K : I → FinKernel Word Word) :
    ∑ y, ∑ e, weight μ K y e = ∑ _ : Word, (1:ℝ) := by
  rw [Finset.sum_comm,Fintype.sum_prod_type]
  simp only [weight,← Finset.mul_sum,FinDist.sumEqOne,mul_one]
  rw [Finset.sum_comm]
  simp only [FinDist.sumEqOne]

private theorem reading (law : produces q μ p K r) (i : Method) (y : Word) :
    ∑ e : I × Word, mass q (p e.1) i e.2 * weight μ K y e = mass q r i y := by
  rw [← law i y,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [through,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold weight
  ring

private theorem rates (lo : 0 < q) (hi : q < 1/2) :
    q^2 < q*(1-q) ∧ q*(1-q) < (1-q)^2 := by
  have k : q < 1-q := by linarith
  rw [sq,sq]
  exact ⟨mul_lt_mul_of_pos_left k lo,mul_lt_mul_of_pos_right k (lo.trans k)⟩

private theorem bounds (lo : 0 < q) (hi : q < 1/2)
    (s : Plan) (i : Method) (x : Word) :
    q^2 ≤ mass q s i x ∧ mass q s i x ≤ (1-q)^2 := by
  obtain ⟨a,b⟩ := rates lo hi
  rw [table]
  split
  · exact ⟨(a.trans b).le,le_rfl⟩
  split
  · exact ⟨le_rfl,(a.trans b).le⟩
  · exact ⟨a.le,b.le⟩

private theorem balanced (lo : 0 < q) (hi : q < 1/2)
    (f : full r) (law : produces q μ p K r) (y : Word) :
    ∑ e, weight μ K y e = 1 := by
  have lower (w : Word) : 0 ≤ (∑ e, weight μ K w e) - 1 := by
    obtain ⟨i,rfl⟩ := TwoErrors.onto f w
    apply nonneg_of_mul_nonneg_right _ (show 0 < (1-q)^2 from pow_pos (by linarith) _)
    rw [mul_sub,mul_one,Finset.mul_sum]
    apply sub_nonneg.mpr
    calc
      (1-q)^2 = mass q r i (raw r i) := by rw [table,if_pos rfl]
      _ = _ := (reading law i _).symm
      _ ≤ _ := Finset.sum_le_sum fun e _ =>
        mul_le_mul_of_nonneg_right (bounds lo hi _ _ _).2 (nn _ _)
  have z : ∑ w, ((∑ e, weight μ K w e) - 1) = 0 := by
    rw [Finset.sum_sub_distrib,total,sub_self]
  exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun w _ => lower w)).mp z y
    (Finset.mem_univ _))

private theorem saturated {X : Type} [Fintype X] {w g : X → ℝ} {c : ℝ}
    (pos : ∀ x, 0 ≤ w x) (norm : ∑ x, w x = 1) (mean : ∑ x, g x * w x = c)
    (extreme : (∀ x, g x ≤ c) ∨ (∀ x, c ≤ g x))
    {x : X} (v : 0 < w x) : g x = c := by
  have z : ∑ x, (c - g x) * w x = 0 := by
    simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,norm,mean,mul_one,sub_self]
  have eq : (c - g x) * w x = 0 := by
    rcases extreme with a|a
    · exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => mul_nonneg (sub_nonneg.mpr (a i)) (pos i))).mp z x (Finset.mem_univ _)
    · rw [← neg_eq_zero,← Finset.sum_neg_distrib] at z
      have k := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (a i))
          (pos i)))).mp z x (Finset.mem_univ _)
      exact neg_eq_zero.mp k
  exact (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right v.ne')).symm

theorem every (lo : 0 < q) (hi : q < 1/2) (f : full r)
    (law : produces q μ p K r) {a : I} (has : 0 < μ.w a) :
    full (p a) ∧ Simulates q (p a) r := by
  obtain ⟨l,u⟩ := rates lo hi
  have top (i : Method) (x : Word) (edge : 0 < (K a x).w (raw r i)) :
      x = raw (p a) i := by
    have e := reading law i (raw r i)
    rw [table q r,if_pos rfl] at e
    have k : mass q (p a) i x = (1-q)^2 :=
      saturated (g := fun z : I × Word => mass q (p z.1) i z.2) (nn _)
        (balanced lo hi f law _) e (Or.inl (fun z => (bounds lo hi _ _ _).2))
        (x := (a,x)) (mul_pos has edge)
    by_contra b
    rw [table,if_neg b] at k
    split at k
    · exact (l.trans u).ne k
    · exact u.ne k
  have edge (x : Word) : ∃ i, 0 < (K a x).w (raw r i) := by
    by_contra! none
    have z (w : Word) : (K a x).w w ≤ 0 := by
      obtain ⟨i,rfl⟩ := TwoErrors.onto f w
      exact none i
    have e := Finset.sum_nonpos (s := Finset.univ) (fun w _ => z w)
    rw [(K a x).sumEqOne] at e
    exact one_pos.not_ge e
  have onto : Function.Surjective (raw (p a) ∘ (label f).symm) := by
    intro x
    obtain ⟨i,h⟩ := edge x
    exact ⟨label f i,by rw [Function.comp_apply,Equiv.symm_apply_apply]; exact (top i x h).symm⟩
  have ok : full (p a) := by
    intro i j e
    apply (label f).injective
    apply Finite.injective_iff_surjective.mpr onto
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using e
  refine ⟨ok,(TwoErrors.exact lo hi ok f).mpr ?_⟩
  funext i
  obtain ⟨j,h⟩ := edge (raw (p a) (wrong r i))
  have ij := ok (top j _ h)
  subst j
  have d : wrong r i ≠ i := by
    intro b
    have eq := decoded f i
    rw [b] at eq
    exact diff r i eq
  have e := reading law i (raw r (wrong r i))
  rw [TwoErrors.scores f,if_neg d,if_pos rfl] at e
  have k : mass q (p a) i (raw (p a) (wrong r i)) = q^2 :=
    saturated (g := fun z : I × Word => mass q (p z.1) i z.2) (nn _)
      (balanced lo hi f law _) e (Or.inr (fun z => (bounds lo hi _ _ _).1))
      (x := (a,raw (p a) (wrong r i))) (mul_pos has h)
  rw [TwoErrors.scores ok,if_neg d] at k
  by_contra b
  rw [if_neg (Ne.symm b)] at k
  exact l.ne k.symm

theorem equivalence (lo : 0 < q) (hi : q < 1/2) (f : full r) :
    simulate m q r ↔ ∃ p, permits m p ∧ Simulates q p r := by
  constructor
  · rintro ⟨J,t,ν,s,B,x,y⟩
    have some : ∃ j, 0 < ν.w j := by
      by_contra! no
      have v := Finset.sum_nonpos (s := Finset.univ) (fun j _ => no j)
      rw [ν.sumEqOne] at v
      exact one_pos.not_ge v
    obtain ⟨j,k⟩ := some
    exact ⟨s j,x j,(every lo hi f y k).2⟩
  · rintro ⟨s,x,W,h⟩
    refine ⟨Unit,inferInstance,diracDist (),fun _ => s,fun _ => W,fun _ => x,?_⟩
    intro i y
    simp [diracDist,h i]

theorem exact (e : allowed m) (lo : 0 < q) (hi : q < 1/2) :
    coversAll m q ↔ keeps m ∧ (m LampOrder.U ∨ m LampOrder.otherU) := by
  rw [← KeepUses.exact e lo hi]
  exact ⟨fun h r a f => (equivalence lo hi f).mp (h r a f),
    fun h r a f => (equivalence lo hi f).mpr (h r a f)⟩

#print axioms every
#print axioms equivalence
#print axioms exact

end
end PublicLottery
