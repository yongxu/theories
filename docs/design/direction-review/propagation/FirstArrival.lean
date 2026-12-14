import DepthFromGrowth

/-! Sharp on an outer shell, without claiming that all interior pairs
are distinguishable. A sign flip is invisible at every other row. -/
namespace Pulse
noncomputable section
open Polynomial Matrix Return Finset
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

theorem count_strict (r : ℕ) : StrictMono (count r) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [count]
  nlinarith [Nat.zero_le (r * count r n)]

theorem first_arrival {p : ℝ[X]} (hp : p ≠ 0) (hr : 0 < p.natDegree)
    {B : Matrix I J ℝ} (pos : ∀ a b, 0 ≤ response B a b)
    {i k : I} (ne : i ≠ k) (n : ℕ)
    (off : Beyond B (p.natDegree * count p.natDegree n) i k)
    (way : Route B (p.natDegree * count p.natDegree n) i k)
    {s : ℝ} (hs : s^2 ≠ 1) :
    (∃ j, (run p)^[n] B i j ≠ (run p)^[n] (scale B k s) i j) ∧
      ∀ m < n, ∀ j, (run p)^[m] B i j = (run p)^[m] (scale B k s) i j := by
  constructor
  · rw [iterate,iterate]
    rw [← (sizes hp n).2.1] at way off
    exact edge_ne _ (sizes hp n).1 pos ne off way hs
  · intro m lt j
    rw [iterate,iterate]
    refine outer_eq _ ?_ _ _
    rw [(sizes hp m).2.1]
    have d := Nat.mul_lt_mul_of_pos_left (count_strict p.natDegree lt) hr
    exact fun q h => off q (by omega)

omit [Fintype I] in
theorem nearby {s : ℝ} (nz : s ≠ 0) (B : Matrix I J ℝ) (k i l : I) :
    Near (scale B k s) i l ↔ Near B i l := by
  have ne (x : I) : factor k s x ≠ 0 := by unfold factor; split <;> simp [nz]
  unfold Near
  rw [scaled,mul_ne_zero_iff]
  exact or_congr Iff.rfl ⟨And.right,fun h => ⟨mul_ne_zero (ne i) (ne l),h⟩⟩

theorem shorten {B X : Matrix I J ℝ}
    (sub : ∀ i l, Near X i l → Near B i l)
    {q : ℕ} {i k : I} (h : Route X q i k) : ∃ m ≤ q, Route B m i k := by
  induction q generalizing k with
  | zero => exact ⟨0,le_rfl,h⟩
  | succ q ih =>
    obtain ⟨l,u,e⟩ := h
    obtain ⟨m,le,p⟩ := ih u
    by_cases eq : l = k
    · exact ⟨m,by omega,eq ▸ p⟩
    have r := (sub l k (.inr ((acts_iff _ eq).mp e))).resolve_left eq
    exact ⟨m+1,by omega,_,p,(acts_iff _ eq).mpr r⟩

theorem same_distances {s : ℝ} (nz : s ≠ 0) (B : Matrix I J ℝ) (k i : I) (q : ℕ) :
    Beyond (scale B k s) q i k ↔ Beyond B q i k := by
  constructor
  · intro h m lt p
    obtain ⟨a,b,c⟩ := shorten (fun l j => (nearby nz B k l j).mpr) p
    exact h a (by omega) c
  · intro h m lt p
    obtain ⟨a,b,c⟩ := shorten (fun l j => (nearby nz B k l j).mp) p
    exact h a (by omega) c

theorem sign_commutes (B : Matrix I J ℝ) (k : I) {s : ℝ} (sq1 : s^2 = 1) :
    update (scale B k s) = scale (update B) k s := by
  have m (i : I) (j : J) : (response (scale B k s) * scale B k s) i j =
      factor k s i * (response B * B) i j := by
    rw [Matrix.mul_apply,Matrix.mul_apply,mul_sum]
    apply sum_congr rfl
    intro l _
    have q : factor k s l ^ 2 = 1 := by unfold factor; split <;> simp [sq1]
    rw [scaled]
    simp only [scale,of_apply]
    calc
      _ = factor k s i * (response B i l * B l j) * factor k s l ^ 2 := by ring
      _ = _ := by rw [q,mul_one]
  ext i j
  simp only [Return.update,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,m]
  simp only [scale,Matrix.of_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem sign_hidden (B : Matrix I J ℝ) {i k : I} (ne : i ≠ k) (n : ℕ) :
    update^[n] (scale B k (-1)) i = update^[n] B i := by
  have eq : update^[n] (scale B k (-1)) = scale (update^[n] B) k (-1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,sign_commutes _ _ (by norm_num)]
  rw [eq]
  funext j
  simp [scale,factor,ne]

end
end Pulse
