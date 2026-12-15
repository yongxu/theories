import DilationTest

/-! Take neighboring numbers of charged returns on the two
sides of the neutral dilation. At integer dilation the cubic
term decides which of the two counts to use. -/
namespace Radar.Radiation.Signal.Menu
noncomputable section
open Filter Topology Set Polynomial

def repeats (n : ℕ) := List.replicate n false
def closes (n : ℕ) := repeats n ++ [true]
def upTo (s M : ℝ) (n : ℕ) := (n:ℝ) < M ∨ (n:ℝ) = M ∧ s = 1

variable {s M : ℝ} {F : ℝ → ℝ} {n : ℕ}

theorem bracket (i : 1 < M) (s : ℝ) :
    ∃ n, 0 < n ∧ upTo s M n ∧ ¬upTo s M (n+1) := by
  classical
  have k : ∃ n, ¬upTo s M n := by
    obtain ⟨n,u⟩ := exists_nat_gt M
    exact ⟨n,fun p => p.elim u.not_gt (fun z => u.ne z.1.symm)⟩
  have q := Nat.find_spec k
  have b : 1 < Nat.find k := by
    by_contra! h
    have a : ((Nat.find k : ℕ):ℝ) ≤ 1 := by exact_mod_cast h
    exact q (.inl (a.trans_lt i))
  refine ⟨Nat.find k-1,by omega,not_not.mp (Nat.find_min k (by omega)),?_⟩
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find k)]

theorem close_data (n : ℕ) :
    depth (closes n) = depth [true,false] ∧
    (∀ x, weight x (closes n) = n) ∧ (∀ x, weight x [true,false] = x) := by
  refine ⟨(block [true] n).2,fun x => ?_,fun x => ?_⟩
  · unfold weight closes repeats
    rw [(block _ _).1]
    simp [code]
  simp [weight,code]

theorem red_depth (n : ℕ) : depth (repeats n) < depth [true] := by
  have h := (block [] n).2
  rw [List.append_nil] at h
  unfold repeats
  rw [h]
  exact Nat.zero_lt_succ _

theorem end_blue (F : ℝ → ℝ) (M t : ℝ) (n : ℕ) :
    arrivalOf F M (closes n) t = M*arrivalOf F M (repeats n) t ∧
    arrivalOf F M (repeats n) (F t) = F (arrivalOf F M (repeats n) t) := by
  induction n generalizing t with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [closes,repeats,List.replicate_succ,List.cons_append,arrivalOf,Function.comp_apply]
    exact ih (F t)

variable (d : s^2 = 1) (i : 1 < M)
    (h : Tendsto (correctionAt F 1) (𝓝[>] 0) (𝓝 (1+s)))
include i h

theorem low (p : upTo s M n) : leads F M (closes n) [true,false] := by
  obtain ⟨k,u,v⟩ := close_data n
  rcases p with a|⟨a,b⟩
  · exact earlier i h (.inr ⟨k,by rw [u,v];exact a⟩)
  apply third_order i h k (by rw [u,v,a])
  rw [u,v,a,b,one_mul,one_mul]
  nlinarith

include d in
theorem high (p : ¬upTo s M n) : leads F M [true,false] (closes n) := by
  obtain ⟨k,u,v⟩ := close_data n
  rcases lt_trichotomy M (n:ℝ) with a|a|a
  · exact earlier i h (.inr ⟨k.symm,by rw [u,v];exact a⟩)
  · have b := (sq_eq_one_iff.mp d).resolve_left (fun f => p (.inr ⟨a.symm,f⟩))
    apply third_order i h k.symm (by rw [u,v,a])
    rw [u,v,a.symm,b]
    nlinarith
  exact False.elim (p (.inl a))

end
end Radar.Radiation.Signal.Menu
