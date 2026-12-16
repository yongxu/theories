import Range
import Bounded
import Limits

/-! Read the input from the old one-step relation, with unused rows and
columns padded by zeros. No ordered chain or pair of endpoints is fed to
the update. The endpoints in 'every_depth' are picked only for a test. -/
namespace Return.Growth
open Finset Intrinsic Alternatives
open scoped Classical
noncomputable section

variable {S : Type*} (D : System S)

def last (s : S) := ∀ u, ¬D.step s u

def seed : Matrix S S ℝ :=
  Matrix.of fun s x => if last D s ∧ D.step x s then 1 else 0

theorem positive (s x : S) : 0 ≤ seed D s x := by
  simp only [seed,Matrix.of_apply]
  split <;> norm_num

variable [Fintype S]

theorem nonneg (s t : S) : 0 ≤ response (seed D) s t := by
  rw [entry]
  exact div_nonneg (sum_nonneg fun x _ => mul_nonneg (positive _ _ _) (positive _ _ _))
    (by norm_num)

variable [DecidableEq S] {D} {s t : S}

theorem edge (ne : s ≠ t) : Acts (seed D) t s ↔
    last D s ∧ last D t ∧ D.Neighbor s t := by
  rw [acts_iff _ ne,entry]
  constructor
  · intro nz
    have witness : ∃ x, seed D s x * seed D t x ≠ 0 := by
      by_contra! h
      exact nz (by simp [h])
    obtain ⟨x,h⟩ := witness
    have a : last D s ∧ D.step x s := by
      by_contra z
      exact h (by simp [seed,z])
    have b : last D t ∧ D.step x t := by
      by_contra z
      exact h (by simp [seed,z])
    exact ⟨a.1,b.1,ne,⟨x,a.2,b.2⟩,fun ⟨u,p,_⟩ => a.1 u p⟩
  · rintro ⟨a,b,_,⟨x,p,q⟩,_⟩
    apply ne_of_gt
    exact div_pos (sum_pos' (fun y _ => mul_nonneg (positive D s y) (positive D t y))
      ⟨x,mem_univ x,by simp [seed,a,b,p,q]⟩) (by norm_num)

theorem pull {n : Nat} (p : Route (seed D) n t s) :
    ∃ m ≤ n, Family.Walk D s t m := by
  induction n generalizing s with
  | zero =>
    have e : t = s := p
    exact ⟨0,le_rfl,e ▸ Family.Walk.stop t⟩
  | succ n ih =>
    obtain ⟨u,r,e⟩ := p
    obtain ⟨m,h,w⟩ := ih r
    by_cases eq : u = s
    · exact ⟨m,Nat.le_succ_of_le h,eq ▸ w⟩
    · exact ⟨m+1,Nat.succ_le_succ h,.next ((edge eq).mp e).2.2.symm w⟩

theorem lift (term : ∀ a b, D.Neighbor a b → last D a) {n : Nat}
    (p : Family.Walk D s t n) : Route (seed D) n t s := by
  induction p with
  | stop => rfl
  | next e _ ih =>
    exact ⟨_,ih,(edge e.1.symm).mpr ⟨term _ _ e.symm,term _ _ e,e.symm⟩⟩

variable {α : Type*} [DecidableEq α] {k : Nat}

theorem scaled_front (D : System S) (a : ℝ) (nz : a ≠ 0) :
    Front (seed D) 1 (response (a • seed D)) := by
  intro i j off
  have e := initial_front (nonneg D) i j off
  rw [rescale,Matrix.smul_apply,smul_eq_mul]
  exact ⟨mul_nonneg (sq_nonneg a) e.1,⟨fun h => e.2.mp (right_ne_zero_of_mul h),
    fun p => mul_ne_zero (pow_ne_zero 2 nz) (e.2.mpr p)⟩⟩

theorem at_distance [Fintype (capacity α k).State] {a b : (capacity α k).State}
    (p : a.val.card = k+1) (q : b.val.card = k+1)
    (a₀ : ℝ) (nz : a₀ ≠ 0) (n : Nat) (gap : (b.val \ a.val).card = 3^n) :
    let B := a₀ • seed (capacity α k).system
    Acts (update^[n] B) a b ∧ ∀ m < n, ¬Acts (update^[m] B) a b := by
  intro B
  have dist := Capacity.distance p q
  have full : ∀ s t, (capacity α k).system.Neighbor s t → last (capacity α k).system s := by
    intro s t e
    have low : ¬s.val.card ≤ k := fun h => Capacity.isolated h e
    have high : s.val.card ≤ k+1 := s.property
    exact Capacity.terminal (by omega)
  apply arrival (scaled_front _ a₀ nz) n
  · intro m l path
    obtain ⟨j,u,w⟩ := pull path
    have := dist.2 j w
    omega
  · exact lift full (gap ▸ dist.1)

local instance finiteState [Fintype α] (F : Family α) : Fintype F.State := by
  unfold Family.State
  infer_instance

/-- An unbounded family of realized first contacts on the very same
growth histories used in the fixed-response delay theorem. -/
theorem every_depth (a₀ : ℝ) (nz : a₀ ≠ 0) (n : Nat) :
    let k := 3^n - 1
    let F := capacity (Fin (k+1) × Bool) k
    let B := a₀ • seed F.system
    ∃ a b : F.State, (b.val \ a.val).card = 3^n ∧
      Acts (update^[n] B) a b ∧ ∀ m < n, ¬Acts (update^[m] B) a b := by
  intro k F B
  let p : Pattern.Pairs (Fin (k+1)) (Fin (k+1) × Bool) := Function.Embedding.refl _
  have r : Fintype.card (Fin (k+1)) = k+1 := Fintype.card_fin _
  have d : k+1 = 3^n := Nat.sub_add_cancel (Nat.one_le_pow n 3 (by decide))
  have gap := (Pattern.separation p r).trans d
  exact ⟨Pattern.point p r (fun _ => false),Pattern.point p r (fun _ => true),gap,
    at_distance ((Pattern.size p _).trans r) ((Pattern.size p _).trans r) a₀ nz n gap⟩

/-- Realize that distance without ever relying on unbounded entries.
The scale depends on the finite system, not on the round. -/
theorem bounded_depth (n : Nat) :
    let k := 3^n - 1
    let F := capacity (Fin (k+1) × Bool) k
    ∃ a₀ : ℝ, 0 < a₀ ∧
      let B := a₀ • seed F.system
      (∀ (m : Nat) (i j : F.State), (update^[m+1] B i j)^2 ≤ 2) ∧
      ∃ a b : F.State, (b.val \ a.val).card = 3^n ∧
        Acts (update^[n] B) a b ∧ ∀ m < n, ¬Acts (update^[m] B) a b := by
  intro k F
  obtain ⟨a₀,p,h⟩ := normalize (nonneg F.system)
  exact ⟨a₀,p,bounded_entries h,every_depth a₀ p.ne' n⟩

end
end Return.Growth
