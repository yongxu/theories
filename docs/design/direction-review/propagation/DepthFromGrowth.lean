import PropagationDepth
import FromGrowth

/-! The base table for a worst-case bound comes from unweighted growth.
The comparison input rescales one row. See FullGrowth for two legal families. -/
namespace Pulse
open Matrix Finset Return Return.Growth Alternatives
noncomputable section
open scoped Classical

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

theorem iteration (B : Matrix I J ℝ) (n : ℕ) :
    update^[n] B = run (iterPoly law n) B := by
  rw [← law_update]
  exact iterate law B n

theorem takes (B : Matrix I J ℝ) (n : ℕ) :
    Computes (broadcast B) update^[n] (count 1 n) := by
  have e : (update^[n] : Matrix I J ℝ → _) = run (iterPoly law n) :=
    funext fun X => iteration X n
  rw [e,← degree_iter n]
  exact upper B _

theorem given_distance {B : Matrix I J ℝ} (pos : ∀ i k, 0 ≤ response B i k)
    {i k : I} (ne : i ≠ k) (n : ℕ) (off : Beyond B (count 1 n) i k)
    (way : Route B (count 1 n) i k) :
    (∃ j, update^[n] B i j ≠ update^[n] (scale B k (1/2)) i j) ∧
    ∀ (M : Type*) (L : Layers B M) (t : ℕ),
      Computes L update^[n] t → count 1 n ≤ t := by
  have e : (update^[n] : Matrix I J ℝ → _) = run (iterPoly law n) :=
    funext fun X => iteration X n
  rw [e,← degree_iter n] at *
  have nz := (sizes law_ne n).1
  exact ⟨edge_ne _ nz pos ne off way (by norm_num),fun _ L _ => lower nz pos ne off way L⟩

local instance finiteState {α : Type*} [Fintype α] (F : Family α) : Fintype F.State := by
  unfold Family.State
  infer_instance

/-- The law is independent of n. The family is allowed to grow with n.
The two distinguishing inputs differ only by halving one row of the
terminal incidence table. -/
theorem realized (n : ℕ) :
    let k := count 1 (n+1) - 1
    let F := capacity (Fin (k+1) × Bool) k
    let B := seed F.system
    Computes (broadcast B) update^[n+1] (count 1 (n+1)) ∧
    (∀ (M : Type*) (L : Layers B M) (t : ℕ),
      Computes L update^[n+1] t → count 1 (n+1) ≤ t) ∧
    ∃ i l : F.State, Beyond B (count 1 (n+1)) i l ∧
      Route B (count 1 (n+1)) i l ∧
      ∃ j, update^[n+1] B i j ≠ update^[n+1] (scale B l (1/2)) i j := by
  intro k F B
  let p : Pattern.Pairs (Fin (k+1)) (Fin (k+1) × Bool) := Function.Embedding.refl _
  have r : Fintype.card (Fin (k+1)) = k+1 := Fintype.card_fin _
  let a := Pattern.point p r (fun _ => false)
  let b := Pattern.point p r (fun _ => true)
  have d : k+1 = count 1 (n+1) := Nat.sub_add_cancel (by rw [count]; omega)
  have gap : (b.val \ a.val).card = count 1 (n+1) := (Pattern.separation p r).trans d
  have pa : a.val.card = k+1 := (Pattern.size p _).trans r
  have pb : b.val.card = k+1 := (Pattern.size p _).trans r
  have dist := Capacity.distance pa pb
  have full : ∀ s t, F.system.Neighbor s t → last F.system s := by
    intro s t e
    have low : ¬s.val.card ≤ k := fun h => Capacity.isolated h e
    have high : s.val.card ≤ k+1 := s.property
    exact Capacity.terminal (by omega)
  have off : Beyond B (count 1 (n+1)) b a := by
    intro m lt path
    obtain ⟨j,u,w⟩ := pull path
    have := dist.2 j w
    omega
  have way : Route B (count 1 (n+1)) b a := lift full (gap ▸ dist.1)
  have ne : b ≠ a := off 0 (by omega)
  have h := given_distance (nonneg F.system) ne _ off way
  exact ⟨takes B _,h.2,b,a,off,way,h.1⟩

end
end Pulse
