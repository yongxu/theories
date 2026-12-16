import SharedRate
import RoundTrip
import FiniteQueries

/-! A locally checked advance bound survives arbitrary protocols and
the long-distance limit. Thus one can certify noncollapsed directions
without inferring an asymptotic lower bound from a finite sample. -/
namespace Relay
noncomputable section
universe u v w p q
variable {W : Type u} {I : Type v} {O : Type w} {G : Type p} {T : Type q}
  {S : Survey W I O} {L : Lab W} [AddCommGroup G] {P : G → T → Port S}

theorem Survey.Via.bound {m : ℕ} {i j : I} (p : S.Via L m i j)
    (f : I → ℝ) (step : ∀ a b, S.Direct L a b → f b - f a ≤ 1) :
    f j - f i ≤ m := by
  induction p with
  | stay => simp
  | wait _ ih => rw [Nat.cast_add,Nat.cast_one]; linarith
  | next _ q ih => rw [Nat.cast_add,Nat.cast_one]; linarith [step _ _ q]

namespace Medium
variable (M : Medium L P)

/-- A height function on the actual observation sites. It matches the
proposed additive reading on reference ports and advances by at most
one step per directly witnessed influence. -/
def Potential (φ : G →+ ℝ) :=
  ∃ f : I → ℝ, (∀ x, f (P x M.ref).site = φ x) ∧
    ∀ a b, S.Direct L a b → f b - f a ≤ 1

theorem lower (trace : S.Explained L) (start : (P 0 M.ref).isolated)
    {φ : G →+ ℝ} (h : M.Potential φ) (x : G) : φ x ≤ M.clock.rate x := by
  refine (M.clock.lower_iff φ (fun n w => by rw [map_nsmul,nsmul_eq_mul])).mpr ?_ x
  obtain ⟨f,matchF,step⟩ := h
  intro y
  have b := ((fastest (M.reach y)).via trace start).bound f step
  rw [matchF,matchF,map_zero,sub_zero] at b
  exact b

theorem survives (trace : S.Explained L) (start : (P 0 M.ref).isolated)
    {φ : G →+ ℝ} (h : M.Potential φ) {x : G} (nonzero : φ x ≠ 0) :
    0 < M.clock.gauge.radar.time x := by
  have u := M.lower trace start h x
  have v := M.lower trace start h (-x)
  rw [map_neg] at v
  change 0 < (M.clock.rate x + M.clock.rate (-x))/2
  rcases lt_or_gt_of_ne nonzero with n|n
  · linarith [M.clock.no_negative x]
  · linarith [M.clock.no_negative (-x)]

/-- If the direct links are themselves reliable unit transmissions,
the converse holds for sites parametrized by displacements. -/
theorem exact_potential (trace : S.Explained L) (start : (P 0 M.ref).isolated)
    (cover : ∀ i, ∃ x, (P x M.ref).site = i)
    (send : ∀ x y, S.Direct L (P x M.ref).site (P y M.ref).site →
      Delivers L 1 (P x M.ref) (P y M.ref))
    (same : ∀ x y, (P x M.ref).site = (P y M.ref).site → P x M.ref = P y M.ref)
    (φ : G →+ ℝ) : M.Potential φ ↔ ∀ x, φ x ≤ M.clock.rate x := by
  refine ⟨M.lower trace start,fun h => ?_⟩
  have small {x y : G} {n : ℕ} (p : Delivers L n (P x M.ref) (P y M.ref)) :
      φ y - φ x ≤ n := by
    have s := M.translate p (-x)
    rw [neg_add_cancel,add_comm (-x) y,← sub_eq_add_neg] at s
    have u := (M.clock.lower_iff φ (fun k w => by rw [map_nsmul,nsmul_eq_mul])).mp h (y-x)
    rw [map_sub] at u
    exact u.trans (Nat.cast_le.mpr ((duration_le _).mpr s))
  choose g k using cover
  refine ⟨fun i => φ (g i),?_,?_⟩
  · intro x
    have e := same _ _ (k (P x M.ref).site)
    have r := small (x := x) (y := g (P x M.ref).site)
      (n := 0) (by rw [e]; exact .stay _ _)
    have t := small (x := g (P x M.ref).site) (y := x)
      (n := 0) (by rw [e]; exact .stay _ _)
    simp at r t
    exact le_antisymm r t
  · intro i j d
    have a := small (send (g i) (g j) (by rw [k,k]; exact d))
    simpa using a

end Medium
end
end Relay
