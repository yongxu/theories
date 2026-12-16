import Detect
import After

namespace Contact.Square.Six
open Three Equiv Wave
open scoped Matrix

/-- Opposite senses of one cycle, on exactly the same modes. -/
def turn : Op := swap 0 1 * swap 0 4
def d : Op := swap 0 5

theorem sizes : weight together = 4 ∧ weight c = 2 ∧
    weight turn = 3 ∧ weight turn⁻¹ = 3 ∧ weight d = 2 := by decide

theorem initial_clear : Commute c turn ∧ Commute c turn⁻¹ ∧ Commute c d := by
  have e : Commute c turn := by
    change c * turn = turn * c
    apply Equiv.ext; intro i; fin_cases i <;> rfl
  refine ⟨e, e.inv_right, ?_⟩
  change c * d = d * c
  apply Equiv.ext; intro i; fin_cases i <;> rfl

/-- No lookup table for the record. It is a relative change of the original field.
The first equality joins the concrete result of the earlier scheduled experiment. -/
theorem marks :
    carry (carry together turn) c = stored together Site.right ∧
    carry (carry together turn) c = (swap 0 3 : Op) ∧
    carry (carry together turn⁻¹) c = (swap 5 3 : Op) ∧
    carry together d = (swap 0 4 : Op) := by
  have e : carry (carry together turn) c = (swap 0 3 : Op) :=
    (swap_apply_apply (carry together turn) 2 3).symm
  exact ⟨e.trans changed.2.symm, e, (swap_apply_apply (carry together turn⁻¹) 2 3).symm,
    (swap_apply_apply together 0 5).symm⟩

/-- Later input at any distance. -/
def single (n j : Nat) : Op := if j = n then d else 1
def net (x : Op) (k n : Nat) :=
  run weight (pair together c k) (leading x (single n))

theorem band {k : Nat} (hk : 0 < k) (n : Nat) (x : Op) (h : weight x = 3) :
    Band weight together c x (single n) k := by
  obtain ⟨hb,hc,_,_,hd⟩ := sizes
  refine ⟨hk, by omega, by omega, fun j => ?_⟩
  unfold single
  split
  · omega
  · rw [hc]; simp [weight]

theorem read {k : Nat} (hk : 0 < k) (n i : Nat) (hi : k < i)
    (x : Op) (h : weight x = 3) :
    (net x k n).h k (n+1) = carry (carry together x) c ∧
    (net x k n).v k (n+1) = (swap 0 4 : Op) ∧
    (net x k n).v i (n+1) = carry (carry (carry together x) c) (swap 0 4) := by
  let p : Evolves weight (pair together c k) (leading x (single n)) (net x k n) := runs _ _ _
  have b := band hk n x h
  refine ⟨persists p weight_invariant b n, ?_, ?_⟩
  · rw [arrival p weight_invariant b, leading, single, if_pos rfl, marks.2.2.2]
  · rw [delivered p weight_invariant b _ _ hi, single, if_pos rfl, marks.2.2.2]

/-- At (k,n+1) the incoming second operation is the same. The earlier record
decides if this crossing is effective, uniformly over the separation. -/
theorem split {k : Nat} (hk : 0 < k) (n i : Nat) (hi : k < i) :
    Hit (net turn k n) k (n+1) ∧ ¬Hit (net turn⁻¹ k n) k (n+1) ∧
    (net turn k n).v i (n+1) = swap 3 4 ∧ (net turn⁻¹ k n).v i (n+1) = swap 0 4 := by
  have p := read hk n i hi _ sizes.2.2.1
  have q := read hk n i hi _ sizes.2.2.2.1
  rw [marks.2.1] at p
  rw [marks.2.2.1] at q
  have pos : carry (swap 0 3 : Op) (swap 0 4) = swap 3 4 :=
    (swap_apply_apply (swap (0 : M) 3) 0 4).symm
  have neg : carry (swap 5 3 : Op) (swap 0 4) = swap 0 4 :=
    (swap_apply_apply (swap (5 : M) 3) 0 4).symm
  refine ⟨?_, ?_, p.2.2.trans pos, q.2.2.trans neg⟩
  · apply (Evolves.hit (w := net turn k n) (runs _ _ _) _ _).mpr
    rw [p.1, p.2.1, ← fixed, pos]
    exact fun e => (by decide : (0 : M) ≠ 4) (congrArg (fun z : Op => z 0) e)
  · intro e
    have ne := (Evolves.hit (w := net turn⁻¹ k n) (runs _ _ _) _ _).mp e
    rw [q.1, q.2.1, ← fixed] at ne
    exact ne neg

/-- The wave test is applied to the actual incoming operations at the late
crossing. The ordinary pulse output is evaluated after both have separated. -/
theorem channels {k : Nat} (hk : 0 < k) (n i : Nat) (hi : k < i) :
    let a := net turn k n
    let b := net turn⁻¹ k n
    let test := fun (w : Net Op) => minus (U (w.h k (n+1))) (U (w.v k (n+1)))
    test a (pulse 0) = (1 / 2 : ℂ) • (pulse 3 - pulse 4) ∧
    (∀ j, test b (pulse j) = 0) ∧ (∀ z, test a (fun _ => z) = 0) ∧
    density (U (a.v i (n+1)) *ᵥ pulse 0) 0 0 = 1 ∧
    density (U (b.v i (n+1)) *ᵥ pulse 0) 0 0 = 0 := by
  obtain ⟨_, neg, one, two⟩ := split hk n i hi
  have p := read hk n i hi _ sizes.2.2.1
  dsimp only
  refine ⟨?_, ?_, flat_dark _ _, ?_, ?_⟩
  · rw [p.1, marks.2.1, p.2.1, amplitudes]; rfl
  · rw [all_dark_iff]
    exact of_not_not (fun e => neg ((Evolves.hit (w := net turn⁻¹ k n) (runs _ _ _) _ _).mpr e))
  · rw [one, on_pulse]
    change density (pulse (0 : M)) 0 0 = 1
    simp [density, pulse]
  · rw [two, on_pulse]
    change density (pulse (4 : M)) 0 0 = 0
    simp [density, pulse]

end Contact.Square.Six
