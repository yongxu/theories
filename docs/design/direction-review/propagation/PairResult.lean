import PairGrowth
import PairSignal

namespace Pulse.Track
noncomputable section
open Matrix Return Finset
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] (G : Track V E)
  [DecidableEq V] [DecidableEq E]

omit [DecidableEq E] in
theorem two (i : Row E) : (univ.filter fun j => G.pairs i j ≠ 0).card = 2 := by
  have eq : (univ.filter fun j => G.pairs i j ≠ 0) =
      {some (G.left i),some (G.right i)} := by
    ext j
    cases j with
    | none => simp [empty]
    | some v =>
      rw [mem_filter,flat]
      split <;> simp_all
  rw [eq,card_pair (by simpa using G.separate i)]

omit [DecidableEq E] in
theorem five (j : Col V) : (univ.filter fun i => G.pairs i j ≠ 0).card ≤ 5 := by
  cases j with
  | none => simp [empty]
  | some v =>
    let x := fun w : Site V => if v = w then (1:ℝ) else 0
    have b := G.bounded x (by intro a; unfold x; split <;> norm_num)
    have tot : ∑ w, x w = 1 := by simp [x]
    rw [tot,mul_one] at b
    have count (i : Row E) : x (G.left i) + x (G.right i) =
        if G.pairs i (some v) ≠ 0 then 1 else 0 := by
      have ne := G.separate i
      rw [flat]
      simp only [x]
      split_ifs <;> first | norm_num1 <;> done | grind
    simp only [count,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at b
    exact_mod_cast b

/-- All the claims concern the initial table and the same pair of
inputs. The two growth histories differ on a single allowed pair.
Depth lower bound is `Pulse.needs_layers` applied to this strict gap. -/
theorem result (m : ℕ) :
    ∃ (U F : Type) (_ : Fintype U) (_ : Fintype F) (_ : DecidableEq U) (_ : DecidableEq F)
    (H : Track U F),
      let A := H.raw (fun _ => True)
      let X := H.raw (fun i => i ≠ there)
      X = scale A there 0 ∧ Contractive A ∧ Contractive X ∧
      (∀ i j, A i j ≠ 0 → A i j = 1/4) ∧
      (∀ i, (univ.filter fun j => A i j ≠ 0).card = 2) ∧
      (∀ j, (univ.filter fun i => A i j ≠ 0).card ≤ 5) ∧
      Beyond A (2^m) here there ∧ (∃ q, Route A q here there) ∧
      ∀ t, 4*m+9 ≤ t → 1/16 < echo A here none t - echo X here none t := by
  obtain ⟨U,F,u,f,a,c,H,_,off,route,h⟩ := family m
  refine ⟨U,F,u,f,a,c,H,?_⟩
  dsimp only
  rw [all_pairs,one_less]
  refine ⟨rfl,H.contracts.1,H.contracts.2,?_,H.two,H.five,off,route,h⟩
  intro i j
  cases j with
  | none => simp [empty]
  | some v => rw [flat]; split <;> simp

end
end Pulse.Track
