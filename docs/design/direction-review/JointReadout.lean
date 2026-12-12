import QubitReport

/-!
# Could storing the two qubits and measuring them together close the gap?

The fixed pair of physical probes supplies all four bit pairs with
equal weights. The later question asks whether the *actual* two
running bits agree. The test can be any joint effect. Its probability
on product inputs is separately real-linear in each density matrix.
Only the range on the four computational basis pairs is needed here.
Compare Barnett, Chefles and Jex (2002), equations (14), (20) and (22).
-/

namespace JointReadout

open QubitReport NoisyTrials TwoQuestions

noncomputable section

def PhysicalRange (e : Event) := ∀ x y, e (basis x) (basis y) ∈ Set.Icc (0:ℝ) 1
def accuracy (q : ℝ) (e : Event) :=
  (e (rho q false) (rho q false) + e (rho q true) (rho q true) +
   (1-e (rho q false) (rho q true)) + (1-e (rho q true) (rho q false))) / 4

theorem difference (q : ℝ) :
    rho q false - rho q true = (1-2*q) • (basis false - basis true) := by
  ext i j
  cases i <;> cases j <;> simp [rho,basis,bit] <;> ring

theorem exact (q : ℝ) (e : Event) :
    accuracy q e = 1/2 + (1-2*q)^2/4 *
      (e (basis false) (basis false) + e (basis true) (basis true) -
        e (basis false) (basis true) - e (basis true) (basis false)) := by
  have eq : e (rho q false - rho q true) (rho q false - rho q true) =
      e ((1-2*q) • (basis false - basis true)) ((1-2*q) • (basis false - basis true)) := by
    rw [difference]
  simp only [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] at eq
  unfold accuracy
  linarith only [eq]

theorem optimum (q : ℝ) {e : Event} (ok : PhysicalRange e) :
    accuracy q e ≤ parity q := by
  rw [exact]
  have le : e (basis false) (basis false) + e (basis true) (basis true) -
      e (basis false) (basis true) - e (basis true) (basis false) ≤ 2 := by
    linarith only [(ok false false).2,(ok true true).2,(ok false true).1,(ok true false).1]
  unfold parity
  linarith only [mul_le_mul_of_nonneg_left le (sq_nonneg (1-2*q))]

def same : Event := observe (false,false) + observe (true,true)
theorem legal : PhysicalRange same := by
  intro x y
  cases x <;> cases y <;> norm_num [same,observe,entry,basis]

theorem attains (q : ℝ) : accuracy q same = parity q := by
  rw [exact]
  norm_num [same,observe,basis,entry,parity]
  ring

theorem between {q : ℝ} (lo : 0 < q) (hi : q < 1/2) {e : Event} (ok : PhysicalRange e) :
    accuracy q e < best q responsive .agree := by
  have z := (crossed lo hi).2.1
  rw [(four ⟨lo.le,hi.le⟩).2.2.2] at z
  exact (optimum q ok).trans_lt z

#print axioms difference
#print axioms exact
#print axioms optimum
#print axioms legal
#print axioms attains
#print axioms between

end
end JointReadout
