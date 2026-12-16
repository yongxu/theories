import Phases
import CausalFlowPhysics.DecoherenceAndClassicality

/-!
A two-contact experiment on the very density states of the archived CFP1.
The source prepares an equatorial state. We never give the label to the
recipient. The environment may be retained or independently re-prepared.
All entropy statements concern the FIRST interaction, before this choice.
-/

namespace ContactEcho

open scoped Matrix Kronecker
open QuantumOperatorLayer QuantumMultiBody CausalFlowPhysics UmegakiDPI
open LayerJoins

noncomputable section
set_option maxHeartbeats 1600000


def first (v : Phase) : PairState :=
  (unitaryKrausChannel czUnitary czUnitary_isUnitary.1).applyDensity
    (DensityState.kronecker (source v) bath)

def production (v : Phase) :=
  localEntropyProduction (source v) (partialTraceB_density (first v))
    (partialTraceA_density (first v)) bath

/-- The archived |+⟩ witness is a member of the same family. -/
theorem original : source ⟨1,0,by norm_num⟩ = ketPlusState := by
  apply DensityState.ext
  rw [sourceMat, show z ⟨1,0,by norm_num⟩ = 1 from rfl]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [ketPlusState_mat_entry]

/-- Extend the archived CZ example to every phase. Support is established
from the outgoing bath state, not postulated. -/
theorem accounting (v : Phase) :
    partialTraceB_density (first v) = bath ∧ partialTraceA_density (first v) = bath ∧
    quantumMutualInfo (first v) = Real.log 2 ∧ production v = Real.log 2 := by
  have hs : partialTraceB_density (first v) = bath := by
    have st := stinespringLocalChannel_applyDensity czUnitary czUnitary_isUnitary.1
      bath (source v)
    refine (st.symm.trans (orthogonal_records_eq_pinch czFamily czFamily_isUnitary
      bath czFamily_orthogonal_on_maxMixed (source v)).1).trans ?_
    apply DensityState.ext
    change pinch.apply (source v).mat = bath.mat
    rw [pinch_apply, sourceMat]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [bath, DensityState.maxMixed]
  have he : partialTraceA_density (first v) = bath := by
    apply DensityState.ext
    ext i j
    change partialTraceA ((unitaryKrausChannel czUnitary czUnitary_isUnitary.1).apply
      ((source v).mat ⊗ₖ bath.mat)) i j = bath.mat i j
    rw [unitaryKrausChannel_apply_eq, sourceMat]
    fin_cases i <;> fin_cases j <;>
      simp [partialTraceA, czUnitary, pointerControlledUnitary, czFamily, bellPauliZ,
        bath, DensityState.maxMixed, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num
  have support : SupportLe (partialTraceA_density (first v)).mat bath.mat := by
    rw [he]; exact supportLe_self _
  have same : production v = quantumMutualInfo (first v) := by
    have law := (exact_quantum_entropy_production czUnitary czUnitary_isUnitary
      (source v) bath support).2.1
    change production v = quantumMutualInfo (first v) +
      umegakiRelEnt (partialTraceA_density (first v)) bath at law
    rwa [he, umegakiRelEnt_self, add_zero] at law
  have mi : quantumMutualInfo (first v) = Real.log 2 := by
    have hb : vonNeumannEnt bath = Real.log 2 := by
      unfold bath
      rw [vonNeumannEnt_maxMixed]; norm_num
    rw [quantumMutualInfo_eq_entropies, hs, he, hb]
    unfold first
    rw [vonNeumannEnt_unitary_invariant czUnitary czUnitary_isUnitary,
      vonNeumannEnt_kronecker, hb, show vonNeumannEnt (source v) = 0 from
        vonNeumannEnt_pure (vec v) (vec_unit v)]
    ring
  exact ⟨hs, he, mi, same.trans mi⟩

def second (ρ : PairState) : BitState :=
  partialTraceB_density ((unitaryKrausChannel czUnitaryᴴ
    (by simpa using czUnitary_isUnitary.2)).applyDensity ρ)

def replaceBath (ρ : PairState) : PairState :=
  DensityState.kronecker (partialTraceB_density ρ) bath


theorem recovered (v : Phase) : second (first v) = source v := by
  have inverse : (unitaryKrausChannel czUnitaryᴴ
      (by simpa using czUnitary_isUnitary.2)).applyDensity (first v) =
      DensityState.kronecker (source v) bath := by
    apply DensityState.ext
    exact unitaryKrausChannel_inv_apply czUnitary czUnitary_isUnitary.1
      czUnitary_isUnitary.2 _
  rw [second, inverse, partialTraceB_kronecker]

theorem erased (v : Phase) : second (replaceBath (first v)) = bath := by
  rw [replaceBath, (accounting v).1]
  have fixed : (unitaryKrausChannel czUnitaryᴴ
      (by simpa using czUnitary_isUnitary.2)).applyDensity
      (DensityState.kronecker bath bath) = DensityState.kronecker bath bath := by
    apply DensityState.ext
    change (unitaryKrausChannel _ _).apply (bath.mat ⊗ₖ bath.mat) = bath.mat ⊗ₖ bath.mat
    rw [unitaryKrausChannel_apply_eq, Matrix.conjTranspose_conjTranspose]
    simp only [bath, DensityState.maxMixed, Matrix.smul_kronecker, Matrix.kronecker_smul,
      Matrix.one_kronecker_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      czUnitary_isUnitary.1]
  rw [second, fixed, partialTraceB_kronecker]


/-- The retention coin is independent of the source and unavailable to
the reader. This is a classical mixture of two actual experiments. -/
def probability (k : ℝ) (a v : Phase) :=
  k * born a (second (first v)) + (1-k) * born a (second (replaceBath (first v)))

theorem law (k : ℝ) (a v : Phase) :
    probability k a v = (1 + k * (a.x*v.x + a.y*v.y)) / 2 := by
  rw [probability, recovered, erased, readSource, readBath]
  ring

theorem localOnly (a v : Phase) :
    born a (partialTraceB_density (first v)) = 1/2 := by
  rw [(accounting v).1, readBath]

end
#print axioms original
#print axioms accounting
#print axioms recovered
#print axioms erased
#print axioms law
#print axioms localOnly
end ContactEcho
