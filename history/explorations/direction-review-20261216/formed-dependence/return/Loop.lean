import Reciprocal

namespace Return
noncomputable section
open Matrix Finset
variable {I J : Type*} [Fintype I] [Fintype J]

/-- An input vanishes in the next channel exactly if its current output
is killed by the return correction. Includes already invisible inputs. -/
theorem loss (B : Matrix I J ℝ) (v : J → ℝ) :
    update B *ᵥ v = 0 ↔ response B *ᵥ (B *ᵥ v) = (3:ℝ) • (B *ᵥ v) := by
  rw [update,sub_mulVec,smul_mulVec,smul_mulVec,← mulVec_mulVec]
  constructor
  · intro h
    ext i
    have g := congrFun h i
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at g ⊢
    linarith
  · intro h
    ext i
    simp only [h,Pi.sub_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
    ring

def gain (s : ℝ) : ℝ := s * (3-s)^2 / 4
def turn (s : ℝ) : ℝ := (3-s)/2

variable [DecidableEq I]
def correct (B : Matrix I J ℝ) :=
  (3/2:ℝ) • (1 : Matrix I I ℝ) - (1/2:ℝ) • response B

theorem rewrite_step (B : Matrix I J ℝ) : update B = correct B * B := by
  rw [correct,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,update]

theorem closes (B : Matrix I J ℝ) :
    response (update B) = correct B * response B * correct B := by
  have self : (correct B)ᵀ = correct B := by
    simp only [correct,transpose_sub,transpose_smul,transpose_one,
      show (response B)ᵀ = response B from Matrix.ext fun i j => reciprocal B j i]
  rw [rewrite_step,response,transpose_mul,self,response,Matrix.mul_smul,Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq I] in
theorem spectral {B : Matrix I J ℝ} {v : I → ℝ} {s : ℝ}
    (h : response B *ᵥ v = s • v) : response (update B) *ᵥ v = gain s • v := by
  classical
  have p : correct B *ᵥ v = turn s • v := by
    rw [correct,sub_mulVec,smul_mulVec,smul_mulVec,one_mulVec,h]
    ext i
    simp only [turn,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [closes,← mulVec_mulVec,p,← mulVec_mulVec,mulVec_smul,h,mulVec_smul,mulVec_smul,p]
  ext i
  simp only [Pi.smul_apply,smul_eq_mul,gain,turn]
  ring

omit [DecidableEq I] in
theorem mode {B : Matrix I J ℝ} {v : I → ℝ} {s : ℝ}
    (h : response B *ᵥ v = s • v) (n : Nat) :
    response (update^[n] B) *ᵥ v = gain^[n] s • v := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact spectral ih

def Apart (p : I → Prop) (A : Matrix I I ℝ) :=
  ∀ i k, p i → ¬p k → A i k = 0

omit [DecidableEq I] in
theorem Apart.product {p : I → Prop} {A C : Matrix I I ℝ}
    (a : Apart p A) (b : Apart p C) : Apart p (A * C) := by
  intro i k hi hk
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro j _
  by_cases e : p j
  · rw [b j k e hk,mul_zero]
  · rw [a i j hi e,zero_mul]

omit [DecidableEq I] in
theorem isolated {p : I → Prop} {B : Matrix I J ℝ} (off : Apart p (response B))
    (n : Nat) : Apart p (response (update^[n] B)) := by
  classical
  induction n with
  | zero => exact off
  | succ n ih =>
    have c : Apart p (correct (update^[n] B)) := by
      intro i k hi hk
      have ne : i ≠ k := fun e => hk (e ▸ hi)
      simp [correct,ne,ih i k hi hk]
    rw [Function.iterate_succ_apply',closes]
    exact (c.product ih).product c

/-- New direct effects can shorten a path but cannot join components
separated even indirectly in the initial response. -/
theorem traces {B : Matrix I J ℝ} {i k : I} (ne : i ≠ k)
    {n : Nat} (later : Acts (update^[n] B) k i) :
    Relation.TransGen (Acts B) k i := by
  let p (a : I) := a = k ∨ Relation.TransGen (Acts B) k a
  have off : Apart p (response B) := by
    intro a b ha hb
    have diff : b ≠ a := by rintro rfl; exact hb ha
    by_contra e
    have ab := (acts_iff B diff).mpr (by rwa [reciprocal])
    apply hb
    right
    rcases ha with rfl | h
    · exact .single ab
    · exact .tail h ab
  by_contra no
  apply (acts_iff _ ne).mp later
  rw [reciprocal]
  exact isolated off n k i (.inl rfl) (fun h => no (h.resolve_left ne))

/-- A deletion on the far side stays invisible on this side for every
finite number of rounds. No update uses any externally held-fixed rows. -/
theorem shield {p : I → Prop} {B : Matrix I J ℝ} (off : Apart p (response B))
    {k : I} (hk : ¬p k) (n : Nat) :
    ∀ i, p i → ∀ j, update^[n] (erase B k) i j = update^[n] B i j := by
  have sep : Apart p (response (erase B k)) := by
    intro a b ha hb
    have ne : a ≠ k := fun e => hk (e ▸ ha)
    by_cases e : b = k
    · subst b; simp [entry,erase]
    · simpa [entry,erase,ne,e] using off a b ha hb
  induction n with
  | zero =>
    intro i hi j
    exact if_neg (fun e : i = k => hk (e ▸ hi))
  | succ n ih =>
    intro i hi j
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have eq : (response (update^[n] (erase B k)) * update^[n] (erase B k)) i j =
        (response (update^[n] B) * update^[n] B) i j := by
      rw [Matrix.mul_apply,Matrix.mul_apply]
      apply sum_congr rfl
      intro b _
      by_cases e : p b
      · simp only [entry,ih i hi,ih b e]
      · rw [isolated off n i b hi e,isolated sep n i b hi e,zero_mul,zero_mul]
    simp only [update,Matrix.sub_apply,Matrix.smul_apply,eq,ih i hi]

end
end Return
