import InitialPulse

/-! A processor starts with one row. A layer may combine local state with
arbitrary messages from current neighbours in the *initial* graph. This
models logical depth, not device time. No restriction on message size. -/
namespace Pulse
open Polynomial Matrix Finset Return
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

/-- The input is allowed to drop links or change weights. The initial
communication graph is a common upper bound, not the subsequent response. -/
def Fits (B X : Matrix I J ℝ) := ∀ i l, i ≠ l → response B i l = 0 → response X i l = 0

def Near (B : Matrix I J ℝ) (i l : I) := i = l ∨ response B i l ≠ 0

omit [Fintype I] [DecidableEq I] in
theorem fits_refl (B : Matrix I J ℝ) : Fits B B := fun _ _ _ h => h

omit [Fintype I] in
theorem fits_scale (B : Matrix I J ℝ) (k : I) (s : ℝ) : Fits B (scale B k s) := by
  intro i l _ e
  rw [scaled,e,mul_zero]

/-- Indistinguishability test on reachable memories. In particular neither
the clock value nor a hidden input elsewhere can supply the answer. -/
structure Layers (B : Matrix I J ℝ) (M : Type*) where
  mem : ℕ → Matrix I J ℝ → I → M
  start : ∀ X Y, Fits B X → Fits B Y → ∀ i, X i = Y i → mem 0 X i = mem 0 Y i
  step : ∀ t X Y, Fits B X → Fits B Y → ∀ i,
    (∀ l, Near B i l → mem t X l = mem t Y l) → mem (t+1) X i = mem (t+1) Y i

def Computes {M : Type*} {B : Matrix I J ℝ} (L : Layers B M)
    (f : Matrix I J ℝ → Matrix I J ℝ) (t : ℕ) :=
  ∃ read : I → M → J → ℝ, ∀ X, Fits B X → ∀ i, read i (L.mem t X i) = f X i

variable {B : Matrix I J ℝ} {M : Type*}

theorem local_depth (L : Layers B M) {k i : I} {t : ℕ} (s : ℝ)
    (off : Beyond B (t+1) i k) :
    L.mem t B i = L.mem t (scale B k s) i := by
  induction t generalizing i with
  | zero =>
    apply L.start _ _ (fits_refl B) (fits_scale B k s)
    have ne : i ≠ k := off 0 (by decide)
    funext j
    simp [scale,factor,ne]
  | succ t ih =>
    apply L.step _ _ _ (fits_refl B) (fits_scale B k s)
    intro l u
    rcases u with rfl|u
    · exact ih (fun q h => off q (by omega))
    · exact ih (back off u)

theorem lower {p : ℝ[X]} (hp : p ≠ 0) (pos : ∀ a b, 0 ≤ response B a b)
    {i k : I} (ne : i ≠ k) (off : Beyond B p.natDegree i k)
    (way : Route B p.natDegree i k)
    (L : Layers B M) {t : ℕ} (computes : Computes L (run p) t) : p.natDegree ≤ t := by
  by_contra! lt
  obtain ⟨read,ok⟩ := computes
  obtain ⟨j,h⟩ := edge_ne p hp pos ne off way (s := 1/2) (by norm_num)
  apply h
  exact congrFun ((ok B (fits_refl B) i).symm.trans
    ((congrArg (read i) (local_depth L (k := k) (1/2)
      (fun q h => off q (by omega)))).trans (ok _ (fits_scale B k (1/2)) i))) j

/-- Store all powers applied to the input through t, padded by zero.
Power zero holds the original row. -/
def register (t : ℕ) (X : Matrix I J ℝ) (i : I) : ℕ → J → ℝ :=
  fun q => if q ≤ t then (response X ^ q * X) i else 0

omit [Fintype I] [DecidableEq I] in
theorem near_weights {X Y : Matrix I J ℝ} {i l : I} (hi : X i = Y i) (hl : X l = Y l) :
    response X i l = response Y i l := by rw [entry,entry,hi,hl]

def broadcast (B : Matrix I J ℝ) : Layers B (ℕ → J → ℝ) where
  mem := register
  start X Y _ _ i eq := by
    funext q
    cases q <;> simp [register,eq]
  step t X Y hX hY i prev := by
    have get (l : I) (near : Near B i l) (q : ℕ) (hq : q ≤ t) :
        (response X ^ q * X) l = (response Y ^ q * Y) l := by
      simpa only [register,if_pos hq] using congrFun (prev l near) q
    have init (l : I) (near : Near B i l) : X l = Y l := by
      simpa using get l near 0 (Nat.zero_le _)
    have hi := init i (.inl rfl)
    funext q j
    unfold register
    by_cases h : q ≤ t+1
    · simp only [if_pos h]
      cases q with
      | zero => simp [hi]
      | succ m =>
        rw [pow_succ',pow_succ',Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_apply,
          Matrix.mul_apply]
        apply sum_congr rfl
        intro l _
        by_cases n : Near B i l
        · rw [near_weights hi (init l n),get l n m (by omega)]
        · have ne : i ≠ l := fun e => n (.inl e)
          have z : response B i l = 0 := by by_contra nz; exact n (.inr nz)
          rw [hX i l ne z,hY i l ne z,zero_mul,zero_mul]
    · simp [h]

theorem upper (B : Matrix I J ℝ) (p : ℝ[X]) :
    Computes (broadcast B) (run p) p.natDegree := by
  refine ⟨fun _ m j => ∑ q ∈ Finset.range (p.natDegree+1), p.coeff q * m q j,?_⟩
  intro X _ i
  funext j
  simp only [broadcast,register,run,aeval_eq_sum_range,Matrix.sum_mul,Matrix.smul_mul,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply sum_congr rfl
  intro q h
  rw [if_pos (Nat.le_of_lt_succ (mem_range.mp h))]

end
end Pulse
