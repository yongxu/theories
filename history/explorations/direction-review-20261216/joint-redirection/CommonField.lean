import StayingAvailable

/-! All sites write, including the centre. All sample only after
the writes have been superposed. No role test, pair, time, or size
parameter occurs in this update. Synchrony and addition are extra. -/
set_option autoImplicit false
namespace Division.Return.CommonField
open OpenContact Finset

variable {I K : Type} [Fintype I] [Fintype K]
    {s : Stock I K} {m : I}

/-- One place drives one push with its own integer. -/
def write (x : Row K) (n : ℤ) := (push x ⟨n,fun _ => 0,0⟩).w

def shared (s : Stock I K) (v : Values I) : Row K := fun k => ∑ i, write (s i) (v i) k

/-- A single common field is sampled locally with the previous
reading in the output register. The rows stay fixed. -/
def next (s : Stock I K) (v : Values I) : Values I :=
  fun i => (sample (s i) ⟨0,shared s v,v i⟩).y

theorem sampled (s : Stock I K) (v : Values I) (i : I) :
    next s v i = v i + ∑ j, v j * gain (s j) (s i) := by
  change v i + gain (shared s v) (s i) = _
  have law (x : Row K) (n : ℤ) : write x n = scale n x := by
    change (fun k => 0 + n * x k) = _
    funext k; simp [scale]
  simp only [gain,shared,law,scale,Finset.sum_mul,Finset.sum_neg_distrib,
    Finset.mul_sum,mul_neg,mul_assoc]
  rw [Finset.sum_comm]

theorem leaf (hub : Hub s m) {i : I} (im : i ≠ m) (v : Values I) :
    next s v i = v m := by
  classical
  have here : gain (s i) (s i) = -1 := by
    have e := hub.unit _ im
    unfold size at e
    omega
  have one (j : I) : v j * gain (s j) (s i) =
      (if j = m then v m else 0) - (if j = i then v i else 0) := by
    by_cases jm : j = m
    · subst j;simp [hub.link _ im,im.symm]
    by_cases ji : j = i
    · subst j;simp [here,im]
    simp [hub.apart _ _ jm im ji,ji,jm]
  simp [sampled,one,Finset.sum_sub_distrib]

theorem centre (hub : Hub s m) (v : Values I) :
    next s v m + size (s m) * v m = ∑ i, v i := by
  classical
  have each (i : I) : v i * gain (s i) (s m) =
      v i - (if i = m then v m + size (s m) * v m else 0) := by
    by_cases im : i = m
    · subst i;rw [if_pos rfl];unfold size;ring
    rw [swap,hub.link _ im,if_neg im,mul_one,sub_zero]
  rw [sampled]
  simp only [each,Finset.sum_sub_distrib,Finset.sum_ite_eq',mem_univ,if_true]
  ring

/-- The centre's squared length is the number of other sites.
Below it is derived from two real divisions at a vanished row. -/
def regular (s : Stock I K) (m : I) := size (s m) + 1 = (Fintype.card I : ℤ)

theorem balanceIff (hub : Hub s m) :
    (∀ v, ∑ i, next s v i = ∑ i, v i) ↔ regular s m := by
  classical
  have step (v : Values I) :
      ∑ i, next s v i = (∑ i, v i) +
      ((Fintype.card I : ℤ) - 1 - size (s m)) * v m := by
    have here (i : I) : next s v i =
        v m + (if i = m then next s v m - v m else 0) := by
      by_cases im : i = m
      · subst i; simp
      simp [im,leaf hub im]
    conv_lhs => arg 2;ext i;rw [here i]
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (mem_univ _),Finset.sum_const,
      card_univ,nsmul_eq_mul,← centre hub v]
    ring
  unfold regular
  constructor
  · intro all
    have e := (step (fun _ => 1)).symm.trans (all _)
    rw [mul_one] at e
    omega
  intro eq v
  rw [step,show (Fintype.card I : ℤ) - 1 - size (s m) = 0 by omega,zero_mul,add_zero]

/-- The same expression at all sites, through just two common fields. -/
theorem readTwice (hub : Hub s m) (reg : regular s m) (v : Values I) (i : I) :
    next s (next s v) i + size (s m) * next s v i = ∑ j, v j := by
  by_cases im : i = m
  · subst i;rw [centre hub,(balanceIff hub).mpr reg]
  rw [leaf hub im,leaf hub im,centre hub]

end Division.Return.CommonField
