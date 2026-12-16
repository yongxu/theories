import LeftUnheard

/-! Returning a nonzero amount to the hub does not by itself
reopen the just-received pulse. A distinct initiation matters. -/
set_option autoImplicit false
namespace Division.Return.Amount
variable {I K : Type} [Fintype K] [DecidableEq I]
  {s : Stock I K} {m b j : I} {v : Values I}

theorem backHome {x y : Row K} (g : gain x y = 1) (one : size x = 1)
    {n : ℤ} (ne : n ≠ 0) :
    recoverHere y (times n (during x y)) = x := by
  rw [recoverHere,(trace x y).1]
  change resolve (total (scale (n*1) y) (scale n x)) _ = _
  rw [mul_one,zeroPattern n ne]
  funext k
  have h := (congrFun (idle one g).1 k).symm.trans (compute x y k).1
  simp only [resolve,total,shift,scale,one_mul,neg_mul]
  split <;> split at h <;> omega

theorem nothingLeft {x y : Row K} (g : gain x y = 1) (one : size x = 1) :
    prepare x (during x y) = ⟨1,fun _ => 0,0⟩ := by
  rw [(trace _ _).1,g]
  change Packet.mk 1 (fun k => x k - 1*x k) (1 + gain x x) = _
  unfold size at one
  have e : gain x x = -1 := by omega
  simp [e]

theorem inboundStalls (h : Hub s m) (bm : b ≠ m) (v : Values I) (j : I) :
    let r := charged (landed s b m v)
    attempt r j = r := by
  dsimp only
  by_cases zero : pass s v b m m = 0
  · exact empty _ _ zero
  have on := (h.forward bm).reverse
  have one := h.unit _ bm
  apply stays
  simp only [probe,charged,landed,still on one,backHome on.2.1 one zero,
    prepareLinear,nothingLeft on.2.1 one,sampleLinear]
  change ¬ 0 < _ * (pass s v b m m * (0 + gain (fun _ => 0) (s j)))
  simp [gain]

theorem restartIff (h : Hub s m) (jm : j ≠ m) (nz : v m ≠ 0) (k : I) :
    let r := starts s m j v
    attempt r k ≠ r ↔ v j + v m ≠ 0 ∧ k ≠ j ∧ k ≠ m := by
  have on := h.forward jm
  have past : History (landed s m j v) m := ⟨s,j,v,h,jm,rfl⟩
  dsimp only
  rw [first on nz,← (passes_unit v on.1 on.2.1).2]
  by_cases zero : pass s v m j j = 0
  · rw [empty _ _ zero]
    simp [zero]
  rw [tillZero past k zero,reallyChanged past,past.changes]
  simp [zero,landed]

end Division.Return.Amount
