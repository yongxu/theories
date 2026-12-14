import PairWitness
import Echo

/-! No distance-dependent coefficients, growing valence, or shrinking
detection threshold. Only one possible pair is removed at time zero. -/
namespace Pulse.Track
noncomputable section
open Matrix Return Finset
variable {V E : Type} [Fintype V] [Fintype E] (G : Track V E)

theorem slopes (i : Row E) {v : Site V} (a : v = G.left i ∨ v = G.right i) :
    G.loc i ≤ G.level v.2 ∧ G.level v.2 ≤ G.loc i + 1 := by
  rcases a with rfl|rfl
  · simp [loc]
  · rcases i with (_|_) | ⟨b,e⟩ <;> simp [loc,left,right,G.next]

variable [DecidableEq V] [DecidableEq E]

theorem apart : Beyond G.pairs (G.level G.stop) here there := by
  have step {i k : Row E} {q : ℕ} (route : Route G.pairs q i k) :
      G.loc k ≤ G.loc i + q := by
    induction q generalizing k with
    | zero =>
      have eq : i = k := route
      subst k; exact le_rfl
    | succ q ih =>
      obtain ⟨l,p,u⟩ := route
      have le := ih p
      by_cases e : l = k
      · subst l; omega
      have nz := (acts_iff _ e).mp u
      have shared : ∃ v : Site V, (v = G.left l ∨ v = G.right l) ∧
          (v = G.left k ∨ v = G.right k) := by
        by_contra! no
        apply nz
        rw [entry,Fintype.sum_option,empty,zero_mul,zero_add]
        have z : (∑ v, G.pairs l (some v) * G.pairs k (some v)) = 0 := by
          apply sum_eq_zero
          intro v _
          rw [flat,flat]
          split
          · rename_i a
            rw [if_neg (not_or.mpr (no v a)),mul_zero]
          · rw [zero_mul]
        rw [z,zero_div]
      obtain ⟨v,a,b⟩ := shared
      have hi := G.slopes _ a
      have lo := G.slopes _ b
      omega
  intro q lt p
  have h := step p
  simp only [loc,left,G.origin,zero_add] at h
  omega

theorem audible {m t : ℕ} (size : Fintype.card V ≤ 2*16^m) (time : 4*m+9 ≤ t) :
    1/16 < echo G.pairs here none t - echo G.cut here none t := by
  have other (l : Row E) : G.cut l none = 0 := by simp [cut,scale,empty]
  rw [reads G.empty,reads other]
  linarith [G.high size time,G.low t]

theorem connected {m : ℕ} (size : Fintype.card V ≤ 2*16^m) :
    ∃ q, Route G.pairs q here there := by
  by_contra! no
  have h := before (i := here) (k := there) (n := 4*m+9) G.empty
    (fun q _ => no q) 0
  have g := G.audible size (le_refl _)
  unfold cut at g
  rw [h,sub_self] at g
  norm_num at g

/-- All sizes, one fixed valence bound and one fixed threshold. -/
theorem family (m : ℕ) :
    ∃ (U F : Type) (_ : Fintype U) (_ : Fintype F) (_ : DecidableEq U) (_ : DecidableEq F)
    (H : Track U F), Fintype.card U ≤ 2*16^m ∧
    Beyond H.pairs (2^m) here there ∧ (∃ q, Route H.pairs q here there) ∧
    ∀ t, 4*m+9 ≤ t → 1/16 < echo H.pairs here none t - echo H.cut here none t := by
  classical
  obtain ⟨U,F,u,f,H,far,size⟩ := growing m
  exact ⟨U,F,u,f,inferInstance,inferInstance,H,size,
    fun q l => H.apart q (l.trans_le far),H.connected size,fun _ => H.audible size⟩

/-- Count the extra round for the same one-entry test in both histories. -/
theorem no_linear_bound (v b : ℕ) :
    ∃ (U F : Type) (_ : Fintype U) (_ : Fintype F) (_ : DecidableEq U) (_ : DecidableEq F)
    (H : Track U F) (n : ℕ), Beyond H.pairs (v*(n+1)+b+1) here there ∧
    (∃ q, Route H.pairs q here there) ∧
    1/16 < echo H.pairs here none n - echo H.cut here none n := by
  let m := 15*v+b+5
  have p : 4 ≤ m := by unfold m; omega
  obtain ⟨U,F,u,f,a,c,H,_,off,route,h⟩ := family m
  refine ⟨U,F,u,f,a,c,H,4*m+9,?_,route,h _ le_rfl⟩
  have major : 15*v+b+4 < m := by unfold m; omega
  have less : v*(4*m+9+1)+b < 2^m := by
    apply lt_of_lt_of_le _ (Path.grow p)
    nlinarith [Nat.mul_le_mul_left v (show 4*m+9+1 ≤ 15*m by omega)]
  exact fun q l => off q (by omega)

end
end Pulse.Track
