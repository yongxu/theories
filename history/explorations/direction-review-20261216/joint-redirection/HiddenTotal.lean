import TransportedSum

/-! How much of one conserved constraint is still available if some
places can no longer be consulted? A change can hide exactly when its
weighted size can be supplied by the omitted places. -/
set_option autoImplicit false
namespace JointDecision.Field
open Division
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]
    {s : Stock I K} {P L : Plan I} {live : I → Prop}

omit [DecidableEq I] in
theorem minus (h v w : Values I) : weigh h (v-w) = weigh h v - weigh h w := by
  simp only [weigh,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

def masks (s : Stock I K) (P L : Plan I) (a : I) (x : ℤ) (O : I → Prop) :=
  ∃ v w, balanced v ∧ balanced w ∧
    agreesOn O (remains s P L a v x) (remains s P L a w 0)

theorem unavailable (pre : Active s live P) (post : Active (Raw.stock s P) live L)
    (a : I) (x : ℤ) (O : I → Prop) : masks s P L a x O ↔
    ∃ d, (∀ i, O i → d i = 0) ∧ weigh (finalWeights s P L) d = weights s total P a * x := by
  constructor
  · rintro ⟨v,w,hv,hw,same⟩
    refine ⟨remains s P L a v x - remains s P L a w 0,?_,?_⟩
    · exact fun i on => sub_eq_zero.mpr (same i on)
    · rw [minus,balanceAfter pre post,balanceAfter pre post,(initial ..).mp hv,(initial ..).mp hw]
      simp
  · rintro ⟨d,off,eq⟩
    obtain ⟨v,hv,u⟩ := (reachable pre post a x d).mpr eq
    obtain ⟨w,hw,t⟩ := (reachable pre post a 0 0).mpr (by simp [weigh])
    exact ⟨v,w,hv,hw,by rw [u,t];exact off⟩

theorem allSites (pre : Active s live P) (post : Active (Raw.stock s P) live L)
    (a : I) (x : ℤ) : masks s P L a x (fun _ => True) ↔ weights s total P a * x = 0 := by
  rw [unavailable pre post]
  constructor
  · rintro ⟨d,off,eq⟩
    rw [← eq,show d = 0 from funext fun i => off i trivial]
    simp [weigh]
  · intro eq
    exact ⟨0,fun _ _ => rfl,by simp [eq,weigh]⟩

theorem lostOne (pre : Active s live P) (post : Active (Raw.stock s P) live L)
    (a : I) (x : ℤ) (O : I → Prop) (j : I) (off : ¬ O j)
    (unit : finalWeights s P L j = 1) : masks s P L a x O := by
  apply (unavailable pre post ..).mpr
  refine ⟨spike j (weights s total P a * x),fun i on => ?_,?_⟩
  · have ne : i ≠ j := fun h => off (h ▸ on)
    simp [spike,ne]
  · simp [weigh,spike,unit]

end JointDecision.Field
