import Translation

/-!
Reading one instant everywhere is not the same resource as remembering
several instants. A contact between distinct sites acts bijectively on
their readings, even when it destroys a site's future contact strength.
-/
set_option autoImplicit false
namespace JointDecision.Raw
open Division
variable {I K : Type} [Fintype K] [DecidableEq I]
  {s : Stock I K} {i j a : I} {P : Plan I} {live : I → Prop}

theorem reversible (s : Stock I K) (ne : i ≠ j) :
    Function.Bijective (fun v => Division.send s v i j) := by
  let undo (w : Values I) (k : I) :=
    if k = j then w j - w i * gain (s i) (s j) else w k
  have back (v : Values I) : undo (Division.send s v i j) = v := by
    funext k
    by_cases e : k = j <;> simp [undo,effect,e,ne]
  have forth (v : Values I) : Division.send s (undo v) i j = v := by
    funext k
    by_cases e : k = j <;> simp [undo,effect,e,ne]
  exact ⟨Function.LeftInverse.injective back,Function.RightInverse.surjective forth⟩

theorem everyState (run : Active s live P) : Function.Bijective (fun v => play s v P) := by
  induction P generalizing s with
  | nil => exact Function.bijective_id
  | cons p P ih =>
    obtain ⟨i,j⟩ := p
    exact (ih run.2).comp (reversible s run.1.2.2.1)

theorem unrecorded (run : Active s live P) (a : I) (v : Values I) (x : ℤ) :
    ∃! w, adjust (play s v P) a x = play s w P := by
  obtain ⟨w,eq⟩ := (everyState run).2 (adjust (play s v P) a x)
  exact ⟨w,eq.symm,fun u h => (everyState run).1 (h.symm.trans eq.symm)⟩

/-- One no-input history works for every receiver, future plan and
observation time simultaneously. This includes the whole current state.
The plan and its updated coefficients agree in both histories. -/
theorem allLater (run : Active s live P) (a : I) (v : Values I) (x : ℤ) :
    ∃ w, ∀ (L : Plan I) (b : I), (trace s a b P L v x).2 = (trace s a b P L w 0).2 := by
  obtain ⟨w,eq,_⟩ := unrecorded run a v x
  exact ⟨w,fun _ _ => by simp [trace,zero,eq]⟩

end JointDecision.Raw
