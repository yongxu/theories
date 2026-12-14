import LocalClasses

/-! Absence can be informative without a missing-site display. The same
two survivor sets work if tied to the history and fail if recombined. -/
set_option autoImplicit false
namespace InTime.Missing

theorem beingThere :
    let see := fun (_ _ : Bool) => ()
    let good := fun (w : Bool) (cmd : Option Bool) => cmd = some w
    let absent := fun (w : Bool) (i : Bool) => i ≠ w
    covers see (fun w l => l = absent w) good ∧
      ¬ covers see (fun _ l => ∃ w, l = absent w) good := by
  intro see good absent
  rw [← byLocalClasses, ← byLocalClasses]
  constructor
  · refine ⟨fun i _ => some i, ?_⟩
    rintro w _ rfl
    exact .inr ⟨w,w,fun h => h rfl,rfl,rfl,fun _ on diff => (on diff).elim⟩
  · rintro ⟨p,run⟩
    have forced (w : Bool) : p false () = some w := by
      rcases run w (absent false) ⟨false,rfl⟩ with ⟨bad,_⟩ | ⟨i,a,live,sent,correct,_⟩
      · cases bad
      · have eq : i = false := Classical.byContradiction live
        subst i
        exact sent.trans correct
    cases (forced false).symm.trans (forced true)

end InTime.Missing
