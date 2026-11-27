import Becoming.Identification

/-!
# Lumping and present-value identification (`Becoming.LumpingCore`)

AI-written (Explanatory Compression Wave 4 / ECW4, 28 November 2026). Pure `Init` + `Becoming`
core module (`0` axioms, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `funext`).

Houses the five lumping and present-value identification theorems factored out of
`Becoming.LearningRuns` and `Becoming.IdentificationRuns` under their exact original namespaces
(`Becoming.Learning` and `Becoming.Law`):

* `Becoming.Learning.lumped_iff_fixed_image`
* `Becoming.Learning.goAlike_iff_lumped`
* `Becoming.Law.now_identifiesAlike_iff`
* `Becoming.Law.sameFuture_of_goAlike`
* `Becoming.Law.now_identifiesAlike_iff_goAlike`

So `Becoming.ClosedCapture` depends only on `Becoming.RuleCapture` and `Becoming.LumpingCore`
without pulling `Becoming.LearningRuns` or `Becoming.IdentificationRuns`, while
`Becoming.Identification` keeps its original bytes unchanged. No ethical predicate, ranking or
axiom occurs.
-/

namespace Becoming

open Generative

universe u v w

namespace Learning

section Change

variable {S : Type u} {K : Type w}

/-- The next configuration of a determined law, read through a map, goes alike across what the map
lumps exactly where the image of the law along the map has a fixed successor (`«定后»`). -/
theorem lumped_iff_fixed_image {next : S → S} {π : S → K} :
    Lumped π (fun s => π (next s)) ↔ «定后» («像» π (fun s t => (Law.process next).step s () t)) :=
  ⟨fun lumped _ _ ⟨_, ⟨s, _, at_k, step, to⟩, ⟨s', _, at_k', step', to'⟩⟩ =>
    to.symm.trans ((congrArg π step).trans ((lumped s s' (at_k.trans at_k'.symm)).trans
      ((congrArg π step').symm.trans to'))),
   fun fixed s s' same => fixed (π (next s)) (π (next s'))
      ⟨π s, ⟨s, next s, rfl, rfl, rfl⟩, ⟨s', next s', same.symm, rfl, rfl⟩⟩⟩

/-- **Structure and change are one lumping.** A determined law goes alike under `π` exactly
where the next configuration, read through `π`, goes alike across what `π` lumps: the grammar's law
of the image (`«像定后当且仅当同行»`) on the law's one move, going alike being the grammar's
(`goAlikeUnder_iff_alike`) and the lumping the image's fixed successor (`lumped_iff_fixed_image`). -/
theorem goAlike_iff_lumped {next : S → S} {π : S → K} :
    GoAlike (Law.process next) π ↔ Lumped π (fun s => π (next s)) :=
  goAlikeUnder_iff_alike.trans
    ⟨fun alike => lumped_iff_fixed_image.mpr («像定后当且仅当同行».mpr (alike ())),
     fun lumped _ => «像定后当且仅当同行».mp (lumped_iff_fixed_image.mp lumped)⟩

end Change

end Learning

namespace Law

variable {S : Type u} {R : Type v}

/-- **The map's present value makes sense by itself exactly where it fixes its own future
through the map.** -/
theorem now_identifiesAlike_iff {next : S → S} {o : S → R} :
    IdentifiesAlike (frameBy next o) o ↔ ∀ s s', o s = o s' → SameFuture next o s s' :=
  ⟨fun sense s s' e => alike_iff_sameFuture.mp ((sense s s').mp e),
   fun fixes s s' => ⟨fun e => alike_iff_sameFuture.mpr (fixes s s' e),
     fun same => (alike_iff_sameFuture.mp same) 0⟩⟩

/-- Where the map's value carries a law, it fixes its own future through the map: the grammar's
law that going alike keeps lines of every length alike (`«同行之迭»`), at the law's process, whose
`n` steps lead to the orbit (`steps_orbit`). -/
theorem sameFuture_of_goAlike {next : S → S} {o : S → R} (alike : GoAlike (process next) o) :
    ∀ s s', o s = o s' → SameFuture next o s s' :=
  fun s s' e n => «同行之迭» (goAlikeUnder_iff_alike.mp alike ()) n e
    (steps_orbit next n s) (steps_orbit next n s')

/-- **The map's present value makes sense by itself exactly where it carries a law**: a condition
on one step. -/
theorem now_identifiesAlike_iff_goAlike {next : S → S} {o : S → R} :
    IdentifiesAlike (frameBy next o) o ↔ GoAlike (process next) o :=
  now_identifiesAlike_iff.trans
    ⟨fun fixes => Learning.goAlike_iff_lumped.mpr fun s s' e => fixes s s' e 1, sameFuture_of_goAlike⟩

end Law

end Becoming
