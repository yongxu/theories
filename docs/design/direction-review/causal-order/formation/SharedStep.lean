import After
import SupplyUpdate

/-!
# SharedStep: Cross-Diagram Record Update for a Single Shared Upstream Instance

Given a port signature `P : S → Type u` and an arbitrary partial, nondeterministic
formation law `R : Law P V` (with no totality, determinacy, finiteness, or
`PreservesInputs` assumptions), this module derives the exact update rule on coarsest
substitutability records (`lower R`) when a **single shared upstream instance** is
read simultaneously at arbitrarily many open-input (`none`) positions of an open-input
diagram `D : Diagram (OpenPorts P) M`:

- Contrast with `supplyStep`: in `SupplyUpdate`, `supplyStep R a` combines
  **independent** upstream sources arriving at separate constructor ports `i : P a`,
  and exact bottom-up folding across formation trees requires `PreservesInputs R`.
  Here, `sharedStep` leaves independent multi-source assembly untouched and instead
  tracks one shared upstream product reused simultaneously across arbitrary (possibly
  reconverging or empty) open-input sites of `D`.
- `sharedStep D R A := lower R (D.after R A)` maps an input record `A` directly to the
  coarsest substitutability record of `D`'s output under `R`.
- `sharedStep_exact` proves that for any well-founded `D`, passing the coarsest record
  `lower R X` into `D.sharedStep R` reproduces `lower R (D.after R X)` exactly, so no
  information beyond the coarsest upstream record is needed to compute the coarsest
  downstream record.
- `after_splice` proves unconditionally (without assuming well-foundedness of either
  `D` or `E`) that splicing `D` into `E.raiseInput` composes `after` on actual output
  value sets, not merely on feasibility:
  `(D.splice E.raiseInput).after R X = E.after R (D.after R X)`.
- `sharedStep_splice` combines `after_splice` and `sharedStep_exact` into the
  cross-diagram composition law
  `(D.splice E.raiseInput).sharedStep R A = E.sharedStep R (D.sharedStep R A)`,
  requiring well-foundedness only on the downstream diagram `E` (and not on `D`).
- `sharedStep_openUnit` shows that the single-node open-input diagram `openUnit P`
  acts as the identity on `after` and therefore applies `lower R` directly under
  `sharedStep`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation.Diagram

universe u

variable {S V N M : Type u} {P : S → Type u}

/-- Record-level update for a single shared upstream instance consumed simultaneously
at all open-input (`none`) positions of `D`: maps an input substitutability record `A`
to the coarsest substitutability record `lower R (D.after R A)` of `D`'s outputs.
Unlike `supplyStep` (which aggregates independent sources across constructor ports),
every open-input position of `D` reads the same realized upstream value. -/
def sharedStep (D : Diagram (OpenPorts P) M) (R : Law P V) (A : V → Prop) : V → Prop :=
  lower R (D.after R A)

/-- Exactness of `sharedStep` on coarsest records: for any well-founded open-input
diagram `D`, applying `D.sharedStep R` to the coarsest input record `lower R X`
reproduces the coarsest output record `lower R (D.after R X)` with no loss or excess,
even when the single shared upstream value is read simultaneously at arbitrarily many
positions of `D`. -/
theorem sharedStep_exact (D : Diagram (OpenPorts P) M) (hw : WellFounded D.Earlier)
    (R : Law P V) (X : V → Prop) :
    D.sharedStep R (lower R X) = lower R (D.after R X) := by
  have hdn : TransferOn R (fun Z : V → Prop => Z) (lower R X) X :=
    (transferOn_iff_relabels R (fun Z : V → Prop => Z) (lower R X) X).mpr (fun _ hv => hv)
  have hle : ∀ z, lower R (D.after R (lower R X)) z → lower R (D.after R X) z :=
    (transferOn_iff_lower R (fun Z : V → Prop => D.after R Z) (lower R X) X).mp
      (D.transferOn_after hw hdn)
  funext z
  apply propext
  constructor
  · exact hle z
  · rintro ⟨w, ⟨v, hv, hout⟩, hzw⟩
    exact ⟨w, ⟨v, ⟨v, hv, relabels_refl R v⟩, hout⟩, hzw⟩

/-- Value-level composition of `after` under splicing: feeding `X` into the spliced
open-input diagram `D.splice E.raiseInput` (where `D`'s single realized root output is
shared across all open-input positions of `E`) produces the exact same set of output
values as applying `D.after R` followed by `E.after R`. Neither `D` nor `E` needs to
be well-founded, and the equality preserves realized output values rather than merely
feasibility. -/
theorem after_splice (D : Diagram (OpenPorts P) M) (E : Diagram (OpenPorts P) N)
    (R : Law P V) (X : V → Prop) :
    (D.splice E.raiseInput).after R X = E.after R (D.after R X) := by
  funext z
  apply propext
  constructor
  · rintro ⟨v, hv, hspl⟩
    rcases (D.outputs_splice E.raiseInput (pin R v) z).mp hspl with ⟨w, hw, ⟨g, hg, hroot⟩⟩
    exact ⟨w, ⟨v, hv, hw⟩, ⟨g, (E.runs_raiseInput_iff R v w g).mp hg, hroot⟩⟩
  · rintro ⟨w, ⟨v, hv, hw⟩, ⟨g, hg, hroot⟩⟩
    refine ⟨v, hv, (D.outputs_splice E.raiseInput (pin R v) z).mpr ?_⟩
    exact ⟨w, hw, ⟨g, (E.runs_raiseInput_iff R v w g).mpr hg, hroot⟩⟩

/-- Cross-diagram composition law for `sharedStep`: updating a record across the
spliced diagram `D.splice E.raiseInput` (which feeds `D`'s single shared output into
every open-input position of `E`) equals composing `D.sharedStep R` with
`E.sharedStep R`. Only the downstream layer `E` is required to be well-founded;
`D` need not be well-founded, and independent multi-source transitions are unaffected. -/
theorem sharedStep_splice (D : Diagram (OpenPorts P) M) (E : Diagram (OpenPorts P) N)
    (hw : WellFounded E.Earlier) (R : Law P V) (A : V → Prop) :
    (D.splice E.raiseInput).sharedStep R A = E.sharedStep R (D.sharedStep R A) := by
  change lower R ((D.splice E.raiseInput).after R A) = E.sharedStep R (lower R (D.after R A))
  rw [D.after_splice E R A]
  exact (E.sharedStep_exact hw R (D.after R A)).symm

/-- On the single-node open-input diagram `openUnit P`, passing a value set `A`
through `after` returns `A` identically. -/
theorem after_openUnit (R : Law P V) (A : V → Prop) :
    (openUnit P).after R A = A := by
  funext z
  apply propext
  constructor
  · rintro ⟨v, hv, ⟨f, hf, hroot⟩⟩
    have hfv : f (openUnit P).root = v := hf (openUnit P).root
    rw [← hroot, hfv]
    exact hv
  · intro hz
    exact ⟨z, hz, ⟨fun _ => z, fun _ => rfl, rfl⟩⟩

/-- Unit law for `sharedStep`: passing any input record `A` through the single-node
open-input diagram `openUnit P` yields its coarsest substitutability closure `lower R A`,
requiring no extra hypotheses on `R`, `P`, or `A`. -/
theorem sharedStep_openUnit (R : Law P V) (A : V → Prop) :
    (openUnit P).sharedStep R A = lower R A :=
  congrArg (lower R) (after_openUnit R A)

end Intrinsic.Formation.Diagram
