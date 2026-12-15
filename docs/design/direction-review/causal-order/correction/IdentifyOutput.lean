import MessageSeparation
import SignalEquations

/-!
# IdentifyOutput: Structurally Derived Signal Readouts on the Output Bus

Connects arbitrary uniform anonymous signal assignments `v : Node (Plus T) → M` over
`immediate B.grow.model` to `Legible` readouts and `Backup` controllers on the sink-only
visibility bus `outputs B.grow.model`:
- `Background.legible` proves that under `Anchored B`, any `Adequate v` with
  `v (job T) = v (.inr first)` makes `(first, second, report, review, fixup T)` legible on
  `outputs B.grow.model`: `job T` cannot impersonate `report` or `review` by `DistinctFour v` and
  `jobEq`, and cannot have occurred when `fixup T` is available by `B.reserve.cost` and
  `Presentation.down`.
- `Background.reports` recovers the canonical `immediate B.grow.model` readout as a corollary of
  `Background.legible`, using `B.endpoint_heights`, `fixup_height`, `B.grow.separates.2`, and
  `at_one`.
- `Background.machine_iff` characterizes when a uniform anonymous signal assignment `v` admits a
  `runOn` `Backup` controller on `outputs B.grow.model`: it holds iff `Adequate v`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.System
open EndPoint

universe u

variable {T : Type u}

private theorem fixup_height (B : Background T) :
    height B.grow.model (fixup T) = 0 := by
  rcases height_cases B.grow.model (fixup T) with h0 | ⟨d, hd, _⟩
  · exact h0
  · exact False.elim (B.fixup_source d hd)

private theorem view_ne_of_height_lt (B : Background T) {d e : Node (Plus T)}
    (hlt : height B.grow.model d < height B.grow.model e) :
    (immediate B.grow.model).view d ≠ (immediate B.grow.model).view e := by
  intro h
  have hh : height B.grow.model d = height B.grow.model e :=
    height_eq_of_view (I := immediate B.grow.model) (fun _ _ h => h) h
  rw [hh] at hlt
  exact Nat.lt_irrefl _ hlt

private theorem endpoint_eq_of_distinct {M : Type u} {v : Node (Plus T) → M}
    (hd : DistinctFour v) {s t : EndPoint} (h : v (.inr s) = v (.inr t)) : s = t := by
  rcases hd with ⟨hab, haq, has, hbq, hbs, hqs⟩
  cases s <;> cases t
  · rfl
  · exact False.elim (hab h)
  · exact False.elim (haq h)
  · exact False.elim (has h)
  · exact False.elim (hab h.symm)
  · rfl
  · exact False.elim (hbq h)
  · exact False.elim (hbs h)
  · exact False.elim (haq h.symm)
  · exact False.elim (hbq h.symm)
  · rfl
  · exact False.elim (hqs h)
  · exact False.elim (has h.symm)
  · exact False.elim (hbs h.symm)
  · exact False.elim (hqs h.symm)
  · rfl

/-- Under `Anchored B`, any adequate signal assignment `v` equating `job T` with `first` makes
`(first, second, report, review, fixup T)` legible on the sink output bus
`outputs B.grow.model`. -/
theorem Background.legible (B : Background T) (trim : Anchored B) {M : Type u}
    {v : Node (Plus T) → M} (ha : Adequate v) (jobEq : v (job T) = v (.inr first)) :
    Legible B.grow.model (outputs B.grow.model) v
      (.inr first) (.inr second) (.inr report) (.inr review) (fixup T) where
  ab := ha.1.1
  ar := ha.2.1
  br := ha.2.2
  evidence := by
    intro x d _ _ e he
    constructor
    · rintro ⟨c, hout, hxc, hval⟩
      rcases (B.sinks trim c d).mp hout with rfl | ⟨t, rfl⟩
      · rw [jobEq] at hval
        rcases he with rfl | rfl
        · exact False.elim (ha.1.2.1 hval)
        · exact False.elim (ha.1.2.2.1 hval)
      · rcases he with rfl | rfl
        · rw [← endpoint_eq_of_distinct ha.1 hval]
          exact hxc
        · rw [← endpoint_eq_of_distinct ha.1 hval]
          exact hxc
    · intro hxe
      rcases he with rfl | rfl
      · exact ⟨.inr report, (B.sinks trim (.inr report) d).mpr (Or.inr ⟨report, rfl⟩), hxe, rfl⟩
      · exact ⟨.inr review, (B.sinks trim (.inr review) d).mpr (Or.inr ⟨review, rfl⟩), hxe, rfl⟩
  acts := by
    intro x hav e he
    rcases hav with ⟨_, _, hnxf, _⟩
    have hnxj : ¬B.grow.model.seen x (job T) := fun hxj =>
      hnxf (B.grow.model.down x B.reserve.cost hxj)
    constructor
    · rintro ⟨c, hout, hxc, hval⟩
      rcases (B.sinks trim c (fixup T)).mp hout with rfl | ⟨t, rfl⟩
      · exact False.elim (hnxj hxc)
      · rcases he with rfl | rfl
        · rw [← endpoint_eq_of_distinct ha.1 hval]
          exact hxc
        · rw [← endpoint_eq_of_distinct ha.1 hval]
          exact hxc
    · intro hxe
      rcases he with rfl | rfl
      · exact ⟨.inr first,
          (B.sinks trim (.inr first) (fixup T)).mpr (Or.inr ⟨first, rfl⟩), hxe, rfl⟩
      · exact ⟨.inr second,
          (B.sinks trim (.inr second) (fixup T)).mpr (Or.inr ⟨second, rfl⟩), hxe, rfl⟩

/-- Under `Anchored B`, the sink output bus `outputs B.grow.model` over the anonymous
immediate-cover feed satisfies `Reports` for `(first, second, report, review, fixup T)`. -/
theorem Background.reports (B : Background T) (trim : Anchored B) :
    Reports (immediate B.grow.model) (outputs B.grow.model)
      (.inr first) (.inr second) (.inr report) (.inr review) (fixup T) := by
  rcases B.endpoint_heights with ⟨h1, h2, hq, hr⟩
  have hf : height B.grow.model (fixup T) = 0 := fixup_height B
  have had : Adequate (immediate B.grow.model).view :=
    ⟨⟨view_ne_of_height_lt B (by rw [h1, h2]; exact Nat.lt_succ_self 1),
      view_ne_of_height_lt B (by rw [h1]; exact Nat.lt_trans (Nat.lt_succ_self 1) hq),
      view_ne_of_height_lt B (by rw [h1]; exact Nat.lt_trans (Nat.lt_succ_self 1) hr),
      view_ne_of_height_lt B (by rw [h2]; exact hq),
      view_ne_of_height_lt B (by rw [h2]; exact hr),
      B.grow.separates.2⟩,
     (view_ne_of_height_lt B (by rw [hf, h1]; exact Nat.lt_succ_self 0)).symm,
     (view_ne_of_height_lt B
       (by rw [hf, h2]; exact Nat.lt_trans (Nat.lt_succ_self 0) (Nat.lt_succ_self 1))).symm⟩
  have hjob : (immediate B.grow.model).view (job T) = (immediate B.grow.model).view (.inr first) :=
    (at_one (immediate B.grow.model).view_signals B.job_short).trans
      (at_one (immediate B.grow.model).view_signals h1).symm
  exact B.legible trim had hjob

/-- Under `Anchored B`, a uniform anonymous signal assignment `v` over `immediate B.grow.model`
admits a `runOn` `Backup` controller on `outputs B.grow.model` iff `Adequate v`. -/
theorem Background.machine_iff (B : Background T) (trim : Anchored B) {M : Type u}
    {v : Node (Plus T) → M} {up : (M → Prop) → M}
    (hv : Signals (immediate B.grow.model) up v) :
    (∃ read, Backup B (immediate B.grow.model) (outputs B.grow.model)
      (runOn B.grow.model (outputs B.grow.model) (.inr first) (.inr second) (fixup T) v read)) ↔
      Adequate v := by
  constructor
  · rintro ⟨_, run⟩
    exact B.needs_values run
  · intro ha
    have hjob : v (job T) = v (.inr first) :=
      (at_one hv B.job_short).trans (at_one hv B.endpoint_heights.1).symm
    exact ⟨_, B.reserve.by_values hv (B.legible trim ha hjob)⟩

end Intrinsic.Repair.Expansion
