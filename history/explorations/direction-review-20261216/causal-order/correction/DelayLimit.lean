import ReadingAge
import UncertainRecovery
import OfferedProfiles

/-!
# DelayLimit: Arbitrarily Large Finite Reading Lag Collapses Non-Causal Side Channels

Establishes `delay_limit` for single-shot mutually exclusive recovery (`Exclusive H repair`,
controlling only `repair` events while all non-`repair` events remain free and optional) over an
anonymous feed `I` augmented by a non-causal side channel `C` (`∀ {d e}, C d e → ¬H.net.prec d e`,
which covers `shared H`):
- `(→)` Even if each finite intrinsic lag bound `n : Nat` is allowed its own distinct robust rule
  under `aged I C n`, requiring such a rule for every finite `n` already forces a single static
  anonymous-feed recovery controller (`FixedRecovery I repair G`) that makes no use of `C`.
  The proof needs no global finiteness, no finite bound on candidate repairs `(y, f)`, and no
  finite or uniform alphabet: at any unspent failure cut `x`, `offered_profiles` bounds the
  offered profiles `I.view d`, and `bounded_witness` combines `bare_by` across those profiles.
- `(←)` Any `FixedRecovery I repair G` yields a robust rule under `aged I C n` for every `n`,
  because every aged reading preserves `I.view` in its first component.
- Scope limits: assumes single-shot exclusive recovery (`Exclusive H repair`), control restricted
  to `repair`, and a non-causal side channel `C`. This does not claim collapse for multi-shot
  recovery or for arbitrary causal communication channels.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S} {H : Presentation D E}

/-- Every admissible aged reading of `d` retains `I.view d` as its first component. -/
private theorem aged_fst {I : Feed H} {C : E → E → Prop} {n : Nat} {x : S} {d : E}
    {o : Report.{u} × (Report.{u} → Prop)} (h : aged I C n x d o) :
    o.1 = I.view d := by
  rcases h with ⟨_, _, _, hobs⟩
  exact (congrArg Prod.fst hobs).symm

/-- At any unspent failure cut `x`, having a (possibly `n`-dependent) robust recovery rule for
every finite lag bound `n` forces an offered repair at `x` that is statically safe across all
offers sharing its `I.view`. -/
private theorem exists_static_safe_at (I : Feed H) (C : E → E → Prop) (G : S → Prop)
    {repair : E → Prop} (ex : Exclusive H repair)
    (parallel : ∀ {d e}, C d e → ¬H.net.prec d e)
    (hall : ∀ n, ∃ rule, Robust H (recovery repair G) (aged I C n) rule)
    {x : S} (hun : Unspent H repair x) (hng : ¬G x) :
    ∃ d, Offer H repair x d ∧
      ∀ y f, Offer H repair y f → I.view f = I.view d → Lasting H (outcome H G) y f := by
  apply Classical.byContradiction
  intro hno
  rcases bare_by I C parallel x with ⟨n₀, hn₀⟩
  let U : Report.{u} → Prop := fun p => ∃ d, Offer H repair x d ∧ I.view d = p
  have hUfin : FinitePred U := by
    refine (offered_profiles I x).subset ?_
    rintro _ ⟨d, hod, hview⟩
    exact ⟨d, hod.2, hview⟩
  let Q : Report.{u} → Nat → Prop := fun p i =>
    ∃ y f, Offer H repair y f ∧ ¬Lasting H (outcome H G) y f ∧ aged I C i y f (bare p)
  have hQgrow : ∀ p i j, i ≤ j → Q p i → Q p j := by
    rintro _ _ _ hij ⟨y, f, hof, hnlast, haged⟩
    exact ⟨y, f, hof, hnlast, aged_mono hij haged⟩
  have hQeach : ∀ p, U p → ∃ i, Q p i := by
    rintro _ ⟨d, hod, rfl⟩
    have hbad : ∃ y f, Offer H repair y f ∧ I.view f = I.view d ∧
        ¬Lasting H (outcome H G) y f := by
      apply Classical.byContradiction
      intro hnone
      apply hno
      refine ⟨d, hod, fun y f hof hview => Classical.byContradiction fun hnlast => ?_⟩
      exact hnone ⟨y, f, hof, hview, hnlast⟩
    rcases hbad with ⟨y, f, hof, hview, hnlast⟩
    rcases bare_by I C parallel y with ⟨i, hi⟩
    refine ⟨i, y, f, hof, hnlast, ?_⟩
    rw [← hview]
    exact hi f hof.2
  rcases bounded_witness hUfin Q hQgrow hQeach with ⟨n₁, hn₁⟩
  let n := Nat.max n₀ n₁
  have hprot := (protected_iff H G (aged I C n) (aged_total I C n) ex).mp (hall n)
  rcases hprot x hun hng with ⟨d, hod, hpd⟩
  have hx_bare : aged I C n x d (bare (I.view d)) :=
    aged_mono (Nat.le_max_left n₀ n₁) (hn₀ d hod.2)
  rcases hn₁ (I.view d) ⟨d, hod, rfl⟩ with ⟨y, f, hof, hnlast, hy_bare⟩
  have hy_bare' : aged I C n y f (bare (I.view d)) :=
    aged_mono (Nat.le_max_right n₀ n₁) hy_bare
  exact hnlast (hpd y f hof ⟨bare (I.view d), hx_bare, hy_bare'⟩)

/-- Under exclusive single-shot recovery (`Exclusive H repair`, controlling only `repair`) and a
non-causal side channel `C` (`C d e → ¬H.net.prec d e`, including `shared H`), admitting a
(possibly `n`-dependent) robust rule at every finite intrinsic lag bound `n` is equivalent to
`FixedRecovery I repair G` without using `C`. This does not assert collapse for multi-shot
recovery or arbitrary causal communication channels. -/
theorem delay_limit (I : Feed H) (C : E → E → Prop) (G : S → Prop) {repair : E → Prop}
    (ex : Exclusive H repair) (parallel : ∀ {d e}, C d e → ¬H.net.prec d e) :
    (∀ n, ∃ rule, Robust H (recovery repair G) (aged I C n) rule) ↔ FixedRecovery I repair G := by
  constructor
  · intro hall
    exact (fixed_recovery_iff I G ex).mpr fun _ hun hng =>
      exists_static_safe_at I C G ex parallel hall hun hng
  · intro hfix n
    have hsafe := (fixed_recovery_iff I G ex).mp hfix
    refine (protected_iff H G (aged I C n) (aged_total I C n) ex).mpr fun x hun hng => ?_
    rcases hsafe x hun hng with ⟨d, hod, hlast⟩
    refine ⟨d, hod, fun y f hof hcom => ?_⟩
    rcases hcom with ⟨_, hxd, hyf⟩
    exact hlast y f hof ((aged_fst hyf).symm.trans (aged_fst hxd))

end Intrinsic.Repair
