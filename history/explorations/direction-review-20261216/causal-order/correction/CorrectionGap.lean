import DistinctionInUse

/-!
# CorrectionGap: Exact Structural Criterion for Anonymous Screening Advantage

Characterizes when an anonymous set-message feed `I` covering immediate causal predecessors
(`IncludesCovers I`) strictly exceeds the height-only feed `allEarlier H` in static screening /
separation power (with all lower-layer events free, `g` a strict predecessor state of `q`, trivial
`True` safety predicates, `e` strictly following `q`, and `f` potentially unrelated and excluded
from the root rather than revoking a previously granted permission):
- `uniform_transfer` and `uniform_rules_iff`: `UniformInputs I` holds iff `I` and `allEarlier H`
  realize the exact same anonymous admission rules.
- `split_above_first`: any failure of `UniformInputs I` yields equal-height events `e, f` with
  distinct views and a strict immediate predecessor `q` of `e` strictly above layer `0`
  (no first-step distinction is presupposed).
- `advantage_iff`: under `IncludesCovers I`, `H.Full`, and `FiniteLayers H`, `¬ UniformInputs I`
  holds iff there is a static screening / separation instance `(q, g, e, f)` with `g ≠ D.root`
  realizable over `I` (`Screens I q g e f`) and not over `allEarlier H`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S} {H : Presentation D E} {I : Feed H}

/-- Under `IncludesCovers I` and `UniformInputs I`, every `I`-anonymous rule is already
realizable over `allEarlier H`. -/
theorem uniform_transfer (hs : IncludesCovers I) (hu : UniformInputs I)
    {free b : E → Prop} (hb : Anonymous I free b) : Anonymous (allEarlier H) free b := by
  rcases anonymous_iff.mp hb with ⟨readOld, hread⟩
  rw [earlier_rule_iff]
  refine ⟨fun n => ∃ d, height H d = n ∧ readOld (I.view d), fun e => ?_⟩
  rw [hread e]
  constructor
  · intro h
    rcases h with hfree | hr
    · exact Or.inl hfree
    · exact Or.inr ⟨e, rfl, hr⟩
  · intro h
    rcases h with hfree | ⟨d, hhd, hr⟩
    · exact Or.inl hfree
    · have hview : I.view d = I.view e := (uniformInputs_iff hs).mp hu d e hhd
      rw [hview] at hr
      exact Or.inr hr

/-- Under `IncludesCovers I`, `UniformInputs I` holds iff `I` and `allEarlier H` realize the
exact same anonymous admission rules. -/
theorem uniform_rules_iff (hs : IncludesCovers I) :
    UniformInputs I ↔ ∀ free b, Anonymous I free b ↔ Anonymous (allEarlier H) free b := by
  constructor
  · intro hu free b
    exact ⟨uniform_transfer hs hu, can_simulate hs⟩
  · intro hiff
    rw [uniformInputs_iff hs]
    intro e f hef
    let b : E → Prop := fun d => I.view d = I.view e
    have hI : Anonymous I (fun _ => False) b :=
      anonymous_iff.mpr ⟨fun s => s = I.view e, fun d =>
        ⟨fun h => Or.inr h, fun h => h.resolve_left id⟩⟩
    have hAll : Anonymous (allEarlier H) (fun _ => False) b := (hiff (fun _ => False) b).mp hI
    rcases (earlier_rule_iff H (fun _ => False) b).mp hAll with ⟨read, hread⟩
    have hre : read (height H e) := ((hread e).mp rfl).resolve_left id
    have hbf : b f := (hread f).mpr (Or.inr (hef ▸ hre))
    exact hbf.symm

/-- Any failure of `UniformInputs I` under `IncludesCovers I` yields equal-height events `e, f`
with distinct views and a covering predecessor `q` of `e` of positive height. -/
theorem split_above_first (hs : IncludesCovers I) (hn : ¬ UniformInputs I) :
    ∃ e f q, height H e = height H f ∧ I.view e ≠ I.view f ∧ H.net.prec q e ∧
      height H q + 1 = height H e ∧ 0 < height H q := by
  have hex : ∃ e f, height H e = height H f ∧ ∃ d, I.input d e ∧
      ∀ c, I.input c f → height H c ≠ height H d :=
    Classical.byContradiction fun hno =>
      hn fun e f hef d hde =>
        Classical.byContradiction fun hnc =>
          hno ⟨e, f, hef, d, hde, fun c hcf hcd => hnc ⟨c, hcf, hcd⟩⟩
  rcases hex with ⟨e, f, hef, d, hde, hno⟩
  have hview : I.view e ≠ I.view f := by
    intro hEq
    rcases Feed.match_inputs hEq hde with ⟨c, hcf, hcd⟩
    exact hno c hcf (height_eq_of_view hs hcd)
  rcases height_cases H e with he0 | ⟨q, hqe, hhq⟩
  · exact False.elim (Nat.not_lt_zero _ (he0 ▸ height_lt (I.earlier hde)))
  · have hqpos : 0 < height H q := by
      cases hqn : height H q with
      | zero =>
        have hdlt : height H d < 0 + 1 := by
          rw [← hqn, hhq]
          exact height_lt (I.earlier hde)
        have hd0 : height H d = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hdlt) (Nat.zero_le _)
        rcases height_cases H f with hf0 | ⟨p, hpf, hhp⟩
        · exact False.elim (Nat.not_lt_zero _ ((hef.trans hf0) ▸ height_lt (I.earlier hde)))
        · have himm : (immediate H).input p f := ⟨hpf, height_cover hpf hhp⟩
          have hpq : height H p + 1 = height H q + 1 := hhp.trans (hef.symm.trans hhq.symm)
          have hp0 : height H p = 0 := (Nat.succ.inj hpq).trans hqn
          exact False.elim (hno p (hs p f himm) (hp0.trans hd0.symm))
      | succ k =>
        exact Nat.lt_of_le_of_lt (Nat.zero_le k) (Nat.lt_succ_self k)
    exact ⟨e, f, q, hef, hview, hqe, hhq, hqpos⟩

/-- Under `IncludesCovers I`, `H.Full`, and `FiniteLayers H`, non-uniform input heights
characterize exactly when `I` strictly surpasses `allEarlier H` on a static screening / separation
instance `(q, g, e, f)` whose strict predecessor state `g` of `q` is distinct from `D.root`. -/
theorem advantage_iff (hs : IncludesCovers I) (hf : H.Full) (fin : FiniteLayers H) :
    ¬ UniformInputs I ↔
      ∃ e f q g, height H e = height H f ∧ H.net.prec q e ∧ height H q + 1 = height H e ∧
        AddsOne H q g (H.origin q) ∧ g ≠ D.root ∧
        Screens I q g e f ∧ ¬ Screens (allEarlier H) q g e f := by
  constructor
  · intro hn
    rcases split_above_first hs hn with ⟨e, f, q, hef, hview, hqe, hhq, hqpos⟩
    rcases just_before H q with ⟨g, hgseen, hadd⟩
    have hgnr : g ≠ D.root := by
      intro hgr
      rcases height_cases H q with hq0 | ⟨r, hrq, _⟩
      · exact Nat.not_lt_zero 0 (hq0 ▸ hqpos)
      · exact H.empty r (hgr ▸ (hgseen r).mpr hrq)
    have hcorrI : Screens I q g e f :=
      (screens_of_full_iff hs hf fin hadd hqe hef).mpr hview
    have hsAll : IncludesCovers (allEarlier H) := fun _ _ h => h.1
    have hncorrA : ¬ Screens (allEarlier H) q g e f := fun hcorr =>
      (screens_of_full_iff hsAll hf fin hadd hqe hef).mp hcorr
        ((allEarlier_view_iff H e f).mpr hef)
    exact ⟨e, f, q, g, hef, hqe, hhq, hadd, hgnr, hcorrI, hncorrA⟩
  · rintro ⟨_, _, _, _, _, _, _, _, _, hcorrI, hncorrA⟩ hu
    rcases hcorrI with ⟨b, hbI, hrev, hprev⟩
    exact hncorrA ⟨b, uniform_transfer hs hu hbI, hrev, hprev⟩

end Intrinsic.Repair
