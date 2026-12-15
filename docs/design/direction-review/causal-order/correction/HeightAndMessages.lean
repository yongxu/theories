import AnonymousMessages
import CausalHeight
import RepairExecution

/-!
# HeightAndMessages: Causal Height and Anonymous Set-Message Feeds

In the anonymous, unnamed, unordered, set-valued, kind-free message-passing model (`Feed H`):
- Any feed `I` that includes immediate causal covers (`IncludesCovers I`) determines causal
  height (`height_eq_of_view`).
- Under `IncludesCovers I`, `UniformInputs I` holds iff `I.view` collapses exactly to causal
  height (`uniformInputs_iff`).
- For `allEarlier H` (delivering every strict causal predecessor), `view` equivalence coincides
  with equal causal height (`allEarlier_view_iff`), so anonymous realizability reduces to a
  predicate on `height H` (`earlier_rule_iff`).
- Consequently, any feed covering immediate predecessors can simulate `allEarlier H`
  (`can_simulate`), and any `allEarlier H`-realizable rule without forced-pass events that
  admits a state seeing `e` also admits every state whose events have height at most
  `height H e` (`all_lower`).
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S}

/-- Feed `I` delivers at least every immediate (covering) causal predecessor. -/
def IncludesCovers {H : Presentation D E} (I : Feed H) : Prop :=
  ∀ d e, (immediate H).input d e → I.input d e

/-- Events of equal causal height receive direct inputs of the same causal heights. -/
def UniformInputs {H : Presentation D E} (I : Feed H) : Prop :=
  ∀ e f, height H e = height H f → ∀ d, I.input d e →
    ∃ c, I.input c f ∧ height H c = height H d

section

variable {H : Presentation D E} {I : Feed H} {e f : E} {free b : E → Prop}

private theorem height_le_of_view (hs : IncludesCovers I) (he : I.view e = I.view f) :
    height H e ≤ height H f := by
  refine (prec_wf H).induction
    (C := fun x => ∀ y, I.view x = I.view y → height H x ≤ height H y) e ?_ f he
  intro x ih y hxy
  rcases height_cases H x with hx0 | ⟨d, hdx, hhd⟩
  · rw [hx0]
    exact Nat.zero_le _
  · have himm : (immediate H).input d x := ⟨hdx, height_cover hdx hhd⟩
    have hidx : I.input d x := hs d x himm
    rcases Feed.match_inputs hxy hidx with ⟨c, hcy, hcd⟩
    have hle : height H d ≤ height H c := ih d hdx c hcd.symm
    have hlt : height H c < height H y := height_lt (I.earlier hcy)
    rw [← hhd]
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hle hlt)

/-- Any feed including immediate covers preserves causal height across equal views. -/
theorem height_eq_of_view (hs : IncludesCovers I) (he : I.view e = I.view f) :
    height H e = height H f :=
  Nat.le_antisymm (height_le_of_view hs he) (height_le_of_view hs he.symm)

/-- Under `IncludesCovers I`, uniform input heights characterize when `I.view` factors through
causal height. -/
theorem uniformInputs_iff (hs : IncludesCovers I) :
    UniformInputs I ↔ ∀ e f, height H e = height H f → I.view e = I.view f := by
  constructor
  · intro hu e f hef
    refine BranchingWindow.coarsest I.back noAtom (height H) ?_ (fun _ _ _ _ => Iff.rfl) hef
    intro s t hst _ d hdt
    exact hu t s hst.symm d hdt
  · intro hview e f hef d hde
    rcases Feed.match_inputs (hview e f hef) hde with ⟨c, hcf, hcd⟩
    exact ⟨c, hcf, height_eq_of_view hs hcd⟩

private theorem allEarlier_includesCovers (H : Presentation D E) :
    IncludesCovers (allEarlier H) :=
  fun _ _ h => h.1

private theorem allEarlier_uniformInputs (H : Presentation D E) :
    UniformInputs (allEarlier H) := fun _ f hef _ hde =>
  (lower_height H f _).mp (hef ▸ height_lt hde)

/-- Under `allEarlier H`, anonymous set-message views coincide iff causal heights coincide. -/
theorem allEarlier_view_iff (H : Presentation D E) (e f : E) :
    (allEarlier H).view e = (allEarlier H).view f ↔ height H e = height H f :=
  ⟨height_eq_of_view (allEarlier_includesCovers H),
   (uniformInputs_iff (allEarlier_includesCovers H)).mp (allEarlier_uniformInputs H) e f⟩

/-- Anonymous realizability over `allEarlier H` is equivalent to deciding by `free` or a
predicate on causal height alone. -/
theorem earlier_rule_iff (H : Presentation D E) (free b : E → Prop) :
    Anonymous (allEarlier H) free b ↔
      ∃ read : Nat → Prop, ∀ e, b e ↔ free e ∨ read (height H e) := by
  rw [anonymous_iff]
  constructor
  · rintro ⟨read, hb⟩
    refine ⟨fun n => ∃ d, height H d = n ∧ read ((allEarlier H).view d), fun e => ?_⟩
    rw [hb e]
    constructor
    · intro h
      rcases h with hfree | hread
      · exact Or.inl hfree
      · exact Or.inr ⟨e, rfl, hread⟩
    · intro h
      rcases h with hfree | ⟨d, heq, hread⟩
      · exact Or.inl hfree
      · rw [(allEarlier_view_iff H d e).mpr heq] at hread
        exact Or.inr hread
  · rintro ⟨read, hb⟩
    refine ⟨fun s => ∃ d, (allEarlier H).view d = s ∧ read (height H d), fun e => ?_⟩
    rw [hb e]
    constructor
    · intro h
      rcases h with hfree | hread
      · exact Or.inl hfree
      · exact Or.inr ⟨e, rfl, hread⟩
    · intro h
      rcases h with hfree | ⟨d, heq, hread⟩
      · exact Or.inl hfree
      · rw [(allEarlier_view_iff H d e).mp heq] at hread
        exact Or.inr hread

/-- Any feed including immediate covers can simulate every `allEarlier H`-realizable rule. -/
theorem can_simulate (hs : IncludesCovers I) (hb : Anonymous (allEarlier H) free b) :
    Anonymous I free b := by
  rcases (earlier_rule_iff H free b).mp hb with ⟨read, hread⟩
  rw [anonymous_iff]
  refine ⟨fun s => ∃ d, I.view d = s ∧ read (height H d), fun e => ?_⟩
  rw [hread e]
  constructor
  · intro h
    rcases h with hfree | hr
    · exact Or.inl hfree
    · exact Or.inr ⟨e, rfl, hr⟩
  · intro h
    rcases h with hfree | ⟨d, heq, hr⟩
    · exact Or.inl hfree
    · rw [height_eq_of_view hs heq] at hr
      exact Or.inr hr

/-- Without forced-pass events, an `allEarlier H`-realizable rule supporting a state that sees `e`
also supports every state whose seen events all have height at most `height H e`. -/
theorem all_lower {x y : S} (hb : Anonymous (allEarlier H) (fun _ => False) b)
    (hx : Supported H D.root b x) (he : H.seen x e)
    (hy : ∀ d, H.seen y d → height H d ≤ height H e) :
    Supported H D.root b y := by
  rcases (earlier_rule_iff H (fun _ => False) b).mp hb with ⟨read, hread⟩
  refine ⟨H.laws.rooted y, fun d hyd _ => ?_⟩
  have hbe : ∃ c, H.seen x c ∧ height H c = height H d := by
    rcases Nat.eq_or_lt_of_le (hy d hyd) with hEq | hlt
    · exact ⟨e, he, hEq.symm⟩
    · rcases (lower_height H e (height H d)).mp hlt with ⟨c, hce, hhc⟩
      exact ⟨c, H.down x hce he, hhc⟩
  rcases hbe with ⟨c, hxc, hhc⟩
  have hbc : b c := hx.2 c hxc (H.empty c)
  have hr : read (height H c) := ((hread c).mp hbc).resolve_left id
  exact (hread d).mpr (Or.inr (hhc ▸ hr))

end

end Intrinsic.Repair
