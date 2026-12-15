import FiniteMessages
import BranchingWindow

/-!
# AnonymousMessages: Unordered Anonymous Set-Message Passing over Causal Presentations

- `Feed H` specifies only a strictly earlier direct-input relation `input d e`, with no
  activity kinds, step numbers, sender identities, multiplicities, or input ordering.
- `Signals I update v` updates uniformly from the set `inbox I v e` of distinct messages
  delivered by direct inputs of `e`.
- `Probe` and `Report` (atom-free, single-label modal tests on the backward input process
  `I.back`) serve strictly as an analytical characterization of anonymous-feed equivalence,
  never passing event identities.
- `anonymous_iff` shows that anonymous-feed realizability coincides with reading `I.view`,
  packaging into `Feed.channel : Channel H`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

/-- Strictly earlier anonymous direct-input relation on events. -/
structure Feed {S E : Type u} {D : System S} (H : Presentation D E) where
  input : E → E → Prop
  earlier : ∀ {d e}, input d e → H.net.prec d e

/-- Feed delivering every strict causal predecessor of an event. -/
def allEarlier {S E : Type u} {D : System S} (H : Presentation D E) : Feed H :=
  ⟨H.net.prec, fun h => h⟩

/-- Feed delivering only immediate (covering) causal predecessors of an event. -/
def immediate {S E : Type u} {D : System S} (H : Presentation D E) : Feed H :=
  ⟨fun d e => H.net.prec d e ∧ ∀ f, H.net.prec d f → ¬ H.net.prec f e, fun h => h.1⟩

/-- Unlabeled, atom-free modal probe used to analyze anonymous-feed equivalence. -/
abbrev Probe := BranchingWindow.Test PUnit.{u+1} PEmpty.{u+1}

/-- Truth profile on all anonymous-feed probes. -/
abbrev Report := Probe.{u} → Prop

/-- Empty atomic observation predicate (exposes no event labels or identities). -/
def noAtom {E : Type u} : PEmpty.{u+1} → E → Prop := fun _ _ => False

section

variable {S E : Type u} {D : System S} {H : Presentation D E}

/-- Backward direct-input transition process for an anonymous feed. -/
def Feed.back (I : Feed H) : Dao.Core.Unfolding.Process E PUnit.{u+1} :=
  ⟨fun e _ d => I.input d e⟩

/-- Canonical anonymous-feed view of each event via atom-free backward modal probes. -/
def Feed.view (I : Feed H) : E → Report.{u} :=
  BranchingWindow.window I.back noAtom

/-- Set of distinct messages arriving at `e` from its direct inputs under `v`. -/
def inbox {M : Type u} (I : Feed H) (v : E → M) (e : E) (m : M) : Prop :=
  ∃ d, I.input d e ∧ v d = m

/-- Uniform anonymous message passing: each event applies `update` to its incoming message set. -/
def Signals {M : Type u} (I : Feed H) (update : (M → Prop) → M) (v : E → M) : Prop :=
  ∀ e, v e = update (inbox I v e)

/-- Realizability by an anonymous set-message machine with forced-pass set `free`. -/
def Anonymous (I : Feed H) (free b : E → Prop) : Prop :=
  ∃ (M : Type u) (update : (M → Prop) → M) (grant : M → Prop) (v : E → M),
    Signals I update v ∧ ∀ e, b e ↔ free e ∨ grant (v e)

/-- Every event has finitely many direct inputs, by downward closure into a finite seen past. -/
theorem Feed.imageFinite (I : Feed H) : BranchingWindow.ImageFinite I.back := by
  intro e _
  rcases H.visible e with ⟨x, hxe⟩
  rcases seen_list H x with ⟨es, hes⟩
  let p : E → Bool := fun d =>
    match Classical.propDecidable (I.input d e) with
    | isTrue _ => true
    | isFalse _ => false
  have hp : ∀ d, p d = true ↔ I.input d e := by
    intro d
    change (match Classical.propDecidable (I.input d e) with
      | isTrue _ => true
      | isFalse _ => false) = true ↔ I.input d e
    cases Classical.propDecidable (I.input d e) with
    | isTrue h => exact ⟨fun _ => h, fun _ => rfl⟩
    | isFalse hn => exact ⟨fun hEq => Bool.noConfusion hEq, fun hd => False.elim (hn hd)⟩
  refine ⟨es.filter p, fun d => ?_⟩
  rw [List.mem_filter]
  exact ⟨fun hd => ⟨(hes d).mpr (H.down x (I.earlier hd) hxe), (hp d).mpr hd⟩,
         fun hmem => (hp d).mp hmem.2⟩

/-- Events with identical anonymous-feed views match each direct input by one with the same view. -/
theorem Feed.match_inputs {I : Feed H} {e f d : E}
    (h : I.view e = I.view f) (hd : I.input d e) :
    ∃ c, I.input c f ∧ I.view c = I.view d :=
  BranchingWindow.windowFiberLift I.back noAtom I.imageFinite f e h.symm PUnit.unit d hd

/-- Any anonymous signal assignment is invariant on fibres of `I.view`, by causal induction. -/
theorem Signals.same {I : Feed H} {M : Type u} {update : (M → Prop) → M}
    {v : E → M} (hv : Signals I update v) {e f : E}
    (h : I.view e = I.view f) : v e = v f := by
  refine (prec_wf H).induction
    (C := fun x => ∀ y, I.view x = I.view y → v x = v y) e ?_ f h
  intro x ih y hxy
  rw [hv x, hv y]
  apply congrArg update
  funext m
  apply propext
  constructor
  · rintro ⟨d, hdx, rfl⟩
    rcases Feed.match_inputs hxy hdx with ⟨c, hcy, hcd⟩
    exact ⟨c, hcy, (ih d (I.earlier hdx) c hcd.symm).symm⟩
  · rintro ⟨c, hcy, rfl⟩
    rcases Feed.match_inputs hxy.symm hcy with ⟨d, hdx, hdc⟩
    exact ⟨d, hdx, ih d (I.earlier hdx) c hdc⟩

/-- Universal anonymous update rule computing a `Report` from the set of incoming `Report`s. -/
def collect (incoming : Report.{u} → Prop) : Report.{u}
  | .top => True
  | .atom _ => False
  | .neg p => ¬ collect incoming p
  | .conj p r => collect incoming p ∧ collect incoming r
  | .may _ p => ∃ s, incoming s ∧ s p

/-- `I.view` is itself realized by running `collect` along `I`. -/
theorem Feed.view_signals (I : Feed H) : Signals I collect I.view := by
  intro e
  funext p
  induction p with
  | top => rfl
  | atom _ => rfl
  | neg p ih =>
    change (¬ I.view e p) = (¬ collect (inbox I I.view e) p)
    rw [ih]
  | conj p r ihp ihr =>
    change (I.view e p ∧ I.view e r) = (collect (inbox I I.view e) p ∧ collect (inbox I I.view e) r)
    rw [ihp, ihr]
  | may _ p _ =>
    apply propext
    change (∃ d, I.input d e ∧ I.view d p) ↔ (∃ s, inbox I I.view e s ∧ s p)
    constructor
    · rintro ⟨d, hde, hdp⟩
      exact ⟨I.view d, ⟨d, hde, rfl⟩, hdp⟩
    · rintro ⟨_, ⟨d, hde, rfl⟩, hsp⟩
      exact ⟨d, hde, hsp⟩

/-- Anonymous-feed realizability coincides with reading `I.view`. -/
theorem anonymous_iff {I : Feed H} {free b : E → Prop} :
    Anonymous I free b ↔ ∃ read : Report.{u} → Prop, ∀ e, b e ↔ free e ∨ read (I.view e) := by
  constructor
  · rintro ⟨_, _, grant, v, hv, hb⟩
    refine ⟨fun s => ∃ d, I.view d = s ∧ grant (v d), fun e => ?_⟩
    rw [hb e]
    constructor
    · intro h
      rcases h with hfree | hgrant
      · exact Or.inl hfree
      · exact Or.inr ⟨e, rfl, hgrant⟩
    · intro h
      rcases h with hfree | ⟨d, heq, hgrant⟩
      · exact Or.inl hfree
      · rw [hv.same heq] at hgrant
        exact Or.inr hgrant
  · rintro ⟨read, hb⟩
    exact ⟨Report.{u}, collect, read, I.view, I.view_signals, hb⟩

/-- Channel induced by an anonymous direct-input feed `I`. -/
def Feed.channel (I : Feed H) : Channel H where
  Signal := Report.{u}
  view := I.view
  can := Anonymous I
  exact_iff := anonymous_iff

end

end Intrinsic.Repair
