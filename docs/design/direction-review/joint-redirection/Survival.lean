import ManyLosses

/-!
Which joint-future tests can actually arise from a single physical step?
Every finite downward-closed family is possible, via a presentation with no
strict causal prerequisites. The family here is the scope of a representation
theorem, not an explanation of how particular constraints arise.
-/
set_option autoImplicit false
namespace JointDecision

open Intrinsic Intrinsic.System
universe u v
variable {E : Type u}

structure Family (E : Type u) where
  items : List E
  listed : ∀ i, i ∈ items
  ok : (E → Prop) → Prop
  idle : ok (fun _ => False)
  down : ∀ {p q}, (∀ i, p i → q i) → ok q → ok p

namespace Family
variable (F : Family E)

abbrev Config := {s : Option E → Prop // s none → F.ok (fun e => s (some e))}

def sys : System F.Config where
  root := ⟨fun _ => False, fun h => h.elim⟩
  step p q := Adds p.val q.val

def after : F.Config := ⟨fun e => e = none, fun _ =>
  F.down (fun _ eq => by cases eq) F.idle⟩

def free (r : E → Prop) : F.Config := ⟨fun o => ∃ e, r e ∧ o = some e,
  fun ⟨_, _, impossible⟩ => by cases impossible⟩

theorem freeIff (r : E → Prop) (e : E) : (F.free r).val (some e) ↔ r e :=
  ⟨fun ⟨_, h, eq⟩ => (Option.some.inj eq).symm ▸ h, fun h => ⟨e, h, rfl⟩⟩

def presentation : Presentation F.sys (Option E) where
  net := ⟨fun _ _ => False, fun _ h => h, fun h _ => h⟩
  seen x := x.val
  empty _ h := h
  finite _ := by
    refine ⟨none :: F.items.map some, ?_⟩
    rintro (_ | i) _
    · exact .head _
    · exact .tail _ (List.mem_map.mpr ⟨i, F.listed i, rfl⟩)
  ext h := Subtype.ext (funext fun e => propext (h e))
  visible
    | none => ⟨F.after, rfl⟩
    | some e => ⟨F.free (fun _ => True), e, trivial, rfl⟩
  down _ := fun _ _ h => h.elim
  realize x U sub _ :=
    ⟨⟨U, fun hx => F.down (fun _ h => sub _ h) (x.property (sub none hx))⟩, fun _ => Iff.rfl⟩
  step_iff _ _ := Iff.rfl

theorem takesStep : F.sys.step F.sys.root F.after :=
  ⟨none, id, fun _ => ⟨Or.inr, fun h => h.elim False.elim id⟩⟩

noncomputable def source (e : E) := (F.presentation.event (some e)).val

theorem possible (r : E → Prop) : together F.sys F.source F.sys.root r :=
  ⟨F.free r, F.presentation.laws.rooted _, fun e h =>
    (F.presentation.seen_iff_present _ _).mp ((F.freeIff _ e).mpr h)⟩

theorem survives (r : E → Prop) : together F.sys F.source F.after r ↔ F.ok r := by
  constructor
  · rintro ⟨s, path, all⟩
    have on : s.val none := (F.presentation.reach_iff ..).mp path _ rfl
    exact F.down (fun e h => (F.presentation.seen_iff_present s (some e)).mpr
      (all e h)) (s.property on)
  · intro ok
    let s : F.Config := ⟨fun o => match o with
      | none => True
      | some e => r e, fun _ => ok⟩
    refine ⟨s, (F.presentation.reach_iff ..).mpr ?_, fun e yes =>
      (F.presentation.seen_iff_present s (some e)).mp yes⟩
    rintro _ (eq : _ = none)
    cases eq
    trivial

def changed := loss F.sys F.source F.sys.root F.after

theorem changedIff (r : E → Prop) : F.changed r ↔ ¬ F.ok r :=
  ⟨fun h yes => h.2 ((F.survives r).mpr yes),
    fun no => ⟨F.possible r, fun yes => no ((F.survives r).mp yes)⟩⟩

/-- In the full profile space an absence has a definite meaning.
The largest completion consistent with a local record is available. -/
theorem safeIff {I : Type v} (V : I → E → Prop) :
    implementsAll (read V) F.changed ↔
    ∀ r, F.ok r → ∃ i, F.ok (fun e => r e ∨ ¬ V i e) := by
  rw [allIff]
  constructor
  · intro clear r ok
    obtain ⟨i, certify⟩ := clear r (fun h => (F.changedIff r).mp h ok)
    let q := fun e => r e ∨ ¬ V i e
    have same : read V i q = read V i r := by
      funext e
      exact propext ⟨fun h => ⟨h.1, h.2.resolve_right (fun miss => miss h.1)⟩,
        fun h => ⟨h.1, Or.inl h.2⟩⟩
    exact ⟨i, Classical.byContradiction fun no =>
      certify q same ((F.changedIff q).mpr no)⟩
  · intro clear r notBad
    obtain ⟨i, ok⟩ := clear r (Classical.byContradiction fun no =>
      notBad ((F.changedIff r).mpr no))
    refine ⟨i, fun q same risk => (F.changedIff q).mp risk (F.down ?_ ok)⟩
    intro e h
    by_cases yes : V i e
    · exact .inl (show read V i r e from same ▸ (show read V i q e from ⟨yes,h⟩)).2
    · exact .inr yes

theorem alarmIff {I : Type v} (V : I → E → Prop) :
    implementsOne (read V) F.changed ↔
    ∀ r, ¬ F.ok r → ∃ i, ¬ F.ok (read V i r) := by
  rw [anyIff]
  constructor
  · intro act r bad
    obtain ⟨i, know⟩ := act r ((F.changedIff r).mpr bad)
    have same : read V i (read V i r) = read V i r := by
      funext e
      exact propext ⟨And.right, fun h => ⟨h.1, h⟩⟩
    exact ⟨i, (F.changedIff _).mp (know _ same)⟩
  · intro act r harm
    obtain ⟨i, no⟩ := act r ((F.changedIff r).mp harm)
    refine ⟨i, fun q same => (F.changedIff q).mpr ?_⟩
    intro ok
    apply no
    rw [← same]
    exact F.down (fun _ h => h.2) ok

end Family
end JointDecision
