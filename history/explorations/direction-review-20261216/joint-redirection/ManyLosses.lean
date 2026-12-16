import Agreement
import LostCombination

/-!
No preselected minimal group. A history can include which intervention
is proposed, which projects are requested, and any missing observations.
The following class tests distinguish affirmative evidence of a loss from
affirmative evidence that joint feasibility is intact.
-/
set_option autoImplicit false
namespace JointDecision

universe u v w z
variable {I : Type u} {H : Type v} {M : Type w}

def anyGate (C : Team I) := ∃ i, C i
def allGate (C : Team I) := ∀ i, C i

def implementsOne (see : I → H → M) (issue : H → Prop) :=
  ∃ vote, Exact see (fun _ (_ : Unit) => anyGate) issue vote

def implementsAll (see : I → H → M) (issue : H → Prop) :=
  ∃ vote, Exact see (fun _ (_ : Unit) => allGate) issue vote

theorem anyIff (see : I → H → M) (issue : H → Prop) :
    implementsOne see issue ↔
    ∀ h, issue h → ∃ i, knows see issue i (see i h) := by
  constructor
  · rintro ⟨vote, exact'⟩ h yes
    obtain ⟨i, on⟩ := (exact' h ()).mpr yes
    exact ⟨i, fun k same => (exact' k ()).mp ⟨i, show vote i (see i k) from same.symm ▸ on⟩⟩
  · intro all
    exact ⟨knows see issue, fun h _ => ⟨fun ⟨_, hit⟩ => hit h rfl, all h⟩⟩

theorem allIff (see : I → H → M) (issue : H → Prop) :
    implementsAll see issue ↔
    ∀ h, ¬ issue h → ∃ i, knows see (fun x => ¬ issue x) i (see i h) := by
  constructor
  · rintro ⟨vote, exact'⟩ h no
    apply Classical.byContradiction
    intro none
    apply no
    apply (exact' h ()).mp
    intro i
    exact Classical.byContradiction fun off =>
      none ⟨i, fun k same hazard => off (same ▸ (exact' k ()).mpr hazard i)⟩
  · intro quiet
    refine ⟨fun i m => ∃ h, issue h ∧ see i h = m, fun h _ => ⟨?_, ?_⟩⟩
    · intro votes
      apply Classical.byContradiction
      intro no
      obtain ⟨i, clear⟩ := quiet h no
      obtain ⟨k, yes, eq⟩ := votes i
      exact clear k eq yes
    · exact fun yes _ => ⟨h, yes, rfl⟩

section
open Intrinsic
variable {S : Type u} {E : Type v} {J : Type w}
  {D : System S} {a : E → S} {x y : S}

theorem subset {r q : E → Prop} (inc : ∀ e, r e → q e) (big : together D a x q) :
    together D a x r := by
  obtain ⟨u, path, all⟩ := big
  exact ⟨u, path, fun e on => all e (inc e on)⟩

/-- Only profiles previously achievable in one continuation are tested.
Absences in this theorem are known, not inferred from dropped messages. -/
abbrev Offered (D : System S) (a : E → S) (x : S) :=
  {r : E → Prop // together D a x r}

def observe (V : J → E → Prop) (i : J) (q : Offered D a x) := read V i q.val
def atRisk (y : S) (q : Offered D a x) := loss D a x y q.val

theorem riskIff (y : S) (q : Offered D a x) :
    atRisk y q ↔ ¬ together D a y q.val :=
  ⟨And.right, fun h => ⟨q.property, h⟩⟩

/-- One endorsement suffices. A whole infeasible subfamily must occur
inside at least one local view. This is valid even if many other
combinations are simultaneously infeasible. -/
theorem localLoss (V : J → E → Prop) :
    implementsOne (observe (D := D) (a := a) (x := x) V) (atRisk y) ↔
    ∀ q : Offered D a x, ¬ together D a y q.val →
      ∃ i, ¬ together D a y (read V i q.val) := by
  rw [anyIff]
  constructor
  · intro all q no
    obtain ⟨i, know⟩ := all q ((riskIff ..).mpr no)
    let m : Offered D a x := ⟨read V i q.val, subset (fun _ p => p.2) q.property⟩
    have same : observe V i m = observe V i q := by
      funext e
      exact propext ⟨fun p => p.2, fun p => ⟨p.1,p⟩⟩
    exact ⟨i, (riskIff y m).mp (know m same)⟩
  · intro witnesses q bad
    obtain ⟨i, fail⟩ := witnesses q ((riskIff ..).mp bad)
    refine ⟨i, fun m same => (riskIff ..).mpr ?_⟩
    intro yes
    apply fail
    rw [← (show read V i m.val = read V i q.val from same)]
    exact subset (fun _ h => h.2) yes

/-- r restricted to the local view, plus every unseen demand achievable
in the same old continuation t. No simultaneous global feasibility of
all potential requests is assumed. -/
def completion (D : System S) (a : E → S) (r : E → Prop)
    (view : E → Prop) (t : S) (e : E) :=
  (view e ∧ r e) ∨ (¬ view e ∧ D.Reach (a e) t)

/-- For unanimity the direction reverses. Every surviving situation has
to be certifiably viable to someone, even on the largest compatible
completions supported by each possible earlier continuation. -/
theorem localSafety (V : J → E → Prop) :
    implementsAll (observe (D := D) (a := a) (x := x) V) (atRisk y) ↔
    ∀ q : Offered D a x, together D a y q.val → ∃ i, ∀ t, D.Reach x t →
      (∀ e, read V i q.val e → D.Reach (a e) t) →
        together D a y (completion D a q.val (V i) t) := by
  rw [allIff]
  constructor
  · intro all q survives
    obtain ⟨i, safe⟩ := all q fun bad => bad.2 survives
    refine ⟨i, ?_⟩
    intro t old visible
    let r : Offered D a x := ⟨completion D a q.val (V i) t, t, old,
      fun e h => h.elim (visible e) And.right⟩
    have same : observe V i r = observe V i q := by
      funext e
      refine propext ⟨?_, fun p => ⟨p.1,.inl p⟩⟩
      rintro ⟨see, h | ⟨blind', _⟩⟩
      · exact h
      · exact (blind' see).elim
    exact Classical.byContradiction fun bad => safe r same ⟨r.property,bad⟩
  · intro know q ok
    obtain ⟨i, safe⟩ := know q (Classical.byContradiction (fun n => ok ⟨q.property,n⟩))
    refine ⟨i, ?_⟩
    intro r same risk
    obtain ⟨t, old, available⟩ := r.property
    have eq (e : E) : read V i r.val e ↔ read V i q.val e := iff_of_eq (congrFun same e)
    apply risk.2
    refine subset ?_ (safe t old fun e h => available e ((eq e).mpr h).2)
    intro e active
    by_cases seen : V i e
    · exact .inl ((eq e).mp ⟨seen, active⟩)
    · exact .inr ⟨seen, available e active⟩

end
end JointDecision
