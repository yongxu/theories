import SharedUse
import Splicing
import Combine
import JointDecision

/-!
A rule may be required to keep an endorsement when none of the tests
that supported it is lost. This is a restriction on admissible policies,
not a consequence of the dynamics. Different people may use different tests.
-/
set_option autoImplicit false
namespace ContinuationChoice

open Dao.Core.Observation JointDecision
open ChoiceTests (Accounts)

universe u v w z r s k
variable {X : Type k} {T : Type u} {I : Type v} {H : Type w} {D : Type z}

def keeps (M : X → T → Prop) (use : X → Prop) :=
  ∀ x y, ContextDominates (fun t x => M x t) x y → use x → use y

/-- A common monotone rule works iff each required vs forbidden pair
admits a strict test. The explanatory ends may differ between pairs. -/
theorem rule (M : X → T → Prop) (yes no : X → Prop) :
    (∃ use, keeps M use ∧ (∀ x, yes x → use x) ∧ (∀ y, no y → ¬ use y)) ↔
      ∀ x y, yes x → no y → Accounts M (strict x y) := by
  letI : Preorder X := {
    le := ContextDominates (fun t x => M x t)
    le_refl := fun _ _ h => h
    le_trans := fun _ _ _ a b t h => b t (a t h) }
  simp only [pair]
  exact Combine.compatible yes no

/-- For comparable readings, all lower thresholds recover precisely
the given preorder. In particular this works for product orders. -/
theorem thresholds [Preorder X] (x y : X) :
    ContextDominates (fun t a : X => t ≤ a) x y ↔ x ≤ y :=
  ⟨fun h => h x le_rfl,fun h _ p => le_trans p h⟩

variable (M : I → X → T → Prop) (see : I → H → X)
  (gate : H → D → Team I → Prop) (issue : H → Prop)

/-- Votes forced by a collection of winning teams. They can originate
in different positive cases. -/
def forced (teams : H → Team I) (i : I) (y : X) :=
  ∃ p, issue p ∧ teams p i ∧
    ContextDominates (fun t x => M i x t) (see i p) y

/-- Winning in each required case is insufficient if the forced votes
can also trigger action where it is forbidden. The teams are chosen
before the hidden contingency. -/
theorem joint (mono : ∀ h d, Increasing (gate h d)) :
    (∃ vote, (∀ i, keeps (M i) (vote i)) ∧ Exact see gate issue vote) ↔
      ∃ teams : H → Team I,
        (∀ h, issue h → ∀ d, gate h d (teams h)) ∧
        ∀ h, ¬ issue h → ∀ d,
          ¬ gate h d (fun i => forced M see issue teams i (see i h)) := by
  constructor
  · rintro ⟨vote,rise,ok⟩
    refine ⟨fun h i => vote i (see i h),fun h yes d => (ok h d).mpr yes,?_⟩
    intro h no d fire
    apply no
    apply (ok h d).mp
    refine mono h d ?_ fire
    rintro i ⟨p,_,v,le⟩
    exact rise i _ _ le v
  · rintro ⟨teams,win,stop⟩
    let need := fun i x => ∃ p, issue p ∧ teams p i ∧ see i p = x
    have each (i : I) : ∃ use, keeps (M i) use ∧ (∀ x, need i x → use x) ∧
        ∀ y, ¬ forced M see issue teams i y → ¬ use y := by
      apply (rule _ _ _).mpr
      rintro x y ⟨p,pos,v,rfl⟩ no
      exact pair.mpr fun le => no ⟨p,pos,v,le⟩
    choose vote rises yes no using each
    refine ⟨vote,rises,fun h d => ⟨?_,?_⟩⟩
    · intro fire
      apply Classical.byContradiction
      intro bad
      apply stop h bad d
      exact mono h d (fun i v => Classical.byContradiction fun n => no i _ n v) fire
    · intro pos
      exact mono h d (fun i v => yes i _ ⟨h,pos,v,rfl⟩) (win h pos d)

/-- With equality as the only test, these are exactly the original
mixed endorsements, without any new restriction on individual policies. -/
theorem equality (teams : H → Team I) :
    forced (fun _ => Eq) see issue teams = mix see issue teams := by
  funext i y
  apply propext
  constructor
  · rintro ⟨p,h,v,le⟩
    exact ⟨p,h,v,(le _ rfl).symm⟩
  · rintro ⟨p,h,v,rfl⟩
    exact ⟨p,h,v,fun _ a => a⟩

/-- Under a common report, testing each continuation by a collective
action needs exactly the information needed to keep all choice explanations.
The gate cannot itself read the case. Silence always stops it and unanimity
always succeeds. The policy may differ between tested continuations. -/
theorem commonReport {A : Type w} {B : Type r} {J : Type s} {C : Type u}
    (live : A → C → Prop) (q : A → B) [Nonempty D] (g : D → Team J → Prop)
    (off : ∀ d, ¬ g d (fun _ => False)) (on : ∀ d, g d (fun _ => True)) :
    (∀ c, ∃ vote, Exact (fun _ => q) (fun _ => g) (fun x => live x c) vote) ↔
      ∀ history, Accounts live history → Concern.Fits q history := by
  rw [← summary]
  constructor
  · intro policies
    obtain ⟨d⟩ := ‹Nonempty D›
    rw [exactSummaryIffFibers]
    intro a b eq c
    obtain ⟨vote,ok⟩ := policies c
    have first : g d (fun i => vote i (q a)) ↔ live a c := ok a d
    rw [eq] at first
    exact first.symm.trans (ok b d)
  · rintro ⟨decode,sound⟩ c
    refine ⟨fun _ => decode c,fun a d => ?_⟩
    change g d (fun _ => decode c (q a)) ↔ live a c
    refine Iff.trans ?_ (sound c a)
    by_cases p : decode c (q a)
    · simpa only [p,iff_true] using on d
    · simpa only [p,iff_false] using off d

/-- The same condition on generated products answers both questions:
can a team act exactly on any graph test, and can one keep every choice
explanation after replacing the attainable outcomes by a report? -/
theorem sharedReport {S : Type u} {P : S → Type u} {V : Type u}
    {A : Type w} {B : Type r} (R : Intrinsic.Formation.Law P V)
    (source : A → V → Prop) (q : A → B) [Nonempty D] (g : D → Team I → Prop)
    (off : ∀ d, ¬ g d (fun _ => False)) (on : ∀ d, g d (fun _ => True)) :
    let enough := ∀ x y, q x = q y → ∀ v, source x v → supplies R source y v
    ((∀ d, ∃ vote, Exact (fun _ => q) (fun _ => g)
      (fun x => usable R source x d) vote) ↔ enough) ∧
    ((∀ history, Accounts (supplies R source) history → Concern.Fits q history) ↔ enough) := by
  have e := (summary (usable R source) q).symm.trans (byProduct R source q)
  refine ⟨(commonReport _ q g off on).trans e,?_⟩
  simpa only [sourceAccount] using e

/-- Each person sees which downstream graphs can be spliced into their
own upstream diagram. Two cases force the same response exactly when
no strict comparison, in either direction, has an account using the
substitutable products. No individual monotonicity is required. -/
theorem distributed {S : Type u} {P : S → Type u} {V : Type u}
    {nodes : I → H → Type u} (R : Intrinsic.Formation.Law P V)
    (up : ∀ i h, Intrinsic.Formation.Diagram P (nodes i h))
    (mono : ∀ h d, Increasing (gate h d)) :
    let src := fun i h => (up i h).outputs R
    (∃ vote, Exact (fun i h (d : Test P) => ((up i h).splice d.graph).Feasible R)
      gate issue vote) ↔
      ∃ teams : H → Team I,
        (∀ h, issue h → ∀ d, gate h d (teams h)) ∧
        ∀ h, ¬ issue h → ∀ d, ¬ gate h d (fun i =>
          ∃ p, issue p ∧ teams p i ∧
            ¬ Accounts (supplies R (src i)) (strict p h) ∧
            ¬ Accounts (supplies R (src i)) (strict h p)) := by
  intro src
  have read : (fun i h (d : Test P) => ((up i h).splice d.graph).Feasible R) =
      (fun i => usable R (src i)) :=
    funext fun i => funext fun h => funext fun d =>
      propext ((up i h).feasible_splice d.graph R)
  have same (i : I) (p h : H) : usable R (src i) p = usable R (src i) h ↔
      ¬ Accounts (supplies R (src i)) (strict p h) ∧
      ¬ Accounts (supplies R (src i)) (strict h p) := by
    rw [← sourceAccount,← sourceAccount,pair,pair,not_not,not_not]
    constructor
    · intro e
      exact ⟨fun t => (congrFun e t).mp,fun t => (congrFun e t).mpr⟩
    · rintro ⟨a,b⟩
      exact funext fun t => propext ⟨a t,b t⟩
  rw [read,JointDecision.compatible mono]
  simp only [mix,same]

open Intrinsic.Formation

/-- The tests for each person are fixed before the issue or gate is
chosen. They preserve the existence of a local voting policy, not the
identity of the policy, or the time needed to perform a test. -/
theorem finiteVotes {S : Type u} {P : S → Type u} {V : Type u}
    {nodes : I → H → Type u} (R : Law P V)
    (up : ∀ i h, Diagram P (nodes i h))
    (enough : ∀ i, UniformTests R (fun h => (up i h).outputs R)) :
    ∃ tests : I → List (FiniteExperiment P),
      ∀ (D : Type z) (g : H → D → Team I → Prop) (goal : H → Prop), (∀ h d, Increasing (g h d)) →
        ((∃ vote, Exact (fun i h (d : Test P) => ((up i h).splice d.graph).Feasible R)
           g goal vote) ↔
         ∃ vote, Exact (fun i h => (tests i).map (fun t => ((up i h).splice t.diag).Feasible R))
           g goal vote) := by
  unfold UniformTests at enough
  choose tests cover using enough
  refine ⟨tests,fun _ g goal mono => ?_⟩
  let full := fun i h (d : Test P) => ((up i h).splice d.graph).Feasible R
  let read := fun i h => (tests i).map (fun t => ((up i h).splice t.diag).Feasible R)
  have forward (i : I) (x y : H) (eq : read i x = read i y) (d : Test P) :
      full i x d → full i y d := by
    apply (transferOn_upstream_iff_splice R (up i) x y).mp _ _ _ d.wf
    apply (cover i x y).mpr
    intro t mem
    have e := List.map_inj_left.mp eq t mem
    exact fun p => ((up i y).feasible_splice _ R).mp
      (e.mp (((up i x).feasible_splice _ R).mpr p))
  have same (i : I) (x y : H) : full i x = full i y ↔ read i x = read i y := by
    constructor
    · intro eq
      exact List.map_inj_left.mpr fun t _ => congrFun eq ⟨t.Node,t.diag,t.wf⟩
    · intro eq
      exact funext fun d => propext ⟨forward i x y eq d,forward i y x eq.symm d⟩
  change (∃ vote, Exact full g goal vote) ↔ ∃ vote, Exact read g goal vote
  rw [JointDecision.compatible mono,JointDecision.compatible mono]
  simp only [mix,same]

end ContinuationChoice
