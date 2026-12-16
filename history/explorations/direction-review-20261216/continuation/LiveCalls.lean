import SharedUse
import Shortcut

/-!
Read a composite call as a partial operation on its whole input state.
Even when the output is shared or reused, the comparison of states
against arbitrary well-founded diagrams reduces to live call sequences.
-/
set_option autoImplicit false
namespace ContinuationChoice.Calls

open Composite Intrinsic.Formation Dao.Core.Observation
open ChoiceTests (Accounts)

variable {G : Type} [Group G] [DecidableEq G]

def action (G : Type) [Group G] [DecidableEq G] : Law (fun _ : Call G => Unit) (State G) :=
  fun a f t => enabled (f ()) a.1 a.2 ∧ t = step (f ()) a.1 a.2

abbrev Chain (G : Type) := Tree (OpenPorts (fun _ : Call G => Unit))

def word : Chain G → Script G
  | .node none _ => []
  | .node (some a) f => word (f ()) ++ [a]

theorem builds (s z : State G) (t : Chain G) :
    Builds (pin (action G) s) t z ↔ Live s (word t) ∧ z = run s (word t) := by
  induction t generalizing z with
  | node a f ih =>
    cases a with
    | none =>
      rw [builds_empty_ports _ (fun i => nomatch i)]
      exact ⟨fun h => ⟨trivial,h⟩,fun h => h.2⟩
    | some a =>
      obtain ⟨x,y⟩ := a
      rw [builds_node,word,live_append,Composite.append]
      constructor
      · rintro ⟨g,⟨on,eq⟩,kids⟩
        obtain ⟨live,old⟩ := (ih () _).mp (kids ())
        rw [old] at on eq
        exact ⟨⟨live,on,trivial⟩,eq⟩
      · rintro ⟨⟨live,on,_⟩,eq⟩
        exact ⟨fun _ => run s (word (f ())),⟨on,eq⟩,fun i =>
          (ih i _).mpr ⟨live,rfl⟩⟩

theorem possible (s : State G) (t : Chain G) :
    Possible (pin (action G) s) t ↔ Live s (word t) := by
  exact ⟨fun ⟨_,h⟩ => ((builds s _ t).mp h).1,
    fun h => ⟨_,(builds s _ t).mpr ⟨h,rfl⟩⟩⟩

omit [Group G] [DecidableEq G] in
theorem realizes (L : Script G) : ∃ t : Chain G, word t = L := by
  induction L using List.reverseRecOn with
  | nil => exact ⟨.node none (fun i => nomatch i),rfl⟩
  | append_singleton L a ih =>
    obtain ⟨t,rfl⟩ := ih
    exact ⟨.node (some a) (fun _ => t),rfl⟩

theorem substitution (s t : State G) :
    Relabels (action G) s t ↔ ContextDominates (fun L v => Live v L) s t := by
  constructor
  · intro h L live
    obtain ⟨tr,rfl⟩ := realizes L
    exact (possible t tr).mp (possible_of_catalogue (o := Allows (action G) s)
      h ((possible s tr).mpr live))
  · intro h
    apply (relabels_iff _ _ _).mpr
    intro N D wf feas
    have det : Determinate (action G) := by
      intro _ _ _ _ a b
      exact a.2.trans b.2.symm
    obtain ⟨f,unf⟩ := D.unfolds_iff.mpr wf
    apply (feasible_iff_all_possible D unf (pin_determinate det t)).mpr
    intro n
    have old := (feasible_iff_all_possible D unf (pin_determinate det s)).mp feas
    exact (possible t _).mpr (h _ ((possible s _).mp (old n)))

/-- Allow the script to be chosen afresh, with no limit on its length. -/
def reaches (s z : State G) := ∃ L, Live s L ∧ run s L = z

theorem detour {s : State G} {L : Script G} (live : Live s L) :
    reaches s = reaches (run s L) := by
  funext z
  apply propext
  constructor
  · rintro ⟨A,h,rfl⟩
    refine ⟨L.reverse ++ A,(live_append _ _ _).mpr ⟨live_reverse live,?_⟩,?_⟩
    · rwa [rewind]
    · rw [Composite.append,rewind]
  · rintro ⟨A,h,rfl⟩
    exact ⟨L ++ A,(live_append _ _ _).mpr ⟨live,h⟩,Composite.append _ _ _⟩

open Composite.Two

/-- The intervention opens a formerly disabled call. Prepending that
same intervention gives a script distinguishing the states in reverse. -/
theorem apart {d : Two G} (fr : d.Free) (P : Finset Nat) :
    let s := d.home P
    let t := run s d.interfere
    ¬ Relabels (action G) t s ∧ ¬ Relabels (action G) s t := by
  intro s t
  have start : enabled s d.b d.a := (fr.ready P 0).1.1
  obtain ⟨live,eq⟩ := intervene start (fr.no_rotation P)
  have absent : d.a*d.r ∉ s := by
    intro h
    apply fr.absent P 0
    rw [stage,build,run,run,step,if_pos start,← r]
    exact (other _ (by simpa using fr.not_power 1)).mpr h
  let A := [(d.a,d.a*d.r)]
  have off : ¬ Live s A := fun h => absent h.1.2.1
  have on : Live t A := by
    have nc : d.a*d.r ≠ d.r*d.a := (new_partners start.2.2).2.symm
    rw [show t = _ from eq]
    exact ⟨⟨(other _ (different nc).1).mpr start.2.1,
      (target _ _).mpr absent,(new_partners nc).1⟩,trivial⟩
  rw [substitution,substitution]
  refine ⟨fun keep => off (keep A on),fun keep => ?_⟩
  have p := keep (d.interfere ++ A) ((live_append _ _ _).mpr ⟨live,on⟩)
  have q := ((live_append _ _ _).mp p).2
  have e : run t d.interfere = s := rewind s d.interfere
  exact off (e ▸ q)

/-- These original tasks allow the partner to be chosen afresh.
The shortcut starts after the initial (b,a) call. -/
def task (d : Two G) (s : State G) : Option Nat → Prop
  | some i => d.can_cut s i
  | none => enabled s d.b d.a ∧ d.direct (step s d.b d.a)

/-- The same strict record has two accounts, one using named calls,
the other using the prescribed tasks. Neither the fixed scan nor arbitrary
endpoint reachability suffices. -/
def separates (d : Two G) (x y : State G) :=
  let H := strict y x
  Accounts (usable (action G) Eq) H ∧ ¬ Concern.Fits d.reading H ∧
    ¬ Accounts reaches H ∧ Accounts (task d) H

/-- One pair from a common seed. Besides the externally named scripts,
the original relay and shortcut requirements also change in opposite ways. -/
theorem intervention {d : Two G} (fr : d.Free) (i : Nat) :
    ∃ L, Live d.seed L ∧
      let s := run d.seed L
      let t := run s d.interfere
      Live s d.interfere ∧ d.reading s = d.reading t ∧ reaches s = reaches t ∧
      d.can_cut s i ∧ (∀ j, ¬ d.can_cut t j) ∧
      ¬ d.direct (step s d.b d.a) ∧ d.direct (step t d.b d.a) ∧
      separates d s t ∧ separates d t s := by
  obtain ⟨L,_,p,home⟩ := fr.write {i} (i+1) (by simp)
  refine ⟨L,p,?_⟩
  rw [home]
  obtain ⟨live,same,off⟩ := fr.blind {i}
  obtain ⟨before,after⟩ := fr.shortcut {i}
  obtain ⟨a,b⟩ := apart fr {i}
  have reports := funext fun j => propext (same j)
  have ends := detour live
  have sep (x y : State G) (neq : ¬ Relabels (action G) y x)
      (h : d.reading x = d.reading y) (e : reaches x = reaches y)
      (diff : ChoiceTests.Apart (task d) y x) : separates d x y :=
    ⟨(oneProduct _ _ _).mpr neq,sameReport h,fun fits =>
      (pair.mp fits) (fun z hz => (congrFun e z).mpr hz),(ChoiceTests.pairIff _ _).mpr diff⟩
  have can := (fr.intrinsic {i} i).mpr (Finset.mem_singleton_self _)
  have again : enabled (run (d.home {i}) d.interfere) d.b d.a :=
    (show Live _ d.interfere from live_reverse live).1
  exact ⟨live,reports.symm,ends,can,off,before,after,
    sep _ _ a reports.symm ends ⟨none,⟨again,after⟩,fun p => before p.2⟩,
    sep _ _ b reports ends.symm ⟨some i,can,off i⟩⟩

end ContinuationChoice.Calls
