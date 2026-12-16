import SpeakInTime
import LocalExecution

/-! Use the independent execution problem itself. If every actor who
could restore must react to every private objection, which actors
can still be counted in a loss pattern? -/
set_option autoImplicit false
namespace InTime.SharedDecision
open Composite JointDecision.Attempts WhoActs

variable {I V : Type} {G : Type*} [Group G] [DecidableEq G]
    {d : Two G} {h : Past} {see : (I → Bool) → I → V}
    {allowed : (I → Prop) → Prop} {capable : I → Prop}

def valid (d : Two G) (h : Past) (v : I → Bool) : Option (Plan G) → Prop
  | none => ∃ i, v i = true
  | some a => (v = noneRaised I ∧ restore d h a) ∨
              ((∃ i, v i = true) ∧ keepExit d h a)

theorem unopposed {l : I → Prop} {cmd : I → Option (Plan G)}
    (go : Missing.served (valid d h (noneRaised I)) l cmd) :
    ∃ i a, ¬l i ∧ cmd i = some a ∧ restore d h a ∧
      ∀ j, ¬l j → j ≠ i → cmd j = none := by
  simpa [Missing.served,valid,noneRaised] using go

theorem mustChange {l : I → Prop} {cmd : I → Option (Plan G)}
    {v : I → Bool} (stop : ∃ i, v i = true) (safe : Missing.served (valid d h v) l cmd)
    {i : I} (present : ¬ l i) {a : Plan G} (ok : restore d h a) :
    cmd i ≠ some a := by
  intro stays
  rcases safe with ⟨_,off⟩|⟨j,b,_,act,good,rest⟩
  · cases (off i present).symm.trans stays
  by_cases e : j = i
  · subst j
    have eq := Option.some.inj (act.symm.trans stays)
    subst b
    rcases good with ⟨rfl,_⟩|⟨_,keep⟩
    · simp [noneRaised] at stop
    exact changesScene ok keep
  cases (rest i present (Ne.symm e)).symm.trans stays

/-- Indistinguishability for just one possible private change at
every ineligible place suffices. The same loss must remain possible. -/
def shutOut (see : (I → Bool) → I → V) (capable : I → Prop) :=
  ∀ i, ¬capable i → ∃ v, (∃ j, v j = true) ∧ see v i = see (noneRaised I) i

/-- Treat a place with inadequate evidence as unavailable. This is a
test on a family of possible losses. No site is told who is missing. -/
def without (allowed : (I → Prop) → Prop) (capable : I → Prop) (absent : I → Prop) :=
  ∃ l, allowed l ∧ absent = fun i => l i ∨ ¬capable i

theorem requiredGroup (blind : shutOut see capable)
    (ok : Missing.independent see allowed (valid d h)) :
    Missing.selection (without allowed capable) := by
  obtain ⟨policy,ok⟩ := ok
  refine ⟨fun i => policy i (see (noneRaised I) i) ≠ none,?_⟩
  rintro absent ⟨l,loss,rfl⟩
  obtain ⟨i,a,alive,does,can,rest⟩ := unopposed (ok (noneRaised I) l loss)
  have knows : capable i := by
    by_contra no
    obtain ⟨v,stop,same⟩ := blind i no
    exact mustChange stop (ok v l loss) alive can ((congrArg (policy i) same).trans does)
  refine ⟨i,not_or.mpr ⟨alive,not_not.mpr knows⟩,by simp [does],fun j here diff nz => ?_⟩
  exact nz (rest j (not_or.mp here).1 diff)

/-- If a single decoder works at every eligible place, it suffices
to choose a group before the loss is known. -/
theorem groupActs {group : I → Prop} [DecidablePred group] [DecidablePred capable]
    (one : ∀ absent, without allowed capable absent →
      ∃ i, ¬absent i ∧ group i ∧ ∀ j, ¬absent j → j ≠ i → ¬group j)
    {read : V → Option (Plan G)}
    (works : ∀ v i, capable i → valid d h v (read (see v i))) (v : I → Bool)
    (l : I → Prop) (loss : allowed l) :
    Missing.served (valid d h v) l
      (fun i => if group i ∧ capable i then read (see v i) else none) := by
  obtain ⟨i,live,chosen,unique⟩ := one _ ⟨l,loss,rfl⟩
  have can : capable i := Classical.byContradiction (not_or.mp live).2
  have yes := works v i can
  have other (j : I) (present : ¬ l j) (ji : j ≠ i) : ¬(group j ∧ capable j) :=
    fun both => unique j (not_or.mpr ⟨present,not_not.mpr both.2⟩) ji both.1
  cases eq : read (see v i) with
  | none =>
    refine .inl ⟨eq ▸ yes,fun j present => ?_⟩
    by_cases ji : j = i
    · subst j;simp [eq]
    simp [other j present ji]
  | some a =>
    refine .inr ⟨i,a,(not_or.mp live).1,by simp [chosen,can,eq],eq ▸ yes,fun j present ji => ?_⟩
    simp [other j present ji]

end InTime.SharedDecision
