import ProbeBank

/-!
# When can every choice history be checked with finite experiments?

A finite test can force a substitute for a particular product. With
only one output per option, the test forces its entire use profile.
One such test is stronger than a separate test against each rival.
-/
set_option autoImplicit false
namespace IsolatingRun

open Intrinsic.Formation DiagramEvidence ContinuationChoice ChoiceTests EvidenceClosure
universe u v
variable {S : Type u} {P : S → Type u} {V : Type u} {H : Type v}
  {R : Law P V} {X : H → V → Prop} {U : H → Prop} {x : H}

def Single (X : H → V → Prop) :=
  ∀ a v w, X a v → X a w → v = w

/-- One member works for *all* the diagrams, including those
sharing the source. Even the full family of outcomes can be infinite. -/
theorem collective (unique : Single X) (live : ∃ v, X x v) :
    Covers (usable R X) U x ↔ ∃ a, U a ∧ TransferOn R X x a := by
  constructor
  · intro cov
    obtain ⟨v,h⟩ := live
    obtain ⟨a,m,sub⟩ := (menuCover R X U x).mp cov v h
    refine ⟨a,m,(transferOn_iff_relabels _ _ _ _).mpr ?_⟩
    intro w hw
    exact (unique _ _ _ h hw) ▸ sub
  · rintro ⟨a,m,sub⟩ D h
    exact ⟨a,m,sub _ _ D.wf h⟩

def FiniteAt (R : Law P V) (X : H → V → Prop) (x : H) :=
  ∃ t, part R X x t ∧ ∀ y, part R X y t → TransferOn R X x y

theorem unit (R : Law P V) (live : ∃ v, X x v) : ∃ t, part R X x t :=
  ⟨⟨_,openUnit P,openUnit_wf P,openUnit_covered⟩,(mayUse_openUnit_iff _ _).mpr live⟩

def FiniteFor (R : Law P V) (X : H → V → Prop) (x : H) (v : V) :=
  ∃ t, part R X x t ∧ ∀ y, part R X y t → supplies R X y v

/-- No local finiteness, determinacy or topology assumption. The
successful value of x in the finite experiment need not be v itself. -/
theorem products :
    (∀ K, Accounts (usable R X) K → Accounts (part R X) K) ↔
      ∀ x v, X x v → FiniteFor R X x v := by
  rw [allRows]
  constructor
  · intro send x v live
    let A := fun y => ¬ supplies R X y v
    apply Classical.byContradiction
    intro no
    have cov : Covers (part R X) A x := by
      intro t good
      exact Classical.byContradiction fun miss =>
        no ⟨t,good,fun y yes => Classical.byContradiction fun bad => miss ⟨y,bad,yes⟩⟩
    obtain ⟨t,hit⟩ := unit R (x := x) (X := X) ⟨v,live⟩
    obtain ⟨a,m,_⟩ := cov _ hit
    obtain ⟨y,out,sub⟩ := send A ⟨a,m⟩ x (partIff.mp cov) v live
    exact out sub
  · intro all U _ x cov v p
    obtain ⟨t,ok,full⟩ := all x v p
    obtain ⟨a,u,yes⟩ := partIff.mpr cov t ok
    exact ⟨a,u,full a yes⟩

theorem exactIff (unique : Single X) :
    (∀ K, Accounts (usable R X) K → Accounts (part R X) K) ↔
      ∀ x, (∃ v, X x v) → FiniteAt R X x := by
  rw [products]
  constructor
  · rintro all x ⟨v,p⟩
    obtain ⟨t,m,h⟩ := all x v p
    refine ⟨t,m,fun y yes => (transferOn_iff_relabels _ _ _ _).mpr ?_⟩
    intro w q
    exact (unique _ _ _ p q) ▸ h y yes
  · intro all x v p
    obtain ⟨t,m,h⟩ := all x ⟨v,p⟩
    exact ⟨t,m,fun y yes => (transferOn_iff_relabels _ _ _ _).mp (h y yes) _ p⟩

theorem formed (R : Law P V) (determinate : Determinate R) :
    Single (Builds R) :=
  fun _ _ _ v w => builds_unique determinate v w

#print axioms collective
#print axioms unit
#print axioms products
#print axioms exactIff
#print axioms formed

end IsolatingRun
