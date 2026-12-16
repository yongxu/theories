import Sharing

/-!
No one sees a whole conflict. A message can support several alternatives
at once. Requiring one choice from each sender loses even with arbitrarily
many possible names. Compare to unconstrained communication in the text.
-/
set_option autoImplicit false
namespace JointDecision
universe u v w z

def single {I : Type u} {H : Type v} {M : Type w}
    (see : I → H → M) (issue : H → Prop) (K : Type z) :=
  ∃ vote : I → M → Option K,
    ∀ h, (∃ k, ∀ i, vote i (see i h) = some k) ↔ issue h

/-- A shared observation forces the same single name as the reference
case. Different observers may witness different links. -/
theorem commonName {I : Type u} {H : Type v} {M : Type w}
    {see : I → H → M} {issue : H → Prop} {base : H} (yes : issue base)
    (link : ∀ h, issue h → ∃ i, see i h = see i base) {K : Type z}
    (ok : single see issue K) : implementsAll see issue := by
  obtain ⟨vote, exact'⟩ := ok
  obtain ⟨name, all⟩ := (exact' base).mpr yes
  refine ⟨fun i m => vote i m = some name, fun h _ =>
    ⟨fun votes => (exact' h).mp ⟨name,votes⟩, fun hit => ?_⟩⟩
  obtain ⟨k,signed⟩ := (exact' h).mpr hit
  obtain ⟨i,eq⟩ := link h hit
  have same := signed i
  rw [eq,all] at same
  cases Option.some.inj same
  exact signed

namespace Overlap
variable {I : Type u}

def own (i e : Job I) := e = i

theorem noSolo [Nonempty I] : ¬ implementsOne (read (@own I)) risk := by
  obtain ⟨j⟩ := ‹Nonempty I›
  rw [anyIff]
  intro rule
  obtain ⟨i,know⟩ := rule _ (pair j).property
  let q := fun e => own i e ∧ (pair j).val e
  have same : read own i q = read own i (pair j).val := by
    funext e
    exact propext ⟨fun h => h.2,fun h => ⟨h.1,h⟩⟩
  obtain ⟨k, left, right⟩ := know q same
  have no : (none : Job I) = some k := (show none = i from left.1).trans
    (show some k = i from right.1).symm
  cases no

theorem ownSize (K : Type v) :
    coordinated (read (@own I)) risk K ↔ ∃ f : I → K, Function.Injective f := by
  constructor
  · rw [reasonsIff]
    rintro ⟨name, separates⟩
    refine ⟨fun i => name (pair i), ?_⟩
    intro i j same
    have safe : ¬ risk (@middle I) := by rintro ⟨_,_,h⟩; cases h
    obtain ⟨a, excludes⟩ := separates middle safe (name (pair j))
    have tells (b : I) (assigned : name (pair b) = name (pair j)) : a = some b := by
      apply Classical.byContradiction
      intro diff
      apply excludes (pair b) assigned
      funext e
      exact propext ⟨fun h => ⟨h.1,h.2.resolve_right (fun eq =>
        diff ((show e = a from h.1).symm.trans eq))⟩, fun h => ⟨h.1,.inl h.2⟩⟩
    exact Option.some.inj ((tells i same).symm.trans (tells j rfl))
  · rintro ⟨f,inj⟩
    refine ⟨fun a m k => ∃ i, f i = k ∧ (a = none ∨ a = some i → m a), fun r => ⟨?_,?_⟩⟩
    · rintro ⟨k, all⟩
      obtain ⟨i, eq, mid⟩ := all none
      obtain ⟨j, eq', edge⟩ := all (some i)
      cases inj (eq.trans eq'.symm)
      exact ⟨_, (mid (.inl rfl)).2, (edge (.inr rfl)).2⟩
    · rintro ⟨i,x,y⟩
      refine ⟨f i, fun a => ⟨i,rfl,?_⟩⟩
      rintro (rfl | rfl)
      · exact ⟨rfl,x⟩
      · exact ⟨rfl,y⟩

theorem noSingle {i j : I} (ne : i ≠ j) (K : Type v) :
    ¬ single (read (@own I)) risk K := by
  intro yes
  have link : ∀ r : Job I → Prop, risk r → ∃ a, read own a r = read own a (pair i).val := by
    rintro r ⟨_,mid,_⟩
    refine ⟨none,?_⟩
    funext e
    apply propext
    constructor
    · rintro ⟨(h : e = none),_⟩
      exact ⟨h,.inl h⟩
    · rintro ⟨(h : e = none),_⟩
      exact ⟨h,h.symm ▸ mid⟩
  have one := commonName (pair i).property link yes
  rw [← oneReason, ownSize] at one
  obtain ⟨f,inj⟩ := one
  exact ne (inj (show f i = f j from rfl))

open Sharing.Two in
theorem twoValues {i j : I} (ne : i ≠ j) (K : Type v) :
    let loss' := Sharing.demand process source (@use I)
    ¬ implementsOne (read own) loss' ∧ ¬ single (read own) loss' K ∧
      (coordinated (read own) loss' K ↔ ∃ f : I → K, Function.Injective f) := by
  letI : Nonempty I := ⟨i⟩
  rw [obstruction]
  exact ⟨noSolo,noSingle ne K,ownSize K⟩

end Overlap
end JointDecision
