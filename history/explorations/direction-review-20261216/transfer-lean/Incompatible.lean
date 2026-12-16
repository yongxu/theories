import FiniteEvidence
import DisclosedEnds

/-!
# Finite refutations versus infinitely many incompatible continuations

With every persistent predicate available as a possible end, the exact
obstruction is a countably infinite family of pairwise incompatible
states above a common point. They need not be immediate alternatives.
-/
set_option autoImplicit false
namespace Incompatible

open Intrinsic Intrinsic.System EvidenceClosure FiniteEvidence

universe u
variable {S : Type u} {D : System S} {x : S} {U : S → Prop}

def Fan (D : System S) :=
  ∃ (x : S) (f : Nat → S), (∀ i, D.Reach x (f i)) ∧
    ∀ i j, i < j → ¬ D.Bounded (f i) (f j)

/-- Each continuation, however late, must be compatible with some
member of U. Equivalently U covers all elementary tests at x. -/
theorem dense : Covers D.Bounded U x ↔
    ∀ t, D.Reach x t → ∃ a, U a ∧ D.Bounded a t := by
  constructor
  · exact fun all t xt => all t ⟨t,xt,.refl _⟩
  · rintro all a ⟨t,xt,at'⟩
    obtain ⟨b,hb,u,bu,tu⟩ := all _ xt
    exact ⟨b,hb,u,bu,at'.trans tu⟩

private theorem beyond (f : Nat → S) (apart : ∀ i j, i < j → f i ≠ f j) (us : List S) :
    ∃ n, ∀ i, n ≤ i → f i ∉ us := by
  induction us with
  | nil => exact ⟨0,fun _ _ h => nomatch h⟩
  | cons a us ih =>
    obtain ⟨n,later⟩ := ih
    by_cases hit : ∃ j, f j = a
    · obtain ⟨j,rfl⟩ := hit
      refine ⟨max n (j+1),?_⟩
      intro i h m
      rcases List.mem_cons.mp m with eq | old
      · exact apart j i (Nat.le_trans (Nat.le_max_right _ _) h) eq.symm
      · exact later i (Nat.le_trans (Nat.le_max_left _ _) h) old
    · exact ⟨n,fun i h m => (List.mem_cons.mp m).elim
        (fun yes => hit ⟨i,yes⟩) (later i h)⟩

theorem obstruction (fan : Fan D) : ¬ FiniteCovers D.Bounded := by
  obtain ⟨x,f,after,split⟩ := fan
  intro finite
  let U := fun a => (∃ i, f i = a) ∨ ∀ i, ¬ D.Bounded a (f i)
  have cov : Covers D.Bounded U x := by
    apply dense.mpr
    intro t _
    by_cases meet : ∃ i, D.Bounded t (f i)
    · obtain ⟨i,s,ts,is⟩ := meet
      exact ⟨f i,.inl ⟨i,rfl⟩,s,is,ts⟩
    · exact ⟨t,.inr (fun i yes => meet ⟨i,yes⟩),t,.refl _,.refl _⟩
  obtain ⟨us,part,small⟩ := finite U x cov
  have apart : ∀ i j, i < j → f i ≠ f j :=
    fun i j lt eq => split i j lt ⟨f j,eq ▸ Reach.refl _,.refl _⟩
  obtain ⟨n,last⟩ := beyond f apart us
  obtain ⟨a,mem,meet⟩ := dense.mp small _ (after n)
  rcases part a mem with ⟨j,rfl⟩ | no
  · rcases Nat.lt_trichotomy j n with lt | eq | gt
    · exact split _ _ lt meet
    · exact last n (Nat.le_refl _) (eq ▸ mem)
    · obtain ⟨s,js,ns⟩ := meet
      exact split _ _ gt ⟨s,ns,js⟩
  · exact no n meet

/-- Produce a genuinely infinite sequence. Unbounded finite examples
would not by themselves give this conclusion. -/
private theorem build {A : Type u} (R : A → A → Prop)
    (next : ∀ xs : List A, ∃ a, ∀ b ∈ xs, R b a) :
    ∃ f : Nat → A, ∀ i j, i < j → R (f i) (f j) := by
  let pick (xs : List A) := Classical.choose (next xs)
  let history := Nat.rec (motive := fun _ => List A) [] (fun _ xs => pick xs :: xs)
  have prior : ∀ i j, i < j → pick (history i) ∈ history j := by
    intro i j
    induction j with
    | zero => exact fun h => (Nat.not_lt_zero _ h).elim
    | succ j ih =>
      intro h
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with lt | rfl
      · exact .tail _ (ih lt)
      · exact .head _
  exact ⟨fun i => pick (history i),fun i j h => Classical.choose_spec (next _) _ (prior i j h)⟩

theorem extract (bad : ¬ FiniteCovers D.Bounded) : Fan D := by
  apply Classical.byContradiction
  intro none
  apply bad
  intro U x cov
  apply Classical.byContradiction
  intro no
  let Pair := {p : S × S // U p.1 ∧ D.Reach p.1 p.2 ∧ D.Reach x p.2}
  let apart (p q : Pair) := ¬ D.Bounded p.val.2 q.val.2
  have fresh : ∀ xs : List Pair, ∃ a, ∀ b ∈ xs, apart b a := by
    intro xs
    have room : ∃ t, D.Reach x t ∧ ∀ b ∈ xs, ¬ D.Bounded b.val.1 t := by
      apply Classical.byContradiction
      intro full
      apply no
      refine ⟨xs.map (fun p => p.val.1),?_,dense.mpr ?_⟩
      · intro a mem
        obtain ⟨p,_,rfl⟩ := List.mem_map.mp mem
        exact p.property.1
      · intro t xt
        exact Classical.byContradiction fun miss =>
          full ⟨t,xt,fun b m bt => miss ⟨_,List.mem_map.mpr ⟨b,m,rfl⟩,bt⟩⟩
    obtain ⟨t,xt,away⟩ := room
    obtain ⟨v,uv,s,vs,ts⟩ := dense.mp cov t xt
    refine ⟨⟨(v,s),uv,vs,xt.trans ts⟩,?_⟩
    rintro b m ⟨u,bu,su⟩
    exact away b m ⟨u,b.property.2.1.trans bu,ts.trans su⟩
  obtain ⟨f,splits⟩ := build apart fresh
  exact none ⟨x,fun i => (f i).val.2,fun i => (f i).property.2.2,splits⟩

theorem fanIff : FiniteCovers D.Bounded ↔ ¬ Fan D :=
  ⟨fun ok bad => obstruction bad ok,fun no => Classical.byContradiction fun bad => no (extract bad)⟩

theorem recordsIff (D : System S) :
    (∀ E N, EveryFragment (Possibility.Persistent D) (DisclosedEnds.future D) E N →
      Fits (Possibility.Persistent D) (DisclosedEnds.future D) E N) ↔ ¬ Fan D :=
  (compactIff (DisclosedEnds.bare D)).trans fanIff

#print axioms dense
#print axioms obstruction
#print axioms extract
#print axioms fanIff
#print axioms recordsIff

end Incompatible
