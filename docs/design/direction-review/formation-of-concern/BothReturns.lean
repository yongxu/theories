import Reordered

set_option autoImplicit false
namespace Concern.Reaction.OldUse

universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life : Nat} {h h' : Memory S} {r s t : Round edge x y}
  {rs : List (Round edge x y)}

/-- Counterfactual change in access: keep the flights, delay, and local
    writing mechanism. Give each probe its own mark before competition.
    A contact is no longer lost when its side failed to survive. -/
inductive BothWrite (o : S) (life : Nat) :
    List (Round edge x y) → Memory S → Memory S → Prop where
  | nil (h : Memory S) : BothWrite o life [] h h
  | cons {r : Round edge x y} {rs : List (Round edge x y)} {h a b last : Memory S} :
      Write o life r.first h a → Write o life r.second a b →
      BothWrite o life rs b last → BothWrite o life (r::rs) h last

theorem both_feasible (o : S) (life : Nat) (rs : List (Round edge x y)) (h : Memory S) :
    ∃ last, BothWrite o life rs h last := by
  induction rs generalizing h with
  | nil => exact ⟨h,.nil _⟩
  | cons r _ ih =>
    have can : ∀ {i : S} (t : Trip edge i) (s : Memory S), ∃ v, Write o life t s v :=
      fun _ _ => ⟨_,(writes_iff ..).2 rfl⟩
    obtain ⟨a,first⟩ := can r.first h
    obtain ⟨b,second⟩ := can r.second a
    exact (ih b).elim fun last tail => ⟨last,.cons first second tail⟩

theorem separate_totals (ne : x ≠ y) (done : BothWrite o life rs h h') :
    diff (read x y h') =
      diff (read x y h) + returns o life rs - returns o life (rs.map flipRound) := by
  induction done with
  | nil => simp [returns]
  | @cons r rs h a b last left right _ ih =>
    rw [ih,write_second (r := r) ne right,write_first (r := r) ne left]
    simp only [returns,List.map_cons,flipRound]
    split <;> split <;> omega

theorem same_totals {p q : List (Round edge x y)} (perm : p.Perm q) :
    returns o life p = returns o life q := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp only [returns,ih]
  | swap => simp only [returns]; omega
  | trans _ _ ih jh => exact ih.trans jh

/-- The entire action-relevant contrast is invariant, not merely its sign. -/
theorem order_irrelevant {p q : List (Round edge x y)} {u v : Memory S}
    (ne : x ≠ y) (perm : p.Perm q) (a : BothWrite o life p h u)
    (b : BothWrite o life q h v) :
    diff (read x y u) = diff (read x y v) := by
  rw [separate_totals ne a,separate_totals ne b,same_totals perm,same_totals (perm.map flipRound)]

/-- Same three rounds as in reordered. Suppression of losing traces, not
    unequal exposure or delay, is what the two protocols disagree on. -/
theorem control_flat (ne : x ≠ y) (one : FirstOnly o life r) (two : SecondOnly o life s)
    (pair : timely o life t.first ∧ timely o life t.second)
    (done : BothWrite o life [r,s,t] [] h) : diff (read x y h) = 0 := by
  have lost : ¬ timely o life s.first := fun a => two.2 a.1
  have other : ¬ timely o life r.second := fun a => one.2 a.1
  rw [separate_totals ne done]
  have init : diff (read x y []) = 0 := rfl
  simp [init,returns,flipRound,one.1,two.1,pair.1,pair.2,lost,other]

end Concern.Reaction.OldUse
