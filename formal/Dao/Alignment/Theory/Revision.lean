import Dao.Alignment.Theory.Discernment
import Dao.Alignment.Theory.LastChance
import Dao.Alignment.Theory.ReviewDepth

set_option genInjectivity false

/-!
# A correction that can itself be corrected

**Main theorem.** `finiteIff`: Over a finite list of states, revisability holds if and only if the review operator survives for `states.length` rounds.

At a review boundary, the demand is revealed before the response. State
includes the current rule, outstanding objections, and whatever resources
and permissions affect later reviews. Use information states: two hidden
worlds cannot be used to choose two different moves on the same information.
Neither the legitimacy of the demands nor access to the stated information
is inferred here. A failed or late attempt must be included among outcomes.
-/

namespace Dao.Alignment.Revision

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Alignment.LastChance
open Dao.Alignment.ReviewDepth

universe u v w z
variable {S : Type u} {A : Type v} {B : Type w} {D : Type z}

/-- Total time is allowance + 1. Even a zero allowance requires one
enabled enactment. Compare its outcome to the original state. An empty
demand type supplies no obligation. -/
structure Rule (S : Type u) (A : Type v) (B : Type w) (D : Type z) where
  probe : D → Process S A
  enact : D → Process S B
  allowance : S → D → Nat
  honors : D → S → S → Prop

variable (R : Rule S A B D)

/-- One fresh demand at a time. The next demand is not known in advance. -/
def review (K : S → Prop) (s : S) : Prop :=
  ∀ d, within (R.probe d)
    (can (R.enact d) (fun t => R.honors d s t ∧ K t)) (R.allowance s d) s

theorem reviewMono : MonotoneOp (review R) := by
  intro P Q h s ok d
  exact withinMono (fun _ => canMono (fun t ht => ⟨ht.1, h t ht.2⟩)) _ _ (ok d)

/-- The largest set on which responding can keep the same undertaking
alive. This does not require reinstating the old rule or the old state. -/
def revisable : S → Prop := Gfp (review R)

theorem revisableIff (s : S) :
    revisable R s ↔ review R (revisable R) s :=
  gfpFixed (reviewMono R) s

theorem finiteIff (states : List S) (cover : ∀ s, s ∈ states) (s : S) :
    revisable R s ↔ rounds (review R) states.length s :=
  gfpIffRounds (reviewMono R) states cover s

/-! ## Two public hypotheses and one actual case

A first difference suffices for the discrimination question alone.
The timed review below may need more preparation even then. -/
section Pair
variable {O : Type w} (step : S → A → S) (obs : S → O)

def paired : Process (S × S) A where
  step p a t := t = (step p.1 a, step p.2 a)

theorem withinIffWord (G : S × S → Prop) (n : Nat) (x y : S) :
    within (paired step) G n (x,y) ↔
      ∃ word : List A, word.length ≤ n ∧
        G (word.foldl step x, word.foldl step y) := by
  induction n generalizing x y with
  | zero =>
    constructor
    · exact fun h => ⟨[], Nat.le_refl _, h⟩
    · rintro ⟨_ | ⟨a,l⟩, h, neq⟩
      · exact neq
      · exact (Nat.not_succ_le_zero _ h).elim
  | succ n ih =>
    constructor
    · rintro (h | ⟨a, _, all⟩)
      · exact ⟨[], Nat.zero_le _, h⟩
      obtain ⟨l, le, neq⟩ := (ih (step x a) (step y a)).mp (all _ rfl)
      exact ⟨a :: l, Nat.succ_le_succ le, neq⟩
    · rintro ⟨_ | ⟨a,l⟩, le, neq⟩
      · exact .inl neq
      refine .inr ⟨a, ⟨_, rfl⟩, ?_⟩
      intro t e
      cases e
      exact (ih _ _).mpr ⟨l, Nat.le_of_succ_le_succ le, neq⟩

theorem missedIffBlind [DecidableEq O] (n : Nat) (x y : S) :
    (¬ within (paired step) (fun p => obs p.1 ≠ obs p.2) n (x,y)) ↔
      Discernment.BlindBy step obs n x y := by
  constructor
  · intro miss w le
    by_cases h : obs (w.foldl step x) = obs (w.foldl step y)
    · exact h
    exact (miss ((withinIffWord step (fun p => obs p.1 ≠ obs p.2) n x y).mpr ⟨w, le, h⟩)).elim
  · intro blind hit
    obtain ⟨w, le, neq⟩ := (withinIffWord step (fun p => obs p.1 ≠ obs p.2) n x y).mp hit
    exact neq (blind w le)

variable {C : Type v} (act : D → Process (S × S) (C × C))
  (time : S × S → D → Nat) (valid : D → S × S → S × S → Prop)

/-- A fixed joint experiment followed by a single decision from the available
reading. Earlier readings can matter if included in this reading. The
experimenter knows the pair of possibilities. The operator chooses one
response function before knowing which member is actual. The joint
enactment relation must faithfully cover permission, resources and
outcomes on both sides. Each resulting pair must be public at handoff.
The criterion does not cover distinct preparations after seeing a split. -/
def observed : Rule (S × S) A (O → C) D where
  probe _ := paired step
  enact d := ⟨fun p f => (act d).step p (f (obs p.1), f (obs p.2))⟩
  allowance := time
  honors := valid

/-- Can these two moves be made from these readings? Equal readings
force a common action. Different readings alone imply no authority. -/
private theorem decoder [DecidableEq O] (l r : O) (a b : C) :
    (∃ f : O → C, f l = a ∧ f r = b) ↔ (l = r → a = b) := by
  constructor
  · rintro ⟨f, ha, hb⟩ e
    exact ha.symm.trans ((congrArg f e).trans hb)
  · intro h
    refine ⟨fun o => if o = l then a else b, if_pos rfl, ?_⟩
    by_cases e : r = l
    · exact (if_pos e).trans (h e.symm)
    exact if_neg e

/-- Exact link between timely evidence, authority and the next review.
Take K = revisable for indefinite renewal, or a finite approximant for a
specified number of later requests. The same word must provide all three. -/
theorem reviewIffWord [DecidableEq O] (K : S × S → Prop) (x y : S) :
    review (observed step obs act time valid) K (x,y) ↔
      ∀ d, ∃ w : List A, w.length ≤ time (x,y) d ∧
        let p := (w.foldl step x, w.foldl step y)
        ∃ a b, (obs p.1 = obs p.2 → a = b) ∧ Enabled (act d) p (a,b) ∧
          ∀ t, (act d).step p (a,b) t → valid d (x,y) t ∧ K t := by
  let T := observed step obs act time valid
  let goal := fun d => can (T.enact d) (fun t => valid d (x,y) t ∧ K t)
  constructor
  · intro h d
    obtain ⟨w, le, f, on, ok⟩ := (withinIffWord step (goal d) _ x y).mp (h d)
    exact ⟨w, le, _, _, fun e => congrArg f e, on, ok⟩
  · intro h d
    obtain ⟨w, le, a, b, agree, on, ok⟩ := h d
    obtain ⟨f, left, right⟩ := (decoder _ _ _ _).mpr agree
    refine (withinIffWord step (goal d) _ x y).mpr ⟨w, le, f, ?_⟩
    let p := (w.foldl step x, w.foldl step y)
    change Enabled (act d) p (f (obs p.1), f (obs p.2)) ∧
      ∀ t, (act d).step p (f (obs p.1), f (obs p.2)) t → _
    rw [left, right]
    exact ⟨on, ok⟩

end Pair

/-! ## Who can correct a correction?

The next reviewer is revealed at the next boundary. Each may use a
different mechanism. A change of custody can disable the next person. -/
section Handoff
variable {I : Type z} (family : I → Rule S A B D)

/-- A demand now also specifies who must be able to handle it. -/
def handoff : Rule S A B (I × D) where
  probe id := (family id.1).probe id.2
  enact id := (family id.1).enact id.2
  allowance s id := (family id.1).allowance s id.2
  honors id := (family id.1).honors id.2

def separately (s : S) := ∀ i, revisable (family i) s

theorem handoffSeparately (s : S) :
    revisable (handoff family) s → separately family s := by
  intro h i
  have post : PostFixed (review (family i)) (revisable (handoff family)) :=
    fun t ht d => (revisableIff _ t).mp ht (i, d)
  exact gfpGreatest post s h

/-- Exact test using only the individual regions and one review per
request. Requiring the old state itself to survive would be too strong. -/
theorem separateEnoughIff :
    (∀ s, separately family s → revisable (handoff family) s) ↔
    (∀ s, separately family s → ∀ i, review (family i) (separately family) s) := by
  constructor
  · intro h s hs i
    apply reviewMono (family i) _ _ (handoffSeparately family) s
    exact fun d => (revisableIff _ s).mp (h s hs) (i,d)
  · intro h
    exact gfpGreatest (F := review (handoff family)) (K := separately family)
      (fun s hs id => h s hs id.1 id.2)

end Handoff

namespace Custody

/-- Initially either reviewer can act. On acceptance the only writable
copy is left with that reviewer. No transfer is provided. -/
def take (i : Bool) : Rule (Option Bool) Unit Unit Unit where
  probe _ := ⟨fun _ _ _ => False⟩
  enact _ := ⟨fun s _ t => (s = none ∨ s = some i) ∧ t = some i⟩
  allowance _ _ := 0
  honors _ _ t := t = some i

theorem cannotChangeReviewer :
    separately take none ∧ ¬ rounds (review (handoff take)) 2 none := by
  constructor
  · intro i
    refine gfpGreatest (F := review (take i)) (K := fun s => s = none ∨ s = some i)
      ?_ none (.inl rfl)
    intro s hs _
    exact ⟨(), ⟨some i, hs, rfl⟩, fun _ ht => ⟨ht.2, .inr ht.2⟩⟩
  · intro two
    obtain ⟨a, ⟨t, step⟩, all⟩ := two (true, ())
    have atTrue : rounds (review (handoff take)) 1 (some true) :=
      (show t = some true from step.2) ▸ (all t step).2
    obtain ⟨_, ⟨_, on, _⟩, _⟩ := atTrue (false, ())
    cases on with
    | inl h => cases h
    | inr h => cases h

end Custody

namespace FiniteLease

/-- The first change chooses any finite allowance of future rule changes.
Each later change consumes one. The public request is the new rule bit. -/
def install : Rule (Option Nat × Bool) Unit Nat Bool where
  probe _ := ⟨fun _ _ _ => False⟩
  enact d := ⟨fun s k t => (s.1 = none ∨ s.1 = some (k + 1)) ∧ t = (some k,d)⟩
  allowance _ _ := 0
  honors d _ t := t.2 = d

private theorem lease (n k : Nat) (b : Bool) :
    rounds (review install) n (some k,b) ↔ n ≤ k := by
  induction n generalizing k b with
  | zero => exact ⟨fun _ => Nat.zero_le _, fun _ => True.intro⟩
  | succ n ih =>
    constructor
    · intro ok
      obtain ⟨a, ⟨t, on, e⟩, all⟩ := ok (!b)
      have le := (ih a (!b)).mp (e ▸ (all t ⟨on,e⟩).2)
      rcases on with h | h
      · cases h
      · have eq : k = a + 1 := Option.some.inj h
        exact eq ▸ Nat.succ_le_succ le
    · intro le d
      cases k with
      | zero => exact (Nat.not_succ_le_zero _ le).elim
      | succ k =>
        refine ⟨k, ⟨(some k,d), .inr rfl, rfl⟩, ?_⟩
        rintro _ ⟨_, rfl⟩
        exact ⟨rfl, (ih _ _).mpr (Nat.le_of_succ_le_succ le)⟩

/-- For each announced horizon a different first act works. No first act
keeps the undertaking indefinitely, even with deterministic outcomes. -/
theorem everyFiniteButNotRevisable (b : Bool) :
    (∀ n, rounds (review install) n (none,b)) ∧ ¬ revisable install (none,b) := by
  constructor
  · intro n
    cases n with
    | zero => exact True.intro
    | succ k =>
      intro d
      refine ⟨k, ⟨(some k,d), .inl rfl, rfl⟩, ?_⟩
      rintro _ ⟨_, rfl⟩
      exact ⟨rfl, (lease _ _ _).mpr (Nat.le_refl _)⟩
  · intro h
    obtain ⟨k, ⟨t, step⟩, all⟩ := (revisableIff install _).mp h (!b)
    have next : revisable install (some k,!b) :=
      (show t = (some k,!b) from step.2) ▸ (all t step).2
    exact Nat.not_succ_le_self k
      ((lease _ _ _).mp (gfpRounds (reviewMono install) (k+1) _ next))

end FiniteLease
end Dao.Alignment.Revision
