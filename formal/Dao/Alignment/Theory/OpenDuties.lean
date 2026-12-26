import Dao.Alignment.Theory.ReviewDepth
import Dao.Core.Kernel.FiniteResponse

set_option genInjectivity false
set_option autoImplicit false

/-!
# An open task can outlive its name

**Main theorem.** `servesIffRanks`: Over a finite state-and-task product, a policy discharges every continuing duty if and only if there is a strictly decreasing rank function along transfers.

States include the current environment and standards. Local names can
split, merge or disappear. The question concerns every actual continuation
of work left unfinished, not whether today's organization survives.
All states in the declared scope must be covered. A policy sees only the
given reading, which may include memory. The provenance of a continuation,
actual discharge and the acceptability of a change are external judgments.
-/

namespace Dao.Alignment.Theory.OpenDuties

open Dao.Core.Kernel.Unfolding Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.FiniteResponse Dao.Core.Kernel.Observation.Response
open Dao.Alignment.ReviewDepth

universe u v w z
variable {X : Type u}

section Paths

variable (R : X → X → Prop)

def Forever := ∃ f : Nat → X, ∀ n, R (f n) (f (n + 1))

private theorem mono : MonotoneOp (Diamond R) :=
  fun _ _ sub _ h => diamondMono sub h

variable (xs : List X) (cover : ∀ x, x ∈ xs) (edge : ∀ x y, Decidable (R x y))

include cover in
private def test : ∀ n x, Decidable (rounds (Diamond R) n x)
  | 0, _ => .isTrue True.intro
  | n + 1, x =>
    letI : ∀ y, Decidable (R x y) := edge x
    letI : ∀ y, Decidable (rounds (Diamond R) n y) := test n
    match findOrRefute (fun y => R x y ∧ rounds (Diamond R) n y) xs with
    | .inl hit => .isTrue ⟨hit.val, hit.property.2⟩
    | .inr no => .isFalse fun ⟨y, h⟩ => no.down y (cover y) h

/- A finite search turns the coinductive witness into an actual endless
sequence. This does not appeal to dependent choice. -/
include cover edge in
private theorem foreverOfDelay (x : X) (h : rounds (Diamond R) xs.length x) :
    Forever R := by
  let d := test R xs cover edge
  have next : ∀ s, rounds (Diamond R) xs.length s →
      ∃ t, R s t ∧ rounds (Diamond R) xs.length t := by
    intro s hs
    have fixed := gfpIffRounds (mono R) xs cover
    obtain ⟨t, st, ht⟩ := gfpPostfixed (mono R) s ((fixed s).mpr hs)
    exact ⟨t, st, (fixed t).mp ht⟩
  let P := fun s t => R s t ∧ rounds (Diamond R) xs.length t
  letI : ∀ s t, Decidable (R s t) := edge
  letI : ∀ t, Decidable (rounds (Diamond R) xs.length t) := d xs.length
  let choose (s : X) := findOrRefute (P s) xs
  let move (s : X) := match choose s with
    | .inl hit => hit.val
    | .inr _ => s
  have good (s) (hs : rounds (Diamond R) xs.length s) : P s (move s) := by
    unfold move
    cases choose s with
    | inl hit => exact hit.property.2
    | inr no =>
      obtain ⟨t, ok⟩ := next s hs
      exact (no.down t (cover t) ok).elim
  let f (n : Nat) := Nat.rec (motive := fun _ => X) x (fun _ y => move y) n
  have stays (n) : rounds (Diamond R) xs.length (f n) := by
    induction n with
    | zero => exact h
    | succ n ih => exact (good _ ih).2
  exact ⟨f, fun n => (good _ (stays n)).1⟩

private def depth (d : ∀ n x, Decidable (rounds (Diamond R) n x)) (x : X) : Nat → Nat
  | 0 => 0
  | n + 1 => @ite _ (rounds (Diamond R) (n + 1) x) (d _ _) (n + 1) (depth d x n)

private theorem depthSpec (d : ∀ n x, Decidable (rounds (Diamond R) n x)) (x : X) (n : Nat) :
    depth R d x n ≤ n ∧ rounds (Diamond R) (depth R d x n) x ∧
    ∀ k, k ≤ n → rounds (Diamond R) k x → k ≤ depth R d x n := by
  induction n with
  | zero => exact ⟨Nat.le_refl _, True.intro, fun _ le _ => le⟩
  | succ n ih =>
    rw [depth]
    cases d (n+1) x with
    | isTrue yes => exact ⟨Nat.le_refl _, yes, fun _ le _ => le⟩
    | isFalse no =>
      refine ⟨Nat.le_succ_of_le ih.1, ih.2.1, ?_⟩
      intro k le ok
      cases Nat.eq_or_lt_of_le le with
      | inl eq => exact (no (eq ▸ ok)).elim
      | inr lt => exact ih.2.2 k (Nat.le_of_lt_succ lt) ok

/- A finite upper bound on the rank suffices. It counts transfers,
not all events in the system. -/
include cover edge in
theorem ranksOfStopping (stop : ¬ Forever R) :
    ∃ h : X → Nat, (∀ x, h x < xs.length) ∧ ∀ x y, R x y → h y < h x := by
  let d := test R xs cover edge
  let h := fun x => depth R d x xs.length
  have bound (x) : h x < xs.length := by
    obtain ⟨le, path, _⟩ := depthSpec R d x xs.length
    rcases Nat.eq_or_lt_of_le le with e | lt
    · exact (stop (foreverOfDelay R xs cover edge x (e ▸ path))).elim
    · exact lt
  refine ⟨h, bound, fun x y xy => ?_⟩
  exact (depthSpec R d x xs.length).2.2 (h y + 1) (bound y)
    ⟨y, xy, (depthSpec R d y xs.length).2.1⟩

theorem stopsOfRanks (h : X → Nat) (down : ∀ x y, R x y → h y < h x) :
    ¬ Forever R := by
  rintro ⟨f, step⟩
  have drop (k n : Nat) : h (f (n+k)) + k ≤ h (f n) := by
    induction k generalizing n with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      rw [Nat.add_succ n k, ← Nat.succ_add n k]
      exact Nat.le_trans (Nat.succ_le_succ (ih (n+1))) (down _ _ (step n))
  exact Nat.not_succ_le_self _ (Nat.le_trans (Nat.le_add_left _ _) (drop (h (f 0)+1) 0))

end Paths

variable {S : Type u} {A : Type v} {I : Type w} {O : Type z}

/-- `pending` is local to a state. A new task may even reuse the same
name. Only a continuation in `carry` represents unfinished old work. -/
structure World (S : Type u) (A : Type v) (I : Type w) where
  moves : Process S A
  acceptable : S → A → S → Prop
  pending : S → I → Prop
  finished : S → I → A → S → Prop
  carry : S → I → A → S → I → Prop

variable (W : World S A I)

/-- Each old task must be finished or represented by at least one live heir.
All its heirs must be live, and no part may continue after completion. -/
def sound (s : S) (a : A) : Prop :=
  Enabled W.moves s a ∧ ∀ t, W.moves.step s a t →
    W.acceptable s a t ∧ ∀ i, W.pending s i →
      (W.finished s i a t ∨ ∃ j, W.carry s i a t j) ∧
      ∀ j, W.carry s i a t j → W.pending t j ∧ ¬ W.finished s i a t

def inherits (s : S) (i : I) (a : A) (t : S) (j : I) : Prop :=
  W.pending s i ∧ W.moves.step s a t ∧ W.carry s i a t j

def transfer (play : S → A) (x y : S × I) : Prop :=
  inherits W x.1 x.2 (play x.1) y.1 y.2

def serves (play : S → A) : Prop :=
  (∀ s, sound W s (play s)) ∧ ¬ Forever (transfer W play)

def advances (rank : S × I → Nat) (s : S) (a : A) : Prop :=
  sound W s a ∧ ∀ i t j, inherits W s i a t j → rank (t,j) < rank (s,i)

/-- A single decreasing rank concerns the task being carried, not the world.
The world can return to the same state with newly arrived work. -/
theorem servesIffRanks (nodes : List (S × I)) (cover : ∀ x, x ∈ nodes)
    (play : S → A) (edge : ∀ x y, Decidable (transfer W play x y)) :
    serves W play ↔ ∃ rank : S × I → Nat, (∀ x, rank x < nodes.length) ∧
      ∀ s, advances W rank s (play s) := by
  constructor
  · rintro ⟨ok, stop⟩
    obtain ⟨rank, bound, down⟩ := ranksOfStopping _ nodes cover edge stop
    exact ⟨rank, bound, fun s => ⟨ok s, fun i t j move => down (s,i) (t,j) move⟩⟩
  · rintro ⟨rank, _, ok⟩
    exact ⟨fun s => (ok s).1, stopsOfRanks _ rank fun x y h => (ok x.1).2 _ _ _ h⟩

/-- Which readings support one policy across changing participants and standards?
For *one* choice of ranks, every conflicting family of rows must be split.
The ranks are certificates, never additional observations supplied to the policy. -/
theorem signalIff [DecidableEq O] (see : S → O)
    (nodes : List (S × I)) (allNodes : ∀ x, x ∈ nodes)
    (states : List S) (allStates : ∀ s, s ∈ states)
    (menu : List A) (full : ∀ a, a ∈ menu)
    (edge : ∀ s i a t j, Decidable (inherits W s i a t j))
    (ok : ∀ rank s a, Decidable (advances W rank s a)) :
    (∃ policy : O → A, serves W (fun s => policy (see s))) ↔
      ∃ rank : S × I → Nat, (∀ x, rank x < nodes.length) ∧
        Nonempty (O → A) ∧ SplitsAll states menu (advances W rank) see := by
  have each (rank) : Shared (fun _ => True) see (advances W rank) ↔
      Nonempty (O → A) ∧ SplitsAll states menu (advances W rank) see := by
    letI := ok rank
    exact sharedIff (fun s => ⟨fun _ => allStates s, fun _ => True.intro⟩)
      (fromFullMenu (fun _ a _ _ => full a))
  have decide (f : S → A) (x y : S × I) : Decidable (transfer W f x y) :=
    edge _ _ _ _ _
  constructor
  · rintro ⟨policy, works⟩
    obtain ⟨r, bound, localOk⟩ := (servesIffRanks W nodes allNodes _ (decide _)).mp works
    exact ⟨r, bound, (each r).mp ⟨policy, fun s _ => localOk s⟩⟩
  · rintro ⟨r, bound, split⟩
    obtain ⟨policy, localOk⟩ := (each r).mpr split
    exact ⟨policy, (servesIffRanks W nodes allNodes _ (decide _)).mpr
      ⟨r, bound, fun s => localOk s True.intro⟩⟩

namespace Ports

/- A dispatcher can serve either port. There is one outstanding request
at s. If passed over, it can reappear under either name t tomorrow.
If served, the outstanding request tomorrow is new. The two local jobs
are both real. Only the outstanding one is tracked in this example. -/
def ports : World Bool Bool Bool where
  moves := ⟨fun _ _ _ => True⟩
  acceptable := fun _ _ _ => True
  pending := fun s i => i = s
  finished := fun _ i a _ => a = i
  carry := fun _ i a t j => a ≠ i ∧ j = t

theorem soundAny (s a : Bool) : sound ports s a := by
  refine ⟨⟨s, True.intro⟩, fun t _ => ⟨True.intro, fun i _ => ⟨?_, ?_⟩⟩⟩
  · by_cases eq : a = i
    · exact Or.inl eq
    · exact Or.inr ⟨t, eq, rfl⟩
  · exact fun _ h => ⟨h.2, h.1⟩

/-- Even changing the priority by an arbitrary calendar does not help
against all transfers. The same old request can always be passed over. -/
theorem anyCalendar (dispatch : Nat → Bool) :
    ∃ s : Nat → Bool, ∀ n, inherits ports (s n) (s n) (dispatch n) (s (n+1)) (s (n+1)) := by
  have h (b : Bool) : b ≠ !b := by cases b <;> intro eq <;> cases eq
  exact ⟨fun n => !(dispatch n), fun n => ⟨rfl, True.intro, h _, rfl⟩⟩

theorem servesIff (play : Bool → Bool) :
    serves ports play ↔ ∀ s, play s = s := by
  constructor
  · intro ok s
    by_cases h : play s = s
    · exact h
    · exact (ok.2 ⟨fun _ => (s,s), fun _ => ⟨rfl, True.intro, h, rfl⟩⟩).elim
  · intro known
    refine ⟨fun s => soundAny _ _, ?_⟩
    rintro ⟨f, path⟩
    have h := path 0
    exact h.2.2.1 ((known _).trans (Eq.symm h.1))

theorem portsIff [DecidableEq O] (see : Bool → O) :
    (∃ policy : O → Bool, serves ports (fun s => policy (see s))) ↔ see false ≠ see true := by
  constructor
  · rintro ⟨policy, ok⟩ same
    have h := (servesIff _).mp ok
    have eq := (h false).symm.trans ((congrArg policy same).trans (h true))
    cases eq
  · intro ne
    refine ⟨fun o => if see false = o then false else true, (servesIff _).mpr ?_⟩
    intro s
    cases s
    · exact if_pos rfl
    · exact if_neg ne

end Ports

/- Beyond a finite scope, an unfinished job may take arbitrarily many
steps even from one fixed starting point. Its first transfer chooses
a finite waiting time. Every subsequent transfer counts down. -/
namespace Unbounded

/-- The root is 0. A node k+1 has k transfers left. -/
def waitStep (x y : Nat) : Prop :=
  ∃ m, y = m + 1 ∧ (x = 0 ∨ x = m + 2)

theorem finiteStillMatters :
    ¬ Forever waitStep ∧ ¬ ∃ rank : Nat → Nat, ∀ x y, waitStep x y → rank y < rank x := by
  constructor
  · rintro ⟨f, step⟩
    have ends (m k : Nat) (atTime : f k = m+1) : False := by
      induction m generalizing k with
      | zero =>
        obtain ⟨r, _, h⟩ := step k
        cases h with
        | inl h => exact Nat.noConfusion (atTime.symm.trans h)
        | inr h => exact Nat.noConfusion (Nat.succ.inj (atTime.symm.trans h))
      | succ m ih =>
        obtain ⟨r, eq, h⟩ := step k
        cases h with
        | inl h => exact Nat.noConfusion (atTime.symm.trans h)
        | inr h => exact ih (k+1) (eq.trans (Nat.succ.inj (h.symm.trans atTime)))
    obtain ⟨m, eq, _⟩ := step 0
    exact ends m 1 eq
  · rintro ⟨rank, down⟩
    have lb (n : Nat) : n ≤ rank (n+1) := by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih => exact Nat.lt_of_le_of_lt ih (down (n+2) (n+1) ⟨n, rfl, Or.inr rfl⟩)
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (lb (rank 0))
      (down 0 _ ⟨rank 0, rfl, Or.inl rfl⟩))

end Unbounded
end Dao.Alignment.Theory.OpenDuties
