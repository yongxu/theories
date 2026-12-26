import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Observation

set_option genInjectivity false

/-!
# Local regeneration on the integer line

**Main theorem.** `repairIffSupport`: between the two seeds, recovery holds iff site `3` is active at tick `1`.

In each of two finite seeds a central pair oscillates between the same two readings forever.
Deleting its right event at tick 1 separates the seeds. At gap six the full orbit is restored
at tick 2. At gap seven the centre stays empty while activity on both sides persists.
Deleting both extra neighbours together with the right event also empties the gap-six centre.

The two cycles are consequences of `step` at every integer. The observation question concerns
these two seeds only. Even the entire undisturbed central record misses the distinction
(`centralSplit`), and one additional site at tick 1 suffices (`repairIffSupport`).
-/

namespace Dao.Core.Communication.LocalRegeneration

open Dao.Core.Kernel.Arithmetic Dao.Core.Kernel.Observation

/-- All sites are updated synchronously, with no boundary. -/
abbrev State := Int → Bool

/-- A finite support, with every other site inactive. -/
def sites (xs : List Int) : State := fun i => xs.contains i

def fire (a b c d : Bool) : Bool := decide (2 ≤ a.toNat + b.toNat + c.toNat + d.toNat)

/-- At least two of the four neighbours are active. The old value at `i` has no vote. -/
def step (s : State) : State := fun i =>
  fire (s (i - 2)) (s (i - 1)) (s (i + 1)) (s (i + 2))

/-- Full agreement, stated pointwise to avoid function extensionality. -/
def Same (a b : State) : Prop := ∀ i, a i = b i

theorem Same.step {a b : State} (h : Same a b) : Same (step a) (step b) := by
  intro i
  unfold LocalRegeneration.step
  rw [h, h, h, h]

theorem Same.trans {a b c : State} (h : Same a b) (k : Same b c) : Same a c :=
  fun i => (h i).trans (k i)

theorem Same.symm {a b : State} (h : Same a b) : Same b a :=
  fun i => (h i).symm

/-- The four sites from −1 through 2 in spatial order. -/
def central (s : State) := (s (-1), s 0, s 1, s 2)

theorem Same.central {a b : State} (h : Same a b) : central a = central b := by
  unfold LocalRegeneration.central
  rw [h, h, h, h]

def remove (cuts : List Int) (s : State) : State := fun i => s i && !cuts.contains i

theorem Same.remove {a b : State} (h : Same a b) (cuts : List Int) :
    Same (remove cuts a) (remove cuts b) := by
  intro i
  unfold LocalRegeneration.remove
  rw [h]

/-! ## Two spacings and one intervention time -/

inductive Gap where
  | six
  | seven

/-- At spacing `d`, the pair at 0 and 1 is flanked by the outer pairs
`{-d-1, -d+2}` and `{d-1, d+2}`. -/
def initial : Gap → State
  | .six => sites [-7, -4, 0, 1, 5, 8]
  | .seven => sites [-8, -5, 0, 1, 6, 9]

def evolve (s : State) : Nat → State
  | 0 => s
  | t+1 => step (evolve s t)

def run (g : Gap) := evolve (initial g)

/-- Erase the designated sites once at tick 1, then resume the same local rule.
The time argument still counts from the initial seed. -/
def after (g : Gap) (cuts : List Int) : Nat → State
  | 0 => initial g
  | t+1 => evolve (remove cuts (run g 1)) t

/-- Deleting site 2 at tick 1 leaves the whole line unchanged at tick 2. -/
def Repairs (g : Gap) : Prop := Same (after g [2] 2) (run g 2)

/-! ## Checking one step on the entire line

The largest coordinate in the displayed supports has magnitude 9. We check −12 through 11
by reduction and the two infinite tails with a free natural number. The proof of `checked`
rewrites the two subtractions on the positive tail so that these, too, reduce symbolically.
Both tail equalities are obligations of every application of the lemma.
-/

private def pair (s : State) (n : Nat) := (s (.ofNat n), s (.negSucc n))

private def sample (s : State) : Nat → List (Bool × Bool)
  | 0 => []
  | n+1 => pair s n :: sample s n

private theorem allPairs {a b : State} (m : Nat)
    (near : sample a m = sample b m) (far : ∀ n, pair a (n+m) = pair b (n+m)) :
    ∀ k, pair a k = pair b k := by
  induction m with
  | zero => exact far
  | succ m ih =>
    obtain ⟨here, rest⟩ := List.cons.inj near
    apply ih rest
    intro n
    cases n with
    | zero => rw [Nat.zero_add]; exact here
    | succ n =>
      rw [Nat.succ_add]
      exact far n

/-- Check a proposed step by reducing the centre and both unbounded tails separately. -/
theorem checked {a b : State} (near : sample (step a) 12 = sample b 12)
    (far : ∀ n : Nat,
      (fire (a (.ofNat (n+10))) (a (.ofNat (n+11))) (a (.ofNat (n+13))) (a (.ofNat (n+14))),
       step a (.negSucc (n+12))) = pair b (n+12)) : Same (step a) b := by
  have h : ∀ n, pair (step a) (n+12) = pair b (n+12) := by
    intro n
    have sub (k j : Nat) : Int.subNatNat (n+k+j) j = .ofNat (n+k) :=
      (subNatNatOfGe (Nat.le_add_left j (n+k))).trans (congrArg Int.ofNat (addSubCancel _ _))
    change (fire (a (Int.subNatNat (n+10+2) 2)) (a (Int.subNatNat (n+11+1) 1))
      (a (.ofNat (n+13))) (a (.ofNat (n+14))), _) = _
    rw [sub, sub]
    exact far n
  intro i
  cases i with
  | ofNat n => exact congrArg Prod.fst (allPairs 12 near h n)
  | negSucc n => exact congrArg Prod.snd (allPairs 12 near h n)

/-! ## The undisturbed cycles -/

/-- The two phases from tick 1 onward. At gap six the extra sites at tick 1 are −2 and 3. -/
def orbit : Gap → Bool → State
  | .six, false => sites [-6, -5, -2, -1, 2, 3, 6, 7]
  | .six, true => sites [-7, -4, -3, 0, 1, 4, 5, 8]
  | .seven, false => sites [-7, -6, -1, 2, 7, 8]
  | .seven, true => initial .seven

def phase : Nat → Bool
  | 0 => false
  | t+1 => !(phase t)

theorem runOne (g : Gap) : Same (run g 1) (orbit g false) := by
  change Same (step (initial g)) _
  cases g <;> exact checked rfl (fun _ => rfl)

theorem stepOrbit (g : Gap) (b : Bool) : Same (step (orbit g b)) (orbit g (!b)) := by
  cases g <;> cases b <;> exact checked rfl (fun _ => rfl)

theorem runOrbit (g : Gap) (n : Nat) : Same (run g (n+1)) (orbit g (phase n)) := by
  induction n with
  | zero => exact runOne g
  | succ n ih => exact ih.step.trans (stepOrbit g (phase n))

/-- The central records agree for all time, including the initial transient. -/
theorem sameCentral (t : Nat) : central (run .six t) = central (run .seven t) := by
  cases t with
  | zero => rfl
  | succ n =>
    rw [(runOrbit .six n).central, (runOrbit .seven n).central]
    cases phase n <;> rfl

/-! ## Removing sites at tick 1 -/

/-- Determinism propagates agreement at tick 2 to all subsequent times. -/
theorem repairedForever {g : Gap} {cuts : List Int} (h : Same (after g cuts 2) (run g 2))
    (n : Nat) : Same (after g cuts (n+2)) (run g (n+2)) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.step

private theorem secondAfter (g : Gap) (cuts : List Int) {s : State}
    (h : Same (step (remove cuts (orbit g false))) s) : Same (after g cuts 2) s :=
  ((runOne g).remove cuts).step.trans h

theorem repairSix : Repairs .six :=
  (secondAfter .six [2] (s := orbit .six true) (checked rfl (fun _ => rfl))).trans
    (runOrbit .six 1).symm

/-- Erasing just the two extra neighbours also permits full recovery. -/
theorem supportsAloneRecover : Same (after .six [-2, 3] 2) (run .six 2) :=
  (secondAfter .six [-2, 3] (s := orbit .six true) (checked rfl (fun _ => rfl))).trans
    (runOrbit .six 1).symm

theorem sameAfterNoCut (g : Gap) : Same (after g [] 2) (run g 2) := by
  change Same (step (remove [] (run g 1))) (step (run g 1))
  apply Same.step
  intro i
  unfold remove
  cases run g 1 i <;> rfl

/-- The two deletions tested for permanent central loss. -/
def lossCuts : Gap → List Int
  | .six => [-2, 2, 3]
  | .seven => [2]

def remnant : Gap → Bool → State
  | .six, false => sites [-7, -4, -3, 5, 8]
  | .six, true => sites [-6, -5, -2, 6, 7]
  | .seven, false => sites [-8, -5, 6, 9]
  | .seven, true => sites [-7, -6, 7, 8]

/-- After either deletion the flanks keep alternating, even as the centre goes silent. -/
theorem remnantOrbit (g : Gap) (n : Nat) :
    Same (after g (lossCuts g) (n+2)) (remnant g (phase n)) := by
  have cycle (b : Bool) : Same (step (remnant g b)) (remnant g (!b)) := by
    cases g <;> cases b <;> exact checked rfl (fun _ => rfl)
  induction n with
  | zero =>
    apply secondAfter
    cases g <;> exact checked rfl (fun _ => rfl)
  | succ n ih => exact ih.step.trans (cycle (phase n))

private theorem remnantEmpty (g : Gap) (n : Nat) :
    central (after g (lossCuts g) (n+2)) = (false, false, false, false) := by
  rw [(remnantOrbit g n).central]
  cases g <;> cases phase n <;> rfl

theorem sevenEmpty (n : Nat) :
    central (after .seven [2] (n+2)) = (false, false, false, false) :=
  remnantEmpty .seven n

theorem sixWithoutSupportsEmpty (n : Nat) :
    central (after .six [-2, 2, 3] (n+2)) = (false, false, false, false) :=
  remnantEmpty .six n

theorem noRepairSeven : ¬ Repairs .seven := by
  intro h
  have e := ((sevenEmpty 0).symm.trans (Same.central h)).trans (runOrbit .seven 1).central
  cases e

/-! ## Which observations determine repair? -/

universe u

/-- Every summary that respects pointwise agreement on the full undisturbed central record
merges a repairing and a non-repairing seed. -/
theorem centralSplit {Q : Type u} (q : Gap → Q)
    (onlyCentral : ∀ g g', (∀ t, central (run g t) = central (run g' t)) → q g = q g') :
    FiberSplit q Repairs :=
  ⟨.six, .seven, onlyCentral _ _ sameCentral, repairSix, noRepairSeven⟩

/-- In this two-seed family a summary determines repair exactly when it separates the gaps. -/
theorem repairReadableIff {Q : Type u} (q : Gap → Q) :
    (∃ d : Q → Prop, ∀ g, Repairs g ↔ d (q g)) ↔ q .six ≠ q .seven := by
  refine (readsOffIffFibers q Repairs).trans
    ⟨fun h e => noRepairSeven ((h _ _ e).mp repairSix), ?_⟩
  intro sep g g' same
  cases g <;> cases g'
  · exact Iff.rfl
  · exact absurd same sep
  · exact absurd same.symm sep
  · exact Iff.rfl

/-- An explicit decoder uses just the first site to the right of the window at tick 1. -/
theorem repairIffSupport (g : Gap) : Repairs g ↔ run g 1 3 = true := by
  cases g with
  | six => exact ⟨fun _ => rfl, fun _ => repairSix⟩
  | seven => exact ⟨fun h => absurd h noRepairSeven, fun h => Bool.noConfusion h⟩

end Dao.Core.Communication.LocalRegeneration
