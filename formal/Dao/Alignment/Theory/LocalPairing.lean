/- STATUS 2026-12-21: NARROWED to a minimal worked example.
What is proved: a common Boolean rule separates every allowed pair iff the pair graph has
no odd closed walk (`Splits.noOdd`, `finiteIff`). Given a complete finite edge list the
rule is constructed (`pickFor`). Also `triangle` and `oddTotal`.
Mathematical kernel: the textbook bipartite (two-colouring) criterion.
Limits: `pickFor` reads the designer's complete edge list. Nothing here says carriers
obtain that list or the rule. Only two symmetric roles are treated.
Shape worth keeping: a role split exists iff the conflict graph can be coloured with the
available palette. For k roles this is graph k-colouring, NP-hard to decide for k >= 3.
Successor work is tracked in docs/design/REDISCOVERING-CONCEPTS.zh.md#roles.
-/
import Init

set_option genInjectivity false
set_option autoImplicit false

/-!
# Can two identical carriers select exactly one writer?

**Main theorem.** `finiteIff`: Over a finite list of allowed pairs, identical local carriers admit a symmetry-breaking selector if and only if the pair graph has no odd cycle.

Fix the public cue. A vertex is everything one carrier can read locally
at that moment. A pair records two histories that can occur together.
The same Boolean response must work at both sites on every allowed pair.
Edges can therefore be followed in either direction, even if the list of
observations records only one order.

This is the two-colouring criterion. With a finite list of allowed pairs
we construct the rule without choosing roots or assuming a finite type of
histories. The list is used to design the rule. At the cue each carrier
applies the rule to its own history. This does not explain how the carriers
learn the list or the rule.
-/

namespace Dao.Alignment.Theory.LocalPairing

def Splits {H : Type} (pair : H → H → Prop) (pick : H → Bool) : Prop :=
  ∀ a b, pair a b → pick a ≠ pick b

variable {H : Type} {pair : H → H → Prop}

/-- The last index is true for odd length. Concatenation adds lengths
modulo two. A closed walk may revisit a history. -/
inductive Walk (pair : H → H → Prop) : H → H → Bool → Prop
  | nil (a : H) : Walk pair a a false
  | edge {a b} : pair a b → Walk pair a b true
  | reverse {a b p} : Walk pair a b p → Walk pair b a p
  | join {a b c p q} : Walk pair a b p → Walk pair b c q → Walk pair a c (p ^^ q)

def NoOdd (pair : H → H → Prop) : Prop := ∀ a, ¬ Walk pair a a true

theorem Splits.noOdd {pick : H → Bool} (s : Splits pair pick) : NoOdd pair := by
  have colour : ∀ {a b n}, Walk pair a b n → (pick a ^^ pick b) = n := by
    intro a b n w
    induction w with
    | nil a => cases pick a <;> rfl
    | @edge a b e =>
      have h := s a b e
      revert h
      cases pick a <;> cases pick b <;> intro h <;> first | rfl | exact absurd rfl h
    | @reverse a b p _ ih =>
      rw [← ih]
      cases pick a <;> cases pick b <;> rfl
    | @join a b c p q _ _ ih jk =>
      rw [← ih, ← jk]
      cases pick a <;> cases pick b <;> cases pick c <;> rfl
  intro a bad
  have h := colour bad
  cases e : pick a <;> rw [e] at h <;> exact Bool.noConfusion h

/-- In an arbitrary graph it suffices to supply a common representative
on each edge and the parity of a walk to that representative. The walks
may be chosen independently, with no parity constraint between neighbours. -/
theorem fromRoutes (mark : H → H × Bool)
    (same : ∀ a b, pair a b → (mark a).1 = (mark b).1)
    (route : ∀ a, Walk pair a (mark a).1 (mark a).2)
    (good : NoOdd pair) : Splits pair (fun a => (mark a).2) := by
  intro a b edge eq
  change (mark a).2 = (mark b).2 at eq
  have path := route b
  rw [← same a b edge, ← eq] at path
  have loop := (Walk.edge edge).join (path.join (route a).reverse)
  apply good a
  cases e : (mark a).2 <;> rw [e] at loop <;> exact loop

/-! ## Constructing the routes from a finite edge list -/

section Finite
variable [DecidableEq H]

/-- When joining a to b, every history with a's old representative
can reach b's representative via a, the new edge, then b. -/
private def merge (a b x : H × Bool) : H × Bool :=
  if x.1 = a.1 then (b.1, x.2 ^^ ((a.2 ^^ true) ^^ b.2)) else x

private def marks : List (H × H) → H → H × Bool
  | [] => fun x => (x, false)
  | (a, b) :: rest =>
    let old := marks rest
    let u := old a
    let v := old b
    fun x => merge u v (old x)

def pickFor (edges : List (H × H)) (x : H) : Bool := (marks edges x).2

private theorem root (a b x : H × Bool) :
    (merge a b x).1 = if x.1 = a.1 then b.1 else x.1 := by
  unfold merge
  split <;> rfl

private theorem shared (edges : List (H × H)) :
    ∀ a b, (a, b) ∈ edges → (marks edges a).1 = (marks edges b).1 := by
  induction edges with
  | nil => intro a b e; cases e
  | cons edge rest ih =>
    obtain ⟨u, v⟩ := edge
    intro a b e
    cases e with
    | head =>
      dsimp only [marks]
      rw [root, root, if_pos rfl]
      split <;> rfl
    | tail _ mem =>
      dsimp only [marks]
      rw [root, root, ih a b mem]

private theorem paths (edges : List (H × H))
    (sound : ∀ a b, (a, b) ∈ edges → pair a b) :
    ∀ x, Walk pair x (marks edges x).1 (marks edges x).2 := by
  induction edges with
  | nil => exact fun x => .nil x
  | cons edge rest ih =>
    obtain ⟨a, b⟩ := edge
    have old := ih (fun u v e => sound u v (.tail _ e))
    intro x
    dsimp only [marks]
    unfold merge
    split
    · next eq =>
      have up := old x
      rw [eq] at up
      exact up.join (((old a).reverse.join (.edge (sound a b (.head _)))).join (old b))
    · exact old x

theorem pickForSplits (edges : List (H × H))
    (cover : ∀ a b, pair a b ↔ (a, b) ∈ edges) (good : NoOdd pair) :
    Splits pair (pickFor edges) :=
  fromRoutes (marks edges) (fun a b e => shared edges a b ((cover a b).mp e))
    (paths edges (fun a b => (cover a b).mpr)) good

theorem finiteIff (edges : List (H × H))
    (cover : ∀ a b, pair a b ↔ (a, b) ∈ edges) :
    (∃ pick, Splits pair pick) ↔ NoOdd pair :=
  ⟨fun ⟨_, s⟩ => s.noOdd, fun good => ⟨_, pickForSplits edges cover good⟩⟩

end Finite

/-! ## Two tests of what the local history must distinguish -/

/-- Every co-occurring pair differs, yet no common local rule exists. -/
theorem triangle : ¬ ∃ pick, Splits (fun a b : Fin 3 => a ≠ b) pick := by
  rintro ⟨_, s⟩
  let a : Fin 3 := ⟨0, Nat.succ_pos _⟩
  let b : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩
  let c : Fin 3 := ⟨2, Nat.lt_succ_self _⟩
  apply s.noOdd a
  have ab : a ≠ b := fun e => Nat.noConfusion (congrArg Fin.val e)
  have bc : b ≠ c := fun e => Nat.noConfusion (Nat.succ.inj (congrArg Fin.val e))
  have ca : c ≠ a := fun e => Nat.noConfusion (congrArg Fin.val e)
  exact (Walk.edge ab).join ((Walk.edge bc).join (.edge ca))

def parity : Nat → Bool
  | 0 => false
  | n + 1 => !parity n

theorem parityAdd (a b : Nat) : parity (a + b) = (parity a ^^ parity b) := by
  induction b with
  | zero => cases parity a <;> rfl
  | succ b ih =>
    rw [Nat.add_succ, parity, ih, parity]
    cases parity a <;> cases parity b <;> rfl

/-- Toggling a bit at each local contact suffices when the two counts
have a fixed odd total. The rule needs no access to the other count. -/
theorem oddTotal (count : H → Nat) (k : Nat)
    (total : ∀ a b, pair a b → count a + count b = 2 * k + 1) :
    Splits pair (fun a => parity (count a)) := by
  intro a b e same
  change parity (count a) = parity (count b) at same
  have h := congrArg parity (total a b e)
  rw [parityAdd, same, Nat.two_mul, parity, parityAdd] at h
  revert h
  cases parity (count b) <;> cases parity k <;> exact fun h => Bool.noConfusion h

end Dao.Alignment.Theory.LocalPairing
