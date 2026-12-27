import Dao.Core.Kernel.Link
import Dao.Core.SelfKeeping.SelfKeeping

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# What a late return shows, and when nothing is left behind

A thing loses one part. This module asks two questions about what follows, under one fixed making
rule and the moments of `SelfKeeping`: a part takes the value the rule gives, or waits.

**Main theorem.** `twoWaysBack`: the part cannot be made at once and is there again later. Then the
rule holds a signed way that ends at the part. Either it starts at the part itself and comes round
with the sign turned over, or it starts at another part that began unlike the intact state or that
the intact state does not itself keep as it is.

**Main theorem.** `lossComesRound`: if the intact state is at rest and nothing else was changed, only
the first is left.

**Main theorem.** `goesBackEntirelyIff`: while the lost part is held missing, let more unlikeness
among the rest never lead to less of it there at the next making, and the same while it is held
present; and let more of it never make the part easier to keep. Then every endless course in which
each part keeps getting its turn ends in the intact state exactly when three things hold: what the
loss calls forth lets the part be remade; the part then stays under that and under all that follows
from it; and nothing in all this keeps itself going once the part is back.

**Main theorem.** `whatIsLeft`: if only the third fails, the part still comes back for good on every
such course, what remains lies in the largest group in all this that keeps itself going, and some run
ends at rest with that whole group left.

**Main theorem.** `heldByRound`: take finitely many parts and a group that keeps itself going. Each of its
parts is made though nothing is there, or is linked from a part of the group: one that, put in with
nothing else changed, turns it in some state from not made to made. Followed back from any part of the
group, these links come within as many steps as there are parts to a part made though nothing is there,
or they come round. So if the rest make nothing out of nothing, and no round of such links lies among the
changes the loss can bring on, before the part is back or after, then nothing among these changes keeps
itself going once the part is back, which is the third of the conditions above (`nothingLeft`). That can
be looked up before one knows what is left. Whether the part comes back it does not say.

**Main theorem.** `nextTimeEither`: what may be left can make the next loss good at once, and in
another rule it can make the next loss final.

**Assumes.** A part is there or not there. Finitely many parts, listed in `all`. The rule does not
change. The second half names one part `none`, writes `true` for unlike the intact state, and
assumes the direction of influence stated above. Two things stay free: how the rest bear on remaking
the lost part, and how its being missing or present bears on the rest. When its turn comes a part
takes the value the rule gives, so what cannot be made then goes. `unlikeTurns` carries a rule and an
intact state into that form; whether the direction holds must be checked for each rule. The form is
narrow: `mending` in `SelfKeeping` needs its `base` taken as fixed. The intact state is not assumed
to be at rest in this half; if it is not, what is left may owe nothing to the loss. `nothingLeft` does
assume that the rest stay as they are when the part is there and nothing among them is unlike.

**Does not show.** How such a rule came to be. Each step of a way holds in some state, which the run
may never have met, so a way is not a record of what caused what. Nothing says that the return is a
repair: with there and not there exchanged, the same theorem describes a silence that puts down
whoever speaks. `heldByRound` goes one way only: a round of links need not hold anything up, and one
part that keeps itself is already a round. What is left behind is not said to be learnt or to fit. The
rule already holds what it does. The facts are close to known ones on negative feedback circuits and on
order-preserving systems, and no novelty is claimed.

That a group each of whose members is held up by another comes round is older: for any relation it is
`OrderAndCycles.hasPredecessorsIffReachedFromCycle`, and `conditional/renewal/RenewalClosure.lean` and
`becoming/Becoming/WhatLasts.lean`, under
`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/`,
prove it for parts that renew or feed each other. In `heldByRound` the links are read off the rule itself,
and the way back may also end at a part made though nothing is there. `Renewal.helpedInCircle` follows
supporters that were really there at earlier turns; here nothing is followed in time.
-/

namespace Dao.Core.SelfKeeping.ComingBack

open Dao.Core.Kernel.Link (Accounted lateOrRound)
open Dao.Core.SelfKeeping.SelfKeeping

universe u

variable {V : Type u}

/-! ## 1. Ways in the rule -/

/-- In some state, putting in `i` alone turns the making of `j` to `e`. -/
def Edge (F : (V → Bool) → V → Bool) (e : Bool) (i j : V) : Prop :=
  ∃ S S', (∀ z, z ≠ i → S z = S' z) ∧ S i = false ∧ S' i = true ∧ F S j = !e ∧ F S' j = e

/-- A way from `y` with its sign, which is `true` when both ends move alike. No part comes twice. -/
inductive Way (F : (V → Bool) → V → Bool) (y : V) : Bool → V → List V → Prop
  | start : Way F y true y [y]
  | on {s e : Bool} {i j : V} {l : List V} :
      Way F y s i l → Edge F e i j → ¬ j ∈ l → Way F y (s == e) j (j :: l)

theorem boolNe : ∀ {p q : Bool}, p ≠ q → q = !p
  | true, true, h => absurd rfl h
  | true, false, _ => rfl
  | false, true, _ => rfl
  | false, false, h => absurd rfl h

theorem xorOfNe : ∀ {p q : Bool}, p ≠ q → Bool.xor p q = true
  | true, true, h => absurd rfl h
  | true, false, _ => rfl
  | false, true, _ => rfl
  | false, false, h => absurd rfl h

theorem neOfXor : ∀ {p q : Bool}, Bool.xor p q = true → p ≠ q
  | true, true, h => Bool.noConfusion h
  | true, false, _ => fun e => Bool.noConfusion e
  | false, true, _ => fun e => Bool.noConfusion e
  | false, false, h => Bool.noConfusion h

theorem alike (p : Bool) : (p == p) = true := by cases p <;> rfl

/-- `a` with the listed places set as in `b`. -/
def mix [DecidableEq V] (a b : V → Bool) : List V → V → Bool
  | [], z => a z
  | i :: l, z => if z = i then b z else mix a b l z

theorem mixIn [DecidableEq V] (a b : V → Bool) :
    ∀ (l : List V) (z : V), z ∈ l → mix a b l z = b z
  | i :: l, z, h => by
      show (if z = i then b z else mix a b l z) = b z
      cases (inferInstance : Decidable (z = i)) with
      | isTrue e => exact if_pos e
      | isFalse n =>
          rw [if_neg n]
          cases h with
          | head => exact absurd rfl n
          | tail _ k => exact mixIn a b l z k

theorem mixEither [DecidableEq V] (a b : V → Bool) :
    ∀ (l : List V) (z : V), mix a b l z = a z ∨ mix a b l z = b z
  | [], _ => Or.inl rfl
  | i :: l, z => by
      show (if z = i then b z else mix a b l z) = a z ∨ (if z = i then b z else mix a b l z) = b z
      cases (inferInstance : Decidable (z = i)) with
      | isTrue e => exact Or.inr (if_pos e)
      | isFalse n => rw [if_neg n]; exact mixEither a b l z

/-- Two states that make `j` differently differ at some part whose change alone turns `j`. -/
theorem oneTurns [DecidableEq V] {F : (V → Bool) → V → Bool}
    (same : ∀ S T, (∀ z, S z = T z) → ∀ z, F S z = F T z) (a b : V → Bool) (j : V) :
    ∀ l : List V, F a j ≠ F (mix a b l) j →
      ∃ i, a i ≠ b i ∧ Edge F (b i == F (mix a b l) j) i j ∧ F (mix a b l) j = !(F a j)
  | [], h => absurd rfl h
  | i :: l, h => by
      cases (inferInstance : Decidable (F a j = F (mix a b l) j)) with
      | isFalse n =>
          obtain ⟨k, hk, he, hv⟩ := oneTurns same a b j l n
          have v : F (mix a b (i :: l)) j = F (mix a b l) j := (boolNe h).trans hv.symm
          exact ⟨k, hk, by rw [v]; exact he, by rw [v]; exact hv⟩
      | isTrue e =>
          have off : ∀ z, z ≠ i → mix a b l z = mix a b (i :: l) z := fun z hz =>
            (if_neg hz).symm
          have on : mix a b (i :: l) i = b i := if_pos rfl
          have turned : F (mix a b (i :: l)) j = !(F (mix a b l) j) := by
            rw [← e]; exact boolNe h
          have moved : mix a b l i ≠ b i := by
            intro q
            have all : ∀ z, mix a b l z = mix a b (i :: l) z := fun z => by
              cases (inferInstance : Decidable (z = i)) with
              | isTrue r => rw [r, on]; exact q
              | isFalse n => exact off z n
            exact h (e.trans (same _ _ all j))
          have start : mix a b l i = a i := (mixEither a b l i).resolve_right moved
          rw [start] at moved
          refine ⟨i, moved, ?_, by rw [turned, ← e]⟩
          cases hb : b i with
          | true =>
              have ha : a i = false := by
                cases h' : a i with
                | false => rfl
                | true => exact absurd (h'.trans hb.symm) moved
              refine ⟨mix a b l, mix a b (i :: l), off, start.trans ha, on.trans hb, ?_, ?_⟩
              · rw [turned]; cases F (mix a b l) j <;> rfl
              · cases F (mix a b (i :: l)) j <;> rfl
          | false =>
              have ha : a i = true := by
                cases h' : a i with
                | true => rfl
                | false => exact absurd (h'.trans hb.symm) moved
              refine ⟨mix a b (i :: l), mix a b l, fun z hz => (off z hz).symm,
                on.trans hb, start.trans ha, ?_, ?_⟩
              · cases F (mix a b (i :: l)) j <;> rfl
              · rw [turned]; cases F (mix a b l) j <;> rfl

theorem turnEither {F : (V → Bool) → V → Bool} {S S' : V → Bool} (t : Turn F S S') (z : V) :
    S' z = S z ∨ S' z = F S z := by
  cases h' : S' z with
  | true =>
      cases t.2 z h' with
      | inl h => exact Or.inl h.symm
      | inr h => exact Or.inr h.symm
  | false =>
      cases h : S z with
      | false => exact Or.inl rfl
      | true =>
          cases hf : F S z with
          | false => exact Or.inr rfl
          | true => exact Bool.noConfusion (h'.symm.trans (t.1 z h hf))

theorem eitherTurn {F : (V → Bool) → V → Bool} {S S' : V → Bool}
    (h : ∀ z, S' z = S z ∨ S' z = F S z) : Turn F S S' := by
  refine ⟨fun z hs hf => ?_, fun z hs => ?_⟩
  · cases h z with
    | inl e => exact e.trans hs
    | inr e => exact e.trans hf
  · cases h z with
    | inl e => exact Or.inl (e.symm.trans hs)
    | inr e => exact Or.inr (e.symm.trans hs)

/-- Whatever has been unlike `K` at some moment of a run is reached by a signed way from a source: a
part that began unlike `K`, or one that `K` does not itself keep as it is. `O` collects those
places, and the way stays among them. Without the signs, `Communication.Differences.comesFrom` already
leads back to such a source, with one course standing still at `K`. -/
theorem tracedBack [DecidableEq V] {F : (V → Bool) → V → Bool} {all : List V}
    (hall : ∀ z, z ∈ all) (same : ∀ S T, (∀ z, S z = T z) → ∀ z, F S z = F T z)
    (K : V → Bool) {D T : V → Bool} (r : Run F D T) :
    ∃ O : V → Bool, (∀ j, O j = true → ∃ U, Run F D U ∧ Run F U T ∧ U j ≠ K j) ∧
      (∀ j, T j ≠ K j → O j = true) ∧
      ∀ j, O j = true → ∃ y l, (D y ≠ K y ∨ F K y ≠ K y) ∧ Way F y (K y == K j) j l ∧
        ∀ z, z ∈ l → O z = true := by
  induction r with
  | here =>
      refine ⟨fun j => Bool.xor (D j) (K j), fun _ h => ⟨D, Run.here, Run.here, neOfXor h⟩,
        fun _ h => xorOfNe h, fun j hj => ⟨j, [j], Or.inl (neOfXor hj), ?_, fun z hz => ?_⟩⟩
      · rw [alike]; exact Way.start
      · cases hz with
        | head => exact hj
        | tail _ k => cases k
  | @next A A' q t ih =>
      obtain ⟨O, hU, hA, hO⟩ := ih
      refine ⟨fun j => O j || Bool.xor (A' j) (K j), fun j h => ?_,
        fun j h => orRight (xorOfNe h), fun j hj => ?_⟩
      · cases orCases h with
        | inl h =>
            obtain ⟨U, h₁, h₂, h₃⟩ := hU j h
            exact ⟨U, h₁, Run.next h₂ t, h₃⟩
        | inr h => exact ⟨A', Run.next q t, Run.here, neOfXor h⟩
      cases ho : O j with
      | true =>
          obtain ⟨y, l, s, w, m⟩ := hO j ho
          exact ⟨y, l, s, w, fun z hz => orLeft (m z hz)⟩
      | false =>
          have off : A' j ≠ K j := by
            cases orCases hj with
            | inl h => exact Bool.noConfusion (ho.symm.trans h)
            | inr h => exact neOfXor h
          have was : A j = K j := by
            cases (inferInstance : Decidable (A j = K j)) with
            | isTrue e => exact e
            | isFalse n => exact Bool.noConfusion (ho.symm.trans (hA j n))
          have made : F A j ≠ K j := fun m => by
            cases turnEither t j with
            | inl e => exact off (e.trans was)
            | inr e => exact off (e.trans m)
          cases (inferInstance : Decidable (F K j = K j)) with
          | isFalse n =>
              refine ⟨j, [j], Or.inr n, ?_, fun z hz => ?_⟩
              · rw [alike]; exact Way.start
              · cases hz with
                | head => exact hj
                | tail _ k => cases k
          | isTrue rests =>
              have full : F (mix K A all) j = F A j :=
                same _ _ (fun z => mixIn K A all z (hall z)) j
              have ne : F K j ≠ F (mix K A all) j := by
                rw [full, rests]; exact fun q => made q.symm
              obtain ⟨i, hi, he, hv⟩ := oneTurns same K A j all ne
              obtain ⟨y, l, s, w, m⟩ := hO i (hA i fun q => hi q.symm)
              refine ⟨y, j :: l, s, ?_, fun z hz => ?_⟩
              · have next := Way.on w he
                  (fun q => Bool.noConfusion (ho.symm.trans (m j q)))
                rw [hv, rests, boolNe hi] at next
                have sign : ((K y == K i) == ((!K i) == (!K j))) = (K y == K j) := by
                  cases K y <;> cases K i <;> cases K j <;> rfl
                rw [sign] at next
                exact next
              · cases hz with
                | head => exact hj
                | tail _ k => exact orLeft (m z k)

/-- A part that was missing and is there again was remade at some moment of the run. -/
theorem momentOfReturn {F : (V → Bool) → V → Bool} {D T : V → Bool} {x : V}
    (hx : D x = false) (r : Run F D T) (back : T x = true) :
    ∃ S, Run F D S ∧ Run F S T ∧ S x = false ∧ F S x = true := by
  induction r with
  | here => exact Bool.noConfusion (hx.symm.trans back)
  | @next A A' q t ih =>
      cases ha : A x with
      | true =>
          obtain ⟨S, h⟩ := ih ha
          exact ⟨S, h.1, Run.next h.2.1 t, h.2.2⟩
      | false =>
          cases t.2 x back with
          | inl h => exact Bool.noConfusion (ha.symm.trans h)
          | inr h => exact ⟨A, q, Run.next Run.here t, ha, h⟩

/-- The part `x` belongs to `K`, is missing at the start, cannot be made at once, and is there again
later. Take a moment `S` at which it can be made. Then some part `i` other than `x` is no longer as
it was at the start, and in the rule `i` can turn the making of `x`. A signed way leads to `i` from a
source `y`, through parts that were each unlike `K` at some moment on a run to `S`. Either `y` is
`x`, and the round trip has its sign turned over, or `y` is another part that began unlike `K` or
that `K` does not keep as it is; then nothing is said of the sign, nor that the way avoids `x`. Both
may hold in one rule, and neither is said to be what let `x` be made this time. -/
theorem twoWaysBack [DecidableEq V] {F : (V → Bool) → V → Bool} {all : List V}
    (hall : ∀ z, z ∈ all) (same : ∀ S T, (∀ z, S z = T z) → ∀ z, F S z = F T z)
    {K D : V → Bool} {x : V} (had : K x = true) (hx : D x = false) (notNow : F D x = false)
    {T : V → Bool} (r : Run F D T) (back : T x = true) :
    ∃ S, (Run F D S ∧ Run F S T ∧ S x = false ∧ F S x = true) ∧
      ∃ y i s e l, i ≠ x ∧ D i ≠ S i ∧ Way F y s i l ∧ Edge F e i x ∧
        (∀ z, z ∈ l → ∃ U, Run F D U ∧ Run F U S ∧ U z ≠ K z) ∧
        ((y = x ∧ (s == e) = false) ∨ (y ≠ x ∧ (D y ≠ K y ∨ F K y ≠ K y))) := by
  obtain ⟨S, toS, fromS, still, again⟩ := momentOfReturn hx r back
  refine ⟨S, ⟨toS, fromS, still, again⟩, ?_⟩
  have full : F (mix D S all) x = F S x := same _ _ (fun z => mixIn D S all z (hall z)) x
  have ne : F D x ≠ F (mix D S all) x := by
    rw [full, notNow, again]; exact fun h => Bool.noConfusion h
  obtain ⟨i, hi, he, _⟩ := oneTurns same D S x all ne
  have nx : i ≠ x := fun q => by rw [q] at hi; exact hi (hx.trans still.symm)
  cases (inferInstance : Decidable (D i = K i)) with
  | isFalse n =>
      refine ⟨i, i, true, _, [i], nx, hi, Way.start, he, fun z hz => ?_, Or.inr ⟨nx, Or.inl n⟩⟩
      cases hz with
      | head => exact ⟨D, Run.here, toS, n⟩
      | tail _ k => cases k
  | isTrue k =>
      obtain ⟨_, hU, hS, hO⟩ := tracedBack hall same K toS
      obtain ⟨y, l, src, w, m⟩ := hO i (hS i fun q => hi (k.trans q.symm))
      refine ⟨y, i, _, _, l, nx, hi, w, he, fun z hz => hU z (m z hz), ?_⟩
      cases (inferInstance : Decidable (y = x)) with
      | isFalse n => exact Or.inr ⟨n, src⟩
      | isTrue e =>
          refine Or.inl ⟨e, ?_⟩
          rw [full, again, boolNe hi, k, e, had]
          cases K i <;> rfl

/-- If the intact state is at rest and only `x` was taken out, a late return needs a rule with a way
from `x` through other parts, none twice, and back to `x`, whose sign is turned over. Each part on it
was unlike the intact state at some moment on a run to the moment `S` at which `x` can be made, and
the last one before `x` is unlike what it was at the start. -/
theorem lossComesRound [DecidableEq V] {F : (V → Bool) → V → Bool} {all : List V}
    (hall : ∀ z, z ∈ all) (same : ∀ S T, (∀ z, S z = T z) → ∀ z, F S z = F T z)
    {K D : V → Bool} {x : V} (rests : ∀ z, F K z = K z) (had : K x = true) (hx : D x = false)
    (others : ∀ z, z ≠ x → D z = K z) (notNow : F D x = false)
    {T : V → Bool} (r : Run F D T) (back : T x = true) :
    ∃ S, (Run F D S ∧ Run F S T ∧ S x = false ∧ F S x = true) ∧
      ∃ i s e l, i ≠ x ∧ D i ≠ S i ∧ Way F x s i l ∧ Edge F e i x ∧ (s == e) = false ∧
        ∀ z, z ∈ l → ∃ U, Run F D U ∧ Run F U S ∧ U z ≠ K z := by
  obtain ⟨S, hS, y, i, s, e, l, nx, hi, w, he, m, h⟩ :=
    twoWaysBack hall same had hx notNow r back
  refine ⟨S, hS, ?_⟩
  cases h with
  | inl h =>
      have w' := w
      rw [h.1] at w'
      exact ⟨i, s, e, l, nx, hi, w', he, h.2, m⟩
  | inr h =>
      cases h.2 with
      | inl n => exact absurd (others y h.1) n
      | inr n => exact absurd (rests y) n

/-! ## 2. Closing in, whatever the order -/

/-- `Stop` has happened by moment `n`. -/
def By (Stop : Nat → Prop) (n : Nat) : Prop := ∃ m, m ≤ n ∧ Stop m

theorem byLater {Stop : Nat → Prop} {n k : Nat} (h : By Stop n) (hk : n ≤ k) : By Stop k := by
  obtain ⟨m, hm, s⟩ := h
  exact ⟨m, Nat.le_trans hm hk, s⟩

section
variable {G : (V → Bool) → V → Bool} {g : Nat → V → Bool} {Stop : Nat → Prop}
  {B : Nat → V → Bool → Prop}

theorem boxStays (turns : ∀ n, Stop n ∨ ∀ v, g (n + 1) v = g n v ∨ g (n + 1) v = G (g n) v)
    (nest : ∀ k v b, B (k + 1) v b → B k v b)
    (next : ∀ k S, (∀ v, B k v (S v)) → ∀ v, B (k + 1) v (G S v))
    {k n : Nat} (h : ∀ v, B k v (g n v)) :
    ∀ d, By Stop (n + d) ∨ ∀ v, B k v (g (n + d) v)
  | 0 => Or.inr h
  | d + 1 => by
      cases boxStays turns nest next h d with
      | inl s => exact Or.inl (byLater s (Nat.le_succ _))
      | inr q =>
          cases turns (n + d) with
          | inl s => exact Or.inl ⟨n + d, Nat.le_succ _, s⟩
          | inr t =>
              refine Or.inr fun v => ?_
              show B k v (g (n + d + 1) v)
              cases t v with
              | inl e => rw [e]; exact q v
              | inr e => rw [e]; exact nest k v _ (next k _ q v)

theorem spotsStay (turns : ∀ n, Stop n ∨ ∀ v, g (n + 1) v = g n v ∨ g (n + 1) v = G (g n) v)
    (nest : ∀ k v b, B (k + 1) v b → B k v b)
    (next : ∀ k S, (∀ v, B k v (S v)) → ∀ v, B (k + 1) v (G S v))
    {k n : Nat} (h : ∀ v, B k v (g n v)) {l : List V} (hl : ∀ v, v ∈ l → B (k + 1) v (g n v)) :
    ∀ d, By Stop (n + d) ∨ ∀ v, v ∈ l → B (k + 1) v (g (n + d) v)
  | 0 => Or.inr hl
  | d + 1 => by
      cases boxStays turns nest next h d with
      | inl s => exact Or.inl (byLater s (Nat.le_succ _))
      | inr q =>
          cases spotsStay turns nest next h hl d with
          | inl s => exact Or.inl (byLater s (Nat.le_succ _))
          | inr p =>
              cases turns (n + d) with
              | inl s => exact Or.inl ⟨n + d, Nat.le_succ _, s⟩
              | inr t =>
                  refine Or.inr fun v hv => ?_
                  show B (k + 1) v (g (n + d + 1) v)
                  cases t v with
                  | inl e => rw [e]; exact p v hv
                  | inr e => rw [e]; exact next k _ q v

theorem listCloses (turns : ∀ n, Stop n ∨ ∀ v, g (n + 1) v = g n v ∨ g (n + 1) v = G (g n) v)
    (fair : ∀ v n, ∃ m, n ≤ m ∧ (Stop m ∨ g (m + 1) v = G (g m) v))
    (nest : ∀ k v b, B (k + 1) v b → B k v b)
    (next : ∀ k S, (∀ v, B k v (S v)) → ∀ v, B (k + 1) v (G S v))
    {k n : Nat} (h : ∀ v, B k v (g n v)) :
    ∀ l : List V, ∃ n', By Stop n' ∨
      ((∀ v, B k v (g n' v)) ∧ ∀ v, v ∈ l → B (k + 1) v (g n' v))
  | [] => ⟨n, Or.inr ⟨h, fun _ hv => nomatch hv⟩⟩
  | v :: l => by
      obtain ⟨n₁, c⟩ := listCloses turns fair nest next h l
      cases c with
      | inl s => exact ⟨n₁, Or.inl s⟩
      | inr q =>
          obtain ⟨m, hm, c⟩ := fair v n₁
          obtain ⟨d, hd⟩ := Nat.le.dest hm
          rw [← hd] at c
          cases boxStays turns nest next q.1 d with
          | inl s => exact ⟨_, Or.inl s⟩
          | inr b =>
              cases c with
              | inl s => exact ⟨n₁ + d, Or.inl ⟨_, Nat.le_refl _, s⟩⟩
              | inr e =>
                  cases boxStays turns nest next q.1 (d + 1) with
                  | inl s => exact ⟨_, Or.inl s⟩
                  | inr b' =>
                      cases spotsStay turns nest next q.1 q.2 (d + 1) with
                      | inl s => exact ⟨_, Or.inl s⟩
                      | inr p =>
                          refine ⟨n₁ + (d + 1), Or.inr ⟨b', fun w hw => ?_⟩⟩
                          cases hw with
                          | head =>
                              show B (k + 1) v (g (n₁ + d + 1) v)
                              rw [e]; exact next k _ b v
                          | tail _ hw => exact p w hw

/-- Nested boxes, each mapped by the rule into the next. A course in which every part keeps getting
its turn enters each of them, unless `Stop` happens first. -/
theorem boxesClose {all : List V} (hall : ∀ z, z ∈ all)
    (turns : ∀ n, Stop n ∨ ∀ v, g (n + 1) v = g n v ∨ g (n + 1) v = G (g n) v)
    (fair : ∀ v n, ∃ m, n ≤ m ∧ (Stop m ∨ g (m + 1) v = G (g m) v))
    (nest : ∀ k v b, B (k + 1) v b → B k v b)
    (next : ∀ k S, (∀ v, B k v (S v)) → ∀ v, B (k + 1) v (G S v))
    (start : ∀ v, B 0 v (g 0 v)) : ∀ k, ∃ n, By Stop n ∨ ∀ v, B k v (g n v)
  | 0 => ⟨0, Or.inr start⟩
  | k + 1 => by
      obtain ⟨n, c⟩ := boxesClose hall turns fair nest next start k
      cases c with
      | inl s => exact ⟨n, Or.inl s⟩
      | inr q =>
          obtain ⟨n', c⟩ := listCloses turns fair nest next q all
          cases c with
          | inl s => exact ⟨n', Or.inl s⟩
          | inr p => exact ⟨n', Or.inr fun v => p.2 v (hall v)⟩
end

/-! ## 3. Growing until nothing is added -/

theorem grownKeeps (F : (V → Bool) → V → Bool) (S : V → Bool) : ∀ n, Sub S (grown F S n)
  | 0 => subRefl S
  | n + 1 => fun z h => orLeft (grownKeeps F S n z h)

theorem grownInside {F : (V → Bool) → V → Bool} (hF : Helps F) {S C : V → Bool}
    (hS : Sub S C) (hC : Sub (F C) C) : ∀ n, Sub (grown F S n) C
  | 0 => hS
  | n + 1 => fun z h => (orCases h).elim (grownInside hF hS hC n z)
      fun k => hC z (hF _ _ (grownInside hF hS hC n) z k)

theorem grownSettles {F : (V → Bool) → V → Bool} (hF : Helps F) {all : List V}
    (hall : ∀ z, z ∈ all) (S : V → Bool) : ∀ n,
    Sub (F (grown F S n)) (grown F S n) ∨ n ≤ count (grown F S n) all
  | 0 => Or.inr (Nat.zero_le _)
  | n + 1 => by
      have settle : Sub (F (grown F S n)) (grown F S n) →
          Sub (F (grown F S (n + 1))) (grown F S (n + 1)) := fun h z hz =>
        orLeft (h z (hF _ _ (fun w hw => (orCases hw).elim id (h w)) z hz))
      cases grownSettles hF hall S n with
      | inl h => exact Or.inl (settle h)
      | inr h =>
          cases subOrMissing hall (F (grown F S n)) (grown F S n) with
          | inl k => exact Or.inl (settle k)
          | inr k =>
              obtain ⟨z, hz⟩ := k
              exact Or.inr (Nat.le_trans (Nat.succ_le_succ h)
                (countStrict (S := grown F S n) (T := grown F S (n + 1))
                  (fun w hw => orLeft hw) (orRight hz.1) hz.2 all (hall z)))

/-- After as many steps as there are parts, nothing more is added. -/
theorem grownCloses {F : (V → Bool) → V → Bool} (hF : Helps F) {all : List V}
    (hall : ∀ z, z ∈ all) (S : V → Bool) :
    Sub (F (grown F S all.length)) (grown F S all.length) := by
  cases grownSettles hF hall S all.length with
  | inl h => exact h
  | inr h =>
      cases subOrMissing hall (F (grown F S all.length)) (grown F S all.length) with
      | inl k => exact k
      | inr k =>
          obtain ⟨z, hz⟩ := k
          have more := countStrict (S := grown F S all.length) (T := grown F S (all.length + 1))
            (fun w hw => orLeft hw) (orRight hz.1) hz.2 all (hall z)
          exact absurd (Nat.lt_of_le_of_lt h (Nat.lt_of_lt_of_le more (countLe _ all)))
            (Nat.lt_irrefl _)

theorem grownHolds {F : (V → Bool) → V → Bool} (hF : Helps F) {S : V → Bool}
    (hS : Sub S (F S)) : ∀ n, Sub (grown F S n) (F (grown F S n))
  | 0 => hS
  | n + 1 => fun z h => hF _ _ (fun _ k => orLeft k) z
      ((orCases h).elim (grownHolds hF hS n z) id)

theorem stageCloses {F : (V → Bool) → V → Bool} (hF : Helps F) {S : V → Bool}
    (hS : Sub (F S) S) : ∀ n, Sub (F (stage F S n)) (stage F S n)
  | 0 => hS
  | n + 1 => fun z h =>
      have h' := hF _ _ (fun _ k => andLeft k) z h
      andBoth (stageCloses hF hS n z h') h'

theorem bothWays {S T : V → Bool} (h : Sub S T) (k : Sub T S) (z : V) : S z = T z := by
  cases hs : S z with
  | true => exact (h z hs).symm
  | false =>
      cases ht : T z with
      | false => rfl
      | true => exact hs.symm.trans (k z ht)

/-! ## 4. One part and the rest -/

/-- The part `none` has value `b`, the rest are as in `S`. -/
def put (b : Bool) (S : V → Bool) : Option V → Bool
  | none => b
  | some v => S v

/-- How the rest move while `none` has value `b`. -/
def beside (R : (Option V → Bool) → Option V → Bool) (b : Bool) (S : V → Bool) : V → Bool :=
  fun v => R (put b S) (some v)

/-- `true` means unlike the intact state. With `none` held missing, and again with `none` held present,
more unlikeness among the rest never leads to less of it there (`rest`). More of it never makes a
present `none` easier to keep (`lose`). Left free are how the rest bear on remaking a missing `none`,
and how `none` being missing or present bears on the rest. -/
structure Spreads (R : (Option V → Bool) → Option V → Bool) : Prop where
  same : ∀ S T, (∀ z, S z = T z) → ∀ z, R S z = R T z
  rest : ∀ b, Helps (beside R b)
  lose : ∀ S T, Sub S T → R (put false S) none = true → R (put false T) none = true

/-- What comes to be unlike while `none` stays lost. If the intact state is at rest, the loss calls it
forth. -/
def called (R : (Option V → Bool) → Option V → Bool) (all : List V) : V → Bool :=
  grown (beside R true) (fun _ => false) all.length

/-- That, and all that can follow from it once `none` is back. -/
def reached (R : (Option V → Bool) → Option V → Bool) (all : List V) : V → Bool :=
  grown (beside R false) (called R all) all.length

/-- The largest group within `reached` that keeps itself going once `none` is back. One part that keeps
itself counts as a group. -/
def leftOver (R : (Option V → Bool) → Option V → Bool) (all : List V) : V → Bool :=
  core (beside R false) all (reached R all)

/-- An endless course from the loss of `none` alone, in which every part keeps getting its turn. -/
def Course (R : (Option V → Bool) → Option V → Bool) (f : Nat → Option V → Bool) : Prop :=
  (∀ z, f 0 z = put true (fun _ => false) z) ∧ (∀ n, Turn R (f n) (f (n + 1))) ∧
    ∀ z n, ∃ m, n ≤ m ∧ f (m + 1) z = R (f m) z

/-- A state written as the places where it is unlike `K`. -/
def unlike {W : Type u} (K S : W → Bool) : W → Bool := fun z => Bool.xor (K z) (S z)

/-- A making rule written for the places unlike `K`. -/
def aroundIntact {W : Type u} (F : (W → Bool) → W → Bool) (K : W → Bool) :
    (W → Bool) → W → Bool := fun D z => Bool.xor (K z) (F (unlike K D) z)

/-- Written for the places unlike an intact state, a rule has the same moments, and a part takes the
value the rule gives in the one form exactly when it does in the other. -/
theorem unlikeTurns {W : Type u} {F : (W → Bool) → W → Bool}
    (same : ∀ S T, (∀ z, S z = T z) → ∀ z, F S z = F T z) (K S S' : W → Bool) :
    (Turn F S S' ↔ Turn (aroundIntact F K) (unlike K S) (unlike K S')) ∧
      ∀ z, S' z = F S z ↔ unlike K S' z = aroundIntact F K (unlike K S) z := by
  have twice : ∀ z, unlike K (unlike K S) z = S z := fun z => by
    show Bool.xor (K z) (Bool.xor (K z) (S z)) = S z
    cases K z <;> cases S z <;> rfl
  have rule : ∀ z, aroundIntact F K (unlike K S) z = Bool.xor (K z) (F S z) := fun z => by
    show Bool.xor (K z) (F (unlike K (unlike K S)) z) = _
    rw [same _ _ twice z]
  have cancel : ∀ {a b c : Bool}, Bool.xor a b = Bool.xor a c → b = c := by
    intro a b c h; cases a <;> cases b <;> cases c <;> first | rfl | exact Bool.noConfusion h
  refine ⟨⟨fun t => ?_, fun t => ?_⟩, fun z => ⟨fun e => ?_, fun e => ?_⟩⟩
  · refine eitherTurn fun z => ?_
    rw [rule z]
    show Bool.xor (K z) (S' z) = Bool.xor (K z) (S z) ∨ _
    cases turnEither t z with
    | inl e => rw [e]; exact Or.inl rfl
    | inr e => exact Or.inr (by show Bool.xor (K z) (S' z) = _; rw [e])
  · refine eitherTurn fun z => ?_
    cases turnEither t z with
    | inl e => exact Or.inl (cancel e)
    | inr e => rw [rule z] at e; exact Or.inr (cancel e)
  · rw [rule z]
    show Bool.xor (K z) (S' z) = _
    rw [e]
  · rw [rule z] at e
    exact cancel e

section
variable {R : (Option V → Bool) → Option V → Bool}

theorem seen (hR : Spreads R) {S : Option V → Bool} {b : Bool} {T : V → Bool}
    (h : S none = b) (k : ∀ v, S (some v) = T v) (z : Option V) : R S z = R (put b T) z :=
  hR.same _ _ (fun w => match w with
    | none => h
    | some v => k v) z

theorem calledCloses (hR : Spreads R) {all : List V} (hall : ∀ z, z ∈ all) :
    Sub (beside R true (called R all)) (called R all) :=
  grownCloses (hR.rest true) hall _

theorem calledHolds (hR : Spreads R) (all : List V) :
    Sub (called R all) (beside R true (called R all)) :=
  grownHolds (hR.rest true) (fun _ h => Bool.noConfusion h) _

theorem reachedCloses (hR : Spreads R) {all : List V} (hall : ∀ z, z ∈ all) :
    Sub (beside R false (reached R all)) (reached R all) :=
  grownCloses (hR.rest false) hall _

theorem leftRests (hR : Spreads R) {all : List V} (hall : ∀ z, z ∈ all) (v : V) :
    beside R false (leftOver R all) v = leftOver R all v :=
  bothWays (stageCloses (hR.rest false) (reachedCloses hR hall) _)
    (coreHolds (hR.rest false) hall _) v

/-- While `none` is lost the rest stay within what the loss calls forth. -/
theorem withinCalled (hR : Spreads R) {all : List V} (hall : ∀ z, z ∈ all)
    (hold : R (put false (reached R all)) none = false) {f : Nat → Option V → Bool}
    (c : Course R f) : ∀ n,
    (f n none = true ∧ Sub (fun v => f n (some v)) (called R all)) ∨
      (f n none = false ∧ Sub (fun v => f n (some v)) (reached R all))
  | 0 => Or.inl ⟨c.1 none, fun v h => Bool.noConfusion ((c.1 (some v)).symm.trans h)⟩
  | n + 1 => by
      have t := c.2.1 n
      cases withinCalled hR hall hold c n with
      | inl q =>
          have inside : Sub (fun v => f (n + 1) (some v)) (called R all) := fun v h => by
            cases turnEither t (some v) with
            | inl e => exact q.2 v (e.symm.trans h)
            | inr e =>
                rw [seen hR q.1 (fun _ => rfl) (some v)] at e
                exact calledCloses hR hall v (hR.rest true _ _ q.2 v (e.symm.trans h))
          cases h : f (n + 1) none with
          | true => exact Or.inl ⟨rfl, inside⟩
          | false => exact Or.inr ⟨rfl, subTrans inside (grownKeeps _ _ _)⟩
      | inr q =>
          refine Or.inr ⟨?_, fun v h => ?_⟩
          · cases turnEither t none with
            | inl e => exact e.trans q.1
            | inr e =>
                rw [seen hR q.1 (fun _ => rfl) none] at e
                cases h : R (put false fun v => f n (some v)) none with
                | false => exact e.trans h
                | true => exact Bool.noConfusion (hold.symm.trans (hR.lose _ _ q.2 h))
          · cases turnEither t (some v) with
            | inl e => exact q.2 v (e.symm.trans h)
            | inr e =>
                rw [seen hR q.1 (fun _ => rfl) (some v)] at e
                exact reachedCloses hR hall v (hR.rest false _ _ q.2 v (e.symm.trans h))

/-- If what the loss calls forth lets `none` be remade, every such course brings it back. -/
theorem comesBack (hR : Spreads R) {all : List V} (hall : ∀ z, z ∈ all)
    (heal : R (put true (called R all)) none = false) {f : Nat → Option V → Bool}
    (c : Course R f) : ∃ n, f n none = false := by
  have turns : ∀ n, f n none = false ∨ ∀ v, f (n + 1) (some v) = f n (some v) ∨
      f (n + 1) (some v) = beside R true (fun w => f n (some w)) v := fun n => by
    cases h : f n none with
    | false => exact Or.inl rfl
    | true =>
        refine Or.inr fun v => ?_
        cases turnEither (c.2.1 n) (some v) with
        | inl e => exact Or.inl e
        | inr e => exact Or.inr (e.trans (seen hR h (fun _ => rfl) (some v)))
  have fair : ∀ v n, ∃ m, n ≤ m ∧ (f m none = false ∨
      f (m + 1) (some v) = beside R true (fun w => f m (some w)) v) := fun v n => by
    obtain ⟨m, hm, e⟩ := c.2.2 (some v) n
    refine ⟨m, hm, ?_⟩
    cases h : f m none with
    | false => exact Or.inl rfl
    | true => exact Or.inr (e.trans (seen hR h (fun _ => rfl) (some v)))
  let B : Nat → V → Bool → Prop := fun k v b =>
    (grown (beside R true) (fun _ => false) k v = true → b = true) ∧
      (b = true → called R all v = true)
  have nest : ∀ k v b, B (k + 1) v b → B k v b := fun _ _ _ h =>
    ⟨fun g => h.1 (orLeft g), h.2⟩
  have next : ∀ k S, (∀ v, B k v (S v)) → ∀ v, B (k + 1) v (beside R true S v) := fun k S h v =>
    ⟨fun g => hR.rest true _ _ (fun w => (h w).1) v
        ((orCases g).elim
          (grownHolds (hR.rest true) (fun _ h => Bool.noConfusion h) k v) id),
      fun g => calledCloses hR hall v (hR.rest true _ _ (fun w => (h w).2) v g)⟩
  have start : ∀ v, B 0 v (f 0 (some v)) := fun v =>
    ⟨fun g => Bool.noConfusion g, fun g => Bool.noConfusion ((c.1 (some v)).symm.trans g)⟩
  obtain ⟨n, h⟩ := boxesClose (g := fun n v => f n (some v)) (Stop := fun n => f n none = false)
    hall turns fair nest next start all.length
  cases h with
  | inl s =>
      obtain ⟨m, _, s⟩ := s
      exact ⟨m, s⟩
  | inr q =>
      obtain ⟨m, hm, e⟩ := c.2.2 none n
      obtain ⟨d, hd⟩ := Nat.le.dest hm
      rw [← hd] at e
      cases boxStays (g := fun n v => f n (some v)) (Stop := fun n => f n none = false)
          turns nest next q d with
      | inl s =>
          obtain ⟨m, _, s⟩ := s
          exact ⟨m, s⟩
      | inr p =>
          cases h : f (n + d) none with
          | false => exact ⟨n + d, h⟩
          | true =>
              refine ⟨n + d + 1, e.trans ((seen hR h (fun v => ?_) none).trans heal)⟩
              exact bothWays (S := fun v => f (n + d) (some v)) (T := called R all)
                (fun w => (p w).2) (fun w => (p w).1) v

/-- And if it then stays, it is back for good, and what remains lies in `leftOver`. -/
theorem onlyLeftOver (hR : Spreads R) {all : List V} (hall : ∀ z, z ∈ all)
    (heal : R (put true (called R all)) none = false)
    (hold : R (put false (reached R all)) none = false) {f : Nat → Option V → Bool}
    (c : Course R f) : ∃ n, ∀ m, n ≤ m →
      f m none = false ∧ Sub (fun v => f m (some v)) (leftOver R all) := by
  obtain ⟨a, ha⟩ := comesBack hR hall heal c
  have within : ∀ n, f n none = false → Sub (fun v => f n (some v)) (reached R all) :=
    fun n h => by
      cases withinCalled hR hall hold c n with
      | inl q => exact Bool.noConfusion (h.symm.trans q.1)
      | inr q => exact q.2
  have back : ∀ d, f (a + d) none = false := fun d => by
    induction d with
    | zero => exact ha
    | succ d ih =>
        cases turnEither (c.2.1 (a + d)) none with
        | inl e => exact e.trans ih
        | inr e =>
            rw [seen hR ih (fun _ => rfl) none] at e
            cases h : R (put false fun v => f (a + d) (some v)) none with
            | false => exact e.trans h
            | true =>
                exact Bool.noConfusion (hold.symm.trans (hR.lose _ _ (within _ ih) h))
  have turns : ∀ n, False ∨ ∀ v, f (a + (n + 1)) (some v) = f (a + n) (some v) ∨
      f (a + (n + 1)) (some v) = beside R false (fun w => f (a + n) (some w)) v := fun n =>
    Or.inr fun v => (turnEither (c.2.1 (a + n)) (some v)).imp id
      (fun e => e.trans (seen hR (back n) (fun _ => rfl) (some v)))
  have fair : ∀ v n, ∃ m, n ≤ m ∧ (False ∨
      f (a + (m + 1)) (some v) = beside R false (fun w => f (a + m) (some w)) v) :=
    fun v n => by
      obtain ⟨m, hm, e⟩ := c.2.2 (some v) (a + n)
      obtain ⟨d, hd⟩ := Nat.le.dest hm
      have hd' : a + (n + d) = m := (Nat.add_assoc a n d).symm.trans hd
      rw [← hd'] at e
      exact ⟨n + d, Nat.le_add_right n d,
        Or.inr (e.trans (seen hR (back (n + d)) (fun _ => rfl) (some v)))⟩
  let B : Nat → V → Bool → Prop := fun k v b =>
    b = true → stage (beside R false) (reached R all) k v = true
  have nest : ∀ k v b, B (k + 1) v b → B k v b := fun _ _ _ h g => andLeft (h g)
  have next : ∀ k S, (∀ v, B k v (S v)) → ∀ v, B (k + 1) v (beside R false S v) :=
    fun k S h v g =>
      have g' := hR.rest false _ _ h v g
      andBoth (stageCloses (hR.rest false) (reachedCloses hR hall) k v g') g'
  obtain ⟨n, h⟩ := boxesClose (g := fun n v => f (a + n) (some v)) (Stop := fun _ => False)
    hall turns fair nest next (fun v => within a ha v) all.length
  have never : ∀ {n}, ¬ By (fun _ => False) n := fun h => by
    obtain ⟨_, _, s⟩ := h; exact s
  cases h with
  | inl s => exact absurd s never
  | inr q =>
      refine ⟨a + n, fun m hm => ?_⟩
      obtain ⟨d, hd⟩ := Nat.le.dest hm
      have hd' : a + (n + d) = m := (Nat.add_assoc a n d).symm.trans hd
      rw [← hd']
      refine ⟨back _, fun v => ?_⟩
      cases boxStays (g := fun n v => f (a + n) (some v)) (Stop := fun _ => False)
          turns nest next q d with
      | inl s => exact absurd s never
      | inr p => exact p v

/-! ## 5. Courses that do not go back -/

/-- Three ways to spend a moment. -/
inductive Act
  | grow
  | trim
  | turn

/-- `grow` adds to the rest all the rule gives, `trim` drops from them all it does not give, and
`turn` lets only `none` move. -/
def doAct (R : (Option V → Bool) → Option V → Bool) : Act → (Option V → Bool) → Option V → Bool
  | .grow, S => put (S none) fun v => S (some v) || R S (some v)
  | .trim, S => put (S none) fun v => S (some v) && R S (some v)
  | .turn, S => put (R S none) fun v => S (some v)

theorem actTurn (a : Act) (S : Option V → Bool) : Turn R S (doAct R a S) := by
  refine eitherTurn fun z => ?_
  cases z with
  | none =>
      cases a with
      | grow => exact Or.inl rfl
      | trim => exact Or.inl rfl
      | turn => exact Or.inr rfl
  | some v =>
      cases a with
      | grow =>
          show (S (some v) || R S (some v)) = _ ∨ (S (some v) || R S (some v)) = _
          cases S (some v) with
          | true => exact Or.inl rfl
          | false => exact Or.inr rfl
      | trim =>
          show (S (some v) && R S (some v)) = _ ∨ (S (some v) && R S (some v)) = _
          cases S (some v) with
          | true => exact Or.inr rfl
          | false => exact Or.inl rfl
      | turn => exact Or.inl rfl

/-- Do what is listed; when the list is empty wait one moment and take up `plan`. -/
def follow (R : (Option V → Bool) → Option V → Bool) (plan : List Act) :
    Nat → List Act → (Option V → Bool) → Option V → Bool
  | 0, _, S => S
  | n + 1, [], S => follow R plan n plan S
  | n + 1, a :: l, S => follow R plan n l (doAct R a S)

theorem followTurn (plan : List Act) : ∀ (n : Nat) (l : List Act) (S : Option V → Bool),
    Turn R (follow R plan n l S) (follow R plan (n + 1) l S)
  | 0, [], _ => eitherTurn fun _ => Or.inl rfl
  | 0, a :: _, S => actTurn a S
  | n + 1, [], S => followTurn plan n plan S
  | n + 1, a :: l, S => followTurn plan n l (doAct R a S)

theorem followRun (plan : List Act) (l : List Act) (S : Option V → Bool) :
    ∀ n, Run R S (follow R plan n l S)
  | 0 => Run.here
  | n + 1 => Run.next (followRun plan l S n) (followTurn plan n l S)

def doAll (R : (Option V → Bool) → Option V → Bool) : List Act → (Option V → Bool) → Option V → Bool
  | [], S => S
  | a :: l, S => doAll R l (doAct R a S)

theorem doAllThen (r : List Act) : ∀ (l : List Act) (S : Option V → Bool),
    doAll R (l ++ r) S = doAll R r (doAll R l S)
  | [], _ => rfl
  | a :: l, S => doAllThen r l (doAct R a S)

theorem followAll (plan : List Act) (n : Nat) (r : List Act) :
    ∀ (l : List Act) (S : Option V → Bool),
      follow R plan (n + l.length) (l ++ r) S = follow R plan n r (doAll R l S)
  | [], _ => rfl
  | a :: l, S => followAll plan n r l (doAct R a S)

/-- The same act `n` times. -/
def again (a : Act) : Nat → List Act
  | 0 => []
  | n + 1 => a :: again a n

theorem againLast (a : Act) : ∀ (n : Nat) (S : Option V → Bool),
    doAll R (again a (n + 1)) S = doAct R a (doAll R (again a n) S)
  | 0, _ => rfl
  | n + 1, S => againLast a n (doAct R a S)

theorem growAgain (hR : Spreads R) {S : Option V → Bool} {b : Bool} {T : V → Bool}
    (h : S none = b) (k : ∀ v, S (some v) = T v) : ∀ n,
    doAll R (again .grow n) S none = b ∧
      ∀ v, doAll R (again .grow n) S (some v) = grown (beside R b) T n v
  | 0 => ⟨h, k⟩
  | n + 1 => by
      obtain ⟨h', k'⟩ := growAgain hR h k n
      rw [againLast]
      refine ⟨h', fun v => ?_⟩
      show (doAll R (again .grow n) S (some v) || R (doAll R (again .grow n) S) (some v)) =
        (grown (beside R b) T n v || beside R b (grown (beside R b) T n) v)
      rw [k' v, seen hR h' k' (some v)]
      rfl

theorem trimAgain (hR : Spreads R) {S : Option V → Bool} {b : Bool} {T : V → Bool}
    (h : S none = b) (k : ∀ v, S (some v) = T v) : ∀ n,
    doAll R (again .trim n) S none = b ∧
      ∀ v, doAll R (again .trim n) S (some v) = stage (beside R b) T n v
  | 0 => ⟨h, k⟩
  | n + 1 => by
      obtain ⟨h', k'⟩ := trimAgain hR h k n
      rw [againLast]
      refine ⟨h', fun v => ?_⟩
      show (doAll R (again .trim n) S (some v) && R (doAll R (again .trim n) S) (some v)) =
        (stage (beside R b) T n v && beside R b (stage (beside R b) T n) v)
      rw [k' v, seen hR h' k' (some v)]
      rfl

/-- Settle with `none` as it is. -/
def settle (n : Nat) : List Act := again .grow n ++ again .trim n

/-- Where the rest settle from `T` while `none` is lost. -/
def lostRest (R : (Option V → Bool) → Option V → Bool) (all : List V) (T : V → Bool) : V → Bool :=
  core (beside R true) all (grown (beside R true) T all.length)

theorem settleTo (hR : Spreads R) (all : List V) {S : Option V → Bool} {T : V → Bool}
    (h : S none = true) (k : ∀ v, S (some v) = T v) :
    doAll R (settle all.length) S none = true ∧
      ∀ v, doAll R (settle all.length) S (some v) = lostRest R all T v := by
  obtain ⟨h₁, k₁⟩ := growAgain hR h k all.length
  have q := trimAgain hR h₁ k₁ all.length
  have e : doAll R (settle all.length) S = _ := doAllThen (again .trim all.length) _ S
  rw [e]
  exact q

theorem lostRests (hR : Spreads R) {all : List V} (hall : ∀ z, z ∈ all) (T : V → Bool) (v : V) :
    beside R true (lostRest R all T) v = lostRest R all T v :=
  bothWays (stageCloses (hR.rest true) (grownCloses (hR.rest true) hall _) _)
    (coreHolds (hR.rest true) hall _) v

theorem lostAbove (hR : Spreads R) (all : List V) (T : V → Bool) :
    Sub (called R all) (lostRest R all T) :=
  kept (hR.rest true) (calledHolds hR all)
    (grownMono (hR.rest true) (fun _ h => Bool.noConfusion h) _) (stageRun _ _ _)

/-- Settle, let `none` move, grow, let `none` move. -/
def round (n : Nat) : List Act := settle n ++ (.turn :: (again .grow n ++ [.turn]))

/-- One round from a state in which `none` is lost. It ends with `none` lost again, if the settled
rest do not let it be remade or if it does not stay under all that can follow. In the first case the
rest end as they settled. -/
theorem roundEnds (hR : Spreads R) {all : List V} (hall : ∀ z, z ∈ all) {S : Option V → Bool}
    {T : V → Bool} (h : S none = true) (k : ∀ v, S (some v) = T v) :
    (R (put true (lostRest R all T)) none = true →
      doAll R (round all.length) S none = true ∧
        ∀ v, doAll R (round all.length) S (some v) = lostRest R all T v) ∧
    (R (put false (reached R all)) none = true →
      doAll R (round all.length) S none = true) := by
  obtain ⟨h₁, k₁⟩ := settleTo hR all h k
  have e : doAll R (round all.length) S =
      doAct R .turn (doAll R (again .grow all.length)
        (doAct R .turn (doAll R (settle all.length) S))) := by
    show doAll R (settle all.length ++ _) S = _
    rw [doAllThen]
    exact doAllThen [.turn] (again .grow all.length) _
  have now : R (doAll R (settle all.length) S) none = R (put true (lostRest R all T)) none :=
    seen hR h₁ k₁ none
  have first : R (put true (lostRest R all T)) none = true →
      doAll R (round all.length) S none = true ∧
        ∀ v, doAll R (round all.length) S (some v) = lostRest R all T v := fun g => by
    obtain ⟨h₂, k₂⟩ := growAgain hR (S := doAct R .turn (doAll R (settle all.length) S))
      (b := true) (T := lostRest R all T) (now.trans g) k₁ all.length
    have idle : ∀ v, grown (beside R true) (lostRest R all T) all.length v = lostRest R all T v :=
      bothWays (grownInside (hR.rest true) (subRefl _)
        (fun v q => (lostRests hR hall T v).symm.trans q) _) (grownKeeps _ _ _)
    rw [e]
    exact ⟨(seen hR h₂ (fun v => (k₂ v).trans (idle v)) none).trans g,
      fun v => (k₂ v).trans (idle v)⟩
  refine ⟨first, fun g => ?_⟩
  cases b : R (put true (lostRest R all T)) none with
  | true => exact (first b).1
  | false =>
      obtain ⟨h₂, k₂⟩ := growAgain hR (S := doAct R .turn (doAll R (settle all.length) S))
        (b := false) (T := lostRest R all T) (now.trans b) k₁ all.length
      rw [e]
      exact (seen hR h₂ k₂ none).trans
        (hR.lose _ _ (grownMono (hR.rest false) (lostAbove hR all T) _) g)

/-- If a round leads from `Inv` to `Inv`, and `Inv` says that `none` is lost, then there is a course
that never settles with `none` back. -/
theorem neverSettles (hR : Spreads R) {all : List V} (hall : ∀ z, z ∈ all)
    (Inv : (Option V → Bool) → Prop) (lost : ∀ S, Inv S → S none = true)
    (keep : ∀ S, Inv S → Inv (doAll R (round all.length) S))
    (start : Inv (put true fun _ => false)) :
    ∃ f, Course R f ∧ ∀ n, ∃ m, n ≤ m ∧ f m none = true := by
  have rounds : ∀ k S, Inv S → ∃ m S', k ≤ m ∧ Inv S' ∧ ∀ n,
      follow R (round all.length) (n + m) (round all.length) S =
        follow R (round all.length) n (round all.length) S' := by
    intro k
    induction k with
    | zero => exact fun S h => ⟨0, S, Nat.le_refl 0, h, fun _ => rfl⟩
    | succ k ih =>
        intro S h
        obtain ⟨m, S', hm, h', q⟩ := ih _ (keep S h)
        refine ⟨m + 1 + (round all.length).length, S',
          Nat.le_trans (Nat.succ_le_succ hm) (Nat.le_add_right _ _), h', fun n => ?_⟩
        have one : ∀ (l : List Act) (S : Option V → Bool) (n : Nat),
            follow R (round all.length) (n + l.length) l S =
              follow R (round all.length) n [] (doAll R l S) := by
          intro l
          induction l with
          | nil => exact fun _ _ => rfl
          | cons a l il => exact fun S n => il (doAct R a S) n
        rw [← Nat.add_assoc, one]
        exact q n
  refine ⟨fun n => follow R (round all.length) n (round all.length) (put true fun _ => false),
    ⟨fun _ => rfl, fun n => followTurn _ n _ _, fun z n => ?_⟩, fun n => ?_⟩
  · obtain ⟨m, S', hm, h', q⟩ := rounds n _ start
    refine ⟨(settle all.length).length + m, Nat.le_trans hm (Nat.le_add_left _ _), ?_⟩
    obtain ⟨h₁, k₁⟩ := settleTo hR all (T := fun v => S' (some v)) (lost S' h') (fun _ => rfl)
    have a₀ := q (settle all.length).length
    have a₁ := q ((settle all.length).length + 1)
    have b₀ := followAll (R := R) (round all.length) 0
      (.turn :: (again .grow all.length ++ [.turn])) (settle all.length) S'
    have b₁ := followAll (R := R) (round all.length) 1
      (.turn :: (again .grow all.length ++ [.turn])) (settle all.length) S'
    rw [Nat.zero_add] at b₀
    rw [Nat.add_comm] at b₁
    have c₀ := a₀.trans b₀
    have c₁ := a₁.trans b₁
    rw [Nat.add_right_comm] at c₁
    show follow R (round all.length) ((settle all.length).length + m + 1) _ _ z =
      R (follow R (round all.length) ((settle all.length).length + m) _ _) z
    rw [c₀, c₁]
    cases z with
    | none => rfl
    | some v =>
        show doAll R (settle all.length) S' (some v) = R (doAll R (settle all.length) S') (some v)
        rw [seen hR h₁ k₁ (some v)]
        exact (k₁ v).trans (lostRests hR hall _ v).symm
  · obtain ⟨m, S', hm, h', q⟩ := rounds n _ start
    refine ⟨m, hm, ?_⟩
    have e := q 0
    rw [Nat.zero_add] at e
    exact (congrFun e none).trans (lost S' h')

/-- Bring `none` back, let everything follow that can, and then let go all that does not keep itself
going. -/
def homeward (n : Nat) : List Act :=
  again .grow n ++ (.turn :: (again .grow n ++ again .trim n))

theorem homewardEnds (hR : Spreads R) (all : List V)
    (heal : R (put true (called R all)) none = false) (z : Option V) :
    doAll R (homeward all.length) (put true fun _ => false) z = put false (leftOver R all) z := by
  obtain ⟨h₁, k₁⟩ := growAgain hR (S := put true fun _ => false) (b := true)
    (T := fun _ : V => false) rfl (fun _ => rfl) all.length
  obtain ⟨h₂, k₂⟩ := growAgain hR
    (S := doAct R .turn (doAll R (again .grow all.length) (put true fun _ => false)))
    (b := false) (T := called R all) ((seen hR h₁ k₁ none).trans heal) k₁ all.length
  obtain ⟨h₃, k₃⟩ := trimAgain hR h₂ k₂ all.length
  have e : doAll R (homeward all.length) (put true fun _ => false) =
      doAll R (again .trim all.length) (doAll R (again .grow all.length)
        (doAct R .turn (doAll R (again .grow all.length) (put true fun _ => false)))) := by
    show doAll R (again .grow all.length ++ _) _ = _
    rw [doAllThen]
    exact doAllThen (again .trim all.length) (again .grow all.length) _
  rw [e]
  cases z with
  | none => exact h₃
  | some v => exact k₃ v

theorem homewardRests (hR : Spreads R) {all : List V} (hall : ∀ z, z ∈ all)
    (hold : R (put false (reached R all)) none = false) (z : Option V) :
    R (put false (leftOver R all)) z = put false (leftOver R all) z := by
  cases z with
  | some v => exact leftRests hR hall v
  | none =>
      show R (put false (leftOver R all)) none = false
      cases h : R (put false (leftOver R all)) none with
      | false => rfl
      | true => exact Bool.noConfusion (hold.symm.trans (hR.lose _ _ (stageSub _ _ _) h))

theorem followRests (hR : Spreads R) {W : Option V → Bool} (rests : ∀ z, R W z = W z)
    (plan : List Act) : ∀ (n : Nat) (l : List Act) (S : Option V → Bool), (∀ z, S z = W z) →
      ∀ z, follow R plan n l S z = W z
  | 0, _, _, h => h
  | n + 1, [], S, h => followRests hR rests plan n plan S h
  | n + 1, a :: l, S, h => followRests hR rests plan n l (doAct R a S) fun z =>
      (turnEither (actTurn a S) z).elim (fun e => e.trans (h z))
        fun e => e.trans ((hR.same _ _ h z).trans (rests z))

/-- If `none` comes back and stays, one course ends at rest with all of `leftOver` left. -/
theorem courseWithLeft (hR : Spreads R) {all : List V} (hall : ∀ z, z ∈ all)
    (heal : R (put true (called R all)) none = false)
    (hold : R (put false (reached R all)) none = false) :
    ∃ f, Course R f ∧ ∀ n, ∃ m, n ≤ m ∧ ∀ z, f m z = put false (leftOver R all) z := by
  have late : ∀ n z, follow R [] (n + (homeward all.length).length) (homeward all.length)
      (put true fun _ => false) z = put false (leftOver R all) z := fun n z => by
    have one : ∀ (l : List Act) (S : Option V → Bool),
        follow R [] (n + l.length) l S = follow R [] n [] (doAll R l S) := by
      intro l
      induction l with
      | nil => exact fun _ => rfl
      | cons a l il => exact fun S => il (doAct R a S)
    rw [one]
    exact followRests hR (homewardRests hR hall hold) [] n [] _ (homewardEnds hR all heal) z
  refine ⟨fun n => follow R [] n (homeward all.length) (put true fun _ => false),
    ⟨fun _ => rfl, fun n => followTurn _ n _ _, fun z n => ?_⟩,
    fun n => ⟨_, Nat.le_add_right _ _, late n⟩⟩
  refine ⟨n + (homeward all.length).length, Nat.le_add_right _ _, ?_⟩
  have e := late (n + 1) z
  rw [Nat.add_right_comm] at e
  exact e.trans ((homewardRests hR hall hold z).symm.trans
    (hR.same _ _ (fun w => (late n w).symm) z))

/-! ## 6. When everything goes back, and what is left when it does not -/

/-- For a rule that `Spreads`. After the loss of `none`, every endless course in which each part keeps
getting its turn ends in the intact state exactly when what the loss calls forth lets `none` be
remade, `none` then stays under that and under all that follows from it, and nothing in all this
keeps itself going once `none` is back. -/
theorem goesBackEntirelyIff (hR : Spreads R) {all : List V} (hall : ∀ z, z ∈ all) :
    (∀ f, Course R f → ∃ n, ∀ m, n ≤ m → ∀ z, f m z = false) ↔
      R (put true (called R all)) none = false ∧ R (put false (reached R all)) none = false ∧
        ∀ v, leftOver R all v = false := by
  constructor
  · intro h
    have no : ¬ ∃ f, Course R f ∧ ∀ n, ∃ m, n ≤ m ∧ f m none = true := fun q => by
      obtain ⟨f, c, l⟩ := q
      obtain ⟨n, hn⟩ := h f c
      obtain ⟨m, hm, e⟩ := l n
      exact Bool.noConfusion ((hn m hm none).symm.trans e)
    have heal : R (put true (called R all)) none = false := by
      cases b : R (put true (called R all)) none with
      | false => rfl
      | true =>
          refine absurd (neverSettles hR hall
            (fun S => S none = true ∧ Sub (fun v => S (some v)) (called R all))
            (fun _ h => h.1) (fun S h => ?_) ⟨rfl, fun _ h => Bool.noConfusion h⟩) no
          have same : ∀ v, lostRest R all (fun v => S (some v)) v = called R all v :=
            bothWays (subTrans (stageSub _ _ _)
              (grownInside (hR.rest true) h.2 (calledCloses hR hall) _)) (lostAbove hR all _)
          have q := (roundEnds hR hall (T := fun v => S (some v)) h.1 (fun _ => rfl)).1
            ((seen hR (S := put true (lostRest R all fun v => S (some v))) rfl same none).trans b)
          exact ⟨q.1, fun v g => (same v).symm.trans ((q.2 v).symm.trans g)⟩
    have hold : R (put false (reached R all)) none = false := by
      cases b : R (put false (reached R all)) none with
      | false => rfl
      | true =>
          exact absurd (neverSettles hR hall (fun S => S none = true) (fun _ h => h)
            (fun S h => (roundEnds hR hall (T := fun v => S (some v)) h (fun _ => rfl)).2 b)
            rfl) no
    refine ⟨heal, hold, fun v => ?_⟩
    obtain ⟨f, c, l⟩ := courseWithLeft hR hall heal hold
    obtain ⟨n, hn⟩ := h f c
    obtain ⟨m, hm, e⟩ := l n
    exact (e (some v)).symm.trans (hn m hm (some v))
  · intro h f c
    obtain ⟨n, hn⟩ := onlyLeftOver hR hall h.1 h.2.1 c
    refine ⟨n, fun m hm z => ?_⟩
    cases z with
    | none => exact (hn m hm).1
    | some v =>
        cases b : f m (some v) with
        | false => rfl
        | true => exact ((hn m hm).2 v b).symm.trans (h.2.2 v)

/-- If `none` can be remade by what its loss calls forth and then stays, every such course brings it
back for good and leaves nothing outside `leftOver`; and some run ends at rest with all of `leftOver`
left. -/
theorem whatIsLeft (hR : Spreads R) {all : List V} (hall : ∀ z, z ∈ all)
    (heal : R (put true (called R all)) none = false)
    (hold : R (put false (reached R all)) none = false) :
    (∀ f, Course R f → ∃ n, ∀ m, n ≤ m →
      f m none = false ∧ Sub (fun v => f m (some v)) (leftOver R all)) ∧
    ∃ T, Run R (put true fun _ => false) T ∧ (∀ z, T z = put false (leftOver R all) z) ∧
      ∀ z, R T z = T z := by
  refine ⟨fun f c => onlyLeftOver hR hall heal hold c,
    doAll R (homeward all.length) (put true fun _ => false), ?_, homewardEnds hR all heal,
    fun z => ?_⟩
  · have one : ∀ (l : List Act) (S : Option V → Bool),
        follow R [] (0 + l.length) l S = doAll R l S := by
      intro l
      induction l with
      | nil => exact fun _ => rfl
      | cons a l il => exact fun S => il (doAct R a S)
    rw [← one]
    exact followRun [] _ _ _
  · exact (hR.same _ _ (homewardEnds hR all heal) z).trans
      ((homewardRests hR hall hold z).trans (homewardEnds hR all heal z).symm)

/-! ## 7. What holds up what is left -/

/-- A way of `n` links back from one part to another through parts of `U`. A link means that in some state,
putting in the one part and changing nothing else turns the next from not made to made; the one part need
not be enough by itself. This is `Link.Way`, with the rule's own links. -/
abbrev HeldUp (F : (V → Bool) → V → Bool) (U : V → Bool) : Nat → V → V → Prop :=
  Kernel.Link.Way (fun j i => Edge F true i j) fun z => U z = true

/-- **Held up by a round.** Take finitely many parts and a group that the rule keeps going (`up`). Followed
back from any of its parts, what holds it up comes, within as many links as there are parts, to a part
that is made though nothing is there, or it comes round. -/
theorem heldByRound [DecidableEq V] {F : (V → Bool) → V → Bool} {all : List V}
    (hall : ∀ z, z ∈ all) (same : ∀ S T, (∀ z, S z = T z) → ∀ z, F S z = F T z) {U : V → Bool}
    (up : Sub U (F U)) {v : V} (hv : U v = true) :
    (∃ k z, k < all.length ∧ HeldUp F U k v z ∧ F (fun _ => false) z = true) ∨
      ∃ p q d, p + (q + 1) ≤ all.length ∧ HeldUp F U p v d ∧ HeldUp F U (q + 1) d d := by
  have next : Accounted (fun j i => Edge F true i j) (fun z => U z = true)
      (fun z => F (fun _ => false) z = true) := fun j hj => by
    cases b : F (fun _ => false) j with
    | true => exact .inl b
    | false =>
      have made : F (mix (fun _ => false) U all) j = true :=
        (same _ _ (fun z => mixIn _ U all z (hall z)) j).trans (up j hj)
      obtain ⟨i, d, e, _⟩ := oneTurns same (fun _ => false) U j all
        fun q => Bool.noConfusion ((b.symm.trans q).trans made)
      have hi : U i = true := (boolNe d)
      rw [hi, made] at e
      exact .inr ⟨i, e, hi⟩
  cases lateOrRound next (fun z => z) (fun _ d _ => hall d) hv with
  | inl h => exact .inl h
  | inr h =>
    obtain ⟨p, q, d, d', le, w, r, e⟩ := h
    cases (show d = d' from e)
    exact .inr ⟨p, q, d, le, w, r⟩

/-- **When nothing is left.** Suppose that with `none` back and nothing else unlike, the rest stay as they
are, and that no round of links lies among the changes the loss can bring on, before the part is back or
after (`reached`). Then none of these changes keep themselves going (`leftOver` is empty), which is the
third condition of `goesBackEntirelyIff`; it says nothing of the other two. The converse fails: such a
round need not hold anything up. -/
theorem nothingLeft [DecidableEq V] (hR : Spreads R) {all : List V} (hall : ∀ z, z ∈ all)
    (still : ∀ v, beside R false (fun _ => false) v = false)
    (none : ∀ d q, ¬ HeldUp (beside R false) (reached R all) (q + 1) d d) (v : V) :
    leftOver R all v = false := by
  cases b : leftOver R all v with
  | false => rfl
  | true =>
    have same : ∀ S T : V → Bool, (∀ z, S z = T z) → ∀ z, beside R false S z = beside R false T z :=
      fun S T h z => hR.same (put false S) (put false T)
        (fun w => match w with | .none => rfl | some u => h u) (some z)
    cases heldByRound hall same (coreHolds (hR.rest false) hall (reached R all)) b with
    | inl h => obtain ⟨_, z, _, _, m⟩ := h; exact Bool.noConfusion ((still z).symm.trans m)
    | inr h => obtain ⟨_, q, d, _, _, r⟩ := h; exact absurd (r.imp (stageSub _ _ _)) (none d q)
end

/-! ## 8. The next loss -/

/-- Two parts beside the one that is lost. -/
inductive Aid
  | first
  | second

/-- `first` appears when `none` is lost, stays once it is there, and lets `none` be remade. -/
def ready (S : Option Aid → Bool) : Option Aid → Bool
  | none => S none && !S (some .first)
  | some .first => S none || S (some .first)
  | some .second => false

/-- `second` appears when `none` is lost and lets it be remade, unless `first` is there. Once `none`
is back `first` can follow `second`. If it does so before `second` goes, the two keep each other;
otherwise both go. -/
def jammed (S : Option Aid → Bool) : Option Aid → Bool
  | none => S none && (!S (some .second) || S (some .first))
  | some .first => S (some .second) && (!S none || S (some .first))
  | some .second => S none || (S (some .first) && S (some .second))

theorem readySpreads : Spreads ready := by
  refine ⟨fun S T h z => ?_, fun b S T h v => ?_, fun S T _ h => Bool.noConfusion h⟩
  · cases z with
    | none => show (S none && !S _) = (T none && !T _); rw [h, h]
    | some v =>
        cases v with
        | first => show (S none || S _) = (T none || T _); rw [h, h]
        | second => rfl
  · cases v with
    | first => exact fun q => (orCases q).elim orLeft fun k => orRight (h .first k)
    | second => exact fun q => Bool.noConfusion q

theorem jammedSpreads : Spreads jammed := by
  refine ⟨fun S T h z => ?_, fun b S T h v => ?_, fun S T _ h => Bool.noConfusion h⟩
  · cases z with
    | none =>
        show (S none && (!S (some .second) || S (some .first))) =
          (T none && (!T (some .second) || T (some .first)))
        rw [h none, h (some .second), h (some .first)]
    | some v =>
        cases v with
        | first =>
            show (S (some .second) && (!S none || S (some .first))) =
              (T (some .second) && (!T none || T (some .first)))
            rw [h none, h (some .second), h (some .first)]
        | second =>
            show (S none || (S (some .first) && S (some .second))) =
              (T none || (T (some .first) && T (some .second)))
            rw [h none, h (some .second), h (some .first)]
  · cases v with
    | first =>
        exact fun q => andBoth (h .second (andLeft q))
          ((orCases (andRight q)).elim orLeft fun k => orRight (h .first k))
    | second =>
        exact fun q => (orCases q).elim orLeft fun k =>
          orRight (andBoth (h .first (andLeft k)) (h .second (andRight k)))

theorem aidListed : ∀ v : Aid, v ∈ [Aid.first, Aid.second]
  | .first => List.Mem.head _
  | .second => List.Mem.tail _ (List.Mem.head _)

/-- Both rules bring the lost part back for good on every course, never at once the first time, and
both can come to rest with something left. From that rest in `ready` the next loss can be made good at
once. From that rest in `jammed` it is never made good, whatever the order. On another course `jammed`
may leave nothing. -/
theorem nextTimeEither :
    (ready (put true fun _ => false) none = true ∧
      (∀ f, Course ready f → ∃ n, ∀ m, n ≤ m → f m none = false) ∧
      (∃ T, Run ready (put true fun _ => false) T ∧ T none = false ∧ (∀ z, ready T z = T z) ∧
        ready (put true fun v => T (some v)) none = false)) ∧
    (jammed (put true fun _ => false) none = true ∧
      (∀ f, Course jammed f → ∃ n, ∀ m, n ≤ m → f m none = false) ∧
      (∃ T, Run jammed (put true fun _ => false) T ∧ T none = false ∧ (∀ z, jammed T z = T z) ∧
        ∀ T', Run jammed (put true fun v => T (some v)) T' → T' none = true)) := by
  have a := whatIsLeft readySpreads aidListed rfl rfl
  have b := whatIsLeft jammedSpreads aidListed rfl rfl
  refine ⟨⟨rfl, fun f c => ?_, ?_⟩, ⟨rfl, fun f c => ?_, ?_⟩⟩
  · obtain ⟨n, hn⟩ := a.1 f c
    exact ⟨n, fun m hm => (hn m hm).1⟩
  · obtain ⟨T, r, e, s⟩ := a.2
    refine ⟨T, r, e none, s, ?_⟩
    show (true && !T (some .first)) = false
    rw [e (some .first)]; rfl
  · obtain ⟨n, hn⟩ := b.1 f c
    exact ⟨n, fun m hm => (hn m hm).1⟩
  · obtain ⟨T, r, e, s⟩ := b.2
    refine ⟨T, r, e none, s, fun T' r' => ?_⟩
    have all : ∀ z, T' z = true := by
      induction r' with
      | here =>
          intro z
          cases z with
          | none => rfl
          | some v => cases v with
            | first => exact e (some .first)
            | second => exact e (some .second)
      | @next A A' _ t ih =>
          intro z
          refine t.1 z (ih z) ?_
          cases z with
          | none =>
              show (A none && (!A (some .second) || A (some .first))) = true
              rw [ih, ih, ih]; rfl
          | some v => cases v with
            | first =>
                show (A (some .second) && (!A none || A (some .first))) = true
                rw [ih, ih, ih]; rfl
            | second =>
                show (A none || (A (some .first) && A (some .second))) = true
                rw [ih]; rfl
    exact all none

end Dao.Core.SelfKeeping.ComingBack
