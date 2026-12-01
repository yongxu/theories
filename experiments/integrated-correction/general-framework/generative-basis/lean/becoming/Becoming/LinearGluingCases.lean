import Becoming.LinearGluing
import Becoming.FieldElimination
import Becoming.Gluing
import Becoming.LossMatching
import Becoming.Integers

/-!
# Linear gluing: two witnesses beyond selections, an offset, and a wall

`Becoming.LinearGluing` states the obstruction to a context-free reading for separable
constraints over any commutative amounts, read through additive maps, and the exchange law every
separable constraint obeys; `Becoming.FieldElimination` shows that over a decided field the
weighted selections are the only obstruction. Landed laws are their cases, proved where they stand:
Gluing's parity laws (`ParitySystem.contradicts_noGlobal`, `met_le`, `mixture_le` and
`global_or_contradicts`, through `ParitySystem.toLinear` and `boolField` in `Becoming.Gluing`) and
the difunctionality of conservation (`World.conserves_difunctional` in
`Becoming.WorldRepresentation`) are proved there as calls of these laws. This module gives two
systems that Gluing's form of witness (a selection of contexts, each read as itself) misses while
another additive reading catches them, a one-context system with a constant offset that no
witness catches, a strongly contextual model that every separable witness misses, and an instance
of the elimination law at three values.

* **The Klein four-group, with one contribution that is not a multiple of the value.** On pairs
  of parities added coordinatewise, one claim, one context pinning it to `(false, true)` and one
  whose contribution is the value's second coordinate moved to the first place, required to be
  nothing: each context can be met alone (`Klein.each_met`), reading the first context's second
  coordinate and the second context's first coordinate into two values contradicts
  (`Klein.character_contradicts`), so no context-free reading exists (`Klein.noGlobal`), while no
  selection of contexts read as themselves contradicts (`Klein.no_selection_witness`).
* **A contribution that is a multiple of the value: `x + x = 1`.** One claim counted twice,
  required to total one. Over the integers, a group, the parity reading into two values
  contradicts (`DoubleOne.int_parity_contradicts`), so no integer reading exists
  (`DoubleOne.int_noGlobal`), while no selection of the context read as itself contradicts
  (`DoubleOne.int_no_selection_witness`): repeating the context `n` times reads the contribution
  at one as `n` twos, which is nothing only for the empty selection. So Gluing's form of witness
  fails with a contribution that is a multiple of the value in a group with opposites; on the
  Klein four-group it fails with one that is not. Over whole numbers the same holds
  (`DoubleOne.parity_contradicts`, `DoubleOne.no_selection_witness`), but there it mostly records
  that whole numbers have no opposites: a total of nothing has every summand nothing. That with
  additive contributions selections do suffice over the cyclic groups of finite order, as listing
  `x + x = 1` twice does over four values, is a reading, not proved here.
* **Without additive contributions the form of witness is not complete, even on one context.** One
  claim contributing one at every value, required to total two, `1 = 2`: no reading exists
  (`Offset.noGlobal`), yet no witness through any additive readings into any commutative amounts
  contradicts (`Offset.no_witness`), since a witness that reads the contribution one to a total of
  nothing reads two, one and one, to a total of nothing too. Over a group such an offset can be
  moved into the required total (a reading, not proved here); the completeness laws
  (`Becoming.FieldElimination`, and `DualGluing` on the Mathlib side) take contributions that are
  coefficients times values or additive maps.
* **A wall for separable witnesses.** Four claims `a, b, c, d` with `a = b`, `b = c`, `c = d`,
  `d ∨ a` and `¬ (a ∧ c)`: each context's possibilities are local (`FourCycle.local_`), no context
  forces a claim (`FourCycle.unforced`), and no context-free reading lies within them all
  (`FourCycle.noGlobal`). The three readings that meet `d ∨ a` are crossed with the reading all
  `false` (`FourCycle.crossed`). So no witness of a linear system over any commutative amounts,
  read into any commutative amounts, whose contexts each allow what one of the five allows,
  contradicts (`FourCycle.no_witness`, one call of `LinearSystem.not_contradicts_of_exchange`; no
  cancellation is assumed), and no parity system relaxing it has a contradicting selection
  (`FourCycle.no_parity_witness`, through Gluing's `ParitySystem.contradicts_noGlobal`). Where
  addition cancels, more holds: such a relaxation is met by the reading all `false`, the context
  `d ∨ a` by one call of `LinearSystem.support_exchange` (`FourCycle.relaxation_met`), and `d ∨ a`
  is the possibilities of no separable constraint (`FourCycle.da_not_separable`). Both need the
  cancellation: over `or` (`FourCycle.orAmounts`, which does not cancel, `FourCycle.or_not_cancel`),
  `d` and `a` each contributing their value make one constraint whose possibilities are exactly
  `d ∨ a` (`FourCycle.orDa_support`) and which the reading all `false` does not meet
  (`FourCycle.orDa_unmet`). The separable obstruction is sound and not complete for contextuality
  beyond parity, over every commutative amounts. Unlike `Offset`, the four-cycle's failure is not
  that of an offset: it holds for every separable relaxation of the five contexts, additive or
  not, because the reading all `false` is met by each or reached from three that are by one
  exchange. The `Bool` laws used are Lean's own (`Bool.or_assoc`, `Bool.or_comm`,
  `Bool.or_not_self` and their kin); the stock's copies are `CoreHelpers.bool_or_assoc`,
  `SharedCodes.TwoFormations.bor_comm` and `Limit.Sequences.or_not_self`.
* **Three values.** On three values (`z3Field`), nine cells whose rows total nothing and whose
  columns total nothing, nothing and one, as a system of the field (`Square3.system`): each line
  can be met alone (`Square3.each_met`), the rows once and the columns twice, read as themselves,
  contradict (`Square3.selection_contradicts`), so do the rows weighted one and the columns
  weighted two (`Square3.weighted_contradicts`), and no context-free reading exists
  (`Square3.noGlobal`). With its lines listed and its cells without repetition, it is an instance of
  the elimination law (`Square3.noGlobal_iff`, `DiscreteField.noGlobal_iff` at three values). Over
  a prime field every weight is a repetition, so this is an instance, not a sharp point.

What is not derived: whether the four-cycle model or the three-valued square has a physical
realization; the Čech cohomology invariant, which reads integer combinations of local sections
and is not built; and whether it detects the four-cycle model. No ethical predicate, ranking or
axiom occurs.
-/

namespace Becoming

/-! ## The Klein four-group: selections read as themselves are not enough -/

namespace Klein

/-- Pairs of parities, added coordinatewise. -/
def add (x y : Bool × Bool) : Bool × Bool := (addParity x.1 y.1, addParity x.2 y.2)

theorem pair_congr {a b c d : Bool} (first : a = c) (second : b = d) : (a, b) = (c, d) :=
  congr (congrArg Prod.mk first) second

/-- The four-element group as amounts. -/
def kAmounts : Amounts (Bool × Bool) :=
  Amounts.unordered (false, false) add
    (fun x y z => pair_congr (addParity_assoc x.1 y.1 z.1) (addParity_assoc x.2 y.2 z.2))
    (fun x y => pair_congr (boolField.add_comm x.1 y.1) (boolField.add_comm x.2 y.2))
    (fun _ => rfl)

/-- Two contexts of one claim. -/
inductive Ctx where
  | pinned
  | moved

/-- The pinned context reads the claim's value; the moved context reads its second coordinate in
the first place. -/
def part : Ctx → Unit → Bool × Bool → Bool × Bool
  | .pinned, _, g => g
  | .moved, _, g => (g.2, false)

/-- The pinned context requires `(false, true)`; the moved context requires nothing. -/
def target : Ctx → Bool × Bool
  | .pinned => (false, true)
  | .moved => (false, false)

def system : LinearSystem Ctx Unit (Bool × Bool) kAmounts :=
  ⟨[()], fun _ _ => true, part, target, fun _ _ _ counted => Bool.noConfusion counted⟩

/-- Each context can be met alone. -/
theorem each_met : ∀ k, ∃ v, system.support k v
  | .pinned => ⟨fun _ => (false, true), rfl⟩
  | .moved => ⟨fun _ => (false, false), rfl⟩

/-- The two coordinate readings into two values. -/
def first : Amounts.Additive kAmounts boolAmounts := ⟨Prod.fst, rfl, fun _ _ => rfl⟩
def second : Amounts.Additive kAmounts boolAmounts := ⟨Prod.snd, rfl, fun _ _ => rfl⟩

theorem twice : ∀ y : Bool, addParity y (addParity y false) = false
  | true => rfl
  | false => rfl

/-- **Reading the pinned context's second coordinate and the moved context's first contradicts.** -/
theorem character_contradicts : system.Contradicts [(.pinned, second), (.moved, first)] :=
  ⟨fun _ _ g => twice g.2, fun h => Bool.noConfusion h⟩

/-- **So no context-free reading exists**, by one call of `LinearSystem.contradicts_noGlobal`. -/
theorem noGlobal : NoGlobal system.support := LinearSystem.contradicts_noGlobal character_contradicts

theorem snd_parts : ∀ ks : List Ctx,
    (kAmounts.totalOf ks fun k => part k () (false, true)).2 = (kAmounts.totalOf ks target).2
  | [] => rfl
  | .pinned :: ks => congrArg (addParity true) (snd_parts ks)
  | .moved :: ks => congrArg (addParity false) (snd_parts ks)

theorem fst_targets : ∀ ks : List Ctx, (kAmounts.totalOf ks target).1 = false
  | [] => rfl
  | .pinned :: ks => fst_targets ks
  | .moved :: ks => fst_targets ks

/-- **On the Klein four-group, with the moved context's contribution not a multiple of the value,
no selection of contexts read as themselves contradicts**: a selection that totals nothing at
`(false, true)` repeats the pinned context an even number of times, and then its required totals
total nothing. -/
theorem no_selection_witness : ∀ ks : List Ctx,
    ¬ system.Contradicts (ks.map fun k => (k, Amounts.Additive.id kAmounts)) :=
  fun ks ⟨ann, nz⟩ =>
    have parts : (kAmounts.totalOf ks fun k => part k () (false, true)) = (false, false) :=
      (Amounts.totalOf_map (M := kAmounts) (fun k : Ctx => (k, Amounts.Additive.id kAmounts))
          (fun w : Ctx × Amounts.Additive kAmounts kAmounts => w.2.map (system.part w.1 () (false, true)))
          ks).symm.trans (ann () (.head []) (false, true))
    nz ((Amounts.totalOf_map (M := kAmounts) (fun k : Ctx => (k, Amounts.Additive.id kAmounts))
        (fun w : Ctx × Amounts.Additive kAmounts kAmounts => w.2.map (system.target w.1)) ks).trans
      (congr (congrArg Prod.mk (fst_targets ks))
        ((snd_parts ks).symm.trans (congrArg Prod.snd parts))))

end Klein

/-! ## Whole numbers: selections miss `x + x = 1` -/

namespace DoubleOne

/-- The parity of a whole number. -/
def parity : Nat → Bool
  | 0 => false
  | n + 1 => !parity n

theorem not_addParity : ∀ a b : Bool, (!addParity a b) = addParity a (!b)
  | false, _ => rfl
  | true, _ => rfl

/-- The parity of a sum is the sum of the parities. -/
theorem parity_add (a : Nat) : ∀ b, parity (a + b) = addParity (parity a) (parity b)
  | 0 => (addParity_false (parity a)).symm
  | b + 1 => (congrArg not (parity_add a b)).trans (not_addParity _ _)

/-- **Parity is an additive reading of whole numbers into two values.** -/
def reading : Amounts.Additive Amounts.whole boolAmounts := ⟨parity, rfl, parity_add⟩

/-- One claim of whole-number value counted twice, required to total one: `x + x = 1`. -/
def system : LinearSystem Unit Unit Nat Amounts.whole :=
  ⟨[()], fun _ _ => true, fun _ _ g => g + g, fun _ => 1, fun _ _ _ counted => Bool.noConfusion counted⟩

theorem parity_double (g : Nat) : parity (g + g) = false :=
  (parity_add g g).trans (addParity_self (parity g))

/-- **The parity reading contradicts**: it reads every contribution `g + g` as even and the
required total as odd. -/
theorem parity_contradicts : system.Contradicts [((), reading)] :=
  ⟨fun _ _ g => congrArg (addParity · false) (parity_double g), fun h => Bool.noConfusion h⟩

/-- So no context-free reading exists, by one call of `LinearSystem.contradicts_noGlobal`. -/
theorem noGlobal : NoGlobal system.support := LinearSystem.contradicts_noGlobal parity_contradicts

theorem left_zero : ∀ {a b : Nat}, a + b = 0 → a = 0
  | _, 0, h => h
  | _, _ + 1, h => Nat.noConfusion h

/-- **No selection of the context read as itself contradicts**, over whole numbers: a selection
that totals nothing at the value one is empty, and then its required totals total nothing. Over
whole numbers this mostly records that they have no opposites (a total of nothing has every
summand nothing); `int_no_selection_witness` carries the point over the integers, a group. -/
theorem no_selection_witness : ∀ ks : List Unit,
    ¬ system.Contradicts (ks.map fun k => (k, Amounts.Additive.id Amounts.whole))
  | [], ⟨_, nz⟩ => nz rfl
  | _ :: ks, ⟨ann, _⟩ => Nat.noConfusion
      (left_zero (a := 1 + 1)
        (b := Amounts.whole.totalOf (ks.map fun k => (k, Amounts.Additive.id Amounts.whole))
          fun w => w.2.map (system.part w.1 () 1))
        (ann () (.head []) 1))

/-! ### Over the integers -/

/-- The integers as amounts, by the stock's constructive laws (`Becoming.Integers`). -/
def intAmounts : Amounts Int :=
  Amounts.unordered 0 (fun a b => a + b) Integers.add_assoc Integers.add_comm
    (fun a => (Integers.add_comm 0 a).trans (Integers.add_zero a))

/-- The parity of an integer: that of its positive part and its negative part together
(`Integers.pair`). -/
def iparity (a : Int) : Bool := addParity (parity (Integers.pair a).1) (parity (Integers.pair a).2)

theorem addParity_shift (a b c d : Bool) (h : addParity a d = addParity c b) :
    addParity a b = addParity c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | exact Bool.noConfusion h

theorem addParity_four (a b c d : Bool) :
    addParity (addParity a b) (addParity c d) = addParity (addParity a c) (addParity b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Alike pairs (`Integers.Same`) have the same parity. -/
theorem parity_same {x y : Nat × Nat} (same : Integers.Same x y) :
    addParity (parity x.1) (parity x.2) = addParity (parity y.1) (parity y.2) :=
  addParity_shift _ _ _ _ ((parity_add x.1 y.2).symm.trans
    ((congrArg parity (same : x.1 + y.2 = y.1 + x.2)).trans (parity_add y.1 x.2)))

/-- The parity of a sum of integers is the sum of their parities, through `Integers.pair_add`. -/
theorem iparity_add (a b : Int) : iparity (a + b) = addParity (iparity a) (iparity b) :=
  (parity_same (Integers.pair_add a b)).trans
    ((congr (congrArg addParity (parity_add (Integers.pair a).1 (Integers.pair b).1))
      (parity_add (Integers.pair a).2 (Integers.pair b).2)).trans (addParity_four _ _ _ _))

/-- **Parity is an additive reading of the integers into two values.** -/
def intReading : Amounts.Additive intAmounts boolAmounts := ⟨iparity, rfl, iparity_add⟩

/-- `x + x = 1` over the integers. -/
def intSystem : LinearSystem Unit Unit Int intAmounts :=
  ⟨[()], fun _ _ => true, fun _ _ g => g + g, fun _ => 1, fun _ _ _ counted => Bool.noConfusion counted⟩

/-- **The parity reading contradicts `x + x = 1` over the integers**: it reads every contribution
`g + g` as even and the required total as odd. -/
theorem int_parity_contradicts : intSystem.Contradicts [((), intReading)] :=
  ⟨fun _ _ g => congrArg (addParity · false) ((iparity_add g g).trans (addParity_self (iparity g))),
   fun h => Bool.noConfusion h⟩

/-- So no integer reading exists, by one call of `LinearSystem.contradicts_noGlobal`. -/
theorem int_noGlobal : NoGlobal intSystem.support :=
  LinearSystem.contradicts_noGlobal int_parity_contradicts

/-- A selection of the context, read as itself, totals its contributions at the value one to a
whole number. -/
theorem int_rest : ∀ ks : List Unit, ∃ m : Nat,
    intAmounts.totalOf (ks.map fun k => (k, Amounts.Additive.id intAmounts))
      (fun w => w.2.map (intSystem.part w.1 () 1)) = Int.ofNat m
  | [] => ⟨0, rfl⟩
  | _ :: ks => match int_rest ks with
    | ⟨m, e⟩ => ⟨1 + 1 + m, congrArg ((1 + 1 : Int) + ·) e⟩

/-- **Over the integers no selection of the context read as itself contradicts either.** Every
amount has an opposite here, yet a selection repeating the context `n` times reads the
contribution at the value one as `n` twos, which is nothing only for the empty selection, and
the empty selection's required totals total nothing. -/
theorem int_no_selection_witness : ∀ ks : List Unit,
    ¬ intSystem.Contradicts (ks.map fun k => (k, Amounts.Additive.id intAmounts))
  | [], ⟨_, nz⟩ => nz rfl
  | _ :: ks, ⟨ann, _⟩ => match int_rest ks with
    | ⟨m, e⟩ => Nat.noConfusion (left_zero (a := 1 + 1) (b := m)
        (Int.ofNat.inj (((congrArg ((1 + 1 : Int) + ·) e).symm.trans (ann () (.head []) 1) :
          Int.ofNat (1 + 1 + m) = Int.ofNat 0))))

end DoubleOne

/-! ## A constant offset: no witness without additive contributions -/

namespace Offset

/-- One claim contributing one at every value, required to total two: `1 = 2`. -/
def system : LinearSystem Unit Unit Nat Amounts.whole :=
  ⟨[()], fun _ _ => true, fun _ _ _ => 1, fun _ => 2, fun _ _ _ counted => Bool.noConfusion counted⟩

/-- **No context-free reading exists.** -/
theorem noGlobal : NoGlobal system.support :=
  fun ⟨_, all⟩ => Nat.noConfusion (Nat.succ.inj (all ()))

/-- **Yet no witness contradicts, through any additive readings into any commutative amounts**:
a witness that reads the contribution one to a total of nothing reads two, one and one, to a total
of nothing too. So the core's form of witness (`LinearSystem.Contradicts`) is not complete for
contributions that are not additive, even on one context. -/
theorem no_witness {B : Type} {N : Amounts B} (ws : List (Unit × Amounts.Additive Amounts.whole N)) :
    ¬ system.Contradicts ws :=
  fun ⟨ann, nz⟩ => nz
    ((Amounts.totalOf_congr (M := N) (l := ws) (a := fun w => w.2.map (system.target w.1))
        (b := fun w => N.add (w.2.map 1) (w.2.map 1)) fun w _ => w.2.map_add 1 1).trans
      ((Amounts.totalOf_add (M := N) (a := fun w => w.2.map 1) (b := fun w => w.2.map 1) ws).trans
        ((congr (congrArg N.add (ann () (.head []) 0)) (ann () (.head []) 0)).trans
          (N.zero_add N.zero))))

end Offset

/-! ## A wall for separable witnesses -/

namespace FourCycle

/-- Four claims. -/
inductive Q where
  | a
  | b
  | c
  | d

/-- Five contexts of two claims each. -/
inductive Ctx where
  | ab
  | bc
  | cd
  | da
  | ac

def within : Ctx → Q → Prop
  | .ab, x => x = .a ∨ x = .b
  | .bc, x => x = .b ∨ x = .c
  | .cd, x => x = .c ∨ x = .d
  | .da, x => x = .d ∨ x = .a
  | .ac, x => x = .a ∨ x = .c

/-- `a = b`, `b = c`, `c = d`, `d ∨ a`, and not both `a` and `c`. -/
def support : Ctx → (Q → Bool) → Prop
  | .ab, v => v .a = v .b
  | .bc, v => v .b = v .c
  | .cd, v => v .c = v .d
  | .da, v => (v .d || v .a) = true
  | .ac, v => (v .a && v .c) = false

theorem local_ : Local within support := fun k _ _ same h => match k, same, h with
  | .ab, same, h => (same .a (.inl rfl)).symm.trans (h.trans (same .b (.inr rfl)))
  | .bc, same, h => (same .b (.inl rfl)).symm.trans (h.trans (same .c (.inr rfl)))
  | .cd, same, h => (same .c (.inl rfl)).symm.trans (h.trans (same .d (.inr rfl)))
  | .da, same, h => (congr (congrArg or (same .d (.inl rfl))) (same .a (.inr rfl))).symm.trans h
  | .ac, same, h => (congr (congrArg and (same .a (.inl rfl))) (same .c (.inr rfl))).symm.trans h

theorem bool_no : ∀ x : Bool, (x || x) = true → (x && x) = false → False
  | true, _, h => Bool.noConfusion h
  | false, h, _ => Bool.noConfusion h

/-- **No context-free reading lies within every context's possibilities.** -/
theorem noGlobal : NoGlobal support := fun ⟨v, all⟩ =>
  have ab : v .a = v .b := all .ab
  have bc : v .b = v .c := all .bc
  have cd : v .c = v .d := all .cd
  bool_no (v .a)
    (Eq.subst (motive := fun y => (y || v .a) = true) (ab.trans (bc.trans cd)).symm (all .da))
    (Eq.subst (motive := fun y => (v .a && y) = false) (ab.trans bc).symm (all .ac))

/-- Whether two claims are the same. -/
def isQ : Q → Q → Bool
  | .a, .a => true | .a, .b => false | .a, .c => false | .a, .d => false
  | .b, .a => false | .b, .b => true | .b, .c => false | .b, .d => false
  | .c, .a => false | .c, .b => false | .c, .c => true | .c, .d => false
  | .d, .a => false | .d, .b => false | .d, .c => false | .d, .d => true

/-- The value `b` at `x` and its opposite elsewhere. -/
def only (x : Q) (b : Bool) (y : Q) : Bool := cond (isQ x y) b (!b)

/-- **No context forces a claim**: every claim can show either value in every context it lies
within. -/
theorem unforced : Unforced within support := fun k x b w => match k, x, w with
  | .ab, _, _ => ⟨fun _ => b, rfl, rfl⟩
  | .bc, _, _ => ⟨fun _ => b, rfl, rfl⟩
  | .cd, _, _ => ⟨fun _ => b, rfl, rfl⟩
  | .da, .d, _ => ⟨only .d b, Bool.or_not_self b, rfl⟩
  | .da, .a, _ => ⟨only .a b, Bool.not_or_self b, rfl⟩
  | .da, .b, w => absurd w fun h => Or.elim h (fun e => nomatch e) (fun e => nomatch e)
  | .da, .c, w => absurd w fun h => Or.elim h (fun e => nomatch e) (fun e => nomatch e)
  | .ac, .a, _ => ⟨only .a b, Bool.and_not_self b, rfl⟩
  | .ac, .c, _ => ⟨only .c b, Bool.not_and_self b, rfl⟩
  | .ac, .b, w => absurd w fun h => Or.elim h (fun e => nomatch e) (fun e => nomatch e)
  | .ac, .d, w => absurd w fun h => Or.elim h (fun e => nomatch e) (fun e => nomatch e)

/-- Three readings of `d ∨ a`: `a` alone, both, `d` alone. -/
def aOnly : Q → Bool
  | .a => true | .b => false | .c => false | .d => false

def both : Q → Bool
  | .a => true | .b => false | .c => false | .d => true

def dOnly : Q → Bool
  | .a => false | .b => false | .c => false | .d => true

/-- They meet the reading all `false` in crossed pairs, claim by claim. -/
theorem crossed : ∀ q, (aOnly q = both q ∧ dOnly q = (fun _ => false) q) ∨
    (aOnly q = (fun _ => false) q ∧ dOnly q = both q)
  | .a => .inl ⟨rfl, rfl⟩
  | .b => .inl ⟨rfl, rfl⟩
  | .c => .inl ⟨rfl, rfl⟩
  | .d => .inr ⟨rfl, rfl⟩

/-- **Every separable relaxation is met by the reading all `false`.** For every linear system on
the four claims over cancellative amounts, each of whose contexts allows everything one of the
five contexts allows, the reading all `false` meets every context: directly where the five allow
it, and at `d ∨ a` by one call of `LinearSystem.support_exchange` on the three readings that
meet it. -/
theorem relaxation_met {A : Type} (M : Amounts A) (cancel : Amounts.Cancellative M) {K : Type}
    (S : LinearSystem K Q Bool M) (ctx : K → Ctx)
    (relax : ∀ k v, support (ctx k) v → S.support k v) : ∀ k, S.support k (fun _ => false) :=
  fun k =>
    have at_ : ∀ {j : Ctx} (v : Q → Bool), ctx k = j → support j v → S.support k v :=
      fun v e s => relax k v (Eq.subst (motive := fun j => support j v) e.symm s)
    match h : ctx k with
    | .ab => at_ (fun _ => false) h rfl
    | .bc => at_ (fun _ => false) h rfl
    | .cd => at_ (fun _ => false) h rfl
    | .ac => at_ (fun _ => false) h rfl
    | .da => S.support_exchange cancel k (fun q _ => crossed q) (at_ aOnly h rfl) (at_ both h rfl)
        (at_ dOnly h rfl)

/-- **`d ∨ a` is the possibilities of no separable constraint over cancellative amounts**: such a
constraint met by the three readings that meet `d ∨ a` is met by the reading all `false`, which does
not. -/
theorem da_not_separable {A : Type} (M : Amounts A) (cancel : Amounts.Cancellative M) {K : Type}
    (S : LinearSystem K Q Bool M) (k : K) : ¬ ∀ v, S.support k v ↔ support .da v :=
  fun same => Bool.noConfusion ((same fun _ => false).mp
    (S.support_exchange cancel k (fun q _ => crossed q) ((same aOnly).mpr rfl) ((same both).mpr rfl)
      ((same dOnly).mpr rfl)))

/-- **No witness of a separable relaxation contradicts, over any commutative amounts read into any
commutative amounts**: for every linear system on the four claims, each of whose contexts allows
everything one of the five contexts allows, no witness contradicts. No cancellation is assumed:
the reading all `false` meets every context but those sent to `d ∨ a`, and reaches those by one
exchange from the three readings that meet `d ∨ a`, so this is one call of
`LinearSystem.not_contradicts_of_exchange`. -/
theorem no_witness {A : Type} (M : Amounts A) {K : Type} (S : LinearSystem K Q Bool M)
    (ctx : K → Ctx) (relax : ∀ k v, support (ctx k) v → S.support k v) {B : Type}
    {N : Amounts B} (ws : List (K × Amounts.Additive M N)) : ¬ S.Contradicts ws :=
  LinearSystem.not_contradicts_of_exchange (S := S) (fun _ => false) fun w _ =>
    have at_ : ∀ {j : Ctx} (v : Q → Bool), ctx w.1 = j → support j v → S.support w.1 v :=
      fun v e s => relax w.1 v (Eq.subst (motive := fun j => support j v) e.symm s)
    match h : ctx w.1 with
    | .ab => .inl (at_ (fun _ => false) h rfl)
    | .bc => .inl (at_ (fun _ => false) h rfl)
    | .cd => .inl (at_ (fun _ => false) h rfl)
    | .ac => .inl (at_ (fun _ => false) h rfl)
    | .da => .inr ⟨aOnly, both, dOnly, fun q _ => crossed q, at_ aOnly h rfl, at_ both h rfl,
        at_ dOnly h rfl⟩

/-! ### Without cancellation, `d ∨ a` is separable -/

/-- Parities joined by `or`, as amounts: a commutative monoid with nothing `false`, by Lean's
`Bool.or_assoc` and `Bool.or_comm`. -/
def orAmounts : Amounts Bool := Amounts.unordered false or Bool.or_assoc Bool.or_comm (fun _ => rfl)

/-- **Joining by `or` does not cancel.** -/
theorem or_not_cancel : ¬ Amounts.Cancellative orAmounts :=
  fun cancel => Bool.noConfusion (cancel false true true rfl)

/-- Whether a claim is `d` or `a`. -/
def isDA : Q → Bool
  | .a => true | .b => false | .c => false | .d => true

/-- `d` and `a` each contribute their value, joined by `or`, and the context requires `true`. -/
def orDa : LinearSystem Unit Q Bool orAmounts :=
  ⟨[.a, .b, .c, .d], fun _ q => isDA q, fun _ q g => isDA q && g, fun _ => true,
   fun _ q g counted => congrArg (fun b => b && g) (counted : isDA q = false)⟩

theorem or_or_false : ∀ x y : Bool, (x || (y || false)) = (y || x)
  | true, true => rfl
  | true, false => rfl
  | false, true => rfl
  | false, false => rfl

/-- **Over `or`, `d ∨ a` is the possibilities of one separable constraint**, so
`FourCycle.da_not_separable` needs its cancellation premise. -/
theorem orDa_support (v : Q → Bool) : orDa.support () v ↔ support .da v :=
  ⟨fun h => (or_or_false (v .a) (v .d)).symm.trans h, fun h => (or_or_false (v .a) (v .d)).trans h⟩

/-- **And the reading all `false` does not meet it**, so `FourCycle.relaxation_met` needs its
cancellation premise: `orDa` relaxes `d ∨ a` (`orDa_support`) and is not met there. -/
theorem orDa_unmet : ¬ orDa.support () (fun _ => false) := fun h => Bool.noConfusion h

/-- **And no parity system relaxing the five contexts has a contradicting selection**, through
Gluing's `ParitySystem.contradicts_noGlobal`. -/
theorem no_parity_witness {K : Type} (S : ParitySystem K Q) (ctx : K → Ctx)
    (relax : ∀ k v, support (ctx k) v → S.support k v) : ¬ ∃ ks, S.Contradicts ks :=
  fun ⟨_, contra⟩ => ParitySystem.contradicts_noGlobal contra
    ⟨fun _ => false, fun k => (S.toLinear_support k _).mp
      (relaxation_met boolAmounts boolField.cancellative S.toLinear ctx
        (fun k v s => (S.toLinear_support k v).mpr (relax k v s)) k)⟩

end FourCycle

/-! ## Three values -/

/-- Three values. -/
inductive Z3 where
  | z0
  | z1
  | z2
  deriving DecidableEq

namespace Z3

def add : Z3 → Z3 → Z3
  | .z0, y => y
  | .z1, .z0 => .z1
  | .z1, .z1 => .z2
  | .z1, .z2 => .z0
  | .z2, .z0 => .z2
  | .z2, .z1 => .z0
  | .z2, .z2 => .z1

def mul : Z3 → Z3 → Z3
  | .z0, _ => .z0
  | .z1, y => y
  | .z2, .z0 => .z0
  | .z2, .z1 => .z2
  | .z2, .z2 => .z1

def neg : Z3 → Z3
  | .z0 => .z0
  | .z1 => .z2
  | .z2 => .z1

end Z3

/-- **Three values form a field.** -/
def z3Field : DiscreteField Z3 where
  zero := .z0
  one := .z1
  add := Z3.add
  mul := Z3.mul
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_zero := fun a => by cases a <;> rfl
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  zero_mul := fun a => by cases a <;> rfl
  mul_zero := fun a => by cases a <;> rfl
  left_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  right_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  mul_comm := fun a b => by cases a <;> cases b <;> rfl
  neg := Z3.neg
  add_neg := fun a => by cases a <;> rfl
  inv := fun a => a
  mul_inv := fun a nz => match a, nz with
    | .z0, nz => absurd rfl nz
    | .z1, _ => rfl
    | .z2, _ => rfl
  nontrivial := fun h => Z3.noConfusion h

namespace Square3

/-- Rows and columns of a three-by-three square. -/
inductive Line where
  | row (i : Z3)
  | col (j : Z3)

def same : Z3 → Z3 → Bool
  | .z0, .z0 => true | .z0, .z1 => false | .z0, .z2 => false
  | .z1, .z0 => false | .z1, .z1 => true | .z1, .z2 => false
  | .z2, .z0 => false | .z2, .z1 => false | .z2, .z2 => true

def cells : List (Z3 × Z3) :=
  [(.z0, .z0), (.z0, .z1), (.z0, .z2), (.z1, .z0), (.z1, .z1), (.z1, .z2), (.z2, .z0), (.z2, .z1),
    (.z2, .z2)]

def counts : Line → Z3 × Z3 → Bool
  | .row i, p => same p.1 i
  | .col j, p => same p.2 j

/-- Rows total nothing; the first two columns total nothing and the third one. -/
def target : Line → Z3
  | .row _ => .z0
  | .col j => cond (same j .z2) .z1 .z0

/-- Each line's coefficient on a cell: one on its own cells, nothing elsewhere. -/
def coef (l : Line) (p : Z3 × Z3) : Z3 := cond (counts l p) .z1 .z0

/-- The square as a system of the three-valued field. -/
def system : LinearSystem Line (Z3 × Z3) Z3 z3Field.amounts := z3Field.system cells coef target

/-- Each line can be met alone. -/
theorem each_met : ∀ l, ∃ v, system.support l v
  | .row i => ⟨fun _ => .z0, by cases i <;> rfl⟩
  | .col .z0 => ⟨fun _ => .z0, rfl⟩
  | .col .z1 => ⟨fun _ => .z0, rfl⟩
  | .col .z2 => ⟨fun p => cond (same p.1 .z0) .z1 .z0, rfl⟩

/-- The rows once and the columns twice, each read as itself. -/
def selection : List (Line × Amounts.Additive z3Field.amounts z3Field.amounts) :=
  [Line.row .z0, .row .z1, .row .z2, .col .z0, .col .z0, .col .z1, .col .z1, .col .z2, .col .z2].map
    fun l => (l, Amounts.Additive.id z3Field.amounts)

/-- **Repetition contradicts over three values**: every cell is counted three times, and the
required totals add to two. -/
theorem selection_contradicts : system.Contradicts selection :=
  ⟨fun p _ g => match p with
    | (r, s) => by cases r <;> cases s <;> cases g <;> rfl,
   fun h => Z3.noConfusion h⟩

/-- The rows weighted one and the columns weighted two. -/
def weights : List (Line × Z3) :=
  [(.row .z0, .z1), (.row .z1, .z1), (.row .z2, .z1), (.col .z0, .z2), (.col .z1, .z2),
    (.col .z2, .z2)]

/-- **So does the weighted selection**, read through scalings. -/
theorem weighted_contradicts :
    system.Contradicts (weights.map fun w => (w.1, z3Field.scale w.2)) :=
  ⟨fun p _ g => match p with
    | (r, s) => by cases r <;> cases s <;> cases g <;> rfl,
   fun h => Z3.noConfusion h⟩

/-- **No context-free reading exists.** -/
theorem noGlobal : NoGlobal system.support := LinearSystem.contradicts_noGlobal selection_contradicts

/-- The six lines. -/
def lines : List Line := [.row .z0, .row .z1, .row .z2, .col .z0, .col .z1, .col .z2]

theorem every : ∀ l, l ∈ lines
  | .row .z0 => .head _
  | .row .z1 => .tail _ (.head _)
  | .row .z2 => .tail _ (.tail _ (.head _))
  | .col .z0 => .tail _ (.tail _ (.tail _ (.head _)))
  | .col .z1 => .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  | .col .z2 => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

theorem cells_distinct : Distinct cells := @of_decide_eq_true _ (LossMatching.decideDistinct cells) rfl

/-- **The square is an instance of the elimination law at three values**: with its lines listed and
its cells without repetition, no context-free reading exists exactly where a weighted selection of
its lines, read through scalings, contradicts (`DiscreteField.noGlobal_iff` at `z3Field`). -/
theorem noGlobal_iff : NoGlobal system.support ↔
    ∃ ws : List (Line × Z3), system.Contradicts (ws.map fun w => (w.1, z3Field.scale w.2)) :=
  z3Field.noGlobal_iff cells_distinct coef target every

end Square3

end Becoming
