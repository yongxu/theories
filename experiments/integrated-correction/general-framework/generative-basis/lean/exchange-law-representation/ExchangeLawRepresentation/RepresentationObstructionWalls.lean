import Becoming.World
import Becoming.Reading
import Becoming.OverExchange
import Becoming.ExchangePremises
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.Diagonal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import ExchangeLawRepresentation.LocalExchangeCharacterization

/-!
# Six Constructive Obstruction Walls Against Universal `ExchangeLaw` Representation

Resolves the open mathematical question of `08-METHOD.md` Item 1 / `theory-of-becoming-foundation`:
**"Does every becoming admit a local `ExchangeLaw` with finite courses?"** — **NO** (`0` axioms).

Each of the six independent modeling commitments of `Becoming.ExchangeLaw` / `Becoming.World` has a
constructive, non-degenerate counter-unfolding:
1. **Wall 1 (`unbounded_simultaneous_takers_no_finite_present`):** Infinite simultaneous
   exchangers at a single step cannot be covered by any finite `present : Nat → List Nat`.
2. **Wall 2 (`no_fixed_causal_order_realizes_switch`):** Indefinite causal order (operational
   2-party switch where `A` signals to `B` on `false` and `B` signals to `A` on `true`) cannot be
   realized by either fixed order `A ≺ B` or `B ≺ A`.
3. **Wall 3 (`future_boundary_constraint_refutes_nonanticipating`):** Retroactive boundary-value
   constraints create a `Kernel.Modal.FiberSplit` on `AgreeUpTo · · 0`, refuting `Nonanticipating`
   and every initial-prefix certificate.
4. **Wall 4 (`no_strict_order_embedding_dyadic_to_nat`):** Dense dyadic halving `DyadicPos`
   admits an infinite strictly descending chain and cannot order-embed into `Nat`-valued `World`
   levels.
5. **Wall 5 (`contextual_exchange_no_global_factorization`):** Specker-triangle contextual exchange
   families (`TriangleContext`) are pairwise realizable yet admit no global context-free
   factorization.
6. **Wall 6 (`diagonal_unfolding_escapes_fixed_enumeration`):** Every enumerated carrier of
   exchange behaviors misses its Lawvere diagonal unfolding (`Kernel.Diagonal.gap_unsaid`).
-/

namespace ExchangeLawRepresentation.RepresentationObstructionWalls

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.Diagonal
open Becoming.EvaluativeIndependence
open ExchangeLawRepresentation.LocalExchangeCharacterization

/-! ## Wall 1: Infinite Simultaneous Participation -/

/-- Unfolding in which every `n : Nat` exchanges one unit at step `0`. -/
def infSimultaneousExchange (_ : Nat) (_ : Nat) : Nat := 1

/-- **Wall 1 (`unbounded_simultaneous_takers_no_finite_present`):**
No finite participant list `present : Nat → List Nat` covers every active exchanger at step `0`. -/
theorem unbounded_simultaneous_takers_no_finite_present (present : Nat → List Nat) :
    ∃ n : Nat, n ∉ present 0 ∧ 0 < infSimultaneousExchange 0 n :=
  ⟨beyond (present 0), beyond_not_mem (present 0), Nat.zero_lt_one⟩

/-! ## Wall 2: Indefinite Causal Order (Operational Switch Correlation) -/

/-- Operational 2-party switch map: when `ctrl = false`, `A` signals to `B` (`outA = false,
outB = inA`); when `ctrl = true`, `B` signals to `A` (`outB = false, outA = inB`). -/
def switchOutcome (ctrl inA inB : Bool) : Bool × Bool :=
  if ctrl then (inB, false) else (false, inA)

/-- Definite causal-order models on `(ctrl, inA, inB) → Bool × Bool`: either `A` acts before `B`
(`A`'s output cannot depend on `inB`) or `B` acts before `A` (`B`'s output cannot depend on `inA`). -/
inductive DefiniteOrderModel where
  | aBeforeB (outA : Bool → Bool → Bool) (outB : Bool → Bool → Bool → Bool)
  | bBeforeA (outA : Bool → Bool → Bool → Bool) (outB : Bool → Bool → Bool)

def DefiniteOrderModel.eval : DefiniteOrderModel → Bool → Bool → Bool → Bool × Bool
  | .aBeforeB outA outB, ctrl, inA, inB => (outA ctrl inA, outB ctrl inA inB)
  | .bBeforeA outA outB, ctrl, inA, inB => (outA ctrl inA inB, outB ctrl inB)

/-- **Wall 2 (`no_fixed_causal_order_realizes_switch`):**
Neither fixed causal order (`aBeforeB` nor `bBeforeA`) realizes the operational switch map
`switchOutcome` across all `(ctrl, inA, inB)`. -/
theorem no_fixed_causal_order_realizes_switch (m : DefiniteOrderModel) :
    ¬ (∀ ctrl inA inB : Bool, m.eval ctrl inA inB = switchOutcome ctrl inA inB) := by
  intro hAll
  cases m with
  | aBeforeB outA _ =>
    have hF := hAll true false false
    have hT := hAll true false true
    have hEqA : outA true false = false := congrArg Prod.fst hF
    have hEqB : outA true false = true := congrArg Prod.fst hT
    exact Bool.noConfusion (hEqA.symm.trans hEqB)
  | bBeforeA _ outB =>
    have hF := hAll false false false
    have hT := hAll false true false
    have hEqA : outB false false = false := congrArg Prod.snd hF
    have hEqB : outB false false = true := congrArg Prod.snd hT
    exact Bool.noConfusion (hEqA.symm.trans hEqB)

/-! ## Wall 3: Future Boundary-Value / Retroactive Global Constraint -/

def histZero : Nat → Unit → Nat := fun _ _ => 0

def histFutureJump : Nat → Unit → Nat := fun t _ => if t = 2 then 1 else 0

/-- Exchange law depending on a `t = 2` boundary value at `t = 0`. -/
def boundaryValueExchange : ExchangeLaw Unit Unit where
  take t _ l _ := if t = 0 then l 2 () else 0
  give _ _ _ _ := 0

theorem boundary_histories_agree_at_zero : AgreeUpTo histZero histFutureJump 0 :=
  fun s hs _ => by
    have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs
    subst hs0
    rfl

theorem boundaryValueExchange_splits_at_zero :
    ¬ boundaryValueExchange.GivesAlike 0 () histZero histFutureJump := by
  intro hAlike
  have hEq : (0 : Nat) = 1 := (hAlike ()).1
  exact Nat.zero_ne_one hEq

/-- **Wall 3 (`future_boundary_constraint_refutes_nonanticipating`):**
A retroactive boundary-value exchange splits `AgreeUpTo · · 0`, refuting `Nonanticipating` and
every `AgreeUpTo · · 0`-closed initial-history certificate. -/
theorem future_boundary_constraint_refutes_nonanticipating
    (cert : (Nat → Unit → Nat) → Prop)
    (hClosed : Closed (fun l₁ l₂ => AgreeUpTo l₁ l₂ 0) cert) :
    ¬ boundaryValueExchange.Nonanticipating ∧
    ¬ ((∀ l, boundaryValueExchange.take 0 () l () = 0 → cert l) ∧
       (∀ l, cert l → boundaryValueExchange.take 0 () l () = 0)) :=
  ⟨fun hNA => boundaryValueExchange_splits_at_zero (hNA 0 () histZero histFutureJump boundary_histories_agree_at_zero),
   (agree_refutes_closed_cert
     (Agree := fun l₁ l₂ => AgreeUpTo l₁ l₂ 0)
     (PropU := fun l => boundaryValueExchange.take 0 () l () = 0)
     boundary_histories_agree_at_zero
     rfl
     (fun h => Nat.zero_ne_one h.symm)
     cert
     hClosed).2.2⟩

/-! ## Wall 4: Dense Scale Without Least Quantum (`DyadicPos`) -/

def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => pow2 n + pow2 n

theorem elr_pow2_pos : ∀ n : Nat, 0 < pow2 n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.lt_of_lt_of_le (elr_pow2_pos n) (Nat.le_add_right (pow2 n) (pow2 n))

/-- Positive dyadic rationals `num / 2^exp` (`0 < num`) without a smallest positive quantum. -/
structure DyadicPos where
  num : Nat
  exp : Nat
  pos : 0 < num

def DyadicPos.lt (a b : DyadicPos) : Prop :=
  a.num * pow2 b.exp < b.num * pow2 a.exp

def DyadicPos.le (a b : DyadicPos) : Prop :=
  a.num * pow2 b.exp ≤ b.num * pow2 a.exp

def DyadicPos.add (a b : DyadicPos) : DyadicPos where
  num := a.num * pow2 b.exp + b.num * pow2 a.exp
  exp := a.exp + b.exp
  pos := Nat.lt_of_lt_of_le (Nat.mul_pos a.pos (elr_pow2_pos b.exp)) (Nat.le_add_right _ _)

def halvingChain (n : Nat) : DyadicPos where
  num := 1
  exp := n
  pos := Nat.zero_lt_one

theorem halvingChain_strict_desc (n : Nat) :
    DyadicPos.lt (halvingChain (n + 1)) (halvingChain n) := by
  show 1 * pow2 n < 1 * (pow2 n + pow2 n)
  rw [Nat.one_mul, Nat.one_mul]
  exact Nat.lt_add_of_pos_right (elr_pow2_pos n)

theorem no_infinite_desc_in_nat (f : Nat → Nat) (hDesc : ∀ n, f (n + 1) < f n) :
    ∀ m n, f n ≤ m → False
  | 0, n, hLe => Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (hDesc n) hLe)
  | m + 1, n, hLe =>
    no_infinite_desc_in_nat f hDesc m (n + 1)
      (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (hDesc n) hLe))

/-- **Wall 4 (`no_strict_order_embedding_dyadic_to_nat`):**
No strict order-preserving map `φ : DyadicPos → Nat` exists (`x < y → φ x < φ y`), so dense
dyadic descent cannot embed faithfully into `Nat`-valued `World` levels. -/
theorem no_strict_order_embedding_dyadic_to_nat (φ : DyadicPos → Nat) :
    ¬ (∀ x y : DyadicPos, DyadicPos.lt x y → φ x < φ y) := by
  intro hMono
  exact no_infinite_desc_in_nat (fun n => φ (halvingChain n))
    (fun n => hMono (halvingChain (n + 1)) (halvingChain n) (halvingChain_strict_desc n))
    (φ (halvingChain 0)) 0 (Nat.le_refl _)

/-! ## Wall 5: Contextual Non-Factorizable Joint Exchange (Specker Triangle) -/

/-- A local single-step exchange realization of a `TriangleContext` where each measured variable
receives `1` when `true` and `0` when `false` under `LocalContextValid`. -/
def contextualStepLevel (assign : TriVar → Bool) (v : TriVar) : Nat :=
  if assign v then 1 else 0

/-- **Wall 5 (`contextual_exchange_no_global_factorization`):**
Every single `TriangleContext` and every pair `(c₁, c₂)` admits a valid balanced assignment,
yet no global context-free valuation `g : TriVar → Bool` realizes all three contexts together. -/
theorem contextual_exchange_no_global_factorization :
    (∀ c : TriangleContext, ∃ assign : TriVar → Bool,
      LocalContextValid c assign ∧
      ClosedStepExchange [TriVar.v0, TriVar.v1, TriVar.v2] (contextualStepLevel assign) (contextualStepLevel assign)) ∧
    (∀ c₁ c₂ : TriangleContext, ∃ assign : TriVar → Bool,
      LocalContextValid c₁ assign ∧ LocalContextValid c₂ assign) ∧
    (¬ ∃ g : TriVar → Bool, GlobalSection g) :=
  ⟨fun c =>
     match triangle_each_context_has_local_section c with
     | ⟨assign, hVal⟩ =>
       ⟨assign, hVal, (closed_step_exchange_iff_total_conserved [TriVar.v0, TriVar.v1, TriVar.v2] _ _).mpr rfl⟩,
   triangle_any_two_contexts_have_common_section,
   triangle_no_global_section⟩

/-! ## Wall 6: Open-Ended Carrier Creation / Diagonal Escape -/

/-- Fixed carrier enumeration of boolean exchange behaviors. -/
structure CarrierEnumeration where
  Index : Type
  behavior : Index → Index → Bool

/-- **Wall 6 (`diagonal_unfolding_escapes_fixed_enumeration`):**
Every enumerated carrier `E` fails to contain its own Lawvere anti-diagonal behavior
`gap (fun b => !b) E.behavior`. -/
theorem diagonal_unfolding_escapes_fixed_enumeration (E : CarrierEnumeration) :
    ¬ Says (@Eq Bool) E.behavior (gap (fun b => !b) E.behavior) :=
  gap_unsaid flip_moves E.behavior

end ExchangeLawRepresentation.RepresentationObstructionWalls
