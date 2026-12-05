import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.FiniteCounting
import OperationalSpace.Base
import OperationalSpace.SimplexBase
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Negation seams in Boolean circuits

A circuit is a straight-line program. A monotone layer expands into binary gates,
routing duplicates wires for free, and `keep` exposes the original input beside a
computed bundle. In particular every output can read the same computed NOT wire.
-/

namespace CompositionalDepth

inductive GateOp
  | andG | orG | notG
  deriving DecidableEq

def GateOp.apply : GateOp → Bool → Bool → Bool
  | .andG, a, b => a && b
  | .orG, a, b => a || b
  | .notG, a, _ => !a

inductive MonoWire (ι : Type)
  | read (i : ι)
  | const (b : Bool)
  | conj (a b : MonoWire ι)
  | disj (a b : MonoWire ι)

def MonoWire.eval (x : ι → Bool) : MonoWire ι → Bool
  | .read i => x i
  | .const b => b
  | .conj a b => GateOp.andG.apply (a.eval x) (b.eval x)
  | .disj a b => GateOp.orG.apply (a.eval x) (b.eval x)

def MonoWire.size : MonoWire ι → Nat
  | .read _ | .const _ => 0
  | .conj a b | .disj a b => a.size + b.size + 1

def WireLE (x y : ι → Bool) : Prop := ∀ i, x i = true → y i = true

theorem MonoWire.monotone (w : MonoWire ι) {x y : ι → Bool} (h : WireLE x y) :
    w.eval x = true → w.eval y = true := by
  induction w with
  | read i => exact h i
  | const b => exact id
  | conj a b ha hb => simpa [eval, GateOp.apply] using And.imp ha hb
  | disj a b ha hb => simpa [eval, GateOp.apply] using Or.imp ha hb

inductive GateNet : Type → Type → Type 1
  | route (w : ο → ι) : GateNet ι ο
  | layer {m : Nat} (w : Fin m → MonoWire ι) : GateNet ι (Fin m)
  | invert (i : ι) : GateNet ι Unit
  | keep (C : GateNet ι ο) : GateNet ι (Sum ι ο)
  | seq (C : GateNet ι μ) (D : GateNet μ ο) : GateNet ι ο

def GateNet.eval : GateNet ι ο → (ι → Bool) → ο → Bool
  | .route w, x => x ∘ w
  | .layer w, x => fun i => (w i).eval x
  | .invert i, x => fun _ => GateOp.notG.apply (x i) false
  | .keep C, x => Sum.elim x (C.eval x)
  | .seq C D, x => D.eval (C.eval x)

def GateNet.size : GateNet ι ο → Nat
  | .route _ => 0
  | .layer w => ∑ i, (w i).size
  | .invert _ => 1
  | .keep C => C.size
  | .seq C D => C.size + D.size

def GateNet.negCount : GateNet ι ο → Nat
  | .route _ | .layer _ => 0
  | .invert _ => 1
  | .keep C => C.negCount
  | .seq C D => C.negCount + D.negCount

abbrev MultiNegCircuit (n m : Nat) := GateNet (Fin n) (Fin m)

structure NegCircuit (n : Nat) where
  net : GateNet (Fin n) Unit

def NegCircuit.eval (C : NegCircuit n) (x : Fin n → Bool) := C.net.eval x ()
def NegCircuit.negCount (C : NegCircuit n) := C.net.negCount
def NegCircuit.size (C : NegCircuit n) := C.net.size

def IsMonotoneBool (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x y, WireLE x y → f x = true → f y = true

def IsMonotoneChain (c : List (Fin n → Bool)) : Prop := c.IsChain WireLE

def dropBit (a b : Bool) : Nat := if a && !b then 1 else 0

def chainDecreases (f : α → Bool) : List α → Nat
  | u :: v :: tl => dropBit (f u) (f v) + chainDecreases f (v :: tl)
  | _ => 0

/-- NOT outputs in execution order, with the earliest output most significant. -/
def GateNet.trace : GateNet ι ο → (ι → Bool) → List Bool
  | .route _, _ | .layer _, _ => []
  | .invert i, x => [!x i]
  | .keep C, x => C.trace x
  | .seq C D, x => C.trace x ++ D.trace (C.eval x)

theorem GateNet.trace_length (C : GateNet ι ο) (x : ι → Bool) :
    (C.trace x).length = C.negCount := by
  induction C <;> simp_all [trace, negCount]

def binaryRank : List Bool → Nat
  | [] => 0
  | b :: t => b.toNat * 2 ^ t.length + binaryRank t

theorem binaryRank_lt (s : List Bool) : binaryRank s < 2 ^ s.length := by
  induction s with
  | nil => decide
  | cons b t ih => cases b <;> simp [binaryRank, pow_succ] <;> omega

theorem binaryRank_append (s t : List Bool) :
    binaryRank (s ++ t) = binaryRank s * 2 ^ t.length + binaryRank t := by
  induction s with
  | nil => simp [binaryRank]
  | cons b s ih => simp [binaryRank, ih, pow_add]; ring

/-- Across comparable inputs either the NOT tuple drops lexicographically, or
every NOT wire agrees and all output wires can only increase. -/
theorem GateNet.seam (C : GateNet ι ο) {x y : ι → Bool} (h : WireLE x y) :
    binaryRank (C.trace y) < binaryRank (C.trace x) ∨
      C.trace y = C.trace x ∧ WireLE (C.eval x) (C.eval y) := by
  induction C with
  | route w => exact Or.inr ⟨rfl, fun i => h (w i)⟩
  | layer w => exact Or.inr ⟨rfl, fun i => (w i).monotone h⟩
  | invert i =>
    specialize h i
    cases hx : x i <;> cases hy : y i <;>
      simp_all [trace, binaryRank, eval, GateOp.apply, WireLE]
  | keep C ih =>
    rcases ih h with hl | ⟨he, hm⟩
    · exact Or.inl hl
    · exact Or.inr ⟨he, fun i => by cases i with
                                    | inl j => exact h j
                                    | inr j => exact hm j⟩
  | seq C D ihC ihD =>
    simp only [trace, binaryRank_append, trace_length]
    rcases ihC h with hl | ⟨he, hm⟩
    · have ht := binaryRank_lt (D.trace (C.eval y))
      rw [trace_length] at ht
      left
      calc
        _ < (binaryRank (C.trace y) + 1) * 2 ^ D.negCount := by
          rw [Nat.add_mul, one_mul]; omega
        _ ≤ binaryRank (C.trace x) * 2 ^ D.negCount := Nat.mul_le_mul_right _ hl
        _ ≤ _ := Nat.le_add_right _ _
    · rw [he]
      rcases ihD hm with hd | ⟨hd, ho⟩
      · exact Or.inl (Nat.add_lt_add_left hd _)
      · exact Or.inr ⟨by rw [hd], ho⟩

theorem neg_circuit_seam_partition (C : NegCircuit n) :
    ∃ s : (Fin n → Bool) → List Bool, (∀ x, (s x).length = C.negCount) ∧
      ∀ x y, WireLE x y → binaryRank (s y) < binaryRank (s x) ∨
        s y = s x ∧ (C.eval x = true → C.eval y = true) := by
  refine ⟨C.net.trace, C.net.trace_length, fun x y h => ?_⟩
  exact (C.net.seam h).imp_right fun ⟨he, hm⟩ => ⟨he, hm ()⟩

theorem dropBit_le_rank (C : NegCircuit n) {x y : Fin n → Bool} (h : WireLE x y) :
    dropBit (C.eval x) (C.eval y) + binaryRank (C.net.trace y) ≤
      binaryRank (C.net.trace x) := by
  rcases C.net.seam h with hl | ⟨he, hm⟩
  · unfold dropBit; split <;> omega
  · rw [he]
    have hb := hm ()
    change C.eval x = true → C.eval y = true at hb
    cases hx : C.eval x <;> cases hy : C.eval y <;> simp_all [dropBit]

/-- Count the boundaries between maximal constant-trace segments. -/
def seamChanges (C : NegCircuit n) : List (Fin n → Bool) → Nat
  | u :: v :: t => (if C.net.trace u = C.net.trace v then 0 else 1) + seamChanges C (v :: t)
  | _ => 0

theorem seamChanges_le_rank (C : NegCircuit n) (u : Fin n → Bool) (t : List (Fin n → Bool))
    (h : IsMonotoneChain (u :: t)) : seamChanges C (u :: t) ≤ binaryRank (C.net.trace u) := by
  induction t generalizing u with
  | nil => exact Nat.zero_le _
  | cons v t ih =>
    obtain ⟨huv, ht⟩ := List.isChain_cons_cons.mp h
    have hb := ih v ht
    rw [seamChanges]
    rcases C.net.seam huv with hd | ⟨he, _⟩
    · split <;> omega
    · rw [he, if_pos rfl, zero_add]
      simpa [he] using hb

theorem constant_seam_zero_decreases (C : NegCircuit n) (s : List Bool)
    (c : List (Fin n → Bool)) (hc : IsMonotoneChain c)
    (hs : ∀ x ∈ c, C.net.trace x = s) : chainDecreases C.eval c = 0 := by
  induction c with
  | nil => rfl
  | cons u t ih =>
    cases t with
    | nil => rfl
    | cons v t =>
      obtain ⟨huv, ht⟩ := List.isChain_cons_cons.mp hc
      have hd := dropBit_le_rank C huv
      rw [hs u (by simp), hs v (by simp)] at hd
      rw [chainDecreases, ih ht (fun x hx => hs x (List.mem_cons_of_mem _ hx))]
      omega

theorem chainDecreases_le_rank (C : NegCircuit n) (u : Fin n → Bool)
    (t : List (Fin n → Bool)) (h : IsMonotoneChain (u :: t)) :
    chainDecreases C.eval (u :: t) ≤ binaryRank (C.net.trace u) := by
  induction t generalizing u with
  | nil => exact Nat.zero_le _
  | cons v t ih =>
    have hs := List.isChain_cons_cons.mp h
    have hd := dropBit_le_rank C hs.1
    have ht := ih v hs.2
    change dropBit _ _ + chainDecreases C.eval (v :: t) ≤ _
    omega

theorem markov_negation_lower_bound (C : NegCircuit n) (c : List (Fin n → Bool))
    (h : IsMonotoneChain c) :
    chainDecreases C.eval c ≤ 2 ^ C.negCount - 1 ∧
      chainDecreases C.eval c + 1 ≤ 2 ^ C.negCount := by
  have hp : 0 < 2 ^ C.negCount := pow_pos (by decide) _
  cases c with
  | nil => exact ⟨Nat.zero_le _, hp⟩
  | cons u t =>
    have hb := chainDecreases_le_rank C u t h
    have hl := binaryRank_lt (C.net.trace u)
    rw [C.net.trace_length] at hl
    change _ < 2 ^ C.negCount at hl
    omega

theorem monotone_zero_decreases (C : NegCircuit n) (hz : C.negCount = 0) :
    IsMonotoneBool C.eval ∧ ∀ c, IsMonotoneChain c → chainDecreases C.eval c = 0 := by
  constructor
  · intro x y h
    have empty (z : Fin n → Bool) : C.net.trace z = [] :=
      List.length_eq_zero_iff.mp ((C.net.trace_length z).trans hz)
    rcases C.net.seam h with hl | ⟨_, hm⟩
    · simp [empty] at hl
    · exact hm ()
  · intro c h
    simpa [hz] using (markov_negation_lower_bound C c h).1


/-! ## Shared threshold rows and binary weight decoding -/

def wireWeight (x : ι → Bool) (w : List ι) : Nat := (w.map fun i => (x i).toNat).sum

def hammingWeight (x : Fin n → Bool) : Nat := wireWeight x (List.finRange n)

theorem wireWeight_le (x : ι → Bool) (w : List ι) : wireWeight x w ≤ w.length := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [wireWeight, List.map_cons, List.sum_cons, List.length_cons] at *
    cases x i <;> simp_all <;> omega

/-- Row k after reading a wire is old[k] OR (wire AND old[k-1]). -/
def thresholdRow (i : ι) (k : Fin (d + 1)) : MonoWire (Sum ι (Fin (d + 1))) :=
  if k.val = 0 then .const true else
    .disj (.read (.inr k)) (.conj (.read (.inl i)) (.read (.inr ⟨k.val - 1, by omega⟩)))

def thresholdTable (d : Nat) : List ι → GateNet ι (Fin (d + 1))
  | [] => .layer fun k => .const (decide (k.val = 0))
  | i :: w => ((thresholdTable d w).keep).seq (.layer (thresholdRow i))

theorem thresholdTable_eval (d : Nat) (w : List ι) (x : ι → Bool) (k : Fin (d + 1)) :
    (thresholdTable d w).eval x k = decide (k.val ≤ wireWeight x w) := by
  induction w generalizing k with
  | nil => simp [thresholdTable, GateNet.eval, MonoWire.eval, wireWeight]
  | cons i w ih =>
    simp only [thresholdTable, GateNet.eval, thresholdRow]
    split
    · rename_i hk
      simp [MonoWire.eval, hk]
    · rename_i hk
      simp only [MonoWire.eval, GateOp.apply, Sum.elim_inl, Sum.elim_inr, ih]
      change _ = decide (k.val ≤ (x i).toNat + wireWeight x w)
      apply Bool.eq_iff_iff.mpr
      cases x i <;> simp
      omega

theorem thresholdTable_cost (d : Nat) (w : List ι) :
    (thresholdTable d w).negCount = 0 ∧
      (thresholdTable d w).size ≤ w.length * (2 * (d + 1)) := by
  induction w with
  | nil => simp [thresholdTable, GateNet.negCount, GateNet.size, MonoWire.size]
  | cons i w ih =>
    have hrow (k : Fin (d + 1)) : (thresholdRow i k).size ≤ 2 := by
      unfold thresholdRow; split <;> simp [MonoWire.size]
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hrow k)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
    simp only [thresholdTable, GateNet.negCount, GateNet.size, ih.1, List.length_cons,
      Nat.add_mul, one_mul, add_zero]
    exact ⟨True.intro, by have := ih.2; omega⟩

/-- A binary OR tree with one leaf for each index, using false for an empty family. -/
def orWires : {m : Nat} → (Fin m → MonoWire ι) → MonoWire ι
  | 0, _ => .const false
  | _ + 1, w => .disj (w 0) (orWires fun i => w i.succ)

theorem orWires_eval {m : Nat} (w : Fin m → MonoWire ι) (x : ι → Bool) :
    (orWires w).eval x = true ↔ ∃ i, (w i).eval x = true := by
  induction m with
  | zero => simp [orWires, MonoWire.eval]
  | succ m ih => simp [orWires, MonoWire.eval, GateOp.apply, ih, Fin.exists_fin_succ]

theorem orWires_size {m : Nat} (w : Fin m → MonoWire ι) (s : Nat)
    (h : ∀ i, (w i).size ≤ s) : (orWires w).size ≤ m * (s + 1) := by
  induction m with
  | zero => simp [orWires, MonoWire.size]
  | succ m ih =>
    have ht := ih (fun i => w i.succ) (fun i => h i.succ)
    have hh := h 0
    simp only [orWires, MonoWire.size, Nat.succ_mul]
    omega

def doubleIndex (i : Fin (2 ^ r)) (b : Bool) : Fin (2 ^ (r + 1)) :=
  ⟨2 * i.val + b.toNat, by have := i.isLt; cases b <;> simp [pow_succ] <;> omega⟩

def halfIndex (i : Fin (2 ^ (r + 1))) : Fin (2 ^ r) :=
  ⟨i.val / 2, by have h := i.isLt.trans_le (Nat.le_of_eq (pow_succ 2 r)); omega⟩

/-- Given equality for the high bits, exactly one term tests an odd threshold. -/
def parityWire (r : Nat) : MonoWire (Sum (Fin (2 ^ (r + 1))) (Fin (2 ^ r))) :=
  orWires fun j => .conj (.read (.inr j)) (.read (.inl (doubleIndex j true)))

/-- Keep the parity wire and its single shared complement together with the high bits. -/
def parityRails (r : Nat) :
    GateNet (Sum (Fin (2 ^ (r + 1))) (Fin (2 ^ r)))
      (Sum (Sum (Sum (Fin (2 ^ (r + 1))) (Fin (2 ^ r))) (Fin 1)) Unit) :=
  (GateNet.keep (.layer (fun _ : Fin 1 => parityWire r))).seq (.keep (.invert (.inr 0)))

def equalityRow (i : Fin (2 ^ (r + 1))) :
    MonoWire (Sum (Sum (Sum (Fin (2 ^ (r + 1))) (Fin (2 ^ r))) (Fin 1)) Unit) :=
  .conj (.read (.inl (.inl (.inr (halfIndex i)))))
    (.read (if i.val % 2 = 1 then .inl (.inr 0) else .inr ()))

/-- Input k is the threshold [k ≤ weight]. Output k is the equality [k = weight].
Decode the quotient on the even wires first, then expose the last bit. -/
def weightDecoder : (r : Nat) → MultiNegCircuit (2 ^ r) (2 ^ r)
  | 0 => .layer fun _ => .const true
  | r + 1 =>
    ((GateNet.keep ((GateNet.route (fun j => doubleIndex j false)).seq (weightDecoder r))).seq
      (parityRails r)).seq (.layer equalityRow)

theorem weightDecoder_eval (r : Nat) (v : Fin (2 ^ r)) (i : Fin (2 ^ r)) :
    (weightDecoder r).eval (fun k => decide (k.val ≤ v.val)) i = decide (i = v) := by
  induction r with
  | zero =>
    have he : i = v := Subsingleton.elim (α := Fin 1) i v
    simp [weightDecoder, GateNet.eval, MonoWire.eval, he]
  | succ r ih =>
    let q := halfIndex v
    have hhigh (j : Fin (2 ^ r)) :
        ((GateNet.route (fun j => doubleIndex j false)).seq (weightDecoder r)).eval
          (fun k => decide (k.val ≤ v.val)) j = decide (j = q) := by
      change (weightDecoder r).eval (fun k => decide (2 * k.val + 0 ≤ v.val)) j = _
      have hin : (fun k : Fin (2 ^ r) => decide (2 * k.val + 0 ≤ v.val)) =
          (fun k => decide (k.val ≤ q.val)) := by
        funext k
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, q, halfIndex]
        omega
      rw [hin]; exact ih q j
    let z := Sum.elim (fun k : Fin (2 ^ (r + 1)) => decide (k.val ≤ v.val))
      (fun j : Fin (2 ^ r) => decide (j = q))
    have hp : (parityWire r).eval z = decide (v.val % 2 = 1) := by
      apply Bool.eq_iff_iff.mpr
      simp only [parityWire, orWires_eval, MonoWire.eval, GateOp.apply, Bool.and_eq_true,
        z, Sum.elim_inr, Sum.elim_inl, decide_eq_true_eq, exists_eq_left]
      change 2 * (v.val / 2) + 1 ≤ v.val ↔ v.val % 2 = 1
      omega
    have hz : ((GateNet.route (fun j => doubleIndex j false)).seq (weightDecoder r)).keep.eval
        (fun k => decide (k.val ≤ v.val)) = z := by
      funext j; cases j with
      | inl k => rfl
      | inr k => exact hhigh k
    simp only [weightDecoder, GateNet.eval] at hz ⊢
    -- Fold the saved bundle before unfolding the two rails.
    change (equalityRow i).eval ((parityRails r).eval _ ) = _
    rw [show (Sum.elim (fun k : Fin (2 ^ (r + 1)) => decide (k.val ≤ v.val))
      ((weightDecoder r).eval ((fun k => decide (k.val ≤ v.val)) ∘
        (fun j => doubleIndex j false)))) = z from hz]
    simp only [parityRails, equalityRow, GateNet.eval, MonoWire.eval, GateOp.apply,
      Sum.elim_inl, Sum.elim_inr]
    apply Bool.eq_iff_iff.mpr
    split
    · change (decide (halfIndex i = q) && (parityWire r).eval z) = true ↔ _
      rw [hp]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff, q, halfIndex]
      omega
    · change (decide (halfIndex i = q) && !(parityWire r).eval z) = true ↔ _
      rw [hp]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq, Fin.ext_iff, q, halfIndex]
      omega

theorem weightDecoder_cost (r : Nat) :
    (weightDecoder r).negCount = r ∧ (weightDecoder r).size ≤ 6 * (2 ^ r - 1) := by
  induction r with
  | zero => simp [weightDecoder, GateNet.negCount, GateNet.size, MonoWire.size]
  | succ r ih =>
    have hp : (parityWire r).size ≤ 2 ^ r * (1 + 1) :=
      orWires_size _ 1 (fun _ => le_rfl)
    have hr (i : Fin (2 ^ (r + 1))) : (equalityRow i).size = 1 := rfl
    simp [weightDecoder, parityRails, GateNet.negCount, GateNet.size, ih.1, hr, pow_succ]
    have := ih.2
    have : 0 < 2 ^ r := pow_pos (by decide) _
    omega


/-- Two computations read the same input. Saving the first output makes its gates
available to subsequent routing without copying them. -/
def GateNet.fork (C : GateNet ι α) (D : GateNet ι β) : GateNet ι (Sum α β) :=
  C.keep.seq ((((GateNet.route Sum.inl).seq D).keep).seq
    (.route (Sum.elim (fun a => .inl (.inr a)) Sum.inr)))

def collectOutputs : {m : Nat} → (Fin m → GateNet ι Unit) → GateNet ι (Fin m)
  | 0, _ => .route Fin.elim0
  | _ + 1, C => ((C 0).fork (collectOutputs fun i => C i.succ)).seq
      (.route (Fin.cases (.inl ()) Sum.inr))

theorem collectOutputs_eval {m : Nat} (C : Fin m → GateNet ι Unit) (x : ι → Bool) (i : Fin m) :
    (collectOutputs C).eval x i = (C i).eval x () := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih _ j

theorem collectOutputs_cost {m : Nat} (C : Fin m → GateNet ι Unit) :
    (collectOutputs C).negCount = ∑ i, (C i).negCount ∧
      (collectOutputs C).size = ∑ i, (C i).size := by
  induction m with
  | zero => simp [collectOutputs, GateNet.negCount, GateNet.size]
  | succ m ih =>
    obtain ⟨hn, hs⟩ := ih (fun i => C i.succ)
    simp [collectOutputs, GateNet.fork, GateNet.negCount, GateNet.size, hn, hs,
      Fin.sum_univ_succ]

def weightLabels (n r : Nat) : GateNet (Fin n) (Fin (2 ^ r)) :=
  ((thresholdTable (2 ^ r) (List.finRange n)).seq (.route Fin.castSucc)).seq (weightDecoder r)

def omittedWires (i : Fin n) := (List.finRange n).erase i

theorem omitted_weight (x : Fin n → Bool) (i : Fin n) :
    hammingWeight x = (x i).toNat + wireWeight x (omittedWires i) := by
  have hp := List.perm_cons_erase (l := List.finRange n) (List.mem_finRange i)
  exact (hp.map (fun j => (x j).toNat)).sum_eq

def readComplement (d : Nat) (i : Fin n) : GateNet (Sum (Fin n) (Fin d)) Unit :=
  (((GateNet.route Sum.inl).seq (thresholdTable d (omittedWires i))).keep).seq
    ((GateNet.layer (fun _ : Fin 1 => orWires fun j : Fin d =>
      .conj (.read (.inl (.inr j))) (.read (.inr j.castSucc)))).seq (.route fun _ => 0))

theorem readComplement_eval (d : Nat) (v : Fin d) (x : Fin n → Bool)
    (hv : v.val = hammingWeight x) (i : Fin n) :
    (readComplement d i).eval (Sum.elim x (fun k => decide (k = v))) () = !(x i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [readComplement, GateNet.eval, Function.comp_apply, orWires_eval,
    MonoWire.eval, GateOp.apply, Bool.and_eq_true, Sum.elim_inl, Sum.elim_inr,
    decide_eq_true_eq, exists_eq_left]
  rw [thresholdTable_eval]
  change decide (v.val ≤ wireWeight x (omittedWires i)) = true ↔ (!x i) = true
  rw [decide_eq_true_eq, hv, omitted_weight x i]
  cases x i <;> simp


def fischerInverter (n : Nat) : MultiNegCircuit n n :=
  let r := Nat.clog 2 (n + 1)
  (weightLabels n r).keep.seq (collectOutputs (readComplement (2 ^ r)))

theorem readComplement_cost (d : Nat) (i : Fin n) :
    (readComplement d i).negCount = 0 ∧
      (readComplement d i).size ≤ n * (2 * (d + 1)) + 2 * d := by
  have ⟨hn, hs⟩ := thresholdTable_cost d (omittedWires i)
  have hl : (omittedWires i).length ≤ n := by
    simp [omittedWires]
  have ht := hs.trans (Nat.mul_le_mul_right _ hl)
  have hor := orWires_size (fun j : Fin d =>
    MonoWire.conj (.read (Sum.inl (Sum.inr j) : Sum (Sum (Fin n) (Fin d)) (Fin (d+1))))
      (.read (.inr j.castSucc))) 1 (fun _ => le_rfl)
  simp [readComplement, GateNet.size, GateNet.negCount, hn]
  omega

theorem fischer_poly_inverter_exists (n : Nat) :
    (∀ x i, (fischerInverter n).eval x i = !(x i)) ∧
    (fischerInverter n).negCount = Nat.clog 2 (n + 1) ∧
    (fischerInverter n).size ≤ 24 * (n + 1) ^ 3 := by
  let r := Nat.clog 2 (n + 1)
  let d := 2 ^ r
  have hfit : n + 1 ≤ d := Nat.le_pow_clog (by decide) _
  have hwidth : d ≤ 2 * (n + 1) := by
    change 2 ^ r ≤ _
    cases hr : r with
    | zero => simp; omega
    | succ k =>
      have hk : k < Nat.clog 2 (n + 1) := by change k < r; omega
      have := Nat.pow_lt_of_lt_clog hk
      rw [pow_succ]; omega
  have ⟨htn, hts⟩ := thresholdTable_cost d (List.finRange n)
  rw [List.length_finRange] at hts
  have ⟨hdn, hds⟩ := weightDecoder_cost r
  have ⟨hon, hos⟩ := collectOutputs_cost (readComplement (n := n) d)
  constructor
  · intro x i
    have hw : hammingWeight x ≤ n := by simpa [hammingWeight] using wireWeight_le x (List.finRange n)
    let v : Fin d := ⟨hammingWeight x, by omega⟩
    have he : (weightLabels n r).eval x = fun k => decide (k = v) := by
      funext k
      unfold weightLabels
      change (weightDecoder r).eval (fun j => (thresholdTable d (List.finRange n)).eval x j.castSucc) k = _
      simp_rw [thresholdTable_eval]
      exact weightDecoder_eval r v k
    change (collectOutputs (readComplement d)).eval (Sum.elim x ((weightLabels n r).eval x)) i = _
    rw [collectOutputs_eval, he]
    exact readComplement_eval d v x rfl i
  · have hzero : (collectOutputs (readComplement (n := n) d)).negCount = 0 := by
      simp [hon, fun i => (readComplement_cost d (n := n) i).1]
    have hout : (collectOutputs (readComplement (n := n) d)).size ≤ n * (n * (2 * (d+1)) + 2*d) := by
      rw [hos]
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (readComplement_cost d (n := n) i).2)
    change ((thresholdTable d (List.finRange n)).negCount + 0 + (weightDecoder r).negCount) +
      (collectOutputs (readComplement (n := n) d)).negCount = r ∧
      ((thresholdTable d (List.finRange n)).size + 0 + (weightDecoder r).size) +
        (collectOutputs (readComplement (n := n) d)).size ≤ _
    rw [htn, hdn, hzero]
    refine ⟨by omega, ?_⟩
    have hdec : (weightDecoder r).size ≤ 6 * d := hds.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    calc
      _ ≤ n * (2 * (d + 1)) + 6*d + n * (n * (2 * (d+1)) + 2*d) := by omega
      _ ≤ n * (2 * (2*(n+1) + 1)) + 6*(2*(n+1)) +
          n * (n * (2 * (2*(n+1)+1)) + 2*(2*(n+1))) := by gcongr
      _ ≤ _ := by nlinarith [Nat.zero_le n, Nat.zero_le (n^2), Nat.zero_le (n^3)]

/-! ## Automorphisms of the Boolean cube -/

def allZeros (n : Nat) : Fin n → Bool := fun _ => false
def allOnes (n : Nat) : Fin n → Bool := fun _ => true
def basisBit (i : Fin n) : Fin n → Bool := fun j => decide (j = i)

theorem basisBit_le {x : Fin n → Bool} {i : Fin n} : WireLE (basisBit i) x ↔ x i = true := by
  constructor
  · intro h; exact h i (by simp [basisBit])
  · intro hi j hj
    have : j = i := by simpa [basisBit] using hj
    simpa [this] using hi

/-- A permutation of a finite set preserves the cardinality of every subset.
Applied to ordered pairs this makes a monotone cube bijection order-reflecting. -/
theorem cube_order_reflects {F : (Fin n → Bool) → (Fin n → Bool)} (hb : Function.Bijective F)
    (hm : ∀ i, IsMonotoneBool (fun x => F x i)) {x y} (h : WireLE (F x) (F y)) : WireLE x y := by
  classical
  let P := Fin n → Bool
  let e := Equiv.ofBijective F hb
  let E := Equiv.prodCongr e e
  let s := Finset.univ.filter (fun p : P × P => WireLE p.1 p.2)
  have hsub : s.map E.toEmbedding ⊆ s := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    have hq' : WireLE q.1 q.2 := (Finset.mem_filter.mp hq).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => hm i _ _ hq'⟩
  have heq : s.map E.toEmbedding = s := Finset.eq_of_subset_of_card_le hsub (by simp)
  have hp : E (x,y) ∈ s.map E.toEmbedding := by
    rw [heq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  obtain ⟨p, hp, he⟩ := Finset.mem_map.mp hp
  have : p = (x,y) := E.injective he
  exact (Finset.mem_filter.mp (this ▸ hp : (x,y) ∈ s)).2

theorem hammingWeight_perm (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    hammingWeight (fun i => x (σ i)) = hammingWeight x := by
  have hp := ((Equiv.Perm.map_finRange_perm σ).map (fun j => (x j).toNat)).sum_eq
  simpa only [hammingWeight, wireWeight, List.map_map, Function.comp_apply] using hp

theorem monotone_bijection_is_coord_perm {F : (Fin n → Bool) → (Fin n → Bool)}
    (hb : Function.Bijective F) (hm : ∀ i, IsMonotoneBool (fun x => F x i)) :
    ∃ σ : Equiv.Perm (Fin n), (∀ x i, F x i = x (σ i)) ∧
      (∀ x, hammingWeight (F x) = hammingWeight x) ∧
      ∀ i, F (basisBit (σ i)) = basisBit i := by
  classical
  have hz : F (allZeros n) = allZeros n := by
    obtain ⟨a, ha⟩ := hb.2 (allZeros n)
    funext j
    cases hj : F (allZeros n) j with
    | false => rfl
    | true =>
      have := hm j _ _ (show WireLE (allZeros n) a by simp [WireLE, allZeros]) hj
      simp [ha, allZeros] at this
  have atom (i : Fin n) : ∃ j, F (basisBit j) = basisBit i := by
    obtain ⟨a, ha⟩ := hb.2 (basisBit i)
    have hne : a ≠ allZeros n := by
      intro he; have := congrFun (hz.symm.trans (he ▸ ha)) i; simp [allZeros, basisBit] at this
    obtain ⟨j, hj⟩ : ∃ j, a j = true := by
      by_contra! hall
      exact hne (funext fun j => by simpa [allZeros] using hall j)
    have hle : WireLE (F (basisBit j)) (basisBit i) :=
      ha ▸ fun k => hm k _ _ (basisBit_le.mpr hj)
    have hn : F (basisBit j) ≠ allZeros n := by
      intro h
      have := congrFun (hb.1 (h.trans hz.symm)) j
      simp [allZeros, basisBit] at this
    have off (k : Fin n) (hk : k ≠ i) : F (basisBit j) k = false := by
      cases h : F (basisBit j) k with
      | false => rfl
      | true => simpa [basisBit, hk] using hle k h
    refine ⟨j, funext fun k => ?_⟩
    by_cases hk : k = i
    · subst k
      cases h : F (basisBit j) i with
      | true => simp [basisBit]
      | false =>
        exact (hn (funext fun k => by
          by_cases he : k = i
          · subst k; exact h
          · exact off k he)).elim
    · simp [basisBit, hk, off k hk]
  choose s hs using atom
  have hinj : Function.Injective s := by
    intro i j he
    have heq : basisBit i = basisBit j := (hs i).symm.trans (he ▸ hs j)
    simpa [basisBit] using (congrFun heq i).symm
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective s ((Finite.injective_iff_bijective).mp hinj)
  have coords (x : Fin n → Bool) (i : Fin n) : F x i = x (σ i) := by
    apply Bool.eq_iff_iff.mpr
    rw [← basisBit_le, ← hs i, ← basisBit_le]
    exact ⟨cube_order_reflects hb hm, fun h k => hm k _ _ h⟩
  refine ⟨σ, coords, fun x => ?_, hs⟩
  rw [funext (coords x)]
  exact hammingWeight_perm σ x


/-! ## The full-chain distinguisher -/

def canonVertex (n k : Nat) : Fin n → Bool := fun i => decide (i.val < k)
def canonChain (n : Nat) := List.ofFn fun k : Fin (n+1) => canonVertex n k

theorem canonChain_monotone (n : Nat) : IsMonotoneChain (canonChain n) := by
  apply List.isChain_ofFn.mpr
  intro k _ i
  simp [canonVertex]
  omega

theorem canonVertex_injective (n : Nat) :
    Function.Injective (fun k : Fin (n+1) => canonVertex n k) := by
  intro a b h
  apply Fin.ext
  have sep (u v : Fin (n+1)) (hu : u.val < v.val) (he : canonVertex n u = canonVertex n v) : False := by
    let i : Fin n := ⟨u.val, by have := v.isLt; omega⟩
    have hi := congrFun he i
    simp [canonVertex, i, hu] at hi
  rcases lt_trichotomy a.val b.val with hl | he | hg
  · exact (sep a b hl h).elim
  · exact he
  · exact (sep b a hg h.symm).elim

def bitChainDecreases (b : Fin (n+1) → Bool) : Nat :=
  ∑ i : Fin n, dropBit (b i.castSucc) (b i.succ)

theorem ofFn_chainDecreases (f : α → Bool) (v : Fin (n+1) → α) :
    chainDecreases f (List.ofFn v) = bitChainDecreases (fun i => f (v i)) := by
  induction n with
  | zero => simp [List.ofFn_succ, chainDecreases, bitChainDecreases]
  | succ n ih =>
    rw [List.ofFn_succ]
    have hl := List.ofFn_succ (f := fun i => v i.succ)
    rw [hl, chainDecreases, ← hl, ih]
    unfold bitChainDecreases
    rw [Fin.sum_univ_succ (n := n)]
    rfl

def bitReal (b : Bool) : ℝ := if b then 1 else 0

theorem bit_telescopes (b : Fin (n+1) → Bool) :
    (∑ i : Fin n, (bitReal (b i.succ) - bitReal (b i.castSucc))) =
      bitReal (b (Fin.last n)) - bitReal (b 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have ht := ih (fun j => b j.succ)
    change _ + (∑ j : Fin n, (bitReal (b j.succ.succ) - bitReal (b j.castSucc.succ))) = _
    rw [ht]
    simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.succ_last]
    ring

theorem bitChainDecreases_bound (b : Fin (n+1) → Bool) : 2 * bitChainDecreases b ≤ n+1 := by
  have edge (a c : Bool) : 2 * (dropBit a c : ℝ) ≤ 1 - (bitReal c - bitReal a) := by
    cases a <;> cases c <;> norm_num [bitReal, dropBit]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin n) _ => edge (b i.castSucc) (b i.succ))
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, bit_telescopes] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
  have h : (2 : ℝ) * (bitChainDecreases b : ℝ) ≤ n + 1 := by
    unfold bitChainDecreases
    push_cast
    cases h₁ : b 0 <;> cases h₂ : b (Fin.last n) <;> simp [bitReal, h₁, h₂] at hs <;> linarith
  exact_mod_cast h

/-- Fixing two distinct coordinates leaves exactly n−1 free chain vertices. -/
theorem edge_drop_count (i : Fin n) :
    (∑ b : Fin (n+1) → Bool, dropBit (b i.castSucc) (b i.succ)) = 2 ^ (n-1) := by
  classical
  let a := i.castSucc
  let c := i.succ
  have hac : a ≠ c := by intro he; have := congrArg Fin.val he; dsimp [a,c] at this; omega
  let S := Function.update (fun _ : Fin (n+1) => (Finset.univ : Finset Bool)) a {true}
  have hc : false ∈ S c := by simp [S, Function.update_of_ne hac.symm]
  have hset : Finset.univ.filter (fun b : Fin (n+1) → Bool => b a = true ∧ b c = false) =
      (Fintype.piFinset S).filter (fun b => b c = false) := by
    rw [show Fintype.piFinset S = Finset.univ.filter
      (fun b : Fin (n+1) → Bool => b a = true) by
        simpa [S] using Fintype.piFinset_update_singleton_eq_filter_piFinset_eq
          (fun _ : Fin (n+1) => (Finset.univ : Finset Bool)) a (Finset.mem_univ true)]
    ext; simp
  calc
    _ = (Finset.univ.filter (fun b : Fin (n+1) → Bool => b a = true ∧ b c = false)).card := by
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro b _
      change dropBit (b a) (b c) = _
      cases b a <;> cases b c <;> decide
    _ = ∏ j ∈ Finset.univ.erase c, (S j).card := by
      rw [hset, Fintype.card_filter_piFinset_eq_of_mem S c hc]
    _ = 2 ^ (n-1) := by
      have ha : a ∈ Finset.univ.erase c := Finset.mem_erase.mpr ⟨hac, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ ha]
      have hprod : (∏ j ∈ (Finset.univ.erase c).erase a, (S j).card) =
          ∏ _j ∈ (Finset.univ.erase c).erase a, 2 := by
        apply Finset.prod_congr rfl
        intro j hj
        simp [S, Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [hprod]
      simp [S, Finset.card_erase_of_mem ha]

theorem uniform_chain_expected_decreases (n : Nat) (hn : 1 ≤ n) :
    (∑ b : Fin (n+1) → Bool, (bitChainDecreases b : ℝ)) = (n : ℝ) * 2 ^ (n-1) ∧
      (∑ b : Fin (n+1) → Bool, (bitChainDecreases b : ℝ)) / 2 ^ (n+1) = n / 4 := by
  have hs : (∑ b : Fin (n+1) → Bool, bitChainDecreases b) = n * 2 ^ (n-1) := by
    unfold bitChainDecreases
    rw [Finset.sum_comm]
    simp [edge_drop_count]
  have hr : (∑ b : Fin (n+1) → Bool, (bitChainDecreases b : ℝ)) = (n : ℝ) * 2 ^ (n-1) := by
    exact_mod_cast hs
  refine ⟨hr, ?_⟩
  rw [hr, show n+1 = (n-1)+2 by omega, pow_add]
  field_simp
  ring

noncomputable def chainTestProbability (n r : Nat) : ℝ :=
  ((Finset.univ.filter (fun b : Fin (n+1) → Bool => 2 ^ r - 1 < bitChainDecreases b)).card : ℝ) /
    2 ^ (n+1)

theorem uniform_chain_tail (n r : Nat) (hn : 1 ≤ n) :
    ((n : ℝ) - 4 * ((2 ^ r - 1 : Nat) : ℝ)) / (2 * ((n+1 : Nat) : ℝ)) ≤
      chainTestProbability n r := by
  let t := 2 ^ r - 1
  let good := Finset.univ.filter (fun b : Fin (n+1) → Bool => t < bitChainDecreases b)
  have edge (b : Fin (n+1) → Bool) : 2 * bitChainDecreases b ≤
      2*t + (if t < bitChainDecreases b then n+1 else 0) := by
    split <;> have := bitChainDecreases_bound b <;> omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun b _ => edge b)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite] at hsum
  have hnat : 2 * (∑ b : Fin (n+1) → Bool, bitChainDecreases b) ≤
      2 ^ (n+1) * (2*t) + good.card * (n+1) := by
    simpa [good, Fintype.card_pi_const, Nat.mul_comm] using hsum
  have hreal : 2 * (∑ b : Fin (n+1) → Bool, (bitChainDecreases b : ℝ)) ≤
      (2 : ℝ) ^ (n+1) * (2*t) + good.card * (n+1 : ℕ) := by exact_mod_cast hnat
  have havg := (uniform_chain_expected_decreases n hn).2
  have hpow : (0 : ℝ) < 2 ^ (n+1) := by positivity
  rw [div_eq_iff hpow.ne'] at havg
  change ((n : ℝ) - 4 * (t : ℝ)) / (2 * ((n+1 : Nat) : ℝ)) ≤ (good.card : ℝ) / 2 ^ (n+1)
  apply (div_le_div_iff₀ (by positivity) hpow).mpr
  push_cast at *
  nlinarith

/-- The chain test rejects every key whose circuit respects the budget. Its
acceptance advantage against independent uniform chain bits is at least the
displayed bound. It uses n+1 fixed queries. -/
theorem no_prf_below_log_negations (n r : Nat) (hn : 1 ≤ n) :
    (∀ C : NegCircuit n, C.negCount ≤ r →
      ¬ (2 ^ r - 1 < chainDecreases C.eval (canonChain n))) ∧
    ∀ ε : ℝ, ε < ((n : ℝ) - 4 * ((2 ^ r - 1 : Nat) : ℝ)) / (2 * ((n+1 : Nat) : ℝ)) →
      ε < chainTestProbability n r := by
  constructor
  · intro C hc
    have hd := (markov_negation_lower_bound C _ (canonChain_monotone n)).1
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hc
    omega
  · intro ε hε
    exact lt_of_lt_of_le hε (uniform_chain_tail n r hn)

/-- Every assignment on the canonical chain has the same number of extensions
to a full truth table. Consequently any Boolean chain test has exactly the
same acceptance probability in the two uniform experiments. -/
theorem uniform_chain_restriction (n : Nat) (test : (Fin (n+1) → Bool) → Bool) :
    ((Finset.univ.filter (fun f : (Fin n → Bool) → Bool =>
      test (fun k => f (canonVertex n k)) = true)).card : ℝ) /
      Fintype.card ((Fin n → Bool) → Bool) =
    ((Finset.univ.filter (fun b => test b = true)).card : ℝ) / 2 ^ (n+1) := by
  classical
  let v (k : Fin (n+1)) := canonVertex n k
  let off := {x : Fin n → Bool // x ∉ Set.range v}
  let e := Equiv.ofInjective v (canonVertex_injective n)
  let split := Equiv.piEquivPiSubtypeProd (fun x => x ∈ Set.range v) (fun _ => Bool)
  let E : ((Fin n → Bool) → Bool) ≃ (Fin (n+1) → Bool) × (off → Bool) :=
    split.trans (Equiv.prodCongr (e.symm.arrowCongr (Equiv.refl Bool)) (Equiv.refl _))
  let good := Finset.univ.filter (fun b => test b = true)
  have hc : (Finset.univ.filter (fun f : (Fin n → Bool) → Bool =>
      test (fun k => f (canonVertex n k)) = true)).card =
      (good ×ˢ (Finset.univ : Finset (off → Bool))).card := by
    apply Finset.card_equiv E
    intro f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      and_true, good]
    rfl
  have htotal := Fintype.card_congr E
  rw [Fintype.card_prod, Fintype.card_pi_const, Fintype.card_bool] at htotal
  rw [hc, Finset.card_product, Finset.card_univ, htotal]
  push_cast
  have hpos : (Fintype.card (off → Bool) : ℝ) ≠ 0 := by positivity
  field_simp
  rfl

theorem keyed_chain_advantage {κ : Type} [Fintype κ] [Nonempty κ] (C : κ → NegCircuit n)
    (r : Nat) (hn : 1 ≤ n) (budget : ∀ k, (C k).negCount ≤ r) (ε : ℝ)
    (hε : ε < ((n : ℝ) - 4 * ((2 ^ r - 1 : Nat) : ℝ)) / (2 * ((n+1 : Nat) : ℝ))) :
    ε < ((Finset.univ.filter (fun f : (Fin n → Bool) → Bool =>
      2 ^ r - 1 < chainDecreases f (canonChain n))).card : ℝ) /
      Fintype.card ((Fin n → Bool) → Bool) -
      ((Finset.univ.filter (fun k => 2 ^ r - 1 < chainDecreases (C k).eval (canonChain n))).card : ℝ) /
        Fintype.card κ := by
  have h := no_prf_below_log_negations n r hn
  have hempty : Finset.univ.filter (fun k => 2 ^ r - 1 < chainDecreases (C k).eval (canonChain n)) =
      ∅ := Finset.filter_eq_empty_iff.mpr fun k _ => h.1 (C k) (budget k)
  have zero : (0 : ℝ) / Fintype.card κ = 0 :=
    (div_eq_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).2 (zero_mul _).symm
  rw [hempty, Finset.card_empty, Nat.cast_zero, zero, sub_zero]
  have he := uniform_chain_restriction n (fun b => decide (2 ^ r - 1 < bitChainDecreases b))
  simp only [decide_eq_true_eq] at he
  simpa only [canonChain, ofFn_chainDecreases] using (h.2 ε hε).trans_eq he.symm

/-! ## Operational cost of the seams -/

noncomputable def stepDiffVec (f : (Fin n → Bool) → Bool) (c : List (Fin n → Bool)) :
    Fin n → ℝ := fun k =>
  bitReal (f (c.getD (k.val+1) (allZeros n))) - bitReal (f (c.getD k.val (allZeros n)))

theorem chain_step_baseNorm_eq_variation (f : (Fin n → Bool) → Bool) :
    (OperationalSpace.SimplexBase.classicalBaseNormSpace (Fin n)).baseSeminorm
      (stepDiffVec f (canonChain n)) =
      2 * (chainDecreases f (canonChain n) : ℝ) +
        (bitReal (f (allOnes n)) - bitReal (f (allZeros n))) := by
  let b (k : Fin (n+1)) := f (canonVertex n k)
  have hstep (k : Fin n) : stepDiffVec f (canonChain n) k =
      bitReal (b k.succ) - bitReal (b k.castSucc) := by
    have h₁ : k.val + 1 < n + 1 := Nat.succ_lt_succ k.isLt
    have h₀ : k.val < n + 1 := Nat.lt_succ_of_lt k.isLt
    simp only [stepDiffVec, canonChain, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      dif_pos h₁, dif_pos h₀, Option.getD_some]
    rfl
  have habs (a c : Bool) : |bitReal c - bitReal a| =
      2 * (dropBit a c : ℝ) + (bitReal c - bitReal a) := by
    cases a <;> cases c <;> norm_num [bitReal, dropBit]
  have hend : b (Fin.last n) = f (allOnes n) := by
    apply congrArg f; funext i; simp [canonVertex, allOnes, i.isLt]
  have hstart : b 0 = f (allZeros n) := by
    apply congrArg f; funext i; simp [canonVertex, allZeros]
  rw [OperationalSpace.SimplexBase.classical_baseSeminorm_eq_l1]
  simp_rw [hstep, habs]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, bit_telescopes, hend, hstart]
  change _ = 2 * (chainDecreases f (List.ofFn _) : ℝ) + _
  rw [ofFn_chainDecreases]
  simp [bitChainDecreases, b]

/-- A nonempty monotone chain has at most this many boundaries between
constant NOT tuples, regardless of whether the final output notices a boundary. -/
theorem seamChanges_bound (C : NegCircuit n) (c : List (Fin n → Bool))
    (hc : IsMonotoneChain c) : seamChanges C c ≤ 2 ^ C.negCount - 1 := by
  cases c with
  | nil => exact Nat.zero_le _
  | cons u t =>
    have hb := seamChanges_le_rank C u t hc
    have hr := binaryRank_lt (C.net.trace u)
    rw [C.net.trace_length] at hr
    change _ < 2 ^ C.negCount at hr
    omega

end CompositionalDepth
