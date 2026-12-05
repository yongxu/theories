import Becoming.LinearGluing
import Becoming.FieldElimination
import Becoming.Gluing
import Becoming.StandpointReports
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

/-! Boolean constraint languages, their algorithms, and the reduction to three reports. -/
namespace ComplexityBarriers

def PreservesRel {D : Type*} {r m : ℕ} (f : (Fin m → D) → D)
    (R : (Fin r → D) → Prop) : Prop :=
  ∀ rows : Fin m → Fin r → D, (∀ i, R (rows i)) → R (fun j => f (fun i => rows i j))

def tri {D : Type*} (x y z : D) : Fin 3 → D := ![x, y, z]

def IsMaltsev {D : Type*} (f : (Fin 3 → D) → D) : Prop :=
  ∀ x y, f (tri x y y) = x ∧ f (tri y y x) = x

def IsMajority {D : Type*} (f : (Fin 3 → D) → D) : Prop :=
  ∀ x y, f (tri x x y) = x ∧ f (tri x y x) = x ∧ f (tri y x x) = x

def IsWNU {D : Type*} {m : ℕ} (f : (Fin m → D) → D) : Prop :=
  2 ≤ m ∧ (∀ x, f (fun _ => x) = x) ∧
    ∀ x y (i j : Fin m), f (fun k => if k = i then y else x) =
      f (fun k => if k = j then y else x)

def boolConst0 (_ : Fin 1 → Bool) := false
def boolConst1 (_ : Fin 1 → Bool) := true
def boolAnd (t : Fin 2 → Bool) := t 0 && t 1
def boolOr (t : Fin 2 → Bool) := t 0 || t 1
def boolMaj (t : Fin 3 → Bool) := (t 0 && t 1) || (t 0 && t 2) || (t 1 && t 2)
def boolXor3 (t : Fin 3 → Bool) := (t 0 ^^ t 1) ^^ t 2

abbrev Lit (n : ℕ) := Fin n × Bool
def evalLit {n : ℕ} (v : Fin n → Bool) (l : Lit n) := v l.1 == l.2

structure ThreeCNF where
  numVars : ℕ
  clauses : List (Lit numVars × Lit numVars × Lit numVars)

def clauseValue {n : ℕ} (v : Fin n → Bool) (q : Lit n × Lit n × Lit n) :=
  evalLit v q.1 || evalLit v q.2.1 || evalLit v q.2.2

def Satisfiable3CNF (φ : ThreeCNF) : Prop :=
  ∃ v, ∀ q ∈ φ.clauses, clauseValue v q = true

/-! ## Constant-valid Boolean constraints -/

/-- A constraint specifies its relation and the variables filling its argument places. -/
structure BoolConstraint (n : ℕ) where
  arity : ℕ
  relation : (Fin arity → Bool) → Prop
  scope : Fin arity → Fin n

abbrev BoolCSP (n : ℕ) := List (BoolConstraint n)
def SatBoolCSP {n : ℕ} (cs : BoolCSP n) : Prop :=
  ∃ v : Fin n → Bool, ∀ c ∈ cs, c.relation (v ∘ c.scope)

/-- A constant-valid language includes the corresponding constant tuple in every relation.
Unary constant preservation gives this for every inhabited relation. -/
def ConstantValid {n : ℕ} (b : Bool) (cs : BoolCSP n) : Prop :=
  ∀ c ∈ cs, c.relation (fun _ => b)

theorem constant_valid_iff_inhabited_preserved {r : ℕ} (b : Bool)
    (R : (Fin r → Bool) → Prop) :
    R (fun _ => b) ↔ (∃ t, R t) ∧ PreservesRel (fun _ : Fin 1 → Bool => b) R := by
  constructor
  · intro h
    exact ⟨⟨_, h⟩, fun _ _ => h⟩
  · rintro ⟨⟨t, ht⟩, hp⟩
    exact hp (fun _ => t) (fun _ => ht)

/-- With the validity promise the algorithm returns immediately, including on the empty CSP. -/
def constantValidSolve {n : ℕ} (_ : BoolCSP n) : Bool := true

theorem zeroValid_sat_trivial {n : ℕ} (cs : BoolCSP n) (h : ConstantValid false cs) :
    constantValidSolve cs = true ↔ SatBoolCSP cs :=
  ⟨fun _ => ⟨fun _ => false, h⟩, fun _ => rfl⟩

theorem oneValid_sat_trivial {n : ℕ} (cs : BoolCSP n) (h : ConstantValid true cs) :
    constantValidSolve cs = true ↔ SatBoolCSP cs :=
  ⟨fun _ => ⟨fun _ => true, h⟩, fun _ => rfl⟩

theorem boolMaj_isMajority : IsMajority boolMaj := by unfold IsMajority; decide

/-! ## Affine operations, exchange, and Gaussian elimination -/

section FieldRows

open Becoming

/-- The torsor operation of the additive group of a discrete field. -/
def fieldAffineOp {F : Type} (Fd : DiscreteField F) (x y z : F) : F :=
  Fd.add x (Fd.add (Fd.neg y) z)

theorem fieldAffineOp_isMaltsev {F : Type} (Fd : DiscreteField F) :
    IsMaltsev (fun a => fieldAffineOp Fd (a 0) (a 1) (a 2)) := by
  intro x y
  change fieldAffineOp Fd x y y = x ∧ fieldAffineOp Fd y y x = x
  constructor
  · rw [fieldAffineOp, DiscreteField.neg_add, Fd.add_zero]
  · rw [fieldAffineOp, ← Fd.add_assoc, Fd.add_neg, Fd.zero_add]

/-- On crossed coordinates the two Maltsev identities alone suffice. This is the
exchange theorem for general additive systems, including systems without field scalars. -/
theorem linear_support_maltsev_of_crossing {K C G A : Type} {M : Amounts A}
    (S : LinearSystem K C G M) (cancel : Amounts.Cancellative M) (k : K)
    (f : (Fin 3 → G) → G) (law : IsMaltsev f) (a b c : C → G)
    (cross : ∀ j, j ∈ S.claims → a j = b j ∨ b j = c j)
    (ha : S.support k a) (hb : S.support k b) (hc : S.support k c) :
    S.support k (fun j => f (tri (a j) (b j) (c j))) := by
  apply S.support_exchange cancel k (v₁ := a) (v₂ := b) (v₃ := c) _ ha hb hc
  intro j hj
  rcases cross j hj with h | h
  · exact Or.inl ⟨h, by rw [h]; exact ((law (c j) (b j)).2).symm⟩
  · exact Or.inr ⟨by rw [h]; exact ((law (a j) (c j)).1).symm, h.symm⟩

/-- For linear field rows, the identity (x − y + z) + y = x + z holds on
every coordinate, so the exchange equality extends to unrestricted triples. -/
theorem affine_row_closed {F C : Type} (Fd : DiscreteField F)
    (xs : List C) (r : DiscreteField.Row C F) (vs : Fin 3 → C → F)
    (met : ∀ i, Fd.value xs r (vs i) = r.rhs) :
    Fd.value xs r (fun j => fieldAffineOp Fd (vs 0 j) (vs 1 j) (vs 2 j)) = r.rhs := by
  let w := fun j => fieldAffineOp Fd (vs 0 j) (vs 1 j) (vs 2 j)
  change Fd.value xs r w = r.rhs
  have addValue (a b : C → F) :
      Fd.value xs r (fun j => Fd.add (a j) (b j)) = Fd.add (Fd.value xs r a) (Fd.value xs r b) :=
    (Amounts.totalOf_congr (M := Fd.amounts) (l := xs)
      (b := fun j => Fd.add (Fd.mul (r.coef j) (a j)) (Fd.mul (r.coef j) (b j)))
      (fun j _ => Fd.left_distrib _ _ _)).trans (Amounts.totalOf_add (M := Fd.amounts) xs)
  have eqAt (j : C) : Fd.add (w j) (vs 1 j) = Fd.add (vs 0 j) (vs 2 j) := by
    dsimp only [w, fieldAffineOp]
    rw [Fd.add_assoc, Fd.add_assoc, Fd.add_comm (vs 2 j) (vs 1 j),
      ← Fd.add_assoc (Fd.neg _), DiscreteField.neg_add, Fd.zero_add]
  apply DiscreteField.add_cancel (Fd := Fd) (c := r.rhs)
  calc Fd.add (Fd.value xs r w) r.rhs
      = Fd.add (Fd.value xs r w) (Fd.value xs r (vs 1)) := by rw [met 1]
    _ = Fd.value xs r (fun j => Fd.add (w j) (vs 1 j)) := (addValue ..).symm
    _ = Fd.value xs r (fun j => Fd.add (vs 0 j) (vs 2 j)) := congrArg _ (funext eqAt)
    _ = Fd.add r.rhs r.rhs := by rw [addValue, met 0, met 2]

theorem field_linear_row_preserved_by_affine {F : Type} {n : Nat} (Fd : DiscreteField F)
    (xs : List (Fin n)) (r : DiscreteField.Row (Fin n) F) :
    PreservesRel (fun a : Fin 3 → F => fieldAffineOp Fd (a 0) (a 1) (a 2))
      (fun v => Fd.value xs r v = r.rhs) :=
  affine_row_closed Fd xs r

theorem boolField_affine_eq_xor3 :
    (fun a : Fin 3 → Bool => fieldAffineOp boolField (a 0) (a 1) (a 2)) = boolXor3 := by
  funext a
  change addParity (a 0) (addParity (a 1) (a 2)) = _
  unfold boolXor3
  cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl

theorem parity_constraint_closed {C : Type} (xs : List C) (r : ParityConstraint C)
    (vs : Fin 3 → C → Bool) (met : ∀ i, r.value xs (vs i) = r.odd) :
    r.value xs (fun j => boolXor3 (fun i => vs i j)) = r.odd := by
  rw [← boolField_affine_eq_xor3]
  let row : DiscreteField.Row C Bool := ⟨r.counts, r.odd⟩
  have val (v : C → Bool) : boolField.value xs row v = r.value xs v :=
    totalOf_bool (fun j => r.counts j && v j) xs
  exact (val _).symm.trans (affine_row_closed boolField xs row vs
    (fun i => (val _).trans (met i)))

theorem f2_parity_preserved_by_xor3 {n : Nat} (xs : List (Fin n)) (r : ParityConstraint (Fin n)) :
    IsMaltsev boolXor3 ∧ PreservesRel boolXor3 (fun v => r.value xs v = r.odd) :=
  ⟨boolField_affine_eq_xor3 ▸ fieldAffineOp_isMaltsev boolField, parity_constraint_closed xs r⟩

namespace Gaussian

abbrev Row (n : Nat) := DiscreteField.Row (Fin n) Bool

def Sat (xs : List (Fin n)) (rs : List (Row n)) : Prop :=
  ∃ v, ∀ r ∈ rs, boolField.value xs r v = r.rhs

/-- Tabulate once per addition, so later coefficient probes never replay past additions. -/
def dense (r : Row n) : Row n :=
  let bits := Vector.ofFn r.coef
  ⟨fun j => bits[j], r.rhs⟩

theorem dense_eq (r : Row n) : dense r = r := by
  cases r
  simp [dense]

def clear (x : Fin n) (p r : Row n) : Row n :=
  if r.coef x then dense (boolField.comb r p true) else r

theorem clear_zero {x : Fin n} {p : Row n} (pivot : p.coef x = true) (r : Row n) :
    (clear x p r).coef x = false := by
  unfold clear
  split <;> rename_i h
  · rw [dense_eq]
    change addParity (r.coef x) (true && p.coef x) = false
    rw [h, pivot]
    rfl
  · simpa using h

theorem clear_met {xs : List (Fin n)} {p : Row n} {v : Fin n → Bool}
    (pivot : boolField.value xs p v = p.rhs) (x : Fin n) (r : Row n) :
    boolField.value xs (clear x p r) v = (clear x p r).rhs ↔ boolField.value xs r v = r.rhs := by
  unfold clear
  split
  · rw [dense_eq, boolField.value_comb, pivot]
    change addParity (boolField.value xs r v) p.rhs = addParity r.rhs p.rhs ↔ _
    cases boolField.value xs r v <;> cases r.rhs <;> cases p.rhs <;> decide
  · rfl

theorem free_column (x : Fin n) (xs : List (Fin n)) (rs : List (Row n))
    (zero : ∀ r ∈ rs, r.coef x = false) : Sat (x :: xs) rs ↔ Sat xs rs := by
  have eqv (v : Fin n → Bool) (r : Row n) (hr : r ∈ rs) :
      boolField.value (x :: xs) r v = boolField.value xs r v := by
    change addParity (r.coef x && v x) _ = _
    rw [zero r hr]
    rfl
  constructor <;> rintro ⟨v, hv⟩ <;> refine ⟨v, fun r hr => ?_⟩
  · exact (eqv v r hr).symm.trans (hv r hr)
  · exact (eqv v r hr).trans (hv r hr)

theorem pivot_column (x : Fin n) (xs : List (Fin n)) (rs : List (Row n)) (p : Row n)
    (fresh : x ∉ xs) (pmem : p ∈ rs) (pivot : p.coef x = true) :
    Sat (x :: xs) rs ↔ Sat xs (rs.map (clear x p)) := by
  have drop (r : Row n) (v : Fin n → Bool) :
      boolField.value (x :: xs) (clear x p r) v = boolField.value xs (clear x p r) v := by
    change addParity ((clear x p r).coef x && v x) _ = _
    rw [clear_zero pivot]
    rfl
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_⟩
    intro s hs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    exact (drop r v).symm.trans ((clear_met (hv p pmem) x r).mpr (hv r hr))
  · rintro ⟨v, hv⟩
    let w := fun j => if j = x then addParity p.rhs (boolField.value xs p v) else v j
    have rest (r : Row n) : boolField.value xs r w = boolField.value xs r v :=
      Amounts.totalOf_congr (M := boolField.amounts) (fun j hj => by
        change (r.coef j && w j) = (r.coef j && v j)
        simp [w, show j ≠ x from fun e => fresh (e ▸ hj)])
    have hp : boolField.value (x :: xs) p w = p.rhs := by
      change addParity (p.coef x && w x) (boolField.value xs p w) = p.rhs
      rw [pivot, rest]
      simp only [w, if_pos rfl, Bool.true_and]
      cases p.rhs <;> cases boolField.value xs p v <;> rfl
    refine ⟨w, fun r hr => (clear_met hp x r).mp ?_⟩
    exact (drop r w).trans ((rest _).trans (hv _ (List.mem_map.mpr ⟨r, hr, rfl⟩)))

/-- The second component charges a full pivot scan and, when applicable, one dense
row update per input row, plus the terminal right-hand-side scan. A dense update
charges its pivot-column test, one slot per coefficient and one for the right-hand side.
On dense array inputs each slot takes a constant number of Boolean and array operations. -/
def run : List (Fin n) → List (Row n) → Bool × Nat
  | [], rs => (rs.all (fun r => !r.rhs), rs.length)
  | x :: xs, rs =>
    match rs.find? (fun r => r.coef x) with
    | none =>
      let (ans, work) := run xs rs
      (ans, rs.length + work)
    | some p =>
      let (ans, work) := run xs (rs.map (clear x p))
      (ans, rs.length + rs.length * (n + 2) + work)

theorem run_iff_sat (xs : List (Fin n)) (distinct : Distinct xs) (rs : List (Row n)) :
    (run xs rs).1 = true ↔ Sat xs rs := by
  induction xs generalizing rs with
  | nil =>
    change rs.all _ = true ↔ _
    rw [List.all_eq_true]
    constructor
    · intro h
      refine ⟨fun _ => false, fun r hr => ?_⟩
      change false = r.rhs
      exact ((Bool.not_eq_true' _).mp (h r hr)).symm
    · rintro ⟨v, hv⟩ r hr
      have h : false = r.rhs := hv r hr
      rw [← h]
      rfl
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := distinct
    cases h : rs.find? (fun r => r.coef x) with
    | none =>
      simpa [run, h] using (ih tail rs).trans (free_column x xs rs
        (fun r hr => by simpa using List.find?_eq_none.mp h r hr)).symm
    | some p =>
      simpa [run, h] using (ih tail (rs.map (clear x p))).trans
        (pivot_column x xs rs p fresh (List.mem_of_find?_eq_some h)
          (List.find?_some (p := fun r : Row n => r.coef x) h)).symm

theorem run_work_bound (xs : List (Fin n)) (rs : List (Row n)) :
    (run xs rs).2 ≤ xs.length * (rs.length * (n + 3)) + rs.length := by
  induction xs generalizing rs with
  | nil => simp [run]
  | cons x xs ih =>
    cases h : rs.find? (fun r => r.coef x) with
    | none =>
      have b := ih rs
      simp only [run, h, List.length_cons, Nat.succ_mul]
      have : rs.length ≤ rs.length * (n + 3) := by
        exact Nat.le_mul_of_pos_right _ (by omega)
      omega
    | some p =>
      have b := ih (rs.map (clear x p))
      simp only [List.length_map] at b
      simp only [run, h, List.length_cons, Nat.succ_mul]
      have e : rs.length * (n + 3) = rs.length * (n + 2) + rs.length := Nat.mul_succ ..
      omega

theorem distinct_of_nodup {α : Type} (xs : List α) (h : xs.Nodup) : Distinct xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp h
    exact ⟨fresh, ih tail⟩

end Gaussian

def affineSolve (rs : List (Gaussian.Row n)) : Bool :=
  (Gaussian.run (List.finRange n) rs).1

theorem affineSolve_iff_sat (rs : List (Gaussian.Row n)) :
    affineSolve rs = true ↔ Gaussian.Sat (List.finRange n) rs :=
  Gaussian.run_iff_sat _ (Gaussian.distinct_of_nodup _ (List.nodup_finRange n)) rs

theorem affineSolve_work_bound (rs : List (Gaussian.Row n)) :
    (Gaussian.run (List.finRange n) rs).2 ≤ n * (rs.length * (n + 3)) + rs.length := by
  simpa using Gaussian.run_work_bound (List.finRange n) rs

/-- A rejected input has an upstream weighted-row contradiction certificate. -/
theorem affineSolve_false_certificate (rs : List (Gaussian.Row n)) (no : affineSolve rs = false) :
    ∃ ws, (∀ w ∈ ws, w.1 ∈ rs) ∧ boolField.RowContradicts (List.finRange n) ws := by
  rcases boolField.met_or_contradicts (List.finRange n)
    (Gaussian.distinct_of_nodup _ (List.nodup_finRange n)) rs with sat | cert
  · exact Bool.noConfusion (no.symm.trans ((affineSolve_iff_sat rs).mpr sat))
  · exact cert

/-- A concrete dense input representation with constant-time coefficient lookup. -/
def affineMatrixRow (r : Vector Bool n × Bool) : Gaussian.Row n :=
  ⟨fun j => r.1[j], r.2⟩

def affineMatrixSolve (rs : List (Vector Bool n × Bool)) : Bool :=
  affineSolve (rs.map affineMatrixRow)

theorem affineMatrixSolve_iff_sat (rs : List (Vector Bool n × Bool)) :
    affineMatrixSolve rs = true ↔
      ∃ v, ∀ r ∈ rs, boolField.value (List.finRange n) (affineMatrixRow r) v = r.2 := by
  rw [affineMatrixSolve, affineSolve_iff_sat]
  constructor
  · rintro ⟨v, met⟩
    exact ⟨v, fun r hr => met _ (List.mem_map.mpr ⟨r, hr, rfl⟩)⟩
  · rintro ⟨v, met⟩
    refine ⟨v, ?_⟩
    intro r hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    exact met q hq

end FieldRows

/-! ## Horn and dual-Horn propagation

A clause inspection reads its body and its optional head. The meter counts these
inspections, including the final search for a violated clause. Body traversal
and membership in the materialized set of true variables also take polynomial time. -/

structure HornClause (n : Nat) where
  body : List (Fin n)
  head : Option (Fin n)

namespace HornClause

def consequent (c : HornClause n) (v : Fin n → Bool) : Bool :=
  c.head.elim false v

def holds (c : HornClause n) (v : Fin n → Bool) : Prop :=
  (∀ i ∈ c.body, v i = true) → c.consequent v = true

def violated (c : HornClause n) (v : Fin n → Bool) : Bool :=
  c.body.all v && !(c.consequent v)

theorem violated_iff (c : HornClause n) (v : Fin n → Bool) :
    c.violated v = true ↔ (∀ i ∈ c.body, v i = true) ∧ c.consequent v = false := by
  simp [violated]

end HornClause

def HornSat (cs : List (HornClause n)) : Prop :=
  ∃ v, ∀ c ∈ cs, c.holds v

theorem horn_clause_preserved_by_and (c : HornClause n) : PreservesRel boolAnd c.holds := by
  intro rows fits body
  have h₀ := fits 0 (fun i hi => (Bool.and_eq_true_iff.mp (body i hi)).1)
  have h₁ := fits 1 (fun i hi => (Bool.and_eq_true_iff.mp (body i hi)).2)
  cases hh : c.head with
  | none => simp [HornClause.consequent, hh] at h₀
  | some i =>
    simp [HornClause.consequent, hh] at h₀ h₁ ⊢
    exact Bool.and_eq_true_iff.mpr ⟨h₀, h₁⟩

namespace HornPropagation

def readSet (s : Finset (Fin n)) (i : Fin n) : Bool := decide (i ∈ s)

/-- Return the first violation and charge exactly the inspected prefix. -/
def scan (v : Fin n → Bool) : List (HornClause n) → Option (HornClause n) × Nat
  | [] => (none, 0)
  | c :: cs =>
    if c.violated v then (some c, 1) else
      let rest := scan v cs
      (rest.1, rest.2 + 1)

theorem scan_bound (v : Fin n → Bool) (cs : List (HornClause n)) :
    (scan v cs).2 ≤ cs.length := by
  induction cs with
  | nil => simp [scan]
  | cons c cs ih => simp only [scan, List.length_cons]; split <;> simp_all

theorem scan_none (v : Fin n → Bool) (cs : List (HornClause n))
    (hn : (scan v cs).1 = none) : ∀ c ∈ cs, c.holds v := by
  induction cs with
  | nil => simp
  | cons d ds ih =>
    simp only [scan] at hn
    split at hn
    · contradiction
    · rename_i good
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · intro body
        cases h : c.consequent v with
        | false => exact False.elim (good ((c.violated_iff v).mpr ⟨body, h⟩))
        | true => rfl
      · exact ih hn c hc

theorem scan_some (v : Fin n → Bool) (cs : List (HornClause n)) (c : HornClause n)
    (hs : (scan v cs).1 = some c) : c ∈ cs ∧ c.violated v = true := by
  induction cs with
  | nil => simp [scan] at hs
  | cons d ds ih =>
    simp only [scan] at hs
    split at hs
    · cases hs
      exact ⟨List.mem_cons_self, by assumption⟩
    · obtain ⟨hm, hv⟩ := ih hs
      exact ⟨List.mem_cons_of_mem d hm, hv⟩

/-- Each propagation inserts a fresh variable. Fuel includes the final scan. -/
def run (cs : List (HornClause n)) : Nat → Finset (Fin n) → Bool × Nat
  | 0, _ => (false, 0)
  | k+1, s =>
    let result := scan (readSet s) cs
    match result.1 with
    | none => (true, result.2)
    | some c =>
      match c.head with
      | none => (false, result.2)
      | some i =>
        let rest := run cs k (insert i s)
        (rest.1, result.2 + rest.2)

theorem run_bound (cs : List (HornClause n)) (fuel : Nat) (s : Finset (Fin n)) :
    (run cs fuel s).2 ≤ fuel * cs.length := by
  induction fuel generalizing s with
  | zero => simp [run]
  | succ k ih =>
    have h := scan_bound (readSet s) cs
    simp only [run, Nat.succ_mul]
    split
    · dsimp; omega
    · split
      · dsimp; omega
      · rename_i i _
        exact Nat.add_le_add h (ih (insert i s)) |>.trans_eq (Nat.add_comm _ _)

theorem run_iff (cs : List (HornClause n)) (fuel : Nat) (s : Finset (Fin n))
    (enough : n - s.card < fuel) :
    (run cs fuel s).1 = true ↔
      ∃ v, (∀ i ∈ s, v i = true) ∧ ∀ c ∈ cs, c.holds v := by
  induction fuel generalizing s with
  | zero => omega
  | succ k ih =>
    simp only [run]
    split
    · rename_i clean
      exact ⟨fun _ => ⟨readSet s, fun i hi => by simp [readSet, hi],
                          scan_none _ _ clean⟩, fun _ => rfl⟩
    · rename_i c found
      obtain ⟨hc, bad⟩ := scan_some _ _ _ found
      obtain ⟨body, headFalse⟩ := (c.violated_iff _).mp bad
      have forced (v : Fin n → Bool) (extendsSet : ∀ i ∈ s, v i = true)
          (fits : ∀ d ∈ cs, d.holds v) : c.consequent v = true :=
        fits c hc (fun i hi => extendsSet i (of_decide_eq_true (body i hi)))
      split
      · rename_i absent
        constructor
        · intro h; contradiction
        · rintro ⟨v, extendsSet, fits⟩
          have h := forced v extendsSet fits
          simp [HornClause.consequent, absent] at h
      · rename_i i present
        have fresh : i ∉ s := by
          simpa [HornClause.consequent, present, readSet] using headFalse
        have card := Finset.card_insert_of_notMem fresh
        have bound : (insert i s).card ≤ n := by simpa using Finset.card_le_univ (insert i s)
        rw [show (run cs k (insert i s)).1 = true ↔ _ from ih (insert i s) (by omega)]
        constructor
        · rintro ⟨v, extendsSet, fits⟩
          exact ⟨v, fun j hj => extendsSet j (Finset.mem_insert_of_mem hj), fits⟩
        · rintro ⟨v, extendsSet, fits⟩
          refine ⟨v, ?_, fits⟩
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · simpa [HornClause.consequent, present] using forced v extendsSet fits
          · exact extendsSet j hj

end HornPropagation

def hornSolve (cs : List (HornClause n)) : Bool :=
  (HornPropagation.run cs (n + 1) ∅).1

theorem hornSolve_iff_sat (cs : List (HornClause n)) : hornSolve cs = true ↔ HornSat cs := by
  simpa [hornSolve, HornSat] using HornPropagation.run_iff cs (n+1) ∅ (by simp)

theorem hornSolve_clause_inspections (cs : List (HornClause n)) :
    (HornPropagation.run cs (n+1) ∅).2 ≤ n * cs.length + cs.length := by
  simpa [Nat.succ_mul] using HornPropagation.run_bound cs (n+1) ∅

/-- Complementing the variables turns the Horn implication into a clause with positive
body literals and at most one negative literal (the optional head). -/
def dualHornHolds (c : HornClause n) (v : Fin n → Bool) : Prop :=
  c.holds (fun i => !(v i))

def dualHornSolve (cs : List (HornClause n)) : Bool := hornSolve cs

theorem dualHornSolve_iff_sat (cs : List (HornClause n)) :
    dualHornSolve cs = true ↔ ∃ v, ∀ c ∈ cs, dualHornHolds c v := by
  rw [dualHornSolve, hornSolve_iff_sat]
  constructor
  · rintro ⟨v, fits⟩
    exact ⟨fun i => !(v i), fun c hc => by simpa [dualHornHolds] using fits c hc⟩
  · rintro ⟨v, fits⟩
    exact ⟨fun i => !(v i), fits⟩

theorem dualHorn_clause_preserved_by_or (c : HornClause n) :
    PreservesRel boolOr (dualHornHolds c) := by
  intro rows fits
  have h := horn_clause_preserved_by_and c (fun i j => !(rows i j)) fits
  simpa [dualHornHolds, boolAnd, boolOr] using h

/-! ## Binary clauses and implication-graph closure -/

namespace TwoSAT

/-- One array entry per variable, with slots for its negative and positive literal. -/
abbrev Table (n : Nat) (α : Type) := Vector (α × α) n

def tabulate (f : Lit n → α) : Table n α :=
  Vector.ofFn fun i => (f (i, false), f (i, true))

def read (t : Table n α) (l : Lit n) : α :=
  if l.2 then (t[l.1]).2 else (t[l.1]).1

@[simp] theorem read_tabulate (f : Lit n → α) (l : Lit n) :
    read (tabulate f) l = f l := by
  rcases l with ⟨i, b⟩
  cases b <;> simp [read, tabulate]

/-- Dense binary clause encoding. Entry (a,b) represents the disjunction of those literals.
Repeated literals encode unit clauses. Each lookup takes two indexed vector reads. -/
abbrev Matrix (n : Nat) := Table n (Table n Bool)

def matrix (f : Lit n → Lit n → Bool) : Matrix n :=
  tabulate fun a => tabulate (f a)

def atPair (m : Matrix n) (a b : Lit n) : Bool := read (read m a) b

@[simp] theorem atPair_matrix (f : Lit n → Lit n → Bool) (a b : Lit n) :
    atPair (matrix f) a b = f a b := by simp [atPair, matrix]

def flip (l : Lit n) : Lit n := (l.1, !l.2)

@[simp] theorem flip_flip (l : Lit n) : flip (flip l) = l := by simp [flip]

def Satisfies (m : Matrix n) (v : Fin n → Bool) : Prop :=
  ∀ a b, atPair m a b = true → evalLit v a = true ∨ evalLit v b = true

/-- The diagonal includes paths of length zero. Each clause supplies both implications. -/
def initial (m : Matrix n) : Matrix n :=
  matrix fun a b => decide (a = b) || atPair m (flip a) b || atPair m b (flip a)

def step (m : Matrix n) (k : Lit n) : Matrix n := matrix fun a b =>
  atPair m a b || (atPair m a k && atPair m k b)

def Connected (m : Matrix n) (a b : Lit n) : Prop := atPair m a b = true

theorem step_iff (m : Matrix n) (k a b : Lit n) :
    Connected (step m k) a b ↔ Connected m a b ∨ Connected m a k ∧ Connected m k b := by
  simp [Connected, step]

def Pivots (m : Matrix n) (k : Lit n) : Prop :=
  ∀ a b, Connected m a k → Connected m k b → Connected m a b

theorem step_pivots (m : Matrix n) (k : Lit n) : Pivots (step m k) k := by
  intro a b h g
  rw [step_iff] at h g ⊢
  exact Or.inr ⟨h.elim id And.left, g.elim id And.right⟩

theorem keep_pivots (m : Matrix n) (j k : Lit n) (closure : Pivots m j) :
    Pivots (step m k) j := by
  intro a b h g
  rw [step_iff] at h g ⊢
  rcases h with h | ⟨ak, kj⟩ <;> rcases g with g | ⟨jk, kb⟩
  · exact Or.inl (closure _ _ h g)
  · exact Or.inr ⟨closure _ _ h jk, kb⟩
  · exact Or.inr ⟨ak, closure _ _ kj g⟩
  · exact Or.inr ⟨ak, kb⟩

/-- Floyd–Warshall with materialized array matrices. The counter records updated matrix cells. -/
def warshall (m : Matrix n) : List (Lit n) → Matrix n × Nat
  | [] => (m, 0)
  | k :: ks =>
    let (next, work) := warshall (step m k) ks
    (next, (2*n)^2 + work)

theorem warshall_steps (m : Matrix n) (ks : List (Lit n)) :
    (warshall m ks).2 = ks.length * (2*n)^2 := by
  induction ks generalizing m with
  | nil => simp [warshall]
  | cons k ks ih => simp [warshall, ih, Nat.add_mul, Nat.add_comm]

theorem warshall_pivots (m : Matrix n) (ks : List (Lit n)) (j : Lit n)
    (available : j ∈ ks ∨ Pivots m j) : Pivots (warshall m ks).1 j := by
  induction ks generalizing m with
  | nil => simpa [warshall] using available
  | cons k ks ih =>
    apply ih
    rcases available with mem | closed
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact Or.inr (step_pivots _ _)
      · exact Or.inl mem
    · exact Or.inr (keep_pivots _ _ _ closed)

theorem warshall_extends (m : Matrix n) (ks : List (Lit n)) {a b : Lit n}
    (edge : Connected m a b) : Connected (warshall m ks).1 a b := by
  induction ks generalizing m with
  | nil => exact edge
  | cons k ks ih => exact ih _ ((step_iff ..).mpr (Or.inl edge))

theorem warshall_sound (m : Matrix n) (ks : List (Lit n)) (R : Lit n → Lit n → Prop)
    (compose : ∀ a k b, R a k → R k b → R a b)
    (edges : ∀ a b, Connected m a b → R a b) :
    ∀ a b, Connected (warshall m ks).1 a b → R a b := by
  induction ks generalizing m with
  | nil => exact edges
  | cons k ks ih =>
    apply ih
    intro a b h
    rcases (step_iff ..).mp h with ab | ⟨ak, kb⟩
    · exact edges _ _ ab
    · exact compose a k b (edges _ _ ak) (edges _ _ kb)

def literals (n : Nat) : List (Lit n) :=
  (List.finRange n).flatMap fun i => [(i, false), (i, true)]

@[simp] theorem mem_literals (l : Lit n) : l ∈ literals n := by
  rcases l with ⟨i,b⟩
  cases b <;> simp [literals, List.mem_flatMap]

@[simp] theorem length_literals (n : Nat) : (literals n).length = 2*n := by
  have lengthSum (xs : List (Fin n)) : (xs.map fun _ => 2).sum = 2 * xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change 2 + (xs.map fun _ => 2).sum = 2 * (xs.length+1)
      rw [ih]
      omega
  simpa [literals, List.length_flatMap] using lengthSum (List.finRange n)

def closure (m : Matrix n) := warshall (initial m) (literals n)

theorem initial_iff (m : Matrix n) (a b : Lit n) : Connected (initial m) a b ↔
    a = b ∨ atPair m (flip a) b = true ∨ atPair m b (flip a) = true := by
  simp [Connected, initial, or_assoc]

theorem eval_flip (v : Fin n → Bool) (a : Lit n) :
    evalLit v (flip a) = !evalLit v a := by
  rcases a with ⟨i,b⟩
  cases b <;> cases h : v i <;> simp [evalLit, flip, h]

theorem closed_implication {m : Matrix n} {v : Fin n → Bool} (sat : Satisfies m v) :
    ∀ a b, Connected (closure m).1 a b → (evalLit v a = true → evalLit v b = true) := by
  refine warshall_sound (initial m) (literals n)
    (fun a b => evalLit v a = true → evalLit v b = true) (fun _ _ _ f g => g ∘ f) ?_
  intro a b edge ha
  rcases (initial_iff ..).mp edge with rfl | h | h
  · exact ha
  · exact (sat _ _ h).resolve_left (by simp [eval_flip, ha])
  · exact (sat _ _ h).resolve_right (by simp [eval_flip, ha])

/-- A binary encoding used only to order predecessor sets in the completeness proof. -/
def bits (f : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => 2 * bits f xs + (f x).toNat

theorem bits_mono {f h : α → Bool} (inc : ∀ x, f x = true → h x = true) (xs : List α) :
    bits f xs ≤ bits h xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have ord : (f x).toNat ≤ (h x).toNat := by
      have imp := inc x
      cases a : f x <;> cases b : h x <;> simp_all
    simp only [bits]
    omega

theorem bits_equal {f h : α → Bool} (xs : List α) (same : bits f xs = bits h xs) :
    ∀ x ∈ xs, f x = h x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [bits] at same
    have pair : f x = h x ∧ bits f xs = bits h xs := by
      cases a : f x <;> cases b : h x <;> simp [a, b] at same ⊢ <;> omega
    intro y mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact pair.1
    · exact ih pair.2 y mem

/-- Check one variable per iteration and stop at the first contradictory component. -/
def checkComponents (g : Matrix n) : List (Fin n) → Bool × Nat
  | [] => (true, 0)
  | i :: is =>
    if atPair g (i,false) (i,true) && atPair g (i,true) (i,false) then (false, 1)
    else
      let (answer, work) := checkComponents g is
      (answer, work+1)

theorem checkComponents_correct (g : Matrix n) (is : List (Fin n)) :
    (checkComponents g is).1 = true ↔ ∀ i ∈ is,
      ¬ (Connected g (i,false) (i,true) ∧ Connected g (i,true) (i,false)) := by
  induction is with
  | nil => simp [checkComponents]
  | cons i is ih =>
    simp only [checkComponents]
    split <;> rename_i test
    · simp_all [Connected]
    · simp only [List.forall_mem_cons, ih]
      exact (and_iff_right (fun h => test (by simp [Connected] at h; simp [h]))).symm

theorem checkComponents_steps (g : Matrix n) (is : List (Fin n)) :
    (checkComponents g is).2 ≤ is.length := by
  induction is with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    simp only [checkComponents]
    split <;> simp_all

end TwoSAT

/-- A pair of oppositely signed literals in the same strongly connected component witnesses failure. -/
def twoSatRun (m : TwoSAT.Matrix n) : Bool × Nat :=
  let (g, updates) := TwoSAT.closure m
  let (answer, tests) := TwoSAT.checkComponents g (List.finRange n)
  (answer, (2*n)^2 + updates + tests)

def twoSatSolve (m : TwoSAT.Matrix n) : Bool := (twoSatRun m).1

/-- The closure performs exactly one constant-time cell update per ordered triple of literals.
The dense input uses (2n)^2 bits. Initialization uses one additional square pass and the
contradiction check inspects at most two cells per variable. -/
theorem twoSatSolve_closure_steps (m : TwoSAT.Matrix n) :
    (TwoSAT.closure m).2 = (2*n)^3 := by
  rw [TwoSAT.closure, TwoSAT.warshall_steps, TwoSAT.length_literals]
  exact Nat.mul_comm ..

/-- Count initial matrix cells, closure cell updates, and final variable tests. -/
theorem twoSatSolve_steps (m : TwoSAT.Matrix n) :
    (twoSatRun m).2 ≤ (2*n)^2 + (2*n)^3 + n := by
  have finalTests := TwoSAT.checkComponents_steps (TwoSAT.closure m).1 (List.finRange n)
  simp only [List.length_finRange] at finalTests
  change (2*n)^2 + (TwoSAT.closure m).2 + _ ≤ _
  rw [twoSatSolve_closure_steps]
  exact Nat.add_le_add_left finalTests _

open TwoSAT in
theorem twoSatSolve_iff_sat (m : Matrix n) :
    twoSatSolve m = true ↔ ∃ v, Satisfies m v := by
  let g := (closure m).1
  have criterion : twoSatSolve m = true ↔ ∀ i : Fin n,
      ¬ (Connected g (i,false) (i,true) ∧ Connected g (i,true) (i,false)) := by
    simpa only [List.mem_finRange, forall_const] using checkComponents_correct g (List.finRange n)
  rw [criterion]
  constructor
  · intro consistent
    have extEdge {a b : Lit n} (h : Connected (initial m) a b) : Connected g a b :=
      warshall_extends _ _ h
    have reflPath (a : Lit n) : Connected g a a :=
      extEdge ((initial_iff ..).mpr (Or.inl rfl))
    have transPath (a k b : Lit n) := warshall_pivots (initial m) (literals n) k
      (.inl (mem_literals k)) a b
    let rank (a : Lit n) := bits (fun l => atPair g l a) (literals n)
    have monoRank {a b : Lit n} (ab : Connected g a b) : rank a ≤ rank b :=
      bits_mono (fun l la => transPath l a b la ab) _
    have distinctRank (i : Fin n) : rank (i,false) ≠ rank (i,true) := by
      intro h
      have same (l : Lit n) : atPair g l (i,false) = atPair g l (i,true) :=
        bits_equal (literals n) h l (mem_literals l)
      exact consistent i ⟨(same _).symm.trans (reflPath _), (same _).trans (reflPath _)⟩
    let v (i : Fin n) := decide (rank (i,false) < rank (i,true))
    have truth (a : Lit n) : evalLit v a = true ↔ rank (flip a) < rank a := by
      rcases a with ⟨i,b⟩
      have neq := distinctRank i
      cases b <;> simp [evalLit, TwoSAT.flip, v]
      omega
    refine ⟨v, fun a b clause => ?_⟩
    by_cases ha : evalLit v a = true
    · exact Or.inl ha
    apply Or.inr
    apply (truth b).mpr
    have notA := mt (truth a).mpr ha
    have ltA : rank a < rank (flip a) := by
      have neq : rank a ≠ rank (TwoSAT.flip a) := by
        rcases a with ⟨i, s⟩
        cases s
        · exact distinctRank i
        · exact Ne.symm (distinctRank i)
      omega
    have ab := monoRank (extEdge ((initial_iff m (flip a) b).mpr (.inr (.inl (by simpa using clause)))))
    have ba := monoRank (extEdge ((initial_iff m (flip b) a).mpr (.inr (.inr (by simpa using clause)))))
    exact Nat.lt_of_le_of_lt ba (Nat.lt_of_lt_of_le ltA ab)
  · rintro ⟨v, sat⟩ i ⟨forward, backward⟩
    have f := closed_implication sat _ _ forward
    have b := closed_implication sat _ _ backward
    cases h : v i <;> simp [evalLit, h] at f b

/-- A binary clause with either polarity on either occurrence is closed under majority. -/
theorem two_sat_clause_preserved_by_majority (a b : Lit n) :
    PreservesRel boolMaj (fun v => evalLit v a = true ∨ evalLit v b = true) := by
  intro rows h
  have vote : ∀ (a₀ a₁ a₂ b₀ b₁ b₂ s t : Bool),
      (a₀ = s ∨ b₀ = t) → (a₁ = s ∨ b₁ = t) → (a₂ = s ∨ b₂ = t) →
      ((a₀ && a₁) || (a₀ && a₂) || (a₁ && a₂)) = s ∨
      ((b₀ && b₁) || (b₀ && b₂) || (b₁ && b₂)) = t := by decide
  simpa [evalLit, boolMaj] using vote (rows 0 a.1) (rows 1 a.1) (rows 2 a.1)
    (rows 0 b.1) (rows 1 b.1) (rows 2 b.1) a.2 b.2
    (by simpa [evalLit] using h 0) (by simpa [evalLit] using h 1) (by simpa [evalLit] using h 2)

/-! ## Two reports by breadth-first two-colouring -/

namespace Bipartite

variable {n : Nat}
abbrev Graph (n : Nat) := Fin n → Fin n → Bool

/-- Discovered vertices wait in FIFO order; free vertices have no colour yet. -/
structure Frontier (n : Nat) where
  queue : List (Fin n × Bool)
  free : List (Fin n)

def vertices (s : Frontier n) := s.queue.map Prod.fst ++ s.free

def properOn (g : Graph n) (vs : List (Fin n)) (c : Fin n → Bool) : Prop :=
  ∀ i ∈ vs, ∀ j ∈ vs, g i j = true → c i ≠ c j

def feasible (g : Graph n) (s : Frontier n) : Prop :=
  ∃ c, (∀ p ∈ s.queue, c p.1 = p.2) ∧ properOn g (vertices s) c

/-- Append newly reached neighbours after all previously discovered vertices. -/
def discover (g : Graph n) (i : Fin n) (b : Bool) (s : Frontier n) : Frontier n :=
  let groups := s.free.partition (g i)
  ⟨s.queue ++ groups.1.map (fun j => (j, !b)), groups.2⟩

def compatible (g : Graph n) (i : Fin n) (b : Bool) (s : Frontier n) : Bool :=
  s.queue.all fun p => !(g i p.1) || (b != p.2)

theorem discover_perm (g : Graph n) (i : Fin n) (b : Bool) (s : Frontier n) :
    (vertices (discover g i b s)).Perm (vertices s) := by
  simpa [vertices, discover, List.map_map, Function.comp_def, List.append_assoc] using
    (List.filter_append_perm (g i) s.free).append_left (s.queue.map Prod.fst)

def fixedRoot (g : Graph n) (i : Fin n) (b : Bool) (s : Frontier n) : Prop :=
  ∃ c, c i = b ∧ (∀ p ∈ s.queue, c p.1 = p.2) ∧ properOn g (i :: vertices s) c

theorem discover_iff (g : Graph n)
    (sym : ∀ i j, g i j = true → g j i = true) (irr : ∀ i, g i i = false)
    (i : Fin n) (b : Bool) (s : Frontier n) (fresh : i ∉ vertices s) :
    compatible g i b s = true ∧ feasible g (discover g i b s) ↔ fixedRoot g i b s := by
  have membership {z : Fin n} : z ∈ vertices (discover g i b s) ↔ z ∈ vertices s :=
    (discover_perm g i b s).mem_iff
  have old (p : Fin n × Bool) (hp : p ∈ s.queue) : p.1 ∈ vertices s :=
    List.mem_append_left _ (List.mem_map_of_mem hp)
  have discovered (p : Fin n × Bool) (hp : p ∈ s.queue) : p ∈ (discover g i b s).queue :=
    List.mem_append_left _ hp
  have newPin (j : Fin n) (hj : j ∈ s.free) (edge : g i j = true) :
      (j, !b) ∈ (discover g i b s).queue := by
    simp [discover, List.mem_map, hj, edge]
  have flip : ∀ x y : Bool, x ≠ y → y = !x := by decide
  constructor
  · rintro ⟨ok, c, pins, good⟩
    let w (j : Fin n) := if j = i then b else c j
    have wi : w i = b := if_pos rfl
    have same (j : Fin n) (hj : j ∈ vertices s) : w j = c j :=
      if_neg (fun (eq : j = i) => fresh (eq ▸ hj))
    have away (j : Fin n) (hj : j ∈ vertices s) (edge : g i j = true) : b ≠ c j := by
      rcases List.mem_append.mp hj with hp | hf
      · obtain ⟨p, hmem, hp⟩ := List.mem_map.mp hp
        subst j
        have check := List.all_eq_true.mp ok p hmem
        rw [pins p (discovered p hmem)]
        simpa [edge] using check
      · rw [pins _ (newPin j hf edge)]
        cases b <;> simp
    refine ⟨w, wi, fun p hp => (same p.1 (old _ hp)).trans (pins p (discovered p hp)), ?_⟩
    intro x hx y hy edge
    rcases List.mem_cons.mp hx with ex | xt
    · subst x
      rcases List.mem_cons.mp hy with ey | yt
      · subst y
        simp [irr] at edge
      · rw [wi, same y yt]
        exact away y yt edge
    · rcases List.mem_cons.mp hy with ey | yt
      · subst y
        rw [wi, same x xt]
        exact (away x xt (sym _ _ edge)).symm
      · rw [same x xt, same y yt]
        exact good x (membership.mpr xt) y (membership.mpr yt) edge
  · rintro ⟨c, ci, pins, good⟩
    have sep (j : Fin n) (hj : j ∈ vertices s) (edge : g i j = true) : b ≠ c j :=
      ci ▸ good i (.head _) j (.tail _ hj) edge
    constructor
    · apply List.all_eq_true.mpr
      intro p hp
      cases h : g i p.1 with
      | false => simp
      | true =>
        have ne := sep p.1 (old _ hp) h
        simpa [pins p hp] using ne
    · refine ⟨c, ?_, fun x hx y hy => good x (.tail _ (membership.mp hx)) y (.tail _ (membership.mp hy))⟩
      intro p hp
      rcases List.mem_append.mp hp with hq | hnew
      · exact pins _ hq
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hnew
        have hj' : j ∈ s.free ∧ g i j = true := by simpa using hj
        exact flip _ _ (sep j (List.mem_append_right _ hj'.1) hj'.2)

/-- One matrix probe slot per remaining vertex: compare the queued colours and partition
the free list. All other operations in this round are linear list operations. -/
def visit (g : Graph n) (recur : Frontier n → Bool × Nat)
    (i : Fin n) (b : Bool) (s : Frontier n) : Bool × Nat :=
  let result := recur (discover g i b s)
  (compatible g i b s && result.1, s.queue.length + s.free.length + result.2)

def bfs (g : Graph n) : Nat → Frontier n → Bool × Nat
  | 0, s => (s.queue.isEmpty && s.free.isEmpty, 0)
  | k + 1, ⟨p :: ps, us⟩ => visit g (bfs g k) p.1 p.2 ⟨ps, us⟩
  | k + 1, ⟨[], i :: us⟩ => visit g (bfs g k) i false ⟨[], us⟩
  | _ + 1, ⟨[], []⟩ => (true, 0)

theorem visit_iff (g : Graph n) (sym : ∀ i j, g i j = true → g j i = true)
    (irr : ∀ i, g i i = false) (i : Fin n) (b : Bool) (s : Frontier n)
    (fresh : i ∉ vertices s) (recur : Frontier n → Bool × Nat)
    (ih : (recur (discover g i b s)).1 = true ↔ feasible g (discover g i b s)) :
    (visit g recur i b s).1 = true ↔ fixedRoot g i b s := by
  simpa only [visit, Bool.and_eq_true, ih] using discover_iff g sym irr i b s fresh

theorem bfs_iff (g : Graph n) (sym : ∀ i j, g i j = true → g j i = true)
    (irr : ∀ i, g i i = false) (fuel : Nat) (s : Frontier n)
    (nd : (vertices s).Nodup) (room : (vertices s).length ≤ fuel) :
    (bfs g fuel s).1 = true ↔ feasible g s := by
  induction fuel generalizing s with
  | zero =>
    obtain ⟨ps, us⟩ := s
    cases ps <;> cases us <;> simp_all [vertices, bfs, feasible, properOn]
  | succ k ih =>
    have step (i : Fin n) (b : Bool) (t : Frontier n)
        (hnd : (i :: vertices t).Nodup) (hr : (vertices t).length ≤ k) :
        (visit g (bfs g k) i b t).1 = true ↔ fixedRoot g i b t := by
      have perm := discover_perm g i b t
      apply visit_iff g sym irr i b t (List.nodup_cons.mp hnd).1
      exact ih _ (perm.nodup_iff.mpr (List.nodup_cons.mp hnd).2) (perm.length_eq ▸ hr)
    obtain ⟨ps, us⟩ := s
    cases ps with
    | cons p ps =>
      rw [bfs, step p.1 p.2 ⟨ps, us⟩ nd (Nat.le_of_succ_le_succ room)]
      simp [fixedRoot, feasible, vertices, and_assoc]
    | nil =>
      cases us with
      | nil => simp [bfs, feasible, properOn, vertices]
      | cons i us =>
        rw [bfs, step i false ⟨[], us⟩ nd (Nat.le_of_succ_le_succ room)]
        simp only [fixedRoot, feasible, vertices, List.map_nil, List.nil_append,
          List.not_mem_nil, false_implies, implies_true, true_and]
        constructor
        · rintro ⟨c, _, good⟩
          exact ⟨c, good⟩
        · rintro ⟨c, good⟩
          by_cases h : c i = false
          · exact ⟨c, h, good⟩
          · refine ⟨fun j => !(c j), by simp_all, ?_⟩
            intro x hx y hy edge
            exact fun he => good _ hx _ hy edge (by simpa using congrArg Bool.not he)

theorem bfs_probes (g : Graph n) (fuel : Nat) (s : Frontier n) :
    (bfs g fuel s).2 ≤ fuel * (vertices s).length := by
  induction fuel generalizing s with
  | zero => simp [bfs]
  | succ k ih =>
    have step (i : Fin n) (b : Bool) (t : Frontier n) :
        (visit g (bfs g k) i b t).2 ≤ (k + 1) * ((vertices t).length + 1) := by
      have bound := ih (discover g i b t)
      rw [(discover_perm g i b t).length_eq] at bound
      change t.queue.length + t.free.length + _ ≤ _
      have size : (vertices t).length = t.queue.length + t.free.length := by simp [vertices]
      rw [← size]
      calc
        _ ≤ (vertices t).length + k * (vertices t).length := Nat.add_le_add_left bound _
        _ ≤ _ := by rw [Nat.succ_mul, Nat.mul_succ]; omega
    obtain ⟨ps, us⟩ := s
    cases ps with
    | cons p ps => exact step p.1 p.2 ⟨ps, us⟩
    | nil =>
      cases us with
      | nil => simp [bfs]
      | cons i us => exact step i false ⟨[], us⟩

end Bipartite

def twoColorSolve {n : Nat} (g : Bipartite.Graph n) : Bool × Nat :=
  Bipartite.bfs g n ⟨[], List.finRange n⟩

/-- The input matrix decides conflict. The cost counts adjacency-probe slots; constructing
the matrix from the question domain, when needed, has its own input-dependent cost. -/
theorem two_coloring_and_two_reporting_decidable_poly {n : Nat} {Q : Type _}
    (a : Becoming.StandpointReports.Answers n Q) (g : Bipartite.Graph n)
    (matrix : ∀ i j, g i j = true ↔ Becoming.StandpointReports.Conflict a i j) :
    (twoColorSolve g).2 ≤ n * n ∧
    ((twoColorSolve g).1 = true ↔ ∃ c : Fin n → Bool, ∀ i j, g i j = true → c i ≠ c j) ∧
    ((twoColorSolve g).1 = true ↔ Becoming.StandpointReports.Reporting a 2) := by
  have sym i j (edge : g i j = true) :=
    (matrix j i).mpr (Becoming.StandpointReports.conflict_symm ((matrix i j).mp edge))
  have irr i : g i i = false := by
    cases h : g i i with
    | false => rfl
    | true => exact ((Becoming.StandpointReports.conflict_irrefl a i) ((matrix i i).mp h)).elim
  have spec := Bipartite.bfs_iff g sym irr n ⟨[], List.finRange n⟩ (by
    change List.Pairwise (· ≠ ·) (List.finRange n)
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt eq
    exact (Nat.ne_of_lt lt) (by simpa using congrArg Fin.val eq))
    (by simp [Bipartite.vertices])
  have proper : (twoColorSolve g).1 = true ↔ ∃ c : Fin n → Bool, ∀ i j, g i j = true → c i ≠ c j := by
    simpa [twoColorSolve, Bipartite.feasible, Bipartite.properOn, Bipartite.vertices] using spec
  refine ⟨?_, proper, proper.trans ?_⟩
  · simpa [twoColorSolve, Bipartite.vertices] using Bipartite.bfs_probes g n ⟨[], List.finRange n⟩
  · rw [Becoming.StandpointReports.two_reporting_iff_parity]
    have parity : ∀ x y : Bool, Becoming.addParity x y = true ↔ x ≠ y := by decide
    constructor
    · rintro ⟨c, h⟩
      let v (j : Nat) := if hj : j < n then c ⟨j, hj⟩ else false
      refine ⟨v, fun e => (Becoming.StandpointReports.conflictParity_support_iff a e v).mpr ?_⟩
      simpa [v, parity] using h e.val.1 e.val.2 ((matrix _ _).mpr e.property)
    · rintro ⟨v, h⟩
      refine ⟨fun i => v i.val, fun i j edge => ?_⟩
      let e : Becoming.StandpointReports.ConflictPair a := ⟨(i, j), (matrix _ _).mp edge⟩
      exact (parity _ _).mp ((Becoming.StandpointReports.conflictParity_support_iff a e v).mp (h e))

/-! ## Failure of the polymorphisms -/

/-- Preservation of all signed, three-literal clauses on three variables. A failure
here also rules out preservation for the language on arbitrary finite variable sets. -/
def PreservesThreeClauses {m : ℕ} (f : (Fin m → Bool) → Bool) : Prop :=
  ∀ q : Lit 3 × Lit 3 × Lit 3, PreservesRel f (fun v => clauseValue v q = true)

namespace Obstruction

def uniformClause (sign : Bool) : Lit 3 × Lit 3 × Lit 3 :=
  ((0, sign), (1, sign), (2, sign))

theorem clauseCounterexample {m : ℕ} {f : (Fin m → Bool) → Bool} (sign : Bool)
    (rows : Fin m → Fin 3 → Bool)
    (each : ∀ i, clauseValue (rows i) (uniformClause sign) = true)
    (fails : clauseValue (fun j => f (fun i => rows i j)) (uniformClause sign) = false) :
    ¬ PreservesThreeClauses f := by
  intro preserves
  exact Bool.noConfusion (fails.symm.trans (preserves _ rows each))

/-- Two columns that differ in every row must get different outputs. -/
theorem columnsDiffer {m : ℕ} {f : (Fin m → Fin 3) → Fin 3}
    (preserves : PreservesRel f (fun p : Fin 2 → Fin 3 => p 0 ≠ p 1))
    (x y : Fin m → Fin 3) (diff : ∀ i, x i ≠ y i) : f x ≠ f y :=
  preserves (fun i => ![x i, y i]) diff

theorem excludesThree (z : Fin 3) (a : z ≠ 0) (b : z ≠ 1) (c : z ≠ 2) : False := by
  exact (by decide : ∀ i : Fin 3, i ≠ 0 → i ≠ 1 → i ≠ 2 → False) z a b c

end Obstruction

open Obstruction in
theorem three_sat_breaks_all_six_schaefer_ops :
    ¬ PreservesThreeClauses boolConst0 ∧ ¬ PreservesThreeClauses boolConst1 ∧
    ¬ PreservesThreeClauses boolAnd ∧ ¬ PreservesThreeClauses boolOr ∧
    ¬ PreservesThreeClauses boolMaj ∧ ¬ PreservesThreeClauses boolXor3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact clauseCounterexample true ![tri true false false] (by decide) (by decide)
  · exact clauseCounterexample false ![tri false true true] (by decide) (by decide)
  · exact clauseCounterexample true ![tri true false false, tri false true false]
      (by decide) (by decide)
  · exact clauseCounterexample false ![tri false true true, tri true false true]
      (by decide) (by decide)
  · exact clauseCounterexample true
      ![tri true false false, tri false true false, tri false false true] (by decide) (by decide)
  · exact clauseCounterexample true
      ![tri true false false, tri false true false, tri true true false] (by decide) (by decide)

open Obstruction in
/-- The column (0,1,2) must take one of three values. For each candidate,
a column of known output differs from it in every coordinate. Binary commutativity
already identifies the outputs on the opposed columns (0,1) and (1,0). -/
theorem k3_disequality_no_maltsev_or_majority :
    (¬ ∃ f, IsMaltsev f ∧ PreservesRel f (fun p : Fin 2 → Fin 3 => p 0 ≠ p 1)) ∧
    (¬ ∃ f, IsMajority f ∧ PreservesRel f (fun p : Fin 2 → Fin 3 => p 0 ≠ p 1)) ∧
    (¬ ∃ f : (Fin 2 → Fin 3) → Fin 3,
      (∀ x y, f ![x,y] = f ![y,x]) ∧
      PreservesRel f (fun p : Fin 2 → Fin 3 => p 0 ≠ p 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨f, m, h⟩
    apply excludesThree (f (tri 0 1 2))
    · exact fun eq => columnsDiffer h (tri 0 1 2) (tri 2 2 0) (by decide) (eq.trans (m 0 2).2.symm)
    · exact fun eq => columnsDiffer h (tri 0 1 2) (tri 1 0 0) (by decide) (eq.trans (m 1 0).1.symm)
    · exact fun eq => columnsDiffer h (tri 0 1 2) (tri 2 0 0) (by decide) (eq.trans (m 2 0).1.symm)
  · rintro ⟨f, m, h⟩
    apply excludesThree (f (tri 0 1 2))
    · exact fun eq => columnsDiffer h (tri 0 1 2) (tri 1 0 0) (by decide) (eq.trans (m 0 1).2.2.symm)
    · exact fun eq => columnsDiffer h (tri 0 1 2) (tri 1 0 1) (by decide) (eq.trans (m 1 0).2.1.symm)
    · exact fun eq => columnsDiffer h (tri 0 1 2) (tri 2 2 0) (by decide) (eq.trans (m 2 0).1.symm)
  · rintro ⟨f, comm, h⟩
    exact columnsDiffer h ![0,1] ![1,0] (by decide) (comm 0 1)

/-! ## The reduction to three reports

The palette indices are false, true, base in that order. Each clause contributes
two triangles, four input wires and two output wires. -/

def reduceVertices (φ : ThreeCNF) := 3 + 2 * φ.numVars + 6 * φ.clauses.length

theorem reduceGraph_linear_size (φ : ThreeCNF) :
    reduceVertices φ = 3 + 2 * φ.numVars + 6 * φ.clauses.length := rfl

namespace Reduction

abbrev Vertex (φ : ThreeCNF) :=
  (Fin 3 ⊕ Lit φ.numVars) ⊕ (Fin φ.clauses.length × Fin 6)

def number (φ : ThreeCNF) : Vertex φ ≃ Fin (reduceVertices φ) :=
  let lit := ((Equiv.refl (Fin φ.numVars)).prodCongr finTwoEquiv.symm).trans finProdFinEquiv
  let head := ((Equiv.refl (Fin 3)).sumCongr lit).trans finSumFinEquiv
  ((head.sumCongr finProdFinEquiv).trans finSumFinEquiv).trans
    (finCongr (by unfold reduceVertices; omega))

def palette {φ : ThreeCNF} (i : Fin 3) : Vertex φ := .inl (.inl i)
def literal {φ : ThreeCNF} (l : Lit φ.numVars) : Vertex φ := .inl (.inr l)
def aux {φ : ThreeCNF} (k : Fin φ.clauses.length) (i : Fin 6) : Vertex φ := .inr (k,i)

def triangle {V : Type*} (a b c : V) := [(a,b), (b,c), (c,a)]
def gate {V : Type*} (a b u v w : V) := triangle u v w ++ [(a,u), (b,v)]

def variableEdges {φ : ThreeCNF} (i : Fin φ.numVars) : List (Vertex φ × Vertex φ) :=
  triangle (literal (i,false)) (literal (i,true)) (palette 2)

def clauseEdges {φ : ThreeCNF} (k : Fin φ.clauses.length)
    (q : Lit φ.numVars × Lit φ.numVars × Lit φ.numVars) : List (Vertex φ × Vertex φ) :=
  gate (literal q.1) (literal q.2.1) (aux k 0) (aux k 1) (aux k 2) ++
  gate (aux k 2) (literal q.2.2) (aux k 3) (aux k 4) (aux k 5) ++
  [(aux k 5, palette 0), (aux k 5, palette 2)]

/-- Traverse each input once, charging one block visit and one emission per edge. -/
def emitBlocks {A E : Type*} (block : A → List E) : List A → List E × ℕ
  | [] => ([], 0)
  | a :: xs =>
    let es := block a
    let tail := emitBlocks block xs
    (es ++ tail.1, 1 + es.length + tail.2)

theorem emitBlocks_spec {A E : Type*} (block : A → List E) (xs : List A) :
    emitBlocks block xs = (xs.flatMap block, xs.length + (xs.flatMap block).length) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [emitBlocks, ih, List.flatMap_cons, List.length_cons, List.length_append,
      Prod.mk.injEq, true_and]
    omega

/-- Cost units are a clause copied to the indexed input, a variable or clause block
visited, or an edge emitted. Numbering the emitted edges is charged downstream. -/
def emit (φ : ThreeCNF) : List (Vertex φ × Vertex φ) × ℕ :=
  let qs := φ.clauses.toArray
  let vs := emitBlocks (variableEdges (φ := φ)) (List.finRange φ.numVars)
  let cs := emitBlocks (fun k : Fin φ.clauses.length =>
    clauseEdges k (qs[k.val]'(by simp [qs]))) (List.finRange φ.clauses.length)
  (triangle (palette 0) (palette 1) (palette 2) ++ vs.1 ++ cs.1,
    qs.size + 3 + vs.2 + cs.2)

def edges (φ : ThreeCNF) := (emit φ).1

theorem edge_count (φ : ThreeCNF) :
    (edges φ).length = 3 + 3 * φ.numVars + 12 * φ.clauses.length := by
  simp [edges, emit, emitBlocks_spec, variableEdges, clauseEdges, gate, triangle, List.length_flatMap,
    Nat.mul_comm]
  omega

def Good {V C : Type*} (c : V → C) (es : List (V × V)) :=
  ∀ e ∈ es, c e.1 ≠ c e.2

theorem good_append {V C : Type*} (c : V → C) (xs ys : List (V × V)) :
    Good c (xs ++ ys) ↔ Good c xs ∧ Good c ys := by
  simp [Good, or_imp, forall_and]

theorem good_blocks {V C : Type*} {n : ℕ} (c : V → C) (f : Fin n → List (V × V)) :
    Good c ((List.finRange n).flatMap f) ↔ ∀ i, Good c (f i) := by
  constructor
  · intro h i e he
    exact h e (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, he⟩)
  · intro h e he
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp he
    exact h i e hi

theorem good_edges {φ : ThreeCNF} {C : Type*} (c : Vertex φ → C) :
    Good c (edges φ) ↔
      Good c (triangle (palette 0) (palette 1) (palette 2)) ∧
      (∀ i, Good c (variableEdges i)) ∧
      ∀ k, Good c (clauseEdges k φ.clauses[k.val]) := by
  simp [edges, emit, emitBlocks_spec, good_append, good_blocks]

theorem good_triangle {V C : Type*} (c : V → C) (x y z : V) :
    Good c (triangle x y z) ↔ c x ≠ c y ∧ c y ≠ c z ∧ c z ≠ c x := by
  simp [Good, triangle]

theorem good_gate {V C : Type*} (c : V → C) (a b u v w : V) :
    Good c (gate a b u v w) ↔
      (c u ≠ c v ∧ c v ≠ c w ∧ c w ≠ c u) ∧ c a ≠ c u ∧ c b ≠ c v := by
  simp [Good, gate, triangle, and_assoc]

theorem good_clause {φ : ThreeCNF} {C : Type*} (c : Vertex φ → C)
    (k : Fin φ.clauses.length) (q : Lit φ.numVars × Lit φ.numVars × Lit φ.numVars) :
    Good c (clauseEdges k q) ↔
      Good c (gate (literal q.1) (literal q.2.1) (aux k 0) (aux k 1) (aux k 2)) ∧
      Good c (gate (aux k 2) (literal q.2.2) (aux k 3) (aux k 4) (aux k 5)) ∧
      c (aux k 5) ≠ c (palette 0) ∧ c (aux k 5) ≠ c (palette 2) := by
  simp [Good, clauseEdges, and_assoc, or_imp, forall_and]

theorem loopless (φ : ThreeCNF) : Good id (edges φ) := by
  apply (good_edges id).mpr
  simp [good_triangle, variableEdges, good_clause, good_gate, aux, literal, palette]

def bitColour (b : Bool) : Fin 3 := if b then 1 else 0
def leftColour (a b : Bool) : Fin 3 := if a then 0 else if b then 2 else 1
def rightColour (a b : Bool) : Fin 3 := if a || !b then 2 else 0

theorem extend_gate : ∀ a b : Bool,
    (leftColour a b ≠ rightColour a b ∧ rightColour a b ≠ bitColour (a || b) ∧
      bitColour (a || b) ≠ leftColour a b) ∧
    bitColour a ≠ leftColour a b ∧ bitColour b ≠ rightColour a b := by decide

def clauseColours (a b d : Bool) : Fin 6 → Fin 3 :=
  ![leftColour a b, rightColour a b, bitColour (a || b),
    leftColour (a || b) d, rightColour (a || b) d, bitColour ((a || b) || d)]

def colour {φ : ThreeCNF} (v : Fin φ.numVars → Bool) : Vertex φ → Fin 3
  | .inl (.inl i) => i
  | .inl (.inr l) => bitColour (evalLit v l)
  | .inr (k,i) =>
    let q := φ.clauses[k.val]
    clauseColours (evalLit v q.1) (evalLit v q.2.1) (evalLit v q.2.2) i

theorem colour_good {φ : ThreeCNF} (v : Fin φ.numVars → Bool)
    (met : ∀ q ∈ φ.clauses, clauseValue v q = true) : Good (colour v) (edges φ) := by
  apply (good_edges _).mpr
  refine ⟨(good_triangle _ _ _ _).mpr (by change (0 : Fin 3) ≠ 1 ∧ (1 : Fin 3) ≠ 2 ∧ (2 : Fin 3) ≠ 0; decide), ?_, ?_⟩
  · intro i
    apply (good_triangle _ _ _ _).mpr
    change bitColour (v i == false) ≠ bitColour (v i == true) ∧
      bitColour (v i == true) ≠ 2 ∧ (2 : Fin 3) ≠ bitColour (v i == false)
    cases v i <;> decide
  · intro k
    let q := φ.clauses[k.val]
    have hit := met q (List.getElem_mem ..)
    apply (good_clause _ _ _).mpr
    refine ⟨(good_gate _ _ _ _ _ _).mpr (extend_gate _ _), (good_gate _ _ _ _ _ _).mpr
      (extend_gate _ _), ?_⟩
    change bitColour (clauseValue v q) ≠ 0 ∧ bitColour (clauseValue v q) ≠ 2
    rw [hit]
    decide

/-- With equal inputs the triangle consumes both remaining colours and forces its output. -/
theorem gate_forces : ∀ f u v w : Fin 3, u ≠ v → v ≠ w → w ≠ u →
    f ≠ u → f ≠ v → w = f := by decide

theorem read_literal : ∀ (f t b neg pos : Fin 3) (sign : Bool),
    f ≠ t → t ≠ b → b ≠ f → neg ≠ pos → pos ≠ b → b ≠ neg →
    (decide (pos = t) == sign) = false → (if sign then pos else neg) = f := by
  intro f
  fin_cases f <;> decide

theorem sat_of_good {φ : ThreeCNF} {c : Vertex φ → Fin 3} (proper : Good c (edges φ)) :
    Satisfiable3CNF φ := by
  obtain ⟨pal, vars, clauses⟩ := (good_edges _).mp proper
  obtain ⟨ft,tb,bf⟩ := (good_triangle _ _ _ _).mp pal
  let v := fun i => decide (c (literal (i,true)) = c (palette 1))
  have readFalse (l : Lit φ.numVars) (h : evalLit v l = false) :
      c (literal l) = c (palette 0) := by
    obtain ⟨i,s⟩ := l
    obtain ⟨np,pb,bn⟩ := (good_triangle _ _ _ _).mp (vars i)
    have eq := read_literal _ _ _ _ _ s ft tb bf np pb bn h
    cases s <;> exact eq
  refine ⟨v, fun q mem => ?_⟩
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp mem
  let i : Fin φ.clauses.length := ⟨k,hk⟩
  obtain ⟨g₁,g₂,last,_⟩ := (good_clause _ _ _).mp (clauses i)
  obtain ⟨⟨ab,bc,ca⟩, lu,rv⟩ := (good_gate _ _ _ _ _ _).mp g₁
  obtain ⟨⟨de,ef,fd⟩, wd,le⟩ := (good_gate _ _ _ _ _ _).mp g₂
  by_contra! miss
  simp [clauseValue] at miss
  rw [readFalse _ miss.1.1] at lu
  rw [readFalse _ miss.1.2] at rv
  rw [readFalse _ miss.2] at le
  rw [gate_forces _ _ _ _ ab bc ca lu rv] at wd
  exact last (gate_forces _ _ _ _ de ef fd wd le)

end Reduction

def reduceEdges (φ : ThreeCNF) : List (Fin (reduceVertices φ) × Fin (reduceVertices φ)) :=
  (Reduction.edges φ).map (Prod.map (Reduction.number φ) (Reduction.number φ))

/-- The endpoint numbering pass visits each emitted edge once. Input size here
counts the declared variables explicitly, including any absent from the clauses. -/
def reduceGraphRun (φ : ThreeCNF) : List (Fin (reduceVertices φ) × Fin (reduceVertices φ)) × ℕ :=
  let result := Reduction.emit φ
  (result.1.map (Prod.map (Reduction.number φ) (Reduction.number φ)), result.2 + result.1.length)

theorem reduceGraphRun_spec (φ : ThreeCNF) :
    (reduceGraphRun φ).1 = reduceEdges φ ∧ (reduceGraphRun φ).2 =
      6 + 7 * φ.numVars + 26 * φ.clauses.length := by
  refine ⟨rfl, ?_⟩
  change (Reduction.emit φ).2 + (Reduction.edges φ).length = _
  rw [Reduction.edge_count]
  simp [Reduction.emit, Reduction.emitBlocks_spec, Reduction.variableEdges,
    Reduction.clauseEdges, Reduction.gate, Reduction.triangle, List.length_flatMap]
  omega

def reduceGraph (φ : ThreeCNF) (i j : Fin (reduceVertices φ)) : Prop :=
  (i,j) ∈ reduceEdges φ ∨ (j,i) ∈ reduceEdges φ

theorem reduceGraph_edge_count (φ : ThreeCNF) :
    (reduceEdges φ).length = 3 + 3 * φ.numVars + 12 * φ.clauses.length := by
  simpa [reduceEdges] using Reduction.edge_count φ

theorem reduceGraph_symmetric (φ : ThreeCNF) (i j : Fin (reduceVertices φ)) :
    reduceGraph φ i j → reduceGraph φ j i := Or.symm

theorem reduceGraph_irreflexive (φ : ThreeCNF) (i : Fin (reduceVertices φ)) :
    ¬reduceGraph φ i i := by
  intro h
  have mem := h.elim id id
  obtain ⟨e,he,eq⟩ := List.mem_map.mp mem
  have loop := (Reduction.number φ).injective
    ((congrArg Prod.fst eq).trans (congrArg Prod.snd eq).symm)
  exact Reduction.loopless φ e he loop

theorem three_sat_iff_reduceGraph_three_colorable (φ : ThreeCNF) :
    Satisfiable3CNF φ ↔ ∃ c : Fin (reduceVertices φ) → Fin 3,
      Becoming.StandpointReports.Proper (reduceGraph φ) c := by
  let num := Reduction.number φ
  constructor
  · rintro ⟨v,met⟩
    let c := Reduction.colour (φ := φ) v
    have good := Reduction.colour_good v met
    have wire (i j : Fin (reduceVertices φ)) (mem : (i,j) ∈ reduceEdges φ) :
        c (num.symm i) ≠ c (num.symm j) := by
      obtain ⟨⟨a,b⟩,he,eq⟩ := List.mem_map.mp mem
      change (num a, num b) = (i,j) at eq
      cases eq
      simpa using good (a,b) he
    exact ⟨c ∘ num.symm, fun i j h => h.elim (wire i j) (fun mem => (wire j i mem).symm)⟩
  · rintro ⟨c, proper⟩
    apply Reduction.sat_of_good (c := c ∘ num)
    intro e he
    exact proper _ _ (.inl (List.mem_map_of_mem he))

def reduceAnswers (φ : ThreeCNF) := Becoming.StandpointReports.edgeAnswers (reduceGraph φ)

theorem three_sat_iff_standpoint_three_reports (φ : ThreeCNF) :
    Satisfiable3CNF φ ↔ Becoming.StandpointReports.Reporting (reduceAnswers φ) 3 := by
  rw [three_sat_iff_reduceGraph_three_colorable,
    Becoming.StandpointReports.reporting_iff_colourable]
  have edge := Becoming.StandpointReports.edgeAnswers_conflict_iff (reduceGraph φ)
    (reduceGraph_symmetric φ) (reduceGraph_irreflexive φ)
  simp only [reduceAnswers, Becoming.StandpointReports.Proper, edge]

end ComplexityBarriers
