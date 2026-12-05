import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.SchemeFamily
import ProjectionAudit.Core
import ProjectionAudit.TwoProjections

/-!
# CB1 · What an encoding preserves and what a solver can compute

An exact predicate on an encoding carries no running-time bound. A single parity scan
witnesses the converse obstruction for length summaries. Shared-wire circuits and
adaptive bit queries give two explicit resource models for the same distinction.
-/

namespace ComplexityBarriers

open ProjectionAudit
open Becoming.Kernel.Modal

universe u v w

/-- Injectivity makes the input property constant on each fiber. -/
theorem injective_encoding_verbal_invariant {Input : Type u} {Enc : Type v}
    (enc : Input → Enc) (inj : ∀ {x y}, enc x = enc y → x = y) (L : Input → Prop) :
    VerbalInvariant enc L ∧ ¬ Situational enc L :=
  have inv := (verbalInvariant_iff_closed enc L).2 (fun _ hx _ he => inj he ▸ hx)
  ⟨inv, fun ⟨_, _, same, yes, no⟩ =>
    (agree_refutes_closed_cert (Agree := VerbalEq enc) same yes no L
      ((verbalInvariant_iff_closed enc L).1 inv)).2.2 ⟨fun _ h => h, fun _ h => h⟩⟩

/-- A code in the image has exactly its original input as preimage.
An unused code can have an empty fiber. -/
theorem lossless_input_zero_fiber_split {Input : Type u} {Enc : Type v}
    (enc : Input → Enc) (inj : ∀ {x y}, enc x = enc y → x = y) :
    (∀ x y, enc y = enc x ↔ y = x) ∧ (∀ L, ¬ Situational enc L) :=
  ⟨fun _ _ => ⟨inj, congrArg enc⟩, fun L => (injective_encoding_verbal_invariant enc inj L).2⟩

/-- A model supplies its tractable and hard languages and the meaning of a hardness witness. -/
structure ComplexityModel (Input : Type u) where
  ClassP : (Input → Prop) → Prop
  ClassHard : (Input → Prop) → Prop
  hardOutside : ∀ {L}, ClassHard L → ¬ ClassP L

theorem lossless_does_not_imply_tractable {Input : Type u}
    (Tractable : (Input → Prop) → Prop) {hard : Input → Prop} (outside : ¬ Tractable hard) :
    (VerbalInvariant id hard ∧ ¬ Tractable hard) ∧
    ¬ (∀ L, VerbalInvariant id L → Tractable L) :=
  have inv : VerbalInvariant id hard := ⟨hard, fun _ => Iff.rfl⟩
  ⟨⟨inv, outside⟩, fun all => outside (all hard inv)⟩

theorem hard_language_on_full_input {Input : Type u} (m : ComplexityModel Input)
    {L : Input → Prop} (hard : m.ClassHard L) :
    VerbalInvariant id L ∧ ¬ m.ClassP L :=
  (lossless_does_not_imply_tractable m.ClassP (m.hardOutside hard)).1

/-- An unconditional full-input witness. Even without a time bound, no member of the
kernel's numbered program family decides its own diagonal halting language. -/
theorem lossless_diagonal_halting_undecided :
    let run := Becoming.SchemeFamily.scheme
    let L := fun x => Becoming.HaltingGap.Halts run x x
    (VerbalInvariant id L ∧ ¬ Situational id L) ∧
      ¬ ∃ d, Becoming.HaltingGap.Decides run d L :=
  ⟨injective_encoding_verbal_invariant id (fun h => h) _,
   Becoming.SchemeFamily.scheme_halting_undecided⟩

/-- A law implied by losslessness on the full tape holds for every language.
Both computational witnesses are needed to exclude both universal implications. -/
theorem lossless_information_law_cannot_decide_tractability {Input : Type u}
    (InformationLaw Tractable : (Input → Prop) → Prop)
    (holds : ∀ L, VerbalInvariant id L → InformationLaw L) {easy hard : Input → Prop}
    (inside : Tractable easy) (outside : ¬ Tractable hard) :
    (¬ ∀ L, InformationLaw L → Tractable L) ∧ (¬ ∀ L, InformationLaw L → ¬ Tractable L) := by
  have all L := holds L ⟨L, fun _ => Iff.rfl⟩
  let law := fun (_ : Unit) (L : Input → Prop) => InformationLaw L
  have ind : ParamIndep law := fun _ _ L _ => all L
  exact ⟨fun h => ParamIndep.cannot_entail ind (d := ()) (all easy) outside (fun _ => h),
    fun h => ParamIndep.cannot_entail ind (d := ()) (all hard) (Target := fun L => ¬ Tractable L)
      (fun fails => fails inside) (fun _ => h)⟩

/-- Vary the computational model at fixed encoding, then vary the encoding at fixed model.
For example, Audit may test verbal invariance or a fiber split for a fixed language,
and Separation may compare two complexity classes relative to an oracle. -/
theorem projection_vs_computation_firewall {Input : Type u} {Enc : Type v} {Model : Type w}
    (Audit : (Input → Enc) → Prop) (Separation : Model → Prop)
    {a b : Input → Enc} {m r : Model}
    (ha : Audit a) (hb : ¬ Audit b) (hm : Separation m) (hr : ¬ Separation r) :
    (¬ ∀ e s, Audit e → Separation s) ∧ (¬ ∀ e s, Audit e → ¬ Separation s) ∧
    (¬ ∀ s e, Separation s → Audit e) ∧ (¬ ∀ s e, Separation s → ¬ Audit e) := by
  have ai : ParamIndep (fun e (_ : Model) => Audit e) := fun _ _ _ h => h
  have mi : ParamIndep (fun s (_ : Input → Enc) => Separation s) := fun _ _ _ h => h
  exact ⟨ai.cannot_entail (v := m) ha hr,
    ai.cannot_entail (v := r) ha (Target := fun s => ¬ Separation s) (fun h => h hm),
    mi.cannot_entail (v := a) hm hb,
    mi.cannot_entail (v := b) hm (Target := fun e => ¬ Audit e) (fun h => h ha)⟩

/-- Count one transition for each lookup in a fixed four-entry Boolean table. -/
def runBitScan (step : Bool → Bool → Bool) (state : Bool) : List Bool → Bool × Nat
  | [] => (state, 0)
  | b :: xs =>
    let rest := runBitScan step (step state b) xs
    (rest.1, rest.2 + 1)

theorem bit_scan_result_and_cost (step : Bool → Bool → Bool) (state : Bool) (xs : List Bool) :
    runBitScan step state xs = (xs.foldl step state, xs.length) := by
  induction xs generalizing state with
  | nil => rfl
  | cons b xs ih =>
    exact congrArg (fun p : Bool × Nat => (p.1, p.2 + 1)) (ih (step state b))

/-- A sufficient linear-time certificate in the two-state streaming model. -/
def LinearTimeDecidable (L : List Bool → Prop) : Prop :=
  ∃ (start : Bool) (step : Bool → Bool → Bool),
    ∀ xs, ((runBitScan step start xs).1 = true ↔ L xs) ∧ (runBitScan step start xs).2 ≤ xs.length

/-- Even parity, including the empty word. -/
def Parity (xs : List Bool) : Prop := xs.foldl Bool.xor true = true

theorem situational_coarse_projection_does_not_imply_intractable :
    Situational List.length Parity ∧ LinearTimeDecidable Parity :=
  ⟨⟨[false, false], [false, true], rfl, rfl, Bool.noConfusion⟩,
   ⟨true, Bool.xor, fun xs => by
     rw [bit_scan_result_and_cost]
     exact ⟨Iff.rfl, Nat.le_refl _⟩⟩⟩

/-- No recoding of the length can repair the lost parity bit. -/
theorem parity_refutes_recoded_length {Code : Type v} (recode : Nat → Code) (test : Code → Prop) :
    ¬ ((∀ x, Parity x → test (recode x.length)) ∧ (∀ x, test (recode x.length) → Parity x)) :=
  (model_fiber_split_refutes_every_verbal_refinement List.length recode Parity
    (ω₁ := [false, false]) (ω₂ := [false, true]) rfl rfl Bool.noConfusion test).2.2

/-! ## Boolean circuits with fan-out

A binding makes its result available at wire zero in the body. Reading a wire is free.
AND, OR and NOT each cost one gate. A use of the same bound wire twice costs no
additional gates. -/

inductive BoolCircuit : Nat → Type where
  | input {n} (i : Fin n) : BoolCircuit n
  | const {n} (b : Bool) : BoolCircuit n
  | and {n} (a b : BoolCircuit n) : BoolCircuit n
  | or {n} (a b : BoolCircuit n) : BoolCircuit n
  | not {n} (a : BoolCircuit n) : BoolCircuit n
  | bind {n} (wire : BoolCircuit n) (body : BoolCircuit (n + 1)) : BoolCircuit n

def eval {n} (c : BoolCircuit n) (x : Fin n → Bool) : Bool :=
  match c with
  | .input i => x i
  | .const b => b
  | .and a b => eval a x && eval b x
  | .or a b => eval a x || eval b x
  | .not a => !(eval a x)
  | .bind wire body => eval body (Fin.cases (eval wire x) x)

def circuitSize {n} (c : BoolCircuit n) : Nat :=
  match c with
  | .input _ | .const _ => 0
  | .and a b | .or a b => circuitSize a + circuitSize b + 1
  | .not a => circuitSize a + 1
  | .bind wire body => circuitSize wire + circuitSize body

def IsMonotoneCircuit {n} (c : BoolCircuit n) : Prop :=
  match c with
  | .input _ | .const _ => True
  | .and a b | .or a b | .bind a b => IsMonotoneCircuit a ∧ IsMonotoneCircuit b
  | .not _ => False

theorem monotone_circuit_is_monotone {n} (c : BoolCircuit n) (positive : IsMonotoneCircuit c)
    {x y : Fin n → Bool} (ordered : ∀ i, x i ≤ y i) : eval c x ≤ eval c y := by
  induction c with
  | input i => exact ordered i
  | const b => exact Bool.le_refl b
  | not a _ => exact False.elim positive
  | and a b ia ib =>
    have combine : ∀ p q r s : Bool, p ≤ r → q ≤ s → (p && q) ≤ (r && s) := by decide
    exact combine _ _ _ _ (ia positive.1 ordered) (ib positive.2 ordered)
  | or a b ia ib =>
    have combine : ∀ p q r s : Bool, p ≤ r → q ≤ s → (p || q) ≤ (r || s) := by decide
    exact combine _ _ _ _ (ia positive.1 ordered) (ib positive.2 ordered)
  | bind wire body iw ib =>
    exact ib positive.2 (Fin.cases (iw positive.1 ordered) ordered)

/-- Fold XOR over the input wires. False seeds ordinary XOR, true seeds even parity. -/
def parityFold (seed : Bool) : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => seed
  | _ + 1, x => x 0 ^^ parityFold seed (fun i => x i.succ)

abbrev parity {n} (x : Fin n → Bool) := parityFold false x

/-- Four gates per XOR, with the accumulated tail shared at wire zero. -/
def parityNetwork {k : Nat} (seed : Bool) : (n : Nat) → (Fin n → Fin k) → BoolCircuit k
  | 0, _ => .const seed
  | n + 1, wire =>
    let a : BoolCircuit (k + 1) := .input (wire 0).succ
    let b : BoolCircuit (k + 1) := .input 0
    .bind (parityNetwork seed n (fun i => wire i.succ)) (.and (.or a b) (.not (.and a b)))

def parityCircuit (n : Nat) := parityNetwork false n id

theorem parityNetwork_correct {k} (seed : Bool) (n : Nat) (wire : Fin n → Fin k)
    (x : Fin k → Bool) : eval (parityNetwork seed n wire) x = parityFold seed (fun i => x (wire i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have gate : ∀ a b : Bool, ((a || b) && !(a && b)) = (a ^^ b) := by decide
    exact (gate _ _).trans (congrArg (Bool.xor (x (wire 0))) (ih fun i => wire i.succ))

theorem parityCircuit_correct (n : Nat) (x : Fin n → Bool) :
    eval (parityCircuit n) x = parity x := parityNetwork_correct false n id x

theorem parityNetwork_size {k} (seed : Bool) (n : Nat) (wire : Fin n → Fin k) :
    circuitSize (parityNetwork seed n wire) = 4 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (congrArg (· + 4) (ih fun i => wire i.succ)).trans (Nat.mul_succ 4 n).symm

theorem parityCircuit_size_le (n : Nat) : circuitSize (parityCircuit n) ≤ 5 * n :=
  (parityNetwork_size false n id) ▸ Nat.mul_le_mul_right n (by decide : 4 ≤ 5)


theorem parityFold_all_false (seed : Bool) : ∀ n, @parityFold seed n (fun _ => false) = seed
  | 0 => rfl
  | n + 1 => (Bool.false_xor _).trans (parityFold_all_false seed n)

/-- On a tail whose parity fold is true, increasing the head decreases the answer. -/
theorem parity_tail_refutes_monotone {n} {seed : Bool} (tail : Fin n → Bool)
    (on : parityFold seed tail = true) (c : BoolCircuit (n + 1)) (mono : IsMonotoneCircuit c) :
    ¬ ∀ x, eval c x = parityFold seed x := by
  intro computes
  let x : Fin (n + 1) → Bool := Fin.cases false tail
  let y : Fin (n + 1) → Bool := Fin.cases true tail
  have order : ∀ i, x i ≤ y i := Fin.cases (by decide : false ≤ true) (fun j => Bool.le_refl (tail j))
  have bad := monotone_circuit_is_monotone c mono order
  rw [computes x, computes y] at bad
  change (false ^^ parityFold seed tail) ≤ (true ^^ parityFold seed tail) at bad
  rw [on] at bad
  exact (by decide : ¬ true ≤ false) bad

/-- Standard XOR of a single bit is that bit. Its monotone obstruction starts at two bits. -/
theorem unary_parity_is_input (x : Fin 1 → Bool) : parityFold false x = eval (.input 0) x :=
  Bool.xor_false _

theorem parity_impossible_for_monotone_circuit {n} (two : 2 ≤ n) (c : BoolCircuit n)
    (mono : IsMonotoneCircuit c) : ¬ ∀ x, eval c x = parityFold false x := by
  cases n with
  | zero => exact False.elim (Nat.not_succ_le_zero _ two)
  | succ n =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_self 1 two)
    | succ k =>
      let tail : Fin (k + 1) → Bool := Fin.cases true (fun _ => false)
      apply parity_tail_refutes_monotone tail _ c mono
      change (true ^^ @parityFold false k (fun _ => false)) = true
      rw [parityFold_all_false]
      rfl

theorem even_parity_impossible_for_monotone_circuit {n} (one : 1 ≤ n) (c : BoolCircuit n)
    (mono : IsMonotoneCircuit c) : ¬ ∀ x, eval c x = parityFold true x := by
  cases n with
  | zero => exact False.elim (Nat.not_succ_le_zero _ one)
  | succ k => exact parity_tail_refutes_monotone _ (parityFold_all_false true k) c mono

/-- A restricted size lower bound quantifies over circuits admitted by the basis. -/
def CircuitLowerBound {n} (admitted : BoolCircuit n → Prop) (f : (Fin n → Bool) → Bool)
    (bound : Nat) : Prop :=
  ∀ c, admitted c → (∀ x, eval c x = f x) → bound ≤ circuitSize c

/-- At each arity ≥ 2 the monotone bound holds at every threshold, while the
general bound already fails at the first threshold above the constructed circuit. -/
theorem monotone_lower_bound_cannot_entail_general_lower_bound {n} (two : 2 ≤ n) :
    ¬ ∀ (f : (Fin n → Bool) → Bool) k,
      CircuitLowerBound IsMonotoneCircuit f k → CircuitLowerBound (fun _ => True) f k := by
  intro transfer
  let c := parityCircuit n
  let k := circuitSize c + 1
  have lower : CircuitLowerBound IsMonotoneCircuit (@parityFold false n) k :=
    fun d mono computes => False.elim (parity_impossible_for_monotone_circuit two d mono computes)
  exact Nat.not_succ_le_self _ (transfer _ k lower c trivial (parityCircuit_correct n))

theorem de_morgan_cancellation (a b : Bool) : (Bool.not ((!a) || (!b))) = (a && b) := by
  cases a <;> cases b <;> rfl

/-- Shannon expansion by a selector. When both cofactors agree the selector cancels. -/
theorem shannon_expansion_cancellation (s a b : Bool) :
    (((!s) && a) || (s && b)) = (if s then b else a) ∧
    (((!s) && a) || (s && a)) = a := by
  cases s <;> cases a <;> cases b <;> decide

/-- Expand (a ∨ b) ∧ (c ∨ d) into its four positive product terms. -/
def fourTermDNF : BoolCircuit 4 :=
  .or (.or (.and (.input 0) (.input 2)) (.and (.input 0) (.input 3)))
      (.or (.and (.input 1) (.input 2)) (.and (.input 1) (.input 3)))

/-- Form the two failure bits, then cancel their polarity at the output. -/
def complementedProduct : BoolCircuit 4 :=
  .not (.or (.not (.or (.input 0) (.input 1))) (.not (.or (.input 2) (.input 3))))

/-- A six-gate circuit with internal negations computes the same monotone function as
the seven-gate expanded DNF. The factored positive product also computes it in three
gates. The comparison here is specifically with DNF expansion.

For an exponential gap against *all* monotone circuits for a monotone function in P,
see É. Tardos, Combinatorica 8 (1988), doi:10.1007/BF02122563 (external result). -/
theorem non_monotone_cancellation_beats_expanded_monotone_dnf :
    IsMonotoneCircuit fourTermDNF ∧ ¬ IsMonotoneCircuit complementedProduct ∧
    (∀ x, eval complementedProduct x = eval fourTermDNF x) ∧
    circuitSize complementedProduct < circuitSize fourTermDNF := by
  have distribution : ∀ a b c d : Bool, ((a || b) && (c || d)) =
      (((a && c) || (a && d)) || ((b && c) || (b && d))) := by decide
  exact ⟨by repeat constructor, id, fun x =>
    (de_morgan_cancellation (x 0 || x 1) (x 2 || x 3)).trans (distribution (x 0) (x 1) (x 2) (x 3)), by decide⟩

/-! ## OR on a hidden string

Record the indices on the all-false branch, including repetitions. Flipping any
unrecorded coordinate preserves the entire path and changes the correct answer.
With the full string, scanning the coordinates gives a matching upper bound. -/

inductive QueryTree (n : Nat) where
  | leaf (answer : Bool)
  | ask (i : Fin n) (onFalse onTrue : QueryTree n)

namespace QueryTree

def run {n} : QueryTree n → (Fin n → Bool) → Bool
  | .leaf b, _ => b
  | .ask i l r, x => if x i then r.run x else l.run x

def depth {n} : QueryTree n → Nat
  | .leaf _ => 0
  | .ask _ l r => (max l.depth r.depth) + 1

def falsePath {n} : QueryTree n → List (Fin n)
  | .leaf _ => []
  | .ask i l _ => i :: l.falsePath

theorem falsePath_length_le_depth {n} : ∀ t : QueryTree n, t.falsePath.length ≤ t.depth
  | .leaf _ => Nat.le_refl _
  | .ask _ l r => Nat.succ_le_succ (Nat.le_trans (falsePath_length_le_depth l) (Nat.le_max_left _ r.depth))

theorem run_eq_on_falsePath {n} (t : QueryTree n) (x : Fin n → Bool)
    (zeros : ∀ i, i ∈ t.falsePath → x i = false) :
    t.run x = t.run (fun _ => false) := by
  induction t with
  | leaf => rfl
  | ask i l r il _ =>
    change (if x i then _ else _) = l.run (fun _ => false)
    rw [zeros i (.head _)]
    exact il (fun j hj => zeros j (.tail _ hj))

end QueryTree

def HasOne {n} (x : Fin n → Bool) : Prop := ∃ i, x i = true

def DecidesOR {n} (t : QueryTree n) : Prop := ∀ x, t.run x = true ↔ HasOne x

/-- On zero input every coordinate must be visited, even when queries can be adaptive
and can repeat. The finite-prefix classifier rules out the missed one-hot string. -/
theorem or_queries_every_index {n} (t : QueryTree n) (correct : DecidesOR t) (i : Fin n) :
    i ∈ t.falsePath := by
  apply Decidable.byContradiction
  intro missed
  let point : Fin n → Bool := fun j => decide (i = j)
  have zeros j (mem : j ∈ t.falsePath) : point j = false :=
    decide_eq_false (fun eq => missed (eq ▸ mem))
  have same := t.run_eq_on_falsePath point zeros
  have yes : HasOne point := ⟨i, decide_eq_true rfl⟩
  have no : ¬ @HasOne n (fun _ => false) := fun ⟨_, bit⟩ => Bool.noConfusion bit
  exact (Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier
    (Agree := fun a b => t.run a = t.run b) same yes no
    (fun x => t.run x = true) (fun _ h _ eq => eq.symm.trans h)).2.2
      ⟨fun x => (correct x).2, fun x => (correct x).1⟩

theorem or_query_tree_depth_ge_n {n} (t : QueryTree n) (correct : DecidesOR t) : n ≤ t.depth := by
  have count := Becoming.length_le_of_matched (S := fun (k : Nat) (i : Fin n) => k = i.val)
    (Becoming.PacedStock.upto_distinct n)
    (fun k hk => ⟨⟨k, Becoming.PacedStock.upto_lt hk⟩, or_queries_every_index t correct _, rfl⟩)
    (fun _ _ _ _ _ h₁ h₂ => h₁.trans h₂.symm)
  rw [Becoming.PacedStock.upto_length] at count
  exact Nat.le_trans count t.falsePath_length_le_depth

/-- Wire enumeration used by the uniform OR scan. -/
def orScan {k} : (n : Nat) → (Fin n → Fin k) → QueryTree k
  | 0, _ => .leaf false
  | n + 1, wire => .ask (wire 0) (orScan n (fun i => wire i.succ)) (.leaf true)

theorem orScan_correct {k} (n : Nat) (wire : Fin n → Fin k) (x : Fin k → Bool) :
    (orScan n wire).run x = true ↔ ∃ i, x (wire i) = true := by
  induction n with
  | zero => exact ⟨fun h => Bool.noConfusion h, fun ⟨i, _⟩ => Fin.elim0 i⟩
  | succ n ih =>
    change (if x (wire 0) then true else _) = true ↔ _
    cases h : x (wire 0) with
    | true => exact ⟨fun _ => ⟨0, h⟩, fun _ => rfl⟩
    | false =>
      exact ⟨fun yes => match (ih fun i => wire i.succ).1 yes with
             | ⟨i, bit⟩ => ⟨i.succ, bit⟩,
        fun ⟨i, bit⟩ => Fin.cases (motive := fun j => x (wire j) = true → _)
          (fun bit₀ => False.elim (Bool.noConfusion (h.symm.trans bit₀)))
          (fun j bj => (ih fun t => wire t.succ).2 ⟨j, bj⟩) i bit⟩

theorem orScan_depth {k} (n : Nat) (wire : Fin n → Fin k) : (orScan n wire).depth = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg Nat.succ ((Nat.max_zero _).trans (ih fun i => wire i.succ))

/-- The OR fold reads the stored list left to right. Its accepting condition refers to
the very same indexed bit predicate used by the oracle tree. -/
theorem tape_or_fold_iff (xs : List Bool) (s : Bool) :
    xs.foldl Bool.or s = true ↔ s = true ∨ HasOne xs.get := by
  induction xs generalizing s with
  | nil =>
    exact ⟨Or.inl, fun h => h.elim id (fun ⟨i, _⟩ => Fin.elim0 i)⟩
  | cons b xs ih =>
    have headOrTail : HasOne (b :: xs).get ↔ b = true ∨ HasOne xs.get :=
      ⟨fun ⟨i, bit⟩ => Fin.cases (motive := fun j => (b :: xs).get j = true → _)
          Or.inl (fun j h => Or.inr ⟨j, h⟩) i bit,
       fun h => h.elim (fun bit => ⟨0, bit⟩) (fun ⟨j, bit⟩ => ⟨j.succ, bit⟩)⟩
    exact (ih (s || b)).trans <|
      (or_congr_left Becoming.ListTests.or_true_iff).trans <|
        or_assoc.trans (or_congr_right headOrTail.symm)

theorem full_tape_or_linear : LinearTimeDecidable (fun xs => HasOne xs.get) :=
  ⟨false, Bool.or, fun xs => by
    rw [bit_scan_result_and_cost]
    exact ⟨(tape_or_fold_iff xs false).trans
      ⟨fun h => h.elim Bool.noConfusion id, Or.inr⟩, Nat.le_refl _⟩⟩

/-- On the full input OR has an exact certificate and a uniform scan using at most n
bit reads. In the unit-cost bit-query model this is optimal, even on the all-zero run. -/
theorem query_lower_bound_witness_vs_whitebox (n : Nat) :
    VerbalInvariant id (@HasOne n) ∧
    (DecidesOR (orScan n id) ∧ (orScan n id).depth = n) ∧
    (∀ t : QueryTree n, DecidesOR t → n ≤ t.depth) ∧
    LinearTimeDecidable (fun xs => HasOne xs.get) :=
  ⟨⟨HasOne, fun _ => Iff.rfl⟩, ⟨orScan_correct n id, orScan_depth n id⟩,
    or_query_tree_depth_ge_n, full_tape_or_linear⟩

/-- Unconditional hard witness for a specified resource budget. For every positive
input width the full tape is lossless even though fewer than n queries cannot decide OR. -/
theorem lossless_or_outside_query_budget {n budget : Nat} (short : budget < n) :
    VerbalInvariant id (@HasOne n) ∧
    ¬ ∃ t : QueryTree n, t.depth ≤ budget ∧ DecidesOR t :=
  ⟨(query_lower_bound_witness_vs_whitebox n).1,
   fun ⟨t, under, correct⟩ => Nat.not_le_of_gt short (Nat.le_trans (or_query_tree_depth_ge_n t correct) under)⟩

/-- Exact decision at a fixed bit-read budget. -/
def ORWithin (n budget : Nat) : Prop :=
  ∃ t : QueryTree n, t.depth ≤ budget ∧ DecidesOR t

/-- The four witness combinations occur for the *same* OR language at each positive
width. Choose identity or a constant observation independently of the bit-read budget. -/
theorem or_projection_budget_independence {n : Nat} (positive : 0 < n) :
    let Audit := fun e : (Fin n → Bool) → (Fin n → Bool) => VerbalInvariant e HasOne
    (¬ ∀ e b, Audit e → ORWithin n b) ∧ (¬ ∀ e b, Audit e → ¬ ORWithin n b) ∧
    (¬ ∀ b e, ORWithin n b → Audit e) ∧ (¬ ∀ b e, ORWithin n b → ¬ Audit e) := by
  let flat := fun (_ : Fin n → Bool) (_ : Fin n) => false
  have split : Situational flat HasOne :=
    ⟨fun _ => true, fun _ => false, rfl, ⟨⟨0, positive⟩, rfl⟩,
     fun ⟨_, bit⟩ => Bool.noConfusion bit⟩
  exact projection_vs_computation_firewall _ _ (query_lower_bound_witness_vs_whitebox n).1
    (situational_not_verbalInvariant split)
    (show ORWithin n n from ⟨orScan n id, Nat.le_of_eq (orScan_depth n id), orScan_correct n id⟩)
    (show ¬ ORWithin n 0 from (lossless_or_outside_query_budget positive).2)

end ComplexityBarriers
