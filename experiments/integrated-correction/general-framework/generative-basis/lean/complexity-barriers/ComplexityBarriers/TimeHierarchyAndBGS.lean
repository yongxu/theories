import Becoming.Kernel.Diagonal
import Becoming.Kernel.FiniteCounting
import Becoming.Kernel.Modal
import Mathlib.Logic.Equiv.List

/-!
# Bit-stack oracle computation

A program is a word of bits. The instruction tape has a two-way head. Its
ordinary instruction table has three unary fields per row: operation, yes
successor, no successor. Labels count rows starting at zero. The head walks
back to the beginning and skips rows one bit at a time. Two work stacks and
the input stack hold bits. The separate query port accepts one bit per write.

The boot protocol can also read a length-delimited program from the input
port. Loading uses the same bit operations and dispatch as ordinary entry.

The separation construction fixes every query of a clocked run before the
next stage. A length-recursive oracle gives the opposite BGS witness. For the
closed exponential halting oracle, unary padding gives EXP many-one hardness.
The time-hierarchy decider multiplies a unary clock and complements its
bounded simulation. The deterministic verifier search visits both children
of each rejected witness until it reaches the witness-length bound. Both
drivers compile to ordinary control-table rows of the same machine.
-/

namespace ComplexityBarriers

abbrev BitString := List Bool
abbrev Oracle := BitString → Bool
abbrev Machine := BitString
abbrev Language := BitString → Bool

def emptyOracle : Oracle := fun _ => false

/-- A one is followed by a literal bit. A zero ends the framed field. -/
def frame : BitString → BitString → BitString
  | [], tail => false :: tail
  | b :: bs, tail => true :: b :: frame bs tail

def pairBits (x w : BitString) : BitString := frame w x

/-- Unary counters are consumed by successor elimination. At the end of a
multiplication the accumulator becomes the next factor without copying it. -/
inductive PadMode where
  | coefficient (v : Nat) | power (v : Nat) | multiply (left made : Nat)
  | unit (left made : Nat) | forward (left made : Nat) | tally (left made : Nat)
  | backward (left made : Nat) | ones (v : Nat)
  | inputBit | inputValue (b : Bool) | inputTag
  | codeBit | codeValue (b : Bool) | codeTag
  deriving DecidableEq

inductive Mode where
  | pad (p : PadMode)
  | boot | service | service2 | loadTag | loadBit | emptyWitness
  | opcode (n : Nat) | operand (n : Nat) | omit | address (n : Nat)
  | rewind (n : Nat) | seek (rows fields : Nat)
  | witnessTag | witnessBit | witnessWrite (b : Bool) | witnessMark
  | compareInput | compareMark | finishCompare | answer (b : Bool)
  deriving DecidableEq

structure Store where
  input : BitString := []
  a : BitString := []
  b : BitString := []
  deriving DecidableEq

structure State extends Store where
  mode : Mode := .boot
  code : BitString := []
  past : BitString := []
  deriving DecidableEq

inductive Action where
  | halt (b : Bool)
  | next (s : State)
  | write (b : Bool) (s : State)
  | ask (yes no : State)

def paddingStep (p : PadMode) (s : State) : Action :=
  let atMode := fun ph => {s with mode := .pad ph}
  match p with
  | .coefficient v => match s.code with
    | [] => .halt false
    | b :: bs => .next {(atMode (if b then .coefficient (v+1) else .power v)) with code := bs}
  | .power v => match s.code with
    | [] => .halt false
    | b :: bs => .next {(atMode (if b then .multiply v 0 else .ones v)) with code := bs}
  | .multiply 0 made => .next (atMode (.power made))
  | .multiply (left+1) made => .next (atMode (.unit left made))
  | .unit left made => .next (atMode (.forward left (made+1)))
  | .forward left made => match s.input with
    | [] => .next (atMode (.backward left made))
    | b :: bs => .next {(atMode (.tally left made)) with input := bs, a := b :: s.a}
  | .tally left made => .next (atMode (.forward left (made+1)))
  | .backward left made => match s.a with
    | [] => .next (atMode (.multiply left made))
    | b :: bs => .next {(atMode (.backward left made)) with a := bs, input := b :: s.input}
  | .ones (v+1) => .write true (atMode (.ones v))
  | .ones 0 => .write false (atMode .inputBit)
  | .inputBit => match s.input with
    | [] => .write false (atMode .codeBit)
    | b :: bs => .next {(atMode (.inputValue b)) with input := bs}
  | .inputValue b => .write b (atMode .inputTag)
  | .inputTag => .write true (atMode .inputBit)
  | .codeBit => match s.code with
    | [] => .ask {s with mode := .answer true} {s with mode := .answer false}
    | b :: bs => .next {(atMode (.codeValue b)) with code := bs}
  | .codeValue b => .write b (atMode .codeTag)
  | .codeTag => .write true (atMode .codeBit)

def takeCode (s : State) (k : Bool → Mode) : Action :=
  match s.code with
  | [] => .halt false
  | b :: bs => .next {s with code := bs, past := b :: s.past, mode := k b}

def dest (b : Bool) : Mode := if b then .address 0 else .omit

/-- Source-level effects of one ordinary stack instruction. -/
inductive Effect where
  | halt (b : Bool)
  | branch (b : Bool) (store : Store)
  | write (b : Bool)
  | ask

def basicOp (n : Nat) (w : Store) : Effect :=
  match n with
  | 0 => .halt false
  | 1 => .halt true
  | 2 => .branch w.input.isEmpty w
  | 3 => match w.input with
    | [] => .branch false w
    | b :: bs => .branch b {w with input := bs}
  | 4 => .branch w.a.isEmpty w
  | 5 => match w.a with
    | [] => .branch false w
    | b :: bs => .branch b {w with a := bs}
  | 6 => .branch w.b.isEmpty w
  | 7 => match w.b with
    | [] => .branch false w
    | b :: bs => .branch b {w with b := bs}
  | 8 => .branch true {w with a := false :: w.a}
  | 9 => .branch true {w with a := true :: w.a}
  | 10 => .branch true {w with b := false :: w.b}
  | 11 => .branch true {w with b := true :: w.b}
  | 12 => .write false
  | 13 => .write true
  | 14 => .ask
  | 15 => .branch true {w with input := false :: w.input}
  | 16 => .branch true {w with input := true :: w.input}
  | _ => .halt false

def operate (n : Nat) (s : State) : Action :=
  if n = 17 then .next {s with mode := .pad (.coefficient 0)}
  else match basicOp n s.toStore with
    | .halt b => .halt b
    | .branch b v => .next {s with toStore := v, mode := dest b}
    | .write b => .write b {s with mode := dest true}
    | .ask => .ask {s with mode := dest true} {s with mode := dest false}

def step (s : State) : Action :=
  match s.mode with
  | .pad p => paddingStep p s
  | .boot => match s.code with
    | [] => .halt false
    | b :: bs => .next {s with code := bs, mode := if b then .service else .opcode 0}
  | .service => match s.code with
    | [] => .halt false
    | b :: bs => .next {s with code := bs, mode := if b then .service2 else .loadTag}
  | .service2 => match s.code with
    | [] => .halt false
    | b :: bs => .next {s with code := bs, mode := if b then .witnessTag else .emptyWitness}
  | .loadTag => match s.input with
    | [] => .halt false
    | h :: t => .next {s with input := t, mode := if h then .loadBit else .boot}
  | .loadBit => match s.input with
    | [] => .halt false
    | h :: t => .next {s with input := t, mode := .loadTag, code := h :: s.code}
  | .emptyWitness => match s.input with
    | false :: x => .next {s with mode := .boot, input := x}
    | _ => .halt false
  | .opcode n => takeCode s fun b => if b then .opcode (min 19 (n+1)) else .operand n
  | .operand n => operate n s
  | .omit => takeCode s fun b => if b then .omit else .address 0
  | .address n => takeCode s fun b => if b then .address (n+1) else .rewind n
  | .rewind n => match s.past with
    | [] => .next {s with mode := .seek n 0}
    | b :: bs => .next {s with past := bs, code := b :: s.code}
  | .seek 0 _ => .next {s with mode := .opcode 0}
  | .seek (n+1) k => takeCode s fun b =>
      if b then .seek (n+1) k else if k = 2 then .seek n 0 else .seek (n+1) (k+1)
  | .witnessTag => match s.input with
    | [] => .halt false
    | h :: t => .next {s with input := t, mode := if h then .witnessBit else .compareInput}
  | .witnessBit => match s.input with
    | [] => .halt false
    | h :: t => .next {s with input := t, mode := .witnessWrite h}
  | .witnessWrite h => .write h {s with mode := .witnessMark}
  | .witnessMark => .next {s with a := true :: s.a, mode := .witnessTag}
  | .compareInput => match s.input with
    | [] => .next {s with mode := .finishCompare}
    | _ :: t => .next {s with input := t, mode := .compareMark}
  | .compareMark => match s.a with
    | [] => .halt false
    | _ :: t => .next {s with a := t, mode := .compareInput}
  | .finishCompare => match s.a with
    | [] => .ask {s with mode := .answer true} {s with mode := .answer false}
    | _ :: _ => .halt false
  | .answer b => .halt b

structure Trace where
  result : Option Bool
  log : List BitString
  deriving DecidableEq

def execute (O : Oracle) : Nat → State → BitString → Trace
  | 0, _, _ => ⟨none, []⟩
  | t+1, s, q =>
    match step s with
    | .halt b => ⟨some b, []⟩
    | .next u => execute O t u q
    | .write b u => execute O t u (b :: q)
    | .ask y n =>
      let r := execute O t (if O q then y else n) []
      ⟨r.result, q :: r.log⟩

def initial (M x : BitString) : State := { code := M, input := x }

def run (O : Oracle) (M : Machine) (t : Nat) (x : BitString) : Option Bool :=
  (execute O t (initial M x) []).result

def queries (O : Oracle) (M : Machine) (t : Nat) (x : BitString) : List BitString :=
  (execute O t (initial M x) []).log

def poly (c k n : Nat) := c * (n+1)^k

def InP (O : Oracle) (L : BitString → Bool) : Prop :=
  ∃ M c k, ∀ x, run O M (poly c k x.length) x = some (L x)

def InNP (O : Oracle) (L : BitString → Bool) : Prop :=
  ∃ V c k d m, ∀ x, L x = true ↔ ∃ w : BitString, w.length ≤ poly d m x.length ∧
    run O V (poly c k x.length) (pairBits x w) = some true

def InEXP (O : Oracle) (L : BitString → Bool) : Prop :=
  ∃ M c k, ∀ x, run O M (2 ^ poly c k x.length) x = some (L x)

theorem trace_bounds (O : Oracle) (t : Nat) (s : State) (q : BitString) :
    (execute O t s q).log.length ≤ t ∧
    ∀ z ∈ (execute O t s q).log, z.length ≤ q.length + t := by
  induction t generalizing s q with
  | zero => simp [execute]
  | succ t ih =>
    cases h : step s with
    | halt b => simp [execute, h]
    | next u =>
      obtain ⟨hn, hw⟩ := ih u q
      simp only [execute, h]
      exact ⟨by omega, fun z hz => by have := hw z hz; omega⟩
    | write b u =>
      obtain ⟨hn, hw⟩ := ih u (b :: q)
      simp only [execute, h]
      refine ⟨by omega, fun z hz => ?_⟩
      have bound := hw z hz
      simp only [List.length_cons] at bound
      omega
    | ask y n =>
      obtain ⟨hn, hw⟩ := ih (if O q then y else n) []
      simp only [execute, h, List.length_cons, List.mem_cons, List.length_nil,
        Nat.zero_add] at *
      refine ⟨by omega, fun z hz => ?_⟩
      rcases hz with rfl | hz
      · omega
      · have := hw z hz
        omega

theorem queries_length_le_steps (O : Oracle) (M : Machine) (steps : Nat) (x : BitString) :
    (queries O M steps x).length ≤ steps :=
  (trace_bounds O steps (initial M x) []).1

theorem query_word_length_le (O : Oracle) (M : Machine) (steps : Nat) (x : BitString)
    (q : BitString) (hq : q ∈ queries O M steps x) : q.length ≤ x.length + steps := by
  have h := (trace_bounds O steps (initial M x) []).2 q hq
  simp only [List.length_nil, Nat.zero_add] at h
  omega

theorem trace_oracle_ext (O P : Oracle) (t : Nat) (s : State) (q : BitString)
    (h : ∀ z ∈ (execute O t s q).log, O z = P z) :
    execute O t s q = execute P t s q := by
  induction t generalizing s q with
  | zero => rfl
  | succ t ih =>
    cases hs : step s with
    | halt b => simp [execute, hs]
    | next u => simp only [execute, hs] at h ⊢; exact ih u q h
    | write b u => simp only [execute, hs] at h ⊢; exact ih u (b :: q) h
    | ask y n =>
      simp only [execute, hs] at *
      have agree := h q (by simp)
      rw [← agree]
      rw [ih _ [] (fun z hz => h z (List.mem_cons_of_mem _ hz))]

theorem run_oracle_ext {O P : Oracle} {M : Machine} {t : Nat} {x : BitString}
    (h : ∀ z ∈ queries O M t x, O z = P z) : run O M t x = run P M t x :=
  congrArg Trace.result (trace_oracle_ext O P t (initial M x) [] h)

theorem execute_more {O : Oracle} {t : Nat} {s : State} {q : BitString} {b : Bool}
    (h : (execute O t s q).result = some b) (d : Nat) :
    (execute O (t+d) s q).result = some b := by
  induction t generalizing s q with
  | zero => simp [execute] at h
  | succ t ih =>
    rw [Nat.succ_add]
    cases hs : step s <;> simp [execute, hs] at h ⊢
    all_goals first | exact h | exact ih h

theorem run_mono {O : Oracle} {M : Machine} {s t : Nat} {x : BitString} {b : Bool}
    (h : run O M s x = some b) (hst : s ≤ t) : run O M t x = some b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  exact execute_more h d

def univMachine : Machine := [true, false]

def universalInput (M : Machine) (x : BitString) := frame M.reverse x

theorem load_frame (O : Oracle) (w acc x : BitString) (t : Nat) :
    execute O (t + 2*w.length + 1)
      {mode := .loadTag, code := acc, input := frame w x} [] =
    execute O t (initial (w.reverse ++ acc) x) [] := by
  induction w generalizing acc with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [show t + 2*(bs.length+1)+1 = (t+2*bs.length+1)+2 by omega]
    exact ih (b :: acc)

/-- Includes the two boot bits, field terminator and both steps per code bit.
The equality includes all adaptive queries as well as the final answer. -/
theorem universal_simulation (O : Oracle) (M : Machine) (x : BitString) (t : Nat) :
    execute O (t + 2*M.length + 3) (initial univMachine (universalInput M x)) [] =
      execute O t (initial M x) [] := by
  have h := load_frame O M.reverse [] x t
  simpa only [List.length_reverse, List.reverse_reverse, List.append_nil] using h

def emptyWitnessVerifier (M : Machine) : Machine := true :: true :: false :: M

theorem verify_empty (O : Oracle) (M : Machine) (x : BitString) (t : Nat) :
    run O (emptyWitnessVerifier M) (t+4) (pairBits x []) = run O M t x := rfl

theorem inP_imp_inNP (O : Oracle) (L : BitString → Bool) (h : InP O L) : InNP O L := by
  obtain ⟨M, c, k, h⟩ := h
  refine ⟨emptyWitnessVerifier M, c+4, k, 0, 0, fun x => ?_⟩
  have bound : poly c k x.length + 4 ≤ poly (c+4) k x.length := by
    simp only [poly, Nat.add_mul]
    have hpos : 0 < (x.length+1)^k := Nat.pow_pos (by omega)
    omega
  have hx := run_mono ((verify_empty O M x _).trans (h x)) bound
  constructor
  · intro yes
    exact ⟨[], by simp [poly], yes ▸ hx⟩
  · rintro ⟨w, hw, hy⟩
    have hw' : w = [] := List.length_eq_zero_iff.mp (by simpa [poly] using hw)
    subst w
    exact Option.some.inj (hx.symm.trans hy)

/-- The oracle language asks whether its length occurs among the yes answers. -/
noncomputable def lengthLanguage (O : Oracle) (x : BitString) : Bool := by
  classical exact decide (∃ w : BitString, w.length = x.length ∧ O w = true)

def lengthVerifier : Machine := [true, true, true]

theorem witness_scan (O : Oracle) (w x marks q : BitString) (t : Nat) :
    (execute O (t + 4*w.length + 1)
      {mode := .witnessTag, input := frame w x, a := marks} q).result =
    (execute O t {mode := .compareInput, input := x, a := List.replicate w.length true ++ marks} (w.reverse ++ q)).result := by
  induction w generalizing marks q with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [show t+4*(bs.length+1)+1 = (t+4*bs.length+1)+4 by omega,
      List.replicate_add, List.append_assoc]
    exact ih (true :: marks) (b :: q)

theorem witness_compare (O : Oracle) (x marks q : BitString) (d : Nat) :
    (execute O (d + 2*x.length + 3)
      {mode := .compareInput, input := x, a := marks} q).result =
      some (decide (marks.length = x.length) && O q) := by
  induction x generalizing marks with
  | nil =>
    cases marks <;> cases h : O q <;> simp [execute, step, h]
  | cons b bs ih =>
    rw [List.length_cons, show d+2*(bs.length+1)+3 = (d+2*bs.length+3)+2 by omega]
    cases marks with
    | nil => simp [execute, step]
    | cons m ms =>
      simpa only [List.length_cons, Nat.succ.injEq] using ih ms

theorem length_verifier_run (O : Oracle) (w x : BitString) :
    run O lengthVerifier (4*w.length + 2*x.length + 7) (pairBits x w) =
      some (decide (w.length = x.length) && O w.reverse) := by
  have h := witness_scan O w x [] [] (0 + 2*x.length+3)
  have g := witness_compare O x (List.replicate w.length true) w.reverse 0
  simp only [List.append_nil] at h
  rw [show 4*w.length+2*x.length+7 = (0+2*x.length+3+4*w.length+1)+3 by omega]
  exact h.trans (by simpa using g)

theorem lengthLanguage_inNP (O : Oracle) : InNP O (lengthLanguage O) := by
  classical
  refine ⟨lengthVerifier, 12, 1, 1, 1, fun x => ?_⟩
  simp only [lengthLanguage, decide_eq_true_eq, poly, Nat.pow_one, Nat.one_mul]
  constructor
  · rintro ⟨u, hu, hy⟩
    refine ⟨u.reverse, by simp [hu], ?_⟩
    apply run_mono (b := true) (s := 4*u.reverse.length + 2*x.length+7)
    · simpa [hu, hy] using length_verifier_run O u.reverse x
    · simp only [List.length_reverse, hu]
      omega
  · rintro ⟨w, hw, hyes⟩
    have h := run_mono (length_verifier_run O w x)
      (show 4*w.length+2*x.length+7 ≤ 12*(x.length+1) by omega)
    rw [hyes] at h
    have hh : w.length = x.length ∧ O w.reverse = true := by
      simpa using (Option.some.inj h).symm
    exact ⟨w.reverse, by simpa using hh.1, hh.2⟩

def words : Nat → List BitString
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

theorem words_spec (n : Nat) (w : BitString) : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih => cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words, ih]

theorem words_length (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words, ih, Nat.pow_succ, Nat.mul_two]

theorem words_nodup (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, List.nodup_append]
    exact ⟨ih.map (fun _ _ h => (List.cons.inj h).2),
      ih.map (fun _ _ h => (List.cons.inj h).2), by
        intro w hw v hv
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
        obtain ⟨z, _, rfl⟩ := List.mem_map.mp hv
        simp⟩

theorem kernel_distinct {α : Type} {xs : List α} (h : xs.Nodup) : Becoming.Distinct xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨(List.nodup_cons.mp h).1, ih (List.nodup_cons.mp h).2⟩

theorem unqueried_word (n : Nat) (qs : List BitString) (small : qs.length < 2^n) :
    ∃ w : BitString, w.length = n ∧ w ∉ qs := by
  classical
  by_contra! cover
  exact Becoming.Kernel.FiniteCounting.no_injective_into_shorter_list
    (kernel_distinct (words_nodup n)) id
    (fun x hx => cover x ((words_spec n x).mp hx))
    (fun _ _ _ _ h => h) (by simpa [words_length] using small)

theorem exists_sparse_length (c k cutoff : Nat) :
    ∃ n, cutoff < n ∧ poly c k n < 2^n := by
  let a := cutoff+c+k+1
  let m := 2*a+4
  have ha : a ≤ 2^a := Nat.le_of_lt Nat.lt_two_pow_self
  have hm : m+1 ≤ 8*2^a := by dsimp [m]; omega
  have hk : k ≤ 2^a := by dsimp [a] at *; omega
  have hc : c ≤ 2^a := by dsimp [a] at *; omega
  have hprod := Nat.mul_le_mul hm hk
  have hpow : 2^m = 16 * (2^a * 2^a) := by
    dsimp [m]
    rw [Nat.two_mul, Nat.pow_add, Nat.pow_add]
    omega
  have hp : 1 ≤ 2^a := Nat.two_pow_pos a
  have hh := Nat.mul_le_mul_left (2^a) hp
  simp only [Nat.mul_one] at hh
  have expBound : c+(m+1)*k < 2^m := by
    rw [hpow]
    rw [Nat.mul_assoc] at hprod
    omega
  refine ⟨2^m, ?_, ?_⟩
  · have : m < 2^m := Nat.lt_two_pow_self
    dsimp [m,a] at *
    omega
  · have hn : 2^m + 1 ≤ 2^(m+1) := by
      rw [Nat.pow_succ 2 m]
      have := Nat.two_pow_pos m
      omega
    calc poly c k (2^m) ≤ 2^c * (2^(m+1))^k :=
           Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hn k)
         _ = 2^(c+(m+1)*k) := by rw [Nat.pow_add 2 c, Nat.pow_mul]
         _ < 2^(2^m) := Nat.pow_lt_pow_right (by decide) expBound

abbrev Candidate := Machine × Nat × Nat

def candidate (i : Nat) : Candidate := (Encodable.decode (α := Candidate) i).getD ([],0,0)

theorem candidate_encode (p : Candidate) : candidate (Encodable.encode p) = p := by
  simp [candidate, Encodable.encodek]

structure Stage where
  bound : Nat
  oracle : Oracle

def baseline (s : Stage) (q : BitString) := if q.length ≤ s.bound then s.oracle q else false

/-- Commit one additional length and the entire interval read by its computation. -/
structure Extension (s : Stage) (p : Candidate) where
  out : Stage
  grows : s.bound < out.bound
  keeps : ∀ q : BitString, q.length ≤ s.bound → out.oracle q = s.oracle q
  defeat : ∀ O : Oracle, (∀ q : BitString, q.length ≤ out.bound → O q = out.oracle q) →
    ∃ x : BitString, run O p.1 (poly p.2.1 p.2.2 x.length) x ≠ some (lengthLanguage O x)

theorem stage_extension (s : Stage) (p : Candidate) : Nonempty (Extension s p) := by
  classical
  obtain ⟨n, hn, hshort⟩ := exists_sparse_length p.2.1 p.2.2 s.bound
  let x := List.replicate n false
  let t := poly p.2.1 p.2.2 n
  let R := baseline s
  let qs := queries R p.1 t x
  have hx : x.length = n := List.length_replicate
  obtain ⟨w, hw, fresh⟩ := unqueried_word n qs
    (Nat.lt_of_le_of_lt (queries_length_le_steps R p.1 t x) hshort)
  let r := run R p.1 t x
  let flip := decide (r ≠ some true)
  let U : Oracle := fun q => if q = w then flip else R q
  refine ⟨⟨⟨n+t, U⟩, by dsimp; omega, ?_, ?_⟩⟩
  · intro q hq
    have ne : q ≠ w := by rintro rfl; omega
    simp [U, ne, R, baseline, hq]
  · intro O agree
    have replay : run R p.1 t x = run O p.1 t x := by
      apply run_oracle_ext
      intro q hq
      have len := query_word_length_le R p.1 t x q hq
      have same := agree q (by simpa only [hx] using len)
      have ne : q ≠ w := by rintro rfl; exact fresh hq
      simpa [U, ne] using same.symm
    have slice (q : BitString) (eqn : q.length = n) :
        O q = (if q = w then flip else false) := by
      have := agree q (by dsimp; omega)
      simpa [U, R, baseline, eqn, Nat.not_le.mpr hn] using this
    have lang : lengthLanguage O x = flip := by
      apply Bool.eq_iff_iff.mpr
      simp only [lengthLanguage, decide_eq_true_eq, hx]
      constructor
      · rintro ⟨q, hq, yes⟩
        rw [slice q hq] at yes
        split at yes <;> simp_all
      · intro yes
        exact ⟨w, hw, by simpa [yes] using slice w hw⟩
    refine ⟨x, ?_⟩
    rw [hx, ← replay, lang]
    change r ≠ some (decide (r ≠ some true))
    cases r with
    | none => decide
    | some b => cases b <;> decide

noncomputable def extend (s : Stage) (p : Candidate) : Extension s p :=
  Classical.choice (stage_extension s p)

noncomputable def stage : Nat → Stage
  | 0 => ⟨0, emptyOracle⟩
  | i+1 => (extend (stage i) (candidate i)).out

theorem stage_grows (i : Nat) : (stage i).bound < (stage (i+1)).bound :=
  (extend (stage i) (candidate i)).grows

theorem stage_keeps (i j : Nat) (hij : i ≤ j) (q : BitString) (hq : q.length ≤ (stage i).bound) :
    (stage j).oracle q = (stage i).oracle q := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    have mono : (stage i).bound ≤ (stage j).bound :=
      (monotone_nat_of_le_succ (fun k => Nat.le_of_lt (stage_grows k))) hij
    exact ((extend (stage j) (candidate j)).keeps q (Nat.le_trans hq mono)).trans ih

noncomputable def separatingOracle (q : BitString) := (stage q.length).oracle q

theorem separatingOracle_agrees (i : Nat) (q : BitString) (hq : q.length ≤ (stage i).bound) :
    separatingOracle q = (stage i).oracle q := by
  rcases Nat.le_total i q.length with h | h
  · exact stage_keeps i q.length h q hq
  · have grows (n : Nat) : n ≤ (stage n).bound := by
      induction n with
      | zero => omega
      | succ n ih => have := stage_grows n; omega
    exact (stage_keeps q.length i h q (grows _)).symm

theorem bgs_oracle_separation :
    ∃ B : Oracle, ∃ L, InNP B L ∧ ¬ InP B L := by
  refine ⟨separatingOracle, lengthLanguage separatingOracle, lengthLanguage_inNP _, ?_⟩
  rintro ⟨M, c, k, h⟩
  let i := Encodable.encode ((M,c,k) : Candidate)
  obtain ⟨x, bad⟩ := (extend (stage i) (candidate i)).defeat separatingOracle
    (separatingOracle_agrees (i+1))
  rw [show candidate i = (M,c,k) from candidate_encode _] at bad
  exact bad (h x)

def unframe : BitString → Option (BitString × BitString)
  | false :: rest => some ([], rest)
  | true :: b :: rest => (unframe rest).map fun (w,x) => (b :: w, x)
  | _ => none

theorem unframe_frame (w tail : BitString) : unframe (frame w tail) = some (w,tail) := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [frame, unframe, ih]

def haltingQuery (M : Machine) (x : BitString) (t : Nat) :=
  frame M (frame x.reverse (List.replicate t true))

/-- Standalone execution. The port has its negative continuation wired locally. -/
def closedExecute : Nat → State → Option Bool
  | 0, _ => none
  | t+1, s => match step s with
    | .halt b => some b
    | .next u | .write _ u => closedExecute t u
    | .ask _ n => closedExecute t n

theorem closedExecute_spec (t : Nat) (s : State) (q : BitString) :
    closedExecute t s = (execute emptyOracle t s q).result := by
  induction t generalizing s q with
  | zero => rfl
  | succ t ih =>
    cases h : step s <;> simp only [closedExecute, execute, h, emptyOracle, Bool.false_eq_true,
      if_false] <;> first | rfl | exact ih _ _

/-- Bounded acceptance of closed code. Malformed queries receive a negative answer. -/
def expHaltingOracle (z : BitString) : Bool := Id.run do
  let some (M, rest) := unframe z | return false
  let some (x, unary) := unframe rest | return false
  if !unary.all id then return false
  return closedExecute (2^unary.length + 2*M.length+3)
    (initial univMachine (universalInput M x.reverse)) == some true

theorem expHaltingOracle_spec (M : Machine) (x : BitString) (t : Nat) :
    expHaltingOracle (haltingQuery M x t) = true ↔ run emptyOracle M (2^t) x = some true := by
  have h := congrArg Trace.result (universal_simulation emptyOracle M x (2^t))
  change run emptyOracle univMachine _ _ = run emptyOracle M _ _ at h
  simp [expHaltingOracle, haltingQuery, unframe_frame, fun t s => closedExecute_spec t s []]
  change (run emptyOracle univMachine _ _ = some true) ↔ _
  rw [h]

def clockCode (M : Machine) (c k : Nat) :=
  frame (List.replicate c true) (frame (List.replicate k true) M)

def clockedReading (z x : BitString) : Bool := Id.run do
  let some (a, rest) := unframe z | return false
  let some (b, M) := unframe rest | return false
  return (run emptyOracle M (poly a.length b.length x.length) x).getD false

theorem clockCode_reads (M : Machine) (c k : Nat) (x : BitString) :
    clockedReading (clockCode M c k) x = (run emptyOracle M (poly c k x.length) x).getD false := by
  simp [clockCode, clockedReading, unframe_frame]

def diagonalLanguage : BitString → Bool := Becoming.Kernel.Diagonal.gap Bool.not clockedReading

theorem diagonalLanguage_not_inP : ¬ InP emptyOracle diagonalLanguage := by
  rintro ⟨M,c,k,h⟩
  apply Becoming.Kernel.Diagonal.gap_unsaid (same := Eq) (f := Bool.not)
    (fun b => by cases b <;> decide) clockedReading
  exact ⟨clockCode M c k, fun x => by rw [clockCode_reads, h]; rfl⟩

theorem inP_imp_inEXP (O : Oracle) (L : BitString → Bool) (h : InP O L) : InEXP O L := by
  obtain ⟨M,c,k,h⟩ := h
  exact ⟨M,c,k,fun x => run_mono (h x) (Nat.le_of_lt Nat.lt_two_pow_self)⟩

def OracleEquality (O : Oracle) : Prop := ∀ L, InNP O L ↔ InP O L

theorem relativization_cannot_entail_equality {Law : Unit → Oracle → Prop}
    (ind : Becoming.Kernel.Modal.ParamIndep Law) {O : Oracle} (holds : Law () O) :
    ¬ ∀ d A, Law d A → OracleEquality A := by
  obtain ⟨B,L,np,p⟩ := bgs_oracle_separation
  exact Becoming.Kernel.Modal.ParamIndep.cannot_entail ind holds
    (v₀ := B) (fun eqv => p ((eqv L).mp np))

/-- An oracle-free prefix of a trace. Costs compose by addition. -/
def Walk (t : Nat) (s : State) (q : BitString) (u : State) (r : BitString) : Prop :=
  ∀ O d, execute O (d+t) s q = execute O d u r

theorem walk_next {t s q u v r} (hs : step s = .next u) (h : Walk t u q v r) :
    Walk (t+1) s q v r := by
  intro O d
  simp only [execute, hs]
  exact h O d

theorem walk_write {t s q u v r b} (hs : step s = .write b u) (h : Walk t u (b::q) v r) :
    Walk (t+1) s q v r := by
  intro O d
  simp only [execute, hs]
  exact h O d

theorem walk_join {t h s q u r v w} (one : Walk t s q u r) (two : Walk h u r v w) :
    Walk (t+h) s q v w := by
  intro O d
  rw [show d+(t+h) = (d+h)+t by omega, one O (d+h), two O d]

def unary (n : Nat) := List.replicate n true ++ [false]

def padProgram (tag : BitString) (c k : Nat) : Machine :=
  false :: (unary 17 ++ unary c ++ unary k ++ tag.reverse)

def padCfg (p : PadMode) (code x aux : BitString) : State :=
  {mode := .pad p, code := code, past := false :: List.replicate 17 true, input := x, a := aux}

theorem pad_boot (x tag : BitString) (c k : Nat) :
    Walk 20 (initial (padProgram tag c k) x) []
      (padCfg (.coefficient 0) (unary c ++ unary k ++ tag.reverse) x []) [] := by
  intro O d
  simp only [padProgram, List.append_assoc]
  rfl

theorem pad_coefficient (x rest : BitString) (c v : Nat) :
    Walk (c+1) (padCfg (.coefficient v) (unary c ++ rest) x []) []
      (padCfg (.power (v+c)) rest x []) [] := by
  induction c generalizing v with
  | zero => intro O d; rfl
  | succ c ih =>
    rw [show v+(c+1) = (v+1)+c by omega]
    exact walk_next rfl (ih (v+1))

theorem pad_backward (code x aux : BitString) (left made : Nat) :
    Walk (aux.length+1) (padCfg (.backward left made) code x aux) []
      (padCfg (.multiply left made) code (aux.reverse ++ x) []) [] := by
  induction aux generalizing x with
  | nil => intro O d; rfl
  | cons b bs ih =>
    simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact walk_next rfl (ih (b::x))

theorem pad_forward (code x aux : BitString) (left made : Nat) :
    Walk (2*x.length+1) (padCfg (.forward left made) code x aux) []
      (padCfg (.backward left (made+x.length)) code [] (x.reverse ++ aux)) [] := by
  induction x generalizing aux made with
  | nil => intro O d; rfl
  | cons b bs ih =>
    simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [show 2*(bs.length+1)+1 = (2*bs.length+1)+2 by omega,
      show made+(bs.length+1) = (made+1)+bs.length by omega]
    exact walk_next rfl (walk_next rfl (ih (b::aux) (made+1)))

theorem pad_multiply (code x : BitString) (left made : Nat) :
    Walk (left*(3*x.length+4)+1) (padCfg (.multiply left made) code x []) []
      (padCfg (.power (made + left*(x.length+1))) code x []) [] := by
  induction left generalizing made with
  | zero => simp only [Nat.zero_mul, Nat.add_zero]; intro O d; rfl
  | succ l ih =>
    have forward := pad_forward code x [] l (made+1)
    simp only [List.append_nil] at forward
    have back := pad_backward code [] x.reverse l (made+1+x.length)
    simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at back
    have h := walk_join forward (walk_join back (ih (made+1+x.length)))
    rw [Nat.succ_mul l (3*x.length+4), Nat.succ_mul l (x.length+1),
      show made+(l*(x.length+1)+(x.length+1)) = made+1+x.length+l*(x.length+1) by omega]
    convert walk_next (s := padCfg (.multiply (l+1) made) code x []) rfl
      (walk_next (s := padCfg (.unit l made) code x []) rfl h) using 1
    omega

/-- Cost from the exponent field to completion of all unary multiplications. -/
def powerCost (n : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | k+1, v => v*(3*n+4)+2 + powerCost n k (v*(n+1))

theorem pad_power (code x : BitString) (k v : Nat) :
    Walk (powerCost x.length k v) (padCfg (.power v) (unary k ++ code) x []) []
      (padCfg (.ones (v*(x.length+1)^k)) code x []) [] := by
  induction k generalizing v with
  | zero => simp only [Nat.pow_zero, Nat.mul_one]; intro O d; rfl
  | succ k ih =>
    have mul := pad_multiply (unary k ++ code) x v 0
    simp only [Nat.zero_add] at mul
    have h := walk_join mul (ih (v*(x.length+1)))
    rw [Nat.pow_succ, Nat.mul_comm ((x.length+1)^k) (x.length+1), ← Nat.mul_assoc]
    simp only [powerCost]
    rw [show v*(3*x.length+4)+2+powerCost x.length k (v*(x.length+1)) =
        (v*(3*x.length+4)+1+powerCost x.length k (v*(x.length+1)))+1 by omega]
    exact walk_next rfl h

theorem pad_ones (code x q : BitString) (v : Nat) :
    Walk (v+1) (padCfg (.ones v) code x []) q
      (padCfg .inputBit code x []) (false :: (List.replicate v true ++ q)) := by
  induction v generalizing q with
  | zero => intro O d; rfl
  | succ v ih =>
    rw [List.replicate_add, List.append_assoc]
    exact walk_write rfl (ih (true::q))

def literalBits : BitString → BitString
  | [] => []
  | b::w => true :: b :: literalBits w

theorem literal_append (w u : BitString) : literalBits (w++u) = literalBits w ++ literalBits u := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [literalBits, ih]

theorem frame_eq_literals (w x : BitString) : frame w x = literalBits w ++ false :: x := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [frame, literalBits, ih]

theorem pad_input (code x q : BitString) :
    Walk (3*x.length+1) (padCfg .inputBit code x []) q
      (padCfg .codeBit code [] []) (false :: (literalBits x.reverse ++ q)) := by
  induction x generalizing q with
  | nil => intro O d; rfl
  | cons b x ih =>
    simp only [List.length_cons, List.reverse_cons, literal_append, List.append_assoc]
    rw [show 3*(x.length+1)+1 = (3*x.length+1)+3 by omega]
    exact walk_next rfl (walk_write rfl (walk_write rfl (ih (true::b::q))))

theorem pad_tag (code q : BitString) :
    Walk (3*code.length) (padCfg .codeBit code [] []) q
      (padCfg .codeBit [] [] []) (literalBits code.reverse ++ q) := by
  induction code generalizing q with
  | nil => intro O d; rfl
  | cons b code ih =>
    simp only [List.length_cons, List.reverse_cons, literal_append, List.append_assoc]
    rw [show 3*(code.length+1) = 3*code.length+3 by omega]
    exact walk_next rfl (walk_write rfl (walk_write rfl (ih (true::b::q))))

def padTime (tag : BitString) (c k n : Nat) :=
  20 + (c+1) + powerCost n k c + (poly c k n+1) + (3*n+1) + 3*tag.length + 2

theorem padProgram_run (O : Oracle) (tag x : BitString) (c k : Nat) :
    run O (padProgram tag c k) (padTime tag c k x.length) x =
      some (O (haltingQuery tag x (poly c k x.length))) := by
  have init := pad_boot x tag c k
  have coef := pad_coefficient x (unary k ++ tag.reverse) c 0
  simp only [Nat.zero_add, List.append_assoc] at init coef
  have power := pad_power tag.reverse x k c
  have ones := pad_ones tag.reverse x [] (poly c k x.length)
  simp only [List.append_nil] at ones
  have inp := pad_input tag.reverse x (false :: List.replicate (poly c k x.length) true)
  have hdr := pad_tag tag.reverse (false :: (literalBits x.reverse ++ false ::
    List.replicate (poly c k x.length) true))
  simp only [List.length_reverse, List.reverse_reverse] at hdr
  have move := walk_join (walk_join (walk_join (walk_join (walk_join init coef) power) ones) inp) hdr
  have done := move O 2
  rw [Nat.add_comm 2] at done
  unfold run padTime
  rw [done]
  simp only [haltingQuery, frame_eq_literals]
  cases h : O (literalBits tag ++ false :: (literalBits x.reverse ++
    false :: List.replicate (poly c k x.length) true)) <;> simp [execute, step, padCfg, paddingStep, h]

def PolyBound (f : Nat → Nat) : Prop := ∃ c k, ∀ n, f n ≤ poly c k n

theorem polyBound_const (a : Nat) : PolyBound (fun _ => a) := ⟨a,0,by simp [poly]⟩

theorem polyBound_id : PolyBound id := ⟨1,1,by simp [poly]⟩

theorem polyBound_add {f g} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n + g n) := by
  obtain ⟨a,i,ha⟩ := hf
  obtain ⟨b,j,hb⟩ := hg
  refine ⟨a+b, i+j, fun n => ?_⟩
  have hi := Nat.pow_le_pow_right (n := n+1) (by omega) (show i ≤ i+j by omega)
  have hj := Nat.pow_le_pow_right (n := n+1) (by omega) (show j ≤ i+j by omega)
  exact (Nat.add_le_add (ha n) (hb n)).trans (by
    unfold poly
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left a hi) (Nat.mul_le_mul_left b hj))

theorem polyBound_mul {f g} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n * g n) := by
  obtain ⟨a,i,ha⟩ := hf
  obtain ⟨b,j,hb⟩ := hg
  refine ⟨a*b,i+j,fun n => (Nat.mul_le_mul (ha n) (hb n)).trans ?_⟩
  simp [poly, Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm]

theorem powerCost_polyBound (k : Nat) (f : Nat → Nat) (hf : PolyBound f) :
    PolyBound (fun n => powerCost n k (f n)) := by
  induction k generalizing f with
  | zero => exact polyBound_const 1
  | succ k ih =>
    apply polyBound_add
    · exact polyBound_add (polyBound_mul hf (polyBound_add
        (polyBound_mul (polyBound_const 3) polyBound_id) (polyBound_const 4))) (polyBound_const 2)
    · exact ih _ (polyBound_mul hf (polyBound_add polyBound_id (polyBound_const 1)))

theorem padTime_polyBound (tag : BitString) (c k : Nat) : PolyBound (padTime tag c k) := by
  have p : PolyBound (poly c k) := ⟨c,k,fun _ => Nat.le_refl _⟩
  unfold padTime
  repeat first | apply polyBound_add | exact polyBound_const _ | exact p
               | exact powerCost_polyBound _ _ (polyBound_const _)
               | exact polyBound_mul (polyBound_const 3) polyBound_id

theorem padded_query_inP (O : Oracle) (tag : BitString) (c k : Nat) :
    InP O (fun x => O (haltingQuery tag x (poly c k x.length))) := by
  obtain ⟨a,b,h⟩ := padTime_polyBound tag c k
  exact ⟨padProgram tag c k,a,b,fun x => run_mono (padProgram_run O tag x c k) (h _)⟩

theorem inEXP_imp_inP_expHaltingOracle (L : BitString → Bool) (h : InEXP emptyOracle L) :
    InP expHaltingOracle L := by
  obtain ⟨M,c,k,hm⟩ := h
  have eqv (x : BitString) : expHaltingOracle (haltingQuery M x (poly c k x.length)) = L x := by
    apply Bool.eq_iff_iff.mpr
    rw [expHaltingOracle_spec, hm x, Option.some.injEq]
  simpa only [eqv] using padded_query_inP expHaltingOracle M c k

def candidatesUpTo (n : Nat) : List BitString := (List.range (n+1)).flatMap words

theorem candidatesUpTo_spec (w : BitString) (n : Nat) : w ∈ candidatesUpTo n ↔ w.length ≤ n := by
  simp only [candidatesUpTo, List.mem_flatMap, List.mem_range, words_spec]
  constructor
  · rintro ⟨i,hi,rfl⟩
    omega
  · intro h
    exact ⟨w.length, by omega, rfl⟩

def verifierSearch (O : Oracle) (V : Machine) (t d : Nat) (x : BitString) :=
  (candidatesUpTo d).any fun w => run O V t (pairBits x w) == some true

theorem verifierSearch_spec (O : Oracle) (V : Machine) (t d : Nat) (x : BitString) :
    verifierSearch O V t d x = true ↔ ∃ w : BitString, w.length ≤ d ∧
      run O V t (pairBits x w) = some true := by
  simp [verifierSearch, candidatesUpTo_spec]

def verifierTag (V : Machine) (c k d m : Nat) : BitString :=
  frame (List.replicate c true) (frame (List.replicate k true)
    (frame (List.replicate d true) (frame (List.replicate m true) V)))

def evaluateRequest (O : Oracle) (z : BitString) : Bool := Id.run do
  let some (tag,rest) := unframe z | return false
  let some (back,_) := unframe rest | return false
  let some (a,r₁) := unframe tag | return false
  let some (b,r₂) := unframe r₁ | return false
  let some (d,r₃) := unframe r₂ | return false
  let some (e,V) := unframe r₃ | return false
  return verifierSearch O V (poly a.length b.length back.length)
    (poly d.length e.length back.length) back.reverse

/-- The auxiliary recursive oracle answers padded verifier requests using
its own answers on strictly shorter words. -/
def recursiveOracle (z : BitString) : Bool :=
  evaluateRequest (fun q => if q.length < z.length then recursiveOracle q else false) z
termination_by z.length

theorem frame_length (x tail : BitString) : (frame x tail).length = 2*x.length+1+tail.length := by
  induction x with
  | nil => simp [frame]; omega
  | cons b x ih => simp [frame, ih]; omega

theorem recursiveOracle_request (V : Machine) (c k d m : Nat) (x : BitString) :
    recursiveOracle (haltingQuery (verifierTag V c k d m) x (poly c k x.length)) =
      verifierSearch recursiveOracle V (poly c k x.length) (poly d m x.length) x := by
  let z := haltingQuery (verifierTag V c k d m) x (poly c k x.length)
  let small : Oracle := fun q => if q.length < z.length then recursiveOracle q else false
  change recursiveOracle z = _
  rw [recursiveOracle]
  change evaluateRequest small z = _
  simp only [z, evaluateRequest, haltingQuery, unframe_frame, verifierTag,
    List.reverse_reverse, List.length_reverse, List.length_replicate, Id.run, pure]
  have replay (w : BitString) : run recursiveOracle V (poly c k x.length) (pairBits x w) =
      run small V (poly c k x.length) (pairBits x w) := by
    apply run_oracle_ext
    intro q hq
    have bound := (trace_bounds recursiveOracle (poly c k x.length) (initial V (pairBits x w)) []).2 q hq
    have short : q.length < z.length := by
      simp only [List.length_nil, Nat.zero_add] at bound
      simp only [z, haltingQuery, frame_length, List.length_reverse, List.length_replicate]
      omega
    simp [small, short]
  simp only [verifierSearch, ← replay]

theorem recursiveOracle_collapse (L : BitString → Bool) :
    InNP recursiveOracle L ↔ InP recursiveOracle L := by
  refine ⟨?_, inP_imp_inNP _ _⟩
  rintro ⟨V,c,k,d,m,h⟩
  have eqv (x : BitString) :
      recursiveOracle (haltingQuery (verifierTag V c k d m) x (poly c k x.length)) = L x := by
    apply Bool.eq_iff_iff.mpr
    rw [recursiveOracle_request, verifierSearch_spec, h x]
  simpa only [eqv] using padded_query_inP recursiveOracle (verifierTag V c k d m) c k

theorem bgs_oracle_collapse : ∃ A : Oracle, ∀ L, InNP A L ↔ InP A L :=
  ⟨recursiveOracle, recursiveOracle_collapse⟩

theorem relativization_firewall_cannot_settle_P_vs_NP {Law : Unit → Oracle → Prop}
    (ind : Becoming.Kernel.Modal.ParamIndep Law) {O : Oracle} (holds : Law () O) :
    (¬ ∀ d A, Law d A → OracleEquality A) ∧ (¬ ∀ d A, Law d A → ¬ OracleEquality A) := by
  refine ⟨relativization_cannot_entail_equality ind holds, ?_⟩
  exact Becoming.Kernel.Modal.ParamIndep.cannot_entail ind holds
    (v₀ := recursiveOracle) (fun h => h recursiveOracle_collapse)

/-! ## Compiling finite two-stack control tables

The source machine has an input stack, two work stacks, and the oracle port.
Each row specifies one elementary operation and its successors. A successful
source run gives a successful run of the binary image by fetching each opcode and walking to its destination row.
-/

structure Instruction where
  op : Fin 17
  yes : Nat
  no : Nat

def rowBits (r : Instruction) := unary r.op.val ++ unary r.yes ++ unary r.no
def tableBits (rs : List Instruction) := rs.flatMap rowBits

def headAt (s : State) (m : Mode) (past code : BitString) : State :=
  {s with mode := m, past := past, code := code}

theorem read_ones (s : State) (past rest q : BitString) (m : Nat → Mode) (i n : Nat)
    (read : ∀ j, i ≤ j → j < i+n → ∀ h tail, step (headAt s (m j) h (true::tail)) =
      .next (headAt s (m (j+1)) (true::h) tail)) :
    Walk n (headAt s (m i) past (List.replicate n true ++ rest)) q
      (headAt s (m (i+n)) (List.replicate n true ++ past) rest) q := by
  induction n generalizing past i with
  | zero => intro O d; rfl
  | succ n ih =>
    have h := ih (true::past) (i+1) (fun j hj hlt => read j (by omega) (by omega))
    rw [show i+(n+1) = i+1+n by omega, List.replicate_succ (n := n)]
    have endpast : true :: (List.replicate n true ++ past) =
        List.replicate n true ++ true::past := by
      rw [← List.cons_append, ← List.replicate_succ, List.replicate_add, List.append_assoc]
      rfl
    exact walk_next (read i (by omega) (by omega) _ _) (by simpa only [List.cons_append,
      endpast] using h)

theorem read_field (s : State) (past rest q : BitString) (m : Nat → Mode) (doneMode : Mode)
    (n : Nat)
    (ones : ∀ j, j < n → ∀ h tail, step (headAt s (m j) h (true::tail)) =
      .next (headAt s (m (j+1)) (true::h) tail))
    (zero : ∀ h tail, step (headAt s (m n) h (false::tail)) =
      .next (headAt s doneMode (false::h) tail)) :
    Walk (n+1) (headAt s (m 0) past (unary n ++ rest)) q
      (headAt s doneMode ((unary n).reverse ++ past) rest) q := by
  have rd := read_ones s past (false::rest) q m 0 n
    (fun j _ h => ones j (by omega))
  simp only [Nat.zero_add] at rd
  have stop : Walk 1 (headAt s (m n) (List.replicate n true ++ past) (false::rest)) q
      (headAt s doneMode (false::(List.replicate n true ++ past)) rest) q :=
    walk_next (zero _ _) (fun _ _ => rfl)
  simpa [unary, List.append_assoc] using walk_join rd stop

theorem rewind_walk (s : State) (past code q : BitString) (n : Nat) :
    Walk (past.length+1) (headAt s (.rewind n) past code) q
      (headAt s (.seek n 0) [] (past.reverse ++ code)) q := by
  induction past generalizing code with
  | nil => intro O d; rfl
  | cons b bs ih =>
    simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact walk_next rfl (ih (b::code))

theorem skip_row (s : State) (r : Instruction) (past code q : BitString) (n : Nat) :
    Walk (rowBits r).length (headAt s (.seek (n+1) 0) past (rowBits r ++ code)) q
      (headAt s (.seek n 0) ((rowBits r).reverse ++ past) code) q := by
  have scan (k v : Nat) (head tail : BitString) (last : Mode)
      (endBit : (if k = 2 then Mode.seek n 0 else .seek (n+1) (k+1)) = last) :=
    read_field s head tail q (fun _ => .seek (n+1) k) last v
      (fun _ _ _ _ => rfl) (fun _ _ => by simp [step, headAt, takeCode, endBit])
  have h₁ := scan 0 r.op.val past (unary r.yes ++ unary r.no ++ code) _ rfl
  have h₂ := scan 1 r.yes ((unary r.op.val).reverse ++ past) (unary r.no ++ code) _ rfl
  have h₃ := scan 2 r.no ((unary r.yes).reverse ++ (unary r.op.val).reverse ++ past) code _ rfl
  simp only [List.append_assoc] at h₁ h₂ h₃
  have h := walk_join (walk_join h₁ h₂) h₃
  simpa [rowBits, unary, List.append_assoc, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

theorem seek_rows (s : State) (pre : List Instruction) (past code q : BitString) :
    Walk ((tableBits pre).length+1)
      (headAt s (.seek pre.length 0) past (tableBits pre ++ code)) q
      (headAt s (.opcode 0) ((tableBits pre).reverse ++ past) code) q := by
  induction pre generalizing past with
  | nil => intro O d; rfl
  | cons r rs ih =>
    have first := skip_row s r past (tableBits rs ++ code) q rs.length
    have second := ih ((rowBits r).reverse ++ past)
    simpa [tableBits, List.append_assoc, Nat.add_assoc] using walk_join first second

theorem fetch_row (s : State) (pre : List Instruction) (r : Instruction)
    (rest : List Instruction) (q : BitString) :
    Walk (r.op.val+1) (headAt s (.opcode 0) (tableBits pre).reverse
      (rowBits r ++ tableBits rest)) q
      (headAt s (.operand r.op.val) ((unary r.op.val).reverse ++ (tableBits pre).reverse)
        (unary r.yes ++ unary r.no ++ tableBits rest)) q := by
  have h := read_field s (tableBits pre).reverse (unary r.yes ++ unary r.no ++ tableBits rest)
    q Mode.opcode (.operand r.op.val) r.op.val
    (fun j hj h tail => by
      have hmin : min 19 (j+1) = j+1 := Nat.min_eq_right (by have := r.op.isLt; omega)
      simp [headAt, step, takeCode, hmin])
    (fun _ _ => rfl)
  simpa [rowBits, List.append_assoc] using h

def position (rs : List Instruction) (i : Nat) (v : Store) : State :=
  {toStore := v, mode := .opcode 0, past := (tableBits (rs.take i)).reverse,
   code := tableBits (rs.drop i)}

def operandAt (pre : List Instruction) (r : Instruction) (rest : List Instruction)
    (v : Store) (m : Mode) : State :=
  {toStore := v, mode := m, past := (unary r.op.val).reverse ++ (tableBits pre).reverse,
   code := unary r.yes ++ unary r.no ++ tableBits rest}

theorem position_fetch (pre : List Instruction) (r : Instruction) (rest : List Instruction)
    (v : Store) (q : BitString) :
    Walk (r.op.val+1) (position (pre ++ r::rest) pre.length v) q
      (operandAt pre r rest v (.operand r.op.val)) q := by
  simpa [position, tableBits, operandAt, headAt] using
    fetch_row ({toStore := v} : State) pre r rest q

theorem rewind_to_position_cost (rs : List Instruction) (i : Nat) (v : Store) (q past code : BitString)
    (hi : i ≤ rs.length) (whole : past.reverse ++ code = tableBits rs) :
    Walk (past.length+1+(tableBits (rs.take i)).length+1)
      (headAt {toStore := v} (.rewind i) past code) q (position rs i v) q := by
  have first := rewind_walk ({toStore := v} : State) past code q i
  have second := seek_rows ({toStore := v} : State) (rs.take i) [] (tableBits (rs.drop i)) q
  have allBits : tableBits (rs.take i) ++ tableBits (rs.drop i) = tableBits rs := by
    unfold tableBits
    rw [← List.flatMap_append, List.take_append_drop]
  rw [whole] at first
  simp only [List.length_take, Nat.min_eq_left hi, List.append_nil, allBits] at second
  simpa only [Nat.add_assoc] using walk_join first second

theorem rewind_to_position (rs : List Instruction) (i : Nat) (v : Store) (q past code : BitString)
    (hi : i ≤ rs.length) (whole : past.reverse ++ code = tableBits rs) :
    ∃ t, Walk t (headAt {toStore := v} (.rewind i) past code) q (position rs i v) q :=
  ⟨_, rewind_to_position_cost rs i v q past code hi whole⟩

theorem dispatch_row_bounded (pre : List Instruction) (r : Instruction) (rest : List Instruction)
    (v : Store) (q : BitString) (b : Bool)
    (inside : (if b then r.yes else r.no) ≤ (pre ++ r::rest).length) :
    ∃ t ≤ 3*(tableBits (pre ++ r::rest)).length+2, Walk t (operandAt pre r rest v (dest b)) q
      (position (pre ++ r::rest) (if b then r.yes else r.no) v) q := by
  let h := (unary r.op.val).reverse ++ (tableBits pre).reverse
  let s : State := {toStore := v}
  have addr (n : Nat) (past tail : BitString) :=
    read_field s past tail q Mode.address (.rewind n) n (fun _ _ _ _ => rfl) (fun _ _ => rfl)
  have prefixBound (i : Nat) : (tableBits ((pre ++ r::rest).take i)).length ≤
      (tableBits (pre ++ r::rest)).length := by
    let rs := pre ++ r::rest
    have full : tableBits (rs.take i) ++ tableBits (rs.drop i) = tableBits rs := by
      unfold tableBits
      rw [← List.flatMap_append, List.take_append_drop]
    change (tableBits (rs.take i)).length ≤ (tableBits rs).length
    rw [← full]; simp
  cases b with
  | true =>
    have read := addr r.yes h (unary r.no ++ tableBits rest)
    have seek := rewind_to_position_cost (pre ++ r::rest) r.yes v q
      ((unary r.yes).reverse ++ h) (unary r.no ++ tableBits rest) inside
      (by simp [h, tableBits, rowBits, List.append_assoc])
    refine ⟨_, ?_, walk_join (by simpa [operandAt, headAt, h, s, List.append_assoc] using read) seek⟩
    have hb := prefixBound r.yes
    simp [h, tableBits, rowBits, unary] at hb ⊢
    omega
  | false =>
    have skipped := read_field s h (unary r.no ++ tableBits rest) q (fun _ => .omit)
      (.address 0) r.yes (fun _ _ _ _ => rfl) (fun _ _ => rfl)
    have read := addr r.no ((unary r.yes).reverse ++ h) (tableBits rest)
    have seek := rewind_to_position_cost (pre ++ r::rest) r.no v q
      ((unary r.no).reverse ++ ((unary r.yes).reverse ++ h)) (tableBits rest) inside
      (by simp [h, tableBits, rowBits, List.append_assoc])
    refine ⟨_, ?_, walk_join (by simpa [operandAt, headAt, h, s, List.append_assoc] using skipped)
      (walk_join read seek)⟩
    have hb := prefixBound r.no
    simp [h, tableBits, rowBits, unary] at hb ⊢
    omega

theorem dispatch_row (pre : List Instruction) (r : Instruction) (rest : List Instruction)
    (v : Store) (q : BitString) (b : Bool)
    (inside : (if b then r.yes else r.no) ≤ (pre ++ r::rest).length) :
    ∃ t, Walk t (operandAt pre r rest v (dest b)) q
      (position (pre ++ r::rest) (if b then r.yes else r.no) v) q := by
  obtain ⟨t, _, h⟩ := dispatch_row_bounded pre r rest v q b inside
  exact ⟨t,h⟩

/-- Big-step acceptance of the source control graph. An outgoing label is a
row number. Each constructor uses exactly one source instruction. -/
inductive TableRun (O : Oracle) (rows : List Instruction) : Nat → Store → BitString → Bool → Prop
  | stop {pre r rest v q b} (atRow : rows = pre ++ r :: rest) (op : basicOp r.op v = .halt b) :
      TableRun O rows pre.length v q b
  | branch {pre r rest v w q b result} (atRow : rows = pre ++ r :: rest)
      (op : basicOp r.op v = .branch b w)
      (tail : TableRun O rows (if b then r.yes else r.no) w q result) :
      TableRun O rows pre.length v q result
  | write {pre r rest v q b result} (atRow : rows = pre ++ r :: rest)
      (op : basicOp r.op v = .write b) (tail : TableRun O rows r.yes v (b::q) result) :
      TableRun O rows pre.length v q result
  | ask {pre r rest v q result} (atRow : rows = pre ++ r :: rest)
      (op : basicOp r.op v = .ask)
      (tail : TableRun O rows (if O q then r.yes else r.no) v [] result) :
      TableRun O rows pre.length v q result

theorem TableRun.inside {O rs i v q b} (h : TableRun O rs i v q b) : i ≤ rs.length := by
  cases h <;> subst rs <;> simp

theorem Walk.halts {O s q v r t b} (h : Walk t s q v r)
    (done : ∃ d, (execute O d v r).result = some b) :
    ∃ d, (execute O d s q).result = some b := by
  obtain ⟨d,hd⟩ := done
  exact ⟨d+t, (congrArg Trace.result (h O d)).trans hd⟩

theorem tableRun_compiles {O rs i v q b} (h : TableRun O rs i v q b) :
    ∃ d, (execute O d (position rs i v) q).result = some b := by
  induction h with
  | @stop pre r rest v q b atRow op =>
    subst rs
    apply (position_fetch pre r rest v q).halts
    exact ⟨1, by simp [execute, step, operandAt, operate, op,
      Nat.ne_of_lt r.op.isLt]⟩
  | @branch pre r rest v w q b result atRow op tail ih =>
    subst rs
    apply (position_fetch pre r rest v q).halts
    obtain ⟨_,read⟩ := dispatch_row pre r rest w q b tail.inside
    obtain ⟨d,hd⟩ := read.halts ih
    exact ⟨d+1, by simpa [execute, step, operandAt, operate, op, Nat.ne_of_lt r.op.isLt] using hd⟩
  | @write pre r rest v q b result atRow op tail ih =>
    subst rs
    apply (position_fetch pre r rest v q).halts
    obtain ⟨_,read⟩ := dispatch_row pre r rest v (b::q) true tail.inside
    obtain ⟨d,hd⟩ := read.halts ih
    exact ⟨d+1, by simpa [execute, step, operandAt, operate, op, Nat.ne_of_lt r.op.isLt] using hd⟩
  | @ask pre r rest v q result atRow op tail ih =>
    subst rs
    apply (position_fetch pre r rest v q).halts
    obtain ⟨_,read⟩ := dispatch_row pre r rest v [] (O q) tail.inside
    obtain ⟨d,hd⟩ := read.halts ih
    refine ⟨d+1, ?_⟩
    cases ans : O q <;> simpa [execute, step, operandAt, operate, op,
      Nat.ne_of_lt r.op.isLt, ans, dest] using hd

theorem assembled_program_runs (O : Oracle) (rows : List Instruction) (x : BitString) (b : Bool)
    (h : TableRun O rows 0 {input := x} [] b) :
    ∃ t, run O (false :: tableBits rows) t x = some b := by
  obtain ⟨d,hd⟩ := tableRun_compiles h
  exact ⟨d+1,hd⟩

theorem unframe_length {z w tail : BitString} (h : unframe z = some (w,tail)) :
    z.length = 2*w.length+1+tail.length := by
  induction z using unframe.induct generalizing w tail with
  | case1 rest => simp [unframe] at h; obtain ⟨rfl,rfl⟩ := h; simp; omega
  | case2 b rest ih =>
    cases hr : unframe rest with
    | none => simp [unframe, hr] at h
    | some pair =>
      obtain ⟨u,v⟩ := pair
      simp [unframe, hr] at h
      obtain ⟨rfl,rfl⟩ := h
      have prior := ih hr
      simp only [List.length_cons]
      omega
  | case3 => simp [unframe.eq_def] at h

/-- Unary clock parameters bound the amount of guest work at a diagonal input. -/
theorem diagonal_clock_bound {z a rest b M : BitString}
    (first : unframe z = some (a,rest)) (second : unframe rest = some (b,M)) :
    poly a.length b.length z.length ≤ 2^((z.length+1)^2) := by
  have f := unframe_length first
  have s := unframe_length second
  let n := z.length+1
  have ha : a.length ≤ 2^n := by
    have := Nat.lt_two_pow_self (n := n)
    dsimp [n] at *
    omega
  have hn : n ≤ 2^n := Nat.le_of_lt Nat.lt_two_pow_self
  have hb : b.length+1 ≤ n := by dsimp [n]; omega
  calc poly a.length b.length z.length ≤ 2^n * (2^n)^b.length :=
         Nat.mul_le_mul ha (Nat.pow_le_pow_left hn _)
       _ = 2^(n*(b.length+1)) := by
         rw [Nat.mul_succ n b.length, Nat.pow_add 2 (n*b.length), Nat.pow_mul, Nat.mul_comm]
       _ ≤ 2^(n^2) := Nat.pow_le_pow_right (by decide) (by
         simpa [Nat.pow_succ] using Nat.mul_le_mul_left n hb)

theorem candidatesUpTo_length (n : Nat) : (candidatesUpTo n).length + 1 = 2^(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [candidatesUpTo, List.range_succ (n := n+1), List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append, words_length]
    change (candidatesUpTo n).length + 2^(n+1) + 1 = 2^((n+1)+1)
    rw [Nat.pow_succ 2 (n+1)]
    omega

theorem trace_total_query_bits (O : Oracle) (t : Nat) (s : State) (q : BitString) :
    ((execute O t s q).log.map List.length).sum ≤ q.length+t := by
  induction t generalizing s q with
  | zero => simp [execute]
  | succ t ih =>
    cases h : step s with
    | halt b => simp [execute,h]
    | next u => exact (by simpa [execute,h] using Nat.le_succ_of_le (ih u q))
    | write b u =>
      have prior := ih u (b::q)
      simp only [List.length_cons] at prior
      simpa [execute, h, Nat.succ_add] using prior
    | ask y n =>
      have prior := ih (if O q then y else n) []
      simp only [List.length_nil, Nat.zero_add] at prior
      simp only [execute, h, List.map_cons, List.sum_cons]
      omega

theorem total_query_bits_le_steps (O : Oracle) (M : Machine) (t : Nat) (x : BitString) :
    ((queries O M t x).map List.length).sum ≤ t := by
  simpa [queries] using trace_total_query_bits O t (initial M x) []

def queryClock (n : Nat) := 2^n + 2*n + 3

theorem halting_query_clock_bound {z M rest back unaryBits : BitString}
    (outer : unframe z = some (M,rest)) (inner : unframe rest = some (back,unaryBits)) :
    2^unaryBits.length + 2*M.length + 3 ≤ queryClock z.length := by
  have a := unframe_length outer
  have b := unframe_length inner
  have bound := Nat.pow_le_pow_right (n := 2) (by decide)
    (show unaryBits.length ≤ z.length by omega)
  unfold queryClock
  omega

theorem query_work_bound (O : Oracle) (M : Machine) (t : Nat) (x : BitString) :
    ((queries O M t x).map (fun q => queryClock q.length)).sum ≤ t*queryClock t := by
  let qs := queries O M t x
  have sizes : ∀ q ∈ qs, q.length ≤ t := by
    intro q h
    simpa only [List.length_nil, Nat.zero_add] using
      (trace_bounds O t (initial M x) []).2 q h
  have bound (xs : List BitString) (h : ∀ q ∈ xs, q.length ≤ t) :
      (xs.map (fun q => queryClock q.length)).sum ≤ xs.length * queryClock t := by
    induction xs with
    | nil => simp
    | cons q xs ih =>
      have small := h q (by simp)
      have rise := Nat.pow_le_pow_right (n := 2) (by decide) small
      have each : queryClock q.length ≤ queryClock t := by unfold queryClock; omega
      have rest := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  exact (bound qs sizes).trans (Nat.mul_le_mul_right _ (queries_length_le_steps O M t x))

theorem diagonal_relativization_firewall (ψ : BitString → BitString → Bool) :
    let D := Becoming.Kernel.Diagonal.Says Eq ψ (Becoming.Kernel.Diagonal.gap Bool.not ψ)
    (¬ ∀ O, (¬ D) → OracleEquality O) ∧ (¬ ∀ O, (¬ D) → ¬ OracleEquality O) := by
  let D := Becoming.Kernel.Diagonal.Says Eq ψ (Becoming.Kernel.Diagonal.gap Bool.not ψ)
  have diagonal : ¬ D := Becoming.Kernel.Diagonal.gap_unsaid
    (same := Eq) (f := Bool.not) (fun b => by cases b <;> decide) ψ
  have both := relativization_firewall_cannot_settle_P_vs_NP
    (Law := fun _ _ => ¬ D) (O := emptyOracle) (fun _ _ _ h => h) diagonal
  exact ⟨fun h => both.1 (fun _ O => h O), fun h => both.2 (fun _ O => h O)⟩

namespace StackCode

inductive Command (Op : Type) where
  | pass
  | act (p : Op)
  | seq (a b : Command Op)
  | test (p : Op) (a b : Command Op)
  | loop (on : Bool) (p : Op) (body : Command Op)
  deriving Repr

/-- Number of elementary tests and actions, counting both the loop-entry
and loop-exit tests. A sequence has no extra source instruction. -/
inductive Eval {Op S : Type} (perform : Op → S → Bool × S) :
    Command Op → S → Nat → S → Prop where
  | pass (s) : Eval perform .pass s 1 s
  | act (p s) : Eval perform (.act p) s 1 (perform p s).2
  | seq (left : Eval perform a s i u) (right : Eval perform b u j v) :
      Eval perform (.seq a b) s (i+j) v
  | test (res : perform p s = (bit,u))
      (arm : Eval perform (if bit then a else b) u i v) :
      Eval perform (.test p a b) s (i+1) v
  | stop (res : perform p s = (!on,v)) : Eval perform (.loop on p a) s 1 v
  | again (res : perform p s = (on,u)) (body : Eval perform a u i v)
      (more : Eval perform (.loop on p a) v j w) : Eval perform (.loop on p a) s (i+j+1) w

inductive Slot where | input | a | b deriving DecidableEq, Repr
inductive PortOp (R : Type) where
  | empty (r : R) | pop (r : R) | push (r : R) (b : Bool) | emit (b : Bool) | ask
  deriving Repr

def Slot.get (r : Slot) (s : Store) : BitString :=
  match r with | .input => s.input | .a => s.a | .b => s.b

def Slot.put (r : Slot) (s : Store) (w : BitString) : Store :=
  match r with | .input => {s with input := w} | .a => {s with a := w} | .b => {s with b := w}

/-- The same operation semantics serve physical stacks and numbered logical stacks. -/
def perform {R D : Type} (get : R → D → BitString) (put : R → D → BitString → D)
    (O : Oracle) (p : PortOp R) (s : D × BitString) : Bool × (D × BitString) :=
  match p with
  | .empty r => ((get r s.1).isEmpty, s)
  | .pop r => match get r s.1 with
    | [] => (false,s)
    | b::bs => (b, put r s.1 bs, s.2)
  | .push r b => (true, put r s.1 (b::get r s.1), s.2)
  | .emit b => (true,s.1,b::s.2)
  | .ask => (O s.2,s.1,[])

abbrev Physical := PortOp Slot
abbrev physicalStep := perform Slot.get Slot.put

def opcode : Physical → Fin 17
  | .empty .input => 2 | .pop .input => 3 | .empty .a => 4 | .pop .a => 5
  | .empty .b => 6 | .pop .b => 7 | .push .a false => 8 | .push .a true => 9
  | .push .b false => 10 | .push .b true => 11 | .emit false => 12 | .emit true => 13
  | .ask => 14 | .push .input false => 15 | .push .input true => 16

def effectValue (O : Oracle) (s : Store × BitString) : Effect → Bool × (Store × BitString)
  | .halt b => (b,s)
  | .branch b u => (b,u,s.2)
  | .write b => (true,s.1,b::s.2)
  | .ask => (O s.2,s.1,[])

theorem opcode_correct (O : Oracle) (p : Physical) (s : Store × BitString) :
    effectValue O s (basicOp (opcode p) s.1) = physicalStep O p s ∧
      ∀ b, basicOp (opcode p) s.1 ≠ .halt b := by
  rcases s with ⟨⟨x,a,b⟩,q⟩
  cases p with
  | empty r => cases r <;> simp [opcode,basicOp,effectValue,physicalStep,perform,Slot.get]
  | pop r => cases r <;> first
      | cases x <;> exact ⟨rfl,fun _ h => nomatch h⟩
      | cases a <;> exact ⟨rfl,fun _ h => nomatch h⟩
      | cases b <;> exact ⟨rfl,fun _ h => nomatch h⟩
  | push r bit => cases r <;> cases bit <;> exact ⟨rfl,fun _ h => nomatch h⟩
  | emit bit => cases bit <;> exact ⟨rfl,fun _ h => nomatch h⟩
  | ask => exact ⟨rfl,fun _ h => nomatch h⟩

/-- For a fixed oracle, an instruction prefix may consume actual oracle answers.
Only the elapsed physical time is existentially quantified. -/
def Within (O : Oracle) (bound : Nat) (s : State) (q : BitString) (v : State) (r : BitString) :=
  ∃ t ≤ bound, ∀ d, (execute O (d+t) s q).result = (execute O d v r).result

theorem Within.trans {O i j s q u r v w} (a : Within O i s q u r) (b : Within O j u r v w) :
    Within O (i+j) s q v w := by
  obtain ⟨t,ht,a⟩ := a
  obtain ⟨k,hk,b⟩ := b
  refine ⟨t+k, by omega, fun d => ?_⟩
  rw [show d+(t+k) = (d+k)+t by omega,a,b]

def stride (rows : List Instruction) := 3*(tableBits rows).length+21

def Passage (O : Oracle) (rows : List Instruction) (i : Nat) (s : Store × BitString)
    (j : Nat) (v : Store × BitString) (ticks : Nat) :=
  Within O (ticks*stride rows) (position rows i s.1) s.2 (position rows j v.1) v.2

theorem Passage.trans {O rows i s j v k w a b} (l : Passage O rows i s j v a)
    (r : Passage O rows j v k w b) : Passage O rows i s k w (a+b) := by
  simpa only [Passage,Nat.add_mul] using Within.trans l r

theorem row_passage (O : Oracle) (pre post : List Instruction) (p : Physical) (yes no : Nat)
    (s : Store × BitString)
    (valid : (if (physicalStep O p s).1 then yes else no) ≤ pre.length+1+post.length) :
    let rows := pre ++ ⟨opcode p,yes,no⟩ :: post
    Passage O rows pre.length s (if (physicalStep O p s).1 then yes else no)
      (physicalStep O p s).2 1 := by
  let r : Instruction := ⟨opcode p,yes,no⟩
  let rows := pre ++ r::post
  let out := physicalStep O p s
  have ih := position_fetch pre r post s.1 s.2
  have hop := opcode_correct O p s
  have inside : (if out.1 then r.yes else r.no) ≤ rows.length := by
    simpa [rows, r, out, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using valid
  obtain ⟨t,ht,hend⟩ := dispatch_row_bounded pre r post out.2.1 out.2.2 out.1 inside
  have mid (d : Nat) : (execute O (d+1) (operandAt pre r post s.1 (.operand r.op.val)) s.2).result =
      (execute O d (operandAt pre r post out.2.1 (dest out.1)) out.2.2).result := by
    have ne : (opcode p).val ≠ 17 := Nat.ne_of_lt (opcode p).isLt
    dsimp only [r, out]
    rw [← hop.1]
    cases he : basicOp (opcode p).val s.1 with
    | halt b => exact False.elim (hop.2 b he)
    | branch b v => simp [execute, step, operandAt, operate, he, ne, effectValue]
    | write b => simp [execute, step, operandAt, operate, he, ne, effectValue]
    | ask => cases ho : O s.2 <;> simp [execute, step, operandAt, operate, he, ne, effectValue, ho]
  refine ⟨r.op.val+1+1+t, ?_, fun d => ?_⟩
  · change r.op.val+1+1+t ≤ 1*stride rows
    simp only [Nat.one_mul, stride]
    have := r.op.isLt
    change t ≤ 3*(tableBits rows).length+2 at ht
    omega
  · change (execute O _ (position rows pre.length s.1) s.2).result = _
    rw [show d+(r.op.val+1+1+t) = (d+t+1)+(r.op.val+1) by omega]
    exact (congrArg Trace.result (ih O (d+t+1))).trans
      ((mid (d+t)).trans (congrArg Trace.result (hend O d)))

def width : Command Physical → Nat
  | .pass | .act _ => 1
  | .seq a b => width a + width b
  | .test _ a b => 1 + width a + width b
  | .loop _ _ a => 1 + width a

def assemble : Command Physical → Nat → Nat → List Instruction
  | .pass, _, out => [⟨2,out,out⟩]
  | .act p, _, out => [⟨opcode p,out,out⟩]
  | .seq a b, pc, out => assemble a pc (pc+width a) ++ assemble b (pc+width a) out
  | .test p a b, pc, out =>
    ⟨opcode p,pc+1,pc+1+width a⟩ :: (assemble a (pc+1) out ++ assemble b (pc+1+width a) out)
  | .loop on p a, pc, out =>
    ⟨opcode p,if on then pc+1 else out,if on then out else pc+1⟩ :: assemble a (pc+1) pc

theorem assemble_length (a : Command Physical) (pc out : Nat) :
    (assemble a pc out).length = width a := by
  induction a generalizing pc out <;> simp_all [assemble,width,Nat.add_assoc,Nat.add_comm]

end StackCode

namespace StackCode

def Segment (rows : List Instruction) (pc : Nat) (block : List Instruction) :=
  ∃ pre post, rows = pre ++ block ++ post ∧ pc = pre.length

theorem Segment.split {rows pc a b} (h : Segment rows pc (a++b)) :
    Segment rows pc a ∧ Segment rows (pc+a.length) b := by
  obtain ⟨pre,post,rfl,rfl⟩ := h
  exact ⟨⟨pre,b++post,by simp [List.append_assoc],rfl⟩,
    ⟨pre++a,post,by simp [List.append_assoc],by simp⟩⟩

theorem Segment.bounds {rows pc a} (h : Segment rows pc a) : pc+a.length ≤ rows.length := by
  obtain ⟨pre,post,rfl,rfl⟩ := h
  simp

theorem segment_passage {rows pc yes no} (O : Oracle) (p : Physical) (s : Store × BitString)
    (layout : Segment rows pc [⟨opcode p,yes,no⟩])
    (valid : (if (physicalStep O p s).1 then yes else no) ≤ rows.length) :
    Passage O rows pc s (if (physicalStep O p s).1 then yes else no) (physicalStep O p s).2 1 := by
  obtain ⟨pre,post,rfl,rfl⟩ := layout
  simpa [List.append_assoc] using row_passage O pre post p yes no s (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using valid)

theorem control_compiles {O a s t v} (exec : Eval (physicalStep O) a s t v)
    {rows pc out} (layout : Segment rows pc (assemble a pc out)) (valid : out ≤ rows.length) :
    Passage O rows pc s out v t := by
  induction exec generalizing pc out with
  | pass s =>
    have l : Segment rows pc [⟨opcode (.empty .input),out,out⟩] := layout
    simpa [physicalStep,perform] using
      segment_passage O (.empty .input) s l (by simpa using valid)
  | act p s =>
    simpa using segment_passage O p s layout (by simpa using valid)
  | @seq a s i u b j v left right ihL ihR =>
    obtain ⟨l,r⟩ := layout.split
    rw [assemble_length] at r
    exact (ihL l (by simpa [assemble_length] using l.bounds)).trans (ihR r valid)
  | @test p s bit u a b i v res arm ih =>
    obtain ⟨row,arms⟩ := Segment.split (a := [⟨opcode p,pc+1,pc+1+width a⟩]) layout
    obtain ⟨l,r⟩ := arms.split
    simp only [List.length_singleton,assemble_length] at l r
    have member := l.bounds
    rw [assemble_length] at member
    have jump := segment_passage O p s row (by rw [res]; cases bit <;> simp <;> omega)
    rw [res] at jump
    cases bit with
    | false => simpa [Nat.add_comm] using jump.trans (ih r valid)
    | true => simpa [Nat.add_comm] using jump.trans (ih l valid)
  | @stop p s on v a res =>
    cases on <;> (obtain ⟨row,_⟩ := Segment.split (a := [_]) layout
                  simpa [res] using segment_passage O p s row (by simpa [res] using valid))
  | @again p s on u a i v j w res body more ihB ihM =>
    obtain ⟨row,l⟩ := Segment.split (a := [_]) layout
    have member := row.bounds
    simp only [List.length_singleton] at member l
    have jump := segment_passage O p s row (by cases on <;> simpa [res] using member)
    rw [res] at jump
    cases on <;> simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (jump.trans (ihB l (by omega))).trans (ihM layout valid)

def image (a : Command Physical) : List Instruction :=
  assemble a 0 (width a) ++ [⟨4, width a+1, width a+2⟩, ⟨0,0,0⟩, ⟨1,0,0⟩]

def program (a : Command Physical) : Machine := false :: tableBits (image a)

theorem compiled_answer {O a x t v}
    (h : Eval (physicalStep O) a (({input := x} : Store),[]) t v) :
    run O (program a) ((t+3)*stride (image a)+1) x = some (!v.1.a.isEmpty) := by
  let rows := image a
  have al : Segment rows 0 (assemble a 0 (width a)) :=
    ⟨[],_,rfl,rfl⟩
  have hl : width a ≤ rows.length := by simp [rows,image,assemble_length]
  have tested : Segment rows (width a) [⟨opcode (.empty .a),width a+1,width a+2⟩] :=
    ⟨assemble a 0 (width a),[⟨0,0,0⟩,⟨1,0,0⟩],by simp [rows,image,opcode,List.append_assoc],by simp [assemble_length]⟩
  have jump := segment_passage O (.empty .a) v tested (by
    have := tested.bounds
    simp [rows,image,assemble_length]; split <;> omega)
  have both := (control_compiles h al hl).trans jump
  obtain ⟨spent,hspent,replay⟩ := both
  let i := if v.1.a.isEmpty then width a+1 else width a+2
  let yes : Instruction := ⟨1,0,0⟩
  let no : Instruction := ⟨0,0,0⟩
  let test : Instruction := ⟨4,width a+1,width a+2⟩
  have terminal (pre post : List Instruction) (r : Instruction) (answer : Bool)
      (he : basicOp r.op v.1 = .halt answer) (atRow : rows = pre ++ r::post)
      (loc : i = pre.length) :
      ∃ d ≤ 19, (execute O d (position rows i v.1) v.2).result = some answer := by
    rw [atRow,loc]
    refine ⟨1+(r.op.val+1), by have := r.op.isLt; omega, ?_⟩
    rw [position_fetch pre r post v.1 v.2 O 1]
    simp [execute,step,operate,operandAt,Nat.ne_of_lt r.op.isLt,he]
  have finish : ∃ d ≤ 19, (execute O d (position rows i v.1) v.2).result = some (!v.1.a.isEmpty) := by
    cases bit : v.1.a.isEmpty with
    | true =>
      exact terminal (assemble a 0 (width a) ++ [test]) [yes] no false rfl
        (by simp [rows,image,test,yes,no,List.append_assoc]) (by simp [i,bit,assemble_length])
    | false =>
      exact terminal (assemble a 0 (width a) ++ [test,no]) [] yes true rfl
        (by simp [rows,image,test,yes,no,List.append_assoc]) (by simp [i,bit,assemble_length])
  obtain ⟨d,hd,done⟩ := finish
  have early : run O (program a) (d+spent+1) x = some (!v.1.a.isEmpty) :=
    (replay d).trans done
  apply run_mono early
  have low : 19 ≤ stride rows := by simp [stride]
  change spent ≤ (t+1)*stride rows at hspent
  change d+spent+1 ≤ (t+3)*stride rows+1
  simp only [Nat.add_mul,Nat.one_mul] at *
  omega

end StackCode

namespace StackCode

abbrev Low := Command Physical
abbrev LowState := Store × BitString
abbrev RunLow (O : Oracle) := Eval (physicalStep O)

def transferBit (src dst : Slot) : Low := .test (.pop src) (.act (.push dst true)) (.act (.push dst false))

def skipField : Low :=
  .seq (.loop true (.pop .input) (.seq (.act (.push .a true)) (transferBit .input .a)))
    (.act (.push .a false))

def skipFields : Nat → Low
  | 0 => .pass
  | i+1 => .seq skipField (skipFields i)

def restore : Low := .loop false (.empty .a) (transferBit .a .input)

def work (x a b q : BitString) : LowState := (⟨x,a,b⟩,q)

theorem transfer_to_a (O : Oracle) (bit : Bool) (x a b q : BitString) :
    RunLow O (transferBit .input .a) (work (bit::x) a b q) 2 (work x (bit::a) b q) := by
  cases bit <;> exact .test rfl (.act _ _)

theorem transfer_to_input (O : Oracle) (bit : Bool) (x a b q : BitString) :
    RunLow O (transferBit .a .input) (work x (bit::a) b q) 2 (work (bit::x) a b q) := by
  cases bit <;> exact .test rfl (.act _ _)

def scanField : Low := .loop true (.pop .input) (.seq (.act (.push .a true)) (transferBit .input .a))

theorem scan_field_run (O : Oracle) (w x a b q : BitString) :
    RunLow O scanField (work (frame w x) a b q) (4*w.length+1)
      (work x ((literalBits w).reverse ++ a) b q) := by
  induction w generalizing a with
  | nil => exact .stop rfl
  | cons h w ih =>
    have body := Eval.seq (Eval.act (perform := physicalStep O) (.push .a true)
      (work (h::frame w x) a b q)) (transfer_to_a O h (frame w x) (true::a) b q)
    have more := ih (h::true::a)
    rw [List.length_cons, show 4*(w.length+1)+1 = (1+2)+(4*w.length+1)+1 by omega]
    simpa [literalBits,List.append_assoc] using
      (Eval.again (p := PortOp.pop Slot.input) (s := work (frame (h::w) x) a b q)
        rfl body more)

def pack : List BitString → BitString
  | [] => []
  | v::vs => frame v (pack vs)

theorem pack_append (pre post : List BitString) :
    pack (pre++post) = pack pre ++ pack post := by
  induction pre with
  | nil => rfl
  | cons v pre ih => simp [pack,ih,frame_eq_literals,List.append_assoc]

theorem skip_field_run (O : Oracle) (w x a b q : BitString) :
    RunLow O skipField (work (frame w x) a b q) (4*w.length+2)
      (work x ((frame w []).reverse ++ a) b q) := by
  have h := scan_field_run O w x a b q
  have fin := Eval.seq h (Eval.act (perform := physicalStep O) (.push .a false) _)
  simpa [skipField, scanField, work, frame_eq_literals, physicalStep,perform,Slot.get,Slot.put,
    List.append_assoc] using fin

def seekCost (pre : List BitString) := 2*(pack pre).length+1

theorem skip_fields_run (O : Oracle) (pre : List BitString) (x a b q : BitString) :
    RunLow O (skipFields pre.length) (work (pack pre ++ x) a b q) (seekCost pre)
      (work x ((pack pre).reverse ++ a) b q) := by
  induction pre generalizing a with
  | nil => exact .pass _
  | cons w ws ih =>
    have fst := skip_field_run O w (pack ws ++ x) a b q
    have snd := ih ((frame w []).reverse ++ a)
    have t := Eval.seq fst snd
    have cw : seekCost (w::ws) = 4*w.length+2+seekCost ws := by
      simp [seekCost,pack,frame_length]; omega
    rw [cw]
    simpa [pack,skipFields,frame_eq_literals,List.append_assoc] using t

theorem restore_run (O : Oracle) (x a b q : BitString) :
    RunLow O restore (work x a b q) (3*a.length+1) (work (a.reverse++x) [] b q) := by
  induction a generalizing x with
  | nil => exact .stop rfl
  | cons bit a ih =>
    rw [List.length_cons,show 3*(a.length+1)+1 = 2+(3*a.length+1)+1 by omega]
    simpa [List.append_assoc] using
      (Eval.again (perform := physicalStep O) (on := false) (p := .empty Slot.a) (s := work x (bit::a) b q) rfl
        (transfer_to_input O bit x a b q) (ih (bit::x)))

abbrev Bank (n : Nat) := Fin n → BitString
abbrev Register (n : Nat) := PortOp (Fin n)
abbrev High (n : Nat) := Command (Register n)

def putWord {n} (r : Fin n) (v : Bank n) (w : BitString) : Bank n :=
  fun i => if i = r then w else v i

abbrev highStep {n} := perform (fun (r : Fin n) (v : Bank n) => v r) putWord

def bankBits {n} (f : Bank n) := pack (List.ofFn f)

def encoded {n} (s : Bank n × BitString) (answers : BitString) : LowState :=
  work (bankBits s.1) [] answers s.2

def putAnswer (b : Bool) : Low := .act (.push .b b)

def inspect : PortOp Unit → Low
  | .empty _ => .test (.pop .input)
      (.seq (.act (.push .input true)) (putAnswer false))
      (.seq (.act (.push .input false)) (putAnswer true))
  | .pop _ => .test (.pop .input) (transferBit .input .b)
      (.seq (.act (.push .input false)) (putAnswer false))
  | .push _ b => .seq (.act (.push .input b)) (.seq (.act (.push .input true)) (putAnswer true))
  | .emit b => .seq (.act (.emit b)) (putAnswer true)
  | .ask => .test .ask (putAnswer true) (putAnswer false)

def access (r : Nat) (op : PortOp Unit) : Low :=
  .seq (skipFields r) (.seq (inspect op) restore)

def probe {n} : Register n → Low
  | .empty r => access r (.empty ())
  | .pop r => access r (.pop ())
  | .push r b => access r (.push () b)
  | .emit b => inspect (.emit b)
  | .ask => inspect .ask

def onWord (p : PortOp Unit) (w : BitString) : Bool × BitString :=
  match p with
  | .empty _ => (w.isEmpty,w)
  | .pop _ => (w.headD false,w.tail)
  | .push _ b => (true,b::w)
  | .emit _ | .ask => (false,w)

theorem inspect_word (O : Oracle) (p : PortOp Unit) (w x a b q : BitString)
    (localOp : match p with | .emit _ | .ask => False | _ => True) :
    RunLow O (inspect p) (work (frame w x) a b q) 3
      (work (frame (onWord p w).2 x) a ((onWord p w).1::b) q) := by
  cases p with
  | empty r => cases w <;> exact .test rfl (.seq (.act _ _) (.act _ _))
  | pop r =>
    cases w with
    | nil => exact .test rfl (.seq (.act _ _) (.act _ _))
    | cons bit w => cases bit <;> exact .test rfl (.test rfl (.act _ _))
  | push r bit => exact .seq (.act _ _) (.seq (.act _ _) (.act _ _))
  | emit _ | ask => contradiction

theorem access_run (O : Oracle) (pre : List BitString) (p : PortOp Unit) (w tail b q : BitString)
    (localOp : match p with | .emit _ | .ask => False | _ => True) :
    RunLow O (access pre.length p) (work (pack pre ++ frame w tail) [] b q)
      (seekCost pre+(3+(3*(pack pre).length+1)))
      (work (pack pre ++ frame (onWord p w).2 tail) [] ((onWord p w).1::b) q) := by
  have l := skip_fields_run O pre (frame w tail) [] b q
  simp only [List.append_nil] at l
  have r := restore_run O (frame (onWord p w).2 tail) (pack pre).reverse ((onWord p w).1::b) q
  simp only [List.reverse_reverse,List.length_reverse] at r
  exact .seq l (.seq (inspect_word O p w tail _ _ _ localOp) r)

end StackCode

namespace StackCode

def fieldPrefix {n} (v : Bank n) (r : Fin n) := (List.ofFn v).take r
def fieldSuffix {n} (v : Bank n) (r : Fin n) := (List.ofFn v).drop (r+1 : Nat)

theorem bank_at {n} (v : Bank n) (r : Fin n) :
    bankBits v = pack (fieldPrefix v r) ++ frame (v r) (pack (fieldSuffix v r)) := by
  have a := List.take_append_drop r.val (List.ofFn v)
  rw [List.drop_eq_getElem_cons (by simp)] at a
  simpa [bankBits,fieldPrefix,fieldSuffix,pack_append,pack] using (congrArg pack a).symm

theorem bank_put {n} (v : Bank n) (r : Fin n) (w : BitString) :
    bankBits (putWord r v w) = pack (fieldPrefix v r) ++ frame w (pack (fieldSuffix v r)) := by
  have h : List.ofFn (putWord r v w) = (List.ofFn v).set r.val w := by
    apply List.ext_getElem (by simp)
    intro j hj hk
    simp only [List.getElem_ofFn,putWord,List.getElem_set]
    split <;> split <;> simp_all [Fin.ext_iff]
  unfold bankBits
  rw [h,List.set_eq_take_append_cons_drop,if_pos (by simp),pack_append]
  rfl

theorem put_same {n} (r : Fin n) (f : Bank n) : putWord r f (f r) = f := by
  funext i
  by_cases h : i = r <;> simp [putWord,h]

def withRef {n} (r : Fin n) : PortOp Unit → Register n
  | .empty _ => .empty r | .pop _ => .pop r | .push _ b => .push r b
  | .emit b => .emit b | .ask => .ask

theorem local_probe {n} (O : Oracle) (v : Bank n) (q : BitString) (r : Fin n)
    (p : PortOp Unit) (localOp : match p with | .emit _ | .ask => False | _ => True) :
    let out := highStep O (withRef r p) (v,q)
    ∃ t ≤ 5*(bankBits v).length+6,
      RunLow O (probe (withRef r p)) (encoded (v,q) []) t (encoded out.2 [out.1]) ∧
      (bankBits out.2.1).length ≤ (bankBits v).length+2 := by
  let pre := fieldPrefix v r
  let tail := pack (fieldSuffix v r)
  have plen : pre.length = r.val := by simp [pre,fieldPrefix]
  have start := bank_at v r
  have cost : seekCost pre+(3+(3*(pack pre).length+1)) ≤ 5*(bankBits v).length+6 := by
    rw [start]; simp only [seekCost,List.length_append]; dsimp [pre]; omega
  have bounds (w : BitString) (h : w.length ≤ (v r).length+1) :
      (bankBits (putWord r v w)).length ≤ (bankBits v).length+2 := by
    rw [bank_put,start]
    simp only [List.length_append,frame_length]; omega
  have h := access_run O pre p (v r) tail [] q localOp
  rw [plen] at h
  have same := put_same r v
  have outEq : highStep O (withRef r p) (v,q) =
      ((onWord p (v r)).1, putWord r v (onWord p (v r)).2, q) := by
    cases p with
    | empty u => simp [withRef,highStep,perform,onWord,same]
    | pop u => cases e : v r with
      | nil => simpa [withRef,highStep,perform,onWord,e] using
          congrArg (fun f => (false,f,q)) (same.symm.trans (congrArg (putWord r v) e))
      | cons b bs => simp [withRef,highStep,perform,onWord,e]
    | push u b => rfl
    | ask | emit _ => contradiction
  have short : (onWord p (v r)).2.length ≤ (v r).length+1 := by
    cases p <;> simp [onWord]
    omega
  dsimp only
  rw [outEq]
  refine ⟨_,cost,?_,bounds _ short⟩
  simp only [encoded,bank_put,start]
  cases p <;> first | exact h | contradiction

theorem probe_run {n} (O : Oracle) (s : Bank n × BitString) (p : Register n) :
    let out := highStep O p s
    ∃ t ≤ 5*(bankBits s.1).length+6,
      RunLow O (probe p) (encoded s []) t (encoded out.2 [out.1]) ∧
      (bankBits out.2.1).length ≤ (bankBits s.1).length+2 := by
  obtain ⟨v,q⟩ := s
  cases p with
  | empty r => exact local_probe O v q r (.empty ()) trivial
  | pop r => exact local_probe O v q r (.pop ()) trivial
  | push r b => exact local_probe O v q r (.push () b) trivial
  | emit b => exact ⟨2,by omega,.seq (.act _ _) (.act _ _),by simp [highStep,perform]⟩
  | ask =>
    refine ⟨2,by omega,?_,by simp [highStep,perform]⟩
    change RunLow O (inspect .ask) (encoded (v,q) []) 2 (encoded (v,[]) [O q])
    have ans : physicalStep O .ask (encoded (v,q) []) = (O q, encoded (v,[]) []) := rfl
    cases h : O q <;> rw [h] at ans <;> exact .test ans (.act _ _)

def lower {n} : High n → Low
  | .pass => .pass
  | .act p => .seq (probe p) (.act (.pop .b))
  | .seq a b => .seq (lower a) (lower b)
  | .test p a b => .seq (probe p) (.test (.pop .b) (lower a) (lower b))
  | .loop on p a => .seq (probe p) (.loop on (.pop .b) (.seq (lower a) (probe p)))

theorem high_growth {n O a s t v} (h : Eval (@highStep n O) a s t v) :
    (bankBits v.1).length ≤ (bankBits s.1).length + 2*t := by
  induction h with
  | pass => omega
  | act p s => obtain ⟨_,_,_,g⟩ := probe_run O s p; omega
  | seq _ _ ihL ihR => omega
  | test res _ ih =>
    obtain ⟨_,_,_,g⟩ := probe_run O _ _
    rw [res] at g
    simp only at g; omega
  | stop res =>
    obtain ⟨_,_,_,g⟩ := probe_run O _ _
    rw [res] at g; exact g
  | again res _ _ ihB ihM =>
    obtain ⟨_,_,_,g⟩ := probe_run O _ _
    rw [res] at g
    simp only at g; omega

theorem lower_exec {n O a s t v} (h : Eval (@highStep n O) a s t v) (cap : Nat)
    (fits : (bankBits s.1).length+2*t ≤ cap) :
    ∃ j ≤ t*(5*cap+7), RunLow O (lower a) (encoded s []) j (encoded v []) := by
  induction h with
  | pass s => exact ⟨1,by omega,.pass _⟩
  | act p s =>
    obtain ⟨j,hj,run,_⟩ := probe_run O s p
    exact ⟨j+1,by omega,.seq run (.act _ _)⟩
  | seq left right ihL ihR =>
    obtain ⟨i,hi,li⟩ := ihL (by omega)
    obtain ⟨j,hj,rj⟩ := ihR (by have := high_growth left; omega)
    exact ⟨i+j,by rw [Nat.add_mul]; omega,.seq li rj⟩
  | @test p s bit u a b i v res arm ih =>
    obtain ⟨k,hk,read,g⟩ := probe_run O s p
    rw [res] at read g
    obtain ⟨j,hj,body⟩ := ih (by dsimp only at g; omega)
    refine ⟨k+(j+1),by rw [Nat.succ_mul]; omega,.seq read (.test (bit := bit) rfl ?_)⟩
    cases bit <;> exact body
  | @stop p s on v a res =>
    obtain ⟨k,hk,read,_⟩ := probe_run O s p
    rw [res] at read
    exact ⟨k+1,by omega,.seq read (.stop rfl)⟩
  | @again p s on u a i v j w res body more ihB ihM =>
    obtain ⟨k,hk,read,g⟩ := probe_run O s p
    rw [res] at read g
    dsimp only at g
    obtain ⟨l,hl,lr⟩ := ihB (by omega)
    obtain ⟨m,hm,mr⟩ := ihM (by have := high_growth body; omega)
    cases mr with
    | seq lnext rest =>
      refine ⟨_,?_,.seq read (.again rfl (.seq lr lnext) rest)⟩
      rw [Nat.succ_mul,Nat.add_mul]
      omega

end StackCode

namespace StackCode

abbrev WideOp := PortOp Nat
abbrev Wide := Command WideOp
abbrev File := Nat → BitString

def blank : File := fun _ => []

def cells (w : BitString) (f : File) : File
  | 0 => w
  | i+1 => f i

def updateCell : Nat → File → BitString → File
  | 0, f, w => cells w (fun j => f (j+1))
  | i+1, f, w => cells (f 0) (updateCell i (fun j => f (j+1)) w)

theorem updateCell_apply (r : Nat) (f : File) (w : BitString) (j : Nat) :
    updateCell r f w j = if j = r then w else f j := by
  induction r generalizing f j with
  | zero => cases j <;> rfl
  | succ r ih => cases j <;> simp [updateCell,cells,ih]

abbrev wideStep := perform (fun (r : Nat) (f : File) => f r) updateCell

@[simp] theorem cells_zero (w f) : cells w f 0 = w := rfl
@[simp] theorem cells_succ (w f i) : cells w f (i+1) = f i := rfl
@[simp] theorem set_zero (v w f) : updateCell 0 (cells v f) w = cells w f := by
  funext i; cases i <;> rfl
@[simp] theorem set_succ (i v w f) :
    updateCell (i+1) (cells v f) w = cells v (updateCell i f w) := by
  rfl

def renameOp {R T} (g : R → T) : PortOp R → PortOp T
  | .empty r => .empty (g r) | .pop r => .pop (g r) | .push r b => .push (g r) b
  | .emit b => .emit b | .ask => .ask

def renameCmd {R T} (g : R → T) : Command (PortOp R) → Command (PortOp T)
  | .pass => .pass
  | .act p => .act (renameOp g p)
  | .seq a b => .seq (renameCmd g a) (renameCmd g b)
  | .test p a b => .test (renameOp g p) (renameCmd g a) (renameCmd g b)
  | .loop on p a => .loop on (renameOp g p) (renameCmd g a)

def shift (c : Wide) := renameCmd Nat.succ c

def liftState {A B} (f : A → B) (s : A × BitString) := (f s.1,s.2)

theorem shift_op (O : Oracle) (w : BitString) (p : WideOp) (s : File × BitString) :
    wideStep O (renameOp Nat.succ p) (liftState (cells w) s) =
      ((wideStep O p s).1,liftState (cells w) (wideStep O p s).2) := by
  rcases s with ⟨f,q⟩
  cases p <;> simp [renameOp,wideStep,perform,liftState]
  split <;> simp

theorem shift_run {O a s t v} (h : Eval (wideStep O) a s t v) (w : BitString) :
    Eval (wideStep O) (shift a) (liftState (cells w) s) t (liftState (cells w) v) := by
  induction h with
  | pass => exact .pass _
  | act p s =>
    simpa only [shift,renameCmd,shift_op] using
      Eval.act (perform := wideStep O) (renameOp Nat.succ p) (liftState (cells w) s)
  | seq _ _ l r => exact .seq l r
  | test res _ ih =>
    apply Eval.test ((shift_op _ _ _ _).trans (by rw [res]))
    split <;> rename_i hh <;> simp_all [shift]
  | stop res => exact .stop ((shift_op _ _ _ _).trans (by rw [res]))
  | again res _ _ b m => exact .again ((shift_op _ _ _ _).trans (by rw [res])) b m

def opLimit : WideOp → Nat
  | .empty i | .pop i | .push i _ => i+1
  | .emit _ | .ask => 0

def limit : Wide → Nat
  | .pass => 0
  | .act p => opLimit p
  | .seq a b => max (limit a) (limit b)
  | .test p a b => max (opLimit p) (max (limit a) (limit b))
  | .loop _ p a => max (opLimit p) (limit a)

def addressOf (n i : Nat) : Fin (n+1) := ⟨i%(n+1), Nat.mod_lt _ (by omega)⟩

def restrictBank (n : Nat) (f : File) : Bank (n+1) := fun i => f i.val

theorem restrict_op {n} (O : Oracle) (s : File × BitString) (p : WideOp)
    (fits : opLimit p ≤ n+1) :
    highStep O (renameOp (addressOf n) p) (liftState (restrictBank n) s) =
      ((wideStep O p s).1, liftState (restrictBank n) (wideStep O p s).2) := by
  rcases s with ⟨f,q⟩
  have eqPut (i : Nat) (hi : i < n+1) (w : BitString) :
      putWord (addressOf n i) (restrictBank n f) w = restrictBank n (updateCell i f w) := by
    funext j
    simp [putWord,restrictBank,updateCell_apply,Fin.ext_iff,addressOf,Nat.mod_eq_of_lt hi]
  cases p with
  | empty i | pop i | push i b =>
    all_goals
      have hi : i < n+1 := fits
      have put := eqPut i hi
      simp only [addressOf,Nat.mod_eq_of_lt hi] at put
      simp [highStep,wideStep,perform,renameOp,liftState,restrictBank,addressOf,Nat.mod_eq_of_lt hi,put]
      all_goals split <;> simp_all
  | emit _ | ask => rfl

theorem restrict_run {O a s t v} (h : Eval (wideStep O) a s t v) {n} (fits : limit a ≤ n+1) :
    Eval (highStep O) (renameCmd (addressOf n) a)
      (liftState (restrictBank n) s) t (liftState (restrictBank n) v) := by
  induction h with
  | pass => exact .pass _
  | act p s =>
    simpa only [renameCmd,restrict_op O s p fits] using
      Eval.act (perform := highStep O) (renameOp (addressOf n) p) (liftState (restrictBank n) s)
  | seq _ _ l r =>
    simp [limit] at fits
    exact .seq (l fits.1) (r fits.2)
  | @test p s bit u a b i v res arm ih =>
    simp [limit] at fits
    apply Eval.test ((restrict_op O s p fits.1).trans (by rw [res]))
    cases bit <;> first | exact ih fits.2.1 | exact ih fits.2.2
  | stop res =>
    simp [limit] at fits
    exact .stop ((restrict_op _ _ _ fits.1).trans (by rw [res]))
  | again res _ _ b m =>
    have hf := fits
    simp [limit] at hf
    exact .again ((restrict_op _ _ _ hf.1).trans (by rw [res])) (b hf.2) (m fits)

end StackCode

namespace StackCode

abbrev WideRun (O : Oracle) := Eval (wideStep O)
abbrev plain (f : File) : File × BitString := (f,[])
def single (x : BitString) := plain (cells x blank)

@[simp] theorem blank_uncons : cells [] blank = blank := by funext i; cases i <;> rfl

def clearCell (r : Nat) : Wide := .loop false (.empty r) (.act (.pop r))

theorem clear_first (O : Oracle) (x : BitString) (f : File) (q : BitString) :
    WideRun O (clearCell 0) (cells x f,q) (2*x.length+1) (cells [] f,q) := by
  induction x with
  | nil => exact .stop rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = 1+(2*x.length+1)+1 by omega]
    exact Eval.again (perform := wideStep O) (on := false) (p := PortOp.empty 0) rfl (Eval.act _ _) ih

def prepend (r : Nat) : BitString → Wide
  | [] => .pass
  | b::bs => .seq (prepend r bs) (.act (.push r b))

theorem prepend_first (O : Oracle) (w x : BitString) (f : File) (q : BitString) :
    WideRun O (prepend 0 w) (cells x f,q) (w.length+1) (cells (w++x) f,q) := by
  induction w with
  | nil => exact .pass _
  | cons b w ih => exact .seq ih (.act _ _)

def move (src dst : Nat) : Wide :=
  .loop false (.empty src) (.test (.pop src) (.act (.push dst true)) (.act (.push dst false)))

theorem move_first (O : Oracle) (x y : BitString) (f : File) (q : BitString) :
    WideRun O (move 0 1) (cells x (cells y f),q) (3*x.length+1)
      (cells [] (cells (x.reverse++y) f),q) := by
  induction x generalizing y with
  | nil => exact .stop rfl
  | cons b x ih =>
    have body : WideRun O (.test (.pop 0) (.act (.push 1 true)) (.act (.push 1 false)))
        (cells (b::x) (cells y f),q) 2 (cells x (cells (b::y) f),q) := by
      cases b <;> exact .test rfl (.act _ _)
    rw [List.length_cons, show 3*(x.length+1)+1 = 2+(3*x.length+1)+1 by omega]
    simpa [List.append_assoc] using Eval.again (perform := wideStep O) (on := false)
      (p := PortOp.empty 0) rfl body (ih (b::y))

theorem move_second (O : Oracle) (x y : BitString) (f : File) (q : BitString) :
    WideRun O (move 1 0) (cells x (cells y f),q) (3*y.length+1)
      (cells (y.reverse++x) (cells [] f),q) := by
  induction y generalizing x with
  | nil => exact .stop rfl
  | cons b y ih =>
    have body : WideRun O (.test (.pop 1) (.act (.push 0 true)) (.act (.push 0 false)))
        (cells x (cells (b::y) f),q) 2 (cells (b::x) (cells y f),q) := by
      cases b <;> exact .test rfl (.act _ _)
    rw [List.length_cons, show 3*(y.length+1)+1 = 2+(3*y.length+1)+1 by omega]
    simpa [List.append_assoc] using Eval.again (perform := wideStep O) (on := false)
      (p := PortOp.empty 1) rfl body (ih (b::x))

/-- A uniform register program with a polynomial time and output-size budget.
Each call leaves its auxiliary registers empty. -/
structure PolyMap {A B : Type} (e : A → BitString) (d : B → BitString) (f : Oracle → A → B) where
  code : Wide
  budget : Nat → Nat
  polynomial : PolyBound budget
  correct : ∀ O x n, (e x).length ≤ n → ∃ t, t+(d (f O x)).length ≤ budget n ∧
    WideRun O code (single (e x)) t (single (d (f O x)))

theorem polyBound_comp {f g : Nat → Nat} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f (g n)) := by
  obtain ⟨c,k,h⟩ := hf
  have b := polyBound_add hg (polyBound_const 1)
  have powers (j : Nat) : PolyBound (fun n => (g n+1)^j) := by
    induction j with
    | zero => exact polyBound_const 1
    | succ j ih => exact polyBound_mul ih b
  obtain ⟨a,m,hm⟩ := polyBound_mul (polyBound_const c) (powers k)
  exact ⟨a,m,fun n => (h _).trans (hm n)⟩

def linearCost (k b n : Nat) := k*n+b

theorem linearCost_poly (k b : Nat) : PolyBound (linearCost k b) :=
  polyBound_add (polyBound_mul (polyBound_const _) polyBound_id) (polyBound_const _)

def PolyMap.comp {A B C} {e : A → BitString} {d : B → BitString} {g : C → BitString}
    {f : Oracle → A → B} {h : Oracle → B → C} (l : PolyMap e d f) (r : PolyMap d g h) :
    PolyMap e g (fun O x => h O (f O x)) where
  code := .seq l.code r.code
  budget n := l.budget n+r.budget (l.budget n)
  polynomial := polyBound_add l.polynomial (polyBound_comp r.polynomial l.polynomial)
  correct O x n hlen := by
    obtain ⟨i,hi,li⟩ := l.correct O x n hlen
    obtain ⟨j,hj,rj⟩ := r.correct O (f O x) (l.budget n) (by omega)
    exact ⟨i+j,by omega,.seq li rj⟩

def copyRev : Wide := .loop false (.empty 0)
  (.test (.pop 0) (.seq (.act (.push 1 true)) (.act (.push 2 true)))
                 (.seq (.act (.push 1 false)) (.act (.push 2 false))))

theorem copy_rev (O : Oracle) (x y z : BitString) (f : File) :
    WideRun O copyRev (plain (cells x (cells y (cells z f)))) (4*x.length+1)
      (plain (cells [] (cells (x.reverse++y) (cells (x.reverse++z) f)))) := by
  induction x generalizing y z with
  | nil => exact .stop rfl
  | cons b x ih =>
    have body : WideRun O (.test (.pop 0)
        (.seq (.act (.push 1 true)) (.act (.push 2 true)))
        (.seq (.act (.push 1 false)) (.act (.push 2 false))))
        (plain (cells (b::x) (cells y (cells z f)))) 3 (plain (cells x (cells (b::y) (cells (b::z) f)))) := by
      cases b <;> exact .test rfl (.seq (.act _ _) (.act _ _))
    rw [List.length_cons,show 4*(x.length+1)+1 = 3+(4*x.length+1)+1 by omega]
    simpa [List.append_assoc] using Eval.again (perform := wideStep O)
      (p := PortOp.empty 0) (on := false) rfl body (ih (b::y) (b::z))

def duplicate : Wide := .seq copyRev (.seq (move 1 0) (shift (move 1 0)))

theorem duplicate_run (O : Oracle) (x : BitString) :
    WideRun O duplicate (single x) (10*x.length+3) (plain (cells x (cells x blank))) := by
  have a := copy_rev O x [] [] blank
  have b := move_second O [] x.reverse (cells x.reverse blank) []
  have c := shift_run (move_second O [] x.reverse blank []) x
  simp only [List.append_nil,List.length_reverse,List.reverse_reverse,blank_uncons] at a b c
  have h := Eval.seq a (Eval.seq b c)
  rw [show 10*x.length+3 = 4*x.length+1+(3*x.length+1+(3*x.length+1)) by omega]
  exact h



end StackCode

namespace StackCode

def keepSecond (w : BitString) (f : File) := cells (f 0) (cells w (fun n => f (n+1)))
def spareSecond : Nat → Nat | 0 => 0 | i+1 => i+2

theorem protect_put (w : BitString) (i : Nat) (f : File) (x : BitString) :
    updateCell (spareSecond i) (keepSecond w f) x = keepSecond w (updateCell i f x) := by
  funext j
  cases i <;> cases j with
  | zero => rfl
  | succ j => cases j <;> simp [spareSecond,keepSecond,cells,updateCell_apply]

theorem protect_get (w : BitString) (i : Nat) (f : File) : keepSecond w f (spareSecond i) = f i := by
  cases i <;> rfl

theorem protect_run {O a s t v} (h : Eval (wideStep O) a s t v) (w : BitString) :
    Eval (wideStep O) (renameCmd spareSecond a) (liftState (keepSecond w) s) t
      (liftState (keepSecond w) v) := by
  have op (p : WideOp) (u : File × BitString) :
      wideStep O (renameOp spareSecond p) (liftState (keepSecond w) u) =
      ((wideStep O p u).1,liftState (keepSecond w) (wideStep O p u).2) := by
    cases p <;> simp [wideStep,perform,renameOp,liftState,protect_get,protect_put]
    split <;> simp
  induction h with
  | pass => exact .pass _
  | act p s =>
    simpa only [renameCmd,op] using Eval.act (perform := wideStep O)
      (renameOp spareSecond p) (liftState (keepSecond w) s)
  | seq _ _ l r => exact .seq l r
  | @test p s bit u a b i v res arm ih =>
    apply Eval.test ((op p s).trans (by rw [res]))
    cases bit <;> exact ih
  | stop res => exact .stop ((op _ _).trans (by rw [res]))
  | again res _ _ l r => exact .again ((op _ _).trans (by rw [res])) l r

def framePush : Wide := .loop false (.empty 1)
  (.seq (.test (.pop 1) (.act (.push 0 true)) (.act (.push 0 false))) (.act (.push 0 true)))

theorem frame_push (O : Oracle) (w tail : BitString) (f : File) :
    WideRun O framePush (plain (cells tail (cells w f))) (4*w.length+1)
      (plain (cells (literalBits w.reverse ++ tail) (cells [] f))) := by
  induction w generalizing tail with
  | nil => exact .stop rfl
  | cons b w ih =>
    have body : WideRun O (.seq (.test (.pop 1) (.act (.push 0 true)) (.act (.push 0 false))) (.act (.push 0 true)))
        (plain (cells tail (cells (b::w) f))) 3 (plain (cells (true::b::tail) (cells w f))) := by
      have read : WideRun O (.test (.pop 1) (.act (.push 0 true)) (.act (.push 0 false)))
          (plain (cells tail (cells (b::w) f))) 2 (plain (cells (b::tail) (cells w f))) := by
        cases b <;> exact .test rfl (.act _ _)
      exact .seq read (.act _ _)
    rw [List.length_cons,show 4*(w.length+1)+1 = 3+(4*w.length+1)+1 by omega]
    simpa [literal_append,List.append_assoc,literalBits] using
      Eval.again (perform := wideStep O) (p := PortOp.empty 1) (on := false) rfl body (ih _)

/-- Reverse the first field into a separate register, then prefix it to
the retained second field bit by bit. -/
def framePair : Wide :=
  .seq (shift (move 0 1)) (.seq (move 0 1) (.seq (renameCmd spareSecond (move 1 0))
    (.seq (.act (.push 0 false)) framePush)))

def encodedPair {A B} (a : A → BitString) (b : B → BitString) (p : A × B) := frame (a p.1) (b p.2)

def boolBits : Bool → BitString | true => [true] | false => []

def identityMap {A} (e : A → BitString) : PolyMap e e (fun _ x => x) where
  code := .pass
  budget := linearCost 1 1
  polynomial := linearCost_poly _ _
  correct O x n h := ⟨1,by unfold linearCost; omega,.pass _⟩

def constantMap {A B} (e : A → BitString) (d : B → BitString) (b : B) :
    PolyMap e d (fun _ _ => b) where
  code := .seq (clearCell 0) (prepend 0 (d b))
  budget := linearCost 2 (2*(d b).length+2)
  polynomial := linearCost_poly _ _
  correct O x n hx := by
    have a := clear_first O (e x) blank []
    have c := prepend_first O (d b) [] blank []
    simp only [List.append_nil] at c
    exact ⟨_,by unfold linearCost; omega,.seq a c⟩

def tagMap (bit : Bool) : PolyMap id id (fun _ (x : BitString) => bit::x) where
  code := .act (.push 0 bit)
  budget := linearCost 1 2
  polynomial := linearCost_poly _ _
  correct O x n hx := ⟨1,by simp only [id_eq,List.length_cons,linearCost] at *; omega,.act _ _⟩

def tailMap : PolyMap id id (fun _ (x : BitString) => x.tail) where
  code := .act (.pop 0)
  budget := linearCost 1 1
  polynomial := linearCost_poly _ _
  correct O x n hx := by
    cases x <;> exact ⟨1,by simp_all [linearCost] <;> omega,.act _ _⟩

def pullHead (r : Nat) : Wide := .test (.pop r) (.act (.push 1 true)) (.act (.push 1 false))

def parseFirst : Wide := .loop true (.pop 0) (pullHead 0)

theorem parse_first (O : Oracle) (w x acc : BitString) (f : File) :
    WideRun O parseFirst (plain (cells (frame w x) (cells acc f))) (3*w.length+1)
      (plain (cells x (cells (w.reverse++acc) f))) := by
  induction w generalizing acc with
  | nil => exact .stop rfl
  | cons b w ih =>
    have one : WideRun O (pullHead 0) (plain (cells (b::frame w x) (cells acc f))) 2
        (plain (cells (frame w x) (cells (b::acc) f))) := by
      cases b <;> exact .test rfl (.act _ _)
    rw [List.length_cons,show 3*(w.length+1)+1 = 2+(3*w.length+1)+1 by omega]
    simpa [List.append_assoc] using Eval.again (perform := wideStep O)
      (p := PortOp.pop 0) (on := true) rfl one (ih (b::acc))

def firstMap {A B} (e : A → BitString) (d : B → BitString) :
    PolyMap (encodedPair e d) e (fun _ x => x.1) where
  code := .seq parseFirst (.seq (clearCell 0) (move 1 0))
  budget := linearCost 9 3
  polynomial := linearCost_poly _ _
  correct O x n hx := by
    obtain ⟨u,v⟩ := x
    have p := parse_first O (e u) (d v) [] blank
    have a := clear_first O (d v) (cells (e u).reverse blank) []
    have b := move_second O [] (e u).reverse blank []
    simp only [List.append_nil,List.length_reverse,List.reverse_reverse,blank_uncons] at p b
    refine ⟨_,?_,.seq p (.seq a b)⟩
    simp only [encodedPair,frame_length,linearCost] at *
    omega

def skipFirst : Wide := .loop true (.pop 0) (.act (.pop 0))

theorem skip_first (O : Oracle) (w x : BitString) :
    WideRun O skipFirst (single (frame w x)) (2*w.length+1) (single x) := by
  induction w with
  | nil => exact .stop rfl
  | cons b w ih =>
    rw [List.length_cons,show 2*(w.length+1)+1 = 1+(2*w.length+1)+1 by omega]
    exact .again rfl (.act _ _) ih

def secondMap {A B} (e : A → BitString) (d : B → BitString) :
    PolyMap (encodedPair e d) d (fun _ x => x.2) where
  code := skipFirst
  budget := linearCost 1 0
  polynomial := linearCost_poly _ _
  correct O x n hx := ⟨_,by simpa [encodedPair,frame_length,linearCost] using hx,skip_first O _ _⟩

end StackCode

namespace StackCode

theorem frame_pair_run (O : Oracle) (x y : BitString) :
    WideRun O framePair (plain (cells x (cells y blank)))
      ((3*y.length+1)+((3*x.length+1)+((3*y.length+1)+(1+(4*x.length+1))))) (single (frame x y)) := by
  have a := shift_run (move_first O y [] blank []) x
  have b := move_first O x [] (cells y.reverse blank) []
  have c := protect_run (move_second O [] y.reverse blank []) x.reverse
  have e := frame_push O x.reverse (false::y) blank
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil,blank_uncons] at a b c e
  rw [frame_eq_literals]
  exact .seq a (.seq b (.seq c (.seq (.act _ _) e)))

def PolyMap.pair {A B C} {a : A → BitString} {b : B → BitString} {c : C → BitString}
    {f : Oracle → A → B} {g : Oracle → A → C} (l : PolyMap a b f) (r : PolyMap a c g) :
    PolyMap a (encodedPair b c) (fun O x => (f O x,g O x)) where
  code := .seq duplicate (.seq (shift r.code) (.seq (renameCmd spareSecond l.code) framePair))
  budget n := linearCost 15 12 (n+l.budget n+r.budget n)
  polynomial := polyBound_comp (linearCost_poly _ _)
    (polyBound_add (polyBound_add polyBound_id l.polynomial) r.polynomial)
  correct O x n hx := by
    obtain ⟨i,hi,li⟩ := l.correct O x n hx
    obtain ⟨j,hj,rj⟩ := r.correct O x n hx
    have dup := duplicate_run O (a x)
    have rg := shift_run rj (a x)
    have lf := protect_run li (c (g O x))
    have both := frame_pair_run O (b (f O x)) (c (g O x))
    refine ⟨_,?_,.seq dup (.seq rg (.seq lf both))⟩
    simp only [linearCost,encodedPair,frame_length]
    omega

def PolyMap.cond {A B} {a : A → BitString} {b : B → BitString}
    {p : Oracle → A → Bool} {f g : Oracle → A → B}
    (test : PolyMap a boolBits p) (l : PolyMap a b f) (r : PolyMap a b g) :
    PolyMap a b (fun O x => if p O x then f O x else g O x) where
  code := .seq duplicate (.seq (shift test.code) (.test (.pop 1) l.code r.code))
  budget n := 10*n+4+test.budget n+l.budget n+r.budget n
  polynomial := polyBound_add (polyBound_add (polyBound_add (linearCost_poly 10 4) test.polynomial)
    l.polynomial) r.polynomial
  correct O x n hx := by
    obtain ⟨i,hi,guard⟩ := test.correct O x n hx
    have head := shift_run guard (a x)
    have dup := duplicate_run O (a x)
    cases h : p O x with
    | false =>
      obtain ⟨j,hj,body⟩ := r.correct O x n hx
      rw [h] at head
      have pop : wideStep O (.pop 1) (liftState (cells (a x)) (single (boolBits false))) =
          (false,single (a x)) := by simp [liftState,single,boolBits,wideStep,perform,plain,blank]
      refine ⟨_,?_,.seq dup (.seq head (.test pop body))⟩
      simp only [Bool.false_eq_true,if_false]
      omega
    | true =>
      obtain ⟨j,hj,body⟩ := l.correct O x n hx
      rw [h] at head
      have pop : wideStep O (.pop 1) (liftState (cells (a x)) (single (boolBits true))) =
          (true,single (a x)) := by simp [liftState,single,boolBits,wideStep,perform,plain]
      refine ⟨_,?_,.seq dup (.seq head (.test pop body))⟩
      simp only [if_true]
      omega

def PolyMap.adapt {A B X Y} {e : A → BitString} {d : B → BitString}
    {ex : X → BitString} {dy : Y → BitString} {f : Oracle → A → B}
    (m : PolyMap e d f) (input : X → A) (g : Oracle → X → Y)
    (src : ∀ x, ex x = e (input x)) (dst : ∀ O x, dy (g O x) = d (f O (input x))) :
    PolyMap ex dy g where
  code := m.code
  budget := m.budget
  polynomial := m.polynomial
  correct O x n h := by rw [src] at h ⊢; rw [dst]; exact m.correct _ _ _ h

def nilMap : PolyMap id boolBits (fun _ (x : BitString) => x.isEmpty) where
  code := .test (.empty 0) (.act (.push 0 true)) (clearCell 0)
  budget := linearCost 2 3
  polynomial := linearCost_poly _ _
  correct O x n hx := by
    cases x with
    | nil => exact ⟨2,by simp [linearCost,boolBits],.test rfl (.act _ _)⟩
    | cons b bs =>
      refine ⟨_,?_,.test (bit := false) rfl (clear_first O (b::bs) blank [])⟩
      simp [linearCost,boolBits] at *; omega

def headMap : PolyMap id boolBits (fun _ (x : BitString) => x.headD false) where
  code := .test (.pop 0) (.seq (clearCell 0) (.act (.push 0 true))) (clearCell 0)
  budget := linearCost 2 4
  polynomial := linearCost_poly _ _
  correct O x n hx := by
    cases x with
    | nil => exact ⟨2,by simp [linearCost,boolBits],.test rfl (clear_first O [] blank [])⟩
    | cons bit x =>
      have z := clear_first O x blank []
      cases bit
      · exact ⟨_,by simp [linearCost,boolBits] at *; omega,.test rfl z⟩
      · exact ⟨_,by simp [linearCost,boolBits] at *; omega,.test rfl (.seq z (.act _ _))⟩

/-- A stream of writes reverses a work stack into the query port. The port
is empty on return, including after a negative answer. -/
def sendPort : Wide := .loop false (.empty 1) (.test (.pop 1) (.act (.emit true)) (.act (.emit false)))

theorem send_port (O : Oracle) (w q : BitString) :
    WideRun O sendPort (cells [] (cells w blank),q) (3*w.length+1) (cells [] blank,w.reverse++q) := by
  induction w generalizing q with
  | nil => exact .stop (by simp [wideStep,perform,blank])
  | cons b w ih =>
    have body : WideRun O (.test (.pop 1) (.act (.emit true)) (.act (.emit false)))
        (cells [] (cells (b::w) blank),q) 2 (cells [] (cells w blank),b::q) := by
      cases b <;> exact .test rfl (.act _ _)
    rw [List.length_cons,show 3*(w.length+1)+1 = 2+(3*w.length+1)+1 by omega]
    simpa [List.append_assoc] using Eval.again (perform := wideStep O) (on := false)
      (p := PortOp.empty 1) rfl body (ih (b::q))

def answerMap : PolyMap id boolBits (fun O x => O x) where
  code := .seq (move 0 1) (.seq sendPort (.test .ask (.act (.push 0 true)) .pass))
  budget := linearCost 6 5
  polynomial := linearCost_poly _ _
  correct O x n hx := by
    have a := move_first O x [] blank []
    have b := send_port O x.reverse []
    simp only [List.append_nil,List.length_reverse,List.reverse_reverse,blank_uncons] at a b
    cases h : O x with
    | false =>
      have ask : wideStep O .ask (blank,x) = (false,single []) := by simp [wideStep,perform,h,single]
      exact ⟨_,by simp [linearCost,boolBits] at *; omega,.seq a (.seq b (.test ask (.pass _)))⟩
    | true =>
      have ask : wideStep O .ask (blank,x) = (true,single []) := by simp [wideStep,perform,h,single]
      exact ⟨_,by simp [linearCost,boolBits] at *; omega,.seq a (.seq b (.test ask (.act _ _)))⟩

end StackCode

namespace StackCode

def initializeBank (n : Nat) : Low :=
  let burn := fun k => Nat.rec .pass (fun _ prev => Command.seq prev (.act (.push .input false))) k
  .seq (.loop false (.empty .input) (transferBit .input .a))
    (.seq (burn (n+1)) (.loop false (.empty .a)
      (.seq (transferBit .a .input) (.act (.push .input true)))))

def lowReverse := Command.loop false (PortOp.empty Slot.input) (transferBit .input .a)

theorem low_reverse (O : Oracle) (x a : BitString) :
    RunLow O lowReverse (work x a [] []) (3*x.length+1) (work [] (x.reverse++a) [] []) := by
  induction x generalizing a with
  | nil => exact .stop rfl
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = 2+(3*x.length+1)+1 by omega]
    simpa [List.append_assoc] using Eval.again (perform := physicalStep O) (on := false)
      (p := PortOp.empty Slot.input) rfl (transfer_to_a O b x a [] []) (ih (b::a))

theorem low_zeros (O : Oracle) (k : Nat) (a : BitString) :
    RunLow O (Nat.rec .pass (fun _ prev => Command.seq prev (.act (.push .input false))) k)
      (work [] a [] []) (k+1) (work (List.replicate k false) a [] []) := by
  induction k with
  | zero => exact .pass _
  | succ k ih => exact .seq ih (.act _ _)

theorem low_frame (O : Oracle) (x a : BitString) :
    RunLow O (.loop false (.empty .a) (.seq (transferBit .a .input) (.act (.push .input true))))
      (work x a [] []) (4*a.length+1) (work (literalBits a.reverse++x) [] [] []) := by
  induction a generalizing x with
  | nil => exact .stop rfl
  | cons b a ih =>
    rw [List.length_cons,show 4*(a.length+1)+1 = (2+1)+(4*a.length+1)+1 by omega]
    simpa [List.append_assoc,literal_append,literalBits] using Eval.again (perform := physicalStep O)
      (p := PortOp.empty Slot.a) (on := false) rfl
      (Eval.seq (transfer_to_input O b x a [] []) (Eval.act _ _)) (ih (true::b::x))

theorem pack_empty (n : Nat) : pack (List.replicate n []) = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,pack,frame,ih]

theorem packed_single (n : Nat) (x : BitString) :
    bankBits (restrictBank n (cells x blank)) = frame x (List.replicate n false) := by
  rw [bankBits,List.ofFn_succ]
  simp only [pack,restrictBank,Fin.val_zero,cells_zero,Fin.val_succ,cells_succ]
  simp [blank,pack_empty]

theorem initialize_run (O : Oracle) (n : Nat) (x : BitString) :
    RunLow O (initializeBank n) (work x [] [] []) (7*x.length+n+4)
      (encoded (liftState (restrictBank n) (single x)) []) := by
  have a := low_reverse O x []
  have b := low_zeros O (n+1) x.reverse
  have c := low_frame O (List.replicate (n+1) false) x.reverse
  simp only [List.append_nil,List.length_reverse,List.reverse_reverse] at a c
  have joined := Eval.seq a (Eval.seq b c)
  rw [show 7*x.length+n+4 = 3*x.length+1+(n+1+1+(4*x.length+1)) by omega]
  simpa [initializeBank,encoded,liftState,single,packed_single,frame_eq_literals,List.replicate_succ] using joined

def extractAnswer : Low := .test (.pop .input) (.act (.push .a true)) .pass

def wideProgram (c : Wide) : Machine :=
  let n := limit c
  program (.seq (initializeBank n) (.seq (lower (renameCmd (addressOf n) c)) extractAnswer))

def wideTime (c : Wide) (x t : Nat) :=
  let n := limit c
  let rows := image (.seq (initializeBank n) (.seq (lower (renameCmd (addressOf n) c)) extractAnswer))
  ((7*x+n+4 + t*(5*(2*x+1+n+2*t)+7) + 2)+3)*stride rows+1

theorem wide_program_runs {O c x t b} (h : WideRun O c (single x) t (single (boolBits b))) :
    run O (wideProgram c) (wideTime c x.length t) x = some b := by
  let n := limit c
  have high := restrict_run h (n := n) (by dsimp [n]; omega)
  obtain ⟨j,hj,low⟩ := lower_exec high (2*x.length+1+n+2*t) (by
    simp [single,liftState,packed_single,frame_length])
  have ini := initialize_run O n x
  let terminal : LowState := if b then work (true :: false :: List.replicate n false) [true] [] []
                              else work (List.replicate n false) [] [] []
  have endRun : RunLow O extractAnswer (encoded (liftState (restrictBank n) (single (boolBits b))) []) 2 terminal := by
    simp only [encoded,liftState,single,packed_single]
    cases b
    · exact .test rfl (.pass _)
    · exact .test rfl (.act _ _)
  have whole := Eval.seq ini (Eval.seq low endRun)
  have inv : (!terminal.1.a.isEmpty) = b := by cases b <;> rfl
  have done := (compiled_answer whole).trans (congrArg some inv)
  apply run_mono done
  unfold wideTime
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  dsimp [n] at hj
  omega

end StackCode

namespace StackCode

def loose : BitString → BitString × BitString
  | [] => ([],[])
  | false::xs => ([],xs)
  | [true] => ([false],[])
  | true::b::xs => (b::(loose xs).1,(loose xs).2)

theorem loose_frame (w x : BitString) : loose (frame w x) = (w,x) := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [frame,loose,ih]

theorem loose_size (z : BitString) : (loose z).1.length+(loose z).2.length ≤ z.length := by
  induction z using loose.induct <;> simp_all [loose]
  omega

theorem parse_loose (O : Oracle) (z acc : BitString) (f : File) :
    WideRun O parseFirst (plain (cells z (cells acc f))) (3*(loose z).1.length+1)
      (plain (cells (loose z).2 (cells ((loose z).1.reverse++acc) f))) := by
  induction z using loose.induct generalizing acc with
  | case1 | case2 => exact .stop rfl
  | case3 =>
    exact .again (i := 2) (j := 1) rfl (.test (bit := false) rfl (.act _ _)) (.stop rfl)
  | case4 bit z ih =>
    have read : WideRun O (pullHead 0) (plain (cells (bit::z) (cells acc f))) 2
        (plain (cells z (cells (bit::acc) f))) := by cases bit <;> exact .test rfl (.act _ _)
    simp only [loose,List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [show 3*((loose z).1.length+1)+1 = 2+(3*(loose z).1.length+1)+1 by omega]
    exact .again rfl read (ih _)

def rawFirstMap : PolyMap id id (fun _ x => (loose x).1) where
  code := .seq parseFirst (.seq (clearCell 0) (move 1 0))
  budget := linearCost 9 3
  polynomial := linearCost_poly _ _
  correct O x n hx := by
    have p := parse_loose O x [] blank
    have c := clear_first O (loose x).2 (cells (loose x).1.reverse blank) []
    have r := move_second O [] (loose x).1.reverse blank []
    simp only [List.append_nil,List.length_reverse,List.reverse_reverse,blank_uncons] at p r
    refine ⟨_,?_,.seq p (.seq c r)⟩
    have := loose_size x
    simp only [id_eq,linearCost] at *
    omega

theorem skip_loose (O : Oracle) (z : BitString) :
    WideRun O skipFirst (single z) (2*(loose z).1.length+1) (single (loose z).2) := by
  induction z using loose.induct with
  | case1 | case2 => exact .stop rfl
  | case3 => exact .again (i := 1) (j := 1) rfl (.act _ _) (.stop rfl)
  | case4 bit z ih =>
    simp only [loose,List.length_cons]
    rw [show 2*((loose z).1.length+1)+1 = 1+(2*(loose z).1.length+1)+1 by omega]
    exact .again rfl (.act _ _) ih

def rawSecondMap : PolyMap id id (fun _ x => (loose x).2) where
  code := skipFirst
  budget := linearCost 3 1
  polynomial := linearCost_poly _ _
  correct O x n hx := ⟨_,by have := loose_size x; unfold linearCost; dsimp only [id_eq] at *; omega,
    skip_loose O x⟩

def validFrame : BitString → Bool
  | [] | [true] => false
  | false::_ => true
  | true::_::z => validFrame z

theorem unframe_as_loose (z : BitString) :
    unframe z = if validFrame z then some (loose z) else none := by
  induction z using loose.induct with
  | case1 | case2 | case3 => rfl
  | case4 b z ih => simp [unframe,validFrame,loose,ih]

def validateBody : Wide := .test (.pop 0) (.act (.pop 0)) (.seq (clearCell 0) (.act (.push 1 true)))
def validate : Wide := .loop false (.empty 0) validateBody

theorem validate_run (O : Oracle) (z : BitString) :
    ∃ t ≤ 4*z.length+1, WideRun O validate (single z) t (plain (cells [] (cells (boolBits (validFrame z)) blank))) := by
  induction z using loose.induct with
  | case1 => exact ⟨1,by decide,.stop (by simp [wideStep,perform,plain,single,validFrame,boolBits,blank])⟩
  | case2 z =>
    have c := clear_first O z blank []
    have body : WideRun O validateBody (single (false::z)) (2*z.length+1+1+1)
        (plain (cells [] (cells [true] blank))) := .test (i := (2*z.length+1)+1) rfl (.seq c (.act _ _))
    exact ⟨_,by simp; omega,.again rfl body (.stop rfl)⟩
  | case3 =>
    refine ⟨4,by decide,.again (i := 2) (j := 1) (perform := wideStep O) rfl (.test (bit := true) rfl (.act _ _)) (.stop ?_)⟩
    simp [wideStep,perform,plain,single,validFrame,boolBits,blank]
  | case4 b z ih =>
    obtain ⟨t,ht,run⟩ := ih
    exact ⟨_,by simp; omega,.again rfl (.test (bit := true) rfl (.act _ _)) run⟩

def validMap : PolyMap id boolBits (fun _ x => validFrame x) where
  code := .seq validate (move 1 0)
  budget := linearCost 4 6
  polynomial := linearCost_poly _ _
  correct O x n hx := by
    obtain ⟨t,ht,r⟩ := validate_run O x
    have m := move_second O [] (boolBits (validFrame x)) blank []
    cases h : validFrame x <;> rw [h] at r m <;>
      refine ⟨_,?_,.seq r (by simpa [boolBits,single,plain] using m)⟩ <;>
      simp [linearCost,boolBits] at * <;> omega

def concatMap : PolyMap (encodedPair id id) id (fun _ x => x.1++x.2) where
  code := .seq parseFirst (move 1 0)
  budget := linearCost 8 2
  polynomial := linearCost_poly _ _
  correct O x n hx := by
    obtain ⟨a,b⟩ := x
    have p := parse_first O a b [] blank
    have m := move_second O b a.reverse blank []
    simp only [List.append_nil,List.length_reverse,List.reverse_reverse,blank_uncons] at p m
    refine ⟨_,?_,.seq p m⟩
    simp [linearCost,encodedPair,frame_length] at *; omega

/-- Word expressions are finite circuit descriptions. Each constructor is
compiled by the register library, including both arms of an oracle branch. -/
inductive Term where
  | arg | lit (w : BitString) | cons (b : Bool) (x : Term) | tail (x : Term)
  | pair (x y : Term) | cat (x y : Term) | fst (x : Term) | snd (x : Term)
  | select (x yes no : Term) | nonempty (x yes no : Term)
  | valid (x yes no : Term) | oracle (x yes no : Term) | sub (x f : Term)

def Term.value (O : Oracle) : Term → BitString → BitString
  | .arg, x => x
  | .lit w, _ => w
  | .cons b a, x => b::a.value O x
  | .tail a, x => (a.value O x).tail
  | .pair a b, x => frame (a.value O x) (b.value O x)
  | .cat a b, x => a.value O x ++ b.value O x
  | .fst a, x => (loose (a.value O x)).1
  | .snd a, x => (loose (a.value O x)).2
  | .select a b c, x => if (a.value O x).headD false then b.value O x else c.value O x
  | .nonempty a b c, x => if (a.value O x).isEmpty then c.value O x else b.value O x
  | .valid a b c, x => if validFrame (a.value O x) then b.value O x else c.value O x
  | .oracle a b c, x => if O (a.value O x) then b.value O x else c.value O x
  | .sub a f,x => f.value O (a.value O x)

def Term.map : (t : Term) → PolyMap id id (fun O => t.value O)
  | .arg => identityMap id
  | .lit w => constantMap id id w
  | .cons b a => a.map.comp (tagMap b)
  | .tail a => a.map.comp tailMap
  | .pair a b => (a.map.pair b.map).adapt id _ (fun _ => rfl) (fun _ _ => rfl)
  | .cat a b => (a.map.pair b.map).comp concatMap
  | .fst a => a.map.comp rawFirstMap
  | .snd a => a.map.comp rawSecondMap
  | .select a b c => (a.map.comp headMap).cond b.map c.map
  | .nonempty a b c => (a.map.comp nilMap).cond c.map b.map
  | .valid a b c => (a.map.comp validMap).cond b.map c.map
  | .oracle a b c => (a.map.comp answerMap).cond b.map c.map
  | .sub a f => a.map.comp f.map

end StackCode

namespace StackCode

def branchingBits {S B} (e : S → BitString) (d : B → BitString) : Sum S B → BitString
  | .inl s => true::e s
  | .inr b => false::d b

/-- A terminating sequence of rounds with an explicit bound on the size of
each visited configuration, including the last one. -/
inductive Trajectory {S B} (e : S → BitString) (next : S → Sum S B) (cap : Nat) :
    S → Nat → B → Prop where
  | done (small : (e s).length ≤ cap) (last : next s = .inr b) : Trajectory e next cap s 1 b
  | more (small : (e s).length ≤ cap) (advance : next s = .inl u)
      (rest : Trajectory e next cap u t b) : Trajectory e next cap s (t+1) b

def iterateBody (round : Wide) : Wide := .loop true (.pop 0) round

theorem trajectory_run {S B} {e : S → BitString} {d : B → BitString} {f : Oracle → S → Sum S B}
    (round : PolyMap e (branchingBits e d) f) {O s n b cap}
    (h : Trajectory e (f O) cap s n b) :
    ∃ t, t+(d b).length ≤ n*(round.budget cap+1)+1 ∧
      WideRun O (iterateBody round.code) (single (true::e s)) t (single (d b)) := by
  induction h with
  | done small last =>
    obtain ⟨i,hi,run⟩ := round.correct _ _ _ small
    rw [last] at run hi
    simp only [branchingBits,List.length_cons] at hi
    exact ⟨_,by omega,.again rfl run (.stop rfl)⟩
  | more small advance rest ih =>
    obtain ⟨i,hi,l⟩ := round.correct _ _ _ small
    obtain ⟨j,hj,r⟩ := ih
    rw [advance] at l hi
    refine ⟨_,?_,.again rfl l r⟩
    rw [Nat.succ_mul]; omega

def expBound (f : Nat → Nat) := ∃ c k, ∀ n, f n ≤ 2^poly c k n

theorem exp_of_poly {f} (h : PolyBound f) : expBound f := by
  obtain ⟨c,k,h⟩ := h
  exact ⟨c,k,fun n => (h n).trans (Nat.le_of_lt Nat.lt_two_pow_self)⟩

theorem exp_mul {f g} (hf : expBound f) (hg : expBound g) : expBound (fun n => f n*g n) := by
  obtain ⟨a,i,ha⟩ := hf
  obtain ⟨b,j,hb⟩ := hg
  obtain ⟨c,k,h⟩ := polyBound_add (f := poly a i) (g := poly b j)
    ⟨a,i,fun _ => Nat.le_refl _⟩ ⟨b,j,fun _ => Nat.le_refl _⟩
  refine ⟨c,k,fun n => (Nat.mul_le_mul (ha n) (hb n)).trans ?_⟩
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (h n)

theorem exp_add {f g} (hf : expBound f) (hg : expBound g) : expBound (fun n => f n+g n) := by
  obtain ⟨a,i,ha⟩ := hf
  obtain ⟨b,j,hb⟩ := hg
  obtain ⟨c,k,h⟩ := polyBound_add (f := poly a i) (g := poly b j)
    ⟨a,i,fun _ => Nat.le_refl _⟩ ⟨b,j,fun _ => Nat.le_refl _⟩
  obtain ⟨d,m,hd⟩ := polyBound_add (f := poly c k) ⟨c,k,fun _ => Nat.le_refl _⟩ (polyBound_const 1)
  refine ⟨d,m,fun n => ?_⟩
  have le : poly a i n + poly b j n ≤ poly c k n := h n
  have la := Nat.pow_le_pow_right (n := 2) (by decide) (show poly a i n ≤ poly c k n by omega)
  have lb := Nat.pow_le_pow_right (n := 2) (by decide) (show poly b j n ≤ poly c k n by omega)
  have u := ha n
  have v := hb n
  calc f n+g n ≤ 2^(poly c k n+1) := by rw [Nat.pow_succ 2]; omega
       _ ≤ _ := Nat.pow_le_pow_right (by decide) (hd n)

theorem exp_poly_comp {f g} (hf : PolyBound f) (hg : expBound g) : expBound (fun n => f (g n)) := by
  obtain ⟨c,k,h⟩ := hf
  have base := exp_add hg (exp_of_poly (polyBound_const 1))
  have pow (j : Nat) : expBound (fun n => (g n+1)^j) := by
    induction j with
    | zero => exact exp_of_poly (polyBound_const 1)
    | succ j ih => exact exp_mul ih base
  obtain ⟨a,b,hm⟩ := exp_mul (exp_of_poly (polyBound_const c)) (pow k)
  exact ⟨a,b,fun n => (h _).trans (hm n)⟩

theorem exp_wideTime (c : Wide) {f : Nat → Nat} (hf : expBound f) :
    expBound (fun n => wideTime c n (f n)) := by
  unfold wideTime
  dsimp only
  repeat first | apply exp_add | apply exp_mul | exact exp_of_poly (polyBound_const _)
               | exact exp_of_poly polyBound_id | exact hf

def loopProgram {S} {e : S → BitString} {init : Oracle → BitString → S}
    {f : Oracle → S → Sum S Bool} (start : PolyMap id e init)
    (round : PolyMap e (branchingBits e boolBits) f) : Wide :=
  .seq start.code (.seq (.act (.push 0 true)) (iterateBody round.code))

def DecidesInEXP (O : Oracle) (M : Machine) (L : Language) : Prop :=
  ∃ c k, ∀ x : BitString, run O M (2 ^ poly c k x.length) x = some (L x)

theorem loopProgram_decidesInEXP {S} {e : S → BitString} {init : Oracle → BitString → S}
    {f : Oracle → S → Sum S Bool} (start : PolyMap id e init)
    (round : PolyMap e (branchingBits e boolBits) f) (O : Oracle) (L : Language)
    {space time : Nat → Nat} (hs : expBound space) (ht : expBound time)
    (cert : ∀ x : BitString, ∃ t ≤ time x.length, Trajectory e (f O) (space x.length) (init O x) t (L x)) :
    DecidesInEXP O (wideProgram (loopProgram start round)) L := by
  let c := loopProgram start round
  let cost (n : Nat) := start.budget n+1+(time n*(round.budget (space n)+1)+1)
  have hc : expBound cost := exp_add (exp_add (exp_of_poly start.polynomial) (exp_of_poly (polyBound_const 1)))
    (exp_add (exp_mul ht (exp_add (exp_poly_comp round.polynomial hs) (exp_of_poly (polyBound_const 1))))
      (exp_of_poly (polyBound_const 1)))
  obtain ⟨a,k,limitTime⟩ := exp_wideTime c hc
  refine ⟨a,k,fun x => ?_⟩
  obtain ⟨u,hu,hstart⟩ := start.correct O x x.length (Nat.le_refl _)
  obtain ⟨n,hn,path⟩ := cert x
  obtain ⟨v,hv,hend⟩ := trajectory_run round path
  have run : WideRun O c (single x) (u+(1+v)) (single (boolBits (L x))) :=
    .seq hstart (.seq (.act _ _) hend)
  apply run_mono (wide_program_runs run)
  apply Nat.le_trans _ (limitTime x.length)
  have bound := Nat.mul_le_mul_right (round.budget (space x.length)+1) hn
  have small : u+(1+v) ≤ cost x.length := by dsimp [cost]; omega
  unfold wideTime
  dsimp only
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  exact Nat.mul_le_mul small (Nat.add_le_add_right (Nat.mul_le_mul_left 5
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 small) _)) _)

end StackCode

namespace StackCode

def ones (n : Nat) := List.replicate n true
abbrev nilT := Term.lit []
def natT (n : Nat) := Term.lit (ones n)
def litBool (b : Bool) := Term.lit (boolBits b)

def recordT : List Term → Term
  | [] => nilT
  | t::ts => .pair t (recordT ts)

def fieldT (t : Term) : Nat → Term
  | 0 => .fst t
  | n+1 => fieldT (.snd t) n

theorem record_value (O : Oracle) (x : BitString) (ts : List Term) :
    (recordT ts).value O x = pack (ts.map (fun t => t.value O x)) := by
  induction ts <;> simp_all [recordT,Term.value,pack,nilT]

theorem field_value (O : Oracle) (x : BitString) (t : Term) (ws : List BitString)
    (i : Nat) (h : t.value O x = pack ws) :
    (fieldT t i).value O x = ws[i]?.getD [] := by
  induction i generalizing t ws with
  | zero => cases ws <;> simp [fieldT,Term.value,h,pack,loose_frame,loose]
  | succ i ih =>
    cases ws with
    | nil => exact ih _ [] (by simp [Term.value,h,pack,loose])
    | cons w ws => exact ih _ ws (by simp [Term.value,h,pack,loose_frame])

def choose (key : Term) (fallback : Term) : List Term → Term
  | [] => fallback
  | a::alts => .nonempty key (choose (.tail key) fallback alts) a

theorem choose_value (O : Oracle) (x : BitString) (key fallback : Term) (alts : List Term) (i : Nat)
    (h : key.value O x = ones i) :
    (choose key fallback alts).value O x = (alts[i]?.getD fallback).value O x := by
  induction alts generalizing i key with
  | nil => simp [choose]
  | cons w ws ih =>
    cases i with
    | zero => simp [choose,Term.value,h,ones]
    | succ i =>
      simpa [choose,Term.value,h,ones,List.replicate_succ] using
        ih (.tail key) i (by simp [Term.value,h,ones,List.replicate_succ])

/-- Registers of the simulated processor. The two mode arguments are unary. -/
structure Image (α : Type) where
  tag : α
  u : α
  v : α
  code : α
  past : α
  input : α
  a : α
  b : α
  port : α

def Image.fields {α} (g : Image α) := [g.tag,g.u,g.v,g.code,g.past,g.input,g.a,g.b,g.port]

def Image.read (t : Term) : Image Term :=
  ⟨fieldT t 0,fieldT t 1,fieldT t 2,fieldT t 3,fieldT t 4,fieldT t 5,
    fieldT t 6,fieldT t 7,fieldT t 8⟩

def modeWords : Mode → Nat × Nat × Nat
  | .boot => (0,0,0) | .service => (1,0,0) | .service2 => (2,0,0)
  | .loadTag => (3,0,0) | .loadBit => (4,0,0) | .emptyWitness => (5,0,0)
  | .opcode n => (6,n,0) | .operand n => (7,n,0) | .omit => (8,0,0)
  | .address n => (9,n,0) | .rewind n => (10,n,0) | .seek n k => (11,n,k)
  | .witnessTag => (12,0,0) | .witnessBit => (13,0,0)
  | .witnessWrite b => (14,b.toNat,0) | .witnessMark => (15,0,0)
  | .compareInput => (16,0,0) | .compareMark => (17,0,0) | .finishCompare => (18,0,0)
  | .answer b => (19,b.toNat,0)
  | .pad (.coefficient n) => (20,n,0) | .pad (.power n) => (21,n,0)
  | .pad (.multiply n m) => (22,n,m) | .pad (.unit n m) => (23,n,m)
  | .pad (.forward n m) => (24,n,m) | .pad (.tally n m) => (25,n,m)
  | .pad (.backward n m) => (26,n,m) | .pad (.ones n) => (27,n,0)
  | .pad .inputBit => (28,0,0) | .pad (.inputValue b) => (29,b.toNat,0)
  | .pad .inputTag => (30,0,0) | .pad .codeBit => (31,0,0)
  | .pad (.codeValue b) => (32,b.toNat,0) | .pad .codeTag => (33,0,0)

def guestImage (s : State) (q : BitString) : Image BitString :=
  let (tag,u,v) := modeWords s.mode
  ⟨ones tag, ones u, ones v, s.code,s.past,s.input,s.a,s.b,q⟩

def guestBits (s : State) (q : BitString) := pack (guestImage s q).fields

def go (g : Image Term) (tag : Nat) (u v : Term := nilT) : Term :=
  .cons true (recordT ({g with tag := natT tag, u := u,v := v}).fields)

def stopBit (b : Bool) : Term := .cons false (litBool b)

def popCase (src failed : Term) (k : Bool → Term → Term) : Term :=
  .nonempty src (.select src (k true src.tail) (k false src.tail)) failed

def readCode (g : Image Term) (k : Image Term → Bool → Term) : Term :=
  popCase g.code (stopBit false) fun bit rest =>
    k {g with code := rest, past := .cons bit g.past} bit

def nextLabel (g : Image Term) (bit : Bool) := go g (if bit then 9 else 8)

def guestOps (g : Image Term) : List Term := [
  stopBit false, stopBit true,
  .nonempty g.input (nextLabel g false) (nextLabel g true),
  popCase g.input (nextLabel g false) (fun b x => nextLabel {g with input := x} b),
  .nonempty g.a (nextLabel g false) (nextLabel g true),
  popCase g.a (nextLabel g false) (fun b x => nextLabel {g with a := x} b),
  .nonempty g.b (nextLabel g false) (nextLabel g true),
  popCase g.b (nextLabel g false) (fun b x => nextLabel {g with b := x} b),
  nextLabel {g with a := .cons false g.a} true,
  nextLabel {g with a := .cons true g.a} true,
  nextLabel {g with b := .cons false g.b} true,
  nextLabel {g with b := .cons true g.b} true,
  nextLabel {g with port := .cons false g.port} true,
  nextLabel {g with port := .cons true g.port} true,
  .oracle g.port (nextLabel {g with port := nilT} true) (nextLabel {g with port := nilT} false),
  nextLabel {g with input := .cons false g.input} true,
  nextLabel {g with input := .cons true g.input} true,
  go g 20]

def putCodeFrom (g : Image Term) (yes no : Nat) :=
  popCase g.code (stopBit false) fun b rest => go {g with code := rest} (if b then yes else no)

def putInputFrom (g : Image Term) (yes no : Nat) :=
  popCase g.input (stopBit false) fun b rest => go {g with input := rest} (if b then yes else no)

def saturatedOpcode (u : Term) := choose u (natT 19) (List.replicate 19 (.cons true u))

def guestBranches (g : Image Term) : List Term := [
  putCodeFrom g 1 6, putCodeFrom g 2 3, putCodeFrom g 12 5,
  putInputFrom g 4 0,
  popCase g.input (stopBit false) (fun b x => go {g with input := x,code := .cons b g.code} 3),
  popCase g.input (stopBit false) (fun b x => if b then stopBit false else go {g with input := x} 0),
  readCode g (fun s b => if b then go s 6 (saturatedOpcode g.u) else go s 7 g.u),
  choose g.u (stopBit false) (guestOps g),
  readCode g (fun s b => go s (if b then 8 else 9)),
  readCode g (fun s b => if b then go s 9 (.cons true g.u) else go s 10 g.u),
  popCase g.past (go g 11 g.u) (fun b p => go {g with past := p, code := .cons b g.code} 10 g.u),
  .nonempty g.u (readCode g (fun s b =>
    if b then go s 11 g.u g.v else choose g.v (go s 11 g.u (.cons true g.v))
      [go s 11 g.u (.cons true g.v),go s 11 g.u (.cons true g.v),go s 11 g.u.tail])) (go g 6),
  putInputFrom g 13 16,
  popCase g.input (stopBit false) (fun b x => go {g with input := x} 14 (natT b.toNat)),
  .select g.u (go {g with port := .cons true g.port} 15) (go {g with port := .cons false g.port} 15),
  go {g with a := .cons true g.a} 12,
  .nonempty g.input (go {g with input := g.input.tail} 17) (go g 18),
  .nonempty g.a (go {g with a := g.a.tail} 16) (stopBit false),
  .nonempty g.a (stopBit false) (.oracle g.port (go {g with port := nilT} 19 (natT 1))
    (go {g with port := nilT} 19)),
  .select g.u (stopBit true) (stopBit false),
  popCase g.code (stopBit false) (fun b c => if b then go {g with code := c} 20 (.cons true g.u)
    else go {g with code := c} 21 g.u),
  popCase g.code (stopBit false) (fun b c => go {g with code := c} (if b then 22 else 27) g.u),
  .nonempty g.u (go g 23 g.u.tail g.v) (go g 21 g.v),
  go g 24 g.u (.cons true g.v),
  popCase g.input (go g 26 g.u g.v) (fun b x => go {g with input := x, a := .cons b g.a} 25 g.u g.v),
  go g 24 g.u (.cons true g.v),
  popCase g.a (go g 22 g.u g.v) (fun b x => go {g with a := x,input := .cons b g.input} 26 g.u g.v),
  .nonempty g.u (go {g with port := .cons true g.port} 27 g.u.tail)
    (go {g with port := .cons false g.port} 28),
  popCase g.input (go {g with port := .cons false g.port} 31)
    (fun b x => go {g with input := x} 29 (natT b.toNat)),
  .select g.u (go {g with port := .cons true g.port} 30) (go {g with port := .cons false g.port} 30),
  go {g with port := .cons true g.port} 28,
  popCase g.code (.oracle g.port (go {g with port := nilT} 19 (natT 1)) (go {g with port := nilT} 19))
    (fun b c => go {g with code := c} 32 (natT b.toNat)),
  .select g.u (go {g with port := .cons true g.port} 33) (go {g with port := .cons false g.port} 33),
  go {g with port := .cons true g.port} 31]

def guestTick : Term :=
  let g := Image.read .arg
  choose g.tag (stopBit false) (guestBranches g)

end StackCode

namespace StackCode

def actionWord (O : Oracle) (q : BitString) : Action → BitString
  | .halt b => false :: boolBits b
  | .next s => true :: guestBits s q
  | .write b s => true :: guestBits s (b::q)
  | .ask y n => true :: guestBits (if O q then y else n) []

theorem image_field (i : Nat) (O : Oracle) (s : State) (q : BitString) :
    (fieldT .arg i).value O (guestBits s q) = ((guestImage s q).fields[i]?).getD [] :=
  field_value O _ _ _ i rfl

theorem guest_tick_at (O : Oracle) (s : State) (q : BitString) :
    guestTick.value O (guestBits s q) =
    ((guestBranches (Image.read .arg))[(modeWords s.mode).1]?.getD (stopBit false)).value O (guestBits s q) := by
  apply choose_value
  exact image_field 0 O s q

theorem saturated_value (O : Oracle) (u : Term) (x : BitString) (n : Nat)
    (h : u.value O x = ones n) : (saturatedOpcode u).value O x = ones (min 19 (n+1)) := by
  rw [saturatedOpcode,choose_value O x u _ _ n h,List.getElem?_replicate]
  split
  · rename_i small
    simp [Term.value,h,ones,Nat.min_eq_right (show n+1 ≤ 19 by omega),List.replicate_succ]
  · rename_i large
    simp [natT,Term.value,Nat.min_eq_left (show 19 ≤ n+1 by omega)]

theorem saturated_field (O : Oracle) (s : State) (q : BitString) :
    (saturatedOpcode (fieldT .arg 1)).value O (guestBits s q) = ones (min 19 ((modeWords s.mode).2.1+1)) :=
  saturated_value O _ _ _ (by simpa [guestImage,Image.fields] using image_field 1 O s q)

theorem guest_tick_correct (O : Oracle) (s : State) (q : BitString) :
    guestTick.value O (guestBits s q) = actionWord O q (step s) := by
  rcases s with ⟨⟨x,a,b⟩,m,c,p⟩
  rw [guest_tick_at]
  cases m
  case' boot | service | service2 | opcode _ | «omit» | address _ =>
    rcases c with _ | ⟨(_ | _), tail⟩
  case' loadTag | loadBit | emptyWitness | witnessTag | witnessBit | compareInput =>
    rcases x with _ | ⟨(_ | _), tail⟩
  case' rewind _ => rcases p with _ | ⟨(_ | _), tail⟩
  case' seek n k => cases n <;> rcases c with _ | ⟨(_ | _), tail⟩ <;> rcases k with _ | _ | _ | k
  case' witnessWrite bit | answer bit => cases bit
  case' compareMark => rcases a with _ | ⟨(_ | _), tail⟩
  case' finishCompare =>
    rcases a with _ | ⟨(_ | _), tail⟩
    all_goals cases h : O q
  case' pad ph =>
    cases ph
    case' coefficient _ | power _ => rcases c with _ | ⟨(_ | _), tail⟩
    case' multiply n _ | ones n => cases n
    case' forward _ _ | inputBit => rcases x with _ | ⟨(_ | _), tail⟩
    case' backward _ _ => rcases a with _ | ⟨(_ | _), tail⟩
    case' inputValue bit | codeValue bit => cases bit
    case' codeBit =>
      rcases c with _ | ⟨(_ | _), tail⟩
      all_goals cases h : O q
  case' operand n =>
    change (choose (Image.read .arg).u _ (guestOps _)).value O _ = _
    rw [choose_value O _ _ _ _ n (image_field 1 O _ q)]
    refine match n with
      | 0 | 1 => ?_
      | 2 => ?inputEmpty
      | 3 => ?inputPop
      | 4 => ?aEmpty
      | 5 => ?aPop
      | 6 => ?bEmpty
      | 7 => ?bPop
      | 14 => ?ask
      | 8 | 9 | 10 | 11 | 12 | 13 | 15 | 16 | 17 | _+18 => ?_
    case' inputEmpty | inputPop => rcases x with _ | ⟨(_ | _), tail⟩
    case' aEmpty | aPop => rcases a with _ | ⟨(_ | _), tail⟩
    case' bEmpty | bPop => rcases b with _ | ⟨(_ | _), tail⟩
    case' ask => cases h : O q
  all_goals
    dsimp only [modeWords, guestBranches, guestOps, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.getElem?_nil, Option.getD_some, Option.getD_none, choose]
    simp only [putCodeFrom, putInputFrom, readCode, popCase, nextLabel, go, stopBit, litBool,
      saturated_field, record_value, Image.fields, List.map_cons, List.map_nil, Image.read, image_field,
      guestImage, modeWords, natT, nilT, Term.value, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, List.isEmpty_nil, List.isEmpty_cons, List.headD_cons, List.tail_cons,
      Bool.false_eq_true, if_true, if_false, Bool.toNat]
    simp [step, operate, basicOp, paddingStep, takeCode, dest, actionWord, guestBits, guestImage,
        Image.fields, modeWords, ones, boolBits, List.replicate_succ, *]

end StackCode

namespace StackCode

def polyLoop {A S B} {a : A → BitString} {e : S → BitString} {b : B → BitString}
    {init : Oracle → A → S} {next : Oracle → S → Sum S B} {f : Oracle → A → B}
    (start : PolyMap a e init) (round : PolyMap e (branchingBits e b) next)
    (space time : Nat → Nat) (hs : PolyBound space) (ht : PolyBound time)
    (path : ∀ O x n, (a x).length ≤ n → ∃ t ≤ time n, Trajectory e (next O) (space n) (init O x) t (f O x)) :
    PolyMap a b f where
  code := .seq start.code (.seq (.act (.push 0 true)) (iterateBody round.code))
  budget n := start.budget n+1+(time n*(round.budget (space n)+1)+1)
  polynomial := polyBound_add (polyBound_add start.polynomial (polyBound_const 1))
    (polyBound_add (polyBound_mul ht (polyBound_add (polyBound_comp round.polynomial hs) (polyBound_const 1)))
    (polyBound_const 1))
  correct O x n hx := by
    obtain ⟨i,hi,initRun⟩ := start.correct O x n hx
    obtain ⟨j,hj,tr⟩ := path O x n hx
    obtain ⟨k,hk,body⟩ := trajectory_run round tr
    have := Nat.mul_le_mul_right (round.budget (space n)+1) hj
    exact ⟨_,by omega,.seq initRun (.seq (.act _ _) body)⟩

def guestNext (O : Oracle) (v : State × BitString) : Sum (State × BitString) Bool :=
  match step v.1 with
  | .halt b => .inr b
  | .next s => .inl (s,v.2)
  | .write b s => .inl (s,b::v.2)
  | .ask y n => .inl (if O v.2 then y else n,[])

def guestEncode (v : State × BitString) := guestBits v.1 v.2

theorem tick_result (O : Oracle) (v : State × BitString) :
    guestTick.value O (guestEncode v) = branchingBits guestEncode boolBits (guestNext O v) := by
  rcases v with ⟨s,q⟩
  rw [guestEncode,guest_tick_correct]
  cases h : step s <;> simp [guestNext,actionWord,h,branchingBits,guestEncode]

def clockEncode := encodedPair id guestEncode

def clockNext (O : Oracle) : BitString × (State × BitString) → Sum (BitString × (State × BitString)) Bool
  | ([],_) => .inr false
  | (_::t,v) => match guestNext O v with
    | .inl u => .inl (t,u)
    | .inr b => .inr b

def clockTick : Term :=
  let fuel := Term.fst .arg
  let guest := Term.sub (.snd .arg) guestTick
  -- Bind the guest reply once and retain the decremented clock.
  let result := Term.sub (.pair fuel.tail guest)
    (.select (.snd .arg) (.cons true (.pair (.fst .arg) (.tail (.snd .arg)))) (.snd .arg))
  .nonempty fuel result (stopBit false)

theorem clock_tick (O : Oracle) (v : BitString × (State × BitString)) :
    clockTick.value O (clockEncode v) = branchingBits clockEncode boolBits (clockNext O v) := by
  rcases v with ⟨t,v⟩
  cases t with
  | nil => simp [clockTick,clockEncode,encodedPair,Term.value,loose_frame,stopBit,
      litBool,clockNext,branchingBits]
  | cons bit t =>
    cases hit : guestNext O v <;> simp [clockTick,clockEncode,encodedPair,Term.value,loose_frame,
      tick_result,hit,branchingBits,clockNext]

def clockMapStep : PolyMap clockEncode (branchingBits clockEncode boolBits) clockNext :=
  clockTick.map.adapt clockEncode _ (fun _ => rfl) (fun O x => (clock_tick O x).symm)

def mass (s : State) (q : BitString) :=
  s.code.length+s.past.length+s.input.length+s.a.length+s.b.length+q.length+
    (modeWords s.mode).2.1+(modeWords s.mode).2.2

theorem mode_tag_bound (m : Mode) : (modeWords m).1 ≤ 33 := by
  cases m <;> first | (solve | simp [modeWords]) | rename_i p; cases p <;> simp [modeWords]

theorem guest_length (s : State) (q : BitString) :
    (guestBits s q).length = 2*(mass s q + (modeWords s.mode).1)+9 := by
  generalize hm : modeWords s.mode = tv
  rcases tv with ⟨t,u,v⟩
  simp [guestBits,guestImage,Image.fields,pack,frame_length,ones,mass,hm]; omega

def effectMass (s : State) (q : BitString) : Action → Prop
  | .halt _ => True
  | .next v => mass v q ≤ mass s q+3
  | .write b v => mass v (b::q) ≤ mass s q+3
  | .ask y n => mass y [] ≤ mass s q+3 ∧ mass n [] ≤ mass s q+3

theorem step_mass (s : State) (q : BitString) : effectMass s q (step s) := by
  rcases s with ⟨⟨x,a,b⟩,m,c,p⟩
  cases m
  case' operand n =>
    refine match n with
      | 0 | 1 => ?_
      | 2 => ?inputEmpty
      | 3 => ?inputPop
      | 4 => ?aEmpty
      | 5 => ?aPop
      | 6 => ?bEmpty
      | 7 => ?bPop
      | 14 => ?ask
      | 8 | 9 | 10 | 11 | 12 | 13 | 15 | 16 | 17 | _+18 => ?_
    case' inputEmpty | inputPop => rcases x with _ | ⟨(_ | _), tail⟩
    case' aEmpty | aPop => rcases a with _ | ⟨(_ | _), tail⟩
    case' bEmpty | bPop => rcases b with _ | ⟨(_ | _), tail⟩
  case' pad ph =>
    cases ph
    case' coefficient _ | power _ | codeBit => rcases c with _ | ⟨(_ | _), tail⟩
    case' forward _ _ | inputBit => rcases x with _ | ⟨(_ | _), tail⟩
    case' backward _ _ => rcases a with _ | ⟨(_ | _), tail⟩
    case' multiply n _ | ones n => cases n
  case' seek n k =>
    cases n <;> rcases c with _ | ⟨(_ | _), tail⟩ <;> by_cases h : k = 2
  case' boot | service | service2 | opcode _ | «omit» | address _ =>
    rcases c with _ | ⟨(_ | _), tail⟩
  case' loadTag | loadBit | emptyWitness | witnessTag | witnessBit | compareInput =>
    rcases x with _ | ⟨(_ | _), tail⟩
  case' compareMark | finishCompare => rcases a with _ | ⟨(_ | _), tail⟩
  case' rewind _ => rcases p with _ | ⟨(_ | _), tail⟩
  all_goals simp [step, paddingStep, takeCode, operate, basicOp, dest, effectMass, mass, modeWords, *] <;> omega

theorem guest_growth {O v u} (next : guestNext O v = .inl u) :
    (guestEncode u).length ≤ (guestEncode v).length+72 := by
  obtain ⟨s,q⟩ := v
  have bound := step_mass s q
  have small : mass u.1 u.2 ≤ mass s q+3 := by
    cases h : step s with
    | halt b => simp [guestNext,h] at next
    | next s' => simp [guestNext,h] at next; subst u; simpa [effectMass,h] using bound
    | write b s' => simp [guestNext,h] at next; subst u; simpa [effectMass,h] using bound
    | ask y n =>
      cases hv : O q <;> simp [guestNext,h,hv] at next <;> subst u
      · exact (by simpa [effectMass,h] using bound : _ ∧ _).2
      · exact (by simpa [effectMass,h] using bound : _ ∧ _).1
  have tag := mode_tag_bound u.1.mode
  simp only [guestEncode,guest_length]
  omega

theorem clock_result (O : Oracle) (t : BitString) (v : State × BitString) (cap : Nat)
    (room : (clockEncode (t,v)).length+72*t.length ≤ cap) :
    ∃ j ≤ t.length+1, Trajectory clockEncode (clockNext O) cap (t,v) j ((execute O t.length v.1 v.2).result.getD false) := by
  induction t generalizing v with
  | nil => exact ⟨1,by decide,.done (by omega) rfl⟩
  | cons bit t ih =>
    simp only [List.length_cons] at room ⊢
    have calcResult : (execute O (t.length+1) v.1 v.2).result.getD false =
        (match guestNext O v with | .inr b => b | .inl u => (execute O t.length u.1 u.2).result.getD false) := by
      cases hs : step v.1 <;> simp [execute,guestNext,hs]
    rw [calcResult]
    cases h : guestNext O v with
    | inr b => exact ⟨1,by omega,.done (by omega) (by simp [clockNext,h])⟩
    | inl u =>
      have sz := guest_growth h
      obtain ⟨j,hj,tail⟩ := ih u (by
        simp only [clockEncode,encodedPair,frame_length,id_eq,List.length_cons] at room ⊢
        omega)
      exact ⟨j+1,by omega,.more (u := (t,u)) (by omega) (by simp [clockNext,h]) tail⟩

/-- The clock is part of the encoded input, and the timeout yields false. -/
def boundedMap : PolyMap clockEncode boolBits
    (fun O v => (execute O v.1.length v.2.1 v.2.2).result.getD false) :=
  polyLoop (identityMap clockEncode) clockMapStep (linearCost 73 0) (linearCost 1 1)
    (linearCost_poly _ _) (linearCost_poly _ _) (by
      rintro O ⟨t,v⟩ n h
      have ft : t.length ≤ n := by
        simp [clockEncode,encodedPair,frame_length] at h; omega
      obtain ⟨j,hj,path⟩ := clock_result O t v (linearCost 73 0 n) (by unfold linearCost; omega)
      exact ⟨j,by unfold linearCost; omega,path⟩)

end StackCode

namespace StackCode

def Term.realizes {A B} (t : Term) (e : A → BitString) (d : B → BitString)
    (f : Oracle → A → B) (h : ∀ O x, t.value O (e x) = d (f O x)) : PolyMap e d f :=
  t.map.adapt e f (fun _ => rfl) (fun O x => (h O x).symm)

def initialGuest (m x : Term) : Term :=
  recordT [nilT,nilT,nilT,m,nilT,x,nilT,nilT,nilT]

theorem initialGuest_value (O : Oracle) (m x : Term) (z : BitString) :
    (initialGuest m x).value O z = guestEncode (initial (m.value O z) (x.value O z),[]) := by
  rfl

def runMap {A} (e : A → BitString) (fuel machine input : Term) :
    PolyMap e boolBits (fun O a => (run O (machine.value O (e a))
       (fuel.value O (e a)).length (input.value O (e a))).getD false) :=
  ((Term.pair fuel (initialGuest machine input)).realizes e clockEncode
    (fun O a => (fuel.value O (e a),initial (machine.value O (e a)) (input.value O (e a)),[]))
    (fun O a => by rw [Term.value,initialGuest_value]; rfl)).comp boundedMap

def multEncoding (x : BitString × BitString × BitString) :=
  frame x.1 (frame x.2.1 x.2.2)

def multNext (_ : Oracle) : BitString × BitString × BitString → Sum (BitString × BitString × BitString) BitString
  | ([],_,acc) => .inr acc
  | (_::xs,base,acc) => .inl (xs,base,base++acc)

def multStart : PolyMap (encodedPair id id) multEncoding (fun _ x => (x.1,x.2,[])) :=
  (Term.pair (.fst .arg) (.pair (.snd .arg) nilT)).realizes _ _ _ (by
    rintro O ⟨x,y⟩; simp [Term.value,encodedPair,multEncoding,loose_frame])

def multRound : PolyMap multEncoding (branchingBits multEncoding id) multNext :=
  let rKey := Term.fst .arg
  let rBase := Term.fst (.snd .arg)
  let rAcc := Term.snd (.snd .arg)
  (Term.nonempty rKey (.cons true (.pair rKey.tail (.pair rBase (.cat rBase rAcc)))) (.cons false rAcc)).realizes
    _ _ _ (by rintro O ⟨(_|⟨b,x⟩),base,acc⟩ <;> simp [rKey,rBase,rAcc,Term.value,multEncoding,loose_frame,multNext,branchingBits])

def repeatWord (base : BitString) : BitString → BitString → BitString
  | [], acc => acc
  | _::rest, acc => repeatWord base rest (base++acc)

theorem repeatWord_length (base keys acc : BitString) :
    (repeatWord base keys acc).length = keys.length * base.length + acc.length := by
  induction keys generalizing acc with
  | nil => simp [repeatWord]
  | cons bit keys ih => simp [repeatWord,ih,Nat.succ_mul]; omega

theorem mult_path (O : Oracle) (base keys acc : BitString) (cap : Nat)
    (room : 2*keys.length+2*base.length+2+keys.length*base.length+acc.length ≤ cap) :
    Trajectory multEncoding (multNext O) cap (keys,base,acc) (keys.length+1) (repeatWord base keys acc) := by
  have size : (multEncoding (keys,base,acc)).length ≤ cap := by simp [multEncoding,frame_length]; omega
  cases keys with
  | nil => exact .done size rfl
  | cons b keys =>
    apply Trajectory.more (next := multNext O) size rfl
    exact mult_path O base keys (base++acc) cap (by
      simp only [List.length_append,List.length_cons,Nat.succ_mul keys.length] at *; omega)
termination_by keys.length

def wordProduct : PolyMap (encodedPair id id) id (fun _ x => repeatWord x.2 x.1 []) :=
  polyLoop multStart multRound (fun n => 4*n+2+n*n) (linearCost 1 1)
    (polyBound_add (linearCost_poly 4 2) (polyBound_mul polyBound_id polyBound_id))
    (linearCost_poly 1 1) (by
      rintro O ⟨x,y⟩ n h
      simp [encodedPair,frame_length] at h
      have bound := Nat.mul_le_mul (show x.length ≤ n by omega) (show y.length ≤ n by omega)
      exact ⟨_,by unfold linearCost; omega,mult_path O y x [] _ (by simp; omega)⟩)

def inputBase : PolyMap id id (fun _ (x : BitString) => true::x) := tagMap true

def polynomialWord (c : Nat) : Nat → BitString → BitString
  | 0,_ => ones c
  | k+1,x => repeatWord (true::x) (polynomialWord c k x) []

def polynomialWordMap (c : Nat) : (k : Nat) → PolyMap id id (fun _ => polynomialWord c k)
  | 0 => constantMap id id (ones c)
  | k+1 => ((polynomialWordMap c k).pair inputBase).comp wordProduct

theorem polynomialWord_length (c k : Nat) (x : BitString) :
    (polynomialWord c k x).length = poly c k x.length := by
  induction k with
  | zero => simp [polynomialWord,ones,poly]
  | succ k ih => simp [polynomialWord,repeatWord_length,ih,poly,Nat.pow_succ,Nat.mul_assoc]

end StackCode

namespace StackCode

abbrev DState := BitString × BitString × BitString
def dInput := Term.fst .arg
def dPower := Term.fst (.snd .arg)
def dAcc := Term.snd (.snd .arg)
def payload (z : BitString) := (loose (loose z).2).2
def validCode (z : BitString) := validFrame z && validFrame (loose z).2

def dInit (_ : Oracle) (z : BitString) : DState := (z,(loose (loose z).2).1,(loose z).1)
def dStart : PolyMap id multEncoding dInit :=
  (Term.pair .arg (.pair (.fst (.snd .arg)) (.fst .arg))).realizes _ _ _ (by
    intro O x; rfl)

def dNext (O : Oracle) (v : DState) : Sum DState Bool :=
  if v.2.1.isEmpty then .inr (!(validCode v.1 &&
    (run O (payload v.1) v.2.2.length v.1).getD false))
  else .inl (v.1,v.2.1.tail,repeatWord (true::v.1) v.2.2 [])

def dRound : PolyMap multEncoding (branchingBits multEncoding boolBits) dNext :=
  let done := (dPower.realizes multEncoding id (fun _ v => v.2.1) (by
    rintro O ⟨z,k,a⟩; simp [dPower,multEncoding,Term.value,loose_frame])).comp nilMap
  let reading := runMap multEncoding dAcc (.snd (.snd dInput)) dInput
  let valid := Term.valid dInput (.valid (.snd dInput) (litBool true) (litBool false)) (litBool false)
  let check := valid.realizes multEncoding boolBits (fun _ v => validCode v.1) (by
    rintro O ⟨z,k,a⟩; simp [valid,dInput,multEncoding,Term.value,loose_frame,validCode,litBool]
    cases h : validFrame z <;> cases g : validFrame (loose z).2 <;> simp_all)
  let out := (check.pair reading).comp ((Term.select (.fst .arg)
      (.select (.snd .arg) (stopBit false) (stopBit true)) (stopBit true)).realizes
      (encodedPair boolBits boolBits) (branchingBits multEncoding boolBits)
      (fun _ p => Sum.inr (!(p.1 && p.2))) (by rintro O ⟨(_|_),(_|_)⟩ <;> rfl))
  let times := ((Term.pair dAcc (.cons true dInput)).realizes multEncoding (encodedPair id id)
      (fun _ v => (v.2.2,true::v.1)) (by rintro O ⟨z,k,a⟩; simp [dAcc,dInput,Term.value,multEncoding,encodedPair,loose_frame])).comp wordProduct
  let advance := ((identityMap multEncoding).pair times).comp
      ((Term.cons true (.pair (.sub (.fst .arg) dInput)
        (.pair (.tail (.sub (.fst .arg) dPower)) (.snd .arg)))).realizes
        (encodedPair multEncoding id) (branchingBits multEncoding boolBits)
        (fun _ p => Sum.inl (p.1.1,p.1.2.1.tail,p.2)) (by
          rintro O ⟨⟨z,k,a⟩,u⟩; simp [dInput,dPower,Term.value,encodedPair,branchingBits,multEncoding,loose_frame]))
  (done.cond out advance).adapt id _ (fun _ => rfl) (by
    rintro O ⟨z,k,a⟩; simp [dNext,dInput,dAcc,payload,multEncoding,Term.value,loose_frame])

def diagonalSpace (n : Nat) := 4*n+2+2^((n+1)^2)

theorem diagonal_space_bound : expBound diagonalSpace :=
  exp_add (exp_of_poly (linearCost_poly 4 2)) ⟨1,2,by simp [poly]⟩

theorem loose_clock_bound (z : BitString) :
    poly (loose z).1.length (loose (loose z).2).1.length z.length ≤ 2^((z.length+1)^2) := by
  have h := loose_size z
  have g := loose_size (loose z).2
  let n := z.length+1
  have ha : (loose z).1.length ≤ 2^n := by
    have := Nat.lt_two_pow_self (n := n); dsimp [n] at *; omega
  have hn : n ≤ 2^n := Nat.le_of_lt Nat.lt_two_pow_self
  let k := (loose (loose z).2).1.length
  have hk : k+1 ≤ n := by dsimp [n,k]; omega
  calc _ ≤ 2^n*(2^n)^k := Nat.mul_le_mul ha (Nat.pow_le_pow_left hn _)
       _ = 2^(n*(k+1)) := by rw [Nat.mul_succ n k, Nat.pow_add 2 (n*k), Nat.pow_mul,Nat.mul_comm]
       _ ≤ _ := Nat.pow_le_pow_right (by decide) (by simpa [Nat.pow_succ] using Nat.mul_le_mul_left n hk)

theorem d_path (O : Oracle) (z k a : BitString) (hk : k.length ≤ z.length)
    (room : poly a.length k.length z.length ≤ 2^((z.length+1)^2)) :
    Trajectory multEncoding (dNext O) (diagonalSpace z.length) (z,k,a) (k.length+1)
      (!(validCode z && (run O (payload z) (poly a.length k.length z.length) z).getD false)) := by
  have le : a.length ≤ poly a.length k.length z.length :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
  have small : (multEncoding (z,k,a)).length ≤ diagonalSpace z.length := by
    simp [multEncoding,frame_length,diagonalSpace]; omega
  cases k with
  | nil => exact .done small (by simp [dNext,poly])
  | cons bit k =>
    let v := repeatWord (true::z) a []
    have same : poly v.length k.length z.length = poly a.length (bit::k).length z.length := by
      simp [v,repeatWord_length,poly,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm]
    rw [← same]
    exact Trajectory.more (next := dNext O) small rfl (d_path O z k v (by simp at hk; omega) (same.symm ▸ room))
termination_by k.length

theorem diagonal_readout (z : BitString) :
    diagonalLanguage z = !(validCode z &&
      (run emptyOracle (payload z) (poly (loose z).1.length (loose (loose z).2).1.length z.length) z).getD false) := by
  simp only [diagonalLanguage,Becoming.Kernel.Diagonal.gap,clockedReading,unframe_as_loose,validCode,payload]
  cases h : validFrame z <;> cases g : validFrame (loose z).2 <;> simp_all

end StackCode

def diagonalMachine : Machine :=
  StackCode.wideProgram (StackCode.loopProgram StackCode.dStart StackCode.dRound)

theorem diagonalMachine_decides : StackCode.DecidesInEXP emptyOracle diagonalMachine diagonalLanguage := by
  apply StackCode.loopProgram_decidesInEXP StackCode.dStart StackCode.dRound emptyOracle diagonalLanguage
    (space := StackCode.diagonalSpace) (time := StackCode.linearCost 1 1)
    StackCode.diagonal_space_bound (StackCode.exp_of_poly (StackCode.linearCost_poly _ _))
  intro x
  have h := StackCode.loose_size x
  have g := StackCode.loose_size (StackCode.loose x).2
  rw [StackCode.diagonal_readout]
  exact ⟨_,by unfold StackCode.linearCost; omega,StackCode.d_path _ _ _ _ (by omega) (StackCode.loose_clock_bound x)⟩

theorem diagonalLanguage_inEXP : InEXP emptyOracle diagonalLanguage :=
  ⟨diagonalMachine,diagonalMachine_decides⟩

theorem time_hierarchy_P_strict_subset_EXP : ∃ L : Language, InEXP emptyOracle L ∧ ¬ InP emptyOracle L :=
  ⟨diagonalLanguage,diagonalLanguage_inEXP,diagonalLanguage_not_inP⟩

namespace StackCode

abbrev Node := BitString × BitString
abbrev SearchState := BitString × BitString × List Node
def encodeNodes (ns : List Node) := pack (ns.map (encodedPair id id))
def searchEncoding (v : SearchState) := frame v.1 (frame v.2.1 (encodeNodes v.2.2))

def children (p : Node) (rest : List Node) : List Node :=
  match p.2 with
  | [] => rest
  | _::ds => (p.1++[false],ds)::(p.1++[true],ds)::rest

def accepted (O : Oracle) (V : Machine) (x t w : BitString) :=
  (run O V t.length (pairBits x w)).getD false

def searchNext (V : Machine) (O : Oracle) (v : SearchState) : Sum SearchState Bool :=
  match v.2.2 with
  | [] => .inr false
  | p::rest => if accepted O V v.1 v.2.1 p.1 then .inr true
      else .inl (v.1,v.2.1,children p rest)

def nodesT := Term.snd (.snd .arg)
def searchInputT := Term.fst .arg
def searchFuelT := Term.fst (.snd .arg)
def searchKeyT := Term.fst (.fst nodesT)

def searchUpdateT : Term :=
  let st := Term.snd .arg
  let x := Term.sub st searchInputT
  let fuel := Term.sub st searchFuelT
  let nodes := Term.sub st nodesT
  let w := Term.fst (.fst nodes)
  let depth := Term.snd (.fst nodes)
  let rest := nodes.snd
  let child := fun b => Term.pair (.cat w (.lit [b])) depth.tail
  let expanded := Term.pair (child false) (.pair (child true) rest)
  .nonempty nodes (.select (.fst .arg) (stopBit true)
    (.cons true (.pair x (.pair fuel (.nonempty depth expanded rest))))) (stopBit false)

theorem frame_ne_nil (a b : BitString) : frame a b ≠ [] := by
  cases a <;> simp [frame]

def searchRound (V : Machine) : PolyMap searchEncoding (branchingBits searchEncoding boolBits) (searchNext V) :=
  let verify := runMap searchEncoding searchFuelT (.lit V) (.pair searchKeyT searchInputT)
  ((verify.pair (identityMap searchEncoding)).comp (searchUpdateT.realizes (encodedPair boolBits searchEncoding) id (fun O p => searchUpdateT.value O (encodedPair boolBits searchEncoding p)) (fun _ _ => rfl))).adapt id _ (fun _ => rfl) (by
    rintro O ⟨x,t,ns⟩
    cases ns with
    | nil => simp [searchNext,searchUpdateT,searchEncoding,encodeNodes,encodedPair,Term.value,searchInputT,
        searchFuelT,searchKeyT,nodesT,loose_frame,pack,branchingBits,stopBit,litBool]
    | cons p rest =>
      obtain ⟨w,d⟩ := p
      cases d <;> cases h : accepted O V x t w <;>
        simp_all [accepted,pairBits,searchNext,searchUpdateT,searchEncoding,encodeNodes,encodedPair,
          searchInputT,searchFuelT,searchKeyT,nodesT,Term.value,loose_frame,pack,
          children,branchingBits,stopBit,litBool,boolBits,frame_ne_nil])

def searchStart (c k d m : Nat) :
    PolyMap id searchEncoding (fun _ x => (x,polynomialWord c k x,[([],polynomialWord d m x)])) :=
  ((identityMap id).pair ((polynomialWordMap c k).pair (polynomialWordMap d m))).comp
    ((Term.pair (.fst .arg) (.pair (.fst (.snd .arg))
      (.pair (.pair nilT (.snd (.snd .arg))) nilT))).realizes (encodedPair id (encodedPair id id)) searchEncoding (fun _ p => (p.1,p.2.1,[([],p.2.2)])) (by
      rintro O ⟨x,t,dep⟩; simp [searchEncoding,encodeNodes,encodedPair,Term.value,loose_frame,pack]))

def treeSize (n : Nat) := 2^(n+1)-1
def workLeft (ns : List Node) := (ns.map (fun p => treeSize p.2.length)).sum

theorem treeSize_pos (n : Nat) : 0 < treeSize n := by
  have h := Nat.two_pow_pos n
  simp [treeSize,Nat.pow_succ]; omega

theorem children_work (p : Node) (rest : List Node) :
    workLeft (children p rest)+1 = workLeft (p::rest) := by
  obtain ⟨w,d⟩ := p
  cases d with
  | nil => simp [children,workLeft,treeSize]; omega
  | cons b d =>
    have h := Nat.two_pow_pos d.length
    simp [children,workLeft,treeSize,Nat.pow_succ]; omega

def nodesFit (D : Nat) (ns : List Node) := ∀ p ∈ ns, p.1.length+p.2.length ≤ D

theorem children_fit {D p ns} (h : nodesFit D (p::ns)) : nodesFit D (children p ns) := by
  have head := h p (by simp)
  have tail : nodesFit D ns := fun z hz => h z (by simp [hz])
  obtain ⟨w,d⟩ := p
  cases d with
  | nil => exact tail
  | cons b d =>
    intro q mem
    simp only [children,List.mem_cons] at mem
    rcases mem with rfl|rfl|mem <;> first | exact tail _ mem | simp_all; omega

theorem nodes_length_work (ns : List Node) : ns.length ≤ workLeft ns := by
  induction ns with
  | nil => exact Nat.zero_le _
  | cons p ns ih =>
    have := treeSize_pos p.2.length
    change ns.length+1 ≤ treeSize p.2.length+workLeft ns
    omega

theorem nodes_size (D : Nat) (ns : List Node) (fit : nodesFit D ns) :
    (encodeNodes ns).length ≤ ns.length*(4*D+3) := by
  induction ns with
  | nil => simp [encodeNodes,pack]
  | cons p ns ih =>
    have head := fit p (by simp)
    have tail := ih (fun q h => fit q (by simp [h]))
    change (frame (frame p.1 p.2) (encodeNodes ns)).length ≤ _
    rw [List.length_cons,Nat.succ_mul ns.length]; simp only [frame_length]; omega

def HasWitness (O : Oracle) (V : Machine) (x t : BitString) (ns : List Node) : Prop :=
  ∃ p ∈ ns, ∃ u : BitString, u.length ≤ p.2.length ∧ accepted O V x t (p.1++u) = true

theorem hasWitness_cons (O V x t p ns) : HasWitness O V x t (p::ns) ↔
    (∃ u : BitString, u.length ≤ p.2.length ∧ accepted O V x t (p.1++u) = true) ∨
      HasWitness O V x t ns := by
  simp [HasWitness]

theorem hasWitness_children {O V x t p ns} (reject : accepted O V x t p.1 = false) :
    HasWitness O V x t (p::ns) ↔ HasWitness O V x t (children p ns) := by
  obtain ⟨w,d⟩ := p
  cases d with
  | nil => simp [hasWitness_cons,children,reject]
  | cons bit d =>
    simp only [children,hasWitness_cons,List.length_cons]
    constructor
    · rintro (⟨u,hu,acc⟩|rest)
      · cases u with
        | nil => simp [reject] at acc
        | cons b u =>
          cases b
          · exact Or.inl ⟨u,by simpa using hu,by simpa using acc⟩
          · exact Or.inr (Or.inl ⟨u,by simpa using hu,by simpa using acc⟩)
      · exact Or.inr (Or.inr rest)
    · rintro (⟨u,hu,acc⟩|⟨u,hu,acc⟩|rest)
      · exact Or.inl ⟨false::u,by simpa using hu,by simpa using acc⟩
      · exact Or.inl ⟨true::u,by simpa using hu,by simpa using acc⟩
      · exact Or.inr rest

def searchSpace (n t d : Nat) := 2*n+2*t+2+treeSize d*(4*d+3)

theorem search_path (O V x t D ns) (fit : nodesFit D ns) (room : workLeft ns ≤ treeSize D) :
    ∃ b j, (b = true ↔ HasWitness O V x t ns) ∧ j ≤ workLeft ns+1 ∧
      Trajectory searchEncoding (searchNext V O) (searchSpace x.length t.length D) (x,t,ns) j b := by
  have size : (searchEncoding (x,t,ns)).length ≤ searchSpace x.length t.length D := by
    have h := nodes_size D ns fit
    have g := Nat.mul_le_mul_right (4*D+3) ((nodes_length_work ns).trans room)
    simp [searchEncoding,frame_length,searchSpace]; omega
  cases ns with
  | nil => exact ⟨false,1,by simp [HasWitness],by omega,.done size rfl⟩
  | cons p ns =>
    cases h : accepted O V x t p.1 with
    | true => exact ⟨true,1,by simp [hasWitness_cons]; exact Or.inl ⟨[],by simp,by simpa using h⟩,
        by omega,.done size (by simp [searchNext,h])⟩
    | false =>
      have w := children_work p ns
      obtain ⟨b,j,spec,bound,tail⟩ := search_path O V x t D (children p ns) (children_fit fit) (by omega)
      exact ⟨b,j+1,spec.trans (hasWitness_children h).symm,by omega,.more size (by simp [searchNext,h]) tail⟩
termination_by workLeft ns
decreasing_by subst_vars; have := children_work p ns; omega

theorem exp_treeSize {f : Nat → Nat} (p : PolyBound f) : expBound (fun n => treeSize (f n)) := by
  obtain ⟨c,k,h⟩ := polyBound_add p (polyBound_const 1)
  exact ⟨c,k,fun n => (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (h n))⟩

end StackCode

def witnessSearchMachine (V : Machine) (c k d m : Nat) : Machine :=
  StackCode.wideProgram (StackCode.loopProgram (StackCode.searchStart c k d m) (StackCode.searchRound V))

theorem witnessSearchMachine_decides (O : Oracle) (V : Machine) (c k d m : Nat) :
    StackCode.DecidesInEXP O (witnessSearchMachine V c k d m)
      (fun x => verifierSearch O V (poly c k x.length) (poly d m x.length) x) := by
  let time := poly c k
  let depth := poly d m
  have pt : PolyBound time := ⟨c,k,fun _ => Nat.le_refl _⟩
  have pd : PolyBound depth := ⟨d,m,fun _ => Nat.le_refl _⟩
  have branches := StackCode.exp_treeSize pd
  apply StackCode.loopProgram_decidesInEXP (StackCode.searchStart c k d m) (StackCode.searchRound V) O _
    (space := fun n => StackCode.searchSpace n (time n) (depth n))
    (time := fun n => StackCode.treeSize (depth n)+1)
  · unfold StackCode.searchSpace
    exact StackCode.exp_add
      (StackCode.exp_add (StackCode.exp_add (StackCode.exp_of_poly (polyBound_mul (polyBound_const 2) polyBound_id))
        (StackCode.exp_of_poly (polyBound_mul (polyBound_const 2) pt))) (StackCode.exp_of_poly (polyBound_const 2)))
      (StackCode.exp_mul branches (StackCode.exp_of_poly
        (polyBound_add (polyBound_mul (polyBound_const 4) pd) (polyBound_const 3))))
  · exact StackCode.exp_add branches (StackCode.exp_of_poly (polyBound_const 1))
  · intro x
    let t := StackCode.polynomialWord c k x
    let dep := StackCode.polynomialWord d m x
    have ht : t.length = time x.length := StackCode.polynomialWord_length c k x
    have hd : dep.length = depth x.length := StackCode.polynomialWord_length d m x
    have weight : StackCode.workLeft [([],dep)] = StackCode.treeSize (depth x.length) := by
      simp [StackCode.workLeft,hd]
    obtain ⟨b,j,spec,count,path⟩ := StackCode.search_path O V x t (depth x.length) [([],dep)]
      (by simp [StackCode.nodesFit,hd]) weight.le
    have same : b = verifierSearch O V (time x.length) (depth x.length) x := by
      apply Bool.eq_iff_iff.mpr
      rw [spec,verifierSearch_spec]
      simp [StackCode.HasWitness,StackCode.accepted,ht,hd,time,depth]
      apply exists_congr; intro w
      cases run O V (poly c k x.length) (pairBits x w) <;> simp
    rw [same,ht] at path
    exact ⟨j,by omega,path⟩

theorem inNP_imp_inEXP (O : Oracle) (L : Language) (h : InNP O L) : InEXP O L := by
  obtain ⟨V,c,k,d,m,verify⟩ := h
  obtain ⟨a,i,decides⟩ := witnessSearchMachine_decides O V c k d m
  refine ⟨witnessSearchMachine V c k d m,a,i,fun x => ?_⟩
  rw [decides]
  exact congrArg some (Bool.eq_iff_iff.mpr ((verifierSearch_spec O V _ _ x).trans (verify x).symm))

end ComplexityBarriers
