import Init

/-!
A successful visit requires prepayment. Only then is the fixed yield
credited. Five units rebuild the next reader and updater and pay for the
handoff. There is no capacity limit. Prices and one successful uptake per
visit are inputs to this projection. In the masked comparison the same
handoff is paid for, but it never reduces the cost of the next visit.
-/
namespace Ledger

inductive Phase where
  | cold | first | second | third | masked

def price : Phase → Nat
  | .cold | .masked => 50
  | .first => 28
  | .second => 27
  | .third => 26

def next : Phase → Phase
  | .cold | .third => .first
  | .first => .second
  | .second => .third
  | .masked => .masked

/-- Failure to pay one more unit stops the transaction. -/
private def debit : Nat → Nat → Option Nat
  | b, 0 => some b
  | 0, _ + 1 => none
  | b + 1, p + 1 => debit b p

def pay (p b y : Nat) : Option Nat := do
  let remaining ← debit b p
  debit (remaining + y) 5

private theorem exactDebit (b p c : Nat) : debit b p = some c ↔ c + p = b := by
  induction p generalizing b with
  | zero =>
    rw [debit]
    exact ⟨fun h => (Option.some.inj h).symm, fun h => congrArg some h.symm⟩
  | succ p ih =>
    cases b with
    | zero => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
    | succ b => exact (ih b).trans ⟨congrArg Nat.succ, Nat.succ.inj⟩

private theorem cancel {a b p : Nat} : a + p = b + p → a = b := by
  induction p with
  | zero => exact fun h => h
  | succ p ih => exact fun h => ih (Nat.succ.inj h)

/-- Both the initial cash constraint and the exact final balance matter. -/
theorem payIff (p b y c : Nat) :
    pay p b y = some c ↔ p ≤ b ∧ c + (5 + p) = b + y := by
  constructor
  · intro paid
    unfold pay at paid
    cases d : debit b p with
    | none => rw [d] at paid; contradiction
    | some a =>
      rw [d] at paid
      have pre := (exactDebit b p a).mp d
      have post := (exactDebit (a + y) 5 c).mp paid
      refine ⟨pre ▸ Nat.le_add_left p a, ?_⟩
      rw [← Nat.add_assoc, post, Nat.add_right_comm a y p, pre]
  · rintro ⟨pre, post⟩
    obtain ⟨a, e⟩ := Nat.le.dest pre
    have d := (exactDebit b p a).mpr ((Nat.add_comm a p).trans e)
    unfold pay
    rw [d]
    apply (exactDebit (a + y) 5 c).mpr
    apply cancel (p := p)
    rw [Nat.add_assoc c 5 p, post, Nat.add_right_comm a y p, Nat.add_comm a p, e]

def run (y : Nat) : Nat → Phase → Nat → Option Nat
  | 0, _, b => some b
  | n + 1, q, b => do
    let c ← pay (price q) b y
    run y n (next q) c

def Lasts (q : Phase) (b y : Nat) : Prop :=
  ∀ n, ∃ z, run y n q b = some z

private theorem peel {q : Phase} {b y n z : Nat} (h : run y (n + 1) q b = some z) :
    ∃ c, price q ≤ b ∧ c + (5 + price q) = b + y ∧ run y n (next q) c = some z := by
  rw [run] at h
  cases e : pay (price q) b y with
  | none => rw [e] at h; contradiction
  | some c =>
    rw [e] at h
    obtain ⟨pre, post⟩ := (payIff _ _ _ _).mp e
    exact ⟨c, pre, post, h⟩

private theorem funded {p b y k : Nat} (pre : p ≤ b) (enough : k + (5 + p) ≤ b + y) :
    ∃ c, pay p b y = some c ∧ k ≤ c := by
  obtain ⟨d, e⟩ := Nat.le.dest enough
  exact ⟨k + d, (payIff _ _ _ _).mpr ⟨pre, (Nat.add_right_comm k d (5 + p)).trans e⟩,
    Nat.le_add_right _ _⟩

private theorem stable {y : Nat} (ready : Phase → Nat → Prop)
    (step : ∀ q b, ready q b → ∃ c, pay (price q) b y = some c ∧ ready (next q) c)
    {q : Phase} {b : Nat} (start : ready q b) : Lasts q b y := by
  intro n
  induction n generalizing q b with
  | zero => exact ⟨b, rfl⟩
  | succ n ih =>
    obtain ⟨c, paid, ok⟩ := step q b start
    obtain ⟨z, done⟩ := ih ok
    refine ⟨z, ?_⟩
    rw [run, paid]
    exact done

private theorem cancelLe {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.le_of_succ_le_succ h)

/-- Below the replacement rate, even the cheapest visit cannot add
    reserves, and the first visit of each three-step cycle loses stock. -/
private theorem cycles {b y z : Nat} (low : y < 32) (n : Nat)
    (ok : run y (3 * n) .first b = some z) : n ≤ b := by
  induction n generalizing b with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [Nat.mul_succ] at ok
    obtain ⟨a, _, pre, one⟩ := peel ok
    obtain ⟨c, _, mid, two⟩ := peel one
    obtain ⟨d, _, post, three⟩ := peel two
    have strict : a < b := Nat.lt_of_add_lt_add_right (k := a) (m := b) (n := 33)
      (pre.symm ▸ Nat.add_lt_add_left (Nat.lt_succ_of_lt low) b)
    have weak : c ≤ a := Nat.le_of_lt (Nat.lt_of_add_lt_add_right (n := 32)
      (show c + 32 < a + 32 from mid.symm ▸ Nat.add_lt_add_left low a))
    have last : d ≤ c := by
      have eq : d + 31 = c + y := post
      have h : d + 31 ≤ c + 31 := eq.symm ▸ Nat.add_le_add_left (Nat.le_of_lt_succ low) c
      exact cancelLe h
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt
      (Nat.le_trans (ih three) (Nat.le_trans last weak)) strict)

private theorem repeated {b y z : Nat} (low : y < 55) (n : Nat)
    (ok : run y n .masked b = some z) : n ≤ b := by
  induction n generalizing b with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨a, _, eq, onward⟩ := peel ok
    have strict : a < b := Nat.lt_of_add_lt_add_right (n := 55)
      (show a + 55 < b + 55 from eq.symm ▸ Nat.add_lt_add_left low b)
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih onward) strict)

private def ready (y : Nat) : Phase → Nat → Prop
  | .cold, b => 50 ≤ b ∧ 83 ≤ b + y
  | .first, b => 28 ≤ b
  | .second, b | .third, b => 27 ≤ b
  | .masked, _ => False

theorem learnedIff (b y : Nat) :
    Lasts .cold b y ↔ 50 ≤ b ∧ 83 ≤ b + y ∧ 32 ≤ y := by
  constructor
  · intro lasts
    obtain ⟨z, two⟩ := lasts 2
    obtain ⟨a, pre, eq, one⟩ := peel two
    obtain ⟨_, enough, _, _⟩ := peel one
    have liquid : 83 ≤ b + y := by
      rw [← eq]
      exact Nat.add_le_add_right (show 28 ≤ a from enough) 55
    refine ⟨pre, liquid, Nat.le_of_not_lt (fun low => ?_)⟩
    obtain ⟨w, ok⟩ := lasts (3 * (a + 1) + 1)
    obtain ⟨a', _, eq', rest⟩ := peel ok
    have same : a' = a := cancel (eq'.trans eq.symm)
    subst a'
    exact Nat.not_succ_le_self a (cycles low (a + 1) rest)
  · rintro ⟨pre, liquid, gain⟩
    refine stable (y := y) (ready y) ?_ (show ready y .cold b from ⟨pre, liquid⟩)
    intro q u h
    cases q with
    | cold => exact funded (k := 28) h.1 h.2
    | first => exact funded (p := 28) (k := 27) h
                 (show 28 + 32 ≤ u + y from Nat.add_le_add (show 28 ≤ u from h) gain)
    | second => exact funded (k := 27) h (Nat.add_le_add (show 27 ≤ u from h) gain)
    | third =>
      exact funded (p := 26) (k := 28) (Nat.le_trans (by decide : 26 ≤ 27) h)
        (show 27 + 32 ≤ u + y from Nat.add_le_add (show 27 ≤ u from h) gain)
    | masked => exact False.elim h

theorem maskedIff (b y : Nat) :
    Lasts .masked b y ↔ 50 ≤ b ∧ 55 ≤ y := by
  constructor
  · intro lasts
    obtain ⟨z, one⟩ := lasts 1
    obtain ⟨_, pre, _, _⟩ := peel one
    refine ⟨pre, Nat.le_of_not_lt (fun low => ?_)⟩
    obtain ⟨w, ok⟩ := lasts (b + 1)
    exact Nat.not_succ_le_self b (repeated low _ ok)
  · rintro ⟨pre, gain⟩
    refine stable (y := y) (fun q u => q = .masked ∧ 50 ≤ u) ?_
      (show Phase.masked = .masked ∧ 50 ≤ b from ⟨rfl, pre⟩)
    rintro q u ⟨rfl, h⟩
    obtain ⟨c, paid, cash⟩ := funded (p := 50) (k := 50) h (Nat.add_le_add h gain)
    exact ⟨c, paid, rfl, cash⟩

#print axioms payIff
#print axioms learnedIff
#print axioms maskedIff

end Ledger
