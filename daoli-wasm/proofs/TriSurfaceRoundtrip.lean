import Init

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

namespace TriSurfaceRoundtrip

inductive Surface where | Math | Zh | Ascii
inductive EntryMode where | ordinary | productive
inductive Ty where | prop | number deriving DecidableEq
inductive Name where | v0 | v1 deriving DecidableEq
inductive Voice where | agent | patient deriving DecidableEq
inductive Role where | live | summary deriving DecidableEq
inductive Scale where | n | m deriving DecidableEq

/-- A positive decimal counter, with no leading zero. Digits following the
    first may be zero. Incrementing carries only along a run of nines. -/
inductive NonzeroDigit where | one | two | three | four | five | six | seven | eight | nine
inductive PositiveLabel where
  | first (d : NonzeroDigit)
  | snoc (higherDigits : PositiveLabel) (digit : Option NonzeroDigit)

private def successorDigit : Option NonzeroDigit → Option NonzeroDigit
  | none => some .one | some .one => some .two | some .two => some .three
  | some .three => some .four | some .four => some .five | some .five => some .six
  | some .six => some .seven | some .seven => some .eight | some .eight => some .nine
  | some .nine => none

private def successor : PositiveLabel → PositiveLabel
  | .first d => match successorDigit (some d) with
    | some n => .first n | none => .snoc (.first .one) none
  | .snoc p d => match successorDigit d with
    | some n => .snoc p (some n) | none => .snoc (successor p) none

private def digit : Option NonzeroDigit → Char
  | none => '0' | some .one => '1' | some .two => '2' | some .three => '3'
  | some .four => '4' | some .five => '5' | some .six => '6'
  | some .seven => '7' | some .eight => '8' | some .nine => '9'

private def digits : PositiveLabel → List Char
  | .first d => [digit (some d)]
  | .snoc p d => digits p ++ [digit d]

/-- The fragment contains two propositional globals (P and v0), and the
    nearest local binder. The choice of a binder spelling and abbreviated
    forms describes a candidate print vocabulary for this scope. -/
structure Scope where
  binder : Name
  ordinaryVoices : List Voice
  productiveVoices : List Voice
  secondRole : Role
  groupIff : Bool
  writtenScale : Option Scale
  nextLabel : PositiveLabel := .first .one
  localLabel : PositiveLabel := .first .one

def voices (Γ : Scope) : EntryMode → List Voice
  | .ordinary => Γ.ordinaryVoices
  | .productive => Γ.productiveVoices

inductive Expr where
  | p | globalV0 | bound
  | neg (p : Expr)
  | all (body : Expr)
  | iff (left right : Expr)
  | agentReading | exactSummary | leN
  | group (body : Expr)

/-- The core allocates names in preorder, including across sibling subtrees. -/
private def advance : Expr → PositiveLabel → PositiveLabel
  | .all e, next => advance e (successor next)
  | .neg e, next | .group e, next => advance e next
  | .iff a b, next => advance b (advance a next)
  | _, next => next

private def nested (Γ : Scope) : Scope :=
  {Γ with nextLabel := successor Γ.nextLabel, localLabel := Γ.nextLabel}

private def afterExpr (Γ : Scope) (left : Expr) : Scope :=
  {Γ with nextLabel := advance left Γ.nextLabel}

inductive Error where
  | FuelExhausted | Limit | Syntax | Unknown | Ambiguous | Roles | ScaleRequired | TypeMismatch
abbrev Result := Except Error
/-- A string of Unicode scalar values. Delimiters and whitespace are present in the text. -/
abbrev Text := List Char

def bytes : Text → Nat
  | [] => 0
  | c :: cs => c.utf8Size + bytes cs

def fuel_bound (s : Text) : Nat := bytes s * 16 + 64
def MAX_SOURCE_BYTES := 1048576
def MAX_TOKENS := 65536
def MAX_NESTING := 256

private def negStart : Surface → Char
  | .Math => '¬' | .Zh => '非' | .Ascii => '~'
private def quant : Surface → Text
  | .Math => '∀' :: [' '] | .Zh => '凡' :: [' '] | .Ascii => 'f' :: ['o', 'r', 'a', 'l', 'l', ' ']
private def quantDelim : Surface → Text
  | .Zh => [' ', ':', ' ', 'P', 'r', 'o', 'p', '，'] | _ => [' ', ':', ' ', 'P', 'r', 'o', 'p', ',', ' ']
private def iffOp : Surface → Text
  | .Math => [' ', '↔', ' '] | .Zh => [' ', '即', '且', '仅', '即', ' '] | .Ascii => [' ', '<', '-', '>', ' ']
private def spelling : Name → PositiveLabel → Text
  | .v0, _ => ['v', '0']
  | .v1, n => 'v' :: digits n
private def voiceText : Surface → Text
  | .Zh => '人' :: ['蔽']
  | _ => '«' :: ['c', 'o', 'r', 'e', '.', 's', 'u', 'b', 'j', '.', 'a', 'g', 'e', 'n', 't', '»', '(', 's', 'u', 'b', 'j', 'e', 'c', 't', ':', '=', 'p', 'e', 'r', 's', 'o', 'n', ',', ' ', 'p', 'r', 'e', 'd', ':', '=', 'h', 'i', 'd', 'e', ')']
-- Abbreviated forms fix the two distinct role labels in their grammar.
-- A noncanonical duplicate role is exposed in the explicit call spelling.
private def callText : Surface → Role → Text
  | .Math, .summary => ['拟', '确', '[', 'L', ',', ' ', 'q', ']']
  | .Zh, .summary => ['以', ' ', 'q', ' ', '确', '拟', ' ', 'L']
  | .Ascii, .summary => ['e', 'x', 'a', 'c', 't', '_', 's', 'u', 'm', 'm', 'a', 'r', 'y', '[', 'L', ',', ' ', 'q', ']']
  | _, .live => ['E', 'x', 'a', 'c', 't', 'S', 'u', 'm', 'm', 'a', 'r', 'y', '(', 'l', 'i', 'v', 'e', ':', '=', 'L', ',', ' ', 'l', 'i', 'v', 'e', ':', '=', 'q', ')']
private def cmpTail : Surface → Option Scale → Text
  | .Zh, some .n => [' ', '于', '尺', ' ', 'n', ' ', '不', '逾', ' ', '1']
  | .Zh, some .m => [' ', '于', '尺', ' ', 'm', ' ', '不', '逾', ' ', '1']
  | .Zh, none => [' ', '不', '逾', ' ', '1']
  | .Math, some .n => [' ', '≤', '[', 'n', ']', ' ', '1']
  | .Math, some .m => [' ', '≤', '[', 'm', ']', ' ', '1']
  | .Math, none => [' ', '≤', ' ', '1']
  | .Ascii, some .n => [' ', '<', '=', '[', 'n', ']', ' ', '1']
  | .Ascii, some .m => [' ', '<', '=', '[', 'm', ']', ' ', '1']
  | .Ascii, none => [' ', '<', '=', ' ', '1']

private def cmpText (s : Surface) : Option Scale → Text
  | none => '0' :: cmpTail s none
  | some scale => '(' :: '0' :: (cmpTail s (some scale) ++ [')'])

/-- Output with an arbitrary continuation. Redundant group nodes erase,
    allowing exact round-trip to distinguish normal from unnormalised ASTs. -/
def write (S : Surface) (Γ : Scope) : Expr → Text → Text
  | .p, k => 'P' :: k
  | .globalV0, k => 'v' :: '0' :: k
  | .bound, k => spelling Γ.binder Γ.localLabel ++ k
  | .neg e, k => negStart S :: '(' :: write S Γ e (')' :: k)
  | .all e, k => '(' :: (quant S ++ (spelling Γ.binder Γ.nextLabel ++ (quantDelim S ++ write S (nested Γ) e (')' :: k))))
  | .iff a b, k =>
      if Γ.groupIff then '(' :: write S Γ a (iffOp S ++ write S (afterExpr Γ a) b (')' :: k))
      else write S Γ a (iffOp S ++ write S (afterExpr Γ a) b k)
  | .agentReading, k => voiceText S ++ k
  | .exactSummary, k => callText S Γ.secondRole ++ k
  | .leN, k => cmpText S Γ.writtenScale ++ k
  | .group e, k => write S Γ e k

private def higher (a b : Nat) := if a ≤ b then b else a
private def lower (a b : Nat) := if a ≤ b then a else b

def depth : Expr → Nat
  | .neg e | .all e | .group e => (depth e).succ
  | .iff a b => (higher (depth a) (depth b)).succ
  | _ => 1

/-- Charge the largest lexer token count across surface spellings. A
    quantifier costs seven including its surrounding parentheses. -/
def tokens : Expr → Nat
  | .p | .globalV0 | .bound => 1
  | .neg e => 3 + tokens e
  | .all e => 7 + tokens e
  | .iff a b => 3 + tokens a + tokens b
  | .agentReading | .exactSummary => 10
  | .leN => 8
  | .group e => tokens e

def inScope (localOpen : Bool) : Expr → Bool
  | .bound => localOpen
  | .neg e | .group e => inScope localOpen e
  | .all e => inScope true e
  | .iff a b => inScope localOpen a && inScope localOpen b
  | _ => true

def normal : Expr → Bool
  | .group _ => false
  | .neg e | .all e => normal e
  | .iff a b => normal a && normal b
  | _ => true

def typeFits : Option Ty → Bool
  | none | some .prop => true
  | some .number => false

def PR1 (Γ : Scope) := Γ.binder = .v1
def PR2 (Γ : Scope) (entry : EntryMode) := voices Γ entry = [.agent]
def PR3 (Γ : Scope) := Γ.secondRole = .summary
def PR4 (Γ : Scope) := Γ.groupIff = true
def PR5 (Γ : Scope) := Γ.writtenScale = some .n

structure Form (ty : Option Ty) (e : Expr) : Prop where
  typed : typeFits ty = true
  closed : inScope false e = true
  nf : normal e = true
  nesting : depth e ≤ MAX_NESTING
  tokenCount : tokens e ≤ MAX_TOKENS

structure CanonicalRepresentable (Γ : Scope) (entry : EntryMode) (ty : Option Ty) (e : Expr) :
    Prop extends Form ty e where
  fresh : PR1 Γ
  unambiguous : PR2 Γ entry
  roles : PR3 Γ
  grouped : PR4 Γ
  scale : PR5 Γ
  byteCount : ∀ S, bytes (write S Γ e []) ≤ MAX_SOURCE_BYTES

def print_S (S : Surface) (Γ : Scope) (_entry : EntryMode) (e : Expr) : Result Text :=
  if inScope false e then
    if depth e ≤ MAX_NESTING ∧ tokens e ≤ MAX_TOKENS then
      let out := write S Γ e []
      if bytes out ≤ MAX_SOURCE_BYTES then .ok out else .error .Limit
    else .error .Limit
  else .error .Unknown

/-- Consume a literal while leaving unrelated suffix characters untouched. -/
private def eat : Text → Text → Option Text
  | [], input => some input
  | a :: as, b :: bs => if a = b then eat as bs else none
  | _ :: _, [] => none

private theorem eat_prefix (s k : Text) : eat s (s ++ k) = some k := by
  induction s with
  | nil => rfl
  | cons c cs ih =>
    change (if c = c then eat cs (cs ++ k) else none) = _
    rw [if_pos rfl]
    exact ih

private def literal (word input : Text) (e : Expr) (err : Error := .Syntax) :
    Result (Expr × Text) :=
  match eat word input with | some rest => .ok (e, rest) | none => .error err

private abbrev Step := Result (Expr × Text)

private def finishNeg (r : Step) : Step := do
  let (e, ys) ← r
  let ')' :: k := ys | .error .Syntax
  return (.neg e, k)

private def finishAll (r : Step) : Step := do
  let (e, xs) ← r
  let ')' :: k := xs | .error .Syntax
  return (.all e, k)

private def finishRight (a : Expr) (r : Step) : Step := do
  let (b, zs) ← r
  let ')' :: k := zs | .error .Syntax
  return (.iff a b, k)

private def finishLeft (S : Surface) (right : Expr → Text → Step) (r : Step) : Step := do
  let (a, xs) ← r
  let some ys := eat (iffOp S) xs | .error .Syntax
  finishRight a (right a ys)

private def zeroStart : Text → Bool | '0' :: _ => true | _ => false

private def readQuant (S : Surface) (Γ : Scope) (body : Text → Step) (xs : Text) : Step := do
  let some ys := eat (spelling Γ.binder Γ.nextLabel) xs | .error .Unknown
  let some zs := eat (quantDelim S) ys | .error .Syntax
  finishAll (body zs)

private theorem readQuant_prefix (S : Surface) (Γ : Scope) (body : Text → Step) (xs : Text) :
    readQuant S Γ body (spelling Γ.binder Γ.nextLabel ++ (quantDelim S ++ xs)) =
      finishAll (body xs) := by
  unfold readQuant
  rw [eat_prefix]
  cases S <;> rfl

private def variableAt (Γ : Scope) (localOpen : Bool) (xs : Text) : Step :=
  if zeroStart xs then
    match xs with
    | _ :: k => if localOpen && decide (Γ.binder = .v0) then .ok (.bound, k) else .ok (.globalV0, k)
    | [] => .error .Unknown
  else if localOpen then literal (digits Γ.localLabel) xs .bound .Unknown
  else .error .Unknown

private theorem append_assoc (a b c : Text) : (a ++ b) ++ c = a ++ (b ++ c) := by
  induction a with
  | nil => rfl
  | cons _ _ ih => exact congrArg (List.cons _) ih

private theorem positive_head (n : PositiveLabel) (k : Text) : zeroStart (digits n ++ k) = false := by
  induction n generalizing k with
  | first d => cases d <;> rfl
  | snoc p d ih => change zeroStart ((digits p ++ [digit d]) ++ k) = false; rw [append_assoc]; exact ih _

/-- Single non-backtracking descent. Each recursive descent consumes one
    unit of stack fuel. Sibling subtrees reuse the returned stack frame. -/
def descend (S : Surface) (entry : EntryMode) :
    Nat → Scope → Bool → Text → Result (Expr × Text)
  | 0, _, _, _ => .error .FuelExhausted
  | _ + 1, _, _, [] => .error .Syntax
  | f + 1, Γ, localOpen, c :: cs =>
    let input := c :: cs
    if c == 'P' then .ok (.p, cs)
    else if c == 'v' then variableAt Γ localOpen cs
    else if c == '(' then
      if zeroStart cs then literal (cmpText S (some .n)) input .leN .ScaleRequired
      else
        match eat (quant S) cs with
        | some xs => readQuant S Γ (descend S entry f (nested Γ) true) xs
        | none => finishLeft S (fun a => descend S entry f (afterExpr Γ a) localOpen)
            (descend S entry f Γ localOpen cs)
    else if c == negStart S then do
      let '(' :: xs := cs | .error .Syntax
      finishNeg (descend S entry f Γ localOpen xs)
    else if c == '人' || c == '«' then
      match S with
      | .Zh => match voices Γ entry with
        | [.agent] => literal (voiceText S) input .agentReading
        | [] => .error .Unknown
        | _ => .error .Ambiguous
      | _ => literal (voiceText S) input .agentReading
    else if c == 'E' || c == 'e' || c == '以' || c == '拟' then
      literal (callText S .summary) input .exactSummary .Roles
    else if c == '0' then literal (cmpText S (some .n)) input .leN .ScaleRequired
    else .error .Syntax

/-- The core ABI charges a fixed entry minimum before parsing, proportional
    to the actual UTF-8 input. The descent limit also enforces MAX_NESTING. -/
def parse_S (S : Surface) (Γ : Scope) (entry : EntryMode) (ty : Option Ty)
    (fuel : Nat) (s : Text) : Result Expr :=
  if fuel < fuel_bound s then .error .FuelExhausted
  else if bytes s ≤ MAX_SOURCE_BYTES then do
    let (e, rest) ← descend S entry (lower fuel MAX_NESTING) Γ false s
    match rest with
    | [] =>
      if tokens e ≤ MAX_TOKENS then
        if typeFits ty then return e else .error .TypeMismatch
      else .error .Limit
    | _ :: _ => .error .Syntax
  else .error .Limit

private theorem both_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | contradiction

private theorem highL (a b : Nat) : a ≤ higher a b := by
  unfold higher
  split <;> rename_i h
  · exact h
  · exact Nat.le_refl _
private theorem highR (a b : Nat) : b ≤ higher a b := by
  unfold higher
  split <;> rename_i h
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (Nat.lt_of_not_ge h)
private theorem high_le {a b n : Nat} (ha : a ≤ n) (hb : b ≤ n) : higher a b ≤ n := by
  unfold higher
  split <;> assumption

private theorem low_ge {n a b : Nat} (ha : n ≤ a) (hb : n ≤ b) : n ≤ lower a b := by
  unfold lower
  split <;> assumption

private theorem tail_bytes (c : Char) (t : Text) : (bytes t).succ ≤ bytes (c :: t) := by
  change bytes t + 1 ≤ c.utf8Size + bytes t
  rw [Nat.add_comm (bytes t)]
  exact Nat.add_le_add (Char.utf8Size_pos c) (Nat.le_refl _)

private theorem prefix_bytes (p t : Text) : bytes t ≤ bytes (p ++ t) := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons c p ih => exact Nat.le_trans ih (Nat.le_trans (Nat.le_succ _) (tail_bytes c _))

private theorem write_grows (S : Surface) (Γ : Scope) (e : Expr) (k : Text) :
    bytes k ≤ bytes (write S Γ e k) := by
  induction e generalizing Γ k with
  | p => exact prefix_bytes ['P'] _
  | globalV0 => exact prefix_bytes ['v', '0'] _
  | bound => exact prefix_bytes _ _
  | agentReading => exact prefix_bytes _ _
  | leN => exact prefix_bytes _ _
  | exactSummary => exact prefix_bytes _ _
  | group e ih => exact ih Γ k
  | neg e ih =>
    exact Nat.le_trans (prefix_bytes [')'] _) (Nat.le_trans (ih Γ _) (prefix_bytes [negStart S, '('] _))
  | all e ih =>
    exact Nat.le_trans (prefix_bytes [')'] _) (Nat.le_trans (ih (nested Γ) _) (Nat.le_trans
      (prefix_bytes (quantDelim S) _) (Nat.le_trans (prefix_bytes (spelling Γ.binder Γ.nextLabel) _)
      (Nat.le_trans (prefix_bytes (quant S) _) (prefix_bytes ['('] _)))))
  | iff a b ia ib =>
    unfold write
    split
    · exact Nat.le_trans (prefix_bytes [')'] _) (Nat.le_trans (ib (afterExpr Γ a) _) (Nat.le_trans
        (prefix_bytes (iffOp S) _) (Nat.le_trans (ia Γ _) (prefix_bytes ['('] _))))
    · exact Nat.le_trans (ib (afterExpr Γ a) _) (Nat.le_trans (prefix_bytes (iffOp S) _) (ia Γ _))

private theorem depth_bytes (S : Surface) (Γ : Scope) (e : Expr) (k : Text)
    (h4 : PR4 Γ) (nf : normal e = true) : depth e ≤ bytes (write S Γ e k) := by
  induction e generalizing Γ k with
  | group => contradiction
  | p => exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (tail_bytes 'P' _)
  | globalV0 => exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (tail_bytes 'v' _)
  | bound => cases h : Γ.binder <;> unfold write <;> rw [h] <;>
      exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (tail_bytes 'v' _)
  | exactSummary =>
    cases role : Γ.secondRole <;> cases S <;> unfold write <;> rw [role] <;>
      exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (tail_bytes _ _)

  | leN =>
    cases sc : Γ.writtenScale <;> unfold write <;> rw [sc] <;>
      exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (tail_bytes _ _)

  | agentReading =>
    cases S with
    | Zh => exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (tail_bytes '人' _)
    | Math | Ascii => exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (tail_bytes '«' _)
  | neg e ih =>
    exact Nat.le_trans (Nat.succ_le_succ (Nat.le_trans (ih Γ _ h4 nf) (prefix_bytes ['('] _)))
      (tail_bytes (negStart S) _)
  | all e ih =>
    have behind := Nat.le_trans (ih (nested Γ) (')' :: k) h4 nf) (Nat.le_trans (prefix_bytes (quantDelim S) _)
      (Nat.le_trans (prefix_bytes (spelling Γ.binder Γ.nextLabel) _) (prefix_bytes (quant S) _)))
    exact Nat.le_trans (Nat.succ_le_succ behind) (tail_bytes '(' _)
  | iff a b ia ib =>
    have ha := ia Γ (iffOp S ++ write S (afterExpr Γ a) b (')' :: k)) h4 (both_true nf).1
    have hb := Nat.le_trans (ib (afterExpr Γ a) (')' :: k) h4 (both_true nf).2) (Nat.le_trans
      (prefix_bytes (iffOp S) _) (write_grows S Γ a _))
    unfold write
    rw [show Γ.groupIff = true from h4, if_pos rfl]
    exact Nat.le_trans (Nat.succ_le_succ (high_le ha hb)) (tail_bytes '(' _)

private theorem no_bare_quant (S : Surface) (Γ : Scope) (e : Expr) (k : Text)
    (g : PR4 Γ) : eat (quant S) (write S Γ e k) = none := by
  induction e generalizing Γ k with
  | group _ ih => exact ih Γ k g
  | bound => cases h : Γ.binder <;> unfold write <;> rw [h] <;> cases S <;> rfl
  | iff a b _ _ => unfold write; rw [show Γ.groupIff = true from g, if_pos rfl]; cases S <;> rfl
  | exactSummary => cases r : Γ.secondRole <;> unfold write <;> rw [r] <;> cases S <;> rfl
  | leN => cases sc : Γ.writtenScale <;> unfold write <;> rw [sc] <;> cases S <;> rfl
  | p | globalV0 | all | neg | agentReading => cases S <;> rfl

private theorem no_bare_zero (S : Surface) (Γ : Scope) (e : Expr) (k : Text)
    (g : PR4 Γ) (sc : PR5 Γ) : zeroStart (write S Γ e k) = false := by
  induction e generalizing Γ k with
  | group _ ih => exact ih Γ k g sc
  | bound => cases h : Γ.binder <;> unfold write <;> rw [h] <;> rfl
  | iff => unfold write; rw [show Γ.groupIff = true from g, if_pos rfl]; rfl
  | exactSummary => cases r : Γ.secondRole <;> unfold write <;> rw [r] <;> cases S <;> rfl
  | leN => unfold write; rw [show Γ.writtenScale = some .n from sc]; rfl
  | p | globalV0 | all | neg | agentReading => cases S <;> rfl

private theorem next_operand (S : Surface) (right : Expr → Text → Step) (a : Expr) (k : Text) :
    finishLeft S right (.ok (a, iffOp S ++ k)) = finishRight a (right a k) := by
  cases S <;> rfl

private theorem read_write (S : Surface) (Γ : Scope) (entry : EntryMode)
    (h1 : PR1 Γ) (h2 : PR2 Γ entry) (h3 : PR3 Γ) (h4 : PR4 Γ) (h5 : PR5 Γ)
    (e : Expr) (f : Nat) (localOpen : Bool) (k : Text) (nf : normal e = true)
    (closed : inScope localOpen e = true) (enough : depth e ≤ f) :
    descend S entry f Γ localOpen (write S Γ e k) = .ok (e, k) := by
  induction e generalizing Γ f localOpen k with
  | group => contradiction
  | p =>
    cases f with
    | zero => contradiction
    | succ => rfl
  | globalV0 =>
    cases f with
    | zero => contradiction
    | succ f =>
      change variableAt Γ localOpen ('0' :: k) = _
      unfold variableAt
      rw [show Γ.binder = .v1 from h1]
      cases localOpen <;> rfl
  | bound =>
    cases f with
    | zero => contradiction
    | succ f =>
      change localOpen = true at closed
      subst localOpen
      unfold write
      rw [show Γ.binder = .v1 from h1]
      change variableAt Γ true (digits Γ.localLabel ++ k) = _
      unfold variableAt
      rw [positive_head]
      change literal (digits Γ.localLabel) (digits Γ.localLabel ++ k) .bound .Unknown = _
      unfold literal
      rw [eat_prefix]
  | neg e ih =>
    cases f with
    | zero => contradiction
    | succ f =>
      have step := ih Γ h1 h2 h3 h4 h5 f localOpen (')' :: k) nf closed (Nat.le_of_succ_le_succ enough)
      cases S <;> exact congrArg finishNeg step
  | all e ih =>
    cases f with
    | zero => contradiction
    | succ f =>
      have step := ih (nested Γ) h1 h2 h3 h4 h5 f true (')' :: k) nf closed (Nat.le_of_succ_le_succ enough)
      cases S <;> (
        change readQuant _ Γ _ (spelling Γ.binder Γ.nextLabel ++ (quantDelim _ ++ _)) = _
        rw [readQuant_prefix]
        exact congrArg finishAll step)
  | iff a b ia ib =>
    cases f with
    | zero => contradiction
    | succ f =>
      have room := Nat.le_of_succ_le_succ enough
      have right := ib (afterExpr Γ a) h1 h2 h3 h4 h5 f localOpen (')' :: k) (both_true nf).2 (both_true closed).2
        (Nat.le_trans (highR _ _) room)
      have left := ia Γ h1 h2 h3 h4 h5 f localOpen (iffOp S ++ write S (afterExpr Γ a) b (')' :: k)) (both_true nf).1
        (both_true closed).1 (Nat.le_trans (highL _ _) room)
      unfold write
      rw [show Γ.groupIff = true from h4, if_pos rfl]
      unfold descend
      rw [no_bare_zero S Γ a _ h4 h5, no_bare_quant S Γ a _ h4]
      change finishLeft S (fun a => descend S entry f (afterExpr Γ a) localOpen) (descend S entry f Γ localOpen _) = _
      rw [left]
      rw [next_operand, right]
      rfl
  | agentReading =>
    cases f with
    | zero => contradiction
    | succ f =>
      cases S with
      | Math | Ascii => rfl
      | Zh =>
        change (match voices Γ entry with
              | [.agent] => literal _ _ .agentReading
              | [] => .error .Unknown
              | _ => .error .Ambiguous) = _
        rw [show voices Γ entry = [.agent] from h2]
        rfl
  | exactSummary =>
    cases f with
    | zero => contradiction
    | succ f =>
      unfold write
      rw [show Γ.secondRole = .summary from h3]
      cases S <;> rfl
  | leN =>
    cases f with
    | zero => contradiction
    | succ f =>
      unfold write
      rw [show Γ.writtenScale = some .n from h5]
      cases S <;> rfl

theorem tri_surface_roundtrip_total (S : Surface) (Γ : Scope) (entry : EntryMode) (ty : Option Ty)
    (e : Expr) (h : CanonicalRepresentable Γ entry ty e) :
    ∃ s, print_S S Γ entry e = .ok s ∧ parse_S S Γ entry ty (fuel_bound s) s = .ok e := by
  let s := write S Γ e []
  refine ⟨s, ?_, ?_⟩
  · unfold print_S
    rw [h.closed, if_pos rfl, if_pos ⟨h.nesting, h.tokenCount⟩, if_pos (h.byteCount S)]
  · have enoughBytes : bytes s ≤ fuel_bound s := Nat.le_trans
      (Nat.le_mul_of_pos_right _ (by decide : 0 < 16)) (Nat.le_add_right _ 64)
    have room := low_ge (Nat.le_trans (depth_bytes S Γ e [] h.grouped h.nf) enoughBytes) h.nesting
    have read := read_write S Γ entry h.fresh h.unambiguous h.roles h.grouped h.scale e
      (lower (fuel_bound s) MAX_NESTING) false [] h.nf h.closed room
    unfold parse_S
    rw [if_neg (Nat.lt_irrefl _), if_pos (h.byteCount S), read]
    change (if tokens e ≤ MAX_TOKENS then
              if typeFits ty then .ok e else .error .TypeMismatch else .error .Limit) = (Except.ok e : Result Expr)
    rw [if_pos h.tokenCount, h.typed, if_pos rfl]

theorem «三表往返同构» (S : Surface) (Γ : Scope) (entry : EntryMode) (ty : Option Ty)
    (e : Expr) (h : CanonicalRepresentable Γ entry ty e) :
    ∃ s, print_S S Γ entry e = .ok s ∧ parse_S S Γ entry ty (fuel_bound s) s = .ok e :=
  tri_surface_roundtrip_total S Γ entry ty e h

def standardScope : Scope := ⟨.v1, [.agent], [.agent], .summary, true, some .n, .first .one, .first .one⟩
def e0 : Expr := .p

theorem fuel_boundary :
    CanonicalRepresentable standardScope .ordinary (some .prop) e0 ∧
    print_S .Ascii standardScope .ordinary e0 = .ok ['P'] ∧
    fuel_bound ['P'] = 80 ∧
    parse_S .Ascii standardScope .ordinary (some .prop) (fuel_bound ['P']) ['P'] = .ok e0 ∧
    parse_S .Ascii standardScope .ordinary (some .prop) (fuel_bound ['P'] - 1) ['P'] =
      .error .FuelExhausted := by
  refine ⟨⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, rfl, rfl, ?_⟩,
    rfl, rfl, rfl, rfl⟩
  intro S
  cases S <;> decide

inductive Condition where | PR1 | PR2 | PR3 | PR4 | PR5 deriving DecidableEq

def holds (Γ : Scope) (entry : EntryMode) : Condition → Prop
  | .PR1 => PR1 Γ
  | .PR2 => PR2 Γ entry
  | .PR3 => PR3 Γ
  | .PR4 => PR4 Γ
  | .PR5 => PR5 Γ

/-- All remaining hypotheses are retained. The printer must succeed, and the
    observed parser answer must differ from the exact input AST. -/
structure Failure (removed : Condition) (Γ : Scope) (entry : EntryMode) (S : Surface)
    (e : Expr) (text : Text) (observed : Result Expr) : Prop where
  form : Form (some .prop) e
  bytesOk : ∀ style, bytes (write style Γ e []) ≤ MAX_SOURCE_BYTES
  remaining : ∀ c, c ≠ removed → holds Γ entry c
  missing : ¬ holds Γ entry removed
  printed : print_S S Γ entry e = .ok text
  parsed : parse_S S Γ entry (some .prop) (fuel_bound text) text = observed
  different : observed ≠ .ok e

def staleBinder := {standardScope with binder := .v0}
def ambiguousVoice := {standardScope with productiveVoices := [.agent, .patient]}
def duplicateRole := {standardScope with secondRole := .live}
def bareIff := {standardScope with groupIff := false}
def bareScale := {standardScope with writtenScale := none}

theorem pr1_necessary : Failure .PR1 staleBinder .ordinary .Ascii (.all .globalV0)
    ['(','f','o','r','a','l','l',' ','v','0',' ',':',' ','P','r','o','p',',',' ','v','0',')']
    (.ok (.all .bound)) := by
  refine ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · intro S; cases S <;> decide
  · intro c hc; cases c <;> first | exact rfl | exact False.elim (hc rfl)
  · intro h; cases h
  · intro h; cases h

theorem pr2_necessary : Failure .PR2 ambiguousVoice .productive .Zh .agentReading
    ['人','蔽'] (.error .Ambiguous) := by
  refine ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · intro S; cases S <;> decide
  · intro c hc; cases c <;> first | exact rfl | exact False.elim (hc rfl)
  · intro h; cases h
  · intro h; cases h

theorem pr3_necessary : Failure .PR3 duplicateRole .ordinary .Ascii .exactSummary
    ['E', 'x', 'a', 'c', 't', 'S', 'u', 'm', 'm', 'a', 'r', 'y', '(', 'l', 'i', 'v', 'e', ':', '=', 'L', ',', ' ', 'l', 'i', 'v', 'e', ':', '=', 'q', ')']
    (.error .Roles) := by
  refine ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · intro S; cases S <;> decide
  · intro c hc; cases c <;> first | exact rfl | exact False.elim (hc rfl)
  · intro h; cases h
  · intro h; cases h

theorem pr4_necessary : Failure .PR4 bareIff .ordinary .Ascii (.iff (.iff .p .p) .p)
    ['P',' ','<','-','>',' ','P',' ','<','-','>',' ','P'] (.error .Syntax) := by
  refine ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · intro S; cases S <;> decide
  · intro c hc; cases c <;> first | exact rfl | exact False.elim (hc rfl)
  · intro h; cases h
  · intro h; cases h

theorem pr5_necessary : Failure .PR5 bareScale .ordinary .Ascii .leN
    ['0',' ','<','=',' ','1'] (.error .ScaleRequired) := by
  refine ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · intro S; cases S <;> decide
  · intro c hc; cases c <;> first | exact rfl | exact False.elim (hc rfl)
  · intro h; cases h
  · intro h; cases h

end TriSurfaceRoundtrip
