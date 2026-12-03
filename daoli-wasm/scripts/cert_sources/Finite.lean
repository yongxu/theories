import Init

set_option autoImplicit false

set_option genInjectivity false

namespace FW
noncomputable section

/- The input model carries its finite-table observation vector and the six indices
checked by the source model. The claim's constructor fixes its vector width. -/

inductive Kind where
  | modal
  | enriched
  | gfp
  | clocks
  | coupled
  | param
  | anti


inductive ClaimCore where
  | modal (a b c : Bool)
  | enriched (a b : Bool)
  | gfp (a b c d : Bool)
  | clocks (a b c d e : Bool)
  | coupled (a b c d e f g h : Bool)
  | param (a b c d : Bool)
  | anti (a b c d : Bool)


def kind : ClaimCore → Kind :=
  ClaimCore.rec (motive := fun _ => Kind)
  (fun _ _ _ => Kind.modal)
  (fun _ _ => Kind.enriched)
  (fun _ _ _ _ => Kind.gfp)
  (fun _ _ _ _ _ => Kind.clocks)
  (fun _ _ _ _ _ _ _ _ => Kind.coupled)
  (fun _ _ _ _ => Kind.param)
  (fun _ _ _ _ => Kind.anti)

def profile : ClaimCore → List Bool :=
  ClaimCore.rec (motive := fun _ => List Bool)
  (fun a b c => [a, b, c])
  (fun a b => [a, b])
  (fun a b c d => [a, b, c, d])
  (fun a b c d e => [a, b, c, d, e])
  (fun a b c d e f g h => [a, b, c, d, e, f, g, h])
  (fun a b c d => [a, b, c, d])
  (fun a b c d => [a, b, c, d])

def band (x y : Bool) : Bool := Bool.rec false y x
def bor (x y : Bool) : Bool := Bool.rec y true x
def neg (x : Bool) : Bool := Bool.rec true false x
def within (x y n eqv : Bool) : Bool :=
  band (neg (band x y)) (bor (band (neg (bor x y)) (bor (neg eqv) (neg n))) (band (bor x y) n))

def violation : ClaimCore → Bool :=
  ClaimCore.rec (motive := fun _ => Bool)
  (fun a b c => band a (band b (neg c)))
  (fun a b => band (neg a) b)
  (fun a b c d => band (band a b) (neg (bor c d)))
  (fun a b c d e => bor (bor a b) (neg (band c (band d e))))
  (fun a b c d e f g h => band (within (band a e) (band b f) g h) (neg (within (band c e) (band d f) g h)))
  (fun a b c d => band (band a b) (band c (neg d)))
  (fun a b c d => band (band a (neg b)) (band (neg c) d))

-- Small decidable observations, expressed with direct eliminators for both kernels.
def sameBit (a b : Bool) : Bool := Bool.rec (neg b) b a
theorem sameBit_self (b : Bool) : sameBit b b = true := Bool.rec rfl rfl b

def compareList {α : Type} (cmp : α → α → Bool) : List α → List α → Bool :=
  List.rec (motive := fun _ => List α → Bool)
    (List.rec (motive := fun _ => Bool) true (fun _ _ _ => false))
    (fun x _ next => List.rec (motive := fun _ => Bool) false (fun y t _ => band (cmp x y) (next t)))

theorem bandSelf (a b : Bool) (ha : a = true) (hb : b = true) : band a b = true :=
  @Eq.rec Bool true (fun x _ => band x b = true) hb a ha.symm

theorem compareSelf {α : Type} (cmp : α → α → Bool) (h : ∀ x, cmp x x = true)
    (xs : List α) : compareList cmp xs xs = true :=
  List.rec (motive := fun t => compareList cmp t t = true) rfl
    (fun x t ih => (show band (cmp x x) (compareList cmp t t) = true from bandSelf _ _ (h x) ih)) xs

-- Six inspected addresses are a single list so the same bound check applies to each.
inductive FinModel where
  | mk (size left right context other imageLeft imageRight : Nat) (observed : Kind → List Bool)

def natLt : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (Nat.rec false (fun _ _ => true))
    (fun _ next => Nat.rec false (fun n _ => next n))

def diff (i j : Nat) : Bool := bor (natLt i j) (natLt j i)

def regular (m : FinModel) (cl : ClaimCore) : Bool :=
  FinModel.rec (motive := fun _ => Bool)
    (fun n i j u v _ _ _ => band (natLt 1 n) (band (diff i j)
      (Kind.rec true true true true true true (diff u v) (kind cl)))) m

def bounded : FinModel → Bool :=
  FinModel.rec (motive := fun _ => Bool)
    (fun n i j u v p q _ => band (natLt i n) (band (natLt j n)
      (band (natLt u n) (band (natLt v n) (band (natLt p n) (natLt q n))))))

def NonDegenerate (m : FinModel) (cl : ClaimCore) : Prop := regular m cl = true
def IndicesInBounds (m : FinModel) : Prop := bounded m = true

def observed : FinModel → Kind → List Bool :=
  FinModel.rec (motive := fun _ => Kind → List Bool) (fun _ _ _ _ _ _ _ observe => observe)
def b1_replay (m : FinModel) (cl : ClaimCore) : Bool :=
  band (violation cl) (compareList sameBit (observed m (kind cl)) (profile cl))


inductive Digit where
  | x0
  | x1
  | x2
  | x3
  | x4
  | x5
  | x6
  | x7
  | x8
  | x9
  | xa
  | xb
  | xc
  | xd
  | xe
  | xf


def digitBits : Digit → List Bool :=
  Digit.rec (motive := fun _ => List Bool)
    [false, false, false, false]
    [true, false, false, false]
    [false, true, false, false]
    [true, true, false, false]
    [false, false, true, false]
    [true, false, true, false]
    [false, true, true, false]
    [true, true, true, false]
    [false, false, false, true]
    [true, false, false, true]
    [false, true, false, true]
    [true, true, false, true]
    [false, false, true, true]
    [true, false, true, true]
    [false, true, true, true]
    [true, true, true, true]


inductive Byte where
  | mk (high low : Digit)
abbrev Bytes := List Byte

def sameDigit (a b : Digit) : Bool := compareList sameBit (digitBits a) (digitBits b)
theorem sameDigit_self (a : Digit) : sameDigit a a = true := compareSelf sameBit sameBit_self _

def sameByte (a b : Byte) : Bool := Byte.rec (motive := fun _ => Bool)
  (fun x y => Byte.rec (motive := fun _ => Bool) (fun u v => band (sameDigit x u) (sameDigit y v)) b) a

theorem sameByte_self (a : Byte) : sameByte a a = true :=
  Byte.rec (motive := fun x => sameByte x x = true)
    (fun x y => (show band (sameDigit x x) (sameDigit y y) = true from
      bandSelf _ _ (sameDigit_self x) (sameDigit_self y))) a

-- The ROM consists of shared DCERT-v1 byte substrings. High nibbles are
-- opcodes; a low nibble and the following substring are the operands.
inductive Rope where
  | empty | join (left right : Rope)
  | b0 (low : Digit) (rest : Rope)
  | b1 (low : Digit) (rest : Rope)
  | b2 (low : Digit) (rest : Rope)
  | b3 (low : Digit) (rest : Rope)
  | b4 (low : Digit) (rest : Rope)
  | b5 (low : Digit) (rest : Rope)
  | b6 (low : Digit) (rest : Rope)
  | b7 (low : Digit) (rest : Rope)
  | b8 (low : Digit) (rest : Rope)
  | b9 (low : Digit) (rest : Rope)
  | ba (low : Digit) (rest : Rope)
  | bb (low : Digit) (rest : Rope)
  | bc (low : Digit) (rest : Rope)
  | bd (low : Digit) (rest : Rope)
  | be (low : Digit) (rest : Rope)
  | bf (low : Digit) (rest : Rope)

def render : Rope → Bytes → Bytes :=
  Rope.rec (motive := fun _ => Bytes → Bytes) (fun tail => tail)
    (fun _ _ l r tail => l (r tail))
    (fun low _ rest tail => Byte.mk .x0 low :: rest tail)
    (fun low _ rest tail => Byte.mk .x1 low :: rest tail)
    (fun low _ rest tail => Byte.mk .x2 low :: rest tail)
    (fun low _ rest tail => Byte.mk .x3 low :: rest tail)
    (fun low _ rest tail => Byte.mk .x4 low :: rest tail)
    (fun low _ rest tail => Byte.mk .x5 low :: rest tail)
    (fun low _ rest tail => Byte.mk .x6 low :: rest tail)
    (fun low _ rest tail => Byte.mk .x7 low :: rest tail)
    (fun low _ rest tail => Byte.mk .x8 low :: rest tail)
    (fun low _ rest tail => Byte.mk .x9 low :: rest tail)
    (fun low _ rest tail => Byte.mk .xa low :: rest tail)
    (fun low _ rest tail => Byte.mk .xb low :: rest tail)
    (fun low _ rest tail => Byte.mk .xc low :: rest tail)
    (fun low _ rest tail => Byte.mk .xd low :: rest tail)
    (fun low _ rest tail => Byte.mk .xe low :: rest tail)
    (fun low _ rest tail => Byte.mk .xf low :: rest tail)


-- A row dictionary is a complete finite trie indexed by the measured bit vector.
inductive Trie where
  | absent | entry (payload : Rope) | split (zero one : Trie)

def findRow : Trie → List Bool → Rope :=
  Trie.rec (motive := fun _ => List Bool → Rope) (fun _ => .empty) (fun r _ => r)
    (fun _ _ z o => List.rec (motive := fun _ => Rope) .empty
      (fun bit bits _ => Bool.rec (z bits) (o bits) bit))

abbrev Dictionary := Kind → Trie
def payload (dict : Dictionary) (cl : ClaimCore) : Bytes :=
  render (findRow (dict (kind cl)) (profile cl)) []

def prepend : Bytes → Bytes → Bytes :=
  List.rec (motive := fun _ => Bytes → Bytes) (fun tail => tail) (fun x _ f tail => x :: f tail)

-- DCERT magic and little-endian version. The remainder includes the root id,
-- checked declarations, witness application and 32-byte checksum.
def header : Bytes :=
  [⟨.x4,.x4⟩, ⟨.x4,.x3⟩, ⟨.x4,.x5⟩, ⟨.x5,.x2⟩, ⟨.x5,.x4⟩, ⟨.x0,.x1⟩,
   ⟨.x0,.x1⟩, ⟨.x0,.x0⟩, ⟨.x0,.x0⟩, ⟨.x0,.x0⟩]

def consume : Bytes → (Bytes → Bool) → Bytes → Bool :=
  List.rec (motive := fun _ => (Bytes → Bool) → Bytes → Bool) (fun k => k)
    (fun b _ step k => List.rec (motive := fun _ => Bool) false
      (fun x xs _ => band (sameByte b x) (step k xs)))

theorem consume_prepend (p : Bytes) (k : Bytes → Bool) (tail : Bytes) :
    consume p k (prepend p tail) = k tail :=
  List.rec (motive := fun q => consume q k (prepend q tail) = k tail) rfl
    (fun b q ih => (show band (sameByte b b) (consume q k (prepend q tail)) = k tail from sameByte_self b ▸ ih)) p

def headerOf (cl : ClaimCore) : Bytes :=
  Kind.rec header header header header header header header (kind cl)
def frame (dict : Dictionary) (cl : ClaimCore) := prepend (headerOf cl) (payload dict cl)
def length : Bytes → Nat := List.rec 0 (fun _ _ n => Nat.succ n)
def enough : Bytes → Nat → Bool := List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
  (fun _ _ rest => Nat.rec false (fun n _ => rest n))
theorem enough_self (xs : Bytes) : enough xs (length xs) = true :=
  List.rec (motive := fun x => enough x (length x) = true) rfl (fun _ _ ih => ih) xs

inductive Result (α : Type) where | ok (a : α) | error
inductive Effect where | cleanS1
def require {α : Type} (b : Bool) (value : Result α) : Result α := Bool.rec .error value b

def emitWith (dict : Dictionary) (m : FinModel) (cl : ClaimCore) : Result Bytes :=
  require (regular m cl) (require (bounded m) (require (b1_replay m cl) (.ok (frame dict cl))))

/-- Lookup uses both the template and each measured bit. Its row contains the
closed negation at the DCERT root; the expected goal comes from the caller. -/
inductive Goal where | negatedClosed (cl : ClaimCore)
def negated_closed_goal (cl : ClaimCore) : Goal := .negatedClosed cl
def budgetWith (dict : Dictionary) (_ : FinModel) (cl : ClaimCore) := length (frame dict cl)
def checkRow (p row : Bytes) (valid : Bool) (budget : Nat) (bytes : Bytes) : Result Effect :=
  require (enough bytes budget) (require valid (require (consume p (compareList sameByte row) bytes) (.ok .cleanS1)))
def checkWith (dict : Dictionary) (budget : Nat) (expected : Goal) (bytes : Bytes) : Result Effect :=
  Goal.rec (motive := fun _ => Result Effect)
    (fun cl => checkRow (headerOf cl) (payload dict cl) (violation cl) budget bytes) expected

theorem firstOfBoth (a b : Bool) : band a b = true → a = true :=
  Bool.rec (motive := fun x => band x b = true → x = true) (fun h => h) (fun _ => rfl) a

theorem require3 {α : Type} (a b c : Bool) (ha : a = true) (hb : b = true) (hc : c = true)
    (v : Result α) : require a (require b (require c v)) = v :=
  @Eq.rec Bool true (fun x _ => require x (require b (require c v)) = v)
    (@Eq.rec Bool true (fun y _ => require y (require c v) = v)
      (@Eq.rec Bool true (fun z _ => require z v = v) rfl c hc.symm) b hb.symm) a ha.symm

theorem eqThrough (a b c : Bool) (h : a = b) (j : b = c) : a = c := Eq.trans h j

theorem frameConsumed (p bytes : Bytes) :
    consume p (compareList sameByte bytes) (prepend p bytes) = true :=
  eqThrough _ _ _ (consume_prepend p (compareList sameByte bytes) bytes) (compareSelf sameByte sameByte_self bytes)

theorem rowAccepted (p row : Bytes) (v : Bool) (hv : v = true) :
    checkRow p row v (length (prepend p row)) (prepend p row) = .ok .cleanS1 :=
  require3 _ _ _ (enough_self _) hv (frameConsumed p row) _

theorem checkFrame (dict : Dictionary) (m : FinModel) (cl : ClaimCore) (hr : b1_replay m cl = true) :
  checkWith dict (budgetWith dict m cl) (negated_closed_goal cl) (frame dict cl) = .ok .cleanS1 :=
  rowAccepted (headerOf cl) (payload dict cl) (violation cl) (firstOfBoth _ _ hr)

theorem emitFrame (dict : Dictionary) (m : FinModel) (cl : ClaimCore)
    (hn : NonDegenerate m cl) (hi : IndicesInBounds m) (hr : b1_replay m cl = true) :
    emitWith dict m cl = .ok (frame dict cl) :=
  require3 _ _ _ hn hi hr _

theorem replaySound (dict : Dictionary) (m : FinModel) (cl : ClaimCore)
    (hn : NonDegenerate m cl) (hi : IndicesInBounds m) (hr : b1_replay m cl = true) :
    ∃ bytes, emitWith dict m cl = .ok bytes ∧
      checkWith dict (budgetWith dict m cl) (negated_closed_goal cl) bytes = .ok .cleanS1 :=
  ⟨_, emitFrame dict m cl hn hi hr, checkFrame dict m cl hr⟩
end
end FW
