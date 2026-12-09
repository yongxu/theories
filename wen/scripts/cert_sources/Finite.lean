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

-- Shared byte substrings form an acyclic representation of the closed template fields.
inductive Rope where
  | empty | join (left right : Rope) | byte (high low : Digit) (rest : Rope)

def render : Rope → Bytes → Bytes :=
  Rope.rec (motive := fun _ => Bytes → Bytes) (fun tail => tail)
    (fun _ _ l r tail => l (r tail))
    (fun high low _ rest tail => Byte.mk high low :: rest tail)

-- A row dictionary is a complete finite trie indexed by the measured bit vector.
inductive Trie where
  | absent | entry (payload : Rope) | split (zero one : Trie)

def findRow : Trie → List Bool → Rope :=
  Trie.rec (motive := fun _ => List Bool → Rope) (fun _ => .empty) (fun r _ => r)
    (fun _ _ z o => List.rec (motive := fun _ => Rope) .empty
      (fun bit bits _ => Bool.rec (z bits) (o bits) bit))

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

def rootWord (cl : ClaimCore) : Bytes :=
  let low := Kind.rec Digit.x5 Digit.x6 Digit.x7 Digit.x8 Digit.x9 Digit.xa Digit.xb (kind cl)
  [⟨.x0,low⟩, ⟨.x0,.x0⟩, ⟨.x0,.x0⟩, ⟨.x0,.x0⟩]

def measurement : List Bool → Bytes :=
  List.rec [] (fun bit _ tail => Byte.mk .x3 (Bool.rec Digit.x0 Digit.x1 bit) :: tail)

inductive Result (α : Type) where | ok (a : α) | error
inductive Effect where | cleanS1
def require {α : Type} (b : Bool) (value : Result α) : Result α := Bool.rec .error value b
inductive Goal where | negatedClosed (cl : ClaimCore)
def negated_closed_goal (cl : ClaimCore) : Goal := .negatedClosed cl

-- The static byte count folds the template layout, without emitting bytes.
def octets : Bytes → Rope :=
  List.rec .empty (fun b _ tail => Byte.rec (fun high low => Rope.byte high low tail) b)

def width : Rope → Nat → Nat :=
  Rope.rec (motive := fun _ => Nat → Nat) (fun n => n) (fun _ _ l r n => l (r n))
    (fun _ _ _ rest n => Nat.succ (rest n))

def length : Bytes → Nat := List.rec 0 (fun _ _ n => Nat.succ n)
theorem render_width (r : Rope) (tail : Bytes) : length (render r tail) = width r (length tail) := by
  induction r generalizing tail with
  | empty => rfl
  | join a b ia ib => exact (ia _).trans (congrArg (width a) (ib tail))
  | byte _ _ r ih => exact congrArg Nat.succ (ih tail)

def enough : Bytes → Nat → Bool := List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
  (fun _ _ rest => Nat.rec false (fun n _ => rest n))
theorem enough_self (xs : Bytes) : enough xs (length xs) = true :=
  List.rec (motive := fun x => enough x (length x) = true) rfl (fun _ _ ih => ih) xs

theorem consume_render (r : Rope) (k : Bytes → Bool) (tail : Bytes) :
    consume (render r []) k (render r tail) = k tail := by
  have append_render (q : Rope) (xs ys : Bytes) :
      render q (prepend xs ys) = prepend (render q xs) ys := by
    induction q generalizing xs with
    | empty => rfl
    | join a b ia ib => exact (congrArg (render a) (ib xs)).trans (ia _)
    | byte _ _ r ih => exact congrArg (List.cons _) (ih xs)
  exact (congrArg (consume (render r []) k) (append_render r [] tail)).trans (consume_prepend _ _ _)

def emitParts : List Rope → Bytes := List.rec [] (fun r _ tail => render r tail)
def byteBudget : List Rope → Nat := List.rec 0 (fun r _ tail => width r tail)
def checkParts : List Rope → Bytes → Bool :=
  List.rec (List.rec true (fun _ _ _ => false)) (fun r _ next => consume (render r []) next)

theorem partsWidth (rs : List Rope) : length (emitParts rs) = byteBudget rs :=
  List.rec (motive := fun rs => length (emitParts rs) = byteBudget rs) rfl
    (fun r tail ih => (render_width r (emitParts tail)).trans (congrArg (width r) ih)) rs

theorem partsChecked (rs : List Rope) : checkParts rs (emitParts rs) = true :=
  List.rec (motive := fun rs => checkParts rs (emitParts rs) = true) rfl
    (fun r tail ih => (consume_render r (checkParts tail) (emitParts tail)).trans ih) rs

theorem firstOfBoth (a b : Bool) : band a b = true → a = true :=
  Bool.rec (motive := fun x => band x b = true → x = true) (fun h => h) (fun _ => rfl) a

theorem require3 {α : Type} (a b c : Bool) (ha : a = true) (hb : b = true) (hc : c = true)
    (v : Result α) : require a (require b (require c v)) = v :=
  @Eq.rec Bool true (fun x _ => require x (require b (require c v)) = v)
    (@Eq.rec Bool true (fun y _ => require y (require c v) = v)
      (@Eq.rec Bool true (fun z _ => require z v = v) rfl c hc.symm) b hb.symm) a ha.symm

def emitRow (rs : List Rope) (m : FinModel) (cl : ClaimCore) : Result Bytes :=
  require (regular m cl) (require (bounded m) (require (b1_replay m cl) (.ok (emitParts rs))))
def acceptRow (rs : List Rope) (valid : Bool) (budget : Nat) (bytes : Bytes) : Result Effect :=
  require (enough bytes budget) (require valid (require (checkParts rs bytes) (.ok .cleanS1)))

-- One-field parser vectors distinguish equality, truncation, a changed
-- octet, trailing data and an insufficient statically supplied budget.
private def oneField : List Rope := [.byte .x4 .x4 .empty]
example : acceptRow oneField true 1 [⟨.x4,.x4⟩] = .ok .cleanS1 := rfl
example : acceptRow oneField true 1 [] = .error := rfl
example : acceptRow oneField true 1 [⟨.x4,.x5⟩] = .error := rfl
example : acceptRow oneField true 2 [⟨.x4,.x4⟩, ⟨.x0,.x0⟩] = .error := rfl
example : acceptRow oneField true 0 [⟨.x4,.x4⟩] = .error := rfl

theorem emitOK (rs : List Rope) (m : FinModel) (cl : ClaimCore)
    (hn : NonDegenerate m cl) (hi : IndicesInBounds m) (hr : b1_replay m cl = true) :
    emitRow rs m cl = .ok (emitParts rs) := require3 _ _ _ hn hi hr _

theorem acceptOK (rs : List Rope) (valid : Bool) (hv : valid = true) :
    acceptRow rs valid (byteBudget rs) (emitParts rs) = .ok .cleanS1 :=
  let fits := (congrArg (enough (emitParts rs)) (partsWidth rs)).symm.trans (enough_self _)
  require3 _ _ _ fits hv (partsChecked rs) _


end
end FW
