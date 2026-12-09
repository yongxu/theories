import Init
set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-! Replay of a supplied finite counterexample. A witness selects rows in finite tables.
The certificate closes over their *values*. Universal closing of those observations gives
a theorem independent of the addresses at which the model stored them. Scalar observations
here have unit precision (0 and 1); the cycle certificate uses a supplied two-edge lasso.
The DCERT checker below recognizes the emitted two-declaration fragment. -/
namespace FiniteWitness

inductive TemplateKind where
  | Modal | Enriched | GfpScc | CompetingClocks | CoupledPairScale | ParamIndep | AntiRanking
deriving DecidableEq

structure ClaimCore where
  kind : TemplateKind
  measured : List Bool
deriving DecidableEq

structure FinModel where
  size : Nat
  left : Nat
  right : Nat
  context : Nat
  otherContext : Nat
  edge : Nat → Nat → Bool
  pred : Nat → Bool
  image : Nat → Nat
  beforeDistance : Nat → Nat → Bool
  afterDistance : Nat → Nat → Bool
  law : Nat → Nat → Bool
  target : Nat → Nat → Bool
  live : Nat → Nat → Bool
  delay₁ : Bool
  delay₂ : Bool
  deadline₁ : Bool
  deadline₂ : Bool
  deadline₃ : Bool
  initial₁ : Bool
  initial₂ : Bool
  final₁ : Bool
  final₂ : Bool
  weight₁ : Bool
  weight₂ : Bool
  bound : Bool
  equalityScale : Bool

def NonDegenerate (m : FinModel) (cl : ClaimCore) : Prop :=
  2 ≤ m.size ∧ m.left ≠ m.right ∧
    (match cl.kind with | .AntiRanking => m.context ≠ m.otherContext | _ => True)

def IndicesInBounds (m : FinModel) : Prop :=
  m.left < m.size ∧ m.right < m.size ∧ m.context < m.size ∧ m.otherContext < m.size ∧
  m.image m.left < m.size ∧ m.image m.right < m.size

instance (m : FinModel) (cl : ClaimCore) : Decidable (NonDegenerate m cl) := by
  unfold NonDegenerate
  cases cl.kind <;> exact inferInstance
instance (m : FinModel) : Decidable (IndicesInBounds m) := by unfold IndicesInBounds; infer_instance

inductive Test where
  | bit (position : Nat)
  | neg (x : Test)
  | both (x y : Test)
  | either (x y : Test)

private def atOr {α : Type} (default : α) : Nat → List α → α
  | _, [] => default
  | 0, h::_ => h
  | n+1, _::xs => atOr default n xs

def Test.eval (bits : List Bool) : Test → Bool
  | .bit i => atOr false i bits
  | .neg x => !(x.eval bits)
  | .both x y => x.eval bits && y.eval bits
  | .either x y => x.eval bits || y.eval bits

-- The weighted component values are bits. Their sum is 0, 1, or 2.
-- Equality order and ordinary order have different acceptance regions.
private def within (x y bound equality : Test) : Test :=
  .both (.neg (.both x y))
    (.either (.both (.neg (.either x y)) (.either (.neg equality) (.neg bound)))
             (.both (.either x y) bound))

def violation : TemplateKind → Test
  | .Modal => .both (.bit 0) (.both (.bit 1) (.neg (.bit 2)))
  | .Enriched => .both (.neg (.bit 0)) (.bit 1)
  | .GfpScc => .both (.both (.bit 0) (.bit 1)) (.neg (.either (.bit 2) (.bit 3)))
  | .CompetingClocks =>
    .either (.either (.bit 0) (.bit 1)) (.neg (.both (.bit 2) (.both (.bit 3) (.bit 4))))
  | .CoupledPairScale =>
    let x := Test.both (.bit 0) (.bit 4)
    let y := Test.both (.bit 1) (.bit 5)
    let x' := Test.both (.bit 2) (.bit 4)
    let y' := Test.both (.bit 3) (.bit 5)
    .both (within x y (.bit 6) (.bit 7)) (.neg (within x' y' (.bit 6) (.bit 7)))
  | .ParamIndep => .both (.both (.bit 0) (.bit 1)) (.both (.bit 2) (.neg (.bit 3)))
  | .AntiRanking => .both (.both (.bit 0) (.neg (.bit 1))) (.both (.neg (.bit 2)) (.bit 3))

def observations (m : FinModel) : TemplateKind → List Bool
  | .Modal => [m.edge m.left m.right, m.pred m.left, m.pred m.right]
  | .Enriched => [m.beforeDistance m.left m.right, m.afterDistance (m.image m.left) (m.image m.right)]
  | .GfpScc => [m.edge m.left m.right, m.edge m.right m.left, m.pred m.left, m.pred m.right]
  | .CompetingClocks => [m.delay₁, m.delay₂, m.deadline₁, m.deadline₂, m.deadline₃]
  | .CoupledPairScale => [m.initial₁,m.initial₂,m.final₁,m.final₂,m.weight₁,m.weight₂,m.bound,m.equalityScale]
  | .ParamIndep => [m.law m.context m.left,m.law m.context m.right,
                     m.target m.context m.left,m.target m.context m.right]
  | .AntiRanking => [m.live m.context m.left,m.live m.context m.right,
                     m.live m.otherContext m.left,m.live m.otherContext m.right]

def arity : TemplateKind → Nat
  | .Modal => 3 | .Enriched => 2 | .GfpScc => 4 | .CompetingClocks => 5
  | .CoupledPairScale => 8 | .ParamIndep => 4 | .AntiRanking => 4

theorem observations_length (m : FinModel) (k : TemplateKind) :
    (observations m k).length = arity k := by cases k <;> rfl

private theorem both_true (a b : Bool) (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> cases h
  exact ⟨rfl,rfl⟩

def b1_replay (m : FinModel) (cl : ClaimCore) : Bool :=
  decide (observations m cl.kind = cl.measured) && (violation cl.kind).eval (observations m cl.kind)

/-- The closed claim quantified by the DCERT root, expressed in ordinary Lean logic. -/
def ClosedClaim (cl : ClaimCore) : Prop :=
  ∀ bs : List Bool, bs.length = arity cl.kind → bs = cl.measured → (violation cl.kind).eval bs = false

theorem replay_refutes (m : FinModel) (cl : ClaimCore) (h : b1_replay m cl = true) :
    ¬ ClosedClaim cl := by
  intro law
  have ⟨hm,hr⟩ := both_true _ _ h
  exact Bool.noConfusion (hr.symm.trans (law _ (observations_length m cl.kind) (of_decide_eq_true hm)))

abbrev Byte := UInt8
abbrev Bytes := List Byte

/- SHA-256, FIPS 180-4. The checksum covers the magic through the final constructor
argument. UInt32 operations implement the specified modulo-2^32 round arithmetic. -/
private def roundConstants : List Nat := [
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2]

private def beBytes (count n : Nat) : Bytes :=
  (List.range count).reverse.map (fun i => ((n >>> (8*i)) % 256).toUInt8)

-- Nat's built-in machine-word Boolean operators carry extensionality lemmas in
-- their logical implementations. This 32-step fold gives the same bit arithmetic
-- by structural recursion in Init.
private def bitwise (op : Nat → Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, x, y => op (x%2) (y%2) + 2 * bitwise op n (x/2) (y/2)
-- Compute the two four-bit truth tables once. Eight table lookups implement
-- a full word. This keeps exhaustive certificate evaluation within a local test run.
private def nibbleTable (op : Nat → Nat → Nat) : Array Nat :=
  ((List.range 256).map (fun i => bitwise op 4 (i/16) (i%16))).toArray
private def xorTable := nibbleTable (fun x y => (x+y)%2)
private def andTable := nibbleTable Nat.mul
private def wordwise (table : Array Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, x, y =>
    (table[(x%16)*16 + y%16]?.getD 0) + 16 * wordwise table n (x/16) (y/16)
private def xor32 := wordwise xorTable 8
private def and32 := wordwise andTable 8
private def word (x : Nat) := x % 4294967296
private def rot (x n : Nat) := (x >>> n) + word (x <<< (32-n))
private def mix (a b c : Nat) := xor32 (xor32 a b) c
private def atWord := atOr 0

private def schedule (block : Bytes) : List Nat :=
  let first := (List.range 16).map (fun i =>
    ((block.drop (4*i)).take 4).foldl (fun acc b => acc * 256 + b.toNat) 0)
  ((List.range 48).foldl (fun rev _ =>
    let x := atWord 14 rev
    let y := atWord 1 rev
    let s := mix (rot x 7) (rot x 18) (x >>> 3)
    let t := mix (rot y 17) (rot y 19) (y >>> 10)
    word (atWord 15 rev + s + atWord 6 rev + t) :: rev) first.reverse).reverse

private def round (v : List Nat) (kw : Nat × Nat) : List Nat :=
  match v with
  | [a,b,c,d,e,f,g,h] =>
    let ch := xor32 (and32 e f) (and32 (4294967295-e) g)
    let maj := mix (and32 a b) (and32 a c) (and32 b c)
    let t₁ := h + mix (rot e 6) (rot e 11) (rot e 25) + ch + kw.1 + kw.2
    let t₂ := mix (rot a 2) (rot a 13) (rot a 22) + maj
    [word (t₁+t₂),a,b,c,word (d+t₁),e,f,g]
  | _ => []

private def hashBlocks : Nat → Bytes → List Nat → List Nat
  | 0, _, h => h
  | n+1, bytes, h =>
    let words := schedule (bytes.take 64)
    let v := (roundConstants.zip words).foldl round h
    hashBlocks n (bytes.drop 64) (List.zipWith (fun a b => word (a+b)) h v)

def sha256 (data : Bytes) : Bytes :=
  let padded := data ++ [128] ++ List.replicate ((119 - data.length % 64) % 64) 0 ++ beBytes 8 (8 * data.length)
  let h := hashBlocks (padded.length / 64) padded
    [0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19]
  (List.range 8).flatMap (fun i => beBytes 4 (atWord i h))

namespace Wire
def le32 (n : Nat) : Bytes := (beBytes 4 n).reverse
def name (s : String) : Bytes := le32 s.utf8ByteSize ++ s.toUTF8.data.toList
def magic : Bytes := [68,67,69,82,84,1, 1,0,0,0]
def effect : Bytes := [1,0,0,0,0,0,0,0,0]
def prop : Bytes := [0,0]
def var (i : Nat) : Bytes := [1] ++ le32 i
def constTerm (i : Nat) : Bytes := [2] ++ le32 i ++ le32 0 ++ le32 0
def app (f x : Bytes) : Bytes := [5] ++ f ++ x
def binder (tag : Byte) (dom : Bytes) : Bytes := [tag,4] ++ effect ++ effect ++ dom
def pi (a b : Bytes) : Bytes := binder 3 a ++ b
def lam (a b : Bytes) : Bytes := binder 4 a ++ b
def bitTy : Bytes := constTerm 1
def bitVal (b : Bool) : Bytes := constTerm (if b then 3 else 2)
def falseTy : Bytes := pi prop (var 0)
def trueTy : Bytes := pi prop (pi (var 0) (var 1))
def trueProof : Bytes := lam prop (lam (var 0) (var 0))

def carrier : Bytes :=
  [3] ++ le32 1 ++ name "WitnessBit" ++ le32 0 ++ le32 0 ++ effect ++ le32 0 ++ le32 1 ++
  le32 4 ++ name "WitnessBit.rec" ++ le32 0 ++ [0,1,0] ++ le32 2 ++
  le32 2 ++ name "off" ++ bitTy ++ le32 3 ++ name "on" ++ bitTy

/-- Both motives here return a type in Sort 1: WitnessBit : Type, or Prop : Type. -/
def bitCases (cod off on bit : Bytes) : Bytes :=
  let recursor := [2] ++ le32 4 ++ le32 1 ++ [1,0] ++ le32 0
  app (app (app (app recursor (lam bitTy cod)) off) on) bit

def compile (count : Nat) : Test → Bytes
  | .bit i => var (count-1-i)
  | .neg x => bitCases bitTy (bitVal true) (bitVal false) (compile count x)
  | .both x y => bitCases bitTy (bitVal false) (compile count y) (compile count x)
  | .either x y => bitCases bitTy (compile count y) (bitVal true) (compile count x)

def quantify : Nat → Bytes → Bytes
  | 0, body => body
  | n+1, body => pi bitTy (quantify n body)

/-- For each bit binder, require exactly the stored value. The free scrutinees
keep the measured table visible in the expected goal under conversion. -/
def matchesRow (count : Nat) : Nat → List Bool → Bytes
  | _, [] => bitVal true
  | index, b::bs =>
    let tail := matchesRow count (index+1) bs
    let x := var (count-1-index)
    if b then bitCases bitTy (bitVal false) tail x else bitCases bitTy tail (bitVal false) x

def closed (cl : ClaimCore) : Bytes :=
  let n := arity cl.kind
  let premise := bitCases prop falseTy trueTy (matchesRow n 0 cl.measured)
  let result := bitCases prop trueTy falseTy (compile (n+1) (violation cl.kind))
  quantify n (pi premise result)

def rootType (cl : ClaimCore) : Bytes := pi (closed cl) falseTy
def rootId : TemplateKind → Byte
  | .Modal => 5 | .Enriched => 6 | .GfpScc => 7 | .CompetingClocks => 8
  | .CoupledPairScale => 9 | .ParamIndep => 10 | .AntiRanking => 11

def readKind (b : Byte) : Option TemplateKind :=
  match b.toNat with
  | 5 => some .Modal | 6 => some .Enriched | 7 => some .GfpScc
  | 8 => some .CompetingClocks | 9 => some .CoupledPairScale | 10 => some .ParamIndep
  | 11 => some .AntiRanking | _ => none

theorem readKind_id (k : TemplateKind) : readKind (rootId k) = some k := by cases k <;> rfl

/-- The name carries a redundant copy of the row, which the restricted decoder reads
before it checks the complete theorem type, including its row-equality premise. -/
def profile : List Bool → Bytes
  | [] => []
  | b::bs => (if b then 49 else 48) :: profile bs

def beforeProfile (k : TemplateKind) : Bytes :=
  let stem := "finite_refutation_"
  [0,0,0] ++ le32 2 ++ carrier ++ [2] ++ le32 (rootId k).toNat ++
  le32 (stem.utf8ByteSize + arity k) ++ stem.toUTF8.data.toList

def afterProfile (cl : ClaimCore) : Bytes :=
  le32 0 ++ le32 0 ++ effect ++ [0] ++ le32 0 ++ rootType cl

def proofHead (cl : ClaimCore) : Bytes :=
  afterProfile cl ++ binder 4 (closed cl) ++ List.replicate (arity cl.kind + 1) 5 ++ var 0

def args : List Bool → Bytes
  | [] => []
  | b::bs => bitVal b ++ args bs

def unsigned (cl : ClaimCore) (bs : List Bool) : Bytes :=
  magic ++ (rootId cl.kind :: (beforeProfile cl.kind ++ (profile cl.measured ++ (proofHead cl ++ (args bs ++ trueProof)))))

def frame (cl : ClaimCore) (bs : List Bool) : Bytes :=
  let hash := sha256 (unsigned cl bs)
  magic ++ (rootId cl.kind :: (beforeProfile cl.kind ++ (profile cl.measured ++ (proofHead cl ++ (args bs ++ (trueProof ++ hash))))))

def goalFrame (cl : ClaimCore) : Bytes :=
  let data := magic ++ (rootId cl.kind :: (beforeProfile cl.kind ++ (profile cl.measured ++ (afterProfile cl ++ prop))))
  data ++ sha256 data
end Wire

inductive Reject where
  | noWitness | degenerate | badIndex | budget | malformed | checksum | rootMismatch
deriving DecidableEq
abbrev Result := Except Reject
inductive Effect where | cleanS1
abbrev cleanS1 := Effect.cleanS1

/-- Goal identity includes the independently expected closed root type, in DCERT term encoding. -/
structure Goal where
  claim : ClaimCore
  ty : Bytes

def negated_closed_goal (cl : ClaimCore) : Goal := ⟨cl, Wire.rootType cl⟩

def emit_dcert_bytes (m : FinModel) (cl : ClaimCore) : Result Bytes :=
  if NonDegenerate m cl then
    if IndicesInBounds m then
      if b1_replay m cl = true then .ok (Wire.frame cl (observations m cl.kind))
      else .error .noWitness
    else .error .badIndex
  else .error .degenerate

namespace Decoder

/-- Consume exactly these bytes, leaving the remainder unexamined. -/
def consume : Bytes → Bytes → Option Bytes
  | [], xs => some xs
  | b::bs, x::xs => if b = x then consume bs xs else none
  | _::_, [] => none

theorem consume_append (pre rest : Bytes) : consume pre (pre ++ rest) = some rest := by
  induction pre with
  | nil => rfl
  | cons b bs ih =>
    change (if b = b then consume bs (bs ++ rest) else none) = _
    rw [if_pos rfl, ih]

def bit : Bytes → Option (Bool × Bytes)
  | 2 :: i :: rest => do
    let tail ← consume (List.replicate 11 0) rest
    match i.toNat with
    | 2 => some (false,tail)
    | 3 => some (true,tail)
    | _ => none
  | _ => none

theorem bit_append (b : Bool) (tail : Bytes) : bit (Wire.bitVal b ++ tail) = some (b,tail) := by
  cases b <;> rfl

def args : Nat → Bytes → Option (List Bool × Bytes)
  | 0, xs => some ([],xs)
  | n+1, xs => do
    let (b,tail) ← bit xs
    let (bs,trailer) ← args n tail
    return (b::bs,trailer)

private theorem append_assoc {α : Type} (a b c : List α) : (a ++ b) ++ c = a ++ (b ++ c) := by
  induction a with
  | nil => rfl
  | cons x xs ih => exact congrArg (x :: ·) ih

theorem args_append (bs : List Bool) (trailer : Bytes) :
    args bs.length (Wire.args bs ++ trailer) = some (bs,trailer) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change args (bs.length+1) ((Wire.bitVal b ++ Wire.args bs) ++ trailer) = _
    rw [append_assoc]
    unfold args
    rw [bit_append]
    change (do
      let (bits,tail) ← args bs.length (Wire.args bs ++ trailer)
      pure (b::bits,tail)) = _
    rw [ih]
    rfl

def profile : Nat → Bytes → Option (List Bool × Bytes)
  | 0, xs => some ([],xs)
  | _+1, [] => none
  | n+1, b::xs => do
    let flag ← if b = 48 then some false else if b = 49 then some true else none
    let (bs,tail) ← profile n xs
    return (flag::bs,tail)

theorem profile_append (bs : List Bool) (tail : Bytes) :
    profile bs.length (Wire.profile bs ++ tail) = some (bs,tail) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> change (do
      let (bits,t) ← profile bs.length (Wire.profile bs ++ tail)
      pure (_::bits,t)) = _
    all_goals rw [ih]; rfl

def payload (cl : ClaimCore) (rest : Bytes) : Result (List Bool) := do
  let some body := consume (Wire.proofHead cl) rest | .error .malformed
  let some (bs,proof) := args (arity cl.kind) body | .error .malformed
  let some trailer := consume Wire.trueProof proof | .error .malformed
  if trailer ≠ sha256 (Wire.unsigned cl bs) then .error .checksum
  else if bs ≠ cl.measured then .error .noWitness
  else if (violation cl.kind).eval bs = true then .ok bs else .error .noWitness

def check (expected : Goal) (xs : Bytes) : Result Effect := do
  let some (tag :: rest) := consume Wire.magic xs | .error .malformed
  let some k := Wire.readKind tag | .error .malformed
  let some named := consume (Wire.beforeProfile k) rest | .error .malformed
  let some (measured,terms) := profile (arity k) named | .error .malformed
  let cl : ClaimCore := ⟨k, measured⟩
  if cl ≠ expected.claim then .error .rootMismatch
  else if Wire.rootType cl ≠ expected.ty then .error .rootMismatch
  else
    let _ ← payload cl terms
    return cleanS1

theorem check_frame (cl : ClaimCore) (bs : List Bool) (hlen : bs.length = arity cl.kind)
    (hm : bs = cl.measured) (hr : (violation cl.kind).eval bs = true) :
    check (negated_closed_goal cl) (Wire.frame cl bs) = .ok cleanS1 := by
  cases cl with
  | mk k measured =>
    cases hm
    unfold check Wire.frame
    simp only [consume_append, Wire.readKind_id, ← hlen, profile_append]
    change (if (⟨k,measured⟩ : ClaimCore) ≠ ⟨k,measured⟩ then _ else
      if Wire.rootType ⟨k,measured⟩ ≠ Wire.rootType ⟨k,measured⟩ then _ else _) = _
    rw [if_neg (fun h => h rfl), if_neg (fun h => h rfl)]
    unfold payload
    rw [consume_append]
    dsimp only
    rw [← hlen, args_append]
    dsimp only
    rw [consume_append]
    dsimp only
    rw [if_neg (fun h => h rfl), if_neg (fun h => h rfl), if_pos hr]
    rfl

theorem wrong_frame (cl other : ClaimCore) (bs : List Bool) (h : cl ≠ other)
    (hlen : cl.measured.length = arity cl.kind) :
    check (negated_closed_goal other) (Wire.frame cl bs) = .error .rootMismatch := by
  unfold check Wire.frame
  simp only [consume_append, Wire.readKind_id, ← hlen, profile_append]
  change (if cl ≠ other then _ else _) = _
  rw [if_pos h]

end Decoder

/-- This fragment's meter counts input bytes; the live verifier additionally meters
allocations, traversals, reduction and depth. -/
def kernel_check_bytes (budget : Nat) (goal : Goal) (xs : Bytes) : Result Effect :=
  if xs.length ≤ budget then Decoder.check goal xs else .error .budget

-- Reserve the declaration layout, one ASCII measurement byte per bit,
-- a 13-byte constant per observation, and the 32-byte SHA-256 trailer.
def budget_for (_m : FinModel) (cl : ClaimCore) : Nat :=
  Wire.magic.length + ((Wire.beforeProfile cl.kind).length +
    (cl.measured.length + ((Wire.proofHead cl).length +
    (13 * arity cl.kind + (Wire.trueProof.length + 32)))) + 1)

private theorem append_width {α : Type} (xs ys : List α) :
    (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add ..).symm

private theorem digest_width (bytes : Bytes) : (sha256 bytes).length = 32 := rfl

private theorem profile_width (xs : List Bool) : (Wire.profile xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ ih

private theorem arg_width (xs : List Bool) : (Wire.args xs).length = 13 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [Wire.args, append_width, List.length_cons, ih]
    have h : (Wire.bitVal x).length = 13 := by cases x <;> rfl
    rw [h, Nat.mul_succ, Nat.add_comm]

private theorem frame_fits (m : FinModel) (cl : ClaimCore) :
    (Wire.frame cl (observations m cl.kind)).length ≤ budget_for m cl := by
  simp only [Wire.frame, budget_for, append_width, List.length_cons, profile_width,
    arg_width, observations_length, digest_width]
  exact Nat.le_refl _

private theorem emit_success (m : FinModel) (cl : ClaimCore)
    (hn : NonDegenerate m cl) (hi : IndicesInBounds m) (hr : b1_replay m cl = true) :
    emit_dcert_bytes m cl = .ok (Wire.frame cl (observations m cl.kind)) := by
  unfold emit_dcert_bytes
  rw [if_pos hn, if_pos hi, if_pos hr]

theorem target_b_replay_and_kernel_soundness (m : FinModel) (cl : ClaimCore)
    (hn : NonDegenerate m cl) (hi : IndicesInBounds m) (hr : b1_replay m cl = true) :
    ∃ bytes, emit_dcert_bytes m cl = .ok bytes ∧
      kernel_check_bytes (budget_for m cl) (negated_closed_goal cl) bytes = .ok cleanS1 := by
  refine ⟨_, emit_success m cl hn hi hr, ?_⟩
  unfold kernel_check_bytes
  rw [if_pos (frame_fits m cl)]
  have ⟨hm,hv⟩ := both_true _ _ hr
  exact Decoder.check_frame cl _ (observations_length m cl.kind) (of_decide_eq_true hm) hv

theorem «有限见证必过核» : ∀ m cl, NonDegenerate m cl → IndicesInBounds m → b1_replay m cl = true →
    ∃ bytes, emit_dcert_bytes m cl = .ok bytes ∧ kernel_check_bytes (budget_for m cl) (negated_closed_goal cl) bytes = .ok cleanS1 := target_b_replay_and_kernel_soundness

theorem wrong_goal_cert_rejected (m : FinModel) (cl other : ClaimCore) (bytes : Bytes)
    (h : cl ≠ other) (he : emit_dcert_bytes m cl = .ok bytes) :
    kernel_check_bytes (budget_for m cl) (negated_closed_goal other) bytes = .error .rootMismatch := by
  unfold emit_dcert_bytes at he
  split at he <;> try cases he
  split at he <;> try cases he
  split at he <;> try cases he
  unfold kernel_check_bytes
  rw [if_pos (frame_fits m cl)]
  rename_i hr
  have hm : observations m cl.kind = cl.measured := of_decide_eq_true (both_true _ _ hr).1
  exact Decoder.wrong_frame cl other _ h (hm ▸ observations_length m cl.kind)

/-- Two states and two contexts, with actual table entries and selected indices. -/
def exampleModel : FinModel where
  size := 2
  left := 0
  right := 1
  context := 0
  otherContext := 1
  edge := fun i j => i != j
  pred := fun i => i == 0
  image := fun i => i
  beforeDistance := fun _ _ => false
  afterDistance := fun i j => i != j
  law := fun _ _ => true
  target := fun _ j => j == 0
  live := fun i j => i == j
  delay₁ := true
  delay₂ := false
  deadline₁ := true
  deadline₂ := true
  deadline₃ := true
  initial₁ := false
  initial₂ := false
  final₁ := true
  final₂ := false
  weight₁ := true
  weight₂ := true
  bound := false
  equalityScale := false

def witnessModel : TemplateKind → FinModel
  | .GfpScc => { exampleModel with pred := fun _ => false }
  | _ => exampleModel

def sampleClaim (k : TemplateKind) : ClaimCore := ⟨k, observations (witnessModel k) k⟩

def Positive (k : TemplateKind) : Prop :=
  ∃ m : FinModel, NonDegenerate m (sampleClaim k) ∧ IndicesInBounds m ∧ b1_replay m (sampleClaim k) = true

private theorem witness_checks (k : TemplateKind) :
    NonDegenerate (witnessModel k) (sampleClaim k) ∧ IndicesInBounds (witnessModel k) ∧
    b1_replay (witnessModel k) (sampleClaim k) = true := by cases k <;> decide

theorem modal_witness : Positive .Modal := ⟨_, witness_checks .Modal⟩
theorem enriched_witness : Positive .Enriched := ⟨_, witness_checks .Enriched⟩
theorem gfp_scc_witness : Positive .GfpScc := ⟨_, witness_checks .GfpScc⟩
theorem competing_clocks_witness : Positive .CompetingClocks := ⟨_, witness_checks .CompetingClocks⟩
theorem coupled_pair_scale_witness : Positive .CoupledPairScale := ⟨_, witness_checks .CoupledPairScale⟩
theorem param_indep_witness : Positive .ParamIndep := ⟨_, witness_checks .ParamIndep⟩
theorem anti_ranking_witness : Positive .AntiRanking := ⟨_, witness_checks .AntiRanking⟩

private def sampleBundle (m : FinModel) (k : TemplateKind) : Bytes × Bytes :=
  let cl : ClaimCore := ⟨k,observations m k⟩
  (match emit_dcert_bytes m cl with
   | .ok bytes => bytes
   | .error _ => [], Wire.goalFrame cl)

def sampleBundles : List (Bytes × Bytes) :=
  [.Modal,.Enriched,.GfpScc,.CompetingClocks,.CoupledPairScale,.ParamIndep,.AntiRanking].map
    (fun k => sampleBundle (witnessModel k) k)

def sameTemplateBundles : List (Bytes × Bytes) :=
  [sampleBundle exampleModel .CompetingClocks,
   sampleBundle { exampleModel with delay₂ := true } .CompetingClocks]

end FiniteWitness
