namespace SurfaceCorrespondence
open SurfaceMachine

def bit (n mask : Nat) (k : Bits) : Bits :=
  if n / mask % 2 = 0 then .zero k else .one k

def byte (n : Nat) (k : Bits) : Bits :=
  bit n 128 (bit n 64 (bit n 32 (bit n 16 (bit n 8 (bit n 4 (bit n 2 (bit n 1 k)))))))

-- UTF-8 of one Unicode scalar, independent of the generated trie and its
-- routes. Lean Char excludes surrogate code points.
def encodeScalar (ch : Char) (k : Bits) : Bits :=
  let n := ch.toNat
  let cont := fun (i : Nat) => 128 + i % 64
  if n < 128 then byte n k
  else if n < 2048 then byte (192 + n / 64) (byte (cont n) k)
  else if n < 65536 then byte (224 + n / 4096) (byte (cont (n / 64)) (byte (cont n) k))
  else byte (240 + n / 262144)
    (byte (cont (n / 4096)) (byte (cont (n / 64)) (byte (cont n) k)))

def utf8 : List Char → Bits → Bits
  | [], k => k
  | c :: cs, k => encodeScalar c (utf8 cs k)

def style : Surface → TriSurfaceRoundtrip.Surface
  | .math => .Math | .zh => .Zh | .ascii => .Ascii

def resolved : TriSurfaceRoundtrip.Expr → Expr
  | .p => .leaf .p | .globalV0 => .leaf .globalV0 | .bound => .leaf .localVar
  | .neg e => .unary .neg (resolved e) | .all e => .unary .quant (resolved e)
  | .iff a b => .iff (resolved a) (resolved b)
  | .agentReading => .leaf .agent | .exactSummary => .leaf .exactSummary | .leN => .leaf .leN
  | .group e => resolved e

inductive Sample where
  | p | globalName | negative | quantified | iffTree | agent | exact | scale

def sample : Sample → TriSurfaceRoundtrip.Expr
  | .p => .p | .globalName => .globalV0 | .negative => .neg .p
  | .quantified => .all (.iff .bound .globalV0)
  | .iffTree => .iff (.neg .p) (.iff .p .p)
  | .agent => .agentReading | .exact => .exactSummary | .scale => .leN

theorem canonical_spellings (s : Surface) (i : Sample) :
    outputBits s (physicalDictionary s) (resolved (sample i)) =
      utf8 (TriSurfaceRoundtrip.write (style s) TriSurfaceRoundtrip.standardScope (sample i) []) .nil := by
  cases s <;> cases i <;> rfl

end SurfaceCorrespondence
namespace SurfaceCorrespondence
open SurfaceMachine

noncomputable def physicalScope : Scope := ⟨canonicalScope, physicalDictionary⟩

private theorem plus_is_add (a b : Nat) : plus a b = a + b := by
  induction a with
  | zero => exact (Nat.zero_add b).symm
  | succ a ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add a b).symm

private theorem power_is_pow (n : Nat) : twoPower n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change plus (twoPower n) (twoPower n) = _
    rw [plus_is_add, ih, Nat.pow_succ, Nat.mul_two]

theorem concrete_scope (m : EntryMode) :
    CanonicalRepresentable physicalScope m (some .prop) (.leaf .p) := by
  refine ⟨⟨rfl, ?_, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · cases m <;> rfl
  · rw [power_is_pow]
    exact depthFits_of (WithinDepth.leaf 255 .p)
  · rw [power_is_pow]
    exact fits_of_le _ _ (show 1 ≤ 2 ^ 16 by decide)
  · intro s
    apply fits_of_le
    rw [power_is_pow]
    cases s <;> exact (show 8 ≤ 2 ^ 23 by decide)
  · exact physical_dictionary_spelling

theorem concrete_print_parse (s : Surface) (m : EntryMode) :
    ∃ b, print_S s physicalScope m (.leaf .p) = .ok b ∧
      parse_S s physicalScope m (some .prop) (fuel_bound b) b = .ok (.leaf .p) :=
  tri_surface_roundtrip_total s physicalScope m _ _ (concrete_scope m)

-- Five callers with a single malformed field. The compact implementation
-- rejects at its scope guard; the rich model checks the printed input and
-- also identifies the resulting parse or resolution error.
theorem malformed_scopes :
    scopeOK {canonicalScope with binder := .v0} .ordinary = false ∧
    scopeOK {canonicalScope with productiveVoices := [.agent, .patient]} .productive = false ∧
    scopeOK {canonicalScope with secondRole := .live} .ordinary = false ∧
    scopeOK {canonicalScope with groupIff := false} .ordinary = false ∧
    scopeOK {canonicalScope with writtenScale := none} .ordinary = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end SurfaceCorrespondence
namespace SurfaceCorrespondence
open SurfaceMachine

def bitAt : Nat → Bits → Option Bool
  | _, .nil => none
  | 0, .zero _ => some false
  | 0, .one _ => some true
  | n+1, .zero xs | n+1, .one xs => bitAt n xs

-- The second binder's ASCII digit is byte 28. The rich printer increments it
-- to 2; this fixed vocabulary uses 1. The tested bit is MSB-first offset 230.
theorem second_binder_boundary :
    bitAt 230 (outputBits .ascii (physicalDictionary .ascii)
      (resolved (.all (.all .p)))) = some false ∧
    bitAt 230 (utf8 (TriSurfaceRoundtrip.write .Ascii TriSurfaceRoundtrip.standardScope
      (.all (.all .p)) []) .nil) = some true :=
  ⟨rfl, rfl⟩

end SurfaceCorrespondence
namespace SurfaceCorrespondence
open SurfaceMachine
namespace Shared
abbrev RichScope := TriSurfaceRoundtrip.Scope
abbrev RichExpr := TriSurfaceRoundtrip.Expr

-- Require the compact grammar's one binder spelling at each emitted binder
-- and nearest-local use. This condition is independent of parsing and bytes.
def Labels (g : RichScope) : RichExpr → Prop
  | .bound => g.localLabel = .first .one
  | .neg e | .group e => Labels g e
  | .all e => g.nextLabel = .first .one ∧ Labels (TriSurfaceRoundtrip.nested g) e
  | .iff a b => Labels g a ∧ Labels (TriSurfaceRoundtrip.afterExpr g a) b
  | _ => True

def canon (g : RichScope) : Prop :=
  g.binder = .v1 ∧ g.secondRole = .summary ∧ g.groupIff = true ∧ g.writtenScale = some .n

noncomputable def enc (d : Dictionary) (t : Text) : Bits :=
  Dictionary.rec (fun l r route => encode l r route t .nil) d
noncomputable def put (d : Dictionary) (u : UnitText) (k : Bits) : Bits :=
  Dictionary.rec (fun _ _ route => routeBits (route u) k) d

theorem cons_eq (d : Dictionary) (u : UnitText) (t : Text) :
    enc d (.cons u t) = put d u (enc d t) := by cases d; rfl

theorem utf8_append (xs ys : List Char) (k : Bits) :
    utf8 (xs ++ ys) k = utf8 xs (utf8 ys k) := by
  induction xs with
  | nil => rfl
  | cons c cs ih => exact congrArg (encodeScalar c) ih

def atomChars (s : Surface) : Atom → List Char
  | .p => ['P'] | .globalV0 => ['v','0'] | .localVar => ['v','1']
  | .agent => TriSurfaceRoundtrip.voiceText (style s)
  | .exactSummary => TriSurfaceRoundtrip.callText (style s) .summary
  | .leN => ('0' :: TriSurfaceRoundtrip.cmpTail (style s) (some .n)) ++ [')']

theorem atom_bits (s : Surface) (a : Atom) (k : Bits) :
    put (physicalDictionary s) (.atom a) k = utf8 (atomChars s a) k := by
  cases s <;> cases a <;> rfl

theorem op_bits (s : Surface) (k : Bits) :
    put (physicalDictionary s) (.iffOp s) k = utf8 (TriSurfaceRoundtrip.iffOp (style s)) k := by
  cases s <;> rfl

theorem left_bits (s : Surface) (k : Bits) :
    put (physicalDictionary s) .openIff k = encodeScalar '(' k := by cases s <;> rfl
theorem right_bits (s : Surface) (k : Bits) :
    put (physicalDictionary s) .close k = encodeScalar ')' k := by cases s <;> rfl

theorem neg_bits (s : Surface) (k : Bits) :
    put (physicalDictionary s) (.start s .neg) k =
      utf8 [TriSurfaceRoundtrip.negStart (style s), '('] k := by cases s <;> rfl
theorem quant_bits (s : Surface) (k : Bits) :
    put (physicalDictionary s) (.start s .quant) k =
      utf8 (TriSurfaceRoundtrip.quant (style s))
        (utf8 ['v','1'] (utf8 (TriSurfaceRoundtrip.quantDelim (style s)) k)) := by
  cases s <;> rfl

theorem close_tail (s : Surface) (t : Text) (z : List Char) (k : Bits)
    (h : enc (physicalDictionary s) t = utf8 z k) :
    enc (physicalDictionary s) (.cons .close t) = utf8 (')' :: z) k := by
  rw [cons_eq, right_bits, h]; rfl

theorem word_agrees (s : Surface) (e : RichExpr) (g : RichScope)
    (c : canon g) (labels : Labels g e) (t : Text) (z : List Char) (k : Bits)
    (h : enc (physicalDictionary s) t = utf8 z k) :
    enc (physicalDictionary s) (write s (resolved e) t) =
      utf8 (TriSurfaceRoundtrip.write (style s) g e z) k := by
  induction e generalizing g t z with
  | p | globalV0 =>
    change enc _ (.cons (.atom _) t) = _
    rw [cons_eq, atom_bits, h]
    rfl
  | bound =>
    change enc _ (.cons (.atom .localVar) t) = _
    rw [cons_eq, atom_bits, h]
    unfold TriSurfaceRoundtrip.write
    rw [c.1, show g.localLabel = _ from labels]
    rfl
  | agentReading =>
    change enc _ (.cons (.atom .agent) t) = _
    rw [cons_eq, atom_bits, h, TriSurfaceRoundtrip.write, utf8_append]
    rfl
  | exactSummary =>
    change enc _ (.cons (.atom .exactSummary) t) = _
    rw [cons_eq, atom_bits, h, TriSurfaceRoundtrip.write, c.2.1, utf8_append]
    rfl
  | leN =>
    change enc _ (.cons .openIff (.cons (.atom .leN) t)) = _
    rw [cons_eq, cons_eq, left_bits, atom_bits, h, TriSurfaceRoundtrip.write, c.2.2.2, utf8_append]
    rfl
  | group body ih => exact ih g c labels t z h
  | neg body ih =>
    change enc _ (.cons (.start s .neg) (write s (resolved body) (.cons .close t))) = _
    rw [cons_eq, neg_bits, ih g c labels _ _ (close_tail s t z k h)]
    rfl
  | all body ih =>
    change enc _ (.cons .openIff (.cons (.start s .quant) (write s (resolved body) (.cons .close t)))) = _
    rw [cons_eq, cons_eq, left_bits, quant_bits, ih (TriSurfaceRoundtrip.nested g) c labels.2 _ _ (close_tail s t z k h)]
    conv => rhs; rw [TriSurfaceRoundtrip.write]
    rw [c.1, labels.1]
    change encodeScalar '(' _ = encodeScalar '(' _
    rw [utf8_append, utf8_append, utf8_append]
    rfl
  | iff l r il ir =>
    change enc _ (.cons .openIff (write s (resolved l)
      (.cons (.iffOp s) (write s (resolved r) (.cons .close t))))) = _
    have rhs := ir (TriSurfaceRoundtrip.afterExpr g l) c labels.2 _ _ (close_tail s t z k h)
    have inner : enc (physicalDictionary s) (.cons (.iffOp s) (write s (resolved r) (.cons .close t))) =
        utf8 (TriSurfaceRoundtrip.iffOp (style s) ++ TriSurfaceRoundtrip.write
           (style s) (TriSurfaceRoundtrip.afterExpr g l) r (')' :: z)) k := by
      rw [cons_eq, op_bits, rhs, utf8_append]
    rw [cons_eq, left_bits, il _ c labels.1 _ _ inner]
    conv => rhs; rw [TriSurfaceRoundtrip.write, c.2.2.1, if_pos rfl]
    rfl

theorem canonical_words (s : Surface) (g : RichScope) (e : RichExpr)
    (scope : canon g) (labels : Labels g e) :
    outputBits s (physicalDictionary s) (resolved e) =
      utf8 (TriSurfaceRoundtrip.write (style s) g e []) .nil := by
  have suffix : enc (physicalDictionary s) .empty = utf8 [] .nil := by cases s <;> rfl
  have h := word_agrees s e g scope labels .empty [] .nil suffix
  cases s <;> exact h

end Shared
end SurfaceCorrespondence

namespace SurfaceCorrespondence.Shared
open SurfaceMachine

def mode : TriSurfaceRoundtrip.EntryMode → EntryMode
  | .ordinary => .ordinary | .productive => .productive
def expected : Option TriSurfaceRoundtrip.Ty → Option Ty
  | none => none | some .prop => some .prop | some .number => some .number

theorem type_agrees (ty : Option TriSurfaceRoundtrip.Ty) :
    typeFits (expected ty) = TriSurfaceRoundtrip.typeFits ty := by
  cases ty with
  | none => rfl
  | some t => cases t <;> rfl

theorem scope_agrees (e : RichExpr) (b : Bool) :
    inScope (resolved e) b = TriSurfaceRoundtrip.inScope b e := by
  induction e generalizing b with
  | p | globalV0 | bound | agentReading | exactSummary | leN => rfl
  | group x ih | neg x ih => exact ih b
  | all x ih => exact ih true
  | iff x y ix iy =>
    change andFlag (inScope (resolved x) b) (inScope (resolved y) b) =
      (TriSurfaceRoundtrip.inScope b x && TriSurfaceRoundtrip.inScope b y)
    rw [ix, iy]
    cases h : TriSurfaceRoundtrip.inScope b x <;> rfl

private theorem within_of_depth (e : RichExpr) (n : Nat) (h : TriSurfaceRoundtrip.depth e ≤ n) :
    WithinDepth n (resolved e) := by
  induction e generalizing n with
  | group e ih =>
    apply ih
    exact Nat.le_trans (Nat.le_succ _) h
  | neg e ih | all e ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ n => exact .unary n _ _ (ih n (Nat.le_of_succ_le_succ h))
  | iff l r il ir =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ n =>
      apply WithinDepth.iff
      apply il
      change (if _ then _ else _) + 1 ≤ n + 1 at h
      split at h
      next le => exact Nat.le_trans le (Nat.le_of_succ_le_succ h)
      next _ => exact Nat.le_of_succ_le_succ h
      apply ir
      change (if _ then _ else _) + 1 ≤ n + 1 at h
      split at h
      next _ => exact Nat.le_of_succ_le_succ h
      next gt => exact Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_ge gt)) (Nat.le_of_succ_le_succ h)
  | p | globalV0 | bound | agentReading | exactSummary | leN =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 h)
    | succ n => exact .leaf n _

private theorem token_agrees (e : RichExpr) : tokenCount (resolved e) = TriSurfaceRoundtrip.tokens e := by
  induction e with
  | p | globalV0 | bound | agentReading | exactSummary | leN => rfl
  | group _ ih => exact ih
  | neg _ ih => exact (plus_is_add _ _).trans (congrArg (3 + ·) ih)
  | all _ ih => exact (plus_is_add _ _).trans (congrArg (7 + ·) ih)
  | iff l r il ir =>
    change plus 3 (plus (tokenCount (resolved l)) (tokenCount (resolved r))) = _
    rw [plus_is_add, plus_is_add, il, ir]
    exact (Nat.add_assoc ..).symm

-- Bound the physical UTF-8 bit count by the lexer's conservative token charge.
-- Each of the finitely many literal spellings costs at most 128 bits per charged token.
private noncomputable def putSize (s : Surface) (u : UnitText) := bitCount (put (physicalDictionary s) u .nil)
private theorem put_size (s : Surface) (u : UnitText) (k : Bits) :
    bitCount (put (physicalDictionary s) u k) = putSize s u + bitCount k := by
  rw [Nat.add_comm]
  cases s <;> cases u with
  | atom a => cases a <;> rfl
  | start d x => cases d <;> cases x <;> rfl
  | iffOp d => cases d <;> rfl
  | openIff | close | bad => rfl

private def weight : UnitText → Nat
  | .atom .agent | .atom .exactSummary => 10
  | .atom .leN => 7
  | .start _ .quant => 5
  | .start _ .neg => 2
  | _ => 1

private def chargeText : Text → Nat
  | .empty => 0
  | .cons u t => weight u + chargeText t

private theorem word_bound (s : Surface) (u : UnitText) : putSize s u ≤ 128 * weight u := by
  cases s <;> cases u with
  | atom a => cases a <;> decide
  | start d x => cases d <;> cases x <;> decide
  | iffOp d => cases d <;> decide
  | openIff | close | bad => decide

private theorem enc_bound (s : Surface) (t : Text) :
    bitCount (enc (physicalDictionary s) t) ≤ 128 * chargeText t := by
  induction t with
  | empty => cases s <;> exact Nat.le_refl 0
  | cons u t ih =>
    rw [cons_eq, put_size, chargeText, Nat.mul_add]
    exact Nat.add_le_add (word_bound s u) ih

private theorem moveCharge (n x m t : Nat) : n + (x + (m + t)) = (n + m + x) + t := by
  rw [Nat.add_left_comm x m t, Nat.add_assoc (n+m) x t, Nat.add_assoc n m (x+t)]

private theorem write_charge (s : Surface) (e : Expr) (t : Text) :
    chargeText (write s e t) = tokenCount e + chargeText t := by
  induction e generalizing t with
  | leaf a =>
    cases a <;> first | rfl | exact (Nat.add_assoc 1 7 _).symm
  | unary u e ih =>
    cases u with
    | neg =>
      change 2 + chargeText (write s e (.cons .close t)) = plus 3 (tokenCount e) + _
      rw [ih, plus_is_add]
      change 2 + (_ + (1 + _)) = (2 + 1 + _) + _
      exact moveCharge 2 _ 1 _
    | quant =>
      change 1 + (5 + chargeText (write s e (.cons .close t))) = plus 7 (tokenCount e) + _
      rw [ih, plus_is_add]
      change 1 + (5 + (_ + (1 + _))) = (1 + 5 + 1 + _) + _
      exact (Nat.add_assoc 1 5 _).symm.trans (moveCharge 6 _ 1 _)
  | iff a b ia ib =>
    change 1 + chargeText (write s a (.cons (.iffOp s) (write s b (.cons .close t)))) =
      plus 3 (plus (tokenCount a) (tokenCount b)) + _
    rw [ia, chargeText, ib, plus_is_add, plus_is_add]
    change 1 + (_ + (1 + (_ + (1 + _)))) = (1 + 1 + 1 + (_ + _)) + _
    rw [moveCharge 1 (tokenCount b) 1, Nat.add_assoc (1+1) (tokenCount b),
        moveCharge 1 (tokenCount a) (1+1), ← Nat.add_assoc _ (tokenCount b),
        Nat.add_assoc 3 (tokenCount a)]

private theorem shared_limits (g : RichScope) (m : TriSurfaceRoundtrip.EntryMode)
    (ty : Option TriSurfaceRoundtrip.Ty) (e : RichExpr)
    (r : TriSurfaceRoundtrip.CanonicalRepresentable g m ty e) : Limits physicalScope (resolved e) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [power_is_pow]
    exact depthFits_of (within_of_depth _ _ r.nesting)
  · rw [power_is_pow, token_agrees]
    exact fits_of_le _ _ r.tokenCount
  · intro s
    apply fits_of_le
    have cost := enc_bound s (write s (resolved e) .empty)
    rw [write_charge, show chargeText .empty = 0 from rfl, Nat.add_zero, token_agrees] at cost
    rw [power_is_pow]
    exact Nat.le_trans cost (Nat.mul_le_mul_left 128 r.tokenCount)

theorem shared_roundtrip (s : Surface) (g : RichScope) (m : TriSurfaceRoundtrip.EntryMode)
    (ty : Option TriSurfaceRoundtrip.Ty) (e : RichExpr)
    (r : TriSurfaceRoundtrip.CanonicalRepresentable g m ty e) (labels : Labels g e) :
    ∃ chars bits,
      TriSurfaceRoundtrip.print_S (style s) g m e = .ok chars ∧
      TriSurfaceRoundtrip.parse_S (style s) g m ty (TriSurfaceRoundtrip.fuel_bound chars) chars = .ok e ∧
      print_S s physicalScope (mode m) (resolved e) = .ok bits ∧
      parse_S s physicalScope (mode m) (expected ty) (fuel_bound bits) bits = .ok (resolved e) ∧
      bits = utf8 chars .nil := by
  have hp : TriSurfaceRoundtrip.print_S (style s) g m e = .ok (TriSurfaceRoundtrip.write (style s) g e []) := by
    unfold TriSurfaceRoundtrip.print_S
    rw [r.closed, if_pos rfl, if_pos ⟨r.nesting, r.tokenCount⟩, if_pos (r.byteCount _)]
  obtain ⟨chars, printed, parsed⟩ := TriSurfaceRoundtrip.tri_surface_roundtrip_total (style s) g m ty e r
  rw [hp] at printed
  cases printed
  let out := outputBits s (physicalDictionary s) (resolved e)
  have valid : scopeOK physicalScope.rules (mode m) = true := by cases m <;> rfl
  have tf := (type_agrees ty).trans r.typed
  have closed := (scope_agrees e false).trans r.closed
  refine ⟨_, out, hp, parsed, print_ok _ _ _ _ valid (shared_limits _ _ _ _ r) physical_dictionary_spelling, ?_, canonical_words s g e
    ⟨r.fresh, r.roles, r.grouped, r.scale⟩ labels⟩
  exact parse_ok _ _ _ _ _ valid (shared_limits _ _ _ _ r) physical_dictionary_spelling tf closed

end SurfaceCorrespondence.Shared

namespace SurfaceCorrespondence
open SurfaceMachine

def steps : Nat → Fuel
  | 0 => .zero
  | n + 1 => .more (steps n)

def printedP := utf8 ['P'] .nil

theorem physical_fuel_boundary :
    print_S .ascii physicalScope .ordinary (.leaf .p) = .ok printedP ∧
    fuel_bound printedP = steps 80 ∧
    parse_S .ascii physicalScope .ordinary (some .prop) (steps 80) printedP = .ok (.leaf .p) ∧
    parse_S .ascii physicalScope .ordinary (some .prop) (steps 79) printedP = .error :=
  by
    have h := concrete_scope EntryMode.ordinary
    have ok : scopeOK physicalScope.rules .ordinary = true := rfl
    refine ⟨print_ok .ascii physicalScope .ordinary (.leaf .p) ok h.2.2.1 h.2.2.2, rfl,
      parse_ok .ascii physicalScope .ordinary (some .prop) (.leaf .p) ok h.2.2.1 h.2.2.2 rfl rfl, ?_⟩
    unfold parse_S
    rw [guard_true _ _ ok, guard_true _ _ (vocabOK_of _ _ h.2.2.2)]
    have fit : bitsOK printedP = true := h.2.2.1.2.2 .ascii
    rw [guard_true _ _ fit]
    rfl

end SurfaceCorrespondence

namespace SurfaceCorrespondence.Shared
open SurfaceMachine

/-- Observe the de Bruijn AST after reparsing the character printer's output. -/
def characterReplay (s : Surface) (g : RichScope) (m : TriSurfaceRoundtrip.EntryMode)
    (ty : Option TriSurfaceRoundtrip.Ty) (e : RichExpr) : Result Expr :=
  match TriSurfaceRoundtrip.print_S (style s) g m e with
  | .error _ => .error
  | .ok text =>
    match TriSurfaceRoundtrip.parse_S (style s) g m ty (TriSurfaceRoundtrip.fuel_bound text) text with
    | .error _ => .error
    | .ok ast => .ok (resolved ast)

/-- Observe the bit parser on the physical dictionary printer's output. -/
noncomputable def bitReplay (s : Surface) (m : TriSurfaceRoundtrip.EntryMode)
    (ty : Option TriSurfaceRoundtrip.Ty) (e : RichExpr) : Result Expr :=
  match print_S s physicalScope (mode m) (resolved e) with
  | .error => .error
  | .ok b => parse_S s physicalScope (mode m) (expected ty) (fuel_bound b) b

theorem replay_agrees (s : Surface) (g : RichScope) (m : TriSurfaceRoundtrip.EntryMode)
    (ty : Option TriSurfaceRoundtrip.Ty) (e : RichExpr)
    (r : TriSurfaceRoundtrip.CanonicalRepresentable g m ty e) :
    characterReplay s g m ty e = .ok (resolved e) ∧
    bitReplay s m ty e = characterReplay s g m ty e := by
  obtain ⟨text, hp, hr⟩ := TriSurfaceRoundtrip.tri_surface_roundtrip_total (style s) g m ty e r
  have character : characterReplay s g m ty e = .ok (resolved e) := by
    unfold characterReplay
    rw [hp]
    change (match TriSurfaceRoundtrip.parse_S (style s) g m ty
        (TriSurfaceRoundtrip.fuel_bound text) text with
      | .error _ => Result.error | .ok a => .ok (resolved a)) = _
    rw [hr]
  have valid : scopeOK physicalScope.rules (mode m) = true := by cases m <;> rfl
  let b := outputBits s (physicalDictionary s) (resolved e)
  have physical : print_S s physicalScope (mode m) (resolved e) = .ok b :=
    print_ok _ _ _ _ valid (shared_limits _ _ _ _ r) physical_dictionary_spelling
  refine ⟨character, ?_⟩
  rw [character]
  unfold bitReplay
  rw [physical]
  exact parse_ok _ _ _ _ _ valid (shared_limits _ _ _ _ r) physical_dictionary_spelling
    ((type_agrees ty).trans r.typed) ((scope_agrees e false).trans r.closed)

end SurfaceCorrespondence.Shared
