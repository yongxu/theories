import Becoming.SchemeFamily

/-!
# An interpreter for the numbered family, written in the family

The interpreter searches finite tables of computations. A round evaluates the
one-step rules using the preceding table for inner calls. Both the construction
of a table and its lookup are programs built from the family's indices.
On a word pairing a member number with an input, the assembled index returns
exactly the values that member computes on that input. Invalid tags yield no answer.
The family has no reflection primitive (`tagStep_local`). Precomposing the
interpreter with the diagonal word gives a member that halts exactly where
the input halts on itself. No member realizes the complement as a halting set.
No member decides the interpreter's halting, and the interpreter diverges at
the word pairing its successor-after member with itself. No total table
selects outputs for all paired inputs (`scheme_universal_no_total_table`).
For a certifier s sound under `universalIndex`, `scheme_chaitin_limit` shows
that s gives no output on any input n ≥ h + size h + 1, where h is the index
overhead size s + 2 * size (size s) + 1.

Equivalence with Mathlib's partial recursive functions in either direction,
Rice's theorem, the recursion theorem and running time are outside the results.
-/

namespace Becoming.SchemeUniversal

open SchemeFamily DescriptionComplexity DescriptionPairing HaltingGap

/-- A total unary function together with an index that returns its value on every input. -/
structure Program where
  val : Nat → Nat
  idx : Nat
  returns : ∀ w, Computes scheme idx w (val w)

/-- Unary arithmetic and decoding operations used by the table programs. -/
inductive Op where
  | zero | succ | pred | left | right | low | high | select | sub

/-- The numerical action of a unary operation. -/
def Op.val : Op → Nat → Nat
  | .zero => fun _ => 0
  | .succ => Nat.succ
  | .pred => Nat.pred
  | .left => fun w => (readWord'' w).1
  | .right => fun w => (readWord'' w).2
  | .low => fun w => (readBlock 4 w).1
  | .high => fun w => (readBlock 4 w).2
  | .select => selectWord
  | .sub => fun w => (readWord'' w).1 - (readWord'' w).2

/-- Each unary operation is represented by its arithmetic or decoding leaf. -/
def Op.program : (o : Op) → Program
  | .zero => ⟨Op.zero.val, zeroIndex, fun w => (computes_zero w _).mpr rfl⟩
  | .succ => ⟨Op.succ.val, succIndex, fun w => (computes_succ w _).mpr rfl⟩
  | .pred => ⟨Op.pred.val, predIndex, fun w => (computes_pred w _).mpr rfl⟩
  | .left => ⟨Op.left.val, leftIndex, fun w => (computes_left w _).mpr rfl⟩
  | .right => ⟨Op.right.val, rightIndex, fun w => (computes_right w _).mpr rfl⟩
  | .low => ⟨Op.low.val, lowIndex, fun w => (computes_low w _).mpr rfl⟩
  | .high => ⟨Op.high.val, highIndex, fun w => (computes_high w _).mpr rfl⟩
  | .select => ⟨Op.select.val, selectIndex, fun w => (computes_select w _).mpr rfl⟩
  | .sub => ⟨Op.sub.val, subIndex, fun w => (computes_sub w _).mpr rfl⟩

/-- Read the current input. -/
def input : Program := ⟨id, idIndex, fun w => (computes_id w w).mpr rfl⟩

/-- Compose two total programs. -/
def chain (a b : Program) : Program :=
  ⟨fun w => a.val (b.val w), comp a.idx b.idx, fun w =>
    (computes_comp _ _ _ _).mpr ⟨_, b.returns w, a.returns _⟩⟩

/-- Pair the values of two total programs on their common input. -/
def both (a b : Program) : Program :=
  ⟨fun w => word'' (a.val w) (b.val w), pairIndex a.idx b.idx, fun w =>
    (computes_pair _ _ _ _).mpr ⟨_, _, a.returns w, b.returns w, rfl⟩⟩

/-- Select between two total programs according to whether a third returns zero. -/
def branch (c a b : Program) : Program where
  val w := chooseZero (c.val w) (a.val w) (b.val w)
  idx := (chain Op.select.program (both c (both a b))).idx
  returns w := by
    have h := (chain Op.select.program (both c (both a b))).returns w
    change Computes scheme _ _ (selectWord (word'' _ (word'' _ _))) at h
    unfold selectWord at h
    rw [readWord''_word''] at h
    change Computes scheme _ _ (chooseZero _ (readWord'' (word'' _ _)).1
      (readWord'' (word'' _ _)).2) at h
    rw [readWord''_word''] at h
    exact h

/-- Iterate a step with access to the parameter, iteration number and previous result. -/
def foldValue (base step : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => base x
  | k + 1 => step (word'' x (word'' k (foldValue base step x k)))

/-- Primitive recursion represents the fold of total base and step programs at the
parameter and count returned by two further total programs. -/
def foldProgram (base step param count : Program) : Program where
  val w := foldValue base.val step.val (param.val w) (count.val w)
  idx := comp (prec base.idx step.idx) (both param count).idx
  returns w := by
    refine (computes_comp _ _ _ _).mpr ⟨_, (both param count).returns w,
      (computes_prec base.idx step.idx _ _ _).mpr ?_⟩
    generalize param.val w = x
    generalize count.val w = k
    induction k with
    | zero => exact base.returns x
    | succ k ih => exact ⟨_, ih, step.returns _⟩

/-- A finite numerical expression with one input and requests to a supplied table. -/
inductive Term where
  | arg
  | unary (op : Op) (a : Term)
  | pair (a b : Term)
  | test (c a b : Term)
  | ask (q : Term)

/-- Evaluate an expression with a total numerical table, using zero for missing answers. -/
def Term.val (read : Nat → Nat) (w : Nat) : Term → Nat
  | .arg => w
  | .unary op a => op.val (a.val read w)
  | .pair a b => word'' (a.val read w) (b.val read w)
  | .test c a b => chooseZero (c.val read w) (a.val read w) (b.val read w)
  | .ask q => read (q.val read w)

/-- Compile an expression using total programs for its input and its table requests.
The lookup builder may also use the original program input. -/
def Term.compile (v : Program) (lookup : Program → Program) : Term → Program
  | .arg => v
  | .unary op a => chain op.program (a.compile v lookup)
  | .pair a b => both (a.compile v lookup) (b.compile v lookup)
  | .test c a b => branch (c.compile v lookup) (a.compile v lookup) (b.compile v lookup)
  | .ask q => lookup (q.compile v lookup)

/-- If the lookup builder reads the given table at this input for every query program,
the compiled expression returns its numerical denotation there. -/
theorem compile_val (v : Program) (lookup : Program → Program) (w : Nat) (read : Nat → Nat)
    (h : ∀ q : Program, (lookup q).val w = read (q.val w)) :
    ∀ t : Term, (t.compile v lookup).val w = t.val read (v.val w)
  | .arg => rfl
  | .unary op a => by
    have eq := compile_val v lookup w read h a
    change op.program.val _ = op.val _
    rw [eq]
    cases op <;> rfl
  | .pair a b => by
    change word'' _ _ = word'' _ _
    rw [compile_val v lookup w read h a, compile_val v lookup w read h b]
  | .test c a b => by
    change chooseZero _ _ _ = chooseZero _ _ _
    rw [compile_val v lookup w read h c, compile_val v lookup w read h a, compile_val v lookup w read h b]
  | .ask q => (h _).trans (congrArg read (compile_val v lookup w read h q))

/-! The local rule sees only numerical answers to finitely many requests.
A missing answer is zero. A returned value is its successor. -/

/-- Encode an optional output by zero or the successor of the output. -/
def pack : Option Nat → Nat
  | none => 0
  | some v => v + 1

/-- Decode an optional output. -/
def unpack : Nat → Option Nat
  | 0 => none
  | v + 1 => some v

/-- Re-encoding a decoded answer preserves the answer code. -/
theorem pack_unpack (n : Nat) : pack (unpack n) = n := by cases n <;> rfl

/-- Dispatch a finite list of alternatives by a natural tag, returning zero beyond the list. -/
def dispatch (tag : Term) : List Term → Term
  | [] => .unary .zero .arg
  | h :: ts => .test tag h (dispatch (.unary .pred tag) ts)

/-- The value of a listed alternative, or zero beyond the list. -/
def alternative (read : Nat → Nat) (v : Nat) : List Term → Nat → Nat
  | [], _ => 0
  | h :: _, 0 => h.val read v
  | _ :: ts, i + 1 => alternative read v ts i

/-- Dispatch evaluates the alternative selected by the numerical value of its tag. -/
theorem dispatch_val (read : Nat → Nat) (v : Nat) (tag : Term) (ts : List Term) :
    (dispatch tag ts).val read v = alternative read v ts (tag.val read v) := by
  induction ts generalizing tag with
  | nil => rfl
  | cons h ts ih =>
    change chooseZero (tag.val read v) _ _ = _
    rw [ih (.unary .pred tag)]
    change chooseZero (tag.val read v) _ (alternative read v ts (tag.val read v).pred) = _
    cases tag.val read v <;> rfl

/-- Use a returned value in an expression, propagating a missing answer. -/
def bindTerm (a : Term) (k : Term → Term) : Term :=
  .test a (.unary .zero .arg) (k (.unary .pred a))

/-- The finite branches of the evaluator. Every inner call reads a cell of the supplied table. -/
def rules (e a b w : Term) : List Term :=
  let ret := Term.unary .succ
  let req := fun c v => Term.ask (.pair c v)
  let x := Term.unary .left w
  let k := Term.unary .right w
  [ret (.unary .zero w), ret (.unary .succ w), ret w, ret x, ret k,
   bindTerm (req a w) (fun u => bindTerm (req b w) (fun v => ret (.pair u v))),
   bindTerm (req b w) (fun v => req a v),
   bindTerm (req a w) (fun r => .test r (ret k) (req e (.pair x (.unary .succ k)))),
   .test k (req a x) (bindTerm (req e (.pair x (.unary .pred k)))
     (fun z => req b (.pair x (.pair (.unary .pred k) z)))),
   .unary .zero w, ret (.unary .pred w), ret (.unary .select w), ret (.unary .low w),
   ret (.unary .high w), ret (.unary .sub w)]

/-- The expression for one evaluation round at a paired query. -/
def layer : Term :=
  let e := Term.unary .left .arg
  let w := Term.unary .right .arg
  let children := Term.unary .high e
  dispatch (.unary .low e) (rules e (.unary .left children) (.unary .right children) w)

/-- Read a two-argument oracle at the decoded query and encode its optional output. -/
def oracle (r : Calls) (q : Nat) := pack (r (readWord'' q).1 (readWord'' q).2)

/-- At an encoded query the numerical oracle returns the encoded answer. -/
theorem oracle_word (r : Calls) (e w : Nat) : oracle r (word'' e w) = pack (r e w) := by
  unfold oracle
  rw [readWord''_word'']

/-- If the table encodes the inner calls on paired words, each expression branch
returns the encoded output of its tag rule, including every unrecognized tag. -/
theorem rules_oracle (r : Calls) (read : Nat → Nat)
    (reads : ∀ e w, read (word'' e w) = pack (r e w)) (v : Nat) (e a b w : Term) :
    ∀ t, alternative read v (rules e a b w) t =
      pack (tagStep r (e.val read v) (a.val read v) (b.val read v) (w.val read v) t)
  | 0 | 1 | 2 | 3 | 4 | 9 | 10 | 11 | 12 | 13 | 14 | _ + 15 => rfl
  | 5 => by
    dsimp only [rules, alternative, Term.val, Op.val, bindTerm]
    rw [tagStep, reads, reads]
    cases r (a.val read v) (w.val read v) <;> cases r (b.val read v) (w.val read v) <;> rfl
  | 6 => by
    dsimp only [rules, alternative, Term.val, Op.val, bindTerm]
    rw [tagStep, reads]
    cases r (b.val read v) (w.val read v) with
    | none => rfl
    | some z => exact reads _ _
  | 7 => by
    dsimp only [rules, alternative, Term.val, Op.val, bindTerm]
    rw [tagStep, reads]
    cases r (a.val read v) (w.val read v) with
    | none => rfl
    | some z =>
      cases z with
      | zero => rfl
      | succ _ => exact reads _ _
  | 8 => by
    dsimp only [rules, alternative, Term.val, Op.val, bindTerm]
    rw [tagStep]
    cases (readWord'' (w.val read v)).2 with
    | zero => exact reads _ _
    | succ k =>
      dsimp only [chooseZero, Nat.pred, recAt]
      rw [reads]
      cases r (e.val read v) (word'' (readWord'' (w.val read v)).1 k) with
      | none => rfl
      | some z => exact reads _ _

/-- A finite expression reproduces one scheme step on every query when its requests
receive the encoded answers of the inner-call function. -/
theorem layer_oracle (r : Calls) (read : Nat → Nat)
    (reads : ∀ e w, read (word'' e w) = pack (r e w)) (q : Nat) :
    layer.val read q = oracle (schemeStep r) q := by
  unfold layer
  rw [dispatch_val, rules_oracle r read reads]
  rfl


/-! Finite tables are stored in reverse query order. Cell zero of an empty
table and every query beyond the chosen width return the missing-answer code. -/

/-- Drop a specified number of links by repeated right decoding. -/
def dropLinks (t : Nat) : Nat → Nat
  | 0 => t
  | k + 1 => (readWord'' (dropLinks t k)).2

/-- Dropping one extra link from a cons cell drops the prescribed number from its tail. -/
theorem drop_cons (u t : Nat) : ∀ k, dropLinks (word'' u t) (k + 1) = dropLinks t k
  | 0 => congrArg Prod.snd (readWord''_word'' u t)
  | k + 1 => congrArg (fun z => (readWord'' z).2) (drop_cons u t k)

/-- Tabulate the entries below the width, placing the largest query first. -/
def tabulate (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => word'' (f k) (tabulate f k)

/-- Read the query at the stated distance from the front of a tabulation. -/
theorem tabulate_offset (f : Nat → Nat) (q : Nat) : ∀ d,
    (readWord'' (dropLinks (tabulate f ((q + 1) + d)) d)).1 = f q
  | 0 => congrArg Prod.fst (readWord''_word'' _ _)
  | d + 1 => by
    change (readWord'' (dropLinks (word'' _ _) (d + 1))).1 = f q
    rw [drop_cons]
    exact tabulate_offset f q d

/-- Read a finite table, giving zero outside its width. -/
def cell (width t q : Nat) :=
  chooseZero (width - q) 0 (readWord'' (dropLinks t (width - (q + 1)))).1

/-- A tabulated query below the width returns the supplied value. -/
theorem cell_inside (f : Nat → Nat) {q width : Nat} (small : q < width) :
    cell width (tabulate f width) q = f q := by
  obtain ⟨d, eq⟩ := le_dest small
  change width = (q + 1) + d at eq
  subst width
  unfold cell
  rw [Naturals.add_sub_cancel_left]
  have pos : (q + 1) + d - q = d + 1 := by
    rw [Nat.add_assoc, Naturals.add_sub_cancel_left, Nat.add_comm 1 d]
  rw [pos]
  exact tabulate_offset f q d

/-- A query at or above the width returns the missing-answer code for any table. -/
theorem cell_outside {width q : Nat} (t : Nat) (large : width ≤ q) : cell width t q = 0 := by
  unfold cell
  rw [sub_eq_zero_of_le large]
  rfl

/-- With no evaluation rounds every cell is missing. Each next round tabulates
the local rule using the preceding table for its requests. -/
def tables (width : Nat) : Nat → Nat
  | 0 => tabulate (fun _ => 0) width
  | f + 1 => tabulate (layer.val (cell width (tables width f))) width

/-- Read the answer to a query after a given number of finite evaluation rounds. -/
def answer (width fuel : Nat) := cell width (tables width fuel)

/-- Before the first round every query has a missing answer. -/
theorem answer_zero (width q : Nat) : answer width 0 q = 0 := by
  cases Nat.lt_or_ge q width with
  | inl h => exact cell_inside _ h
  | inr h => exact cell_outside _ h

/-- At a query below the width, the next answer is the local rule on the previous answers. -/
theorem answer_succ {width q : Nat} (small : q < width) (f : Nat) :
    answer width (f + 1) q = layer.val (answer width f) q :=
  cell_inside _ small

/-- Every finite-fuel fold that starts and steps along a given sequence yields its specified entry. -/
theorem fold_agrees (base step : Nat → Nat) (x : Nat) (g : Nat → Nat) (start : base x = g 0)
    (next : ∀ k, step (word'' x (word'' k (g k))) = g (k + 1)) :
    ∀ k, foldValue base step x k = g k
  | 0 => start
  | k + 1 => (congrArg (fun z => step (word'' x (word'' k z)))
      (fold_agrees base step x g start next k)).trans (next k)

/-- First projection of a total program's value. -/
def leftP (a : Program) := chain Op.left.program a

/-- Second projection of a total program's value. -/
def rightP (a : Program) := chain Op.right.program a

/-- Subtract the second total program's value from the first, truncating at zero. -/
def minusP (a b : Program) := chain Op.sub.program (both a b)

/-- The subtraction program returns truncated subtraction of its arguments. -/
theorem minus_val (a b : Program) (w : Nat) : (minusP a b).val w = a.val w - b.val w := by
  change (readWord'' (word'' _ _)).1 - (readWord'' (word'' _ _)).2 = _
  rw [readWord''_word'']

/-- Retrieve the previous result from the word supplied to a primitive recursion step. -/
def previous := rightP (rightP input)

/-- The previous-result projection decodes each primitive recursion step input. -/
theorem previous_val (x k z : Nat) : previous.val (word'' x (word'' k z)) = z := by
  change (readWord'' (readWord'' (word'' x (word'' k z))).2).2 = z
  rw [readWord''_word'']
  exact congrArg Prod.snd (readWord''_word'' k z)

/-- Drop a computed number of right links from a computed table. -/
def dropP (t d : Program) := foldProgram input (rightP previous) t d

/-- The drop program follows exactly the requested number of right links. -/
theorem drop_val (t d : Program) (w : Nat) :
    (dropP t d).val w = dropLinks (t.val w) (d.val w) := by
  refine fold_agrees id (rightP previous).val (t.val w) (dropLinks (t.val w)) rfl ?_ (d.val w)
  intro k
  change (readWord'' (previous.val _)).2 = _
  rw [previous_val]
  rfl

/-- A total family program for bounded cell lookup. -/
def cellP (width t q : Program) : Program :=
  branch (minusP width q) Op.zero.program
    (leftP (dropP t (minusP width (chain Op.succ.program q))))

/-- Bounded cell lookup in the family implements numerical lookup for all arguments. -/
theorem cell_val (width t q : Program) (w : Nat) :
    (cellP width t q).val w = cell (width.val w) (t.val w) (q.val w) := by
  change chooseZero ((minusP width q).val w) 0 (readWord'' ((dropP _ _).val w)).1 = _
  rw [minus_val, drop_val, minus_val]
  rfl

/-- Build one more cell: the parameter holds the width and old table, the counter
is the query, and the previous fold result holds the cells built so far. -/
def appendCell : Program :=
  let param := leftP input
  let query := leftP (rightP input)
  both (layer.compile query (cellP (leftP param) (rightP param))) previous

/-- On an encoded fold input the cell builder prepends the local rule's numerical answer. -/
theorem appendCell_val (width t q cells : Nat) :
    appendCell.val (word'' (word'' width t) (word'' q cells)) =
      word'' (layer.val (cell width t) q) cells := by
  let v := word'' (word'' width t) (word'' q cells)
  let p := leftP input
  have params : p.val v = word'' width t := congrArg Prod.fst (readWord''_word'' _ _)
  have lo : (leftP p).val v = width := by
    change (readWord'' (p.val v)).1 = width
    rw [params, readWord''_word'']
  have hi : (rightP p).val v = t := by
    change (readWord'' (p.val v)).2 = t
    rw [params, readWord''_word'']
  have qry : (leftP (rightP input)).val v = q := by
    change (readWord'' (readWord'' (word'' _ (word'' q cells))).2).1 = q
    rw [readWord''_word'']
    exact congrArg Prod.fst (readWord''_word'' _ _)
  change word'' ((layer.compile _ (cellP (leftP p) (rightP p))).val v) (previous.val _) = _
  rw [compile_val _ _ v (cell width t) (fun a => by rw [cell_val, lo, hi]), qry, previous_val]

/-- Build one complete round by a fold through the queries below the width. -/
def roundP := foldProgram Op.zero.program appendCell (both (leftP input) previous) (leftP input)

/-- The round program builds the tabulation of one local-rule evaluation at each query. -/
theorem round_val (width f t : Nat) :
    roundP.val (word'' width (word'' f t)) = tabulate (layer.val (cell width t)) width := by
  change foldValue _ _ (word'' ((leftP input).val _) (previous.val _)) ((leftP input).val _) = _
  have eq : (leftP input).val (word'' width (word'' f t)) = width :=
    congrArg Prod.fst (readWord''_word'' _ _)
  rw [eq, previous_val]
  exact fold_agrees (fun _ => 0) appendCell.val (word'' width t) (tabulate (layer.val (cell width t)))
    rfl (fun k => appendCell_val width t k _) width

/-- The initial table consists of one missing answer for each query below the width. -/
def blankP := foldProgram Op.zero.program (both Op.zero.program previous) input input

/-- The initialization program tabulates zero at every in-range query. -/
theorem blank_val (width : Nat) : blankP.val width = tables width 0 := by
  refine fold_agrees (fun _ => 0) (both Op.zero.program previous).val width
    (tabulate (fun _ => 0)) rfl ?_ width
  intro k
  change word'' 0 (previous.val _) = _
  rw [previous_val]
  rfl

/-- Build a table of a computed width and number of rounds. -/
def tablesP (width fuel : Program) := foldProgram blankP roundP width fuel

/-- The family program constructs the specified finite table at every width and fuel. -/
theorem tables_val (width fuel : Program) (w : Nat) :
    (tablesP width fuel).val w = tables (width.val w) (fuel.val w) :=
  fold_agrees blankP.val roundP.val (width.val w) (tables (width.val w))
    (blank_val _) (fun k => round_val _ k _) (fuel.val w)


/-! A table cannot create an output. For completeness, at each fixed fuel
and query the table is eventually exact as the width increases. -/

/-- An answer has successor code precisely when it is the indicated successful output. -/
theorem pack_hit {o : Option Nat} {y : Nat} : pack o = y + 1 ↔ o = some y := by
  cases o with
  | none => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | some v => exact ⟨fun h => congrArg some (Nat.succ.inj h),
      fun h => congrArg Nat.succ (Option.some.inj h)⟩

/-- Every successful table answer at an encoded query is a scheme run at the same fuel. -/
theorem answer_sound (width : Nat) : ∀ f e w y,
    answer width f (word'' e w) = y + 1 → schemeRun f e w = some y
  | 0, e, w, _, h => absurd ((answer_zero width (word'' e w)).symm.trans h) (by intro eq; cases eq)
  | f + 1, e, w, y, h => by
    cases Nat.lt_or_ge (word'' e w) width with
    | inr large =>
      have bad := (cell_outside (tables width (f+1)) large).symm.trans h
      exact nomatch bad
    | inl small =>
      let r : Calls := fun a v => unpack (answer width f (word'' a v))
      have reads (a v : Nat) : answer width f (word'' a v) = pack (r a v) :=
        (pack_unpack _).symm
      have val := (layer_oracle r _ reads (word'' e w)).symm.trans ((answer_succ small f).symm.trans h)
      have hit := pack_hit.mp ((oracle_word (schemeStep r) e w).symm.trans val)
      apply tagStep_keeps (r := r) (s := schemeRun f) _ _ _ _ _ _ _ hit
      intro a v z ok
      exact answer_sound width f a v z ((reads a v).trans (pack_hit.mpr ok))

/-- A sequence eventually equals its stated value at every sufficiently large width. -/
def SettlesAt (s : Nat → Nat) (v : Nat) : Prop := ∃ b, ∀ n, b ≤ n → s n = v

/-- Numerical expressions use only finitely many table cells. If every fixed cell
eventually agrees with a limiting table, each expression eventually agrees there too. -/
theorem term_settles (seq : Nat → Nat → Nat) (lim : Nat → Nat)
    (h : ∀ q, SettlesAt (fun n => seq n q) (lim q)) (w : Nat) :
    ∀ t : Term, SettlesAt (fun n => t.val (seq n) w) (t.val lim w)
  | .arg => ⟨0, fun _ _ => rfl⟩
  | .unary op a => by
    obtain ⟨b, ha⟩ := term_settles seq lim h w a
    exact ⟨b, fun n le => congrArg op.val (ha n le)⟩
  | .pair a b => by
    obtain ⟨i, ha⟩ := term_settles seq lim h w a
    obtain ⟨j, hb⟩ := term_settles seq lim h w b
    refine ⟨i + j, fun n le => ?_⟩
    dsimp only at ha hb
    change word'' _ _ = word'' _ _
    rw [ha n (Nat.le_trans (Nat.le_add_right _ _) le), hb n (Nat.le_trans (Nat.le_add_left _ _) le)]
  | .test c a b => by
    obtain ⟨i, hc⟩ := term_settles seq lim h w c
    obtain ⟨j, ha⟩ := term_settles seq lim h w a
    obtain ⟨k, hb⟩ := term_settles seq lim h w b
    refine ⟨i + (j + k), fun n le => ?_⟩
    have tail := Nat.le_trans (Nat.le_add_left (j + k) i) le
    dsimp only at hc ha hb
    change chooseZero _ _ _ = chooseZero _ _ _
    rw [hc n (Nat.le_trans (Nat.le_add_right _ _) le), ha n (Nat.le_trans (Nat.le_add_right _ _) tail),
      hb n (Nat.le_trans (Nat.le_add_left _ _) tail)]
  | .ask a => by
    obtain ⟨i, ha⟩ := term_settles seq lim h w a
    obtain ⟨j, hj⟩ := h (a.val lim w)
    refine ⟨i + j, fun n le => ?_⟩
    dsimp only at ha
    change seq n (a.val (seq n) w) = _
    rw [ha n (Nat.le_trans (Nat.le_add_right _ _) le)]
    exact hj n (Nat.le_trans (Nat.le_add_left _ _) le)

/-- At any fixed fuel and query, all sufficiently wide tables agree with the actual
fuelled evaluator on the decoded member and input, including a missing answer. -/
theorem answer_settles : ∀ f q, SettlesAt (fun n => answer n f q) (oracle (schemeRun f) q)
  | 0, q => ⟨0, fun n _ => answer_zero n q⟩
  | f + 1, q => by
    obtain ⟨b, hb⟩ := term_settles (fun n => answer n f) (oracle (schemeRun f))
      (answer_settles f) q layer
    refine ⟨(q + 1) + b, fun n le => ?_⟩
    exact (answer_succ (Nat.le_trans (Nat.le_add_right _ _) le) f).trans
      ((hb n (Nat.le_trans (Nat.le_add_left _ _) le)).trans
        (layer_oracle (schemeRun f) _ (oracle_word _) q))

/-- The probe receives a query and a candidate word encoding a width and a fuel. -/
def probe : Program :=
  let trial := rightP input
  let width := leftP trial
  let fuel := rightP trial
  cellP width (tablesP width fuel) (leftP input)

/-- On a query paired with any candidate, the probe returns the answer at the
candidate's decoded width and fuel. -/
theorem probe_val (q trial : Nat) :
    probe.val (word'' q trial) = answer (readWord'' trial).1 (readWord'' trial).2 q := by
  unfold probe
  rw [cell_val, tables_val]
  change cell (readWord'' (readWord'' (word'' q trial)).2).1
    (tables (readWord'' (readWord'' (word'' q trial)).2).1
      (readWord'' (readWord'' (word'' q trial)).2).2) (readWord'' (word'' q trial)).1 = _
  rw [readWord''_word'']
  rfl

/-- A member computes a value exactly when a probe at some candidate returns its successor code. -/
theorem probe_iff (e w y : Nat) :
    (∃ trial, probe.val (word'' (word'' e w) trial) = y + 1) ↔ Computes scheme e w y := by
  constructor
  · intro ⟨trial, hit⟩
    rw [probe_val] at hit
    exact ⟨_, answer_sound _ _ _ _ _ hit⟩
  · intro ⟨f, hf⟩
    obtain ⟨width, h⟩ := answer_settles f (word'' e w)
    refine ⟨word'' width f, ?_⟩
    rw [probe_val, readWord''_word'']
    exact (h width (Nat.le_refl _)).trans ((oracle_word _ _ _).trans (pack_hit.mpr hf))


/-! Search for a successful probe. A different successful trial may be found
first. Soundness and uniqueness give the same output at both trials. -/

/-- A total program computes exactly its specified value, by persistence of scheme outputs. -/
theorem program_iff (p : Program) (w y : Nat) : Computes scheme p.idx w y ↔ y = p.val w :=
  ⟨fun h => computes_unique scheme_mono h (p.returns w), fun h => h.symm ▸ p.returns w⟩

/-- Return one for a missing probe output and zero for a successful output. -/
def miss := branch probe (chain Op.succ.program Op.zero.program) Op.zero.program

/-- The trial predicate returns zero exactly when the probe returned a successor code. -/
theorem miss_iff (w : Nat) : Computes scheme miss.idx w 0 ↔ ∃ y, probe.val w = y + 1 := by
  apply (program_iff miss _ _).trans
  change 0 = chooseZero (probe.val w) 1 0 ↔ _
  cases probe.val w with
  | zero => exact ⟨fun h => (nomatch h), fun ⟨_, h⟩ => nomatch h⟩
  | succ v => exact ⟨fun _ => ⟨v, rfl⟩, fun _ => rfl⟩

/-- If a total test has a zero at a supplied candidate, it has a first zero from zero.
The earlier candidates each have a defined nonzero output. -/
theorem first_of_hit (p : Program) (q k : Nat) (hit : Computes scheme p.idx (word'' q k) 0) :
    ∃ i, FirstZero p.idx q 0 i := by
  have scan (n : Nat) : (∀ j, j < n → ∃ r, Computes scheme p.idx (word'' q j) (r + 1)) ∨
      ∃ i, FirstZero p.idx q 0 i := by
    induction n with
    | zero => exact Or.inl fun j h => absurd h (Nat.not_lt_zero j)
    | succ n ih =>
      cases ih with
      | inr first => exact Or.inr first
      | inl before =>
        cases h : p.val (word'' q n) with
        | zero => exact Or.inr ⟨n, Nat.zero_le _, (program_iff _ _ _).mpr h.symm,
            fun j _ => before j⟩
        | succ v =>
          refine Or.inl fun j lt => ?_
          cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with
          | inl eq => exact eq ▸ (show ∃ r, Computes scheme p.idx (word'' q n) (r+1) from
              ⟨v, (program_iff _ _ _).mpr h.symm⟩)
          | inr less => exact before j less
  cases scan k with
  | inr first => exact first
  | inl before => exact ⟨k, Nat.zero_le _, hit, fun j _ => before j⟩

/-- Search the candidate words from zero for the first successful probe on the query. -/
def firstTrial := comp (SchemeFamily.search miss.idx) (both input Op.zero.program).idx

/-- The trial selector computes exactly the first zero of the missing-answer test. -/
theorem firstTrial_iff (q i : Nat) : Computes scheme firstTrial q i ↔ FirstZero miss.idx q 0 i := by
  apply (computes_comp _ _ _ _).trans
  constructor
  · intro ⟨v, hv, hi⟩
    have eq : v = word'' q 0 := (program_iff (both input Op.zero.program) _ _).mp hv
    exact (computes_search miss.idx q 0 i).mp (eq ▸ hi)
  · intro h
    exact ⟨word'' q 0, (both input Op.zero.program).returns q, (computes_search miss.idx q 0 i).mpr h⟩

/-- Pair the query with its first successful trial, rerun the probe and decode the output.
This index is assembled solely from arithmetic leaves and the numbered schemes. -/
def universalIndex := comp (chain Op.pred.program probe).idx (pairIndex idIndex firstTrial)

/-- The assembled index returns the predecessor of the probe code at the first successful trial. -/
theorem universal_graph (q y : Nat) : Computes scheme universalIndex q y ↔
    ∃ i, FirstZero miss.idx q 0 i ∧ y = (probe.val (word'' q i)).pred := by
  apply (computes_comp _ _ _ _).trans
  constructor
  · intro ⟨v, hv, hy⟩
    obtain ⟨u, i, hu, hi, eq⟩ := (computes_pair _ _ _ _).mp hv
    have same := (computes_id _ _).mp hu
    rw [same] at eq
    exact ⟨i, (firstTrial_iff _ _).mp hi, (program_iff (chain Op.pred.program probe) _ _).mp (eq ▸ hy)⟩
  · intro ⟨i, hi, hy⟩
    exact ⟨word'' q i, (computes_pair _ _ _ _).mpr ⟨q, i, (computes_id _ _).mpr rfl,
      (firstTrial_iff _ _).mpr hi, rfl⟩, (program_iff (chain Op.pred.program probe) _ _).mpr hy⟩

/-- For every member number, input and output, the assembled interpreter computes the
output on the paired word exactly when the named member computes it on that input. -/
theorem scheme_universal : Universal scheme universalIndex word'' := by
  intro e w y
  apply (universal_graph _ _).trans
  constructor
  · intro ⟨i, first, eq⟩
    obtain ⟨z, hz⟩ := (miss_iff _).mp first.2.1
    rw [hz] at eq
    exact eq.symm ▸ (probe_iff e w z).mp ⟨i, hz⟩
  · intro h
    obtain ⟨k, hk⟩ := (probe_iff e w y).mpr h
    obtain ⟨i, first⟩ := first_of_hit miss (word'' e w) k ((miss_iff _).mpr ⟨y, hk⟩)
    obtain ⟨z, hz⟩ := (miss_iff _).mp first.2.1
    refine ⟨i, first, ?_⟩
    rw [hz]
    exact computes_unique scheme_mono h ((probe_iff e w z).mp ⟨i, hz⟩)

/-- The assembled interpreter precomposed with the diagonal word halts on x
exactly when member x halts on x. -/
theorem scheme_diagonal_halts (x : Nat) :
    Halts scheme (comp universalIndex diagWord) x ↔ Halts scheme x x :=
  halts_diagonal_precomp_iff scheme_universal (computes_on_diagonal universalIndex) x

/-- Diagonal halting in this family is a halting set and its complement is no member's halting set. -/
theorem scheme_diagonal_boundary :
    (∃ g, ∀ x, Halts scheme g x ↔ Halts scheme x x) ∧
    ¬ ∃ g, ∀ x, Halts scheme g x ↔ ¬ Halts scheme x x :=
  diagonal_halting_boundary scheme_universal scheme_diagonal

/-- An index with the retired tag nine or any tag at least fifteen yields no
interpreter output on any paired input, regardless of its child fields. -/
theorem unrecognized_diverges (e w : Nat) (bad : (readIdx e).1 = 9 ∨ 15 ≤ (readIdx e).1) :
    ¬ Halts scheme universalIndex (word'' e w) := by
  intro ⟨y, hit⟩
  obtain ⟨fuel, run⟩ := (scheme_universal e w y).mp hit
  cases fuel with
  | zero => exact none_ne_some run
  | succ f =>
    change tagStep (schemeRun f) e (readIdx e).2.1 (readIdx e).2.2 w (readIdx e).1 = some y at run
    cases bad with
    | inl nine => rw [nine] at run; exact none_ne_some run
    | inr large =>
      obtain ⟨d, eq⟩ := le_dest large
      rw [Nat.add_comm 15 d] at eq
      rw [eq] at run
      exact none_ne_some run

/-- Apply the interpreter to the diagonal word and then take the successor. -/
def succAfter := comp succIndex (comp universalIndex diagWord)

/-- Every output of the interpreter on a diagonal word yields its successor at the
corresponding input of the successor-after member. -/
theorem scheme_succ_after (x y : Nat) (h : Computes scheme universalIndex (word'' x x) y) :
    Computes scheme succAfter x (y + 1) :=
  (computes_comp _ _ _ _).mpr ⟨y, (computes_on_diagonal _ _ _).mpr h, (computes_succ _ _).mpr rfl⟩

/-- No member decides halting of the assembled interpreter. -/
theorem scheme_universal_halting_undecided : ¬ ∃ d, Decides scheme d (Halts scheme universalIndex) :=
  no_universal_halting_decider scheme_mono scheme_gate scheme_universal scheme_diagonal

/-- The interpreter diverges on the successor-after member paired with itself. -/
theorem scheme_universal_diverges : ¬ Halts scheme universalIndex (word'' succAfter succAfter) :=
  universal_diverges_at scheme_mono (fun e w y => (scheme_universal e w y).mpr) scheme_succ_after

/-- No total numerical table chooses an interpreter output for every paired member and input. -/
theorem scheme_universal_no_total_table : ¬ ∃ T : Nat → Nat → Nat,
    ∀ e w, Computes scheme universalIndex (word'' e w) (T e w) :=
  universal_no_total_table scheme_mono (fun e w y => (scheme_universal e w y).mpr) scheme_succ_after

/-- A certifier sound for the assembled interpreter gives no output at any threshold
at least its index overhead plus the bit length of that overhead plus one. -/
theorem scheme_chaitin_limit {s : Nat} (sound : Sound scheme universalIndex s) :
    let h := size s + 2 * size (size s) + 1
    ∀ n, h + size h + 1 ≤ n → ∀ y, ¬ Computes scheme s n y :=
  fun _ big y => chaitin_limit_word'' scheme_universal sound big y


end Becoming.SchemeUniversal
