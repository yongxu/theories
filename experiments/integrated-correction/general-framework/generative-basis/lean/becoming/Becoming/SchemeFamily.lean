import Becoming.HaltingGap
import Becoming.DescriptionPairing

/-!
# A numbered family without a reflection primitive

The low four bits select a scheme, a total arithmetic operation, or nothing (tags
9 and 15). The family has no reflection primitive (`tagStep_local`): inner calls
at one step use the preceding fuel and depend only on the two child indices and
the member itself.

Composition and pairing have exact computation laws on every input. Search and
primitive recursion have exact computation laws on inputs `word'' x k`. Both
operations are defined on other inputs, for which those laws make no claim.
A zero gate and diagonal precomposition belong to the family, and no member
decides diagonal halting. The interpreter constructed in `SchemeUniversal`,
precomposed with the diagonal word, halts exactly on the diagonal halting set.
Equivalence with Mathlib's partial recursive functions in either direction,
Rice's theorem, the recursion theorem and running time remain outside the results.
-/

namespace Becoming.SchemeFamily

open DescriptionComplexity DescriptionPairing HaltingGap
open ListTests (bind_eq_some)

/-- Pack two child indices above the low tag field. Tags below sixteen fit that field. -/
def mk (t a b : Nat) := word'' a b * 2 ^ 4 + t

/-- Read the four low bits as a tag and decode the remaining word into two child indices. -/
def readIdx (e : Nat) : Nat × Nat × Nat :=
  let p := readBlock 4 e
  (p.1, readWord'' p.2)

/-- For `t < 16`, decoding `mk t a b` recovers `(t,a,b)`. -/
theorem readIdx_mk {t : Nat} (fits : t < 16) (a b : Nat) :
    readIdx (mk t a b) = (t, a, b) := by
  unfold readIdx mk
  rw [readBlock_pack (width := 4) fits]
  exact congrArg (Prod.mk t) (readWord''_word'' a b)

/-- Index of the constant-zero operation. -/
def zeroIndex := mk 0 0 0
/-- Index of natural successor. -/
def succIndex := mk 1 0 0
/-- Index of the identity. -/
def idIndex := mk 2 0 0
/-- Index returning the first decoded word component. -/
def leftIndex := mk 3 0 0
/-- Index returning the second decoded word component. -/
def rightIndex := mk 4 0 0
/-- Index pairing the two child outputs on the same input. -/
def pairIndex (a b : Nat) := mk 5 a b
/-- Index feeding the second member’s output to the first. -/
def comp (a b : Nat) := mk 6 a b
/-- Index searching from the decoded start for a zero of the child, advancing only through
defined nonzero tests. -/
def search (a : Nat) := mk 7 a 0
/-- Index for primitive recursion with base member and step member. -/
def prec (a b : Nat) := mk 8 a b
/-- Index of truncated natural predecessor. -/
def predIndex := mk 10 0 0
/-- Index selecting one of two supplied values by a zero test. -/
def selectIndex := mk 11 0 0
/-- Index returning the four low bits. -/
def lowIndex := mk 12 0 0
/-- Index returning the bits above the low four. -/
def highIndex := mk 13 0 0
/-- Index subtracting the second decoded component from the first with truncation at zero. -/
def subIndex := mk 14 0 0

/-- Select the first alternative at zero and the second at a successor. -/
def chooseZero (q a b : Nat) := match q with
  | 0 => a
  | _ + 1 => b

/-- Use the first component as a zero test and the two components of the second as alternatives. -/
def selectWord (w : Nat) :=
  let p := readWord'' w
  let v := readWord'' p.2
  chooseZero p.1 v.1 v.2

/-- The outputs available for inner calls at one fuel. -/
abbrev Calls := Nat → Nat → Option Nat

/-- Return the counter on zero, or invoke the search member at the next counter through the
supplied inner calls. -/
def searchNext (rest : Calls) (e x k : Nat) : Nat → Option Nat
  | 0 => some k
  | _ + 1 => rest e (word'' x (k + 1))

/-- Run the base at zero, or feed the recursive result, counter and parameter to the step
member, using the supplied inner calls. -/
def recAt (rest : Calls) (e a b x : Nat) : Nat → Option Nat
  | 0 => rest a x
  | k + 1 => rest e (word'' x k) >>= fun z => rest b (word'' x (word'' k z))

/-- Apply one tag rule using the supplied inner calls. Unrecognized tags give no output. -/
def tagStep (rest : Calls) (e a b w : Nat) : Nat → Option Nat
  | 0 => some 0
  | 1 => some (w + 1)
  | 2 => some w
  | 3 => some (readWord'' w).1
  | 4 => some (readWord'' w).2
  | 5 => rest a w >>= fun u => rest b w >>= fun v => some (word'' u v)
  | 6 => rest b w >>= fun v => rest a v
  | 7 => rest a w >>= searchNext rest e (readWord'' w).1 (readWord'' w).2
  | 8 => recAt rest e a b (readWord'' w).1 (readWord'' w).2
  | 9 => none
  | 10 => some w.pred
  | 11 => some (selectWord w)
  | 12 => some (readBlock 4 w).1
  | 13 => some (readBlock 4 w).2
  | 14 => some ((readWord'' w).1 - (readWord'' w).2)
  | _ + 15 => none

/-- Decode one member and execute its tag rule using the supplied inner calls. -/
def schemeStep (rest : Calls) (e w : Nat) : Option Nat :=
  let idx := readIdx e
  tagStep rest e idx.2.1 idx.2.2 w idx.1

/-- Evaluate by structural recursion on fuel. Zero fuel gives no output. -/
def schemeRun : Nat → Calls
  | 0 => fun _ _ => none
  | f + 1 => schemeStep (schemeRun f)

/-- The numbered family obtained by taking the member, input and fuel in that order. -/
def scheme : Family := fun e w f => schemeRun f e w

/-- Every value returned by the first optional result is also returned by the second. -/
def Keeps (o p : Option Nat) : Prop := ∀ y, o = some y → p = some y

/-- If a replacement preserves every returned value and its continuations do likewise at every
input, bind preserves every returned value. -/
theorem bind_keeps {o p : Option Nat} {s t : Nat → Option Nat}
    (h : Keeps o p) (k : ∀ v, Keeps (s v) (t v)) : Keeps (o >>= s) (p >>= t) := by
  intro y hit
  obtain ⟨v, hv, hy⟩ := bind_eq_some.mp hit
  exact bind_eq_some.mpr ⟨v, h v hv, k v y hy⟩

/-- Preserving inner outputs just at the two children and the member itself suffices
to preserve every output of a tag step. -/
theorem tagStep_keeps_local {r s : Calls} {e a b : Nat}
    (ha : ∀ v, Keeps (r a v) (s a v)) (hb : ∀ v, Keeps (r b v) (s b v))
    (he : ∀ v, Keeps (r e v) (s e v)) (w : Nat) :
    ∀ t, Keeps (tagStep r e a b w t) (tagStep s e a b w t)
  | 0 | 1 | 2 | 3 | 4 => fun _ hv => hv
  | 5 => bind_keeps (ha w) fun _ => bind_keeps (hb w) fun _ _ hv => hv
  | 6 => bind_keeps (hb w) ha
  | 7 => bind_keeps (ha w) fun v => by
      cases v with
      | zero => exact fun _ hv => hv
      | succ _ => exact he _
  | 8 => by
      change Keeps (recAt r e a b _ _) (recAt s e a b _ _)
      cases (readWord'' w).2 with
      | zero => exact ha _
      | succ _ => exact bind_keeps (he _) fun _ => hb _
  | 9 | 10 | 11 | 12 | 13 | 14 | _ + 15 => fun _ hv => hv

/-- Agreement on every input at the two children and the member itself fixes the entire
tag step, including a missing answer. As an argument about the earlier design, a tag that ran the member named by its input,
as the former tag 9 did, would violate this equality whenever the two inner-call
functions disagreed at that selected call while agreeing at the three fixed indices. -/
theorem tagStep_local {r s : Calls} {e a b : Nat}
    (ha : ∀ v, r a v = s a v) (hb : ∀ v, r b v = s b v) (he : ∀ v, r e v = s e v)
    (w t : Nat) : tagStep r e a b w t = tagStep s e a b w t := by
  have keep {u v : Option Nat} (eq : u = v) : Keeps u v := fun _ h => eq.symm.trans h
  exact Option.ext fun y =>
    ⟨tagStep_keeps_local (fun v => keep (ha v)) (fun v => keep (hb v)) (fun v => keep (he v)) w t y,
     tagStep_keeps_local (fun v => keep (ha v).symm) (fun v => keep (hb v).symm)
       (fun v => keep (he v).symm) w t y⟩

/-- If replacement inner calls preserve all outputs at every member and input, one tag step
preserves all outputs for every tag. -/
theorem tagStep_keeps {r s : Calls} (h : ∀ i w, Keeps (r i w) (s i w))
    (e a b w : Nat) : ∀ t, Keeps (tagStep r e a b w t) (tagStep s e a b w t) :=
  tagStep_keeps_local (h a) (h b) (h e) w

/-- Any output at fuel `f` persists at fuel `f+1`. -/
theorem scheme_mono : FuelMonotone scheme := by
  intro e w f
  induction f generalizing e w with
  | zero => exact fun _ h => absurd h none_ne_some
  | succ f ih => exact tagStep_keeps (fun i v => ih i v) _ _ _ _ _

/-- For `t < 16`, running `mk t a b` at fuel `f+1` executes tag `t` with inner calls at fuel
`f`. -/
theorem run_mk {t : Nat} (fits : t < 16) (a b w f : Nat) :
    scheme (mk t a b) w (f + 1) = tagStep (schemeRun f) (mk t a b) a b w t := by
  change tagStep _ _ (readIdx _).2.1 (readIdx _).2.2 _ (readIdx _).1 = _
  rw [readIdx_mk fits]

/-- For `t < 16`, the member computes `y` iff its tag step gives `y` for some inner fuel. -/
theorem computes_mk {t : Nat} (fits : t < 16) (a b w y : Nat) :
    Computes scheme (mk t a b) w y ↔
      ∃ f, tagStep (schemeRun f) (mk t a b) a b w t = some y := by
  constructor
  · intro ⟨fuel, hit⟩
    cases fuel with
    | zero => exact absurd hit none_ne_some
    | succ f => exact ⟨f, (run_mk fits a b w f).symm.trans hit⟩
  · intro ⟨f, hit⟩
    exact ⟨f + 1, (run_mk fits a b w f).trans hit⟩

/-- Any two witnessed computations in the family have a common fuel witnessing both outputs. -/
theorem common_fuel {a b u v x y : Nat}
    (ha : Computes scheme a u x) (hb : Computes scheme b v y) :
    ∃ f, schemeRun f a u = some x ∧ schemeRun f b v = some y := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  refine ⟨i + j, more_fuel scheme_mono hi j, ?_⟩
  rw [Nat.add_comm i j]
  exact more_fuel scheme_mono hj i

/-- A constant `some v` equals `some y` at some dummy fuel iff `y = v`. -/
theorem constant_iff (v y : Nat) : (∃ _ : Nat, some v = some y) ↔ y = v :=
  ⟨fun ⟨_, h⟩ => (Option.some.inj h).symm, fun h => ⟨0, congrArg some h.symm⟩⟩

/-- The zero index computes `y` on `w` iff `y = 0`. -/
theorem computes_zero (w y : Nat) : Computes scheme zeroIndex w y ↔ y = 0 :=
  (computes_mk (t := 0) (by decide) 0 0 w y).trans (constant_iff _ y)

/-- The successor index computes `y` on `w` iff `y = w+1`. -/
theorem computes_succ (w y : Nat) : Computes scheme succIndex w y ↔ y = w + 1 :=
  (computes_mk (t := 1) (by decide) 0 0 w y).trans (constant_iff _ y)

/-- The identity index computes `y` on `w` iff `y = w`. -/
theorem computes_id (w y : Nat) : Computes scheme idIndex w y ↔ y = w :=
  (computes_mk (t := 2) (by decide) 0 0 w y).trans (constant_iff _ y)

/-- The left index computes `y` on any word iff `y` is the first component of its decoding. -/
theorem computes_left (w y : Nat) : Computes scheme leftIndex w y ↔ y = (readWord'' w).1 :=
  (computes_mk (t := 3) (by decide) 0 0 w y).trans (constant_iff _ y)

/-- The right index computes `y` on any word iff `y` is the second component of its decoding. -/
theorem computes_right (w y : Nat) : Computes scheme rightIndex w y ↔ y = (readWord'' w).2 :=
  (computes_mk (t := 4) (by decide) 0 0 w y).trans (constant_iff _ y)

/-- The predecessor index computes exactly the truncated predecessor. -/
theorem computes_pred (w y : Nat) : Computes scheme predIndex w y ↔ y = w.pred :=
  (computes_mk (t := 10) (by decide) 0 0 w y).trans (constant_iff _ y)

/-- The selection index computes exactly the alternative selected by the decoded zero test. -/
theorem computes_select (w y : Nat) : Computes scheme selectIndex w y ↔ y = selectWord w :=
  (computes_mk (t := 11) (by decide) 0 0 w y).trans (constant_iff _ y)

/-- The low-block index computes exactly the four low bits. -/
theorem computes_low (w y : Nat) : Computes scheme lowIndex w y ↔ y = (readBlock 4 w).1 :=
  (computes_mk (t := 12) (by decide) 0 0 w y).trans (constant_iff _ y)

/-- The high-block index computes exactly the part above the four low bits. -/
theorem computes_high (w y : Nat) : Computes scheme highIndex w y ↔ y = (readBlock 4 w).2 :=
  (computes_mk (t := 13) (by decide) 0 0 w y).trans (constant_iff _ y)

/-- The subtraction index computes exactly the truncated difference of its decoded arguments. -/
theorem computes_sub (w y : Nat) : Computes scheme subIndex w y ↔ y = (readWord'' w).1 - (readWord'' w).2 :=
  (computes_mk (t := 14) (by decide) 0 0 w y).trans (constant_iff _ y)

/-- The paired member computes `y` iff both children compute outputs `u,v` on the input and `y =
word'' u v`. -/
theorem computes_pair (a b w y : Nat) :
    Computes scheme (pairIndex a b) w y ↔
      ∃ u v, Computes scheme a w u ∧ Computes scheme b w v ∧ y = word'' u v := by
  apply (computes_mk (t := 5) (by decide) a b w y).trans
  constructor
  · intro ⟨f, h⟩
    obtain ⟨u, hu, tail⟩ := bind_eq_some.mp h
    obtain ⟨v, hv, out⟩ := bind_eq_some.mp tail
    exact ⟨u, v, ⟨f, hu⟩, ⟨f, hv⟩, (Option.some.inj out).symm⟩
  · intro ⟨u, v, hu, hv, eq⟩
    obtain ⟨f, h₁, h₂⟩ := common_fuel hu hv
    exact ⟨f, bind_eq_some.mpr ⟨u, h₁, bind_eq_some.mpr ⟨v, h₂, congrArg some eq.symm⟩⟩⟩

/-- The composite computes `y` iff its inner member computes some `v` and its outer member
computes `y` on `v`. -/
theorem computes_comp (a b w y : Nat) :
    Computes scheme (comp a b) w y ↔ ∃ v, Computes scheme b w v ∧ Computes scheme a v y := by
  apply (computes_mk (t := 6) (by decide) a b w y).trans
  constructor
  · intro ⟨f, h⟩
    obtain ⟨v, hv, hy⟩ := bind_eq_some.mp h
    exact ⟨v, ⟨f, hv⟩, ⟨f, hy⟩⟩
  · intro ⟨v, hv, hy⟩
    obtain ⟨f, h₁, h₂⟩ := common_fuel hv hy
    exact ⟨f, bind_eq_some.mpr ⟨v, h₁, h₂⟩⟩

/-- At fuel `f+1` on `(x,k)`, search tests the child at fuel `f`. Zero returns `k`, a successor
calls search on `(x,k+1)` at fuel `f`, and no output gives no output. -/
theorem run_search (a x k f : Nat) :
    scheme (search a) (word'' x k) (f + 1) =
      (schemeRun f a (word'' x k) >>= searchNext (schemeRun f) (search a) x k) := by
  apply (run_mk (t := 7) (by decide) a 0 _ f).trans
  change (_ >>= searchNext _ _ (readWord'' (word'' x k)).1 (readWord'' (word'' x k)).2) = _
  rw [readWord''_word'']
  rfl

/-- With parameter x, the endpoint is the least zero starting at k. The test returns zero
there and a defined nonzero value at every earlier position from k. By `computes_unique`
with `scheme_mono`, each such earlier output excludes zero at the same input. -/
def FirstZero (a x k y : Nat) : Prop :=
  k ≤ y ∧ Computes scheme a (word'' x y) 0 ∧
    ∀ i, k ≤ i → i < y → ∃ r, Computes scheme a (word'' x i) (r + 1)

/-- If search returns `y` at a given fuel on `(x,k)`, then `k ≤ y`, the child gives zero at
`(x,y)`, and it gives a nonzero output at every `(x,i)` for `k ≤ i < y`. -/
theorem firstZero_of_run (a x : Nat) : ∀ f k y,
    scheme (search a) (word'' x k) f = some y → FirstZero a x k y
  | 0, _, _, hit => absurd hit none_ne_some
  | f + 1, k, y, hit => by
    obtain ⟨v, hv, tail⟩ := bind_eq_some.mp ((run_search a x k f).symm.trans hit)
    cases v with
    | zero =>
      have eq : k = y := Option.some.inj tail
      subst y
      exact ⟨Nat.le_refl _, ⟨f, hv⟩, fun _ le lt => absurd lt (Nat.not_lt_of_ge le)⟩
    | succ r =>
      obtain ⟨le, last, earlier⟩ := firstZero_of_run a x f (k + 1) y tail
      refine ⟨Nat.le_trans (Nat.le_succ k) le, last, fun i hi lt => ?_⟩
      cases Nat.eq_or_lt_of_le hi with
      | inl eq => exact eq ▸ (show ∃ r, Computes scheme a (word'' x k) (r + 1) from ⟨r, f, hv⟩)
      | inr later => exact earlier i later lt

/-- On the encoded parameter and start, search returns an endpoint iff it is at or above the
start, its test gives zero, and every earlier test from the start gives a nonzero output. -/
theorem computes_search (a x k y : Nat) :
    Computes scheme (search a) (word'' x k) y ↔ FirstZero a x k y := by
  refine ⟨fun ⟨f, h⟩ => firstZero_of_run a x f k y h, ?_⟩
  intro spec
  obtain ⟨n, eq⟩ := le_dest spec.1
  induction n generalizing k with
  | zero =>
    change y = k at eq
    subst y
    obtain ⟨f, h⟩ := spec.2.1
    exact ⟨f + 1, (run_search a x k f).trans (bind_eq_some.mpr ⟨0, h, rfl⟩)⟩
  | succ n ih =>
    have next : y = (k + 1) + n := eq.trans (Nat.succ_add k n).symm
    have le : k + 1 ≤ y := next ▸ Nat.le_add_right _ _
    obtain ⟨r, hr⟩ := spec.2.2 k (Nat.le_refl _) le
    have tail := ih (k + 1)
      ⟨le, spec.2.1, fun i hi => spec.2.2 i (Nat.le_trans (Nat.le_succ k) hi)⟩ next
    obtain ⟨f, h₁, h₂⟩ := common_fuel hr tail
    exact ⟨f + 1, (run_search a x k f).trans (bind_eq_some.mpr ⟨r + 1, h₁, h₂⟩)⟩

/-! Primitive recursion uses the base member on the parameter `x` and gives the step
member the word for `(x, (k, previous value))`. -/

/-- The partial graph obtained by applying the base at the parameter and then the prescribed
number of step computations. -/
def RecValue (a b x : Nat) : Nat → Nat → Prop
  | 0, y => Computes scheme a x y
  | k + 1, y => ∃ z, RecValue a b x k z ∧ Computes scheme b (word'' x (word'' k z)) y

/-- Primitive recursion computes `y` on `(x,k)` iff its base computes the initial value on `x`
and its `k` successive steps compute their values on `(x,(i,previous))`, ending in `y`. -/
theorem computes_prec (a b x k y : Nat) :
    Computes scheme (prec a b) (word'' x k) y ↔ RecValue a b x k y := by
  induction k generalizing y with
  | zero =>
    apply (computes_mk (t := 8) (by decide) a b _ _).trans
    change (∃ f, recAt _ _ a b (readWord'' (word'' x 0)).1 (readWord'' (word'' x 0)).2 = some y) ↔ _
    rw [readWord''_word'']
    exact Iff.rfl
  | succ k ih =>
    apply (computes_mk (t := 8) (by decide) a b _ _).trans
    change (∃ f, recAt (schemeRun f) _ a b (readWord'' (word'' x (k + 1))).1
      (readWord'' (word'' x (k + 1))).2 = some y) ↔ _
    rw [readWord''_word'']
    constructor
    · intro ⟨f, h⟩
      obtain ⟨z, hz, hy⟩ := bind_eq_some.mp h
      exact ⟨z, (ih z).mp ⟨f, hz⟩, ⟨f, hy⟩⟩
    · intro ⟨z, hz, hy⟩
      obtain ⟨f, h₁, h₂⟩ := common_fuel ((ih z).mpr hz) hy
      exact ⟨f, bind_eq_some.mpr ⟨z, h₁, h₂⟩⟩

/-- Search on the first component, starting with the input paired with zero. -/
def gate := comp (search leftIndex) (pairIndex idIndex zeroIndex)
/-- Pair the identity with itself to form the diagonal word. -/
def diagWord := pairIndex idIndex idIndex

/-- The gate computes `y` on `x` iff `x = 0 ∧ y = 0`. -/
theorem computes_gate (x y : Nat) : Computes scheme gate x y ↔ x = 0 ∧ y = 0 := by
  have input (v : Nat) : Computes scheme (pairIndex idIndex zeroIndex) x v ↔ v = word'' x 0 := by
    apply (computes_pair _ _ _ _).trans
    constructor
    · intro ⟨u, z, hu, hz, eq⟩
      rw [(computes_id _ _).mp hu, (computes_zero _ _).mp hz] at eq
      exact eq
    · intro eq
      exact ⟨x, 0, (computes_id _ _).mpr rfl, (computes_zero _ _).mpr rfl, eq⟩
  have left (i r : Nat) : Computes scheme leftIndex (word'' x i) r ↔ r = x := by
    apply (computes_left _ _).trans
    rw [readWord''_word'']
  apply (computes_comp _ _ _ _).trans
  constructor
  · intro ⟨v, hv, hy⟩
    rw [(input v).mp hv] at hy
    have spec := (computes_search _ _ _ _).mp hy
    have hx := ((left y 0).mp spec.2.1).symm
    refine ⟨hx, ?_⟩
    cases y with
    | zero => rfl
    | succ n =>
      obtain ⟨r, hr⟩ := spec.2.2 0 (Nat.le_refl _) (Nat.zero_lt_succ n)
      exact absurd (((left 0 _).mp hr).trans hx) (Naturals.succ_ne_zero r)
  · intro ⟨hx, hy⟩
    refine ⟨word'' x 0, (input _).mpr rfl, (computes_search _ _ _ _).mpr ?_⟩
    subst y
    exact ⟨Nat.le_refl _, (left _ _).mpr hx.symm, fun _ _ lt => absurd lt (Nat.not_lt_zero _)⟩

/-- The gate halts on `x` iff `x = 0`. -/
theorem gate_halts_iff (x : Nat) : Halts scheme gate x ↔ x = 0 :=
  ⟨fun ⟨y, h⟩ => ((computes_gate x y).mp h).1,
    fun hx => ⟨0, (computes_gate x 0).mpr ⟨hx, rfl⟩⟩⟩

/-- For every member `d`, `comp gate d` halts exactly on its zero set. -/
theorem scheme_gate : ZeroGate scheme := by
  intro d
  refine ⟨comp gate d, fun x => ⟨?_, ?_⟩⟩
  · intro ⟨y, h⟩
    obtain ⟨v, hv, hgate⟩ := (computes_comp _ _ _ _).mp h
    exact ((gate_halts_iff v).mp ⟨y, hgate⟩) ▸ hv
  · intro h
    exact ⟨0, (computes_comp _ _ _ _).mpr ⟨0, h, (computes_gate _ _).mpr ⟨rfl, rfl⟩⟩⟩

/-- The diagonal-word member computes `v` on `x` iff `v = word'' x x`. -/
theorem computes_diagWord (x v : Nat) : Computes scheme diagWord x v ↔ v = word'' x x := by
  apply (computes_pair _ _ _ _).trans
  constructor
  · intro ⟨u, z, hu, hz, eq⟩
    rw [(computes_id _ _).mp hu, (computes_id _ _).mp hz] at eq
    exact eq
  · intro eq
    exact ⟨x, x, (computes_id _ _).mpr rfl, (computes_id _ _).mpr rfl, eq⟩

/-- Composing any member with the diagonal-word member gives on every input exactly the outputs
of that member on the input paired with itself. -/
theorem computes_on_diagonal (d x y : Nat) :
    Computes scheme (comp d diagWord) x y ↔ Computes scheme d (word'' x x) y := by
  apply (computes_comp _ _ _ _).trans
  exact ⟨fun ⟨v, hv, hy⟩ => ((computes_diagWord x v).mp hv) ▸ hy,
    fun h => ⟨_, (computes_diagWord x _).mpr rfl, h⟩⟩

/-- Every member admits diagonal precomposition under `word''`. -/
theorem scheme_diagonal : DiagonalPrecomp scheme word'' :=
  fun d => ⟨comp d diagWord, computes_on_diagonal d⟩

/-- No family member decides diagonal halting. -/
theorem scheme_halting_undecided : ¬ ∃ d, Decides scheme d (fun x => Halts scheme x x) :=
  no_halting_decider scheme_mono scheme_gate

/-! Small fuel computations for the index kinds. -/

/-- Each of the fourteen recognized tags returns the displayed value at the stated input and
fuel. -/
theorem index_examples :
    scheme zeroIndex 3 1 = some 0 ∧
    scheme succIndex 2 1 = some 3 ∧
    scheme idIndex 2 1 = some 2 ∧
    scheme leftIndex (word'' 1 2) 1 = some 1 ∧
    scheme rightIndex (word'' 1 2) 1 = some 2 ∧
    scheme (pairIndex zeroIndex succIndex) 1 2 = some (word'' 0 2) ∧
    scheme (comp succIndex zeroIndex) 2 2 = some 1 ∧
    scheme (search zeroIndex) (word'' 0 1) 2 = some 1 ∧
    scheme (prec succIndex idIndex) (word'' 0 1) 3 = some (word'' 0 (word'' 0 1)) ∧
    scheme predIndex 3 1 = some 2 ∧
    scheme selectIndex (word'' 1 (word'' 0 2)) 1 = some 2 ∧
    scheme lowIndex 19 1 = some 3 ∧
    scheme highIndex 19 1 = some 1 ∧
    scheme subIndex (word'' 1 0) 1 = some 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Becoming.SchemeFamily
