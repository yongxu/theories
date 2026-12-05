import Becoming.Kernel.Modal
import Becoming.Kernel.FiniteCounting
import OverlapGapGluing.LocalGlobalGluing

/-!
# Overlap-Gap Core (`OverlapGapGluing.OverlapGapCore`)

`Init`-only, no Mathlib. Every proof is structural recursion over lists and `Bool` case tables;
no function extensionality, no choice, no quotient soundness.

**Question.** When valid solutions along an interpolated family of problems split into two
overlap islands (an *overlap gap*), what does it take for a solver to cross from one island to
the other while staying valid at every step?

**Result.** A solver whose output moves by at most `δ` bits per step (step stability) cannot cross
an overlap band wider than `δ`: by a discrete intermediate-value argument its overlap with the
reference lands strictly inside the band at some step, where no valid solution lives, so the solver
is invalid there (`stable_evolution_hits_overlap_gap`). A solver with a bounded light cone (each
step changes its output only on a listed set of at most `δ` positions) is step stable
(`bounded_lightcone_implies_step_stable`), hence fails on every overlap-gapped path
(`bounded_lightcone_fails_ogp`). The two-island system (`dualIslandValid`: only the all-true and
all-false words are valid) has the gap `(0, n)` and traps every stable solver with `δ < n`
(`dualIsland_traps_stable_solver`).

Positions are listed by `finList n` (structural, `n - 1` down to `0`) rather than `List.finRange`,
whose `List.ofFn` body does not unfold by plain structural recursion; `distinct_finList` and
`mem_finList` give the two facts the counting needs.
-/

namespace OverlapGapGluing

/-! ## 1. Words, counters, overlap and Hamming distance -/

/-- A word of `n` bits. -/
abbrev Word (n : Nat) := Fin n → Bool

/-- `1` for `true`, `0` for `false`. -/
def bit : Bool → Nat
  | true => 1
  | false => 0

/-- Structural count of the members of a list passing a test. -/
def countWhere {α : Type} : List α → (α → Bool) → Nat
  | [], _ => 0
  | a :: l, p => countWhere l p + bit (p a)

/-- The members of a list passing a test, in order. -/
def pick {α : Type} : List α → (α → Bool) → List α
  | [], _ => []
  | a :: l, p => bif p a then a :: pick l p else pick l p

/-- Structural Boolean equality. -/
def beqB : Bool → Bool → Bool
  | true, true => true
  | true, false => false
  | false, true => false
  | false, false => true

theorem beqB_self : ∀ a : Bool, beqB a a = true
  | true => rfl
  | false => rfl

theorem beqB_comm : ∀ a b : Bool, beqB a b = beqB b a
  | true, true => rfl
  | true, false => rfl
  | false, true => rfl
  | false, false => rfl

theorem beqB_eq_true_of_eq {a b : Bool} (h : a = b) : beqB a b = true :=
  Eq.subst (motive := fun c => beqB a c = true) h (beqB_self a)

theorem not_beqB_false {a b : Bool} (h : a = b) : (!beqB a b) = false :=
  congrArg not (beqB_eq_true_of_eq h)

/-- The positions `k - 1, …, 0` of `Fin n`, for `k ≤ n`. -/
def finUpto (n : Nat) : (k : Nat) → k ≤ n → List (Fin n)
  | 0, _ => []
  | k + 1, h => (⟨k, h⟩ : Fin n) :: finUpto n k (Nat.le_of_succ_le h)

/-- Every position of `Fin n`, listed structurally. -/
def finList (n : Nat) : List (Fin n) := finUpto n n (Nat.le_refl n)

theorem fin_eq_of_val {n : Nat} : ∀ {i j : Fin n}, i.val = j.val → i = j
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

theorem finUpto_length (n : Nat) : ∀ (k : Nat) (h : k ≤ n), (finUpto n k h).length = k
  | 0, _ => rfl
  | k + 1, h => congrArg Nat.succ (finUpto_length n k (Nat.le_of_succ_le h))

theorem finList_length (n : Nat) : (finList n).length = n :=
  finUpto_length n n (Nat.le_refl n)

theorem mem_finUpto (n : Nat) :
    ∀ (k : Nat) (h : k ≤ n) (i : Fin n), i.val < k → i ∈ finUpto n k h
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, h, i, hi =>
    match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | .inl hEq =>
      Eq.subst (motive := fun j => j ∈ finUpto n (k + 1) h)
        (fin_eq_of_val (i := i) (j := (⟨k, h⟩ : Fin n)) hEq).symm
        (List.Mem.head (finUpto n k (Nat.le_of_succ_le h)))
    | .inr hLt => List.Mem.tail _ (mem_finUpto n k (Nat.le_of_succ_le h) i hLt)

theorem mem_finList {n : Nat} (i : Fin n) : i ∈ finList n :=
  mem_finUpto n n (Nat.le_refl n) i i.isLt

theorem val_lt_of_mem_finUpto (n : Nat) :
    ∀ (k : Nat) (h : k ≤ n) (i : Fin n), i ∈ finUpto n k h → i.val < k
  | 0, _, _, hm => False.elim (Becoming.ListTests.not_mem_nil hm)
  | k + 1, h, i, hm =>
    match Becoming.mem_cons_cases (a := (⟨k, h⟩ : Fin n))
        (q := finUpto n k (Nat.le_of_succ_le h)) hm with
    | .inl hEq =>
      Eq.subst (motive := fun j : Fin n => j.val < k + 1) hEq.symm (Nat.lt_succ_self k)
    | .inr hIn => Nat.lt_succ_of_lt (val_lt_of_mem_finUpto n k (Nat.le_of_succ_le h) i hIn)

theorem distinct_finUpto (n : Nat) : ∀ (k : Nat) (h : k ≤ n), Becoming.Distinct (finUpto n k h)
  | 0, _ => trivial
  | k + 1, h =>
    show ¬ (⟨k, h⟩ : Fin n) ∈ finUpto n k (Nat.le_of_succ_le h) ∧
        Becoming.Distinct (finUpto n k (Nat.le_of_succ_le h)) from
    ⟨fun hm => Nat.lt_irrefl k
        (val_lt_of_mem_finUpto n k (Nat.le_of_succ_le h) ⟨k, h⟩ hm),
     distinct_finUpto n k (Nat.le_of_succ_le h)⟩

/-- The position list has no repetition (the `List.finRange` fact the counting needs). -/
theorem distinct_finList (n : Nat) : Becoming.Distinct (finList n) :=
  distinct_finUpto n n (Nat.le_refl n)

/-- Positions where two words agree. -/
def overlapCount {n : Nat} (x y : Word n) : Nat :=
  countWhere (finList n) (fun i => beqB (x i) (y i))

/-- Positions where two words differ. -/
def hammingDist {n : Nat} (x y : Word n) : Nat :=
  countWhere (finList n) (fun i => !beqB (x i) (y i))

/-! ### Counting laws -/

theorem countWhere_not_add {α : Type} (p : α → Bool) :
    ∀ l : List α, countWhere l (fun x => !p x) + countWhere l p = l.length
  | [] => rfl
  | a :: l => by
    have ih := countWhere_not_add p l
    show countWhere l (fun x => !p x) + bit (!p a) + (countWhere l p + bit (p a)) = l.length + 1
    cases p a with
    | true =>
      show countWhere l (fun x => !p x) + 0 + (countWhere l p + 1) = l.length + 1
      rw [Nat.add_zero, ← Nat.add_assoc, ih]
    | false =>
      exact (congrArg ((countWhere l (fun x => !p x) + 1) + ·) (Nat.add_zero (countWhere l p))).trans
        ((Nat.add_right_comm (countWhere l (fun x => !p x)) 1 (countWhere l p)).trans
          (congrArg (· + 1) ih))

theorem countWhere_eq_zero {α : Type} {p : α → Bool} (h : ∀ a, p a = false) :
    ∀ l : List α, countWhere l p = 0
  | [] => rfl
  | a :: l => show countWhere l p + bit (p a) = 0 from
      Becoming.Naturals.add_congr (countWhere_eq_zero h l) (congrArg bit (h a))

theorem countWhere_eq_length {α : Type} {p : α → Bool} (h : ∀ a, p a = true) :
    ∀ l : List α, countWhere l p = l.length
  | [] => rfl
  | a :: l => show countWhere l p + bit (p a) = l.length + 1 from
      Becoming.Naturals.add_congr (countWhere_eq_length h l) (congrArg bit (h a))

theorem countWhere_congr {α : Type} {p q : α → Bool} (h : ∀ a, p a = q a) :
    ∀ l : List α, countWhere l p = countWhere l q
  | [] => rfl
  | a :: l => show countWhere l p + bit (p a) = countWhere l q + bit (q a) from
      Becoming.Naturals.add_congr (countWhere_congr h l) (congrArg bit (h a))

theorem countWhere_le_add {α : Type} {r p q : α → Bool}
    (h : ∀ a, bit (r a) ≤ bit (p a) + bit (q a)) :
    ∀ l : List α, countWhere l r ≤ countWhere l p + countWhere l q
  | [] => Nat.zero_le _
  | a :: l =>
    show countWhere l r + bit (r a) ≤
        (countWhere l p + bit (p a)) + (countWhere l q + bit (q a)) from
    Nat.le_trans (Nat.add_le_add (countWhere_le_add h l) (h a))
      (Nat.le_of_eq (Nat.add_add_add_comm _ _ _ _))

theorem countWhere_eq_pick_length {α : Type} (p : α → Bool) :
    ∀ l : List α, countWhere l p = (pick l p).length
  | [] => rfl
  | a :: l => by
    have ih := countWhere_eq_pick_length p l
    show countWhere l p + bit (p a) = (cond (p a) (a :: pick l p) (pick l p)).length
    cases p a with
    | true =>
      show countWhere l p + 1 = (pick l p).length + 1
      rw [ih]
    | false => exact ih

theorem mem_cond_cases {α : Type} {x a : α} {s : List α} :
    ∀ {b : Bool}, x ∈ cond b (a :: s) s → (b = true ∧ x = a) ∨ x ∈ s
  | true, hm => match Becoming.mem_cons_cases (a := a) (q := s) hm with
    | .inl hx => .inl ⟨rfl, hx⟩
    | .inr hIn => .inr hIn
  | false, hm => .inr hm

theorem mem_pick {α : Type} {p : α → Bool} {x : α} :
    ∀ {l : List α}, x ∈ pick l p → x ∈ l ∧ p x = true
  | [], hm => False.elim (Becoming.ListTests.not_mem_nil hm)
  | a :: l, hm =>
    match mem_cond_cases (a := a) (s := pick l p) (b := p a) hm with
    | .inl ⟨hpa, hx⟩ =>
      ⟨Eq.subst (motive := fun y => y ∈ a :: l) hx.symm (List.Mem.head l),
       Eq.subst (motive := fun y => p y = true) hx.symm hpa⟩
    | .inr hIn => match mem_pick hIn with
      | ⟨hl, hp⟩ => ⟨List.Mem.tail a hl, hp⟩

theorem distinct_pick {α : Type} (p : α → Bool) :
    ∀ {l : List α}, Becoming.Distinct l → Becoming.Distinct (pick l p)
  | [], _ => trivial
  | a :: l, ⟨fresh, rest⟩ => by
    show Becoming.Distinct (cond (p a) (a :: pick l p) (pick l p))
    cases p a with
    | true =>
      exact (show ¬ a ∈ pick l p ∧ Becoming.Distinct (pick l p) from
        ⟨fun hm => fresh (mem_pick hm).1, distinct_pick p rest⟩)
    | false => exact distinct_pick p rest

/-- **Counting into a target list.** On a list without repetition, the members passing a test,
each found in `ys`, are no more than `ys` is long (through `Becoming.length_le_of_matched`). -/
theorem countWhere_le_of_distinct {α : Type} {p : α → Bool} {l ys : List α}
    (hDist : Becoming.Distinct l) (hIn : ∀ a, a ∈ l → p a = true → a ∈ ys) :
    countWhere l p ≤ ys.length :=
  Nat.le_trans (Nat.le_of_eq (countWhere_eq_pick_length p l))
    (Becoming.length_le_of_matched (S := fun a b => a = b) (distinct_pick p hDist)
      (fun a ha => ⟨a, hIn a (mem_pick ha).1 (mem_pick ha).2, rfl⟩)
      (fun _ _ _ _ _ h1 h2 => h1.trans h2.symm))

/-! ### Pointwise tables -/

theorem bit_triangle : ∀ a b c : Bool,
    bit (!beqB a c) ≤ bit (!beqB a b) + bit (!beqB b c)
  | true, true, true => by decide
  | true, true, false => by decide
  | true, false, true => by decide
  | true, false, false => by decide
  | false, true, true => by decide
  | false, true, false => by decide
  | false, false, true => by decide
  | false, false, false => by decide

theorem bit_overlap_upper : ∀ r a b : Bool,
    bit (beqB r b) ≤ bit (beqB r a) + bit (!beqB a b)
  | true, true, true => by decide
  | true, true, false => by decide
  | true, false, true => by decide
  | true, false, false => by decide
  | false, true, true => by decide
  | false, true, false => by decide
  | false, false, true => by decide
  | false, false, false => by decide

theorem bit_overlap_lower : ∀ r a b : Bool,
    bit (beqB r a) ≤ bit (beqB r b) + bit (!beqB a b)
  | true, true, true => by decide
  | true, true, false => by decide
  | true, false, true => by decide
  | true, false, false => by decide
  | false, true, true => by decide
  | false, true, false => by decide
  | false, false, true => by decide
  | false, false, false => by decide

/-! ### Overlap and distance -/

/-- Disagreements and agreements partition the `n` positions. -/
theorem hammingDist_add_overlapCount {n : Nat} (x y : Word n) :
    hammingDist x y + overlapCount x y = n :=
  (countWhere_not_add (fun i => beqB (x i) (y i)) (finList n)).trans (finList_length n)

theorem hammingDist_self {n : Nat} (x : Word n) : hammingDist x x = 0 :=
  countWhere_eq_zero (p := fun i => !beqB (x i) (x i)) (fun _ => not_beqB_false rfl) (finList n)

theorem hammingDist_symm {n : Nat} (x y : Word n) : hammingDist x y = hammingDist y x :=
  countWhere_congr (p := fun i => !beqB (x i) (y i)) (q := fun i => !beqB (y i) (x i))
    (fun i => congrArg not (beqB_comm (x i) (y i))) (finList n)

theorem hammingDist_triangle {n : Nat} (x y z : Word n) :
    hammingDist x z ≤ hammingDist x y + hammingDist y z :=
  countWhere_le_add (r := fun i => !beqB (x i) (z i)) (p := fun i => !beqB (x i) (y i))
    (q := fun i => !beqB (y i) (z i))
    (fun i => bit_triangle (x i) (y i) (z i)) (finList n)

/-- Moving from `x` to `x'` raises the overlap with `ref` by at most their distance. -/
theorem overlapCount_step_upper {n : Nat} (ref x x' : Word n) :
    overlapCount ref x' ≤ overlapCount ref x + hammingDist x x' :=
  countWhere_le_add (r := fun i => beqB (ref i) (x' i)) (p := fun i => beqB (ref i) (x i))
    (q := fun i => !beqB (x i) (x' i))
    (fun i => bit_overlap_upper (ref i) (x i) (x' i)) (finList n)

/-- Moving from `x` to `x'` lowers the overlap with `ref` by at most their distance. -/
theorem overlapCount_step_lower {n : Nat} (ref x x' : Word n) :
    overlapCount ref x ≤ overlapCount ref x' + hammingDist x x' :=
  countWhere_le_add (r := fun i => beqB (ref i) (x i)) (p := fun i => beqB (ref i) (x' i))
    (q := fun i => !beqB (x i) (x' i))
    (fun i => bit_overlap_lower (ref i) (x i) (x' i)) (finList n)

/-! ## 2. Overlap-gap systems, paths, and the discrete intermediate value -/

/-- Which words are valid solutions of which problem inputs. -/
structure OGPSystem (Inst : Type) (n : Nat) where
  valid : Inst → Word n → Prop

/-- A path of `T + 1` problem inputs, step `0` to step `T`. -/
structure InterpolationPath (Inst : Type) (T : Nat) where
  step : Fin (T + 1) → Inst

/-- Step `t` of `{0, …, T}`, held at `T` past the end (`clampFin_of_le`: exact for `t ≤ T`). -/
def clampFin (T t : Nat) : Fin (T + 1) :=
  match Nat.decLe t T with
  | .isTrue h => ⟨t, Nat.lt_succ_of_le h⟩
  | .isFalse _ => ⟨T, Nat.lt_succ_self T⟩

theorem clampFin_of_le {T t : Nat} (h : t ≤ T) : clampFin T t = ⟨t, Nat.lt_succ_of_le h⟩ := by
  unfold clampFin
  cases hd : Nat.decLe t T with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

/-- **Overlap gap.** Along the whole path, every valid solution's overlap with `ref` is at most `lo`
or at least `hi`: the band strictly between holds no valid solution. -/
def HasOverlapGap {Inst : Type} {n T : Nat} (sys : OGPSystem Inst n)
    (I : InterpolationPath Inst T) (ref : Word n) (lo hi : Nat) : Prop :=
  ∀ t : Fin (T + 1), ∀ w : Word n, sys.valid (I.step t) w →
    overlapCount ref w ≤ lo ∨ hi ≤ overlapCount ref w

/-- **Step stability.** The solver's output moves by at most `δ` bits between consecutive steps. -/
def IsStepStable {Inst : Type} {n T : Nat} (I : InterpolationPath Inst T)
    (A : Inst → Word n) (δ : Nat) : Prop :=
  ∀ t : Nat, t < T →
    hammingDist (A (I.step (clampFin T t))) (A (I.step (clampFin T (t + 1)))) ≤ δ

/-- A sequence that starts at or above `hi` and drops at most `δ` per step, with `lo + δ < hi`,
has by every step either visited the open band `(lo, hi)` or stayed at or above `hi`. -/
theorem band_or_high (f : Nat → Nat) (T δ lo hi : Nat)
    (hBand : lo + δ < hi) (hStart : hi ≤ f 0)
    (hStep : ∀ t, t < T → f t ≤ f (t + 1) + δ) :
    ∀ t, t ≤ T → (∃ s, s ≤ t ∧ lo < f s ∧ f s < hi) ∨ hi ≤ f t
  | 0, _ => .inr hStart
  | t + 1, hle =>
    match band_or_high f T δ lo hi hBand hStart hStep t (Nat.le_of_succ_le hle) with
    | .inl ⟨s, hs, hlo, hhi⟩ => .inl ⟨s, Nat.le_succ_of_le hs, hlo, hhi⟩
    | .inr hHi =>
      have hlt : lo + δ < f (t + 1) + δ :=
        Nat.lt_of_lt_of_le hBand (Nat.le_trans hHi (hStep t (Nat.lt_of_succ_le hle)))
      have hLo : lo < f (t + 1) :=
        Becoming.le_of_add_le_add_right δ
          (Nat.le_trans (Nat.le_of_eq (Nat.add_right_comm lo 1 δ)) (Nat.succ_le_of_lt hlt))
      match Nat.lt_or_ge (f (t + 1)) hi with
      | .inl hHi' => .inl ⟨t + 1, Nat.le_refl _, hLo, hHi'⟩
      | .inr hge => .inr hge

/-- **Discrete intermediate value.** Start at or above `hi`, end at or below `lo`, drop at most `δ`
per step with `lo + δ < hi`: some step lands strictly inside `(lo, hi)`. -/
theorem discrete_iv_hits_band (f : Nat → Nat) (T δ lo hi : Nat)
    (hBand : lo + δ < hi) (hStart : hi ≤ f 0) (hEnd : f T ≤ lo)
    (hStep : ∀ t, t < T → f t ≤ f (t + 1) + δ) :
    ∃ s, s ≤ T ∧ lo < f s ∧ f s < hi :=
  match band_or_high f T δ lo hi hBand hStart hStep T (Nat.le_refl T) with
  | .inl found => found
  | .inr hHi => False.elim (Nat.lt_irrefl lo
      (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right lo δ) hBand)
        (Nat.le_trans hHi hEnd)))

/-- The solver's overlap with `ref` at step `t` of the path. -/
def overlapTrace {Inst : Type} {n T : Nat} (I : InterpolationPath Inst T)
    (A : Inst → Word n) (ref : Word n) (t : Nat) : Nat :=
  overlapCount ref (A (I.step (clampFin T t)))

/-- **Stable solvers fall into the gap.** A step-stable solver (at most `δ` bits per step) whose
output starts with overlap at least `hi` and ends with overlap at most `lo`, on a path with an
overlap gap `(lo, hi)` wider than `δ`, outputs an invalid word at some step. -/
theorem stable_evolution_hits_overlap_gap {Inst : Type} {n T : Nat}
    (sys : OGPSystem Inst n) (I : InterpolationPath Inst T) (ref : Word n)
    (A : Inst → Word n) {δ lo hi : Nat}
    (hGap : HasOverlapGap sys I ref lo hi)
    (hStable : IsStepStable I A δ)
    (hBand : lo + δ < hi)
    (hStart : hi ≤ overlapCount ref (A (I.step ⟨0, Nat.zero_lt_succ T⟩)))
    (hEnd : overlapCount ref (A (I.step ⟨T, Nat.lt_succ_self T⟩)) ≤ lo) :
    ∃ t : Fin (T + 1), ¬ sys.valid (I.step t) (A (I.step t)) :=
  have hStart' : hi ≤ overlapTrace I A ref 0 :=
    Nat.le_trans hStart (Nat.le_of_eq
      (congrArg (fun j => overlapCount ref (A (I.step j)))
        (clampFin_of_le (Nat.zero_le T))).symm)
  have hEnd' : overlapTrace I A ref T ≤ lo :=
    Nat.le_trans (Nat.le_of_eq
      (congrArg (fun j => overlapCount ref (A (I.step j)))
        (clampFin_of_le (Nat.le_refl T)))) hEnd
  have hStep' : ∀ t, t < T → overlapTrace I A ref t ≤ overlapTrace I A ref (t + 1) + δ :=
    fun t ht => Nat.le_trans
      (overlapCount_step_lower ref (A (I.step (clampFin T t))) (A (I.step (clampFin T (t + 1)))))
      (Nat.add_le_add_left (hStable t ht) _)
  match discrete_iv_hits_band (overlapTrace I A ref) T δ lo hi hBand hStart' hEnd' hStep' with
  | ⟨s, _, hlo, hhi⟩ =>
    ⟨clampFin T s, fun hValid =>
      match hGap (clampFin T s) (A (I.step (clampFin T s))) hValid with
      | .inl hle => Nat.lt_irrefl lo (Nat.lt_of_lt_of_le hlo hle)
      | .inr hge => Nat.lt_irrefl hi (Nat.lt_of_le_of_lt hge hhi)⟩

/-! ## 3. Light-cone locality gives step stability -/

/-- Two words agree off the listed positions. -/
def StepAgreeOutside {n : Nat} (x y : Word n) (affected : List (Fin n)) : Prop :=
  ∀ i : Fin n, i ∉ affected → x i = y i

/-- Membership of a position in a list of positions is decided (through `Nat.decEq` on values). -/
theorem mem_or_not_mem_fin {n : Nat} (i : Fin n) : ∀ l : List (Fin n), i ∈ l ∨ ¬ i ∈ l
  | [] => .inr (fun hm => nomatch hm)
  | j :: l =>
    match Nat.decEq i.val j.val with
    | .isTrue hv =>
      .inl (Eq.subst (motive := fun k => i ∈ k :: l) (fin_eq_of_val hv) (List.Mem.head l))
    | .isFalse hne =>
      match mem_or_not_mem_fin i l with
      | .inl hm => .inl (List.Mem.tail j hm)
      | .inr hn => .inr (fun hm => match Becoming.mem_cons_cases hm with
        | .inl he => hne (congrArg Fin.val he)
        | .inr hm' => hn hm')

/-- Words agreeing off a list of positions differ in at most that many positions. -/
theorem hammingDist_le_of_agree_outside {n : Nat} {x y : Word n} {affected : List (Fin n)}
    (hAgree : StepAgreeOutside x y affected) : hammingDist x y ≤ affected.length :=
  countWhere_le_of_distinct (p := fun i => !beqB (x i) (y i)) (ys := affected)
    (distinct_finList n)
    (fun i _ hp => match mem_or_not_mem_fin i affected with
      | .inl hm => hm
      | .inr hn => nomatch (not_beqB_false (hAgree i hn)).symm.trans hp)

/-- **A bounded light-cone solver along a path.** At each step the solver's output changes only on
a listed set of positions (the light cone of the local change to the input) of size at most `δ`. -/
structure BoundedLightConeAlg {Inst : Type} {n T : Nat}
    (I : InterpolationPath Inst T) (A : Inst → Word n) (δ : Nat) where
  affected : Nat → List (Fin n)
  coneBound : ∀ t, t < T → (affected t).length ≤ δ
  agreeOutside : ∀ t, t < T →
    StepAgreeOutside (A (I.step (clampFin T t))) (A (I.step (clampFin T (t + 1)))) (affected t)

theorem bounded_lightcone_implies_step_stable {Inst : Type} {n T δ : Nat}
    {I : InterpolationPath Inst T} {A : Inst → Word n}
    (L : BoundedLightConeAlg I A δ) : IsStepStable I A δ :=
  fun t ht => Nat.le_trans (hammingDist_le_of_agree_outside (L.agreeOutside t ht))
    (L.coneBound t ht)

/-- **Bounded light-cone solvers fail on overlap-gapped paths.** -/
theorem bounded_lightcone_fails_ogp {Inst : Type} {n T δ lo hi : Nat}
    (sys : OGPSystem Inst n) (I : InterpolationPath Inst T) (ref : Word n)
    (A : Inst → Word n) (L : BoundedLightConeAlg I A δ)
    (hGap : HasOverlapGap sys I ref lo hi) (hBand : lo + δ < hi)
    (hStart : hi ≤ overlapCount ref (A (I.step ⟨0, Nat.zero_lt_succ T⟩)))
    (hEnd : overlapCount ref (A (I.step ⟨T, Nat.lt_succ_self T⟩)) ≤ lo) :
    ∃ t : Fin (T + 1), ¬ sys.valid (I.step t) (A (I.step t)) :=
  stable_evolution_hits_overlap_gap sys I ref A hGap
    (bounded_lightcone_implies_step_stable L) hBand hStart hEnd

/-! ## 4. The two-island witness -/

def allFalseWord (n : Nat) : Word n := fun _ => false

def allTrueWord (n : Nat) : Word n := fun _ => true

/-- Only the all-true and the all-false words are valid, at every input. -/
def dualIslandValid (Inst : Type) (n : Nat) : OGPSystem Inst n where
  valid := fun _ w => (∀ i, w i = true) ∨ (∀ i, w i = false)

theorem overlapCount_allTrue_allFalse (n : Nat) :
    overlapCount (allTrueWord n) (allFalseWord n) = 0 :=
  countWhere_eq_zero (p := fun i => beqB (allTrueWord n i) (allFalseWord n i))
    (fun _ => rfl) (finList n)

theorem overlapCount_allTrue_allTrue (n : Nat) :
    overlapCount (allTrueWord n) (allTrueWord n) = n :=
  (countWhere_eq_length (p := fun i => beqB (allTrueWord n i) (allTrueWord n i))
    (fun _ => rfl) (finList n)).trans (finList_length n)

/-- The two islands sit at overlap `n` and `0` with the all-true word: the gap is `(0, n)`. -/
theorem dualIsland_has_overlap_gap {Inst : Type} {n T : Nat} (I : InterpolationPath Inst T) :
    HasOverlapGap (dualIslandValid Inst n) I (allTrueWord n) 0 n :=
  fun _ w (hv : (∀ i, w i = true) ∨ (∀ i, w i = false)) => match hv with
    | .inl hT => .inr (Nat.le_of_eq
        ((countWhere_eq_length (p := fun i => beqB true (w i))
          (fun i => congrArg (beqB true) (hT i)) (finList n)).trans (finList_length n)).symm)
    | .inr hF => .inl (Nat.le_of_eq
        (countWhere_eq_zero (p := fun i => beqB true (w i))
          (fun i => congrArg (beqB true) (hF i)) (finList n)))

/-- **The two-island trap.** A solver moving at most `δ < n` bits per step, starting on the
all-true word and ending on the all-false word, is invalid at some step of any path. -/
theorem dualIsland_traps_stable_solver {Inst : Type} {n T δ : Nat}
    (I : InterpolationPath Inst T) (A : Inst → Word n)
    (hδ : δ < n) (hStable : IsStepStable I A δ)
    (hA0 : A (I.step ⟨0, Nat.zero_lt_succ T⟩) = allTrueWord n)
    (hAT : A (I.step ⟨T, Nat.lt_succ_self T⟩) = allFalseWord n) :
    ∃ t : Fin (T + 1), ¬ (dualIslandValid Inst n).valid (I.step t) (A (I.step t)) :=
  stable_evolution_hits_overlap_gap (dualIslandValid Inst n) I (allTrueWord n) A
    (dualIsland_has_overlap_gap (n := n) I) hStable
    (Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.zero_add δ)) hδ)
    (Eq.subst (motive := fun w => n ≤ overlapCount (allTrueWord n) w) hA0.symm
      (Nat.le_of_eq (overlapCount_allTrue_allTrue n).symm))
    (Eq.subst (motive := fun w => overlapCount (allTrueWord n) w ≤ 0) hAT.symm
      (Nat.le_of_eq (overlapCount_allTrue_allFalse n)))

end OverlapGapGluing
