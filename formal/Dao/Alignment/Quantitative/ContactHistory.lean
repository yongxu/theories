/- STATUS 2026-12-21: NARROWED to a minimal worked example.
What is proved: a per-cell leaky integrator with r in [0.32, 0.34], threshold in
[1.07, 1.10] and drain in [0, 1/8] is soundly abstracted by a 3-band x output machine
(`localStep`, `tracksStep`, `allRuns`). On that machine 010 learns (`learns`), the first
success matters (`firstContactMatters`), one fair stream misses forever (`allMiss`) and
10010 relearns after reversal (`relearns`).
Mathematical kernel: interval arithmetic on a narrow, hand-chosen parameter window that
makes the script 010 work. There is no noise and no trade-off or convergence law.
Reusable: the technique of proving a real-valued update sound for a finite abstraction.
Do not cite this as a general result on eligibility traces or plasticity. The rebuilt
question is tracked in docs/design/REDISCOVERING-CONCEPTS.zh.md#change.
-/
import Dao.Alignment.Theory.TrayLearning
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Can identical workers acquire different responses to the same failure?

**Main theorem.** `learns`: After the opening sequence of contacts and outcomes, every finite continuation maintains perfect service for the fixed wiring.

Only physical contact supplies an input to a cell. The later broadcast carries
one Boolean outcome, with no tray, job, turn number, or address. A contact
leaves a decaying level even on success. Switching dissipates part of it.

The small discrete machine below is an observer's quotient proved sound for
every finite run, including independently varying parameters at every cell
and every event. No age, hit flag, or refractory bit enters the real update.
-/

namespace Dao.Alignment.Quantitative.ContactHistory

open Dao.Alignment.Theory.TrayLearning
noncomputable section

/-- Fractions retained across two successive contacts (or ticks without
contact), threshold in input units, fraction left after a switch. -/
structure Setting where
  r : ℝ
  threshold : ℝ
  left : ℝ
  decay : 32/100 ≤ r ∧ r ≤ 34/100
  gate : 107/100 ≤ threshold ∧ threshold ≤ 110/100
  drain : 0 ≤ left ∧ left ≤ 1/8

structure Cell where
  out : Bool
  level : ℝ

def touch (d : Setting) (s : Cell) (used : Bool) : Cell :=
  ⟨s.out, d.r * s.level + if used then 1 else 0⟩

/-- The same failure is delivered to every cell after the tool was used. -/
def settle (d : Setting) (s : Cell) (ok : Bool) : Cell :=
  if ok then s else if d.threshold ≤ s.level then ⟨!s.out, d.left * s.level⟩ else s

inductive Age where | cold | warm | hot
  deriving DecidableEq

open Age

structure Mark where
  out : Bool
  age : Age

def inside (z : ℝ) : Age → Prop
  | cold => 0 ≤ z ∧ z ≤ 1/5
  | warm => 32/100 ≤ z ∧ z ≤ 544/1000
  | hot => 1 ≤ z ∧ z ≤ 8/5

def Fits (s : Cell) (m : Mark) : Prop := s.out = m.out ∧ inside s.level m.age

def next (m : Mark) (used ok : Bool) : Mark :=
  if used then
    if ok || m.age == cold then ⟨m.out, hot⟩ else ⟨!m.out, cold⟩
  else ⟨m.out, if m.age == hot then warm else cold⟩

private theorem scaled (d : Setting) {z : ℝ} {a : Age} (h : inside z a) :
    0 ≤ d.r * z ∧ d.r * z ≤ 544/1000 := by
  have hz : 0 ≤ z ∧ z ≤ 8/5 := by
    cases a <;> simp only [inside] at h <;> constructor <;> linarith [h.1, h.2]
  exact ⟨mul_nonneg (by linarith [d.decay.1]) hz.1,
    le_trans (mul_le_mul d.decay.2 hz.2 hz.1 (by norm_num)) (by norm_num)⟩

private theorem below (d : Setting) {z : ℝ} (h : inside z cold) :
    d.r * z + 1 < d.threshold := by
  have e := mul_le_mul d.decay.2 h.2 h.1 (by norm_num)
  linarith [d.gate.1]

private theorem above (d : Setting) {z : ℝ} (h : 32/100 ≤ z) :
    d.threshold ≤ d.r * z + 1 := by
  have e := mul_le_mul d.decay.1 h (by norm_num) (by linarith [d.decay.1])
  linarith [d.gate.2]

/-- The real level alone discriminates repeated use. An unused channel
cannot switch, including one that was just used on the preceding tick. -/
theorem localStep (d : Setting) {s : Cell} {m : Mark} (h : Fits s m) (used ok : Bool) :
    Fits (settle d (touch d s used) ok) (next m used ok) := by
  obtain ⟨o,z⟩ := s
  obtain ⟨u,a⟩ := m
  obtain ⟨rfl, h⟩ := h
  change inside z a at h
  have hb := scaled d h
  have low : d.r * z < d.threshold := by linarith [hb.2, d.gate.1]
  have hit : inside (d.r*z+1) hot := by
    simp only [inside]; constructor <;> linarith [hb.1, hb.2]
  have spent : inside (d.left*(d.r*z+1)) cold :=
    ⟨mul_nonneg d.drain.1 (by linarith [hb.1]),
      le_trans (mul_le_mul d.drain.2 hit.2 (by linarith [hb.1]) (by norm_num)) (by norm_num)⟩
  cases used
  · have idle : inside (d.r*z) (if a = hot then warm else cold) := by
      cases a with
      | cold =>
        have e := mul_le_mul d.decay.2 h.2 h.1 (by norm_num)
        exact ⟨hb.1, by linarith⟩
      | warm =>
        have ez : 0 ≤ z := by linarith [show 32/100 ≤ z from h.1]
        have e := mul_le_mul d.decay.2 h.2 ez (by norm_num)
        exact ⟨hb.1, by linarith⟩
      | hot =>
        have e := mul_le_mul d.decay.1 h.1 (by norm_num) (by linarith [d.decay.1])
        exact ⟨by linarith, hb.2⟩
    cases ok <;> simpa [Fits, settle, touch, next, not_le.mpr low] using idle
  · cases a with
    | cold =>
      cases ok <;> simpa [Fits, settle, touch, next, not_le.mpr (below d h)] using hit
    | warm =>
      have e := above d h.1
      cases ok
      · simpa [Fits, settle, touch, next, e] using spent
      · simpa [Fits, settle, touch, next] using hit
    | hot =>
      have e := above d (show 32/100 ≤ z by linarith [show 1 ≤ z from h.1])
      cases ok
      · simpa [Fits, settle, touch, next, e] using spent
      · simpa [Fits, settle, touch, next] using hit

/-! ## Closing the loop on the original two jobs -/

/-- Pair of two-entry lookup tables (sender and receiver), inlined locally so
`ContactHistory` does not depend on quarantined `HiddenWiring`. -/
abbrev Tables := (Bool → Bool) × (Bool → Bool)

namespace H
def tool (w : Bool) (p : Tables) (x : Bool) : Bool := p.2 (p.1 x ^^ w)
def Perfect (w : Bool) (p : Tables) : Prop := ∀ x, tool w p x = x
def OneEach (p q : Tables) : Prop :=
  (∃ x, q.1 x = p.1 x) ∧ ∃ y, q.2 y = p.2 y
end H

/-- First coordinate selects a worker (false for sender), second its local port. -/
abbrev Bank (α : Type) := Bool → Bool → α

def table {α : Type} (read : α → Bool) (s : Bank α) : Tables :=
  (fun i => read (s false i), fun i => read (s true i))

def usedAt (w x : Bool) (p : Tables) (worker : Bool) : Bool :=
  if worker then p.1 x ^^ w else x

def realStep (d : Bank Setting) (w : Bool) (s : Bank Cell) (x : Bool) : Bank Cell :=
  let p := table Cell.out s
  let charged := fun a i => touch (d a i) (s a i) (i == usedAt w x p a)
  let ok := H.tool w p x == x
  fun a i => settle (d a i) (charged a i) ok

def finiteStep (w : Bool) (m : Bank Mark) (x : Bool) : Bank Mark :=
  let p := table Mark.out m
  fun a i => next (m a i) (i == usedAt w x p a) (H.tool w p x == x)

def Tracks (s : Bank Cell) (m : Bank Mark) := ∀ a i, Fits (s a i) (m a i)

variable {s : Bank Cell} {m : Bank Mark}

theorem sameTable (h : Tracks s m) : table Cell.out s = table Mark.out m :=
  Prod.ext (funext fun i => (h false i).1) (funext fun i => (h true i).1)

theorem tracksStep (d : Bank Setting) (w x : Bool) (h : Tracks s m) :
    Tracks (realStep d w s x) (finiteStep w m x) := by
  unfold realStep finiteStep
  rw [sameTable h]
  exact fun a i => localStep (d a i) (h a i) _ _

/-- At most one cell in each worker can change its output. -/
theorem budget (d : Bank Setting) (w x : Bool) (h : Tracks s m) :
    H.OneEach (table Cell.out s) (table Cell.out (realStep d w s x)) := by
  rw [sameTable h, sameTable (tracksStep d w x h)]
  have keeps (a i : Bool) (off : i ≠ usedAt w x (table Mark.out m) a) :
      (finiteStep w m x a i).out = (m a i).out := by
    simp [finiteStep, next, off]
  have idle (a : Bool) := keeps a (!(usedAt w x (table Mark.out m) a)) (by simp)
  exact ⟨⟨_, idle false⟩, ⟨_, idle true⟩⟩

abbrev Schedule := ℕ → Bank Setting

def run (d : Schedule) (w : Bool) : ℕ → Bank Cell → List Bool → Bank Cell
  | _, s, [] => s
  | t, s, x :: xs => run d w (t+1) (realStep (d t) w s x) xs

theorem allRuns (d : Schedule) (w : Bool) (t : ℕ) (xs : List Bool) (h : Tracks s m) :
    Tracks (run d w t s xs) (xs.foldl (finiteStep w) m) := by
  induction xs generalizing t s m with
  | nil => exact h
  | cons x xs ih => exact ih (t+1) (tracksStep (d t) w x h)

def start : Bank Cell := fun _ _ => ⟨false, 0⟩
def empty : Bank Mark := fun _ _ => ⟨false, cold⟩

theorem initial : Tracks start empty :=
  fun _ _ => ⟨rfl, le_refl _, by norm_num [start]⟩

private theorem stays (w : Bool) (xs : List Bool)
    (h : H.Perfect w (table Mark.out m)) :
    H.Perfect w (table Mark.out (xs.foldl (finiteStep w) m)) := by
  induction xs generalizing m with
  | nil => exact h
  | cons x xs ih =>
    have e (a i : Bool) : (finiteStep w m x a i).out = (m a i).out := by
      unfold finiteStep
      simp only [h x, beq_self_eq_true]
      unfold next
      split <;> simp
    have eq : table Mark.out (finiteStep w m x) = table Mark.out m :=
      Prod.ext (funext (e false)) (funext (e true))
    exact ih (eq.symm ▸ h)

/-- Starting in exact symmetry, even a hidden fixed interchange of the trays
is harmless on this opening. No one receives w, the time index or a target. -/
theorem learns (d : Schedule) (w : Bool) (xs : List Bool) :
    H.Perfect w (table Cell.out (run d w 0 start (false :: true :: false :: xs))) := by
  rw [sameTable (allRuns d w 0 _ initial)]
  simp only [List.foldl_cons]
  apply stays
  intro x
  cases w <;> cases x <;> rfl

/-- Under the earlier immediate-update rule, equally ready blank partners
never reach a perfect table, on this opening or any other. -/
theorem oldObstruction (a : Bool) (xs : List Bool) :
    ¬ Perfect false (xs.foldl (step false) (blank a a)) := by
  intro h
  have he := ((perfectIffOpening a a xs).mp h).1
  cases a <;> contradiction

/-- The two failures in 010 make different people switch. Replacing the
first success by inactivity (cold start at 10) leaves both tables constant. -/
theorem firstContactMatters (d : Schedule) (w : Bool) :
    table Cell.out (run d w 0 start [false]) = table Cell.out start ∧
    table Cell.out (run d w 0 start [false,true]) = ((fun _ => false), (fun i => i == w)) ∧
    table Cell.out (run d w 1 start [true,false]) = table Cell.out start ∧
    table Cell.out (run d w 0 start [false,true,false]) = (Bool.not, (fun i => i == w)) := by
  rw [sameTable (allRuns d w 0 [false] initial), sameTable (allRuns d w 0 [false,true] initial),
      sameTable (allRuns d w 1 [true,false] initial),
      sameTable (allRuns d w 0 [false,true,false] initial)]
  cases w <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Prod.ext <;> funext i <;> cases i <;> rfl

/-- The parameters can be chosen once and identically everywhere. -/
def uniform : Schedule :=
  fun _ _ _ => ⟨1/3, 11/10, 1/8, by norm_num, by norm_num, by norm_num⟩

/-- A success cannot switch a contact. It can still change its level. -/
theorem successKeeps (d : Bank Setting) (w x : Bool) (s : Bank Cell)
    (ok : H.tool w (table Cell.out s) x = x) :
    table Cell.out (realStep d w s x) = table Cell.out s := by
  have same (a i : Bool) : (realStep d w s x a i).out = (s a i).out := by
    unfold realStep
    simp only [ok, beq_self_eq_true]
    rfl
  exact Prod.ext (funext (same false)) (funext (same true))

/-! ## A fair stream with no successes -/

def block := [true, true, false, false, true, true, false, false]

def badStream : ℕ → List Bool
  | 0 => []
  | n+1 => block ++ badStream n

def misses (d : Schedule) : ℕ → Bank Cell → List Bool → Prop
  | _, _, [] => True
  | t, s, x :: xs => H.tool false (table Cell.out s) x ≠ x ∧
      misses d (t+1) (realStep (d t) false s x) xs

private def wrong : Bank Mark → List Bool → Prop
  | _, [] => True
  | m, x :: xs => H.tool false (table Mark.out m) x ≠ x ∧ wrong (finiteStep false m x) xs

private theorem wrongAppend (xs ys : List Bool) (h : wrong m xs)
    (tail : wrong (xs.foldl (finiteStep false) m) ys) : wrong m (xs ++ ys) := by
  induction xs generalizing m with
  | nil => exact tail
  | cons x xs ih =>
    rw [wrong] at h
    rw [List.cons_append, wrong]
    exact ⟨h.1, ih h.2 tail⟩

private theorem badOnce : wrong empty block ∧ block.foldl (finiteStep false) empty = empty := by
  constructor
  · unfold block
    simp only [wrong]
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, trivial⟩
  · funext a i
    cases a <;> cases i <;> rfl

private theorem badForever (n : ℕ) : wrong empty (badStream n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [badStream]
    exact wrongAppend _ _ badOnce.1 (by rwa [badOnce.2])

private theorem wrongImpliesMisses (d : Schedule) (xs : List Bool) (t : ℕ)
    (h : Tracks s m) (bad : wrong m xs) : misses d t s xs := by
  induction xs generalizing t s m with
  | nil => trivial
  | cons x xs ih =>
    rw [wrong] at bad
    rw [misses, sameTable h]
    exact ⟨bad.1, ih _ (tracksStep _ _ _ h) bad.2⟩

/-- Every finite number of repetitions fails on every job. Only the discrete
bands need to recur. The real levels need not return to zero. -/
theorem allMiss (d : Schedule) (n : ℕ) : misses d 0 start (badStream n) :=
  wrongImpliesMisses d _ 0 initial (badForever n)

/-- With the same tables and levels, change only the wiring after 010.
This continuation recovers from the change. It is not a policy for
choosing jobs, and not a bound on every continuation. -/
theorem relearns (d : Schedule) (w : Bool) (xs : List Bool) :
    H.Perfect (!w) (table Cell.out
      (run d (!w) 3 (run d w 0 start [false,true,false])
        (true :: false :: false :: true :: false :: xs))) := by
  rw [sameTable (allRuns d (!w) 3 _ (allRuns d w 0 _ initial))]
  simp only [List.foldl_cons]
  apply stays
  intro x
  cases w <;> cases x <;> rfl

/-! ## Separating contact and receipt in time

Let r be retention from contact to contact, g retention up to the receipt.
The remaining factor r/g applies from that receipt to the next contact.
In the discrete description the carried level is expressed in coordinates
at the time of contact. No signal is amplified by dividing by g.
-/

def fade (f : ℝ) (s : Cell) : Cell := ⟨s.out, f*s.level⟩

def receive (q : ℝ) (s : Cell) (ok : Bool) : Cell :=
  if ok then s else if 9/10 ≤ s.level then ⟨!s.out, q*s.level⟩ else s

def delayed (r q g : ℝ) (hr : 32/100 ≤ r ∧ r ≤ 34/100) (hq : 0 ≤ q ∧ q ≤ 1/8)
    (hg : 9/11 ≤ g ∧ g ≤ 90/107) : Setting where
  r := r
  threshold := (9/10)/g
  left := q
  decay := hr
  gate := by
    have h : 0 < g := by linarith [hg.1]
    exact ⟨(le_div_iff₀ h).mpr (by linarith [hg.2]), (div_le_iff₀ h).mpr (by linarith [hg.1])⟩
  drain := hq

/-- A fixed threshold on the actual level at receipt realizes the update.
Both attenuations are passive. Their product is the period retention. -/
theorem timing (r q g : ℝ) (hr : 32/100 ≤ r ∧ r ≤ 34/100) (hq : 0 ≤ q ∧ q ≤ 1/8)
    (hg : 9/11 ≤ g ∧ g ≤ 90/107) (s : Cell) (ok : Bool) :
    r ≤ g ∧ g ≤ 1 ∧
    fade (r/g) (receive q (fade g s) ok) = fade r (settle (delayed r q g hr hq hg) s ok) := by
  refine ⟨by linarith [hg.1,hr.2], by linarith [hg.2], ?_⟩
  have hp : 0 < g := by linarith [hg.1]
  have iff : 9/10 / g ≤ s.level ↔ 9/10 ≤ g * s.level := by
    rw [div_le_iff₀ hp, mul_comm]
  cases ok <;> by_cases fires : 9/10 ≤ g * s.level <;>
    simp [fade, receive, settle, delayed, iff, fires] <;> field_simp

/-- Waiting a whole period before reporting would miss even the highest
admissible post-contact level. No intervening contact is assumed here. -/
theorem tooLate (d : Setting) (s : Cell) (m : Mark) (h : Fits s m) (used : Bool) :
    let seen := fade d.r (touch d s used)
    receive d.left seen false = seen := by
  have e := (scaled d h.2).2
  have az : 0 ≤ d.r*s.level := (scaled d h.2).1
  have high : d.r*s.level + (if used then 1 else 0) ≤ 8/5 := by
    cases used <;> simp <;> linarith
  have low : 0 ≤ d.r*s.level + (if used then 1 else 0) := by
    cases used <;> simp <;> linarith
  have bound := mul_le_mul d.decay.2 high low (by norm_num)
  have off : ¬ (9:ℝ)/10 ≤ (fade d.r (touch d s used)).level := by
    change ¬ (9:ℝ)/10 ≤ d.r * (d.r*s.level + (if used then 1 else 0))
    linarith
  simp [receive, off]

end
end Dao.Alignment.Quantitative.ContactHistory
