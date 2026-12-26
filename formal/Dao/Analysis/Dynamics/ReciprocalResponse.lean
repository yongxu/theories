import Mathlib.Data.List.Induction
import Mathlib.Data.Real.Archimedean
import Mathlib.Logic.Function.Iterate

/-!
# Which side of a reciprocal response survives?

**Main theorem.** `settles`: every trajectory of the reduced nonnegative reciprocal-response profile enters and stays at `p.basin x` after finitely many steps.

The nonnegative branch of the archived `zhigePush` from
`OverlappingBoundaries.StoppingConflictDynamics` allows a reduction to
one variable every two synchronous steps. This reduction works even when
the gains, tolerances and ceilings differ. We classify the eventual states
for positive gains and positive tolerances, including equality at the
threshold and unit loop gain.

Every round updates both parties. They either use the old pair or one
reacts to the other's new value. We allow the order to change between
rounds. These are assumptions on the interaction, not a model of how
a person acquired a disposition or a diagnosis of an emotion.
-/

noncomputable section
namespace Dao.Analysis.Dynamics.ReciprocalResponse

open Function

structure Response where
  cap : ℝ
  band : ℝ
  gain : ℝ
  capNonneg : 0 ≤ cap
  bandPos : 0 < band
  gainPos : 0 < gain

namespace Response

variable (p q : Response)

/-- Nonnegative signal. A negative input to this extension is treated as silence. -/
def push (x : ℝ) := if p.band < x then min p.cap (p.gain * x) else 0

theorem pushNonneg (x : ℝ) : 0 ≤ p.push x := by
  unfold push
  split
  · exact le_min p.capNonneg (mul_pos p.gainPos (p.bandPos.trans ‹_›)).le
  · exact le_rfl

/-- Agreement with the old signed, bounded response on the invariant half-line. -/
theorem signedRestriction (x : ℝ) (hx : 0 ≤ x) :
    p.push x = if |x| ≤ p.band then 0 else max (-p.cap) (min p.cap (p.gain * x)) := by
  rw [abs_of_nonneg hx, max_eq_right ((neg_nonpos.mpr p.capNonneg).trans
    (le_min p.capNonneg (mul_nonneg p.gainPos.le hx)))]
  simp only [push, ← not_lt, ite_not]

/-- See the signal first through q, then through p. A ceiling too low to
trigger p shuts the channel entirely. -/
def after : Response where
  cap := if p.band < q.cap then min p.cap (p.gain * q.cap) else 0
  band := max q.band (p.band / q.gain)
  gain := p.gain * q.gain
  capNonneg := by
    split
    · exact le_min p.capNonneg (mul_nonneg p.gainPos.le q.capNonneg)
    · exact le_rfl
  bandPos := q.bandPos.trans_le (le_max_left _ _)
  gainPos := mul_pos p.gainPos q.gainPos

theorem pushAfter (x : ℝ) : (p.after q).push x = p.push (q.push x) := by
  simp only [push, after, max_lt_iff, div_lt_iff₀ q.gainPos, mul_comm x q.gain]
  by_cases h : q.band < x
  · simp only [h, true_and, if_true, lt_min_iff]
    by_cases c : p.band < q.cap
    · simp [c, mul_min_of_nonneg _ _ p.gainPos.le, mul_assoc, min_assoc]
    · have pos := mul_pos (mul_pos p.gainPos q.gainPos) (q.bandPos.trans h)
      simp [c, min_eq_left pos.le]
  · simp [h, not_lt.mpr p.bandPos.le]

/-- The value reached in finite time. Unit gain can retain a continuum
of distinct values. -/
def basin (x : ℝ) : ℝ :=
  if p.band < x ∧ p.band < p.cap ∧ 1 ≤ p.gain then
    if p.gain = 1 then min p.cap x else p.cap
  else 0

private theorem decays (x : ℝ) (hg : p.gain < 1) : ∃ n : ℕ, p.push^[n] x = 0 := by
  by_contra miss
  have above (n : ℕ) : p.band < p.push^[n] x := by
    by_contra h
    exact miss ⟨n + 1, by rw [iterate_succ_apply', push, if_neg h]⟩
  have bound (n : ℕ) : p.push^[n] x ≤ p.gain ^ n * x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', push, if_pos (above n), pow_succ', mul_assoc]
      exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left ih p.gainPos.le)
  have hx : 0 < x := p.bandPos.trans (above 0)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos p.bandPos hx) hg
  exact ((above n).trans_le (bound n)).not_ge ((lt_div_iff₀ hx).mp hn).le

private theorem amplifies (x : ℝ) (hx : p.band < x) (hg : 1 < p.gain) :
    ∃ n : ℕ, p.push^[n] x = p.cap := by
  by_contra miss
  have pos := p.bandPos.trans hx
  have growth (n : ℕ) : p.band < p.push^[n] x ∧ p.push^[n] x = p.gain ^ n * x := by
    induction n with
    | zero => exact ⟨hx, by simp⟩
    | succ n ih =>
      have lt : p.gain * p.push^[n] x < p.cap := by
        by_contra! h
        exact miss ⟨n + 1, by rw [iterate_succ_apply', push, if_pos ih.1, min_eq_left h]⟩
      rw [iterate_succ_apply', push, if_pos ih.1, min_eq_right lt.le]
      exact ⟨ih.1.trans (lt_mul_of_one_lt_left (p.bandPos.trans ih.1) hg),
        by rw [ih.2, pow_succ', mul_assoc]⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (p.cap / x) hg
  have low : p.cap < p.push^[n] x := by rw [(growth n).2]; exact (div_lt_iff₀ pos).mp hn
  exact miss ⟨n + 1, by
    rw [iterate_succ_apply', push, if_pos (growth n).1,
      min_eq_left (low.trans (lt_mul_of_one_lt_left (p.capNonneg.trans_lt low) hg)).le]⟩

private theorem hits (x : ℝ) :
    p.push (p.basin x) = p.basin x ∧ ∃ n : ℕ, p.push^[n] x = p.basin x := by
  unfold basin
  split
  · rename_i h
    rcases h with ⟨hx, hc, hg⟩
    rcases hg.eq_or_lt with he | he
    · rw [if_pos he.symm]
      refine ⟨?_, 1, ?_⟩
      · rw [push, if_pos (lt_min hc hx), he.symm, one_mul, min_eq_right (min_le_left _ _)]
      · rw [iterate_one, push, if_pos hx, he.symm, one_mul]
    · rw [if_neg he.ne']
      refine ⟨?_, p.amplifies x hx he⟩
      rw [push, if_pos hc,
        min_eq_left (lt_mul_of_one_lt_left (p.bandPos.trans hc) he).le]
  · rename_i h
    refine ⟨if_neg (not_lt.mpr p.bandPos.le), ?_⟩
    by_cases hx : p.band < x
    · by_cases hc : p.band < p.cap
      · exact p.decays x (lt_of_not_ge fun hg => h ⟨hx, hc, hg⟩)
      · have he : ¬ p.band < min p.cap (p.gain * x) := fun hm => hc (lt_min_iff.mp hm).1
        exact ⟨2, by rw [show (2 : ℕ) = 1 + 1 from rfl, iterate_succ_apply', iterate_one,
          push, push, if_pos hx, if_neg he]⟩
    · exact ⟨1, by rw [iterate_one, push, if_neg hx]⟩

theorem settles (x : ℝ) : ∃ N : ℕ, ∀ n ≥ N, p.push^[n] x = p.basin x := by
  obtain ⟨fix, N, hit⟩ := p.hits x
  refine ⟨N, ?_⟩
  intro n hn
  rw [← Nat.sub_add_cancel hn, iterate_add_apply, hit, iterate_fixed fix]

end Response

/-- Each party responds once per round. -/
inductive Order where
  | simultaneous
  | leftFirst
  | rightFirst

variable (p q : Response)

def sync (s : ℝ × ℝ) := (p.push s.2, q.push s.1)

def step (s : ℝ × ℝ) : Order → ℝ × ℝ
  | .simultaneous => sync p q s
  | .leftFirst => (p.push s.2, q.push (p.push s.2))
  | .rightFirst => (p.push (q.push s.1), q.push s.1)

/-- The exact even phase, in terms of the two initial readings. -/
def profile (s : ℝ × ℝ) := ((p.after q).basin s.1, (q.after p).basin s.2)

theorem evenSteps (s : ℝ × ℝ) (n : ℕ) :
    (sync p q)^[2 * n] s = ((p.after q).push^[n] s.1, (q.after p).push^[n] s.2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, iterate_succ_apply', iterate_succ_apply', ih,
      iterate_succ_apply', iterate_succ_apply', Response.pushAfter, Response.pushAfter]
    rfl

/-- From some round on the entire orbit is determined by two explicit points.
They may coincide. -/
theorem phases (s : ℝ × ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, (sync p q)^[2 * n] s = profile p q s ∧
      (sync p q)^[2 * n + 1] s = sync p q (profile p q s) := by
  obtain ⟨i, hi⟩ := (p.after q).settles s.1
  obtain ⟨j, hj⟩ := (q.after p).settles s.2
  refine ⟨max i j, ?_⟩
  intro n hn
  rw [iterate_succ_apply', evenSteps, hi n ((le_max_left _ _).trans hn),
    hj n ((le_max_right _ _).trans hn)]
  exact ⟨rfl, rfl⟩

private theorem profileFixed (s : ℝ × ℝ) :
    sync p q (sync p q (profile p q s)) = profile p q s := by
  obtain ⟨N, h⟩ := phases p q s
  have e := (h (N+1) (Nat.le_succ _)).1
  rw [Nat.mul_succ, iterate_succ_apply', iterate_succ_apply', (h N le_rfl).1] at e
  exact e

private theorem shift (s : ℝ × ℝ) (k n : ℕ) :
    (sync p q)^[n] ((sync p q)^[k] s) = (sync p q)^[k] ((sync p q)^[n] s) := by
  rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply]

private theorem pastStep (s : ℝ × ℝ) (m : Order) (n : ℕ) :
    (sync p q)^[2 * n] (step p q s m) = step p q ((sync p q)^[2 * n] s) m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, iterate_succ_apply', iterate_succ_apply', ih,
      iterate_succ_apply', iterate_succ_apply']
    cases m <;> rfl

/-- Follow the two signals back independently. Each must pass through at least
one response per round, whichever participant moves first. -/
private theorem trace (s : ℝ × ℝ) (w : List Order) :
    ∃ i j : ℕ, w.length ≤ i ∧ w.length ≤ j ∧
      w.foldl (step p q) s = (((sync p q)^[i] s).1, ((sync p q)^[j] s).2) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨0, 0, le_rfl, le_rfl, rfl⟩
  | append_singleton w m ih =>
    obtain ⟨i, j, hi, hj, e⟩ := ih
    rw [List.foldl_append, e, List.length_append, List.length_singleton]
    cases m with
    | simultaneous =>
      refine ⟨j + 1, i + 1, Nat.succ_le_succ hj, Nat.succ_le_succ hi, ?_⟩
      rw [iterate_succ_apply', iterate_succ_apply']
      rfl
    | leftFirst =>
      refine ⟨j + 1, j + 2, Nat.succ_le_succ hj, Nat.succ_le_succ (Nat.le_succ_of_le hj), ?_⟩
      simp only [iterate_succ_apply']
      rfl
    | rightFirst =>
      refine ⟨i + 2, i + 1, Nat.succ_le_succ (Nat.le_succ_of_le hi), Nat.succ_le_succ hi, ?_⟩
      simp only [iterate_succ_apply']
      rfl

private theorem locked {z : ℝ × ℝ} (hz : sync p q (sync p q z) = z)
    (m : Order) (hm : m ≠ .simultaneous) :
    sync p q (step p q z m) = step p q z m := by
  have a : p.push (q.push z.1) = z.1 := congrArg Prod.fst hz
  have b : q.push (p.push z.2) = z.2 := congrArg Prod.snd hz
  cases m with
  | simultaneous => exact (hm rfl).elim
  | leftFirst => simp [step, sync, b]
  | rightFirst => simp [step, sync, a]

/-- After any synchronous prefix the first sequential round selects the
eventual pair. The bound on the number of further rounds is uniform in
the prefix length, which party moved first, and *all* later orders. -/
theorem firstSequential (s : ℝ × ℝ) :
    ∃ N : ℕ, ∀ (k : ℕ) (m : Order), m ≠ .simultaneous →
      ∀ w : List Order, N ≤ w.length →
        w.foldl (step p q) (step p q ((sync p q)^[k] s) m) =
          step p q ((sync p q)^[k] (profile p q s)) m := by
  obtain ⟨n, h⟩ := phases p q s
  refine ⟨2 * n, ?_⟩
  intro k m hm w hw
  have fix : sync p q (sync p q ((sync p q)^[k] (profile p q s))) =
      (sync p q)^[k] (profile p q s) := by
    have e := shift p q (profile p q s) k 2
    rw [iterate_succ_apply', iterate_succ_apply', iterate_succ_apply', iterate_succ_apply',
      iterate_zero_apply, iterate_zero_apply, profileFixed] at e
    exact e
  have hit (i : ℕ) (hi : w.length ≤ i) :
      (sync p q)^[i] (step p q ((sync p q)^[k] s) m) =
        step p q ((sync p q)^[k] (profile p q s)) m := by
    rw [← Nat.sub_add_cancel (hw.trans hi), iterate_add_apply, pastStep, shift,
      (h n le_rfl).1, iterate_fixed (locked p q fix m hm)]
  obtain ⟨i, j, hi, hj, e⟩ := trace p q (step p q ((sync p q)^[k] s) m) w
  rw [e, hit i hi, hit j hj]

/-- A genuine two-cycle occurs exactly when reversing the first sequential
round (at time zero) changes the eventual state. -/
theorem cycleIffOrder (s : ℝ × ℝ) :
    profile p q s ≠ sync p q (profile p q s) ↔
      step p q (profile p q s) .leftFirst ≠ step p q (profile p q s) .rightFirst := by
  have h := profileFixed p q s
  generalize profile p q s = z at *
  have a : p.push (q.push z.1) = z.1 := congrArg Prod.fst h
  have b : q.push (p.push z.2) = z.2 := congrArg Prod.snd h
  simp only [step, a, b, sync]
  apply not_congr
  constructor <;> intro e <;> apply Prod.ext
  · exact (congrArg Prod.fst e).symm
  · exact (congrArg Prod.snd e : z.2 = q.push z.1)
  · exact (congrArg Prod.fst e).symm
  · exact (congrArg Prod.snd e : z.2 = q.push z.1)

/-- Read the whole trajectory at round boundaries. -/
def atRound (s : ℝ × ℝ) (m : ℕ → Order) : ℕ → ℝ × ℝ
  | 0 => s
  | n + 1 => step p q (atRound s m n) (m n)

private theorem segment (s : ℝ × ℝ) (m : ℕ → Order) (k n : ℕ) :
    ∃ w : List Order, w.length = n ∧
      atRound p q s m (k + n) = w.foldl (step p q) (atRound p q s m k) := by
  induction n with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ n ih =>
    obtain ⟨w, hw, h⟩ := ih
    exact ⟨w ++ [m (k + n)], by simp [hw], by
      rw [Nat.add_succ, atRound, h, List.foldl_append]
      rfl⟩

/-- Complete for arbitrary infinite schedules of the three orders.
Failure to become *exactly constant after finitely many rounds* requires
both perpetual simultaneity and sensitivity to the first move. -/
theorem unstableIff (s : ℝ × ℝ) (m : ℕ → Order) :
    (¬ ∃ (z : ℝ × ℝ) (N : ℕ), ∀ n ≥ N, atRound p q s m n = z) ↔
      (∀ n, m n = .simultaneous) ∧
      step p q (profile p q s) .leftFirst ≠ step p q (profile p q s) .rightFirst := by
  have synced (h : ∀ n, m n = .simultaneous) (n : ℕ) :
      atRound p q s m n = (sync p q)^[n] s := by
    induction n with
    | zero => rfl
    | succ n ih => rw [atRound, ih, h, iterate_succ_apply']; rfl
  obtain ⟨N, phase⟩ := phases p q s
  rw [← cycleIffOrder]
  constructor
  · intro fails
    have always (k : ℕ) : m k = .simultaneous := by
      by_contra hk
      obtain ⟨B, h⟩ := firstSequential p q (atRound p q s m k)
      apply fails
      refine ⟨step p q (profile p q (atRound p q s m k)) (m k), k + 1 + B, ?_⟩
      intro n hn
      obtain ⟨w, hw, e⟩ := segment p q s m (k + 1) (n - (k + 1))
      rw [Nat.add_sub_of_le (Nat.le_of_add_right_le hn), atRound] at e
      exact e.trans (h 0 (m k) hk w (by rw [hw]; omega))
    refine ⟨always, ?_⟩
    intro fixed
    apply fails
    refine ⟨profile p q s, 2 * N, ?_⟩
    intro n hn
    rw [synced always, ← Nat.sub_add_cancel hn, iterate_add_apply,
      (phase N le_rfl).1, iterate_fixed fixed.symm]
  · rintro ⟨always, different⟩ ⟨z, M, hz⟩
    obtain ⟨even, odd⟩ := phase (N + M) (Nat.le_add_right _ _)
    rw [← synced always, hz _ (by omega)] at even odd
    exact different (even.symm.trans odd)

end Dao.Analysis.Dynamics.ReciprocalResponse
