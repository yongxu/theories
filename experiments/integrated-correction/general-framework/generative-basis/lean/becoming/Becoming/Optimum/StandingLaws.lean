import Becoming.Optimum.Horizon

namespace Becoming

open Requirement

variable {F C : Type}

/-! ## Over every law of what stands

The laws below on an order weighting later draws less, and on rebuilding from below, read what
stands to be drawn at a step as the level with its renewal, `z + R z`. Each uses that amount alone,
step by step, so each holds over any law `G` of what stands: at the step from `t`, a level `z` there
gives `G t z` to be drawn or left. The law may change with the step, give less than the level (a
base that decays, or one from which others draw first) or more. They are stated here over every such
law; below, the renewal law, `G t z = z + R z`, is their case. -/

namespace Optimum

/-- Two steps set side by side. -/
theorem add_steps {P P' H H' a b u v : Nat} (stepP : P' + a = P + u) (stepH : H' + b = H + v) :
    P' + (a + b) = P + (u + b) ∧ H' + (a + b) = H + (v + a) :=
  ⟨by rw [← Nat.add_assoc P' a b, stepP, Nat.add_assoc P u b],
   by rw [Nat.add_comm a b, ← Nat.add_assoc H' b a, stepH, Nat.add_assoc H v a]⟩

/-- What `y` gains at each step, said of the course holding it. -/
theorem holding_gains {s y n : Nat} {P : Nat → Nat → Prop} (at_y : ∀ t, t < n → P t y) :
    ∀ t, t < n → P t (holding s y n (t + 1)) :=
  fun t lt => Eq.subst (motive := P t) (holding_before lt).symm (at_y t lt)

namespace Next

/-- **The courses open under a law of what stands.** From level `s`, where a level `z` at the step
from `t` gives `G t z` to be drawn or left: each step leaves at most what stands, and draws at most
`k`. -/
def Open (G : Nat → Nat → Nat) (k s : Nat) (x : Nat → Nat) : Prop :=
  x 0 = s ∧ ∀ t, x (t + 1) ≤ G t (x t) ∧ G t (x t) - x (t + 1) ≤ k

/-- What a course of levels `x` draws across `n` steps under `G`, the draw of the step from `t`
weighted by `w t`. -/
def weighted (w : Nat → Nat) (G : Nat → Nat → Nat) (x : Nat → Nat) (n : Nat) : Nat :=
  Amounts.whole.sum (fun t => w t * (G t (x t) - x (t + 1))) 0 n

/-- What a course drew under `G`, weighted, before the step from `t`, with all it could draw at that
step, what stands there, weighted by `w t`. -/
def drawable (w : Nat → Nat) (G : Nat → Nat → Nat) (x : Nat → Nat) (t : Nat) : Nat :=
  weighted w G x t + w t * G t (x t)

variable {w : Nat → Nat} {G : Nat → Nat → Nat} {k s y m n : Nat}

/-- **The weighted draw to the last step.** Where each step leaves at most what stands, what a
course draws across `n + 1` steps, weighted, with what it leaves weighted at the last step, is what
it could draw at the `n`-th with what it drew before. -/
theorem weighted_add_left {x : Nat → Nat} (within : ∀ t, x (t + 1) ≤ G t (x t)) (n : Nat) :
    weighted w G x (n + 1) + w n * x (n + 1) = drawable w G x n := by
  show weighted w G x n + w (0 + n) * (G (0 + n) (x (0 + n)) - x (0 + n + 1)) + w n * x (n + 1) =
    weighted w G x n + w n * G n (x n)
  have back : x (n + 1) + (G n (x n) - x (n + 1)) = G n (x n) := Naturals.add_sub_of_le (within n)
  rw [Nat.zero_add, Nat.add_assoc, ← Nat.mul_add, Nat.add_comm (G n (x n) - x (n + 1)), back]

/-- **A step of the weighted draw.** What a course could draw at the step from `t + 1`, with what it
drew before and the level it left there weighted by `w t`, is what it could draw at the step from
`t`, with what it drew before, and what stands at that level weighted by `w (t + 1)`. -/
theorem drawable_step {x : Nat → Nat} (within : ∀ t, x (t + 1) ≤ G t (x t)) (t : Nat) :
    drawable w G x (t + 1) + w t * x (t + 1) =
      drawable w G x t + w (t + 1) * G (t + 1) (x (t + 1)) := by
  show weighted w G x (t + 1) + w (t + 1) * G (t + 1) (x (t + 1)) + w t * x (t + 1) =
    drawable w G x t + w (t + 1) * G (t + 1) (x (t + 1))
  rw [Nat.add_right_comm (weighted w G x (t + 1)), weighted_add_left within t]

/-- **Against a course gaining the most.** Where each step of two courses from one start leaves at
most what stands, and at each step to the `n`-th the level the first leaves gains, weighted, at most
what the level the second leaves gains (`w (t + 1)` on what stands at it, against `w t` on it held),
what the first could draw at each step to the `n`-th, with what it drew before, is at most what the
second could. The case of balanced counts comparing by their exchanges (`Amounts.le_by_exchange`):
what a course could draw, with what it drew before, balances across each step (`drawable_step`). -/
theorem drawable_le_of_gains {x h : Nat → Nat} (within : ∀ t, x (t + 1) ≤ G t (x t))
    (withinH : ∀ t, h (t + 1) ≤ G t (h t)) (start : x 0 = h 0)
    (gains : ∀ t, t < n → w (t + 1) * G (t + 1) (x (t + 1)) + w t * h (t + 1) ≤
      w (t + 1) * G (t + 1) (h (t + 1)) + w t * x (t + 1)) :
    ∀ t, t ≤ n → drawable w G x t ≤ drawable w G h t :=
  fun t le => Eq.subst (motive := fun k => drawable w G x k ≤ drawable w G h k) (Nat.zero_add t)
    (Amounts.le_by_exchange (q := drawable w G x) (q' := drawable w G h) 0 t
      (fun s _ _ => drawable_step (w := w) within s) (fun s _ _ => drawable_step (w := w) withinH s)
      (by show 0 + w 0 * G 0 (x 0) ≤ 0 + w 0 * G 0 (h 0); rw [start]; exact Nat.le_refl _)
      fun s _ below => gains s (Nat.lt_of_lt_of_le below (Nat.le_trans
        (Nat.le_of_eq (Nat.zero_add t)) le)))

/-- Where, besides, the level the first course leaves at some step before the `n`-th gains less
than the second's, the first could draw less at every later step to the `n`-th. -/
theorem drawable_lt_of_gains {x h : Nat → Nat} (within : ∀ t, x (t + 1) ≤ G t (x t))
    (withinH : ∀ t, h (t + 1) ≤ G t (h t)) (start : x 0 = h 0)
    (gains : ∀ t, t < n → w (t + 1) * G (t + 1) (x (t + 1)) + w t * h (t + 1) ≤
      w (t + 1) * G (t + 1) (h (t + 1)) + w t * x (t + 1)) {j : Nat} (lt : j < n)
    (short : w (j + 1) * G (j + 1) (x (j + 1)) + w j * h (j + 1) <
      w (j + 1) * G (j + 1) (h (j + 1)) + w j * x (j + 1)) :
    ∀ i, j + 1 + i ≤ n → drawable w G x (j + 1 + i) < drawable w G h (j + 1 + i)
  | 0, _ =>
    have sum := add_steps (drawable_step (w := w) within j) (drawable_step (w := w) withinH j)
    Nat.lt_of_add_lt_add_right (Nat.lt_of_le_of_lt (Nat.le_of_eq sum.1)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt
        (drawable_le_of_gains within withinH start gains j (Nat.le_of_lt lt)) short)
        (Nat.le_of_eq sum.2.symm)))
  | i + 1, le =>
    have before : j + 1 + i < n := le
    have sum := add_steps (drawable_step (w := w) within (j + 1 + i))
      (drawable_step (w := w) withinH (j + 1 + i))
    Nat.lt_of_add_lt_add_right (Nat.lt_of_le_of_lt (Nat.le_of_eq sum.1)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le
        (drawable_lt_of_gains within withinH start gains lt short i (Nat.le_of_lt before))
        (gains _ before)) (Nat.le_of_eq sum.2.symm)))

/-- What a course leaving nothing at the last step draws, weighted, across `n + 1` steps is what it
could draw at the `n`-th with what it drew before. -/
theorem weighted_of_ends {h : Nat → Nat} (withinH : ∀ t, h (t + 1) ≤ G t (h t))
    (ends : h (n + 1) = 0) : weighted w G h (n + 1) = drawable w G h n :=
  (Nat.add_zero _).symm.trans ((congrArg (weighted w G h (n + 1) + w n * ·) ends).symm.trans
    (weighted_add_left withinH n))

/-- **No course outdraws, weighted, a course gaining the most and leaving nothing.** Where each step
of two courses from one start leaves at most what stands, the second leaves nothing at the last
step, and at each step to the `n`-th the level the first leaves gains, weighted, at most what the
second's gains, the first draws across `n + 1` steps, weighted, at most what the second does. -/
theorem weighted_le_of_gains {x h : Nat → Nat} (within : ∀ t, x (t + 1) ≤ G t (x t))
    (withinH : ∀ t, h (t + 1) ≤ G t (h t)) (start : x 0 = h 0) (ends : h (n + 1) = 0)
    (gains : ∀ t, t < n → w (t + 1) * G (t + 1) (x (t + 1)) + w t * h (t + 1) ≤
      w (t + 1) * G (t + 1) (h (t + 1)) + w t * x (t + 1)) :
    weighted w G x (n + 1) ≤ weighted w G h (n + 1) :=
  Nat.le_trans (Nat.le_add_right _ (w n * x (n + 1)))
    (Nat.le_trans (Nat.le_of_eq (weighted_add_left within n))
      (Nat.le_trans (drawable_le_of_gains within withinH start gains n (Nat.le_refl n))
        (Nat.le_of_eq (weighted_of_ends withinH ends).symm)))

/-- Where, besides, the level the first course leaves at some step before the `n`-th gains less
than the second's, or the first leaves something weighted at the last step, it draws less. -/
theorem weighted_lt_of_gains {x h : Nat → Nat} (within : ∀ t, x (t + 1) ≤ G t (x t))
    (withinH : ∀ t, h (t + 1) ≤ G t (h t)) (start : x 0 = h 0) (ends : h (n + 1) = 0)
    (gains : ∀ t, t < n → w (t + 1) * G (t + 1) (x (t + 1)) + w t * h (t + 1) ≤
      w (t + 1) * G (t + 1) (h (t + 1)) + w t * x (t + 1))
    (short : (∃ j, j < n ∧ w (j + 1) * G (j + 1) (x (j + 1)) + w j * h (j + 1) <
      w (j + 1) * G (j + 1) (h (j + 1)) + w j * x (j + 1)) ∨ 0 < w n * x (n + 1)) :
    weighted w G x (n + 1) < weighted w G h (n + 1) :=
  match short with
  | .inl ⟨j, lt, less⟩ => match le_dest (show j + 1 ≤ n from lt) with
    | ⟨i, split⟩ =>
      Nat.lt_of_le_of_lt (Nat.le_add_right _ (w n * x (n + 1)))
        (Nat.lt_of_le_of_lt (Nat.le_of_eq (weighted_add_left within n))
          (Nat.lt_of_lt_of_le
            (Eq.subst (motive := fun z => drawable w G x z < drawable w G h z) split.symm
              (drawable_lt_of_gains within withinH start gains lt less i (Nat.le_of_eq split.symm)))
            (Nat.le_of_eq (weighted_of_ends withinH ends).symm)))
  | .inr pos =>
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos)
      (Nat.le_trans (Nat.le_of_eq (weighted_add_left within n))
        (Nat.le_trans (drawable_le_of_gains within withinH start gains n (Nat.le_refl n))
          (Nat.le_of_eq (weighted_of_ends withinH ends).symm)))

/-- **A course gaining the most against every open course.** At each step to the `n`-th the level
`h` leaves gains, weighted, at least what the level any course open from `s` leaves there does. -/
def GainsMost (w : Nat → Nat) (G : Nat → Nat → Nat) (k s n : Nat) (h : Nat → Nat) : Prop :=
  ∀ x, Open G k s x → ∀ t, t < n →
    w (t + 1) * G (t + 1) (x (t + 1)) + w t * h (t + 1) ≤
      w (t + 1) * G (t + 1) (h (t + 1)) + w t * x (t + 1)

/-- A course whose level gains at each step to the `n`-th at least what any level does gains the
most against every open course. -/
theorem gainsMost_of_greatest {h : Nat → Nat}
    (greatest : ∀ t, t < n → ∀ z, w (t + 1) * G (t + 1) z + w t * h (t + 1) ≤
      w (t + 1) * G (t + 1) (h (t + 1)) + w t * z) : GainsMost w G k s n h :=
  fun x _ t lt => greatest t lt (x (t + 1))

/-- **A course gaining the most against every open course is an optimum.** Where an open course from
`s` leaves nothing at the last step and gains the most against every open course, it is an optimum,
among the open courses, of the order by the weighted draw across `n + 1` steps. -/
theorem frontier_of_gainsMost {h : Nat → Nat} (opens : Open G k s h) (ends : h (n + 1) = 0)
    (most : GainsMost w G k s n h) :
    Frontier (Open G k s) (fun b a => weighted w G a (n + 1) < weighted w G b (n + 1)) h :=
  ⟨opens, fun b openB more => Nat.not_le_of_gt more
    (weighted_le_of_gains (fun t => (openB.2 t).1) (fun t => (opens.2 t).1)
      (openB.1.trans opens.1.symm) ends (most b openB))⟩

/-- **Every optimum gains what a course gaining the most gains, and leaves nothing weighted.** Under
the premises of `frontier_of_gainsMost`, every optimum of every order on the courses open from the
start that rises with the weighted draw across `n + 1` steps leaves, weighted at the last step,
nothing, and at each step to the `n`-th leaves a level gaining what that course's level gains. -/
theorem frontier_gains_of_most {better : (Nat → Nat) → (Nat → Nat) → Prop}
    (rising : ∀ a b, weighted w G a (n + 1) < weighted w G b (n + 1) → better b a)
    {h : Nat → Nat} (opens : Open G k s h) (ends : h (n + 1) = 0)
    (most : GainsMost w G k s n h) {x : Nat → Nat} (front : Frontier (Open G k s) better x) :
    w n * x (n + 1) = 0 ∧ ∀ t, t < n →
      w (t + 1) * G (t + 1) (x (t + 1)) + w t * h (t + 1) =
        w (t + 1) * G (t + 1) (h (t + 1)) + w t * x (t + 1) :=
  have gains := most x front.1
  have outdrawn : ¬ ((∃ j, j < n ∧ w (j + 1) * G (j + 1) (x (j + 1)) + w j * h (j + 1) <
      w (j + 1) * G (j + 1) (h (j + 1)) + w j * x (j + 1)) ∨ 0 < w n * x (n + 1)) :=
    fun short => front.2 _ opens (rising x _ (weighted_lt_of_gains (fun t => (front.1.2 t).1)
      (fun t => (opens.2 t).1) (front.1.1.trans opens.1.symm) ends gains short))
  ⟨match Nat.eq_zero_or_pos (w n * x (n + 1)) with
    | .inl zero => zero
    | .inr pos => absurd (Or.inr pos) outdrawn,
   fun t lt => match Nat.lt_or_ge (w (t + 1) * G (t + 1) (x (t + 1)) + w t * h (t + 1))
      (w (t + 1) * G (t + 1) (h (t + 1)) + w t * x (t + 1)) with
    | .inl less => absurd (Or.inl ⟨t, lt, less⟩) outdrawn
    | .inr ge => Nat.le_antisymm (gains t lt) ge⟩

/-- **Every optimum stands below a need above every level of greatest weighted gain.** Where an open
course from `s` leaving nothing at the last step gains at each step to the `n`-th at least what any
level does, and every level at or above `m` gains less, every optimum of every order rising with the
weighted draw stands below `m` at every step from the first to the `n`-th. -/
theorem frontier_below {better : (Nat → Nat) → (Nat → Nat) → Prop}
    (rising : ∀ a b, weighted w G a (n + 1) < weighted w G b (n + 1) → better b a)
    {h : Nat → Nat} (opens : Open G k s h) (ends : h (n + 1) = 0)
    (greatest : ∀ t, t < n → ∀ z, w (t + 1) * G (t + 1) z + w t * h (t + 1) ≤
      w (t + 1) * G (t + 1) (h (t + 1)) + w t * z)
    (above : ∀ t, t < n → ∀ z, m ≤ z → w (t + 1) * G (t + 1) z + w t * h (t + 1) <
      w (t + 1) * G (t + 1) (h (t + 1)) + w t * z)
    {x : Nat → Nat} (front : Frontier (Open G k s) better x) :
    ∀ t, t < n → x (t + 1) < m :=
  fun t lt => match Nat.lt_or_ge (x (t + 1)) m with
  | .inl below => below
  | .inr ge => absurd
      ((frontier_gains_of_most rising opens ends (gainsMost_of_greatest greatest) front).2 t lt)
      (Nat.ne_of_lt (above t lt _ ge))

/-- Each step of the holding course leaves at most what stands, where `y` is within what stands at
the start and what stands at `y` is at least `y` at every step. -/
theorem holding_within (reach : y ≤ G 0 s) (keeps : ∀ t, y ≤ G t y) (n : Nat) :
    ∀ t, holding s y n (t + 1) ≤ G t (holding s y n t)
  | 0 => match Nat.lt_or_ge 0 n with
    | .inl lt => Nat.le_trans (Nat.le_of_eq (holding_before lt)) reach
    | .inr ge => Nat.le_trans (Nat.le_of_eq (holding_after ge)) (Nat.zero_le _)
  | j + 1 => match Nat.lt_or_ge (j + 1) n with
    | .inl lt => Nat.le_trans (Nat.le_of_eq (holding_before lt))
        (Eq.subst (motive := fun v => y ≤ G (j + 1) v) (holding_before (Nat.lt_of_succ_lt lt)).symm
          (keeps _))
    | .inr ge => Nat.le_trans (Nat.le_of_eq (holding_after ge)) (Nat.zero_le _)

/-- **The course holding `y` and leaving nothing is open** over a horizon of at least two steps,
where `y` is within what stands at the start and what stands at `y` is at least `y` at every step,
with a capacity covering what the first step draws down to `y`, what stands at `y` and what stands
at nothing at every step. -/
theorem holding_open (reach : y ≤ G 0 s) (drawsDown : G 0 s ≤ y + k) (keeps : ∀ t, y ≤ G t y)
    (holds : ∀ t, G t y ≤ k) (rests : ∀ t, G t 0 ≤ k) (long : 0 < n) :
    Open G k s (holding s y n) :=
  ⟨rfl, fun t => ⟨Next.holding_within reach keeps n t, match t with
    | 0 => Nat.le_trans (Nat.le_of_eq (congrArg (G 0 s - ·) (holding_before long)))
        (Nat.le_trans (sub_le_sub_right_of_le drawsDown y)
          (Nat.le_of_eq (Naturals.add_sub_cancel_left y k)))
    | j + 1 => Nat.le_trans (Nat.sub_le _ _) (match Nat.lt_or_ge j n with
      | .inl lt => Eq.subst (motive := fun v => G (j + 1) v ≤ k) (holding_before lt).symm (holds _)
      | .inr ge => Eq.subst (motive := fun v => G (j + 1) v ≤ k) (holding_after ge).symm
          (rests _))⟩⟩

/-- **The course holding a level of greatest weighted gain is an optimum**, where `y` gains,
weighted, at each step to the `n`-th at least what any level does, under the premises of
`holding_open`. -/
theorem holding_frontier
    (greatest : ∀ t, t < n → ∀ z,
      w (t + 1) * G (t + 1) z + w t * y ≤ w (t + 1) * G (t + 1) y + w t * z)
    (reach : y ≤ G 0 s) (drawsDown : G 0 s ≤ y + k) (keeps : ∀ t, y ≤ G t y)
    (holds : ∀ t, G t y ≤ k) (rests : ∀ t, G t 0 ≤ k) (long : 0 < n) :
    Frontier (Open G k s) (fun b a => weighted w G a (n + 1) < weighted w G b (n + 1))
      (holding s y n) :=
  frontier_of_gainsMost (Next.holding_open reach drawsDown keeps holds rests long)
    (holding_after (Nat.le_refl n))
    (gainsMost_of_greatest (holding_gains (P := fun t v => ∀ z, w (t + 1) * G (t + 1) z + w t * v ≤
      w (t + 1) * G (t + 1) v + w t * z) greatest))

/-- Where the weighting falls at least as fast as what stands at every positive level rises over
it, nothing gains at least what any level does. -/
theorem outpaced_greatest
    (outpaced : ∀ t, t < n → ∀ z, 0 < z → w (t + 1) * G (t + 1) z ≤ w t * z) :
    ∀ t, t < n → ∀ z, w (t + 1) * G (t + 1) z + w t * 0 ≤ w (t + 1) * G (t + 1) 0 + w t * z :=
  fun t lt z => match Nat.eq_zero_or_pos z with
  | .inl zero => by subst zero; exact Nat.le_refl _
  | .inr pos => Nat.le_trans (Nat.le_of_eq (Nat.add_zero _))
      (Nat.le_trans (outpaced t lt z pos) (Nat.le_add_left _ _))

/-- Where the weighting falls faster than what stands at every positive level rises over it, every
positive level gains less than nothing does. -/
theorem outpaced_above
    (strictly : ∀ t, t < n → ∀ z, 0 < z → w (t + 1) * G (t + 1) z < w t * z) :
    ∀ t, t < n → ∀ z, 1 ≤ z → w (t + 1) * G (t + 1) z + w t * 0 < w (t + 1) * G (t + 1) 0 + w t * z :=
  fun t lt z pos => Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.add_zero _))
    (Nat.lt_of_lt_of_le (strictly t lt z pos) (Nat.le_add_left _ _))

/-- **The course ending the base at once is an optimum** where the weighting falls at least as fast
as what stands at every positive level rises over it, over a horizon of at least two steps, with a
capacity covering what stands at the start and what stands at nothing at every step. -/
theorem exhausting_frontier
    (outpaced : ∀ t, t < n → ∀ z, 0 < z → w (t + 1) * G (t + 1) z ≤ w t * z)
    (drawsDown : G 0 s ≤ k) (rests : ∀ t, G t 0 ≤ k) (long : 0 < n) :
    Frontier (Open G k s) (fun b a => weighted w G a (n + 1) < weighted w G b (n + 1))
      (holding s 0 n) :=
  Next.holding_frontier (outpaced_greatest outpaced) (Nat.zero_le _)
    (Nat.le_trans drawsDown (Nat.le_of_eq (Nat.zero_add k).symm)) (fun _ => Nat.zero_le _) rests
    rests long

/-- **A weighting falling faster than what stands rises ends the base at once.** Where at each step
to the `n`-th the weighting falls faster than what stands at every positive level rises over it,
`w (t + 1)` on what stands at a level less than `w t` on the level held, over a horizon of at least
two steps, with a capacity covering what stands at the start and what stands at nothing at every
step, every optimum of every order on the courses open from the start that rises with the weighted
draw across `n + 1` steps stands at nothing at every step from the first to the `n`-th. -/
theorem frontier_exhausts {better : (Nat → Nat) → (Nat → Nat) → Prop}
    (rising : ∀ a b, weighted w G a (n + 1) < weighted w G b (n + 1) → better b a)
    (strictly : ∀ t, t < n → ∀ z, 0 < z → w (t + 1) * G (t + 1) z < w t * z)
    (drawsDown : G 0 s ≤ k) (rests : ∀ t, G t 0 ≤ k) (long : 0 < n) {x : Nat → Nat}
    (front : Frontier (Open G k s) better x) : ∀ t, t < n → x (t + 1) = 0 :=
  have opens := Next.holding_open (y := 0) (Nat.zero_le _)
    (Nat.le_trans drawsDown (Nat.le_of_eq (Nat.zero_add k).symm)) (fun _ => Nat.zero_le _) rests
    rests long
  fun t lt => Nat.le_antisymm (Nat.le_of_lt_succ (frontier_below (m := 1) rising opens
      (holding_after (Nat.le_refl n))
      (holding_gains (P := fun t v => ∀ z, w (t + 1) * G (t + 1) z + w t * v ≤
        w (t + 1) * G (t + 1) v + w t * z)
        (outpaced_greatest fun t lt z pos => Nat.le_of_lt (strictly t lt z pos)))
      (holding_gains (P := fun t v => ∀ z, 1 ≤ z → w (t + 1) * G (t + 1) z + w t * v <
        w (t + 1) * G (t + 1) v + w t * z) (outpaced_above strictly)) front t lt))
    (Nat.zero_le _)

/-- **Ending the base at once is outdrawn by a level rising faster than the weighting falls.**
Where each step of a course from `s` leaves at most what stands and the course stands at nothing at
every step from the first to the `n`-th, and some `y` within what stands at the start, with what
stands at `y` at least `y` at every step, gains, weighted, more than nothing does at each step to the
`n`-th, over a horizon of at least two steps, the course holding `y` and leaving nothing draws more,
weighted, across `n + 1` steps. -/
theorem ended_outdrawn {x : Nat → Nat} (within : ∀ t, x (t + 1) ≤ G t (x t))
    (start : x 0 = s) (ended : ∀ t, t < n → x (t + 1) = 0) (reach : y ≤ G 0 s)
    (keeps : ∀ t, y ≤ G t y)
    (outgrows : ∀ t, t < n → w (t + 1) * G (t + 1) 0 + w t * y < w (t + 1) * G (t + 1) y)
    (long : 0 < n) :
    weighted w G x (n + 1) < weighted w G (holding s y n) (n + 1) :=
  have gains : ∀ t, t < n → w (t + 1) * G (t + 1) (x (t + 1)) + w t * holding s y n (t + 1) <
      w (t + 1) * G (t + 1) (holding s y n (t + 1)) + w t * x (t + 1) :=
    fun t lt => by
      rw [ended t lt, holding_before lt]
      exact outgrows t lt
  weighted_lt_of_gains within (Next.holding_within reach keeps n) start
    (holding_after (Nat.le_refl n)) (fun t lt => Nat.le_of_lt (gains t lt))
    (.inl ⟨0, long, gains 0 long⟩)

/-- A course leaving at most what stands stays at nothing after reaching it, where nothing stands at
nothing. -/
theorem stays_empty {x : Nat → Nat} (within : ∀ t, x (t + 1) ≤ G t (x t))
    (empty : ∀ t, G t 0 = 0) (ended : x 1 = 0) : ∀ t, x (t + 1) = 0
  | 0 => ended
  | t + 1 => Nat.le_antisymm (Nat.le_trans (within (t + 1))
      (Nat.le_of_eq (by rw [stays_empty within empty ended t, empty]))) (Nat.zero_le _)

/-- **No optimum ends the base at once where a level rises faster than the weighting falls.** Where
nothing stands at nothing and some `y` within what stands at the start, with what stands at `y` at
least `y` at every step, rises faster than the weighting falls at each step to the `n`-th,
`w t y < w (t + 1) (G (t + 1) y)`, over a horizon of at least two steps, with a capacity covering
what the first step draws down to `y` and what stands at `y`, no optimum of any order on the courses
open from the start that rises with the weighted draw across `n + 1` steps stands at nothing after
the first step. -/
theorem frontier_leaves {better : (Nat → Nat) → (Nat → Nat) → Prop}
    (rising : ∀ a b, weighted w G a (n + 1) < weighted w G b (n + 1) → better b a)
    (empty : ∀ t, G t 0 = 0) (outgrows : ∀ t, t < n → w t * y < w (t + 1) * G (t + 1) y)
    (reach : y ≤ G 0 s) (drawsDown : G 0 s ≤ y + k) (keeps : ∀ t, y ≤ G t y)
    (holds : ∀ t, G t y ≤ k) (long : 0 < n)
    {x : Nat → Nat} (front : Frontier (Open G k s) better x) : 0 < x 1 :=
  have nothing : ∀ t, t < n → w (t + 1) * G (t + 1) 0 + w t * y < w (t + 1) * G (t + 1) y :=
    fun t lt => by
      rw [empty]
      exact Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.zero_add _)) (outgrows t lt)
  match Nat.eq_zero_or_pos (x 1) with
  | .inr pos => pos
  | .inl ended => absurd
      (rising x _ (ended_outdrawn (fun t => (front.1.2 t).1) front.1.1
        (fun t _ => Next.stays_empty (fun t => (front.1.2 t).1) empty ended t) reach keeps nothing
        long))
      (front.2 _ (Next.holding_open reach drawsDown keeps holds
        (fun t => Nat.le_trans (Nat.le_of_eq (empty t)) (Nat.zero_le k)) long))

/-- The level a course from `s` rising as fast as what stands allows, up to `y`, stands at after `t`
steps. -/
def rise (G : Nat → Nat → Nat) (y s : Nat) : Nat → Nat
  | 0 => s
  | t + 1 => if G t (rise G y s t) ≤ y then G t (rise G y s t) else y

/-- From `s`, the course rising as fast as what stands allows up to `y` to the `n`-th step and
standing at nothing after: the course rebuilding toward `y`. -/
def rebuilding (G : Nat → Nat → Nat) (y s n : Nat) : Nat → Nat
  | 0 => s
  | t + 1 => if t < n then rise G y s (t + 1) else 0

/-- One step of the rising course. -/
theorem rise_succ (t : Nat) : rise G y s (t + 1) =
    if G t (rise G y s t) ≤ y then G t (rise G y s t) else y :=
  rfl

/-- After its start the rising course stands at most at `y`. -/
theorem rise_le (t : Nat) : rise G y s (t + 1) ≤ y :=
  match Nat.lt_or_ge y (G t (rise G y s t)) with
  | .inl over => Nat.le_of_eq ((rise_succ t).trans (if_neg (Nat.not_le_of_gt over)))
  | .inr fits => Nat.le_trans (Nat.le_of_eq ((rise_succ t).trans (if_pos fits))) fits

/-- From a start at most `y` the rising course stands at most at `y`. -/
theorem rise_le_top (low : s ≤ y) : ∀ t, rise G y s t ≤ y
  | 0 => low
  | t + 1 => rise_le t

/-- Each step of the rising course leaves at most what stands. -/
theorem rise_within (t : Nat) : rise G y s (t + 1) ≤ G t (rise G y s t) :=
  match Nat.lt_or_ge y (G t (rise G y s t)) with
  | .inl over => Nat.le_trans (Nat.le_of_eq ((rise_succ t).trans (if_neg (Nat.not_le_of_gt over))))
      (Nat.le_of_lt over)
  | .inr fits => Nat.le_of_eq ((rise_succ t).trans (if_pos fits))

/-- Where the rising course stands below `y` after a step, that step drew nothing. -/
theorem rise_of_below {t : Nat} (below : rise G y s (t + 1) < y) :
    rise G y s (t + 1) = G t (rise G y s t) :=
  match Nat.lt_or_ge y (G t (rise G y s t)) with
  | .inl over => absurd (Nat.le_of_eq ((rise_succ t).trans (if_neg (Nat.not_le_of_gt over))).symm)
      (Nat.not_le_of_gt below)
  | .inr fits => (rise_succ t).trans (if_pos fits)

/-- Once at `y`, the rising course stays there, where what stands at `y` is at least `y`. -/
theorem rise_at_top (keeps : ∀ t, y ≤ G t y) {t : Nat} (top : rise G y s t = y) :
    rise G y s (t + 1) = y :=
  Nat.le_antisymm (rise_le t)
    (match Nat.lt_or_ge y (G t (rise G y s t)) with
    | .inl over => Nat.le_of_eq ((rise_succ t).trans (if_neg (Nat.not_le_of_gt over))).symm
    | .inr fits => Nat.le_trans
        (Eq.subst (motive := fun v => y ≤ G t v) top.symm (keeps t))
        (Nat.le_of_eq ((rise_succ t).trans (if_pos fits)).symm))

/-- Where the rising course stands below `y` after two steps, it stood below `y` after one. -/
theorem rise_below_before (keeps : ∀ t, y ≤ G t y) {t : Nat}
    (below : rise G y s (t + 1 + 1) < y) : rise G y s (t + 1) < y :=
  match Nat.lt_or_ge (rise G y s (t + 1)) y with
  | .inl lt => lt
  | .inr ge => absurd (Nat.le_of_eq (rise_at_top keeps (Nat.le_antisymm (rise_le t) ge)).symm)
      (Nat.not_le_of_gt below)

/-- Once at `y`, the rising course stands there at every later step. -/
theorem rise_stays (keeps : ∀ t, y ≤ G t y) {j : Nat} (top : rise G y s j = y) :
    ∀ i, rise G y s (j + i) = y
  | 0 => top
  | i + 1 => rise_at_top keeps (rise_stays keeps top i)

/-- **Nothing open rises faster.** Where what stands rises with the level below `y` and what stands
at `y` is at least `y`, every course from `s` at most `y` whose steps each leave at most what stands
stands, at each step, at or below the rising course, or the rising course stands at `y`. -/
theorem le_rise {x : Nat → Nat} (within : ∀ t, x (t + 1) ≤ G t (x t)) (start : x 0 = s)
    (low : s ≤ y) (grows : ∀ t z z', z ≤ z' → z' ≤ y → G t z ≤ G t z')
    (keeps : ∀ t, y ≤ G t y) :
    ∀ t, x t ≤ rise G y s t ∨ rise G y s t = y
  | 0 => .inl (Nat.le_of_eq start)
  | t + 1 => match le_rise within start low grows keeps t with
    | .inl le => match Nat.lt_or_ge y (G t (rise G y s t)) with
      | .inl over => .inr ((rise_succ t).trans (if_neg (Nat.not_le_of_gt over)))
      | .inr fits => .inl (Nat.le_trans (within t)
          (Nat.le_trans (grows t _ _ le (rise_le_top low t))
            (Nat.le_of_eq ((rise_succ t).trans (if_pos fits)).symm)))
    | .inr top => .inr (rise_at_top keeps top)

/-- The rebuilding course stands at the rising course's level from the first step to the `n`-th. -/
theorem rebuilding_before {t : Nat} (before : t < n) :
    rebuilding G y s n (t + 1) = rise G y s (t + 1) :=
  if_pos before

/-- The rebuilding course stands at nothing after the `n`-th step. -/
theorem rebuilding_after {t : Nat} (after : n ≤ t) : rebuilding G y s n (t + 1) = 0 :=
  if_neg (Nat.not_lt_of_ge after)

/-- To the `n`-th step the rebuilding course stands where the rising course does. -/
theorem rebuilding_at : ∀ {t : Nat}, t ≤ n → rebuilding G y s n t = rise G y s t
  | 0, _ => rfl
  | _ + 1, le => rebuilding_before le

/-- Each step of the rebuilding course leaves at most what stands. -/
theorem rebuilding_within (t : Nat) :
    rebuilding G y s n (t + 1) ≤ G t (rebuilding G y s n t) :=
  match Nat.lt_or_ge t n with
  | .inl lt => Nat.le_trans (Nat.le_of_eq (rebuilding_before lt))
      (Eq.subst (motive := fun v => rise G y s (t + 1) ≤ G t v)
        (rebuilding_at (Nat.le_of_lt lt)).symm (rise_within t))
  | .inr ge => Nat.le_trans (Nat.le_of_eq (rebuilding_after ge)) (Nat.zero_le _)

/-- At each step what stands at the rebuilding course is within a capacity covering what stands at
`y` and what stands at nothing at every step, from a start at most `y`, where what stands rises with
the level below `y`. -/
theorem rebuilding_le_cap (low : s ≤ y) (grows : ∀ t z z', z ≤ z' → z' ≤ y → G t z ≤ G t z')
    (holds : ∀ t, G t y ≤ k) (rests : ∀ t, G t 0 ≤ k) :
    ∀ t, G t (rebuilding G y s n t) ≤ k
  | 0 => Nat.le_trans (grows 0 _ _ low (Nat.le_refl y)) (holds 0)
  | t + 1 => match Nat.lt_or_ge t n with
    | .inl lt => Eq.subst (motive := fun v => G (t + 1) v ≤ k) (rebuilding_before lt).symm
        (Nat.le_trans (grows (t + 1) _ _ (rise_le t) (Nat.le_refl y)) (holds (t + 1)))
    | .inr ge => Eq.subst (motive := fun v => G (t + 1) v ≤ k) (rebuilding_after ge).symm
        (rests (t + 1))

/-- **The rebuilding course is open**, from a start at most `y`, where what stands rises with the
level below `y`, with a capacity covering what stands at `y` and at nothing at every step. -/
theorem rebuilding_open (low : s ≤ y) (grows : ∀ t z z', z ≤ z' → z' ≤ y → G t z ≤ G t z')
    (holds : ∀ t, G t y ≤ k) (rests : ∀ t, G t 0 ≤ k) : Open G k s (rebuilding G y s n) :=
  ⟨rfl, fun t => ⟨rebuilding_within t,
    Nat.le_trans (Nat.sub_le _ _) (rebuilding_le_cap low grows holds rests t)⟩⟩

/-- **The rebuilding course gains the most against every open course**, from a start at most `y`,
where what stands rises with the level below `y`, what stands at `y` is at least `y`, and, at each
step to the `n`-th, the weighted gain rises with the level up to `y` and is greatest at `y`. -/
theorem rebuilding_gainsMost (low : s ≤ y) (grows : ∀ t z z', z ≤ z' → z' ≤ y → G t z ≤ G t z')
    (keeps : ∀ t, y ≤ G t y)
    (rises : ∀ t, t < n → ∀ z z', z ≤ z' → z' ≤ y →
      w (t + 1) * G (t + 1) z + w t * z' ≤ w (t + 1) * G (t + 1) z' + w t * z)
    (top : ∀ t, t < n → ∀ z,
      w (t + 1) * G (t + 1) z + w t * y ≤ w (t + 1) * G (t + 1) y + w t * z) :
    GainsMost w G k s n (rebuilding G y s n) :=
  fun x opens t lt =>
    Eq.subst (motive := fun v => w (t + 1) * G (t + 1) (x (t + 1)) + w t * v ≤
        w (t + 1) * G (t + 1) v + w t * x (t + 1)) (rebuilding_before lt).symm
      (match le_rise (fun t => (opens.2 t).1) opens.1 low grows keeps (t + 1) with
      | .inl le => rises t lt _ _ le (rise_le t)
      | .inr at_top => Eq.subst (motive := fun v => w (t + 1) * G (t + 1) (x (t + 1)) +
          w t * v ≤ w (t + 1) * G (t + 1) v + w t * x (t + 1)) at_top.symm (top t lt (x (t + 1))))

/-- **The rebuilding course is an optimum**, under the premises of `rebuilding_gainsMost`, with a
capacity covering what stands at `y` and at nothing at every step: of the order by the weighted draw
across `n + 1` steps, among the courses open from `s`. -/
theorem rebuilding_frontier (low : s ≤ y) (grows : ∀ t z z', z ≤ z' → z' ≤ y → G t z ≤ G t z')
    (keeps : ∀ t, y ≤ G t y)
    (rises : ∀ t, t < n → ∀ z z', z ≤ z' → z' ≤ y →
      w (t + 1) * G (t + 1) z + w t * z' ≤ w (t + 1) * G (t + 1) z' + w t * z)
    (top : ∀ t, t < n → ∀ z,
      w (t + 1) * G (t + 1) z + w t * y ≤ w (t + 1) * G (t + 1) y + w t * z)
    (holds : ∀ t, G t y ≤ k) (rests : ∀ t, G t 0 ≤ k) :
    Frontier (Open G k s) (fun b a => weighted w G a (n + 1) < weighted w G b (n + 1))
      (rebuilding G y s n) :=
  frontier_of_gainsMost (rebuilding_open low grows holds rests) (rebuilding_after (Nat.le_refl n))
    (rebuilding_gainsMost low grows keeps rises top)

/-- **Every optimum rebuilds.** Under the premises of `rebuilding_frontier`, where the weighted gain
rises strictly with the level below `y`, every optimum of every order on the courses open from `s`
that rises with the weighted draw across `n + 1` steps stands at the rising course's level at every
step from the first to the `n`-th where that level is below `y`, and draws nothing at the step
before: it rebuilds as fast as what stands allows. -/
theorem frontier_rebuilds {better : (Nat → Nat) → (Nat → Nat) → Prop}
    (rising : ∀ a b, weighted w G a (n + 1) < weighted w G b (n + 1) → better b a)
    (low : s ≤ y) (grows : ∀ t z z', z ≤ z' → z' ≤ y → G t z ≤ G t z')
    (keeps : ∀ t, y ≤ G t y)
    (rises : ∀ t, t < n → ∀ z z', z ≤ z' → z' ≤ y →
      w (t + 1) * G (t + 1) z + w t * z' ≤ w (t + 1) * G (t + 1) z' + w t * z)
    (strictly : ∀ t, t < n → ∀ z z', z < z' → z' ≤ y →
      w (t + 1) * G (t + 1) z + w t * z' < w (t + 1) * G (t + 1) z' + w t * z)
    (top : ∀ t, t < n → ∀ z,
      w (t + 1) * G (t + 1) z + w t * y ≤ w (t + 1) * G (t + 1) y + w t * z)
    (holds : ∀ t, G t y ≤ k) (rests : ∀ t, G t 0 ≤ k) {x : Nat → Nat}
    (front : Frontier (Open G k s) better x) :
    ∀ t, t < n → rise G y s (t + 1) < y →
      x (t + 1) = rise G y s (t + 1) ∧ x (t + 1) = G t (x t) :=
  have gains := (frontier_gains_of_most rising (rebuilding_open low grows holds rests)
    (rebuilding_after (Nat.le_refl n)) (rebuilding_gainsMost low grows keeps rises top) front).2
  have stands : ∀ t, t < n → rise G y s (t + 1) < y → x (t + 1) = rise G y s (t + 1) :=
    fun t lt below =>
      have same := Eq.subst (motive := fun v => w (t + 1) * G (t + 1) (x (t + 1)) + w t * v =
        w (t + 1) * G (t + 1) v + w t * x (t + 1)) (rebuilding_before lt) (gains t lt)
      match le_rise (fun t => (front.1.2 t).1) front.1.1 low grows keeps (t + 1) with
      | .inr at_top => absurd (Nat.le_of_eq at_top.symm) (Nat.not_le_of_gt below)
      | .inl le => match Nat.lt_or_ge (x (t + 1)) (rise G y s (t + 1)) with
        | .inl lt' => absurd same (Nat.ne_of_lt (strictly t lt _ _ lt' (rise_le t)))
        | .inr ge => Nat.le_antisymm le ge
  fun t lt below =>
    have before : x t = rise G y s t := match t, lt, below with
      | 0, _, _ => front.1.1
      | j + 1, lt, below => stands j (Nat.lt_of_succ_lt lt) (rise_below_before keeps below)
    ⟨stands t lt below, (stands t lt below).trans ((rise_of_below below).trans
      (congrArg (G t) before.symm))⟩

/-- **Every optimum stands at `y` once the rising course reaches it.** Under the premises of
`rebuilding_frontier`, where `y` gains, weighted, more than every other level at each step to the
`n`-th, every optimum of every order on the courses open from `s` that rises with the weighted draw
across `n + 1` steps stands at `y` at every step from the first to the `n`-th where the rising
course does. -/
theorem frontier_rebuilt {better : (Nat → Nat) → (Nat → Nat) → Prop}
    (rising : ∀ a b, weighted w G a (n + 1) < weighted w G b (n + 1) → better b a)
    (low : s ≤ y) (grows : ∀ t z z', z ≤ z' → z' ≤ y → G t z ≤ G t z')
    (keeps : ∀ t, y ≤ G t y)
    (rises : ∀ t, t < n → ∀ z z', z ≤ z' → z' ≤ y →
      w (t + 1) * G (t + 1) z + w t * z' ≤ w (t + 1) * G (t + 1) z' + w t * z)
    (above : ∀ t, t < n → ∀ z, z ≠ y →
      w (t + 1) * G (t + 1) z + w t * y < w (t + 1) * G (t + 1) y + w t * z)
    (holds : ∀ t, G t y ≤ k) (rests : ∀ t, G t 0 ≤ k) {x : Nat → Nat}
    (front : Frontier (Open G k s) better x) :
    ∀ t, t < n → rise G y s (t + 1) = y → x (t + 1) = y :=
  have top : ∀ t, t < n → ∀ z,
      w (t + 1) * G (t + 1) z + w t * y ≤ w (t + 1) * G (t + 1) y + w t * z :=
    fun t lt z => match Nat.decEq z y with
    | isTrue same => Eq.subst (motive := fun v => w (t + 1) * G (t + 1) v + w t * y ≤
        w (t + 1) * G (t + 1) y + w t * v) same.symm (Nat.le_refl _)
    | isFalse other => Nat.le_of_lt (above t lt z other)
  have gains := (frontier_gains_of_most rising (rebuilding_open low grows holds rests)
    (rebuilding_after (Nat.le_refl n)) (rebuilding_gainsMost low grows keeps rises top) front).2
  fun t lt at_top =>
    have same := Eq.subst (motive := fun v => w (t + 1) * G (t + 1) (x (t + 1)) + w t * v =
      w (t + 1) * G (t + 1) v + w t * x (t + 1)) ((rebuilding_before lt).trans at_top) (gains t lt)
    match Nat.decEq (x (t + 1)) y with
    | isTrue e => e
    | isFalse other => absurd same (Nat.ne_of_lt (above t lt _ other))

end Next

end Optimum

namespace Web

namespace Next

open Optimum.Next

variable {W : Web F C} {c : C} {f : F} {w : Nat → Nat} {G : Nat → Nat → Nat} {k s y m n : Nat}
  {better : (Nat → Nat) → (Nat → Nat) → Prop}

/-- **A dependence above every level of greatest weighted gain is broken at the first step.** Under
the premises of `Optimum.Next.frontier_below`, over a horizon of at least two steps, with a
formation depending on the condition at the start, met there, and needing at least `m`: every
optimum, among the open courses, of every order rising with the weighted draw breaks the dependence
at the first step. -/
theorem frontier_broken
    (rising : ∀ a b, weighted w G a (n + 1) < weighted w G b (n + 1) → better b a)
    {h : Nat → Nat} (opens : Open G k s h) (ends : h (n + 1) = 0)
    (greatest : ∀ t, t < n → ∀ z, w (t + 1) * G (t + 1) z + w t * h (t + 1) ≤
      w (t + 1) * G (t + 1) (h (t + 1)) + w t * z)
    (above : ∀ t, t < n → ∀ z, m ≤ z → w (t + 1) * G (t + 1) z + w t * h (t + 1) <
      w (t + 1) * G (t + 1) (h (t + 1)) + w t * z)
    (long : 0 < n) (front : Frontier (Open G k s) better fun t => W.level t c)
    (depends : W.requires 0 f c) (met : W.need 0 f c ≤ W.level 0 c) (need : m ≤ W.need 0 f c) :
    W.Broken 0 f c :=
  ⟨depends, met, Nat.lt_of_lt_of_le (Optimum.Next.frontier_below rising opens ends greatest
    above front 0 long) need⟩

/-- **A weighting falling faster than what stands rises ends the condition at once.** Under the
premises of `Optimum.Next.frontier_exhausts`, every optimum, among the open courses, of every order
rising with the weighted draw leaves the condition at nothing at every step from the first to the
`n`-th, and breaks at the first step every dependence on it with a positive need, met at the
start. -/
theorem frontier_exhausts
    (rising : ∀ a b, weighted w G a (n + 1) < weighted w G b (n + 1) → better b a)
    (strictly : ∀ t, t < n → ∀ z, 0 < z → w (t + 1) * G (t + 1) z < w t * z)
    (drawsDown : G 0 s ≤ k) (rests : ∀ t, G t 0 ≤ k) (long : 0 < n)
    (front : Frontier (Open G k s) better fun t => W.level t c)
    (depends : W.requires 0 f c) (met : W.need 0 f c ≤ W.level 0 c) (needs : 0 < W.need 0 f c) :
    W.Broken 0 f c ∧ ∀ t, t < n → W.level (t + 1) c = 0 :=
  have ended := Optimum.Next.frontier_exhausts rising strictly drawsDown rests long front
  ⟨⟨depends, met, Nat.lt_of_le_of_lt (Nat.le_of_eq (ended 0 long)) needs⟩, ended⟩

/-- **Where a level rises faster than the weighting falls, no optimum ends the condition at once.**
Under the premises of `Optimum.Next.frontier_leaves`, every optimum, among the open courses, of
every order rising with the weighted draw leaves the condition above nothing after the first
step. -/
theorem frontier_leaves
    (rising : ∀ a b, weighted w G a (n + 1) < weighted w G b (n + 1) → better b a)
    (empty : ∀ t, G t 0 = 0) (outgrows : ∀ t, t < n → w t * y < w (t + 1) * G (t + 1) y)
    (reach : y ≤ G 0 s) (drawsDown : G 0 s ≤ y + k) (keeps : ∀ t, y ≤ G t y)
    (holds : ∀ t, G t y ≤ k) (long : 0 < n)
    (front : Frontier (Open G k s) better fun t => W.level t c) : 0 < W.level 1 c :=
  Optimum.Next.frontier_leaves rising empty outgrows reach drawsDown keeps holds long front

/-- **Every optimum rebuilds the condition and restores what that level meets.** Under the premises
of `Optimum.Next.frontier_rebuilds`, every optimum, among the open courses, of every order rising
with the weighted draw leaves the condition at the rising course's level, drawing nothing before it,
at every step from the first to the `n`-th where that level is below `y`; and every dependence on
the condition, as it stands at the start, whose need that level meets by the `j + 1`-th step is
restored within `j + 1` steps. -/
theorem frontier_rebuilds
    (rising : ∀ a b, weighted w G a (n + 1) < weighted w G b (n + 1) → better b a)
    (low : s ≤ y) (grows : ∀ t z z', z ≤ z' → z' ≤ y → G t z ≤ G t z')
    (keeps : ∀ t, y ≤ G t y)
    (rises : ∀ t, t < n → ∀ z z', z ≤ z' → z' ≤ y →
      w (t + 1) * G (t + 1) z + w t * z' ≤ w (t + 1) * G (t + 1) z' + w t * z)
    (strictly : ∀ t, t < n → ∀ z z', z < z' → z' ≤ y →
      w (t + 1) * G (t + 1) z + w t * z' < w (t + 1) * G (t + 1) z' + w t * z)
    (top : ∀ t, t < n → ∀ z,
      w (t + 1) * G (t + 1) z + w t * y ≤ w (t + 1) * G (t + 1) y + w t * z)
    (holds : ∀ t, G t y ≤ k) (rests : ∀ t, G t 0 ≤ k)
    (front : Frontier (Open G k s) better fun t => W.level t c) :
    (∀ t, t < n → Optimum.Next.rise G y s (t + 1) < y →
      W.level (t + 1) c = Optimum.Next.rise G y s (t + 1) ∧
        W.level (t + 1) c = G t (W.level t c)) ∧
    ∀ f j, j < n → Optimum.Next.rise G y s (j + 1) < y →
      W.need 0 f c ≤ Optimum.Next.rise G y s (j + 1) → W.RestoredWithin (j + 1) 0 f c :=
  have stands := Optimum.Next.frontier_rebuilds rising low grows keeps rises strictly top holds
    rests front
  ⟨stands, fun _ j lt below meets => ⟨j + 1, Nat.succ_pos j, Nat.le_refl _,
    Nat.le_trans meets (Nat.le_of_eq ((stands j lt below).1.symm.trans
      (congrArg (W.level · c) (Nat.zero_add (j + 1)).symm)))⟩⟩

end Next

end Web

/-! ## An order weighting later draws less

Above, every step's draw counts alike. Here the draw of the step from `t` is weighted by `w t`, any
weighting, as an order weighting later draws less does. What a course could draw at a step, with
what it drew before, all weighted, changes from one step to the next by what the level it leaves
gains: that level with its renewal weighted at the next step, against it held, weighted at this
one. So against an open course leaving nothing whose level at each step gains the most, every
optimum of every order rising with the weighted draw gains at each step what that course's level
gains and leaves nothing weighted at the end, and that course is an optimum; the course holding a
level of greatest weighted gain at every step is a case. With every weight one the gain of a level
is its renewal, and a level of greatest gain one of greatest renewal (above). Where the weighting
falls faster than every positive level renews, `w (t + 1) (z + R z) < w t z`, nothing is the only
level of greatest gain: every optimum draws its own base to nothing at the first step, breaking
every dependence on it; where some level within reach renews faster than the weighting falls, the
course holding it outdraws every course ending the base at once, and no optimum ends it at the
first step. -/

namespace Optimum

/-- What a course of levels `x` draws across `n` steps where `R` gives at each level, the draw of
the step from `t` weighted by `w t`. -/
def weightedOver (w R : Nat → Nat) (x : Nat → Nat) (n : Nat) : Nat :=
  Next.weighted w (fun _ z => z + R z) x n

variable {w R : Nat → Nat} {k s y m n : Nat}

/-- **A course gaining the most against every open course.** At each step to the `n`-th the level
`h` leaves gains, weighted, at least what the level any course open from `s` leaves there does. -/
def GainsMost (w R : Nat → Nat) (k s n : Nat) (h : Nat → Nat) : Prop :=
  Next.GainsMost w (fun _ z => z + R z) k s n h

/-- A course whose level gains at each step to the `n`-th at least what any level does gains the
most against every open course. -/
theorem gainsMost_of_greatest {h : Nat → Nat}
    (greatest : ∀ t, t < n → ∀ z, w (t + 1) * (z + R z) + w t * h (t + 1) ≤
      w (t + 1) * (h (t + 1) + R (h (t + 1))) + w t * z) : GainsMost w R k s n h :=
  Next.gainsMost_of_greatest (G := fun _ z => z + R z) greatest

/-- **A course gaining the most against every open course is an optimum.** Where an open course from
`s` leaves nothing at the last step and gains the most against every open course, it is an optimum,
among the open courses, of the order by the weighted draw across `n + 1` steps. -/
theorem frontier_of_gainsMost {h : Nat → Nat} (opens : OpenCourse R k s h) (ends : h (n + 1) = 0)
    (most : GainsMost w R k s n h) :
    Frontier (OpenCourse R k s)
      (fun b a => weightedOver w R a (n + 1) < weightedOver w R b (n + 1)) h :=
  Next.frontier_of_gainsMost (G := fun _ z => z + R z) opens ends most

/-- **Every optimum gains what a course gaining the most gains, and leaves nothing weighted.** Under
the premises of `frontier_of_gainsMost`, every optimum of every order on the courses open from the
start that rises with the weighted draw across `n + 1` steps leaves, weighted at the last step,
nothing, and at each step to the `n`-th leaves a level gaining what that course's level gains. -/
theorem frontier_gains_of_most {better : (Nat → Nat) → (Nat → Nat) → Prop}
    (rising : ∀ a b, weightedOver w R a (n + 1) < weightedOver w R b (n + 1) → better b a)
    {h : Nat → Nat} (opens : OpenCourse R k s h) (ends : h (n + 1) = 0)
    (most : GainsMost w R k s n h) {x : Nat → Nat} (front : Frontier (OpenCourse R k s) better x) :
    w n * x (n + 1) = 0 ∧ ∀ t, t < n →
      w (t + 1) * (x (t + 1) + R (x (t + 1))) + w t * h (t + 1) =
        w (t + 1) * (h (t + 1) + R (h (t + 1))) + w t * x (t + 1) :=
  Next.frontier_gains_of_most (G := fun _ z => z + R z) rising opens ends most front

/-- **A course of greatest weighted gain is an optimum.** Where an open course from `s` leaves
nothing at the last step and the level it leaves at each step to the `n`-th gains, weighted, at
least what any level does, it is an optimum, among the open courses, of the order by the weighted
draw across `n + 1` steps: the case of `frontier_of_gainsMost`. -/
theorem weighted_frontier {h : Nat → Nat} (opens : OpenCourse R k s h) (ends : h (n + 1) = 0)
    (greatest : ∀ t, t < n → ∀ z, w (t + 1) * (z + R z) + w t * h (t + 1) ≤
      w (t + 1) * (h (t + 1) + R (h (t + 1))) + w t * z) :
    Frontier (OpenCourse R k s)
      (fun b a => weightedOver w R a (n + 1) < weightedOver w R b (n + 1)) h :=
  frontier_of_gainsMost opens ends (gainsMost_of_greatest greatest)

/-- **Every optimum gains, at each step, what a course of greatest weighted gain gains, and leaves
nothing weighted.** Under the premises of `weighted_frontier`, every optimum of every order on the
courses open from the start that rises with the weighted draw across `n + 1` steps leaves, weighted
at the last step, nothing, and at each step to the `n`-th leaves a level gaining what the course of
greatest gain's level gains: the case of `frontier_gains_of_most`. -/
theorem frontier_gains_weighted {better : (Nat → Nat) → (Nat → Nat) → Prop}
    (rising : ∀ a b, weightedOver w R a (n + 1) < weightedOver w R b (n + 1) → better b a)
    {h : Nat → Nat} (opens : OpenCourse R k s h) (ends : h (n + 1) = 0)
    (greatest : ∀ t, t < n → ∀ z, w (t + 1) * (z + R z) + w t * h (t + 1) ≤
      w (t + 1) * (h (t + 1) + R (h (t + 1))) + w t * z)
    {x : Nat → Nat} (front : Frontier (OpenCourse R k s) better x) :
    w n * x (n + 1) = 0 ∧ ∀ t, t < n →
      w (t + 1) * (x (t + 1) + R (x (t + 1))) + w t * h (t + 1) =
        w (t + 1) * (h (t + 1) + R (h (t + 1))) + w t * x (t + 1) :=
  frontier_gains_of_most rising opens ends (gainsMost_of_greatest greatest) front

/-- **Every optimum stands below a need above every level of greatest weighted gain.** Under the
premises of `weighted_frontier`, where every level at or above `m` gains, weighted, less than the
course of greatest gain's level at each step to the `n`-th, every optimum of every order rising
with the weighted draw stands below `m` at every step from the first to the `n`-th. -/
theorem frontier_below_weighted {better : (Nat → Nat) → (Nat → Nat) → Prop}
    (rising : ∀ a b, weightedOver w R a (n + 1) < weightedOver w R b (n + 1) → better b a)
    {h : Nat → Nat} (opens : OpenCourse R k s h) (ends : h (n + 1) = 0)
    (greatest : ∀ t, t < n → ∀ z, w (t + 1) * (z + R z) + w t * h (t + 1) ≤
      w (t + 1) * (h (t + 1) + R (h (t + 1))) + w t * z)
    (above : ∀ t, t < n → ∀ z, m ≤ z → w (t + 1) * (z + R z) + w t * h (t + 1) <
      w (t + 1) * (h (t + 1) + R (h (t + 1))) + w t * z)
    {x : Nat → Nat} (front : Frontier (OpenCourse R k s) better x) :
    ∀ t, t < n → x (t + 1) < m :=
  Next.frontier_below (G := fun _ z => z + R z) rising opens ends greatest above front

/-- The course holding `y` and leaving nothing is open over a horizon of at least two steps, with a
capacity covering what the first step draws down to `y`, `y` with its renewal, and what is given at
nothing. -/
theorem holding_open_at (reach : y ≤ s + R s) (drawsDown : s + R s ≤ y + k) (holds : y + R y ≤ k)
    (rests : R 0 ≤ k) (long : 0 < n) : OpenCourse R k s (holding s y n) :=
  Next.holding_open (G := fun _ z => z + R z) reach drawsDown (fun _ => Nat.le_add_right y (R y))
    (fun _ => holds) (fun _ => Nat.le_trans (Nat.le_of_eq (Nat.zero_add (R 0))) rests) long

/-- **The course holding a level of greatest weighted gain is an optimum**, where `y` is within the
start with what is given there and gains, weighted, at each step to the `n`-th at least what any
level does, over a horizon of at least two steps, with a capacity covering what the first step
draws down to `y`, `y` with its renewal, and what is given at nothing: the case of
`weighted_frontier`. -/
theorem weighted_holding_frontier
    (greatest : ∀ t, t < n → ∀ z, w (t + 1) * (z + R z) + w t * y ≤ w (t + 1) * (y + R y) + w t * z)
    (reach : y ≤ s + R s) (drawsDown : s + R s ≤ y + k) (holds : y + R y ≤ k) (rests : R 0 ≤ k)
    (long : 0 < n) :
    Frontier (OpenCourse R k s)
      (fun b a => weightedOver w R a (n + 1) < weightedOver w R b (n + 1)) (holding s y n) :=
  weighted_frontier (holding_open_at reach drawsDown holds rests long)
    (holding_after (Nat.le_refl n))
    (holding_gains (P := fun t v => ∀ z, w (t + 1) * (z + R z) + w t * v ≤
      w (t + 1) * (v + R v) + w t * z) greatest)

/-- **The course ending the base at once is an optimum** where the weighting falls at least as fast
as every positive level renews, over a horizon of at least two steps, with a capacity covering the
start with what is given there and what is given at nothing. -/
theorem exhausting_frontier
    (outpaced : ∀ t, t < n → ∀ z, 0 < z → w (t + 1) * (z + R z) ≤ w t * z)
    (drawsDown : s + R s ≤ k) (rests : R 0 ≤ k) (long : 0 < n) :
    Frontier (OpenCourse R k s)
      (fun b a => weightedOver w R a (n + 1) < weightedOver w R b (n + 1)) (holding s 0 n) :=
  Next.exhausting_frontier (G := fun _ z => z + R z) outpaced drawsDown (fun _ => Nat.le_trans
    (Nat.le_of_eq (Nat.zero_add (R 0))) rests) long

/-- **A weighting falling faster than every level renews ends the base at once.** Where the
weighting falls faster than every positive level renews at each step to the `n`-th, `w (t + 1)`
on a level with its renewal less than `w t` on it held, over a horizon of at least two steps, with
a capacity covering the start with what is given there and what is given at nothing, every optimum
of every order on the courses open from the start that rises with the weighted draw across `n + 1`
steps stands at nothing at every step from the first to the `n`-th. -/
theorem frontier_exhausts {better : (Nat → Nat) → (Nat → Nat) → Prop}
    (rising : ∀ a b, weightedOver w R a (n + 1) < weightedOver w R b (n + 1) → better b a)
    (strictly : ∀ t, t < n → ∀ z, 0 < z → w (t + 1) * (z + R z) < w t * z)
    (drawsDown : s + R s ≤ k) (rests : R 0 ≤ k) (long : 0 < n) {x : Nat → Nat}
    (front : Frontier (OpenCourse R k s) better x) : ∀ t, t < n → x (t + 1) = 0 :=
  Next.frontier_exhausts (G := fun _ z => z + R z) rising strictly drawsDown (fun _ => Nat.le_trans
    (Nat.le_of_eq (Nat.zero_add (R 0))) rests) long front

/-- **No optimum ends the base at once where a level renews faster than the weighting falls.**
Where nothing is given at nothing and some `y` within the start with what is given there renews
faster than the weighting falls at each step to the `n`-th, `w t y < w (t + 1) (y + R y)`, over a
horizon of at least two steps, with a capacity covering what the first step draws down to `y` and
`y` with its renewal, no optimum of any order on the courses open from the start that rises with
the weighted draw across `n + 1` steps stands at nothing after the first step. -/
theorem frontier_leaves {better : (Nat → Nat) → (Nat → Nat) → Prop}
    (rising : ∀ a b, weightedOver w R a (n + 1) < weightedOver w R b (n + 1) → better b a)
    (empty : R 0 = 0) (outgrows : ∀ t, t < n → w t * y < w (t + 1) * (y + R y))
    (reach : y ≤ s + R s) (drawsDown : s + R s ≤ y + k) (holds : y + R y ≤ k) (long : 0 < n)
    {x : Nat → Nat} (front : Frontier (OpenCourse R k s) better x) : 0 < x 1 :=
  Next.frontier_leaves (G := fun _ z => z + R z) rising (fun _ => (Nat.zero_add (R 0)).trans empty)
    outgrows reach drawsDown (fun _ => Nat.le_add_right y (R y)) (fun _ => holds) long front

end Optimum

namespace Web

open Optimum

variable {W : Web F C} {c : C} {f : F} {w R : Nat → Nat} {k s y m n : Nat}
  {better : (Nat → Nat) → (Nat → Nat) → Prop}

/-- **A dependence above every level of greatest weighted gain is broken at the first step.**
Under the premises of `Optimum.frontier_below_weighted`, over a horizon of at least two steps, with
a formation depending on the condition at the start, met there, and needing at least `m`: every
optimum, among the open courses, of every order rising with the weighted draw breaks the dependence
at the first step. -/
theorem frontier_broken_weighted
    (rising : ∀ a b, weightedOver w R a (n + 1) < weightedOver w R b (n + 1) → better b a)
    {h : Nat → Nat} (opens : OpenCourse R k s h) (ends : h (n + 1) = 0)
    (greatest : ∀ t, t < n → ∀ z, w (t + 1) * (z + R z) + w t * h (t + 1) ≤
      w (t + 1) * (h (t + 1) + R (h (t + 1))) + w t * z)
    (above : ∀ t, t < n → ∀ z, m ≤ z → w (t + 1) * (z + R z) + w t * h (t + 1) <
      w (t + 1) * (h (t + 1) + R (h (t + 1))) + w t * z)
    (long : 0 < n) (front : Frontier (OpenCourse R k s) better fun t => W.level t c)
    (depends : W.requires 0 f c) (met : W.need 0 f c ≤ W.level 0 c) (need : m ≤ W.need 0 f c) :
    W.Broken 0 f c :=
  ⟨depends, met, Nat.lt_of_lt_of_le (Optimum.frontier_below_weighted rising opens ends greatest
    above front 0 long) need⟩

/-- **A weighting falling faster than every level renews ends the condition at once.** Under the
premises of `Optimum.frontier_exhausts`, every optimum, among the open courses, of every order
rising with the weighted draw leaves the condition at nothing at every step from the first to the
`n`-th, and breaks at the first step every dependence on it with a positive need, met at the
start. -/
theorem frontier_exhausts
    (rising : ∀ a b, weightedOver w R a (n + 1) < weightedOver w R b (n + 1) → better b a)
    (strictly : ∀ t, t < n → ∀ z, 0 < z → w (t + 1) * (z + R z) < w t * z)
    (drawsDown : s + R s ≤ k) (rests : R 0 ≤ k) (long : 0 < n)
    (front : Frontier (OpenCourse R k s) better fun t => W.level t c)
    (depends : W.requires 0 f c) (met : W.need 0 f c ≤ W.level 0 c) (needs : 0 < W.need 0 f c) :
    W.Broken 0 f c ∧ ∀ t, t < n → W.level (t + 1) c = 0 :=
  have ended := Optimum.frontier_exhausts rising strictly drawsDown rests long front
  ⟨⟨depends, met, Nat.lt_of_le_of_lt (Nat.le_of_eq (ended 0 long)) needs⟩, ended⟩

/-- **Where a level renews faster than the weighting falls, no optimum ends the condition at
once.** Under the premises of `Optimum.frontier_leaves`, every optimum, among the open courses, of
every order rising with the weighted draw leaves the condition above nothing after the first
step. -/
theorem frontier_leaves
    (rising : ∀ a b, weightedOver w R a (n + 1) < weightedOver w R b (n + 1) → better b a)
    (empty : R 0 = 0) (outgrows : ∀ t, t < n → w t * y < w (t + 1) * (y + R y))
    (reach : y ≤ s + R s) (drawsDown : s + R s ≤ y + k) (holds : y + R y ≤ k) (long : 0 < n)
    (front : Frontier (OpenCourse R k s) better fun t => W.level t c) : 0 < W.level 1 c :=
  Optimum.frontier_leaves rising empty outgrows reach drawsDown holds long front

end Web

namespace Optimum

namespace Holding

open Diversion

/-- Under the logistic law a level renews at most itself. -/
theorem logistic_le_self : ∀ z, logistic z ≤ z
  | 0 => Nat.le_refl 0
  | 1 => Nat.le_refl 1
  | z + 2 => Nat.le_trans (Nat.le_of_eq (logistic_beyond z)) (Nat.zero_le _)

/-- Under the logistic law, where a weight `a` is at least twice `b`, a positive level gains,
weighted by `b` at the next step, at most what it does held, weighted by `a`. -/
theorem logistic_outpaced_le {a b : Nat} (steep : 2 * b ≤ a) :
    ∀ z, 0 < z → b * (z + logistic z) ≤ a * z :=
  fun z _ => calc b * (z + logistic z) ≤ b * (z + z) :=
        Nat.mul_le_mul_left b (Nat.add_le_add_left (logistic_le_self z) z)
    _ = 2 * b * z := by rw [Nat.mul_add, ← Nat.two_mul, mul_assoc_nat]
    _ ≤ a * z := Nat.mul_le_mul_right z steep

/-- Under the logistic law, where a weight `a` is more than twice `b`, a positive level gains,
weighted by `b` at the next step, less than what it does held, weighted by `a`. -/
theorem logistic_outpaced {a b : Nat} (steep : 2 * b < a) :
    ∀ z, 0 < z → b * (z + logistic z) < a * z :=
  fun z pos => Nat.lt_of_le_of_lt (logistic_outpaced_le (Nat.le_refl _) z pos)
    (match le_dest (show 1 ≤ z from pos) with
    | ⟨i, split⟩ => by
      rw [split, Nat.add_comm 1 i, Nat.mul_succ, Nat.mul_succ]
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right i (Nat.le_of_lt steep)) steep)

/-- Under the logistic law, with a weight `a` at a step at least `b` at the next, a level of two or
more gains, weighted, with `a` to spare, at most what one gains. -/
theorem logistic_beyond_gain {a b : Nat} (falls : b ≤ a) (z : Nat) :
    b * (z + 2 + logistic (z + 2)) + a * 1 + a ≤ b * (1 + logistic 1) + a * (z + 2) := by
  rw [logistic_beyond z, Nat.add_zero, Nat.mul_one]
  show b * (z + 2) + a + a ≤ b * 2 + a * (z + 2)
  rw [Nat.mul_add b z 2, Nat.mul_add a z 2, Nat.mul_two a, Nat.add_assoc (b * z + b * 2) a a,
    Nat.add_comm (b * z) (b * 2), Nat.add_assoc (b * 2) (b * z) (a + a)]
  exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right z falls) (a + a)) (b * 2)

/-- **One gains the most under the logistic law** where the weight falls by at most half a step:
with `b ≤ a ≤ 2 b`, no level gains, weighted, more than one does. -/
theorem logistic_gain_le {a b : Nat} (falls : b ≤ a) (gentle : a ≤ 2 * b) :
    ∀ z, b * (z + logistic z) + a * 1 ≤ b * (1 + logistic 1) + a * z
  | 0 => by
    show b * 0 + a * 1 ≤ b * 2 + a * 0
    rw [Nat.mul_zero b, Nat.mul_zero a, Nat.zero_add, Nat.add_zero, Nat.mul_one, Nat.mul_comm b 2]
    exact gentle
  | 1 => Nat.le_refl _
  | z + 2 => Nat.le_trans (Nat.le_add_right _ a) (logistic_beyond_gain falls z)

/-- Under the logistic law, with a positive weight `b` at most `a`, every level of two or more
gains less than one does. -/
theorem logistic_gain_lt {a b : Nat} (falls : b ≤ a) (pos : 0 < b) :
    ∀ z, 2 ≤ z → b * (z + logistic z) + a * 1 < b * (1 + logistic 1) + a * z
  | 0, le => absurd le (Nat.not_succ_le_zero 1)
  | 1, le => absurd le (Nat.not_succ_le_self 1)
  | z + 2, _ => Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le pos falls))
      (logistic_beyond_gain falls z)

/-- Under the logistic law, where the weight falls by less than half a step, nothing gains less
than one does. -/
theorem logistic_gain_zero {a b : Nat} (gentle : a < 2 * b) :
    b * (0 + logistic 0) + a * 1 < b * (1 + logistic 1) + a * 0 := by
  show b * 0 + a * 1 < b * 2 + a * 0
  rw [Nat.mul_zero b, Nat.mul_zero a, Nat.zero_add, Nat.add_zero, Nat.mul_one, Nat.mul_comm b 2]
  exact gentle

/-- A weight less than twice another leaves the other positive. -/
theorem pos_of_lt_two_mul {a b : Nat} (lt : a < 2 * b) : 0 < b :=
  match Nat.eq_zero_or_pos b with
  | .inl zero => absurd (Eq.subst (motive := fun z => a < 2 * z) zero lt) (Nat.not_lt_zero a)
  | .inr pos => pos

/-- **The logistic witness: a weighting falling faster or slower than the source renews.** From a
source at two under the logistic law with capacity two, the order by what the taker draws over
`n + 2` steps, the draw of the step from `t` weighted by `w t`. One, the level of greatest renewal,
returns two for one. Where the weight falls more than twofold at every step, `2 w (t + 1) < w t`,
the course drawing the source to nothing at the first step is an optimum, and every optimum draws
the source to nothing there and breaks the dweller, which needs two (`exhausting_frontier`,
`Web.frontier_exhausts`). Where it falls exactly twofold, the course ending the source at once and
the course holding it at one are both optima: neither strict premise can be dropped. Where it falls
at a step by less than half, `w (t + 1) ≤ w t < 2 w (t + 1)`, the course holding the source at one
is an optimum, and every optimum holds it at one at every step to the last and breaks the dweller
at the first step (`weighted_holding_frontier`, `frontier_gains_weighted`,
`Web.frontier_broken_weighted`). -/
theorem logistic_weighted (n : Nat) (w : Nat → Nat) :
    ((∀ t, t < n + 1 → 2 * w (t + 1) < w t) →
      Frontier (OpenCourse logistic 2 2)
        (fun b a => weightedOver w logistic a (n + 1 + 1) < weightedOver w logistic b (n + 1 + 1))
        (holding 2 0 (n + 1)) ∧
      ∀ x, Frontier (OpenCourse logistic 2 2)
        (fun b a => weightedOver w logistic a (n + 1 + 1) < weightedOver w logistic b (n + 1 + 1))
        x →
      (web (onSource x)).Broken 0 .dweller .source ∧
        ∀ t, t < n + 1 → (web (onSource x)).level (t + 1) .source = 0) ∧
    ((∀ t, t < n + 1 → w t = 2 * w (t + 1)) →
      Frontier (OpenCourse logistic 2 2)
        (fun b a => weightedOver w logistic a (n + 1 + 1) < weightedOver w logistic b (n + 1 + 1))
        (holding 2 0 (n + 1)) ∧
      Frontier (OpenCourse logistic 2 2)
        (fun b a => weightedOver w logistic a (n + 1 + 1) < weightedOver w logistic b (n + 1 + 1))
        (holding 2 1 (n + 1))) ∧
    ((∀ t, t < n + 1 → w (t + 1) ≤ w t ∧ w t < 2 * w (t + 1)) →
      Frontier (OpenCourse logistic 2 2)
        (fun b a => weightedOver w logistic a (n + 1 + 1) < weightedOver w logistic b (n + 1 + 1))
        (holding 2 1 (n + 1)) ∧
      ∀ x, Frontier (OpenCourse logistic 2 2)
        (fun b a => weightedOver w logistic a (n + 1 + 1) < weightedOver w logistic b (n + 1 + 1))
        x →
      (web (onSource x)).Broken 0 .dweller .source ∧
        ∀ t, t < n + 1 → (web (onSource x)).level (t + 1) .source = 1) :=
  ⟨fun steep =>
    have strictly : ∀ t, t < n + 1 → ∀ z, 0 < z →
        w (t + 1) * (z + logistic z) < w t * z := fun t lt => logistic_outpaced (steep t lt)
    ⟨exhausting_frontier (fun t lt z pos => Nat.le_of_lt (strictly t lt z pos)) (Nat.le_refl 2)
      (Nat.zero_le 2) (Nat.succ_pos n),
     fun x front =>
      Web.frontier_exhausts (W := web (onSource x)) (c := Place.source) (f := Formation.dweller)
        (fun _ _ less => less) strictly (Nat.le_refl 2) (Nat.zero_le 2) (Nat.succ_pos n) front
        trivial (Nat.le_of_eq front.1.1.symm) (Nat.succ_pos 1)⟩,
   fun tie =>
    ⟨exhausting_frontier (fun t lt => logistic_outpaced_le (Nat.le_of_eq (tie t lt).symm))
      (Nat.le_refl 2) (Nat.zero_le 2) (Nat.succ_pos n),
     weighted_holding_frontier (fun t lt => logistic_gain_le
        (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_of_eq ((Nat.two_mul _).symm.trans (tie t lt).symm)))
        (Nat.le_of_eq (tie t lt)))
      (Nat.le_succ 1) (Nat.le_succ 2) (Nat.le_refl 2) (Nat.zero_le 2) (Nat.succ_pos n)⟩,
   fun gentle =>
    have greatest : ∀ t, t < n + 1 → ∀ z, w (t + 1) * (z + logistic z) + w t * 1 ≤
        w (t + 1) * (1 + logistic 1) + w t * z :=
      fun t lt => logistic_gain_le (gentle t lt).1 (Nat.le_of_lt (gentle t lt).2)
    have above : ∀ t, t < n + 1 → ∀ z, 2 ≤ z → w (t + 1) * (z + logistic z) + w t * 1 <
        w (t + 1) * (1 + logistic 1) + w t * z :=
      fun t lt => logistic_gain_lt (gentle t lt).1 (pos_of_lt_two_mul (gentle t lt).2)
    ⟨weighted_holding_frontier greatest (Nat.le_succ 1) (Nat.le_succ 2) (Nat.le_refl 2)
      (Nat.zero_le 2) (Nat.succ_pos n),
     fun x front =>
      have opens := holding_open_at (s := 2) (k := 2) (n := n + 1) (R := logistic) (y := 1)
        (Nat.le_succ 1) (Nat.le_succ 2) (Nat.le_refl 2) (Nat.zero_le 2) (Nat.succ_pos n)
      have ends := holding_after (s := 2) (y := 1) (Nat.le_refl (n + 1))
      have greatestH := holding_gains (s := 2) (P := fun t v => ∀ z, w (t + 1) * (z + logistic z) +
        w t * v ≤ w (t + 1) * (v + logistic v) + w t * z) greatest
      have aboveH := holding_gains (s := 2) (P := fun t v => ∀ z, 2 ≤ z →
        w (t + 1) * (z + logistic z) + w t * v < w (t + 1) * (v + logistic v) + w t * z) above
      have below := frontier_below_weighted (m := 2) (fun _ _ less => less) opens ends greatestH
        aboveH front
      have gains := (frontier_gains_weighted (fun _ _ less => less) opens ends greatestH front).2
      ⟨Web.frontier_broken_weighted (W := web (onSource x)) (c := Place.source)
          (f := Formation.dweller) (m := 2) (fun _ _ less => less) opens ends greatestH aboveH
          (Nat.succ_pos n) front trivial (Nat.le_of_eq front.1.1.symm) (Nat.le_refl 2),
       fun t lt => match Nat.eq_zero_or_pos (x (t + 1)) with
        | .inl zero => by
          have same := gains t lt
          rw [zero, holding_before lt] at same
          exact absurd same (Nat.ne_of_lt (logistic_gain_zero (gentle t lt).2))
        | .inr pos => Nat.le_antisymm (Nat.le_of_lt_succ (below t lt)) pos⟩⟩⟩

end Holding

end Optimum

/-! ## Rebuilding from below

Above, an optimum holds a level of greatest gain the start reaches in one step. Where the start lies
further below, a course rises only as fast as what is given allows. Where the next level rises with
the level below `y`, the course rising so up to `y` stands at each step at or above every open
course below `y`: nothing open rises faster. So where the weighted gain rises with the level up to
`y` and is greatest there, that course, leaving nothing at the end, gains the most against every
open course and is an optimum of every order rising with the weighted draw; where the gain rises
strictly below `y`, every optimum stands at its level, drawing nothing, at every step where that
level is below `y`: every optimum rebuilds a depleted base as fast as it renews, and meets again
every dependence on it whose need that level meets. -/

namespace Optimum

/-- The level a course from `s` rising as fast as what is given allows, up to `y`, stands at after
`t` steps. -/
def rise (R : Nat → Nat) (y s : Nat) : Nat → Nat :=
  Next.rise (fun _ z => z + R z) y s

/-- From `s`, the course rising as fast as what is given allows up to `y` to the `n`-th step and
standing at nothing after: the course rebuilding toward `y`. -/
def rebuilding (R : Nat → Nat) (y s n : Nat) : Nat → Nat :=
  Next.rebuilding (fun _ z => z + R z) y s n

variable {w R : Nat → Nat} {k s y n : Nat}

/-- Once at `y`, the rising course stands there at every later step. -/
theorem rise_stays {j : Nat} (top : rise R y s j = y) : ∀ i, rise R y s (j + i) = y :=
  Next.rise_stays (G := fun _ z => z + R z) (fun _ => Nat.le_add_right y (R y)) top

/-- **The rebuilding course is an optimum**, under the premises of `rebuilding_gainsMost`, with a
capacity covering `y` with what is given there and what is given at nothing: of the order by the
weighted draw across `n + 1` steps, among the courses open from `s`. -/
theorem rebuilding_frontier (low : s ≤ y) (grows : ∀ z z', z ≤ z' → z' ≤ y → z + R z ≤ z' + R z')
    (rises : ∀ t, t < n → ∀ z z', z ≤ z' → z' ≤ y →
      w (t + 1) * (z + R z) + w t * z' ≤ w (t + 1) * (z' + R z') + w t * z)
    (top : ∀ t, t < n → ∀ z, w (t + 1) * (z + R z) + w t * y ≤ w (t + 1) * (y + R y) + w t * z)
    (holds : y + R y ≤ k) (rests : R 0 ≤ k) :
    Frontier (OpenCourse R k s)
      (fun b a => weightedOver w R a (n + 1) < weightedOver w R b (n + 1)) (rebuilding R y s n) :=
  Next.rebuilding_frontier (G := fun _ z => z + R z) low (fun _ => grows) (fun _ => Nat.le_add_right
    y (R y)) rises top (fun _ => holds) (fun _ => Nat.le_trans (Nat.le_of_eq (Nat.zero_add (R 0)))
    rests)

/-- **Every optimum rebuilds.** Under the premises of `rebuilding_frontier`, where the weighted gain
rises strictly with the level below `y`, every optimum of every order on the courses open from `s`
that rises with the weighted draw across `n + 1` steps stands at the rising course's level at every
step from the first to the `n`-th where that level is below `y`, and draws nothing at the step
before: it rebuilds as fast as what is given allows. -/
theorem frontier_rebuilds {better : (Nat → Nat) → (Nat → Nat) → Prop}
    (rising : ∀ a b, weightedOver w R a (n + 1) < weightedOver w R b (n + 1) → better b a)
    (low : s ≤ y) (grows : ∀ z z', z ≤ z' → z' ≤ y → z + R z ≤ z' + R z')
    (rises : ∀ t, t < n → ∀ z z', z ≤ z' → z' ≤ y →
      w (t + 1) * (z + R z) + w t * z' ≤ w (t + 1) * (z' + R z') + w t * z)
    (strictly : ∀ t, t < n → ∀ z z', z < z' → z' ≤ y →
      w (t + 1) * (z + R z) + w t * z' < w (t + 1) * (z' + R z') + w t * z)
    (top : ∀ t, t < n → ∀ z, w (t + 1) * (z + R z) + w t * y ≤ w (t + 1) * (y + R y) + w t * z)
    (holds : y + R y ≤ k) (rests : R 0 ≤ k) {x : Nat → Nat}
    (front : Frontier (OpenCourse R k s) better x) :
    ∀ t, t < n → rise R y s (t + 1) < y →
      x (t + 1) = rise R y s (t + 1) ∧ x (t + 1) = x t + R (x t) :=
  Next.frontier_rebuilds (G := fun _ z => z + R z) rising low (fun _ => grows) (fun _ =>
    Nat.le_add_right y (R y)) rises strictly top (fun _ => holds) (fun _ => Nat.le_trans
    (Nat.le_of_eq (Nat.zero_add (R 0))) rests) front

/-- **Every optimum stands at `y` once the rising course reaches it.** Under the premises of
`rebuilding_frontier`, where `y` gains, weighted, more than every other level at each step to the
`n`-th, every optimum of every order on the courses open from `s` that rises with the weighted
draw across `n + 1` steps stands at `y` at every step from the first to the `n`-th where the rising
course does. -/
theorem frontier_rebuilt {better : (Nat → Nat) → (Nat → Nat) → Prop}
    (rising : ∀ a b, weightedOver w R a (n + 1) < weightedOver w R b (n + 1) → better b a)
    (low : s ≤ y) (grows : ∀ z z', z ≤ z' → z' ≤ y → z + R z ≤ z' + R z')
    (rises : ∀ t, t < n → ∀ z z', z ≤ z' → z' ≤ y →
      w (t + 1) * (z + R z) + w t * z' ≤ w (t + 1) * (z' + R z') + w t * z)
    (above : ∀ t, t < n → ∀ z, z ≠ y →
      w (t + 1) * (z + R z) + w t * y < w (t + 1) * (y + R y) + w t * z)
    (holds : y + R y ≤ k) (rests : R 0 ≤ k) {x : Nat → Nat}
    (front : Frontier (OpenCourse R k s) better x) :
    ∀ t, t < n → rise R y s (t + 1) = y → x (t + 1) = y :=
  Next.frontier_rebuilt (G := fun _ z => z + R z) rising low (fun _ => grows) (fun _ =>
    Nat.le_add_right y (R y)) rises above (fun _ => holds) (fun _ => Nat.le_trans (Nat.le_of_eq
    (Nat.zero_add (R 0))) rests) front

end Optimum

namespace Web

open Optimum

variable {W : Web F C} {c : C} {w R : Nat → Nat} {k s y n : Nat}
  {better : (Nat → Nat) → (Nat → Nat) → Prop}

/-- **Every optimum rebuilds the condition and restores what that level meets.** Under the premises
of `Optimum.frontier_rebuilds`, every optimum, among the open courses, of every order rising with
the weighted draw leaves the condition at the rising course's level, drawing nothing before it, at
every step from the first to the `n`-th where that level is below `y`; and every dependence on the
condition, as it stands at the start, whose need that level meets by the `j + 1`-th step is
restored within `j + 1` steps. -/
theorem frontier_rebuilds
    (rising : ∀ a b, weightedOver w R a (n + 1) < weightedOver w R b (n + 1) → better b a)
    (low : s ≤ y) (grows : ∀ z z', z ≤ z' → z' ≤ y → z + R z ≤ z' + R z')
    (rises : ∀ t, t < n → ∀ z z', z ≤ z' → z' ≤ y →
      w (t + 1) * (z + R z) + w t * z' ≤ w (t + 1) * (z' + R z') + w t * z)
    (strictly : ∀ t, t < n → ∀ z z', z < z' → z' ≤ y →
      w (t + 1) * (z + R z) + w t * z' < w (t + 1) * (z' + R z') + w t * z)
    (top : ∀ t, t < n → ∀ z, w (t + 1) * (z + R z) + w t * y ≤ w (t + 1) * (y + R y) + w t * z)
    (holds : y + R y ≤ k) (rests : R 0 ≤ k)
    (front : Frontier (OpenCourse R k s) better fun t => W.level t c) :
    (∀ t, t < n → Optimum.rise R y s (t + 1) < y →
      W.level (t + 1) c = Optimum.rise R y s (t + 1) ∧
        W.level (t + 1) c = W.level t c + R (W.level t c)) ∧
    ∀ f j, j < n → Optimum.rise R y s (j + 1) < y → W.need 0 f c ≤ Optimum.rise R y s (j + 1) →
      W.RestoredWithin (j + 1) 0 f c :=
  have stands := Optimum.frontier_rebuilds rising low grows rises strictly top holds rests front
  ⟨stands, fun _ j lt below meets => ⟨j + 1, Nat.succ_pos j, Nat.le_refl _,
    Nat.le_trans meets (Nat.le_of_eq ((stands j lt below).1.symm.trans
      (congrArg (W.level · c) (Nat.zero_add (j + 1)).symm)))⟩⟩

end Web

namespace Optimum

namespace Holding

open Diversion

/-- A level of at most eight renews itself, doubling; above eight nothing is given. -/
def doubling (z : Nat) : Nat := if z ≤ 8 then z else 0

/-- Twice `b`, `d` times, is `b` on `d` twice. -/
theorem twice_mul (b d : Nat) : 2 * b * d = b * (d + d) := by
  rw [mul_assoc_nat, Nat.two_mul, Nat.mul_add]

/-- Where `a` is at most twice `b`, a level doubling gains, weighted by `b` at the next step against
`a` held, no less at a higher level. -/
theorem doubling_gain_le {a b z z' : Nat} (gentle : a ≤ 2 * b) (le : z ≤ z') :
    b * (z + z) + a * z' ≤ b * (z' + z') + a * z :=
  match le_dest le with
  | ⟨d, split⟩ => by
    rw [split, Nat.add_add_add_comm, Nat.mul_add b (z + z) (d + d), Nat.mul_add a z d, Nat.add_assoc,
      Nat.add_comm (b * (d + d)) (a * z)]
    exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_trans (Nat.mul_le_mul_right d gentle)
      (Nat.le_of_eq (twice_mul b d))) (a * z)) (b * (z + z))

/-- Where `a` is less than twice `b`, a level doubling gains, weighted, more at a higher level. -/
theorem doubling_gain_lt {a b z z' : Nat} (gentle : a < 2 * b) (lt : z < z') :
    b * (z + z) + a * z' < b * (z' + z') + a * z :=
  match le_dest (show z + 1 ≤ z' from lt) with
  | ⟨e, split⟩ => by
    have scaled : a * (e + 1) < 2 * b * (e + 1) := by
      rw [Nat.mul_succ, Nat.mul_succ]
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right e (Nat.le_of_lt gentle)) gentle
    rw [split, Nat.add_assoc z 1 e, Nat.add_comm 1 e, Nat.add_add_add_comm, Nat.mul_add b (z + z),
      Nat.mul_add a z, Nat.add_assoc, Nat.add_comm (b * ((e + 1) + (e + 1))) (a * z)]
    exact Nat.add_lt_add_left (Nat.add_lt_add_left (Nat.lt_of_lt_of_le scaled
      (Nat.le_of_eq (twice_mul b (e + 1)))) (a * z)) (b * (z + z))

/-- At most eight, a level with what is given is twice the level. -/
theorem doubling_low {z : Nat} (le : z ≤ 8) : z + doubling z = z + z :=
  congrArg (z + ·) (if_pos le)

/-- Above eight, a level with what is given is the level. -/
theorem doubling_high {z : Nat} (lt : 8 < z) : z + doubling z = z :=
  (congrArg (z + ·) (if_neg (Nat.not_le_of_gt lt))).trans (Nat.add_zero z)

/-- Under the doubling law, the next level rises with the level up to eight. -/
theorem doubling_grows : ∀ z z', z ≤ z' → z' ≤ 8 → z + doubling z ≤ z' + doubling z' :=
  fun _ _ le top => Nat.le_trans (Nat.le_of_eq (doubling_low (Nat.le_trans le top)))
    (Nat.le_trans (Nat.add_le_add le le) (Nat.le_of_eq (doubling_low top).symm))

/-- Under the doubling law, where `a` is at most twice `b`, the weighted gain rises with the level
up to eight. -/
theorem doubling_rises {a b : Nat} (gentle : a ≤ 2 * b) :
    ∀ z z', z ≤ z' → z' ≤ 8 → b * (z + doubling z) + a * z' ≤ b * (z' + doubling z') + a * z :=
  fun _ _ le top => by
    rw [doubling_low (Nat.le_trans le top), doubling_low top]
    exact doubling_gain_le gentle le

/-- Under the doubling law, where `a` is less than twice `b`, the weighted gain rises strictly with
the level up to eight. -/
theorem doubling_rises_strictly {a b : Nat} (gentle : a < 2 * b) :
    ∀ z z', z < z' → z' ≤ 8 → b * (z + doubling z) + a * z' < b * (z' + doubling z') + a * z :=
  fun _ _ lt top => by
    rw [doubling_low (Nat.le_trans (Nat.le_of_lt lt) top), doubling_low top]
    exact doubling_gain_lt gentle lt

/-- Under the doubling law, where `a` is at least `b` and at most twice it, eight gains, weighted,
the most. -/
theorem doubling_top {a b : Nat} (falls : b ≤ a) (gentle : a ≤ 2 * b) :
    ∀ z, b * (z + doubling z) + a * 8 ≤ b * (8 + doubling 8) + a * z :=
  fun z => match Nat.lt_or_ge 8 z with
  | .inl over => by
    rw [doubling_high over, doubling_low (Nat.le_refl 8), Nat.add_comm (b * (8 + 8))]
    exact Nat.add_le_add (Nat.mul_le_mul_right z falls)
      (Nat.le_trans (Nat.mul_le_mul_right 8 gentle) (Nat.le_of_eq (twice_mul b 8)))
  | .inr le => doubling_rises gentle z 8 le (Nat.le_refl 8)

/-- Under the doubling law, where `a` is more than twice `b`, every positive level gains, weighted
by `b` at the next step, less than it does held, weighted by `a`. -/
theorem doubling_outpaced {a b : Nat} (steep : 2 * b < a) :
    ∀ z, 0 < z → b * (z + doubling z) < a * z :=
  fun z pos => match le_dest (show 1 ≤ z from pos) with
  | ⟨i, split⟩ =>
    have scaled : 2 * b * z < a * z := by
      rw [split, Nat.add_comm 1 i, Nat.mul_succ, Nat.mul_succ]
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right i (Nat.le_of_lt steep)) steep
    match Nat.lt_or_ge 8 z with
    | .inl over => Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_eq (congrArg (b * ·)
        (doubling_high over))) (Nat.le_trans (Nat.mul_le_mul_right z (Nat.le_add_left b b))
          (Nat.le_of_eq (congrArg (· * z) (Nat.two_mul b).symm)))) scaled
    | .inr le => Nat.lt_of_le_of_lt (Nat.le_of_eq ((congrArg (b * ·) (doubling_low le)).trans
        (twice_mul b z).symm)) scaled

/-- Under the doubling law, where `a` is twice `b`, every positive level gains, weighted by `b` at
the next step, at most what it does held, weighted by `a`. -/
theorem doubling_outpaced_le {a b : Nat} (tie : a = 2 * b) :
    ∀ z, 0 < z → b * (z + doubling z) ≤ a * z :=
  fun z _ => match Nat.lt_or_ge 8 z with
  | .inl over => Nat.le_trans (Nat.le_of_eq (congrArg (b * ·) (doubling_high over)))
      (Nat.le_trans (Nat.mul_le_mul_right z (Nat.le_trans (Nat.le_add_left b b)
        (Nat.le_of_eq ((Nat.two_mul b).symm.trans tie.symm)))) (Nat.le_refl _))
  | .inr le => Nat.le_of_eq ((congrArg (b * ·) (doubling_low le)).trans
      ((twice_mul b z).symm.trans (congrArg (· * z) tie.symm)))

/-- A product keeps a strict order under a positive factor. -/
theorem mul_lt_of_pos {a c d : Nat} (lt : a < c) (pos : 0 < d) : a * d < c * d :=
  match le_dest (show 1 ≤ d from pos) with
  | ⟨i, split⟩ => by
    rw [split, Nat.add_comm 1 i, Nat.mul_succ, Nat.mul_succ]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right i (Nat.le_of_lt lt)) lt

/-- Under the doubling law, where `a` is at least `b` and less than twice it, eight gains, weighted,
more than every other level. -/
theorem doubling_above {a b : Nat} (falls : b ≤ a) (gentle : a < 2 * b) :
    ∀ z, z ≠ 8 → b * (z + doubling z) + a * 8 < b * (8 + doubling 8) + a * z :=
  fun z other => match Nat.lt_or_ge 8 z with
  | .inl over => by
    rw [doubling_high over, doubling_low (Nat.le_refl 8), Nat.add_comm (b * (8 + 8))]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right z falls)
      (Nat.lt_of_lt_of_le (mul_lt_of_pos gentle (Nat.succ_pos 7)) (Nat.le_of_eq (twice_mul b 8)))
  | .inr le => match Nat.lt_or_ge z 8 with
    | .inl lt => doubling_rises_strictly gentle z 8 lt (Nat.le_refl 8)
    | .inr ge => absurd (Nat.le_antisymm le ge) other

/-- **The doubling witness: rebuilding from below.** A source doubling up to eight, from one, with
capacity sixteen, and the order by what the taker draws over `n + 3` steps, the draw of the step
from `t` weighted by `w t`. Two rebuilding steps lie below eight: one reaches two, the next four.
Where the weight falls at every step by less than half, `w (t + 1) ≤ w t < 2 w (t + 1)`, the course
rebuilding the source to eight is an optimum, and every optimum draws nothing at the first two
steps, standing at two and then four, stands at eight at every later step to the horizon's last,
and restores the dweller, which needs two, at the first step (`rebuilding_frontier`,
`frontier_rebuilds`, `frontier_rebuilt`, `Web.frontier_rebuilds`): every optimum stands where the
rebuilding course does at every step to the horizon's last. Where it falls exactly twofold, the
rebuilding course and the course ending the source at once are both optima: the strict premise
cannot be dropped. Where it falls more than twofold, every optimum ends the source at once
(`frontier_exhausts`). -/
theorem doubling_rebuilds (n : Nat) (w : Nat → Nat) :
    ((∀ t, t < n + 2 → w (t + 1) ≤ w t ∧ w t < 2 * w (t + 1)) →
      Frontier (OpenCourse doubling 16 1)
        (fun b a => weightedOver w doubling a (n + 2 + 1) < weightedOver w doubling b (n + 2 + 1))
        (rebuilding doubling 8 1 (n + 2)) ∧
      ∀ x, Frontier (OpenCourse doubling 16 1)
        (fun b a => weightedOver w doubling a (n + 2 + 1) < weightedOver w doubling b (n + 2 + 1))
        x →
      x 1 = 2 ∧ x 2 = 4 ∧ (∀ t, 2 ≤ t → t < n + 2 → x (t + 1) = 8) ∧
        x 1 = x 0 + doubling (x 0) ∧ x 2 = x 1 + doubling (x 1) ∧
        (web (onSource x)).RestoredWithin 1 0 .dweller .source) ∧
    ((∀ t, t < n + 2 → w t = 2 * w (t + 1)) →
      Frontier (OpenCourse doubling 16 1)
        (fun b a => weightedOver w doubling a (n + 2 + 1) < weightedOver w doubling b (n + 2 + 1))
        (rebuilding doubling 8 1 (n + 2)) ∧
      Frontier (OpenCourse doubling 16 1)
        (fun b a => weightedOver w doubling a (n + 2 + 1) < weightedOver w doubling b (n + 2 + 1))
        (holding 1 0 (n + 2))) ∧
    ((∀ t, t < n + 2 → 2 * w (t + 1) < w t) →
      ∀ x, Frontier (OpenCourse doubling 16 1)
        (fun b a => weightedOver w doubling a (n + 2 + 1) < weightedOver w doubling b (n + 2 + 1))
        x →
      ∀ t, t < n + 2 → x (t + 1) = 0) :=
  ⟨fun gentle =>
    have rises := fun t lt => doubling_rises (Nat.le_of_lt (gentle t lt).2)
    have strictly := fun t lt => doubling_rises_strictly (gentle t lt).2
    have top := fun t lt => doubling_top (gentle t lt).1 (Nat.le_of_lt (gentle t lt).2)
    ⟨rebuilding_frontier (Nat.succ_le_succ (Nat.zero_le 7)) doubling_grows rises top
      (Nat.le_refl 16) (Nat.zero_le 16),
     fun x front =>
      have both := Web.frontier_rebuilds (W := web (onSource x)) (c := Place.source)
        (fun _ _ less => less) (Nat.succ_le_succ (Nat.zero_le 7)) doubling_grows rises strictly top
        (Nat.le_refl 16) (Nat.zero_le 16) front
      have first := both.1 0 (Nat.succ_pos (n + 1)) (show 2 < 8 from by decide)
      have second := both.1 1 (Nat.succ_lt_succ (Nat.succ_pos n)) (show 4 < 8 from by decide)
      have rebuilt := frontier_rebuilt (fun _ _ less => less) (Nat.succ_le_succ (Nat.zero_le 7))
        doubling_grows rises (fun t lt => doubling_above (gentle t lt).1 (gentle t lt).2)
        (Nat.le_refl 16) (Nat.zero_le 16) front
      ⟨first.1, second.1, fun t two lt => match le_dest two with
        | ⟨i, split⟩ => rebuilt t lt (by
          rw [split, Nat.add_right_comm]
          exact rise_stays (j := 3) rfl i),
       first.2, second.2,
       both.2 .dweller 0 (Nat.succ_pos (n + 1)) (show 2 < 8 from by decide) (Nat.le_refl 2)⟩⟩,
   fun tie =>
    have gentle : ∀ t, t < n + 2 → w t ≤ 2 * w (t + 1) := fun t lt => Nat.le_of_eq (tie t lt)
    have falls : ∀ t, t < n + 2 → w (t + 1) ≤ w t := fun t lt =>
      Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_of_eq ((Nat.two_mul _).symm.trans (tie t lt).symm))
    ⟨rebuilding_frontier (Nat.succ_le_succ (Nat.zero_le 7)) doubling_grows
      (fun t lt => doubling_rises (gentle t lt))
      (fun t lt => doubling_top (falls t lt) (gentle t lt))
      (Nat.le_refl 16) (Nat.zero_le 16),
     exhausting_frontier (fun t lt => doubling_outpaced_le (tie t lt)) (by decide) (Nat.zero_le 16)
      (Nat.succ_pos (n + 1))⟩,
   fun steep x front => Optimum.frontier_exhausts (fun _ _ less => less)
    (fun t lt => doubling_outpaced (steep t lt)) (by decide) (Nat.zero_le 16) (Nat.succ_pos (n + 1))
    front⟩

end Holding

end Optimum

/-! ## Others drawing first

Under a law of what stands, whatever else draws from a base enters only through that law. Where at
each step others first draw from the level a far-sighted optimizer left, and what remains renews,
what stands for the optimizer is what remains with its renewal. Where they draw at least what that
remainder renews, nothing left stands higher at the next step: every order weighting later draws
less, however slightly, has every optimum end the base at once; where they draw more, so does every
order weighting no later step more. Alone, the same optimizer under the same weighting may rebuild
the base. The others' draws are supplied as a rule reading the level; whether that rule is itself
a best response is not derived. -/

namespace Optimum

namespace Next

variable {w : Nat → Nat} {G : Nat → Nat → Nat} {k s n : Nat}

/-- What stands at the step from `t` where, of the level `z` there, others first leave `K t z` and
that renews by `R`. -/
def leftBy (R : Nat → Nat) (K : Nat → Nat → Nat) (t z : Nat) : Nat := K t z + R (K t z)

/-- **Where nothing left stands higher at the next step, every falling weighting ends the base at
once.** Where at each step to the `n`-th what stands at a level is at most the level, and the
weighting falls at every step, over a horizon of at least two steps, with a capacity covering what
stands at the start and what stands at nothing, every optimum of every order on the courses open
from the start that rises with the weighted draw across `n + 1` steps stands at nothing at every
step from the first to the `n`-th. -/
theorem frontier_ends_of_le {better : (Nat → Nat) → (Nat → Nat) → Prop}
    (rising : ∀ a b, weighted w G a (n + 1) < weighted w G b (n + 1) → better b a)
    (atMost : ∀ t, t < n → ∀ z, G (t + 1) z ≤ z) (falls : ∀ t, t < n → w (t + 1) < w t)
    (drawsDown : G 0 s ≤ k) (rests : ∀ t, G t 0 ≤ k) (long : 0 < n) {x : Nat → Nat}
    (front : Frontier (Open G k s) better x) : ∀ t, t < n → x (t + 1) = 0 :=
  Next.frontier_exhausts rising (fun t lt z pos => Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left (w (t + 1)) (atMost t lt z)) (Holding.mul_lt_of_pos (falls t lt) pos))
    drawsDown rests long front

/-- **Where nothing left stands as high at the next step, every weighting rising at no step ends
the base at once.** Where at each step to the `n`-th what stands at every positive level is less
than the level, and the weighting is positive and rises at no step, over a horizon of at least two
steps, with a capacity covering what stands at the start and what stands at nothing, every optimum
of every order on the courses open from the start that rises with the weighted draw across `n + 1`
steps stands at nothing at every step from the first to the `n`-th. -/
theorem frontier_ends_of_lt {better : (Nat → Nat) → (Nat → Nat) → Prop}
    (rising : ∀ a b, weighted w G a (n + 1) < weighted w G b (n + 1) → better b a)
    (below : ∀ t, t < n → ∀ z, 0 < z → G (t + 1) z < z) (falls : ∀ t, t < n → w (t + 1) ≤ w t)
    (pos : ∀ t, t < n → 0 < w t) (drawsDown : G 0 s ≤ k) (rests : ∀ t, G t 0 ≤ k) (long : 0 < n)
    {x : Nat → Nat} (front : Frontier (Open G k s) better x) : ∀ t, t < n → x (t + 1) = 0 :=
  Next.frontier_exhausts rising (fun t lt z zpos => Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_right (G (t + 1) z) (falls t lt))
      (Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.mul_comm _ _))
        (Nat.lt_of_lt_of_le (Holding.mul_lt_of_pos (below t lt z zpos) (pos t lt))
          (Nat.le_of_eq (Nat.mul_comm _ _)))))
    drawsDown rests long front

/-- **Others drawing first at least the renewal of what they leave end the base under every falling
weighting.** Where at each step to the `n`-th others first leave of every level `z` at most what,
with its renewal by `R`, is `z`, and the weighting falls at every step, over a horizon of at least
two steps, with a capacity covering what stands at the start and what stands at nothing, every
optimum of every order rising with the optimizer's weighted draw stands at nothing at every step
from the first to the `n`-th. -/
theorem frontier_ends_drawn_first {R : Nat → Nat} {K : Nat → Nat → Nat}
    {better : (Nat → Nat) → (Nat → Nat) → Prop}
    (rising : ∀ a b, weighted w (leftBy R K) a (n + 1) < weighted w (leftBy R K) b (n + 1) →
      better b a)
    (draws : ∀ t, t < n → ∀ z, K (t + 1) z + R (K (t + 1) z) ≤ z)
    (falls : ∀ t, t < n → w (t + 1) < w t) (drawsDown : leftBy R K 0 s ≤ k)
    (rests : ∀ t, leftBy R K t 0 ≤ k) (long : 0 < n) {x : Nat → Nat}
    (front : Frontier (Open (leftBy R K) k s) better x) : ∀ t, t < n → x (t + 1) = 0 :=
  Next.frontier_ends_of_le rising draws falls drawsDown rests long front

/-- **Others drawing first more than the renewal of what they leave end the base under every
weighting rising at no step.** Where at each step to the `n`-th others first leave of every positive
level `z` less than what, with its renewal by `R`, is `z`, and the weighting is positive and rises
at no step, under the remaining premises of `frontier_ends_drawn_first`, every optimum stands at
nothing at every step from the first to the `n`-th: even an order weighting every step alike. -/
theorem frontier_ends_drawn_more {R : Nat → Nat} {K : Nat → Nat → Nat}
    {better : (Nat → Nat) → (Nat → Nat) → Prop}
    (rising : ∀ a b, weighted w (leftBy R K) a (n + 1) < weighted w (leftBy R K) b (n + 1) →
      better b a)
    (draws : ∀ t, t < n → ∀ z, 0 < z → K (t + 1) z + R (K (t + 1) z) < z)
    (falls : ∀ t, t < n → w (t + 1) ≤ w t) (pos : ∀ t, t < n → 0 < w t)
    (drawsDown : leftBy R K 0 s ≤ k) (rests : ∀ t, leftBy R K t 0 ≤ k) (long : 0 < n)
    {x : Nat → Nat} (front : Frontier (Open (leftBy R K) k s) better x) :
    ∀ t, t < n → x (t + 1) = 0 :=
  Next.frontier_ends_of_lt rising draws falls pos drawsDown rests long front

end Next

end Optimum

namespace Web

namespace Next

open Optimum.Next

variable {W : Web F C} {c : C} {f : F} {w : Nat → Nat} {k s n : Nat}
  {better : (Nat → Nat) → (Nat → Nat) → Prop}

/-- **Others drawing first at least the renewal of what they leave break every dependence on the
condition.** Under the premises of `Optimum.Next.frontier_ends_drawn_first`, every optimum, among
the open courses, of every order rising with the optimizer's weighted draw leaves the condition at
nothing at every step from the first to the `n`-th, and breaks at the first step every dependence on
it with a positive need, met at the start. -/
theorem frontier_ends_drawn_first {R : Nat → Nat} {K : Nat → Nat → Nat}
    (rising : ∀ a b, weighted w (leftBy R K) a (n + 1) < weighted w (leftBy R K) b (n + 1) →
      better b a)
    (draws : ∀ t, t < n → ∀ z, K (t + 1) z + R (K (t + 1) z) ≤ z)
    (falls : ∀ t, t < n → w (t + 1) < w t) (drawsDown : leftBy R K 0 s ≤ k)
    (rests : ∀ t, leftBy R K t 0 ≤ k) (long : 0 < n)
    (front : Frontier (Open (leftBy R K) k s) better fun t => W.level t c)
    (depends : W.requires 0 f c) (met : W.need 0 f c ≤ W.level 0 c) (needs : 0 < W.need 0 f c) :
    W.Broken 0 f c ∧ ∀ t, t < n → W.level (t + 1) c = 0 :=
  have ended := Optimum.Next.frontier_ends_drawn_first rising draws falls drawsDown rests long front
  ⟨⟨depends, met, Nat.lt_of_le_of_lt (Nat.le_of_eq (ended 0 long)) needs⟩, ended⟩

/-- **Others drawing first more than the renewal of what they leave break every dependence on the
condition under every weighting rising at no step.** Under the premises of
`Optimum.Next.frontier_ends_drawn_more`, every optimum, among the open courses, of every order
rising with the optimizer's weighted draw leaves the condition at nothing at every step from the
first to the `n`-th, and breaks at the first step every dependence on it with a positive need, met
at the start. -/
theorem frontier_ends_drawn_more {R : Nat → Nat} {K : Nat → Nat → Nat}
    (rising : ∀ a b, weighted w (leftBy R K) a (n + 1) < weighted w (leftBy R K) b (n + 1) →
      better b a)
    (draws : ∀ t, t < n → ∀ z, 0 < z → K (t + 1) z + R (K (t + 1) z) < z)
    (falls : ∀ t, t < n → w (t + 1) ≤ w t) (pos : ∀ t, t < n → 0 < w t)
    (drawsDown : leftBy R K 0 s ≤ k) (rests : ∀ t, leftBy R K t 0 ≤ k) (long : 0 < n)
    (front : Frontier (Open (leftBy R K) k s) better fun t => W.level t c)
    (depends : W.requires 0 f c) (met : W.need 0 f c ≤ W.level 0 c) (needs : 0 < W.need 0 f c) :
    W.Broken 0 f c ∧ ∀ t, t < n → W.level (t + 1) c = 0 :=
  have ended := Optimum.Next.frontier_ends_drawn_more rising draws falls pos drawsDown rests long
    front
  ⟨⟨depends, met, Nat.lt_of_le_of_lt (Nat.le_of_eq (ended 0 long)) needs⟩, ended⟩

end Next

end Web

namespace Optimum

namespace Holding

open Diversion

/-- Half a level, rounded down. -/
def halved : Nat → Nat
  | 0 => 0
  | 1 => 0
  | z + 2 => halved z + 1

/-- Twice half a level is at most the level. -/
theorem halved_twice : ∀ z, halved z + halved z ≤ z
  | 0 => Nat.le_refl 0
  | 1 => Nat.zero_le 1
  | z + 2 => Nat.succ_le_succ (Nat.le_trans (Nat.le_of_eq (Nat.succ_add (halved z) (halved z)))
      (Nat.succ_le_succ (halved_twice z)))

/-- Half a level with its doubling renewal is at most the level: where others first draw all but
half of a level, rounded down, what is left renews at most to the level. -/
theorem halved_left_le (z : Nat) : halved z + doubling (halved z) ≤ z :=
  match Nat.lt_or_ge 8 (halved z) with
  | .inl over => Nat.le_trans (Nat.le_of_eq (doubling_high over))
      (Nat.le_trans (Nat.le_add_right _ _) (halved_twice z))
  | .inr le => Nat.le_trans (Nat.le_of_eq (doubling_low le)) (halved_twice z)

/-- Half a positive level is less than the level. -/
theorem halved_lt {z : Nat} (pos : 0 < z) : halved z < z :=
  match Nat.eq_zero_or_pos (halved z) with
  | .inl zero => Nat.lt_of_le_of_lt (Nat.le_of_eq zero) pos
  | .inr half => Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right half) (halved_twice z)

/-- A quarter of a positive level with its doubling renewal is less than the level: where others
first draw all but a quarter of a level, what is left renews to less than the level. -/
theorem quartered_left_lt {z : Nat} (pos : 0 < z) :
    halved (halved z) + doubling (halved (halved z)) < z :=
  Nat.lt_of_le_of_lt (halved_left_le (halved z)) (halved_lt pos)

/-- What stands where others first draw from a doubling source all but half of the level, rounded
down. -/
def halfLeft : Nat → Nat → Nat := Next.leftBy doubling fun _ z => halved z

/-- What stands where others first draw from a doubling source all but a quarter of the level,
rounded down. -/
def quarterLeft : Nat → Nat → Nat := Next.leftBy doubling fun _ z => halved (halved z)

/-- Weights falling by one a step from `n + 4` fall at every step to the `n + 2`-th, by less than
half. -/
theorem linear_falls (n : Nat) :
    ∀ t, t < n + 2 → n + 4 - (t + 1) < n + 4 - t ∧ n + 4 - t < 2 * (n + 4 - (t + 1)) :=
  fun t lt => match le_dest (show t + 1 ≤ n + 2 from lt) with
  | ⟨j, split⟩ =>
    have whole : n + 4 = t + 1 + (j + 2) :=
      (congrArg (· + 2) split).trans (Nat.add_assoc (t + 1) j 2)
    have next : n + 4 - (t + 1) = j + 2 := by
      rw [whole]
      exact Naturals.add_sub_cancel_left (t + 1) (j + 2)
    have here : n + 4 - t = 1 + (j + 2) := by
      rw [whole, Nat.add_assoc t 1 (j + 2)]
      exact Naturals.add_sub_cancel_left t (1 + (j + 2))
    by
      rw [next, here]
      exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self (j + 2)) (Nat.le_of_eq (Nat.add_comm (j + 2) 1)),
        Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.succ_lt_succ (Nat.succ_pos j)) (j + 2))
          (Nat.le_of_eq (Nat.two_mul (j + 2)).symm)⟩

/-- **The doubling witness: alone every optimum rebuilds; with others drawing first, every optimum
ends it.** A source doubling up to eight, from two, with capacity sixteen, and the order by what the
taker draws over `n + 3` steps, the draw of the step from `t` weighted by `w t`. Where the weight
rises at no step and falls by less than half, `w (t + 1) ≤ w t < 2 w (t + 1)` (equal positive
weights among them): alone, every optimum draws nothing at the first step, standing at four, and stands at
eight at every later step to the horizon's last (`frontier_rebuilds`, `frontier_rebuilt`); with
others first drawing all but a quarter of what the taker leaves, every optimum of the same order
stands at nothing at every step and breaks the dweller, which needs two, at the first step
(`Web.Next.frontier_ends_drawn_more`). Where the weight falls at every step, however slightly, with
others first drawing all but half, every optimum ends it and breaks the dweller
(`Web.Next.frontier_ends_drawn_first`); weights falling by one a step from `n + 4` fall at every
step and by less than half (`linear_falls`), so the same order rebuilds the source alone. Where the weights are equal, with others first
drawing all but half, the course ending the source at once and the course holding it at two are both
optima: the strict fall in `Next.frontier_ends_of_le` cannot be dropped. -/
theorem doubling_drawn_first (n : Nat) (w : Nat → Nat) :
    ((∀ t, t < n + 2 → w (t + 1) ≤ w t ∧ w t < 2 * w (t + 1)) →
      (∀ x, Frontier (OpenCourse doubling 16 2)
          (fun b a => weightedOver w doubling a (n + 2 + 1) < weightedOver w doubling b (n + 2 + 1))
          x →
        x 1 = 4 ∧ x 1 = x 0 + doubling (x 0) ∧ ∀ t, 1 ≤ t → t < n + 2 → x (t + 1) = 8) ∧
      ∀ x, Frontier (Next.Open quarterLeft 16 2)
          (fun b a => Next.weighted w quarterLeft a (n + 2 + 1) <
            Next.weighted w quarterLeft b (n + 2 + 1)) x →
        (web (onSource x)).Broken 0 .dweller .source ∧ ∀ t, t < n + 2 → x (t + 1) = 0) ∧
    ((∀ t, t < n + 2 → w (t + 1) < w t) →
      ∀ x, Frontier (Next.Open halfLeft 16 2)
          (fun b a => Next.weighted w halfLeft a (n + 2 + 1) <
            Next.weighted w halfLeft b (n + 2 + 1)) x →
        (web (onSource x)).Broken 0 .dweller .source ∧ ∀ t, t < n + 2 → x (t + 1) = 0) ∧
    ((∀ t, t < n + 2 → w (t + 1) = w t) →
      Frontier (Next.Open halfLeft 16 2)
          (fun b a => Next.weighted w halfLeft a (n + 2 + 1) <
            Next.weighted w halfLeft b (n + 2 + 1)) (holding 2 0 (n + 2)) ∧
      Frontier (Next.Open halfLeft 16 2)
          (fun b a => Next.weighted w halfLeft a (n + 2 + 1) <
            Next.weighted w halfLeft b (n + 2 + 1)) (holding 2 2 (n + 2))) :=
  ⟨fun gentle =>
    have rises := fun t lt => doubling_rises (Nat.le_of_lt (gentle t lt).2)
    ⟨fun x front =>
      have first := frontier_rebuilds (fun _ _ less => less) (Nat.succ_le_succ (Nat.succ_le_succ
        (Nat.zero_le 6))) doubling_grows rises (fun t lt => doubling_rises_strictly (gentle t lt).2)
        (fun t lt => doubling_top (gentle t lt).1 (Nat.le_of_lt (gentle t lt).2))
        (Nat.le_refl 16) (Nat.zero_le 16) front 0 (Nat.succ_pos (n + 1)) (show 4 < 8 from by decide)
      have rebuilt := frontier_rebuilt (fun _ _ less => less) (Nat.succ_le_succ (Nat.succ_le_succ
        (Nat.zero_le 6))) doubling_grows rises
        (fun t lt => doubling_above (gentle t lt).1 (gentle t lt).2)
        (Nat.le_refl 16) (Nat.zero_le 16) front
      ⟨first.1, first.2, fun t one lt => match le_dest one with
        | ⟨i, split⟩ => rebuilt t lt (by
          rw [split, Nat.add_right_comm]
          exact rise_stays (j := 2) rfl i)⟩,
     fun x front => Web.Next.frontier_ends_drawn_more (W := web (onSource x)) (c := Place.source)
      (f := Formation.dweller) (w := w) (k := 16) (s := 2) (n := n + 2) (R := doubling)
      (K := fun _ z => halved (halved z)) (fun _ _ less => less)
      (fun _ _ _ pos => quartered_left_lt pos) (fun t lt => (gentle t lt).1)
      (fun t lt => Nat.lt_of_lt_of_le (pos_of_lt_two_mul (gentle t lt).2) (gentle t lt).1)
      (by decide) (fun _ => Nat.zero_le 16) (Nat.succ_pos (n + 1)) front trivial
      (Nat.le_of_eq front.1.1.symm) (Nat.succ_pos 1)⟩,
   fun falls x front => Web.Next.frontier_ends_drawn_first (W := web (onSource x))
    (c := Place.source) (f := Formation.dweller) (w := w) (k := 16) (s := 2) (n := n + 2)
    (R := doubling) (K := fun _ z => halved z) (fun _ _ less => less)
    (fun _ _ z => halved_left_le z) falls (by decide)
    (fun _ => Nat.zero_le 16) (Nat.succ_pos (n + 1)) front trivial (Nat.le_of_eq front.1.1.symm)
    (Nat.succ_pos 1),
   fun same =>
    ⟨Next.exhausting_frontier (G := halfLeft)
      (fun t lt z _ => Nat.le_trans (Nat.mul_le_mul_left (w (t + 1)) (halved_left_le z))
        (Nat.le_of_eq (congrArg (· * z) (same t lt))))
      (by decide) (fun _ => Nat.zero_le 16) (Nat.succ_pos (n + 1)),
     Next.holding_frontier (G := halfLeft) (y := 2)
      (fun t lt z => by
        rw [same t lt]
        exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left (w t) (halved_left_le z)) _)
          (Nat.le_of_eq (Nat.add_comm _ _)))
      (Nat.le_refl 2) (by decide) (fun _ => Nat.le_refl 2) (fun _ => (by decide : 2 ≤ 16))
      (fun _ => Nat.zero_le 16) (Nat.succ_pos (n + 1))⟩⟩

/-- **The same order, alone and with others drawing first: the linear case.** With weights falling
by one a step from `n + 4`, alone every optimum of the taker's weighted order rebuilds the doubling
source to four and then eight; where others first draw all but half of what the taker leaves, every
optimum of the same order ends it at once and breaks the dweller (`doubling_drawn_first`,
`linear_falls`). -/
theorem doubling_drawn_first_linear (n : Nat) :
    (∀ x, Frontier (OpenCourse doubling 16 2)
        (fun b a => weightedOver (fun t => n + 4 - t) doubling a (n + 2 + 1) <
          weightedOver (fun t => n + 4 - t) doubling b (n + 2 + 1)) x →
      x 1 = 4 ∧ ∀ t, 1 ≤ t → t < n + 2 → x (t + 1) = 8) ∧
    ∀ x, Frontier (Next.Open halfLeft 16 2)
        (fun b a => Next.weighted (fun t => n + 4 - t) halfLeft a (n + 2 + 1) <
          Next.weighted (fun t => n + 4 - t) halfLeft b (n + 2 + 1)) x →
      (web (onSource x)).Broken 0 .dweller .source ∧ ∀ t, t < n + 2 → x (t + 1) = 0 :=
  have falls := linear_falls n
  ⟨fun x front =>
    have alone := ((doubling_drawn_first n (fun t => n + 4 - t)).1
      (fun t lt => ⟨Nat.le_of_lt (falls t lt).1, (falls t lt).2⟩)).1 x front
    ⟨alone.1, alone.2.2⟩,
   (doubling_drawn_first n (fun t => n + 4 - t)).2.1 fun t lt => (falls t lt).1⟩

end Holding

end Optimum

/-! ## Drawers in turn

Above, others drawing first were supplied as a rule reading the level. Here every drawer ranks
courses. At each step `k` drawers draw in turn: drawer `0` is given the level, drawer `d` leaves of
what it is given `a` at least its floor `low d t a`, what a capacity leaves it, and at most `a`, and
what the last leaves stands at the next step as `G t` of it. Each ranks what it draws over the steps
that remain. A profile revises another where each of its rules, at every step from every level,
leaves what draws its drawer the most against the other profile; a profile is perfect where it
revises itself. One law carries every result: what a best response keeps above its floor returns
to it at least one for one (`kept_returns`). So a drawer leaves its floor wherever what it draws later
does not depend on what it leaves (`at_floor`). Where two drawers have no floor, whatever floors the
others have, nothing any drawer keeps comes back to it: what one of the two leaves passes through the
other, and what any other drawer leaves passes through one of them. So revising from any profile
comes to every drawer leaving its floor, and every perfect profile is the floor profile, which is
perfect; with no floor anywhere, that is drawing everything. -/

namespace Optimum

namespace InTurn

/-- What drawers `d, …, d + c - 1` leave in turn of `b` at step `t`, drawer `d` leaving `rules d t b`
of the `b` it is given. -/
def pass (rules : Nat → Nat → Nat → Nat) (t : Nat) : Nat → Nat → Nat → Nat
  | _, 0, b => b
  | d, c + 1, b => pass rules t (d + 1) c (rules d t b)

/-- What stands at the step after `t`, `k` drawers in turn from the level `z`. -/
def next (G : Nat → Nat → Nat) (rules : Nat → Nat → Nat → Nat) (k t z : Nat) : Nat :=
  G t (pass rules t 0 k z)

/-- What drawer `d` of `k` draws over `j` steps from step `t` at level `z`. -/
def drawn (G : Nat → Nat → Nat) (rules : Nat → Nat → Nat → Nat) (k d : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | j + 1, t, z => (pass rules t 0 d z - rules d t (pass rules t 0 d z)) +
      drawn G rules k d j (t + 1) (next G rules k t z)

/-- What drawer `d` draws over the `j` steps after step `t`, having left `b` there: the drawers after
it at `t` and every drawer later following `rules`. -/
def later (G : Nat → Nat → Nat) (rules : Nat → Nat → Nat → Nat) (k d j t b : Nat) : Nat :=
  drawn G rules k d j (t + 1) (G t (pass rules t (d + 1) (k - (d + 1)) b))

/-- The levels along a profile of `k` drawers from `s`. -/
def levels (G : Nat → Nat → Nat) (rules : Nat → Nat → Nat → Nat) (k s : Nat) : Nat → Nat
  | 0 => s
  | t + 1 => next G rules k t (levels G rules k s t)

/-- **A revision.** Each rule of `rules'` leaves between its floor and all of what it is given, and
over a horizon of `N` steps, at every step from every level, it leaves what draws its drawer the most
against the profile `rules`: of what drawer `d` is given at `t`, its draw there and what it draws
later. -/
def Revises (G : Nat → Nat → Nat) (low rules rules' : Nat → Nat → Nat → Nat) (k N : Nat) : Prop :=
  (∀ d t a, low d t a ≤ rules' d t a ∧ rules' d t a ≤ a) ∧
  ∀ t j, t + j + 1 = N → ∀ d, d < k → ∀ a b, low d t a ≤ b → b ≤ a →
    a - b + later G rules k d j t b ≤ a - rules' d t a + later G rules k d j t (rules' d t a)

/-- **Perfect over a horizon**: the profile revises itself, every drawer at a best response at every
step from every level, over the steps that remain. -/
def Perfect (G : Nat → Nat → Nat) (low rules : Nat → Nat → Nat → Nat) (k N : Nat) : Prop :=
  Revises G low rules rules k N

/-- **What a best response keeps above its floor returns to it at least one for one.** Of `a`, leaving
`r` draws `a - r` now and `C r` later; where that draws no less than leaving the floor `low ≤ r ≤ a`,
what `r` brings later exceeds what the floor brings by at least what it keeps above the floor. -/
theorem kept_returns {C : Nat → Nat} {a low r : Nat} (floor : low ≤ r) (le : r ≤ a)
    (best : a - low + C low ≤ a - r + C r) : C low + (r - low) ≤ C r := by
  match le_dest floor, le_dest le with
  | ⟨e, hr⟩, ⟨d, ha⟩ =>
    subst ha
    subst hr
    rw [Naturals.add_sub_cancel_left low e]
    rw [Nat.add_assoc low e d, Naturals.add_sub_cancel_left low (e + d),
      ← Nat.add_assoc low e d, Naturals.add_sub_cancel_left (low + e) d] at best
    rw [Nat.add_comm (C low) e]
    exact le_of_add_le_add_right _ (Nat.le_trans
      (Nat.le_of_eq (Nat.add_right_comm e (C low) d))
      (Nat.le_trans best (Nat.le_of_eq (Nat.add_comm d (C (low + e))))))

/-- **Where what it keeps returns less than one for one, a best response leaves its floor.** The strict
reading of `kept_returns`: where every amount above the floor would bring back later less than it
keeps, the best response keeps nothing above the floor. -/
theorem floor_of_less {C : Nat → Nat} {a low r : Nat} (floor : low ≤ r) (le : r ≤ a)
    (best : a - low + C low ≤ a - r + C r) (less : low < r → C r < C low + (r - low)) : r = low :=
  match Nat.lt_or_ge low r with
  | .inl lt => absurd (kept_returns floor le best) (Nat.not_le_of_gt (less lt))
  | .inr ge => Nat.le_antisymm ge floor

/-- **A best response leaves its floor wherever nothing it keeps above the floor returns to it**: the
case of `floor_of_less` in which what it keeps brings back nothing. -/
theorem leaves_floor {C : Nat → Nat} {a low r : Nat} (floor : low ≤ r) (le : r ≤ a)
    (best : a - low + C low ≤ a - r + C r) (same : C r = C low) : r = low :=
  floor_of_less floor le best fun lt =>
    Nat.lt_of_le_of_lt (Nat.le_of_eq same) (Nat.lt_add_of_pos_right (Naturals.sub_pos_of_lt lt))

variable {G : Nat → Nat → Nat} {low rules rules' : Nat → Nat → Nat → Nat} {k N : Nat}

/-- **A drawer draws to capacity wherever what it draws later does not depend on what it leaves.** In
a revision, where what drawer `d` draws after step `t` is the same whether it leaves its rule's amount
or its floor, its rule leaves the floor. -/
theorem at_floor (rev : Revises G low rules rules' k N) {t j : Nat} (at_ : t + j + 1 = N) {d : Nat}
    (lt : d < k) (a : Nat)
    (same : later G rules k d j t (rules' d t a) = later G rules k d j t (low d t a)) :
    rules' d t a = low d t a :=
  leaves_floor (C := later G rules k d j t) (rev.1 d t a).1 (rev.1 d t a).2
    (rev.2 t j at_ d lt a (low d t a) (Nat.le_refl _) (Nat.le_trans (rev.1 d t a).1 (rev.1 d t a).2)) same

/-- **At the last step every drawer draws to capacity**, nothing being drawn after it. -/
theorem last_at_floor (rev : Revises G low rules rules' k N) {t : Nat} (at_ : t + 1 = N) :
    ∀ d, d < k → ∀ a, rules' d t a = low d t a := fun _ lt a =>
  at_floor rev (j := 0) at_ lt a rfl

/-- Of nothing, drawers who leave at most what they are given leave nothing. -/
theorem pass_zero (leaves : ∀ d t a, rules d t a ≤ a) (t : Nat) : ∀ d c, pass rules t d c 0 = 0
  | _, 0 => rfl
  | d, c + 1 => (congrArg (pass rules t (d + 1) c) (Nat.eq_zero_of_le_zero (leaves d t 0))).trans
      (pass_zero leaves t (d + 1) c)

/-- **Through a drawer that leaves nothing, nothing passes.** Where drawer `u` leaves nothing at `t`,
drawers `d, …, d + c - 1`, `u` among them, leave nothing of whatever they are given. -/
theorem pass_through (leaves : ∀ d t a, rules d t a ≤ a) {t u : Nat} (none : ∀ a, rules u t a = 0) :
    ∀ c d b, d ≤ u → u < d + c → pass rules t d c b = 0
  | 0, d, _, le, lt => absurd (Nat.lt_of_lt_of_le lt (Nat.le_of_eq (Nat.add_zero d))) (Nat.not_lt_of_ge le)
  | c + 1, d, b, le, lt => (Nat.lt_or_ge d u).elim
      (fun dlt => pass_through leaves none c (d + 1) (rules d t b) dlt
        (Nat.lt_of_lt_of_le lt (Nat.le_of_eq (Nat.add_right_comm d 1 c).symm)))
      (fun dge => (congrArg (pass rules t (d + 1) c)
        ((congrArg (fun x => rules x t b) (Nat.le_antisymm le dge)).trans (none b))).trans (pass_zero leaves t (d + 1) c))

/-- **After a drawer that leaves nothing, the others draw nothing.** Where drawer `u` leaves nothing at
every step from `t` to the horizon, every drawer after it draws nothing over the steps that remain. -/
theorem after_draw_nothing (leaves : ∀ d t a, rules d t a ≤ a) {t u : Nat}
    (zero : ∀ s, t ≤ s → s < N → ∀ a, rules u s a = 0) :
    ∀ j, t + j = N → ∀ d, u < d → ∀ w, drawn G rules k d j t w = 0
  | 0, _, _, _, _ => rfl
  | j + 1, at_, d, lt, w => by
    have now : ∀ a, rules u t a = 0 := zero t (Nat.le_refl t)
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos j)) (Nat.le_of_eq at_))
    show pass rules t 0 d w - rules d t (pass rules t 0 d w) +
      drawn G rules k d j (t + 1) (next G rules k t w) = 0
    rw [pass_through leaves now d 0 w (Nat.zero_le u) (Nat.lt_of_lt_of_le lt (Nat.le_of_eq (Nat.zero_add d).symm)),
      after_draw_nothing leaves (t := t + 1) (fun s le lt' => zero s (Nat.le_of_succ_le le) lt') j
        ((Nat.add_right_comm t 1 j).trans at_) d lt, Nat.zero_sub]

/-- **A drawer after one that leaves nothing later draws to capacity.** In a revision, where drawer `u`
of the profile revised leaves nothing at every step after `t`, every drawer after `u` leaves its
floor at `t`: nothing it keeps comes back to it. -/
theorem floor_after (rev : Revises G low rules rules' k N) (leaves : ∀ d t a, rules d t a ≤ a) {t j u : Nat}
    (at_ : t + j + 1 = N) (zero : ∀ s, t + 1 ≤ s → s < N → ∀ a, rules u s a = 0) {d : Nat} (lt : u < d)
    (dk : d < k) (a : Nat) : rules' d t a = low d t a :=
  have none := after_draw_nothing (G := G) (k := k) leaves (t := t + 1) zero j ((Nat.add_right_comm t 1 j).trans at_) d lt
  at_floor rev at_ dk a ((none _).trans (none _).symm)

/-- **A drawer before one that leaves nothing draws to capacity.** In a revision, where drawer `w` of
the profile revised leaves nothing at `t`, every drawer before `w` leaves its floor at `t`: what it
keeps passes through `w`. -/
theorem floor_through (rev : Revises G low rules rules' k N) (leaves : ∀ d t a, rules d t a ≤ a) {t j w : Nat}
    (at_ : t + j + 1 = N) (zero : ∀ a, rules w t a = 0) (wk : w < k) {d : Nat} (dw : d < w) (a : Nat) :
    rules' d t a = low d t a :=
  have dk : d < k := Nat.lt_trans dw wk
  have through : ∀ b, pass rules t (d + 1) (k - (d + 1)) b = 0 := fun b =>
    pass_through leaves zero (k - (d + 1)) (d + 1) b dw
      (Nat.lt_of_lt_of_le wk (Nat.le_of_eq (Becoming.add_sub_of_le dk).symm))
  at_floor rev at_ dk a (by
    show drawn G rules k d j (t + 1) (G t (pass rules t (d + 1) (k - (d + 1)) _)) =
      drawn G rules k d j (t + 1) (G t (pass rules t (d + 1) (k - (d + 1)) _))
    rw [through, through])

/-- **Revising from the horizon back, every drawer comes to its floor.** Where two drawers `u < v`
have no floor, along every sequence of profiles each revising the one before over `N` steps, at
every round from `p c` on every drawer leaves its floor at every step of the last `c`, from every
level, whatever profile they started from, where `p` is at least three, or two where `u` is the first
drawer: after `u` nothing returns once `u` leaves nothing later, `u`'s keeping passes through `v`,
and before `u` everything passes through `u`. -/
theorem revisions_reach_floors {fs : Nat → Nat → Nat → Nat → Nat} {u v p : Nat} (uv : u < v) (vk : v < k)
    (freeU : ∀ t a, low u t a = 0) (freeV : ∀ t a, low v t a = 0) (two : 2 ≤ p) (rounds : u = 0 ∨ 3 ≤ p)
    (leaves : ∀ m d t a, fs m d t a ≤ a) (rev : ∀ m, Revises G low (fs m) (fs (m + 1)) k N) :
    ∀ c t, t + c = N → ∀ m, p * c ≤ m → ∀ s, t ≤ s → s < N → ∀ d, d < k → ∀ a, fs m d s a = low d s a
  | 0, _, at_, _, _, _, le, lt => absurd (Nat.lt_of_lt_of_le lt (Nat.le_of_eq at_.symm))
      (Nat.not_lt_of_ge le)
  | c + 1, t, at_, m, enough, s, le, lt =>
    have here : t + c + 1 = N := (Nat.add_assoc t c 1).trans at_
    have after : t + 1 + c = N := (Nat.add_right_comm t 1 c).trans here
    have later_ := revisions_reach_floors uv vk freeU freeV two rounds leaves rev c (t + 1) after
    have uk : u < k := Nat.lt_trans uv vk
    have uLater : ∀ m', p * c ≤ m' → ∀ s', t + 1 ≤ s' → s' < N → ∀ a, fs m' u s' a = 0 :=
      fun m' big s' le' lt' a => (later_ m' big s' le' lt' u uk a).trans (freeU s' a)
    -- From round `p c + 1` on, every drawer after `u` leaves its floor at `t`.
    have stageA : ∀ m', p * c + 1 ≤ m' → ∀ d, u < d → d < k → ∀ a, fs m' d t a = low d t a :=
      fun m' big _ ud dk a => match m', big with
      | m'' + 1, big => floor_after (rev m'') (leaves m'') here (uLater m'' (Nat.le_of_succ_le_succ big)) ud dk a
    -- From round `p c + 2` on, `u` leaves nothing at `t`.
    have stageB : ∀ m', p * c + 2 ≤ m' → ∀ a, fs m' u t a = 0 := fun m' big a => match m', big with
      | m'' + 1, big =>
        (floor_through (rev m'') (leaves m'') here
          (fun b => (stageA m'' (Nat.le_of_succ_le_succ big) v uv vk b).trans (freeV t b)) vk uv a).trans (freeU t a)
    -- From round `p c + 3` on, every drawer before `u` leaves its floor at `t`.
    have stageC : ∀ m', p * c + 3 ≤ m' → ∀ d, d < u → ∀ a, fs m' d t a = low d t a :=
      fun m' big _ du a => match m', big with
      | m'' + 1, big => floor_through (rev m'') (leaves m'') here (stageB m'' (Nat.le_of_succ_le_succ big)) uk du a
    have full : p * (c + 1) = p * c + p := Nat.mul_succ p c
    match Nat.lt_or_ge t s with
    | .inl later' => later_ m (Nat.le_trans (Nat.mul_le_mul_left p (Nat.le_succ c)) enough) s later' lt
    | .inr before =>
      have same : s = t := Nat.le_antisymm before le
      fun d dk a => same ▸ match Nat.lt_trichotomy d u with
        | .inr (.inr ud) => stageA m (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_succ 1) two) _)
            (Nat.le_trans (Nat.le_of_eq full.symm) enough)) d ud dk a
        | .inr (.inl du) => (congrArg (fun x => fs m x t a) du).trans ((stageB m (Nat.le_trans
            (Nat.add_le_add_left two _) (Nat.le_trans (Nat.le_of_eq full.symm) enough)) a).trans
            ((freeU t a).symm.trans (congrArg (fun x => low x t a) du.symm)))
        | .inl du => match rounds with
          | .inl zero => absurd (zero ▸ du) (Nat.not_lt_zero d)
          | .inr three => stageC m (Nat.le_trans (Nat.add_le_add_left three _)
              (Nat.le_trans (Nat.le_of_eq full.symm) enough)) d du a

/-- **Where two drawers have no floor, every perfect profile is the floor profile.** Along every profile
perfect over `N` steps in which two drawers have no floor, whatever floors the others have, every
drawer leaves exactly its floor at every step before the horizon, from every level: a perfect profile
is its own sequence of revisions. With no floor anywhere every drawer leaves nothing. -/
theorem perfect_at_floors {u v : Nat} (uv : u < v) (vk : v < k) (freeU : ∀ t a, low u t a = 0)
    (freeV : ∀ t a, low v t a = 0) (perfect : Perfect G low rules k N) {t : Nat} (before : t < N) :
    ∀ d, d < k → ∀ a, rules d t a = low d t a :=
  revisions_reach_floors (fs := fun _ => rules) (p := 3) uv vk freeU freeV (Nat.le_succ 2) (.inr (Nat.le_refl 3))
    (fun _ d t a => (perfect.1 d t a).2) (fun _ => perfect) N 0 (Nat.zero_add N) (3 * N) (Nat.le_refl _) t
    (Nat.zero_le t) before

/-- **Where a drawer leaves nothing, the base stands at what stands at nothing**, from the first step
to the `N`-th. -/
theorem levels_through (leaves : ∀ d t a, rules d t a ≤ a) {u : Nat} (uk : u < k)
    (zero : ∀ t, t < N → ∀ a, rules u t a = 0) (s : Nat) {t : Nat} (before : t < N) :
    levels G rules k s (t + 1) = G t 0 :=
  congrArg (G t) (pass_through leaves (zero t before) k 0 _ (Nat.zero_le u)
    (Nat.lt_of_lt_of_le uk (Nat.le_of_eq (Nat.zero_add k).symm)))

/-- **Where two drawers have no floor, leaving the floor is perfect.** -/
theorem floors_perfect {u v : Nat} (uv : u < v) (vk : v < k) (floors : ∀ d t a, low d t a ≤ a)
    (freeU : ∀ t a, low u t a = 0) (freeV : ∀ t a, low v t a = 0) (N : Nat) : Perfect G low low k N :=
  ⟨fun d t a => ⟨Nat.le_refl _, floors d t a⟩, fun t j at_ d dk a b floor _ =>
    have uk : u < k := Nat.lt_trans uv vk
    have same : later G low k d j t b = later G low k d j t (low d t a) :=
      match Nat.lt_trichotomy d u with
      | .inr (.inr ud) =>
        have none := after_draw_nothing (G := G) (k := k) floors (t := t + 1) (N := N)
          (fun s _ _ a' => freeU s a') j ((Nat.add_right_comm t 1 j).trans at_) d ud
        (none _).trans (none _).symm
      | .inr (.inl du) =>
        have through : ∀ b', pass low t (d + 1) (k - (d + 1)) b' = 0 := fun b' =>
          pass_through floors (freeV t) (k - (d + 1)) (d + 1) b' (Eq.subst (motive := fun x => x < v) du.symm uv)
            (Nat.lt_of_lt_of_le vk (Nat.le_of_eq (Becoming.add_sub_of_le dk).symm))
        by
          show drawn G low k d j (t + 1) (G t (pass low t (d + 1) (k - (d + 1)) b)) =
            drawn G low k d j (t + 1) (G t (pass low t (d + 1) (k - (d + 1)) (low d t a)))
          rw [through, through]
      | .inl du =>
        have through : ∀ b', pass low t (d + 1) (k - (d + 1)) b' = 0 := fun b' =>
          pass_through floors (freeU t) (k - (d + 1)) (d + 1) b' du
            (Nat.lt_of_lt_of_le uk (Nat.le_of_eq (Becoming.add_sub_of_le dk).symm))
        by
          show drawn G low k d j (t + 1) (G t (pass low t (d + 1) (k - (d + 1)) b)) =
            drawn G low k d j (t + 1) (G t (pass low t (d + 1) (k - (d + 1)) (low d t a)))
          rw [through, through]
    Nat.le_trans (Nat.add_le_add_right (sub_le_sub_left_of_le floor a) _)
      (Nat.le_of_eq (congrArg (a - low d t a + ·) same))⟩

/-- The first of `0, …, z` at which `f` is greatest among them. -/
def bestUpTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | z + 1 => if f (bestUpTo f z) < f (z + 1) then z + 1 else bestUpTo f z

theorem bestUpTo_le (f : Nat → Nat) : ∀ z, bestUpTo f z ≤ z
  | 0 => Nat.le_refl 0
  | z + 1 => by
    show (if f (bestUpTo f z) < f (z + 1) then z + 1 else bestUpTo f z) ≤ z + 1
    exact if h : f (bestUpTo f z) < f (z + 1) then by rw [if_pos h]; exact Nat.le_refl _
      else by rw [if_neg h]; exact Nat.le_succ_of_le (bestUpTo_le f z)

/-- **The greatest of finitely many.** No value of `f` at `0, …, z` exceeds its value at `bestUpTo f z`. -/
theorem bestUpTo_max (f : Nat → Nat) : ∀ z a, a ≤ z → f a ≤ f (bestUpTo f z)
  | 0, a, le => Nat.le_of_eq (congrArg f (Nat.le_antisymm le (Nat.zero_le a)))
  | z + 1, a, le => by
    show f a ≤ f (if f (bestUpTo f z) < f (z + 1) then z + 1 else bestUpTo f z)
    exact if h : f (bestUpTo f z) < f (z + 1) then by
        rw [if_pos h]
        exact match le_succ_cases le with
          | .inl earlier => Nat.le_of_lt (Nat.lt_of_le_of_lt (bestUpTo_max f z a earlier) h)
          | .inr last => Nat.le_of_eq (congrArg f last)
      else by
        rw [if_neg h]
        exact match le_succ_cases le with
          | .inl earlier => bestUpTo_max f z a earlier
          | .inr last => Nat.le_trans (Nat.le_of_eq (congrArg f last)) (Nat.ge_of_not_lt h)

/-- **The greatest from a floor.** No value of `f` between `low` and `a` exceeds its value at the
first amount from `low` up at which it is greatest. -/
theorem best_from (f : Nat → Nat) {low a b : Nat} (floor : low ≤ b) (le : b ≤ a) :
    f b ≤ f (low + bestUpTo (fun i => f (low + i)) (a - low)) :=
  Nat.le_trans (Nat.le_of_eq (congrArg f (Becoming.add_sub_of_le floor)).symm)
    (bestUpTo_max (fun i => f (low + i)) (a - low) (b - low) (Nat.sub_le_sub_right le low))

/-- **The revision of a profile**: of what drawer `d` is given at `t`, the first amount from its floor
up that draws it the most against the profile over the steps that remain. -/
def revise (G : Nat → Nat → Nat) (low rules : Nat → Nat → Nat → Nat) (k N d t a : Nat) : Nat :=
  low d t a + bestUpTo (fun i => a - (low d t a + i) + later G rules k d (N - t - 1) t (low d t a + i))
    (a - low d t a)

/-- **A revision always exists.** Where every floor is at most what is given, `revise` revises every
profile. -/
theorem revise_revises (floors : ∀ d t a, low d t a ≤ a) (rules : Nat → Nat → Nat → Nat) :
    Revises G low rules (revise G low rules k N) k N :=
  ⟨fun d t a => ⟨Nat.le_add_right _ _, Nat.le_trans (Nat.add_le_add_left (bestUpTo_le _ _) _)
      (Nat.le_of_eq (Becoming.add_sub_of_le (floors d t a)))⟩,
   fun t j at_ d _ a b floor le => by
    have steps : N - t - 1 = j := by rw [← at_, Nat.add_assoc, Naturals.add_sub_cancel_left]; rfl
    have h := best_from (fun b => a - b + later G rules k d (N - t - 1) t b) floor le
    rw [← steps]
    exact h⟩

/-- The profiles of successive revisions from `start`. -/
def revised (G : Nat → Nat → Nat) (low : Nat → Nat → Nat → Nat) (k N : Nat)
    (start : Nat → Nat → Nat → Nat) : Nat → Nat → Nat → Nat → Nat
  | 0 => start
  | m + 1 => revise G low (revised G low k N start m) k N

/-- Every profile revised from one leaving at most what it is given leaves at most what it is given. -/
theorem revised_leaves (floors : ∀ d t a, low d t a ≤ a) {start : Nat → Nat → Nat → Nat}
    (starts : ∀ d t a, start d t a ≤ a) : ∀ i d t a, revised G low k N start i d t a ≤ a
  | 0 => starts
  | i + 1 => fun d t a => ((revise_revises (G := G) (k := k) (N := N) floors (revised G low k N start i)).1 d t a).2

/-- **Revising toward best responses, drawers in turn come to their floors.** Where two drawers `u < v`
have no floor, from every profile leaving at most what it is given, at every round of revision from
`p N` on every drawer leaves its floor at every step before the horizon (`p` at least three, or two
where `u` is the first drawer), and where a drawer leaves nothing the base stands from the first step
at what stands at nothing. -/
theorem revised_at_floors {u v p : Nat} (uv : u < v) (vk : v < k) (floors : ∀ d t a, low d t a ≤ a)
    (freeU : ∀ t a, low u t a = 0) (freeV : ∀ t a, low v t a = 0) (two : 2 ≤ p) (rounds : u = 0 ∨ 3 ≤ p)
    {start : Nat → Nat → Nat → Nat} (starts : ∀ d t a, start d t a ≤ a) {m : Nat} (enough : p * N ≤ m) :
    (∀ t, t < N → ∀ d, d < k → ∀ a, revised G low k N start m d t a = low d t a) ∧
    ∀ s t, t < N → levels G (revised G low k N start m) k s (t + 1) = G t 0 :=
  have leaves := revised_leaves (G := G) (k := k) (N := N) floors starts
  have floorsAt : ∀ t, t < N → ∀ d, d < k → ∀ a, revised G low k N start m d t a = low d t a :=
    fun t lt => revisions_reach_floors (fs := revised G low k N start) uv vk freeU freeV two rounds leaves
      (fun m => revise_revises floors (revised G low k N start m))
      N 0 (Nat.zero_add N) m enough t (Nat.zero_le t) lt
  ⟨floorsAt, fun s _ lt => levels_through (leaves m) (Nat.lt_trans uv vk)
    (fun t lt' a => (floorsAt t lt' u (Nat.lt_trans uv vk) a).trans (freeU t a)) s lt⟩

/-! ### A race for position

Each drawer ranks its position over the steps that remain, not its draw: what it draws counted once
for each of the `k` drawers, against what all of them draw, the count of `Becoming.RelativePosition`
(`n * a p` against `total ps a`) read on the draws. What every drawer drew before is the same
whatever a drawer leaves, so ranking the position over the steps that remain ranks the position.
One law carries the results (`position_keeps_nothing`): where what a drawer keeps comes back to it in
no later draw, what passes on of it is at most it, and all draw no less later for it, a best response
for position keeps nothing, since what it keeps lowers its own count by `k` times that and the count
of all by at most once that. So at the last step every best response draws everything
(`position_last`), with no premise on what stands next; and where what stands from nothing is at most
what stands from anything left (`G t 0 ≤ G t x`) and there are at least two drawers, every perfect
profile draws everything at every step before the horizon (`position_perfect_ends`), the base stands
at what stands from nothing (`position_levels`), and drawing everything is perfect
(`zero_position_perfect`). Each premise binds: with one drawer every profile is perfect
(`position_one`); where something left stops what stands next, drawing everything is not perfect,
and in every perfect profile a drawer given something keeps it, so that what stands next is stopped
before the first drawer draws it (`Stopping`). -/

/-- What all `k` drawers draw over `j` steps from step `t` at level `z`. -/
def drawnAll (G : Nat → Nat → Nat) (rules : Nat → Nat → Nat → Nat) (k j t z : Nat) : Nat :=
  total (steps 0 k) fun e => drawn G rules k e j t z

/-- What all drawers draw from drawer `d` on at step `t` and over the `j` steps after it, where `d` is
given `a` and leaves `b`: `a` less what passes the drawers after `d`, and what all draw later. -/
def whole (G : Nat → Nat → Nat) (rules : Nat → Nat → Nat → Nat) (k d j t a b : Nat) : Nat :=
  a - pass rules t (d + 1) (k - (d + 1)) b +
    drawnAll G rules k j (t + 1) (G t (pass rules t (d + 1) (k - (d + 1)) b))

/-- **A revision for position.** Each rule of `rules'` leaves at most what it is given, and over a
horizon of `N` steps, at every step from every level, it leaves what places its drawer highest
against the profile `rules`: of what drawer `d` is given at `t`, `k` times what it draws there and
later, against what all draw from it on. -/
def RevisesPosition (G : Nat → Nat → Nat) (rules rules' : Nat → Nat → Nat → Nat) (k N : Nat) :
    Prop :=
  (∀ d t a, rules' d t a ≤ a) ∧
  ∀ t j, t + j + 1 = N → ∀ d, d < k → ∀ a b, b ≤ a →
    k * (a - b + later G rules k d j t b) + whole G rules k d j t a (rules' d t a) ≤
      k * (a - rules' d t a + later G rules k d j t (rules' d t a)) + whole G rules k d j t a b

/-- **Perfect for position over a horizon**: the profile revises itself for position. -/
def PerfectPosition (G : Nat → Nat → Nat) (rules : Nat → Nat → Nat → Nat) (k N : Nat) : Prop :=
  RevisesPosition G rules rules k N

/-- **What a drawer keeps for position, it keeps for nothing.** Of `a`, leaving `r` rather than
nothing, where its own later draw is the same, what passes on of `r` is at most `r`, and all draw no
less later: if leaving `r` places the drawer no lower among `k ≥ 2` drawers, `r` is nothing. Keeping
`r` lowers `k` times its own draw by `k r` and what all draw by at most `r`. -/
theorem position_keeps_nothing {k a r own own' all all' through : Nat} (two : 2 ≤ k) (le : r ≤ a)
    (best : k * (a + own) + (a - through + all') ≤ k * (a - r + own') + (a + all))
    (same : own' = own) (within : through ≤ r) (grows : all ≤ all') : r = 0 := by
  match le_dest le with
  | ⟨m, ha⟩ =>
    subst ha
    subst same
    have low : m + all ≤ r + m - through + all' :=
      Nat.add_le_add (Nat.le_trans (Nat.le_of_eq (Naturals.add_sub_cancel_left r m).symm)
        (sub_le_sub_left_of_le within (r + m))) grows
    have split : k * (r + m + own') = k * (m + own') + k * r :=
      (congrArg (k * ·) (Nat.add_assoc r m own')).trans
        ((Nat.left_distrib k r (m + own')).trans (Nat.add_comm _ _))
    have best' : k * (m + own') + (k * r + (r + m - through + all')) ≤
        k * (m + own') + (r + (m + all)) :=
      Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc _ _ _).symm.trans (congrArg (· + _) split.symm)))
        (Nat.le_trans best (Nat.le_of_eq ((congrArg (fun x => k * (x + own') + (r + m + all))
          (Naturals.add_sub_cancel_left r m)).trans
            (congrArg (k * (m + own') + ·) (Nat.add_assoc r m all)))))
    have kept : k * r + (m + all) ≤ r + (m + all) :=
      Nat.le_trans (Nat.add_le_add_left low _) (le_of_add_le_add_right (k * (m + own'))
        (Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _)) (Nat.le_trans best' (Nat.le_of_eq (Nat.add_comm _ _)))))
    have kr : 2 * r ≤ r := Nat.le_trans (Nat.mul_le_mul_right r two)
      (le_of_add_le_add_right (m + all) kept)
    have rr : r + r ≤ 0 + r := Nat.le_trans (Nat.le_of_eq (Nat.two_mul r).symm)
      (Nat.le_trans kr (Nat.le_of_eq (Nat.zero_add r).symm))
    exact Nat.eq_zero_of_le_zero (le_of_add_le_add_right r rr)

/-- **Drawing everything places a drawer no lower.** Of `a`, leaving `b` rather than nothing, where
its own later draw is the same, what passes on of `b` is at most `b`, and all draw no less later for
`b`, leaving nothing places the drawer among `k ≥ 1` drawers at least as high. -/
theorem position_nothing_best {k a b own all all' through : Nat} (one : 1 ≤ k) (le : b ≤ a)
    (within : through ≤ b) (grows : all ≤ all') :
    k * (a - b + own) + (a + all) ≤ k * (a + own) + (a - through + all') := by
  match le_dest le with
  | ⟨m, ha⟩ =>
    subst ha
    have low : m + all ≤ b + m - through + all' :=
      Nat.add_le_add (Nat.le_trans (Nat.le_of_eq (Naturals.add_sub_cancel_left b m).symm)
        (sub_le_sub_left_of_le within (b + m))) grows
    have split : k * (b + m + own) = k * (m + own) + k * b :=
      (congrArg (k * ·) (Nat.add_assoc b m own)).trans
        ((Nat.left_distrib k b (m + own)).trans (Nat.add_comm _ _))
    have kb : b ≤ k * b := Nat.le_trans (Nat.le_of_eq (Nat.one_mul b).symm)
      (Nat.mul_le_mul_right b one)
    exact Nat.le_trans
      (Nat.le_of_eq (congrArg (fun x => k * (x + own) + (b + m + all))
        (Naturals.add_sub_cancel_left b m)))
      (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_of_eq (Nat.add_assoc b m all))
          (Nat.add_le_add kb low)) _)
        (Nat.le_of_eq ((Nat.add_assoc _ _ _).symm.trans (congrArg (· + _) split.symm))))

variable {G : Nat → Nat → Nat} {rules rules' : Nat → Nat → Nat → Nat} {k N : Nat}

/-- What passes drawers who leave at most what they are given is at most what they were given. -/
theorem pass_le (leaves : ∀ d t a, rules d t a ≤ a) (t : Nat) : ∀ d c b, pass rules t d c b ≤ b
  | _, 0, _ => Nat.le_refl _
  | d, c + 1, b => Nat.le_trans (pass_le leaves t (d + 1) c (rules d t b)) (leaves d t b)

/-- **Where every drawer draws everything at a step, the first draws the level** and stands at what
stands from nothing after it. -/
theorem drawn_first_none (leaves : ∀ d t a, rules d t a ≤ a) (one : 0 < k) {s : Nat}
    (none : ∀ d, d < k → ∀ a, rules d s a = 0) (j w : Nat) :
    drawn G rules k 0 (j + 1) s w = w + drawn G rules k 0 j (s + 1) (G s 0) := by
  show w - rules 0 s w + drawn G rules k 0 j (s + 1) (G s (pass rules s 0 k w)) = _
  rw [none 0 one w, pass_through leaves (none 0 one) k 0 w (Nat.le_refl 0)
    (Nat.lt_of_lt_of_le one (Nat.le_of_eq (Nat.zero_add k).symm))]
  rfl

/-- **And every other drawer draws nothing there.** -/
theorem drawn_other_none (leaves : ∀ d t a, rules d t a ≤ a) (one : 0 < k) {s : Nat}
    (none : ∀ d, d < k → ∀ a, rules d s a = 0) {e : Nat} (pos : 0 < e) (j w : Nat) :
    drawn G rules k e (j + 1) s w = drawn G rules k e j (s + 1) (G s 0) := by
  show pass rules s 0 e w - rules e s (pass rules s 0 e w) +
    drawn G rules k e j (s + 1) (G s (pass rules s 0 k w)) = _
  rw [pass_through leaves (none 0 one) e 0 w (Nat.le_refl 0)
      (Nat.lt_of_lt_of_le pos (Nat.le_of_eq (Nat.zero_add e).symm)),
    pass_through leaves (none 0 one) k 0 w (Nat.le_refl 0)
      (Nat.lt_of_lt_of_le one (Nat.le_of_eq (Nat.zero_add k).symm)), Nat.zero_sub, Nat.zero_add]

/-- **What all draw from a step at which every drawer draws everything** is the level with what all
draw from what stands from nothing after it. -/
theorem drawnAll_none (leaves : ∀ d t a, rules d t a ≤ a) (one : 0 < k) {s : Nat}
    (none : ∀ d, d < k → ∀ a, rules d s a = 0) (j w : Nat) :
    drawnAll G rules k (j + 1) s w = w + drawnAll G rules k j (s + 1) (G s 0) :=
  match k, one, leaves, none with
  | k' + 1, one, leaves, none => by
    show drawn G rules (k' + 1) 0 (j + 1) s w +
        total (steps 1 k') (fun e => drawn G rules (k' + 1) e (j + 1) s w) =
      w + (drawn G rules (k' + 1) 0 j (s + 1) (G s 0) +
        total (steps 1 k') (fun e => drawn G rules (k' + 1) e j (s + 1) (G s 0)))
    rw [drawn_first_none leaves one none j w, Nat.add_assoc,
      total_congr_on fun e mem => drawn_other_none leaves one none
        (Nat.lt_of_lt_of_le (Nat.zero_lt_one) (between_of_mem_steps mem).1) j w]

/-- **What a drawer after the first draws later is the same whatever it leaves**, where its later
steps begin with every drawer drawing everything, or there are none. -/
theorem later_same (leaves : ∀ d t a, rules d t a ≤ a) (one : 0 < k) {t j d : Nat}
    (next : j = 0 ∨ ∀ d, d < k → ∀ a, rules d (t + 1) a = 0) (pos : 0 < d) (b : Nat) :
    later G rules k d j t b = later G rules k d j t 0 :=
  match j, next with
  | 0, _ => rfl
  | _ + 1, .inl zero => Nat.noConfusion zero
  | j' + 1, .inr held =>
    (drawn_other_none leaves one held pos j' _).trans (drawn_other_none leaves one held pos j' _).symm

/-- **All draw no less later from what stands from more**, where what stands from nothing is least
and the later steps begin with every drawer drawing everything, or there are none. -/
theorem drawnAll_grows (leaves : ∀ d t a, rules d t a ≤ a) (one : 0 < k) {t j : Nat}
    (next : j = 0 ∨ ∀ d, d < k → ∀ a, rules d (t + 1) a = 0) {x y : Nat} (le : G t x ≤ G t y) :
    drawnAll G rules k j (t + 1) (G t x) ≤ drawnAll G rules k j (t + 1) (G t y) :=
  match j, next with
  | 0, _ => Nat.le_refl _
  | _ + 1, .inl zero => Nat.noConfusion zero
  | j' + 1, .inr held => Nat.le_trans (Nat.le_of_eq (drawnAll_none leaves one held j' _))
      (Nat.le_trans (Nat.add_le_add_right le _)
        (Nat.le_of_eq (drawnAll_none leaves one held j' _).symm))

/-- **A step of the race.** In a revision for position among `k ≥ 2` drawers, where drawer `d`'s
later draw is the same whatever it leaves and all draw no less later from what passes on than from
nothing, `d` leaves nothing. -/
theorem position_step (rev : RevisesPosition G rules rules' k N)
    (leaves : ∀ d t a, rules d t a ≤ a) (two : 2 ≤ k) {t j : Nat} (at_ : t + j + 1 = N) {d : Nat}
    (dk : d < k) (a : Nat) (same : ∀ b, later G rules k d j t b = later G rules k d j t 0)
    (grows : ∀ b, drawnAll G rules k j (t + 1) (G t 0) ≤
      drawnAll G rules k j (t + 1) (G t (pass rules t (d + 1) (k - (d + 1)) b))) :
    rules' d t a = 0 := by
  have best := rev.2 t j at_ d dk a 0 (Nat.zero_le a)
  show rules' d t a = 0
  unfold whole at best
  rw [pass_zero leaves t (d + 1) (k - (d + 1))] at best
  exact position_keeps_nothing two (rev.1 d t a) best (same _) (pass_le leaves t _ _ _)
    (grows _)

/-- **At the last step every best response for position draws everything**, among at least two
drawers, whatever stands next. -/
theorem position_last (rev : RevisesPosition G rules rules' k N)
    (leaves : ∀ d t a, rules d t a ≤ a) (two : 2 ≤ k) {t : Nat} (at_ : t + 1 = N) :
    ∀ d, d < k → ∀ a, rules' d t a = 0 := fun _ dk a =>
  position_step (j := 0) rev leaves two at_ dk a (fun _ => rfl) fun _ => Nat.le_refl _

/-- **Racing for position, every perfect profile draws everything.** Among at least two drawers with
no floor, each ranking its position over the steps that remain, where what stands from nothing is at
most what stands from anything left, every profile perfect for position over `N` steps leaves
nothing at every step `t` with `t + c + 1 = N`, from every level: from the horizon back, a drawer
after the first keeps nothing since what it keeps comes back only to others, and then the first
keeps nothing since what it keeps passes to the others. -/
theorem position_perfect_ends (perfect : PerfectPosition G rules k N) (two : 2 ≤ k)
    (least : ∀ t x, G t 0 ≤ G t x) :
    ∀ c t, t + c + 1 = N → ∀ d, d < k → ∀ a, rules d t a = 0
  | 0, _, at_ => position_last perfect (fun d t a => (perfect.1 d t a)) two at_
  | c + 1, t, at_ =>
    have leaves : ∀ d t a, rules d t a ≤ a := perfect.1
    have one : 0 < k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) two
    have none : ∀ d, d < k → ∀ a, rules d (t + 1) a = 0 :=
      position_perfect_ends perfect two least c (t + 1)
        ((congrArg (· + 1) (Nat.add_right_comm t 1 c)).trans at_)
    have after : ∀ d, 0 < d → d < k → ∀ a, rules d t a = 0 := fun _ pos dk a =>
      position_step perfect leaves two at_ dk a (later_same leaves one (.inr none) pos)
        fun _ => drawnAll_grows leaves one (.inr none) (least t _)
    fun d dk a => match d with
      | 0 =>
        have through : ∀ b, pass rules t 1 (k - 1) b = 0 := fun b =>
          pass_through leaves (after 1 (Nat.zero_lt_one) two) (k - 1) 1 b (Nat.le_refl 1)
            (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) two)
              (Nat.le_of_eq (Becoming.add_sub_of_le (Nat.le_trans (Nat.le_succ 1) two)).symm))
        position_step perfect leaves two at_ dk a
          (fun b => congrArg (fun z => drawn G rules k 0 (c + 1) (t + 1) (G t z))
            ((through b).trans (through 0).symm))
          (fun b => Nat.le_of_eq (congrArg (fun z => drawnAll G rules k (c + 1) (t + 1) (G t z))
            (through b).symm))
      | d' + 1 => after (d' + 1) (Nat.zero_lt_succ d') dk a

/-- **Before the horizon, racing for position draws everything.** -/
theorem position_perfect_draws (perfect : PerfectPosition G rules k N) (two : 2 ≤ k)
    (least : ∀ t x, G t 0 ≤ G t x) {t : Nat} (before : t < N) :
    ∀ d, d < k → ∀ a, rules d t a = 0 :=
  position_perfect_ends perfect two least (N - (t + 1)) t
    ((Nat.add_right_comm t (N - (t + 1)) 1).trans (Becoming.add_sub_of_le before))

/-- **So the base stands at what stands from nothing**, from the first step to the `N`-th. -/
theorem position_levels (perfect : PerfectPosition G rules k N) (two : 2 ≤ k)
    (least : ∀ t x, G t 0 ≤ G t x) (s : Nat) {t : Nat} (before : t < N) :
    levels G rules k s (t + 1) = G t 0 :=
  levels_through perfect.1 (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) two)
    (fun _ lt a => position_perfect_draws perfect two least lt 0
      (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) two) a) s before

/-- **Drawing everything is perfect for position**, among at least two drawers, where what stands
from nothing is least. -/
theorem zero_position_perfect (two : 2 ≤ k) (least : ∀ t x, G t 0 ≤ G t x) (N : Nat) :
    PerfectPosition G (fun _ _ _ => 0) k N :=
  have leaves : ∀ (d t a : Nat), (fun _ _ _ => 0 : Nat → Nat → Nat → Nat) d t a ≤ a :=
    fun _ _ a => Nat.zero_le a
  have one : 0 < k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) two
  have none : ∀ s d, d < k → ∀ a, (fun _ _ _ => 0 : Nat → Nat → Nat → Nat) d s a = 0 :=
    fun _ _ _ _ => rfl
  ⟨fun _ _ a => Nat.zero_le a, fun t j _ d _ a b le => by
    show k * (a - b + later G (fun _ _ _ => 0) k d j t b) +
        whole G (fun _ _ _ => 0) k d j t a 0 ≤
      k * (a - 0 + later G (fun _ _ _ => 0) k d j t 0) + whole G (fun _ _ _ => 0) k d j t a b
    unfold whole
    rw [pass_zero leaves t (d + 1) (k - (d + 1))]
    match d with
    | 0 =>
      have through : ∀ b, pass (fun _ _ _ => 0) t 1 (k - 1) b = 0 := fun b =>
        pass_through leaves (u := 1) (fun _ => rfl) (k - 1) 1 b (Nat.le_refl 1)
          (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) two)
            (Nat.le_of_eq (Becoming.add_sub_of_le (Nat.le_trans (Nat.le_succ 1) two)).symm))
      have same : later G (fun _ _ _ => 0) k 0 j t b = later G (fun _ _ _ => 0) k 0 j t 0 :=
        congrArg (fun z => drawn G (fun _ _ _ => 0) k 0 j (t + 1) (G t z))
          ((through b).trans (through 0).symm)
      rw [same]
      exact position_nothing_best one le (Nat.le_trans (Nat.le_of_eq (through b)) (Nat.zero_le b))
        (Nat.le_of_eq (congrArg (fun z => drawnAll G (fun _ _ _ => 0) k j (t + 1) (G t z))
          (through b).symm))
    | d' + 1 =>
      rw [later_same (G := G) leaves one (j := j) (t := t) (.inr (none (t + 1)))
        (Nat.zero_lt_succ d') b]
      exact position_nothing_best one le (pass_le leaves t _ _ _)
        (drawnAll_grows leaves one (.inr (none (t + 1))) (least t _))⟩

/-- **With one drawer, every profile is perfect for position**: its draw is all that is drawn. -/
theorem position_one (leaves : ∀ d t a, rules d t a ≤ a) (N : Nat) : PerfectPosition G rules 1 N :=
  ⟨leaves, fun t j _ d dk a b _ => by
    match d, dk with
    | 0, _ =>
      show 1 * (a - b + later G rules 1 0 j t b) + (a - rules 0 t a +
          (drawn G rules 1 0 j (t + 1) (G t (rules 0 t a)) + 0)) ≤
        1 * (a - rules 0 t a + later G rules 1 0 j t (rules 0 t a)) +
          (a - b + (drawn G rules 1 0 j (t + 1) (G t b) + 0))
      rw [Nat.one_mul, Nat.one_mul, Nat.add_zero, Nat.add_zero]
      exact Nat.le_of_eq (Nat.add_comm _ _)
    | d' + 1, dk => exact absurd (Nat.le_of_succ_le_succ dk) (Nat.not_succ_le_zero d')⟩

/-- A world where something left stops what stands next: from nothing two stand, from anything
left nothing. -/
def stopping : Nat → Nat → Nat
  | _, 0 => 2
  | _, _ + 1 => 0

namespace Stopping

/-- What stands from nothing is not least: it stands above what stands from one unit. -/
theorem not_least : ¬ ∀ t x, stopping t 0 ≤ stopping t x :=
  fun least => absurd (least 0 1) (by decide)

/-- **Drawing everything is not perfect for position.** With two drawers over two steps, the second,
given one unit at the first step, places itself higher by keeping it: what it keeps stops the two
units the first drawer would draw next. -/
theorem zero_not_perfect : ¬ PerfectPosition stopping (fun _ _ _ => 0) 2 2 :=
  fun perfect => absurd (perfect.2 0 1 rfl 1 (by decide) 1 1 (Nat.le_refl 1)) (by decide)

/-- **In every perfect profile the second drawer keeps what it is given at the first step**, a unit
of one, so that nothing stands for the first drawer next. -/
theorem perfect_keeps {rules : Nat → Nat → Nat → Nat} (perfect : PerfectPosition stopping rules 2 2) :
    rules 1 0 1 = 1 := by
  have leaves : ∀ d t a, rules d t a ≤ a := perfect.1
  have last := position_last perfect leaves (Nat.le_refl 2) (t := 1) rfl
  have none : ∀ d, d < 2 → ∀ a, rules d 1 a = 0 := last
  have own : ∀ b, later stopping rules 2 1 1 0 b = 0 := fun b =>
    (drawn_other_none (G := stopping) leaves (Nat.zero_lt_succ 1) none (Nat.zero_lt_one) 0 _).trans rfl
  have all : ∀ b, whole stopping rules 2 1 1 0 1 b = 1 - b + stopping 0 b := fun b =>
    congrArg (1 - b + ·) ((drawnAll_none (G := stopping) leaves (Nat.zero_lt_succ 1) none 0 _).trans
      (Nat.add_zero _))
  have best := perfect.2 0 1 rfl 1 (by decide) 1 1 (Nat.le_refl 1)
  rw [own, own, all, all] at best
  have le := leaves 1 0 1
  match h : rules 1 0 1 with
  | 0 => rw [h] at best; exact absurd best (by decide)
  | 1 => rfl
  | n + 2 => rw [h] at le; exact absurd (Nat.le_of_succ_le_succ le) (Nat.not_succ_le_zero n)

end Stopping

end InTurn

/-! ### Drawing at once

The same law at a second arrangement. At each step the level `z` is divided into portions, drawer
`d` given `portion d t z`, and all draw at once; what all leave, added, stands at the next step as
`G t` of it, and what lies in no portion does not stand. What a drawer leaves comes back to it only
through its portion of what stands next. Where that return is less than one for one, by the strict
law (`InTurn.floor_of_less`) every perfect profile draws everything, drawing everything is perfect,
and revising from any profile reaches it within one round a step back. -/

namespace AtOnce

/-- The values of `f` below `n`, added. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

/-- What all `k` drawers leave at step `t` of the level `z`. -/
def pool (portion rules : Nat → Nat → Nat → Nat) (k t z : Nat) : Nat :=
  sumTo (fun d => rules d t (portion d t z)) k

/-- What stands at the step after `t`. -/
def next (G : Nat → Nat → Nat) (portion rules : Nat → Nat → Nat → Nat) (k t z : Nat) : Nat :=
  G t (pool portion rules k t z)

/-- What drawer `d` draws over `j` steps from step `t` at level `z`. -/
def drawn (G : Nat → Nat → Nat) (portion rules : Nat → Nat → Nat → Nat) (k d : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | j + 1, t, z => (portion d t z - rules d t (portion d t z)) +
      drawn G portion rules k d j (t + 1) (next G portion rules k t z)

/-- What drawer `d` draws over the `j` steps after `t`, having left `b` of its portion of `z`, the
others leaving as `rules` says. -/
def later (G : Nat → Nat → Nat) (portion rules : Nat → Nat → Nat → Nat) (k d j t z b : Nat) : Nat :=
  drawn G portion rules k d j (t + 1)
    (G t (sumTo (fun e => if e = d then b else rules e t (portion e t z)) k))

/-- The levels along a profile from `s`. -/
def levels (G : Nat → Nat → Nat) (portion rules : Nat → Nat → Nat → Nat) (k s : Nat) : Nat → Nat
  | 0 => s
  | t + 1 => next G portion rules k t (levels G portion rules k s t)

/-- **A revision**, drawing at once: each rule of `rules'` leaves between its floor and all of its
portion, and at every step from every level it leaves what draws its drawer the most, the others
leaving as `rules` says. -/
def Revises (G : Nat → Nat → Nat) (portion low rules rules' : Nat → Nat → Nat → Nat) (k N : Nat) : Prop :=
  (∀ d t a, low d t a ≤ rules' d t a ∧ rules' d t a ≤ a) ∧
  ∀ t j, t + j + 1 = N → ∀ d, d < k → ∀ z b, low d t (portion d t z) ≤ b → b ≤ portion d t z →
    portion d t z - b + later G portion rules k d j t z b ≤
      portion d t z - rules' d t (portion d t z) + later G portion rules k d j t z (rules' d t (portion d t z))

/-- **Perfect**, drawing at once: the profile revises itself. -/
def Perfect (G : Nat → Nat → Nat) (portion low rules : Nat → Nat → Nat → Nat) (k N : Nat) : Prop :=
  Revises G portion low rules rules k N

/-- **Each portion returns less than one for one**: of what stands at the step after `t`, raised by a
positive amount left, drawer `d`'s portion rises by less than that amount. -/
def ReturnsLess (G : Nat → Nat → Nat) (portion : Nat → Nat → Nat → Nat) (k N : Nat) : Prop :=
  ∀ d, d < k → ∀ t, t + 1 < N → ∀ x b, 0 < b → portion d (t + 1) (G t (x + b)) < portion d (t + 1) (G t x) + b

variable {G : Nat → Nat → Nat} {portion : Nat → Nat → Nat → Nat} {k N : Nat}

theorem sumTo_congr {f g : Nat → Nat} : ∀ {n}, (∀ e, e < n → f e = g e) → sumTo f n = sumTo g n
  | 0, _ => rfl
  | n + 1, same => (congrArg (· + f n) (sumTo_congr fun e lt => same e (Nat.lt_succ_of_lt lt))).trans
      (congrArg (sumTo g n + ·) (same n (Nat.lt_succ_self n)))

theorem sumTo_zeros : ∀ n, sumTo (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => sumTo_zeros n

theorem sumTo_zero {f : Nat → Nat} {n : Nat} (zero : ∀ e, e < n → f e = 0) : sumTo f n = 0 :=
  (sumTo_congr (g := fun _ => 0) zero).trans (sumTo_zeros n)

/-- **One summand set apart.** With `d` below `n`, the sum with `b` at `d` is the sum with nothing
there, and `b`. -/
theorem sumTo_set {f : Nat → Nat} {d b : Nat} : ∀ {n}, d < n →
    sumTo (fun e => if e = d then b else f e) n = sumTo (fun e => if e = d then 0 else f e) n + b
  | 0, lt => absurd lt (Nat.not_lt_zero d)
  | n + 1, lt => (Nat.lt_or_ge d n).elim
      (fun dn => by
        show sumTo (fun e => if e = d then b else f e) n + (if n = d then b else f n) =
          sumTo (fun e => if e = d then 0 else f e) n + (if n = d then 0 else f n) + b
        rw [sumTo_set dn, if_neg (Nat.ne_of_gt dn), if_neg (Nat.ne_of_gt dn), Nat.add_right_comm])
      (fun nd => have same : n = d := Nat.le_antisymm nd (Nat.le_of_lt_succ lt)
        have below : ∀ e, e < n → (if e = d then b else f e) = (if e = d then 0 else f e) := fun e en => by
          rw [if_neg (Nat.ne_of_lt (Nat.lt_of_lt_of_le en (Nat.le_of_eq same))),
            if_neg (Nat.ne_of_lt (Nat.lt_of_lt_of_le en (Nat.le_of_eq same)))]
        by
          show sumTo (fun e => if e = d then b else f e) n + (if n = d then b else f n) =
            sumTo (fun e => if e = d then 0 else f e) n + (if n = d then 0 else f n) + b
          rw [sumTo_congr below, if_pos same, if_pos same, Nat.add_zero])

/-- Where every drawer draws everything at a step, drawer `d` draws its portion there and nothing is
left to stand but what stands at nothing. -/
theorem drawn_step {rules : Nat → Nat → Nat → Nat} {d t : Nat} (dk : d < k)
    (zero : ∀ e, e < k → ∀ z, rules e t (portion e t z) = 0) (j w : Nat) :
    drawn G portion rules k d (j + 1) t w = portion d t w + drawn G portion rules k d j (t + 1) (G t 0) := by
  show portion d t w - rules d t (portion d t w) +
    drawn G portion rules k d j (t + 1) (G t (sumTo (fun e => rules e t (portion e t w)) k)) = _
  rw [zero d dk w, Nat.sub_zero, sumTo_zero (fun e ek => zero e ek w)]

/-- **Where the others draw everything later, what a drawer keeps returns less than one for one.** -/
theorem later_less {rules : Nat → Nat → Nat → Nat} (returns : ReturnsLess G portion k N) {d t c z r : Nat}
    (dk : d < k) (here : t + c + 1 = N)
    (after : ∀ s, t + 1 ≤ s → s < N → ∀ e, e < k → ∀ z, rules e s (portion e s z) = 0) (pos : 0 < r) :
    later G portion rules k d c t z r < later G portion rules k d c t z 0 + (r - 0) :=
  match c, here with
  | 0, _ => by
    show 0 < 0 + (r - 0)
    rw [Nat.zero_add, Nat.sub_zero]
    exact pos
  | c' + 1, here =>
    have next_ : t + 1 < N := Nat.lt_of_lt_of_le
      (Nat.lt_succ_of_le (Nat.add_le_add_left (Nat.succ_pos c') t)) (Nat.le_of_eq here)
    have v : ∀ b, later G portion rules k d (c' + 1) t z b =
        portion d (t + 1) (G t (sumTo (fun e => if e = d then 0 else rules e t (portion e t z)) k + b)) +
          drawn G portion rules k d c' (t + 1 + 1) (G (t + 1) 0) := fun b =>
      (drawn_step (G := G) dk (fun e ek z' => after (t + 1) (Nat.le_refl _) next_ e ek z') c' _).trans
        (congrArg (fun x => portion d (t + 1) (G t x) + drawn G portion rules k d c' (t + 1 + 1) (G (t + 1) 0))
          (sumTo_set dk))
    by
      rw [v r, v 0, Nat.sub_zero, Nat.add_right_comm _ (drawn G portion rules k d c' (t + 1 + 1) (G (t + 1) 0)) r]
      exact Nat.add_lt_add_right (returns d dk t next_ _ r pos) _

/-- **Revising from the horizon back, every drawer comes to draw everything.** Where each portion
returns less than one for one, along every sequence of profiles each revising the one before over
`N` steps, with no floor, at every round from `c` on every drawer draws all of its portion at every
step of the last `c`, whatever profile they started from. -/
theorem revisions_drain {fs : Nat → Nat → Nat → Nat → Nat} (returns : ReturnsLess G portion k N)
    (rev : ∀ m, Revises G portion (fun _ _ _ => 0) (fs m) (fs (m + 1)) k N) :
    ∀ c t, t + c = N → ∀ m, c ≤ m → ∀ s, t ≤ s → s < N → ∀ d, d < k → ∀ z, fs m d s (portion d s z) = 0
  | 0, _, at_, _, _, _, le, lt => absurd (Nat.lt_of_lt_of_le lt (Nat.le_of_eq at_.symm)) (Nat.not_lt_of_ge le)
  | c + 1, t, at_, m, enough, s, le, lt =>
    have here : t + c + 1 = N := (Nat.add_assoc t c 1).trans at_
    have later_ := revisions_drain returns rev c (t + 1) ((Nat.add_right_comm t 1 c).trans here)
    have now : ∀ m', c + 1 ≤ m' → ∀ d, d < k → ∀ z, fs m' d t (portion d t z) = 0 := fun m' big d dk z =>
      match m', big with
      | m'' + 1, big =>
        InTurn.floor_of_less (C := later G portion (fs m'') k d c t z) (Nat.zero_le _)
          ((rev m'').1 d t (portion d t z)).2 ((rev m'').2 t c here d dk z 0 (Nat.zero_le _) (Nat.zero_le _))
          (later_less returns dk here (later_ m'' (Nat.le_of_succ_le_succ big)))
    match Nat.lt_or_ge t s with
    | .inl after => later_ m (Nat.le_trans (Nat.le_succ c) enough) s after lt
    | .inr before => (Nat.le_antisymm before le) ▸ now m enough

/-- **Drawing at once, every perfect profile draws everything, and drawing everything is perfect.**
Where each portion returns less than one for one, with no floor, the profile drawing everything is
perfect over every horizon, and every perfect profile has every drawer draw all of its portion at
every step before the horizon: a perfect profile is its own sequence of revisions. -/
theorem drains (returns : ReturnsLess G portion k N) :
    Perfect G portion (fun _ _ _ => 0) (fun _ _ _ => 0) k N ∧
      ∀ rules, Perfect G portion (fun _ _ _ => 0) rules k N →
        ∀ t, t < N → ∀ d, d < k → ∀ z, rules d t (portion d t z) = 0 :=
  ⟨⟨fun _ _ _ => ⟨Nat.le_refl 0, Nat.zero_le _⟩, fun t j at_ d dk z b _ le =>
      have ret : later G portion (fun _ _ _ => 0) k d j t z b ≤
          later G portion (fun _ _ _ => 0) k d j t z 0 + (b - 0) :=
        match b with
        | 0 => Nat.le_add_right _ _
        | b + 1 => Nat.le_of_lt (later_less returns dk at_ (fun _ _ _ _ _ _ => rfl) (Nat.succ_pos b))
      Nat.le_trans (Nat.add_le_add_left ret _) (Nat.le_of_eq
        ((congrArg (portion d t z - b + ·) (Nat.add_comm (later G portion (fun _ _ _ => 0) k d j t z 0) b)).trans
          ((Nat.add_assoc _ b _).symm.trans (congrArg (· + later G portion (fun _ _ _ => 0) k d j t z 0)
            (Naturals.sub_add_cancel le)))))⟩,
   fun rules perfect t lt => revisions_drain (fs := fun _ => rules) returns (fun _ => perfect)
     N 0 (Nat.zero_add N) N (Nat.le_refl N) t (Nat.zero_le t) lt⟩

/-- **Where every drawer draws everything, the base stands at what stands at nothing**, from the first
step to the `N`-th. -/
theorem levels_drained {rules : Nat → Nat → Nat → Nat}
    (zero : ∀ t, t < N → ∀ d, d < k → ∀ z, rules d t (portion d t z) = 0) (s : Nat) {t : Nat} (before : t < N) :
    levels G portion rules k s (t + 1) = G t 0 :=
  congrArg (G t) (sumTo_zero fun e ek => zero t before e ek _)

/-! #### When drawing everything is perfect, and whom restraint pays

`drains` assumed that each portion returns less than one for one. Its converse is exact: drawing
everything is perfect exactly where no drawer's portion of what stands next returns more than one for
one on what it alone leaves, the others drawing everything (`drain_perfect_iff`). In whole amounts
the premise of `drains` says more than it seems: a unit left returns less than a unit, so nothing,
and a portion never rises with what is left (`portion_falls`); then no profile draws any drawer more
than drawing everything (`drain_most`), and what the drain breaks lies beyond every drawer. Where the
drain is perfect and yet a profile holding the level draws each drawer more at every later step than
the drained base gives, it draws every drawer more over a long enough horizon (`holding_draws_more`),
and no profile leaving something at the last step is perfect (`last_draws`). A drawer whose portion
is all that stands finds the drain imperfect wherever the whole returns more than one for one
(`whole_not_drained`); one drawer given the whole drains exactly where the whole never does
(`whole_perfect_iff`). -/

/-- What drawer `d` draws over the steps after `t`, having left `b` there while the others draw
everything: its portion of what stands next from `b`, and its portions of what stands at nothing
after. -/
theorem later_drained {d t c z b : Nat} (dk : d < k) :
    later G portion (fun _ _ _ => 0) k d (c + 1) t z b =
      portion d (t + 1) (G t b) + drawn G portion (fun _ _ _ => 0) k d c (t + 1 + 1) (G (t + 1) 0) :=
  (drawn_step (G := G) dk (fun _ _ _ => rfl) c _).trans
    (congrArg (fun x => portion d (t + 1) (G t x) + drawn G portion (fun _ _ _ => 0) k d c (t + 1 + 1) (G (t + 1) 0))
      ((sumTo_set (f := fun _ => 0) dk).trans
        ((congrArg (· + b) (sumTo_zero fun _ _ => ite_self 0)).trans (Nat.zero_add b))))

/-- From `t + 1 < N`, the steps after `t` to the horizon, one more than some `m`. -/
theorem steps_after {t N : Nat} (lt : t + 1 < N) : ∃ m, t + (m + 1) + 1 = N :=
  match le_dest lt with
  | ⟨m, h⟩ => ⟨m, (Nat.add_assoc t (m + 1) 1).trans ((congrArg (t + ·) (Nat.add_comm m 2)).trans
      ((Nat.add_assoc t 2 m).symm.trans h.symm))⟩

/-- **Drawing everything is perfect exactly where no portion returns more than one for one.** With no
floor, the profile drawing everything is perfect over `N` steps exactly where, at every step before
the last, of what stands next from `b` that drawer `d` alone leaves of its portion, the others drawing
everything, `d`'s portion is at most its portion of what stands at nothing, and `b`. The converse of
`drains`: where some drawer's portion returns more than one for one on what it alone leaves, drawing
everything is not perfect. -/
theorem drain_perfect_iff :
    Perfect G portion (fun _ _ _ => 0) (fun _ _ _ => 0) k N ↔
      ∀ d, d < k → ∀ t, t + 1 < N → ∀ z b, b ≤ portion d t z →
        portion d (t + 1) (G t b) ≤ portion d (t + 1) (G t 0) + b :=
  ⟨fun perfect d dk t lt z b le =>
    match steps_after lt with
    | ⟨m, at_⟩ =>
      have best := perfect.2 t (m + 1) at_ d dk z b (Nat.zero_le b) le
      have best' : portion d t z - b + (portion d (t + 1) (G t b) + drawn G portion (fun _ _ _ => 0) k d m
          (t + 1 + 1) (G (t + 1) 0)) ≤ portion d t z + (portion d (t + 1) (G t 0) + drawn G portion
          (fun _ _ _ => 0) k d m (t + 1 + 1) (G (t + 1) 0)) := by
        rw [later_drained dk, later_drained dk] at best
        exact best
      have added := Nat.add_le_add_right best' b
      by
        rw [Nat.add_right_comm (portion d t z - b), Naturals.sub_add_cancel le, Nat.add_assoc (portion d t z),
          Nat.add_right_comm (portion d (t + 1) (G t 0))] at added
        exact le_of_add_le_add_right _ (Naturals.le_of_add_le_add_left added),
   fun returns => ⟨fun _ _ _ => ⟨Nat.le_refl 0, Nat.zero_le _⟩, fun t j at_ d dk z b _ le =>
    match j, at_ with
    | 0, _ => Nat.add_le_add_right (Nat.sub_le _ b) 0
    | m + 1, at_ =>
      have lt : t + 1 < N := Nat.lt_of_lt_of_le
        (Nat.add_lt_add_left (Nat.succ_lt_succ (Nat.succ_pos m)) t) (Nat.le_of_eq at_)
      have ret := returns d dk t lt z b le
      by
        show portion d t z - b + later G portion (fun _ _ _ => 0) k d (m + 1) t z b ≤
          portion d t z + later G portion (fun _ _ _ => 0) k d (m + 1) t z 0
        rw [later_drained dk, later_drained dk]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right ret _) _) (Nat.le_of_eq (by
          rw [Nat.add_right_comm (portion d (t + 1) (G t 0)) b, ← Nat.add_assoc (portion d t z - b),
            Nat.add_right_comm (portion d t z - b), Naturals.sub_add_cancel le]))⟩⟩

/-- **Where each portion returns less than one for one, a portion never rises with what is left.** In
whole amounts a unit left returns less than a unit, so nothing: at every step before the last, a
drawer's portion of what stands next from `x + b` is at most its portion from `x`. -/
theorem portion_falls (returns : ReturnsLess G portion k N) {d t : Nat} (dk : d < k) (lt : t + 1 < N) :
    ∀ b x, portion d (t + 1) (G t (x + b)) ≤ portion d (t + 1) (G t x)
  | 0, _ => Nat.le_refl _
  | b + 1, x => Nat.le_trans (Nat.le_of_lt_succ (returns d dk t lt (x + b) 1 (Nat.succ_pos 0)))
      (portion_falls returns dk lt b x)

/-- **Where each portion returns less than one for one, drawing everything draws each drawer the
most.** Along every profile whatever, over the steps from `t` to the horizon, drawer `d` draws at most
what it draws where every drawer draws everything: what one leaves returns to no drawer, so restraint
pays none of them. -/
theorem drain_most (returns : ReturnsLess G portion k N) {rules : Nat → Nat → Nat → Nat} {d : Nat}
    (dk : d < k) :
    ∀ j t, t + j = N → ∀ z, drawn G portion rules k d j t z ≤ drawn G portion (fun _ _ _ => 0) k d j t z
  | 0, _, _, _ => Nat.le_refl 0
  | j + 1, t, at_, z =>
    have ih := drain_most returns dk j (t + 1) ((Nat.add_right_comm t 1 j).trans at_)
    have fall : ∀ x, drawn G portion (fun _ _ _ => 0) k d j (t + 1) (G t x) ≤
        drawn G portion (fun _ _ _ => 0) k d j (t + 1) (G t 0) := fun x =>
      match j, at_ with
      | 0, _ => Nat.le_refl 0
      | m + 1, at_ => by
        rw [drawn_step dk (fun _ _ _ => rfl) m, drawn_step dk (fun _ _ _ => rfl) m]
        exact Nat.add_le_add_right (Nat.le_trans
          (Nat.le_of_eq (congrArg (fun y => portion d (t + 1) (G t y)) (Nat.zero_add x).symm))
          (portion_falls returns dk (Nat.lt_of_lt_of_le
            (Nat.add_lt_add_left (Nat.succ_lt_succ (Nat.succ_pos m)) t) (Nat.le_of_eq at_)) x 0)) _
    Nat.le_trans (Nat.add_le_add (Nat.sub_le _ _) (Nat.le_trans (ih _) (fall _)))
      (Nat.le_of_eq (drawn_step dk (fun _ _ _ => rfl) j z).symm)

/-- **At the last step a perfect profile draws everything.** With no floor, in a perfect profile every
drawer draws all of its portion at the horizon's last step: a profile leaving something there is not
perfect. -/
theorem last_draws {rules : Nat → Nat → Nat → Nat} (perfect : Perfect G portion (fun _ _ _ => 0) rules k N)
    {t : Nat} (at_ : t + 1 = N) {d : Nat} (dk : d < k) (z : Nat) : rules d t (portion d t z) = 0 :=
  InTurn.leaves_floor (C := fun _ => 0) (Nat.zero_le _) (perfect.1 d t _).2
    (perfect.2 t 0 at_ d dk z 0 (Nat.le_refl 0) (Nat.zero_le _)) rfl

/-- What drawer `d` draws over `j` steps after `t` where every drawer draws everything, together with
`j`, is at most what it draws along a profile holding the level `y`, where at each of those steps it
draws more than its portion of what stands at nothing gives. -/
theorem drained_add_le {rules : Nat → Nat → Nat → Nat} {y d : Nat} (dk : d < k)
    (holds : ∀ t, next G portion rules k t y = y)
    (more : ∀ t, portion d (t + 1) (G t 0) < portion d (t + 1) y - rules d (t + 1) (portion d (t + 1) y)) :
    ∀ j t, drawn G portion (fun _ _ _ => 0) k d j (t + 1) (G t 0) + j ≤ drawn G portion rules k d j (t + 1) y
  | 0, _ => Nat.le_refl 0
  | j + 1, t => by
    rw [drawn_step dk (fun _ _ _ => rfl) j]
    show _ ≤ portion d (t + 1) y - rules d (t + 1) (portion d (t + 1) y) +
      drawn G portion rules k d j (t + 1 + 1) (next G portion rules k (t + 1) y)
    rw [holds (t + 1), Nat.add_comm j 1, Nat.add_add_add_comm]
    exact Nat.add_le_add (more t) (drained_add_le dk holds more j (t + 1))

/-- **Holding the level draws each drawer more than drawing everything.** Along a profile under which
what stands at every step is the level `y` it started at, where drawer `d` draws at each step after the
first more than its portion of what stands at nothing gives, over `n + 1` steps with its first portion
below `n`, it draws more than where every drawer draws everything. -/
theorem holding_draws_more {rules : Nat → Nat → Nat → Nat} {y d n : Nat} (dk : d < k)
    (holds : ∀ t, next G portion rules k t y = y)
    (more : ∀ t, portion d (t + 1) (G t 0) < portion d (t + 1) y - rules d (t + 1) (portion d (t + 1) y))
    (long : portion d 0 y < n) :
    drawn G portion (fun _ _ _ => 0) k d (n + 1) 0 y < drawn G portion rules k d (n + 1) 0 y := by
  rw [drawn_step dk (fun _ _ _ => rfl) n]
  show _ < portion d 0 y - rules d 0 (portion d 0 y) + drawn G portion rules k d n (0 + 1) (next G portion rules k 0 y)
  rw [holds 0]
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_right long _)
    (Nat.le_of_eq (Nat.add_comm n _))) (Nat.le_trans (drained_add_le dk holds more n 0) (Nat.le_add_left _ _))

/-- **For a drawer given all that stands, drawing everything is not perfect where the whole returns more than one
for one.**
Where drawer `d`'s portion at the step after `t` is all that stands then, and what stands from `b` it
can leave exceeds what stands from nothing by more than `b`, drawing everything is not perfect. -/
theorem whole_not_drained {d t z b : Nat} (dk : d < k) (lt : t + 1 < N)
    (whole : ∀ y, portion d (t + 1) y = y) (within : b ≤ portion d t z) (more : G t 0 + b < G t b) :
    ¬ Perfect G portion (fun _ _ _ => 0) (fun _ _ _ => 0) k N := fun perfect =>
  have le := drain_perfect_iff.1 perfect d dk t lt z b within
  by
    rw [whole, whole] at le
    exact Nat.not_le_of_gt more le

/-- **One drawer given the whole drains exactly where the whole never returns more than one for one.**
For a single drawer whose portion is all that stands, drawing everything is perfect over `N` steps
exactly where, at every step before the last, what stands from any `b` left is at most what stands
from nothing, and `b`. -/
theorem whole_perfect_iff :
    Perfect G (fun _ _ z => z) (fun _ _ _ => 0) (fun _ _ _ => 0) 1 N ↔
      ∀ t, t + 1 < N → ∀ b, G t b ≤ G t 0 + b :=
  ⟨fun perfect t lt b => drain_perfect_iff.1 perfect 0 Nat.zero_lt_one t lt b b (Nat.le_refl b),
   fun whole => drain_perfect_iff.2 fun _ _ t lt _ b _ => whole t lt b⟩

end AtOnce

end Optimum

namespace Web

variable {W : Web F C} {c : C} {f : F}

/-- **Where a drawer leaves nothing, every dependence on the base above what stands at nothing is
broken at the first step.** Along a profile of drawers in turn, each leaving at most what it is given,
one of which leaves nothing at every step before a horizon of at least one step, the base stands from
the first step at what stands at nothing: a formation depending on it, whose need, met at the start,
lies above what stands at nothing at the first step, is broken there. Where two drawers have no floor,
every perfect profile (`Optimum.InTurn.perfect_at_floors`) and every profile revised long enough
(`Optimum.InTurn.revised_at_floors`) is such a profile. -/
theorem drained_broken {G : Nat → Nat → Nat} {rules : Nat → Nat → Nat → Nat} {k N s u : Nat} (uk : u < k)
    (leaves : ∀ d t a, rules d t a ≤ a) (zero : ∀ t, t < N → ∀ a, rules u t a = 0)
    (follows : ∀ t, t ≤ N → W.level t c = Optimum.InTurn.levels G rules k s t)
    (long : 0 < N) (depends : W.requires 0 f c) (low : G 0 0 < W.need 0 f c)
    (start : W.need 0 f c ≤ W.level 0 c) :
    W.Broken 0 f c ∧ ∀ t, t < N → W.level (t + 1) c = G t 0 :=
  have stands : ∀ t, t < N → W.level (t + 1) c = G t 0 := fun t before =>
    (follows (t + 1) before).trans (Optimum.InTurn.levels_through leaves uk zero s before)
  ⟨⟨depends, start, Nat.lt_of_le_of_lt (Nat.le_of_eq (stands 0 long)) low⟩, stands⟩


/-- **Drawing at once, every perfect profile breaks at the first step every dependence above what
stands at nothing.** Where each portion returns less than one for one, along every perfect profile
over a horizon of at least one step, with no floor, the base stands at what stands at nothing after
the first step: a formation depending on it, whose need, met at the start, lies above that, is broken
there (`Optimum.AtOnce.drains`). -/
theorem at_once_broken {G : Nat → Nat → Nat} {portion rules : Nat → Nat → Nat → Nat} {k N s : Nat}
    (returns : Optimum.AtOnce.ReturnsLess G portion k N)
    (perfect : Optimum.AtOnce.Perfect G portion (fun _ _ _ => 0) rules k N)
    (follows : ∀ t, t ≤ N → W.level t c = Optimum.AtOnce.levels G portion rules k s t)
    (long : 0 < N) (depends : W.requires 0 f c) (low : G 0 0 < W.need 0 f c)
    (start : W.need 0 f c ≤ W.level 0 c) : W.Broken 0 f c :=
  ⟨depends, start, Nat.lt_of_le_of_lt (Nat.le_of_eq ((follows 1 long).trans
    (Optimum.AtOnce.levels_drained ((Optimum.AtOnce.drains returns).2 rules perfect) s long))) low⟩
/-- **Racing for position, every perfect profile breaks at the first step every dependence above what
stands from nothing.** Among at least two drawers in turn ranking their position, where what stands
from nothing is at most what stands from anything left, along every profile perfect for position over
a horizon of at least one step, the base stands from the first step at what stands from nothing: a
formation depending on it, whose need, met at the start, lies above what stands from nothing at the
first step, is broken there (`Optimum.InTurn.position_perfect_draws`). -/
theorem position_broken {G : Nat → Nat → Nat} {rules : Nat → Nat → Nat → Nat} {k N s : Nat}
    (perfect : Optimum.InTurn.PerfectPosition G rules k N) (two : 2 ≤ k)
    (least : ∀ t x, G t 0 ≤ G t x)
    (follows : ∀ t, t ≤ N → W.level t c = Optimum.InTurn.levels G rules k s t)
    (long : 0 < N) (depends : W.requires 0 f c) (low : G 0 0 < W.need 0 f c)
    (start : W.need 0 f c ≤ W.level 0 c) :
    W.Broken 0 f c ∧ ∀ t, t < N → W.level (t + 1) c = G t 0 :=
  have stands : ∀ t, t < N → W.level (t + 1) c = G t 0 := fun t before =>
    (follows (t + 1) before).trans (Optimum.InTurn.position_levels perfect two least s before)
  ⟨⟨depends, start, Nat.lt_of_le_of_lt (Nat.le_of_eq (stands 0 long)) low⟩, stands⟩

/-- **Drawing everything is a perfect race for position, and it breaks what depends above nothing.**
Among at least two drawers in turn, where what stands from nothing is at most what stands from
anything left, drawing everything is perfect for position (`Optimum.InTurn.zero_position_perfect`),
and on a web whose base follows it over a horizon of at least one step, a formation depending on the
base, whose need, met at the start, lies above what stands from nothing at the first step, is broken
there. -/
theorem drain_position_broken {G : Nat → Nat → Nat} {k N s : Nat} (two : 2 ≤ k)
    (least : ∀ t x, G t 0 ≤ G t x)
    (follows : ∀ t, t ≤ N → W.level t c = Optimum.InTurn.levels G (fun _ _ _ => 0) k s t)
    (long : 0 < N) (depends : W.requires 0 f c) (low : G 0 0 < W.need 0 f c)
    (start : W.need 0 f c ≤ W.level 0 c) :
    Optimum.InTurn.PerfectPosition G (fun _ _ _ => 0) k N ∧ W.Broken 0 f c :=
  have perfect := Optimum.InTurn.zero_position_perfect two least N
  ⟨perfect, (position_broken perfect two least follows long depends low start).1⟩


/-- **Drawing at once, where no portion returns more than one for one, drawing everything is perfect
and breaks at the first step every dependence above what stands at nothing.** Where, at every step
before the last, no drawer's portion of what stands next returns more than one for one on what it
alone leaves while the others draw everything, the profile drawing everything is perfect
(`Optimum.AtOnce.drain_perfect_iff`); along it, over a horizon of at least one step, a formation
depending on the base, whose need, met at the start, lies above what stands at nothing at the first
step, is broken there. -/
theorem drain_perfect_broken {G : Nat → Nat → Nat} {portion : Nat → Nat → Nat → Nat} {k N s : Nat}
    (returns : ∀ d, d < k → ∀ t, t + 1 < N → ∀ z b, b ≤ portion d t z →
      portion d (t + 1) (G t b) ≤ portion d (t + 1) (G t 0) + b)
    (follows : ∀ t, t ≤ N → W.level t c = Optimum.AtOnce.levels G portion (fun _ _ _ => 0) k s t)
    (long : 0 < N) (depends : W.requires 0 f c) (low : G 0 0 < W.need 0 f c)
    (start : W.need 0 f c ≤ W.level 0 c) :
    Optimum.AtOnce.Perfect G portion (fun _ _ _ => 0) (fun _ _ _ => 0) k N ∧ W.Broken 0 f c :=
  ⟨Optimum.AtOnce.drain_perfect_iff.2 returns,
   ⟨depends, start, Nat.lt_of_le_of_lt (Nat.le_of_eq ((follows 1 long).trans
     (Optimum.AtOnce.levels_drained (N := N) (fun _ _ _ _ _ => rfl) s long))) low⟩⟩

/-- **Where each portion returns less than one for one, what the drain breaks pays no drawer.** Along
every perfect profile over a horizon of at least one step, a dependence on the base above what stands
at nothing, met at the start, is broken at the first step (`at_once_broken`), and along no profile
whatever does any drawer draw more over the horizon than where every drawer draws everything
(`Optimum.AtOnce.drain_most`): keeping the dependence would pay none of them. -/
theorem at_once_beyond {G : Nat → Nat → Nat} {portion rules : Nat → Nat → Nat → Nat} {k N s : Nat}
    (returns : Optimum.AtOnce.ReturnsLess G portion k N)
    (perfect : Optimum.AtOnce.Perfect G portion (fun _ _ _ => 0) rules k N)
    (follows : ∀ t, t ≤ N → W.level t c = Optimum.AtOnce.levels G portion rules k s t)
    (long : 0 < N) (depends : W.requires 0 f c) (low : G 0 0 < W.need 0 f c)
    (start : W.need 0 f c ≤ W.level 0 c) :
    W.Broken 0 f c ∧ ∀ rules' : Nat → Nat → Nat → Nat, ∀ d, d < k → ∀ z,
      Optimum.AtOnce.drawn G portion rules' k d N 0 z ≤
        Optimum.AtOnce.drawn G portion (fun _ _ _ => 0) k d N 0 z :=
  ⟨at_once_broken returns perfect follows long depends low start,
   fun _ _ dk => Optimum.AtOnce.drain_most returns dk N 0 (Nat.zero_add N)⟩

/-- **One drawer given the whole drains where the whole never returns more than one for one, and the
drain still breaks what depends on the base.** For a single drawer whose portion is all that stands,
where at every step before the last what stands from any amount left is at most what stands from
nothing and that amount, drawing everything is perfect (`Optimum.AtOnce.whole_perfect_iff`); along
it a formation depending on the base, whose need, met at the start, lies above what stands at nothing
at the first step, is broken there. Counting the whole of what is drawn does not count what depends
on what is left. -/
theorem whole_drain_broken {G : Nat → Nat → Nat} {N s : Nat}
    (whole : ∀ t, t + 1 < N → ∀ b, G t b ≤ G t 0 + b)
    (follows : ∀ t, t ≤ N → W.level t c = Optimum.AtOnce.levels G (fun _ _ z => z) (fun _ _ _ => 0) 1 s t)
    (long : 0 < N) (depends : W.requires 0 f c) (low : G 0 0 < W.need 0 f c)
    (start : W.need 0 f c ≤ W.level 0 c) :
    Optimum.AtOnce.Perfect G (fun _ _ z => z) (fun _ _ _ => 0) (fun _ _ _ => 0) 1 N ∧ W.Broken 0 f c :=
  ⟨Optimum.AtOnce.whole_perfect_iff.2 whole,
   (drain_perfect_broken (Optimum.AtOnce.drain_perfect_iff.1 (Optimum.AtOnce.whole_perfect_iff.2 whole))
     follows long depends low start).2⟩
end Web

namespace Optimum

namespace Holding

open Diversion

/-- Drawers who leave everything they are given pass it on whole. -/
theorem pass_keep (t : Nat) : ∀ d c b, InTurn.pass (fun _ _ a => a) t d c b = b
  | _, 0, _ => rfl
  | d, c + 1, b => pass_keep t (d + 1) c b

/-- Under the gate, drawers in turn who all leave everything keep the source at two or above. -/
theorem restraint_keeps (k : Nat) : ∀ t, 2 ≤ InTurn.levels (fun _ z => z + gate z) (fun _ _ a => a) k 2 t
  | 0 => Nat.le_refl 2
  | t + 1 => Nat.le_trans (restraint_keeps k t) (Nat.le_trans (Nat.le_of_eq (pass_keep t 0 k _).symm)
      (Nat.le_add_right _ _))

/-- **The gate witness.** From a source at two, the level the dweller needs, under a gate renewing
one unit at every level from one: alone, the course holding the source at two is an optimum of the
order by what the taker draws across `n + 2` steps with capacity three, keeping the dweller met
through the horizon (`gated_alike`). Any number of drawers in turn from two who all leave
everything keep the source at two or above; drawing everything is perfect for them; every perfect
profile breaks the dweller at the first step; and revising from restraint, from round `2 (n + 2)` on
every profile breaks it there. -/
theorem gated_in_turn (n : Nat) {k : Nat} (two : 2 ≤ k) {m : Nat} (enough : 2 * (n + 2) ≤ m) :
    Frontier (OpenCourse gate 3 2) (byDrawn gate (n + 1)) (holding 2 2 (n + 1)) ∧
      (∀ t, t ≤ n + 1 → 2 ≤ (web (level gate 2 2 (n + 1))).level t .source) ∧
      (∀ t, 2 ≤ InTurn.levels (fun _ z => z + gate z) (fun _ _ a => a) k 2 t) ∧
      InTurn.Perfect (fun _ z => z + gate z) (fun _ _ _ => 0) (fun _ _ _ => 0) k (n + 2) ∧
      (∀ rules, InTurn.Perfect (fun _ z => z + gate z) (fun _ _ _ => 0) rules k (n + 2) →
        (web (onSource (InTurn.levels (fun _ z => z + gate z) rules k 2))).Broken 0 .dweller .source) ∧
      (web (onSource (InTurn.levels (fun _ z => z + gate z)
        (InTurn.revised (fun _ z => z + gate z) (fun _ _ _ => 0) k (n + 2) (fun _ _ a => a) m) k 2))).Broken 0
          .dweller .source :=
  have alone := gated_alike n
  have firstPos : 0 < k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) two
  have second : 1 < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) two
  have revised := InTurn.revised_at_floors (G := fun _ z => z + gate z) (N := n + 2) (u := 0) (v := 1) (p := 2)
    Nat.zero_lt_one second (fun _ _ _ => Nat.zero_le _) (fun _ _ => rfl) (fun _ _ => rfl) (Nat.le_refl 2) (.inl rfl)
    (start := fun _ _ a => a) (fun _ _ a => Nat.le_refl a) enough
  ⟨alone.1, alone.2.2.2.1, restraint_keeps k,
   InTurn.floors_perfect Nat.zero_lt_one second (fun _ _ _ => Nat.zero_le _) (fun _ _ => rfl) (fun _ _ => rfl) (n + 2),
   fun rules perfect =>
    (Web.drained_broken (W := web (onSource (InTurn.levels (fun _ z => z + gate z) rules k 2)))
      (c := Place.source) (f := Formation.dweller) firstPos (fun d t a => (perfect.1 d t a).2)
      (fun _ lt => InTurn.perfect_at_floors Nat.zero_lt_one second (fun _ _ => rfl) (fun _ _ => rfl) perfect lt 0 firstPos)
      (fun _ _ => rfl) (Nat.succ_pos (n + 1))
      trivial (Nat.succ_pos 1) (Nat.le_refl 2)).1,
   (Web.drained_broken (W := web (onSource (InTurn.levels (fun _ z => z + gate z)
      (InTurn.revised (fun _ z => z + gate z) (fun _ _ _ => 0) k (n + 2) (fun _ _ a => a) m) k 2)))
      (c := Place.source) (f := Formation.dweller)
      (rules := InTurn.revised (fun _ z => z + gate z) (fun _ _ _ => 0) k (n + 2) (fun _ _ a => a) m) firstPos
      (InTurn.revised_leaves (fun _ _ _ => Nat.zero_le _) (fun _ _ a => Nat.le_refl a) m)
      (fun t lt => revised.1 t lt 0 firstPos) (fun _ _ => rfl) (Nat.succ_pos (n + 1))
      trivial (Nat.succ_pos 1) (Nat.le_refl 2)).1⟩

/-- A capacity of one unit a step for every drawer after the first, none for the first. -/
def oneUnit : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | _ + 1, _, a => a - 1

/-- The first leaves everything at the first step from two up and draws everything otherwise. -/
def keepsFirst : Nat → Nat → Nat
  | 0, z => if 2 ≤ z then z else 0
  | _ + 1, _ => 0

/-- The first keeps as `keepsFirst` says, the others take their unit. -/
def keeping : Nat → Nat → Nat → Nat
  | 0, t, z => keepsFirst t z
  | _ + 1, _, a => a - 1

theorem keepsFirst_le : ∀ t z, keepsFirst t z ≤ z
  | 0, z => if h : 2 ≤ z then Nat.le_of_eq (if_pos h) else Nat.le_trans (Nat.le_of_eq (if_neg h)) (Nat.zero_le z)
  | _ + 1, z => Nat.zero_le z

/-- `b + d` twice is `d` with `b` twice, and `d` again. -/
theorem twice_sum (b d : Nat) : (b + d) + (b + d) = (d + (b + b)) + d :=
  (Nat.add_assoc b d (b + d)).trans ((Nat.add_left_comm b d (b + d)).trans
    ((congrArg (d + ·) (Nat.add_assoc b b d).symm).trans (Nat.add_assoc d (b + b) d).symm))

/-- Under doubling, leaving `a` of `z` and drawing what doubles of the rest after the second takes one,
draws at most what `keepsFirst` draws. -/
theorem keepsFirst_best (z a : Nat) (le : a ≤ z) :
    z - a + ((a - 1) + (a - 1)) ≤
      z - keepsFirst 0 z + ((keepsFirst 0 z - 1) + (keepsFirst 0 z - 1)) :=
  if two : 2 ≤ z then by
    show z - a + ((a - 1) + (a - 1)) ≤
      z - (if 2 ≤ z then z else 0) + (((if 2 ≤ z then z else 0) - 1) + ((if 2 ≤ z then z else 0) - 1))
    rw [if_pos two, Nat.sub_self, Nat.zero_add]
    exact match a, le with
    | 0, _ => match z, two with
      | e + 2, _ => Nat.succ_le_succ (Nat.le_add_right (e + 1) e)
    | b + 1, le => match le_dest le with
      | ⟨d, split⟩ => by
        rw [split, Naturals.add_sub_cancel_left (b + 1) d, Nat.add_right_comm b 1 d]
        show d + (b + b) ≤ (b + d) + (b + d)
        exact Nat.le_trans (Nat.le_add_right _ d) (Nat.le_of_eq (twice_sum b d).symm)
  else by
    show z - a + ((a - 1) + (a - 1)) ≤
      z - (if 2 ≤ z then z else 0) + (((if 2 ≤ z then z else 0) - 1) + ((if 2 ≤ z then z else 0) - 1))
    rw [if_neg two]
    have small : a - 1 = 0 := Becoming.sub_eq_zero_of_le
      (Nat.le_of_lt_succ (Nat.lt_of_le_of_lt le (Nat.gt_of_not_le two)))
    rw [small]
    exact Nat.sub_le z a

/-- Only leaving all three, where the second takes one and what doubles of the rest is drawn after,
draws four. -/
theorem only_three : ∀ f, f ≤ 3 → 4 ≤ 3 - f + ((f - 1) + (f - 1)) → f = 3
  | 0, _, h => absurd h (by decide)
  | 1, _, h => absurd h (by decide)
  | 2, _, h => absurd h (by decide)
  | 3, _, _ => rfl
  | f + 4, le, _ => absurd le (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 3) (Nat.le_add_left 4 f)))

/-- **The capacity witness: a limit on the other's draw makes restraint the best response.** What
stands after a step is twice what is left; over two steps, the first of two drawers can take any
amount and the second one unit a step. The profile in which the first leaves everything at the first
step from two up, and draws everything otherwise, and the second takes its unit, is perfect within
these floors. In every such perfect profile, from three, the second takes its unit, so what the first
leaves returns to it twice, less one: the first leaves everything at the first step, the source stands
at four after it and a dweller needing two, met at three, is kept across the first step. With no
floor every perfect profile breaks it there. -/
theorem doubling_capacity :
    InTurn.Perfect (fun _ z => z + z) oneUnit keeping 2 2 ∧
    (∀ rules, InTurn.Perfect (fun _ z => z + z) oneUnit rules 2 2 →
      rules 0 0 3 = 3 ∧ (web (onSource (InTurn.levels (fun _ z => z + z) rules 2 3))).Kept 0 .dweller .source) ∧
    ∀ rules, InTurn.Perfect (fun _ z => z + z) (fun _ _ _ => 0) rules 2 2 →
      (web (onSource (InTurn.levels (fun _ z => z + z) rules 2 3))).Broken 0 .dweller .source :=
  ⟨⟨fun d t a => match d with
      | 0 => ⟨Nat.zero_le _, keepsFirst_le t a⟩
      | _ + 1 => ⟨Nat.le_refl _, Nat.sub_le a 1⟩,
    fun t j at_ d lt a b floor _ => match t, j, at_, d, lt with
      | 0, 0, h, _, _ => absurd h (by decide)
      | 0, j + 2, h, _, _ => absurd h (Nat.ne_of_gt (Nat.succ_le_succ
          (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le (0 + j))))))
      | 1, j + 1, h, _, _ => absurd h (Nat.ne_of_gt (Nat.succ_le_succ (Nat.succ_le_succ (Nat.le_add_right 1 j))))
      | t + 2, j, h, _, _ => absurd h (Nat.ne_of_gt (Nat.succ_le_succ
          (Nat.le_trans (Nat.le_add_left 2 t) (Nat.le_add_right (t + 2) j))))
      | _, _, _, d + 2, lt => absurd lt (Nat.not_lt_of_ge (Nat.le_add_left 2 d))
      | 0, 1, _, 0, _ => keepsFirst_best a b ‹b ≤ a›
      | 0, 1, _, 1, _ => sub_le_sub_left_of_le floor a
      | 1, 0, _, 0, _ => Nat.sub_le a b
      | 1, 0, _, 1, _ => sub_le_sub_left_of_le floor a⟩,
   fun rules perfect =>
    have last := InTurn.last_at_floor perfect (t := 1) rfl
    have none : ∀ w, InTurn.drawn (fun _ z => z + z) rules 2 1 1 1 w = 0 := fun w => by
      show rules 0 1 w - rules 1 1 (rules 0 1 w) + 0 = 0
      rw [last 0 (Nat.zero_lt_succ 1) w, last 1 (Nat.lt_succ_self 1) (oneUnit 0 1 w)]
      try rfl
    have sec : ∀ a, rules 1 0 a = a - 1 := fun a =>
      InTurn.at_floor perfect (t := 0) (j := 1) rfl (Nat.lt_succ_self 1) a (by
        show InTurn.drawn (fun _ z => z + z) rules 2 1 1 1 _ = InTurn.drawn (fun _ z => z + z) rules 2 1 1 1 _
        rw [none, none])
    have drawnOne : ∀ w, InTurn.drawn (fun _ z => z + z) rules 2 0 1 1 w = w := fun w =>
      congrArg (fun x => w - x + 0) (last 0 (Nat.zero_lt_succ 1) w)
    have laterOne : ∀ b, InTurn.later (fun _ z => z + z) rules 2 0 1 0 b = (b - 1) + (b - 1) := fun b =>
      (drawnOne _).trans (by
        show rules 1 0 b + rules 1 0 b = _
        rw [sec])
    have pick := perfect.2 0 1 rfl 0 (Nat.zero_lt_succ 1) 3 3 (Nat.zero_le 3) (Nat.le_refl 3)
    have three : rules 0 0 3 = 3 := only_three (rules 0 0 3) (perfect.1 0 0 3).2 (by
      rw [laterOne, laterOne] at pick
      exact pick)
    have four : InTurn.levels (fun _ z => z + z) rules 2 3 1 = 4 := by
      show rules 1 0 (rules 0 0 3) + rules 1 0 (rules 0 0 3) = 4
      rw [three, sec]
    ⟨three, Nat.le_succ 2,
     Nat.le_trans (Nat.le_trans (Nat.le_succ 2) (Nat.le_succ 3)) (Nat.le_of_eq four.symm)⟩,
   fun rules perfect =>
    (Web.drained_broken (W := web (onSource (InTurn.levels (fun _ z => z + z) rules 2 3)))
      (c := Place.source) (f := Formation.dweller) (Nat.zero_lt_succ 1) (fun d t a => (perfect.1 d t a).2)
      (fun _ lt => InTurn.perfect_at_floors Nat.zero_lt_one (Nat.lt_succ_self 1) (fun _ _ => rfl) (fun _ _ => rfl)
        perfect lt 0 (Nat.zero_lt_succ 1)) (fun _ _ => rfl)
      (Nat.succ_pos 1) trivial (Nat.succ_pos 1) (Nat.le_succ 2)).1⟩


end Holding

end Optimum

end Becoming
