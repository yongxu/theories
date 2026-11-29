import Becoming.LumpedSeeking
import Becoming.SurvivingDraws

/-!
# What a learner can distinguish when it chooses its questions
AI-written (row PL, 29 November 2026).

The policy chooses each question from the history of questions and labels. The force of the support premise is in
`supportLik`: every rule gives every answer to a zero-source-weight question likelihood zero. “Every policy” ranges over learners answered only by this
source, including a learner that retrains on its history. To separate rules that agree on
this support, an answer must come from beyond it, at a question where the rules differ.

* A fitting course weighs the product of the policy choices and source weights along that
  history (`questionWeight`, `seek_weight_factor`). On a single possible course the factor
  is common to fitting rules and cancels from their posterior ratios. With unit choice weights,
  the weight of the target-labelled record equals `SurvivingDraws.drawWeight` (`seek_passive`).
* On a course whose choices and source weights are positive at every recorded step, positive
  likelihood is equivalent to matching every answer (`seek_pos_iff_fits`). For a listed ID
  of positive prior, its posterior part on that exact record is positive exactly when
  `Narrowing.learn` retains its rule (`posterior_pos_iff_learn`, by
  `ConditionalWeights.posterior_single` and `Narrowing.mem_learn`). Its fixed-question,
  real-valued twin is `ProbabilisticLearning.PosteriorConcentration.noiseless_support_iff_learn`.
* Agreement on positive-weight questions ties every outcome (`tied_on_support`) and gives
  every course the same weight under both rules (`seek_on_support`, by `LumpedSeeking.seek_tied`).
  A positive-weight record preserves a strict prior preference for a twin among IDs listed
  once (`prior_order_on_support`, by `LumpedSeeking.seeking_keeps_order`).
* After any history of positive weight under one rule, choosing a supported question with
  positive weight separates the rules if their labels differ (`one_step_separates`).
  On the resulting record the rival's posterior part is zero (`posterior_of_separating_step`,
  by `ConditionalWeights.posterior_single`). In `wrong_prior_refuted` the rival starts
  with twice the true rule's weight and one answer gives it zero posterior weight.
* All zero-weight questions can take prescribed labels simultaneously (`off_support_twin`).
  Told beside it are `Learning.every_free` and `Learning.every_determines_nothing`.
* Scaling source weights by `c` on support and keeping the new weights elsewhere gives
  exactly two error masses (`shift_terms`). An upper bound on the ratio at supported errors
  yields `shift_mass_le`, and equality there yields `shift_mass_eq`. A Boolean twin attains
  the whole new mass off support with zero source error (`twin_attains_off_support`).
  `shift_share_le` carries both source and target totals for the comparison of shares.

**Standing.** The shift bound is the known bounded-ratio decomposition in counting form.
Importance weighting under covariate shift is the setting of work by Sugiyama and by Cortes,
Mansour and Mohri. Related work on distribution shift includes Shimodaira (2000) and
Ben-David et al. (2010).
Told beside it are `ExpectedFreeEnergyReals.seeking_blind_to_split` and
`PerformativeRecognition.static_probe_schedule_gamed`.
-/

namespace Becoming.SeekingOffSupport

open ConditionalWeights LumpedSeeking

variable {X Y H : Type}

/-- The likelihood of a reported label under a rule indexed by a hypothesis ID. -/
def supportLik [DecidableEq Y] (w : X → Nat) (rule : H → X → Y) (x : X) (h : H) (b : Y) : Nat :=
  if rule h x = b then w x else 0

/-- Product of each recorded question's choice weight at its own history and its source weight. -/
abbrev questionWeight (choose : List (X × Y) → X → Nat) (w : X → Nat) : List (X × Y) → Nat :=
  seekWeight choose (fun x (_ : Unit) _ => w x) ()

/-- Unit choice weights on a correctly labelled course give the independent draw weight. -/
theorem seek_passive (w : X → Nat) (f : X → Bool) (c : List (X × Unit)) :
    seekWeight (fun _ _ => 1) (supportLik w (fun _ => f)) () (SurvivingDraws.record f c) =
      SurvivingDraws.drawWeight w c := by
  induction c with
  | nil => rfl
  | cons p c ih =>
    change 1 * (if f p.1 = f p.1 then w p.1 else 0) * _ = w p.1 * _
    rw [Nat.one_mul, if_pos rfl]
    exact congrArg (w p.1 * ·) ih

/-- The share of one ID after restricting the course list to an exact record. -/
abbrev posteriorOn [DecidableEq H] [DecidableEq Y] (prior : H → Nat) (lik : H → Y → Nat)
    (hs : List H) (records : List Y) (c : Y) (h : H) : Share :=
  share (openSteps hs records)
    (ConditionalWeights.restrict (fun p => decide (p.2 = c)) (pairWeight prior lik))
    (fun p => decide (p.1 = h))

theorem record_mass_pos [DecidableEq Y] (v : Y → Nat) {records : List Y} {c : Y}
    (listed : c ∈ records) : 0 < mass records v (fun d => decide (d = c)) ↔ 0 < v c := by
  rw [mass_eq_total]
  constructor
  · intro pos
    obtain ⟨d, _, weight⟩ := total_pos records pos
    by_cases same : d = c
    · subst d
      rw [decide_eq_true rfl] at weight
      exact weight
    · rw [decide_eq_false same] at weight
      exact absurd weight (Nat.lt_irrefl 0)
  · intro pos
    apply total_pos_of_mem listed
    change 0 < (if decide (c = c) = true then v c else 0)
    rw [decide_eq_true rfl]
    exact pos

/-- On an exact record, a listed ID has positive posterior part precisely when its prior
and its likelihood there are positive. The course list may contain repetitions. -/
theorem posterior_part_pos [DecidableEq H] [DecidableEq Y] (prior : H → Nat) (lik : H → Y → Nat)
    {hs : List H} (distinct : Distinct hs) {h : H} (mem : h ∈ hs) {records : List Y} {c : Y}
    (listed : c ∈ records) :
    0 < (posteriorOn prior lik hs records c h).part ↔ 0 < prior h ∧ 0 < lik h c := by
  unfold posteriorOn
  rw [posterior_single prior lik records (fun d => decide (d = c)) distinct mem]
  refine ⟨fun pos => ?_, fun ⟨priorPos, likPos⟩ =>
    Nat.mul_pos priorPos ((record_mass_pos _ listed).mpr likPos)⟩
  obtain ⟨priorPos, massPos⟩ := Propagation.pos_of_mul_pos pos
  exact ⟨priorPos, (record_mass_pos _ listed).mp massPos⟩

theorem posterior_refutes [DecidableEq H] [DecidableEq Y] (prior : H → Nat) (lik : H → Y → Nat)
    {hs : List H} (distinct : Distinct hs) {i j : H} (hj : j ∈ hs) {records : List Y} {c : Y}
    (listed : c ∈ records) (separates : 0 < lik i c ∧ lik j c = 0) :
    let post := posteriorOn prior lik hs records c
    0 < mass records (lik i) (fun d => decide (d = c)) ∧ (post j).part = 0 ∧ (post j).le (post i) := by
  intro post
  have zero : (post j).part = 0 := Nat.eq_zero_of_not_pos fun pos =>
    Nat.ne_of_gt ((posterior_part_pos prior lik distinct hj listed).mp pos).2 separates.2
  refine ⟨(record_mass_pos _ listed).mpr separates.1, zero, ?_⟩
  change (post j).part * (post i).whole ≤ _
  rw [zero, Nat.zero_mul]
  exact Nat.zero_le _

section Seeking

variable [DecidableEq Y] {w : X → Nat} {rule : H → X → Y} {i j : H}

theorem tied_on_support (agree : ∀ x, 0 < w x → rule i x = rule j x) (x : X) :
    Tied (supportLik w rule x) i j := by
  intro b
  unfold supportLik
  cases Nat.eq_zero_or_pos (w x) with
  | inl zero =>
    rw [zero]
    exact (ite_self 0).trans (ite_self 0).symm
  | inr pos => rw [agree x pos]

theorem seek_on_support (choose : List (X × Y) → X → Nat)
    (agree : ∀ x, 0 < w x → rule i x = rule j x) (course : List (X × Y)) :
    seekWeight choose (supportLik w rule) i course = seekWeight choose (supportLik w rule) j course :=
  seek_tied choose (tied_on_support agree) course

theorem prior_order_on_support [DecidableEq H] (prior : H → Nat) (choose : List (X × Y) → X → Nat)
    {hs : List H} (courses : List (List (X × Y))) (rec : List (X × Y) → Bool)
    (distinct : Distinct hs) (hi : i ∈ hs) (hj : j ∈ hs)
    (agree : ∀ x, 0 < w x → rule i x = rule j x)
    (weighs : 0 < mass courses (seekWeight choose (supportLik w rule) i) rec)
    (wrong : prior i < prior j) :
    let weights := pairWeight prior (seekWeight choose (supportLik w rule))
    let posterior := fun h => share (openSteps hs courses)
      (ConditionalWeights.restrict (fun c => rec c.2) weights) (fun c => decide (c.1 = h))
    ¬ (posterior j).le (posterior i) :=
  seeking_keeps_order prior choose (supportLik w rule) courses rec distinct hi hj
    (tied_on_support agree) weighs wrong

/-- Every fitted label keeps the common course weight. A single mismatch zeros it. -/
theorem seek_weight_factor (choose : List (X × Y) → X → Nat) (h : H) (c : List (X × Y)) :
    seekWeight choose (supportLik w rule) h c =
      ConditionalWeights.restrict (fun d => d.all (fun o => decide (rule h o.1 = o.2)))
        (questionWeight choose w) c := by
  induction c with
  | nil => rfl
  | cons o c ih =>
    let test := fun p : X × Y => decide (rule h p.1 = p.2)
    change choose c o.1 * (if rule h o.1 = o.2 then w o.1 else 0) * _ =
      if (test o && c.all test) = true then choose c o.1 * w o.1 * questionWeight choose w c else 0
    rw [ih]
    change _ * (if c.all test = true then questionWeight choose w c else 0) = _
    by_cases same : rule h o.1 = o.2
    · rw [if_pos same, show test o = true from decide_eq_true same]
      cases c.all test <;> first | rfl | exact Nat.mul_zero _
    · rw [if_neg same, show test o = false from decide_eq_false same, Nat.mul_zero, Nat.zero_mul]
      rfl

/-- The right side is definitionally `Narrowing.Fits (rule h) c` for Boolean labels. -/
theorem seek_pos_iff_fits (choose : List (X × Y) → X → Nat) (h : H) {c : List (X × Y)}
    (available : 0 < questionWeight choose w c) :
    0 < seekWeight choose (supportLik w rule) h c ↔ ∀ o ∈ c, rule h o.1 = o.2 := by
  rw [seek_weight_factor]
  let test := fun o : X × Y => decide (rule h o.1 = o.2)
  change (0 < (if c.all test = true then questionWeight choose w c else 0)) ↔ _
  constructor
  · intro pos o mem
    cases ok : c.all test with
    | false => rw [ok] at pos; exact absurd pos (Nat.lt_irrefl 0)
    | true => exact of_decide_eq_true (ListTests.all_sound test ok o mem)
  · intro fits
    rw [if_pos (ListTests.all_complete test (fun o mem => decide_eq_true (fits o mem)))]
    exact available

theorem posterior_pos_iff_learn [DecidableEq H] [DecidableEq X] (prior : H → Nat)
    (choose : List (X × Bool) → X → Nat) {rules : H → X → Bool} {hs : List H}
    (distinct : Distinct hs) {h : H} (mem : h ∈ hs) (priorPos : 0 < prior h)
    {courses : List (List (X × Bool))} {c : List (X × Bool)} (listed : c ∈ courses)
    (available : 0 < questionWeight choose w c) :
    0 < (posteriorOn prior (seekWeight choose (supportLik w rules)) hs courses c h).part ↔
      rules h ∈ Narrowing.learn (hs.map rules) c := by
  have fits : 0 < seekWeight choose (supportLik w rules) h c ↔ Narrowing.Fits (rules h) c :=
    seek_pos_iff_fits choose h available
  exact (posterior_part_pos prior _ distinct mem listed).trans
    ((Iff.intro (fun hp => ⟨ListTests.mem_map_of mem, fits.mp hp.2⟩)
      (fun kept => ⟨priorPos, fits.mpr kept.2⟩)).trans (Narrowing.mem_learn _ _ _).symm)

/-- A mismatch refutes the rival on any course possible under the first rule. -/
theorem seek_refutes (choose : List (X × Y) → X → Nat) {c : List (X × Y)}
    (possible : 0 < seekWeight choose (supportLik w rule) i c)
    (mismatch : ¬ ∀ o ∈ c, rule j o.1 = o.2) :
    0 < seekWeight choose (supportLik w rule) i c ∧ seekWeight choose (supportLik w rule) j c = 0 :=
  have available := Nat.lt_of_lt_of_le possible (Nat.le_trans (Nat.le_of_eq (seek_weight_factor choose i c))
    (restrict_le _ _ _))
  ⟨possible, Nat.eq_zero_of_not_pos fun pos => mismatch ((seek_pos_iff_fits choose j available).mp pos)⟩

theorem one_step_separates (choose : List (X × Y) → X → Nat) {c : List (X × Y)} {x : X}
    (reached : 0 < seekWeight choose (supportLik w rule) i c)
    (chosen : 0 < choose c x) (pos : 0 < w x) (apart : rule i x ≠ rule j x) :
    0 < seekWeight choose (supportLik w rule) i ((x, rule i x) :: c) ∧
      seekWeight choose (supportLik w rule) j ((x, rule i x) :: c) = 0 :=
  seek_refutes choose (by
    change 0 < choose c x * (if rule i x = rule i x then w x else 0) * _
    rw [if_pos rfl]
    exact Nat.mul_pos (Nat.mul_pos chosen pos) reached) (fun fit => apart (fit _ (.head _)).symm)

theorem posterior_of_separating_step [DecidableEq H] [DecidableEq X] (prior : H → Nat)
    (choose : List (X × Y) → X → Nat) {hs : List H} (distinct : Distinct hs) (hj : j ∈ hs)
    {c : List (X × Y)} {x : X} (reached : 0 < seekWeight choose (supportLik w rule) i c)
    (chosen : 0 < choose c x) (pos : 0 < w x) (apart : rule i x ≠ rule j x)
    {courses : List (List (X × Y))} (listed : (x, rule i x) :: c ∈ courses) :
    let lik := seekWeight choose (supportLik w rule)
    let course := (x, rule i x) :: c
    let post := posteriorOn prior lik hs courses course
    0 < mass courses (lik i) (fun d => decide (d = course)) ∧
      (post j).part = 0 ∧ (post j).le (post i) :=
  posterior_refutes prior _ distinct hj listed (one_step_separates choose reached chosen pos apart)

/-- One question with two possible answers. The prior favours the rule answering true
two to one. The false answer is possible under the other rule and refutes the rival. -/
theorem wrong_prior_refuted :
    let prior := fun h : Bool => if h then 2 else 1
    let lik := seekWeight (fun _ _ => 1) (supportLik (fun _ : Unit => 1) (fun (h : Bool) _ => h))
    let courses := [[((), false)], [((), true)]]
    let record := fun d => decide (d = [((), false)])
    let posterior := fun h => share (openSteps [false, true] courses)
      (ConditionalWeights.restrict (fun p => record p.2) (pairWeight prior lik))
      (fun p => decide (p.1 = h))
    prior false < prior true ∧ ¬ (posterior false).le (posterior true) ∧
      0 < mass courses (lik false) record ∧
      (posterior true).part = 0 ∧ (posterior true).le (posterior false) := by
  intro prior lik courses record posterior
  have distinct : Distinct [false, true] :=
    ⟨fun mem => (match mem with | .tail _ no => nomatch no), (fun mem => nomatch mem), trivial⟩
  exact ⟨Nat.lt_succ_self 1, Nat.not_succ_le_zero 0, posterior_of_separating_step (i := false) (j := true)
    (w := fun _ : Unit => 1) (rule := fun h _ => h) prior (fun _ _ => 1) distinct
    (.tail _ (.head _)) (c := []) (x := ()) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    (Nat.zero_lt_succ _) (fun e => nomatch e) (.head _)⟩

end Seeking

/-- Use the proposed labels at every zero-weight question. A constant proposal gives any
specified value at any such point, even without decidable equality on questions. -/
theorem off_support_twin (w : X → Nat) (g labels : X → Y) :
    ∃ twin : X → Y, (∀ x, 0 < w x → twin x = g x) ∧
      ∀ x, w x = 0 → twin x = labels x :=
  ⟨fun x => if w x = 0 then labels x else g x,
   fun _ pos => if_neg (Nat.ne_of_gt pos), fun _ zero => if_pos zero⟩

/-- Taking the largest permitted weight on support and retaining the new weight elsewhere
gives exactly the two terms of the shift bound. -/
theorem shift_terms (xs : List X) (w w' : X → Nat) (err : X → Bool) (c : Nat) :
    mass xs (fun x => if w x = 0 then w' x else c * w x) err =
      c * mass xs w err + mass xs w' (fun x => err x && (w x == 0)) := by
  rw [← mass_mul_left c w err xs, mass_eq_total, mass_eq_total, mass_eq_total, ← total_add]
  apply total_congr
  intro x
  cases err x with
  | false => rfl
  | true =>
    cases w x with
    | zero => exact (Nat.zero_add _).symm
    | succ _ => rfl

theorem shift_mass_le (xs : List X) (w w' : X → Nat) (err : X → Bool) (c : Nat)
    (bound : ∀ x ∈ xs, err x = true → 0 < w x → w' x ≤ c * w x) :
    mass xs w' err ≤ c * mass xs w err + mass xs w' (fun x => err x && (w x == 0)) := by
  rw [← shift_terms]
  rw [mass_eq_total, mass_eq_total]
  apply total_le
  intro x mem
  cases he : err x with
  | false => exact Nat.le_refl 0
  | true =>
    cases Nat.eq_zero_or_pos (w x) with
    | inl zero => rw [if_pos zero]; exact Nat.le_refl _
    | inr pos =>
      rw [if_neg (Nat.ne_of_gt pos)]
      exact bound x mem he pos

theorem shift_mass_eq (xs : List X) (w w' : X → Nat) (err : X → Bool) (c : Nat)
    (scale : ∀ x ∈ xs, err x = true → 0 < w x → w' x = c * w x) :
    mass xs w' err = c * mass xs w err + mass xs w' (fun x => err x && (w x == 0)) := by
  rw [← shift_terms]
  apply mass_congr_mem
  intro x mem
  cases he : err x with
  | false => rfl
  | true =>
    cases Nat.eq_zero_or_pos (w x) with
    | inl zero => rw [if_pos zero]
    | inr pos =>
      rw [if_neg (Nat.ne_of_gt pos)]
      exact scale x mem he pos

/-- With positive totals this is the bound for error shares. Cross-multiplication keeps
the count meaningful also for zero totals. -/
theorem shift_share_le (xs : List X) (w w' : X → Nat) (err : X → Bool) (c : Nat)
    (bound : ∀ x ∈ xs, err x = true → 0 < w x →
      mass xs w (fun _ => true) * w' x ≤ (c * mass xs w' (fun _ => true)) * w x) :
    let oldTotal := mass xs w (fun _ => true)
    let newTotal := mass xs w' (fun _ => true)
    oldTotal * mass xs w' err ≤ (c * newTotal) * mass xs w err +
      oldTotal * mass xs w' (fun x => err x && (w x == 0)) := by
  let oldTotal := mass xs w (fun _ => true)
  have h := shift_mass_le xs w (fun x => oldTotal * w' x) err
    (c * mass xs w' (fun _ => true)) bound
  rw [mass_mul_left, mass_mul_left] at h
  exact h

theorem twin_attains_off_support (xs : List X) (w w' : X → Nat) (g : X → Bool) :
    ∃ twin : X → Bool, (∀ x, 0 < w x → twin x = g x) ∧
      mass xs w (fun x => twin x != g x) = 0 ∧
      mass xs w' (fun x => twin x != g x) = mass xs w' (fun x => w x == 0) := by
  obtain ⟨twin, on, off⟩ := off_support_twin w g (fun x => !(g x))
  have err : ∀ x, (twin x != g x) = (w x == 0) := by
    intro x
    cases n : w x with
    | zero => rw [off x n]; cases g x <;> rfl
    | succ k => rw [on x (n ▸ Nat.succ_pos k)]; cases g x <;> rfl
  have old : mass xs w (fun x => twin x != g x) = 0 := by
    apply Eq.trans (mass_congr (w' := w) (e' := fun _ => false) (fun x => ?_) xs) (mass_none w xs)
    rw [err x]
    cases w x <;> rfl
  refine ⟨twin, on, old, ?_⟩
  have correct (x : X) (pos : 0 < w x) : (twin x != g x) = false := by
    rw [on x pos]
    cases g x <;> rfl
  rw [shift_mass_eq xs w w' _ 1 (fun x _ bad pos => nomatch (correct x pos).symm.trans bad),
    old, Nat.mul_zero, Nat.zero_add]
  apply mass_congr
  intro x
  rw [err x]
  cases (w x == 0) <;> rfl

end Becoming.SeekingOffSupport
