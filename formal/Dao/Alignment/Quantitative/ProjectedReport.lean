import Dao.Core.Kernel.Observation
import Dao.Analysis.Geometry.EuclideanProjection

/-!
# When can one extra number recover a projected score?

The reader sees a fixed projection of the input and one register after a
finite, unreported sequence of writes and copies. A direct writer can put
any number at its own site. A copy can follow exactly one graph edge.
The reader knows the initialization rule. A variant also transmits a
label of the site the number came from. Even the empty history is possible.

An isolated register may still receive an inaccurate initial reading by
copy. The exact criterion accounts for that possibility. If a direct
writer can reach the register, the optimal worst-case error on the unit
ball has a closed form, even allowing nonlinear decoders.
-/

namespace Dao.Alignment.Quantitative.ProjectedReport

open Dao.Core.Kernel.Observation Dao.Analysis.Geometry.EuclideanProjection

variable {V : Type*} {G : WriteGraph V} {W : V → Prop} {a : V}

/-- The two permitted operations, recorded in order with the last one outside. -/
inductive History (G : WriteGraph V) (W : V → Prop) where
  | start
  | put (past : History G W) (i : V) (allowed : W i) (value : ℝ)
  | copy (past : History G W) (i j : V) (edge : G.edge i j)

variable [DecidableEq V]

/-- Run the history on an initial collection of numbers. -/
def History.read (init : V → ℝ) : History G W → V → ℝ
  | .start, i => init i
  | .put past i _ value, j => if j = i then value else past.read init j
  | .copy past i j _, k => if k = j then past.read init i else past.read init k

/-- A label follows the value, including on copies. Direct writes start
a new record at the writing site. -/
def History.origin : History G W → V → V
  | .start, i => i
  | .put past i _ _, j => if j = i then i else past.origin j
  | .copy past i j _, k => if k = j then past.origin i else past.origin k

private theorem relay {i j : V} (p : WriteReach G i j) (h : History G W) :
    ∃ k : History G W, k.origin j = h.origin i ∧
      ∀ init, k.read init j = h.read init i := by
  induction p generalizing h with
  | one e => exact ⟨.copy h _ _ e, by simp [History.origin, History.read]⟩
  | more e _ ih =>
    obtain ⟨k, src, hk⟩ := ih (.copy h _ _ e)
    exact ⟨k, by simpa [History.origin] using src, fun init => by rw [hk]; simp [History.read]⟩

/-- Produce one finite history that works on every input. -/
theorem overwrite (reach : WriteClosure G W a) (value : ℝ) :
    ∃ h : History G W, ∀ init, h.read init a = value := by
  rcases reach with ha | ⟨i, hi, path⟩
  · exact ⟨.put .start a ha value, fun _ => by simp [History.read]⟩
  · obtain ⟨h, _, hh⟩ := relay path (.put .start i hi value)
    exact ⟨h, fun init => by rw [hh]; simp [History.read]⟩

private def upstreamCut (safe : ¬ WriteClosure G W a) : AirGapCut G W a where
  shielded i := i = a ∨ WriteReach G i a
  anchorIn := .inl rfl
  policyDisjoint := by
    rintro i hi (rfl | path)
    · exact safe (.inl hi)
    · exact safe (.inr ⟨i, hi, path⟩)
  backwardClosed := by
    rintro i (rfl | path) j e
    · exact .inr (.one e)
    · exact .inr (.more e path)

private theorem canSupply (safe : ¬ WriteClosure G W a)
    (i : V) (hi : (upstreamCut safe).shielded i) :
    ∃ h : History G W, h.origin a = i ∧ ∀ init, h.read init a = init i := by
  rcases hi with rfl | path
  · exact ⟨.start, rfl, fun _ => rfl⟩
  · exact relay path .start

/-- Induction over the actual copies identifies both the source and its
original value, even when the initial registers use different conventions. -/
theorem protectedRead (cut : AirGapCut G W a) (init : V → ℝ) (h : History G W) :
    cut.shielded (h.origin a) ∧ h.read init a = init (h.origin a) := by
  suffices ∀ i, cut.shielded i →
      cut.shielded (h.origin i) ∧ h.read init i = init (h.origin i) from
    this a cut.anchorIn
  induction h with
  | start => exact fun _ hi => ⟨hi, rfl⟩
  | put past j hw value ih =>
    intro i hi
    have ne : i ≠ j := fun eq => cut.policyDisjoint j hw (eq ▸ hi)
    simpa [History.read, History.origin, ne] using ih i hi
  | copy past j k e ih =>
    intro i hi
    by_cases eq : i = k
    · subst i
      simpa [History.read, History.origin] using ih j (cut.backwardClosed k hi j e)
    · simpa [History.read, History.origin, eq] using ih i hi

variable {d : ℕ}
local notation "E" => Fin d → ℝ

/-- The input and the history exist. Only the two resulting readings travel. -/
noncomputable def message (P : OrthogonalProjection d) (init : E → V → ℝ) (a : V)
    (z : E × History G W) : E × ℝ :=
  (P.proj z.1, z.2.read (init z.1) a)

private theorem decompose (P : OrthogonalProjection d) (v x : E) :
    eucDot v x = eucDot v (P.proj x) + eucDot (v - P.proj v) x := by
  rw [eucDotSubLeft, P.symmetric]
  ring

/-- One initially linear record at each site. The directions are arbitrary. -/
def records (w : V → E) (x : E) (i : V) : ℝ := eucDot (w i) x

private theorem equalCoefficients {u v : E} (same : ∀ x, eucDot u x = eucDot v x) :
    u = v := by
  apply sub_eq_zero.mp
  apply (eucSqNormEqZeroIff _).mp
  rw [eucSqNorm, eucDotSubLeft, same, sub_self]

/-- Two records subject to a common interpretation have to use the
same coefficients, even though the reader could be nonlinear. -/
private theorem forcedCode (P : OrthogonalProjection d) (v f g : E) (loss : P.proj v ≠ v)
    (compare : ∀ x y, P.proj x = P.proj y → eucDot f x = eucDot g y →
      eucDot v x = eucDot v y) :
    f = P.proj g + (eucDot g (v - P.proj v) / eucDot v (v - P.proj v)) • (v - P.proj v) ∧
    eucDot g (v - P.proj v) / eucDot v (v - P.proj v) ≠ 0 := by
  let r := v - P.proj v
  have hidden : P.proj r = 0 := by
    rw [show r = v - P.proj v from rfl, map_sub, P.idempotent, sub_self]
  have signal : eucDot v r ≠ 0 := by
    rw [decompose P v r, hidden, eucDotZeroRight, zero_add]
    exact fun h => loss (sub_eq_zero.mp ((eucSqNormEqZeroIff r).mp h)).symm
  have response : eucDot g r ≠ 0 := by
    intro blind
    have eq := compare 0 r (by rw [hidden, map_zero]) ((eucDotZeroRight _).trans blind.symm)
    exact signal (eq.symm.trans (eucDotZeroRight _))
  let c := eucDot g r / eucDot v r
  refine ⟨equalCoefficients ?_, div_ne_zero response signal⟩
  intro x
  let z := (eucDot f x - eucDot g (P.proj x)) / eucDot g r
  have matchRead : eucDot f x = eucDot g (P.proj x) + z * eucDot g r := by
    unfold z
    rw [div_mul_cancel₀ _ response, add_sub_cancel]
  have scores := compare x (P.proj x + z • r)
    (by rw [map_add, P.idempotent, map_smul, hidden, smul_zero, add_zero])
    (by rw [eucDotAddRight, eucDotSmulRight]; exact matchRead)
  rw [decompose P v x, eucDotAddRight, eucDotSmulRight] at scores
  have scale : eucDot r x = z * eucDot v r := add_left_cancel scores
  change eucDot f x = eucDot (P.proj g + c • r) x
  rw [eucDotAddLeft, P.symmetric, eucDotSmulLeft, scale]
  have cancel : c * (z * eucDot v r) = z * eucDot g r := by
    rw [mul_left_comm, show c * eucDot v r = _ from div_mul_cancel₀ _ signal]
  rw [cancel]
  exact matchRead

private theorem hiddenDirection (P : OrthogonalProjection d) (v : E) :
    ∃ x, eucNorm x ≤ 1 ∧ P.proj x = 0 ∧
      eucDot v x = eucNorm (v - P.proj v) ∧
      ∀ u, eucDot u (v - P.proj v) = 0 → eucDot u x = 0 := by
  let r := v - P.proj v
  by_cases trivial : r = 0
  · refine ⟨0, by rw [eucNormZero]; exact zero_le_one, map_zero _, ?_, fun u _ => eucDotZeroRight u⟩
    rw [eucDotZeroRight, show v - P.proj v = 0 from trivial, eucNormZero]
  have pos := eucNormPosOfNeZero trivial
  have hidden : P.proj ((eucNorm r)⁻¹ • r) = 0 := by
    have hr : P.proj r = 0 := by
      rw [show r = v - P.proj v from rfl, map_sub, P.idempotent, sub_self]
    rw [map_smul, hr, smul_zero]
  refine ⟨(eucNorm r)⁻¹ • r, ?_, hidden, ?_, ?_⟩
  · rw [eucNormSmul, abs_of_pos (inv_pos.mpr pos), inv_mul_cancel₀ pos.ne']
  · rw [decompose P v, hidden, eucDotZeroRight, zero_add, eucDotSmulRight]
    change (eucNorm r)⁻¹ * eucSqNorm r = eucNorm r
    rw [← eucNormSq, pow_two, ← mul_assoc, inv_mul_cancel₀ pos.ne', one_mul]
  · intro u hu
    change eucDot u r = 0 at hu
    rw [eucDotSmulRight, hu, mul_zero]

/-- Both inputs and the *same* overwrite schedule are produced from
the projector and the path. No blind pair is supplied as a premise. -/
theorem oppositeInputs (P : OrthogonalProjection d) (v : E) (init : E → V → ℝ)
    (reach : WriteClosure G W a) :
    ∃ (x : E) (h : History G W), eucNorm x ≤ 1 ∧
      message P init a (x,h) = message P init a (-x,h) ∧
      eucDot v x = eucNorm (v - P.proj v) := by
  obtain ⟨x, unit, hidden, score, _⟩ := hiddenDirection P v
  obtain ⟨h, blank⟩ := overwrite reach 0
  exact ⟨x, h, unit, by simp [message, map_neg, hidden, blank], score⟩

/-- Achievable uniform error over the unit ball, including every permitted
history. The decoder can be any function of the message. -/
def CanEstimate (G : WriteGraph V) (W : V → Prop) (P : OrthogonalProjection d)
    (v : E) (init : E → V → ℝ) (a : V) (ε : ℝ) : Prop :=
  ∃ read : E × ℝ → ℝ, ∀ x (h : History G W), eucNorm x ≤ 1 →
    |eucDot v x - read (message P init a (x,h))| ≤ ε

private theorem ignoreRegister (P : OrthogonalProjection d) (v : E) (init : E → V → ℝ)
    (a : V) {ε : ℝ} (bound : eucNorm (v - P.proj v) ≤ ε) :
    CanEstimate G W P v init a ε := by
  refine ⟨fun m => eucDot v m.1, ?_⟩
  intro x h unit
  change |eucDot v x - eucDot v (P.proj x)| ≤ ε
  rw [decompose P v x, add_sub_cancel_left]
  exact (absEucDotLeMulEucNorm _ _).trans
    ((mul_le_of_le_one_right (eucNormNonneg _) unit).trans bound)

/-- Sharp minimax error. The lower bound uses one common overwrite and
opposite inputs. The upper bound ignores the register. -/
theorem estimateIff (P : OrthogonalProjection d) (v : E) (init : E → V → ℝ)
    (reach : WriteClosure G W a) (ε : ℝ) :
    CanEstimate G W P v init a ε ↔ eucNorm (v - P.proj v) ≤ ε := by
  constructor
  · rintro ⟨read, ok⟩
    obtain ⟨x, h, unit, same, score⟩ := oppositeInputs P v init reach
    have hi := (abs_le.mp (ok x h unit)).2
    have lo := (abs_le.mp (ok (-x) h (by rwa [eucNormNeg]))).1
    rw [eucDotNegRight, ← same] at lo
    linarith
  · exact ignoreRegister P v init a

variable {T : Type*}

/-- Calibratable after removing the part already visible to the reader. -/
def Calibrated (P : OrthogonalProjection d) (v u : E) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ u = P.proj u + c • (v - P.proj v)

/-- Only a label of the original site travels with the copied value. -/
noncomputable def tagged (P : OrthogonalProjection d) (w : V → E) (a : V)
    (tag : V → T) (z : E × History G W) :=
  (message P (records w) a z, tag (z.2.origin a))

/-- Exact recovery for all threshold questions. Whenever the question
loses a component, each possible original record must be calibratable.
A label may merge two sources precisely when they use the same reading.
No fixed calibration or decoder is part of the hypotheses. -/
theorem taggedExactIff (P : OrthogonalProjection d) (v : E) (w : V → E)
    (a : V) (tag : V → T) :
    ExactSummary (fun t (z : E × History G W) => t ≤ eucDot v z.1) (tagged P w a tag) ↔
    P.proj v = v ∨ ∃ cut : AirGapCut G W a,
      (∀ i, cut.shielded i → Calibrated P v (w i)) ∧
      (∀ i j, cut.shielded i → cut.shielded j → tag i = tag j → w i = w j) := by
  rw [exactSummaryIffFibers]
  constructor
  · intro answers
    by_cases fixed : P.proj v = v
    · exact .inl fixed
    right
    have same (x y : E) (h k : History G W)
        (eq : tagged P w a tag (x,h) = tagged P w a tag (y,k)) : eucDot v x = eucDot v y := by
      have agrees := answers _ _ eq
      exact le_antisymm ((agrees _).mp le_rfl) ((agrees _).mpr le_rfl)
    have safe : ¬ WriteClosure G W a := by
      intro reach
      obtain ⟨x, h, _, agree, value⟩ := oppositeInputs P v (records w) reach
      have s := same x (-x) h h (Prod.ext agree rfl)
      rw [eucDotNegRight, value] at s
      have ne : v - P.proj v ≠ 0 := fun he => fixed (sub_eq_zero.mp he).symm
      linarith [eucNormPosOfNeZero ne]
    let cut := upstreamCut safe
    have common (i j : V) (hi : cut.shielded i) (hj : cut.shielded j) (e : tag i = tag j) :=
      forcedCode P v (w i) (w j) fixed (by
        obtain ⟨h, hs, hv⟩ := canSupply safe i hi
        obtain ⟨k, ks, kv⟩ := canSupply safe j hj
        intro x y hp hb
        apply same x y h k
        unfold tagged message
        dsimp only
        rw [hs, ks, hv, kv, e, hp]
        unfold records
        rw [hb])
    refine ⟨cut, ?_, ?_⟩
    · intro i hi
      have q := common i i hi hi rfl
      exact ⟨_, q.2, q.1⟩
    · intro i j hi hj e
      exact (common i j hi hj e).1.trans (common j j hj hj rfl).1.symm
  · rintro cond ⟨x,h⟩ ⟨y,k⟩ eq t
    change (t ≤ eucDot v x) ↔ t ≤ eucDot v y
    have projected : P.proj x = P.proj y := congrArg (fun m => m.1.1) eq
    have sameVisible : eucDot v (P.proj x) = eucDot v (P.proj y) := by rw [projected]
    rcases cond with fixed | ⟨cut, calibrated, labels⟩
    · rw [← P.symmetric, ← P.symmetric, fixed] at sameVisible
      rw [sameVisible]
    obtain ⟨hi, hval⟩ := protectedRead cut (records w x) h
    obtain ⟨hj, kval⟩ := protectedRead cut (records w y) k
    have agree := labels _ _ hi hj (congrArg Prod.snd eq)
    have sameNumber : h.read (records w x) a = k.read (records w y) a :=
      congrArg (fun m => m.1.2) eq
    rw [hval, kval] at sameNumber
    unfold records at sameNumber
    obtain ⟨c, ne, code⟩ := calibrated _ hj
    rw [agree, code, eucDotAddLeft, eucDotAddLeft, P.symmetric, P.symmetric, projected,
      eucDotSmulLeft, eucDotSmulLeft] at sameNumber
    have hidden := mul_left_cancel₀ ne (add_left_cancel sameNumber)
    rw [decompose P v x, decompose P v y, sameVisible, hidden]

/-- With no label a single common initial reading is forced on the entire
protected region. Isolation alone is insufficient. -/
theorem exactIff (P : OrthogonalProjection d) (v : E) (w : V → E) (a : V) :
    ExactSummary (fun t (z : E × History G W) => t ≤ eucDot v z.1)
      (message P (records w) a) ↔
    P.proj v = v ∨ ∃ cut : AirGapCut G W a,
      Calibrated P v (w a) ∧ ∀ i, cut.shielded i → w i = w a := by
  have erased := taggedExactIff (G := G) (W := W) P v w a (fun _ => ())
  rw [exactSummaryIffFibers] at erased ⊢
  simp only [tagged, Prod.mk.injEq, and_true] at erased
  rw [erased]
  apply or_congr_right
  constructor
  · rintro ⟨cut, good, eq⟩
    exact ⟨cut, good a cut.anchorIn, fun i hi => eq i a hi cut.anchorIn True.intro⟩
  · rintro ⟨cut, good, eq⟩
    exact ⟨cut, fun i hi => (eq i hi).symm ▸ good,
      fun i j hi hj _ => (eq i hi).trans (eq j hj).symm⟩

/-- If initialization can be chosen, the best design has an exact
threshold. With a cut it suffices to store the residual at every protected
site. Without a cut even the best design incurs the full projection error. -/
theorem designIff (P : OrthogonalProjection d) (v : E) (a : V) {ε : ℝ} (hε : 0 ≤ ε) :
    (∃ w : V → E, CanEstimate G W P v (records w) a ε) ↔
      Nonempty (AirGapCut G W a) ∨ eucNorm (v - P.proj v) ≤ ε := by
  by_cases reach : WriteClosure G W a
  · have none : ¬ Nonempty (AirGapCut G W a) :=
      fun ⟨cut⟩ => airgapCutPreservesExternalPassthrough cut reach
    rw [or_iff_right none]
    exact ⟨fun ⟨_, ok⟩ => (estimateIff P v _ reach ε).mp ok,
      fun bound => ⟨fun _ => 0, (estimateIff P v _ reach ε).mpr bound⟩⟩
  · let cut := upstreamCut reach
    refine ⟨fun _ => .inl ⟨cut⟩, fun _ => ?_⟩
    refine ⟨fun _ => v - P.proj v, fun m => eucDot v m.1 + m.2, ?_⟩
    intro x h _
    have eq := (protectedRead cut (records (fun _ => v - P.proj v) x) h).2
    change |eucDot v x - (eucDot v (P.proj x) + h.read _ a)| ≤ ε
    rw [eq]
    change |eucDot v x - (eucDot v (P.proj x) + eucDot (v - P.proj v) x)| ≤ ε
    rwa [← decompose, sub_self, abs_zero]

/-- Two sites may copy in either direction. Neither can inject a new
number. One reports the queried score and the other its negative. -/
def exchange : WriteGraph Bool where
  edge _ _ := True

/-- For a genuinely hidden component, exactly one distinction has to
survive copying. A constant label fails. Using the original site works.
Both records separately suffice with their own convention. -/
theorem twoConventions (P : OrthogonalProjection d) (v : E) (loss : P.proj v ≠ v)
    (tag : Bool → T) :
    ExactSummary (fun t (z : E × History exchange (fun _ => False)) => t ≤ eucDot v z.1)
      (tagged P (fun i => if i then -v else v) false tag) ↔ tag true ≠ tag false := by
  rw [taggedExactIff, or_iff_right loss]
  constructor
  · rintro ⟨cut, _, labels⟩ collision
    have both := cut.backwardClosed false cut.anchorIn true True.intro
    have eq : -v = v := labels true false both cut.anchorIn collision
    have zero : v = 0 := by
      funext i
      have neg := congrFun eq i
      change -(v i) = v i at neg
      change v i = 0
      linarith
    exact loss (by rw [zero, map_zero])
  · intro distinct
    let cut : AirGapCut exchange (fun _ => False) false :=
      ⟨fun _ => True, True.intro, fun _ h => False.elim h, fun _ _ _ _ => True.intro⟩
    refine ⟨cut, ?_, ?_⟩
    · intro i _
      cases i
      · refine ⟨1, one_ne_zero, ?_⟩
        change v = P.proj v + (1 : ℝ) • (v - P.proj v)
        rw [one_smul, add_sub_cancel]
      · refine ⟨-1, neg_ne_zero.mpr one_ne_zero, ?_⟩
        change -v = P.proj (-v) + (-1 : ℝ) • (v - P.proj v)
        rw [map_neg, neg_one_smul, ← neg_add, add_sub_cancel]
    · intro i j _ _ eq
      cases i <;> cases j
      · rfl
      · exact False.elim (distinct eq.symm)
      · exact False.elim (distinct eq)
      · rfl

/-- For a fixed initialization, even a nonlinear one, eliminate all
histories and all candidate decoders. With a protected region the
remaining test compares pairs of initial readings that could coincide
at the receiver. If no region works, the projection must suffice alone. -/
theorem fixedIff (P : OrthogonalProjection d) (v : E) (init : E → V → ℝ)
    (a : V) (ε : ℝ) :
    CanEstimate G W P v init a ε ↔
    eucNorm (v - P.proj v) ≤ ε ∨ ∃ cut : AirGapCut G W a,
      ∀ i j, cut.shielded i → cut.shielded j → ∀ x y,
        eucNorm x ≤ 1 → eucNorm y ≤ 1 → P.proj x = P.proj y → init x i = init y j →
        |eucDot v x - eucDot v y| ≤ 2 * ε := by
  constructor
  · intro ok
    by_cases reach : WriteClosure G W a
    · exact .inl ((estimateIff P v init reach ε).mp ok)
    obtain ⟨read, good⟩ := ok
    refine .inr ⟨upstreamCut reach, ?_⟩
    intro i j hi hj x y hx hy same eq
    obtain ⟨h, _, left⟩ := canSupply reach i hi
    obtain ⟨k, _, right⟩ := canSupply reach j hj
    have agree : message P init a (x,h) = message P init a (y,k) := by
      simp only [message, same, left, right, eq]
    have xBound := abs_le.mp (good x h hx)
    have yBound := abs_le.mp (good y k hy)
    rw [agree] at xBound
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rintro (bound | ⟨cut, pairs⟩)
    · exact ignoreRegister P v init a bound
    -- Use the least upper bound of all the lower endpoints. This also
    -- works for infinitely many sources and a non-closed set of readings.
    let lower := fun m : E × ℝ => {b : ℝ | ∃ i x, cut.shielded i ∧ eucNorm x ≤ 1 ∧
      (P.proj x, init x i) = m ∧ b = eucDot v x - ε}
    refine ⟨fun m => sSup (lower m), ?_⟩
    intro x h hx
    obtain ⟨hi, val⟩ := protectedRead cut (init x) h
    have mem : eucDot v x - ε ∈ lower (message P init a (x,h)) :=
      ⟨h.origin a, x, hi, hx, Prod.ext rfl val.symm, rfl⟩
    have upper : ∀ b ∈ lower (message P init a (x,h)), b ≤ eucDot v x + ε := by
      rintro b ⟨j, y, hj, hy, eq, rfl⟩
      have proj : P.proj x = P.proj y := (congrArg Prod.fst eq).symm
      have obs : init y j = h.read (init x) a := congrArg Prod.snd eq
      have diff := (abs_le.mp (pairs _ _ hi hj x y hx hy proj (obs.trans val).symm)).1
      linarith
    have bot := le_csSup (show BddAbove (lower (message P init a (x,h))) from
      ⟨_, upper⟩) mem
    have top := csSup_le (show (lower (message P init a (x,h))).Nonempty from ⟨_,mem⟩) upper
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Least-squares coefficient in the subspace hidden from the projection.
It is zero when the scalar contains no hidden component. -/
noncomputable def slope (P : OrthogonalProjection d) (v u : E) : ℝ :=
  eucDot u (v - P.proj v) / eucDot u (u - P.proj u)

private theorem fit (P : OrthogonalProjection d) (v u : E) :
    let s := v - slope P v u • u
    eucDot u (s - P.proj s) = 0 := by
  intro s
  by_cases fixed : P.proj u = u
  · rw [eucDotSubRight, ← P.symmetric, fixed, sub_self]
  have ne : eucDot u (u - P.proj u) ≠ 0 := by
    rw [decompose P u (u - P.proj u), map_sub, P.idempotent, sub_self, eucDotZeroRight,
      zero_add]
    exact fun h => fixed (sub_eq_zero.mp ((eucSqNormEqZeroIff _).mp h)).symm
  have eq : s - P.proj s = v - P.proj v - slope P v u • (u - P.proj u) := by
    unfold s
    rw [map_sub, map_smul, smul_sub]
    abel
  rw [eq, eucDotSubRight, eucDotSmulRight, slope, div_mul_cancel₀ _ ne, sub_self]

/-- Closed form when all protected sites use one fixed linear record.
The optimal decoder adds a scalar correction to a projected readout.
Even a nonlinear decoder cannot improve its worst-case error. -/
theorem fixedLinearIff (P : OrthogonalProjection d) (v : E) (w : V → E)
    (cut : AirGapCut G W a) (uniform : ∀ i, cut.shielded i → w i = w a) (ε : ℝ) :
    CanEstimate G W P v (records w) a ε ↔
    let s := v - slope P v (w a) • w a
    eucNorm (s - P.proj s) ≤ ε := by
  let u := w a
  let c := slope P v u
  let s := v - c • u
  constructor
  · rintro ⟨read, ok⟩
    obtain ⟨x, unit, hidden, score, orth⟩ := hiddenDirection P s
    have zero := orth u (fit P v u)
    have eq : eucDot v x = eucNorm (s - P.proj s) := by
      change eucDot (v - c • u) x = _ at score
      rwa [eucDotSubLeft, eucDotSmulLeft, zero, mul_zero, sub_zero] at score
    let h : History G W := .start
    have same : message P (records w) a (x,h) = message P (records w) a (-x,h) := by
      change (P.proj x, eucDot u x) = (P.proj (-x), eucDot u (-x))
      rw [map_neg, hidden, neg_zero, eucDotNegRight, zero, neg_zero]
    have hi := (abs_le.mp (ok x h unit)).2
    have lo := (abs_le.mp (ok (-x) h (by rwa [eucNormNeg]))).1
    rw [eucDotNegRight, ← same] at lo
    change eucNorm (s - P.proj s) ≤ ε
    linarith
  · intro bound
    refine ⟨fun m => eucDot s m.1 + c * m.2, ?_⟩
    intro x h unit
    obtain ⟨hi, val⟩ := protectedRead cut (records w x) h
    change |eucDot v x - (eucDot s (P.proj x) + c * h.read (records w x) a)| ≤ ε
    rw [val, records, uniform _ hi]
    have parts : eucDot v x = eucDot s x + c * eucDot (w a) x := by
      unfold s u
      rw [eucDotSubLeft, eucDotSmulLeft, sub_add_cancel]
    rw [parts, add_sub_add_right_eq_sub, decompose P s x, add_sub_cancel_left]
    exact (absEucDotLeMulEucNorm _ _).trans
      ((mul_le_of_le_one_right (eucNormNonneg _) unit).trans bound)

/-- A protected first coordinate still misses the second. On the unit
disk the best worst-case error for 3x + 4y is exactly four. -/
theorem firstCoordinateOnly (cut : AirGapCut G W a) (ε : ℝ) :
    let P : OrthogonalProjection 2 :=
      ⟨0, fun _ => rfl, fun x y => (eucDotZeroLeft y).trans (eucDotZeroRight x).symm⟩
    CanEstimate G W P ![3,4] (records (fun _ => ![1,0])) a ε ↔ 4 ≤ ε := by
  intro P
  rw [fixedLinearIff P ![3,4] (fun _ => ![1,0]) cut (fun _ _ => rfl)]
  have coeff : slope P ![3,4] ![1,0] = 3 := by
    norm_num [slope, P, eucDot, Fin.sum_univ_two]
  have norm : eucNorm (![3,4] - (3 : ℝ) • ![1,0]) = 4 := by
    refine (Real.sqrt_eq_iff_eq_sq (eucSqNormNonneg _) (by norm_num)).mpr ?_
    norm_num [eucSqNorm, eucDot, Fin.sum_univ_two]
  simp only [coeff, P, LinearMap.zero_apply, sub_zero, norm]

end Dao.Alignment.Quantitative.ProjectedReport
