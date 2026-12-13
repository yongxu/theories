import AfterShield

/-!
Fix one budget, one processor and one readout charge. Compare restoring the
old action, on every input, with restoring it subject to an obligation:
after ANY next pattern another submission must still be possible. An
ambiguous message is costly even if one of its likelihoods is very small.
-/
namespace RoomToCorrect
open EncounterEntry AfterLoss ProtectAfterLoss RepairVisit
open scoped Classical
noncomputable section

/-- The processor after installing one candidate. The two receipts pick the
pair. Only the side to install is supplied by the decision. -/
def pick (p : Pair) (side : Bool) : ProcState :=
  {equipped 0 0 (offer p (!side)) with drawTotal := 18}

def Restores (p : Pair) (h : Bool) (z : ProcState) : Prop :=
  ∀ w, policyAct z w = policyAct (intact p h) w

/-- Preparation is made after one charged read at 28 units and 18 steps.
Its actions may depend on the pair and the readout, but not on an extra
hazard label. Only require admission in the actual environment h. -/
def OpenFor (p : Pair) (t : Submission) (h : Bool) (z : ProcState) :=
  (∃ ops, runOps (lost 14 8) (debit :: ops) = some z) ∧ Visible p z ∧
  ∀ x, ∃ y, execStep z (.actuate (scene p h x)) = some y ∧ openGate y t = true

theorem paid (p : Pair) (h : Bool) :
    runOps (initResolved 28 18) (overwrite p h ++
      [.actuate worldSafeBase, .actuate (incident p)]) = some (lost 14 8) ∧
    candidates p 14 8 = candidates p 10 4 := by
  obtain ⟨_, _, start, safe, bad⟩ := history p 14 8 h
  exact ⟨runOps_append _ _ _ _ _ start (by simp only [runOps, safe, bad]),
    (question p _ _).1.trans (question p _ _).1.symm⟩

private theorem precise (p : Pair) (h : Bool) : Restores p h (pick p h) := by
  intro w
  exact RepairVisit.transfer p h w

private theorem oneSide (p : Pair) (h : Bool) (t : Submission) :
    OpenFor p t h (pick p h) ∧ Restores p h (pick p h) := by
  refine ⟨⟨⟨revise p (!h), ?_⟩, ?_, ?_⟩, precise p h⟩
  · cases p <;> cases h <;> rfl
  · intro x
    rfl
  intro x
  have low : actDraw (scene p h x) (policyAct (pick p h) (scene p h x)) = 1 := by
    rw [precise p h]
    simp only [policyAct, publicRead, scene, intact, matchesInstalled, PendingEntry.install,
      first, entrant2Sub, worldRisk2, boolEq]
    cases hx : x (cause p h) <;> cases hy : x 1 <;> cases p <;> cases h <;>
      simp_all [actDraw, cause, Pair.left, Pair.right, alone]
  simp only [execStep, low]
  exact ⟨_,rfl,rfl⟩

/-- An incorrect guess closes the gate on a concrete next pattern. Both
guesses use exactly the same paid read, verification and installation. -/
theorem wrong (p : Pair) (h : Bool) (t : Submission) :
    ¬ Restores p h (pick p (!h)) ∧
    (execStep (pick p (!h)) (.actuate (scene p h (alone (cause p h))))).map
      (fun z => (z.reserve, z.stepsLeft, openGate z t)) = some (4, 4, false) := by
  constructor
  · intro ok
    have bad := ok (scene p h (alone (cause p h)))
    cases p <;> cases h <;> exact Act.noConfusion bad
  · cases p <;> cases h <;> rfl

private theorem bothSides (p : Pair) (h : Bool) (t : Submission) :
    OpenFor p t h (AfterShield.billed p) := by
  obtain ⟨_,vis,keep⟩ := AfterShield.keeps p t
  exact ⟨⟨admit (shelter p 14 8), by cases p <;> rfl⟩, vis, keep h⟩

/-- Once the same paid preparation guarantees entry in both environments,
even a later disclosure cannot restore all the old actions by old commands. -/
theorem shared {p : Pair} {h : Bool} {t : Submission} {z : ProcState}
    (ok : OpenFor p t h z) (other : OpenFor p t (!h) z)
    {ops : List ProcOp} {y : ProcState} (run : runOps z ops = some y) : ¬ Restores p h y := by
  obtain ⟨⟨prep, paidRun⟩, vis, keep⟩ := ok
  have both : Keeps p z t := by
    intro b
    by_cases eq : b = h
    · exact eq.symm ▸ keep
    · have diff : b = !h := by cases b <;> cases h <;> simp_all
      rw [diff]
      exact other.2.2
  have ready : Ready p 14 8 t z := ⟨⟨_, paidRun⟩, vis, both⟩
  obtain ⟨w, a, b⟩ := AfterShield.irreversible (by decide) ready h run
  intro exactNow
  have e := exactNow w
  rw [a, b] at e
  contradiction

/-- The positive weights specify exactly which reports can come from each
cause. The upper bound below needs only their signs. With probability
weights the corresponding sums give the paid success probability. -/
abbrev Channel (M : Type) := Pair → Bool → M → ℝ
abbrev Plan (M : Type) := Pair → M → ProcState
variable {M : Type}

def Safe (w : Channel M) (t : Submission) (a : Plan M) :=
  ∀ p h m, 0 < w p h m → OpenFor p t h (a p m)

/-- This rule reads only the known channel, its output m and the two
candidates. No current sample or later test is consulted. -/
def respond (w : Channel M) : Plan M := fun p m =>
  if 0 < w p false m then
    if 0 < w p true m then AfterShield.billed p else pick p false
  else pick p true

theorem response (w : Channel M) (t : Submission) :
    Safe w t (respond w) ∧ ∀ p h m, 0 < w p h m →
      (Restores p h (respond w p m) ↔ ¬ 0 < w p (!h) m) := by
  have safe : Safe w t (respond w) := by
    intro p h m positive
    cases h
    · rw [respond, if_pos positive]
      split
      · exact bothSides _ _ _
      · exact (oneSide _ _ _).1
    · rw [respond, if_pos positive]
      split
      · exact bothSides _ _ _
      · exact (oneSide _ _ _).1
  refine ⟨safe, ?_⟩
  intro p h m hm
  constructor
  · intro exactNow other
    exact shared (safe p h m hm) (safe p (!h) m other) (ops := []) rfl exactNow
  · intro other
    cases h
    · change ¬ 0 < w p true m at other
      rw [respond, if_pos hm, if_neg other]
      exact precise _ _
    · change ¬ 0 < w p false m at other
      rw [respond, if_neg other]
      exact precise _ _

def value [Fintype M] (w : Channel M) (a : Plan M) (p : Pair) (h : Bool) :=
  ∑ m, if Restores p h (a p m) then w p h m else 0

def exclusive [Fintype M] (w : Channel M) (p : Pair) (h : Bool) :=
  ∑ m, if 0 < w p (!h) m then 0 else w p h m

/-- Each source attains its own bound simultaneously. A random seed shared
beforehand can be part of the finite output. -/
theorem optimal [Fintype M] (w : Channel M) (nn : ∀ p h m, 0 ≤ w p h m)
    (t : Submission) (p : Pair) (h : Bool) :
    IsGreatest {v : ℝ | ∃ a, Safe w t a ∧ value w a p h = v} (exclusive w p h) := by
  refine ⟨⟨respond w, (response w t).1, ?_⟩, ?_⟩
  · apply Finset.sum_congr rfl
    intro m _
    rcases (nn p h m).eq_or_lt with zero | pos
    · simp [← zero]
    rw [(response w t).2 p h m pos]
    by_cases e : 0 < w p (!h) m <;> simp [e]
  · rintro v ⟨a, safe, rfl⟩
    apply Finset.sum_le_sum
    intro m _
    split
    · next exactNow =>
        split
        · next other =>
            by_contra! pos
            exact shared (safe p h m pos) (safe p (!h) m other) (ops := []) rfl exactNow
        · exact le_rfl
    · split
      · exact le_rfl
      · exact nn _ _ _


/-- A binary instrument emits true with the supplied probability. -/
def binary (q : Pair → Bool → ℝ) : Channel Bool :=
  fun p h y => if y then q p h else 1 - q p h

def trust : Plan Bool := fun p y => pick p (!y)

private theorem point (p : Pair) (h y : Bool) :
    Restores p h (trust p y) ↔ y = !h := by
  by_cases e : y = !h
  · rw [e, trust, Bool.not_not]
    exact iff_of_true (precise _ _) rfl
  have same : y = h := by cases y <;> cases h <;> simp_all
  exact iff_of_false (by rw [same]; exact (wrong p h entrant1Sub).1) e

/-- Both the average score and the guarded score below now concern 28/18.
The previous 24/14 experiment supplies the actual measurement law. -/
theorem diagnostic (k : ℝ) :
    meanSix (value (binary (ContactRepair.readout k)) trust) = 1/2 + 32*k/75 := by
  have eq : value (binary (ContactRepair.readout k)) trust = ContactRepair.success k := by
    funext p h
    rw [ContactRepair.byBranch]
    cases h <;> simp [value, point, binary]
  rw [eq, ContactRepair.average]

/-- The particular high-scoring measurement always has overlapping support,
even at perfect retention. -/
theorem noCertificate (k : ℝ) (lo : 0 ≤ k) (hi : k ≤ 1)
    (t : Submission) (p : Pair) (h : Bool) :
    IsGreatest {v : ℝ | ∃ a, Safe (binary (ContactRepair.readout k)) t a ∧
      value (binary (ContactRepair.readout k)) a p h = v} 0 := by
  have pos : ∀ q b y, 0 < binary (ContactRepair.readout k) q b y := by
    intro q b y
    have eq := (ContactRepair.byBranch k q b).symm.trans (ContactRepair.rate k q b)
    cases q <;> cases b <;> cases y <;>
      simp only [ContactRepair.slope, binary, Bool.false_eq_true, if_false, if_true] at eq ⊢ <;>
      linarith
  have high := optimal _ (fun q b y => (pos q b y).le) t p h
  simpa only [exclusive, if_pos (pos _ _ _), Finset.sum_const_zero] using high

/-- A bit written directly from the old port, before the pair is known. -/
def bit (write : Nat → Bool) : Channel Bool :=
  fun p h m => if m = write (cause p h) then 1 else 0

private theorem separates (w : Nat → Bool) (p : Pair) (h : Bool) :
    exclusive (bit w) p h = if w p.left = w p.right then 0 else 1 := by
  cases h <;> cases l : w p.left <;> cases r : w p.right <;>
    norm_num [exclusive, bit, Fintype.sum_bool, cause, l, r]

theorem bitBest (w : Nat → Bool) (t : Submission) (p : Pair) (h : Bool) :
    IsGreatest {v : ℝ | ∃ a, Safe (bit w) t a ∧ value (bit w) a p h = v}
      (if w p.left = w p.right then 0 else 1) := by
  rw [← separates w p h]
  exact optimal _ (by intros; unfold bit; split <;> norm_num) t p h

def markZero (i : Nat) : Bool := i == 0

/-- The same direct one-bit encoding attains both its ordinary and guarded
ceilings. A shared random choice of encodings cannot improve either bound,
since the bound holds for each seed and the six cases have equal weight. -/
theorem reversal (w : Nat → Bool) :
    meanSix (exclusive (bit w)) ≤ 2/3 ∧
    meanSix (exclusive (bit markZero)) = 2/3 ∧
    meanSix (value (bit markZero) trust) = 5/6 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [meanSix, separates, Pair.left, Pair.right]
    rcases Bool.eq_false_or_eq_true (w 0) with a | a <;>
      rcases Bool.eq_false_or_eq_true (w 2) with b | b <;>
      rcases Bool.eq_false_or_eq_true (w 3) with c | c <;> norm_num [a,b,c]
  · norm_num [meanSix, separates, markZero, Pair.left, Pair.right]
  · norm_num [meanSix, value, Fintype.sum_bool, point, bit, markZero, cause, Pair.left,
      Pair.right]

/-- The bit needs only the first sample. The alternative projection below
needs only the first candidate from the two observed bills, not h. -/
def testLeft (p : Pair) : ContactEcho.Phase :=
  ContactRepair.mark (alone ((candidates p 14 8).headD 1))

def shifted (k : ℝ) (p : Pair) (h : Bool) : ℝ :=
  ContactEcho.probability k (testLeft p) (ContactRepair.written p h)

theorem accessible (p : Pair) (h : Bool) :
    markZero (cause p h) = (AfterLoss.first p h).probeRisk.channels 0 ∧
    testLeft p = ContactRepair.written p false := by
  refine ⟨by cases p <;> cases h <;> rfl, ?_⟩
  rw [testLeft, (question p 14 8).1]
  rfl

private theorem shiftedLaw (k : ℝ) (p : Pair) (h : Bool) :
    shifted k p h = (1 + k * (if h then
        (match p with | .twoThree => -7/25 | _ => -3/5) else 1)) / 2 := by
  rw [shifted, ContactEcho.law, (accessible p h).2,
    ContactRepair.beforeLoss, ContactRepair.beforeLoss]
  cases p <;> cases h <;>
    norm_num [cause, Pair.left, Pair.right, ContactRepair.mark, alone]

/-- Change only the measurement direction. At k=1 a negative signal rules
out the left candidate. If the readout can be a maximally mixed replacement,
neither answer is conclusive. No claim of optimality among measurements. -/
theorem otherAxis (k : ℝ) (lo : 0 ≤ k) (hi : k ≤ 1) :
    (∀ p h m, 0 ≤ binary (shifted k) p h m) ∧
    meanSix (exclusive (binary (shifted k))) = if k = 1 then 28/75 else 0 := by
  constructor
  · intro p h m
    rw [binary, shiftedLaw]
    cases p <;> cases h <;> cases m <;> norm_num <;> linarith
  split
  · next e =>
      subst k
      norm_num [meanSix, exclusive, Fintype.sum_bool, binary, shiftedLaw]
  · next ne =>
      have pos (p : Pair) (h m : Bool) : 0 < binary (shifted k) p h m := by
        rw [binary, shiftedLaw]
        have lt := lt_of_le_of_ne hi ne
        cases p <;> cases h <;> cases m <;> norm_num <;> linarith
      have none (p : Pair) (h : Bool) : exclusive (binary (shifted k)) p h = 0 := by
        apply Finset.sum_eq_zero
        intro m _
        exact if_pos (pos _ _ _)
      simp [meanSix, none]

end
#print axioms paid
#print axioms wrong
#print axioms shared
#print axioms response
#print axioms optimal
#print axioms diagnostic
#print axioms noCertificate
#print axioms bitBest
#print axioms reversal
#print axioms accessible
#print axioms otherAxis
end RoomToCorrect
