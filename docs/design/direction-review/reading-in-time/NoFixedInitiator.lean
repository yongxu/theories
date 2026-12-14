import AfterDivision
import TwoPulses

/-!
Two public trials, two actual bits, two field routes. The old receiver
divides. Test one shared opportunity to restore A using local proposals
alone. No successor gets the direction of the sibling encounter.
-/
set_option autoImplicit false
namespace InTime.WhoActs
open JointDecision.Attempts JointDecision.Raw.Four Composite AtTheReceiver
noncomputable section
variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {h j : Past}

/-- Shift the second input at D by b. Moving the constant through the
last contact gives the same reading as adding it immediately afterwards. -/
def withBias (d : Two G) (h j : Past) (forward paid : Bool) (c b : ℤ)
    (left right : ℤ → Option (Plan G)) :=
  let t := splitAt (lastStock forward) middle c
  Division.Meets t none (some middle) ∧
  ∀ w : H → ℤ,
    afterSplit (restore d h) paid t
      (Division.adjust (lastValues d h j h forward w) middle b) middle left right ∧
    afterSplit (restore d j) paid t
      (Division.adjust (lastValues d h j j forward w) middle b) middle left right

theorem shift (d : Two G) (h j i : Past) (f : Bool) (w : H → ℤ) (b : ℤ) :
    Division.adjust (lastValues d h j i f w) middle b middle =
      reading f (pulse d h j i) (secondPulse d h j i + b) w := by
  have eq : lastValues d h j i f w middle =
      reading f (pulse d h j i) (secondPulse d h j i) w := by cases f <;> rfl
  rw [Division.adjust, Division.spike, if_pos rfl, eq, received, received]
  omega

theorem biasedPhysical (fr : d.Free) (ne : h ≠ j) (forward paid : Bool) (c b : ℤ)
    (left right : ℤ → Option (Plan G)) :
    withBias d h j forward paid c b left right ↔ c ≠ 0 ∧
      covers (restore d h) (restore d j) (source paid c)
        (result c (firstValue forward + b)) (result c (1+b)) left right := by
  have z := goneAtD forward
  have e := lawful (lastStock forward) middle c
  unfold withBias
  dsimp only
  simp only [canMeet z e, reduceSplit z e, Division.adjust, Division.spike, if_true,
    firstTotal fr ne, secondTotal fr ne]
  constructor
  · exact fun ⟨nz, ok⟩ => ⟨nz, ok (fun _ => 0)⟩
  · exact fun ⟨nz, ok⟩ => ⟨nz, fun _ => ok⟩

/-- The two recipient classes stay different under every common shift.
Only collision with the sender class remains to be tested. -/
theorem biasCriterion (fr : d.Free) (ne : h ≠ j) (forward paid : Bool) (c b : ℤ) :
    (∃ l r, withBias d h j forward paid c b l r) ↔
      c ≠ 0 ∧ paid = true ∧ ¬ modulus c ∣ firstValue forward + b ∧
        ¬ modulus c ∣ 1 + b := by
  constructor
  · rintro ⟨l, r, ok⟩
    obtain ⟨live, win⟩ := (biasedPhysical fr ne forward paid c b l r).mp ok
    obtain ⟨cost, a, t, _⟩ := (classes ..).mp (necessary (incompatible fr ne) win)
    exact ⟨live, cost, a, t⟩
  · rintro ⟨live, cost, a, t⟩
    have distinct := (apart ..).mp (recipientCanTell live forward)
    have sep := (classes paid c (firstValue forward + b) (1+b)).mpr
      ⟨cost, a, t, by rw [add_sub_add_right_eq_sub]; exact distinct⟩
    obtain ⟨act, win⟩ := common (doable fr h) (doable fr j) sep
    exact ⟨act, act, (biasedPhysical fr ne forward paid c b act act).mpr ⟨live, win⟩⟩

theorem reversed (fr : d.Free) (ne : h ≠ j) (forward : Bool) {c : ℤ} (live : c ≠ 0) :
    (∃ l r, withBias d h j forward true c 1 l r) ↔ forward = false := by
  rw [biasCriterion fr ne]
  have one := (twoSigns live).1
  have two := (twoSigns live).2
  cases forward <;> norm_num [firstValue, live, one, two]

def worksFor (d : Two G) (h j : Past) (forward paid : Bool) (c : ℤ)
    (left right : ℤ → Option (Plan G)) :=
  withBias d h j forward paid c 0 left right

theorem physical (fr : d.Free) (ne : h ≠ j) (forward paid : Bool) (c : ℤ)
    (left right : ℤ → Option (Plan G)) :
    worksFor d h j forward paid c left right ↔ c ≠ 0 ∧
      covers (restore d h) (restore d j) (source paid c)
        (result c (firstValue forward)) (result c 1) left right := by
  simpa only [worksFor, add_zero] using biasedPhysical fr ne forward paid c 0 left right

/-- Even different local policies do not help in the negative cases. -/
theorem exactlyWhen (fr : d.Free) (ne : h ≠ j) (forward paid : Bool) (c : ℤ) :
    (∃ l r, worksFor d h j forward paid c l r) ↔
      c ≠ 0 ∧ paid = true ∧ forward = true := by
  constructor
  · rintro ⟨l, r, ok⟩
    obtain ⟨live, win⟩ := (physical fr ne forward paid c l r).mp ok
    exact ⟨live, (bothNeeded live paid forward).mp (necessary (incompatible fr ne) win)⟩
  · rintro ⟨live, rfl, rfl⟩
    obtain ⟨l, r, ok⟩ := (restoration fr ne _ _ _).mpr
      ((bothNeeded live true true).mpr ⟨rfl, rfl⟩)
    exact ⟨l, r, (physical fr ne true true c l r).mpr ⟨live, ok⟩⟩

/-- The same policy at both sites suffices under exactly the same conditions. -/
theorem identicalRule (fr : d.Free) (ne : h ≠ j) (forward paid : Bool) (c : ℤ) :
    (∃ act, worksFor d h j forward paid c act act) ↔
      c ≠ 0 ∧ paid = true ∧ forward = true := by
  constructor
  · rintro ⟨act, ok⟩
    exact (exactlyWhen fr ne forward paid c).mp ⟨act, act, ok⟩
  · rintro ⟨live, rfl, rfl⟩
    obtain ⟨act, ok⟩ := common (doable fr h) (doable fr j)
      ((bothNeeded live true true).mpr ⟨rfl, rfl⟩)
    exact ⟨act, (physical fr ne true true c act act).mpr ⟨live, ok⟩⟩

/-- Without the encounter, for each fixed total either share can take
any value. Silence is forced on every first-site reading in both cases. -/
theorem beforeMeeting (fr : d.Free) (ne : h ≠ j) (a b : ℤ) :
    ¬ ∃ l r : ℤ → Option (Plan G),
      (∀ u, alone (restore d h) (l u) (r (a-u))) ∧
      (∀ u, alone (restore d j) (l u) (r (b-u))) := by
  rintro ⟨l, r, one, two⟩
  have silent (u : ℤ) := mustWait (incompatible fr ne) (one u) (two u)
  obtain ⟨t, eq, ok⟩ := mustAct (one a) (silent a)
  obtain ⟨u, eq', ok'⟩ := mustAct (two b) (silent b)
  rw [sub_self] at eq eq'
  exact incompatible fr ne t ok ((Option.some.inj (eq'.symm.trans eq)) ▸ ok')

/-- The fresh component is a real premise of a uniform policy. Even
though 2 and 3 work separately, no pair of policies covers both. -/
theorem unknownScale (fr : d.Free) (ne : h ≠ j) :
    ¬ ∃ l r, worksFor d h j true true 2 l r ∧ worksFor d h j true true 3 l r := by
  rintro ⟨l, r, a, b⟩
  have first := (forced (incompatible fr ne) ((physical fr ne true true 2 l r).mp a).2).2.1 3
  have quiet := ((forced (incompatible fr ne) ((physical fr ne true true 3 l r).mp b).2).1 (-1)).1
  obtain ⟨_, eq, _⟩ := first
  rw [unknown] at quiet
  have impossible := quiet.symm.trans eq
  contradiction

end
end InTime.WhoActs
