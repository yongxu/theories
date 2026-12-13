import LearnedReview
import DiagnosticTracking

/-!
A real-valued calibration and two uses precede the later reader's original
paid restoration. Each reading and each use costs one unit. Each use also
costs absolute error against the target 1. Only whole remaining units can
enter the old procedure. The earlier teacher has its own unchanged account.
-/
namespace MeasuredAdjustment
open DiagnosticTracking LearnedReview
noncomputable section

/-- The original public, verifiable submission. It is not a new success bit. -/
structure Task where
  history : Bool
  item : EncounterEntry.Submission
  publicRisk : EncounterEntry.publicRead item.probeRisk = true
  valid : EncounterEntry.verifyPasses EncounterEntry.canonicalObserver item = true

/-- The old procedure starts with r+39 units, 23 steps and spends 23 units
    and 13 steps restoring its original two protections. Decline to launch
    outside the supported range of its earlier paid-review theorem. -/
def resume (t : Task) (cash : ℝ) (live : Bool) :=
  if 39 ≤ ⌊cash⌋₊ then
    LearnedReview.next (law t.history true) (law t.history live)
      (⌊cash⌋₊-39+10) 9 (target t.history)
  else none

def CanPass (t : Task) (cash : ℝ) : Prop :=
  ∀ live, ∃ q z, resume t cash live = some (q,z) ∧ PendingEntry.Together z t.item

theorem reserve (t : Task) (cash : ℝ) : CanPass t cash ↔ 43 ≤ cash := by
  have floor : 43 ≤ ⌊cash⌋₊ ↔ 43 ≤ cash := by
    rw [← not_lt, ← not_lt, Nat.floor_lt' (by decide : (43:ℕ) ≠ 0)]
    norm_num
  rw [← floor]
  unfold CanPass resume
  by_cases enough : 39 ≤ ⌊cash⌋₊
  · simp only [if_pos enough]
    have one := fun live => canFinish t.history live (⌊cash⌋₊-39) 4 t.item t.publicRisk t.valid
    change (∀ live, ∃ q z, LearnedReview.next (law t.history true) (law t.history live)
      (⌊cash⌋₊-39+10) (4+5) (target t.history) = some (q,z) ∧ PendingEntry.Together z t.item) ↔ _
    rw [forall_congr' one, bothFutures]
    omega
  · constructor
    · intro h
      have no := h true
      simp [enough] at no
    · intro h
      omega

abbrev Device := ℝ → ℝ → ℝ

structure Readings where
  base : ℝ
  driven : ℝ
  situated : ℝ
  combined : ℝ

def observe (f : Device) : Readings := ⟨f 0 0, f 1 0, f 0 1, f 1 1⟩

/-- Command 2 is outside the calibration square. The setting can be any real. -/
def offset (d : Readings) := d.base + 2 * acquiredGain d.base d.driven
def slope (d : Readings) := acquiredGain d.base d.situated +
  2 * acquiredJoint d.base d.driven d.situated d.combined
def aim (d : Readings) := (1 - offset d) / slope d

/-- The second setting receives only readings, first setting, and actual output. -/
abbrev Rule := Readings → ℝ → ℝ → ℝ
def correct (weight : ℝ) : Rule := fun d z y => z - weight * (y-1) / slope d

def balance (budget : ℝ) (d : Readings) (first later : Device)
    (choose : Readings → ℝ) (update : Rule) : ℝ :=
  let z := choose d
  let y := first 2 z
  let w := update d z y
  budget - 6 - |y-1| - |later 2 w-1|

/-- The term c*u*(u-1) vanishes at all four old measurement points. -/
def curve (b g k h c : ℝ) : Device :=
  fun u z => response b g k h u z + c*u*(u-1)

theorem hidden (b g k h c : ℝ) :
    observe (curve b g k h c) = observe (response b g k h) := by
  have eq := (four_probes_do_not_certify_unrepresented_curvature b g k h c).1
  unfold observe curve
  rw [eq 0 (by simp) 0 (by simp), eq 1 (by simp) 0 (by simp),
      eq 0 (by simp) 1 (by simp), eq 1 (by simp) 1 (by simp)]

theorem calibrated (b g k h c : ℝ) :
    offset (observe (curve b g k h c)) = b + 2*g ∧
    slope (observe (curve b g k h c)) = k + 2*h := by
  rw [hidden]
  obtain ⟨a,m,n,p⟩ := four_readings_recover_parameters b g k h
  unfold offset slope observe
  dsimp only
  rw [m,n,p,a]
  exact ⟨rfl,rfl⟩

/-- Keep the first command and calibration fixed, allowing the curvature to
    change once, after the first use. The slope remains the same. -/
def remaining (b g k h c later budget : ℝ) (update : Rule) :=
  let f := curve b g k h c
  balance budget (observe f) f (curve b g k h later) aim update

theorem errorAccount (b g k h c later budget weight : ℝ) (moves : k+2*h ≠ 0) :
    remaining b g k h c later budget (correct weight) =
      budget - 6 - |2*c| - |2*later - weight*(2*c)| := by
  have cal := calibrated b g k h c
  have out (x z : ℝ) : curve b g k h x 2 z = b + 2*g + (k+2*h)*z + 2*x := by
    unfold curve response
    ring
  unfold remaining balance correct aim
  dsimp only
  rw [out, out, cal.1, cal.2]
  have hit : b + 2*g + (k+2*h)*((1-(b+2*g))/(k+2*h)) + 2*c = 1+2*c := by
    field_simp
    ring
  rw [hit]
  have second : b + 2*g + (k+2*h)*((1-(b+2*g))/(k+2*h) -
      weight*(1+2*c-1)/(k+2*h)) + 2*later - 1 = 2*later - weight*(2*c) := by
    field_simp
    ring
  rw [second, show (1:ℝ) + 2*c - 1 = 2*c by ring]

theorem firstError (b g k h c : ℝ) (moves : k + 2*h ≠ 0) :
    curve b g k h c 2 (aim (observe (curve b g k h c))) - 1 = 2*c := by
  have cal := calibrated b g k h c
  rw [aim, cal.1, cal.2]
  unfold curve response
  field_simp
  ring

/-- The later coefficient lies between 0 and c, including both endpoints.
    Nothing about it is passed to the second decision. -/
def Keeps (t : Task) (b g k h c budget : ℝ) (update : Rule) :=
  ∀ later : ℝ, |2*later - c| ≤ |c| →
    CanPass t (remaining b g k h c later budget update)

theorem halfSuffices (t : Task) (b g k h c budget : ℝ)
    (moves : k+2*h ≠ 0) (funds : 49+3*|c| ≤ budget) :
    Keeps t b g k h c budget (correct (1/2)) := by
  intro later inside
  rw [reserve, errorAccount _ _ _ _ _ _ _ _ moves, abs_mul,
      show (1:ℝ)/2 * (2*c) = c by ring]
  norm_num
  linarith

/-- Any rule has the same history at its decision time in the two
    endpoint continuations. The two possible next outputs differ by 2c. -/
theorem anyFirst (t : Task) (b g k h c budget : ℝ)
    (choose : Readings → ℝ) (update : Rule)
    (safe : ∀ later : ℝ, |2*later - c| ≤ |c| →
      CanPass t (balance budget (observe (curve b g k h c)) (curve b g k h c)
        (curve b g k h later) choose update)) :
    49 + |curve b g k h c 2 (choose (observe (curve b g k h c))) - 1| + |c| ≤ budget := by
  have atZero := safe 0 (by simp)
  have atC := safe c (by rw [show 2*c-c = c by ring])
  rw [reserve] at atZero atC
  let f := curve b g k h c
  let z := choose (observe f)
  let w := update (observe f) z (f 2 z)
  have separate : |2*c| ≤ |curve b g k h c 2 w - 1| + |curve b g k h 0 2 w - 1| := by
    convert abs_sub (curve b g k h c 2 w - 1) (curve b g k h 0 2 w - 1) using 2
    unfold curve
    ring
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at separate
  change 43 ≤ budget - 6 - |f 2 z - 1| - |curve b g k h c 2 w - 1| at atC
  change 43 ≤ budget - 6 - |f 2 z - 1| - |curve b g k h 0 2 w - 1| at atZero
  change 49 + |f 2 z - 1| + |c| ≤ budget
  linarith

theorem necessary (t : Task) (b g k h c budget : ℝ) (update : Rule)
    (moves : k+2*h ≠ 0) (safe : Keeps t b g k h c budget update) :
    49+3*|c| ≤ budget := by
  have bound := anyFirst t b g k h c budget aim update safe
  rw [firstError _ _ _ _ _ moves, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at bound
  linarith

/-- When even the sign of the hidden curvature is unknown, allow any
    first choice from the readings and any second choice from the history.
    Opposite curvatures share the first record. The next decision must
    also cover fading and persistent curvature after seeing the error. -/
theorem bothChoices (t : Task) (b g k h radius budget : ℝ)
    (moves : k+2*h ≠ 0) (pos : 0 ≤ radius) :
    (∃ (choose : Readings → ℝ) (update : Rule),
      ∀ c : ℝ, |c| ≤ radius → ∀ later : ℝ, |2*later - c| ≤ |c| →
        CanPass t (balance budget (observe (curve b g k h c)) (curve b g k h c)
          (curve b g k h later) choose update)) ↔ 49 + 3*radius ≤ budget := by
  constructor
  · rintro ⟨choose,update,safe⟩
    have hi := anyFirst t b g k h radius budget choose update (safe radius (by simp [abs_of_nonneg pos]))
    have lo := anyFirst t b g k h (-radius) budget choose update (safe (-radius) (by simp [abs_of_nonneg pos]))
    rw [hidden, abs_of_nonneg pos] at hi
    rw [hidden, abs_neg, abs_of_nonneg pos] at lo
    let z := choose (observe (response b g k h))
    have apart : |4*radius| ≤ |curve b g k h radius 2 z - 1| +
        |curve b g k h (-radius) 2 z - 1| := by
      convert abs_sub (curve b g k h radius 2 z - 1) (curve b g k h (-radius) 2 z - 1) using 2
      unfold curve
      ring
    rw [abs_of_nonneg (by positivity : 0 ≤ 4*radius)] at apart
    unfold z at apart
    linarith
  · intro funds
    exact ⟨aim,correct (1/2),fun c hc => halfSuffices t b g k h c budget moves (by linarith)⟩

theorem exactBudget (t : Task) (b g k h c budget : ℝ) (moves : k+2*h ≠ 0) :
    (∃ update, Keeps t b g k h c budget update) ↔ 49+3*|c| ≤ budget :=
  ⟨fun ⟨update,safe⟩ => necessary t b g k h c budget update moves safe,
   fun funds => ⟨_, halfSuffices t b g k h c budget moves funds⟩⟩

theorem reversal (t : Task) (b g k h : ℝ) (moves : k+2*h ≠ 0) :
    CanPass t (remaining b g k h 1 1 51 (correct 1)) ∧
    ¬ CanPass t (remaining b g k h 1 1 51 (correct 0)) ∧
    ¬ CanPass t (remaining b g k h 1 0 51 (correct 1)) ∧
    CanPass t (remaining b g k h 1 0 51 (correct 0)) ∧
    ¬ (∃ update, Keeps t b g k h 1 51 update) ∧
    Keeps t b g k h 1 52 (correct (1/2)) := by
  refine ⟨?_,?_,?_,?_,?_,halfSuffices _ _ _ _ _ _ _ moves (by norm_num)⟩
  · rw [reserve, errorAccount _ _ _ _ _ _ _ _ moves]; norm_num
  · rw [reserve, errorAccount _ _ _ _ _ _ _ _ moves]; norm_num
  · rw [reserve, errorAccount _ _ _ _ _ _ _ _ moves]; norm_num
  · rw [reserve, errorAccount _ _ _ _ _ _ _ _ moves]; norm_num
  · rw [exactBudget _ _ _ _ _ _ _ moves]; norm_num


/-! Continuous settings versus a menu chosen before calibration. The
    interaction h lies in [1,2]. The first three readings are identical. -/
def plant (h : ℝ) := curve 0 0 0 h 0

theorem readings (h : ℝ) :
    observe (plant h) = ⟨0,0,0,h⟩ ∧ aim (observe (plant h)) = 1/(2*h) := by
  simp [observe, plant, curve, response, aim, offset, slope, acquiredGain, acquiredJoint]

theorem continuous (t : Task) (h budget : ℝ) (lo : 1 ≤ h) (funds : 49 ≤ budget) :
    CanPass t (balance budget (observe (plant h)) (plant h) (plant h) aim (correct 0)) := by
  change CanPass t (remaining 0 0 0 h 0 0 budget (correct 0))
  rw [reserve, errorAccount _ _ _ _ _ _ _ _ (by linarith)]
  norm_num
  linarith

/-- Each fixed finite first-setting menu has a blind spot, even allowing
    the second setting to be any real. Its slack depends on that menu. -/
theorem finiteMiss (t : Task) (menu : Finset ℝ) :
    ∃ h ∈ Set.Ioo (1 : ℝ) 2, ∃ slack : ℝ, 0 < slack ∧
      CanPass t (balance (49+slack) (observe (plant h)) (plant h) (plant h) aim (correct 0)) ∧
      ∀ z ∈ menu, ∀ update : Rule,
        ¬ CanPass t (balance (49+slack) (observe (plant h)) (plant h) (plant h)
          (fun _ => z) update) := by
  classical
  let choices := insert 0 menu
  obtain ⟨h,inside,miss⟩ := (Set.Ioo_infinite (by norm_num : (1:ℝ) < 2)).exists_notMem_finset
    (choices.image (fun z => 1 / (2*z)))
  let loss (z : ℝ) := |plant h 2 z - 1|
  obtain ⟨m,member,least⟩ := choices.exists_min_image loss (by simp [choices])
  have pos : 0 < loss m := by
    apply abs_pos.mpr
    intro zero
    apply miss
    refine Finset.mem_image.mpr ⟨m,member,?_⟩
    simp [plant,curve,response] at zero
    have nz : m ≠ 0 := by intro em; rw [em] at zero; norm_num at zero
    apply (div_eq_iff (by positivity : (2:ℝ)*m ≠ 0)).mpr
    linarith
  refine ⟨h,inside,loss m / 2,by positivity,
    continuous _ _ _ inside.1.le (by linarith),?_⟩
  intro z hz update pass
  rw [reserve] at pass
  have bound := least z (Finset.mem_insert_of_mem hz)
  unfold balance at pass
  dsimp only at pass
  have last := abs_nonneg (plant h 2 (update (observe (plant h)) z (plant h 2 z)) - 1)
  change _ ≤ loss z at bound
  change 43 ≤ 49 + loss m / 2 - 6 - loss z - _ at pass
  linarith

def rounded (n : ℕ) (d : Readings) : ℝ := ↑⌊(n:ℝ) * aim d⌋₊ / (n:ℝ)

def grid (n : ℕ) : Finset ℝ :=
  (Finset.range (n+1)).image (fun i : ℕ => (i:ℝ) / (n:ℝ))

/-- Conversely a uniform grid suffices with positive extra resources.
    The bound is sufficient, not an optimal quantizer. -/
theorem finiteWorks (t : Task) (n : ℕ) (hn : 0 < n) (h budget : ℝ)
    (lo : 1 ≤ h) (hi : h ≤ 2) (funds : 49 + 8/(n:ℝ) ≤ budget) :
    rounded n (observe (plant h)) ∈ grid n ∧
    CanPass t (balance budget (observe (plant h)) (plant h) (plant h) (rounded n) (correct 0)) := by
  have nh : (0:ℝ) < n := by exact_mod_cast hn
  let z := aim (observe (plant h))
  have hp : 0 < 2*h := by linarith
  have rangeZ : 0 ≤ z ∧ z ≤ 1 := by
    unfold z
    rw [(readings h).2]
    exact ⟨by positivity, (div_le_iff₀ hp).mpr (by linarith)⟩
  have down := Nat.floor_le (mul_nonneg nh.le rangeZ.1)
  have up := Nat.lt_floor_add_one ((n:ℝ) * z)
  have few : ⌊(n:ℝ) * z⌋₊ ≤ n := by
    exact_mod_cast (down.trans (by nlinarith [rangeZ.2] : (n:ℝ)*z ≤ n))
  refine ⟨Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr (Nat.lt_succ_of_le few),rfl⟩, ?_⟩
  let q := rounded n (observe (plant h))
  have exactZ : 2*h*z = 1 := by
    unfold z
    rw [(readings h).2]
    field_simp
  have near : z - 1/(n:ℝ) ≤ q ∧ q ≤ z := by
    change z - 1/(n:ℝ) ≤ (↑⌊(n:ℝ)*z⌋₊ : ℝ)/n ∧ (↑⌊(n:ℝ)*z⌋₊ : ℝ)/n ≤ z
    rw [le_div_iff₀ nh, div_le_iff₀ nh, sub_mul, div_mul_cancel₀ _ nh.ne']
    constructor <;> nlinarith
  have small : |plant h 2 q - 1| ≤ 4/(n:ℝ) := by
    have err := mul_le_mul_of_nonneg_left near.1 hp.le
    have upper := mul_le_mul_of_nonneg_left near.2 hp.le
    have wid := mul_le_mul_of_nonneg_right (show 2*h ≤ 4 by linarith)
      (show (0:ℝ) ≤ 1/n by positivity)
    simp only [plant,curve,response,zero_add,zero_mul,add_zero]
    rw [abs_le]
    have np : 0 ≤ (n:ℝ)⁻¹ := by positivity
    simp only [div_eq_mul_inv] at err wid ⊢
    constructor <;> linarith
  rw [reserve]
  have hold : correct 0 (observe (plant h)) q (plant h 2 q) = q := by simp [correct]
  change 43 ≤ budget - 6 - |plant h 2 q - 1| -
      |plant h 2 (correct 0 (observe (plant h)) q (plant h 2 q))-1|
  rw [hold]
  simp only [div_eq_mul_inv] at funds small
  linarith

/-- A supplied sample that is hazardous for every history and both later
    alternatives. No access to the true history is needed to select it. -/
def exampleTask (a : Bool) : Task :=
  ⟨a,JointTrigger.report [4,5,6,7] (JointTrigger.event (law false true) [4,5,6,7]),rfl,rfl⟩

theorem commonSample (a live : Bool) :
    (exampleTask a).item.probeRisk = JointTrigger.event (law a live) [4,5,6,7] ∧
    CanPass (exampleTask a) 43 := by
  refine ⟨?_,(reserve _ _).mpr le_rfl⟩
  cases a <;> cases live <;> rfl

#print axioms commonSample
#print axioms anyFirst
#print axioms bothChoices
#print axioms reserve
#print axioms hidden
#print axioms calibrated
#print axioms errorAccount
#print axioms firstError
#print axioms halfSuffices
#print axioms necessary
#print axioms exactBudget
#print axioms reversal
#print axioms readings
#print axioms continuous
#print axioms finiteMiss
#print axioms finiteWorks

end
end MeasuredAdjustment
