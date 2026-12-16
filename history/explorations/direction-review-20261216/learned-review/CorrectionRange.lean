import GeneralInquiry
import MeasuredAdjustment

/-!
What can a compressed record of the first error still guarantee? The
budget is used by the machine, never given as an extra clue to the decoder.
The response r is measured in units of output, not in actuator coordinates.
-/
namespace CorrectionRange
open GeneralInquiry MeasuredAdjustment
noncomputable section
universe u
variable {M : Type u}

structure Setup where
  task : MeasuredAdjustment.Task
  b : ℝ
  g : ℝ
  k : ℝ
  h : ℝ
  moves : k + 2*h ≠ 0

structure State where
  latent : ℝ
  cash : ℝ
  setting : ℝ
  error : ℝ

variable (w : Setup)
def device := curve w.b w.g w.k w.h
def beginAt (budget : ℝ → ℝ) (c : ℝ) : State := ⟨c,budget c,0,0⟩

/-- As in the earlier account, four calibration readings plus a first use.
    The controller computes the setting from the readings, not from c. -/
def step (s : State) (command : ℝ) : State :=
  let f := device w s.latent
  let z := aim (observe f)
  let e := f command z - 1
  ⟨s.latent,s.cash-5-|e|,z,e⟩

/-- Debit the second use before invoking the original paid handoff. -/
def completes (s : State) (r : ℝ) :=
  ∀ d : ℝ, |2*d-s.latent| ≤ |s.latent| →
    CanPass w.task (s.cash-1-|device w d 2 (s.setting - r / (w.k+2*w.h)) - 1|)

/-- Only a function of the measured first error is visible to the
    second action. The family, calibration and prices are as before. -/
def Fits (D : ℝ → Prop) (budget : ℝ → ℝ) (code : ℝ → M) :=
  once ⟨fun s a t => t = step w s a⟩ (fun _ _ t => 0 ≤ t.cash)
    (fun _ _ t => code (t.error/2)) (completes w)
    (fun s => D s.latent ∧ s = beginAt budget s.latent) 2

theorem receipt (budget : ℝ → ℝ) (c : ℝ) :
    (step w (beginAt budget c) 2).error / 2 = c ∧
    (step w (beginAt budget c) 2).cash = budget c - 5 - |2*c| := by
  have e := firstError w.b w.g w.k w.h c w.moves
  simp only [step, beginAt, device, e]
  constructor
  · ring
  · trivial

theorem second (c d r : ℝ) :
    device w d 2 (aim (observe (device w c)) - r / (w.k+2*w.h)) - 1 = 2*d - r := by
  have e := firstError w.b w.g w.k w.h c w.moves
  have m := w.moves
  unfold device
  generalize aim (observe (curve w.b w.g w.k w.h c)) = z at *
  unfold curve DiagnosticTracking.response at *
  field_simp
  linear_combination (w.k+2*w.h)*e

/-- Tight accounting for each c. The extra price of an imperfect
    response is exactly its distance to the middle correction c. -/
theorem cashIff (budget : ℝ → ℝ) (c r : ℝ) :
    completes w (step w (beginAt budget c) 2) r ↔
      49 + 3*|c| + |r-c| ≤ budget c := by
  unfold completes
  rw [(receipt w budget c).2, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  change (∀ d : ℝ, |2*d-c| ≤ |c| → CanPass w.task
    (budget c - 5 - 2*|c| - 1 -
      |device w d 2 (aim (observe (device w c)) - r / (w.k+2*w.h)) - 1|)) ↔ _
  simp only [reserve, second]
  constructor
  · intro all
    have left := all 0 (by simp)
    have right := all c (by rw [show 2*c-c = c by ring])
    have e₀ := abs_le.mp (show |2*0-r| ≤ budget c-5-2*|c|-1-43 by linarith)
    have e₁ := abs_le.mp (show |2*c-r| ≤ budget c-5-2*|c|-1-43 by linarith)
    rw [← le_sub_iff_add_le', abs_le]
    rcases le_total 0 c with h|h
    · rw [abs_of_nonneg h] at *
      constructor <;> linarith
    · rw [abs_of_nonpos h] at *
      constructor <;> linarith
  · intro bound d inside
    have tri := abs_sub_le (2*d) c r
    rw [abs_sub_comm c r] at tri
    linarith

theorem fitsIff (D : ℝ → Prop) (budget : ℝ → ℝ) (code : ℝ → M) :
    Fits w D budget code ↔
      Shared D code (fun c r => 49 + 3*|c| + |r-c| ≤ budget c) := by
  unfold Fits
  rw [onceIff]
  constructor
  · rintro ⟨_,decode,ok⟩
    refine ⟨decode,fun c hc => ?_⟩
    have good := ok (beginAt budget c) ⟨hc,rfl⟩
    dsimp only at good
    rw [(receipt w budget c).1] at good
    exact (cashIff w budget c _).mp good
  · rintro ⟨decode,ok⟩
    constructor
    · rintro s ⟨hc,eq⟩
      rw [eq,(receipt w budget _).2,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [ok _ hc,abs_nonneg s.latent,abs_nonneg (decode (code s.latent)-s.latent)]
    · refine ⟨decode,?_⟩
      rintro s ⟨hc,eq⟩
      dsimp only
      rw [eq,(receipt w budget _).1]
      exact (cashIff w budget _ _).mpr (ok _ hc)


/-- Arbitrary, even infinite observation classes. In this scalar problem,
    exactly the intervals of allowed corrections must have a common point.
    The construction takes a supremum of lower endpoints. -/
theorem intervals (D : ℝ → Prop) (budget : ℝ → ℝ) (code : ℝ → M) :
    Fits w D budget code ↔ ∀ c d, D c → D d → code c = code d →
      c - (budget c - 49 - 3*|c|) ≤ d + (budget d - 49 - 3*|d|) := by
  rw [fitsIff, sharedIff]
  constructor
  · intro h c d hc hd same
    obtain ⟨r,works⟩ := h (code d)
    linarith [works c hc same, works d hd rfl, le_abs_self (r-d), neg_le_abs (r-c)]
  · intro h m
    by_cases occurs : ∃ c, D c ∧ code c = m
    · let L : Set ℝ := {x | ∃ c, D c ∧ code c = m ∧ x = c-(budget c-49-3*|c|)}
      obtain ⟨c,hc,mc⟩ := occurs
      have inhabited : L.Nonempty := ⟨_,c,hc,mc,rfl⟩
      refine ⟨sSup L,?_⟩
      intro d hd md
      have bound : ∀ x ∈ L, x ≤ d + (budget d - 49 - 3*|d|) := by
        rintro x ⟨e,he,me,rfl⟩
        exact h e d he hd (me.trans md.symm)
      have lo := le_csSup (show BddAbove L from ⟨_,bound⟩)
        (show d-(budget d-49-3*|d|) ∈ L from ⟨d,hd,md,rfl⟩)
      have hi := csSup_le inhabited bound
      rw [← le_sub_iff_add_le', abs_le]
      constructor <;> linarith
    · exact ⟨0, fun c hc mc => False.elim (occurs ⟨c,hc,mc⟩)⟩

def signTag (c : ℝ) : Bool := decide (0 ≤ c)

/-- A single bit is lossless for the uniform worst-case guarantee. -/
theorem oneBit (C B : ℝ) (pos : 0 ≤ C) :
    Fits w (fun c => |c| ≤ C) (fun _ => B) signTag ↔ 49 + 3*C ≤ B := by
  rw [fitsIff]
  constructor
  · rintro ⟨decode,h⟩
    linarith [h C (by simp [abs_of_nonneg pos]),abs_nonneg (decode (signTag C)-C),
      abs_of_nonneg pos]
  · intro bound
    refine ⟨fun b => if b then C else -C,?_⟩
    intro c hc
    by_cases h : 0 ≤ c
    · have l := (abs_le.mp hc).2
      simp [signTag, h, abs_of_nonneg h, abs_of_nonneg (sub_nonneg.mpr l)]
      linarith
    · have l := (abs_le.mp hc).1
      simp [signTag, h, abs_of_neg (lt_of_not_ge h), abs_of_nonpos (sub_nonpos.mpr l)]
      linarith

theorem noReading (C B : ℝ) (pos : 0 ≤ C) :
    Fits w (fun c => |c| ≤ C) (fun _ => B) (fun _ => ()) ↔ 49 + 4*C ≤ B := by
  constructor
  · intro f
    have h := (intervals w _ _ _).mp f C (-C) (by simp [abs_of_nonneg pos])
      (by simp [abs_of_nonneg pos]) rfl
    rw [abs_neg, abs_of_nonneg pos] at h
    linarith
  · intro funds
    apply (fitsIff w _ _ _).mpr
    refine ⟨fun _ => 0,fun c hc => ?_⟩
    simp only [zero_sub, abs_neg]
    linarith

/-- One decoder, without a budget input, must preserve what the complete
    reading could have saved separately in *each* case. -/
theorem perCase (D : ℝ → Prop) (code : ℝ → M) :
    Fits w D (fun c => 49+3*|c|) code ↔ Set.InjOn code {c | D c} := by
  rw [intervals]
  simp only [add_sub_cancel_left, sub_self, sub_zero, add_zero]
  constructor
  · exact fun h a ha b hb e => le_antisymm (h a b ha hb e) (h b a hb ha e.symm)
  · exact fun h a b ha hb e => (h ha hb e).le


/-- One common controller, with at most m messages, can lose at most ε
    units relative to each case's own full-information cost. -/
def Within (C ε : ℝ) (m : ℕ) :=
  ∃ code : ℝ → Fin m, Fits w (fun c => |c| ≤ C) (fun c => 49+3*|c|+ε) code

/-- Assign consecutive cells of width 2ε, putting the right endpoint
    into the last cell. This chooser also covers the zero-radius case. -/
def bin (C ε : ℝ) (n : ℕ) (c : ℝ) : Fin (n+1) :=
  ⟨min n ⌊(c+C)/(2*ε)⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

def center (C ε : ℝ) {n : ℕ} (i : Fin n) := (2*(i.val : ℝ)+1)*ε-C

theorem cover (C ε : ℝ) (n : ℕ) (radius : 0 ≤ C)
    (tolerance : 0 ≤ ε) (enough : C ≤ ((n:ℝ)+1)*ε) :
    Within w C ε (n+1) := by
  refine ⟨bin C ε n,(fitsIff w _ _ _).mpr ⟨center C ε,?_⟩⟩
  intro c inRange
  obtain ⟨left,right⟩ := abs_le.mp inRange
  apply add_le_add_right
  by_cases zero : ε = 0
  · subst ε
    have z : C = 0 := by linarith
    have e : c = 0 := by linarith
    simp [center,z,e]
  have pos : 0 < 2*ε := by linarith [lt_of_le_of_ne tolerance (Ne.symm zero)]
  let i := ⌊(c+C)/(2*ε)⌋₊
  have low : (i:ℝ)*(2*ε) ≤ c+C :=
    (le_div_iff₀ pos).mp (Nat.floor_le (div_nonneg (by linarith) pos.le))
  have high : c+C < ((i:ℝ)+1)*(2*ε) :=
    (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one _)
  change |(2*((min n i : ℕ):ℝ)+1)*ε-C-c| ≤ ε
  rw [abs_le]
  by_cases h : n ≤ i
  · rw [min_eq_left h]
    have mono := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ i by exact_mod_cast h) pos.le
    constructor <;> linarith
  · rw [min_eq_right (le_of_not_ge h)]
    constructor <;> linarith

/-- With m messages, two of m+1 equally spaced inputs share a reply.
    If spacing exceeds 2ε the common correction cannot satisfy both. -/
theorem packing (C ε : ℝ) (m : ℕ) (hm : 0 < m) (pos : 0 ≤ C)
    (enough : Within w C ε m) : C ≤ (m:ℝ)*ε := by
  obtain ⟨code,fits⟩ := enough
  have pairs := (intervals w _ _ _).mp fits
  have mpos : 0 < (m:ℝ) := by exact_mod_cast hm
  let gap := 2*C/(m:ℝ)
  have nonneg : 0 ≤ gap := by unfold gap; positivity
  have total : (m:ℝ)*gap = 2*C := by unfold gap; field_simp
  let x (i : Fin (m+1)) := (i.val:ℝ)*gap - C
  have bounded (i : Fin (m+1)) : |x i| ≤ C := by
    have a := mul_le_mul_of_nonneg_right
      (show (i.val:ℝ) ≤ m by exact_mod_cast Nat.le_of_lt_succ i.isLt) nonneg
    have b := mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) nonneg
    unfold x
    rw [abs_le]
    constructor <;> linarith
  have close (i j : Fin (m+1)) (lt : i < j) (eq : code (x i) = code (x j)) : gap ≤ 2*ε := by
    have diff := pairs (x j) (x i) (bounded j) (bounded i) eq.symm
    have sep := mul_le_mul_of_nonneg_right (show (i.val:ℝ)+1 ≤ j.val by
      exact_mod_cast (show i.val+1 ≤ j.val from lt)) nonneg
    have dist : x i + gap ≤ x j := by unfold x; linarith
    linarith
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => code (x i)) (by simp)
  have width : gap ≤ 2*ε := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact close i j lt eq
    · exact close j i gt eq.symm
  linarith [mul_le_mul_of_nonneg_left width mpos.le]

theorem exactCapacity (C ε : ℝ) (m : ℕ) (hm : 0 < m) (radius : 0 ≤ C)
    (tolerance : 0 ≤ ε) : Within w C ε m ↔ C ≤ (m:ℝ)*ε := by
  refine ⟨packing w C ε m hm radius,?_⟩
  cases m with
  | zero => omega
  | succ n =>
    intro enough
    rw [Nat.cast_succ] at enough
    exact cover w C ε n radius tolerance enough

#print axioms receipt
#print axioms second
#print axioms cashIff
#print axioms fitsIff
#print axioms intervals
#print axioms oneBit
#print axioms noReading
#print axioms perCase
#print axioms cover
#print axioms packing
#print axioms exactCapacity

end
end CorrectionRange
