import Becoming.Kernel.FiniteCounting

/-!
# Non-Stationary Multi-Generation Corpus ↔ Model Threshold (`CorpusCoevolution.Threshold`)

Zero-axiom (`import Init`, `[]` axiom profile, `0` `sorry`) constructive formalization of
multi-generation corpus ↔ model co-evolution over integer rational bandwidth `ρ = R / D`
(`R ≤ D`, `0 < D`):

`C_{n+1} = ρ · P_W(n) + (1 - ρ) · Φ_n(C_n)`

Under single-generation model drift `ε` (`eps`) and non-stationary world drift `v_W` (`vW`),
clearing the denominator `D` yields the exact integer recurrence without real numbers:
- **Cone preservation (`tracking_cone_preserved`):** whenever `R * (delta + eps) ≥ D * (eps + vW)`
  and `e 0 ≤ delta`, every generation stays inside the viability cone `e n ≤ delta`.
- **Subcritical breach (`subcritical_drift_breaches_cone`):** whenever
  `R * (delta + eps) < D * (eps + vW)`, any trajectory realizing the worst-case bound grows by
  at least `1` per step while below `delta` and breaches `delta` within `delta + 1` generations.
- **Static archive stagnation (`static_archive_stagnates_under_drift`):** accumulating only stale
  `t = 0` real data (`R_fresh = 0`) under world drift `vW ≥ 1` breaches every finite `delta`.
- **Passive mixing unsolvable wall (`passive_mixing_unsolvable_wall`):** when `delta < vW`, even
  100% passive refresh (`R = D`) violates the tracking condition; active probing or window
  revision is required.

Not proved (Rule 2): continuous measure-space convergence rates or real-world LLM drift rates.
-/

namespace CorpusCoevolution.Threshold

/-! ## Part 0: Zero-Axiom `Nat` Helpers (delegated to `Init` + `Becoming.Prelude` / `Becoming.CoreHelpers`) -/

theorem nat_le_of_mul_le_mul_left : ∀ {D a b : Nat}, 0 < D → D * a ≤ D * b → a ≤ b
  | _, 0, _, _, _ => Nat.zero_le _
  | D, a' + 1, b, hD, hMul =>
    match Nat.lt_or_ge b (a' + 1) with
    | Or.inr h => h
    | Or.inl hLt =>
      have hMulLt : D * b < D * (a' + 1) := by
        have hSucc : b + 1 ≤ a' + 1 := hLt
        have h1 : D * b + D ≤ D * (a' + 1) := Nat.mul_le_mul_left D hSucc
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hD (D * b)) h1
      False.elim (Nat.not_lt_of_ge hMul hMulLt)

/-! ## Part 1: Non-Stationary Tracking Criterion & Subcritical Breach -/

/-- Multi-generation tracking parameters (`R / D` fresh-world bandwidth, model drift `eps`,
non-stationary world drift `vW`, and viability radius `delta`). -/
structure TrackingParams where
  denom : Nat
  refresh : Nat
  eps : Nat
  vW : Nat
  delta : Nat
  denom_pos : 0 < denom
  refresh_le : refresh ≤ denom

/-- Exact integer threshold criterion equivalent to `ρ ≥ (ε + vW) / (Δ + ε)`. -/
def MeetsCriticalBandwidth (p : TrackingParams) : Prop :=
  p.denom * (p.eps + p.vW) ≤ p.refresh * (p.delta + p.eps)

/-- One-step contraction recurrence upper bound `D · e_{n+1} ≤ (D - R) · e_n + (D - R) · ε + D · vW`. -/
def SublinearDriftStep (p : TrackingParams) (e : Nat → Nat) : Prop :=
  ∀ n : Nat,
    p.denom * e (n + 1) ≤ (p.denom - p.refresh) * e n + (p.denom - p.refresh) * p.eps + p.denom * p.vW

/-- Tight / worst-case drift lower bound `D · e_{n+1} ≥ (D - R) · e_n + (D - R) · ε + D · vW`. -/
def TightDriftStep (p : TrackingParams) (e : Nat → Nat) : Prop :=
  ∀ n : Nat,
    (p.denom - p.refresh) * e n + (p.denom - p.refresh) * p.eps + p.denom * p.vW ≤ p.denom * e (n + 1)

theorem add_sub_mul_identity (D R x : Nat) (h : R ≤ D) :
    (D - R) * x + R * x = D * x := by
  calc
    (D - R) * x + R * x = ((D - R) + R) * x := (Becoming.add_mul_split (D - R) R x).symm
    _ = D * x := congrArg (· * x) (Becoming.Naturals.sub_add_cancel h)

/-- Single-step algebraic identity for cone preservation:
if `D * (eps + vW) ≤ R * (delta + eps)` and `e ≤ delta`, then
`(D - R) * e + (D - R) * eps + D * vW ≤ D * delta`. -/
theorem step_cone_algebra (p : TrackingParams) (hCrit : MeetsCriticalBandwidth p)
    {e : Nat} (he : e ≤ p.delta) :
    (p.denom - p.refresh) * e + (p.denom - p.refresh) * p.eps + p.denom * p.vW ≤ p.denom * p.delta := by
  have h1 : (p.denom - p.refresh) * e ≤ (p.denom - p.refresh) * p.delta :=
    Nat.mul_le_mul_left (p.denom - p.refresh) he
  have hSum :
      (p.denom - p.refresh) * e + (p.denom - p.refresh) * p.eps + p.denom * p.vW
        ≤ (p.denom - p.refresh) * p.delta + (p.denom - p.refresh) * p.eps + p.denom * p.vW :=
    Nat.add_le_add_right (Nat.add_le_add_right h1 _) _
  have hIdDelta : (p.denom - p.refresh) * p.delta + p.refresh * p.delta = p.denom * p.delta :=
    add_sub_mul_identity p.denom p.refresh p.delta p.refresh_le
  have hIdEps : (p.denom - p.refresh) * p.eps + p.refresh * p.eps = p.denom * p.eps :=
    add_sub_mul_identity p.denom p.refresh p.eps p.refresh_le
  have hCritExp : p.denom * p.eps + p.denom * p.vW ≤ p.refresh * (p.delta + p.eps) := by
    rw [← Becoming.CoreHelpers.mul_add_nat p.denom p.eps p.vW]
    exact hCrit
  have hL :
      (p.denom - p.refresh) * p.delta + (p.denom - p.refresh) * p.eps + p.denom * p.vW +
          p.refresh * (p.delta + p.eps)
        = p.denom * p.delta + (p.denom * p.eps + p.denom * p.vW) := by
    let a := (p.denom - p.refresh) * p.delta
    let b := (p.denom - p.refresh) * p.eps
    let c := p.denom * p.vW
    let rd := p.refresh * p.delta
    let re := p.refresh * p.eps
    have hMul : p.refresh * (p.delta + p.eps) = rd + re :=
      Becoming.CoreHelpers.mul_add_nat p.refresh p.delta p.eps
    change (a + b + c) + p.refresh * (p.delta + p.eps) = p.denom * p.delta + (p.denom * p.eps + c)
    rw [hMul]
    calc
      (a + b + c) + (rd + re)
        = (a + b) + (c + (rd + re)) := Nat.add_assoc (a + b) c (rd + re)
      _ = (a + b) + ((rd + re) + c) := congrArg ((a + b) + ·) (Nat.add_comm c (rd + re))
      _ = ((a + b) + (rd + re)) + c := (Nat.add_assoc (a + b) (rd + re) c).symm
      _ = (a + (b + (rd + re))) + c := congrArg (· + c) (Nat.add_assoc a b (rd + re))
      _ = (a + ((b + rd) + re)) + c := congrArg (fun t => (a + t) + c) (Nat.add_assoc b rd re).symm
      _ = (a + ((rd + b) + re)) + c := congrArg (fun t => (a + (t + re)) + c) (Nat.add_comm b rd)
      _ = (a + (rd + (b + re))) + c := congrArg (fun t => (a + t) + c) (Nat.add_assoc rd b re)
      _ = ((a + rd) + (b + re)) + c := congrArg (· + c) (Nat.add_assoc a rd (b + re)).symm
      _ = (p.denom * p.delta + p.denom * p.eps) + c := by rw [hIdDelta, hIdEps]
      _ = p.denom * p.delta + (p.denom * p.eps + c) := Nat.add_assoc _ _ _
  have hAdd :
      (p.denom - p.refresh) * p.delta + (p.denom - p.refresh) * p.eps + p.denom * p.vW +
          p.refresh * (p.delta + p.eps)
        ≤ p.denom * p.delta + p.refresh * (p.delta + p.eps) := by
    rw [hL]
    exact Nat.add_le_add_left hCritExp (p.denom * p.delta)
  exact Nat.le_trans hSum (Becoming.le_of_add_le_add_right _ hAdd)

/-- **Cone preservation (`tracking_cone_preserved`):**
if `R * (delta + eps) ≥ D * (eps + vW)` and `e 0 ≤ delta`, then `∀ n, e n ≤ delta`. -/
theorem tracking_cone_preserved (p : TrackingParams) (e : Nat → Nat)
    (hCrit : MeetsCriticalBandwidth p) (hStep : SublinearDriftStep p e) (h0 : e 0 ≤ p.delta) :
    ∀ n : Nat, e n ≤ p.delta
  | 0 => h0
  | n + 1 => by
    have ih := tracking_cone_preserved p e hCrit hStep h0 n
    have hMul : p.denom * e (n + 1) ≤ p.denom * p.delta :=
      Nat.le_trans (hStep n) (step_cone_algebra p hCrit ih)
    exact nat_le_of_mul_le_mul_left p.denom_pos hMul

/-- Below critical bandwidth (`R * (delta + eps) < D * (eps + vW)`), any step starting within `delta`
and realizing the worst-case bound strictly increases `e n` by at least `1`. -/
theorem subcritical_step_strict_increase (p : TrackingParams) (e : Nat → Nat)
    (hSub : p.refresh * (p.delta + p.eps) < p.denom * (p.eps + p.vW))
    (hTight : TightDriftStep p e) {n : Nat} (hle : e n ≤ p.delta) :
    e n + 1 ≤ e (n + 1) := by
  have hRef : p.refresh * e n ≤ p.refresh * p.delta := Nat.mul_le_mul_left p.refresh hle
  have hIdEn : (p.denom - p.refresh) * e n + p.refresh * e n = p.denom * e n :=
    add_sub_mul_identity p.denom p.refresh (e n) p.refresh_le
  have hIdEps : (p.denom - p.refresh) * p.eps + p.refresh * p.eps = p.denom * p.eps :=
    add_sub_mul_identity p.denom p.refresh p.eps p.refresh_le
  have hSumR : p.refresh * e n + p.refresh * p.eps ≤ p.refresh * (p.delta + p.eps) := by
    rw [Becoming.CoreHelpers.mul_add_nat p.refresh p.delta p.eps]
    exact Nat.add_le_add_right hRef _
  have hSubExp : p.refresh * (p.delta + p.eps) < p.denom * p.eps + p.denom * p.vW := by
    rw [← Becoming.CoreHelpers.mul_add_nat p.denom p.eps p.vW]
    exact hSub
  have hLt : p.refresh * e n + p.refresh * p.eps < p.denom * p.eps + p.denom * p.vW :=
    Nat.lt_of_le_of_lt hSumR hSubExp
  have hStepAdd :
      p.denom * e n + (p.refresh * e n + p.refresh * p.eps + 1)
        ≤ p.denom * e n + (p.denom * p.eps + p.denom * p.vW) :=
    Nat.add_le_add_left hLt (p.denom * e n)
  let x := (p.denom - p.refresh) * e n
  let y := p.refresh * e n
  let b := (p.denom - p.refresh) * p.eps
  let re := p.refresh * p.eps
  let c := p.denom * p.vW
  have hLHS :
      p.denom * e n + (y + re + 1) = (p.denom * e n + 1) + (y + re) := by
    calc
      p.denom * e n + (y + re + 1)
        = p.denom * e n + (1 + (y + re)) := congrArg (p.denom * e n + ·) (Nat.add_comm (y + re) 1)
      _ = (p.denom * e n + 1) + (y + re) := (Nat.add_assoc (p.denom * e n) 1 (y + re)).symm
  have hRHS :
      p.denom * e n + (p.denom * p.eps + c) = (x + b + c) + (y + re) := by
    calc
      p.denom * e n + (p.denom * p.eps + c)
        = (x + y) + ((b + re) + c) := by rw [hIdEn, hIdEps]
      _ = x + (y + ((b + re) + c)) := Nat.add_assoc x y ((b + re) + c)
      _ = x + ((y + (b + re)) + c) := congrArg (x + ·) (Nat.add_assoc y (b + re) c).symm
      _ = x + (((y + b) + re) + c) := congrArg (fun t => x + (t + c)) (Nat.add_assoc y b re).symm
      _ = x + (((b + y) + re) + c) := congrArg (fun t => x + ((t + re) + c)) (Nat.add_comm y b)
      _ = x + ((b + (y + re)) + c) := congrArg (fun t => x + (t + c)) (Nat.add_assoc b y re)
      _ = x + (b + ((y + re) + c)) := congrArg (x + ·) (Nat.add_assoc b (y + re) c)
      _ = x + (b + (c + (y + re))) := congrArg (fun t => x + (b + t)) (Nat.add_comm (y + re) c)
      _ = x + ((b + c) + (y + re)) := congrArg (x + ·) (Nat.add_assoc b c (y + re)).symm
      _ = (x + (b + c)) + (y + re) := (Nat.add_assoc x (b + c) (y + re)).symm
      _ = (x + b + c) + (y + re) := congrArg (· + (y + re)) (Nat.add_assoc x b c).symm
  rw [hLHS, hRHS] at hStepAdd
  have hStrict : p.denom * e n + 1 ≤ x + b + c := Becoming.le_of_add_le_add_right _ hStepAdd
  have hMulStrict : p.denom * e n + 1 ≤ p.denom * e (n + 1) :=
    Nat.le_trans hStrict (hTight n)
  cases Nat.lt_or_ge (e n) (e (n + 1)) with
  | inl hlt => exact hlt
  | inr hge =>
    have hMulGe : p.denom * e (n + 1) ≤ p.denom * e n := Nat.mul_le_mul_left p.denom hge
    have hBad : p.denom * e n + 1 ≤ p.denom * e n := Nat.le_trans hMulStrict hMulGe
    exact False.elim (Nat.not_succ_le_self (p.denom * e n) hBad)

theorem either_breach_or_growth (p : TrackingParams) (e : Nat → Nat)
    (hSub : p.refresh * (p.delta + p.eps) < p.denom * (p.eps + p.vW))
    (hTight : TightDriftStep p e) :
    ∀ k : Nat, (∃ j : Nat, j ≤ k ∧ p.delta < e j) ∨ (e 0 + k ≤ e k)
  | 0 => Or.inr (Nat.le_refl (e 0))
  | k + 1 => by
    cases either_breach_or_growth p e hSub hTight k with
    | inl hBreach =>
      cases hBreach with
      | intro j hj => exact Or.inl ⟨j, Nat.le_trans hj.1 (Nat.le_succ k), hj.2⟩
    | inr hGrow =>
      cases Nat.lt_or_ge p.delta (e k) with
      | inl hLt => exact Or.inl ⟨k, Nat.le_succ k, hLt⟩
      | inr hLe =>
        have hStepInc : e k + 1 ≤ e (k + 1) :=
          subcritical_step_strict_increase p e hSub hTight hLe
        exact Or.inr (Nat.le_trans (Nat.add_le_add_right hGrow 1) hStepInc)

/-- **Subcritical breach (`subcritical_drift_breaches_cone`):**
whenever `R * (delta + eps) < D * (eps + vW)`, every trajectory realizing the worst-case drift
bound strictly breaches `delta` within at most `delta + 1` generations. -/
theorem subcritical_drift_breaches_cone (p : TrackingParams) (e : Nat → Nat)
    (hSub : p.refresh * (p.delta + p.eps) < p.denom * (p.eps + p.vW))
    (hTight : TightDriftStep p e) :
    ∃ n : Nat, n ≤ p.delta + 1 ∧ p.delta < e n := by
  cases either_breach_or_growth p e hSub hTight (p.delta + 1) with
  | inl hBreach => exact hBreach
  | inr hGrow =>
    have hGt : p.delta < e (p.delta + 1) :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self p.delta) (Nat.le_add_left (p.delta + 1) (e 0))) hGrow
    exact ⟨p.delta + 1, Nat.le_refl (p.delta + 1), hGt⟩

/-- **Static archive stagnation (`static_archive_stagnates_under_drift`):**
accumulating only stale `t = 0` data (`R_fresh = 0`) under world drift `vW ≥ 1` breaches every
finite viability radius `delta` by generation `delta + 1`. -/
theorem static_archive_stagnates_under_drift (D eps vW delta : Nat)
    (hD : 0 < D) (hvW : 1 ≤ vW) (e : Nat → Nat)
    (hTight : TightDriftStep ⟨D, 0, eps, vW, delta, hD, Nat.zero_le D⟩ e) :
    ∃ n : Nat, n ≤ delta + 1 ∧ delta < e n := by
  have hSub : 0 * (delta + eps) < D * (eps + vW) := by
    rw [Nat.zero_mul]
    have hSumPos : 0 < eps + vW := Nat.lt_of_lt_of_le hvW (Nat.le_add_left vW eps)
    exact Nat.mul_pos hD hSumPos
  exact subcritical_drift_breaches_cone ⟨D, 0, eps, vW, delta, hD, Nat.zero_le D⟩ e hSub hTight

/-- **Passive mixing unsolvable wall (`passive_mixing_unsolvable_wall`):**
when per-generation world drift exceeds the viability radius (`delta < vW`), no passive refresh
ratio `R ≤ D` can satisfy `MeetsCriticalBandwidth` — even `R = D` fails. -/
theorem passive_mixing_unsolvable_wall (p : TrackingParams) (hFast : p.delta < p.vW) :
    ¬ MeetsCriticalBandwidth p := by
  intro hCrit
  have hBound : p.refresh * (p.delta + p.eps) ≤ p.denom * (p.delta + p.eps) :=
    Nat.mul_le_mul_right (p.delta + p.eps) p.refresh_le
  have hNeed : p.denom * (p.eps + p.vW) ≤ p.denom * (p.delta + p.eps) :=
    Nat.le_trans hCrit hBound
  have hSum : p.eps + p.vW ≤ p.delta + p.eps := nat_le_of_mul_le_mul_left p.denom_pos hNeed
  have hSum2 : p.vW + p.eps ≤ p.delta + p.eps := by
    rw [Nat.add_comm] at hSum
    exact hSum
  have hvLe : p.vW ≤ p.delta := Becoming.le_of_add_le_add_right _ hSum2
  exact Nat.not_lt_of_ge hvLe hFast

/-! ## Non-Vacuous Critical Threshold Separation Witness (`D = 100, eps = 4, vW = 2, delta = 20`) -/

def critParams25 : TrackingParams :=
  { denom := 100
    refresh := 25
    eps := 4
    vW := 2
    delta := 20
    denom_pos := Nat.zero_lt_succ 99
    refresh_le := by decide }

def subcritParams20 : TrackingParams :=
  { denom := 100
    refresh := 20
    eps := 4
    vW := 2
    delta := 20
    denom_pos := Nat.zero_lt_succ 99
    refresh_le := by decide }

theorem crit25_meets_bandwidth : MeetsCriticalBandwidth critParams25 := by
  unfold MeetsCriticalBandwidth
  decide

theorem subcrit20_below_bandwidth :
    subcritParams20.refresh * (subcritParams20.delta + subcritParams20.eps) <
      subcritParams20.denom * (subcritParams20.eps + subcritParams20.vW) := by
  decide

def exactCrit25Error : Nat → Nat
  | 0 => 10
  | _ + 1 => 12

theorem exactCrit25_sublinear : SublinearDriftStep critParams25 exactCrit25Error := by
  intro n
  cases n with
  | zero => change 1200 ≤ 1250; decide
  | succ _ => change 1200 ≤ 1400; decide

theorem exactCrit25_stays_viable : ∀ n : Nat, exactCrit25Error n ≤ 20 :=
  tracking_cone_preserved critParams25 exactCrit25Error crit25_meets_bandwidth exactCrit25_sublinear
    (by decide)

def exactSubcrit20Error (n : Nat) : Nat := 10 + 4 * n

theorem exactSubcrit20_tight : TightDriftStep subcritParams20 exactSubcrit20Error := by
  intro n
  change 80 * (10 + 4 * n) + 80 * 4 + 100 * 2 ≤ 100 * (10 + 4 * (n + 1))
  have hL : 80 * (10 + 4 * n) + 80 * 4 + 100 * 2 = 1320 + 320 * n := by
    rw [Becoming.CoreHelpers.mul_add_nat 80 10 (4 * n)]
    have hAssoc : 80 * (4 * n) = (80 * 4) * n := by
      induction n with
      | zero => rfl
      | succ k ih =>
        change 80 * (4 * k + 4) = 320 * k + 320
        rw [Becoming.CoreHelpers.mul_add_nat 80 (4 * k) 4, ih]
    rw [hAssoc]
    calc
      (800 + 320 * n) + 320 + 200
        = 800 + (320 * n + 320) + 200 := by rw [Nat.add_assoc 800 (320 * n) 320]
      _ = 800 + (320 + 320 * n) + 200 := by rw [Nat.add_comm (320 * n) 320]
      _ = (800 + 320) + 320 * n + 200 := by rw [← Nat.add_assoc 800 320 (320 * n)]
      _ = 1120 + (320 * n + 200) := Nat.add_assoc 1120 (320 * n) 200
      _ = 1120 + (200 + 320 * n) := by rw [Nat.add_comm (320 * n) 200]
      _ = 1320 + 320 * n := (Nat.add_assoc 1120 200 (320 * n)).symm
  have hR : 100 * (10 + 4 * (n + 1)) = 1400 + 400 * n := by
    rw [Becoming.CoreHelpers.mul_add_nat 100 10 (4 * (n + 1))]
    have hAssoc : 100 * (4 * (n + 1)) = 400 * n + 400 := by
      clear hL
      induction n with
      | zero => rfl
      | succ k ih =>
        change 100 * (4 * (k + 1) + 4) = (400 * k + 400) + 400
        rw [Becoming.CoreHelpers.mul_add_nat 100 (4 * (k + 1)) 4, ih]
    rw [hAssoc]
    calc
      1000 + (400 * n + 400) = 1000 + (400 + 400 * n) := by rw [Nat.add_comm (400 * n) 400]
      _ = 1400 + 400 * n := (Nat.add_assoc 1000 400 (400 * n)).symm
  rw [hL, hR]
  have h1 : 1320 ≤ 1400 := by decide
  have h2 : 320 * n ≤ 400 * n := Nat.mul_le_mul_right n (by decide)
  exact Nat.le_trans (Nat.add_le_add_right h1 (320 * n)) (Nat.add_le_add_left h2 1400)

theorem subcrit20_breaches_within_bound : ∃ n : Nat, n ≤ 21 ∧ 20 < exactSubcrit20Error n :=
  subcritical_drift_breaches_cone subcritParams20 exactSubcrit20Error
    subcrit20_below_bandwidth exactSubcrit20_tight

end CorpusCoevolution.Threshold
