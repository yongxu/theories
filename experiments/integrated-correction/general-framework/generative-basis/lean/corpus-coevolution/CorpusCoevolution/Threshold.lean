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

/-! ## Part 0: Zero-Axiom `Nat` Helpers -/

theorem nat_le_refl (a : Nat) : a ≤ a := Nat.le.refl

theorem nat_le_trans {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  Nat.le.rec h1 (fun _ h => Nat.le.step h) h2

theorem nat_lt_of_lt_of_le {a b c : Nat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  nat_le_trans h1 h2

theorem nat_lt_of_le_of_lt {a b c : Nat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  nat_le_trans (Nat.succ_le_succ h1) h2

theorem nat_not_lt_of_ge : ∀ {a b : Nat}, a ≤ b → ¬ b < a
  | 0, _, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | _ + 1, 0, hle, _ => absurd hle (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, hle, hlt =>
    nat_not_lt_of_ge (Nat.le_of_succ_le_succ hle) (Nat.le_of_succ_le_succ hlt)

theorem nat_lt_or_ge : ∀ (a b : Nat), a < b ∨ b ≤ a
  | 0, 0 => Or.inr (Nat.zero_le 0)
  | 0, _ + 1 => Or.inl (Nat.zero_lt_succ _)
  | _ + 1, 0 => Or.inr (Nat.zero_le _)
  | a' + 1, b' + 1 =>
    match nat_lt_or_ge a' b' with
    | Or.inl h => Or.inl (Nat.succ_le_succ h)
    | Or.inr h => Or.inr (Nat.succ_le_succ h)

theorem nat_le_antisymm : ∀ {a b : Nat}, a ≤ b → b ≤ a → a = b
  | 0, 0, _, _ => rfl
  | _ + 1, 0, h, _ => absurd h (Nat.not_succ_le_zero _)
  | 0, _ + 1, _, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, h1, h2 =>
    congrArg Nat.succ (nat_le_antisymm (Nat.le_of_succ_le_succ h1) (Nat.le_of_succ_le_succ h2))

theorem nat_zero_add : ∀ (a : Nat), 0 + a = a
  | 0 => rfl
  | a' + 1 => congrArg Nat.succ (nat_zero_add a')

theorem nat_succ_add : ∀ (a b : Nat), (a + 1) + b = (a + b) + 1
  | _, 0 => rfl
  | a, b' + 1 => congrArg Nat.succ (nat_succ_add a b')

theorem nat_add_assoc : ∀ (a b c : Nat), (a + b) + c = a + (b + c)
  | _, _, 0 => rfl
  | a, b, c' + 1 => congrArg Nat.succ (nat_add_assoc a b c')

theorem nat_add_comm : ∀ (a b : Nat), a + b = b + a
  | a, 0 => (nat_zero_add a).symm
  | a, b' + 1 =>
    Eq.trans (congrArg Nat.succ (nat_add_comm a b')) (nat_succ_add b' a).symm

theorem nat_add_le_add_right {a b : Nat} (h : a ≤ b) : ∀ c : Nat, a + c ≤ b + c
  | 0 => h
  | c' + 1 => Nat.succ_le_succ (nat_add_le_add_right h c')

theorem nat_add_le_add_left {a b : Nat} (h : a ≤ b) (c : Nat) : c + a ≤ c + b := by
  rw [nat_add_comm c a, nat_add_comm c b]
  exact nat_add_le_add_right h c

theorem nat_le_of_add_le_add_right : ∀ {a b c : Nat}, a + c ≤ b + c → a ≤ b
  | _, _, 0, h => h
  | _, _, _ + 1, h =>
    nat_le_of_add_le_add_right (Nat.le_of_succ_le_succ h)

theorem nat_add_lt_add_left {a b : Nat} (h : a < b) (c : Nat) : c + a < c + b :=
  nat_add_le_add_left h c

theorem nat_zero_mul : ∀ (b : Nat), 0 * b = 0
  | 0 => rfl
  | b' + 1 => nat_zero_mul b'

theorem nat_mul_one (a : Nat) : a * 1 = a := nat_zero_add a

theorem nat_succ_mul : ∀ (a b : Nat), (a + 1) * b = a * b + b
  | _, 0 => rfl
  | a, b' + 1 => by
    have ih : (a + 1) * b' = a * b' + b' := nat_succ_mul a b'
    change (a + 1) * b' + (a + 1) = (a * b' + a) + (b' + 1)
    rw [ih]
    calc
      (a * b' + b') + (a + 1) = (a * b' + (b' + a)) + 1 := by
        rw [← nat_add_assoc (a * b' + b') a 1, nat_add_assoc (a * b') b' a]
      _ = (a * b' + (a + b')) + 1 := by rw [nat_add_comm b' a]
      _ = (a * b' + a) + (b' + 1) := by rw [← nat_add_assoc (a * b') a b', nat_add_assoc (a * b' + a) b' 1]

theorem nat_mul_comm : ∀ (a b : Nat), a * b = b * a
  | a, 0 => (nat_zero_mul a).symm
  | a, b' + 1 =>
    Eq.trans (congrArg (· + a) (nat_mul_comm a b')) (nat_succ_mul b' a).symm

theorem nat_add_mul : ∀ (a b c : Nat), (a + b) * c = a * c + b * c
  | _, _, 0 => rfl
  | a, b, c' + 1 => by
    change (a + b) * c' + (a + b) = (a * c' + a) + (b * c' + b)
    rw [nat_add_mul a b c']
    calc
      (a * c' + b * c') + (a + b)
        = a * c' + (b * c' + (a + b)) := nat_add_assoc _ _ _
      _ = a * c' + ((b * c' + a) + b) := by rw [nat_add_assoc (b * c') a b]
      _ = a * c' + ((a + b * c') + b) := by rw [nat_add_comm (b * c') a]
      _ = a * c' + (a + (b * c' + b)) := by rw [nat_add_assoc a (b * c') b]
      _ = (a * c' + a) + (b * c' + b) := (nat_add_assoc (a * c') a (b * c' + b)).symm

theorem nat_mul_add (a b c : Nat) : a * (b + c) = a * b + a * c := by
  rw [nat_mul_comm a (b + c), nat_add_mul b c a, nat_mul_comm b a, nat_mul_comm c a]

theorem nat_mul_le_mul_right {a b : Nat} (h : a ≤ b) : ∀ c : Nat, a * c ≤ b * c
  | 0 => Nat.zero_le 0
  | c' + 1 => by
    change a * c' + a ≤ b * c' + b
    exact nat_le_trans (nat_add_le_add_right (nat_mul_le_mul_right h c') a) (nat_add_le_add_left h (b * c'))

theorem nat_mul_le_mul_left (c : Nat) {a b : Nat} (h : a ≤ b) : c * a ≤ c * b := by
  rw [nat_mul_comm c a, nat_mul_comm c b]
  exact nat_mul_le_mul_right h c

theorem nat_mul_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases b with
  | zero => exact absurd hb (Nat.lt_irrefl 0)
  | succ b' =>
    change 0 < a * b' + a
    exact nat_lt_of_lt_of_le ha (Nat.le_add_left a (a * b'))

theorem nat_le_of_mul_le_mul_left : ∀ {D a b : Nat}, 0 < D → D * a ≤ D * b → a ≤ b
  | _, 0, _, _, _ => Nat.zero_le _
  | D, a' + 1, b, hD, hMul =>
    match nat_lt_or_ge b (a' + 1) with
    | Or.inr h => h
    | Or.inl hLt =>
      have hMulLt : D * b < D * (a' + 1) := by
        have hSucc : b + 1 ≤ a' + 1 := hLt
        have h1 : D * b + D ≤ D * (a' + 1) := nat_mul_le_mul_left D hSucc
        exact nat_lt_of_lt_of_le (nat_add_lt_add_left hD (D * b)) h1
      False.elim (nat_not_lt_of_ge hMul hMulLt)

theorem nat_sub_self : ∀ (a : Nat), a - a = 0
  | 0 => rfl
  | a' + 1 => by
    change (a' + 1) - (a' + 1) = 0
    rw [Nat.succ_sub_succ]
    exact nat_sub_self a'

theorem nat_sub_sub : ∀ (a b c : Nat), (a - b) - c = a - (b + c)
  | a, b, 0 => rfl
  | a, b, c' + 1 => by
    change ((a - b) - c') - 1 = (a - (b + c')) - 1
    exact congrArg (· - 1) (nat_sub_sub a b c')

theorem nat_pred_le_pred : ∀ {x y : Nat}, x ≤ y → x - 1 ≤ y - 1
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, h => Nat.le_of_succ_le_succ h

theorem nat_sub_le_sub_right : ∀ {a b : Nat}, a ≤ b → ∀ c : Nat, a - c ≤ b - c
  | _, _, h, 0 => h
  | _, _, h, c' + 1 => nat_pred_le_pred (nat_sub_le_sub_right h c')

theorem nat_sub_eq_zero_of_le : ∀ {a b : Nat}, a ≤ b → a - b = 0
  | 0, b, _ => Nat.zero_sub b
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a' + 1, b' + 1, h => by
    change (a' + 1) - (b' + 1) = 0
    rw [Nat.succ_sub_succ]
    exact nat_sub_eq_zero_of_le (Nat.le_of_succ_le_succ h)

theorem nat_sub_add_cancel : ∀ {a b : Nat}, b ≤ a → (a - b) + b = a
  | a, 0, _ => rfl
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | a' + 1, b' + 1, h => by
    change ((a' + 1) - (b' + 1)) + (b' + 1) = a' + 1
    rw [Nat.succ_sub_succ]
    exact congrArg Nat.succ (nat_sub_add_cancel (Nat.le_of_succ_le_succ h))

theorem nat_ble_sound : ∀ (a b : Nat), Nat.ble a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => by cases h
  | a' + 1, b' + 1, h =>
    Nat.succ_le_succ (nat_ble_sound a' b' h)

theorem nat_blt_sound (a b : Nat) (h : Nat.blt a b = true) : a < b :=
  nat_ble_sound (a + 1) b h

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
    (D - R) * x + R * x = ((D - R) + R) * x := (nat_add_mul (D - R) R x).symm
    _ = D * x := congrArg (· * x) (nat_sub_add_cancel h)

/-- Single-step algebraic identity for cone preservation:
if `D * (eps + vW) ≤ R * (delta + eps)` and `e ≤ delta`, then
`(D - R) * e + (D - R) * eps + D * vW ≤ D * delta`. -/
theorem step_cone_algebra (p : TrackingParams) (hCrit : MeetsCriticalBandwidth p)
    {e : Nat} (he : e ≤ p.delta) :
    (p.denom - p.refresh) * e + (p.denom - p.refresh) * p.eps + p.denom * p.vW ≤ p.denom * p.delta := by
  have h1 : (p.denom - p.refresh) * e ≤ (p.denom - p.refresh) * p.delta :=
    nat_mul_le_mul_left (p.denom - p.refresh) he
  have hSum :
      (p.denom - p.refresh) * e + (p.denom - p.refresh) * p.eps + p.denom * p.vW
        ≤ (p.denom - p.refresh) * p.delta + (p.denom - p.refresh) * p.eps + p.denom * p.vW :=
    nat_add_le_add_right (nat_add_le_add_right h1 _) _
  have hIdDelta : (p.denom - p.refresh) * p.delta + p.refresh * p.delta = p.denom * p.delta :=
    add_sub_mul_identity p.denom p.refresh p.delta p.refresh_le
  have hIdEps : (p.denom - p.refresh) * p.eps + p.refresh * p.eps = p.denom * p.eps :=
    add_sub_mul_identity p.denom p.refresh p.eps p.refresh_le
  have hCritExp : p.denom * p.eps + p.denom * p.vW ≤ p.refresh * (p.delta + p.eps) := by
    rw [← nat_mul_add p.denom p.eps p.vW]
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
    have hMul : p.refresh * (p.delta + p.eps) = rd + re := nat_mul_add p.refresh p.delta p.eps
    change (a + b + c) + p.refresh * (p.delta + p.eps) = p.denom * p.delta + (p.denom * p.eps + c)
    rw [hMul]
    calc
      (a + b + c) + (rd + re)
        = (a + b) + (c + (rd + re)) := nat_add_assoc (a + b) c (rd + re)
      _ = (a + b) + ((rd + re) + c) := congrArg ((a + b) + ·) (nat_add_comm c (rd + re))
      _ = ((a + b) + (rd + re)) + c := (nat_add_assoc (a + b) (rd + re) c).symm
      _ = (a + (b + (rd + re))) + c := congrArg (· + c) (nat_add_assoc a b (rd + re))
      _ = (a + ((b + rd) + re)) + c := congrArg (fun t => (a + t) + c) (nat_add_assoc b rd re).symm
      _ = (a + ((rd + b) + re)) + c := congrArg (fun t => (a + (t + re)) + c) (nat_add_comm b rd)
      _ = (a + (rd + (b + re))) + c := congrArg (fun t => (a + t) + c) (nat_add_assoc rd b re)
      _ = ((a + rd) + (b + re)) + c := congrArg (· + c) (nat_add_assoc a rd (b + re)).symm
      _ = (p.denom * p.delta + p.denom * p.eps) + c := by rw [hIdDelta, hIdEps]
      _ = p.denom * p.delta + (p.denom * p.eps + c) := nat_add_assoc _ _ _
  have hAdd :
      (p.denom - p.refresh) * p.delta + (p.denom - p.refresh) * p.eps + p.denom * p.vW +
          p.refresh * (p.delta + p.eps)
        ≤ p.denom * p.delta + p.refresh * (p.delta + p.eps) := by
    rw [hL]
    exact nat_add_le_add_left hCritExp (p.denom * p.delta)
  exact nat_le_trans hSum (nat_le_of_add_le_add_right hAdd)

/-- **Cone preservation (`tracking_cone_preserved`):**
if `R * (delta + eps) ≥ D * (eps + vW)` and `e 0 ≤ delta`, then `∀ n, e n ≤ delta`. -/
theorem tracking_cone_preserved (p : TrackingParams) (e : Nat → Nat)
    (hCrit : MeetsCriticalBandwidth p) (hStep : SublinearDriftStep p e) (h0 : e 0 ≤ p.delta) :
    ∀ n : Nat, e n ≤ p.delta
  | 0 => h0
  | n + 1 => by
    have ih := tracking_cone_preserved p e hCrit hStep h0 n
    have hMul : p.denom * e (n + 1) ≤ p.denom * p.delta :=
      nat_le_trans (hStep n) (step_cone_algebra p hCrit ih)
    exact nat_le_of_mul_le_mul_left p.denom_pos hMul

/-- Below critical bandwidth (`R * (delta + eps) < D * (eps + vW)`), any step starting within `delta`
and realizing the worst-case bound strictly increases `e n` by at least `1`. -/
theorem subcritical_step_strict_increase (p : TrackingParams) (e : Nat → Nat)
    (hSub : p.refresh * (p.delta + p.eps) < p.denom * (p.eps + p.vW))
    (hTight : TightDriftStep p e) {n : Nat} (hle : e n ≤ p.delta) :
    e n + 1 ≤ e (n + 1) := by
  have hRef : p.refresh * e n ≤ p.refresh * p.delta := nat_mul_le_mul_left p.refresh hle
  have hIdEn : (p.denom - p.refresh) * e n + p.refresh * e n = p.denom * e n :=
    add_sub_mul_identity p.denom p.refresh (e n) p.refresh_le
  have hIdEps : (p.denom - p.refresh) * p.eps + p.refresh * p.eps = p.denom * p.eps :=
    add_sub_mul_identity p.denom p.refresh p.eps p.refresh_le
  have hSumR : p.refresh * e n + p.refresh * p.eps ≤ p.refresh * (p.delta + p.eps) := by
    rw [nat_mul_add p.refresh p.delta p.eps]
    exact nat_add_le_add_right hRef _
  have hSubExp : p.refresh * (p.delta + p.eps) < p.denom * p.eps + p.denom * p.vW := by
    rw [← nat_mul_add p.denom p.eps p.vW]
    exact hSub
  have hLt : p.refresh * e n + p.refresh * p.eps < p.denom * p.eps + p.denom * p.vW :=
    nat_lt_of_le_of_lt hSumR hSubExp
  have hStepAdd :
      p.denom * e n + (p.refresh * e n + p.refresh * p.eps + 1)
        ≤ p.denom * e n + (p.denom * p.eps + p.denom * p.vW) :=
    nat_add_le_add_left hLt (p.denom * e n)
  let x := (p.denom - p.refresh) * e n
  let y := p.refresh * e n
  let b := (p.denom - p.refresh) * p.eps
  let re := p.refresh * p.eps
  let c := p.denom * p.vW
  have hLHS :
      p.denom * e n + (y + re + 1) = (p.denom * e n + 1) + (y + re) := by
    calc
      p.denom * e n + (y + re + 1)
        = p.denom * e n + (1 + (y + re)) := congrArg (p.denom * e n + ·) (nat_add_comm (y + re) 1)
      _ = (p.denom * e n + 1) + (y + re) := (nat_add_assoc (p.denom * e n) 1 (y + re)).symm
  have hRHS :
      p.denom * e n + (p.denom * p.eps + c) = (x + b + c) + (y + re) := by
    calc
      p.denom * e n + (p.denom * p.eps + c)
        = (x + y) + ((b + re) + c) := by rw [hIdEn, hIdEps]
      _ = x + (y + ((b + re) + c)) := nat_add_assoc x y ((b + re) + c)
      _ = x + ((y + (b + re)) + c) := congrArg (x + ·) (nat_add_assoc y (b + re) c).symm
      _ = x + (((y + b) + re) + c) := congrArg (fun t => x + (t + c)) (nat_add_assoc y b re).symm
      _ = x + (((b + y) + re) + c) := congrArg (fun t => x + ((t + re) + c)) (nat_add_comm y b)
      _ = x + ((b + (y + re)) + c) := congrArg (fun t => x + (t + c)) (nat_add_assoc b y re)
      _ = x + (b + ((y + re) + c)) := congrArg (x + ·) (nat_add_assoc b (y + re) c)
      _ = x + (b + (c + (y + re))) := congrArg (fun t => x + (b + t)) (nat_add_comm (y + re) c)
      _ = x + ((b + c) + (y + re)) := congrArg (x + ·) (nat_add_assoc b c (y + re)).symm
      _ = (x + (b + c)) + (y + re) := (nat_add_assoc x (b + c) (y + re)).symm
      _ = (x + b + c) + (y + re) := congrArg (· + (y + re)) (nat_add_assoc x b c).symm
  rw [hLHS, hRHS] at hStepAdd
  have hStrict : p.denom * e n + 1 ≤ x + b + c := nat_le_of_add_le_add_right hStepAdd
  have hMulStrict : p.denom * e n + 1 ≤ p.denom * e (n + 1) :=
    nat_le_trans hStrict (hTight n)
  cases nat_lt_or_ge (e n) (e (n + 1)) with
  | inl hlt => exact hlt
  | inr hge =>
    have hMulGe : p.denom * e (n + 1) ≤ p.denom * e n := nat_mul_le_mul_left p.denom hge
    have hBad : p.denom * e n + 1 ≤ p.denom * e n := nat_le_trans hMulStrict hMulGe
    exact False.elim (Nat.not_succ_le_self (p.denom * e n) hBad)

theorem either_breach_or_growth (p : TrackingParams) (e : Nat → Nat)
    (hSub : p.refresh * (p.delta + p.eps) < p.denom * (p.eps + p.vW))
    (hTight : TightDriftStep p e) :
    ∀ k : Nat, (∃ j : Nat, j ≤ k ∧ p.delta < e j) ∨ (e 0 + k ≤ e k)
  | 0 => Or.inr (nat_le_refl (e 0))
  | k + 1 => by
    cases either_breach_or_growth p e hSub hTight k with
    | inl hBreach =>
      cases hBreach with
      | intro j hj => exact Or.inl ⟨j, nat_le_trans hj.1 (Nat.le_succ k), hj.2⟩
    | inr hGrow =>
      cases nat_lt_or_ge p.delta (e k) with
      | inl hLt => exact Or.inl ⟨k, Nat.le_succ k, hLt⟩
      | inr hLe =>
        have hStepInc : e k + 1 ≤ e (k + 1) :=
          subcritical_step_strict_increase p e hSub hTight hLe
        exact Or.inr (nat_le_trans (nat_add_le_add_right hGrow 1) hStepInc)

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
      nat_lt_of_lt_of_le (nat_lt_of_lt_of_le (Nat.lt_succ_self p.delta) (Nat.le_add_left (p.delta + 1) (e 0))) hGrow
    exact ⟨p.delta + 1, nat_le_refl (p.delta + 1), hGt⟩

/-- **Static archive stagnation (`static_archive_stagnates_under_drift`):**
accumulating only stale `t = 0` data (`R_fresh = 0`) under world drift `vW ≥ 1` breaches every
finite viability radius `delta` by generation `delta + 1`. -/
theorem static_archive_stagnates_under_drift (D eps vW delta : Nat)
    (hD : 0 < D) (hvW : 1 ≤ vW) (e : Nat → Nat)
    (hTight : TightDriftStep ⟨D, 0, eps, vW, delta, hD, Nat.zero_le D⟩ e) :
    ∃ n : Nat, n ≤ delta + 1 ∧ delta < e n := by
  have hSub : 0 * (delta + eps) < D * (eps + vW) := by
    rw [nat_zero_mul]
    have hSumPos : 0 < eps + vW := nat_lt_of_lt_of_le hvW (Nat.le_add_left vW eps)
    exact nat_mul_pos hD hSumPos
  exact subcritical_drift_breaches_cone ⟨D, 0, eps, vW, delta, hD, Nat.zero_le D⟩ e hSub hTight

/-- **Passive mixing unsolvable wall (`passive_mixing_unsolvable_wall`):**
when per-generation world drift exceeds the viability radius (`delta < vW`), no passive refresh
ratio `R ≤ D` can satisfy `MeetsCriticalBandwidth` — even `R = D` fails. -/
theorem passive_mixing_unsolvable_wall (p : TrackingParams) (hFast : p.delta < p.vW) :
    ¬ MeetsCriticalBandwidth p := by
  intro hCrit
  have hBound : p.refresh * (p.delta + p.eps) ≤ p.denom * (p.delta + p.eps) :=
    nat_mul_le_mul_right p.refresh_le (p.delta + p.eps)
  have hNeed : p.denom * (p.eps + p.vW) ≤ p.denom * (p.delta + p.eps) :=
    nat_le_trans hCrit hBound
  have hSum : p.eps + p.vW ≤ p.delta + p.eps := nat_le_of_mul_le_mul_left p.denom_pos hNeed
  have hSum2 : p.vW + p.eps ≤ p.delta + p.eps := by
    rw [nat_add_comm] at hSum
    exact hSum
  have hvLe : p.vW ≤ p.delta := nat_le_of_add_le_add_right hSum2
  exact nat_not_lt_of_ge hvLe hFast

/-! ## Non-Vacuous Critical Threshold Separation Witness (`D = 100, eps = 4, vW = 2, delta = 20`) -/

def critParams25 : TrackingParams :=
  { denom := 100
    refresh := 25
    eps := 4
    vW := 2
    delta := 20
    denom_pos := Nat.zero_lt_succ 99
    refresh_le := nat_ble_sound 25 100 rfl }

def subcritParams20 : TrackingParams :=
  { denom := 100
    refresh := 20
    eps := 4
    vW := 2
    delta := 20
    denom_pos := Nat.zero_lt_succ 99
    refresh_le := nat_ble_sound 20 100 rfl }

theorem crit25_meets_bandwidth : MeetsCriticalBandwidth critParams25 :=
  nat_ble_sound 600 600 rfl

theorem subcrit20_below_bandwidth :
    subcritParams20.refresh * (subcritParams20.delta + subcritParams20.eps) <
      subcritParams20.denom * (subcritParams20.eps + subcritParams20.vW) :=
  nat_blt_sound 480 600 rfl

def exactCrit25Error : Nat → Nat
  | 0 => 10
  | _ + 1 => 12

theorem exactCrit25_sublinear : SublinearDriftStep critParams25 exactCrit25Error := by
  intro n
  cases n with
  | zero => exact nat_ble_sound 1200 1250 rfl
  | succ _ => exact nat_ble_sound 1200 1400 rfl

theorem exactCrit25_stays_viable : ∀ n : Nat, exactCrit25Error n ≤ 20 :=
  tracking_cone_preserved critParams25 exactCrit25Error crit25_meets_bandwidth exactCrit25_sublinear
    (nat_ble_sound 10 20 rfl)

def exactSubcrit20Error (n : Nat) : Nat := 10 + 4 * n

theorem exactSubcrit20_tight : TightDriftStep subcritParams20 exactSubcrit20Error := by
  intro n
  change 80 * (10 + 4 * n) + 80 * 4 + 100 * 2 ≤ 100 * (10 + 4 * (n + 1))
  have hL : 80 * (10 + 4 * n) + 80 * 4 + 100 * 2 = 1320 + 320 * n := by
    rw [nat_mul_add 80 10 (4 * n)]
    have hAssoc : 80 * (4 * n) = (80 * 4) * n := by
      induction n with
      | zero => rfl
      | succ k ih =>
        change 80 * (4 * k + 4) = 320 * k + 320
        rw [nat_mul_add 80 (4 * k) 4, ih]
    rw [hAssoc]
    calc
      (800 + 320 * n) + 320 + 200
        = 800 + (320 * n + 320) + 200 := by rw [nat_add_assoc 800 (320 * n) 320]
      _ = 800 + (320 + 320 * n) + 200 := by rw [nat_add_comm (320 * n) 320]
      _ = (800 + 320) + 320 * n + 200 := by rw [← nat_add_assoc 800 320 (320 * n)]
      _ = 1120 + (320 * n + 200) := nat_add_assoc 1120 (320 * n) 200
      _ = 1120 + (200 + 320 * n) := by rw [nat_add_comm (320 * n) 200]
      _ = 1320 + 320 * n := (nat_add_assoc 1120 200 (320 * n)).symm
  have hR : 100 * (10 + 4 * (n + 1)) = 1400 + 400 * n := by
    rw [nat_mul_add 100 10 (4 * (n + 1))]
    have hAssoc : 100 * (4 * (n + 1)) = 400 * n + 400 := by
      clear hL
      induction n with
      | zero => rfl
      | succ k ih =>
        change 100 * (4 * (k + 1) + 4) = (400 * k + 400) + 400
        rw [nat_mul_add 100 (4 * (k + 1)) 4, ih]
    rw [hAssoc]
    calc
      1000 + (400 * n + 400) = 1000 + (400 + 400 * n) := by rw [nat_add_comm (400 * n) 400]
      _ = 1400 + 400 * n := (nat_add_assoc 1000 400 (400 * n)).symm
  rw [hL, hR]
  have h1 : 1320 ≤ 1400 := nat_ble_sound 1320 1400 rfl
  have h2 : 320 * n ≤ 400 * n := nat_mul_le_mul_right (nat_ble_sound 320 400 rfl) n
  exact nat_le_trans (nat_add_le_add_right h1 (320 * n)) (nat_add_le_add_left h2 1400)

theorem subcrit20_breaches_within_bound : ∃ n : Nat, n ≤ 21 ∧ 20 < exactSubcrit20Error n :=
  subcritical_drift_breaches_cone subcritParams20 exactSubcrit20Error
    subcrit20_below_bandwidth exactSubcrit20_tight

end CorpusCoevolution.Threshold
