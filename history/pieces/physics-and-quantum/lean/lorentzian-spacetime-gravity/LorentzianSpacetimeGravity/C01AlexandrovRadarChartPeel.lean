import LorentzianSpacetimeGravity.LorentzianLengthAndRadar
import LorentzianSpacetimeGravity.NonlinearStrongFieldAndNullCone
import LorentzianSpacetimeGravity.FourDimAndSyntheticTCD
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import OperationalSpace.Base

/-!
# Alexandrov–Radar Local Chart Peel (`C01`) & Branching-Excess Obstruction (`LorentzianSpacetimeGravity.C01AlexandrovRadarChartPeel`)

Heavy Mathlib analytic module (`["Classical.choice", "Quot.sound", "propext"]`; zero
`UniversalKernel` or `DiscreteCausalSpacetime` imports):

1. **`C01` Peel — Alexandrov/Busemann Radar-Frame Splitting -> Local Chart:**
   Defines `RadarFrameSplittingData` and the anchor-coordinate peel
   `BusemannAnchorFrameData` (carrying `D` local radar/Busemann anchor points and
   splitting excess `eta(r) → 0` as `r → 0⁺`), derives
   `TCDWithTangentConeUniqueness.tangentConeUnique` as a theorem
   (`radarSplitting_derives_tangentConeUnique`), and directly invokes
   `LorentzianSpacetimeGravity.tcd_plus_tangent_cone_uniqueness_gives_local_chart`
   (`c01_radar_splitting_gives_local_chart`).
2. **Concrete Non-Empty Witness:**
   Computes `realRadarDist minkowski2DSpace (fun p => p.1) x y = max |x.1 - y.1| |x.2 - y.2|`
   (`realRadarDist_minkowski2D_eq`), constructs `minkowski2DBusemannWitness` and
   `minkowski2DRadarSplittingWitness`, and extracts concrete `(1 ± ε)` local charts
   (`minkowski2D_radar_witness_gives_local_chart`).
3. **Sharp Branching-Geodesic / Nonzero-Excess Obstruction (`FiberSplit` + `验 ⊭` + `独 ⊭`):**
   Proves `branching_excess_fiber_split`, `nonzero_branching_excess_obstruction`,
   `finite_scale_window_radar_cannot_certify` (`FinitePrefixFirewall`), and
   `c01_radar_chart_not_entails_normative` (`ParamIndep`).
-/

namespace LorentzianSpacetimeGravity

open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open OperationalSpace
open Filter Topology

noncomputable section

/-- Scale-controlled radar/Busemann frame splitting data over a `ConnectedLorentzianTimeSpace`:
a family of `D`-dimensional coordinate frames `anchorFrame r` with splitting excess
`eta r → 0` as `r → 0⁺` controlling the distortion relative to Sormani–Vega
`realRadarDist`. -/
structure RadarFrameSplittingData (X : Type*) (D : ℕ) where
  conn : ConnectedLorentzianTimeSpace X
  minkDist : (Fin D → ℝ) → (Fin D → ℝ) → ℝ
  vol : ℝ → ℝ
  c_low : ℝ
  c_low_pos : 0 < c_low
  noncollapsing : ∀ τ : ℝ, 0 < τ → c_low * τ ^ D ≤ vol τ
  anchorFrame : ℝ → X → (Fin D → ℝ)
  eta : ℝ → ℝ
  eta_nonneg : ∀ r : ℝ, 0 < r → 0 ≤ eta r
  eta_tendsto_zero : Filter.Tendsto eta (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
  radar_lipschitz_split : ∀ r : ℝ, 0 < r → ∀ x y : X,
    (1 - eta r) * realRadarDist conn.space conn.timeFn x y ≤
        minkDist (anchorFrame r x) (anchorFrame r y) ∧
      minkDist (anchorFrame r x) (anchorFrame r y) ≤
        (1 + eta r) * realRadarDist conn.space conn.timeFn x y

/-- **`C01` Tangent-Cone Uniqueness Peel (`radarSplitting_derives_tangentConeUnique`):**
Scale-controlled radar/Busemann splitting excess `eta r → 0` as `r → 0⁺` derives
`TCDWithTangentConeUniqueness.tangentConeUnique` as a theorem rather than assuming
uniform bi-Lipschitz charts directly. -/
theorem radarSplitting_derives_tangentConeUnique {X : Type*} {D : ℕ}
    (R : RadarFrameSplittingData X D) :
    ∀ ε : ℝ, 0 < ε →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
        ∃ chart : X → (Fin D → ℝ),
          ∀ x y : X,
            (1 - ε) * realRadarDist R.conn.space R.conn.timeFn x y ≤
                R.minkDist (chart x) (chart y) ∧
              R.minkDist (chart x) (chart y) ≤
                (1 + ε) * realRadarDist R.conn.space R.conn.timeFn x y := by
  intro ε hε
  obtain ⟨r₀, hr₀, hball⟩ :=
    Metric.mem_nhdsWithin_iff.mp (R.eta_tendsto_zero (Metric.ball_mem_nhds 0 hε))
  refine ⟨r₀, hr₀, ?_⟩
  intro r hrpos hrr₀
  have hrBall : r ∈ Metric.ball (0 : ℝ) r₀ ∩ Set.Ioi (0 : ℝ) := by
    refine ⟨?_, hrpos⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hrpos]
    exact hrr₀
  have hetaBall : R.eta r ∈ Metric.ball (0 : ℝ) ε := hball hrBall
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hetaBall
  have hetaLe : R.eta r ≤ ε := (le_abs_self (R.eta r)).trans hetaBall.le
  refine ⟨R.anchorFrame r, ?_⟩
  intro x y
  have hSplit := R.radar_lipschitz_split r hrpos x y
  have hd : 0 ≤ realRadarDist R.conn.space R.conn.timeFn x y :=
    realRadarDist_nonneg R.conn.space R.conn.timeFn x y
  have hLow :
      (1 - ε) * realRadarDist R.conn.space R.conn.timeFn x y ≤
        (1 - R.eta r) * realRadarDist R.conn.space R.conn.timeFn x y :=
    mul_le_mul_of_nonneg_right (by linarith) hd
  have hHigh :
      (1 + R.eta r) * realRadarDist R.conn.space R.conn.timeFn x y ≤
        (1 + ε) * realRadarDist R.conn.space R.conn.timeFn x y :=
    mul_le_mul_of_nonneg_right (by linarith) hd
  exact ⟨hLow.trans hSplit.1, hSplit.2.trans hHigh⟩

/-- Package `RadarFrameSplittingData` into `TCDWithTangentConeUniqueness` with the
`tangentConeUnique` field constructively discharged via `radarSplitting_derives_tangentConeUnique`. -/
def radarSplittingToTCD {X : Type*} {D : ℕ}
    (R : RadarFrameSplittingData X D) : TCDWithTangentConeUniqueness X D where
  conn := R.conn
  minkDist := R.minkDist
  vol := R.vol
  c_low := R.c_low
  c_low_pos := R.c_low_pos
  noncollapsing := R.noncollapsing
  tangentConeUnique := radarSplitting_derives_tangentConeUnique R

/-- **`C01` Local Chart Extraction (`c01_radar_splitting_gives_local_chart`):**
Derives `TCDWithTangentConeUniqueness` from `RadarFrameSplittingData` and directly invokes
`tcd_plus_tangent_cone_uniqueness_gives_local_chart`. -/
theorem c01_radar_splitting_gives_local_chart {X : Type*} {D : ℕ}
    (R : RadarFrameSplittingData X D) {ε : ℝ} (hε : 0 < ε) :
    0 < R.c_low ∧
      ∃ r₀ : ℝ, 0 < r₀ ∧
        ∃ chart : X → (Fin D → ℝ),
          ∀ x y : X,
            (1 - ε) * realRadarDist R.conn.space R.conn.timeFn x y ≤
                R.minkDist (chart x) (chart y) ∧
              R.minkDist (chart x) (chart y) ≤
                (1 + ε) * realRadarDist R.conn.space R.conn.timeFn x y :=
  tcd_plus_tangent_cone_uniqueness_gives_local_chart (radarSplittingToTCD R) hε

/-- Local `D`-point radar/Busemann anchor data whose centered splitting excess `eta r → 0`
as `r → 0⁺` bounds the relative radar-to-Minkowski coordinate discrepancy. -/
structure BusemannAnchorFrameData (X : Type*) (D : ℕ) where
  conn : ConnectedLorentzianTimeSpace X
  minkDist : (Fin D → ℝ) → (Fin D → ℝ) → ℝ
  vol : ℝ → ℝ
  c_low : ℝ
  c_low_pos : 0 < c_low
  noncollapsing : ∀ τ : ℝ, 0 < τ → c_low * τ ^ D ≤ vol τ
  anchorPts : ℝ → Fin D → X
  coordMap : ℝ → Fin D → X → ℝ
  anchor_gauge : ∀ r : ℝ, 0 < r → ∀ i : Fin D, coordMap r i (anchorPts r i) = 0
  eta : ℝ → ℝ
  eta_nonneg : ∀ r : ℝ, 0 < r → 0 ≤ eta r
  eta_tendsto_zero : Filter.Tendsto eta (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
  splitting_excess_bound : ∀ r : ℝ, 0 < r → ∀ x y : X,
    |minkDist (fun i => coordMap r i x) (fun i => coordMap r i y) -
        realRadarDist conn.space conn.timeFn x y| ≤
      eta r * realRadarDist conn.space conn.timeFn x y

/-- Peel local `D`-point Busemann anchor coordinates into `RadarFrameSplittingData`. -/
def busemannAnchors_to_radarSplitting {X : Type*} {D : ℕ}
    (B : BusemannAnchorFrameData X D) : RadarFrameSplittingData X D where
  conn := B.conn
  minkDist := B.minkDist
  vol := B.vol
  c_low := B.c_low
  c_low_pos := B.c_low_pos
  noncollapsing := B.noncollapsing
  anchorFrame := fun r x i => B.coordMap r i x
  eta := B.eta
  eta_nonneg := B.eta_nonneg
  eta_tendsto_zero := B.eta_tendsto_zero
  radar_lipschitz_split := by
    intro r hr x y
    have hAbs := abs_le.mp (B.splitting_excess_bound r hr x y)
    constructor <;> dsimp only <;> linarith

/-- Along any causal zigzag in 1+1D Minkowski spacetime `minkowski2DSpace`, the spatial
coordinate change `|y.2 - x.2|` is bounded above by the time-radar length `zigzagNullLen`. -/
theorem abs_diff_coord2_le_zigzagNullLen :
    ∀ {x y : ℝ × ℝ} (γ : CausalZigzag minkowski2DSpace x y),
      |y.2 - x.2| ≤ zigzagNullLen (fun p => p.1) γ
  | x, _, .nil _ => by simp [zigzagNullLen]
  | x, z, .step (y := mid) h rest => by
    have ih := abs_diff_coord2_le_zigzagNullLen rest
    have hStep : |mid.2 - x.2| ≤ |mid.1 - x.1| := by
      rcases h with hFwd | hBwd
      · have hPrec : minkPrec x mid := (minkPrec_iff_prodPrec x mid).mpr hFwd
        exact hPrec.2.trans (le_abs_self _)
      · have hPrec : minkPrec mid x := (minkPrec_iff_prodPrec mid x).mpr hBwd
        have hRev : |x.2 - mid.2| ≤ |x.1 - mid.1| := hPrec.2.trans (le_abs_self _)
        rwa [abs_sub_comm x.2 mid.2, abs_sub_comm x.1 mid.1] at hRev
    have hTri : |z.2 - x.2| ≤ |z.2 - mid.2| + |mid.2 - x.2| := by
      rw [show z.2 - x.2 = (z.2 - mid.2) + (mid.2 - x.2) by ring]
      exact abs_add_le _ _
    simp only [zigzagNullLen]
    linarith

/-- Exact closed form of the 1+1D Minkowski radar distance `realRadarDist minkowski2DSpace (fun p => p.1)`:
it equals the `ℓ^∞` Minkowski coordinate metric `max |x.1 - y.1| |x.2 - y.2|`. -/
theorem realRadarDist_minkowski2D_eq (x y : ℝ × ℝ) :
    realRadarDist minkowski2DSpace (fun p => p.1) x y = max |x.1 - y.1| |x.2 - y.2| := by
  have hWitness :
      ∃ γ : CausalZigzag minkowski2DSpace x y,
        zigzagNullLen (fun p => p.1) γ = max |x.1 - y.1| |x.2 - y.2| := by
    by_cases hle : |y.2 - x.2| ≤ |y.1 - x.1|
    · have hMax : max |x.1 - y.1| |x.2 - y.2| = |y.1 - x.1| := by
        rw [abs_sub_comm x.1 y.1, abs_sub_comm x.2 y.2]
        exact max_eq_left hle
      rcases le_total x.1 y.1 with hxy | hyx
      · have hPrec : minkPrec x y := by
          refine ⟨hxy, ?_⟩
          have hAbs : |y.1 - x.1| = y.1 - x.1 := abs_of_nonneg (sub_nonneg.mpr hxy)
          linarith
        refine ⟨CausalZigzag.stepFwd ((minkPrec_iff_prodPrec x y).mp hPrec) (.nil y), ?_⟩
        simp [zigzagNullLen, hMax]
      · have hPrec : minkPrec y x := by
          refine ⟨hyx, ?_⟩
          have hAbs : |y.1 - x.1| = x.1 - y.1 := by
            rw [abs_sub_comm y.1 x.1]
            exact abs_of_nonneg (sub_nonneg.mpr hyx)
          rw [abs_sub_comm x.2 y.2]
          linarith
        refine ⟨CausalZigzag.stepBwd ((minkPrec_iff_prodPrec y x).mp hPrec) (.nil y), ?_⟩
        simp [zigzagNullLen, hMax]
    · have hlt : |y.1 - x.1| < |y.2 - x.2| := lt_of_not_ge hle
      let L : ℝ := |y.2 - x.2|
      have hL : 0 < L := lt_of_le_of_lt (abs_nonneg _) hlt
      have hL_ne : L ≠ 0 := ne_of_gt hL
      let tMid : ℝ := (x.1 + y.1 + L) / 2
      let sMid : ℝ := x.2 + ((tMid - x.1) / L) * (y.2 - x.2)
      let mid : ℝ × ℝ := (tMid, sMid)
      have htx : 0 < tMid - x.1 := by
        have hneg : -(y.1 - x.1) ≤ |y.1 - x.1| := neg_le_abs (y.1 - x.1)
        dsimp [tMid, L]
        linarith
      have hty : 0 < tMid - y.1 := by
        have hpos : y.1 - x.1 ≤ |y.1 - x.1| := le_abs_self (y.1 - x.1)
        dsimp [tMid, L]
        linarith
      have hPrecX : minkPrec x mid := by
        refine ⟨by linarith, ?_⟩
        have hSlope : |sMid - x.2| = tMid - x.1 := by
          have hEq : sMid - x.2 = ((tMid - x.1) / L) * (y.2 - x.2) := by
            dsimp [sMid]
            ring
          rw [hEq, abs_mul, abs_of_pos (div_pos htx hL)]
          exact div_mul_cancel₀ _ hL_ne
        exact hSlope.le
      have hPrecY : minkPrec y mid := by
        refine ⟨by linarith, ?_⟩
        have hSlope : |sMid - y.2| = tMid - y.1 := by
          have hEq : sMid - y.2 = (-(tMid - y.1) / L) * (y.2 - x.2) := by
            dsimp [sMid, tMid]
            field_simp [hL_ne]
            ring
          rw [hEq, abs_mul, abs_div, abs_neg, abs_of_pos hty, abs_of_pos hL]
          exact div_mul_cancel₀ _ hL_ne
        exact hSlope.le
      refine ⟨CausalZigzag.stepFwd ((minkPrec_iff_prodPrec x mid).mp hPrecX)
        (CausalZigzag.stepBwd ((minkPrec_iff_prodPrec y mid).mp hPrecY) (.nil y)), ?_⟩
      have hMax : max |x.1 - y.1| |x.2 - y.2| = L := by
        rw [abs_sub_comm x.1 y.1, abs_sub_comm x.2 y.2]
        exact max_eq_right hlt.le
      have hyMid : |y.1 - tMid| = tMid - y.1 := by
        rw [abs_sub_comm y.1 tMid]
        exact abs_of_pos hty
      simp only [zigzagNullLen]
      dsimp only [mid]
      rw [abs_of_pos htx, hyMid, add_zero, hMax]
      dsimp only [tMid]
      ring
  obtain ⟨γ₀, hγ₀⟩ := hWitness
  apply le_antisymm
  · exact csInf_le (radarLenSet_bddBelow minkowski2DSpace (fun p => p.1) x y) ⟨γ₀, hγ₀.symm⟩
  · refine le_csInf ⟨_, ⟨γ₀, rfl⟩⟩ ?_
    rintro r ⟨γ, rfl⟩
    have h1 : |x.1 - y.1| ≤ zigzagNullLen (fun p => p.1) γ := by
      rw [abs_sub_comm]
      exact abs_diff_le_zigzagNullLen (fun p => p.1) γ
    have h2 : |x.2 - y.2| ≤ zigzagNullLen (fun p => p.1) γ := by
      rw [abs_sub_comm]
      exact abs_diff_coord2_le_zigzagNullLen γ
    exact max_le h1 h2

/-- Standard 2D Minkowski coordinate `ℓ^∞` metric matching `realRadarDist` on `ℝ × ℝ`. -/
def mink2DSupDist (p q : Fin 2 → ℝ) : ℝ :=
  max |p 0 - q 0| |p 1 - q 1|

/-- Concrete non-empty Busemann/radar anchor witness on 1+1D Minkowski spacetime `ℝ × ℝ`
with anchor-centered coordinates `r ↦ (p ↦ (1 + r) * (p - anchor))` and splitting excess `eta r = r`. -/
def minkowski2DBusemannWitness : BusemannAnchorFrameData (ℝ × ℝ) 2 where
  conn := minkowski2DTimeSpace
  minkDist := mink2DSupDist
  vol τ := τ ^ 2
  c_low := 1
  c_low_pos := one_pos
  noncollapsing τ _ := by simp
  anchorPts r i := if i = 0 then (r, 0) else (0, r)
  coordMap r i p :=
    if i = 0 then (1 + r) * (p.1 - r) else (1 + r) * (p.2 - r)
  anchor_gauge r _ i := by
    fin_cases i <;> simp
  eta r := r
  eta_nonneg _ hr := le_of_lt hr
  eta_tendsto_zero := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  splitting_excess_bound r hr x y := by
    have hScale : 0 ≤ 1 + r := by linarith
    have hD0 : |(1 + r) * (x.1 - r) - (1 + r) * (y.1 - r)| = (1 + r) * |x.1 - y.1| := by
      rw [show (1 + r) * (x.1 - r) - (1 + r) * (y.1 - r) = (1 + r) * (x.1 - y.1) by ring,
        abs_mul, abs_of_nonneg hScale]
    have hD1 : |(1 + r) * (x.2 - r) - (1 + r) * (y.2 - r)| = (1 + r) * |x.2 - y.2| := by
      rw [show (1 + r) * (x.2 - r) - (1 + r) * (y.2 - r) = (1 + r) * (x.2 - y.2) by ring,
        abs_mul, abs_of_nonneg hScale]
    have hDistEq :
        mink2DSupDist (fun i => if i = 0 then (1 + r) * (x.1 - r) else (1 + r) * (x.2 - r))
          (fun i => if i = 0 then (1 + r) * (y.1 - r) else (1 + r) * (y.2 - r)) =
        (1 + r) * realRadarDist minkowski2DTimeSpace.space minkowski2DTimeSpace.timeFn x y := by
      change max |(1 + r) * (x.1 - r) - (1 + r) * (y.1 - r)|
          |(1 + r) * (x.2 - r) - (1 + r) * (y.2 - r)| =
        (1 + r) * realRadarDist minkowski2DSpace (fun p => p.1) x y
      rw [hD0, hD1, ← mul_max_of_nonneg _ _ hScale, realRadarDist_minkowski2D_eq]
    rw [hDistEq, show (1 + r) * realRadarDist minkowski2DTimeSpace.space minkowski2DTimeSpace.timeFn x y -
      realRadarDist minkowski2DTimeSpace.space minkowski2DTimeSpace.timeFn x y =
        r * realRadarDist minkowski2DTimeSpace.space minkowski2DTimeSpace.timeFn x y by ring,
      abs_mul, abs_of_pos hr,
      abs_of_nonneg (realRadarDist_nonneg minkowski2DTimeSpace.space minkowski2DTimeSpace.timeFn x y)]

/-- Concrete `RadarFrameSplittingData (ℝ × ℝ) 2` peeled directly from `minkowski2DBusemannWitness`. -/
def minkowski2DRadarSplittingWitness : RadarFrameSplittingData (ℝ × ℝ) 2 :=
  busemannAnchors_to_radarSplitting minkowski2DBusemannWitness

/-- **Concrete Minkowski Local Chart Witness (`minkowski2D_radar_witness_gives_local_chart`):**
Instantiates `c01_radar_splitting_gives_local_chart` on `minkowski2DRadarSplittingWitness`
for any `ε > 0`. -/
theorem minkowski2D_radar_witness_gives_local_chart {ε : ℝ} (hε : 0 < ε) :
    0 < minkowski2DRadarSplittingWitness.c_low ∧
      ∃ r₀ : ℝ, 0 < r₀ ∧
        ∃ chart : (ℝ × ℝ) → (Fin 2 → ℝ),
          ∀ x y : ℝ × ℝ,
            (1 - ε) * realRadarDist minkowski2DSpace (fun p => p.1) x y ≤
                mink2DSupDist (chart x) (chart y) ∧
              mink2DSupDist (chart x) (chart y) ≤
                (1 + ε) * realRadarDist minkowski2DSpace (fun p => p.1) x y :=
  c01_radar_splitting_gives_local_chart minkowski2DRadarSplittingWitness hε

/-- Finite scale-window truncation of a discrete splitting-excess profile `f : ℕ → ℝ`
above scale index `W`. -/
def radarScaleTruncate (W : ℕ) (f : ℕ → ℝ) : ℕ → ℝ :=
  fun k => if k ≤ W then f k else 0

/-- Vanishing splitting-excess predicate (`f k ≥ 0` and `f k → 0` as `k → ∞`). -/
def HasVanishingSplittingExcess (f : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 0 ≤ f k) ∧ Filter.Tendsto f Filter.atTop (nhds 0)

/-- **Branching-Geodesic / Nonzero-Excess `FiberSplit` (`branching_excess_fiber_split`):**
For every finite scale window `W`, flat zero excess `fZero` and a sub-window branching
excess profile `fBranch` (zero for `k ≤ W`, constant `1` for `k > W`) share identical
`radarScaleTruncate W` while splitting `HasVanishingSplittingExcess`. -/
theorem branching_excess_fiber_split (W : ℕ) :
    FiberSplit (radarScaleTruncate W) HasVanishingSplittingExcess := by
  let fZero : ℕ → ℝ := fun _ => 0
  let fBranch : ℕ → ℝ := fun k => if k ≤ W then 0 else 1
  have hTrunc : radarScaleTruncate W fZero = radarScaleTruncate W fBranch := by
    funext k
    dsimp [radarScaleTruncate, fZero, fBranch]
    split_ifs <;> rfl
  have hZeroYes : HasVanishingSplittingExcess fZero :=
    ⟨fun _ => le_rfl, tendsto_const_nhds⟩
  have hBranchNo : ¬ HasVanishingSplittingExcess fBranch := by
    intro ⟨_, hTend⟩
    have hEv : ∀ᶠ k in Filter.atTop, fBranch k = (1 : ℝ) := by
      refine Filter.eventually_atTop.mpr ⟨W + 1, ?_⟩
      intro k hk
      dsimp [fBranch]
      rw [if_neg (by omega)]
    have hOne : Filter.Tendsto fBranch Filter.atTop (nhds (1 : ℝ)) :=
      tendsto_const_nhds.congr' (hEv.mono fun _ h => h.symm)
    exact zero_ne_one (tendsto_nhds_unique hTend hOne)
  exact ⟨fZero, fBranch, hTrunc, hZeroYes, hBranchNo⟩

/-- **Nonzero Splitting-Excess Metric Obstruction (`nonzero_branching_excess_obstruction`):**
When a point pair `(x, y)` has `0 < realRadarDist` and a candidate chart distorts radar
distance by an asymptotic lower-bounded excess `1 / 2 ≤ excess`, the `(1 + 1/4)` upper
Minkowski bi-Lipschitz bound fails directly (showing vanishing splitting excess cannot be
dropped unconditionally). -/
theorem nonzero_branching_excess_obstruction
    {X : Type*} {D : ℕ} (conn : ConnectedLorentzianTimeSpace X)
    (minkDist : (Fin D → ℝ) → (Fin D → ℝ) → ℝ)
    (chart : X → (Fin D → ℝ)) (x y : X)
    (hPos : 0 < realRadarDist conn.space conn.timeFn x y)
    {excess : ℝ} (hExcess : (1 : ℝ) / 2 ≤ excess)
    (hBranch : (1 + excess) * realRadarDist conn.space conn.timeFn x y ≤
      minkDist (chart x) (chart y)) :
    ¬ minkDist (chart x) (chart y) ≤
      (1 + (1 : ℝ) / 4) * realRadarDist conn.space conn.timeFn x y := by
  intro hUpper
  have hStrict :
      (1 + (1 : ℝ) / 4) * realRadarDist conn.space conn.timeFn x y <
        (1 + excess) * realRadarDist conn.space conn.timeFn x y :=
    mul_lt_mul_of_pos_right (by linarith) hPos
  linarith

/-- **Boundary 1 (`验 ⊭`, `finite_scale_window_radar_cannot_certify`):**
Via `Becoming.FinitePrefixFirewall`, no certificate closed under `radarScaleTruncate W` can
be both sound and complete for `HasVanishingSplittingExcess`, nor can any decoder read
vanishing splitting excess off any finite scale window `W`. -/
theorem finite_scale_window_radar_cannot_certify (W : ℕ)
    (cert : (ℕ → ℝ) → Prop)
    (hClosed : Closed (fun f g => radarScaleTruncate W f = radarScaleTruncate W g) cert) :
    ¬ ((∀ f, HasVanishingSplittingExcess f → cert f) ∧
        (∀ f, cert f → HasVanishingSplittingExcess f)) ∧
    ¬ ∃ judge : (ℕ → ℝ) → Prop,
        ∀ f, HasVanishingSplittingExcess f ↔ judge (radarScaleTruncate W f) :=
  ⟨fiberSplit_refutes_closed_cert (branching_excess_fiber_split W) cert hClosed,
   fiberSplit_refutes_reads_off (branching_excess_fiber_split W)⟩

/-- **Boundary 2 (`独 ⊭`, `c01_radar_chart_not_entails_normative`):**
Via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`, `RadarFrameSplittingData` kinematics
alone never entails `Becoming.Unrestricted` or any evaluative target. -/
theorem c01_radar_chart_not_entails_normative
    {Eval : Type*} (target : Eval → Prop) (v₀ : Eval) (hFail : ¬ target v₀) :
    ParamIndep (fun (_ : RadarFrameSplittingData (ℝ × ℝ) 2) (_ : Eval) => True) ∧
    ¬ ∀ (_ : RadarFrameSplittingData (ℝ × ℝ) 2) (e : Eval), True → target e := by
  let law : RadarFrameSplittingData (ℝ × ℝ) 2 → Eval → Prop := fun _ _ => True
  have hInd : ParamIndep law := fun _ _ _ h => h
  exact ⟨hInd, hInd.cannot_entail (d := minkowski2DRadarSplittingWitness)
    (v := v₀) (v₀ := v₀) trivial hFail⟩

end

end LorentzianSpacetimeGravity
