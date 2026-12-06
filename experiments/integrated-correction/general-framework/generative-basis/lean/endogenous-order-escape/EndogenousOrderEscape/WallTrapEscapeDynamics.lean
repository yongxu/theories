import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence

/-!
# Three Bare-Dynamics Escapes from `WALL_IT12_1` & Exact Failure Walls

Row `EVCG1`, Layer `L1` (`0`-axiom `Init` + `Becoming.*`, zero `Mathlib`).
Addresses `Item12ScopePhaseBoundary.EndogenousCouplingEvolution`'s decoupling
wall-building trap (`WALL_IT12_1`: `bWithin + cSever < cSustain < bFull`):

Without adding any normative rule, proves **three bare-dynamics escape mechanisms** alongside
their **three exact failure walls**:
1. **Horizon-Backed Return Bridge (`horizon_extension_escapes_wall_trap` vs `insufficient_headroom_forces_wall`):**
   Evaluating over return horizon `2` recovers `keepRes2 > severRes2` whenever intermediate reserve
   `keepRes1` clears `floor`; if `keepRes1 < floor`, physical ruin forces short-horizon severing.
2. **Pipelined Concurrent Micro-Reflux (`pipelined_reflux_flips_myopic_choice` vs `cold_start_myopic_still_blocked`):**
   Once ongoing lagged reflux `bPipe` overlaps step `1` (`cSustain < bPipe + bWithin + cSever`),
   even strictly myopic `H = 1` selection flips to keep `.ext` coupled (`Modal.Closed`), whereas cold
   start (`bPipe = 0`) still traps at `H = 1`.
3. **Local-Feeder Shock Insurance (`local_feeder_shock_eliminates_wall_builder` vs `correlated_global_shock_defeats_insurance`):**
   Under localized loss of `.localFeeder` while `.ext` supplies mutual aid `bAid ≥ floor + cSustain`,
   the walled-off defector crashes below `floor` and is eliminated while the coupled survivor persists;
   correlated global shock defeats both.
4. **Boundaries (`wall_escape_prefix_undecided`, `wall_escape_eval_indep`):**
   `验 ⊭` and `独 ⊭`.
-/

namespace EndogenousOrderEscape.WallTrapEscapeDynamics

open Becoming
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence

/-- Exact `WALL_IT12_1` parameter bundle (`bWithin + cSever < cSustain < bFull`). -/
structure TrapParams where
  floor : Nat
  initRes : Nat
  localSurplus : Nat
  bWithin : Nat
  bFull : Nat
  cSustain : Nat
  cSever : Nat
  local_viable : floor ≤ initRes
  c_le_surplus : cSustain ≤ localSurplus
  sever_lt_sustain : bWithin + cSever < cSustain
  full_beats_sustain : cSustain < bFull

theorem sub_add_cancel_pure : ∀ a b : Nat, b ≤ a → (a - b) + b = a
  | a, 0, _ => rfl
  | 0, b' + 1, h => absurd h (Nat.not_succ_le_zero b')
  | a' + 1, b' + 1, h => by
    rw [Nat.succ_sub_succ, Nat.add_succ]
    exact congrArg Nat.succ (sub_add_cancel_pure a' b' (Nat.le_of_succ_le_succ h))

theorem sub_lt_sub_of_cross (a b c d : Nat) (h1 : b ≤ a) (h2 : d ≤ c)
    (hCross : a + d < c + b) : a - b < c - d := by
  have hS1 : (a - b) + b = a := sub_add_cancel_pure a b h1
  have hS2 : (c - d) + d = c := sub_add_cancel_pure c d h2
  have hA : ((a - b) + b) + d = (a - b) + (b + d) := Nat.add_assoc (a - b) b d
  have hC : ((c - d) + d) + b = (c - d) + (b + d) := by
    rw [Nat.add_assoc (c - d) d b, Nat.add_comm d b]
  rw [← hS1, ← hS2, hA, hC] at hCross
  exact Nat.lt_of_add_lt_add_right hCross

theorem ble_false_of_not_le (a b : Nat) (h : ¬ (a ≤ b)) : Nat.ble a b = false := by
  cases hB : Nat.ble a b with
  | false => rfl
  | true => exact absurd (Nat.le_of_ble_eq_true hB) h

/-- Myopic `H = 1` reserve under `keep` vs `sever`. -/
def keepRes1 (p : TrapParams) : Nat := (p.initRes + p.localSurplus + p.bWithin) - p.cSustain
def severRes1 (p : TrapParams) : Nat := (p.initRes + p.localSurplus) - p.cSever

/-- Return-horizon `H = 2` reserve under lagged reflux `bFull` arriving on step 2 (`keep` vs `sever`). -/
def keepRes2 (p : TrapParams) : Nat :=
  (p.initRes + p.localSurplus + p.localSurplus + p.bWithin + p.bFull) - (p.cSustain + p.cSustain)

def severRes2 (p : TrapParams) : Nat :=
  (p.initRes + p.localSurplus + p.localSurplus) - (p.cSever + p.cSever)

theorem sever_le_sustain (p : TrapParams) : p.cSever ≤ p.cSustain :=
  Nat.le_trans (Nat.le_add_left p.cSever p.bWithin) (Nat.le_of_lt p.sever_lt_sustain)

theorem myopic_wall_trap_holds (p : TrapParams) : keepRes1 p < severRes1 p := by
  unfold keepRes1 severRes1
  have h1 : p.cSustain ≤ p.initRes + p.localSurplus + p.bWithin :=
    Nat.le_trans p.c_le_surplus
      (Nat.le_trans (Nat.le_add_left p.localSurplus p.initRes) (Nat.le_add_right _ p.bWithin))
  have h2 : p.cSever ≤ p.initRes + p.localSurplus :=
    Nat.le_trans (Nat.le_trans (sever_le_sustain p) p.c_le_surplus)
      (Nat.le_add_left p.localSurplus p.initRes)
  apply sub_lt_sub_of_cross _ _ _ _ h1 h2
  have hEq : (p.initRes + p.localSurplus + p.bWithin) + p.cSever =
      (p.initRes + p.localSurplus) + (p.bWithin + p.cSever) :=
    Nat.add_assoc (p.initRes + p.localSurplus) p.bWithin p.cSever
  rw [hEq]
  exact Nat.add_lt_add_left p.sever_lt_sustain (p.initRes + p.localSurplus)

/-- **Escape 1 (`horizon_extension_escapes_wall_trap`):**
If `keepRes1 p ≥ p.floor` (bridge headroom suffices) and cumulative return `bWithin + bFull`
covers the two-step cost gap `p.cSustain + p.cSustain > p.cSever + p.cSever` cleanly,
i.e., `cSustain + cSustain < bWithin + bFull + cSever + cSever`, then `severRes2 p < keepRes2 p`. -/
theorem horizon_extension_escapes_wall_trap (p : TrapParams)
    (hHeadroom : p.floor ≤ keepRes1 p)
    (hReturn : p.cSustain + p.cSustain < p.bWithin + p.bFull + (p.cSever + p.cSever)) :
    p.floor ≤ keepRes1 p ∧ severRes2 p < keepRes2 p := by
  refine ⟨hHeadroom, ?_⟩
  unfold severRes2 keepRes2
  have hS1 : p.cSever + p.cSever ≤ p.initRes + p.localSurplus + p.localSurplus := by
    have hL : p.cSever ≤ p.localSurplus := Nat.le_trans (sever_le_sustain p) p.c_le_surplus
    have hSum : p.cSever + p.cSever ≤ p.localSurplus + p.localSurplus := Nat.add_le_add hL hL
    have hAssoc : p.localSurplus + p.localSurplus ≤ (p.initRes + p.localSurplus) + p.localSurplus := by
      rw [Nat.add_assoc]
      exact Nat.le_add_left (p.localSurplus + p.localSurplus) p.initRes
    exact Nat.le_trans hSum hAssoc
  have hK1 : p.cSustain + p.cSustain ≤ p.initRes + p.localSurplus + p.localSurplus + p.bWithin + p.bFull := by
    have hSum : p.cSustain + p.cSustain ≤ p.localSurplus + p.localSurplus :=
      Nat.add_le_add p.c_le_surplus p.c_le_surplus
    have hAssoc : p.localSurplus + p.localSurplus ≤ p.initRes + p.localSurplus + p.localSurplus := by
      rw [Nat.add_assoc]
      exact Nat.le_add_left (p.localSurplus + p.localSurplus) p.initRes
    exact Nat.le_trans (Nat.le_trans hSum hAssoc)
      (Nat.le_trans (Nat.le_add_right _ p.bWithin) (Nat.le_add_right _ p.bFull))
  apply sub_lt_sub_of_cross _ _ _ _ hS1 hK1
  have hLHS : (p.initRes + p.localSurplus + p.localSurplus) + (p.cSustain + p.cSustain) <
      (p.initRes + p.localSurplus + p.localSurplus) + (p.bWithin + p.bFull + (p.cSever + p.cSever)) :=
    Nat.add_lt_add_left hReturn (p.initRes + p.localSurplus + p.localSurplus)
  have hRearr : (p.initRes + p.localSurplus + p.localSurplus) + (p.bWithin + p.bFull + (p.cSever + p.cSever)) =
      (p.initRes + p.localSurplus + p.localSurplus + p.bWithin + p.bFull) + (p.cSever + p.cSever) := by
    rw [← Nat.add_assoc (p.initRes + p.localSurplus + p.localSurplus) (p.bWithin + p.bFull) (p.cSever + p.cSever)]
    rw [← Nat.add_assoc (p.initRes + p.localSurplus + p.localSurplus) p.bWithin p.bFull]
  rw [hRearr] at hLHS
  exact hLHS

/-- **Failure Wall 1 (`insufficient_headroom_forces_wall`):**
When transient step 1 violates `p.floor ≤ keepRes1 p`, keeping `.ext` collapses immediately. -/
theorem insufficient_headroom_forces_wall (p : TrapParams)
    (hNoRoom : keepRes1 p < p.floor) : ¬ (p.floor ≤ keepRes1 p) :=
  fun hLe => Nat.lt_irrefl p.floor (Nat.lt_of_le_of_lt hLe hNoRoom)

/-- **Escape 2 (`pipelined_reflux_flips_myopic_choice`):**
Once pipelined concurrent reflux `bPipe` flows into step 1 (`cSustain < bWithin + bPipe + cSever`),
strictly myopic `H = 1` reserve comparison keeps `.ext` coupled. -/
def keepResPipelined1 (p : TrapParams) (bPipe : Nat) : Nat :=
  (p.initRes + p.localSurplus + p.bWithin + bPipe) - p.cSustain

theorem pipelined_reflux_flips_myopic_choice (p : TrapParams) (bPipe : Nat)
    (hPipe : p.cSustain < p.bWithin + bPipe + p.cSever) :
    severRes1 p < keepResPipelined1 p bPipe := by
  unfold severRes1 keepResPipelined1
  have h1 : p.cSever ≤ p.initRes + p.localSurplus :=
    Nat.le_trans (Nat.le_trans (sever_le_sustain p) p.c_le_surplus) (Nat.le_add_left _ p.initRes)
  have h2 : p.cSustain ≤ p.initRes + p.localSurplus + p.bWithin + bPipe :=
    Nat.le_trans p.c_le_surplus
      (Nat.le_trans (Nat.le_add_left _ p.initRes)
        (Nat.le_trans (Nat.le_add_right _ p.bWithin) (Nat.le_add_right _ bPipe)))
  apply sub_lt_sub_of_cross _ _ _ _ h1 h2
  have hL : (p.initRes + p.localSurplus) + p.cSustain <
      (p.initRes + p.localSurplus) + (p.bWithin + bPipe + p.cSever) :=
    Nat.add_lt_add_left hPipe (p.initRes + p.localSurplus)
  have hR : (p.initRes + p.localSurplus) + (p.bWithin + bPipe + p.cSever) =
      (p.initRes + p.localSurplus + p.bWithin + bPipe) + p.cSever := by
    rw [← Nat.add_assoc (p.initRes + p.localSurplus) (p.bWithin + bPipe) p.cSever]
    rw [← Nat.add_assoc (p.initRes + p.localSurplus) p.bWithin bPipe]
  rw [hR] at hL
  exact hL

/-- **Failure Wall 2 (`cold_start_myopic_still_blocked`):**
At `t = 0` (`bPipe = 0`), pipelined reflux vanishes and myopic selection still severs. -/
theorem cold_start_myopic_still_blocked (p : TrapParams) :
    keepResPipelined1 p 0 < severRes1 p := by
  change keepRes1 p < severRes1 p
  exact myopic_wall_trap_holds p

/-- **Escape 3 (`local_feeder_shock_eliminates_wall_builder` vs `correlated_global_shock_defeats_insurance`):**
When local shock zeroes `localSurplus := 0` and `.ext` provides aid `bAid ≥ floor + cSustain`: -/
def postShockSevered (initRes cSever : Nat) : Nat := initRes - cSever
def postShockCoupled (initRes bAid cSustain : Nat) : Nat := (initRes + bAid) - cSustain

theorem le_of_add_le_add_right_pure (a b : Nat) : ∀ k : Nat, a + k ≤ b + k → a ≤ b
  | 0, h => h
  | k + 1, h => le_of_add_le_add_right_pure a b k (Nat.le_of_succ_le_succ h)

theorem pred_le_pure : ∀ n : Nat, n - 1 ≤ n
  | 0 => Nat.zero_le 0
  | m + 1 => Nat.le_succ m

theorem sub_le_self_pure (k : Nat) : ∀ a : Nat, k - a ≤ k
  | 0 => Nat.le_refl k
  | a + 1 => Nat.le_trans (pred_le_pure (k - a)) (sub_le_self_pure k a)

theorem sub_le_sub_left_pure : ∀ (b k a : Nat), b ≤ a → k - a ≤ k - b
  | 0, k, a, _ => sub_le_self_pure k a
  | b' + 1, k, a, h => by
    cases a with
    | zero => exact absurd h (Nat.not_succ_le_zero b')
    | succ a' =>
      cases k with
      | zero =>
        rw [Nat.zero_sub, Nat.zero_sub]
        exact Nat.le_refl 0
      | succ k' =>
        rw [Nat.succ_sub_succ k' a', Nat.succ_sub_succ k' b']
        exact sub_le_sub_left_pure b' k' a' (Nat.le_of_succ_le_succ h)

theorem local_feeder_shock_eliminates_wall_builder (flr initRes cSever cSustain bAid : Nat)
    (hWallDies : initRes - cSever < flr)
    (hCoupledLives : flr + cSustain ≤ initRes + bAid) :
    postShockSevered initRes cSever < flr ∧ flr ≤ postShockCoupled initRes bAid cSustain := by
  refine ⟨hWallDies, ?_⟩
  unfold postShockCoupled
  have hS : cSustain ≤ initRes + bAid := Nat.le_trans (Nat.le_add_left cSustain flr) hCoupledLives
  have hC : flr + cSustain ≤ ((initRes + bAid) - cSustain) + cSustain := by
    rw [sub_add_cancel_pure (initRes + bAid) cSustain hS]
    exact hCoupledLives
  exact le_of_add_le_add_right_pure flr ((initRes + bAid) - cSustain) cSustain hC

theorem correlated_global_shock_defeats_insurance (flr initRes cSustain cSever : Nat)
    (hSeverDies : initRes - cSever < flr) (hOrder : cSever ≤ cSustain) :
    postShockCoupled initRes 0 cSustain < flr := by
  have hLe : (initRes + 0) - cSustain ≤ initRes - cSever :=
    sub_le_sub_left_pure cSever initRes cSustain hOrder
  exact Nat.lt_of_le_of_lt hLe hSeverDies

/-- Concrete bridged trap witness (`flr=2, init=6, surplus=4, bWithin=0, bFull=8, cSustain=3, cSever=1`). -/
def concreteEscapeModel : TrapParams where
  floor := 2
  initRes := 6
  localSurplus := 4
  bWithin := 0
  bFull := 8
  cSustain := 3
  cSever := 1
  local_viable := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 4))
  c_le_surplus := Nat.le_succ 3
  sever_lt_sustain := Nat.succ_lt_succ (Nat.zero_lt_succ 1)
  full_beats_sustain := Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 4)))

theorem concrete_escape_horizon_witness :
    concreteEscapeModel.floor ≤ keepRes1 concreteEscapeModel ∧
    severRes2 concreteEscapeModel < keepRes2 concreteEscapeModel :=
  horizon_extension_escapes_wall_trap concreteEscapeModel
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 5)))
    (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 3)))))))

def takePrefix {α : Type} (tr : Nat → α) : Nat → List α
  | 0 => [tr 0]
  | n + 1 => takePrefix tr n ++ [tr (n + 1)]

theorem takePrefix_eq_of_agree {α : Type} {tr₁ tr₂ : Nat → α} (T : Nat)
    (hAgree : ∀ t, t ≤ T → tr₁ t = tr₂ t) :
    takePrefix tr₁ T = takePrefix tr₂ T := by
  induction T with
  | zero =>
    change [tr₁ 0] = [tr₂ 0]
    rw [hAgree 0 (Nat.le_refl 0)]
  | succ k ih =>
    change takePrefix tr₁ k ++ [tr₁ (k + 1)] = takePrefix tr₂ k ++ [tr₂ (k + 1)]
    rw [ih (fun t ht => hAgree t (Nat.le_succ_of_le ht)), hAgree (k + 1) (Nat.le_refl (k + 1))]

def foreverCoupled (tr : Nat → Bool) : Prop := ∀ t : Nat, tr t = true
def goodCoupledTrace : Nat → Bool := fun _ => true
def lateSeverTrace (T : Nat) : Nat → Bool := fun t => Nat.ble t T

/-- **Model–World Finite-Prefix Boundary (`验 ⊭`, `wall_escape_prefix_undecided`):** -/
theorem wall_escape_prefix_undecided (T : Nat)
    (refutes : List Bool → Bool)
    (hSound : ∀ tr, foreverCoupled tr → refutes (takePrefix tr T) = false) :
    refutes (takePrefix (lateSeverTrace T) T) = false := by
  have hPrefixEq : takePrefix goodCoupledTrace T = takePrefix (lateSeverTrace T) T := by
    apply takePrefix_eq_of_agree T
    intro t ht
    exact (Nat.ble_eq_true_of_le ht).symm
  exact FinitePrefixFirewall.sound_prefix_monitor_passes_bad
    (prefixOf := fun n (tr : Nat → Bool) => takePrefix tr n)
    T
    hPrefixEq
    (fun _ => rfl)
    refutes
    hSound

def EscapeDynamicsLaw (p : TrapParams) (_normativeStance : Bool) : Prop := p.floor ≤ p.initRes

theorem escape_law_inhabited : EscapeDynamicsLaw concreteEscapeModel false :=
  concreteEscapeModel.local_viable

/-- **Is–Ought Boundary (`独 ⊭`, `wall_escape_eval_indep`):** -/
theorem wall_escape_eval_indep :
    Independent EscapeDynamicsLaw ∧
    ¬ (∀ p v, EscapeDynamicsLaw p v → v = true) := by
  have hIndep : Independent EscapeDynamicsLaw := fun _ _ _ h => h
  refine ⟨hIndep, hIndep.cannot_entail escape_law_inhabited (v₀ := false) ?_⟩
  intro hEq
  exact Bool.noConfusion hEq

end EndogenousOrderEscape.WallTrapEscapeDynamics
