import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Dissipation.Deadlines
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Handoff
import Dao.Core.Kernel.Guarantee
import Dao.Core.Kernel.Boundaries
import Dao.Core.Dissipation.QuasiMetric
import Dao.Alignment.Theory.CoAlignment
import Dao.Alignment.Theory.MultiAgentCoSelection

set_option genInjectivity false
set_option autoImplicit false
set_option backward.match.sparseCases false

/-!
# Conditional generational followability under regime shifts

**Main theorem.** `followableHarmonyPreservesHandoffViability`: Under the followability conditions, generational handoffs preserve viability across admissible regime shifts.

Constructive (`set_option genInjectivity false`, zero `Mathlib`,
zero `Classical`, no `sorry`, zero `.injEq` exemption) formalization of
conditional generational followability (`Q15`,
`docs/design/operator-fiber-full-picture/03-harmony-music-and-living-practice.md`,
`Dao.Core.Kernel.Handoff`) across generational handoffs `G₀ → G₁ → ... → G_k` and regime shifts,
together with counter-regimes where `FollowableHarmony` loses and the
`独 ⊭` normative boundary.

## Architecture & Anti-过家家 Discipline

At each handoff `G_k → G_{k+1}`, the successor has the public artifact exported by `G_k`
plus current public observations, with no access to `G_k`'s private `privKey`. Revision
reads the premise fiber **after** the shift. The old artifact alone need not reveal the new
mode. Whether the system can afford to revise and replenish is a separate question.

1. **Part I — Public Handoff Artifact, Followability (`F1–F5`) & Comma-Sharing Arithmetic:**
   - Exact arithmetic `F5` Comma-Sharing theorems (`minimaxDiscrepancyLowerBound`,
     `wolfFifthConcentrationBreachesCap`, `balancedCommaPreservesCap`).
   - Models `RigidDogma` (fixed prescription, zero revision port, zero slack tax),
     `OpaqueSuccess` (`G₀` uses private state `privKey`, exports compressed surface output only),
     and `FollowableHarmony` (exposes premise fiber `F1`, bounded-lag revision port `F2`,
     open slack `slack ≥ lagCost + revCost` `F4`, and fair discrepancy sharing `F5`).
2. **Part II — Three-Way Generational Handoff Separation:**
   - `rigidDogmaCollapsesAfterShift`: if `0 < floor` and `offPeakYield < upkeepCost`, the reserve
     falls below the floor after the shift and stays there.
   - `opaqueSuccessFailsHandoffCoverage`: violates `Dao.Core.Kernel.Handoff.Covers` (and
     `Handoff.handoffIff` / `Handoff.sensorSeparation`), triggers `Observation.Response.conflict`
     and `FiniteLog.splitPassesBad` / `FiniteLog.splitRefutesExactCert`.
   - `harmonyArtifactCoversMode`: the current public artifact determines the current mode,
     because it contains it (`premiseFiber`).
     `harmonyArtifactHidesRevision` exhibits two successive states with the same report
     and disjoint sets of enabled actions.
   - `harmonyOpenFuture`: the invariant, revision port and operating surplus yield safety
     and a recovery path from every reachable state.
   - `harmonyTraceForShifts`: each prescribed finite sequence of budgeted shifts occurs in
     order on a legal trace ending ready for another handoff.
3. **Part III — Honest Counter-Regimes Where `FollowableHarmony` Loses (scope limit):**
   - `followableTaxLosesStationaryRace`: in a stationary regime without shift/handoff,
     `RigidDogma` and `OpaqueSuccess` strictly dominate `FollowableHarmony` by cumulative
     `tax * t`.
   - `followableDefeatedByExcessShock`: when `shock > slack`, `FollowableHarmony` exits
     `ViabilityKernel`.
   - `followableDefeatedByEmergencyMobilizationGap`: when `lagCost + revCost > deadline`,
     pre-committed `CentralCommand` survives while decentralized listening breaches `floor`
     via `Dao.Core.Dissipation.Deadlines.lateMarginBreach`.
4. **Part IV — `独 ⊭` Normative Boundary:**
   - `followabilityDoesNotEntailWillingness`: instantiates
     `Dao.Core.Kernel.Boundaries.ParamIndep.notEntails` / `ParamIndep.cannotEntail` — dynamical proof
     of minimax comma sharing and generational openness does not entail choosing to follow or
     share the comma rather than offloading the wolf-fifth onto a weak party.
-/

namespace Dao.Alignment.Theory.GenerationalHandoff

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Dissipation.Deadlines
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Handoff
open Dao.Core.Kernel.Guarantee
open Dao.Core.Kernel.Boundaries
open Dao.Core.Dissipation.QuasiMetric
open Dao.Alignment.Theory.CoAlignment
open Dao.Alignment.Theory.MultiAgentCoSelection

/-! ## Part I: `F5` Comma-Sharing Arithmetic & Public Handoff Artifact Model -/

/-- Sum of discrepancy allocations across `N` voices `e : Fin N → Nat`. -/
def voiceSum : (N : Nat) → (Fin N → Nat) → Nat
  | 0, _ => 0
  | n + 1, e => e ⟨0, Nat.zero_lt_succ n⟩ + voiceSum n (fun i => e i.succ)

/-- Maximum discrepancy load borne by any single voice among `N` voices. -/
def voiceMax : (N : Nat) → (Fin N → Nat) → Nat
  | 0, _ => 0
  | n + 1, e => natMax (e ⟨0, Nat.zero_lt_succ n⟩) (voiceMax n (fun i => e i.succ))

theorem voiceLeMax : ∀ (N : Nat) (e : Fin N → Nat) (i : Fin N), e i ≤ voiceMax N e
  | 0, _, i => Fin.elim0 i
  | n + 1, e, ⟨0, _⟩ => leNatMaxLeft (e ⟨0, Nat.zero_lt_succ n⟩) _
  | n + 1, e, ⟨k + 1, hlt⟩ =>
    Nat.le_trans
      (voiceLeMax n (fun j => e j.succ) ⟨k, Nat.lt_of_succ_lt_succ hlt⟩)
      (leNatMaxRight (e ⟨0, Nat.zero_lt_succ n⟩) _)

theorem voiceMaxLeIff :
    ∀ (N : Nat) (e : Fin N → Nat) (c : Nat), voiceMax N e ≤ c ↔ ∀ i : Fin N, e i ≤ c
  | 0, _, _ => ⟨fun _ i => Fin.elim0 i, fun _ => Nat.zero_le _⟩
  | n + 1, e, c =>
    ⟨fun hMax i => Nat.le_trans (voiceLeMax (n + 1) e i) hMax,
     fun hAll =>
       natMaxLe (hAll ⟨0, Nat.zero_lt_succ n⟩)
         ((voiceMaxLeIff n (fun j => e j.succ) c).mpr fun j => hAll j.succ)⟩

theorem voiceSumLeMulMax :
    ∀ (N : Nat) (e : Fin N → Nat), voiceSum N e ≤ N * voiceMax N e
  | 0, _ => Nat.le_refl 0
  | n + 1, e => by
    have hHead : e ⟨0, Nat.zero_lt_succ n⟩ ≤ voiceMax (n + 1) e :=
      leNatMaxLeft (e ⟨0, Nat.zero_lt_succ n⟩) _
    have hTailMax : voiceMax n (fun j => e j.succ) ≤ voiceMax (n + 1) e :=
      leNatMaxRight (e ⟨0, Nat.zero_lt_succ n⟩) _
    have hTail : voiceSum n (fun j => e j.succ) ≤ n * voiceMax (n + 1) e :=
      Nat.le_trans (voiceSumLeMulMax n (fun j => e j.succ)) (Nat.mul_le_mul_left n hTailMax)
    have hSum : e ⟨0, Nat.zero_lt_succ n⟩ + voiceSum n (fun j => e j.succ) ≤
        voiceMax (n + 1) e + n * voiceMax (n + 1) e :=
      Nat.add_le_add hHead hTail
    have hMul : voiceMax (n + 1) e + n * voiceMax (n + 1) e = (n + 1) * voiceMax (n + 1) e :=
      (Nat.add_comm (n * voiceMax (n + 1) e) (voiceMax (n + 1) e)).symm.trans
        (Nat.succ_mul n (voiceMax (n + 1) e)).symm
    exact Nat.le_trans hSum (Nat.le_of_eq hMul)

private theorem addSubOneEqAddSub {a b : Nat} (hb : 1 ≤ b) :
    a + b - 1 = a + (b - 1) := by
  have hB : (b - 1) + 1 = b := subAddCancel hb
  calc
    a + b - 1 = a + ((b - 1) + 1) - 1 := by rw [hB]
    _ = (a + (b - 1) + 1) - 1 := by rw [← Nat.add_assoc]
    _ = a + (b - 1) := addSubCancel (a + (b - 1)) 1

/-- **F5 Minimax Comma Lower Bound (`minimaxDiscrepancyLowerBound`, `0` axioms):**
for any `N ≥ 2` voices sharing irreducible discrepancy `H > 0` with `voiceSum N e = H`,
the worst-off voice bears load at least `⌈H / N⌉ = (H + N - 1) / N` (and `0 < voiceMax N e`). -/
theorem minimaxDiscrepancyLowerBound (N H : Nat) (hN : 2 ≤ N) (hH : 0 < H)
    (e : Fin N → Nat) (hSum : voiceSum N e = H) :
    (H + N - 1) / N ≤ voiceMax N e ∧ 0 < voiceMax N e := by
  have hOneN : 1 ≤ N := Nat.le_trans (Nat.le_succ 1) hN
  have hPosN : 0 < N := hOneN
  have hBound : H ≤ N * voiceMax N e := hSum ▸ voiceSumLeMulMax N e
  have hPosMax : 0 < voiceMax N e := by
    cases hM : voiceMax N e with
    | zero =>
      rw [hM, Nat.mul_zero] at hBound
      exact absurd (Nat.lt_of_lt_of_le hH hBound) (Nat.lt_irrefl 0)
    | succ k => exact Nat.succ_pos k
  have hRemLt : N - 1 < N := by
    have hEq : (N - 1) + 1 = N := subAddCancel hOneN
    exact hEq ▸ Nat.lt_succ_self (N - 1)
  have hNumLe : H + (N - 1) ≤ voiceMax N e * N + (N - 1) := by
    rw [Nat.mul_comm (voiceMax N e) N]
    exact Nat.add_le_add_right hBound (N - 1)
  have hDivLe : (H + (N - 1)) / N ≤ (voiceMax N e * N + (N - 1)) / N :=
    divMonoNat hNumLe N
  rw [divMulAddRem hPosN hRemLt (voiceMax N e)] at hDivLe
  rw [addSubOneEqAddSub hOneN]
  exact ⟨hDivLe, hPosMax⟩

/-- Wolf-fifth concentration: offload the entire discrepancy `H` onto `victim`. -/
def wolfFifthAlloc (N H : Nat) (victim : Fin N) : Fin N → Nat :=
  fun i => cond (Nat.beq i.val victim.val) H 0

private theorem voiceSumZero : ∀ (N : Nat) (f : Fin N → Nat), (∀ i, f i = 0) → voiceSum N f = 0
  | 0, _, _ => rfl
  | n + 1, f, hz => by
    change f ⟨0, Nat.zero_lt_succ n⟩ + voiceSum n (fun j => f j.succ) = 0
    rw [hz ⟨0, Nat.zero_lt_succ n⟩, voiceSumZero n (fun j => f j.succ) (fun j => hz j.succ)]

private theorem voiceSumCongr :
    ∀ (N : Nat) (f g : Fin N → Nat), (∀ i, f i = g i) → voiceSum N f = voiceSum N g
  | 0, _, _, _ => rfl
  | n + 1, f, g, hfg => by
    change f ⟨0, Nat.zero_lt_succ n⟩ + voiceSum n (fun j => f j.succ) =
      g ⟨0, Nat.zero_lt_succ n⟩ + voiceSum n (fun j => g j.succ)
    rw [hfg ⟨0, Nat.zero_lt_succ n⟩, voiceSumCongr n (fun j => f j.succ) (fun j => g j.succ)
      (fun j => hfg j.succ)]

theorem wolfFifthSum : ∀ (N H : Nat) (victim : Fin N),
    voiceSum N (wolfFifthAlloc N H victim) = H
  | 0, _, victim => Fin.elim0 victim
  | n + 1, H, ⟨0, _⟩ => by
    change cond (Nat.beq 0 0) H 0 +
      voiceSum n (fun j => cond (Nat.beq (j.val + 1) 0) H 0) = H
    have hBeq0 : Nat.beq 0 0 = true := rfl
    rw [hBeq0]
    have hTail : voiceSum n (fun j => cond (Nat.beq (j.val + 1) 0) H 0) = 0 :=
      voiceSumZero n _ fun j => rfl
    rw [hTail]
    rfl
  | n + 1, H, ⟨k + 1, hv⟩ => by
    change cond (Nat.beq 0 (k + 1)) H 0 +
      voiceSum n (fun j => cond (Nat.beq (j.val + 1) (k + 1)) H 0) = H
    have hBeq0 : Nat.beq 0 (k + 1) = false := rfl
    rw [hBeq0]
    have hTailEq : voiceSum n (fun j => cond (Nat.beq (j.val + 1) (k + 1)) H 0) =
        voiceSum n (wolfFifthAlloc n H ⟨k, Nat.lt_of_succ_lt_succ hv⟩) :=
      voiceSumCongr n _ _ fun j => rfl
    rw [hTailEq, wolfFifthSum n H ⟨k, Nat.lt_of_succ_lt_succ hv⟩]
    exact Nat.zero_add H

theorem wolfFifthMax (N H : Nat) (victim : Fin N) :
    voiceMax N (wolfFifthAlloc N H victim) = H := by
  apply Nat.le_antisymm
  · exact (voiceMaxLeIff N (wolfFifthAlloc N H victim) H).mpr fun i => by
      dsimp only [wolfFifthAlloc]
      cases Nat.beq i.val victim.val with
      | true => exact Nat.le_refl H
      | false => exact Nat.zero_le H
  · have hAt : wolfFifthAlloc N H victim victim = H := by
      dsimp only [wolfFifthAlloc]
      rw [beqSelf victim.val]
      rfl
    exact Nat.le_trans (Nat.le_of_eq hAt.symm)
      (voiceLeMax N (wolfFifthAlloc N H victim) victim)

/-- **F5 Wolf-Fifth Breach (`wolfFifthConcentrationBreachesCap`, `0` axioms):**
concentrating `H` onto one victim voice sums to `H`, sets `voiceMax = H`, and breaches any cap
`cap < H`. More generally, any allocation placing `H ≤ e victim` breaches `cap < H`. -/
theorem wolfFifthConcentrationBreachesCap (N H cap : Nat) (_hN : 2 ≤ N)
    (victim : Fin N) (hCap : cap < H) :
    voiceSum N (wolfFifthAlloc N H victim) = H ∧
    voiceMax N (wolfFifthAlloc N H victim) = H ∧
    cap < wolfFifthAlloc N H victim victim ∧
    cap < voiceMax N (wolfFifthAlloc N H victim) ∧
    (∀ e : Fin N → Nat, H ≤ e victim → cap < e victim ∧ cap < voiceMax N e) := by
  have hAt : wolfFifthAlloc N H victim victim = H := by
    dsimp only [wolfFifthAlloc]
    rw [beqSelf victim.val]
    rfl
  refine ⟨wolfFifthSum N H victim, wolfFifthMax N H victim, ?_, ?_, ?_⟩
  · rw [hAt]; exact hCap
  · rw [wolfFifthMax]; exact hCap
  · intro e he
    have hV : cap < e victim := Nat.lt_of_lt_of_le hCap he
    exact ⟨hV, Nat.lt_of_lt_of_le hV (voiceLeMax N e victim)⟩

/-- Constructive `F5` fair comma-sharing allocation: distributes `H` across `N` voices within
`1` unit of `H / N`, achieving `⌈H / N⌉ = (H + N - 1) / N`. -/
def balancedAlloc (N H : Nat) : Fin N → Nat :=
  fun i => H / N + cond (Nat.blt i.val (H % N)) 1 0

private theorem voiceSumAdd :
    ∀ (N : Nat) (f g : Fin N → Nat),
      voiceSum N (fun i => f i + g i) = voiceSum N f + voiceSum N g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    change (f ⟨0, Nat.zero_lt_succ n⟩ + g ⟨0, Nat.zero_lt_succ n⟩) +
        voiceSum n (fun j => f j.succ + g j.succ) =
      (f ⟨0, Nat.zero_lt_succ n⟩ + voiceSum n (fun j => f j.succ)) +
        (g ⟨0, Nat.zero_lt_succ n⟩ + voiceSum n (fun j => g j.succ))
    rw [voiceSumAdd n (fun j => f j.succ) (fun j => g j.succ)]
    exact Nat.add_add_add_comm _ _ _ _

private theorem voiceSumConst :
    ∀ (N c : Nat), voiceSum N (fun _ => c) = N * c
  | 0, c => (Nat.zero_mul c).symm
  | n + 1, c => by
    change c + voiceSum n (fun _ => c) = (n + 1) * c
    rw [voiceSumConst n c, Nat.succ_mul, Nat.add_comm]

private theorem voiceSumPrefixOnes :
    ∀ (N r : Nat), r ≤ N → voiceSum N (fun i => cond (Nat.blt i.val r) 1 0) = r
  | 0, 0, _ => rfl
  | 0, _ + 1, hr => absurd hr (Nat.not_succ_le_zero _)
  | n + 1, 0, _ => by
    have hZero : voiceSum (n + 1) (fun i => cond (Nat.blt i.val 0) 1 0) = 0 :=
      voiceSumZero (n + 1) _ fun i => rfl
    exact hZero
  | n + 1, r + 1, hr => by
    change cond (Nat.blt 0 (r + 1)) 1 0 +
        voiceSum n (fun j => cond (Nat.blt (j.val + 1) (r + 1)) 1 0) = r + 1
    have hHead : Nat.blt 0 (r + 1) = true := natBltTrueIff.mpr (Nat.succ_pos r)
    rw [hHead]
    have hTailEq : voiceSum n (fun j => cond (Nat.blt (j.val + 1) (r + 1)) 1 0) =
        voiceSum n (fun j => cond (Nat.blt j.val r) 1 0) :=
      voiceSumCongr n _ _ fun j => rfl
    rw [hTailEq, voiceSumPrefixOnes n r (Nat.le_of_succ_le_succ hr)]
    exact Nat.add_comm 1 r

theorem balancedSum (N H : Nat) (hN : 0 < N) :
    voiceSum N (balancedAlloc N H) = H := by
  have hSplit : voiceSum N (balancedAlloc N H) =
      voiceSum N (fun _ => H / N) + voiceSum N (fun i => cond (Nat.blt i.val (H % N)) 1 0) :=
    voiceSumAdd N (fun _ => H / N) (fun i => cond (Nat.blt i.val (H % N)) 1 0)
  have hDecomp := divModDecomp hN H
  rw [hSplit, voiceSumConst N (H / N), voiceSumPrefixOnes N (H % N) (Nat.le_of_lt hDecomp.2),
    Nat.mul_comm N (H / N)]
  exact hDecomp.1.symm

theorem balancedMaxLe (N H : Nat) (hN : 0 < N) :
    voiceMax N (balancedAlloc N H) ≤ (H + N - 1) / N := by
  apply (voiceMaxLeIff N (balancedAlloc N H) ((H + N - 1) / N)).mpr
  intro i
  dsimp only [balancedAlloc]
  cases hMod : H % N with
  | zero =>
    have hBlt : Nat.blt i.val 0 = false := rfl
    rw [hBlt]
    change H / N + 0 ≤ (H + N - 1) / N
    rw [Nat.add_zero]
    have hLe : H ≤ H + N - 1 := by
      rw [addSubOneEqAddSub hN]
      exact Nat.le_add_right H (N - 1)
    exact divMonoNat hLe N
  | succ r =>
    have hItemLe : H / N + cond (Nat.blt i.val (r + 1)) 1 0 ≤ H / N + 1 := by
      cases Nat.blt i.val (r + 1) with
      | true => exact Nat.le_refl _
      | false => exact Nat.add_le_add_left (Nat.zero_le 1) (H / N)
    have hDecomp := divModDecomp hN H
    have hRLtN : r < N := Nat.lt_of_succ_lt (by change r + 1 < N; rw [← hMod]; exact hDecomp.2)
    have hNum : H + N - 1 = (H / N + 1) * N + r := by
      rw [addSubOneEqAddSub hN]
      calc
        H + (N - 1) = ((H / N) * N + H % N) + (N - 1) := congrArg (· + (N - 1)) hDecomp.1
        _ = ((H / N) * N + (r + 1)) + (N - 1) := by rw [hMod]
        _ = (H / N) * N + ((r + 1) + (N - 1)) := Nat.add_assoc _ _ _
        _ = (H / N) * N + (r + (1 + (N - 1))) := by rw [Nat.add_assoc r 1 (N - 1)]
        _ = (H / N) * N + (r + N) := by rw [Nat.add_comm 1 (N - 1), subAddCancel hN]
        _ = ((H / N) * N + N) + r := by rw [Nat.add_comm r N, ← Nat.add_assoc]
        _ = (H / N + 1) * N + r := by rw [← Nat.succ_mul]
    rw [hNum, divMulAddRem hN hRLtN (H / N + 1)]
    exact hItemLe

/-- **F5 Balanced Comma Sharing (`balancedCommaPreservesCap`, `0` axioms):**
for any `N ≥ 2` and `(H + N - 1) / N ≤ cap`, `balancedAlloc N H` sums to `H`, attains the
minimax bound `(H + N - 1) / N`, and keeps every voice load `≤ cap`. -/
theorem balancedCommaPreservesCap (N H cap : Nat) (hN : 2 ≤ N)
    (hCap : (H + N - 1) / N ≤ cap) :
    voiceSum N (balancedAlloc N H) = H ∧
    voiceMax N (balancedAlloc N H) ≤ (H + N - 1) / N ∧
    (∀ i : Fin N, balancedAlloc N H i ≤ cap) ∧
    voiceMax N (balancedAlloc N H) ≤ cap := by
  have hPosN : 0 < N := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hN
  have hMaxLe : voiceMax N (balancedAlloc N H) ≤ cap :=
    Nat.le_trans (balancedMaxLe N H hPosN) hCap
  exact ⟨balancedSum N H hPosN, balancedMaxLe N H hPosN,
    (voiceMaxLeIff N (balancedAlloc N H) cap).mp hMaxLe, hMaxLe⟩

/-! ### Common World Parameters, States & Public Handoff Artifacts -/

/-- Decidable equality on `EnvMode` returning `Bool` without `.injEq` / `propext`. -/
def envModeEq : EnvMode → EnvMode → Bool
  | .modeA, .modeA => true
  | .modeA, .modeB => false
  | .modeB, .modeA => false
  | .modeB, .modeB => true

theorem envModeEqTrueIff (a b : EnvMode) : envModeEq a b = true ↔ a = b := by
  cases a <;> cases b <;> constructor <;> intro h
  · rfl
  · rfl
  · exact Bool.noConfusion h
  · exact EnvMode.noConfusion h
  · exact Bool.noConfusion h
  · exact EnvMode.noConfusion h
  · rfl
  · rfl

theorem envModeEqSelf (a : EnvMode) : envModeEq a a = true := by
  cases a <;> rfl

/-- Shared physical world parameters across all three institutional regimes. -/
structure WorldParams where
  floor : Nat
  peakYield : Nat
  offPeakYield : Nat
  upkeepCost : Nat
  tax : Nat
  lagCost : Nat
  revCost : Nat
  slack : Nat
  commaTotal : Nat
  voiceCount : Nat
  voiceCap : Nat

/-- Physical state of a generational system (`G₀ → G₁ → ... → G_k`).
Note: `privKey` represents `G_k`'s private internal calibration; successors NEVER read it
across a handoff. -/
structure WorldState (N : Nat) where
  gen : Nat
  reserve : Nat
  mode : EnvMode
  policy : EnvMode
  privKey : EnvMode
  surfaceScore : Nat
  pendingShift : Bool
  revPortOpen : Bool
  discrepancy : Fin N → Nat

/-- Mode-matched yield vs mismatched yield in the physical world. -/
def policyYield (p : WorldParams) (worldMode policyMode : EnvMode) : Nat :=
  cond (envModeEq worldMode policyMode) p.peakYield p.offPeakYield

theorem policyYieldMatched (p : WorldParams) (m : EnvMode) :
    policyYield p m m = p.peakYield := by
  dsimp only [policyYield]
  rw [envModeEqSelf m]
  rfl

theorem policyYieldMismatched (p : WorldParams) :
    policyYield p .modeB .modeA = p.offPeakYield ∧
    policyYield p .modeA .modeB = p.offPeakYield :=
  ⟨rfl, rfl⟩

/-- Public handoff artifact exported by `RigidDogma`: fixed rule `.modeA`, no revision port,
zero slack buffer. -/
structure RigidArtifact where
  fixedRule : EnvMode
  surfaceScore : Nat

def extractRigidArtifact {N : Nat} (s : WorldState N) : RigidArtifact where
  fixedRule := .modeA
  surfaceScore := s.surfaceScore

/-- Public handoff artifact exported by `OpaqueSuccess`: ONLY the compressed surface score `Nat`,
stripping out `privKey` and the premise fiber (`mode`). -/
def extractOpaqueArtifact {N : Nat} (s : WorldState N) : Nat :=
  s.surfaceScore

/-- Public handoff artifact exported by `FollowableHarmony`: exposes premise fiber `F1`
(`premiseFiber`), open revision port `F2` (`revPortOpen`), open slack `F4` (`slack`), and
discrepancy distribution `F5` (`discrepancy`) — zero access to `privKey`. -/
structure HarmonyArtifact (N : Nat) where
  gen : Nat
  premiseFiber : EnvMode
  revPortOpen : Bool
  slack : Nat
  discrepancy : Fin N → Nat

def extractHarmonyArtifact (p : WorldParams) (s : WorldState p.voiceCount) :
    HarmonyArtifact p.voiceCount where
  gen := s.gen
  premiseFiber := s.mode
  revPortOpen := s.revPortOpen
  slack := p.slack
  discrepancy := s.discrepancy

/-- `F1` faithful listening condition on a public handoff artifact map `art`. -/
def FaithfulPremiseFiber {N : Nat} (art : WorldState N → HarmonyArtifact N) : Prop :=
  ∀ s, (art s).premiseFiber = s.mode

theorem extractHarmonyFaithful (p : WorldParams) :
    FaithfulPremiseFiber (extractHarmonyArtifact p) :=
  fun _ => rfl

/-- `FollowableHarmony` successor policy reading ONLY the public `HarmonyArtifact` (`F1`),
with zero access to `privKey`. -/
def harmonySuccessorPolicy {N : Nat} (art : HarmonyArtifact N) : EnvMode :=
  art.premiseFiber

theorem extractHarmonyArtifactPrivIrrel (p : WorldParams) (s : WorldState p.voiceCount)
    (pk : EnvMode) :
    extractHarmonyArtifact p { s with privKey := pk } = extractHarmonyArtifact p s :=
  rfl

/-- Regime 1 (`同` / `RigidDogma`): fixed `.modeA` prescription, zero revision port, zero slack
tax. -/
structure RigidDogma where
  params : WorldParams
  fixedPolicy : EnvMode := .modeA
  revPortOpen : Bool := false
  taxZero : params.tax = 0
  slackZero : params.slack = 0

/-- Regime 2 (`OpaqueSuccess`): `G₀` operates via private state `privKey` with zero slack tax,
exporting only `extractOpaqueArtifact` (`surfaceScore`). -/
structure OpaqueSuccess where
  params : WorldParams
  taxZero : params.tax = 0
  slackZero : params.slack = 0

/-- Regime 3 (`和` / `FollowableHarmony`, `F1–F5`):
- `F1`: faithful premise fiber exposed (`extractHarmonyArtifact`);
- `F2`: revision port open with bounded lag/revision cost;
- `F4`: open slack `p.lagCost + p.revCost ≤ p.slack`;
- `F5`: `2 ≤ p.voiceCount` and `(p.commaTotal + p.voiceCount - 1) / p.voiceCount ≤ p.voiceCap`;
- Viability surplus: `p.upkeepCost + p.tax < p.peakYield` and `0 < p.floor`. -/
structure FollowableHarmony (p : WorldParams) : Prop where
  floorPos : 0 < p.floor
  voicesGeTwo : 2 ≤ p.voiceCount
  commaCapFeasible : (p.commaTotal + p.voiceCount - 1) / p.voiceCount ≤ p.voiceCap
  slackCoversLagRev : p.lagCost + p.revCost ≤ p.slack
  surplusCoversTax : p.upkeepCost + p.tax < p.peakYield
  offPeakDeficit : p.offPeakYield < p.upkeepCost

/-- Common safety predicate: reserve at/above viability floor and `F5` voice cap respected. -/
def ReserveSafe (p : WorldParams) {N : Nat} (s : WorldState N) : Prop :=
  p.floor ≤ s.reserve

def HarmonySafe (p : WorldParams) (s : WorldState p.voiceCount) : Prop :=
  p.floor ≤ s.reserve ∧ voiceMax p.voiceCount s.discrepancy ≤ p.voiceCap

def HarmonyRecover (p : WorldParams) (s : WorldState p.voiceCount) : Prop :=
  p.floor + p.slack ≤ s.reserve ∧
  s.policy = s.mode ∧
  s.pendingShift = false ∧
  s.revPortOpen = true ∧
  voiceMax p.voiceCount s.discrepancy ≤ p.voiceCap

/-! ## Part II: Three-Way Generational Handoff Separation -/

/-! ### 1. `RigidDogma` Collapses After Regime Shift -/

/-- Post-shift deterministic dynamics of `RigidDogma`: because `revPortOpen = false` and
`fixedPolicy = .modeA`, after shift to `.modeB` every step earns `offPeakYield` against
`upkeepCost`. -/
def rigidPostShiftStepFn (p : WorldParams) (s : WorldState p.voiceCount) :
    WorldState p.voiceCount :=
  { gen := s.gen
    reserve := s.reserve + policyYield p .modeB .modeA - p.upkeepCost
    mode := .modeB
    policy := .modeA
    privKey := s.privKey
    surfaceScore := policyYield p .modeB .modeA
    pendingShift := true
    revPortOpen := false
    discrepancy := s.discrepancy }

def rigidPostShiftProcess (p : WorldParams) : Process (WorldState p.voiceCount) Unit :=
  detProcess (rigidPostShiftStepFn p)

private theorem addSubEqSubSub' (r y c : Nat) (hlt : y < c) :
    r + y - c = r - (c - y) := by
  have hLe : y ≤ c := Nat.le_of_lt hlt
  calc
    r + y - c = r + y - ((c - y) + y) := congrArg (r + y - ·) (subAddCancel hLe).symm
    _ = r - (c - y) := natAddSubAddRight r (c - y) y

private theorem subLeSubRight' {a b : Nat} (k : Nat) (h : a ≤ b) : a - k ≤ b - k := by
  induction k with
  | zero => exact h
  | succ _ ih => exact Nat.pred_le_pred ih

private theorem rigidIterReserveDecay (p : WorldParams)
    (hDrain : p.offPeakYield < p.upkeepCost) (s₀ : WorldState p.voiceCount) :
    ∀ k : Nat, (iterMap (rigidPostShiftStepFn p) k s₀).reserve ≤ s₀.reserve - k
  | 0 => Nat.le_refl _
  | k + 1 => by
    rw [iterMapSuccApply]
    dsimp only [rigidPostShiftStepFn]
    rw [(policyYieldMismatched p).1, addSubEqSubSub' _ _ _ hDrain]
    have hPos : 1 ≤ p.upkeepCost - p.offPeakYield := subPosOfLt hDrain
    have hDrop := subAntitone (iterMap (rigidPostShiftStepFn p) k s₀).reserve hPos
    exact Nat.le_trans hDrop (subLeSubRight' 1 (rigidIterReserveDecay p hDrain s₀ k))

private def rigidPostShiftRun (p : WorldParams) (s₀ : WorldState p.voiceCount) :
    Run (rigidPostShiftProcess p) where
  state n := iterMap (rigidPostShiftStepFn p) n s₀
  act _ := ()
  step n := iterMapSuccApply (rigidPostShiftStepFn p) n s₀

/-- **Three-Way Separation (1/3) — `RigidDogma` Permanent Collapse (`rigidDogmaCollapsesAfterShift`, `0` axioms):**
under any regime shift to `.modeB` where `offPeakYield < upkeepCost` and `0 < floor`, `RigidDogma`
cannot revise (`revPortOpen = false`), drops strictly below `floor` at step `s₀.reserve`,
stays below `floor` permanently (`∀ k`), and exits `ViabilityKernel`. -/
theorem rigidDogmaCollapsesAfterShift (rd : RigidDogma)
    (hFloorPos : 0 < rd.params.floor)
    (hDrain : rd.params.offPeakYield < rd.params.upkeepCost)
    (s₀ : WorldState rd.params.voiceCount) :
    (∀ k : Nat,
      (iterMap (rigidPostShiftStepFn rd.params) (s₀.reserve + k) s₀).reserve < rd.params.floor) ∧
    ¬ ViabilityKernel (rigidPostShiftProcess rd.params) (ReserveSafe rd.params) s₀ := by
  have hDropAll : ∀ k : Nat,
      (iterMap (rigidPostShiftStepFn rd.params) (s₀.reserve + k) s₀).reserve < rd.params.floor := by
    intro k
    have hLe := rigidIterReserveDecay rd.params hDrain s₀ (s₀.reserve + k)
    have hZero : s₀.reserve - (s₀.reserve + k) = 0 :=
      subEqZeroOfLe (Nat.le_add_right s₀.reserve k)
    rw [hZero] at hLe
    exact Nat.lt_of_le_of_lt hLe hFloorPos
  refine ⟨hDropAll, fun hViab => ?_⟩
  let rR := rigidPostShiftRun rd.params s₀
  have hReach : Reach (rigidPostShiftProcess rd.params) s₀ (rR.state s₀.reserve) :=
    Nat.zero_add s₀.reserve ▸ rR.reach 0 s₀.reserve
  have hSafe : rd.params.floor ≤ (rR.state s₀.reserve).reserve := hViab _ hReach
  have hLt := hDropAll 0
  rw [Nat.add_zero] at hLt
  exact Nat.not_lt_of_ge hSafe hLt

/-! ### 2. `OpaqueSuccess` Violates `Dao.Core.Kernel.Handoff.Covers` & Triggers `FiniteLog` / `Response` Obstructions -/

/-- Underlying physical handoff probe step: preserves world state (evaluating a candidate handoff
state in `Range`) so `sensor` cleanly isolates what the public artifact exposes. -/
def handoffWorldStep (N : Nat) : Process (WorldState N) Unit :=
  detProcess id

/-- What `G₀` knew (and what `G₁` must recover to choose the safe action): true current `mode`. -/
def trueModeObs {N : Nat} (s : WorldState N) : EnvMode :=
  s.mode

/-- Safe action requirement at state `s` for successor `G₁`: must match `s.mode`. -/
def safeHandoffAction {N : Nat} (s : WorldState N) (a : EnvMode) : Prop :=
  a = s.mode

/-- Reachable pre-handoff states where `G₀` succeeded privately (`privKey = mode`,
`surfaceScore = peakYield`), in either `.modeA` or `.modeB`. -/
def opaqueHandoffMem (p : WorldParams) (s : WorldState p.voiceCount) : Prop :=
  s.privKey = s.mode ∧ s.surfaceScore = p.peakYield ∧ p.floor ≤ s.reserve

/-- Concrete `G₀` witness in `.modeA` exporting `surfaceScore = p.peakYield`. -/
def opaqueStateA (p : WorldParams) : WorldState p.voiceCount where
  gen := 0
  reserve := p.floor
  mode := .modeA
  policy := .modeA
  privKey := .modeA
  surfaceScore := p.peakYield
  pendingShift := false
  revPortOpen := false
  discrepancy := balancedAlloc p.voiceCount p.commaTotal

/-- Concrete `G₀` witness in `.modeB` exporting the exact same `surfaceScore = p.peakYield`. -/
def opaqueStateB (p : WorldParams) : WorldState p.voiceCount where
  gen := 0
  reserve := p.floor
  mode := .modeB
  policy := .modeB
  privKey := .modeB
  surfaceScore := p.peakYield
  pendingShift := false
  revPortOpen := false
  discrepancy := balancedAlloc p.voiceCount p.commaTotal

def opaqueHandoffRange (p : WorldParams) : Range (WorldState p.voiceCount) where
  mem := opaqueHandoffMem p
  witness := ⟨opaqueStateA p, rfl, rfl, Nat.le_refl p.floor⟩

/-- Trajectories through handoff time `T`: stay in `.modeA` forever vs shift to `.modeB` at
`T + 1` while keeping identical `G₀` surface output through `T`. -/
def opaquePrefixStream (p : WorldParams) (T : Nat) (n : Nat) : WorldState p.voiceCount :=
  if n ≤ T then opaqueStateA p else opaqueStateB p

def opaqueSafeConstStream (p : WorldParams) (_ : Nat) : WorldState p.voiceCount :=
  opaqueStateA p

/-- Fixed successor policy `.modeA` fails once the trajectory enters `.modeB`. -/
def opaqueStreamSafeForModeA (p : WorldParams) (tr : Nat → WorldState p.voiceCount) : Prop :=
  ∀ t, safeHandoffAction (tr t) .modeA

/-- **Three-Way Separation (2/3) — `OpaqueSuccess` Handoff Coverage Failure (`opaqueSuccessFailsHandoffCoverage`, `0` axioms):**
because `G₁` sees ONLY `extractOpaqueArtifact` (`surfaceScore`) and has zero access to `G₀`'s
private `privKey`:
1. `Dao.Core.Kernel.Handoff.Covers` fails at the reachable handoff range `opaqueHandoffRange p`;
2. `Dao.Core.Kernel.Handoff.sensorSeparation` gives an explicit separating question (`identifies () trueModeObs`)
   satisfied by the source sensor and failed by the opaque public artifact;
3. `Dao.Core.Kernel.Handoff.handoffIff` refutes universal positive transfer;
4. `Dao.Core.Kernel.Observation.Response.conflict` proves NO successor policy `f : Nat → EnvMode`
   reading only `extractOpaqueArtifact` chooses a safe action on both reachable histories;
5. `Dao.Core.Kernel.FiniteLog.splitPassesBad` and `FiniteLog.splitRefutesExactCert` prove EVERY sound
   finite-prefix alarm over `extractOpaqueArtifact` stays silent (`false`) on the unsafe shift
   trajectory, and no exact prefix decoder exists. -/
theorem opaqueSuccessFailsHandoffCoverage (p : WorldParams) (T : Nat) :
    let P := handoffWorldStep p.voiceCount
    let L := sensor P (trueModeObs (N := p.voiceCount))
    let R := sensor P (extractOpaqueArtifact (N := p.voiceCount))
    let X := opaqueHandoffRange p
    ¬ Covers L R X ∧
    (holds (observed L) (fun _ => False) (identifies () trueModeObs) X ∧
      ¬ holds (observed R) (fun _ => False) (identifies () trueModeObs) X) ∧
    ¬ (∀ X', Reach (histories L) X X' →
        ∀ (V : Type) (e : V → Test Unit (WorldState p.voiceCount → Prop) V) (v : V),
          Gfp (unfoldTest (observed L) e) (v, X') →
          Gfp (unfoldTest (observed R) e) (v, X')) ∧
    ¬ Response.Shared (opaqueHandoffMem p) extractOpaqueArtifact safeHandoffAction ∧
    (let pref : Nat → (Nat → WorldState p.voiceCount) → List Nat :=
        fun t tr => tracePrefix (upStreamOf extractOpaqueArtifact tr) t
      let D : (Nat → WorldState p.voiceCount) → Prop :=
        fun tr => tr = opaqueSafeConstStream p ∨ tr = opaquePrefixStream p T
      (∀ alarm : List Nat → Bool,
        SoundAlarm pref D (opaqueStreamSafeForModeA p) T alarm →
          ∃ b, D b ∧ ¬ opaqueStreamSafeForModeA p b ∧ alarm (pref T b) = false) ∧
      ¬ ExactPrefixCert pref D (opaqueStreamSafeForModeA p) T) := by
  intro P L R X
  have hMemA : X.mem (opaqueStateA p) := ⟨rfl, rfl, Nat.le_refl p.floor⟩
  have hMemB : X.mem (opaqueStateB p) := ⟨rfl, rfl, Nat.le_refl p.floor⟩
  have hPossA : Possible P X () (opaqueStateA p) := ⟨opaqueStateA p, hMemA, rfl⟩
  have hPossB : Possible P X () (opaqueStateB p) := ⟨opaqueStateB p, hMemB, rfl⟩
  have hSameArt : extractOpaqueArtifact (opaqueStateA p) = extractOpaqueArtifact (opaqueStateB p) := rfl
  have hDiffMode : trueModeObs (opaqueStateA p) ≠ trueModeObs (opaqueStateB p) :=
    fun h => EnvMode.noConfusion h
  have hNotCovers : ¬ Covers L R X := by
    intro hCov
    have hIff := (sensorIff P trueModeObs extractOpaqueArtifact X).mp hCov
    exact hDiffMode (hIff () (fun s _ => ⟨s, rfl⟩) (opaqueStateA p) (opaqueStateB p)
      hPossA hPossB hSameArt)
  have hSep : holds (observed L) (fun _ => False) (identifies () trueModeObs) X ∧
      ¬ holds (observed R) (fun _ => False) (identifies () trueModeObs) X :=
    sensorSeparation P trueModeObs extractOpaqueArtifact X () (fun s _ => ⟨s, rfl⟩)
      hPossA hPossB hSameArt hDiffMode
  have hNoTransfer : ¬ (∀ X', Reach (histories L) X X' →
      ∀ (V : Type) (e : V → Test Unit (WorldState p.voiceCount → Prop) V) (v : V),
        Gfp (unfoldTest (observed L) e) (v, X') →
        Gfp (unfoldTest (observed R) e) (v, X')) := by
    intro hTr
    exact hNotCovers ((handoffIff L R X).mp hTr X (Reach.refl (histories L) X))
  have hConflict : ¬ Response.Shared (opaqueHandoffMem p) extractOpaqueArtifact safeHandoffAction :=
    Response.conflict hMemA hMemB hSameArt fun a ha hb =>
      EnvMode.noConfusion (ha.symm.trans hb)
  have hPrefEq : tracePrefix (upStreamOf extractOpaqueArtifact (opaqueSafeConstStream p)) T =
      tracePrefix (upStreamOf extractOpaqueArtifact (opaquePrefixStream p T)) T :=
    tracePrefixEqOfAgree fun t ht => by
      dsimp only [upStreamOf, opaqueSafeConstStream, opaquePrefixStream]
      rw [itePos' ht]
  have hGoodSafe : opaqueStreamSafeForModeA p (opaqueSafeConstStream p) := fun _ => rfl
  have hBadUnsafe : ¬ opaqueStreamSafeForModeA p (opaquePrefixStream p T) := by
    intro hAll
    have hAt := hAll (T + 1)
    dsimp only [safeHandoffAction, opaquePrefixStream] at hAt
    rw [iteNeg' (Nat.not_succ_le_self T)] at hAt
    exact EnvMode.noConfusion hAt
  let pref : Nat → (Nat → WorldState p.voiceCount) → List Nat :=
    fun t tr => tracePrefix (upStreamOf extractOpaqueArtifact tr) t
  let D : (Nat → WorldState p.voiceCount) → Prop :=
    fun tr => tr = opaqueSafeConstStream p ∨ tr = opaquePrefixStream p T
  have hSplit : PrefixSplit pref D (opaqueStreamSafeForModeA p) T :=
    ⟨opaqueSafeConstStream p, opaquePrefixStream p T, Or.inl rfl, Or.inr rfl,
      hPrefEq, hGoodSafe, hBadUnsafe⟩
  refine ⟨hNotCovers, hSep, hNoTransfer, hConflict,
    fun alarm hSound => splitPassesBad hSplit alarm hSound,
    splitRefutesExactCert hSplit⟩

/-! ### 3. `FollowableHarmony` Satisfies `Handoff.Covers` and Preserves Generational `ViabilityKernel` & `OpenFuture` -/

/-- Actions of the `FollowableHarmony` generational succession process:
- `operate`: aligned operational step, earning `peakYield` and paying `upkeepCost + tax`;
- `handoffShift newMode shock`: generational handoff `G_k → G_{k+1}` where `G_k` exports ONLY
  `extractHarmonyArtifact` (no `privKey`), a bounded shift `(newMode, shock)` occurs with
  `shock + lagCost + revCost ≤ slack`, and `G_{k+1}` enters pending-revision state;
- `revise`: `G_{k+1}` reads its public artifact `F1` (`premiseFiber`) and `F2` (`revPortOpen`),
  pays `lagCost + revCost` from slack headroom, and realigns `policy := art.premiseFiber`. -/
inductive HarmonyGenAction where
  | operate : HarmonyGenAction
  | handoffShift (newMode : EnvMode) (shock : Nat) : HarmonyGenAction
  | revise : HarmonyGenAction

/-- Read the modes and shocks in execution order, ignoring revision and operating steps. -/
def shiftsOf : List HarmonyGenAction → List (EnvMode × Nat)
  | [] => []
  | .handoffShift m shock :: rest => (m, shock) :: shiftsOf rest
  | .operate :: rest | .revise :: rest => shiftsOf rest

/-- In `.revise`, the successor reads `extractHarmonyArtifact p s` from the pending,
post-shift state. Its premise fiber supplies the new policy without reading `privKey`. -/
def harmonyStep (p : WorldParams) (s : WorldState p.voiceCount)
    (a : HarmonyGenAction) (t : WorldState p.voiceCount) : Prop :=
  let art := extractHarmonyArtifact p s
  match a with
  | .operate =>
      s.pendingShift = false ∧
      s.policy = s.mode ∧
      t = {
        gen := s.gen
        reserve := s.reserve + p.peakYield - (p.upkeepCost + p.tax)
        mode := s.mode
        policy := s.policy
        privKey := s.privKey
        surfaceScore := p.peakYield
        pendingShift := false
        revPortOpen := s.revPortOpen
        discrepancy := s.discrepancy
      }
  | .handoffShift newMode shock =>
      s.pendingShift = false ∧
      p.floor + p.slack ≤ s.reserve ∧
      shock + (p.lagCost + p.revCost) ≤ p.slack ∧
      t = {
        gen := s.gen + 1
        reserve := s.reserve - shock
        mode := newMode
        policy := s.policy
        privKey := .modeA
        surfaceScore := policyYield p newMode s.policy
        pendingShift := true
        revPortOpen := art.revPortOpen
        discrepancy := art.discrepancy
      }
  | .revise =>
      s.pendingShift = true ∧
      art.revPortOpen = true ∧
      p.floor + (p.lagCost + p.revCost) ≤ s.reserve ∧
      t = {
        gen := s.gen
        reserve := s.reserve - (p.lagCost + p.revCost)
        mode := s.mode
        policy := art.premiseFiber
        privKey := s.privKey
        surfaceScore := p.peakYield
        pendingShift := false
        revPortOpen := art.revPortOpen
        discrepancy := art.discrepancy
      }

def harmonyProcess (p : WorldParams) : Process (WorldState p.voiceCount) HarmonyGenAction where
  step := harmonyStep p

/-- Inductive invariant tracking safety, port openness, and revision headroom. -/
def HarmonyInv (p : WorldParams) (s : WorldState p.voiceCount) : Prop :=
  HarmonySafe p s ∧
  s.revPortOpen = true ∧
  (s.pendingShift = false → s.policy = s.mode) ∧
  (s.pendingShift = true → p.floor + (p.lagCost + p.revCost) ≤ s.reserve)

theorem harmonyRecoverToInv (p : WorldParams) {s : WorldState p.voiceCount}
    (hRec : HarmonyRecover p s) : HarmonyInv p s :=
  ⟨⟨Nat.le_trans (Nat.le_add_right p.floor p.slack) hRec.1, hRec.2.2.2.2⟩,
   hRec.2.2.2.1,
   fun _ => hRec.2.1,
   fun hT => absurd (hRec.2.2.1.symm.trans hT) (Bool.noConfusion)⟩

private theorem harmonyOperateIncreasesReserve (p : WorldParams) (hH : FollowableHarmony p)
    (r : Nat) :
    r + 1 ≤ r + p.peakYield - (p.upkeepCost + p.tax) := by
  have hCostLe : p.upkeepCost + p.tax + 1 ≤ p.peakYield := hH.surplusCoversTax
  have hSum : (p.upkeepCost + p.tax) + (r + 1) ≤ r + p.peakYield := by
    calc
      (p.upkeepCost + p.tax) + (r + 1) = r + (p.upkeepCost + p.tax + 1) := by
        rw [Nat.add_comm (p.upkeepCost + p.tax) (r + 1), Nat.add_assoc,
          Nat.add_comm 1 (p.upkeepCost + p.tax)]
      _ ≤ r + p.peakYield := Nat.add_le_add_left hCostLe r
  exact leSubOfAddLe hSum

theorem harmonyStepInvariant (p : WorldParams) (hH : FollowableHarmony p) :
    Invariant (harmonyProcess p) (HarmonyInv p) := by
  intro s a t hStep ⟨⟨hFloor, hCap⟩, hPort, hUnpend, hPend⟩
  cases a with
  | operate =>
    rcases hStep with ⟨hNotPend, hPol, rfl⟩
    have hSurplus : p.upkeepCost + p.tax ≤ p.peakYield := Nat.le_of_lt hH.surplusCoversTax
    have hNonDec : s.reserve ≤ s.reserve + p.peakYield - (p.upkeepCost + p.tax) := by
      have h1 : (p.upkeepCost + p.tax) + s.reserve ≤ s.reserve + p.peakYield :=
        Nat.add_comm s.reserve (p.upkeepCost + p.tax) ▸ Nat.add_le_add_left hSurplus s.reserve
      exact leSubOfAddLe h1
    exact ⟨⟨Nat.le_trans hFloor hNonDec, hCap⟩, hPort, fun _ => hPol,
      fun hT => absurd hT (Bool.noConfusion)⟩
  | handoffShift newMode shock =>
    rcases hStep with ⟨_, hResSlack, hShockBound, rfl⟩
    have hHeadroom : p.floor + (p.lagCost + p.revCost) ≤ s.reserve - shock := by
      have hSum : shock + (p.floor + (p.lagCost + p.revCost)) ≤ s.reserve := by
        calc
          shock + (p.floor + (p.lagCost + p.revCost)) =
              p.floor + (shock + (p.lagCost + p.revCost)) := by
            rw [Nat.add_left_comm]
          _ ≤ p.floor + p.slack := Nat.add_le_add_left hShockBound p.floor
          _ ≤ s.reserve := hResSlack
      exact leSubOfAddLe hSum
    have hFloor' : p.floor ≤ s.reserve - shock :=
      Nat.le_trans (Nat.le_add_right p.floor (p.lagCost + p.revCost)) hHeadroom
    exact ⟨⟨hFloor', hCap⟩, hPort, fun hF => absurd hF (Bool.noConfusion), fun _ => hHeadroom⟩
  | revise =>
    rcases hStep with ⟨_, _, hResLag, rfl⟩
    have hFloor' : p.floor ≤ s.reserve - (p.lagCost + p.revCost) := by
      have h1 : (p.lagCost + p.revCost) + p.floor ≤ s.reserve :=
        Nat.add_comm p.floor (p.lagCost + p.revCost) ▸ hResLag
      exact leSubOfAddLe h1
    exact ⟨⟨hFloor', hCap⟩, hPort, fun _ => rfl, fun hT => absurd hT (Bool.noConfusion)⟩

private theorem harmonyShiftReady (p : WorldParams) (hH : FollowableHarmony p)
    {s : WorldState p.voiceCount} (hs : HarmonyRecover p s) (m : EnvMode) (shock : Nat)
    (hBudget : shock + (p.lagCost + p.revCost) ≤ p.slack) :
    ∃ t, (harmonyProcess p).step s (.handoffShift m shock) t ∧ HarmonyInv p t ∧
      t.gen = s.gen + 1 ∧ t.pendingShift = true := by
  let t := { s with
    gen := s.gen + 1
    reserve := s.reserve - shock
    mode := m
    privKey := .modeA
    surfaceScore := policyYield p m s.policy
    pendingShift := true }
  have hShift : (harmonyProcess p).step s (.handoffShift m shock) t :=
    ⟨hs.2.2.1, hs.1, hBudget, rfl⟩
  exact ⟨t, hShift, harmonyStepInvariant p hH _ _ _ hShift (harmonyRecoverToInv p hs), rfl, rfl⟩

private theorem harmonyRevisePending (p : WorldParams) {s : WorldState p.voiceCount}
    (hs : HarmonyInv p s) (hP : s.pendingShift = true) :
    ∃ t, (harmonyProcess p).step s .revise t ∧ t.gen = s.gen ∧ t.pendingShift = false ∧
      extractHarmonyArtifact p s = extractHarmonyArtifact p t := by
  let t := { s with
    reserve := s.reserve - (p.lagCost + p.revCost)
    policy := (extractHarmonyArtifact p s).premiseFiber
    surfaceScore := p.peakYield
    pendingShift := false }
  exact ⟨t, ⟨hP, hs.2.1, hs.2.2.2 hP, rfl⟩, rfl, rfl, rfl⟩

/-- A recovery prefix can be inserted before any continuation without changing its shifts. -/
private def RecoveryWithinGeneration (p : WorldParams) (s : WorldState p.voiceCount) : Prop :=
  ∃ w u, Trace (harmonyProcess p) s w u ∧
    (∀ tail, shiftsOf (w ++ tail) = shiftsOf tail) ∧
    u.gen = s.gen ∧ HarmonyRecover p u

private theorem harmonyOperateReplenish (p : WorldParams) (hH : FollowableHarmony p) :
    ∀ (n : Nat) (s : WorldState p.voiceCount), HarmonyInv p s →
      s.pendingShift = false → p.floor + p.slack ≤ s.reserve + n →
      RecoveryWithinGeneration p s
  | 0, s, hs, hNP, hBudget =>
    ⟨[], s, .nil s, fun _ => rfl, rfl, hBudget, hs.2.2.1 hNP, hNP, hs.2.1, hs.1.2⟩
  | n + 1, s, hs, hNP, hBudget => by
    let t := { s with
      reserve := s.reserve + p.peakYield - (p.upkeepCost + p.tax)
      surfaceScore := p.peakYield
      pendingShift := false }
    have hOp : (harmonyProcess p).step s .operate t := ⟨hNP, hs.2.2.1 hNP, rfl⟩
    have hBudget' : p.floor + p.slack ≤ t.reserve + n := by
      calc
        p.floor + p.slack ≤ s.reserve + (n + 1) := hBudget
        _ = s.reserve + 1 + n := (Nat.add_assoc _ _ _).symm.trans (Nat.add_right_comm _ _ _)
        _ ≤ t.reserve + n := Nat.add_le_add_right (harmonyOperateIncreasesReserve p hH s.reserve) n
    obtain ⟨w, u, hTr, hShifts, hGen, hRec⟩ := harmonyOperateReplenish p hH n t
      (harmonyStepInvariant p hH _ _ _ hOp hs) rfl hBudget'
    exact ⟨.operate :: w, u, .cons hOp hTr, hShifts, hGen, hRec⟩

/-- The invariant pays for a pending revision. Each subsequent operation adds at least one
unit, so `p.slack` operations suffice to restore the buffer even from the floor. -/
private theorem harmonyRestore (p : WorldParams) (hH : FollowableHarmony p)
    {s : WorldState p.voiceCount} (hs : HarmonyInv p s) : RecoveryWithinGeneration p s := by
  have replenish (t : WorldState p.voiceCount) (ht : HarmonyInv p t) (hNP : t.pendingShift = false) :=
    harmonyOperateReplenish p hH p.slack t ht hNP (Nat.add_le_add_right ht.1.1 p.slack)
  cases hP : s.pendingShift with
  | false => exact replenish s hs hP
  | true =>
    obtain ⟨t, hRev, hGenT, hNP, _⟩ := harmonyRevisePending p hs hP
    obtain ⟨w, u, hTr, hShifts, hGen, hRec⟩ :=
      replenish t (harmonyStepInvariant p hH _ _ _ hRev hs) hNP
    exact ⟨.revise :: w, u, .cons hRev hTr, hShifts, hGen.trans hGenT, hRec⟩

/-- Canonical initial `FollowableHarmony` state using `balancedAlloc`. -/
def harmonyInitState (p : WorldParams) (m : EnvMode) : WorldState p.voiceCount where
  gen := 0
  reserve := p.floor + p.slack
  mode := m
  policy := m
  privKey := m
  surfaceScore := p.peakYield
  pendingShift := false
  revPortOpen := true
  discrepancy := balancedAlloc p.voiceCount p.commaTotal

theorem harmonyInitRecover (p : WorldParams) (hH : FollowableHarmony p) (m : EnvMode) :
    HarmonyRecover p (harmonyInitState p m) :=
  ⟨Nat.le_refl _, rfl, rfl, rfl,
   (balancedCommaPreservesCap p.voiceCount p.commaTotal p.voiceCap hH.voicesGeTwo
     hH.commaCapFeasible).2.2.2⟩

/-- For any fixed process, the report of the resulting state exposes its current mode.
This uses only the projection `premiseFiber`. It gives no budget or rule for choosing actions. -/
theorem harmonyArtifactCoversMode (p : WorldParams) {A : Type}
    (P : Process (WorldState p.voiceCount) A) (X : Range (WorldState p.voiceCount)) :
    Covers (sensor P trueModeObs) (sensor P (extractHarmonyArtifact p)) X :=
  (sensorIff P trueModeObs (extractHarmonyArtifact p) X).mpr fun _ _ _ _ _ _ hEq =>
    congrArg HarmonyArtifact.premiseFiber hEq

/-- Even with zero shock, the same report occurs immediately before and after revision.
No single action is legal at both points. This rules out choosing a legal next action
from the current artifact alone on all reachable states. A remembered phase can differ. -/
theorem harmonyArtifactHidesRevision (p : WorldParams) (hH : FollowableHarmony p)
    {s : WorldState p.voiceCount} (hs : HarmonyRecover p s) (m : EnvMode) :
    ∃ t u, (harmonyProcess p).step s (.handoffShift m 0) t ∧
      (harmonyProcess p).step t .revise u ∧
      extractHarmonyArtifact p t = extractHarmonyArtifact p u ∧
      t.pendingShift = true ∧ u.pendingShift = false ∧
      ∀ a, Enabled (harmonyProcess p) t a → ¬ Enabled (harmonyProcess p) u a := by
  obtain ⟨t, hShift, ht, _, hPending⟩ := harmonyShiftReady p hH hs m 0
    (Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) hH.slackCoversLagRev)
  obtain ⟨u, hRev, _, hDone, hSame⟩ := harmonyRevisePending p ht hPending
  refine ⟨t, u, hShift, hRev, hSame, hPending, hDone, ?_⟩
  rintro a ⟨_, hBefore⟩ ⟨_, hAfter⟩
  cases a with
  | operate | handoffShift => exact Bool.noConfusion (hPending.symm.trans hBefore.1)
  | revise => exact Bool.noConfusion (hDone.symm.trans hAfter.1)

/-- Every reachable state is safe and admits a path back to full handoff readiness. -/
theorem harmonyOpenFuture (p : WorldParams) (hH : FollowableHarmony p)
    {s : WorldState p.voiceCount} (hs : HarmonyRecover p s) :
    OpenFuture (harmonyProcess p) (HarmonySafe p) (HarmonyRecover p) s := by
  intro t hReach
  have ht := (harmonyStepInvariant p hH).reach hReach (harmonyRecoverToInv p hs)
  obtain ⟨w, u, hTr, _, _, hRec⟩ := harmonyRestore p hH ht
  exact ⟨ht.1, u, ⟨w, hTr⟩, hRec⟩

-- In this toolchain both List.ofFn_succ and Fin.foldr_succ depend on propext.
-- Unroll the fold on a common suffix to keep the schedule in the standard List.ofFn API.
private theorem ofFnCons {α : Type} {k : Nat} (f : Fin (k + 1) → α) :
    List.ofFn f = f ⟨0, Nat.zero_lt_succ k⟩ :: List.ofFn (fun i => f i.succ) := by
  have loop (j : Nat) (h : j ≤ k) (xs : List α) :
      Fin.foldr.loop (k + 1) (fun i ys => f i :: ys) (j + 1) (Nat.succ_le_succ h) xs =
        f ⟨0, Nat.zero_lt_succ k⟩ :: Fin.foldr.loop k (fun i ys => f i.succ :: ys) j h xs := by
    induction j generalizing xs with
    | zero => rfl
    | succ j ih => exact ih (Nat.le_of_succ_le h) (f ⟨j + 1, Nat.succ_le_succ h⟩ :: xs)
  exact loop k (Nat.le_refl k) []

/-- Realize the given finite schedule, preserving each mode, shock and position.
The witness may replenish between shifts. This is existence for each schedule, with no
claim of an online strategy against an environment that controls the timing of shifts. -/
theorem harmonyTraceForShifts (p : WorldParams) (hH : FollowableHarmony p)
    {s : WorldState p.voiceCount} (hs : HarmonyRecover p s)
    {k : Nat} (shifts : Fin k → EnvMode × Nat)
    (hBounds : ∀ i, (shifts i).2 + (p.lagCost + p.revCost) ≤ p.slack) :
    ∃ w t, Trace (harmonyProcess p) s w t ∧ shiftsOf w = List.ofFn shifts ∧
      t.gen = s.gen + k ∧ HarmonyRecover p t := by
  induction k generalizing s with
  | zero => exact ⟨[], s, .nil s, rfl, rfl, hs⟩
  | succ k ih =>
    let first := shifts ⟨0, Nat.zero_lt_succ k⟩
    obtain ⟨mid, hShift, hMid, hGenMid, _⟩ :=
      harmonyShiftReady p hH hs first.1 first.2 (hBounds ⟨0, Nat.zero_lt_succ k⟩)
    obtain ⟨w, u, hTr, hKeep, hGen, hRec⟩ := harmonyRestore p hH hMid
    obtain ⟨tail, t, hTail, hOrder, hGenT, hRecT⟩ :=
      ih hRec (fun i => shifts i.succ) (fun i => hBounds i.succ)
    refine ⟨.handoffShift first.1 first.2 :: (w ++ tail), t,
      .cons hShift (traceAppendIff.mpr ⟨u, hTr, hTail⟩), ?_, ?_, hRecT⟩
    · change first :: shiftsOf (w ++ tail) = List.ofFn shifts
      rw [hKeep, hOrder]
      exact (ofFnCons shifts).symm
    · rw [hGenT, hGen, hGenMid]
      exact (Nat.add_assoc s.gen 1 k).trans (congrArg (s.gen + ·) (Nat.add_comm 1 k))

/-- Both orders of two distinct budgeted shifts satisfy the same two-generation goal
from the same state. Their action words differ because their shift projections differ. -/
theorem harmonySwappedShiftsDistinct (p : WorldParams) (hH : FollowableHarmony p)
    {s : WorldState p.voiceCount} (hs : HarmonyRecover p s)
    (a b : EnvMode × Nat) (hne : a ≠ b)
    (ha : a.2 + (p.lagCost + p.revCost) ≤ p.slack)
    (hb : b.2 + (p.lagCost + p.revCost) ≤ p.slack) :
    let twoGenerations := fun w =>
      ∃ t, Trace (harmonyProcess p) s w t ∧ t.gen = s.gen + 2 ∧ HarmonyRecover p t
    ∃ w v, twoGenerations w ∧ twoGenerations v ∧
      shiftsOf w = [a, b] ∧ shiftsOf v = [b, a] ∧ w ≠ v := by
  intro twoGenerations
  have run (x y : EnvMode × Nat)
      (hx : x.2 + (p.lagCost + p.revCost) ≤ p.slack)
      (hy : y.2 + (p.lagCost + p.revCost) ≤ p.slack) :
      ∃ w, twoGenerations w ∧ shiftsOf w = [x, y] := by
    let shifts : Fin 2 → EnvMode × Nat := fun i => match i.val with
      | 0 => x
      | _ + 1 => y
    have bounds : ∀ i, (shifts i).2 + (p.lagCost + p.revCost) ≤ p.slack := by
      rintro ⟨_ | _, _⟩
      · exact hx
      · exact hy
    obtain ⟨w, t, hTr, hOrder, hGen, hRec⟩ := harmonyTraceForShifts p hH hs shifts bounds
    exact ⟨w, ⟨t, hTr, hGen, hRec⟩, hOrder⟩
  obtain ⟨w, hw, hAB⟩ := run a b ha hb
  obtain ⟨v, hv, hBA⟩ := run b a hb ha
  refine ⟨w, v, hw, hv, hAB, hBA, fun h => hne ?_⟩
  exact (List.cons.inj (hAB.symm.trans ((congrArg shiftsOf h).trans hBA))).1

/-- **Three-Way Separation (3/3).** The first three clauses transfer observations on
the identity probe `handoffWorldStep`. The shared response recovers the current mode.
The last clause uses the dynamics of `harmonyProcess` independently. It retains the
original generation-count interface. Use `harmonyTraceForShifts` to recover the order. -/
theorem followableHarmonyPreservesHandoffViability (p : WorldParams) (hH : FollowableHarmony p)
    (start : Range (WorldState p.voiceCount)) :
    let P := handoffWorldStep p.voiceCount
    let L := sensor P (trueModeObs (N := p.voiceCount))
    let R := sensor P (extractHarmonyArtifact p)
    (∀ X, Reach (histories L) start X → Covers L R X) ∧
    (∀ X, Reach (histories L) start X → Transfers (observed L) (observed R) X X) ∧
    (∀ X, Reach (histories L) start X →
      ∀ (V : Type) (e : V → Test Unit (WorldState p.voiceCount → Prop) V) (v : V),
        Gfp (unfoldTest (observed L) e) (v, X) →
        Gfp (unfoldTest (observed R) e) (v, X)) ∧
    Response.Shared (fun _ => True) (extractHarmonyArtifact p) safeHandoffAction ∧
    (∀ s₀ : WorldState p.voiceCount, HarmonyRecover p s₀ →
      ViabilityKernel (harmonyProcess p) (HarmonySafe p) s₀ ∧
      OpenFuture (harmonyProcess p) (HarmonySafe p) (HarmonyRecover p) s₀ ∧
      (∀ (k : Nat) (shifts : Fin k → EnvMode × Nat),
        (∀ i : Fin k, (shifts i).2 + (p.lagCost + p.revCost) ≤ p.slack) →
        ∃ w s_k, Trace (harmonyProcess p) s₀ w s_k ∧
          s_k.gen = s₀.gen + k ∧ HarmonyRecover p s_k)) := by
  intro P L R
  have hCovReach : ∀ X, Reach (histories L) start X → Covers L R X :=
    fun X _ => harmonyArtifactCoversMode p P X
  refine ⟨hCovReach,
    fun X hReach => fromCoverage L R start hCovReach hReach (fun _ h => h),
    (handoffIff L R start).mpr hCovReach,
    ⟨harmonySuccessorPolicy, fun _ _ => rfl⟩,
    fun s₀ hRec₀ => ?_⟩
  have hOpen := harmonyOpenFuture p hH hRec₀
  refine ⟨hOpen.toViabilityKernel, hOpen, fun _ shifts hBounds => ?_⟩
  obtain ⟨w, t, hTr, _, hGen, hRec⟩ := harmonyTraceForShifts p hH hRec₀ shifts hBounds
  exact ⟨w, t, hTr, hGen, hRec⟩

/-! ## Part III: Honest Counter-Regimes Where `FollowableHarmony` Loses (scope limit) -/

/-! ### 1. Stationary Race Loss by Cumulative Tax (`tax * t`) -/

/-- Stationary trajectories under fixed `.modeA` (no shift, no handoff): `RigidDogma` and
`OpaqueSuccess` pay zero slack/transparency tax, while `FollowableHarmony` pays `p.tax`. -/
def stationaryRigidTraj (p : WorldParams) (r₀ : Nat) : Nat → Nat
  | 0 => r₀
  | t + 1 => stationaryRigidTraj p r₀ t + p.peakYield - p.upkeepCost

def stationaryOpaqueTraj (p : WorldParams) (r₀ : Nat) : Nat → Nat
  | 0 => r₀
  | t + 1 => stationaryOpaqueTraj p r₀ t + p.peakYield - p.upkeepCost

def stationaryHarmonyTraj (p : WorldParams) (r₀ : Nat) : Nat → Nat
  | 0 => r₀
  | t + 1 => stationaryHarmonyTraj p r₀ t + p.peakYield - (p.upkeepCost + p.tax)

private theorem subAddRightCancel (a b c : Nat) (h : b + c ≤ a) :
    (a - (b + c)) + c = a - b := by
  rw [← subSub a b c]
  have hLe : c ≤ a - b := leSubOfAddLe (Nat.add_comm b c ▸ h)
  exact subAddCancel hLe

/-- **DE-30 Counter-Regime 1 (`followableTaxLosesStationaryRace`, `0` axioms):**
in a stationary regime (`modeA` forever, no shift/handoff) with `p.upkeepCost + p.tax ≤ p.peakYield`:
1. At every step `t`, `FollowableHarmony` trails both `RigidDogma` and `OpaqueSuccess` by
   exact cumulative tax `p.tax * t`;
2. Whenever `0 < p.tax`, both `RigidDogma` and `OpaqueSuccess` strictly dominate
   `FollowableHarmony` at every step `t + 1`. -/
theorem followableTaxLosesStationaryRace (p : WorldParams) (r₀ : Nat)
    (hCover : p.upkeepCost + p.tax ≤ p.peakYield) :
    (∀ t : Nat,
      stationaryHarmonyTraj p r₀ t + p.tax * t = stationaryRigidTraj p r₀ t ∧
      stationaryHarmonyTraj p r₀ t + p.tax * t = stationaryOpaqueTraj p r₀ t) ∧
    (0 < p.tax → ∀ t : Nat,
      stationaryHarmonyTraj p r₀ (t + 1) < stationaryRigidTraj p r₀ (t + 1) ∧
      stationaryHarmonyTraj p r₀ (t + 1) < stationaryOpaqueTraj p r₀ (t + 1)) := by
  have hUp : p.upkeepCost ≤ p.peakYield :=
    Nat.le_trans (Nat.le_add_right p.upkeepCost p.tax) hCover
  have hGap : ∀ t : Nat,
      stationaryHarmonyTraj p r₀ t + p.tax * t = stationaryRigidTraj p r₀ t := by
    intro t
    induction t with
    | zero =>
      change r₀ + p.tax * 0 = r₀
      rw [Nat.mul_zero, Nat.add_zero]
    | succ t ih =>
      unfold stationaryHarmonyTraj stationaryRigidTraj
      have hHLe : p.upkeepCost + p.tax ≤ stationaryHarmonyTraj p r₀ t + p.peakYield :=
        Nat.le_trans hCover (Nat.le_add_left p.peakYield _)
      have hRLe : p.upkeepCost ≤ stationaryRigidTraj p r₀ t + p.peakYield :=
        Nat.le_trans hUp (Nat.le_add_left p.peakYield _)
      have hEq1 : (stationaryHarmonyTraj p r₀ t + p.peakYield - (p.upkeepCost + p.tax)) +
          (p.tax * t + p.tax) =
          (stationaryHarmonyTraj p r₀ t + p.peakYield + p.tax * t) - p.upkeepCost := by
        calc
          (stationaryHarmonyTraj p r₀ t + p.peakYield - (p.upkeepCost + p.tax)) +
              (p.tax * t + p.tax)
            = ((stationaryHarmonyTraj p r₀ t + p.peakYield - (p.upkeepCost + p.tax)) + p.tax) +
                p.tax * t := by
              rw [Nat.add_comm (p.tax * t) p.tax, Nat.add_assoc]
          _ = (stationaryHarmonyTraj p r₀ t + p.peakYield - p.upkeepCost) + p.tax * t := by
              rw [subAddRightCancel (stationaryHarmonyTraj p r₀ t + p.peakYield)
                p.upkeepCost p.tax hHLe]
          _ = (stationaryHarmonyTraj p r₀ t + p.peakYield + p.tax * t) - p.upkeepCost := by
              have hLe1 : p.upkeepCost ≤ stationaryHarmonyTraj p r₀ t + p.peakYield :=
                Nat.le_trans hUp (Nat.le_add_left _ _)
              apply addRightCancel p.upkeepCost
              rw [Nat.add_right_comm _ (p.tax * t) p.upkeepCost, subAddCancel hLe1,
                subAddCancel (Nat.le_trans hLe1 (Nat.le_add_right _ _))]
      rw [Nat.mul_succ, hEq1]
      have hSumEq : stationaryHarmonyTraj p r₀ t + p.peakYield + p.tax * t =
          stationaryRigidTraj p r₀ t + p.peakYield := by
        rw [Nat.add_right_comm, ih]
      rw [hSumEq]
  have hRigEqOp : ∀ t : Nat,
      stationaryRigidTraj p r₀ t = stationaryOpaqueTraj p r₀ t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      unfold stationaryRigidTraj stationaryOpaqueTraj
      rw [ih]
  refine ⟨fun t => ⟨hGap t, (hRigEqOp t) ▸ hGap t⟩, fun hTax t => ?_⟩
  have hPos : 0 < p.tax * (t + 1) := Nat.mul_pos hTax (Nat.succ_pos t)
  have hLt : stationaryHarmonyTraj p r₀ (t + 1) <
      stationaryHarmonyTraj p r₀ (t + 1) + p.tax * (t + 1) :=
    Nat.lt_add_of_pos_right hPos
  have hLtR : stationaryHarmonyTraj p r₀ (t + 1) < stationaryRigidTraj p r₀ (t + 1) :=
    (hGap (t + 1)) ▸ hLt
  exact ⟨hLtR, (hRigEqOp (t + 1)) ▸ hLtR⟩

/-! ### 2. Excess Shock Defeats `FollowableHarmony` (`shock > slack`) -/

/-- `FollowableHarmony` process augmented with an external shock of magnitude `shock`. -/
def shockedHarmonyProcess (p : WorldParams) (shock : Nat) :
    Process (WorldState p.voiceCount) Bool where
  step s hit t :=
    match hit with
    | false => harmonyStep p s .operate t
    | true =>
        t = {
          gen := s.gen
          reserve := s.reserve - shock
          mode := s.mode
          policy := s.policy
          privKey := s.privKey
          surfaceScore := s.surfaceScore
          pendingShift := true
          revPortOpen := s.revPortOpen
          discrepancy := s.discrepancy
        }

/-- **DE-30 Counter-Regime 2 (`followableDefeatedByExcessShock`, `0` axioms):**
when a sudden shock exceeds `FollowableHarmony`'s slack (`p.slack < shock`) and `0 < p.floor`,
from the tight `HarmonyRecover` baseline `s₀.reserve = p.floor + p.slack`, `FollowableHarmony`
drops strictly below `p.floor` in one shock and exits `ViabilityKernel`. -/
theorem followableDefeatedByExcessShock (p : WorldParams) (hH : FollowableHarmony p)
    (shock : Nat) (hExcess : p.slack < shock) (m : EnvMode) :
    let s₀ := harmonyInitState p m
    ∃ s₁, (shockedHarmonyProcess p shock).step s₀ true s₁ ∧
      s₁.reserve < p.floor ∧
      ¬ ViabilityKernel (shockedHarmonyProcess p shock) (HarmonySafe p) s₀ := by
  intro s₀
  let s₁ : WorldState p.voiceCount := {
    gen := s₀.gen
    reserve := s₀.reserve - shock
    mode := s₀.mode
    policy := s₀.policy
    privKey := s₀.privKey
    surfaceScore := s₀.surfaceScore
    pendingShift := true
    revPortOpen := s₀.revPortOpen
    discrepancy := s₀.discrepancy
  }
  have hStep : (shockedHarmonyProcess p shock).step s₀ true s₁ := rfl
  have hLt : s₁.reserve < p.floor := by
    change (p.floor + p.slack) - shock < p.floor
    cases Nat.lt_or_ge (p.floor + p.slack) shock with
    | inl hBig =>
      rw [subEqZeroOfLe (Nat.le_of_lt hBig)]
      exact hH.floorPos
    | inr hSmall =>
      have hAdd : (p.floor + p.slack) - shock + shock < p.floor + shock := by
        rw [subAddCancel hSmall]
        exact Nat.add_lt_add_left hExcess p.floor
      exact ltOfAddLtAddLeft (Nat.add_comm _ shock ▸
        (Nat.add_comm p.floor shock ▸ hAdd))
  refine ⟨s₁, hStep, hLt, fun hViab => ?_⟩
  have hSafe := hViab s₁ (Reach.ofStep hStep)
  exact Nat.not_lt_of_ge hSafe.1 hLt

/-! ### 3. Emergency Mobilization Gap (`lagCost + revCost > deadline`) -/

/-- State for the acute emergency mobilization race between pre-committed `CentralCommand`
(zero listening lag) and decentralized `FollowableHarmony` (requiring `delay = lagCost + revCost`
steps before engaging). -/
structure EmergencyState where
  stepIdx : Nat
  reserve : Nat
  engaged : Bool

def emergencySafe (floor : Nat) (s : EmergencyState) : Prop :=
  floor ≤ s.reserve

/-- Pre-committed `CentralCommand`: acts immediately at `t = 0` (`engaged = true`), stopping
unmitigated emergency drain without waiting for consensus/listening lag. -/
def centralCommandStepFn (s : EmergencyState) : EmergencyState :=
  { stepIdx := s.stepIdx + 1, reserve := s.reserve, engaged := true }

def centralCommandProcess : Process EmergencyState Unit :=
  detProcess centralCommandStepFn

/-- Decentralized `FollowableHarmony` emergency response: spends `delay = lagCost + revCost`
steps in listening + port revision before `engaged` flips to `true`, draining `1` unit of
emergency headroom per unengaged step. -/
def delayedHarmonyStepFn (delay : Nat) (s : EmergencyState) : EmergencyState :=
  if s.stepIdx < delay then
    { stepIdx := s.stepIdx + 1, reserve := s.reserve - 1, engaged := false }
  else
    { stepIdx := s.stepIdx + 1, reserve := s.reserve, engaged := true }

def delayedHarmonyProcess (delay : Nat) : Process EmergencyState Unit :=
  detProcess (delayedHarmonyStepFn delay)

private theorem centralCommandIterReserve (s₀ : EmergencyState) :
    ∀ k : Nat, (iterMap centralCommandStepFn k s₀).reserve = s₀.reserve
  | 0 => rfl
  | k + 1 => by
    rw [iterMapSuccApply]
    exact centralCommandIterReserve s₀ k

private def centralCommandRun (s₀ : EmergencyState) : Run centralCommandProcess where
  state n := iterMap centralCommandStepFn n s₀
  act _ := ()
  step n := iterMapSuccApply centralCommandStepFn n s₀

private theorem traceCentralCommandEq (s₀ : EmergencyState) :
    ∀ {w : List Unit} {u : EmergencyState},
      Trace centralCommandProcess s₀ w u → u = iterMap centralCommandStepFn w.length s₀
  | [], _, hTr => (traceNilIff.mp hTr).symm
  | _ :: ws, u, hTr => by
    obtain ⟨m, hStep, rest⟩ := traceConsIff.mp hTr
    have hm : m = centralCommandStepFn s₀ := hStep
    subst hm
    have ih := traceCentralCommandEq (centralCommandStepFn s₀) rest
    have hNext : iterMap centralCommandStepFn (ws.length + 1) s₀ =
        iterMap centralCommandStepFn ws.length (centralCommandStepFn s₀) := rfl
    change u = iterMap centralCommandStepFn (ws.length + 1) s₀
    rw [hNext]
    exact ih

private theorem delayedHarmonyIterBefore (delay r₀ : Nat) :
    ∀ k : Nat, k ≤ delay →
      iterMap (delayedHarmonyStepFn delay) k ⟨0, r₀, false⟩ = ⟨k, r₀ - k, false⟩
  | 0, _ => rfl
  | k + 1, hk => by
    rw [iterMapSuccApply, delayedHarmonyIterBefore delay r₀ k (Nat.le_of_succ_le hk)]
    dsimp only [delayedHarmonyStepFn]
    have hLt : k < delay := hk
    rw [itePos' hLt, subSub r₀ k 1]

private def delayedHarmonyRun (delay : Nat) (s₀ : EmergencyState) :
    Run (delayedHarmonyProcess delay) where
  state n := iterMap (delayedHarmonyStepFn delay) n s₀
  act _ := ()
  step n := iterMapSuccApply (delayedHarmonyStepFn delay) n s₀

/-- **DE-30 Counter-Regime 3 (`followableDefeatedByEmergencyMobilizationGap`, `0` axioms):**
when an acute emergency leaves headroom `deadline` (`s₀.reserve = p.floor + deadline`, `0 < p.floor`)
and `deadline < p.lagCost + p.revCost`, pre-committed `CentralCommand` (`0` listening lag) stays inside
`ViabilityKernel` forever while decentralized `FollowableHarmony` (`delay = p.lagCost + p.revCost`)
drains past `deadline`, breaches `p.floor` via `Dao.Core.Dissipation.Deadlines.lateMarginBreach`, and exits
`ViabilityKernel`. -/
theorem followableDefeatedByEmergencyMobilizationGap (p : WorldParams)
    (hFloorPos : 0 < p.floor) (deadline : Nat)
    (hTooSlow : deadline < p.lagCost + p.revCost) :
    let delay := p.lagCost + p.revCost
    let s₀ : EmergencyState := ⟨0, p.floor + deadline, false⟩
    ViabilityKernel centralCommandProcess (emergencySafe p.floor) s₀ ∧
    (iterMap (delayedHarmonyStepFn delay) (deadline + 1) s₀).reserve < p.floor ∧
    ¬ ViabilityKernel (delayedHarmonyProcess delay) (emergencySafe p.floor) s₀ := by
  intro delay s₀
  have hCentralViab : ViabilityKernel centralCommandProcess (emergencySafe p.floor) s₀ := by
    rintro t ⟨w, hTr⟩
    rw [traceCentralCommandEq s₀ hTr]
    dsimp only [emergencySafe]
    rw [centralCommandIterReserve s₀ w.length]
    exact Nat.le_add_right p.floor deadline
  have hHead : s₀.reserve - p.floor < deadline + 1 := by
    change (p.floor + deadline) - p.floor < deadline + 1
    rw [addSubCancelLeft p.floor deadline]
    exact Nat.lt_succ_self deadline
  have hBreach : s₀.reserve - (deadline + 1) < p.floor :=
    lateMarginBreach hFloorPos (Nat.le_add_right p.floor deadline) hHead
  have hAtDead : iterMap (delayedHarmonyStepFn delay) (deadline + 1) s₀ =
      ⟨deadline + 1, s₀.reserve - (deadline + 1), false⟩ :=
    delayedHarmonyIterBefore delay (p.floor + deadline) (deadline + 1) hTooSlow
  have hLt : (iterMap (delayedHarmonyStepFn delay) (deadline + 1) s₀).reserve < p.floor := by
    rw [hAtDead]
    exact hBreach
  refine ⟨hCentralViab, hLt, fun hViab => ?_⟩
  let rD := delayedHarmonyRun delay s₀
  have hReach : Reach (delayedHarmonyProcess delay) s₀ (rD.state (deadline + 1)) :=
    Nat.zero_add (deadline + 1) ▸ rD.reach 0 (deadline + 1)
  have hSafe : p.floor ≤ (rD.state (deadline + 1)).reserve := hViab _ hReach
  exact Nat.not_lt_of_ge hSafe hLt

/-! ## Part IV: `独 ⊭` Normative Boundary (`followabilityDoesNotEntailWillingness`) -/

/-- A bundle of dynamical facts about minimax comma sharing (`F5`) and generational openness
(`F1–F4`, `ViabilityKernel`, `OpenFuture`). -/
structure DynamicsBundle where
  params : WorldParams
  harmony : FollowableHarmony params
  initMode : EnvMode

/-- The normative argument uses minimax comma sharing, `ViabilityKernel` and `OpenFuture`
at the initial state. It needs no claim about information transfer. -/
def DynamicsHolds (d : DynamicsBundle) : Prop :=
  (∀ e : Fin d.params.voiceCount → Nat,
    voiceSum d.params.voiceCount e = d.params.commaTotal →
    0 < d.params.commaTotal →
    (d.params.commaTotal + d.params.voiceCount - 1) / d.params.voiceCount ≤
      voiceMax d.params.voiceCount e) ∧
  voiceMax d.params.voiceCount (balancedAlloc d.params.voiceCount d.params.commaTotal) ≤
    d.params.voiceCap ∧
  ViabilityKernel (harmonyProcess d.params) (HarmonySafe d.params)
    (harmonyInitState d.params d.initMode) ∧
  OpenFuture (harmonyProcess d.params) (HarmonySafe d.params)
    (HarmonyRecover d.params) (harmonyInitState d.params d.initMode)

theorem dynamicsHoldsOfBundle (d : DynamicsBundle) :
    DynamicsHolds d := by
  have hOpen := harmonyOpenFuture d.params d.harmony
    (harmonyInitRecover d.params d.harmony d.initMode)
  refine ⟨fun e hSum hC =>
      (minimaxDiscrepancyLowerBound d.params.voiceCount d.params.commaTotal
        d.harmony.voicesGeTwo hC e hSum).1,
    (balancedCommaPreservesCap d.params.voiceCount d.params.commaTotal d.params.voiceCap
      d.harmony.voicesGeTwo d.harmony.commaCapFeasible).2.2.2,
    hOpen.toViabilityKernel, hOpen⟩

/-- Evaluative / volitional choice parameter (`愿`): choosing to follow `F1–F5` and share the
comma vs offloading the wolf-fifth onto a weak party vs refusing to follow. -/
inductive WillChoice where
  | followAndShare : WillChoice
  | offloadWolfFifth : WillChoice
  | refuseToFollow : WillChoice

/-- Normative target (`立`): choosing to follow and fairly share irreducible discrepancy. -/
def WillingToFollowAndShare : WillChoice → Prop
  | .followAndShare => True
  | .offloadWolfFifth => False
  | .refuseToFollow => False

/-- Dynamical law viewed as a relation `(d : DynamicsBundle) → (v : WillChoice) → Prop`.
Independent of the normative choice `v : WillChoice` (`ParamIndep`). -/
def harmonyDynamicsLaw : DynamicsBundle → WillChoice → Prop :=
  fun d _ => DynamicsHolds d

/-- Concrete witness parameters instantiating `FollowableHarmony` (`N = 4, H = 5, cap = 2`,
where `(5 + 4 - 1)/4 = 2 ≤ cap < 5 = H`). -/
def witnessWorldParams : WorldParams where
  floor := 10
  peakYield := 6
  offPeakYield := 2
  upkeepCost := 3
  tax := 1
  lagCost := 1
  revCost := 1
  slack := 4
  commaTotal := 5
  voiceCount := 4
  voiceCap := 2

def witnessFollowableHarmony : FollowableHarmony witnessWorldParams where
  floorPos := Nat.succ_pos 9
  voicesGeTwo := Nat.le_refl 4 |> Nat.le_trans (Nat.le_succ 3) |> Nat.le_trans (Nat.le_succ 2)
  commaCapFeasible := Nat.le_refl 2
  slackCoversLagRev := Nat.le_trans (Nat.le_refl 2) (Nat.le_succ 2 |> fun h => Nat.le_trans h (Nat.le_succ 3))
  surplusCoversTax := Nat.lt_succ_of_le (Nat.le_succ 4)
  offPeakDeficit := Nat.lt_succ_self 2

def witnessDynamicsBundle : DynamicsBundle where
  params := witnessWorldParams
  harmony := witnessFollowableHarmony
  initMode := .modeA

/-- **Part IV (`独 ⊭` Normative Boundary, `followabilityDoesNotEntailWillingness`, `0` axioms):**
instantiates `Dao.Core.Kernel.Boundaries.ParamIndep.notEntails` and `ParamIndep.cannotEntail`:
1. `harmonyDynamicsLaw` is parameter-independent of `WillChoice` (`ParamIndep`);
2. `witnessDynamicsBundle` satisfies `DynamicsHolds` and admits offloading the wolf-fifth
   (`wolfFifthConcentrationBreachesCap`, breaching `voiceCap = 2 < 5 = commaTotal`) while
   violating `WillingToFollowAndShare .offloadWolfFifth`;
3. Consequently, no universal entailment `∀ d v, harmonyDynamicsLaw d v → WillingToFollowAndShare v`
   can hold, and assuming such an entailment yields `¬ harmonyDynamicsLaw d v` everywhere. -/
theorem followabilityDoesNotEntailWillingness :
    ParamIndep harmonyDynamicsLaw ∧
    DynamicsHolds witnessDynamicsBundle ∧
    (harmonyDynamicsLaw witnessDynamicsBundle .offloadWolfFifth ∧
      ¬ WillingToFollowAndShare .offloadWolfFifth) ∧
    (voiceMax witnessWorldParams.voiceCount
        (wolfFifthAlloc witnessWorldParams.voiceCount witnessWorldParams.commaTotal
          ⟨0, Nat.zero_lt_succ 3⟩) = witnessWorldParams.commaTotal ∧
      witnessWorldParams.voiceCap <
        voiceMax witnessWorldParams.voiceCount
          (wolfFifthAlloc witnessWorldParams.voiceCount witnessWorldParams.commaTotal
            ⟨0, Nat.zero_lt_succ 3⟩)) ∧
    ¬ (∀ d v, harmonyDynamicsLaw d v → WillingToFollowAndShare v) ∧
    ((∀ d v, harmonyDynamicsLaw d v → WillingToFollowAndShare v) →
      ∀ (d : DynamicsBundle) (v : WillChoice), ¬ harmonyDynamicsLaw d v) := by
  have hInd : ParamIndep harmonyDynamicsLaw :=
    paramIndepOfDynamics DynamicsHolds
  have hDyn : DynamicsHolds witnessDynamicsBundle :=
    dynamicsHoldsOfBundle witnessDynamicsBundle
  have hNoWill : ¬ WillingToFollowAndShare .offloadWolfFifth := fun h => h
  have hWolf := wolfFifthConcentrationBreachesCap
    witnessWorldParams.voiceCount witnessWorldParams.commaTotal witnessWorldParams.voiceCap
    witnessFollowableHarmony.voicesGeTwo ⟨0, Nat.zero_lt_succ 3⟩
    (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_succ 2) (Nat.le_succ 3)))
  refine ⟨hInd, hDyn, ⟨hDyn, hNoWill⟩, ⟨hWolf.2.1, hWolf.2.2.2.1⟩,
    hInd.cannotEntail (v := .offloadWolfFifth) hDyn hNoWill,
    fun entails d v => hInd.notEntails entails hNoWill⟩

end Dao.Alignment.Theory.GenerationalHandoff
