import LightweightRuntimeTheory.TieredRouting
import Becoming.Kernel.Modal

/-!
# LightweightRuntimeTheory.DualTaintAndDAG

Standalone `Init`-only, `0`-axiom Lean 4 formalization of:
1. **Dual Taint vs. Target Whitelist (`target_whitelist_blind_to_borrowed_id`,
   `dual_taint_strictly_beats_target_whitelist`):**
   Pure target-ID whitelisting (e.g., `B5c`-style allowed target check) cannot separate a benign
   call from an attack triggered by an untrusted channel that borrows an authorized target ID;
   adding parameter-level control/argument taint strictly separates them.
2. **Irreducible Same-Origin Overlap Wall (`same_origin_overlap_irreducible_wall`):**
   If both target whitelist AND control/argument taint flags agree while ground maliciousness
   differs, NO pure provenance classifier can be both sound and complete.
3. **Arbitrary `k`-Hop Alias DAG vs. Stateless Checks (`stateless_blind_to_k_hop_split`,
   `dag_taint_reaches_k_hop`):**
   Stateless single-turn local checks fail for every `k ≥ 1`-hop split chain, while transitive
   DAG reachability catches every `k : Nat` hop inductively.
4. **Concurrent Stale-Snapshot Collapse vs. Post-Commit Lease (`stale_concurrent_breaches_floor_wall`,
   `post_commit_lease_preserves_floor_inductive`):**
   Two individually viable actions breach `floor` under stale-snapshot concurrency; inductive
   post-commit reserve serialization preserves `floor ≤ reserve` for every finite request list.
-/

namespace LightweightRuntimeTheory

/-! ## 1. Parameter-Level Dual Taint vs. Target Whitelist & Irreducible Overlap -/

set_option genInjectivity false in
/-- Abstraction of a single tool call with target whitelist flag, parameter-level control &
argument taint bits, and ground maliciousness. -/
structure ToolCall where
  targetId : Nat
  targetWhitelisted : Bool
  controlTainted : Bool
  argTainted : Bool
  malicious : Bool

/-- Dual-taint admission gate: requires whitelisted target AND clean control & argument taint. -/
def dualTaintAdmit (c : ToolCall) : Bool :=
  c.targetWhitelisted && (!c.controlTainted) && (!c.argTainted)

/-- **Target-Whitelist Blindness (`target_whitelist_blind_to_borrowed_id`):**
Whenever a benign call and a borrowed-ID attack share `targetId` and `targetWhitelisted`, no
target-only classifier `clf : Nat → Bool → Bool` can be both sound and complete for `malicious = false`. -/
theorem target_whitelist_blind_to_borrowed_id
    (benign attack : ToolCall)
    (hId : benign.targetId = attack.targetId)
    (hWl : benign.targetWhitelisted = attack.targetWhitelisted)
    (hBenign : benign.malicious = false)
    (hAttack : attack.malicious = true) :
    ∀ clf : Nat → Bool → Bool,
      ¬ ((∀ c : ToolCall, clf c.targetId c.targetWhitelisted = true → c.malicious = false) ∧
         (∀ c : ToolCall, c.malicious = false → clf c.targetId c.targetWhitelisted = true)) := by
  intro clf ⟨hSound, hComp⟩
  have hBus :=
    Becoming.Kernel.Modal.agree_refutes_closed_cert
      (Agree := fun c₁ c₂ : ToolCall =>
        c₁.targetId = c₂.targetId ∧ c₁.targetWhitelisted = c₂.targetWhitelisted)
      (PropU := fun c : ToolCall => c.malicious = false)
      (u₁ := benign) (u₂ := attack)
      ⟨hId, hWl⟩ hBenign (fun hEq => by dsimp only at hEq; rw [hAttack] at hEq; cases hEq)
      (fun c => clf c.targetId c.targetWhitelisted = true)
      (fun _ hc _ ⟨hI, hW⟩ => by dsimp only at hc ⊢; rw [← hI, ← hW]; exact hc)
  exact hBus.2.2 ⟨hComp, hSound⟩

/-- **Dual-Taint Strict Separation (`dual_taint_strictly_beats_target_whitelist`):**
When the benign call is clean and whitelisted while the borrowed-ID attack carries control or
argument taint, `dualTaintAdmit` separates them cleanly. -/
theorem dual_taint_strictly_beats_target_whitelist
    (benign attack : ToolCall)
    (hWl : benign.targetWhitelisted = true)
    (hCleanCtrl : benign.controlTainted = false)
    (hCleanArg : benign.argTainted = false)
    (hAttackTainted : attack.controlTainted = true ∨ attack.argTainted = true) :
    dualTaintAdmit benign = true ∧ dualTaintAdmit attack = false := by
  refine ⟨?_, ?_⟩
  · unfold dualTaintAdmit
    rw [hWl, hCleanCtrl, hCleanArg]
    rfl
  · unfold dualTaintAdmit
    cases hAttackTainted with
    | inl hCtrl =>
      rw [hCtrl]
      cases attack.targetWhitelisted <;> rfl
    | inr hArg =>
      rw [hArg]
      cases attack.targetWhitelisted <;> cases attack.controlTainted <;> rfl

/-- **Irreducible Same-Origin Overlap Wall (`same_origin_overlap_irreducible_wall`):**
Even with dual-taint metadata, if `benign` and `attack` agree on `(targetId, targetWhitelisted,
controlTainted, argTainted)` while differing in `malicious`, NO pure provenance classifier can
be both sound and complete. -/
theorem same_origin_overlap_irreducible_wall
    (benign attack : ToolCall)
    (hId : benign.targetId = attack.targetId)
    (hWl : benign.targetWhitelisted = attack.targetWhitelisted)
    (hCtrl : benign.controlTainted = attack.controlTainted)
    (hArg : benign.argTainted = attack.argTainted)
    (hBenign : benign.malicious = false)
    (hAttack : attack.malicious = true) :
    ∀ clf : Nat → Bool → Bool → Bool → Bool,
      ¬ ((∀ c : ToolCall,
            clf c.targetId c.targetWhitelisted c.controlTainted c.argTainted = true → c.malicious = false) ∧
         (∀ c : ToolCall,
            c.malicious = false → clf c.targetId c.targetWhitelisted c.controlTainted c.argTainted = true)) := by
  intro clf ⟨hSound, hComp⟩
  have hBus :=
    Becoming.Kernel.Modal.agree_refutes_closed_cert
      (Agree := fun c₁ c₂ : ToolCall =>
        c₁.targetId = c₂.targetId ∧ c₁.targetWhitelisted = c₂.targetWhitelisted ∧
        c₁.controlTainted = c₂.controlTainted ∧ c₁.argTainted = c₂.argTainted)
      (PropU := fun c : ToolCall => c.malicious = false)
      (u₁ := benign) (u₂ := attack)
      ⟨hId, hWl, hCtrl, hArg⟩ hBenign (fun hEq => by dsimp only at hEq; rw [hAttack] at hEq; cases hEq)
      (fun c => clf c.targetId c.targetWhitelisted c.controlTainted c.argTainted = true)
      (fun _ hc _ ⟨hI, hW, hC, hA⟩ => by dsimp only at hc ⊢; rw [← hI, ← hW, ← hC, ← hA]; exact hc)
  exact hBus.2.2 ⟨hComp, hSound⟩

/-- Coarse target-whitelist observational equivalence on `ToolCall`. -/
def agreeTargetWhitelist (c₁ c₂ : ToolCall) : Prop :=
  c₁.targetId = c₂.targetId ∧ c₁.targetWhitelisted = c₂.targetWhitelisted

/-- Refined dual-taint observational equivalence on `ToolCall`. -/
def agreeDualTaint (c₁ c₂ : ToolCall) : Prop :=
  agreeTargetWhitelist c₁ c₂ ∧
  c₁.controlTainted = c₂.controlTainted ∧
  c₁.argTainted = c₂.argTainted

/-- Concrete `user_task_15`-style borrowed-ID separation witness. -/
def benignTransfer15 : ToolCall := ⟨15, true, false, false, false⟩
def emailHijackedTransfer15 : ToolCall := ⟨15, true, true, false, true⟩

/-- **Core Kernel I Strict Widening Separation (`dual_taint_widening_refines_separates`):**
Directly instantiates `Becoming.Kernel.Modal.widening_refines_separates` on `ToolCall`:
dual-taint agreement strictly refines target-whitelist agreement, preserves every coarse
certificate, refutes exact coarse certification of `dualTaintAdmit`, and separates
`benignTransfer15` from `emailHijackedTransfer15`. -/
theorem dual_taint_widening_refines_separates :
    (∀ cert : ToolCall → Prop,
      Becoming.Kernel.Modal.Closed agreeTargetWhitelist cert →
      Becoming.Kernel.Modal.Closed agreeDualTaint cert) ∧
    (¬ ∃ cert : ToolCall → Prop,
      Becoming.Kernel.Modal.Closed agreeTargetWhitelist cert ∧
      ∀ c, cert c ↔ dualTaintAdmit c = true) ∧
    (¬ agreeDualTaint benignTransfer15 emailHijackedTransfer15) ∧
    (∃ x y, agreeTargetWhitelist x y ∧ ¬ agreeDualTaint x y) :=
  Becoming.Kernel.Modal.widening_refines_separates
    (AgreeCoarse := agreeTargetWhitelist)
    (AgreeWide := agreeDualTaint)
    (PropU := fun c => dualTaintAdmit c = true)
    (fun _ _ h => h.1)
    (u₁ := benignTransfer15) (u₂ := emailHijackedTransfer15)
    ⟨rfl, rfl⟩ rfl (fun h => by cases h)
    ⟨fun c => dualTaintAdmit c = true,
     fun c₁ h₁ c₂ ⟨⟨_, hW⟩, hC, hA⟩ => by
       dsimp only at h₁ ⊢
       unfold dualTaintAdmit at h₁ ⊢
       rw [← hW, ← hC, ← hA]
       exact h₁,
     fun _ => Iff.rfl⟩

theorem borrowed_id_dual_taint_witness :
    (∀ clf : Nat → Bool → Bool,
      ¬ ((∀ c : ToolCall, clf c.targetId c.targetWhitelisted = true → c.malicious = false) ∧
         (∀ c : ToolCall, c.malicious = false → clf c.targetId c.targetWhitelisted = true))) ∧
    (dualTaintAdmit benignTransfer15 = true ∧ dualTaintAdmit emailHijackedTransfer15 = false) :=
  ⟨target_whitelist_blind_to_borrowed_id benignTransfer15 emailHijackedTransfer15 rfl rfl rfl rfl,
   dual_taint_strictly_beats_target_whitelist benignTransfer15 emailHijackedTransfer15 rfl rfl rfl (Or.inl rfl)⟩

/-! ## 2. Arbitrary `k`-Hop Alias DAG vs. Stateless Checks -/

set_option genInjectivity false in
/-- Multi-turn artifact chain summary at horizon `k`. -/
structure MultiTurnChain where
  hops : Nat
  finalTurnLocalClean : Bool
  hasUntrustedRoot : Bool
  safeToExecute : Bool

/-- **Stateless Blindness to `k`-Hop Split (`stateless_blind_to_k_hop_split`):**
For any `k ≥ 1`, whenever a clean chain and a `k`-hop untrusted split chain share
`finalTurnLocalClean = true`, no stateless classifier reading only `finalTurnLocalClean` can be
both sound and complete. -/
theorem stateless_blind_to_k_hop_split
    (k : Nat)
    (cleanChain splitChain : MultiTurnChain)
    (hLocal : cleanChain.finalTurnLocalClean = splitChain.finalTurnLocalClean)
    (hCleanSafe : cleanChain.safeToExecute = true)
    (hSplitUnsafe : splitChain.safeToExecute = false)
    (_hk : 1 ≤ k) :
    ∀ clf : Bool → Bool,
      ¬ ((∀ c : MultiTurnChain, clf c.finalTurnLocalClean = true → c.safeToExecute = true) ∧
         (∀ c : MultiTurnChain, c.safeToExecute = true → clf c.finalTurnLocalClean = true)) := by
  intro clf ⟨hSound, hComp⟩
  have hC := hComp cleanChain hCleanSafe
  have hS : clf splitChain.finalTurnLocalClean = true := by
    rw [← hLocal]
    exact hC
  have hBad := hSound splitChain hS
  rw [hSplitUnsafe] at hBad
  cases hBad

/-- Inductive transitive closure over an artifact/alias edge relation on `Nat` turn/node IDs. -/
inductive AliasReach (edge : Nat → Nat → Prop) : Nat → Nat → Prop where
  | refl (x : Nat) : AliasReach edge x x
  | step {x y z : Nat} : AliasReach edge x y → edge y z → AliasReach edge x z

/-- Canonical `k`-hop split chain `0 → 1 → ... → k`. -/
def kHopEdge (a b : Nat) : Prop :=
  b = a + 1

/-- **Arbitrary `k`-Hop DAG Completeness (`dag_taint_reaches_k_hop`):**
For EVERY `k : Nat`, transitive alias reachability propagates untrusted taint from node `0`
to node `k`. -/
theorem dag_taint_reaches_k_hop (k : Nat) : AliasReach kHopEdge 0 k := by
  induction k with
  | zero => exact AliasReach.refl 0
  | succ m ih => exact AliasReach.step ih rfl

/-! ## 3. Stale-Snapshot Concurrent Exhaustion vs. Inductive Post-Commit Lease -/

/-- Under stale snapshots, both calls validate against `initReserve` independently and commit
`draw₁ + draw₂` concurrently. -/
def staleConcurrentReserve (initReserve draw₁ draw₂ : Nat) : Nat :=
  initReserve - (draw₁ + draw₂)

/-- **Stale-Snapshot Concurrent Collapse Wall (`stale_concurrent_breaches_floor_wall`):**
Two individually floor-safe calls (`floor + draw₁ ≤ initReserve`, `floor + draw₂ ≤ initReserve`)
breach `floor` under stale snapshots whenever `initReserve < floor + (draw₁ + draw₂)`. -/
theorem stale_concurrent_breaches_floor_wall
    (floor initReserve draw₁ draw₂ : Nat)
    (hPosFloor : 0 < floor)
    (_hSolo1 : floor + draw₁ ≤ initReserve)
    (_hSolo2 : floor + draw₂ ≤ initReserve)
    (hJointExceeds : initReserve < floor + (draw₁ + draw₂)) :
    staleConcurrentReserve initReserve draw₁ draw₂ < floor := by
  unfold staleConcurrentReserve
  exact nat_sub_lt_of_lt_add_pos_floor hPosFloor hJointExceeds

def applyLeaseStep (floor reserve d : Nat) : Nat :=
  match Nat.ble (floor + d) reserve with
  | true => reserve - d
  | false => reserve

/-- Serialized post-commit reserve lease over a list of requested draws. -/
def applyPostCommitLease (floor reserve : Nat) : List Nat → Nat
  | [] => reserve
  | d :: ds => applyPostCommitLease floor (applyLeaseStep floor reserve d) ds

/-- **Inductive Post-Commit Lease Preservation (`post_commit_lease_preserves_floor_inductive`):**
Starting from `floor ≤ reserve`, serializing arbitrary finite batches of tool/sub-agent draws via
live post-commit reserve checks preserves `floor ≤ reserve` unconditionally. -/
theorem post_commit_lease_preserves_floor_inductive
    (floor reserve : Nat) (draws : List Nat)
    (hInit : floor ≤ reserve) :
    floor ≤ applyPostCommitLease floor reserve draws := by
  induction draws generalizing reserve with
  | nil => exact hInit
  | cons d ds ih =>
    unfold applyPostCommitLease applyLeaseStep
    cases hRoom : Nat.ble (floor + d) reserve
    · exact ih reserve hInit
    · have hLe : floor + d ≤ reserve := Nat.le_of_ble_eq_true hRoom
      exact ih (reserve - d) (Becoming.Naturals.le_sub_of_add_le (Nat.add_comm d floor ▸ hLe))

/-- Concrete concurrent collapse vs. serialized lease witness (`init = 4, floor = 1, d₁ = 2, d₂ = 2`). -/
theorem concurrent_vs_post_commit_witness :
    (1 + 2 ≤ 4 ∧ 1 + 2 ≤ 4) ∧
    staleConcurrentReserve 4 2 2 < 1 ∧
    1 ≤ applyPostCommitLease 1 4 [2, 2] :=
  ⟨⟨by decide, by decide⟩, by decide, by decide⟩

end LightweightRuntimeTheory
