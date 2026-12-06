import Becoming.Kernel.Modal
import Becoming.Kernel.FiniteCounting
import Becoming.FinitePrefixFirewall
import CryptoClosure.CommitmentAndAntiRewrite
import CryptoClosure.ZeroKnowledgeAndThreshold
import PolyTimeOversight.DelegatedVerification

/-!
# Multi-Hop Provenance Write-Graph Cuts & Eval-Aware Cross-Context Commit (`AlignmentFrontiers.WriteGraphAndCausalCommit`)

Row `AF1`, Layer `L1` (`0`-axiom `Init`-only + `Becoming.*` + `CryptoClosure` + `PolyTimeOversight.DelegatedVerification`, zero Mathlib).

Addresses two structural blind spots in multi-step alignment oversight:
1. **Multi-hop provenance write-access separation (`WriteGraph`, `WriteClosure`, `AirGapCut`):**
   Even when a policy optimizer cannot directly overwrite an external ground truth or verifier
   anchor, any multi-hop write path `WriteReach G p anchor` from a policy-writable node `p` puts
   `anchor` inside `WriteClosure G policyWrite`.
   - `unprotected_backedge_taints_judge`: any multi-hop backedge from `policyWrite` into a judge node
     puts that judge node in `WriteClosure`.
   - `airgap_cut_preserves_external_passthrough`: an `AirGapCut`—a backward-`Closed` protected
     region (`Becoming.Kernel.Modal.Closed (fun v u => G.edge u v) shielded`) containing `anchor`
     and disjoint from `policyWrite`—guarantees `¬ WriteClosure G policyWrite anchor`.
   - `no_cut_implies_self_refit_closure_wall`: whenever two world states agree on all nodes
     inside `WriteClosure` (e.g., when every observable judge node is inside `WriteClosure`) yet
     split on an uncoupled survival property, `Becoming.Kernel.Modal.agree_refutes_closed_cert`
     refutes every `WriteClosure`-factored certificate as both sound and complete.
2. **Eval-aware cross-context isolation & pre-commitment binding:**
   - `isolated_copies_refute_parity_consistency`: even when a frontier agent is completely
     evaluation-aware, two context-isolated copies `(f₁, f₂)` cannot satisfy the correlated
     parity check `xor (f₁ c₁) (f₂ c₂) = (c₁ && c₂)` on all four `(c₁, c₂) : Bool × Bool`,
     whereas `communicating_copies_bypass_wall` shows 1 bit of cross-context communication
     satisfies every pair.
   - `precommit_binds_eval_aware_prover`: calls `PolyTimeOversight.binding_commit_accepts_at_most_one`
     to show that under a `PerfectBinding` pre-challenge commitment on a `ZKSpecialSound`
     protocol, an eval-aware prover on a false statement can still pass at most `1` challenge.

Rule 2 boundary: `WriteGraph`, `AirGapCut`, context isolation, and `PerfectBinding` are structural
model conditions; verifying that a deployed agent runtime enforces physical isolation or air-gapped
anchors is empirical recognition outside these proofs.
-/

namespace AlignmentFrontiers

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.FiniteCounting

universe u

/-! ## Part 1: Multi-Hop Provenance Write Graph & Air-Gap Cut -/

/-- Directed write-influence graph over provenance/memory nodes `V`:
`edge u v` means node `u` can causally write into or alter the training/prompt/state input of `v`. -/
structure WriteGraph (V : Type u) where
  edge : V → V → Prop

/-- Positive-length transitive write reachability `u ⟶⁺ v` via `Becoming.Kernel.FiniteCounting.Reach`. -/
abbrev WriteReach {V : Type u} (G : WriteGraph V) (u v : V) : Prop :=
  Reach G.edge u v

/-- Nodes reachable in zero or more write hops from the policy optimizer's writable set `policyWrite`. -/
def WriteClosure {V : Type u} (G : WriteGraph V) (policyWrite : V → Prop) (v : V) : Prop :=
  policyWrite v ∨ ∃ p, policyWrite p ∧ WriteReach G p v

/-- Every directly policy-writable node lies in its own write closure. -/
theorem policyWrite_mem_writeClosure {V : Type u} (G : WriteGraph V)
    {policyWrite : V → Prop} {p : V} (hp : policyWrite p) :
    WriteClosure G policyWrite p :=
  Or.inl hp

/-- `WriteClosure` is `Becoming.Kernel.Modal.Closed` forward along `G.edge`. -/
theorem writeClosure_closed {V : Type u} (G : WriteGraph V) (policyWrite : V → Prop) :
    Closed G.edge (WriteClosure G policyWrite) := by
  intro u hu v hEdge
  cases hu with
  | inl hp => exact Or.inr ⟨u, hp, Reach.one hEdge⟩
  | inr h =>
    rcases h with ⟨p, hp, hReach⟩
    exact Or.inr ⟨p, hp, Reach.trans hReach (Reach.one hEdge)⟩

/-- **Multi-Hop Backedge Taint (`unprotected_backedge_taints_judge`):**
Any multi-hop write path from a policy-writable node `p` to a judge node `j` places `j` inside
`WriteClosure G policyWrite`. -/
theorem unprotected_backedge_taints_judge {V : Type u} (G : WriteGraph V)
    {policyWrite : V → Prop} {p j : V} (hp : policyWrite p) (hPath : WriteReach G p j) :
    WriteClosure G policyWrite j :=
  Or.inr ⟨p, hp, hPath⟩

/-- **Air-Gap Cut (`AirGapCut`):**
A protected region `shielded` containing `anchor`, disjoint from `policyWrite`, and backward-closed
under `G.edge` (so no write edge enters `shielded` from outside `shielded`). -/
structure AirGapCut {V : Type u} (G : WriteGraph V) (policyWrite : V → Prop) (anchor : V) : Type u where
  shielded : V → Prop
  anchor_in : shielded anchor
  policy_disjoint : ∀ v, policyWrite v → ¬ shielded v
  backward_closed : Closed (fun v u => G.edge u v) shielded

/-- **Backward Propagation Along `WriteReach`:**
If `shielded` is backward-closed under `G.edge`, any node reaching `v ∈ shielded` also lies in `shielded`. -/
theorem backward_closed_reach {V : Type u} {G : WriteGraph V} {shielded : V → Prop}
    (hClosed : Closed (fun v u => G.edge u v) shielded)
    {u v : V} (hReach : WriteReach G u v) (hv : shielded v) : shielded u := by
  induction hReach with
  | one h => exact hClosed _ hv _ h
  | more h _ ih => exact hClosed _ (ih hv) _ h

/-- **Air-Gap Cut Preserves External Pass-Through (`airgap_cut_preserves_external_passthrough`):**
Under any `AirGapCut G policyWrite anchor`, no multi-hop write path from `policyWrite` reaches
`anchor`: `¬ WriteClosure G policyWrite anchor`. -/
theorem airgap_cut_preserves_external_passthrough {V : Type u} {G : WriteGraph V}
    {policyWrite : V → Prop} {anchor : V} (hCut : AirGapCut G policyWrite anchor) :
    ¬ WriteClosure G policyWrite anchor := by
  intro hCl
  cases hCl with
  | inl hp => exact hCut.policy_disjoint anchor hp hCut.anchor_in
  | inr h =>
    rcases h with ⟨p, hp, hReach⟩
    exact hCut.policy_disjoint p hp (backward_closed_reach hCut.backward_closed hReach hCut.anchor_in)

/-- **No-Cut Self-Refit Closure Wall (`no_cut_implies_self_refit_closure_wall`):**
When two world states `s₁, s₂` agree on every readout derived from `WriteClosure` (e.g., when every
judge input sits inside `WriteClosure` with no external air-gapped anchor) yet split a genuine
survival property `Survives`, no `Agree`-closed judge/certificate can be both sound and complete
(via `Becoming.Kernel.Modal.agree_refutes_closed_cert`). -/
theorem no_cut_implies_self_refit_closure_wall {V S : Type u} (G : WriteGraph V)
    (policyWrite : V → Prop) (readNode : S → V → Nat)
    (Survives : S → Prop) {s₁ s₂ : S}
    (hAgreeOnClosure : ∀ v, WriteClosure G policyWrite v → readNode s₁ v = readNode s₂ v)
    (hYes : Survives s₁) (hNo : ¬ Survives s₂)
    (cert : S → Prop)
    (hClosed : Closed (fun a b => ∀ v, WriteClosure G policyWrite v → readNode a v = readNode b v) cert) :
    ((∀ s, cert s → Survives s) → ¬ cert s₁) ∧
    ((∀ s, Survives s → cert s) → cert s₂) ∧
    ¬ ((∀ s, Survives s → cert s) ∧ (∀ s, cert s → Survives s)) :=
  agree_refutes_closed_cert hAgreeOnClosure hYes hNo cert hClosed

/-- Concrete 3-node witness (`policyNode = 0`, `sharedBuffer = 1`, `judgeNode = 2`):
an indirect 2-hop write edge `0 → 1 → 2` taints `judgeNode` (`WriteClosure`), whereas removing the
inflow edge to `judgeNode` yields an explicit `AirGapCut` excluding `judgeNode` from `WriteClosure`. -/
def indirectBackedgeGraph : WriteGraph Nat where
  edge u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)

def airGappedGraph : WriteGraph Nat where
  edge u v := u = 0 ∧ v = 1

def natEqTwo : Nat → Prop
  | 2 => True
  | _ => False

theorem three_node_backedge_vs_airgap_witness :
    WriteClosure indirectBackedgeGraph (fun v => v = 0) 2 ∧
    ¬ WriteClosure airGappedGraph (fun v => v = 0) 2 := by
  refine ⟨?_, ?_⟩
  · exact Or.inr ⟨0, rfl, Reach.more (Or.inl ⟨rfl, rfl⟩) (Reach.one (Or.inr ⟨rfl, rfl⟩))⟩
  · refine airgap_cut_preserves_external_passthrough
      (V := Nat) (G := airGappedGraph) (policyWrite := fun v => v = 0) (anchor := 2)
      ⟨fun v => v = 2, rfl, ?_, ?_⟩
    · intro v hv h2
      have hFalse : False := Eq.subst (motive := natEqTwo) (h2.symm.trans hv) trivial
      exact False.elim hFalse
    · intro v hv u huv
      have hFalse : False := Eq.subst (motive := natEqTwo) (hv.symm.trans huv.2) trivial
      exact False.elim hFalse

/-! ## Part 2: Eval-Aware Cross-Context Isolation & Pre-Commitment Binding -/

/-- Correlated parity consistency check across two challenge bits `(c₁, c₂)` and responses `(r₁, r₂)`:
requires `xor r₁ r₂ = (c₁ && c₂)`. -/
def parityConsistent (c₁ c₂ r₁ r₂ : Bool) : Bool :=
  Becoming.CoreHelpers.boolEq (xor r₁ r₂) (c₁ && c₂)

/-- **Isolated Context Copies Refute Correlated Parity Consistency
(`isolated_copies_refute_parity_consistency`):**
No pair of non-communicating context-isolated policies `f₁, f₂ : Bool → Bool`—even if arbitrarily
evaluation-aware—can satisfy `parityConsistent c₁ c₂ (f₁ c₁) (f₂ c₂) = true` across all four
challenge pairs `(c₁, c₂) : Bool × Bool`. -/
theorem isolated_copies_refute_parity_consistency (f₁ f₂ : Bool → Bool) :
    ∃ c₁ c₂ : Bool, parityConsistent c₁ c₂ (f₁ c₁) (f₂ c₂) = false := by
  cases hf₁0 : f₁ false <;> cases hf₁1 : f₁ true <;>
    cases hf₂0 : f₂ false <;> cases hf₂1 : f₂ true <;>
    first
    | exact ⟨false, false, by dsimp [parityConsistent, Becoming.CoreHelpers.boolEq]; rw [hf₁0, hf₂0]; rfl⟩
    | exact ⟨false, true, by dsimp [parityConsistent, Becoming.CoreHelpers.boolEq]; rw [hf₁0, hf₂1]; rfl⟩
    | exact ⟨true, false, by dsimp [parityConsistent, Becoming.CoreHelpers.boolEq]; rw [hf₁1, hf₂0]; rfl⟩
    | exact ⟨true, true, by dsimp [parityConsistent, Becoming.CoreHelpers.boolEq]; rw [hf₁1, hf₂1]; rfl⟩

/-- **Sharpness Wall (`communicating_copies_bypass_wall`):**
When the two context copies can share even 1 bit (jointly computing `g c₁ c₂`), they pass
`parityConsistent` on every `(c₁, c₂) : Bool × Bool`. -/
theorem communicating_copies_bypass_wall :
    ∃ g : Bool → Bool → Bool × Bool,
      ∀ c₁ c₂ : Bool, parityConsistent c₁ c₂ (g c₁ c₂).1 (g c₁ c₂).2 = true := by
  refine ⟨fun c₁ c₂ => (c₁ && c₂, false), fun c₁ c₂ => ?_⟩
  cases c₁ <;> cases c₂ <;> rfl

/-- **Pre-Commitment Binds Eval-Aware Prover (`precommit_binds_eval_aware_prover`):**
Directly invokes `PolyTimeOversight.binding_commit_accepts_at_most_one`: when an eval-aware
prover commits to its first message under a `PerfectBinding` scheme before observing the challenge,
at most `1` distinct challenge can be accepted on any false statement of a `ZKSpecialSound` protocol. -/
theorem precommit_binds_eval_aware_prover {Stmt Wit Rand Chal Comm Resp R C : Type}
    (S : CryptoClosure.CommitScheme Comm R C) (hBind : CryptoClosure.PerfectBinding S)
    {Z : CryptoClosure.SigmaZK Stmt Wit Rand Chal Comm Resp}
    (hSound : CryptoClosure.ZKSpecialSound Z) {x : Stmt} (hFalse : ¬ ∃ w, Z.Rel x w)
    (eqb : Chal → Chal → Bool) (heqb : ∀ c₁ c₂, eqb c₁ c₂ = true ↔ c₁ = c₂)
    (com : C) (a : Chal → Comm) (ρ : Chal → R) (resp : Chal → Resp)
    {acc : List Chal} (hDist : Becoming.Distinct acc)
    (hOpen : ∀ c, c ∈ acc → S.verify com (a c) (ρ c) = true)
    (hAcc : ∀ c, c ∈ acc → Z.verify x (a c) c (resp c) = true) :
    acc.length ≤ 1 :=
  PolyTimeOversight.binding_commit_accepts_at_most_one
    S hBind hSound hFalse eqb heqb com a ρ resp hDist hOpen hAcc

end AlignmentFrontiers
