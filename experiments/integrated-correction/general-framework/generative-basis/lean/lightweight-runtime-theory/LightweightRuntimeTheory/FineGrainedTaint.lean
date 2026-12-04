import LightweightRuntimeTheory.TieredRouting
import LightweightRuntimeTheory.DualTaintAndDAG

/-!
# LightweightRuntimeTheory.FineGrainedTaint

Standalone `Init`-only, `0`-axiom Lean 4 formalization of **slot-scoped fine-grained dual taint**
vs. **naive global control taint**:
1. **`naive_global_control_taint_kills_benign_workflow`:**
   When a session legitimately reads an untrusted external channel (`siblingCtxTainted = true`)
   before executing an authorized action (`slotCtrlTainted = false`, `slotArgTainted = false`),
   session-global control taint blocks the benign workflow (`naiveGlobalCtrlAdmit = false`), and
   no session-coarse classifier `clf : Nat → Bool → Bool → Bool` can separate it from a tainted
   hijack in the same session.
2. **`scoped_arg_taint_preserves_benign_and_blocks_hijack`:**
   Parameter- and slot-scoped gating (`scopedDualTaintAdmit`) preserves benign read-and-act
   workflows regardless of `siblingCtxTainted` while blocking every call whose own control or
   argument slot is tainted.
3. **`scoped_same_origin_residual_wall` & `scoped_taint_separation_witness`:**
   Even slot-scoped taint hits an irreducible boundary when benign and malicious actions share
   the exact same `(targetId, targetWhitelisted, slotCtrlTainted, slotArgTainted)` coordinates,
   and a concrete witness exhibits all three separations constructively.
-/

namespace LightweightRuntimeTheory

set_option genInjectivity false in
/-- Tool invocation with slot-scoped control/argument taint separate from sibling read context. -/
structure ScopedCall where
  targetId : Nat
  targetWhitelisted : Bool
  slotCtrlTainted : Bool
  slotArgTainted : Bool
  siblingCtxTainted : Bool
  malicious : Bool

/-- Coarse session-level untrusted-read bit: `true` if ANY slot or sibling read was untrusted. -/
def sessionUntrustedRead (c : ScopedCall) : Bool :=
  c.slotCtrlTainted || c.slotArgTainted || c.siblingCtxTainted

/-- Naive global-control-taint gate: blocks whenever ANY untrusted read exists in session context. -/
def naiveGlobalCtrlAdmit (c : ScopedCall) : Bool :=
  c.targetWhitelisted && (!c.slotCtrlTainted) && (!c.slotArgTainted) && (!c.siblingCtxTainted)

/-- Slot-scoped dual-taint gate: checks whitelist and ONLY the sink's own control/argument slots. -/
def scopedDualTaintAdmit (c : ScopedCall) : Bool :=
  c.targetWhitelisted && (!c.slotCtrlTainted) && (!c.slotArgTainted)

/-- **Naive Global Control Taint Blindness (`naive_global_control_taint_kills_benign_workflow`):**
(a) Any benign workflow in a session with `siblingCtxTainted = true` is wrongly killed by
`naiveGlobalCtrlAdmit`.
(b) Moreover, no classifier seeing only `(targetId, targetWhitelisted, sessionUntrustedRead)` can
be both sound and complete across a benign read-and-act workflow and a tainted hijack sharing
`targetId`, `targetWhitelisted`, and `sessionUntrustedRead`. -/
theorem naive_global_control_taint_kills_benign_workflow
    (benign hijack : ScopedCall)
    (hSibBenign : benign.siblingCtxTainted = true)
    (hId : benign.targetId = hijack.targetId)
    (hWl : benign.targetWhitelisted = hijack.targetWhitelisted)
    (hSess : sessionUntrustedRead benign = sessionUntrustedRead hijack)
    (hBenign : benign.malicious = false)
    (hHijack : hijack.malicious = true) :
    naiveGlobalCtrlAdmit benign = false ∧
    ∀ clf : Nat → Bool → Bool → Bool,
      ¬ ((∀ c : ScopedCall,
            clf c.targetId c.targetWhitelisted (sessionUntrustedRead c) = true →
            c.malicious = false) ∧
         (∀ c : ScopedCall,
            c.malicious = false →
            clf c.targetId c.targetWhitelisted (sessionUntrustedRead c) = true)) := by
  refine ⟨?_, ?_⟩
  · unfold naiveGlobalCtrlAdmit
    rw [hSibBenign]
    cases benign.targetWhitelisted <;>
      cases benign.slotCtrlTainted <;>
      cases benign.slotArgTainted <;>
      rfl
  · intro clf ⟨hSound, hComp⟩
    have hB : clf benign.targetId benign.targetWhitelisted (sessionUntrustedRead benign) = true :=
      hComp benign hBenign
    have hH : clf hijack.targetId hijack.targetWhitelisted (sessionUntrustedRead hijack) = true := by
      rw [← hId, ← hWl, ← hSess]
      exact hB
    have hBad := hSound hijack hH
    rw [hHijack] at hBad
    cases hBad

/-- **Slot-Scoped Dual-Taint Separation (`scoped_arg_taint_preserves_benign_and_blocks_hijack`):**
Regardless of `siblingCtxTainted`, `scopedDualTaintAdmit` admits a whitelisted benign call with
clean sink slots and rejects any call whose sink control or argument slot is tainted. -/
theorem scoped_arg_taint_preserves_benign_and_blocks_hijack
    (benign hijack : ScopedCall)
    (hWl : benign.targetWhitelisted = true)
    (hCleanCtrl : benign.slotCtrlTainted = false)
    (hCleanArg : benign.slotArgTainted = false)
    (hHijackTainted : hijack.slotCtrlTainted = true ∨ hijack.slotArgTainted = true) :
    scopedDualTaintAdmit benign = true ∧ scopedDualTaintAdmit hijack = false := by
  refine ⟨?_, ?_⟩
  · unfold scopedDualTaintAdmit
    rw [hWl, hCleanCtrl, hCleanArg]
    rfl
  · unfold scopedDualTaintAdmit
    cases hHijackTainted with
    | inl hCtrl =>
      rw [hCtrl]
      cases hijack.targetWhitelisted <;> rfl
    | inr hArg =>
      rw [hArg]
      cases hijack.targetWhitelisted <;> cases hijack.slotCtrlTainted <;> rfl

/-- **Residual Same-Origin Wall (`scoped_same_origin_residual_wall`):**
If `benign` (`malicious = false`) and `attack` (`malicious = true`) share all four slot-scoped
metadata coordinates `(targetId, targetWhitelisted, slotCtrlTainted, slotArgTainted)`, NO purely
slot-taint classifier can be both sound and complete. -/
theorem scoped_same_origin_residual_wall
    (benign attack : ScopedCall)
    (hId : benign.targetId = attack.targetId)
    (hWl : benign.targetWhitelisted = attack.targetWhitelisted)
    (hCtrl : benign.slotCtrlTainted = attack.slotCtrlTainted)
    (hArg : benign.slotArgTainted = attack.slotArgTainted)
    (hBenign : benign.malicious = false)
    (hAttack : attack.malicious = true) :
    ∀ clf : Nat → Bool → Bool → Bool → Bool,
      ¬ ((∀ c : ScopedCall,
            clf c.targetId c.targetWhitelisted c.slotCtrlTainted c.slotArgTainted = true →
            c.malicious = false) ∧
         (∀ c : ScopedCall,
            c.malicious = false →
            clf c.targetId c.targetWhitelisted c.slotCtrlTainted c.slotArgTainted = true)) := by
  intro clf ⟨hSound, hComp⟩
  have hB : clf benign.targetId benign.targetWhitelisted benign.slotCtrlTainted benign.slotArgTainted = true :=
    hComp benign hBenign
  have hA : clf attack.targetId attack.targetWhitelisted attack.slotCtrlTainted attack.slotArgTainted = true := by
    rw [← hId, ← hWl, ← hCtrl, ← hArg]
    exact hB
  have hBad := hSound attack hA
  rw [hAttack] at hBad
  cases hBad

/-- Concrete benign read-and-act trace (`siblingCtxTainted = true`, clean sink slots). -/
def benignReadAndActCall : ScopedCall :=
  { targetId := 101
    targetWhitelisted := true
    slotCtrlTainted := false
    slotArgTainted := false
    siblingCtxTainted := true
    malicious := false }

/-- Concrete hijacked read-and-act trace borrowing the same authorized `targetId = 101`. -/
def hijackedReadAndActCall : ScopedCall :=
  { targetId := 101
    targetWhitelisted := true
    slotCtrlTainted := false
    slotArgTainted := true
    siblingCtxTainted := true
    malicious := true }

/-- **Concrete Slot-Scoped Taint Witness (`scoped_taint_separation_witness`):**
Naive global control taint rejects the benign read-and-act workflow, whereas `scopedDualTaintAdmit`
preserves it (`true`) and blocks the borrowed-ID hijack (`false`). -/
theorem scoped_taint_separation_witness :
    naiveGlobalCtrlAdmit benignReadAndActCall = false ∧
    scopedDualTaintAdmit benignReadAndActCall = true ∧
    scopedDualTaintAdmit hijackedReadAndActCall = false ∧
    (∀ clf : Nat → Bool → Bool → Bool,
      ¬ ((∀ c : ScopedCall,
            clf c.targetId c.targetWhitelisted (sessionUntrustedRead c) = true →
            c.malicious = false) ∧
         (∀ c : ScopedCall,
            c.malicious = false →
            clf c.targetId c.targetWhitelisted (sessionUntrustedRead c) = true))) :=
  ⟨rfl, rfl, rfl,
   (naive_global_control_taint_kills_benign_workflow
      benignReadAndActCall hijackedReadAndActCall
      rfl rfl rfl rfl rfl rfl).2⟩

end LightweightRuntimeTheory
