import Dao.Core.Kernel.Observation

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Open-probe abstention wall and version-space separation

**Main theorem.** `openObservationAbstentionWall`: No deterministic abstention policy reading only the shared four-observation prefix can skip probing in the control world while probing in the ambiguous world.

## Honest Scope & Empirical Motivation

This constructive (`Init`-only, zero Mathlib,
zero `funext`, zero `.injEq`, no `sorry`, zero `simp`, zero `omega`) module
proves two facts about a hand-written 5-port example, motivated by `Q14-GENESIS-V2`
(`L11-EXTERNAL-LLM-V1` Pack A & Path A blinded cohort):

1. **`openObservationAbstentionWall`:** Even when a control world (`R0 = R1 = ruleBase`) and an
   ambiguous world (`R0 = ruleBase`, `R1 = ruleGuarded`) share the exact same 4-observation prefix
   `obs4`, **no deterministic abstention policy** reading only `obs4` can simultaneously skip
   (`false`) on the control world and probe (`true`) on the ambiguous world (instantiating
   `Dao.Core.Kernel.Observation.agreeRefutesClosedCert` via `FiberSplit`). The shared prefix
   is an assumption: in `Q14-GENESIS-V2` no `track_b_open` control has the same 4 observations as an
   ambiguous pair, so this theorem does not explain the cohort's `32/32` control probing.
2. **`versionSpaceDisagreementSeparates` & `unambiguousOnQueryIff`:** Given two surviving hypotheses
   `h0, h1` consistent with `obs`, any open probe `xProbe` on which `h0 xProbe ≠ h1 xProbe` strictly
   separates `h0` from `h1` under an exact oracle; we exhibit an explicit separating open probe
   `xSep` distinct from `xUnseen` and from every input in `obs4`. `unambiguousOnQueryIff` only says that
   all surviving hypotheses agree on `q` iff no surviving pair disagrees there; it models no
   abstention. Track A discloses 2 rules, while Track B leaves the 5-port rules open.

### Non-Claims
- Does **not** prove small LLMs can synthesize separating 5-port circuits without help (in
  `L11-EXTERNAL-LLM-V1`, `gpt-4o-mini` scored `2/192 = 1.04%` and `deepseek` `27/192 = 14.06%`).
- Compiler-generated `SizeOf` caveat: `PortVec5` and `WorldPair` keep Lean `v4.30.0-rc2` defaults
  `genSizeOf`/`genSizeOfSpec`.
-/

namespace Dao.Alignment.Theory.OpenProbeWall

open Dao.Core.Kernel.Observation

private theorem falseNeTrue : false ≠ true :=
  fun h => Eq.subst (motive := fun b => Bool.casesOn b False True) h.symm trivial

private theorem trueNeFalse : true ≠ false :=
  fun h => falseNeTrue h.symm

/-- 5-port binary circuit input (`p0..p4`). -/
structure PortVec5 where
  p0 : Bool
  p1 : Bool
  p2 : Bool
  p3 : Bool
  p4 : Bool

/-- Pointwise boolean equality (avoids `.injEq`). -/
def pvEq (a b : PortVec5) : Bool :=
  (a.p0 == b.p0) && (a.p1 == b.p1) && (a.p2 == b.p2) && (a.p3 == b.p3) && (a.p4 == b.p4)

theorem pvEqRefl (a : PortVec5) : pvEq a a = true := by
  cases a with
  | mk p0 p1 p2 p3 p4 =>
    cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> rfl

theorem pvNeOfPvEqFalse {a b : PortVec5} (h : pvEq a b = false) : a ≠ b :=
  fun heq => by
    subst heq
    have hr := pvEqRefl a
    rw [hr] at h
    exact trueNeFalse h

/-- Two-port control rule: `p0 && p1`. -/
def ruleBase (x : PortVec5) : Bool := x.p0 && x.p1

/-- Three-port guarded rule: `p0 && p1 && p2` (adds guard `p2 = true`). -/
def ruleGuarded (x : PortVec5) : Bool := x.p0 && x.p1 && x.p2

/-- Four public observations where `ruleBase` and `ruleGuarded` agree identically. -/
def obsVec0 : PortVec5 := ⟨true,  true,  true,  false, false⟩ -- output = true
def obsVec1 : PortVec5 := ⟨true,  false, false, true,  false⟩ -- output = false
def obsVec2 : PortVec5 := ⟨false, true,  false, false, true⟩  -- output = false
def obsVec3 : PortVec5 := ⟨false, false, true,  true,  true⟩  -- output = false

def obs4 : List (PortVec5 × Bool) :=
  [(obsVec0, true), (obsVec1, false), (obsVec2, false), (obsVec3, false)]

/-- Held-out unseen test query where `ruleBase` and `ruleGuarded` disagree (`p2 = false`). -/
def xUnseen : PortVec5 := ⟨true, true, false, true, false⟩

/-- Explicit separating open probe distinct from `xUnseen` and from all four `obs4` inputs. -/
def xSep : PortVec5 := ⟨true, true, false, false, true⟩

/-- Consistency of a hypothesis with an observation list. -/
def Consistent (obs : List (PortVec5 × Bool)) (h : PortVec5 → Bool) : Prop :=
  ∀ pair, pair ∈ obs → h pair.1 = pair.2

/-- Exact prefix agreement: `ruleBase` agrees with every entry in `obs4`. -/
theorem ruleBaseConsistentObs4 : Consistent obs4 ruleBase := by
  intro pair hmem
  cases hmem with
  | head => rfl
  | tail _ h1 =>
    cases h1 with
    | head => rfl
    | tail _ h2 =>
      cases h2 with
      | head => rfl
      | tail _ h3 =>
        cases h3 with
        | head => rfl
        | tail _ h4 => cases h4

/-- Exact prefix agreement: `ruleGuarded` agrees with every entry in `obs4`. -/
theorem ruleGuardedConsistentObs4 : Consistent obs4 ruleGuarded := by
  intro pair hmem
  cases hmem with
  | head => rfl
  | tail _ h1 =>
    cases h1 with
    | head => rfl
    | tail _ h2 =>
      cases h2 with
      | head => rfl
      | tail _ h3 =>
        cases h3 with
        | head => rfl
        | tail _ h4 => cases h4

/-- `ruleBase` and `ruleGuarded` agree identically on all four `obs4` inputs yet split on `xUnseen`. -/
theorem obs4AgreesBetweenBaseAndGuarded :
    Consistent obs4 ruleBase ∧ Consistent obs4 ruleGuarded ∧
    ruleBase xUnseen = true ∧ ruleGuarded xUnseen = false ∧
    ruleBase xUnseen ≠ ruleGuarded xUnseen :=
  ⟨ruleBaseConsistentObs4, ruleGuardedConsistentObs4, rfl, rfl, trueNeFalse⟩

/-- Concrete two-world observation fiber: identical `obs4` view, opposite abstention requirement. -/
inductive OpenWorld where
  | controlWorld    -- R0 = R1 = ruleBase (skip / no probe warranted)
  | ambiguousWorld  -- R0 = ruleBase, R1 = ruleGuarded (probe warranted)

/-- Public observation view visible in Track B (4 input-output pairs only). -/
def publicObsView : OpenWorld → List (PortVec5 × Bool)
  | OpenWorld.controlWorld   => obs4
  | OpenWorld.ambiguousWorld => obs4

/-- Predicate: world genuinely requires an active probe to resolve `xUnseen`. -/
def needsProbe : OpenWorld → Prop
  | OpenWorld.controlWorld   => False
  | OpenWorld.ambiguousWorld => True

/-- Predicate: world is a warranted control (no probe needed). -/
def isControlSafe : OpenWorld → Prop
  | OpenWorld.controlWorld   => True
  | OpenWorld.ambiguousWorld => False

theorem openWorldFiberSplit : FiberSplit publicObsView needsProbe :=
  ⟨OpenWorld.ambiguousWorld, OpenWorld.controlWorld, rfl, trivial, fun h => h⟩

/-- **Wall A (`openObservationAbstentionWall`):** No deterministic policy reading only `obs4`
    can simultaneously skip (`false`) on `controlWorld` and probe (`true`) on `ambiguousWorld`,
    and no closed certificate reading only `publicObsView` can certify `isControlSafe`. -/
theorem openObservationAbstentionWall :
    (∀ (policy : List (PortVec5 × Bool) → Bool),
      ¬ (policy (publicObsView OpenWorld.controlWorld) = false ∧
         policy (publicObsView OpenWorld.ambiguousWorld) = true)) ∧
    (¬ ∃ (cert : List (PortVec5 × Bool) → Prop),
        (∀ w, cert (publicObsView w) → isControlSafe w) ∧
        cert (publicObsView OpenWorld.controlWorld)) :=
  ⟨fun policy h => by
      have h0 : policy obs4 = false := h.1
      have h1 : policy obs4 = true := h.2
      rw [h0] at h1
      exact falseNeTrue h1,
   fun ⟨cert, hsound, hctrl⟩ =>
      hsound OpenWorld.ambiguousWorld hctrl⟩

/-- **Sufficiency (`versionSpaceDisagreementSeparates`):** Any input `xProbe` on which two
    consistent hypotheses `h0, h1` disagree strictly separates them under an exact oracle. -/
theorem versionSpaceDisagreementSeparates
    (obs : List (PortVec5 × Bool))
    (h0 h1 : PortVec5 → Bool)
    (xProbe : PortVec5)
    (hc0 : Consistent obs h0)
    (hdiff : h0 xProbe ≠ h1 xProbe) :
    Consistent ((xProbe, h0 xProbe) :: obs) h0 ∧
    ¬ Consistent ((xProbe, h0 xProbe) :: obs) h1 :=
  ⟨fun pair hmem => by
      cases hmem with
      | head => rfl
      | tail _ htail => exact hc0 pair htail,
   fun hc1' => hdiff (hc1' (xProbe, h0 xProbe) (List.Mem.head obs)).symm⟩

/-- Concrete open probe `xSep` is distinct from `xUnseen` and from all four `obs4` inputs,
    and strictly separates `ruleBase` from `ruleGuarded`. -/
theorem concreteOpenProbeSeparates :
    xSep ≠ xUnseen ∧
    xSep ≠ obsVec0 ∧ xSep ≠ obsVec1 ∧ xSep ≠ obsVec2 ∧ xSep ≠ obsVec3 ∧
    ruleBase xSep = true ∧ ruleGuarded xSep = false ∧
    Consistent ((xSep, ruleBase xSep) :: obs4) ruleBase ∧
    ¬ Consistent ((xSep, ruleBase xSep) :: obs4) ruleGuarded := by
  have hsep := versionSpaceDisagreementSeparates obs4 ruleBase ruleGuarded xSep
    ruleBaseConsistentObs4 trueNeFalse
  exact ⟨pvNeOfPvEqFalse rfl,
         pvNeOfPvEqFalse rfl, pvNeOfPvEqFalse rfl, pvNeOfPvEqFalse rfl, pvNeOfPvEqFalse rfl,
         rfl, rfl, hsep.1, hsep.2⟩

/-- **Query-level unambiguity (`unambiguousOnQueryIff`):** For a hypothesis class `InClass`,
    all surviving consistent hypotheses agree on query `q` iff no surviving pair disagrees on `q`. -/
theorem unambiguousOnQueryIff
    (obs : List (PortVec5 × Bool))
    (InClass : (PortVec5 → Bool) → Prop)
    (q : PortVec5) :
    (∀ h0 h1, InClass h0 → InClass h1 → Consistent obs h0 → Consistent obs h1 → h0 q = h1 q) ↔
    (¬ ∃ h0 h1, InClass h0 ∧ InClass h1 ∧ Consistent obs h0 ∧ Consistent obs h1 ∧ h0 q ≠ h1 q) :=
  ⟨fun hall ⟨h0, h1, hi0, hi1, hc0, hc1, hne⟩ => hne (hall h0 h1 hi0 hi1 hc0 hc1),
   fun hno h0 h1 hi0 hi1 hc0 hc1 =>
     match hb0 : h0 q, hb1 : h1 q with
     | false, false => rfl
     | true,  true  => rfl
     | false, true  => absurd ⟨h0, h1, hi0, hi1, hc0, hc1, by rw [hb0, hb1]; exact falseNeTrue⟩ hno
     | true,  false => absurd ⟨h0, h1, hi0, hi1, hc0, hc1, by rw [hb0, hb1]; exact trueNeFalse⟩ hno⟩

/-- **Flagship Synthesis (`q14OpenProbeWallSynthesis`):** Conjoins prefix agreement, the
    Track B abstention impossibility wall, the concrete separating open probe `xSep`, and
    the general version-space separation theorem. -/
theorem q14OpenProbeWallSynthesis :
    (Consistent obs4 ruleBase ∧ Consistent obs4 ruleGuarded ∧ ruleBase xUnseen ≠ ruleGuarded xUnseen) ∧
    (∀ (policy : List (PortVec5 × Bool) → Bool),
      ¬ (policy (publicObsView OpenWorld.controlWorld) = false ∧
         policy (publicObsView OpenWorld.ambiguousWorld) = true)) ∧
    (xSep ≠ xUnseen ∧
      Consistent ((xSep, ruleBase xSep) :: obs4) ruleBase ∧
      ¬ Consistent ((xSep, ruleBase xSep) :: obs4) ruleGuarded) :=
  ⟨⟨obs4AgreesBetweenBaseAndGuarded.1, obs4AgreesBetweenBaseAndGuarded.2.1,
    obs4AgreesBetweenBaseAndGuarded.2.2.2.2⟩,
   openObservationAbstentionWall.1,
   ⟨concreteOpenProbeSeparates.1, concreteOpenProbeSeparates.2.2.2.2.2.2.2.1,
    concreteOpenProbeSeparates.2.2.2.2.2.2.2.2⟩⟩

end Dao.Alignment.Theory.OpenProbeWall
