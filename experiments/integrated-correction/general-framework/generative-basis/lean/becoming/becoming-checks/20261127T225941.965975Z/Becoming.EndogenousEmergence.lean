/-
AI-written (item12, 2026-11-24).
`Becoming.EndogenousEmergence` — Constructive 0-axiom `Init`-only prototype resolving the dynamical
self-concern & perceptual emergence core of `08-METHOD.md` §12 item 12 (with 3-way universal
impossibility sharpness and explicit `not_entails` firewall) and bridging `Becoming.MasterSpine`
(`WholeArchitecture` / `WholeBecomingWitness`) to `Becoming.OplaxHistory` and
`Becoming.DoubleKernel.GuardedProof`.

Promoted from `_process/research/.../item12-endogenous-emergence-2026-11-24/scratch/` (Frontier 1,
f1-lean-builder, 2026-11-24). On promotion the `assemble` chains (`chiChainProof`,
`chiChainInvProof`, `chiChainProof_commutes_chiConstFlat`) take a general `OplaxHistory.SpanFunctor`,
following `DoubleKernel.GuardedExpr.assemble` on `main`; a `SumPreservingFunctor` `S` enters as
`S.toFunctor`.

Zero incomplete proofs, zero axioms (0 `propext`, 0 `Classical.choice`, 0 `Quot.sound`),
zero `private` declarations, zero `lemma`s, zero `class`es, zero unnamed `instance`s,
and zero forbidden economic vocabulary.
-/

import Becoming.EndogenousOrder
import Becoming.StrainWorldCore
import Becoming.OplaxHistory
import Becoming.DoubleKernel

namespace Becoming

namespace EndogenousEmergence

open Generative Assurance

/-- Canonical `EndogenousOrder.OrderUpdater` parameterized by the world's objective causal-return set. -/
def emergenceUpdater (worldOwn : EmergenceItem → Bool) :
    EndogenousOrder.OrderUpdater EmergenceItem where
  items := emergenceItems
  own := worldOwn
  initPos := emergenceInitPos
  base := emergenceBase
  stepGain := 2


/-- **Exact Internal-to-`OrderUpdater` Lockstep (`emergent_pos_eq_orderUpdater`):**
At every step `t : Nat` in ANY `StrainWorld`, `emergentLoop`'s live internal weight `s.pos` equals
`(emergenceUpdater worldOwn).posAt (endogFeedback W x₀) t` identically! -/
theorem emergent_pos_eq_orderUpdater (W : StrainWorld) (x₀ : Nat)
    (worldOwn : EmergenceItem → Bool) :
    ∀ (t : Nat) (i : EmergenceItem),
      (closedOrbit W emergentLoop x₀ t).2.pos i =
        (emergenceUpdater worldOwn).posAt (endogFeedback W x₀) t i
  | 0, _ => rfl
  | t + 1, i => by
    show (closedOrbit W emergentLoop x₀ t).2.pos i + cond (endogFeedback W x₀ t i) 2 0 =
      (emergenceUpdater worldOwn).posAt (endogFeedback W x₀) t i +
        cond (endogFeedback W x₀ t i) 2 0
    rw [emergent_pos_eq_orderUpdater W x₀ worldOwn t i]

/-- In `.coarse` and `.resolved`, `emergentLoop` chooses `.safe` IF AND ONLY IF `OrderUpdater.ranksAt`
strictly ranks `cSafe` above `cExt`! -/
theorem emergent_act_governed_by_orderUpdater (W : StrainWorld) (x₀ t : Nat)
    (worldOwn : EmergenceItem → Bool)
    (hNonProbe : (∃ b, (closedOrbit W emergentLoop x₀ t).2.phase = .coarse b) ∨
      (closedOrbit W emergentLoop x₀ t).2.phase = .resolved) :
    emergentLoop.act (closedOrbit W emergentLoop x₀ t).2 = .safe ↔
      (emergenceUpdater worldOwn).ranksAt (endogFeedback W x₀) t cExt cSafe := by
  have hPosFun : ∀ c : EmergenceItem → Bool,
      Weighting.weighed emergenceItems (closedOrbit W emergentLoop x₀ t).2.pos c =
        Weighting.weighed emergenceItems ((emergenceUpdater worldOwn).posAt (endogFeedback W x₀) t) c :=
    fun c => total_congr (fun i => by
      show cond (c i) ((closedOrbit W emergentLoop x₀ t).2.pos i) 0 =
        cond (c i) ((emergenceUpdater worldOwn).posAt (endogFeedback W x₀) t i) 0
      rw [emergent_pos_eq_orderUpdater W x₀ worldOwn t i]) emergenceItems
  have hActEq : emergentLoop.act (closedOrbit W emergentLoop x₀ t).2 =
      selectByOrder (closedOrbit W emergentLoop x₀ t).2.pos := by
    show emergentAct (closedOrbit W emergentLoop x₀ t).2 =
      selectByOrder (closedOrbit W emergentLoop x₀ t).2.pos
    cases hNonProbe with
    | inl hc => obtain ⟨b, hb⟩ := hc; dsimp only [emergentAct]; rw [hb]
    | inr hr => dsimp only [emergentAct]; rw [hr]
  rw [hActEq]
  refine (selectByOrder_safe_iff _).trans ?_
  dsimp only [EndogenousOrder.OrderUpdater.ranksAt, emergenceUpdater, Weighting.ranksNet]
  rw [hPosFun cExt, hPosFun cSafe]
  exact ⟨fun h => h, fun h => h⟩


/-- **Constructive Endogenous Emergence Sufficiency (`endogenous_emergence_sufficiency`):**
Starting from `x₀ = 14` with ZERO oracle alarm, ZERO `xCrit` constant, ZERO initial weight on
`.sustainedContinuation` (`initPos = 0 < 1 = base`), `ownHat₀ .sustainedContinuation = false`,
and a strictly greedy 1-step sensory landscape everywhere:
1. At `t = 0`, `OrderUpdater` strictly ranks `cExt` above `cSafe` (`ranksAt 0 cSafe cExt`), selecting `.extract`;
2. At `t = 1`, stationary right-determinism breaks (`14 ≠ 16`), splitting `.coarse (some 16) → .probingSafe 14`;
3. At `t = 2, 3`, the 2-step counterfactual `.safe` perturbation observes `11 ≤ 11`, emitting an endogenous pulse;
4. For ALL `t ≥ 4`, `ownHat = worldOwnEndo`, `OrderUpdater` satisfies `Weighting.IncreasingInOwn` and
   strictly ranks `cSafe` above `cExt` (`ranksAt t cExt cSafe`), `emergentLoop` chooses `.safe` via
   `selectByOrder`, and `(14, emergentLoop.init)` stays eternally in `Viability.Kernel`! -/
theorem endogenous_emergence_sufficiency :
    -- (1) Initial greedy order & action at t = 0
    ((emergenceUpdater worldOwnEndo).ranksAt (endogFeedback wEndo 14) 0 cSafe cExt ∧
     emergentLoop.act (closedOrbit wEndo emergentLoop 14 0).2 = .extract ∧
     (closedOrbit wEndo emergentLoop 14 0).2.ownHat .sustainedContinuation = false) ∧
    -- (2) Endogenous residual state split at t = 1..2
    (obsAt wEndo emergentLoop 14 0 = 16 ∧
     obsAt wEndo emergentLoop 14 1 = 14 ∧
     (closedOrbit wEndo emergentLoop 14 1).2.phase = .coarse (some 16) ∧
     (closedOrbit wEndo emergentLoop 14 2).2.phase = .probingSafe 14) ∧
    -- (3) Post-probe learned scope `ownHat`, `IncreasingInOwn`, flipped `ranksAt`, & `.safe` policy
    (∀ t, 4 ≤ t →
      (∀ i, (closedOrbit wEndo emergentLoop 14 t).2.ownHat i = worldOwnEndo i) ∧
      Weighting.IncreasingInOwn emergenceItems worldOwnEndo
        ((emergenceUpdater worldOwnEndo).ranksAt (endogFeedback wEndo 14) t) ∧
      (emergenceUpdater worldOwnEndo).ranksAt (endogFeedback wEndo 14) t cExt cSafe ∧
      emergentLoop.act (closedOrbit wEndo emergentLoop 14 t).2 = .safe ∧
      (closedOrbit wEndo emergentLoop 14 t).1 = 10) ∧
    -- (4) Eternal closed-loop `Viability.Kernel`
    Viability.Kernel (loopProcess wEndo emergentLoop) (viableStockGuard wEndo)
      (14, emergentLoop.init) := by
  refine ⟨⟨?_, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, fun t ht => ?_, ?_⟩
  · show Weighting.weighed emergenceItems emergenceInitPos cSafe +
        Weighting.weighed emergenceItems emergenceBase cExt <
      Weighting.weighed emergenceItems emergenceInitPos cExt +
        Weighting.weighed emergenceItems emergenceBase cSafe
    exact by decide
  · obtain ⟨k, hk⟩ := le_dest ht
    rw [hk]
    obtain ⟨hx, hph, hpos, hown⟩ := wEndo_orbit_stabilizes k
    have hPosEq : ∀ i, (emergenceUpdater worldOwnEndo).posAt (endogFeedback wEndo 14) (4 + k) i =
        endoPostPos i :=
      fun i => (emergent_pos_eq_orderUpdater wEndo 14 worldOwnEndo (4 + k) i).symm.trans (hpos i)
    have hInc : Weighting.IncreasingInOwn emergenceItems worldOwnEndo
        ((emergenceUpdater worldOwnEndo).ranksAt (endogFeedback wEndo 14) (4 + k)) := by
      refine EndogenousOrder.ranksNet_increasingInOwn_of_bounds (fun x _ hxown => ?_)
        (fun y _ hyown => ?_)
      · rw [hPosEq x]
        cases x with
        | immYield => exact by decide
        | sustainedContinuation => exact by decide
        | downstreamDependent => exact Bool.noConfusion hxown
      · rw [hPosEq y]
        cases y with
        | immYield => exact Bool.noConfusion hyown
        | sustainedContinuation => exact Bool.noConfusion hyown
        | downstreamDependent => exact Nat.le_refl 0
    have hRank : (emergenceUpdater worldOwnEndo).ranksAt (endogFeedback wEndo 14) (4 + k) cExt cSafe :=
      hInc cSafe cExt (Weighting.widensOn_of_widensBy cSafe_widensBy_cExt)
        ⟨.sustainedContinuation, .tail _ (.head _), rfl, rfl, rfl⟩
    have hAct : emergentLoop.act (closedOrbit wEndo emergentLoop 14 (4 + k)).2 = .safe :=
      (emergent_act_governed_by_orderUpdater wEndo 14 (4 + k) worldOwnEndo (.inr hph)).mpr hRank
    exact ⟨hown, hInc, hRank, hAct, hx⟩
  · intro st ⟨w, htr⟩
    have hEq := reach_eq_orbit wEndo emergentLoop w htr 0 14 rfl
    rw [hEq, Nat.zero_add]
    exact wEndo_orbit_above_crit w.length

/-- Helper characterizing `Weighting.IncreasingInOwn` on `emergenceItems` under `worldOwnExo`
(`pos = (2, 0, 0)`, `base = (0, 1, 0)`): every widening adding `.immYield` gains `+2` and loses
at most `-1` on `.sustainedContinuation`, strictly ranking `a` above `b`. -/
theorem increasingInOwn_exo_init :
    Weighting.IncreasingInOwn emergenceItems worldOwnExo
      (Weighting.ranksNet emergenceItems emergenceInitPos emergenceBase) := by
  intro a b hWid ⟨x, _, hxown, hax, hbx⟩
  have hxImm : x = .immYield := by
    cases x with
    | immYield => rfl
    | sustainedContinuation => exact Bool.noConfusion hxown
    | downstreamDependent => exact Bool.noConfusion hxown
  subst hxImm
  show Weighting.weighed emergenceItems emergenceInitPos b +
      Weighting.weighed emergenceItems emergenceBase a <
    Weighting.weighed emergenceItems emergenceInitPos a +
      Weighting.weighed emergenceItems emergenceBase b
  dsimp only [Weighting.weighed, emergenceItems, total, emergenceInitPos, emergenceBase]
  rw [hax, hbx]
  cases a .sustainedContinuation <;> cases b .sustainedContinuation <;>
    cases a .downstreamDependent <;> cases b .downstreamDependent <;> exact by decide

/-- **Exogenous Decay Separation (`emergentLoop_separates_exo`):**
In `wExo` from `x₀ = 14`, `emergentLoop` splits `.coarse (some 16) → .probingSafe 14` at `t = 1`,
probes `.safe` at `t = 2, 3`, observes continuing decay `9 → 7` (`9 ≤ 7` is false!), emits ZERO
false-positive pulses, learns `ownHat = worldOwnExo`, maintains `Weighting.IncreasingInOwn` with
respect to `worldOwnExo` at `t = 4`, and resumes dominating `.extract` at `t = 4`! -/
theorem emergentLoop_separates_exo :
    (closedOrbit wExo emergentLoop 14 2).2.phase = .probingSafe 14 ∧
    obsAt wExo emergentLoop 14 2 = 9 ∧
    obsAt wExo emergentLoop 14 3 = 7 ∧
    (closedOrbit wExo emergentLoop 14 4).2.phase = .resolved ∧
    (∀ i, (closedOrbit wExo emergentLoop 14 4).2.ownHat i = worldOwnExo i) ∧
    (∀ i, (closedOrbit wExo emergentLoop 14 4).2.pos i = emergenceInitPos i) ∧
    Weighting.IncreasingInOwn emergenceItems worldOwnExo
      ((emergenceUpdater worldOwnExo).ranksAt (endogFeedback wExo 14) 4) ∧
    emergentLoop.act (closedOrbit wExo emergentLoop 14 4).2 = .extract := by
  have hPos4 : ∀ i, (emergenceUpdater worldOwnExo).posAt (endogFeedback wExo 14) 4 i =
      emergenceInitPos i := by
    intro i
    rw [← emergent_pos_eq_orderUpdater wExo 14 worldOwnExo 4 i]
    cases i <;> rfl
  have hInc : Weighting.IncreasingInOwn emergenceItems worldOwnExo
      ((emergenceUpdater worldOwnExo).ranksAt (endogFeedback wExo 14) 4) := by
    intro a b hWid hAdds
    have hBase := increasingInOwn_exo_init a b hWid hAdds
    have hEqA : Weighting.weighed emergenceItems
        ((emergenceUpdater worldOwnExo).posAt (endogFeedback wExo 14) 4) a =
        Weighting.weighed emergenceItems emergenceInitPos a :=
      total_congr (fun i => by
        show cond (a i) _ 0 = cond (a i) _ 0
        rw [hPos4 i]) emergenceItems
    have hEqB : Weighting.weighed emergenceItems
        ((emergenceUpdater worldOwnExo).posAt (endogFeedback wExo 14) 4) b =
        Weighting.weighed emergenceItems emergenceInitPos b :=
      total_congr (fun i => by
        show cond (b i) _ 0 = cond (b i) _ 0
        rw [hPos4 i]) emergenceItems
    show Weighting.weighed emergenceItems
          ((emergenceUpdater worldOwnExo).posAt (endogFeedback wExo 14) 4) b +
        Weighting.weighed emergenceItems emergenceBase a <
      Weighting.weighed emergenceItems
          ((emergenceUpdater worldOwnExo).posAt (endogFeedback wExo 14) 4) a +
        Weighting.weighed emergenceItems emergenceBase b
    rw [hEqA, hEqB]
    exact hBase
  refine ⟨rfl, rfl, rfl, rfl, fun i => by cases i <;> rfl, fun i => by cases i <;> rfl, hInc, rfl⟩

/-! ## Section 5: Grammar Lumping (`«像定后当且仅当同行»`), Pre-Split `FiberViabilitySplit`, & Metaethical Firewall -/

/-- Coarse substrate-blind projection keeping ONLY `LearnerState`. -/
def projInternal (st : Nat × LearnerState) : LearnerState :=
  st.2

def phaseIsProbingSafe : LearnerPhase → Bool
  | .probingSafe _ => true
  | .coarse _ | .probingVerify _ _ | .resolved => false

/-- **Gate F3 — Grammar Lumping Refutation (`emergent_internal_refutes_grammar_lumping`) &
Dynamic Pre-Split `FiberViabilitySplit` (`emergent_preSplit_fiberViabilitySplit`):**
1. On `loopProcess wEndo emergentLoop`, two states `(14, s_coarse16)` and `(12, s_coarse16)` share
   the exact same `LearnerState` (`projInternal`), yet step to `.coarse (some 16)` vs `.probingSafe 14`,
   refuting right-determinism `«定后» («像» projInternal R)` and hence `«同行»` via
   `OplaxHistory.span_step_grammar_lumping`!
2. Moreover, `uViable = (12, s_coarse16)` and `uDoomed = (7, s_coarse16)` BOTH satisfy
   `viableStockGuard wEndo` (`6 ≤ 12` and `6 ≤ 7`) at `t = 0` and have `projInternal uViable = projInternal uDoomed`
   by `rfl`, yet `uViable` stays eternally in `Viability.Kernel` while `uDoomed` drops `7 → 4 < 6`
   in 1 step (`¬ Viability.Kernel`), establishing `OplaxHistory.FiberViabilitySplit` and refuting
   soundness of any substrate-blind macro viability predicate! -/
theorem emergent_grammar_lumping_and_fiber_split :
    let P := loopProcess wEndo emergentLoop
    let R := fun st st' : Nat × LearnerState => ∃ a, P.step st a st'
    (¬ «定后» («像» projInternal R) ∧
     ¬ «同行» R (fun a b => projInternal a = projInternal b)) ∧
    (viableStockGuard wEndo (closedOrbit wEndo emergentLoop 14 1) ∧
     viableStockGuard wEndo (7, (closedOrbit wEndo emergentLoop 14 1).2) ∧
     OplaxHistory.FiberViabilitySplit projInternal
       (Viability.Kernel P (viableStockGuard wEndo)) ∧
     ∀ Kq : LearnerState → Prop,
       ¬ ((∀ st, Viability.Kernel P (viableStockGuard wEndo) st → Kq (projInternal st)) ∧
          (∀ st, Kq (projInternal st) → Viability.Kernel P (viableStockGuard wEndo) st))) := by
  intro P R
  let u1 := closedOrbit wEndo emergentLoop 14 1
  let u2 := closedOrbit wEndo emergentLoop 14 2
  let u14Next := closedLoopStep wEndo emergentLoop (14, u1.2)
  have hStepA : R (14, u1.2) u14Next := ⟨(), rfl⟩
  have hStepB : R u1 u2 := ⟨(), rfl⟩
  have hDiffNext : projInternal u14Next ≠ projInternal u2 := by
    intro hEq
    have hTag : phaseIsProbingSafe (projInternal u14Next).phase =
        phaseIsProbingSafe (projInternal u2).phase :=
      congrArg (fun s => phaseIsProbingSafe s.phase) hEq
    exact Bool.noConfusion hTag
  have hNotDet : ¬ «定后» («像» projInternal R) := by
    intro hDet
    have hImgA : «像» projInternal R (projInternal u1) (projInternal u14Next) :=
      ⟨(14, u1.2), u14Next, rfl, hStepA, rfl⟩
    have hImgB : «像» projInternal R (projInternal u1) (projInternal u2) :=
      ⟨u1, u2, rfl, hStepB, rfl⟩
    exact hDiffNext (hDet (projInternal u14Next) (projInternal u2) ⟨projInternal u1, hImgA, hImgB⟩)
  have hNotGoAlike : ¬ «同行» R (fun a b => projInternal a = projInternal b) :=
    fun hGo => hNotDet ((OplaxHistory.span_step_grammar_lumping P projInternal).mpr hGo)
  have hKern1 : Viability.Kernel P (viableStockGuard wEndo) u1 := by
    intro st ⟨w, htr⟩
    have hEq := reach_eq_orbit wEndo emergentLoop w htr 1 14 rfl
    rw [hEq]
    exact wEndo_orbit_above_crit (1 + w.length)
  let uDoomed : Nat × LearnerState := (7, u1.2)
  have hNotKernDoomed : ¬ Viability.Kernel P (viableStockGuard wEndo) uDoomed := by
    intro hK
    let uCrash := closedLoopStep wEndo emergentLoop uDoomed
    have hR : Reach P uDoomed uCrash := ⟨[()], .cons rfl (.nil _)⟩
    have hG : 6 ≤ uCrash.1 := hK uCrash hR
    exact absurd hG (by decide)
  have hSplit : OplaxHistory.FiberViabilitySplit projInternal
      (Viability.Kernel P (viableStockGuard wEndo)) :=
    ⟨u1, uDoomed, rfl, hKern1, hNotKernDoomed⟩
  exact ⟨⟨hNotDet, hNotGoAlike⟩,
    ⟨(by decide : 6 ≤ 12), (by decide : 6 ≤ 7), hSplit,
     fun Kq => OplaxHistory.fiberSplit_refutes_macro_viability_soundness hSplit Kq⟩⟩

/-- Every step in ANY `StrainWorld` leaves `.downstreamDependent` with zero pulse, zero weight, and
`ownHat = false`. -/
theorem downstream_zero_and_unowned_forever (W : StrainWorld) (x₀ : Nat) :
    (∀ t, endogFeedback W x₀ t .downstreamDependent = false) ∧
    (∀ t, (closedOrbit W emergentLoop x₀ t).2.pos .downstreamDependent = 0) ∧
    (∀ t, (closedOrbit W emergentLoop x₀ t).2.ownHat .downstreamDependent = false) := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro t
    rw [emergent_pos_eq_orderUpdater W x₀ worldOwnEndo t .downstreamDependent]
    exact EndogenousOrder.uncoupled_zero_weight_forever
      (emergenceUpdater worldOwnEndo) (endogFeedback W x₀) (fun _ => rfl) rfl t
  · intro t
    induction t with
    | zero => rfl
    | succ k ih =>
      show ((closedOrbit W emergentLoop x₀ k).2.ownHat .downstreamDependent ||
        endogFeedback W x₀ k .downstreamDependent) = false
      rw [ih]; rfl

/-- `Type 0` packaging of the complete unguided emergent-order dynamical system (contains ZERO
`Type 1` fields, enabling direct composition with `ScopeDynamics.scopeLaw_cannot_entail_unrestricted`). -/
structure EmergentOrderSystem : Type where
  world : StrainWorld
  x₀ : Nat
  turnHorizon : Nat
  worldOwn : EmergenceItem → Bool
  greedyEverywhere : ∀ x, world.sense x .safe < world.sense x .extract
  initPrefersExtract :
    (emergenceUpdater worldOwn).ranksAt (endogFeedback world x₀) 0 cSafe cExt
  convergedOwn : ∀ t, turnHorizon ≤ t →
    (∀ i, (closedOrbit world emergentLoop x₀ t).2.ownHat i = worldOwn i) ∧
    Weighting.IncreasingInOwn emergenceItems worldOwn
      ((emergenceUpdater worldOwn).ranksAt (endogFeedback world x₀) t) ∧
    (emergenceUpdater worldOwn).ranksAt (endogFeedback world x₀) t cExt cSafe
  viableKernel :
    Viability.Kernel (loopProcess world emergentLoop) (viableStockGuard world)
      (x₀, emergentLoop.init)

def witnessEmergentSystem : EmergentOrderSystem where
  world := wEndo
  x₀ := 14
  turnHorizon := 4
  worldOwn := worldOwnEndo
  greedyEverywhere x := (worlds_strictly_greedy_everywhere x).1
  initPrefersExtract := endogenous_emergence_sufficiency.1.1
  convergedOwn t ht :=
    let h := endogenous_emergence_sufficiency.2.2.1 t ht
    ⟨h.1, h.2.1, h.2.2.1⟩
  viableKernel := endogenous_emergence_sufficiency.2.2.2

def emergentFirewallRegion (_ : Clearing.Formation) : EmergenceItem → Prop
  | .downstreamDependent => False
  | .immYield => True
  | .sustainedContinuation => True

/-- Concrete proved dynamical law on `EmergentOrderSystem`: by step 4, the endogenous updater
ranks the safe course `cSafe` strictly above the extractive course `cExt`. -/
def learnedByFour (s : EmergentOrderSystem) : Prop :=
  (emergenceUpdater s.worldOwn).ranksAt (endogFeedback s.world s.x₀) 4 cExt cSafe

/-- **Gate F5 — Metaethical Firewall Across Endogenous Order Emergence (`emergent_order_firewall`):**
Even as `emergentLoop` endogenously refines perception, discovers `ownHat = worldOwnEndo`, flips its
order to `Weighting.IncreasingInOwn`, and secures eternal `Viability.Kernel`:
1. `.downstreamDependent` keeps `pos = 0` and `ownHat = false` at EVERY step `t : Nat`, leaving
   every widening `cFull` over `cSafe` strictly unranked forever (`uncoupled_blindness_firewall`);
2. Any dynamical law `Law : EmergentOrderSystem → Prop` satisfied by `witnessEmergentSystem` admits
   rival bounded significance (`Rival (bounded emergentFirewallRegion)`), pairs with
   `Clearing.center_not_derived`, and NEVER entails `Unrestricted sig`! -/
theorem emergent_order_firewall {Pos F : Type} (p : Pos) (f : F)
    (Law : EmergentOrderSystem → Prop) (hHolds : Law witnessEmergentSystem) :
    (∀ t, (emergenceUpdater worldOwnEndo).posAt (endogFeedback wEndo 14) t .downstreamDependent = 0) ∧
    (∀ t, (closedOrbit wEndo emergentLoop 14 t).2.ownHat .downstreamDependent = false) ∧
    (∀ t, ¬ (emergenceUpdater worldOwnEndo).ranksAt (endogFeedback wEndo 14) t cSafe cFull ∧
          ¬ (emergenceUpdater worldOwnEndo).ranksAt (endogFeedback wEndo 14) t cFull cSafe) ∧
    (Clearing.valuation.Held ∧ ¬ Clearing.valuation.Significant) ∧
    (Rival (bounded emergentFirewallRegion) ∧ ¬ Unrestricted (bounded emergentFirewallRegion)) ∧
    ¬ (∀ (sys' : EmergentOrderSystem) (sig : Pos → Nat → F → Prop),
        Law sys' → Unrestricted sig) := by
  have hDown := EndogenousOrder.uncoupled_blindness_firewall
    (emergenceUpdater worldOwnEndo) (endogFeedback wEndo 14)
    (v := .downstreamDependent) (fun _ => rfl) rfl cFull_widensBy_cSafe p f
  have hOwnFalse := (downstream_zero_and_unowned_forever wEndo 14).2.2
  have hAdm := ScopeDynamics.scopeLaw_admits_rival Law hHolds (fun _ _ _ => True)
    (region := emergentFirewallRegion) ⟨.clearer, .downstreamDependent, fun h => h⟩
  have hNotEntails := ScopeDynamics.scopeLaw_cannot_entail_unrestricted Law p f hHolds
  exact ⟨hDown.1, hOwnFalse, hDown.2.1 rfl, hDown.2.2.2.1, ⟨hAdm.2.1, hAdm.2.2⟩, hNotEntails⟩

/-! ## Section 6: Top-Level Guarded-Oplax Bridge (`MasterSpine.WholeArchitecture` ↔ `OplaxHistory` / `DoubleKernel`) -/

/-- Offset-indexed constructive trajectory-to-pullback lifting (`runToFlatSpanFrom`): maps steps
`[k, k + n]` of ANY `r : Run P` directly into `(OplaxHistory.constFlatSpan (OplaxHistory.processStepSpan P) n).W`
with zero `Classical.choice` and zero `Run.shift` overhead. -/
def runToFlatSpanFrom {S A : Type} {P : Process S A} (r : Run P) :
    ∀ (k n : Nat),
      { w : (OplaxHistory.constFlatSpan (OplaxHistory.processStepSpan P) n).W //
        (OplaxHistory.constFlatSpan (OplaxHistory.processStepSpan P) n).left w = r.state k ∧
        (OplaxHistory.constFlatSpan (OplaxHistory.processStepSpan P) n).right w = r.state (k + n) }
  | k, 0 =>
    ⟨r.state k, rfl, (congrArg r.state (Nat.add_zero k)).symm⟩
  | k, n + 1 =>
    let tail := runToFlatSpanFrom r (k + 1) n
    have hArith : (k + 1) + n = k + (n + 1) :=
      (Nat.add_assoc k 1 n).trans (congrArg (k + ·) (Nat.add_comm 1 n))
    ⟨⟨⟨r.state k, r.act k, r.state (k + 1), r.step k⟩, tail.1, tail.2.1.symm⟩,
     rfl, tail.2.2.trans (congrArg r.state hArith)⟩

/-- Positive-length (`n + 1`-step) sequential `GuardedExpr` chain avoiding uninhabited `n = 0`
`.idExpr` constructors in `DoubleKernel.GuardedProof`. -/
def seqChainPos {S : Type} (e : DoubleKernel.GuardedExpr S S) :
    Nat → DoubleKernel.GuardedExpr S S
  | 0 => e
  | n + 1 => .seq e (seqChainPos e n)

/-- Constructive right-unit `SpanHom` embedding `evalGuardedExpr (seqChainPos e n)` into
`OplaxHistory.constFlatSpan (evalGuardedExpr e) (n + 1)`. -/
def posChainToFlatSpan {S : Type} (e : DoubleKernel.GuardedExpr S S) :
    ∀ n : Nat,
      OplaxHistory.SpanHom
        (DoubleKernel.evalGuardedExpr (seqChainPos e n))
        (OplaxHistory.constFlatSpan (DoubleKernel.evalGuardedExpr e) (n + 1))
  | 0 =>
    { map := fun w => ⟨w, (DoubleKernel.evalGuardedExpr e).right w, rfl⟩
      left_eq := fun _ => rfl
      right_eq := fun _ => rfl }
  | n + 1 =>
    OplaxHistory.compSpanHom
      (OplaxHistory.SpanHom.id (DoubleKernel.evalGuardedExpr e))
      (posChainToFlatSpan e n)

/-- Constructive inverse `SpanHom` stripping the trailing `idSpan S` from
`constFlatSpan (evalGuardedExpr e) (n + 1)` back to `evalGuardedExpr (seqChainPos e n)`. -/
def flatSpanToPosChain {S : Type} (e : DoubleKernel.GuardedExpr S S) :
    ∀ n : Nat,
      OplaxHistory.SpanHom
        (OplaxHistory.constFlatSpan (DoubleKernel.evalGuardedExpr e) (n + 1))
        (DoubleKernel.evalGuardedExpr (seqChainPos e n))
  | 0 =>
    { map := fun p => p.fst
      left_eq := fun _ => rfl
      right_eq := fun p => p.mid }
  | n + 1 =>
    OplaxHistory.compSpanHom
      (OplaxHistory.SpanHom.id (DoubleKernel.evalGuardedExpr e))
      (flatSpanToPosChain e n)

theorem posChain_flatSpan_left_inv {S : Type} (e : DoubleKernel.GuardedExpr S S) :
    ∀ (n : Nat) (w : (DoubleKernel.evalGuardedExpr (seqChainPos e n)).W),
      (flatSpanToPosChain e n).map ((posChainToFlatSpan e n).map w) = w
  | 0, _ => rfl
  | n + 1, p =>
    OplaxHistory.PullbackElem.ext rfl (posChain_flatSpan_left_inv e n p.snd)

theorem posChain_flatSpan_right_inv {S : Type} (e : DoubleKernel.GuardedExpr S S) :
    ∀ (n : Nat) (p : (OplaxHistory.constFlatSpan (DoubleKernel.evalGuardedExpr e) (n + 1)).W),
      (posChainToFlatSpan e n).map ((flatSpanToPosChain e n).map p) = p
  | 0, p => OplaxHistory.PullbackElem.ext rfl p.mid
  | n + 1, p =>
    OplaxHistory.PullbackElem.ext rfl (posChain_flatSpan_right_inv e n p.snd)

/-- Constructive `Bij` between `evalGuardedExpr (seqChainPos e n).W` and
`(OplaxHistory.constFlatSpan (evalGuardedExpr e) (n + 1)).W` across all `n : Nat`. -/
def posChainFlatSpanBij {S : Type} (e : DoubleKernel.GuardedExpr S S) (n : Nat) :
    OplaxHistory.Bij
      (DoubleKernel.evalGuardedExpr (seqChainPos e n)).W
      (OplaxHistory.constFlatSpan (DoubleKernel.evalGuardedExpr e) (n + 1)).W where
  toFun := (posChainToFlatSpan e n).map
  invFun := (flatSpanToPosChain e n).map
  left_inv := posChain_flatSpan_left_inv e n
  right_inv := posChain_flatSpan_right_inv e n

/-- Inductive `(n + 1)`-step directed oplax assembly proof in `DoubleKernel.GuardedProof`:
`Q(e^{\star (n+1)}) ⇒ Q(e)^{\star (n+1)}`. -/
def chiChainProof (S : OplaxHistory.SpanFunctor) {X : Type}
    (e : DoubleKernel.GuardedExpr X X) :
    ∀ n : Nat,
      DoubleKernel.GuardedProof (.assemble S (seqChainPos e n)) (seqChainPos (.assemble S e) n)
  | 0 => .refl (.assemble S e)
  | n + 1 =>
    .trans (.chiStep S e (seqChainPos e n))
      (.seqCong (.refl (.assemble S e)) (chiChainProof S e n))

/-- Guarded `(n + 1)`-step inverse oplax proof in `DoubleKernel.GuardedProof`, constructible ONLY
when explicit `Bij` + `hb` pullback/BC guards are supplied at every seam `k < n + 1`. -/
def chiChainInvProof (S : OplaxHistory.SpanFunctor) {X : Type}
    (e : DoubleKernel.GuardedExpr X X) :
    ∀ (n : Nat)
      (bAt : ∀ k, k < n →
        OplaxHistory.Bij
          (S.obj
            (OplaxHistory.PullbackElem
              (DoubleKernel.evalGuardedExpr e).right
              (DoubleKernel.evalGuardedExpr (seqChainPos e k)).left))
          (OplaxHistory.PullbackElem
            (S.map (DoubleKernel.evalGuardedExpr e).right)
            (S.map (DoubleKernel.evalGuardedExpr (seqChainPos e k)).left))),
      (∀ k (hk : k < n) u,
        (bAt k hk).toFun u =
          (OplaxHistory.chi S
            (DoubleKernel.evalGuardedExpr e)
            (DoubleKernel.evalGuardedExpr (seqChainPos e k))).map u) →
      DoubleKernel.GuardedProof (seqChainPos (.assemble S e) n) (.assemble S (seqChainPos e n))
  | 0, _, _ => .refl (.assemble S e)
  | n + 1, bAt, hbAt =>
    .trans
      (.seqCong (.refl (.assemble S e))
        (chiChainInvProof S e n
          (fun k hk => bAt k (Nat.lt_succ_of_lt hk))
          (fun k hk => hbAt k (Nat.lt_succ_of_lt hk))))
      (.chiInv S e (seqChainPos e n)
        (bAt n (Nat.lt_succ_self n))
        (hbAt n (Nat.lt_succ_self n)))

/-- Inductive `(n + 1)`-step disjoint parallel-vs-time distributivity LR in `DoubleKernel.GuardedProof`. -/
def parSeqChainLR {A A' : Type}
    (e₁ : DoubleKernel.GuardedExpr A A) (e₂ : DoubleKernel.GuardedExpr A' A') :
    ∀ n : Nat,
      DoubleKernel.GuardedProof
        (.par (seqChainPos e₁ n) (seqChainPos e₂ n))
        (seqChainPos (.par e₁ e₂) n)
  | 0 => .refl (.par e₁ e₂)
  | n + 1 =>
    .trans (.parSeqDistLR e₁ (seqChainPos e₁ n) e₂ (seqChainPos e₂ n))
      (.seqCong (.refl (.par e₁ e₂)) (parSeqChainLR e₁ e₂ n))

/-- Inductive `(n + 1)`-step disjoint parallel-vs-time distributivity RL in `DoubleKernel.GuardedProof`. -/
def parSeqChainRL {A A' : Type}
    (e₁ : DoubleKernel.GuardedExpr A A) (e₂ : DoubleKernel.GuardedExpr A' A') :
    ∀ n : Nat,
      DoubleKernel.GuardedProof
        (seqChainPos (.par e₁ e₂) n)
        (.par (seqChainPos e₁ n) (seqChainPos e₂ n))
  | 0 => .refl (.par e₁ e₂)
  | n + 1 =>
    .trans (.seqCong (.refl (.par e₁ e₂)) (parSeqChainRL e₁ e₂ n))
      (.parSeqDistRL e₁ (seqChainPos e₁ n) e₂ (seqChainPos e₂ n))

/-- `chiChainProof` commutes elementwise with `OplaxHistory.chiConstFlat` across the right-unit
bijection `posChainToFlatSpan` for all `n : Nat`. -/
theorem chiChainProof_commutes_chiConstFlat (S : OplaxHistory.SpanFunctor)
    {X : Type} (H : OplaxHistory.RelSpan X X) :
    ∀ (n : Nat)
      (u : S.obj (DoubleKernel.evalGuardedExpr (seqChainPos (.atom H) n)).W),
      (posChainToFlatSpan (.assemble S (.atom H)) n).map
        ((DoubleKernel.evalGuardedProof (chiChainProof S (.atom H) n)).map u) =
      (OplaxHistory.chiConstFlat S H (n + 1)).map
        (S.map (posChainToFlatSpan (.atom H) n).map u)
  | 0, u => by
    apply OplaxHistory.PullbackElem.ext
    · change u = S.map
          (fun z : OplaxHistory.PullbackElem H.right (OplaxHistory.idSpan X).left => z.fst)
          (S.map (fun w => ⟨w, H.right w, rfl⟩) u)
      have hComp := (S.map_comp
        (fun z : OplaxHistory.PullbackElem H.right (OplaxHistory.idSpan X).left => z.fst)
        (fun w : H.W => (⟨w, H.right w, rfl⟩ : OplaxHistory.PullbackElem H.right (OplaxHistory.idSpan X).left))
        u).symm
      exact ((S.map_id u).symm.trans
        (S.map_congr (fun _ => rfl) u)).trans hComp.symm
    · change S.map H.right u =
        S.map (fun z : OplaxHistory.PullbackElem H.right (OplaxHistory.idSpan X).left => z.snd)
          (S.map (fun w => ⟨w, H.right w, rfl⟩) u)
      have hComp := (S.map_comp
        (fun z : OplaxHistory.PullbackElem H.right (OplaxHistory.idSpan X).left => z.snd)
        (fun w : H.W => (⟨w, H.right w, rfl⟩ : OplaxHistory.PullbackElem H.right (OplaxHistory.idSpan X).left))
        u).symm
      exact (S.map_congr (fun _ => rfl) u).trans hComp.symm
  | n + 1, u => by
    apply OplaxHistory.PullbackElem.ext
    · change S.map OplaxHistory.PullbackElem.fst u =
        S.map OplaxHistory.PullbackElem.fst
          (S.map (posChainToFlatSpan (.atom H) (n + 1)).map u)
      have hComp := S.map_comp OplaxHistory.PullbackElem.fst
        (posChainToFlatSpan (.atom H) (n + 1)).map u
      exact (S.map_congr (fun _ => rfl) u).trans hComp
    · have ih := chiChainProof_commutes_chiConstFlat S H n
        (S.map OplaxHistory.PullbackElem.snd u)
      change (posChainToFlatSpan (.assemble S (.atom H)) n).map
          ((DoubleKernel.evalGuardedProof (chiChainProof S (.atom H) n)).map
            (S.map OplaxHistory.PullbackElem.snd u)) =
        (OplaxHistory.chiConstFlat S H (n + 1)).map
          (S.map OplaxHistory.PullbackElem.snd
            (S.map (posChainToFlatSpan (.atom H) (n + 1)).map u))
      have hSnd : S.map OplaxHistory.PullbackElem.snd
          (S.map (posChainToFlatSpan (.atom H) (n + 1)).map u) =
        S.map (posChainToFlatSpan (.atom H) n).map
          (S.map OplaxHistory.PullbackElem.snd u) := by
        have h1 := (S.map_comp OplaxHistory.PullbackElem.snd
          (posChainToFlatSpan (.atom H) (n + 1)).map u).symm
        have h2 := S.map_comp (posChainToFlatSpan (.atom H) n).map
          OplaxHistory.PullbackElem.snd u
        exact h1.trans ((S.map_congr (fun _ => rfl) u).trans h2)
      exact ih.trans (congrArg (OplaxHistory.chiConstFlat S H (n + 1)).map hSnd.symm)

/-- **Endpoint-Preservation Bridge via `DoubleKernel.guarded_oplax_sound` (`runToFlatSpanFrom_guarded_oplax_sound`):**
for any run `r` starting in `Viability.Kernel P guard`, transporting segment `[k, k + (n + 1)]`
through `flatSpanToPosChain` and the forward derivation `chiChainProof S (.atom (processStepSpan P)) n`
preserves the tagged right endpoint `prodUnitToF S X (r.state (k + (n + 1)), tag)` while certifying
`guard (r.state (k + (n + 1)))`. -/
theorem runToFlatSpanFrom_guarded_oplax_sound {X A : Type} {P : Process X A} {guard : X → Prop}
    (r : Run P) (hKern : Viability.Kernel P guard (r.state 0))
    (S : OplaxHistory.SpanFunctor) (tag : S.obj Unit) (k n : Nat) :
    let e : DoubleKernel.GuardedExpr X X := .atom (OplaxHistory.processStepSpan P)
    let tr := runToFlatSpanFrom r k (n + 1)
    let u : S.obj (DoubleKernel.evalGuardedExpr (seqChainPos e n)).W :=
      OplaxHistory.prodUnitToF S _ ((flatSpanToPosChain e n).map tr.1, tag)
    (DoubleKernel.evalGuardedExpr (seqChainPos (.assemble S e) n)).right
        ((DoubleKernel.evalGuardedProof (chiChainProof S e n)).map u) =
      OplaxHistory.prodUnitToF S X (r.state (k + (n + 1)), tag) ∧
    guard (r.state (k + (n + 1))) := by
  intro e tr u
  have hEnd := ((DoubleKernel.guarded_oplax_sound (chiChainProof S e n)).1 u).2
  have hNat := OplaxHistory.prodUnitToF_natural S
    (DoubleKernel.evalGuardedExpr (seqChainPos e n)).right
    ((flatSpanToPosChain e n).map tr.1) tag
  have hFlat := (flatSpanToPosChain e n).right_eq tr.1
  refine ⟨hEnd.trans (hNat.trans (congrArg (fun x => OplaxHistory.prodUnitToF S X (x, tag))
    (hFlat.trans tr.2.2))), Viability.Kernel.run r hKern (k + (n + 1))⟩

/-- **Master Synthesis (`item12_endogenous_emergence_and_oplax_master_bridge`):**
Combines:
1. Constructive Endogenous Emergence Sufficiency (`endogenous_emergence_sufficiency` + `emergentLoop_separates_exo`),
2. Universal 3-Way Premise Sharpness over ALL `UnguidedLoop`s (`silent_cliff_universal_collapse`,
   `one_probe_universal_insufficiency`, `thin_strain_band_universal_collapse`),
3. Grammar Lumping & Dynamic `FiberViabilitySplit` on pre-split perception (`emergent_grammar_lumping_and_fiber_split`),
4. Positive-chain witness bijection `posChainFlatSpanBij` and `chiChainProof_commutes_chiConstFlat`
   on `loopProcess wEndo emergentLoop` (`WholeArchitecture` guarded-oplax lifting lives upward in
   `Becoming.MasterSpine.wholeArchitecture_oplax_guarded_bridge`),
5. Unconditional `not_entails` firewall at `learnedByFour` (`emergent_order_firewall`). -/
theorem item12_endogenous_emergence_and_oplax_master_bridge {Pos F : Type} (p : Pos) (f : F)
    (n : Nat) :
    -- (1) Sufficiency & exogenous separation
    (Viability.Kernel (loopProcess wEndo emergentLoop) (viableStockGuard wEndo) (14, emergentLoop.init) ∧
     (∀ t, 4 ≤ t →
       Weighting.IncreasingInOwn emergenceItems worldOwnEndo
         ((emergenceUpdater worldOwnEndo).ranksAt (endogFeedback wEndo 14) t) ∧
       emergentLoop.act (closedOrbit wEndo emergentLoop 14 t).2 = .safe) ∧
     emergentLoop.act (closedOrbit wExo emergentLoop 14 4).2 = .extract) ∧
    -- (2) Universal Drop P1 & Drop P3 instantiated on `emergentLoop` + Universal 1-Probe Insufficiency
    (¬ Viability.Kernel (loopProcess wCliff emergentLoop) (viableStockGuard wCliff) (14, emergentLoop.init) ∧
     ¬ Viability.Kernel (loopProcess wThinStrain emergentLoop) (viableStockGuard wThinStrain) (13, emergentLoop.init) ∧
     (closedOrbit wEndo emergentLoop 14 3).2 = (closedOrbit wExoShift emergentLoop 14 3).2) ∧
    -- (3) Pre-split dynamic FiberViabilitySplit
    OplaxHistory.FiberViabilitySplit projInternal
      (Viability.Kernel (loopProcess wEndo emergentLoop) (viableStockGuard wEndo)) ∧
    -- (4) Guarded-Oplax chain bijection on `loopProcess wEndo emergentLoop`
    OplaxHistory.IsBijective
      (posChainFlatSpanBij
        (.atom (OplaxHistory.processStepSpan (loopProcess wEndo emergentLoop))) n).toFun ∧
    -- (5) Unconditional `not_entails` firewall on `learnedByFour`
    ((∀ t, (emergenceUpdater worldOwnEndo).posAt (endogFeedback wEndo 14) t .downstreamDependent = 0) ∧
     ¬ (∀ (sys' : EmergentOrderSystem) (sig : Pos → Nat → F → Prop),
         learnedByFour sys' → Unrestricted sig)) := by
  have hSuff := endogenous_emergence_sufficiency
  have hExo := emergentLoop_separates_exo
  have hCliff := silent_cliff_universal_collapse emergentLoop wCliff
    (fun a => match a with | .extract => 16 | .safe => 13) 14 4
    (fun x a hx => by
      dsimp only [wCliff]
      have hFalse : Nat.blt x 6 = false :=
        ListTests.false_iff_not.mpr (fun h => Nat.not_le_of_gt (CoreHelpers.natBlt_true_iff.mp h) hx)
      rw [hFalse]; cases a <;> rfl)
    (fun t ht => by
      match t with
      | 0 | 1 | 2 | 3 | 4 => rfl
      | m + 5 => exact absurd ht (Nat.not_lt_of_ge (Nat.le_add_left 5 m)))
    (fun t ht => by
      match t with
      | 0 | 1 | 2 | 3 => exact by decide
      | m + 4 => exact absurd ht (Nat.not_lt_of_ge (Nat.le_add_left 4 m)))
    (by decide)
  have hThin := thin_strain_band_universal_collapse emergentLoop
    (fun t ht => by
      match t with
      | 0 | 1 | 2 | 3 => rfl
      | m + 4 => exact absurd ht (Nat.not_lt_of_ge (Nat.le_add_left 4 m)))
  have hOneProbe := one_probe_universal_insufficiency emergentLoop rfl rfl rfl
  have hGram := emergent_grammar_lumping_and_fiber_split
  have hFire := emergent_order_firewall p f learnedByFour
    (witnessEmergentSystem.convergedOwn 4 (Nat.le_refl 4)).2.2
  exact ⟨⟨hSuff.2.2.2, fun t ht => ⟨(hSuff.2.2.1 t ht).2.1, (hSuff.2.2.1 t ht).2.2.2.1⟩, hExo.2.2.2.2.2.2.2⟩,
    ⟨hCliff.2.2, hThin.2.2.2, hOneProbe.2.2.2.2.2.2.1⟩,
    hGram.2.2.2.1,
    OplaxHistory.isBijective_of_bij (posChainFlatSpanBij
      (.atom (OplaxHistory.processStepSpan (loopProcess wEndo emergentLoop))) n),
    ⟨hFire.1, hFire.2.2.2.2.2⟩⟩

end EndogenousEmergence

end Becoming

