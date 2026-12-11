# Round two, builder: the repaired macro-unit theorem and a landing candidate for the kernel

11 December 2026. Nothing was written inside `theories`. No `lake build`, no test suite.

## 0. What exists, and how it was checked

| File | Named theorems | `example`s | Definitions | Imports |
|---|---|---|---|---|
| `lean/build-Kernel.lean` | 42 | 8 | 10 | `Dao.Core.Persistence`, `Dao.Core.Boundaries` |
| `lean/build-Seams.lean` | 10 | 6 | 2 | `Composition`, `Openness`, `ScaleUnit`, `GroupFactorization`, `Witnesses`, and `Dao.Core.Kernel` |
| `lean/build-MacroUnit.lean` | 41 | 2 | 43 | `Dao.Core.ScaleUnit` and `Dao.Core.Kernel` |

Status of every statement in these files: **checked in scratch** against the built `Dao.Core` oleans, pinned toolchain
`leanprover/lean4:v4.30.0-rc2`. They are not in the `Dao` library, have not passed the architecture gate, are not
registered in `Test/Axioms.lean` or the anchor registry.

How the check runs. `Seams.lean` and `MacroUnit.lean` import `Dao.Core.Kernel`, which is not built. So the check
concatenates the files into one scratch file (all Core `import` lines first, then the bodies) and runs one `lean` on it:

- `（建方的检查脚本，未入仓）check.sh Kernel.lean` : 42 lines "does not depend on any axioms", nothing else.
- `... tools/check.sh Kernel.lean Seams.lean` : 52 such lines, nothing else.
- `... tools/check.sh Kernel.lean MacroUnit.lean` : 83 such lines, nothing else.
- `... tools/checkall.sh` : all three, with every `example` renamed to a theorem so that its axioms print too: 109 lines
  (93 theorems + 16 examples), no warning, no error; plus a mechanical scan (`tools/scan.lean`) over the compiled
  environment: 290 new non-internal declarations (definitions, structure projections and matchers included), **0 with any
  axiom**; **0 short-name collisions** between a direct child of a new namespace and a direct child of any
  `Dao.Core.<Module>` namespace. The scan was repeated with the whole `Dao.Core` barrel imported (1,343 existing names
  compared): same result. Logs are beside the scripts in `tools/`.

Tactics. Almost everything is a term. `subst`, `cases … with`, `exact` appear in three concrete-web proofs
(`steeredWebRefutesWithoutOffer`, `tornWebRefutesWithoutNext`, `brokenPillarTwoSafeDeadlock`). No `simp`, `omega`,
`decide`, `funext`, `propext`, `rw`.

One fact about Core style found on the way (checked in scratch): in this toolchain a `def` by pattern matching on two
discriminants with an overlapping catch-all (`| .p0, .v2 => true | … | _, _ => false`) depends on `propext`. The
definition has to be written as nested single-discriminant matches. `ringLocalMove` is written that way for this reason.

---

## 1. Task A: the repaired macro-unit theorem

### 1.1 Where the old construction stops, in one place

`CoupledZiWeb` has no field that relates its atlas to its moves. `siteStepConsistent` takes `GlobalSection atlas` as a
hypothesis, and `toMacroZi` puts `GlobalSection W.atlas` (a statement that mentions neither `s` nor `a`) into `step` and
into `guard`. Inside the real structure the atlas therefore *cannot* select moves. The smallest addition that lets it do
so is one function

```lean
frame : JointS → Act → Claim → AtlasVal
```

"the section that the move `(s, a)` writes". In every web below it is either "the local actions the move hands to the
sites" or "the action itself". It is a parameter here; at landing it should become a field of the web.

### 1.2 The variant of `toMacroZi`, and exactly how it differs

```lean
def Offers (s : JointS) (a : Act) : Prop :=
  W.allowed s a ∧ ∀ k, W.atlas.admissible k (frame s a)

def gluedProcess : Process JointS Act where
  step s a s' := Offers W frame s a ∧ s' = W.jointNext s a

def AboveFloor (s : JointS) : Prop := W.scale.le W.pooledFloor (W.pooledStorage s)

def gluedZi : Zi JointS MacroOut Act Chan ChanVal V   -- all fields as in toMacroZi except:
  step  := (gluedProcess W frame).step
  guard := fun s => AboveFloor W s ∧ Live (gluedProcess W frame) s
```

Differences from `toMacroZi`, all of them:

| field | `toMacroZi` | `gluedZi W frame` |
|---|---|---|
| `step s a s'` | `W.allowed s a ∧ GlobalSection W.atlas ∧ s' = W.jointNext s a` | `(W.allowed s a ∧ ∀ k, W.atlas.admissible k (frame s a)) ∧ s' = W.jointNext s a` |
| `guard s` | `floor ≤ pooledStorage s ∧ GlobalSection W.atlas` | `floor ≤ pooledStorage s ∧ ∃ a t, step s a t` |
| extra datum | none | `frame` |

Checked relations: every glued step is a `toMacroZi` step (`gluedStepIsMacroStep`); `toMacroZi` steps are exactly the
glued steps for *some constant* frame (`macroStepIffConstFrame`), which is the precise sense in which the old atlas is a
constant; `(gluedZi W frame).ViableBasin s` is the viability kernel of "above the floor and can step"
(`gluedBasinIffLiveKernel`).

### 1.3 The three premises (each a property of the web and its frame)

```lean
-- P1: the horizon is an exact labelled projection
structure ExactHorizon : Prop where
  offer : ∀ x y, W.macroHorizon x = W.macroHorizon y → ∀ a, Offers W frame x a → Offers W frame y a
  next  : ∀ x y, W.macroHorizon x = W.macroHorizon y → ∀ a, Offers W frame x a →
            W.macroHorizon (W.jointNext x a) = W.macroHorizon (W.jointNext y a)
  floor : ∀ x y, W.macroHorizon x = W.macroHorizon y → AboveFloor W x → AboveFloor W y

-- P2: pooled budget with replenishment
def PooledBudget : Prop :=
  ∀ s a, Offers W frame s a → W.scale.le (W.pooledDraw s a) (W.pooledSupply s a)

-- P3: local steps glue
def MovesGlue : Prop :=
  ∀ (s : JointS) (σ : Patch → Act), (∀ k, W.allowed s (σ k)) →
    (∀ k₁ k₂ c, W.atlas.covers k₁ c → W.atlas.covers k₂ c → frame s (σ k₁) c = frame s (σ k₂) c) →
    ∃ a, W.allowed s a ∧ ∀ k c, W.atlas.covers k c → frame s a c = frame s (σ k) c

def LocalMovesAgree (s : JointS) : Prop :=
  ∃ σ : Patch → Act, (∀ k, W.allowed s (σ k) ∧ W.atlas.admissible k (frame s (σ k))) ∧
    ∀ k₁ k₂ c, W.atlas.covers k₁ c → W.atlas.covers k₂ c → frame s (σ k₁) c = frame s (σ k₂) c

structure LocalStepsGlue : Prop where
  atlasLocal : AtlasLocal W.atlas
  merge : MovesGlue W frame
  moves : ∀ s, AboveFloor W s → LocalMovesAgree W frame s
```

What each premise is, exactly (all checked):

- **P1 is exactness, as an iff.** `gluedExactIff`: the steps of the observed process from `macroHorizon s` are exactly
  the observed steps from `s`, for all `s` and labels, **iff** `offer` and `next`. So `offer ∧ next` is not a sufficient
  condition chosen for convenience; it is the statement "the macro process is the joint process seen through the
  horizon, label by label". `floor` is the static half (the floor is readable).
- **P2 gives floor invariance** (`gluedFloorInvariant`). The proof is `Kernel.floorInvariantByDual` (that is,
  `Persistence.neutralPairInvariant` on the reversed order) applied to the existing `coupledZiWebMacroRetentive`
  (the summed retention law), with `W.cancellative` and the budget. Nothing is re-proved. Two things to say plainly:
  the *upper* dissipation law is not used for the floor (it bounds storage from above, which is the undualised
  `neutralPairInvariant`); and this derivation existed in substance inside the old `ziComposeEmergesMacroZi`
  (`ziRetentiveReplenishPreservesFloor`). What is new is that it is now literally the Persistence P2 construction on the
  dual scale, and that the web's ledger is literally a `Persistence.Network`: `siteNetwork W` and `siteNetworkDual W`
  are defined, and two `example`s show `toMacroZi.dissipativeUpper` is `Network.pooledLe` and
  `coupledZiWebMacroRetentive` is `pooledLeDual`. The two parallel primitives of dossier §3.5 ("耗散账本与网络汇总") are
  one.
- **P3 gives a step above the floor** (`gluedLiveAboveFloor`), through `offersOfLocalMoves`: take the family `σ`,
  merge it with `MovesGlue`, and use `AtlasLocal` to carry each patch's admissibility from its own move to the merged
  one. **Under `atlasLocal` and `merge`, the third field is equivalent to one-step liveness above the floor**:
  `localMovesAgreeIffLive : LocalMovesAgree W frame s ↔ Live (gluedProcess W frame) s`. I state this because the
  review's complaint about `hLive` applies here in a weaker form: P3 does not hide the conclusion, but its state-level
  part is the conclusion's one-step shadow written per patch plus agreement on overlaps. Its content over `hLive` is
  (i) it is checked patch by patch and pair by pair, (ii) the family need not contain any joint move
  (`exchangeRingWeb`: none of the three local moves is offered, their merge is), (iii) the Möbius web shows that
  "every patch" and "every pair" are not enough. A condition that is genuinely easier to check than liveness
  (no holonomy on a connected overlap graph, dossier M11) is not proved.
  "Each unit can step" enters only as `W.allowed`: `CoupledZiWeb` gives `allowed ⇒ unit steps`
  (`siteStepConsistent`) and not the converse, so liveness is not derived from the units' own `step` relations.

### 1.4 The theorem

```lean
theorem webMacroKernel
    (W : CoupledZiWeb Idx MicroS MicroOut JointS MacroOut Act Chan ChanVal Patch Claim AtlasVal V)
    (frame : JointS → Act → Claim → AtlasVal)
    (hP1 : ExactHorizon W frame) (hP2 : PooledBudget W frame) (hP3 : LocalStepsGlue W frame)
    (g : MacroOut → Prop) (s : JointS) :
    (ViabilityKernel (macroProcess W frame)
        (fun z => (macroFloor W z ∧ g z) ∧ Live (macroProcess W frame) z) (W.macroHorizon s) ↔
      ViabilityKernel (gluedProcess W frame)
        (fun x => (AboveFloor W x ∧ g (W.macroHorizon x)) ∧ Live (gluedProcess W frame) x) s) ∧
    (ViabilityKernel (gluedProcess W frame)
        (fun x => (AboveFloor W x ∧ g (W.macroHorizon x)) ∧ Live (gluedProcess W frame) x) s ↔
      AboveFloor W s ∧
        ViabilityKernel (gluedProcess W frame) (fun x => g (W.macroHorizon x)) s)
```

with `macroProcess W frame := observedProcess (gluedProcess W frame) W.macroHorizon` (the `a`-steps on observations are
the images of the joint `a`-steps), `macroFloor W := fiberDecode W.macroHorizon (AboveFloor W)`, and
`Live P s := ∃ a t, P.step s a t` (from `Kernel.lean`).

In words: for every guard `g` on observations, the macro process stays for ever inside "macro floor, `g`, and can step"
from the observation of `s` exactly when the joint process does so from `s`; and that happens exactly when `s` is above
the floor and the joint process never leaves `g`. The end-to-end form, used for the countermodels:

```lean
def MacroKernelExact (g : MacroOut → Prop) (s : JointS) : Prop :=
  ViabilityKernel (macroProcess W frame)
      (fun z => (macroFloor W z ∧ g z) ∧ Live (macroProcess W frame) z) (W.macroHorizon s) ↔
    AboveFloor W s ∧ ViabilityKernel (gluedProcess W frame) (fun x => g (W.macroHorizon x)) s

theorem webMacroKernelExact (hP1) (hP2) (hP3) (g) (s) : MacroKernelExact W frame g s
```

Which premise acts where. The first equivalence uses P1 only (`gluedExactIff`, then `Kernel.liveKernelDescends`, then
`fiberDecodeExactIff` for the floor). The second uses P2 and P3 only (`Kernel.liveFloorKernelIff`, with invariance from
P2 and liveness from P3). By the dossier's §8.4 test this is a composition, not a product: both act on the one carrier
`gluedProcess W frame`, the middle term is shared, and each premise has a web on which it alone fails and the end-to-end
statement fails.

### 1.5 Where I disagree with the brief, and the statement pushed to its end

The brief asks for: under P1, P2, P3 the macro kernel of "floor and can step" equals the joint one. That statement is
true, **and P1's dynamical half is not needed for it**:

```lean
theorem webFloorKernel
    (hFloor : ∀ x y, W.macroHorizon x = W.macroHorizon y → AboveFloor W x → AboveFloor W y)
    (hP2 : PooledBudget W frame) (hP3 : LocalStepsGlue W frame) (s : JointS) :
    (ViabilityKernel (macroProcess W frame)
        (fun z => macroFloor W z ∧ Live (macroProcess W frame) z) (W.macroHorizon s) ↔
      ViabilityKernel (gluedProcess W frame)
        (fun x => AboveFloor W x ∧ Live (gluedProcess W frame) x) s) ∧
    (ViabilityKernel (gluedProcess W frame)
        (fun x => AboveFloor W x ∧ Live (gluedProcess W frame) x) s ↔ AboveFloor W s)
```

(also `macroFloorKernelIff`: for every observation `z`, in or out of the image, `z` is in the macro kernel iff
`macroFloor W z`). Reason: P2 makes the floor an invariant, P3 makes every floor state live, so both kernels are simply
"the floor"; there is nothing left to descend. Consequences:

1. For the brief's conclusion **no web can satisfy P2, P3 and the readable floor and fail it**; `webFloorKernel` is that
   impossibility. So `gatedWeb` cannot be "the countermodel for the enabledness premise that satisfies the other
   premises". In fact `gatedWeb` fails liveness as well: `gatedStillComposes` now also proves that `(false, false)` is
   in `toMacroZi.ViableBasin` and has no step.
2. By the review's own standard a statement with an idle premise stops short. Pushed to its end it quantifies over
   every observable guard `g`; there exactness is needed, and that is `webMacroKernel`. The brief's statement is its
   case `g := fun _ => True` with a premise removed.
3. The same remark explains round one's `webBasinDescends`: it needed `hAllow` because it had no budget premise, so its
   guard was not invariant.

### 1.6 One web per premise (each satisfies the others and fails `MacroKernelExact`)

| Premise that fails | Web (all are real `CoupledZiWeb`s, in `MacroUnit.lean`) | What holds | Where the conclusion fails |
|---|---|---|---|
| P1 `offer` (offered moves agree on fibres) | `steeredWeb` = `stageOneWeb` with `allowed s a := a = s.2` | P2, P3, `next` (for all moves), `floor` | `steeredWebRefutesWithoutOffer`: guard "observation is `false`", state `(false,false)`. Jointly the state loops on itself; its fibre-mate `(false,true)` is offered `true`, which the macro process therefore takes to observation `true`. Right side true, left side false. |
| P1 `next` (moves respect fibres) | Core's `brokenPillarOneWeb` (`tornPairNext`), constant frame | P2, P3, `offer`, `floor` | `tornWebRefutesWithoutNext`: same guard and state, same shape of failure. |
| P2 (pooled budget) | `leakWeb`: one token store that gives a token away each step and is never fed | P1, P3 | `leakWebRefutesWithoutBudget`: trivial guard, state `1`; the step `1 → 0` leaves the floor; right side true, left side false. |
| P3 `moves` (one family agreeing on all overlaps) | `twistedRingWeb`: three free units, action = a section of Core's `mobiusAtlas` | P1, P2, `atlasLocal`, `merge`; every patch has an allowed admitted move; every two patches have admitted moves that agree where both cover (from `mobiusTricycleLocallyValidNoGlobal`) | `twistedRingRefutesWithoutGlue`: at every state, above the floor, no step at all; right side true (trivial guard), left side false. |

Not given: a web for P1 `floor` alone, for P3 `atlasLocal` alone, for P3 `merge` alone. These three fields are used in
the proof; that each is needed is not shown.

`brokenPillarTwoWeb` could not be reused for P2: at `(2,0)` it is above its pooled floor and has no allowed move, so it
fails liveness too. `brokenPillarTwoSafeDeadlock` (kept, now without `decide`) records the dossier's remark about it.

### 1.7 Webs on which the theorem applies

- **`exchangeWeb`** (`exchangeMacroKernel`, `exchangeWebNontrivial`). Two `tokenUnit` stores, floor 1 each, pooled
  floor 2; horizon = total. Joint action `true` moves one token from the left store if it has one, else from the right;
  joint action `false` ("dump") has both stores give. The atlas is one link over the two port ends: one end gives iff
  the other takes. Checked: the horizon merges `(2,1)` and `(1,2)`; the process moves (`(1,1) → (0,2)`), and at `(0,2)`
  the left store is under its own floor while the pool is not; at that move the left store alone has draw 1 and supply
  0, so no site balances alone and the budget holds only pooled; the dump at `(1,1)` is allowed, is **not** offered
  (the link rejects it), and **is** a step of the old `toMacroZi` to `(0,0)`, below the floor, so
  `(1,1) ∉ exchangeWeb.toMacroZi.ViableBasin` while `(1,1) ∈ (gluedZi exchangeWeb exchangeFrame).ViableBasin`.
  Liveness above the floor uses the floor (total ≥ 2 gives a token somewhere). In this web the atlas has one patch, so
  the gluing premise is checked directly.
- **`exchangeRingWeb`** (`exchangeRingMacroKernel`). The same two stores; the joint action is a section over the
  untwisted three-patch ring `ringAtlas`, admitted iff constant. Here all three premises do work at once: the budget is
  pooled only, the horizon merges states, and P3 is discharged with the family `ringLocalMove` of three local sections
  **none of which is offered at any state**; their merge is. This web is a formal witness (two sites, a three-claim
  handshake), not a model of anything.

### 1.8 What the repaired theorem does not give

- **P4 is not a premise.** `microStratum < macroStratum` appears nowhere. Nothing here needs the strata to differ, and
  nothing is proved about them.
- **Channels.** `macroChannels` is copied into `gluedZi` and is otherwise untouched. No statement about `readChan`,
  `intervene`, `causalScope` or write isolation of the macro unit.
- **"Emergence".** The macro object is a `Process MacroOut Act` and a predicate `macroFloor`; it is **not** a `Zi` on
  `MacroOut`. No ledger (storage, supply, draw) is constructed on observations; that needs the ledger to factor through
  the horizon and a section, and was not attempted. `gluedZi` still lives on `JointS`, as `toMacroZi` does. The theorem
  says when a given horizon is an exact window on a web that keeps its floor and keeps moving. It does not say such a
  horizon exists, that it is unique or coarsest, that the three premises are jointly necessary for any notion of macro
  unit, or that anything arises that was not put in. Iteration (using the macro unit as a micro unit of a next web) is
  not addressed.
- **Persistence here is invariance plus one more step from every kernel state** (`liveKernelLongTraces` gives traces of
  every finite length). No infinite run is constructed, no fairness, no choice of actions by a controller.
- **The budget is sufficient, not necessary**, and it is assumed at every offered move, not only at floor states.

---

## 2. Task B: the landing candidate

### 2.1 `Kernel.lean` (namespace `Dao.Core.Kernel`)

Notation: `K_R(G)` is `RelKernel R G`; `ker q` is "same value of `q`"; `VK_P(G)` is `ViabilityKernel P G`.

| § | Name | Statement |
|---|---|---|
| 1 | `RelKernel` (def) | `Gfp (guardBoxOp R G)` |
| 1 | `relKernelIffReach` | `K_R(G) s ↔ ∀ t, relClosure R s t → G t` |
| 1 | `relKernelIffCert` | `K_R(G) s ↔ ∃ K ∋ s, K ⊆ G, Closed R K` |
| 1 | `relKernelUnionIffCert` | `K_{R₁∨R₂}(G) s ↔ ∃ K ∋ s, K ⊆ G, Closed R₁ K, Closed R₂ K` |
| 1 | `relKernelKerIffFibre` | `K_{ker q}(G) s ↔ ∀ t, q s = q t → G t` |
| 1 | `relKernelExactIffReadsOff` | `G ⊆ K_{ker q}(G) ↔ ∃ d, ∀ s, G s ↔ d (q s)` |
| 1 | `reachIffRelClosure` | `Reach P s t ↔ relClosure (stepRel P) s t` |
| 2 | `readsOffOnIffFibers` | `(∃ d, ∀ s ∈ D, P s ↔ d (q s)) ↔ ∀ s t ∈ D, q s = q t → (P s ↔ P t)` |
| 2 | `factorsThroughSectionIff` | with a section of `q`: `f` factors through `q` iff `f` is constant on fibres |
| 3 | `lawTransferIffPathSim` | `(∀ P, Closed R P → Closed T (P∘q)) ↔ ∀ a b, T a b → relClosure R (q a) (q b)` |
| 3 | `kernelTransferIffPathSim` | `(∀ G a, K_R(G)(q a) → K_T(G∘q) a) ↔` the same path condition |
| 3 | `PathSim` (def), `pathSimIffClosedTransfer`, `pathSimKernelTransfer` | the relational form: a `T`-step from a `Sim`-pair is matched by an `R`-path |
| 3 | `kernelPullbackIff` | `(∀ G s, VK_Q(G)(q s) → VK_P(G∘q) s) ↔ ∀ s t, Reach P s t → Reach Q (q s) (q t)` |
| 3 | `kernelPushforwardIff` | `(∀ G s, VK_P(G∘q) s → VK_Q(G)(q s)) ↔ ∀ s r, Reach Q (q s) r → ∃ t, Reach P s t ∧ q t = r` |
| 3 | `kernelDescends` | exact labelled projection ⇒ `VK_P(G∘q) s ↔ VK_Q(G)(q s)` |
| 3 | `readoutIsolatedTransfers` | a readout sending steps to steps transfers closed laws and kernels, at every ambient state |
| 3 | `observedProcess` (def), `exactObservedIff` | the image process is exact iff successor images agree on fibres, label by label |
| 4 | `JointKernel` (def) | `K_{stepRel P ∨ ker q}(G)` |
| 4 | `jointKernelIffCert` | `JointKernel P q G s ↔ ∃ K ∋ s`, a `ViabilityCert` constant on fibres |
| 4 | `jointKernelCert` | the joint kernel is itself such a certificate |
| 4 | `jointKernelExactIff` | `VK ⊆ JointKernel ↔ VK` is constant on fibres |
| 4 | `exactReadableCertIff` | `(∃ c, ∀ s, c (q s) ↔ VK_P(G) s) ↔ VK_P(G)` is constant on fibres |
| 4 | `splitLeavesStateUncertified` | `q s = q t`, `t ∉ VK` ⇒ `s ∉ JointKernel` |
| 5 | `FiberLift`, `ReachLift` (defs), `fiberLiftTrace`, `reachLiftOfFiberLift`, `kernelClosedOfFiberLift`, `fiberLiftOfExact` | one-step lifting on fibres lifts traces; gives reach lifting; makes kernels of fibre-constant guards fibre-constant; holds for exact projections |
| 5 | `reachLiftIffReadableKernelsClosed` | `ReachLift P q ↔ ∀ g, VK_P(g∘q)` is constant on fibres |
| 6 | `Live` (def), `liveClosedOfFiberLift`, `blockedInGuardIsViable`, `kernelAntitoneStep`, `liveKernelLongTraces`, `liveDescends`, `liveKernelDescends` | continued operation: guard "`G` and can step" |
| 6 | `liveFloorKernelIff` | `F` invariant and live on `F` ⇒ `VK_P((F ∧ g) ∧ Live) s ↔ F s ∧ VK_P(g) s` |
| 7 | `admittedSplitPassesBad` | admitted class with a prefix split at every `T` ⇒ every sound prefix alarm is silent on an unsafe admitted trace |
| 7 | `lateSwitch` (def), `finiteLogNeverCertifies` | streams: class containing the constant stream and every late switch ⇒ the passed stream is `a` up to `T`, `b` at `T+1`, not constant |
| 8 | `composeUpTo` (def), `comparison`, `comparisonAbsorbing` | `e_{i+1} ≤ g_i(e_i)` ⇒ `e_n ≤ (g_{n-1}∘…∘g_0)(e_0)`; absorbing radius |
| 8 | `dualScale` (def), `dualRightCancellative`, `dualInterchange`, `pooledLeDual`, `floorInvariantByDual` | the reversed order; a network on it pools to the retention law; floor invariance is `neutralPairInvariant` there |

### 2.2 `Seams.lean` (namespace `Dao.Core.Seams`)

| § | Name | Statement |
|---|---|---|
| 1 | `openUnfoldingNoBoundedRank` | an open unfolding has no bounded weakly increasing rank that detects each growth of scope |
| 1 | `ltOfMemUpto`, `distinctUpto` | list lemmas for `Arithmetic.upto` |
| 1 | `unfoldsOneSpeakerOneGap`, `unfoldsGapSaidLater`, `unfoldsStageNeedsMembers`, `noUnfoldsOnListedCarrier` | no open unfolding on a carrier all of whose members are in one list |
| 2 | `globalSectionIffFlatStaticXiang` | local atlas with home cover: a global section exists iff some family of local sections is closed on the fibres of the patch-forgetting window |
| 3 | `diagAtlas`, `diagTwist` (defs), `gapUnsaidViaHolonomy` | `gapUnsaid` at `same := Eq`, proved by the holonomy obstruction on a one-patch atlas |
| 4 | `fisheryFeasibleDecoder` | on `source + store = 3`: `2 ≤ source ↔ store ≤ 1` |

### 2.3 `MacroUnit.lean` (namespace `Dao.Core.MacroUnit`)

§§1–5 are described in section 1 of this memo: `gluedStepIsMacroStep`, `macroStepIffConstFrame`, `liveIffOffers`,
`gluedBasinIffLiveKernel`, `upperAtScale`, `lowerAtScale`, `gluedFloorInvariant`, `offersOfLocalMoves`,
`localMovesOfOffers`, `localMovesAgreeIffLive`, `gluedLiveAboveFloor`, `gluedExactIff`, `webMacroKernel`,
`webMacroKernelExact`, `macroFloorKernelIff`, `webFloorKernel`, `webBasinDescends`. §6: `tokenUpper`, `tokenLower`,
`tokenViaRetentive`, `exchangeSiteStep`, `boolNotNot`, `exchangeNextSum`, `exchangeOffersIff`, `exchangeBalance`,
`exchangeExactHorizon`, `exchangePooledBudget`, `exchangeLocalStepsGlue`, `exchangeMacroKernel`,
`exchangeWebNontrivial`. §7: `steeredWebRefutesWithoutOffer`, `tornWebRefutesWithoutNext`,
`leakWebRefutesWithoutBudget`, `twistedRingRefutesWithoutGlue`. §8: `ringAtlasLocal`, `ringLocalMoveAgree`,
`exchangeRingBalance`, `exchangeRingMacroKernel`. §9: `gatedSeparate`, `gatedStillComposes`,
`brokenPillarTwoSafeDeadlock`.

### 2.4 Every place a round-one statement changed

Renamed only (same statement):

| Round one | Now | Why |
|---|---|---|
| `Kernel` | `RelKernel` | the namespace is `Dao.Core.Kernel` |
| `kernelIffReach`, `kernelUnionIffCert`, `kernelKerIffFibre`, `kernelExactIffReadsOff` | `relKernel…` | follow the definition's name |
| `kernelIffCert` (arch) | `relKernelIffCert` | `Persistence.kernelIffCert` exists |
| `compose` | `composeUpTo` | too generic |
| `late` | `lateSwitch` | too generic |
| `m3Split` | `admittedSplitPassesBad` | |
| `splitLeavesLiveStateUncertified` | `splitLeavesStateUncertified` | its hypothesis never mentioned liveness |

Merged (one statement where round one had two or three):

| Round one | Now | Change |
|---|---|---|
| `m4` (codex), `lawTransferIffPathSim` (arch) | `lawTransferIffPathSim` | written `fun a => P (q a)`, not `p ∘ q` |
| `closureStepIffReach` (codex), `reachIffRelClosure` (arch) | `reachIffRelClosure` | |
| `m5` (codex), `kernelOfExactProjection` (arch), `kernelDescends` (pillars) | `kernelDescends` | one iff hypothesis (as `m5`); proof is the arch one, through `kernelPullbackIff` and `kernelPushforwardIff` |
| `m3` (codex), `finiteLogNeverCertifies` (arch), `streamPrefixSplit` (arch) | `finiteLogNeverCertifies` | statement is `m3`'s (admitted class; "not constant"). The arch statement ("not all `a`", no class) is the `D := fun _ => True` case, kept as an `example`. `streamPrefixSplit` is built inside the proof |
| `kernelUnionIffCert` (arch), `withJumps` + `JointKernel` + `jointKernelCert` + `jointKernelLargest` (pillars) | `relKernelUnionIffCert`, `JointKernel`, `jointKernelIffCert`, `jointKernelCert` | **`JointKernel` is redefined** as `RelKernel (step ∨ same fibre)`; the extra letter `none` of `withJumps` is gone. `jointKernelLargest` is the right-to-left half of `jointKernelIffCert`. `jointKernelSubKernel` is `(jointKernelCert …).1.kernel` and has no name of its own |
| `kernelKerIffFibre` (arch), `Interior` + `interiorIffBestSound` (pillars) | `relKernelKerIffFibre` | `Interior q T` was its right side |

Statement changed:

| Round one | Now | Change |
|---|---|---|
| `persistencePipeline` | `Kernel.liveFloorKernelIff` and `MacroUnit.webMacroKernel` | the abstract lemma is now an iff, carries an extra guard `g`, and has no projection in it; the hypotheses `hInv`, `hLive` are derived in `webMacroKernel` from P2 and P3 |
| `webBasinDescends` | same name | `hAllow` weakened from `↔` to `→` (it is used in both directions of a symmetric quantifier) |
| `gatedStillComposes` | same name | strengthened: also `(false,false)` is in the basin and has no step |
| `gluedProcess`, `gluedLiveIff`, `gluedLiveKernelIff` (pillars-Glue: states are sections, atlas depends on the state) | `MacroUnit.gluedProcess`, `liveIffOffers` | carrier changed to the real `CoupledZiWeb` with a fixed atlas and a frame |
| `mobiusWebSafeDeadlock` | `twistedRingRefutesWithoutGlue` | same carrier change; now also states that P1 and P2 hold and that the conclusion of the theorem fails |
| `brokenPillarTwoSafeDeadlock` | same statement | proof without `decide`, `rw`, `rcases` |
| `unfoldsStageNeedsMembers`, `noUnfoldsOnListedCarrier`, `ltOfMemUpto`, `distinctUpto` | same statements | `omega` replaced by `subAddCancel`, `Nat.lt_or_ge`, `Nat.eq_or_lt_of_le`; now zero axioms |
| `fisheryFeasibleDecoder` (arch-UnitC) | same statement | `omega` replaced by `leOfAddLeAddLeft` / `leOfAddLeAddRight` |

Left out, with the reason:

| Round one | Reason |
|---|---|
| `viabilityKernelIsKernel`, `realizedQuotientExistsIff_asInstance`, `noSplitGivesExactPrefixCert` | each is an existing theorem or a one-line application; now an `example` |
| `m5Gfp` | `kernelIffGfp` on both sides of `kernelDescends` |
| `Saturation`, `soundCertWithinInterior`, `completeCertContainsSaturation`, `boundaryOfFiberSplit` | unfoldings of `Closed`; `Persistence.bestSoundFor`, `SoundFor.withinBest`, `SoundFor.refusesBlurred` already say them |
| `SplitIn`, `SplitIn.noExactReadOff`, `fisheryUnrestricted…`, `fisheryFeasibleHasNoSplit`, `fisheryFeasibleNoFiberSplit` (arch-UnitC) | the review decided against situations as first-class objects; the two feasible-domain facts are `example`s from `readsOffOnIffFibers` and `fisheryFeasibleDecoder` |
| `arch-MetaB.lean` | a metaprogram prototype, not a theorem set |

Nothing was left out because a proof could not be made axiom-free.

### 2.5 Existing Core theorems as applications of the new ones

Each is an `example` whose statement is the existing theorem's statement. One line where marked.

| Existing theorem | Is | One line |
|---|---|---|
| `Persistence.BestSound` | `RelKernel`, by `rfl` | yes |
| `Persistence.kernelIffGfp` | "`ViabilityKernel` is `RelKernel` at the step relation" | yes (it is the theorem) |
| `Persistence.gfpStepViability` | `relKernelIffReach` through `reachIffRelClosure` | no (3 lines) |
| `Persistence.gfpStepViabilityIffCert` | `relKernelIffCert` through `closedIffProcessInvariant` | no (3 lines) |
| `Observation.readsOffIffFibers` | `readsOffOnIffFibers` on the whole domain | no (unwraps `True →`) |
| `Observation.realizedQuotientExistsIff` | `factorsThroughSectionIff` at `f := fun s a => q (next s a)` | yes |
| `ScaleUnit.twistedAtlasRefutesFlatStaticXiang` | `globalSectionIffFlatStaticXiang`, right to left, contraposed | yes |
| `Composition.VSimulation.absorbingClosed` | `pathSimIffClosedTransfer` at "near within `radius`" | no (4 lines) |
| `GroupFactorization.writeIsolatedShuTransfersLaw` | `readoutIsolatedTransfers` at `E.read`; `emb` and the retraction enter only to name the state `E.emb s` | no (4 lines) |
| `ScaleUnit.ziRetentiveReplenishPreservesFloor` | `floorInvariantByDual` at the unit's own ledger | yes |
| `CoupledZiWeb.toMacroZi`'s field `dissipativeUpper` | `Persistence.Network.pooledLe` on `siteNetwork W` | yes |
| `ScaleUnit.coupledZiWebMacroRetentive` | `pooledLeDual` on `siteNetworkDual W` | yes |
| `Openness.gapUnsaid` at `same := Eq` | `gapUnsaidViaHolonomy` (a theorem, not an `example`) | — |

Two further `example`s are not about existing theorems: the sharpness of the admitted class in the finite-log boundary
(`readsOffOnIffFibers` read right to left), and "`fisheryBad` is not a feasible allocation", which is the mechanical
form of dossier §3.1 row 1.

### 2.6 Notes for whoever lands this

- The three files stand as modules once `Dao.Core.Kernel` exists; `Seams` and `MacroUnit` only need that import to
  resolve. `Seams` imports `Witnesses` for the fishery alone; at landing §4 of `Seams` belongs inside `Witnesses`, which
  should stay terminal.
- No `@[pillar]` or `@[refines]` tag is attached to anything (dossier §8.4: tags on mother laws only, links checked from
  proof terms). Tagging is a decision, not a proof step.
- `frame` should become a field of `CoupledZiWeb`, or of a structure extending it. As a field it would also let
  `siteStepConsistent` drop its `GlobalSection atlas` hypothesis in favour of admissibility of the move's own frame.
- Landing needs what every Core landing needs and scratch could not give: `lake build Dao.Core.Kernel` (and the other
  two), the architecture gate, `Test/Axioms.lean`, the anchor registry.

---

## 3. What I could not prove, or did not, and why

1. **A macro unit that is a `Zi` on observations.** Not attempted. It needs pooled storage, supply and draw to be
   constant on fibres and a section of the horizon to define them; then `dissipativeUpper` on `macroProcess`. I expect it
   to go through under those extra premises; it is argued, not checked.
2. **Gluing from a condition easier than liveness.** M11 (trivial holonomy on a connected overlap graph gives a global
   section) is not proved, so P3's state-level field stays equivalent to one-step liveness under its structural fields
   (`localMovesAgreeIffLive`).
3. **Liveness from the units' own `step` relations.** `CoupledZiWeb` gives `allowed ⇒ unit steps` only. A premise
   "`allowed` is no stricter than the units and the atlas" would let "each unit can step" be stated on the micro units;
   I did not add it.
4. **Necessity of P1 `floor`, P3 `atlasLocal`, P3 `merge`.** No web given for any of the three alone.
5. **A single web that models something and makes all three premises work.** `exchangeWeb` is a small honest model in
   which P3 is checked directly; `exchangeRingWeb` makes all three work but its ring of claims is formal.
6. **`lawTransferIffPathSim` as a literal instance of `pathSimIffClosedTransfer`.** They are the functional and the
   relational form of one notion; I kept both with their two-line proofs because deriving one from the other is longer
   than either. This is the one place where "one statement per notion" is not met.
7. **Anything about Ranks 1–3**, and the phase plan of dossier §8.7 beyond what these three files cover: out of scope.

## 4. Checked and argued

Checked in scratch: every Lean statement named in this memo, the axiom status, the collision scan, the `propext` remark
about overlapping patterns, and the claims "gatedWeb fails liveness", "the brief's statement needs no exactness", "P3's
third field is liveness under the first two".

Argued, not checked: that a ledgered `Zi` on observations exists under fibre-constant ledgers; that `frame` as a
structure field would simplify `siteStepConsistent`; that §4 of `Seams` fits inside `Witnesses` without an import cycle.
