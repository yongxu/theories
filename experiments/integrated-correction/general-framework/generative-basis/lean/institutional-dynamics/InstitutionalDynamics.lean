import InstitutionalDynamics.ExitVsVoiceFeedback
import InstitutionalDynamics.GenerationalRateRace
import InstitutionalDynamics.PowerSplittingConsensus
import InstitutionalDynamics.BeliefPublicKnowledge
import InstitutionalDynamics.HabituationAndHormesis
import InstitutionalDynamics.ObserverPerturbationAndPresence
import InstitutionalDynamics.InstitutionalCyclesAndPlurality

/-!
# Institutional Dynamics (`InstitutionalDynamics`, Rows `FM2` & `FM3`)

Unified Lean 4 barrel re-exporting all seven `0`-axiom `Init`-only `L1` modules formalizing
cross-civilizational institutional dynamics:
- `InstitutionalDynamics.ExitVsVoiceFeedback` (`FM2`): Hirschman exit-vs-voice feedback,
  internal voice blindness under coarse equivalence (`Becoming.Kernel.Modal`), credible external exit
  correction bounds, blocked-exit capture, and `验 ⊭` / `独 ⊭`.
- `InstitutionalDynamics.GenerationalRateRace` (`FM2`): Ibn Khaldun generational solidarity erosion
  and Hong Liangji demographic-vs-carrying-capacity rate race, headroom stability invariance, exact
  constructive exhaustion step bound, and `验 ⊭` / `独 ⊭`.
- `InstitutionalDynamics.PowerSplittingConsensus` (`FM3`, M1): one-sided adjudication blindness vs.
  two-sided separation, central bottleneck correlated collapse vs. partitioned local-authority shock
  isolation, common-knowledge stag-hunt coordination thresholds, and `验 ⊭` / `独 ⊭`.
- `InstitutionalDynamics.BeliefPublicKnowledge` (`FM3`, M2): coarse belief-projection blindness,
  reflexive self-fulfilling suspicion trap (`Modal.Closed`), verifiable repair recovery bound, blind
  unverified trust drain wall, and `验 ⊭` / `独 ⊭`.
- `InstitutionalDynamics.HabituationAndHormesis` (`FM3`, M3): biphasic hormetic adaptive band vs.
  overload exhaustion, two-sided middle-effort window, unbounded additive desire escalation gap, and
  `验 ⊭` / `独 ⊭`.
- `InstitutionalDynamics.ObserverPerturbationAndPresence` (`FM3`, M4): probe/regulation overhead
  eroding reserve margin, finite attention budget bounding deep ties, extractive overlay unwinding,
  volatile reset erasure vs. durable append continuity, and `验 ⊭` / `独 ⊭`.
- `InstitutionalDynamics.InstitutionalCyclesAndPlurality` (`FM3`, M5): un-reset compounding debt
  runaway vs. periodic remission boundedness vs. institutional bypass, delayed-reciprocity (`hxaro`)
  alternating shock buffering, complacency onset-shift regime transition, and `验 ⊭` / `独 ⊭`.

**Verification:** `leanprover/lean4:v4.30.0-rc2` kernel-compiled (`-DwarningAsError=true`, `0` warnings)
and `collectAxioms`-verified (`authored_union_axioms: []`, zero transitive `Mathlib`, receipt
`institutional-dynamics-verification.json`).

## Limitations & Failure Walls
What is not proved: (1) formal discrete `Nat` theorems hold inside the stated models and do not
establish empirical correspondence to real political economies, biology, or AI ecosystems (Rule 2
correspondence boundary); (2) finite quiet prefixes or stable early horizons never certify eternal
viability (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`), and companion boundary labs
(`experiments/institutional-dynamics-lab/` and `experiments/wisdom-dynamics-frontier-lab/`) verify
empirical failure walls (`WALL_ID1–ID3` and `WALL_M1–M5`); and (3) dynamical laws never entail
normative commitments (`独 ⊭`).
-/
