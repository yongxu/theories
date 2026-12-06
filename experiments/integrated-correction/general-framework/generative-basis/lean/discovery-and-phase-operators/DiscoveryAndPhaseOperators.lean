import DiscoveryAndPhaseOperators.DiscoveryLoop
import DiscoveryAndPhaseOperators.PhaseArrow
import DiscoveryAndPhaseOperators.CoupledEngine

/-!
# Discovery Loop & Phase-Arrow Operators (`DiscoveryAndPhaseOperators`, Row `LD2`)

AI-written (Row `LD2`, 7 December 2026). Import-only root barrel exposing the `0`-axiom (`[]`),
`Init` + `Becoming.Kernel.*` formalization of two high-leverage Chinese operator clusters identified
beyond `LD1` (`如`):

1. **`DiscoveryAndPhaseOperators.DiscoveryLoop` (Route A: `疑 · 试 · 竟 · 虽/却`):**
   - Formalizes suspended doubt (`Doubtful`, `doubt_is_not_negation`), premature closure refutation
     (`premature_closure_refutes_sound_cert`), sound suspension (`suspension_preserves_settled_safety`),
     bounded probing (`bounded_probe_resolves_doubt_within_headroom`, `probe_headroom_wall`,
     `uninformative_probe_drains_without_resolving`), concessive non-monotonic override (`DefeasibleRule`,
     `monotonic_implication_breaks_under_exception`, `concessive_override_consistent_and_separates`),
     surprise refinement & rank stabilization (`surprise_triggers_rule_refinement`,
     `discovery_cycle_stabilizes_within_rank`), diagonal impossibility (`discovery_self_oracle_diagonal_obstruction`),
     and `验 ⊭` / `独 ⊭`.
2. **`DiscoveryAndPhaseOperators.PhaseArrow` (Route B: `未 · 待 · 渐 · 顿 · 兆 · 迹`):**
   - Formalizes open time-indexed negation (`NotYetAt`, `notYet_antitone`,
     `notYet_strictly_weaker_than_never`), gated wait horizons (`gated_wait_succeeds_before_depletion`,
     `late_readiness_breaches_wait_horizon`), gradual vs. threshold collapse (`gradual_accumulation_invariant_below_threshold`,
     `abrupt_phase_flip_at_threshold`), early-warning precursor windows (`precursor_window_enables_intervention`,
     `missing_precursor_or_insufficient_lead_collapses`), irreversible trace hysteresis
     (`scar_monotone_along_reach`, `surface_restoration_does_not_erase_trace`), and `验 ⊭` / `独 ⊭`.
3. **`DiscoveryAndPhaseOperators.CoupledEngine` (Route A × Route B Emergent Synthesis):**
   - Connects precursor signals to pre-flip doubt (`precursor_triggers_doubt_before_flip`), proves
     proactive scar-free survival (`proactive_probe_avoids_scar_and_survives`) vs. reactive
     scarred survival (`reactive_surprise_refines_with_irreversible_scar`,
     `proactive_vs_reactive_scar_separation`), proves the competing-clocks lead-time wall
     (`probe_delay_beyond_lead_forces_scar`), and preserves `验 ⊭` / `独 ⊭`.

## Limitations & Failure Walls (Rule 2 / Gate 4)
- **Not proved and outside this package (Rule 2 limitations):**
  1. Empirical correspondence between discrete `ProbeWorldState`, `gradualLoad`, `ScarState`, or
     `CoupledState` dynamics and continuous non-convex neural grokking trajectories, historical
     Chinese philology, or deployed LLM logs lies outside this package.
  2. Passing finite witness probes or finite calm observation prefixes never certifies eternal absence
     of surprise or phase collapse (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`).
  3. Dynamical viability of discovery loops, precursor gating, or scar tracking never entails
     normative commitments or ethical values (`独 ⊭`, `Becoming.Kernel.Modal.ParamIndep.cannot_entail`).
  4. Active probing fails when probe draw exceeds reserve headroom (`probe_headroom_wall`), readiness
     or probe delay exceeds depletion/lead horizon (`late_readiness_breaches_wait_horizon`,
     `probe_delay_beyond_lead_forces_scar`), or precursor lead vanishes (`missing_precursor_or_insufficient_lead_collapses`).
-/
