#!/usr/bin/env python3
"""Deterministic Flagship Spine, Hypothesis Clustering & Compression Analyzer.

AI-written (27 November 2026, Synergy Front, branch feat/synergy-front-20261127).
Pure Python 3 standard library, deterministic, and `-B -O`-safe.

Reads strictly read-only from the worktree and emits:
  - FLAGSHIP-SPINE-SPEC.json
  - hypothesis_clusters.json
"""

from __future__ import annotations

import argparse
import glob
import json
import os
import re
import sys
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

TARGET_DIR = Path(__file__).resolve().parent
WORKTREE_ROOT = TARGET_DIR.parents[5]

OUT_SPINE_JSON = TARGET_DIR / "FLAGSHIP-SPINE-SPEC.json"
OUT_HYP_JSON = TARGET_DIR / "hypothesis_clusters.json"

NOT_LIVE_RECORD_STATUSES = ("superseded", "withdrawn")

# Core Flagship Spine modules (22 landed Becoming.* modules + 4 landed L2/L3 periphery = 26 landed)
# Plus 2 pending peer-session umbrellas (#20 UniversalKernel [pending-UK], #21 GenerativeViability [pending-GV]).
CORE_FLAGSHIP_SPECS: list[dict[str, str]] = [
    {"module": "Becoming.Frame", "layer": "L0-kernel", "pillar": "L0 Kernel (Quotient & Runs)", "status": "landed-on-main (upgraded pending-UK Tier 0a)", "role": "Frame, Run, ClosedUnder/WithinClosure, Invariant; pending-UK adds Tier 0a Respects, singleProcess, agree_refutes_factorizing_cert, widening_heals_iff"},
    {"module": "Becoming.Grammar", "layer": "L0-kernel", "pillar": "L0 Kernel (Grammar)", "status": "landed-on-main", "role": "Init-only relational grammar primitives (edges, closure, arising/ceasing/persisting)"},
    {"module": "Becoming.GrammarLaws", "layer": "L0-kernel", "pillar": "L0 Kernel (Grammar Laws)", "status": "landed-on-main", "role": "Universal closure, persistence, and regularity laws on the grammar"},
    {"module": "Becoming.Viability", "layer": "L0-kernel", "pillar": "L0 Kernel (Viability)", "status": "landed-on-main", "role": "Viability.Kernel, Viability.Certificate, and eternal step-safety invariance"},
    {"module": "Becoming.World", "layer": "L0-kernel (L1 on UK)", "pillar": "L0 Kernel / World Interface", "status": "landed-on-main (detached to L1 on pending-UK)", "role": "Exchange world structure, tying premises (Balanced, Dependent, Acting, Taking), ReadOffExchange"},
    {"module": "Becoming.RelSpan", "layer": "L0-kernel", "pillar": "L0 Kernel (Relational Spans)", "status": "landed-on-main", "role": "Relational spans, mapTrace, and cross-scale correspondence substrate"},
    {"module": "Becoming.Selection", "layer": "L1-discrete", "pillar": "Blindness & Drain", "status": "landed-on-main", "role": "Selection blind beyond coupling closure and pooled selection laws"},
    {"module": "Becoming.ClosedCapture", "layer": "L1-discrete", "pillar": "Blindness & Drain", "status": "landed-on-main", "role": "Meta-attractor lock-in under unread loss and self-reinforcing rules"},
    {"module": "Becoming.UnifiedDrawdown", "layer": "L1-discrete", "pillar": "Blindness & Drain", "status": "landed-on-main", "role": "Unified overdraw, temporal aliasing, and open fleet restraint (carries 1 open K3)"},
    {"module": "Becoming.PacedStock", "layer": "L1-discrete", "pillar": "Turning & Recognition", "status": "landed-on-main", "role": "Fine-step stock under coarse rule cadences and pace-margin feasibility sandwich"},
    {"module": "Becoming.AdaptiveLoops", "layer": "L1-discrete", "pillar": "Turning & Recognition", "status": "landed-on-main", "role": "Assume-guarantee joint kernel and unread adaptive joint collapse"},
    {"module": "Becoming.PremiseRecognition", "layer": "L1-discrete", "pillar": "Turning & Recognition", "status": "landed-on-main", "role": "Finite-prefix monitor limits and premise-recognition refutability envelope"},
    {"module": "Becoming.PerformativeRecognition", "layer": "L1-discrete", "pillar": "Turning & Recognition", "status": "landed-on-main", "role": "Performative facade compliance, probe-schedule gaming, and private challenges"},
    {"module": "Becoming.EndogenousDetectionRace", "layer": "L1-discrete", "pillar": "Turning & Recognition", "status": "landed-on-main", "role": "Pre-capture detection race in time and lock-out thresholds"},
    {"module": "Becoming.OpenComposition", "layer": "L1-discrete", "pillar": "Composition & Scale", "status": "landed-on-main", "role": "OpenComponent contracts, close_contract_kernel, and compose_close_interchange"},
    {"module": "Becoming.OpenEndedComposition", "layer": "L1-discrete", "pillar": "Composition & Scale", "status": "landed-on-main", "role": "Open-ended epoch handoffs and anchored vs unanchored self-revision"},
    {"module": "Becoming.HandoffOptionEntry", "layer": "L1-discrete", "pillar": "Composition & Scale", "status": "landed-on-main", "role": "Option-value coarsening loss, XOR entry screening, and revocable headroom gates"},
    {"module": "Becoming.OplaxHistory", "layer": "L1-discrete", "pillar": "Composition & Scale", "status": "landed-on-main", "role": "Oplax Span(F) history comparison, fiber viability split, and Causal Goodhart"},
    {"module": "Becoming.DoubleKernel", "layer": "L1-discrete", "pillar": "Composition & Scale", "status": "landed-on-main", "role": "Guarded double-category certificate kernel and endpoint preservation"},
    {"module": "Becoming.SeamLoop", "layer": "L1-discrete", "pillar": "Composition & Scale (Terminal)", "status": "landed-on-main", "role": "Six-seam alignment loop integrating indistinguishability, detection, handoffs, and firewall"},
    {"module": "Becoming.MasterSpine", "layer": "L1-discrete", "pillar": "Composition & Scale (Terminal)", "status": "landed-on-main", "role": "Unified zero-axiom L1 master synthesis and WholeArchitecture architecture"},
    {"module": "Becoming.Significance", "layer": "L1-discrete", "pillar": "Ethics Boundary", "status": "landed-on-main", "role": "Defines ReadsOnlyDynamics, admits_rival, and not_entails metaethical firewall"},
]

PERIPHERY_FLAGSHIP_SPECS: list[dict[str, str]] = [
    {"module": "ObservationalFidelity", "layer": "L2-continuous", "pillar": "L2 Continuous / FEP / Transfer", "status": "landed-on-main", "role": "TV-distance DPI, Dobrushin contraction, MetricLaxSim tube transfer"},
    {"module": "SurvivalDistinguishability", "layer": "L2-continuous", "pillar": "L2 Continuous / FEP / Transfer", "status": "landed-on-main", "role": "n-1 Krylov horizon distinguishability over finite-mode survival"},
    {"module": "QuantitativeTransfer", "layer": "L2-continuous", "pillar": "L2 Continuous / FEP / Transfer", "status": "landed-on-main", "role": "Youden J <= TV, sequential Gaussian sample-vs-lag walls, and panel variance floor"},
    {"module": "QuantumOperatorLayer", "layer": "L3-operator", "pillar": "L3 Non-Commutative Operator", "status": "landed-on-main", "role": "Finite-dim Type I operator algebra, CPTP DPI, commutant drain, and Petz recovery"},
]

# Pinned read-only peer-session snapshots (verified from feat/universal-kernel-unification-20261127
# and /Users/ren/theories/.../generative-viability-verification.json on 2026-11-27).
PENDING_PEER_SPECS: list[dict[str, Any]] = [
    {
        "spine_number": 20,
        "module": "UniversalKernel",
        "layer": "L0-universal",
        "pillar": "Universal Kernel & Periodic Table",
        "status": "pending-UK",
        "source_branch": "feat/universal-kernel-unification-20261127",
        "receipt_utc": "20261127T023541.915974Z",
        "direct_theorems": 34,
        "direct_declarations": 69,
        "submodules": [
            {"module": "UniversalKernel.Base", "theorems": 0, "declarations": 9},
            {"module": "UniversalKernel.UniversalLaws", "theorems": 10, "declarations": 14},
            {"module": "UniversalKernel.PeriodicTable", "theorems": 17, "declarations": 30},
            {"module": "UniversalKernel.Instances", "theorems": 6, "declarations": 15},
            {"module": "UniversalKernel", "theorems": 1, "declarations": 1},
        ],
        "role": "Substrate-universal DPI, ContractiveTube.certifies_kernel, Tier 0a L3 commutant-drain split, standalone MetaethicalFirewallWitness, and 4 separated Tier +1 classicality predicates",
    },
    {
        "spine_number": 21,
        "module": "GenerativeViability",
        "layer": "L1/L2/L3-constructive",
        "pillar": "Constructive Viability & Refinement Core",
        "status": "pending-GV",
        "source_branch": "feat/generative-viability-core-20261127",
        "receipt_utc": "20261127T084405.661671Z",
        "direct_theorems": 124,
        "direct_declarations": 244,
        "submodules": [
            {"module": "GenerativeViability.Core", "theorems": 75, "declarations": 168},
            {"module": "GenerativeViability.ContinuousFEPBridge", "theorems": 20, "declarations": 35},
            {"module": "GenerativeViability.DynamicSubalgebraBoundary", "theorems": 29, "declarations": 41},
            {"module": "GenerativeViability", "theorems": 0, "declarations": 0},
        ],
        "role": "Receipt-driven partition refinement R, endogenous boundary sandwich, witness pooling & shared-reserve gates, L2 FEP/KL cone bridge, and L3 subalgebra widening",
    },
]

# Wave 1 G1 items verified against AUDIT-AND-BLUEPRINT.md (2026-11-25) & Wave 2/3 targets
G1_TARGETS: dict[str, dict[str, Any]] = {
    "Becoming.Counting": {"wave": "Wave 1 (landed on main)", "target": "World.active_of_coming_*", "est_net_saving_lines": "46-49"},
    "Becoming.ReferencePlan": {"wave": "Wave 1 (partial) / Wave 2", "target": "Assurance.runPartial", "est_net_saving_lines": "28-35 (combined)"},
    "Becoming.ReferencePlanTraces": {"wave": "Wave 1 (landed on main)", "target": "Assurance.trace_ofPartial_iff", "est_net_saving_lines": "combined above"},
    "Becoming.ContinuingRevision": {"wave": "Wave 1 (partial) / Wave 2", "target": "Assurance.runPartial", "est_net_saving_lines": "combined above"},
    "Becoming.ContinuingRuns": {"wave": "Wave 1 (landed on main)", "target": "Assurance.trace_ofPartial_iff", "est_net_saving_lines": "combined above"},
    "Becoming.RuleHandoff": {"wave": "Wave 1 (landed on main)", "target": "!(adopts e) + Gated.kept_along", "est_net_saving_lines": "23-27"},
    "Becoming.PremiseRecognition": {"wave": "Wave 1 (landed on main)", "target": "Becoming.CoreHelpers aliases", "est_net_saving_lines": "14"},
    "Becoming.SelectionPace": {"wave": "Wave 2 (post-UK)", "target": "Web.ComesToStand.arise* .2", "est_net_saving_lines": "30-36"},
    "Becoming.TypicalRuns": {"wave": "Wave 2 (post-UK)", "target": "DistinctUnder.decided / listsOnceBy_of_decided", "est_net_saving_lines": "63-79 (with Listing)"},
    "Becoming.Listing": {"wave": "Wave 2 (post-UK)", "target": "DistinctUnder.decided / listsOnceBy_of_decided", "est_net_saving_lines": "combined with TypicalRuns"},
    "Becoming.GrammarConditionals": {"wave": "Wave 2 (post-UK)", "target": "Shared toggling Option Bool witness", "est_net_saving_lines": "28-32"},
    "Becoming.Dephasing": {"wave": "Wave 2 (post-UK)", "target": "ProjectedLaws.trace_iff", "est_net_saving_lines": "15-25 (combined)"},
    "Becoming.LearnedGrouping": {"wave": "Wave 2 (post-UK)", "target": "ProjectedLaws.trace_iff", "est_net_saving_lines": "combined above"},
    "Becoming.RouteFormation": {"wave": "Wave 2 (post-UK)", "target": "ProjectedLaws.trace_iff", "est_net_saving_lines": "combined above"},
    "Becoming.Units": {"wave": "Wave 2 (post-UK)", "target": "Scaled-unit *_one unification", "est_net_saving_lines": "55-95 (7-module batch)"},
    "Becoming.RenewalFlow": {"wave": "Wave 2 (post-UK)", "target": "Flow.net_give_*", "est_net_saving_lines": "batch above"},
    "Becoming.FromTheDynamics": {"wave": "Wave 2 (post-UK)", "target": "Reproduction.Relay", "est_net_saving_lines": "batch above"},
    "Becoming.EdgeClosure": {"wave": "Wave 2 (post-UK)", "target": "Becoming.Frame.WithinClosureOf", "est_net_saving_lines": "batch above"},
    "Becoming.Tolerance": {"wave": "Wave 2 (post-UK)", "target": "Withholding.Chain", "est_net_saving_lines": "batch above"},
    "Becoming.ModelStatements": {"wave": "Wave 2 (post-UK)", "target": "Viability.kernel_iff_held", "est_net_saving_lines": "batch above"},
    "Becoming.LineageRegimes": {"wave": "Wave 2 (post-UK)", "target": "draw_doubling_needs inversion", "est_net_saving_lines": "batch above"},
}

# Canonical hypothesis standardization templates (top 25+, ordered/evaluated deterministically)
HYPOTHESIS_TEMPLATES: list[dict[str, str]] = [
    {
        "id": "T01_zero_axiom_init_core",
        "family": "Foundations & Axiom Policy",
        "label": "Zero-axiom Lean Init-only core",
        "regex": r"\bno axiom|\bzero[- ]axiom\b|\binit[- ]only\b|\bno function extensionality\b|\bno classical\b|\bconstructive\b",
        "canonical_prose": "Zero-axiom Lean Init-only core (no `propext`, `Classical.choice`, `Quot.sound`, or `funext` unless explicitly noted).",
        "lean_binder_pattern": "(empty axiom audit report; `#print axioms` = [])",
        "rule1_guard": "Preserves exact Lean axiom-freedom; never claim axiom-freedom when Mathlib `ℝ` or `Classical` is imported.",
    },
    {
        "id": "T02_discrete_steps_from_zero",
        "family": "Time & Carrier Commitments",
        "label": "Discrete natural-indexed steps from 0",
        "regex": r"\bdiscrete step|\bsynchronous step|\bcounted from step 0|\bindexed by (?:natural|nat)\b|\bnatural times\b|\bstep 0\b",
        "canonical_prose": "Discrete steps indexed by `Nat` from `0`.",
        "lean_binder_pattern": "(t : Nat) / (step : Nat → S → ...)",
        "rule1_guard": "Distinct from continuous-time trajectories (`ℝ`); preserves `Nat` induction and finite-prefix semantics.",
    },
    {
        "id": "T03_nat_amounts_levels",
        "family": "Time & Carrier Commitments",
        "label": "Natural-number amounts, levels, and needs",
        "regex": r"\bnatural[- ]number (?:amount|level|count|need|quantit)|\bwhole[- ]number (?:amount|level)|\bamounts in nat\b|\bpositive amount is at least one\b",
        "canonical_prose": "Natural-number (`Nat`) levels, needs, and exchange amounts (least positive unit `1`, saturating subtraction).",
        "lean_binder_pattern": "(level need take give : ... → Nat)",
        "rule1_guard": "Saturating `Nat` subtraction (`a - b = 0` for `a ≤ b`) is load-bearing; cannot be swapped for `ℤ`/`ℝ` silently.",
    },
    {
        "id": "T04_decidable_equality_predicates",
        "family": "Decidability & Finiteness",
        "label": "Decidable equality / predicate instances",
        "regex": r"\bdecidab|\bdecided\b|\bdecidableeq\b|\bdecidablepred\b",
        "canonical_prose": "Constructive decidability (`Decidable` / `DecidableEq` / `Bool` indicator) for the specified carrier or predicate.",
        "lean_binder_pattern": "[DecidableEq α] [DecidablePred P] or (part : α → Bool)",
        "rule1_guard": "Retains constructive `Decidable` binders without smuggling `Classical.propDecidable`.",
    },
    {
        "id": "T05_finite_listed_distinct",
        "family": "Decidability & Finiteness",
        "label": "Finite listed domain without repetition",
        "regex": r"\bwithout repetition|\bdistinct\b|\blisted\b|\bfinite (?:list|world|carrier|set|family|type)\b|\bfinitely many\b|\bcensus\b",
        "canonical_prose": "Finite carrier or active subset given as an explicit duplicate-free list (`Distinct` / `List` / `Fintype`).",
        "lean_binder_pattern": "(cs : List F) (hDistinct : Distinct cs) or [Fintype α]",
        "rule1_guard": "Preserves list-vs-Prop distinction (`Distinct` list vs abstract `Fintype`).",
    },
    {
        "id": "T06_world_balance_accounting",
        "family": "Exchange & Balance Dynamics",
        "label": "Stepwise and stretch balance (Flow.Balances / World.Balanced)",
        "regex": r"\bbalanc(?:e|ed|es|ing)\b|\bconserving\b|\btaken from\b|\bgiven to\b|\bnet draw\b",
        "canonical_prose": "Balance: every level change across a step equals total given minus total taken (`Flow.Balances` / `World.Balanced`).",
        "lean_binder_pattern": "(hBal : Flow.Balances ...) or (hBal : World.Balanced w)",
        "rule1_guard": "Distinguish global `Balances` from local `BalancesOn` (singleton or coupled conditions only).",
    },
    {
        "id": "T07_activity_needs_support",
        "family": "Dependence, Support & Agency",
        "label": "Activity needing support (Dependent)",
        "regex": r"\bactivity needs support\b|\bactivity needing support\b|\bdependent\b|\bneeds? (?:are |is )?met\b|\bsupport(?:ed)?\b|\brequires?\b",
        "canonical_prose": "Activity needs support: a relatum/formation is active only where levels meet its required threshold (`Dependent`).",
        "lean_binder_pattern": "(hDep : World.Dependent w) or (hSup : Web.Supported ...)",
        "rule1_guard": "Keeps exact direction (`active → supported`) vs `Embodied` (`supported ↔ active` / condition ↔ active).",
    },
    {
        "id": "T08_only_active_give_take",
        "family": "Dependence, Support & Agency",
        "label": "Only active relata give or take (Acting / Taking)",
        "regex": r"\bonly active\b|\bacting\b|\btaking\b|\bactive relata give\b|\bactive formations? give\b|\binactive\b",
        "canonical_prose": "Only active relata/formations give (`Acting`) and take (`Taking`) across a step.",
        "lean_binder_pattern": "(hAct : Flow.Acting ...) (hTake : Flow.Taking ...)",
        "rule1_guard": "Do not merge `Acting` and `Taking` unless the theorem uses both.",
    },
    {
        "id": "T09_supplied_exchange_law",
        "family": "Exchange & Balance Dynamics",
        "label": "Supplied exchange law / ReadOffExchange",
        "regex": r"\bexchange\b|\breadoffexchange\b|\bwithrest\b|\bsupplied law\b|\bdissipat",
        "canonical_prose": "Exchange relation / `ReadOffExchange` (with optional `withRest` closing the environment as one relatum).",
        "lean_binder_pattern": "(E : ExchangeLaw ...) or (hROE : World.ReadOffExchange ...)",
        "rule1_guard": "Preserves heterogeneous vs homogeneous `Flow` scope (critical for the 3 open K3 findings).",
    },
    {
        "id": "T10_closure_reachability_invariant",
        "family": "Closure & Invariance",
        "label": "Relational closure, reachability, and invariants",
        "regex": r"\bclosure\b|\bclosed under\b|\bwithinclosure\b|\binvariant\b|\babsorbing\b|\breachab|\benclos(?:ed|ure)\b",
        "canonical_prose": "Closure / invariance: region closed under admissible steps or coupling relation (`ClosedUnder`, `WithinClosure`, `Invariant`).",
        "lean_binder_pattern": "(hClosed : ClosedUnder rel R) or (hInv : Invariant P I)",
        "rule1_guard": "Distinguishes finite-step `Reach` from eternal `Viability.Kernel`.",
    },
    {
        "id": "T11_viability_kernel_certificate",
        "family": "Closure & Invariance",
        "label": "Viability kernel / safe-step certificate",
        "regex": r"\bviabil|\bkernel\b|\bcertificate\b|\bsafe\b|\bfloor\b|\bsurvival\b",
        "canonical_prose": "Viability kernel / certificate: an invariant safe set closed under controlled steps above a viability floor (`Viability.Kernel`).",
        "lean_binder_pattern": "(cert : Viability.Certificate P V) or (hK : Viability.Kernel P V s)",
        "rule1_guard": "Universal `Kernel` (all runs stay safe) is strictly stronger than existential `Keepable`.",
    },
    {
        "id": "T12_quotient_observation_agreement",
        "family": "Observation, Quotient & Lumping",
        "label": "Observation quotient / readout agreement (Respects / GoAlike)",
        "regex": r"\bobserv|\breadout\b|\bquotient\b|\bpartition\b|\balike\b|\bgoalike\b|\blump|\bblanket\b|\bfiber\b|\bagree|\bfactoriz",
        "canonical_prose": "Observation / quotient readout: monitor or lumped part depends only on equivalence/agreement classes (`Respects Agree`, `GoAlikeUnder`).",
        "lean_binder_pattern": "(Agree : U → U → Prop) (hResp : Respects Agree cert) or (hGo : GoAlikeUnder ...)",
        "rule1_guard": "Preserves equivalence-free `Respects` vs full equivalence relation requirements.",
    },
    {
        "id": "T13_selection_blind_beyond_coupling",
        "family": "Selection, Capture & Rule-Shaping",
        "label": "Selection blind beyond coupling / optimum horizon",
        "regex": r"\bcoupl(?:ing|ed)\b|\boptimum\b|\boptimiz|\bweighting\b|\bselection\b|\bselects?\b|\bshar(?:e|es)\b",
        "canonical_prose": "Selection / optimization reads only what couples into the objective or share weighting over a specified horizon.",
        "lean_binder_pattern": "(hCoupled : ...) (order : ...) (w : Weighting ...)",
        "rule1_guard": "Keeps explicit whether coupling is static, step-local, or pooled across agents.",
    },
    {
        "id": "T14_rule_capture_unread_lock",
        "family": "Selection, Capture & Rule-Shaping",
        "label": "Capture lock, unread loss, and rule-shaping",
        "regex": r"\bcapture\b|\bfavour|\bfavor|\blocked?\b|\bunread\b|\baccrues\b|\bfacade\b|\bgoodhart\b|\bproxy\b",
        "canonical_prose": "Capture & unread lock: rule read monotonically from share (`ReadsShare`), favouring kept upward, and external loss unread (`Unread`).",
        "lean_binder_pattern": "(hReads : ReadsShare ...) (hUnread : ClosedCapture.Unread ...) (hAcc : Accrues ...)",
        "rule1_guard": "Preserves `ReadsShare` sense (on rule vs on reading/mind).",
    },
    {
        "id": "T15_cadence_pace_latency_window",
        "family": "Pace, Cadence & Deadlines",
        "label": "Cadence lag, deadline, and response window",
        "regex": r"\bpace\b|\bcadence\b|\bdelay\b|\blatency\b|\bdeadline\b|\bhorizon\b|\bwindow\b|\bstep-delayed\b",
        "canonical_prose": "Cadence / deadline constraint: rule refresh period, observation delay, or bounded response window (`h`, `K`, `N`).",
        "lean_binder_pattern": "(period delay horizon : Nat) (hWindow : ...)",
        "rule1_guard": "Exact inequality sharpness (`K + 1 ≤ 2*h`, off-by-one step indices) must not be coarsened.",
    },
    {
        "id": "T16_regime_margin_headroom_drawdown",
        "family": "Regime Margins & Stock Drawdown",
        "label": "Regime margin, stock cap, and headroom bounds",
        "regex": r"\bmargin\b|\bregime\b|\bthreshold\b|\bdrawdown\b|\bstock\b|\breserve\b|\bheadroom\b|\bslack\b|\bfromnothing\b|\bkeeps\b|\bshort\b|\bmeets\b",
        "canonical_prose": "Regime margin & stock constraints (`FromNothing`, `Keeps`, `Short`, `Meets`, reserve headroom ≥ floor).",
        "lean_binder_pattern": "(hFrom0 : FromNothing ...) (hKeeps : Keeps ...) (hMargin : ...)",
        "rule1_guard": "Distinguish bounded-cap (`hi`) laws from uncapped (`taken_below`) laws.",
    },
    {
        "id": "T17_open_composition_interface_handoff",
        "family": "Composition, Interfaces & Handoffs",
        "label": "Open interface composition, handoff, and revocable gates",
        "regex": r"\bcompos|\binterface\b|\bhandoff\b|\bepoch\b|\bpoly\b|\brewrit|\bswitchover\b|\bgat(?:e|ed)\b|\bpool\b|\bjoint\b",
        "canonical_prose": "Compositional contract / epoch handoff (`OpenComponent`, `composeContract`, revocable post-proposal gate, or shared pool).",
        "lean_binder_pattern": "(C₁ C₂ : OpenComponent ...) (hGate : ...)",
        "rule1_guard": "Aggregate composition theorems require explicit interface/compatibility hypotheses, not component viability alone.",
    },
    {
        "id": "T18_evolution_lineage_offspring",
        "family": "Evolution, Lineage & Descent",
        "label": "Lineage descent, offspring counts, and group structure",
        "regex": r"\bdescent\b|\blineage\b|\boffspring\b|\bparent\b|\bkids?\b|\bgeneration\b|\breproduc|\bdrift\b|\bmutation\b|\binherit",
        "canonical_prose": "Lineage & descent: parent-to-offspring lists (`kids`), generation indexing, or group-structured reproduction.",
        "lean_binder_pattern": "(kids : ...) (hDesc : Flow.Descent ...) (hRep : ...)",
        "rule1_guard": "Preserves closed-lineage vs open-recruitment assumptions.",
    },
    {
        "id": "T19_metaethics_continuation_firewall",
        "family": "Metaethics & Scope Boundary",
        "label": "Continuation condition, significance, and not_entails firewall",
        "regex": r"\bsignifican|\bunrestricted\b|\bcontinuation condition\b|\bstandpoint\b|\bmetaethic|\bpresupposition\b|\bwiden|\bnot_entails\b",
        "canonical_prose": "Metaethical firewall & widening: `Significance`, `Unrestricted sig` (continuation condition), and `ReadsOnlyDynamics.not_entails`.",
        "lean_binder_pattern": "(sig : Pos → Nat → F → Prop) (hDyn : ReadsOnlyDynamics law)",
        "rule1_guard": "CRITICAL: `not_entails` requires an inhabited witness + dynamics-only predicate; never treat `Unrestricted` as entailed by dynamics.",
    },
    {
        "id": "T20_learning_inquiry_refutation",
        "family": "Learning, Inquiry & Codes",
        "label": "Active inquiry, refutation, and code/language learning",
        "regex": r"\blearn|\binquir|\bprobe\b|\btest(?:s|ing|ed)?\b|\brefut|\bidentif|\bcode\b|\bhearing\b|\bspeaker\b|\bword\b|\bmeaning\b|\bprediction\b",
        "canonical_prose": "Learning & inquiry: finite-prefix testing, probe admission, refutation-based elimination, or code adoption from hearings.",
        "lean_binder_pattern": "(probe : ...) (hist : List ...) (hSound : ...)",
        "rule1_guard": "Preserves exact epistemic access (probe/history visibility vs hidden state).",
    },
    {
        "id": "T21_concrete_witness_countermodel",
        "family": "Witnesses & Countermodels",
        "label": "Explicit finite witness / counterexample construction",
        "regex": r"\bwitness|\bcounterexample\b|\bconcrete\b|\btwo-state\b|\btwo-world\b|\btwo-configuration\b|\bfin \d+\b|\bexplicit\b",
        "canonical_prose": "Concrete finite witness / countermodel construction exhibiting separation on a named finite plant.",
        "lean_binder_pattern": "(concrete `def` on `Bool` / `Fin k` / small inductive carrier)",
        "rule1_guard": "Rule 2: a finite witness proves existential possibility/refutation of a universal claim, not universal necessity.",
    },
    {
        "id": "T22_mathlib_real_prob_operator",
        "family": "Periphery (L2 Reals & L3 Operator)",
        "label": "Mathlib ℝ, probability, FEP, and Type I operator assumptions",
        "regex": r"\bmathlib\b|\breal(?:s| valued|-valued)?\b|\bprobab|\bmarkov\b|\bgaussian\b|\bkrylov\b|\bentropy\b|\bfree energy\b|\boperator\b|\bquantum\b|\bpauli\b|\bsubalgebra\b|\bcptp\b|\bpetz\b|\bkraus\b",
        "canonical_prose": "Mathlib `ℝ`/`ℂ` periphery: finite distributions (`FinDist`), Markov kernels (`FinKernel`), Gaussian bounds, or Type I CPTP channels (`DensityState`, `KrausChannel`).",
        "lean_binder_pattern": "[Fintype n] (ρ : DensityState n) (K : FinKernel U V) (Φ : KrausChannel ι m n)",
        "rule1_guard": "Explicitly leaves the 0-axiom Init-only core and uses `Classical.choice`/`propext`/`Quot.sound` via Mathlib.",
    },
    {
        "id": "T23_determined_process_and_runs",
        "family": "Process & Run Structure",
        "label": "Process / determined transition law and runs",
        "regex": r"\bprocess\b|\bdetermined\b|\bconfiguration\b|\brun\b|\bcourse\b|\btrace\b|\bmove\b|\bact\b",
        "canonical_prose": "Process transition structure (`Process S A`, `Run P`, `Trace P`, or deterministic `next` step map).",
        "lean_binder_pattern": "(P : Process S A) (r : Run P) or (next : S → A → S)",
        "rule1_guard": "Distinguish nondeterministic relational `Process` from deterministic `next` function.",
    },
    {
        "id": "T24_supplied_parameters_and_carriers",
        "family": "Process & Run Structure",
        "label": "Arbitrary supplied carrier types & parameters",
        "regex": r"\bany type|\bsupplied\b|\bgiven\b|\bcarrier\b|\bfamily\b|\bsituation\b|\brelation\b|\bparameter",
        "canonical_prose": "Generic polymorphic carriers and supplied parameters (`Type u`, `Rel`, `Family`, `Situation`) with no unstated structural axioms.",
        "lean_binder_pattern": "{S A F C : Type*} (R : Rel ...)",
        "rule1_guard": "No hidden finiteness, decidability, or symmetry is assumed unless explicitly listed.",
    },
    {
        "id": "T25_monotone_numeric_inequalities",
        "family": "Order & Quantitative Bounds",
        "label": "Monotonicity, positivity, and threshold inequalities",
        "regex": r"\bmonoton|\bnon-decreasing\b|\bnon-increasing\b|\bpositive\b|\bnonnegative\b|\bat least\b|\bat most\b|≤|<|≥|>",
        "canonical_prose": "Order & quantitative threshold premises (positivity, monotonicity, `a ≤ b` / `a < b` slack conditions).",
        "lean_binder_pattern": "(hPos : 0 < x) (hLe : a ≤ b) (hMono : Monotone f)",
        "rule1_guard": "Strict (`<`) vs weak (`≤`) inequalities are load-bearing for termination and separation bounds.",
    },
]


def _read_json(path: Path) -> Any:
    with path.open("r", encoding="utf-8") as f:
        return json.load(f)


def _read_text(path: Path) -> str:
    with path.open("r", encoding="utf-8") as f:
        return f.read()


def _parse_becoming_imports(becoming_dir: Path) -> tuple[dict[str, set[str]], dict[str, set[str]], dict[str, int], int]:
    """Parse Becoming/*.lean for import graph and line counts."""
    adj: dict[str, set[str]] = defaultdict(set)
    rev: dict[str, set[str]] = defaultdict(set)
    lines_by_mod: dict[str, int] = {}
    mods: set[str] = set()

    lean_files = sorted((becoming_dir / "Becoming").glob("*.lean"))
    for p in lean_files:
        mod = "Becoming." + p.stem
        mods.add(mod)
        txt = _read_text(p)
        lines_by_mod[mod] = len(txt.splitlines())
        for line in txt.splitlines():
            s = line.strip()
            if s.startswith("import "):
                parts = s.split()
                if len(parts) >= 2:
                    imp = parts[1]
                    adj[mod].add(imp)
                    if imp.startswith("Becoming."):
                        rev[imp].add(mod)

    umbrella_path = becoming_dir / "Becoming.lean"
    umbrella_imports = 0
    if umbrella_path.is_file():
        for line in _read_text(umbrella_path).splitlines():
            if line.strip().startswith("import "):
                umbrella_imports += 1

    # Ensure every mod is present in adj/rev keys
    for m in mods:
        adj.setdefault(m, set())
        rev.setdefault(m, set())

    return dict(adj), dict(rev), lines_by_mod, umbrella_imports


def _becoming_closure(seeds: list[str], adj: dict[str, set[str]], valid_mods: set[str]) -> set[str]:
    seen: set[str] = set()
    stack = [s for s in seeds if s in valid_mods]
    while stack:
        cur = stack.pop()
        if cur in seen:
            continue
        seen.add(cur)
        for nxt in adj.get(cur, set()):
            if nxt in valid_mods and nxt not in seen:
                stack.append(nxt)
    return seen


def _parse_completion_k3_and_shared_laws(completion_md: Path) -> dict[str, Any]:
    txt = _read_text(completion_md)

    # 1. Open extension K3 findings
    ext_findings = re.findall(r"- \*\*K3\*\*: ([^\n]+)", txt)
    parsed_k3 = []
    for line in ext_findings:
        decl, _, detail = line.partition(":")
        parsed_k3.append({
            "declaration": decl.strip(),
            "detail": detail.strip(),
        })

    # 2. 39 central declarations resting on no shared law
    m = re.search(
        r"Resting on no shared law \((\d+)\), by row:\n\n(.*?)\n\n## Alignment Spine Extension Audit",
        txt,
        re.S,
    )
    zero_of_five_by_row: dict[str, list[str]] = {}
    zero_of_five_flat: list[dict[str, str]] = []
    declared_count = 0
    if m:
        declared_count = int(m.group(1))
        for raw_line in m.group(2).splitlines():
            line = raw_line.strip()
            if not line.startswith("- "):
                continue
            row_name, _, rest = line[2:].partition(":")
            row_name = row_name.strip()
            decls = re.findall(r"`([^`]+)`", rest)
            zero_of_five_by_row[row_name] = decls
            for d in decls:
                zero_of_five_flat.append({"row": row_name, "declaration": d})

    # 3. 87 of 126 shared-law counts
    m_cov = re.search(r"Counted per row:\s*(\d+)\s*of\s*(\d+)\s*central declarations", txt)
    covered_central = int(m_cov.group(1)) if m_cov else 0
    total_central = int(m_cov.group(2)) if m_cov else 0

    return {
        "central_shared_law_covered": covered_central,
        "central_shared_law_total": total_central,
        "zero_of_five_declared_count": declared_count,
        "zero_of_five_parsed_count": len(zero_of_five_flat),
        "zero_of_five_by_row": zero_of_five_by_row,
        "zero_of_five_declarations": zero_of_five_flat,
        "extension_k3_findings": parsed_k3,
    }


def _normalize_skeleton(text: str) -> str:
    """Normalize a prose/Lean hypothesis into a binder- and variable-stripped syntactic skeleton."""
    s = text.lower()
    s = re.sub(r"`[^`]+`", "<LEAN>", s)
    s = re.sub(r"\b[a-z_][a-z0-9_]*\.[a-z0-9_.]+\b", "<SYM>", s)
    s = re.sub(r"\b\d+\b", "<NUM>", s)
    s = re.sub(r"\b(?:a|an|the)\b", " ", s)
    s = re.sub(r"(?<![a-z0-9])[a-z](?:'|_[0-9a-z]+)?(?![a-z0-9])", "<VAR>", s)
    s = re.sub(r"[^a-z0-9<> ]+", " ", s)
    return " ".join(s.split())


def _normalize_clause(text: str) -> str:
    s = text.lower()
    s = re.sub(r"\([^)]*\)", " ", s)
    return _normalize_skeleton(s)


def _extract_hyp_en(h: Any) -> str:
    if isinstance(h, str):
        return " ".join(h.split())
    if isinstance(h, dict):
        return " ".join(str(h.get("en") or h.get("zh") or "").split())
    return ""


def build_data(worktree: Path) -> tuple[dict[str, Any], dict[str, Any]]:
    lean_dir = worktree / "experiments/integrated-correction/general-framework/generative-basis/lean"
    becoming_dir = lean_dir / "becoming"
    bv_path = becoming_dir / "becoming-verification.json"
    pm_path = lean_dir / "periphery-manifest.json"
    la_path = lean_dir / "lean-architecture.json"
    tc_path = worktree / "_process/research/2026-10-05-generative-foundation-review/root-foundation/THEOREM-CONNECTIVITY.json"
    records_dir = worktree / "theories/becoming/results/records"
    premises_path = worktree / "theories/becoming/results/atlas/entries/premises.json"
    completion_path = worktree / "theories/becoming/results/completion/COMPLETION.md"
    shared_laws_path = worktree / "theories/becoming/results/data/shared-laws.json"

    bv = _read_json(bv_path)
    pm = _read_json(pm_path)
    la = _read_json(la_path)
    tc = _read_json(tc_path)
    premises = _read_json(premises_path)
    shared_laws = _read_json(shared_laws_path)
    completion_info = _parse_completion_k3_and_shared_laws(completion_path)

    adj, rev, lines_by_mod, umbrella_imports = _parse_becoming_imports(becoming_dir)
    all_mods = set(lines_by_mod.keys())
    bv_mod_meta = {m["module"]: m for m in bv.get("modules", [])}

    # Import graph metrics
    leaves = sorted(m for m in all_mods if len(rev.get(m, set())) == 0)
    roots = sorted(m for m in all_mods if not any(imp.startswith("Becoming.") for imp in adj.get(m, set())))
    hubs = sorted(
        (
            {
                "module": m,
                "in_degree_becoming": len(rev.get(m, set())),
                "out_degree_becoming": len([x for x in adj.get(m, set()) if x in all_mods]),
                "lines": lines_by_mod[m],
                "theorems": bv_mod_meta.get(m, {}).get("theorems", 0),
                "bv_layer": bv_mod_meta.get(m, {}).get("layer", "periphery-or-unlisted"),
            }
            for m in all_mods
        ),
        key=lambda x: (-x["in_degree_becoming"], -x["theorems"], x["module"]),
    )

    c_master = _becoming_closure(["Becoming.MasterSpine"], adj, all_mods)
    c_align = _becoming_closure(["Becoming.AlignmentSpine"], adj, all_mods)
    c_seam = _becoming_closure(["Becoming.SeamLoop"], adj, all_mods)
    c_union = c_master | c_align | c_seam
    outside_union = sorted(all_mods - c_union)

    # Periphery receipts
    periphery_meta: dict[str, dict[str, Any]] = {}
    for entry in pm.get("modules", []):
        mod = entry["module"]
        src_path = lean_dir / entry["source"]
        rec_path = lean_dir / entry["receipt"]
        rec = _read_json(rec_path) if rec_path.is_file() else {}
        src_lines = len(_read_text(src_path).splitlines()) if src_path.is_file() else 0
        if mod == "QuantumOperatorLayer":
            sub_dir = lean_dir / "quantum-operator-layer/QuantumOperatorLayer"
            for sf in sorted(sub_dir.glob("*.lean")):
                src_lines += len(_read_text(sf).splitlines())
        thms = sum(x.get("theorems", 0) for x in rec.get("modules", []))
        decls = sum(len(x.get("declarations", [])) for x in rec.get("modules", []))
        imps = []
        if src_path.is_file():
            imps = [l.split()[1] for l in _read_text(src_path).splitlines() if l.strip().startswith("import ") and len(l.split()) >= 2]
        periphery_meta[mod] = {
            "module": mod,
            "layer": entry.get("layer"),
            "package": entry.get("package"),
            "role": entry.get("role"),
            "axiom_policy": entry.get("axiom_policy"),
            "source_path": entry.get("source"),
            "direct_lines_including_submodules": src_lines,
            "theorems": thms,
            "declarations": decls,
            "imports": imps,
            "receipt_utc": rec.get("utc"),
            "status": rec.get("status"),
        }

    # Build Flagship Spine entries
    flagship_entries: list[dict[str, Any]] = []
    flagship_core_names = {s["module"] for s in CORE_FLAGSHIP_SPECS}
    flagship_periphery_names = {s["module"] for s in PERIPHERY_FLAGSHIP_SPECS}

    for idx, spec in enumerate(CORE_FLAGSHIP_SPECS, 1):
        mod = spec["module"]
        cl = _becoming_closure([mod], adj, all_mods)
        meta = bv_mod_meta.get(mod, {})
        flagship_entries.append({
            "spine_number": idx,
            "module": mod,
            "layer": spec["layer"],
            "pillar": spec["pillar"],
            "status": spec["status"],
            "source_path": f"becoming/Becoming/{mod.split('.', 1)[1]}.lean",
            "direct_lines": lines_by_mod[mod],
            "direct_theorems": meta.get("theorems", 0),
            "direct_declarations": len(meta.get("declarations", [])),
            "transitive_becoming_closure_count": len(cl),
            "in_degree_becoming": len(rev.get(mod, set())),
            "role": spec["role"],
        })

    # Periphery 4 modules (numbered 23..26, or note #19 QuantumOperatorLayer / #20 UK / #21 GV)
    for offset, spec in enumerate(PERIPHERY_FLAGSHIP_SPECS):
        mod = spec["module"]
        pm_info = periphery_meta[mod]
        # Compute Becoming.* closure imported by periphery module (direct Becoming.* imports + submodules if QuantumOperatorLayer)
        becoming_seeds = [imp for imp in pm_info["imports"] if imp in all_mods]
        if mod == "QuantumOperatorLayer":
            sub_dir = lean_dir / "quantum-operator-layer/QuantumOperatorLayer"
            for sf in sorted(sub_dir.glob("*.lean")):
                for line in _read_text(sf).splitlines():
                    s = line.strip()
                    if s.startswith("import "):
                        imp = s.split()[1]
                        if imp in all_mods:
                            becoming_seeds.append(imp)
        b_closure = _becoming_closure(sorted(set(becoming_seeds)), adj, all_mods)
        entry_obj: dict[str, Any] = {
            "spine_number": len(CORE_FLAGSHIP_SPECS) + offset + 1,
            "module": mod,
            "layer": spec["layer"],
            "pillar": spec["pillar"],
            "status": spec["status"],
            "source_path": pm_info["source_path"],
            "direct_lines": pm_info["direct_lines_including_submodules"],
            "direct_theorems": pm_info["theorems"],
            "direct_declarations": pm_info["declarations"],
            "becoming_direct_seeds": sorted(set(becoming_seeds)),
            "transitive_becoming_closure_count": len(b_closure),
            "role": spec["role"],
        }
        if mod == "QuantumOperatorLayer":
            entry_obj["periphery_manifest_number"] = 19
            entry_obj["submodules"] = [
                "QuantumOperatorLayer.QuantumOperatorBase",
                "QuantumOperatorLayer.IncompatibleObservables",
                "QuantumOperatorLayer.SubalgebraBoundary",
                "QuantumOperatorLayer.BellBlindness",
                "QuantumOperatorLayer.PetzRecovery",
                "QuantumOperatorLayer.QuantumCommutativeBridge",
            ]
        flagship_entries.append(entry_obj)

    for pspec in PENDING_PEER_SPECS:
        flagship_entries.append({
            "spine_number": pspec["spine_number"],
            "spine_slot_overall": len(flagship_entries) + 1,
            "module": pspec["module"],
            "layer": pspec["layer"],
            "pillar": pspec["pillar"],
            "status": pspec["status"],
            "source_branch": pspec["source_branch"],
            "receipt_utc": pspec["receipt_utc"],
            "direct_theorems": pspec["direct_theorems"],
            "direct_declarations": pspec["direct_declarations"],
            "submodules": pspec["submodules"],
            "role": pspec["role"],
        })

    flagship_core_closure_union = _becoming_closure(list(flagship_core_names), adj, all_mods)

    # Extended Ledger grouping for the remaining 425 Becoming.* modules + 15 periphery modules
    ext_groups: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for mod in sorted(all_mods - flagship_core_names):
        meta = bv_mod_meta.get(mod, {})
        layer = meta.get("layer", "periphery-legacy")
        in_union = mod in c_union
        is_leaf = len(rev.get(mod, set())) == 0
        if mod in G1_TARGETS:
            grp = "G1_downward_compression_candidates"
        elif layer == "instance":
            grp = "instance_modules"
        elif layer == "application":
            grp = "application_modules"
        elif layer == "periphery-legacy":
            grp = "legacy_periphery_in_Becoming_dir"
        elif in_union:
            grp = "L0_L1_supporting_core_in_spine_closure"
        else:
            grp = "G2_standalone_or_domain_core_outside_spine_closure"
        ext_groups[grp].append({
            "module": mod,
            "lines": lines_by_mod[mod],
            "theorems": meta.get("theorems", 0),
            "bv_layer": layer,
            "in_spine_union": in_union,
            "is_leaf": is_leaf,
        })

    extended_periphery = [
        periphery_meta[m] for m in sorted(periphery_meta.keys()) if m not in flagship_periphery_names
    ]

    # Full 115-leaf inventory
    leaf_inventory: list[dict[str, Any]] = []
    for mod in leaves:
        meta = bv_mod_meta.get(mod, {})
        g1 = G1_TARGETS.get(mod)
        leaf_inventory.append({
            "module": mod,
            "lines": lines_by_mod[mod],
            "theorems": meta.get("theorems", 0),
            "bv_layer": meta.get("layer", "periphery-legacy"),
            "in_spine_union": mod in c_union,
            "is_flagship_spine": mod in flagship_core_names,
            "disposition": ("G1: " + g1["wave"]) if g1 else (
                "Flagship Spine" if mod in flagship_core_names else
                ("Application/Instance" if meta.get("layer") in ("instance", "application") else
                 ("Legacy Periphery" if mod not in bv_mod_meta else "G2: standalone / scoped"))
            ),
            "g1_target": g1["target"] if g1 else None,
        })

    spine_spec: dict[str, Any] = {
        "schema_version": 1,
        "generated_by": "analyze_spine_and_hypotheses.py",
        "worktree_baseline": {
            "core_receipt_utc": bv.get("utc"),
            "core_receipt_status": bv.get("status"),
            "toolchain": bv.get("toolchain"),
            "lean_architecture_layers": list(la.get("layers", {}).keys()),
            "theorem_connectivity_commit": tc.get("commit"),
            "theorem_connectivity_spine_theorems": tc.get("spine_theorems"),
            "theorem_connectivity_apart_count": tc.get("apart"),
            "theorem_connectivity_apart_roots": tc.get("apart_roots"),
        },
        "import_graph_metrics": {
            "total_becoming_files": len(all_mods),
            "total_becoming_lines": sum(lines_by_mod.values()),
            "becoming_umbrella_imports": umbrella_imports,
            "bv_core_closure_count": len(bv.get("core_closure", [])),
            "bv_foundation_modules_count": len(bv.get("foundation_modules", [])),
            "bv_core_modules_count": len(bv.get("core_modules", [])),
            "bv_instance_modules_count": len(bv.get("instance_modules", [])),
            "bv_application_modules_count": len(bv.get("application_modules", [])),
            "bv_total_theorems": sum(m.get("theorems", 0) for m in bv.get("modules", [])),
            "leaf_count": len(leaves),
            "leaf_percentage": round(100.0 * len(leaves) / len(all_mods), 2),
            "root_count_zero_becoming_imports": len(roots),
            "roots_zero_becoming_imports": roots,
            "hubs_top_20": hubs[:20],
            "closure_MasterSpine": len(c_master),
            "closure_AlignmentSpine": len(c_align),
            "closure_SeamLoop": len(c_seam),
            "closure_union_Master_Align_Seam": len(c_union),
            "outside_spine_union_count": len(outside_union),
            "outside_spine_union_percentage": round(100.0 * len(outside_union) / len(all_mods), 2),
        },
        "flagship_spine": {
            "summary": {
                "landed_core_modules": len(CORE_FLAGSHIP_SPECS),
                "landed_periphery_modules": len(PERIPHERY_FLAGSHIP_SPECS),
                "landed_total_modules": len(CORE_FLAGSHIP_SPECS) + len(PERIPHERY_FLAGSHIP_SPECS),
                "pending_peer_umbrellas": len(PENDING_PEER_SPECS),
                "total_spine_entries_with_pending": len(flagship_entries),
                "core_direct_lines": sum(lines_by_mod[s["module"]] for s in CORE_FLAGSHIP_SPECS),
                "core_direct_lines_pct_of_becoming": round(
                    100.0 * sum(lines_by_mod[s["module"]] for s in CORE_FLAGSHIP_SPECS) / sum(lines_by_mod.values()),
                    2,
                ),
                "core_direct_theorems": sum(bv_mod_meta[s["module"]]["theorems"] for s in CORE_FLAGSHIP_SPECS),
                "core_transitive_closure_union": len(flagship_core_closure_union),
                "periphery_direct_lines": sum(periphery_meta[s["module"]]["direct_lines_including_submodules"] for s in PERIPHERY_FLAGSHIP_SPECS),
                "periphery_direct_theorems": sum(periphery_meta[s["module"]]["theorems"] for s in PERIPHERY_FLAGSHIP_SPECS),
                "pending_uk_theorems": 34,
                "pending_gv_theorems": 124,
            },
            "modules": flagship_entries,
        },
        "extended_ledger": {
            "remaining_becoming_count": len(all_mods - flagship_core_names),
            "remaining_becoming_lines": sum(lines_by_mod[m] for m in (all_mods - flagship_core_names)),
            "group_counts": {k: len(v) for k, v in sorted(ext_groups.items())},
            "group_lines": {k: sum(x["lines"] for x in v) for k, v in sorted(ext_groups.items())},
            "groups": {k: v for k, v in sorted(ext_groups.items())},
            "remaining_periphery_count": len(extended_periphery),
            "remaining_periphery_modules": extended_periphery,
        },
        "leaf_and_k3_audit": {
            "leaf_count": len(leaf_inventory),
            "leaf_layer_counts": dict(sorted(Counter(x["bv_layer"] for x in leaf_inventory).items())),
            "leaves_in_spine_union": sum(1 for x in leaf_inventory if x["in_spine_union"]),
            "leaves_outside_spine_union": sum(1 for x in leaf_inventory if not x["in_spine_union"]),
            "leaves": leaf_inventory,
            "g1_target_status": [
                {
                    "module": m,
                    "is_leaf": m in set(leaves),
                    "in_degree_becoming": len(rev.get(m, set())),
                    "lines": lines_by_mod.get(m, 0),
                    "theorems": bv_mod_meta.get(m, {}).get("theorems", 0),
                    **info,
                }
                for m, info in G1_TARGETS.items()
            ],
            "completion_audit": completion_info,
            "shared_laws_json_counts": shared_laws.get("counts", {}),
        },
    }

    # --- Hypothesis & Premise Clustering ---
    rec_files = sorted(records_dir.glob("*.json"))
    live_records = 0
    non_live_records = 0
    live_hyps: list[dict[str, Any]] = []
    for rf in rec_files:
        d = _read_json(rf)
        st = d.get("status")
        if st in NOT_LIVE_RECORD_STATUSES:
            non_live_records += 1
            continue
        live_records += 1
        rid = d["id"]
        for i, h in enumerate(d.get("hypotheses") or [], 1):
            en = _extract_hyp_en(h)
            live_hyps.append({
                "record": rid,
                "idx": i,
                "en": en,
                "full_skeleton": _normalize_skeleton(en),
            })

    distinct_wordings = len({h["en"] for h in live_hyps})
    distinct_full_skeletons = len({h["full_skeleton"] for h in live_hyps})

    clause_counter: Counter[str] = Counter()
    for h in live_hyps:
        for part in re.split(r"[;.]\s+", h["en"]):
            part = part.strip()
            if not part:
                continue
            nc = _normalize_clause(part)
            if nc:
                clause_counter[nc] += 1

    # Premises.json analysis
    prem_by_kind = Counter(x.get("kind", "unknown") for x in premises)
    prem_lean_heads = Counter()
    prem_stmt_skeletons: Counter[str] = Counter()
    prem_compiled = [
        (x, re.compile(t["regex"], re.I))
        for t in HYPOTHESIS_TEMPLATES
        for x in [t["id"]]
    ]
    # Map template_id -> compiled regex
    tpl_regexes = {t["id"]: re.compile(t["regex"], re.I) for t in HYPOTHESIS_TEMPLATES}

    prem_template_hits: Counter[str] = Counter()
    for p in premises:
        for l in p.get("lean") or []:
            parts = l.split(".")
            head = ".".join(parts[:2]) if parts[0] == "Becoming" and len(parts) > 1 else parts[0]
            prem_lean_heads[head] += 1
        st_en = _extract_hyp_en(p.get("statement"))
        if st_en:
            prem_stmt_skeletons[_normalize_skeleton(st_en)] += 1
        blob = " ".join([
            _extract_hyp_en(p.get("name")),
            st_en,
            " ".join(p.get("lean") or []),
        ])
        for tid, rx in tpl_regexes.items():
            if rx.search(blob):
                prem_template_hits[tid] += 1

    # Match live hypotheses to canonical templates (multi-label + primary template)
    tpl_live_hits: Counter[str] = Counter()
    tpl_distinct_wordings: dict[str, set[str]] = defaultdict(set)
    tpl_sample_records: dict[str, list[str]] = defaultdict(list)
    family_live_hits: Counter[str] = Counter()
    family_by_tid = {t["id"]: t["family"] for t in HYPOTHESIS_TEMPLATES}

    unmatched_hyps: list[dict[str, Any]] = []
    primary_counts: Counter[str] = Counter()

    for h in live_hyps:
        matched_tids: list[str] = []
        for t in HYPOTHESIS_TEMPLATES:
            tid = t["id"]
            if tpl_regexes[tid].search(h["en"]):
                matched_tids.append(tid)
                tpl_live_hits[tid] += 1
                tpl_distinct_wordings[tid].add(h["en"])
                if h["record"] not in tpl_sample_records[tid] and len(tpl_sample_records[tid]) < 5:
                    tpl_sample_records[tid].append(h["record"])
        if matched_tids:
            primary_counts[matched_tids[0]] += 1
            for fam in {family_by_tid[tid] for tid in matched_tids}:
                family_live_hits[fam] += 1
        else:
            unmatched_hyps.append({"record": h["record"], "idx": h["idx"], "en": h["en"]})

    top_25_templates = []
    for t in HYPOTHESIS_TEMPLATES:
        tid = t["id"]
        top_25_templates.append({
            "id": tid,
            "family": t["family"],
            "label": t["label"],
            "matched_live_hypotheses": tpl_live_hits[tid],
            "primary_assigned_hypotheses": primary_counts[tid],
            "distinct_wordings_matched": len(tpl_distinct_wordings[tid]),
            "matched_premises_json_entries": prem_template_hits[tid],
            "canonical_prose_template": t["canonical_prose"],
            "lean_binder_pattern": t["lean_binder_pattern"],
            "rule1_semantics_guard": t["rule1_guard"],
            "sample_records": tpl_sample_records[tid],
        })
    top_25_templates.sort(key=lambda x: (-x["matched_live_hypotheses"], x["id"]))
    for rank, item in enumerate(top_25_templates, 1):
        item["rank"] = rank

    exact_wording_counts = Counter(h["en"] for h in live_hyps)

    hyp_clusters: dict[str, Any] = {
        "schema_version": 1,
        "generated_by": "analyze_spine_and_hypotheses.py",
        "record_summary": {
            "total_record_json_files": len(rec_files),
            "live_records": live_records,
            "non_live_records": non_live_records,
            "live_hypotheses_count": len(live_hyps),
            "distinct_live_wordings": distinct_wordings,
            "distinct_full_skeletons": distinct_full_skeletons,
            "total_atomic_clauses": sum(clause_counter.values()),
            "distinct_normalized_clauses": len(clause_counter),
            "matched_by_top25_templates": len(live_hyps) - len(unmatched_hyps),
            "unmatched_domain_specific_hypotheses": len(unmatched_hyps),
        },
        "premises_json_summary": {
            "total_entries": len(premises),
            "by_kind": dict(sorted(prem_by_kind.items(), key=lambda x: (-x[1], x[0]))),
            "distinct_normalized_statement_skeletons": len(prem_stmt_skeletons),
            "top_30_lean_namespace_heads": [
                {"head": k, "count": v} for k, v in prem_lean_heads.most_common(30)
            ],
        },
        "canonical_families": [
            {"family": fam, "live_hypotheses_matching": cnt}
            for fam, cnt in sorted(family_live_hits.items(), key=lambda x: (-x[1], x[0]))
        ],
        "top_25_templates": top_25_templates[:25],
        "top_25_repeated_exact_wordings": [
            {"count": cnt, "wording": w} for w, cnt in exact_wording_counts.most_common(25)
        ],
        "top_30_repeated_normalized_clauses": [
            {"count": cnt, "normalized_clause": cl} for cl, cnt in clause_counter.most_common(30)
        ],
        "unmatched_domain_specific_sample": unmatched_hyps[:25],
    }

    return spine_spec, hyp_clusters


def _canonical_json(obj: Any) -> str:
    return json.dumps(obj, indent=2, ensure_ascii=False, sort_keys=True) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Flagship Spine & Hypothesis Clustering Analyzer")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--write", action="store_true", help="Write FLAGSHIP-SPINE-SPEC.json and hypothesis_clusters.json")
    group.add_argument("--check", action="store_true", help="Verify committed JSONs match deterministic recomputation")
    parser.add_argument("--worktree", type=Path, default=WORKTREE_ROOT, help="Worktree root path")
    args = parser.parse_args(argv)

    spine_spec, hyp_clusters = build_data(args.worktree)
    spine_str = _canonical_json(spine_spec)
    hyp_str = _canonical_json(hyp_clusters)

    if args.write:
        OUT_SPINE_JSON.write_text(spine_str, encoding="utf-8")
        OUT_HYP_JSON.write_text(hyp_str, encoding="utf-8")
        print(f"Wrote {OUT_SPINE_JSON}")
        print(f"Wrote {OUT_HYP_JSON}")
        return 0

    # --check mode
    mismatches = []
    for path, expected in ((OUT_SPINE_JSON, spine_str), (OUT_HYP_JSON, hyp_str)):
        if not path.is_file():
            mismatches.append(f"Missing committed file: {path}")
            continue
        actual = path.read_text(encoding="utf-8")
        if actual != expected:
            mismatches.append(f"Mismatch in {path} (expected {len(expected)} chars, found {len(actual)} chars)")

    if mismatches:
        for msg in mismatches:
            print(f"FAIL: {msg}", file=sys.stderr)
        return 1

    print("PASS: FLAGSHIP-SPINE-SPEC.json and hypothesis_clusters.json match deterministic recomputation.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
