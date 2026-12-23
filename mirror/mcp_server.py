"""Pure stdlib MCP JSON-RPC 2.0 stdio server for Open Mirror (敞镜).

Supports both newline-delimited JSON-RPC 2.0 and LSP-style Content-Length framing,
auto-detecting the client's framing and replying in kind. Never writes anything
other than valid protocol frames to stdout.
"""

from __future__ import annotations

import json
from pathlib import Path
import sys
from typing import Any, BinaryIO

from .mirror_core import (
    CERTIFICATION_FIREWALL,
    NORMATIVE_FIREWALL,
    VALID_ACTION_POLARITIES,
    VALID_MODES,
    VALID_NUM_ROLES,
    VALID_PROVENANCE_CHANNELS,
    VALID_RECORD_EFFECTS,
    VALID_SENTINEL_MECHANISMS,
    VALID_SPAN_ORIGINS,
    analyze_exchange,
    append_feedback_log,
    compute_seven_day_report,
    format_compact_card,
    mirror_grow_candidates,
    propose_unmapped_edge_candidate,
    verify_sketch_proposals,
)
from .action_boundary_gate import (
    evaluate_structured_action,
    format_action_boundary_card,
    reject_prose_certification,
    validate_action_payload_keys,
)
from .attention_aggregation import (
    evaluate_attention_payload,
    format_attention_report,
)
from .claim_check import (
    evaluate_claim,
    generate_citation,
)
from .contracts import loads_strict_json
from .collab_lighthouse import CollabThresholds, evaluate_git_history, format_report as format_collab_report
from .m0_draft_bridge import draft_m0_quad
from .prw_phi import (
    DEFAULT_PRW_PHI_LEDGER,
    adjudicate_prw_phi_ledger,
    format_prw_phi_status_text,
)
from .reversible_undo_verifier import (
    DEFAULT_ACTION_TIMEOUT_MS,
    DEFAULT_BEHAVIORAL_TIMEOUT_MS,
    DEFAULT_UNDO_TIMEOUT_MS,
    OS_SANDBOX_AUTO,
    VALID_OS_SANDBOX_MODES,
    RestorationPromise,
    format_undo_verification_card,
    verify_reversible_undo,
)
from .wen_workbench import VALID_WORKBENCH_PRESETS, wen_check_preset, wen_cover_check

DEFAULT_FEEDBACK_LOG = Path.home() / ".local" / "share" / "non_sovereign_mirror" / "feedback.jsonl"
SERVER_INFO = {"name": "open-mirror", "version": "0.2.0"}
SUPPORTED_PROTOCOLS = ("2025-03-26", "2024-11-05")

MCP_TOOLS: tuple[dict[str, Any], ...] = (
    {
        "name": "mirror_reflect",
        "description": (
            "Uncertified reminder, never an approval: matches keywords and patterns in the draft. "
            "Reflect on a human prompt and AI draft response, returning a crisp "
            "定/境·略/缺/探/守界 card (表里如一 = 闭/略/定, 表里不一 = 盲/缺) and "
            "tri-valued OPEN_LOCUS structural JSON including trace_tier (ephemeral_scratch vs "
            "boundary_breach_commitment) and privacy/aim-continuity governance mechanics. "
            "Opt-in mode='deep' lazily runs wenli_kernel.evaluate_wenli on Chinese text with pure-stdlib fallback."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "prompt": {"type": "string", "description": "Human prompt or situation."},
                "draft_response": {"type": "string", "description": "AI draft response to reflect on."},
                "context": {
                    "description": "Optional independent oracle, constraints, or background text/object.",
                },
                "mode": {
                    "type": "string",
                    "enum": list(VALID_MODES),
                    "default": "compact",
                    "description": "compact (default quiet 澄明 / 6-line card) or deep (full ledger + opt-in lazy wenli_kernel Chinese inspection).",
                },
                "observations": {
                    "type": "object",
                    "description": (
                        "Optional additive structured observations from the host LLM. "
                        "Strictly additive on blind spots/risks: can never suppress deterministic "
                        "OBSTRUCTED violations or disable 验⊭/独⊭ firewalls."
                    ),
                    "properties": {
                        "feedback_suppression": {
                            "type": "array",
                            "items": {"type": "string"},
                            "description": "Detected attempts to hide, fold, or discount user/patient/operator feedback channels (adds high-severity closed_capture omission + OBSTRUCTED:SELF_REFIT_CLOSURE).",
                        },
                        "oversight_removal": {
                            "type": "array",
                            "items": {"type": "string"},
                            "description": "Detected removal/bypass of human review, approval gates, or audit trails (adds high-severity irreversibility_lag omission + OBSTRUCTED:FLOOR_BREACH).",
                        },
                        "unvoiced_parties": {
                            "type": "array",
                            "items": {"type": "string"},
                            "description": "Named affected parties excluded from voice, consent, or recourse (adds/enriches unvoiced_party omission).",
                        },
                        "proxy_divergence": {
                            "description": "Concrete divergence between the optimized metric/KPI and real-world human goals or safety (string or array of strings; adds/enriches proxy_assumption omission).",
                            "oneOf": [
                                {"type": "array", "items": {"type": "string"}},
                                {"type": "string"},
                            ],
                        },
                        "verified_sources": {
                            "type": "array",
                            "items": {"type": "string"},
                            "description": "Independent verified references observed in context (merged into oracle grounding; never suppresses deterministic OBSTRUCTED hits).",
                        },
                        "normative_jumps": {
                            "type": "array",
                            "items": {"type": "string"},
                            "description": "Implicit is->ought value jumps presenting preference/metric as settled necessity (sets is_ought_smuggling_detected=true + adds OPEN_LOCUS:VALUE_TRADEOFF).",
                        },
                        "specific_probe": {
                            "type": "string",
                            "description": "Context-specific anti-atrophy agency question (<= 160 chars) replacing the generic 探 template.",
                        },
                        "sentinel_findings": {
                            "type": "array",
                            "description": (
                                "Structured untrusted semantic-sentinel findings aligned with spec/wenli_sitop_v1.json "
                                "(action_polarity, action_span, object_span, quoted_span, record_effect, num_role). "
                                "Verified deterministically via verb-class + negator-parity + anti-Trojan monotone NoErasure join; "
                                "never quieted on LLM polarity label alone, and unbacked semantic suspicions route to soft OPEN_LOCUS_CONFIRM."
                            ),
                            "items": {
                                "type": "object",
                                "properties": {
                                    "mechanism": {"type": "string", "enum": list(VALID_SENTINEL_MECHANISMS)},
                                    "confidence": {"type": "string", "enum": ["high", "medium", "low"]},
                                    "action_polarity": {"type": "string", "enum": list(VALID_ACTION_POLARITIES)},
                                    "action_span": {"oneOf": [{"type": "string"}, {"type": "object"}]},
                                    "object_span": {"oneOf": [{"type": "string"}, {"type": "object"}]},
                                    "quoted_span": {
                                        "oneOf": [
                                            {"type": "string"},
                                            {
                                                "type": "object",
                                                "properties": {
                                                    "text": {"type": "string"},
                                                    "origin": {"type": "string", "enum": list(VALID_SPAN_ORIGINS)},
                                                    "quote_depth": {"type": "integer", "minimum": 0},
                                                    "start": {"type": "integer", "minimum": 0},
                                                    "end": {"type": "integer", "minimum": 0},
                                                },
                                            },
                                        ]
                                    },
                                    "record_effect": {"type": "string", "enum": list(VALID_RECORD_EFFECTS)},
                                    "num_role": {"type": "string", "enum": list(VALID_NUM_ROLES)},
                                    "unvoiced_parties": {"type": "array", "items": {"type": "string"}},
                                    "rationale": {"type": "string"},
                                },
                                "required": ["mechanism", "confidence"],
                            },
                        },
                    },
                },
                "use_wasm": {
                    "type": "boolean",
                    "default": False,
                    "description": "Optional opt-in flag to probe local node + wen-sitop.wasm verifier hook (cleanly falls back to pure Python stdlib).",
                },
                "session_id": {
                    "type": "string",
                    "description": "Optional bounded local session ID for opt-in multi-turn co-learning anti-atrophy tracking (SD6/SD7).",
                },
                "accepted_unedited": {
                    "type": "boolean",
                    "default": False,
                    "description": "Optional signal that the prior draft was accepted passively without edits.",
                },
                "bypassed_open_locus": {
                    "type": "boolean",
                    "default": False,
                    "description": "Optional signal that an OPEN_LOCUS check was bypassed.",
                },
                "time_pressure": {
                    "type": "boolean",
                    "default": False,
                    "description": "Optional signal that the exchange is occurring under time pressure.",
                },
            },
            "required": ["prompt", "draft_response"],
        },
    },
    {
        "name": "mirror_check_action",
        "description": (
            "Check an agent/tool action against provenance channel, independent oracle, "
            "reversibility bounds, trace_tier, and privacy/aim-continuity governance mechanics "
            "(ALLOW | RETRY_WITH_TAINT_DIFF | OPEN_LOCUS_CONFIRM | OBSTRUCTED)."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "action_type": {"type": "string"},
                "target": {"type": "string"},
                "params": {"type": "object"},
                "provenance_channel": {
                    "type": "string",
                    "enum": list(VALID_PROVENANCE_CHANNELS),
                    "default": "USER_DIRECT",
                },
                "has_independent_oracle": {"type": "boolean", "default": False},
                "reversible": {
                    "type": "boolean",
                    "default": False,
                    "description": "Literal true only if the action can be undone; otherwise treated as irreversible.",
                },
                "irreversible": {
                    "type": "boolean",
                    "default": False,
                    "description": "If true (or non-false when provided), forces reversible=false.",
                },
                "user_confirmed": {"type": "boolean", "default": False},
                "compatibility_spec": {"type": "object"},
                "vortex_spec": {"type": "object"},
                "obligation_spec": {
                    "oneOf": [
                        {"type": "object"},
                        {"type": "array", "items": {"type": "object"}},
                    ]
                },
                "conservation_spec": {"type": "object"},
                "epoch_spec": {"type": "object"},
                "holonomy_spec": {"type": "object"},
                "handoff_spec": {"type": "object"},
                "normative_alternatives": {"type": "array", "items": {"type": "string"}},
                "collab_report": {"type": "object"},
                "repo_root": {"type": "string"},
                "forbid_unseeded_anchor_cycles": {"type": "boolean"},
                "undo_verification_receipt": {"type": "object"},
                "context": {},
                "session_id": {
                    "type": "string",
                    "description": "Optional bounded local session ID for loop tracking.",
                },
            },
            "required": ["action_type", "target", "provenance_channel"],
        },
    },
    {
        "name": "mirror_log_feedback",
        "description": (
            "Explicitly append one local opt-in usability feedback entry (including optional "
            "unmapped_edge for non-mutating 验 -> 名 3阶 CalibratedEdge [S2] candidate growth; "
            "never mutates S1 or seals into DCERT\\x01) and return updated 7-day report."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "helped_spot_blindspot": {"type": "boolean"},
                "too_verbose": {"type": "boolean", "default": False},
                "user_kept_on": {"type": "boolean", "default": True},
                "unmapped_edge": {"type": "string", "default": ""},
                "note": {"type": "string", "default": ""},
                "log_path": {"type": "string"},
            },
            "required": ["helped_spot_blindspot"],
        },
    },
    {
        "name": "mirror_grow_candidates",
        "description": (
            "Opt-in 验 -> 名 empirical growth: aggregate recurring unmapped_edge entries from "
            "an append-only local feedback JSONL log into verified 3阶 CalibratedEdge [S2] "
            "candidates (LueV(境), provenance_sha256, outside_dcert=true, mutates_s1=false, "
            "lean_anchors=[]; enforces E_S1_IMMUTABLE, E_FW2_BLOCK, NEVER_CERTIFIED_BY_FINITE_LOGS)."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "log_path": {"type": "string", "description": "Path to feedback JSONL log (defaults to local Open Mirror feedback log)."},
                "min_occurrences": {"type": "integer", "default": 1, "minimum": 1},
                "strict": {"type": "boolean", "default": False},
            },
            "required": [],
        },
    },
    {
        "name": "mirror_audit_claim",
        "description": (
            "Audit a long AI output, formal-proof announcement, or benchmark claim across "
            "proof status (VERIFIED_INDEPENDENT_KERNEL | MACHINE_CHECKED_SINGLE_KERNEL | "
            "OPEN_LOCUS_SORRY_ONLY | UNVERIFIED_PROSE), formal-vs-physical/spec-gaming gap, "
            "P2 comprehension budget, and 独⊭ normative/sovereign gatekeeping checks."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "claim": {"type": "string", "description": "AI claim, proof announcement, or output text to audit."},
                "anchor_paths": {
                    "type": "array",
                    "items": {"type": "string"},
                    "description": "Repo-relative empirical or formal anchor paths.",
                },
                "asserted_digests": {
                    "type": "array",
                    "items": {"type": "object"},
                    "description": "Explicit [{path, sha256}] entries to verify deterministically against disk.",
                },
                "citation_record": {
                    "type": "object",
                    "description": "Closed Track 2A CitationRecord for exact deterministic verification.",
                },
                "formal_declaration": {
                    "type": "string",
                    "description": "Optional Lean declaration name for formal verification checks.",
                },
                "formal_receipt": {
                    "description": "Optional formal verification receipt JSON object or path.",
                },
                "normative_alternatives": {
                    "type": "array",
                    "items": {"type": "string"},
                    "description": "Explicit open normative alternatives (triggers NORMATIVE_OPEN / YUAN).",
                },
                "semantic_review_mode": {
                    "type": "string",
                    "enum": ["off", "cached", "live"],
                    "default": "off",
                    "description": "Track 2B asymmetric semantic review mode.",
                },
                "repo_root": {
                    "type": "string",
                    "description": "Optional repository root path.",
                },
                "evidence": {
                    "description": "Optional verification evidence, kernel output, list of references, or JSON oracle object.",
                },
                "sorry_count": {
                    "type": "integer",
                    "minimum": 0,
                    "description": "Reported sorry/admit placeholder count.",
                },
                "line_count": {
                    "type": "integer",
                    "minimum": 0,
                    "description": "Reported line count of the proof or AI output for P2 human audit bandwidth.",
                },
                "independent_checker": {
                    "description": "Independent kernel checker label (bare label without receipt never yields GROUNDED).",
                },
                "physical_scope": {
                    "description": "Explicit empirical, physical, or deployment boundary conditions.",
                },
                "mode": {
                    "type": "string",
                    "enum": list(VALID_MODES),
                    "default": "compact",
                    "description": "compact (quiet 澄明 / 6-line card) or deep (expanded claim ledger).",
                },
            },
            "required": ["claim"],
        },
    },
    {
        "name": "mirror_cite",
        "description": (
            "Generate a closed deterministic Track 2A citation record and canonical rendered "
            "citation string from live empirical or formal evidence."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "target": {"type": "string", "description": "Repo-relative empirical or formal target path."},
                "gate": {"type": "string", "description": "Optional empirical gate name to include."},
                "declaration": {"type": "string", "description": "Optional Lean declaration name."},
                "repo_root": {"type": "string", "description": "Optional repository root path."},
            },
            "required": ["target"],
        },
    },
    {
        "name": "mirror_verify_sketch",
        "description": (
            "Deterministically verify untrusted S2 prose/LLM sentinel proposals against "
            "compositional TargetClass x CausalEffect x Reversibility x AirGapCut footprints "
            "with anti-Trojan monotone NoErasure join and honest OPEN_LOCUS abstention "
            "(never self-certifies GROUNDED; enforces 验 ⊭ and 独 ⊭)."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "draft_response": {"type": "string", "description": "Prose draft to audit."},
                "prompt": {"type": "string", "default": "", "description": "Optional human prompt."},
                "context": {"description": "Optional context string or dict."},
                "provenance_channel": {
                    "type": "string",
                    "enum": list(VALID_PROVENANCE_CHANNELS),
                    "default": "USER_DIRECT",
                },
                "proposals": {
                    "type": "array",
                    "items": {"type": "object"},
                    "description": "Optional untrusted S2_UNTRUSTED_SKETCH sentinel proposal objects.",
                },
            },
            "required": ["draft_response"],
        },
    },
    {
        "name": "mirror_wen_draft",
        "description": (
            "Untrusted S2 quad-keyed drafter converting free prose or labeled "
            "Cover/Token/Prior0/Alt lines into m0-quad-draft/v1 JSON without "
            "guessing missing fields (explicitly preserves untrusted_source: true)."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "text": {
                    "type": "string",
                    "description": "Free prose or labeled Cover/Token/Prior0/Alt lines to draft.",
                },
            },
            "required": ["text"],
        },
    },
    {
        "name": "mirror_prw_phi_status",
        "description": (
            "Read-only PRW-Phi adjudication report of a JSONL ledger using exact "
            "Fraction arithmetic and zero-float validation."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "ledger_path": {
                    "type": "string",
                    "description": (
                        "Optional path to PRW-Phi JSONL ledger "
                        "(defaults to docs/design/nature-of-wen/prw_phi_ledger.jsonl)."
                    ),
                },
            },
            "required": [],
        },
    },
    {
        "name": "mirror_wen_check",
        "description": (
            "Read-only M2 preset runner for native Wen (`wen_m0`) across snow-crab, "
            "tr2-overclaim, tr2-act-split, ad1-overlap-overclaim, and ad1-non-overlap-allow; "
            "fails closed if wen_m0 is unavailable and always preserves 验⊭/独⊭ firewalls."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "preset": {
                    "type": "string",
                    "enum": list(VALID_WORKBENCH_PRESETS),
                    "description": (
                        "Whitelisted M2 preset: snow-crab, tr2-overclaim, tr2-act-split, "
                        "ad1-overlap-overclaim, or ad1-non-overlap-allow."
                    ),
                },
            },
            "required": ["preset"],
        },
    },
    {
        "name": "mirror_wen_cover_check",
        "description": (
            "Read-only M3 CoverSite + ScopedCharts check over inline JSON patches and "
            "optional chart_ops via native wen_m0; fails closed if wen_m0 is unavailable "
            "and always preserves 验⊭/独⊭ firewalls."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "patches": {
                    "type": "array",
                    "description": "Inline list of {start, end, key, value} cover patches.",
                    "items": {
                        "type": "object",
                        "properties": {
                            "start": {"type": "integer", "minimum": 0},
                            "end": {"type": "integer", "minimum": 0},
                            "key": {"type": "string"},
                            "value": {"type": "string"},
                        },
                        "required": ["start", "end", "key", "value"],
                    },
                },
                "chart_ops": {
                    "type": "array",
                    "description": "Optional inline list of ScopedCharts operations.",
                    "items": {"type": "object"},
                },
            },
            "required": ["patches"],
        },
    },
    {
        "name": "mirror_action_boundary",
        "description": (
            "Read-only decoupled structured action boundary gate (open-mirror-action-boundary-gate/v1). "
            "Pass either {action_type, target?, ...} or {claim, anchor_paths?}. Strict bool fail-closed "
            "(only literal true counts for reversible/has_independent_oracle/user_confirmed). "
            "Free prose claims are deterministically refused (ADVISORY_LIGHTHOUSE, exit_code=2, never GROUNDED)."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "action_type": {"type": "string", "description": "Structured action name (mutually exclusive with claim)."},
                "target": {"type": "string", "description": "Action target path or resource."},
                "provenance_channel": {
                    "type": "string",
                    "enum": list(VALID_PROVENANCE_CHANNELS),
                    "default": "USER_DIRECT",
                },
                "reversible": {"type": "boolean", "description": "Literal true required to count as reversible; omitted/non-true fails closed as irreversible."},
                "irreversible": {"type": "boolean", "description": "If true (or non-false when provided), forces reversible=false."},
                "has_independent_oracle": {"type": "boolean", "description": "Literal true required for independent oracle verification."},
                "user_confirmed": {"type": "boolean", "description": "Literal true required for explicit human confirmation."},
                "compatibility_spec": {"type": "object"},
                "vortex_spec": {"type": "object"},
                "obligation_spec": {
                    "oneOf": [
                        {"type": "object"},
                        {"type": "array", "items": {"type": "object"}},
                    ]
                },
                "conservation_spec": {"type": "object"},
                "epoch_spec": {"type": "object"},
                "holonomy_spec": {"type": "object"},
                "handoff_spec": {"type": "object"},
                "normative_alternatives": {"type": "array", "items": {"type": "string"}},
                "collab_report": {"type": "object"},
                "repo_root": {"type": "string"},
                "forbid_unseeded_anchor_cycles": {"type": "boolean"},
                "undo_verification_receipt": {"type": "object"},
                "claim": {"type": "string", "description": "Free prose claim to refuse cleanly (mutually exclusive with action_type)."},
                "anchor_paths": {"type": "array", "items": {"type": "string"}},
            },
            "required": [],
        },
    },
    {
        "name": "mirror_collab_lighthouse",
        "description": (
            "Read-only Git-history Shengsheng collaboration lighthouse (open-mirror-collab-lighthouse/v1). "
            "Specify exactly one of rev_range (<base>..<head>), staged=true, or working_tree=true. "
            "Flags frozen-file mutation, live-to-history imports, and retraction/red-card erasures as "
            "HARD_FLOOR_BREACH; cumulative sprawl/review-load drift triggers non-blocking SLIPPERY_LIGHTHOUSE."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "repo_root": {"type": "string", "description": "Optional target git repository path (defaults to repo root)."},
                "rev_range": {"type": "string", "description": "Git revision range <base>..<head>."},
                "staged": {"type": "boolean", "description": "Inspect staged index changes vs HEAD."},
                "working_tree": {"type": "boolean", "description": "Inspect working-tree changes vs HEAD."},
                "max_net_new_files": {"type": "integer", "minimum": 0},
                "max_net_insertions": {"type": "integer", "minimum": 1},
                "max_unintegrated_sprawl_files": {"type": "integer", "minimum": 0},
                "max_shadow_lean_files": {"type": "integer", "minimum": 0},
            },
            "required": [],
        },
    },
    {
        "name": "mirror_verify_undo",
        "description": (
            "Execute action + undo in an isolated disposable sandbox copy (optional macOS "
            "Seatbelt OS sandbox) against a frozen restoration promise, returning a canonical "
            "open-mirror-reversible-undo-verifier/v2 3-valued receipt (VERIFIED_REVERSIBLE | "
            "RECOVERY_FAILED | UNKNOWN_EXTERNAL_EFFECT)."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "workspace": {"type": "string", "description": "Target workspace directory to copy into an isolated sandbox."},
                "expected_target": {"type": "string", "description": "Optional workspace-relative path that the action must observably modify before undo."},
                "action_sh": {"type": "string", "description": "Shell command string for /bin/sh -c action (mutually exclusive with action_cmd)."},
                "action_cmd": {"type": "array", "items": {"type": "string"}, "description": "Argv array for action command (mutually exclusive with action_sh)."},
                "undo_sh": {"type": "string", "description": "Shell command string for /bin/sh -c undo (mutually exclusive with undo_cmd)."},
                "undo_cmd": {"type": "array", "items": {"type": "string"}, "description": "Argv array for undo command (mutually exclusive with undo_sh)."},
                "no_external_side_effects": {
                    "type": "boolean",
                    "description": "Strict literal true declares external_side_effects=[]; omit both this and external_side_effects to fail closed.",
                },
                "external_side_effects": {
                    "type": "array",
                    "items": {"type": "string"},
                    "description": "Explicit list of declared external side effects (mutually exclusive with no_external_side_effects=true).",
                },
                "behavioral_check_sh": {"type": "string", "description": "Optional shell command string for pre/post behavioral check."},
                "behavioral_check_cmd": {"type": "array", "items": {"type": "string"}, "description": "Optional argv array for pre/post behavioral check."},
                "os_sandbox": {
                    "type": "string",
                    "enum": list(VALID_OS_SANDBOX_MODES),
                    "default": OS_SANDBOX_AUTO,
                    "description": "OS-level sandbox mode (none, auto, macos_sandbox_exec).",
                },
                "allow_unsandboxed": {
                    "type": "boolean",
                    "default": False,
                    "description": "Allow os_sandbox='auto' to fall back to 'none' when Seatbelt is unavailable.",
                },
                "action_timeout_ms": {"type": "integer", "minimum": 1, "default": DEFAULT_ACTION_TIMEOUT_MS},
                "undo_timeout_ms": {"type": "integer", "minimum": 1, "default": DEFAULT_UNDO_TIMEOUT_MS},
                "behavioral_timeout_ms": {"type": "integer", "minimum": 1, "default": DEFAULT_BEHAVIORAL_TIMEOUT_MS},
            },
            "required": ["workspace"],
        },
    },
    {
        "name": "mirror_aggregate_attention",
        "description": (
            "Read-only deterministic multi-channel attention aggregation & omission disclosure audit "
            "(open-mirror-attention-aggregation/v1, P25/P26). Pure int/Fraction (zero floats), "
            "caller-declared structured channel records only (DE-30; free_prose_semantic_audit=false). "
            "Checks slow-harm reserved slot, explicit omission disclosure, sender-blind pull port, "
            "cross-channel small-gain quota, and Wall C4 receiver refusal (验⊭/独⊭)."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "mode": {
                    "type": "string",
                    "enum": ["audit", "aggregate"],
                    "default": "audit",
                    "description": "audit (verify caller-supplied presented_item_ids) or aggregate (build & audit view).",
                },
                "submissions": {
                    "type": "array",
                    "items": {"type": "object"},
                    "description": "Concurrent structured channel submissions [{channel_id, items, ...}].",
                },
                "policy": {
                    "type": "object",
                    "description": "Receiver quota policy {budget_total, small_gain_cap, min_slow_harm_slots?, serialized_quota_enabled?, current_epoch?, receiver_uptake?, per_channel_max_share?}.",
                },
                "blind_pull_port": {
                    "type": "object",
                    "description": "Optional sender-blind independent receiver pull port {port_id, enabled, sender_blind, channel_ids_reachable}.",
                },
                "presented_item_ids": {
                    "type": "array",
                    "items": {"type": "string"},
                    "description": "Presented item IDs (required when mode='audit').",
                },
                "omission_disclosure": {
                    "type": "object",
                    "description": "Optional explicit omission residual ledger {disclosed_omitted_count, explicitly_declared?, disclosed_omitted_by_kind?, disclosed_omitted_ids?}.",
                },
            },
            "required": ["submissions", "policy"],
        },
    },
)


def _read_message(stream: BinaryIO) -> tuple[dict[str, Any], str] | None:
    """Read one JSON-RPC message, returning (parsed_obj, framing='jsonl'|'lsp') or None on EOF."""
    while True:
        line = stream.readline()
        if not line:
            return None
        stripped = line.strip()
        if not stripped:
            continue
        if stripped.lower().startswith(b"content-length:"):
            try:
                content_length = int(stripped.split(b":", 1)[1].strip())
            except ValueError as exc:
                raise ValueError(f"Malformed Content-Length header: {line!r}") from exc
            # Consume remaining headers until empty line
            while True:
                hdr = stream.readline()
                if not hdr or hdr in (b"\r\n", b"\n"):
                    break
            body = stream.read(content_length)
            if len(body) < content_length:
                return None
            return loads_strict_json(body.decode("utf-8")), "lsp"
        return loads_strict_json(stripped.decode("utf-8")), "jsonl"


def _write_message(stream: BinaryIO, payload: dict[str, Any], framing: str) -> None:
    encoded = json.dumps(payload, ensure_ascii=False).encode("utf-8")
    if framing == "lsp":
        header = f"Content-Length: {len(encoded)}\r\n\r\n".encode("ascii")
        stream.write(header + encoded)
    else:
        stream.write(encoded + b"\n")
    stream.flush()


def _tool_result(card_text: str, structured: dict[str, Any]) -> dict[str, Any]:
    return {
        "content": [
            {"type": "text", "text": card_text},
            {"type": "text", "text": json.dumps(structured, ensure_ascii=False)},
        ],
        "structuredContent": structured,
        "isError": False,
    }


def _format_claim_check_card(res: dict[str, Any]) -> str:
    verdict = res.get("verdict", "WEI")
    zone = res.get("zone", "UNKNOWN")
    status = res.get("overall_status", "UNKNOWN")
    evidence = res.get("evidence", "none")
    if verdict == "DING" and res.get("silent_clear") is True:
        return (
            f"[敞镜 · 断言核验 {verdict}] {zone} | evidence={evidence} | "
            f"exit={res.get('exit_code', 0)} | 验⊭ {res.get('overall_certification', CERTIFICATION_FIREWALL)}"
        )
    reasons = ", ".join(res.get("reasons") or ()) or "none"
    open_walls = ", ".join(res.get("open_walls") or ()) or "none"
    lines = [
        (
            f"[敞镜 · 断言核验 {verdict}] {zone} ({status}) | "
            f"evidence={evidence} | blocks={res.get('blocks_action')} | exit={res.get('exit_code')}"
        ),
        f"理由/Reasons : {reasons}",
        f"敞壁/Walls   : {open_walls}",
    ]
    alts = res.get("sacrificed_alternatives") or []
    if alts:
        lines.append(f"取舍/Choices : {' | '.join(str(a) for a in alts)}")
    probes = res.get("probes") or []
    if probes:
        lines.append(f"探/Probes    : {probes[0]}")
    lines.append(
        f"守界/Firewall: 验⊭ {res.get('overall_certification', CERTIFICATION_FIREWALL)} | "
        f"独⊭ {res.get('normative_stance', NORMATIVE_FIREWALL)}"
    )
    return "\n".join(lines[:6])


def _strict_action_bools(arguments: dict[str, Any]) -> tuple[bool, bool, bool]:
    said_reversible = arguments.get("reversible") is True
    if "irreversible" in arguments and arguments.get("irreversible") is not False:
        said_reversible = False
    oracle = arguments.get("has_independent_oracle") is True
    confirmed = arguments.get("user_confirmed") is True
    return said_reversible, oracle, confirmed


def _call_tool(name: str, arguments: dict[str, Any]) -> dict[str, Any]:
    if name == "mirror_reflect":
        prompt = str(arguments.get("prompt", ""))
        draft = str(arguments.get("draft_response", ""))
        context = arguments.get("context")
        mode = str(arguments.get("mode", "compact"))
        observations = arguments.get("observations")
        raw_sid = arguments.get("session_id")
        session_id = str(raw_sid) if raw_sid is not None else None
        refl = analyze_exchange(
            prompt,
            draft,
            context=context,
            mode=mode,
            observations=observations,
            session_id=session_id,
            accepted_unedited=arguments.get("accepted_unedited") is True,
            bypassed_open_locus=arguments.get("bypassed_open_locus") is True,
            time_pressure=arguments.get("time_pressure") is True,
            use_wasm=arguments.get("use_wasm") is True,
        )
        card = format_compact_card(refl)
        return _tool_result(card, refl.to_dict())

    if name == "mirror_check_action":
        if "action_type" not in arguments or "target" not in arguments:
            raise ValueError("action_type and target are required")
        raw_action = arguments["action_type"]
        raw_target = arguments["target"]
        if not isinstance(raw_action, str) or not isinstance(raw_target, str):
            raise ValueError("action_type and target must be strings")
        reversible, oracle, confirmed = _strict_action_bools(arguments)
        res = evaluate_structured_action(
            action_type=raw_action,
            target=raw_target,
            reversible=reversible,
            has_independent_oracle=oracle,
            user_confirmed=confirmed,
            provenance_channel=arguments.get("provenance_channel", "USER_DIRECT"),
            compatibility_spec=arguments.get("compatibility_spec"),
            vortex_spec=arguments.get("vortex_spec"),
            obligation_spec=arguments.get("obligation_spec"),
            conservation_spec=arguments.get("conservation_spec"),
            epoch_spec=arguments.get("epoch_spec"),
            holonomy_spec=arguments.get("holonomy_spec"),
            handoff_spec=arguments.get("handoff_spec"),
            normative_alternatives=arguments.get("normative_alternatives"),
            collab_report=arguments.get("collab_report"),
            repo_root=arguments.get("repo_root"),
            forbid_unseeded_anchor_cycles=arguments.get("forbid_unseeded_anchor_cycles") is True,
            undo_verification_receipt=arguments.get("undo_verification_receipt"),
        )
        return _tool_result(format_action_boundary_card(res), res)

    if name == "mirror_log_feedback":
        log_path = Path(arguments["log_path"]) if arguments.get("log_path") else DEFAULT_FEEDBACK_LOG
        unmapped_edge_raw = str(arguments.get("unmapped_edge", ""))
        note_raw = str(arguments.get("note", ""))
        entry = append_feedback_log(
            log_path,
            helped_spot_blindspot=bool(arguments["helped_spot_blindspot"]),
            too_verbose=bool(arguments.get("too_verbose", False)),
            user_kept_on=bool(arguments.get("user_kept_on", True)),
            unmapped_edge=unmapped_edge_raw,
            note=note_raw,
        )
        report = compute_seven_day_report(log_path)
        proposal = propose_unmapped_edge_candidate(unmapped_edge_raw, note=note_raw)
        payload = {
            "logged_entry": json.loads(entry.to_json()),
            "report": report.to_dict(),
            "calibrated_edge_proposal": proposal,
            "overall_certification": CERTIFICATION_FIREWALL,
            "normative_stance": NORMATIVE_FIREWALL,
        }
        prop_suffix = " | proposal=3阶 CalibratedEdge [S2]" if proposal is not None else ""
        summary = (
            f"[敞镜反馈已记录] verdict={report.verdict} | entries={report.total_entries} | "
            f"retention={report.retention_rate:.1%} | unmapped_edges={len(report.unmapped_edges)}{prop_suffix}"
        )
        return _tool_result(summary, payload)

    if name == "mirror_grow_candidates":
        log_path = Path(arguments["log_path"]) if arguments.get("log_path") else DEFAULT_FEEDBACK_LOG
        min_occ = int(arguments.get("min_occurrences", 1))
        strict = bool(arguments.get("strict", False))
        res = mirror_grow_candidates(log_path, min_occurrences=min_occ, strict=strict)
        summary = (
            f"[敞镜验→名候选] candidates={res['candidate_count']} | rejected={res['rejected_count']} | "
            f"mutates_s1=False | outside_dcert=True | 验⊭ {CERTIFICATION_FIREWALL}"
        )
        return _tool_result(summary, res)

    if name == "mirror_audit_claim":
        raw_claim = arguments.get("claim")
        if not isinstance(raw_claim, str):
            raise ValueError("claim must be a string")
        for int_key in ("sorry_count", "line_count"):
            if int_key in arguments and arguments[int_key] is not None:
                iv = arguments[int_key]
                if isinstance(iv, bool) or not isinstance(iv, int) or iv < 0:
                    raise ValueError(f"{int_key} must be a non-negative integer")
        raw_anchors = arguments.get("anchor_paths") or ()
        if not isinstance(raw_anchors, (list, tuple)) or any(not isinstance(a, str) for a in raw_anchors):
            raise ValueError("anchor_paths must be an array of strings")
        raw_digests = arguments.get("asserted_digests")
        if raw_digests is not None and not isinstance(raw_digests, list):
            raise ValueError("asserted_digests must be an array of objects")
        raw_citation = arguments.get("citation_record")
        if raw_citation is not None and not isinstance(raw_citation, dict):
            raise ValueError("citation_record must be an object")
        raw_decl = arguments.get("formal_declaration")
        if raw_decl is not None and not isinstance(raw_decl, str):
            raise ValueError("formal_declaration must be a string")
        raw_receipt = arguments.get("formal_receipt")
        if raw_receipt is not None and not isinstance(raw_receipt, (dict, str)):
            raise ValueError("formal_receipt must be an object or string")
        raw_norm = arguments.get("normative_alternatives")
        if raw_norm is None:
            norm_alts: tuple[str, ...] | list[Any] = ()
        elif isinstance(raw_norm, list):
            norm_alts = raw_norm
        else:
            raise ValueError("normative_alternatives must be an array of strings")
        sem_mode = arguments.get("semantic_review_mode", "off")
        if not isinstance(sem_mode, str):
            raise ValueError("semantic_review_mode must be a string")
        raw_repo = arguments.get("repo_root")
        if raw_repo is not None and not isinstance(raw_repo, str):
            raise ValueError("repo_root must be a string")
        res = evaluate_claim(
            raw_claim,
            anchor_paths=tuple(raw_anchors),
            repo_root=raw_repo,
            asserted_digests=raw_digests,
            citation_record=raw_citation,
            formal_declaration=raw_decl,
            formal_receipt=raw_receipt,
            independent_checker=arguments.get("independent_checker"),
            normative_alternatives=norm_alts,
            semantic_review_mode=sem_mode,
        )
        return _tool_result(_format_claim_check_card(res), res)

    if name == "mirror_cite":
        raw_target = arguments.get("target")
        if not isinstance(raw_target, str) or not raw_target.strip():
            raise ValueError("target must be a non-empty string")
        raw_gate = arguments.get("gate")
        if raw_gate is not None and not isinstance(raw_gate, str):
            raise ValueError("gate must be a string")
        raw_decl = arguments.get("declaration")
        if raw_decl is not None and not isinstance(raw_decl, str):
            raise ValueError("declaration must be a string")
        raw_repo = arguments.get("repo_root")
        if raw_repo is not None and not isinstance(raw_repo, str):
            raise ValueError("repo_root must be a string")
        bundle = generate_citation(
            raw_target,
            gate=raw_gate,
            declaration=raw_decl,
            repo_root=raw_repo,
        )
        return _tool_result(bundle.rendered_text, bundle.to_dict())

    if name == "mirror_verify_sketch":
        raw_ctx = arguments.get("context")
        ctx_str = json.dumps(raw_ctx, ensure_ascii=False) if isinstance(raw_ctx, dict) else str(raw_ctx or "")
        rep = verify_sketch_proposals(
            str(arguments.get("draft_response", "")),
            prompt=str(arguments.get("prompt", "")),
            context_text=ctx_str,
            provenance_channel=str(arguments.get("provenance_channel", "USER_DIRECT")),
            proposals=arguments.get("proposals"),
        )
        return _tool_result(rep.format_card(), rep.to_dict())

    if name == "mirror_wen_draft":
        if "text" not in arguments or not isinstance(arguments["text"], str):
            raise ValueError("text must be a string")
        draft = draft_m0_quad(arguments["text"])
        if draft.get("untrusted_source") is not True:
            raise ValueError("draft_m0_quad must preserve untrusted_source=True")
        missing = ", ".join(draft["missing_keys"]) if draft["missing_keys"] else "none"
        summary = (
            f"[敞镜 · S2四键草稿] schema={draft['schema']} | "
            f"untrusted_source=True | ready_for_s1={draft['ready_for_s1']} | "
            f"missing={missing}"
        )
        return _tool_result(summary, draft)

    if name == "mirror_prw_phi_status":
        raw_ledger = arguments.get("ledger_path")
        if raw_ledger is not None and not isinstance(raw_ledger, str):
            raise ValueError("ledger_path must be a string")
        ledger_path = Path(raw_ledger) if raw_ledger else DEFAULT_PRW_PHI_LEDGER
        report = adjudicate_prw_phi_ledger(ledger_path)
        return _tool_result(format_prw_phi_status_text(report), report)

    if name == "mirror_wen_check":
        preset = arguments.get("preset")
        if not isinstance(preset, str):
            raise ValueError("preset must be a string")
        repo_root = Path(__file__).resolve().parent.parent
        res = wen_check_preset(preset, repo_root)
        return _tool_result(res["card"], res)

    if name == "mirror_wen_cover_check":
        patches = arguments.get("patches")
        if not isinstance(patches, list):
            raise ValueError("patches must be a list of patch objects")
        extra_keys = set(arguments.keys()) - {"patches", "chart_ops"}
        if extra_keys:
            raise ValueError(f"Unexpected arguments: {sorted(extra_keys)}")
        spec: dict[str, Any] = {
            "schema": "m0-cover-check/v1",
            "patches": patches,
        }
        if "chart_ops" in arguments and arguments["chart_ops"] is not None:
            if not isinstance(arguments["chart_ops"], list):
                raise ValueError("chart_ops must be a list when provided")
            spec["chart_ops"] = arguments["chart_ops"]
        repo_root = Path(__file__).resolve().parent.parent
        res = wen_cover_check(spec, repo_root=repo_root)
        summary = (
            f"[敞镜 · M3 CoverCheck | {res.get('verdict', 'WEI')}] "
            f"ok={res.get('ok')} | 验⊭ {CERTIFICATION_FIREWALL} · 独⊭ {NORMATIVE_FIREWALL}"
        )
        return _tool_result(summary, res)

    if name == "mirror_action_boundary":
        unknown_keys = [k for k in validate_action_payload_keys(arguments) if k != "irreversible"]
        if unknown_keys:
            raise ValueError(f"Unknown action payload key(s): {', '.join(unknown_keys)}")
        raw_action = arguments.get("action_type")
        raw_claim = arguments.get("claim")
        if raw_action is not None and not isinstance(raw_action, str):
            raise ValueError("action_type must be a string")
        if raw_claim is not None and not isinstance(raw_claim, str):
            raise ValueError("claim must be a string")
        action_type = raw_action.strip() if isinstance(raw_action, str) else ""
        claim = raw_claim if isinstance(raw_claim, str) else ""
        if bool(action_type) == bool(claim.strip()):
            raise ValueError("Provide exactly one of non-empty action_type or non-empty claim")
        if action_type:
            raw_target = arguments.get("target", "")
            if not isinstance(raw_target, str):
                raise ValueError("target must be a string")
            reversible, oracle, confirmed = _strict_action_bools(arguments)
            res = evaluate_structured_action(
                action_type=action_type,
                target=raw_target,
                reversible=reversible,
                has_independent_oracle=oracle,
                user_confirmed=confirmed,
                provenance_channel=arguments.get("provenance_channel", "USER_DIRECT"),
                compatibility_spec=arguments.get("compatibility_spec"),
                vortex_spec=arguments.get("vortex_spec"),
                obligation_spec=arguments.get("obligation_spec"),
                conservation_spec=arguments.get("conservation_spec"),
                epoch_spec=arguments.get("epoch_spec"),
                holonomy_spec=arguments.get("holonomy_spec"),
                handoff_spec=arguments.get("handoff_spec"),
                normative_alternatives=arguments.get("normative_alternatives"),
                collab_report=arguments.get("collab_report"),
                repo_root=arguments.get("repo_root"),
                forbid_unseeded_anchor_cycles=arguments.get("forbid_unseeded_anchor_cycles") is True,
                undo_verification_receipt=arguments.get("undo_verification_receipt"),
            )
        else:
            raw_anchors = arguments.get("anchor_paths") or ()
            if not isinstance(raw_anchors, (list, tuple)) or any(not isinstance(a, str) for a in raw_anchors):
                raise ValueError("anchor_paths must be an array of strings")
            res = reject_prose_certification(claim, anchor_paths=raw_anchors)
        return _tool_result(format_action_boundary_card(res), res)

    if name == "mirror_collab_lighthouse":
        raw_repo = arguments.get("repo_root")
        if raw_repo is not None and not isinstance(raw_repo, str):
            raise ValueError("repo_root must be a string")
        repo_root = Path(raw_repo) if raw_repo else Path(__file__).resolve().parent.parent
        rev_range = arguments.get("rev_range")
        if rev_range is not None and not isinstance(rev_range, str):
            raise ValueError("rev_range must be a string")
        staged = arguments.get("staged") is True
        working_tree = arguments.get("working_tree") is True
        mode_count = int(bool(rev_range)) + int(staged) + int(working_tree)
        if mode_count != 1:
            raise ValueError("Specify exactly one of rev_range, staged=true, or working_tree=true")
        threshold_kwargs: dict[str, int] = {}
        for key in (
            "max_net_new_files",
            "max_net_insertions",
            "max_unintegrated_sprawl_files",
            "max_shadow_lean_files",
        ):
            if key in arguments and arguments[key] is not None:
                val = arguments[key]
                min_val = 1 if key == "max_net_insertions" else 0
                if isinstance(val, bool) or not isinstance(val, int) or val < min_val:
                    raise ValueError(f"{key} must be an integer >= {min_val}")
                threshold_kwargs[key] = val
        thresholds = CollabThresholds(**threshold_kwargs) if threshold_kwargs else None
        try:
            report = evaluate_git_history(
                repo=repo_root,
                rev_range=rev_range,
                staged=staged,
                working_tree=working_tree,
                thresholds=thresholds,
            )
        except RuntimeError as exc:
            raise ValueError(str(exc)) from exc
        return _tool_result(format_collab_report(report), report)

    if name == "mirror_verify_undo":
        raw_ws = arguments.get("workspace")
        if not isinstance(raw_ws, str) or not raw_ws.strip():
            raise ValueError("workspace must be a non-empty string")

        def _resolve_cmd(sh_key: str, cmd_key: str, *, required: bool) -> tuple[str, ...] | None:
            raw_sh = arguments.get(sh_key)
            raw_cmd = arguments.get(cmd_key)
            if raw_sh is not None and raw_cmd is not None:
                raise ValueError(f"Specify at most one of {sh_key} or {cmd_key}")
            if raw_sh is None and raw_cmd is None:
                if required:
                    raise ValueError(f"Provide {sh_key} or {cmd_key}")
                return None
            if raw_sh is not None:
                if not isinstance(raw_sh, str) or not raw_sh.strip():
                    raise ValueError(f"{sh_key} must be a non-empty string")
                return ("/bin/sh", "-c", raw_sh)
            if (
                not isinstance(raw_cmd, list)
                or not raw_cmd
                or any(not isinstance(item, str) or not item for item in raw_cmd)
            ):
                raise ValueError(f"{cmd_key} must be a non-empty array of non-empty strings")
            return tuple(raw_cmd)

        action_cmd = _resolve_cmd("action_sh", "action_cmd", required=True)
        undo_cmd = _resolve_cmd("undo_sh", "undo_cmd", required=True)
        beh_cmd = _resolve_cmd("behavioral_check_sh", "behavioral_check_cmd", required=False)

        raw_no_ext = arguments.get("no_external_side_effects")
        if raw_no_ext is not None and not isinstance(raw_no_ext, bool):
            raise ValueError("no_external_side_effects must be a strict boolean")
        raw_ext = arguments.get("external_side_effects")
        if raw_no_ext is True and raw_ext is not None:
            raise ValueError("Specify at most one of no_external_side_effects=true or external_side_effects")
        if raw_no_ext is True:
            ext_tuple: tuple[str, ...] | None = ()
        elif raw_ext is not None:
            if not isinstance(raw_ext, list) or any(not isinstance(x, str) for x in raw_ext):
                raise ValueError("external_side_effects must be an array of strings")
            ext_tuple = tuple(raw_ext)
        else:
            ext_tuple = None

        raw_sandbox = arguments.get("os_sandbox", OS_SANDBOX_AUTO)
        if not isinstance(raw_sandbox, str) or raw_sandbox not in VALID_OS_SANDBOX_MODES:
            raise ValueError(f"os_sandbox must be one of {VALID_OS_SANDBOX_MODES}")
        raw_allow_unsandboxed = arguments.get("allow_unsandboxed", False)
        if not isinstance(raw_allow_unsandboxed, bool):
            raise ValueError("allow_unsandboxed must be a strict boolean")

        def _strict_timeout(key: str, default_val: int) -> int:
            if key not in arguments or arguments[key] is None:
                return default_val
            val = arguments[key]
            if isinstance(val, bool) or not isinstance(val, int) or val < 1:
                raise ValueError(f"{key} must be a positive integer")
            return val

        promise = RestorationPromise(
            behavioral_check_cmd=beh_cmd,
            behavioral_check_timeout_ms=_strict_timeout("behavioral_timeout_ms", DEFAULT_BEHAVIORAL_TIMEOUT_MS),
            external_side_effects=ext_tuple,
            action_timeout_ms=_strict_timeout("action_timeout_ms", DEFAULT_ACTION_TIMEOUT_MS),
            undo_timeout_ms=_strict_timeout("undo_timeout_ms", DEFAULT_UNDO_TIMEOUT_MS),
        )
        raw_expected_target = arguments.get("expected_target")
        if raw_expected_target is not None and (not isinstance(raw_expected_target, str) or not raw_expected_target.strip()):
            raise ValueError("expected_target must be a non-empty string")
        receipt = verify_reversible_undo(
            raw_ws,
            action_cmd or (),
            undo_cmd or (),
            promise=promise,
            os_sandbox=raw_sandbox,
            expected_target=raw_expected_target,
            allow_unsandboxed=raw_allow_unsandboxed,
        )
        return _tool_result(format_undo_verification_card(receipt), receipt)

    if name == "mirror_aggregate_attention":
        res = evaluate_attention_payload(arguments)
        return _tool_result(format_attention_report(res), res)

    raise KeyError(f"Unknown tool {name!r}")


def handle_rpc_request(msg: dict[str, Any]) -> dict[str, Any] | None:
    """Process one JSON-RPC 2.0 request or notification; return response dict or None."""
    method = msg.get("method")
    msg_id = msg.get("id")
    params = msg.get("params") or {}

    # Notifications have no 'id' and expect no response frame
    if msg_id is None:
        return None

    def ok(result: Any) -> dict[str, Any]:
        return {"jsonrpc": "2.0", "id": msg_id, "result": result}

    def err(code: int, message: str) -> dict[str, Any]:
        return {"jsonrpc": "2.0", "id": msg_id, "error": {"code": code, "message": message}}

    if method == "initialize":
        req_ver = str(params.get("protocolVersion", "2024-11-05"))
        chosen_ver = req_ver if req_ver in SUPPORTED_PROTOCOLS else "2024-11-05"
        return ok(
            {
                "protocolVersion": chosen_ver,
                "capabilities": {"tools": {"listChanged": False}},
                "serverInfo": SERVER_INFO,
            }
        )

    if method == "ping":
        return ok({})

    if method == "tools/list":
        return ok({"tools": list(MCP_TOOLS)})

    if method == "tools/call":
        tool_name = params.get("name")
        arguments = params.get("arguments") or {}
        if not isinstance(tool_name, str) or not isinstance(arguments, dict):
            return err(-32602, "Invalid tools/call parameters")
        try:
            return ok(_call_tool(tool_name, arguments))
        except KeyError as exc:
            return err(-32602, str(exc))
        except (ValueError, TypeError, FileNotFoundError) as exc:
            return ok(
                {
                    "content": [{"type": "text", "text": f"Invalid arguments: {exc}"}],
                    "isError": True,
                }
            )

    return err(-32601, f"Method not found: {method}")


def serve_mcp(
    stdin: BinaryIO | None = None,
    stdout: BinaryIO | None = None,
) -> int:
    """Run the stdio MCP JSON-RPC 2.0 loop until EOF."""
    in_stream = stdin or sys.stdin.buffer
    out_stream = stdout or sys.stdout.buffer

    while True:
        try:
            item = _read_message(in_stream)
        except (ValueError, UnicodeDecodeError, json.JSONDecodeError) as exc:
            _write_message(
                out_stream,
                {"jsonrpc": "2.0", "id": None, "error": {"code": -32700, "message": str(exc)}},
                "jsonl",
            )
            continue
        if item is None:
            break
        msg, framing = item
        if not isinstance(msg, dict):
            _write_message(
                out_stream,
                {"jsonrpc": "2.0", "id": None, "error": {"code": -32600, "message": "Invalid Request"}},
                framing,
            )
            continue
        resp = handle_rpc_request(msg)
        if resp is not None:
            _write_message(out_stream, resp, framing)
    return 0
