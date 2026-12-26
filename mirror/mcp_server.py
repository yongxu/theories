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

from mirror.legacy.mirror_core import (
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
from mirror.guards.action_boundary_gate import format_action_boundary_card
from mirror.guards.attention_aggregation import (
    evaluate_attention_payload,
    format_attention_report,
)
from mirror.contracts import loads_strict_json
from mirror.guards.collab_lighthouse import CollabThresholds, evaluate_git_history, format_report as format_collab_report
from mirror.wen.m0_draft_bridge import draft_m0_quad
from mirror.guards.meta_revision_guard import (
    evaluate_meta_revision_proposal,
    format_meta_revision_report,
)
from mirror.calculators.prw_phi import (
    DEFAULT_PRW_PHI_LEDGER,
    adjudicate_prw_phi_ledger,
    format_prw_phi_status_text,
)
from mirror.guards.reversible_undo_verifier import format_undo_verification_card
from mirror.tool_requests import (
    ACTION_FIELDS,
    ACTION_OR_PROSE_FIELDS,
    CITE_FIELDS,
    CLAIM_FIELDS,
    UNDO_FIELDS,
    check_field_names,
    cite_request,
    evaluate_action_request,
    evaluate_claim_request,
    check_observations,
    input_schema,
    run_undo_request,
)
from mirror.wen.workbench import VALID_WORKBENCH_PRESETS, wen_check_preset, wen_cover_check
from mirror.guards.structured_extractors import (
    extract_agent_trace,
    extract_ci_receipt,
    extract_git_diff,
    format_extraction_report,
)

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
            "Judge one structured agent action before it runs, from its name, its target or command text, and what "
            "the caller declares. Same gate and answers as mirror_action_boundary, for actions only: "
            "DING (exit_code 0, nothing here blocks it), WEI (2, needs a person or more evidence), "
            "QUE (2, an open choice of value) or BEI (1, blocked). It reads text and declarations; it does not run "
            "the action, and DING is not a proof of safety. Unknown fields are refused."
        ),
        "inputSchema": input_schema(ACTION_FIELDS, "action_type", "target", "provenance_channel"),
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
            "Check a claim against what is supplied with it: file digests it asserts, paths of empirical results and Lean files, "
            "a citation record, a formal receipt, and choices of value it leaves open. Answers DING (exit_code 0), WEI or QUE (2) "
            "or BEI (1). Prose without evidence is never cleared. Unknown fields are refused."
        ),
        "inputSchema": input_schema(CLAIM_FIELDS, "claim"),
    },
    {
        "name": "mirror_cite",
        "description": (
            "Generate a closed deterministic Track 2A citation record and canonical rendered "
            "citation string from live empirical or formal evidence."
        ),
        "inputSchema": input_schema(CITE_FIELDS, "target"),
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
            "(only literal true counts for reversible/has_independent_oracle/user_confirmed). Unknown fields are refused. "
            "Free prose claims are deterministically refused (ADVISORY_LIGHTHOUSE, exit_code=2, never GROUNDED)."
        ),
        "inputSchema": input_schema(ACTION_OR_PROSE_FIELDS),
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
            "Run an action and its undo in a disposable copy of the workspace, under macOS Seatbelt by default, and "
            "compare the copy before and after. Returns an open-mirror-reversible-undo-verifier/v2 receipt: "
            "VERIFIED_REVERSIBLE, RECOVERY_FAILED, or UNKNOWN_EXTERNAL_EFFECT when the state could not be read or "
            "something outside may be affected. What was not compared is written in promise_scope_limit."
        ),
        "inputSchema": input_schema(UNDO_FIELDS, "workspace"),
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
    {
        "name": "mirror_meta_revision_check",
        "description": (
            "Read-only anti-lockout meta-revision proposal guard "
            "(open-mirror-meta-revision-guard/v1). Pure int/bool validation (zero floats), "
            "caller-declared structured records only (DE-30; CALLER_DECLARED). Checks core "
            "challenge anchor, external dissent ports, anti-self-endorsement, cross-seat "
            "handoff, and three-clock reserve (验⊭/独⊭). Unknown fields are refused."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "proposal_id": {"type": "string", "description": "Optional proposal identifier."},
                "before_core_challenges": {
                    "type": "array",
                    "items": {"type": "object"},
                    "description": "Pre-revision core challenges [{challenge_id, affected_bearer, entitled_challengers, required_port?}].",
                },
                "after_core_challenges": {
                    "type": "array",
                    "items": {"type": "object"},
                    "description": "Post-revision core challenges [{challenge_id, affected_bearer, entitled_challengers, required_port?}].",
                },
                "after_ports": {
                    "type": "array",
                    "items": {"type": "object"},
                    "description": "Post-revision dissent ports [{port_id, open, external_controlled, responder_deadline_rounds?}].",
                },
                "after_elig_agents": {
                    "type": "array",
                    "items": {"type": "string"},
                    "description": "Agents eligible to initiate meta-revision after the change.",
                },
                "after_veto_agents": {
                    "type": "array",
                    "items": {"type": "string"},
                    "description": "Agents holding veto power over meta-revision after the change.",
                },
                "witnessed_splits": {
                    "type": "array",
                    "items": {"type": "object"},
                    "description": "Witnessed good/bad splits [{split_id, challenge_id, good_state_id, bad_state_id, pre_obs_good, pre_obs_bad, post_obs_good, post_obs_bad, ...}].",
                },
                "seat_custody": {
                    "type": "object",
                    "description": "Seat custody state for cross-seat handoff check.",
                },
                "three_clock_budget": {
                    "type": "object",
                    "description": "Three-clock reserve budget parameters (strict integers).",
                },
                "normative_alternatives": {
                    "type": "array",
                    "items": {"type": "string"},
                    "description": "Optional explicit open normative alternatives (独⊭).",
                },
                "scope_note": {"type": "string", "description": "Optional caller scope note."},
            },
            "required": [
                "before_core_challenges",
                "after_core_challenges",
                "after_ports",
                "after_elig_agents",
                "after_veto_agents",
                "witnessed_splits",
                "seat_custody",
                "three_clock_budget",
            ],
            "additionalProperties": False,
        },
    },
    {
        "name": "mirror_extract_git_diff",
        "description": (
            "Read-only deterministic pre-entry Git diff / commit range extractor "
            "(open-mirror-structured-extractors/v1). Extracts changed files, lock/freeze touches, "
            "and exact int addition/deletion counts with OBSERVED_ARTIFACT standing, explicit "
            "UNREAD/WEI for semantic prose and binary files, and typed downstream records for "
            "action_boundary_gate, attention_aggregation, and meta_revision_guard (DE-30/验⊭/独⊭)."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "repo_root": {"type": "string", "description": "Optional target git repository path (defaults to repo root)."},
                "rev_range": {"type": "string", "description": "Git revision range <base>..<head> or single commit."},
                "staged": {"type": "boolean", "description": "Extract staged index diff vs HEAD."},
                "working_tree": {"type": "boolean", "description": "Extract working-tree diff (including untracked files) vs HEAD."},
                "max_records": {"type": "integer", "minimum": 1, "default": 200},
                "normative_alternatives": {"type": "array", "items": {"type": "string"}},
                "attention_budget": {"type": "integer", "minimum": 2, "default": 8},
                "attention_small_gain_cap": {"type": "integer", "minimum": 1, "default": 16},
            },
            "required": [],
            "additionalProperties": False,
        },
    },
    {
        "name": "mirror_extract_agent_trace",
        "description": (
            "Read-only deterministic pre-entry Agent JSONL tool-call trace extractor "
            "(open-mirror-structured-extractors/v1). Extracts tool invocations, sanitized targets, "
            "and undoable/non-undoable classification with explicit WEI on unknown tools, "
            "unclassified shell commands, and non-tool prose lines (never silently green; DE-30/验⊭/独⊭)."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "jsonl_path": {"type": "string", "description": "Path to JSONL tool-call trace or transcript file (OBSERVED_ARTIFACT)."},
                "raw_jsonl": {"type": "string", "description": "Inline JSONL trace string (CALLER_DECLARED)."},
                "repo_root": {"type": "string", "description": "Optional repository root for target path sanitization and shell whitelist checks."},
                "strict_provenance": {"type": "boolean", "default": True},
                "max_records": {"type": "integer", "minimum": 1, "default": 500},
                "evaluate_gate": {"type": "boolean", "default": False},
                "normative_alternatives": {"type": "array", "items": {"type": "string"}},
                "attention_budget": {"type": "integer", "minimum": 2, "default": 8},
                "attention_small_gain_cap": {"type": "integer", "minimum": 1, "default": 16},
            },
            "required": [],
            "additionalProperties": False,
        },
    },
    {
        "name": "mirror_extract_ci_receipt",
        "description": (
            "Read-only deterministic pre-entry CI / verification receipt JSON extractor "
            "(open-mirror-structured-extractors/v1). Extracts closed-vocabulary status, SHA-256 digests, "
            "witnessed coverage gaps (QUE), and missing-field WEI fail-closed (DE-30/验⊭/独⊭)."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "receipt_path": {"type": "string", "description": "Path to CI/verification receipt JSON file (OBSERVED_ARTIFACT)."},
                "payload": {"type": "object", "description": "Inline structured receipt JSON object (CALLER_DECLARED)."},
                "raw_json": {"type": "string", "description": "Inline strict JSON receipt string (CALLER_DECLARED)."},
                "repo_root": {"type": "string", "description": "Optional repository root for on-disk SHA-256 digest verification."},
                "required_fields": {"type": "array", "items": {"type": "string"}},
                "expected_digests": {"type": "object", "additionalProperties": {"type": "string"}},
                "normative_alternatives": {"type": "array", "items": {"type": "string"}},
                "attention_budget": {"type": "integer", "minimum": 2, "default": 8},
                "attention_small_gain_cap": {"type": "integer", "minimum": 1, "default": 16},
            },
            "required": [],
            "additionalProperties": False,
        },
    },
)


for _tool in MCP_TOOLS:
    _tool["inputSchema"]["additionalProperties"] = False
_TOOL_FIELDS: dict[str, dict[str, Any]] = {_tool["name"]: _tool["inputSchema"]["properties"] for _tool in MCP_TOOLS}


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
            if content_length < 0:
                raise ValueError(f"Malformed Content-Length header: {line!r}")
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
    try:
        encoded = json.dumps(payload, ensure_ascii=False).encode("utf-8")
    except UnicodeEncodeError:  # half of a surrogate pair, echoed from the request or from a file name
        encoded = json.dumps(payload).encode("ascii")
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


def _call_tool(name: str, arguments: dict[str, Any]) -> dict[str, Any]:
    if name == "mirror_reflect":
        prompt = str(arguments.get("prompt", ""))
        draft = str(arguments.get("draft_response", ""))
        context = arguments.get("context")
        mode = str(arguments.get("mode", "compact"))
        observations = arguments.get("observations")
        check_observations(observations)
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
        for required in ("action_type", "target"):
            if required not in arguments:
                raise ValueError(f"{required} is required")
        res = evaluate_action_request(arguments)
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
        res = evaluate_claim_request(arguments)
        return _tool_result(_format_claim_check_card(res), res)

    if name == "mirror_cite":
        bundle = cite_request(arguments)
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
        res = evaluate_action_request(arguments, prose=True)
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
        receipt = run_undo_request(arguments)
        return _tool_result(format_undo_verification_card(receipt), receipt)

    if name == "mirror_aggregate_attention":
        res = evaluate_attention_payload(arguments)
        return _tool_result(format_attention_report(res), res)

    if name == "mirror_meta_revision_check":
        res = evaluate_meta_revision_proposal(arguments)
        return _tool_result(format_meta_revision_report(res), res)

    if name == "mirror_extract_git_diff":
        raw_repo = arguments.get("repo_root")
        if raw_repo is not None and not isinstance(raw_repo, str):
            raise ValueError("repo_root must be a string")
        repo_root = Path(raw_repo) if raw_repo else Path(__file__).resolve().parent.parent
        rev_range = arguments.get("rev_range")
        if rev_range is not None and not isinstance(rev_range, str):
            raise ValueError("rev_range must be a string")
        staged = arguments.get("staged", False)
        working_tree = arguments.get("working_tree", False)
        if not isinstance(staged, bool) or not isinstance(working_tree, bool):
            raise ValueError("staged and working_tree must be strict booleans")
        kwargs: dict[str, Any] = {
            "rev_range": rev_range,
            "staged": staged,
            "working_tree": working_tree,
        }
        for opt_key in ("max_records", "normative_alternatives", "attention_budget", "attention_small_gain_cap"):
            if opt_key in arguments and arguments[opt_key] is not None:
                kwargs[opt_key] = arguments[opt_key]
        try:
            res = extract_git_diff(repo_root, **kwargs)
        except RuntimeError as exc:
            raise ValueError(str(exc)) from exc
        return _tool_result(format_extraction_report(res), res)

    if name == "mirror_extract_agent_trace":
        for str_key in ("jsonl_path", "raw_jsonl", "repo_root"):
            if str_key in arguments and arguments[str_key] is not None and not isinstance(arguments[str_key], str):
                raise ValueError(f"{str_key} must be a string")
        kwargs = {}
        for opt_key in (
            "jsonl_path",
            "raw_jsonl",
            "repo_root",
            "strict_provenance",
            "max_records",
            "evaluate_gate",
            "normative_alternatives",
            "attention_budget",
            "attention_small_gain_cap",
        ):
            if opt_key in arguments and arguments[opt_key] is not None:
                kwargs[opt_key] = arguments[opt_key]
        res = extract_agent_trace(**kwargs)
        return _tool_result(format_extraction_report(res), res)

    if name == "mirror_extract_ci_receipt":
        for str_key in ("receipt_path", "raw_json", "repo_root"):
            if str_key in arguments and arguments[str_key] is not None and not isinstance(arguments[str_key], str):
                raise ValueError(f"{str_key} must be a string")
        kwargs = {}
        for opt_key in (
            "receipt_path",
            "payload",
            "raw_json",
            "repo_root",
            "required_fields",
            "expected_digests",
            "normative_alternatives",
            "attention_budget",
            "attention_small_gain_cap",
        ):
            if opt_key in arguments and arguments[opt_key] is not None:
                kwargs[opt_key] = arguments[opt_key]
        res = extract_ci_receipt(**kwargs)
        return _tool_result(format_extraction_report(res), res)

    raise KeyError(f"Unknown tool {name!r}")


def handle_rpc_request(msg: dict[str, Any]) -> dict[str, Any] | None:
    """Process one JSON-RPC 2.0 request or notification; return response dict or None."""
    method = msg.get("method")
    msg_id = msg.get("id")
    params = msg.get("params")
    params = {} if params is None else params

    # Notifications have no 'id' and expect no response frame
    if msg_id is None:
        return None

    def ok(result: Any) -> dict[str, Any]:
        return {"jsonrpc": "2.0", "id": msg_id, "result": result}

    def err(code: int, message: str) -> dict[str, Any]:
        return {"jsonrpc": "2.0", "id": msg_id, "error": {"code": code, "message": message}}

    if not isinstance(params, dict):
        return err(-32602, "params must be an object")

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
        arguments = params.get("arguments")
        arguments = {} if arguments is None else arguments
        if not isinstance(tool_name, str) or not isinstance(arguments, dict):
            return err(-32602, "Invalid tools/call parameters")
        if tool_name not in _TOOL_FIELDS:
            return err(-32602, f"Unknown tool {tool_name!r}")
        try:
            check_field_names(arguments, _TOOL_FIELDS[tool_name])
            return ok(_call_tool(tool_name, arguments))
        except (ValueError, TypeError, FileNotFoundError) as exc:
            message = f"Invalid arguments: {exc}"
        except Exception as exc:  # one failed tool must not end the server for the others
            message = f"The tool failed, so there is no result: {type(exc).__name__}: {exc}"
        return ok({"content": [{"type": "text", "text": message}], "isError": True})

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
        except (ValueError, RecursionError) as exc:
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
