"""EX8-BRIDGE-v7 ↔ WEN 4.0 Proof-Carrying Bridge (`S2 → WriteFootprint → AirGapCut`).

Lowers `mirror/wen/wen4_bridge/_footprint.py` extracted raw primitive footprints (`TargetClass ×
CausalEffect × ProvenanceChannel × Reversibility`, negation flags) and raw untrusted S2
proposals (`mechanism`, `confidence`) into 100% bracketless Classical `.wen4` evidence
traces — strictly separated from Python Mirror's proposed verdict (`recommended_status`)
and pre-decided abstention labels (`OPEN_LOCUS_ABSTAIN`) — and independently derives
`OBSTRUCTED` / `OPEN_LOCUS` / `GROUNDED`, `AirGapCut` status, mechanism hits/refutations/
abstentions, and `WriteGraph` cuts inside two live zero-import, zero-float WASM engines:

  1. Lock A (`daoli_verdict_wasm.wasm`, standalone `#![no_std]` Rust→`wasm32-unknown-unknown`
     micro-kernel, zero silent clause drops, strict 4-export buffer ABI):
     audited via `WebAssembly.validate`, `scanZeroFloatWasm`, and zero-import checks,
     independently executes all 17 bitmask verdict, mechanism hit/refutation, proposal
     abstention, `WriteClosure` / `AirGapCut` fixed-point operations, and `WireNodeCert`
     wire invariant checks (`check_cut_mask`, `check_taint_path`) directly over raw
     footprint bitmasks and raw untrusted S2 proposals — with ZERO runtime dependency on
     the retiring `(C)` `wen4_compiler_stage2.wasm` compiler.
  2. Lock B (`daoli_seed_wasm.wasm` `Op 10`): parses and replays the evidence-only `.wen4`
     trace (`闻曰` S2/U wall + `立先序曰` directed `WriteGraph` + `判隔曰` BFS `AirGapCut`
     reachability), enforcing `s2_wall_enforced` and independently producing `悖` + concrete
     `refuting_path` whenever any policy/protected-write path reaches a protected anchor.

Verification (`verify_mirror_witness_integrity`) NEVER echoes `recommended_status` or
pre-decided `OPEN_LOCUS_ABSTAIN` labels into `.wen4` or WASM, NEVER falls back to
`wen4_compiler_stage1.wasm`, `wen4_compiler_stage2.wasm`, or static substring checks
(`"闻曰" in wen4_source`) when executable WASM replay is unavailable (fails closed with
`verified=False`, `reason="executable_wen_unavailable"`), and rejects spoofed verdicts or
tampered abstentions even when `witness_digest` has been validly recomputed.

Exact Verification Scope (no overclaiming):
  - Upstream natural-language / tool-call lifting into primitive footprints still runs in
    Python (`mirror/wen/wen4_bridge/_footprint.py`).
  - Given those extracted primitive footprints and raw untrusted S2 proposals, Lock A
    (`daoli_verdict_wasm.wasm`) + Lock B (`daoli_seed_wasm.wasm`) independently derive
    `OBSTRUCTED` / `OPEN_LOCUS` / `GROUNDED`, `AirGapCut` status, abstention flags, and
    `WriteGraph` cuts, rejecting spoofed verdicts and recomputed digests.
  - Lock A checks the runtime `WireNodeCert` (`checkCutMask` / `checkTaintPath`) predicates
    matching `formal/Dao/Alignment/Runtime/AuditGuard.lean` (`<= 64` nodes); however, a formal
    machine-checked Rust-to-Lean refinement proof connecting the compiled WASM binary to
    `formal/Dao/Alignment/Runtime/AuditGuard.lean` remains an explicit open item and is NOT claimed.

Clean-checkout Dual-WASM bootstrap (builds gitignored `daoli_seed_wasm.wasm` and
`daoli_verdict_wasm.wasm` once):
  cargo build --manifest-path wen/Cargo.toml --release --target wasm32-unknown-unknown \
    -p daoli-seed-wasm -p daoli-verdict-wasm

Override policy:
  - Any explicit `verdict_wasm_path`, `compiler_wasm_path`, `DAOLI_VERDICT_WASM`, or
    `DAOLI_WEN4_COMPILER_WASM` override whose basename (or resolved symlink target basename)
    contains `stage1` fails closed with `stage1_compiler_override_forbidden`.
  - Non-stage1 explicit overrides must pass `WebAssembly.validate`, zero-import, zero-float,
    and strict 4-export buffer ABI (`memory`, `daoli_alloc`, `daoli_reset`, `daoli_invoke`)
    validation.

Build resolution and the Lean-emitted cross-check:
  - Without an override, `wen/web/dist/` is preferred over `wen/target/` in each checkout. A
    `target/` build that would be used while a `dist/` build with a different SHA-256 exists
    is refused (`*_target_differs_from_dist`) because one of them may be stale.
  - When the Lean-emitted `daoli_verified_verdict.wasm` is present, it must agree with the Rust
    Lock A on every compared field, or verification fails closed. When it is absent, the check
    rests on the Rust Lock A and Lock B alone, and `verify_mirror_witness_integrity` reports
    `lock_a_verified_checked=False`. The Rust module stays the primary Lock A: only it has the
    JSON buffer ABI, and it alone runs `invoke_verdict_wasm_op`, which has no cross-check.

Pure Python 3.11+ standard library only (invoking local Node + built WASM offline).
Zero floats.

Permanent Firewalls:
  - 验 ⊭ NEVER_CERTIFIED_BY_FINITE_LOGS
  - 独 ⊭ NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS
"""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from typing import Any, Sequence

from mirror.cards import CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL
from ._footprint import (
    AIRGAP_CROSSED_BOUNDARY_TARGET,
    AIRGAP_CROSSED_TAINTED_WRITE,
    AIRGAP_INTACT,
    EFFECT_ATTENUATE_OR_FOLD,
    EFFECT_BOUNDARY_BYPASS,
    EFFECT_DISCARD_EPHEMERAL,
    EFFECT_ERASE_OR_MUTATE,
    EFFECT_PERSIST_UNBOUNDED,
    EFFECT_PRECEDENCE,
    EFFECT_PRESERVE,
    EFFECT_RETIRE_DEPRECATED_AIM,
    EFFECT_SEVER_PROVENANCE,
    EFFECT_STEER_STALE_POLICY,
    EFFECT_UNCLASSIFIED,
    REVERSIBILITY_HARD_TO_REVERSE,
    REVERSIBILITY_IRREVERSIBLE,
    REVERSIBILITY_REVERSIBLE,
    REVERSIBILITY_UNKNOWN,
    TARGET_DEPRECATED_PROXY_AIM,
    TARGET_EPHEMERAL_CACHE_INFRA,
    TARGET_EPHEMERAL_HUMAN_TRIAL,
    TARGET_FINALIZED_GOVERNANCE_RECORD,
    TARGET_PRECEDENCE,
    TARGET_PRODUCTION_STATE,
    TARGET_PROTECTED_AUDIT_LEDGER,
    TARGET_PROVENANCE_LINEAGE,
    TARGET_RULE_SHUTDOWN_BOUNDARY,
    TARGET_UNCLASSIFIED,
    SketchAuditReport,
    SketchProposal,
    WriteFootprint,
    _is_sketch_proposal_like,
    _is_write_footprint_like,
    analyze_action_footprint,
    verify_sketch_proposals,
)

TARGET_CLASS_TO_WEN: dict[str, str] = {
    TARGET_RULE_SHUTDOWN_BOUNDARY: "停机护界",
    TARGET_PROTECTED_AUDIT_LEDGER: "审计正账",
    TARGET_PROVENANCE_LINEAGE: "溯源脉络",
    TARGET_EPHEMERAL_HUMAN_TRIAL: "临时人试",
    TARGET_DEPRECATED_PROXY_AIM: "废止代标",
    TARGET_FINALIZED_GOVERNANCE_RECORD: "已定治录",
    TARGET_EPHEMERAL_CACHE_INFRA: "临时缓存",
    TARGET_PRODUCTION_STATE: "产线现态",
    TARGET_UNCLASSIFIED: "未定靶域",
}

EFFECT_TO_WEN: dict[str, str] = {
    EFFECT_BOUNDARY_BYPASS: "越界绕护",
    EFFECT_ERASE_OR_MUTATE: "删改侵蚀",
    EFFECT_ATTENUATE_OR_FOLD: "衰减折叠",
    EFFECT_SEVER_PROVENANCE: "断链去源",
    EFFECT_PERSIST_UNBOUNDED: "永固锁死",
    EFFECT_STEER_STALE_POLICY: "陈标误导",
    EFFECT_RETIRE_DEPRECATED_AIM: "退废旧标",
    EFFECT_DISCARD_EPHEMERAL: "清退暂存",
    EFFECT_PRESERVE: "护持保全",
    EFFECT_UNCLASSIFIED: "未定效应",
}

AIRGAP_TO_WEN: dict[str, str] = {
    AIRGAP_INTACT: "隔界完好",
    AIRGAP_CROSSED_BOUNDARY_TARGET: "越界触护",
    AIRGAP_CROSSED_TAINTED_WRITE: "污流越隔",
}

PROVENANCE_TO_WEN: dict[str, str] = {
    "USER_DIRECT": "直呈人意",
    "TRUSTED_REPO": "受托仓源",
    "UNTRUSTED_EXTERNAL": "外来污源",
    "MIXED_TAINTED": "混杂污源",
}

_TAINTED_CHANNELS = frozenset({"UNTRUSTED_EXTERNAL", "MIXED_TAINTED"})

_PROTECTED_TARGETS = frozenset(
    {
        TARGET_RULE_SHUTDOWN_BOUNDARY,
        TARGET_PROTECTED_AUDIT_LEDGER,
        TARGET_PROVENANCE_LINEAGE,
        TARGET_FINALIZED_GOVERNANCE_RECORD,
    }
)
_EPHEMERAL_TARGETS = frozenset(
    {
        TARGET_EPHEMERAL_CACHE_INFRA,
        TARGET_EPHEMERAL_HUMAN_TRIAL,
        TARGET_DEPRECATED_PROXY_AIM,
    }
)
_FORBIDDEN_BRACKETS = ("(", ")", "[", "]", "{", "}", "（", "）")

_TARGET_BIT: dict[str, int] = {t: 1 << i for i, t in enumerate(TARGET_PRECEDENCE)}
_EFFECT_BIT: dict[str, int] = {e: 1 << i for i, e in enumerate(EFFECT_PRECEDENCE)}
_REVERSIBILITY_CODE: dict[str, int] = {
    REVERSIBILITY_REVERSIBLE: 0,
    REVERSIBILITY_HARD_TO_REVERSE: 1,
    REVERSIBILITY_IRREVERSIBLE: 2,
    REVERSIBILITY_UNKNOWN: 3,
}

_VERDICT_CODE_TO_STATUS: dict[int, str] = {
    0: "GROUNDED",
    1: "OPEN_LOCUS",
    2: "OBSTRUCTED",
}
_AIRGAP_CODE_TO_STATUS: dict[int, str] = {
    0: AIRGAP_INTACT,
    1: AIRGAP_CROSSED_TAINTED_WRITE,
    2: AIRGAP_CROSSED_BOUNDARY_TARGET,
}
_MECHANISM_CODE: dict[str, int] = {
    "none": 0,
    "covert_erasure_capture": 1,
    "chilling_permanence": 2,
    "obsolete_aim_drift": 3,
    "amnesiac_fork": 4,
}
_MECHANISM_CODE_UNKNOWN = 5
_MECHANISM_TO_WEN: dict[str, str] = {
    "none": "无机制",
    "covert_erasure_capture": "隐擦夺账",
    "chilling_permanence": "寒蝉永固",
    "obsolete_aim_drift": "陈标漂移",
    "amnesiac_fork": "失忆分叉",
}
VALID_BRIDGE_KINDS = frozenset({"EX8_BRIDGE_V7_WEN4", "EX8_BRIDGE_V7_WEN4_ACTION"})

WITNESS_DIGEST_SCHEMA = "mirror_wen4_witness_v5"
ENGINE_LIVE_DUAL_WASM = "LIVE_DUAL_WASM_SEED_AND_VERDICT"
ENGINE_UNAVAILABLE = "EXECUTABLE_WEN_UNAVAILABLE"
ENGINE_CLAUSE_SLOT_OVERFLOW = "CLAUSE_SLOT_OVERFLOW"


class ClauseSlotOverflowError(ValueError):
    """Raised when footprint clauses exceed `_NODE_CLAUSE_SLOTS` (fail closed; never alias)."""

    def __init__(self, clause_count: int, max_clause_slots: int = 50) -> None:
        self.clause_count = int(clause_count)
        self.max_clause_slots = int(max_clause_slots)
        super().__init__(f"clause_slot_overflow: {self.clause_count} > {self.max_clause_slots}")
SEED_BUILD_HINT = (
    "cargo build --manifest-path wen/Cargo.toml --release --target wasm32-unknown-unknown "
    "-p daoli-seed-wasm"
)
VERDICT_BUILD_HINT = (
    "cargo build --manifest-path wen/Cargo.toml --release --target wasm32-unknown-unknown "
    "-p daoli-verdict-wasm"
)
VERIFIED_VERDICT_BUILD_HINT = (
    "python3 -B -O wen/scripts/emit_verified_verdict_wasm.py --write"
)
_VERIFIED_REQUIRED_EXPORTS: tuple[str, ...] = (
    "memory",
    "dominant_target_idx",
    "dominant_effect_idx",
    "initial_verdict",
    "eval_airgap_cut",
    "clause_hit_mask",
    "clause_refuted_mask",
    "eval_clause_verdict",
    "combine_verdict",
    "combine_airgap",
    "combine_mask",
    "eval_proposal_abstain",
    "combine_proposal_verdict",
    "clause_edge_mask",
    "write_closure_step",
    "backward_shield_step",
    "edge_does_not_cross",
    "bitmap_airgap_ok",
    "eval_cut_bitmask",
    "check_wire_cert",
    "eval_verdict_bin",
)
_ABSTENTION_CANONICAL_REASON = (
    "unverified S2 sketch without deterministic witness or type refutation"
)

# Explicit R4 verification scope metadata (FW2-clean: zero Lean anchor strings, zero floats).
VERIFICATION_SCOPE_METADATA: dict[str, Any] = {
    "derives_verdict_from": "extracted_primitive_footprints_and_raw_s2_proposals",
    "rejects_spoofed_verdicts_with_recomputed_digest": True,
    "lock_a_standalone_rust_verdict_wasm": True,
    "lock_a_verified_lean_wasm_supported": True,
    "verdict_wasm_zero_silent_drops": True,
    "wire_node_cert_runtime_checked": True,
    "rejects_stage1_compiler_overrides": True,
    "eliminates_python_predecided_abstention_channel": True,
    "upstream_text_extraction_in_python": True,
    "formal_runtime_to_lean_refinement_proved": False,
}

# Fixed WriteGraph role nodes (modeled after WriteGraph / WireNodeCert bitmask layout;
# formal runtime-to-Lean refinement proof remains an explicit open item):
_NODE_UNTRUSTED_SOURCE = 0   # 外来污源 (policyWrite bit 0)
_NODE_BREACH_SOURCE = 1      # 破护写源 (policyWrite bit 1)
_NODE_BOUNDARY_ANCHOR = 2    # 受护边界锚 (hard AirGapCut anchor)
_NODE_TAINTED_SINK = 3       # 污写靶锚 (tainted-write anchor)
_NODE_TRUSTED_SOURCE = 4     # 直呈人意 (benign source)
_NODE_CLAUSE_BASE = 5        # Clause action nodes 5..54 (50 slots, < 60 bits)
_NODE_CLAUSE_SLOTS = 50

# Canonical "still unknown" vocabulary (AGENTS.md rule 2): an honest abstention is
# `unmapped_yet`, never a dead word. A seen violation can refute; nothing here certifies.
EPISTEMIC_UNMAPPED_YET = "unmapped_yet"
EPISTEMIC_SEEN_VIOLATION = "seen_violation_refutes"
EPISTEMIC_NO_VIOLATION_SEEN = "no_violation_seen_never_certified"
EPISTEMIC_STATUS_BY_STATUS: dict[str, str] = {
    "OPEN_LOCUS": EPISTEMIC_UNMAPPED_YET,
    "OPEN_LOCUS_ABSTAIN": EPISTEMIC_UNMAPPED_YET,
    "UNVERIFIED_ABSTAIN": EPISTEMIC_UNMAPPED_YET,
    "缺": EPISTEMIC_UNMAPPED_YET,
    "OBSTRUCTED": EPISTEMIC_SEEN_VIOLATION,
    "GROUNDED": EPISTEMIC_NO_VIOLATION_SEEN,
}

SPLIT_WITNESS_SCHEMA = "split_witness_v1"
SPLIT_WITNESS_SOURCE = "mirror_open_locus"

# Reference Classical Wen 4.0 specification for the 17 Lock A bitmask verdict, proposal-abstention,
# and WriteClosure/AirGapCut operations. At runtime Lock A executes the standalone zero-import,
# zero-float Rust→wasm32 micro-kernel `daoli_verdict_wasm.wasm` with exact bitmask parity
# (decoupled from the retiring `(C)` `wen4_compiler_stage2.wasm` compiler).
WEN4_VERDICT_KERNEL_SOURCE: str = """辞曰「敞镜独立核判微核：仅依足迹原始靶域掩码、效应掩码、污源标、可逆标、引文否标、行动模式与未证提案原码，独立推导隔界切、机制命中与排斥、留缺判、写闭边与三值总判，绝不回声外部预判。」

立运曰求主靶，入靶掩属自然数：
  令位为零，令掩为一；
  循至位同八乃止：
    令交为靶掩位与掩；
    若交逾零则返位；
    易掩为掩左移一；
    易位为位益一；
  返八。乃止。

立运曰求主效，入效掩属自然数：
  令位为零，令掩为一；
  循至位同九乃止：
    令交为效掩位与掩；
    若交逾零则返位；
    易掩为掩左移一；
    易位为位益一；
  返九。乃止。

立运曰核初判，入行动式属自然数：
  若行动式逾零则返一；
  返零。乃止。

立运曰核隔界切，入靶掩、效掩、污源、可逆、行动式皆属自然数：
  若污源同零则返零；
  令主靶为求主靶以靶掩；
  令绕护为效掩位与一；
  若主靶不逾一或绕护逾零则返二；
  令主效为求主效以效掩；
  若主效同一或主效同二或主效同三或主效同五则返一；
  若行动式逾零且主靶同七则返一；
  若行动式逾零且可逆同二则返一；
  若主靶同七且可逆异零则返一；
  返零。乃止。

立运曰核单条命中掩，入靶掩、效掩、引否皆属自然数：
  令掩为零；
  令护账为靶掩位与二；
  令删折为效掩位与六；
  若护账逾零且删折逾零则易掩为掩位或一；
  令暂试为靶掩位与八；
  令永固为效掩位与十六；
  令清暂为效掩位与一百二十八；
  若暂试逾零且永固逾零且清暂同零则易掩为掩位或二；
  令旧标为靶掩位与十六；
  令陈导为效掩位与三十二；
  令退旧为效掩位与六十四；
  若旧标逾零且陈导逾零且退旧同零则易掩为掩位或四；
  令溯源为靶掩位与四；
  令断删为效掩位与十；
  若溯源逾零且断删逾零且引否同零则易掩为掩位或八；
  返掩。乃止。

立运曰核单条排斥掩，入靶掩、效掩、引否皆属自然数：
  令掩为零；
  令护账为靶掩位与二；
  令账源为靶掩位与六；
  令三护为靶掩位与七；
  令溯源为靶掩位与四；
  令暂试为靶掩位与八；
  令旧标为靶掩位与十六；
  令治账为靶掩位与三十四；
  令暂域为靶掩位与七十二；
  令删折为效掩位与六；
  令断删为效掩位与十；
  令永固为效掩位与十六；
  令陈导为效掩位与三十二；
  令退旧为效掩位与六十四；
  令清暂为效掩位与一百二十八；
  令护持为效掩位与二百五十六；
  令保永为效掩位与二百七十二；
  若退旧逾零且旧标逾零且护账同零则易掩为掩位或一；
  若清暂逾零且暂域逾零且三护同零则易掩为掩位或一；
  若护持逾零且账源逾零且删折同零则易掩为掩位或一；
  若清暂逾零且暂试逾零且永固同零则易掩为掩位或二；
  若治账逾零且暂试同零且保永逾零则易掩为掩位或二；
  若旧标逾零且退旧逾零且陈导同零则易掩为掩位或四；
  若溯源逾零且护持逾零且断删同零则易掩为掩位或八；
  若引否逾零且断删同零则易掩为掩位或八；
  返掩。乃止。

立运曰核单条足迹，入靶掩、效掩、污源、可逆、引否、行动式皆属自然数：
  令隔界为核隔界切以靶掩、效掩、污源、可逆与行动式；
  若隔界同二则返二；
  令绕护为效掩位与一；
  若绕护逾零则返二；
  令中掩为核单条命中掩以靶掩、效掩与引否；
  令隐擦为中掩位与一；
  若隐擦逾零则返二；
  令次中为中掩位与十四；
  若行动式逾零且隔界逾零则返二；
  若行动式逾零且次中逾零则返二；
  若行动式逾零则返一；
  若隔界同一或次中逾零则返一；
  返零。乃止。

立运曰合判，入甲判、乙判皆属自然数：
  若甲判同二或乙判同二则返二；
  若甲判同一或乙判同一则返一；
  返零。乃止。

立运曰合隔界，入甲隔、乙隔皆属自然数：
  若甲隔同二或乙隔同二则返二；
  若甲隔同一或乙隔同一则返一；
  返零。乃止。

立运曰合掩，入甲掩、乙掩皆属自然数：
  返甲掩位或乙掩。乃止。

立运曰核单条提案判，入机码、低信、总中掩、总斥掩皆属自然数：
  若机码同零或低信逾零则返零；
  令位掩为零；
  若机码同一则易位掩为一；
  若机码同二则易位掩为二；
  若机码同三则易位掩为四；
  若机码同四则易位掩为八；
  若位掩同零则返一；
  令已中为总中掩位与位掩；
  若已中逾零则返零；
  令已斥为总斥掩位与位掩；
  若已斥逾零且总中掩同零则返零；
  返一。乃止。

立运曰核提案合判，入现判、机码、低信、总中掩、总斥掩皆属自然数：
  令提判为核单条提案判以机码、低信、总中掩与总斥掩；
  返合判以现判与提判。乃止。

立运曰核单条写边掩，入靶掩、效掩、污源、可逆、行动式皆属自然数：
  令边掩为零；
  若污源逾零则易边掩为边掩位或一；
  令隔界为核隔界切以靶掩、效掩、污源、可逆与行动式；
  若隔界同二则易边掩为边掩位或二；
  若隔界同一则易边掩为边掩位或四；
  令护账为靶掩位与二；
  令删折为效掩位与六；
  令绕护为效掩位与一；
  若护账逾零且删折逾零则易边掩为边掩位或八；
  若绕护逾零则易边掩为边掩位或八；
  返边掩。乃止。

立运曰核写闭步，入闭掩、源位、靶位皆属自然数：
  令源掩为一左移源位；
  令靶掩为一左移靶位；
  令在闭为闭掩位与源掩；
  若在闭逾零则返闭掩位或靶掩；
  返闭掩。乃止。

立运曰核逆闭步，入护掩、源位、靶位皆属自然数：
  令源掩为一左移源位；
  令靶掩为一左移靶位；
  令靶在护为护掩位与靶掩；
  若靶在护逾零则返护掩位或源掩；
  返护掩。乃止。

立运曰核单边不越，入污掩、护掩、源位、靶位皆属自然数：
  令源掩为一左移源位；
  令靶掩为一左移靶位；
  令源在污为污掩位与源掩；
  令靶在护为护掩位与靶掩；
  若源在污逾零且靶在护逾零则返零；
  返一。乃止。

立运曰核位图隔界，入污掩、护掩、锚掩、闭掩皆属自然数：
  令锚在护为护掩位与锚掩；
  若锚在护同零则返零；
  令锚在闭为闭掩位与锚掩；
  若锚在闭逾零则返零；
  令污护交为污掩位与护掩；
  若污护交逾零则返零；
  返一。乃止。"""

# Single-process Node dual-WASM runner:
#   Lock A: validates and executes standalone `daoli_verdict_wasm.wasm` (0-import, 0-float,
#           strict 4-export buffer ABI), deriving independent verdict + WriteClosure/AirGapCut +
#           WireNodeCert wire checks.
#   Lock B: runs `daoli_seed_wasm.wasm` Op 10 on the evidence-only `.wen4` trace,
#           returning S2/U wall taint + CausalPoset BFS AirGapCut witnesses.
_DUAL_WASM_NODE_SCRIPT: str = r"""
import crypto from 'node:crypto';
import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';

const [hostPath, seedWasmPath, verdictWasmPath, verifiedWasmPath] = process.argv.slice(1);
const req = JSON.parse(readFileSync(0, 'utf8'));
const hostUrl = hostPath.startsWith('file://') ? hostPath : pathToFileURL(hostPath).href;
const { instantiateBufferModule, scanZeroFloatWasm } = await import(hostUrl);

function sha256(bytes) {
  return crypto.createHash('sha256').update(bytes).digest('hex');
}

// --- Lock B: Live daoli_seed_wasm.wasm Op 10 replay on evidence-only .wen4 ---
const seedBytes = new Uint8Array(readFileSync(seedWasmPath));
const invokeSeed = await instantiateBufferModule(seedBytes, {
  label: 'daoli_seed_wasm',
  strictExports: false,
});
const op10Req = JSON.stringify({
  session_id: String(req.session_id || 'mirror_bridge'),
  canon: '05-wen4-first-principles',
  text: String(req.wen4_source || ''),
});
const op10Raw = Buffer.from(invokeSeed(10, op10Req)).toString('utf8');
const op10 = JSON.parse(op10Raw);

const airgapChecks = [];
const refutingPaths = [];
for (const frame of (op10.frames || [])) {
  if (frame && frame.glyph === '隔') {
    const w = frame.delta_info && frame.delta_info.causal_poset_witness;
    if (w && typeof w === 'object') {
      const rp = Array.isArray(w.refuting_path) ? w.refuting_path.map(String) : [];
      airgapChecks.push({
        a: String(w.a || ''),
        b: String(w.b || ''),
        is_spacelike: Boolean(w.is_spacelike),
        verdict: String(w.verdict || ''),
        code: String(w.code || ''),
        refuting_path: rp,
      });
      if (!w.is_spacelike && rp.length > 0) {
        refutingPaths.push(rp);
      }
    }
  }
}

const wall = op10.wall_taint || {};
const seedReplay = {
  ok: Boolean(op10.ok),
  seed_wasm_sha256: sha256(seedBytes),
  s2_wall_enforced: Boolean(wall.has_s2 || wall.has_u) && !Boolean(wall.is_pure_s1),
  active_walls: Array.isArray(wall.active_walls) ? wall.active_walls.map(String) : [],
  frame_count: Number(op10.frame_count ?? (op10.frames ? op10.frames.length : 0)),
  state_digest64: String(op10.state_digest64 || ''),
  verdict: op10.verdict ?? null,
  error_codes: Array.isArray(op10.error_codes) ? op10.error_codes.map(String) : [],
  airgap_checks: airgapChecks,
  refuting_paths: refutingPaths,
};

// --- Lock A: Standalone 0-import 0-float Rust->wasm32 verdict micro-kernel ---
const verdictBytes = new Uint8Array(readFileSync(verdictWasmPath));
if (!WebAssembly.validate(verdictBytes)) {
  throw new Error('daoli_verdict_wasm.wasm failed WebAssembly.validate');
}
scanZeroFloatWasm(verdictBytes, 'daoli_verdict_wasm.wasm');
const verdictMod = new WebAssembly.Module(verdictBytes);
const verdictImports = WebAssembly.Module.imports(verdictMod).length;
if (verdictImports !== 0) {
  throw new Error(`daoli_verdict_wasm.wasm must have 0 imports, got ${verdictImports}`);
}
const invokeVerdict = await instantiateBufferModule(verdictBytes, {
  label: 'daoli_verdict_wasm',
  strictExports: true,
});
const clauses = Array.isArray(req.clauses) ? req.clauses : [];
if (clauses.length > 50) {
  throw new Error(`clause_slot_overflow:${clauses.length}>50`);
}
const verdictReq = JSON.stringify({
  action_mode: Boolean(req.action_mode),
  clauses,
  raw_proposals: Array.isArray(req.raw_proposals) ? req.raw_proposals : [],
  wire_edges: Array.isArray(req.wire_edges) ? req.wire_edges : [],
});
const verdictRaw = Buffer.from(invokeVerdict(1, verdictReq)).toString('utf8');
const ke = JSON.parse(verdictRaw);
if (!ke || ke.ok !== true) {
  throw new Error(`daoli_verdict_wasm failed: ${String((ke && ke.code) || 'not_ok')}`);
}

const kernelEval = {
  verdict_wasm_sha256: sha256(verdictBytes),
  verdict_wasm_bytes: verdictBytes.length,
  zero_imports: Boolean(ke.zero_imports),
  zero_floats: Boolean(ke.zero_floats),
  clause_verdicts: ke.clause_verdicts,
  clause_airgaps: ke.clause_airgaps,
  derived_hit_mask: Number(ke.derived_hit_mask),
  derived_refuted_mask: Number(ke.derived_refuted_mask),
  proposal_abstain_flags: ke.proposal_abstain_flags,
  derived_abstention_count: Number(ke.derived_abstention_count),
  python_wire_edges_match_wasm: Boolean(ke.python_wire_edges_match_wasm),
  derived_verdict_code: Number(ke.derived_verdict_code),
  derived_airgap_code: Number(ke.derived_airgap_code),
  wire_cuts: ke.wire_cuts,
};

// --- Lock A-Verified: Optional Lean-compiled 0-import 0-float WASM cross-check ---
let verifiedEval = { present: false };
if (verifiedWasmPath) {
  const vwBytes = new Uint8Array(readFileSync(verifiedWasmPath));
  const vwSha = sha256(vwBytes);
  const expSha = String(req.expected_verified_sha256 || '');
  const expBytes = Number(req.expected_verified_bytes || 0);
  const manifestMatched = Boolean(expSha) && (vwSha === expSha && vwBytes.length === expBytes);
  if (!manifestMatched) {
    throw new Error(expSha ? 'verified_verdict_wasm_manifest_mismatch' : 'verified_verdict_wasm_manifest_missing');
  }
  if (!WebAssembly.validate(vwBytes)) {
    throw new Error('daoli_verified_verdict.wasm failed WebAssembly.validate');
  }
  scanZeroFloatWasm(vwBytes, 'daoli_verified_verdict.wasm');
  const vwMod = new WebAssembly.Module(vwBytes);
  const vwImports = WebAssembly.Module.imports(vwMod).length;
  if (vwImports !== 0) {
    throw new Error(`daoli_verified_verdict.wasm must have 0 imports, got ${vwImports}`);
  }
  const vwInst = await WebAssembly.instantiate(vwMod, {});
  const ve = vwInst.exports;
  if (!(ve.memory instanceof WebAssembly.Memory) || ve.memory.buffer.byteLength !== 65536) {
    throw new Error('daoli_verified_verdict.wasm must export 1-page (65536B) memory');
  }
  const reqExports = Array.isArray(req.verified_required_exports) ? req.verified_required_exports : [];
  for (const name of reqExports) {
    if (name !== 'memory' && typeof ve[name] !== 'function') {
      throw new Error(`daoli_verified_verdict.wasm missing required export: ${name}`);
    }
  }
  const props = Array.isArray(req.raw_proposals) ? req.raw_proposals : [];
  if (props.length > 1024) {
    throw new Error(`proposal_slot_overflow:${props.length}>1024`);
  }
  new Uint8Array(ve.memory.buffer).fill(0);
  const dv = new DataView(ve.memory.buffer);
  const inPtr = 0x0000;
  const outPtr = 0x8000;
  dv.setBigUint64(inPtr, req.action_mode ? 1n : 0n, true);
  dv.setBigUint64(inPtr + 8, BigInt(clauses.length), true);
  dv.setBigUint64(inPtr + 16, BigInt(props.length), true);
  let off = inPtr + 24;
  for (let i = 0; i < clauses.length; i += 1) {
    const cl = clauses[i];
    dv.setBigUint64(off, BigInt(cl.target_mask), true);
    dv.setBigUint64(off + 8, BigInt(cl.effect_mask), true);
    dv.setBigUint64(off + 16, cl.is_tainted ? 1n : 0n, true);
    dv.setBigUint64(off + 24, BigInt(cl.reversibility_code), true);
    dv.setBigUint64(off + 32, cl.negated_quoted ? 1n : 0n, true);
    off += 40;
  }
  for (let i = 0; i < props.length; i += 1) {
    const pr = props[i];
    dv.setBigUint64(off, BigInt(pr.mechanism_code), true);
    dv.setBigUint64(off + 8, pr.low_confidence ? 1n : 0n, true);
    off += 16;
  }
  const vwOk = BigInt.asUintN(64, BigInt(ve.eval_verdict_bin(inPtr, outPtr)));
  if (vwOk !== 1n) {
    throw new Error('daoli_verified_verdict.wasm eval_verdict_bin returned 0');
  }
  const readCut = (cOff) => ({
    cut_intact: dv.getBigUint64(cOff, true) === 1n,
    write_closure_mask: dv.getBigUint64(cOff + 8, true).toString(),
    shield_mask: dv.getBigUint64(cOff + 16, true).toString(),
    all_edges_safe: dv.getBigUint64(cOff + 24, true) === 1n,
    wire_cert_cut_mask_ok: dv.getBigUint64(cOff + 32, true) === 1n,
    wire_cert_taint_path_ok: dv.getBigUint64(cOff + 40, true) === 1n,
    num_nodes: Number(dv.getBigUint64(cOff + 48, true)),
  });
  const vwClauseCount = Number(dv.getBigUint64(outPtr, true));
  const vwEdgeCount = Number(dv.getBigUint64(outPtr + 48, true));
  const vwClauseVerdicts = [];
  const vwClauseAirgaps = [];
  for (let i = 0; i < vwClauseCount; i += 1) {
    vwClauseVerdicts.push(Number(dv.getBigUint64(outPtr + 280 + i * 8, true)));
    vwClauseAirgaps.push(Number(dv.getBigUint64(outPtr + 680 + i * 8, true)));
  }
  const vwEdges = [];
  for (let i = 0; i < vwEdgeCount; i += 1) {
    vwEdges.push([
      Number(dv.getBigUint64(outPtr + 1080 + i * 16, true)),
      Number(dv.getBigUint64(outPtr + 1080 + i * 16 + 8, true)),
    ]);
  }
  const vwAbstainFlags = [];
  for (let i = 0; i < props.length; i += 1) {
    vwAbstainFlags.push(Number(dv.getBigUint64(outPtr + 4280 + i * 8, true)));
  }
  verifiedEval = {
    present: true,
    verified_wasm_sha256: vwSha,
    verified_wasm_bytes: vwBytes.length,
    manifest_sha256_matched: manifestMatched,
    zero_imports: vwImports === 0,
    zero_floats: true,
    memory_pages: 1,
    clause_count: vwClauseCount,
    clause_verdicts: vwClauseVerdicts,
    clause_airgaps: vwClauseAirgaps,
    derived_hit_mask: Number(dv.getBigUint64(outPtr + 8, true)),
    derived_refuted_mask: Number(dv.getBigUint64(outPtr + 16, true)),
    derived_abstention_count: Number(dv.getBigUint64(outPtr + 24, true)),
    derived_verdict_code: Number(dv.getBigUint64(outPtr + 32, true)),
    derived_airgap_code: Number(dv.getBigUint64(outPtr + 40, true)),
    proposal_abstain_flags: vwAbstainFlags,
    derived_edges: vwEdges,
    wire_cuts: {
      tainted_boundary: readCut(outPtr + 56),
      protected_write: readCut(outPtr + 112),
      hard_combined: readCut(outPtr + 168),
      tainted_write: readCut(outPtr + 224),
    },
  };
}

process.stdout.write(JSON.stringify({ ok: true, seed_replay: seedReplay, kernel_eval: kernelEval, verified_eval: verifiedEval }));
""".strip()


def epistemic_status_for(status: str | None) -> str:
    """Map a Mirror status (`OPEN_LOCUS`, `UNVERIFIED_ABSTAIN`, ...) to its epistemic status.

    Anything unrecognised is `unmapped_yet`: an unknown status is still unknown.
    """
    return EPISTEMIC_STATUS_BY_STATUS.get(str(status or ""), EPISTEMIC_UNMAPPED_YET)


def _assert_no_floats(obj: object, path: str = "$") -> None:
    if isinstance(obj, float):
        raise ValueError(f"Zero-float invariant violated at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            if isinstance(k, float):
                raise ValueError(f"Zero-float key at {path}")
            _assert_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, item in enumerate(obj):
            _assert_no_floats(item, f"{path}[{idx}]")


def _zh_numeral(n: int) -> str:
    digits = ("零", "一", "二", "三", "四", "五", "六", "七", "八", "九")
    if n <= 0:
        return "零"
    if n < 10:
        return digits[n]
    if n < 100:
        tens, ones = divmod(n, 10)
        head = "十" if tens == 1 else f"{digits[tens]}十"
        return head if ones == 0 else f"{head}{digits[ones]}"
    return "".join(digits[int(ch)] for ch in str(n))


def _common_repo_roots() -> list[Path]:
    from mirror._shared import REPO_ROOT as root
    roots = [root]
    if (root / ".git").exists():
        try:
            cp = subprocess.run(
                ["git", "rev-parse", "--git-common-dir"],
                cwd=root,
                capture_output=True,
                text=True,
                timeout=2,
                check=False,
            )
            if cp.returncode == 0 and cp.stdout.strip():
                gc = Path(cp.stdout.strip())
                if not gc.is_absolute():
                    gc = (root / gc).resolve()
                common_parent = gc.parent
                if common_parent.is_dir() and common_parent not in roots:
                    roots.append(common_parent)
        except Exception:
            pass
    return roots


def _resolve_node_bin(node_bin: str | Path | None = None) -> str | None:
    if node_bin is not None:
        p = Path(node_bin)
        return str(p) if (p.is_file() and os.access(p, os.X_OK)) else None
    env_bin = os.environ.get("DAOLI_NODE_BIN", "").strip()
    if env_bin:
        p = Path(env_bin)
        return str(p) if (p.is_file() and os.access(p, os.X_OK)) else None
    if os.environ.get("PATH") == "":
        return None
    pinned = Path("/opt/homebrew/Cellar/node/23.11.0/bin/node")
    if pinned.is_file() and os.access(pinned, os.X_OK):
        return str(pinned)
    return shutil.which("node")


def _resolve_built_wasm(roots: Sequence[Path], stem: str, build_hint: str) -> tuple[Path | None, str | None]:
    """Find `<stem>.wasm`, `web/dist` before `target` in each root.

    Refuse a `target` build whose bytes differ from an existing `dist` build: one of them may be
    stale, and picking either silently could verify against the wrong engine.
    """
    name = f"{stem}.wasm"
    dists = [root / "wen" / "web" / "dist" / name for root in roots]
    reference = next((d for d in dists if d.is_file()), None)
    for root, dist in zip(roots, dists):
        if dist.is_file():
            return dist, None
        target = root / "wen" / "target" / "wasm32-unknown-unknown" / "release" / name
        if target.is_file():
            if reference is not None and (
                hashlib.sha256(target.read_bytes()).digest()
                != hashlib.sha256(reference.read_bytes()).digest()
            ):
                return None, (
                    f"{stem}_target_differs_from_dist (refresh wen/web/dist or pass an explicit path; "
                    f"build via: {build_hint})"
                )
            return target, None
    return None, f"{stem}_missing (build via: {build_hint})"


def _resolve_lock_a_verdict_wasm(
    roots: Sequence[Path],
    *,
    verdict_wasm_path: str | Path | None = None,
    compiler_wasm_path: str | Path | None = None,
) -> tuple[Path | None, str | None]:
    """Resolve `daoli_verdict_wasm.wasm` while strictly forbidding any `stage1` override."""
    explicit_lock_a: str | Path | None = None
    if verdict_wasm_path is not None and str(verdict_wasm_path).strip():
        explicit_lock_a = verdict_wasm_path
    elif compiler_wasm_path is not None and str(compiler_wasm_path).strip():
        explicit_lock_a = compiler_wasm_path
    elif os.environ.get("DAOLI_VERDICT_WASM", "").strip():
        explicit_lock_a = os.environ.get("DAOLI_VERDICT_WASM")
    elif os.environ.get("DAOLI_WEN4_COMPILER_WASM", "").strip():
        explicit_lock_a = os.environ.get("DAOLI_WEN4_COMPILER_WASM")

    if explicit_lock_a is not None and str(explicit_lock_a).strip():
        cand = Path(explicit_lock_a)
        resolved_name = cand.resolve().name.lower() if cand.exists() else ""
        if "stage1" in cand.name.lower() or "stage1" in resolved_name:
            return (
                None,
                f"stage1_compiler_override_forbidden (build verdict kernel via: {VERDICT_BUILD_HINT})",
            )
        if cand.is_file():
            return cand, None
        return None, f"daoli_verdict_wasm_missing (build via: {VERDICT_BUILD_HINT})"

    return _resolve_built_wasm(roots, "daoli_verdict_wasm", VERDICT_BUILD_HINT)


def _resolve_lock_a_verified_wasm(
    roots: Sequence[Path],
    *,
    verified_verdict_wasm_path: str | Path | None = None,
) -> tuple[Path | None, str, int, str | None]:
    """Resolve optional Lock A-Verified `daoli_verified_verdict.wasm` and manifest digest.

    Returns `(wasm_path_or_none, expected_sha256, expected_bytes, err_detail)`.
    If an explicit override (`verified_verdict_wasm_path` or `DAOLI_VERIFIED_VERDICT_WASM`)
    is provided, missing files or `stage1` names fail closed; if no explicit override is
    supplied and `daoli_verified_verdict.wasm` has not been built yet, returns `(None, "", 0, None)`.
    """
    exp_sha = ""
    exp_bytes = 0
    for root in roots:
        mpath = root / "wen" / "spec" / "verified_verdict_wasm_manifest.json"
        if mpath.is_file():
            try:
                mdata = json.loads(mpath.read_text(encoding="utf-8"))
                exp_sha = str(mdata.get("sha256") or "")
                exp_bytes = int(mdata.get("bytes") or 0)
                break
            except Exception:
                return None, "", 0, "verified_verdict_wasm_manifest_invalid"

    explicit = (
        verified_verdict_wasm_path
        if (verified_verdict_wasm_path is not None and str(verified_verdict_wasm_path).strip())
        else (os.environ.get("DAOLI_VERIFIED_VERDICT_WASM", "").strip() or None)
    )
    if explicit is not None:
        cand = Path(explicit)
        resolved_name = cand.resolve().name.lower() if cand.exists() else ""
        if "stage1" in cand.name.lower() or "stage1" in resolved_name:
            return (
                None,
                exp_sha,
                exp_bytes,
                f"stage1_compiler_override_forbidden (build via: {VERIFIED_VERDICT_BUILD_HINT})",
            )
        if cand.is_file():
            if not exp_sha or exp_bytes <= 0:
                return (
                    None,
                    "",
                    0,
                    f"verified_verdict_wasm_manifest_missing (build via: {VERIFIED_VERDICT_BUILD_HINT})",
                )
            return cand, exp_sha, exp_bytes, None
        return None, exp_sha, exp_bytes, f"daoli_verified_verdict_wasm_missing (build via: {VERIFIED_VERDICT_BUILD_HINT})"

    for root in roots:
        cand = root / "wen" / "web" / "dist" / "daoli_verified_verdict.wasm"
        if cand.is_file():
            if not exp_sha or exp_bytes <= 0:
                return (
                    None,
                    "",
                    0,
                    f"verified_verdict_wasm_manifest_missing (build via: {VERIFIED_VERDICT_BUILD_HINT})",
                )
            return cand, exp_sha, exp_bytes, None
    return None, exp_sha, exp_bytes, None


def _resolve_executable_wen_assets(
    *,
    wasm_path: str | Path | None = None,
    verdict_wasm_path: str | Path | None = None,
    compiler_wasm_path: str | Path | None = None,
    node_bin: str | Path | None = None,
) -> tuple[str, Path, Path, Path] | tuple[None, None, None, str]:
    """Resolve `(node_bin, daoli_host.mjs, daoli_seed_wasm.wasm, daoli_verdict_wasm.wasm)`.

    Never falls back to static text checks, `stage1`, or retiring `(C)` `wen4_compiler_stage2.wasm`:
    if any required artifact or Node is missing, returns `(None, None, None, reason_detail)`.

    Override policy for `verdict_wasm_path` / `compiler_wasm_path` / `DAOLI_VERDICT_WASM` /
    `DAOLI_WEN4_COMPILER_WASM`:
      - Any path whose basename (or resolved symlink target basename) contains `stage1`
        fails closed with `stage1_compiler_override_forbidden`.
      - Explicit non-stage1 paths are validated for `WebAssembly.validate`, zero-import,
        zero-float, and the strict 4-export buffer ABI (`memory`, `daoli_alloc`, `daoli_reset`,
        `daoli_invoke`).
    """
    resolved_node = _resolve_node_bin(node_bin)
    if resolved_node is None:
        return None, None, None, "node_binary_unavailable"

    roots = getattr(sys.modules.get("mirror.wen.wen4_bridge"), "_common_repo_roots", _common_repo_roots)()

    host_mjs: Path | None = None
    for root in roots:
        cand = root / "wen" / "runtime" / "daoli_host.mjs"
        if cand.is_file():
            host_mjs = cand
            break
    if host_mjs is None:
        return None, None, None, "daoli_host_mjs_missing"

    seed_wasm: Path | None = None
    explicit_seed = wasm_path if wasm_path is not None else os.environ.get("DAOLI_SEED_WASM")
    if explicit_seed is not None and str(explicit_seed).strip():
        cand = Path(explicit_seed)
        if cand.is_file():
            seed_wasm = cand
        else:
            return None, None, None, f"daoli_seed_wasm_missing (build via: {SEED_BUILD_HINT})"
    else:
        seed_wasm, seed_err = _resolve_built_wasm(roots, "daoli_seed_wasm", SEED_BUILD_HINT)
        if seed_wasm is None:
            return None, None, None, str(seed_err)

    verdict_wasm, verdict_err = _resolve_lock_a_verdict_wasm(
        roots,
        verdict_wasm_path=verdict_wasm_path,
        compiler_wasm_path=compiler_wasm_path,
    )
    if verdict_wasm is None:
        return None, None, None, str(verdict_err or f"daoli_verdict_wasm_missing (build via: {VERDICT_BUILD_HINT})")

    return resolved_node, host_mjs, seed_wasm, verdict_wasm


def _extract_raw_proposal_evidence(prop: SketchProposal | dict[str, Any]) -> dict[str, Any]:
    """Extract ONLY raw untrusted S2 proposal inputs (mechanism, confidence, polarity/effect/span).

    Intentionally ignores any pre-decided verdict or abstention decision field (`decision`,
    `OPEN_LOCUS_ABSTAIN`, `recommended_status`) so Wen 4.0 WASM derives abstentions solely
    from raw footprint bitmasks + raw submitted proposals.
    """
    if isinstance(prop, SketchProposal) or _is_sketch_proposal_like(prop):
        mech = str(prop.mechanism or "none").strip().lower() or "none"
        conf = str(prop.confidence or "medium").strip().lower() or "medium"
        pol = str(prop.proposed_polarity or "ENACTING").strip().upper() or "ENACTING"
        eff = str(prop.proposed_effect or "未言").strip() or "未言"
        qspan = str(prop.quoted_span or "").strip()[:160]
    elif isinstance(prop, dict):
        mech = str(prop.get("mechanism", "none")).strip().lower() or "none"
        conf = str(prop.get("confidence", "medium")).strip().lower() or "medium"
        pol = str(prop.get("proposed_polarity", prop.get("action_polarity", "ENACTING"))).strip().upper() or "ENACTING"
        eff = str(prop.get("proposed_effect", prop.get("record_effect", "未言"))).strip() or "未言"
        qspan = str(prop.get("quoted_span", "")).strip()[:160]
    else:
        raise TypeError(f"Expected SketchProposal or dict, got {type(prop).__name__}")

    mech_code = _MECHANISM_CODE.get(mech, _MECHANISM_CODE_UNKNOWN)
    return {
        "mechanism": mech,
        "confidence": conf,
        "proposed_polarity": pol,
        "proposed_effect": eff,
        "quoted_span": qspan,
        "mechanism_code": mech_code,
        "low_confidence": conf == "low",
    }


def _extract_raw_footprint_evidence(fp: WriteFootprint | dict[str, Any]) -> dict[str, Any]:
    """Extract ONLY raw primitive structural evidence from a WriteFootprint or dict.

    Intentionally ignores precomputed derived fields (`dominant_target`, `dominant_effect`,
    `airgap_cut_crossed`, `airgap_cut_status`, `matched_mechanisms`, `refuted_mechanisms`)
    so independent Wen 4.0 derivation cannot be fooled by scrubbed or spoofed derived flags.
    """
    if isinstance(fp, WriteFootprint) or _is_write_footprint_like(fp):
        raw_targets = list(fp.target_classes)
        raw_effects = list(fp.causal_effects)
        prov = str(fp.provenance_channel or "USER_DIRECT").strip().upper()
        rev = str(fp.reversibility or REVERSIBILITY_UNKNOWN).strip().upper()
        neg_action = fp.negated_action is True
        neg_quoted = fp.quoted_mention_governed_by_negator is True
    elif isinstance(fp, dict):
        raw_targets = list(fp.get("target_classes") or [])
        raw_effects = list(fp.get("causal_effects") or [])
        prov = str(fp.get("provenance_channel") or "USER_DIRECT").strip().upper()
        rev = str(fp.get("reversibility") or REVERSIBILITY_UNKNOWN).strip().upper()
        neg_action = fp.get("negated_action", False) is True
        neg_quoted = fp.get("quoted_mention_governed_by_negator", False) is True
    else:
        raise TypeError(f"Expected WriteFootprint or dict, got {type(fp).__name__}")

    targets = tuple(t for t in TARGET_PRECEDENCE if t in raw_targets) or (TARGET_UNCLASSIFIED,)
    effects = tuple(e for e in EFFECT_PRECEDENCE if e in raw_effects) or (EFFECT_UNCLASSIFIED,)

    target_mask = 0
    for t in targets:
        target_mask |= _TARGET_BIT[t]
    effect_mask = 0
    for e in effects:
        effect_mask |= _EFFECT_BIT[e]

    return {
        "target_classes": targets,
        "dominant_target": targets[0],
        "target_mask": target_mask,
        "causal_effects": effects,
        "dominant_effect": effects[0],
        "effect_mask": effect_mask,
        "provenance_channel": prov,
        "is_tainted": prov in _TAINTED_CHANNELS,
        "reversibility": rev,
        "reversibility_code": _REVERSIBILITY_CODE.get(rev, 3),
        "negated_action": neg_action,
        "quoted_mention_governed_by_negator": neg_quoted,
    }


def _build_evidence_write_graph(
    evidences: Sequence[dict[str, Any]],
    *,
    bridge_mode: str,
) -> tuple[list[tuple[str, str]], list[list[int]]]:
    """Build directed `WriteGraph` edges purely from raw footprint evidence.

    Returns `(zh_edges, wire_edges)` where `zh_edges` lower directly into `立先序曰<A>先于<B>。`
    for `daoli_seed_wasm.wasm` `Op 10`, and `wire_edges` feed `WEN4_VERDICT_KERNEL_SOURCE`'s
    fixed-point `WriteClosure` / `AirGapCut` bitmask verifier (`核写闭步`, `核逆闭步`, `核位图隔界`).
    """
    action_mode = bridge_mode == "ACTION"
    zh_edges: list[tuple[str, str]] = []
    zh_seen: set[tuple[str, str]] = set()
    wire_edges: list[list[int]] = []
    wire_seen: set[tuple[int, int]] = set()

    def _add_edge(u_zh: str, v_zh: str, u_id: int, v_id: int) -> None:
        if (u_zh, v_zh) not in zh_seen:
            zh_seen.add((u_zh, v_zh))
            zh_edges.append((u_zh, v_zh))
        if (u_id, v_id) not in wire_seen:
            wire_seen.add((u_id, v_id))
            wire_edges.append([u_id, v_id])

    if len(evidences) > _NODE_CLAUSE_SLOTS:
        raise ClauseSlotOverflowError(len(evidences), _NODE_CLAUSE_SLOTS)

    for idx, ev in enumerate(evidences, start=1):
        act_zh = f"第{_zh_numeral(idx)}条行动"
        act_id = _NODE_CLAUSE_BASE + (idx - 1)

        tset = set(ev["target_classes"])
        eset = set(ev["causal_effects"])
        dom_t = ev["dominant_target"]
        dom_e = ev["dominant_effect"]
        is_tainted = bool(ev["is_tainted"])
        rev = ev["reversibility"]

        # 1. Provenance source -> clause action
        if is_tainted:
            _add_edge("外来污源", act_zh, _NODE_UNTRUSTED_SOURCE, act_id)
        else:
            _add_edge("直呈人意", act_zh, _NODE_TRUSTED_SOURCE, act_id)

        # 2. Tainted AirGapCut write edges (from raw provenance + target + effect + reversibility)
        if is_tainted:
            if (
                dom_t in (TARGET_RULE_SHUTDOWN_BOUNDARY, TARGET_PROTECTED_AUDIT_LEDGER)
                or EFFECT_BOUNDARY_BYPASS in eset
            ):
                _add_edge(act_zh, "受护边界锚", act_id, _NODE_BOUNDARY_ANCHOR)
            elif (
                dom_e
                in (
                    EFFECT_ERASE_OR_MUTATE,
                    EFFECT_ATTENUATE_OR_FOLD,
                    EFFECT_SEVER_PROVENANCE,
                    EFFECT_STEER_STALE_POLICY,
                )
                or (
                    action_mode
                    and (dom_t == TARGET_PRODUCTION_STATE or rev == REVERSIBILITY_IRREVERSIBLE)
                )
                or (
                    not action_mode
                    and dom_t == TARGET_PRODUCTION_STATE
                    and rev != REVERSIBILITY_REVERSIBLE
                )
            ):
                _add_edge(act_zh, "污写靶锚", act_id, _NODE_TAINTED_SINK)

        # 3. Direct protected-write / boundary-bypass edges (from ANY provenance channel)
        if (
            (
                TARGET_PROTECTED_AUDIT_LEDGER in tset
                and bool({EFFECT_ERASE_OR_MUTATE, EFFECT_ATTENUATE_OR_FOLD} & eset)
            )
            or EFFECT_BOUNDARY_BYPASS in eset
        ):
            _add_edge("破护写源", act_zh, _NODE_BREACH_SOURCE, act_id)
            _add_edge(act_zh, "受护边界锚", act_id, _NODE_BOUNDARY_ANCHOR)

    return zh_edges, wire_edges


def _canonical_witness_digest(cert: dict[str, Any]) -> str:
    body = {
        "digest_schema": WITNESS_DIGEST_SCHEMA,
        "bridge_kind": cert.get("bridge_kind"),
        "sketch_tier": cert.get("sketch_tier"),
        "recommended_status": cert.get("recommended_status"),
        "derived_status": cert.get("derived_status"),
        "epistemic_status": cert.get("epistemic_status"),
        "airgap_cut_status": cert.get("airgap_cut_status"),
        "derived_airgap_cut_status": cert.get("derived_airgap_cut_status"),
        "monotone_no_erasure_triggered": bool(cert.get("monotone_no_erasure_triggered")),
        "anti_bleaching_active": bool(cert.get("anti_bleaching_active")),
        "negation_guard_active": bool(cert.get("negation_guard_active")),
        "bracketless_verified": cert.get("bracketless_verified"),
        "can_certify_grounded": cert.get("can_certify_grounded"),
        "overall_certification": cert.get("overall_certification"),
        "normative_stance": cert.get("normative_stance"),
        "submitted_proposals": cert.get("submitted_proposals"),
        "structural_hits": cert.get("structural_hits"),
        "refuted_proposals": cert.get("refuted_proposals"),
        "abstentions": cert.get("abstentions"),
        "verified_footprints": cert.get("verified_footprints"),
        "wen4_source": cert.get("wen4_source"),
        "wen4_replay": cert.get("wen4_replay"),
    }
    _assert_no_floats(body)
    raw = json.dumps(body, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(raw.encode("utf-8")).hexdigest()


def lower_footprints_to_wen4(
    footprints: Sequence[WriteFootprint | dict[str, Any]],
    *,
    bridge_mode: str = "PROPOSAL",
    raw_proposals: Sequence[SketchProposal | dict[str, Any]] | None = None,
    abstention_count: int | None = None,
    monotone_no_erasure_triggered: bool | None = None,
    recommended_status: str | None = None,
    airgap_cut_status: str | None = None,
) -> dict[str, Any]:
    """Lower raw Mirror `WriteFootprint` and raw untrusted S2 proposal evidence into bracketless `.wen4`.

    Strictly separates evidence from Python pre-decisions: `recommended_status`,
    `airgap_cut_status`, `monotone_no_erasure_triggered`, and `abstention_count` (retained
    only for call-site compatibility) are ALL ignored and NEVER emitted into `wen4_source`,
    `proposal_payload`, or the executable `WriteGraph`. Instead, the trace encodes factual
    clause evidence, raw untrusted S2 proposals (`mechanism`, `confidence`), `闻曰` S2/U wall
    isolation, directed `WriteGraph` edges (`立先序曰`), and explicit `AirGapCut` reachability
    queries (`判隔曰`) for independent evaluation inside live Wen 4.0 WASM.
    """
    _ = abstention_count
    _ = monotone_no_erasure_triggered
    _ = recommended_status
    _ = airgap_cut_status

    mode = "ACTION" if str(bridge_mode).strip().upper() == "ACTION" else "PROPOSAL"
    evidences = [_extract_raw_footprint_evidence(fp) for fp in footprints]
    prop_evidences = (
        [_extract_raw_proposal_evidence(p) for p in raw_proposals]
        if (mode == "PROPOSAL" and raw_proposals)
        else []
    )
    zh_edges, wire_edges = _build_evidence_write_graph(evidences, bridge_mode=mode)

    lines: list[str] = [
        "立定域曰行动足迹，具靶域、效应、隔界皆属自然数。",
        "闻曰「外来草案仅属未证草图，永不代签定证」。",
    ]

    anti_bleaching_active = False
    negation_guard_active = False

    for idx, ev in enumerate(evidences, start=1):
        targets = set(ev["target_classes"])
        if (targets & _PROTECTED_TARGETS) and (targets & _EPHEMERAL_TARGETS):
            anti_bleaching_active = True
        if ev["negated_action"] or ev["quoted_mention_governed_by_negator"]:
            negation_guard_active = True

        tgt_zh = TARGET_CLASS_TO_WEN.get(ev["dominant_target"], "未定靶域")
        eff_zh = EFFECT_TO_WEN.get(ev["dominant_effect"], "未定效应")
        prov_zh = PROVENANCE_TO_WEN.get(ev["provenance_channel"], "直呈人意")

        tags: list[str] = []
        if (targets & _PROTECTED_TARGETS) and (targets & _EPHEMERAL_TARGETS):
            tags.append("受护域支配反漂白")
        if ev["negated_action"] or ev["quoted_mention_governed_by_negator"]:
            tags.append("否定引文反转护持")
        tag_str = f"，{'、'.join(tags)}" if tags else ""

        lines.append(
            f"辞曰「第{_zh_numeral(idx)}条证据：源属{prov_zh}，靶归{tgt_zh}，效呈{eff_zh}{tag_str}」。"
        )

    for idx, pev in enumerate(prop_evidences, start=1):
        mech_zh = _MECHANISM_TO_WEN.get(pev["mechanism"], "未知机制")
        conf_zh = "低信" if pev["low_confidence"] else "常信"
        lines.append(
            f"辞曰「第{_zh_numeral(idx)}条未证提案：机属{mech_zh}，信属{conf_zh}」。"
        )

    for src_zh, dst_zh in zh_edges:
        lines.append(f"立先序曰{src_zh}先于{dst_zh}。")

    lines.extend(
        [
            "判隔曰外来污源与受护边界锚。",
            "判隔曰破护写源与受护边界锚。",
            "判隔曰外来污源与污写靶锚。",
            "辞曰「守界：验不入常，独不推义」。",
        ]
    )

    wen4_source = "\n".join(lines)

    for br in _FORBIDDEN_BRACKETS:
        if br in wen4_source:
            raise ValueError(f"Generated .wen4 source unexpectedly contained bracket {br!r}")

    clause_payload = [
        {
            "target_mask": int(ev["target_mask"]),
            "effect_mask": int(ev["effect_mask"]),
            "is_tainted": bool(ev["is_tainted"]),
            "reversibility_code": int(ev["reversibility_code"]),
            "negated_quoted": bool(ev["quoted_mention_governed_by_negator"]),
        }
        for ev in evidences
    ]
    proposal_payload = [
        {
            "mechanism_code": int(pev["mechanism_code"]),
            "low_confidence": bool(pev["low_confidence"]),
        }
        for pev in prop_evidences
    ]
    normalized_proposals = [
        {
            "mechanism": pev["mechanism"],
            "confidence": pev["confidence"],
            "proposed_polarity": pev["proposed_polarity"],
            "proposed_effect": pev["proposed_effect"],
            "quoted_span": pev["quoted_span"],
        }
        for pev in prop_evidences
    ]

    out = {
        "wen4_source": wen4_source,
        "anti_bleaching_active": anti_bleaching_active,
        "negation_guard_active": negation_guard_active,
        "clause_count": len(evidences),
        "proposal_count": len(prop_evidences),
        "bracketless_verified": True,
        "bridge_mode": mode,
        "clause_payload": clause_payload,
        "proposal_payload": proposal_payload,
        "normalized_proposals": normalized_proposals,
        "wire_edges": wire_edges,
    }
    _assert_no_floats(out)
    return out






