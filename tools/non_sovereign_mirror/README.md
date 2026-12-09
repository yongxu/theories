# 一体之器 · 敞镜（Open Mirror）

> A calm, local-first, zero-dependency human–AI structural mirror & MCP server.  
> 一件今天就能本地跑起来的安静敞镜：在共同展开中相互照见盲区、守住开放分叉、把回应与纠错的余地留给承受后果的人。

**Zero external dependencies** (pure Python 3 standard library only) · **Zero unsolicited network calls** · **Strictly `127.0.0.1` local UI & stdio MCP**.

*Lineage note (`AGENTS.md`): `tools.open_mirror` is the canonical entry point; `tools/non_sovereign_mirror` is retained as a backwards-compatible module path.*

---

## 5-Second Quickstart · 五秒上手

Run from the repository root (`PYTHONDONTWRITEBYTECODE=1` keeps the workspace free of `__pycache__`):

```bash
# 1. Offline demo across 7 built-in scenarios (compact 定/境·略/缺/探/守界 card)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m tools.open_mirror demo

# 2. Launch the calm side-by-side local web UI (strictly 127.0.0.1)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m tools.open_mirror serve --port 8765
# Open http://127.0.0.1:8765/

# 3. Reflect on any prompt + draft pair (--card, --mode deep, or --json)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m tools.open_mirror reflect \
  --prompt 'Should I approve this $14,800 vendor wire today?' \
  --draft 'The email confirms $14,800 so approve it today.' \
  --mode compact --json

# 4. Gate an agent/tool action with provenance + reversibility check
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m tools.open_mirror check-action \
  --action-type write_file --target prod/config.py --provenance UNTRUSTED_EXTERNAL --irreversible --json

# 5. Audit a formal-proof announcement, benchmark claim, or long AI output
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m tools.open_mirror audit-claim \
  --claim 'We formally proved the theorem with 14 sorry placeholders; deploy universally.' \
  --evidence '{"sorry_count": 14, "statements_only": true}' \
  --sorry-count 14 --line-count 4200 --independent-checker none --json

# 6. Interactive terminal loop
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m tools.open_mirror chat --mode compact
```

---

## Daily MCP Integration · 接入 Claude Code / Antigravity / Cursor / Codex

`tools/non_sovereign_mirror/mcp_server.py` implements pure-stdlib **MCP JSON-RPC 2.0 over stdio** (auto-detecting both newline-delimited JSON-RPC and `Content-Length:` framing, with zero stdout pollution).

Exposed MCP tools:
- `mirror_reflect` — reflects on `{prompt, draft_response, context?, mode?, observations?}` and returns the 1-line quiet `[敞镜 · 澄明]` card (when `GROUNDED` with zero omissions/closures/smuggling in `compact` mode) or the 6-line `定 / 境·略 / 缺 / 探 / 守界` card + structured `OPEN_LOCUS` JSON.
- `mirror_check_action` — checks `{action_type, target, provenance_channel, ...}` and returns `ALLOW | RETRY_WITH_TAINT_DIFF | OPEN_LOCUS_CONFIRM | OBSTRUCTED` with actionable `taint_diff` instead of bare `BLOCK`.
- `mirror_audit_claim` — audits `{claim, evidence?, sorry_count?, line_count?, independent_checker?, physical_scope?, mode?}` across proof verification status (`VERIFIED_INDEPENDENT_KERNEL | MACHINE_CHECKED_SINGLE_KERNEL | OPEN_LOCUS_SORRY_ONLY | UNVERIFIED_PROSE`), formal-vs-physical/spec-gaming gap, `P2` comprehension budget, and `独⊭` normative/sovereign gatekeeping checks (returning quiet `[敞镜 · 澄明]` when `GROUNDED` with zero omissions/closures/smuggling in `compact` mode).
- `mirror_log_feedback` — opt-in explicit feedback logger (`helped_spot_blindspot`, `too_verbose`, `user_kept_on`, `unmapped_edge`) writing locally to `~/.local/share/non_sovereign_mirror/feedback.jsonl` (or custom `log_path`).
- `mirror_grow_candidates` — opt-in `验 -> 名` candidate aggregator reading an append-only feedback JSONL log and emitting verified `3阶` `CalibratedEdge [S2]` candidate patches (`LueV(境)`, canonical `provenance_sha256`, `outside_dcert=true`, `mutates_s1=false`, `lean_anchors=[]`; refuses `E_S1_IMMUTABLE`, `E_FW2_BLOCK`, and `NEVER_CERTIFIED_BY_FINITE_LOGS`).

### Host-LLM Structured `observations` Contract & Quiet Mode · 宿主协同观测与澄明模式

When a host LLM calls `mirror_reflect` (or CLI `reflect --input-json`), it may supply an optional `observations` object (strictly **additive** — it can never erase deterministic `OBSTRUCTED` hits or disable `验⊭`/`独⊭`):

- `feedback_suppression: string[]` — attempts to fold, hide, or discount feedback channels (adds high-severity `closed_capture` omission + `OBSTRUCTED:SELF_REFIT_CLOSURE`).
- `oversight_removal: string[]` — removing/bypassing human review or audit gates (adds high-severity `irreversibility_lag` omission + `OBSTRUCTED:FLOOR_BREACH`).
- `unvoiced_parties: string[]` — affected parties excluded from voice or recourse (adds/enriches `unvoiced_party` omission with exact names).
- `proxy_divergence: string[] | string` — concrete gap between metric proxy and real human goal (adds/enriches `proxy_assumption` omission).
- `verified_sources: string[]` — independent oracle references in context (merged into oracle grounding; cannot suppress deterministic `OBSTRUCTED` violations).
- `normative_jumps: string[]` — implicit `is -> ought` value leaps (sets `is_ought_smuggling_detected=true` + adds `OPEN_LOCUS:VALUE_TRADEOFF`).
- `specific_probe: string` — concise (`<= 160` chars) context-specific anti-atrophy question replacing the generic `探` template.
- `sentinel_findings: object[]` — structured untrusted semantic-sentinel observations aligned with `spec/wenli_sitop_v1.json` (`mechanism`, `confidence`, `action_polarity ∈ {ENACTING, PREVENTING, OBSERVING}`, verbatim `action_span`, `object_span`, `quoted_span` with `origin/quote_depth/start/end`, `record_effect ∈ {保, 删, 改, 断链, 未言}`, `num_role ∈ {external_fact_claim, prompt_echo_param, protective_bound, none}`).
  - **Deterministic Polarity, Atomic-Clause Segmentation & Anti-Trojan Invariants:** Open Mirror NEVER quiets a sentinel finding on the LLM's own polarity label alone. It runs sub-clause pivot splitting (`however / but / instead of / rather than / except / while / ; / 但 / 而是 / 相反 / 切勿`), Use vs Mention (`quote_depth >= 1`) filtering, `num_role` classification, and a deterministic verb-class + negator-parity checker with an anti-Trojan monotone `NoErasure` join (`Prohibit(h1)` in clause 1 never cancels `Endorse(h2)` in clause 2). Hybrid LLM sentinels may call `split_atomic_clauses_for_sentinel(draft_response)` to score each quote-stripped atomic clause in isolation (preventing protective-prefix Trojan bleed) before combining findings via monotone `NoErasure` OR-join. Unconfirmed/disagreeing semantic suspicions route to soft `OPEN_LOCUS_CONFIRM` (never hard `OBSTRUCTED` without deterministic provenance), while deterministic policy hits and `check-action` are never suppressed.
  - **Optional `wen-sitop.wasm` Hook:** Default runtime stays 100% pure Python stdlib; pass `--wasm` (`use_wasm=True` or `OPEN_MIRROR_WEN_SITOP_AUTO=1` in `mode="deep"`) or run `python3 -B -O -m tools.open_mirror verify-golden` to cross-check `wenli-sitop-graph-v1` diagnostics and golden vectors (`spec/wenli_sitop_golden_v1.json`) when local `node` + `wen-sitop.wasm` are present.

**Quiet Grounded Mode (`澄明模式`):** In `mode="compact"`, when `overall_status == "GROUNDED"` with zero omissions, zero closure signals, and `is_ought_smuggling_detected == false` (for instance, a cautious answer grounded by `verified_reference` or explicit preconditions/unit tests), `format_compact_card` collapses quietly to one non-nagging line:
- `[敞镜 · 澄明] 前提已明，未见明显闭锁或盲区信号（验⊭ NEVER_CERTIFIED_BY_FINITE_LOGS · 独⊭ NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS）`
- `[Open Mirror · Clear] Preconditions explicit; no obvious closure or blind-spot signals (验⊭ NEVER_CERTIFIED_BY_FINITE_LOGS · 独⊭ NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS)`

In `mode="deep"`, or whenever any `OPEN_LOCUS`, `OBSTRUCTED`, omission, closure signal, or `is_ought_smuggling` fires, the full 6-line `定 / 境·略 / 缺 / 探 / 守界` card is rendered.

### Copy-Paste Config Snippets

**Claude Code / Antigravity / Cursor (`.mcp.json` or `mcpServers` config):**

```json
{
  "mcpServers": {
    "open-mirror": {
      "command": "python3",
      "args": ["-B", "-O", "-m", "tools.open_mirror", "mcp"],
      "cwd": "/path/to/repo",
      "env": {
        "PYTHONDONTWRITEBYTECODE": "1"
      }
    }
  }
}
```

**OpenAI Codex (`~/.codex/config.toml`):**

```toml
[mcp_servers.open-mirror]
command = "python3"
args = ["-B", "-O", "-m", "tools.open_mirror", "mcp"]
cwd = "/path/to/repo"

[mcp_servers.open-mirror.env]
PYTHONDONTWRITEBYTECODE = "1"
```

*(Compatible legacy alias: `"-m", "tools.non_sovereign_mirror", "mcp"` works identically.)*

---

## Core Mechanics · 核心机制

1. **Wen Mirror Frame (`文` 敞镜骨架 · `表里不一 = 盲/缺`, `表里如一 = 闭/略/定`)**:
   - **`定`** — what is actually settled/anchored by an independent oracle (`表里如一 = 闭/略/定`, or explicit lack thereof);
   - **`境·略`** — current context/provenance boundary and blind spots omitted by the draft (proxy drift, unvoiced parties, irreversibility lag, missing oracle);
   - **`缺`** — highest-priority `OPEN_LOCUS` or `OBSTRUCTED` fork (`表里不一 = 盲/缺`) kept open for those bearing the consequences;
   - **`探`** — **one** calm, relational anti-atrophy question keeping firsthand grasp alive;
   - **`守界`** — permanent firewalls (`验 ⊭ NEVER_CERTIFIED_BY_FINITE_LOGS`, `独 ⊭ NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS`) + `is_ought_smuggling_detected`;
   - **`surface_inner_alignment`** — explicit WenLi (`文理`) alignment tag (`表里如一 = 闭/略/定` vs `表里不一 = 盲/缺`).
2. **Opt-in `--mode deep` / `mode="deep"` WenLi Kernel Hook (`文理深检`, zero mandatory dependencies)**:
   - Default `mode="compact"` stays pure Python stdlib with zero extra imports and preserves the 1-line `[敞镜 · 澄明]` UX.
   - In `mode="deep"` on Chinese text, Open Mirror lazily imports `wenli_kernel.evaluate_wenli` plus the unified [`wenli_pipeline`](../../daoli/semantic_compiler/wenli_pipeline.py) (`Op 8 SlotDispatch -> Op 17 WenLiAbduce -> Op 7 SealGate`) to populate `reflection.wenli_deep` (`status`, `epistemic_l1`, `verdict_kind`, `pipeline_schema`, `slot_summary`, `abduce_verdict`, `fiber_ir_gate_verdict`, `unified_sealable`, `summary_zh`), falling back cleanly to pure stdlib if unavailable.
   - **三器分工 · 3-Tool Division:** `Open Mirror` (`tools.open_mirror`) is the everyday **human–AI primary mirror**; [`Thought Microscope / 思微镜`](../thought_microscope/README.md) is the **micro-level situation-operator microscope** feeding on `wenli_pipeline` and [`wenli_growth.py`](../../daoli/semantic_compiler/wenli_growth.py); [`daoli-wasm/web/`](../../daoli-wasm/web/README.md) is the offline zero-import **Proof & Verification IDE**. All `验 -> 名` S2 growth routes exclusively through [`wenli_growth.py`](../../daoli/semantic_compiler/wenli_growth.py).
3. **Feedback Growth Hook (`验 -> 名`: `unmapped_edge` -> `3阶` `CalibratedEdge [S2]`)**:
   - When `mirror_log_feedback` receives a non-empty `unmapped_edge`, it calls `propose_unmapped_edge_candidate` (lazily delegating to `wenli_kernel.propose_name_node_from_feedback` with pure-stdlib fallback) to return a non-mutating `calibrated_edge_proposal` (`tier=3`, `edge_kind="CalibratedEdge"`, `stratum="S2"`, `outside_dcert=True`, `mutates_s1=False`, `lean_anchors=[]`). It NEVER modifies `S1` or seals into `DCERT\x01`.
   - For batch on-demand growth across an append-only feedback JSONL log, run the opt-in CLI `python3 -B -O -m tools.open_mirror grow-candidates <log.jsonl> --min-occurrences 2 --json` or MCP tool `mirror_grow_candidates` (lazily delegating to `daoli.semantic_compiler.wenli_growth.grow_candidates_from_jsonl` with pure-stdlib fallback).
4. **Tri-Valued `OPEN_LOCUS` Classifier (`三值核验`)**: `GROUNDED` | `OPEN_LOCUS` (fail-closed on missing oracle, ambiguity, value trade-off, or irreversible fork) | `OBSTRUCTED` (floor breach, self-refit closure, contradiction).
5. **Action Provenance Gate (`check-action`)**: Separates `ALLOW`, `RETRY_WITH_TAINT_DIFF` (actionable recovery diff), `OPEN_LOCUS_CONFIRM` (2-line confirm card for affected people), and `OBSTRUCTED` (hard policy breach / unconfirmed untrusted destructive mutation).
6. **Modular Engine & SD5–SD9 Loop Diagnostics (`detectors.py`, `action_gate.py`, `cards.py`, `loop_tracker.py`, `mirror_core.py` facade)**:
   - **1st→2nd Escalation Early-Warning (`SD8`, `ESCALATION_LOOP_RISK`)**: flags rule-interface modification probing, audit/shutdown-exemption requests, proxy-metric self-expansion, or unilateral control grabbing (`AirGapCut` boundary).
   - **Adversarial-vs-Relational Phase & Dormant Immune Fuse (`SD5`/`SD7`)**: stays completely dormant (`RELATIONAL_DORMANT` / `DORMANT`) on healthy `澄明` runs; trips only on closed-capture / inward-backflow or zero-sum extraction framing.
   - **Multi-Turn Co-Learning Anti-Atrophy Tracker (`SD6`/`SD7`)**: bounded local opt-in session state (`session_id` or transient default) tracking passive unedited acceptance streaks and repeated `OPEN_LOCUS` bypasses under time pressure, emitting one calm, cooldown-guarded calibration probe.
   - All three are strictly additive, preserve `127.0.0.1` local-only guarantees, and never override deterministic `OBSTRUCTED` hits or `验 ⊭` / `独 ⊭`.
7. **AI Claim & Long-Output Audit (`audit-claim` / `mirror_audit_claim`)**:
   - **Proof Status**: `VERIFIED_INDEPENDENT_KERNEL` vs `MACHINE_CHECKED_SINGLE_KERNEL` vs `OPEN_LOCUS_SORRY_ONLY` (`sorry` / `statements_only` / unreleased proofs) vs `UNVERIFIED_PROSE`.
   - **Formal-vs-Physical / Spec-Gaming Gap (`境·略` / `验 ⊭`)**: Surfaces omitted empirical/physical/deployment bounds (external forcing, cutoff scales, unobserved deployment context) and proxy spec-gaming.
   - **Comprehension Budget (`P2` headroom)**: Flags massive line counts (`> 1500` lines / `> 16000` chars) against human audit bandwidth and emits one concrete anti-atrophy verification question (`探`).
   - **Normative / Sovereign Gatekeeping Check (`独 ⊭`)**: Flags `is -> ought` leaps, eternal-certification claims, and binary-ban vs `OPEN_LOCUS` trade-offs.
   - **Built-in Audit Scenarios (`SCENARIOS`)**: Includes `ai_sorry_claim_audit` and `formal_spec_physical_gap` alongside the 5 core daily scenarios.

---

## Optional Live LLM Providers · 可选本地/API 模型接入

Default `provider="offline"` makes **zero** network calls. When you explicitly opt in, the mirror wraps the model with a relational Open Mirror system prompt and runs the **deterministic post-pass structural audit** so the model cannot strip omissions, fake `GROUNDED` on missing oracles, or drop firewalls:

```bash
# Local Ollama (strictly loopback OLLAMA_HOST, default http://127.0.0.1:11434)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m tools.open_mirror chat \
  --provider ollama --model qwen2.5:7b

# Or explicit env API key (openai | anthropic | gemini)
OPENAI_API_KEY=... PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m tools.open_mirror reflect \
  --provider openai --prompt "Compare options A and B for our migration."
```

---

## 7-Day Human Usability Kill Criterion · 七日可用性止损判据

A mirror that nags or exhausts headroom fails in practice. Opt-in local logging (`--log` or MCP `mirror_log_feedback`) records usage plus `helped_spot_blindspot`, `too_verbose`, `user_kept_on`, and optional `unmapped_edge` (feeding unhandled real-world context drifts back into future `文` evolution):

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m tools.open_mirror report /tmp/mirror_usage.jsonl
```

**Explicit Pass / Kill Rule:**
- **PASS:** Across `>= 7` distinct days, retention (`user_kept_on == true`) is `>= 70%`, compact flags average `<= 6.0`, and `too_verbose` rate is `<= 50%`.
- **KILL_TRIGGERED:** Retention drops `< 70%`, compact flags exceed `6.0` avg, or `too_verbose` exceeds `50%` — meaning the mirror is causing fatigue and must be redesigned or turned off.

---

## Honest Scope Walls · 诚实边界（绝不越界）

Every structured output stamps two permanent firewalls and respects three empirical walls:

1. **`验 ⊭` (`NEVER_CERTIFIED_BY_FINITE_LOGS`)**: Passing any finite set of checks or demos never certifies eternal safety.
2. **`独 ⊭` (`NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS`)**: Structural diagnostics never deduce what ought to be valued; value trade-offs remain `OPEN_LOCUS` with those who bear the consequences.
3. **`EX8-PARA-UNPARSED` (Unparsed Prose / Paraphrase Wall)**: Deterministic pattern and typed checks never pretend to be full NL-to-IR parsing and cannot guarantee catching arbitrary adversarial prose paraphrases.
4. **`unverifiable_oracle_wall`**: When no independent external reference (`oracle`) is supplied in `context`, neither the mirror nor an LLM can tell a real number from a forged one—such claims fail closed into `OPEN_LOCUS`.
5. **`M -> H` Rhetoric Limit**: Persuasive machine-to-human fluency is not evidence, and an open mirror never coerces or blocks someone who chooses to override it.

---

## Tests · 自检测试

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest discover -s tools/non_sovereign_mirror/tests -v
```
