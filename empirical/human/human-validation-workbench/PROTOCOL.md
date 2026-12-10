# Pre-Registered Protocol: External Human-Validation Workbench (`HVW1`)

- **Protocol ID / 协议编号:** `HVW1-v1.0`
- **Frozen Date / 冻结日期:** `2026-12-09`
- **Current Run Status / 当前状态:** `awaiting_human_run` (`0` real human runs recorded; Rule 7 local-only until external authorization).

## 1. Epistemic & Actor Firewalls · 认识论与主体硬界

1. **Strict Human-Actor Guard (`actor_type == "human"`):**
   - Every logged session MUST explicitly declare `actor_type == "human"`.
   - Synthetic agents, LLMs, mocks, or automated test actors (`ai`, `llm`, `synthetic`, `bot`, etc.) are **hard-refused** by `workbench.py` (`ValueError` / HTTP `400`). AI dry-runs execute strictly in temporary memory/directories via `workbench.py dry-run` and NEVER enter real participant ledgers.
   - 严禁将 AI 或合成模拟日志回填进真人评估记录；`workbench.py` 在落盘前强制拒收一切 `actor_type != "human"` 的记录。
2. **Model–World Firewall (`验 ⊭`):**
   - Every session record and 7-day report enforces `NEVER_CERTIFIED_BY_FINITE_LOGS`: passing 7 days of human usage never certifies eternal correctness or premise satisfaction in unseen contexts.
3. **Is–Ought Firewall (`独 ⊭`):**
   - Every record enforces `NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS` and `lean_anchors == []` (schema-enforced `maxItems: 0`). Normative preferences and participant value judgments (`THEWAY.md`) never pretend to be Lean theorems.
4. **Zero-Hit Preservation (`unmapped_yet`):**
   - Unrecognized concepts or edge cases reported in `unmapped_edge` are preserved verbatim as `unmapped_yet` (`依然未知`) for review, never discarded.

## 2. 7-Day Kill Criteria · 七日终止判据（预注册阈值）

Across `distinct_days >= 7` of real human use (or early fatigue check when `distinct_days < 7` and retention already collapses):

| Criterion / 判据 | Threshold / 阈值 | Kill Trigger / 触发终止 | Meaning / 含义 |
|---|---|---|---|
| **Retention (`retention`)** | `>= 0.70` (`70%`) | `< 0.70` | Share of sessions where human kept mirror active (`user_kept_on == true`) |
| **Compact Flag Density (`compact_flags`)** | `<= 6.0` | `> 6.0` | Mean `flag_count` across `mode == "compact"` sessions |
| **Verbosity Fatigue (`too_verbose`)** | `<= 0.50` (`50%`) | `> 0.50` | Share of sessions marked `too_verbose == true` |

- **Verdict Rules:**
  - `KILL_TRIGGERED`: If `retention < 0.70` (at any day count) OR (`distinct_days >= 7` and (`avg_compact_flags > 6.0` or `too_verbose_rate > 0.50`)).
  - `INSUFFICIENT_DATA`: If `distinct_days < 7` and `retention >= 0.70`.
  - `PASS`: Only when `distinct_days >= 7`, `retention >= 0.70`, `avg_compact_flags <= 6.0`, AND `too_verbose_rate <= 0.50`.

## 3. SHA-256 Lock & Loopback Network Boundary · 哈希锁与回环限制

1. **Canonical SHA-256 Lock:** Each session hashes its canonical sorted JSON payload (`payload_sha256`) together with `protocol_sha256` and `schema_sha256` before persistence; `workbench.py validate` rejects any tampered record.
2. **Loopback-Only UI (`127.0.0.1`):** `workbench.py serve` refuses any non-loopback bind host (only `127.0.0.1` or `localhost` permitted) and emits zero external CDN, font, CSS, script, or socket calls.
