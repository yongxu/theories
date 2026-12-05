# Ren: Open Relational Verb Semantics Correction (`PRC8 v2`, 6 December 2026)

6 December 2026, 02:23–02:26 WIB. Ren's verbatim Chinese messages in Antigravity Desktop chat in `/Users/ren/theories` (side-branch `1f2931d9-d5a3-4ac2-90da-1167cb54a060` promoted to standalone session `4d71e334-e6ac-4432-9563-1a1f17976d84`), kept verbatim with his punctuation preserved; AI context separated.

## Verbatim messages from Ren

### Message 1 (`2026-12-06T02:23:17+07:00`)

*(Quoting: `以及「指 / 拿 / 抓」三轴具身动词底座`)*

> 我说这三个只是举个例子，这种词很多呀。为什么它们就变成了三轴巨神底座？那其他的呢？各种的呢？我觉得你的模型可能还是有问题，你再看一下。

### Message 2 (`2026-12-06T02:26:22+07:00`)

> 对的对的，我非常同意这个纠偏，请你自己直接去跟主对话去沟通下去改。我已经单独把你拿出来变成了一个 session。如果有什么你需要跟他去合作的和需要去做的，你也可以做。

## AI context (not Ren's words)

- AI-written context note (6 December 2026, Row `PRC8` `v2` architectural correction):
  - Following completion of `PRC8 v1` (`dad7fa1a0a` in `.claude/worktrees/prc8-chinese-semantic-compiler`), Ren questioned why three illustrative examples (`抓 / 拿 / 指`) had been elevated into a fixed three-axis verb basis (`VerbAxis` in `daoli/semantic_compiler/embodied_verbs.py`), excluding vast classes of verbs (`推/拉/切/拼/借/还/给/夺/说/问/答/藏/骗/等/停/溢/成/毁`, etc.).
  - Direct code inspection of `dad7fa1a0a` confirmed three structural defects:
    1. **`embodied_verbs.py` (`VerbAxis` overfitting + moral bias):** Locked verbs into three fixed buckets (`INDEX_NON_INTRUSIVE`, `BOUNDARY_HANDLE`, `FREEDOM_COUPLING`) with narrow fields (`freedom_delta`, `handle_effect`, `inflow_effect`) and baked moral/alignment bias into verb entries (e.g., `抓` hardcoded with `revocable_default=False`).
    2. **`situation.py` (alignment-hardcoded `WorldState`):** Hardcoded 12 alignment-specific fields (`reserve`, `floor`, `inflow`, `freedom_deg`, `bottom_healthy`, `external_channels_open`, `self_replay_only`, etc.) instead of a domain-agnostic open relational state.
    3. **`evaluator.py` (surface-keyword matching):** Reconstructed text via `_collect_text` and dispatched on Chinese surface keywords (`"可撤"`, `"愈枯"`, `"以小概全"`, etc.) rather than pure compositional evaluation over AST and relational state.
  - **Target `PRC8 v2` architecture:** Replace fixed world fields and 3-axis verb buckets with an **open typed relational state `(E, A, R, V, T)`** (`RelationalState(entities, attrs, edges, views, transitions)`), represent any verb as an **open compositional graph transformation schema `VerbSchema(roles, preconditions, effects: tuple[GraphOp, ...])`** (allowing new verbs to be defined in lexicon or Chinese `X者，Y也` definitions without touching compiler core), and implement a **zero-keyword-cheat compositional evaluator** validated across at least 5 distinct domains (Physical/Spatial, Topology/Mereology, Social/Economic Obligation, Epistemic/Deception, and AI Alignment/Goodhart).
  - Promoted session `4d71e334-e6ac-4432-9563-1a1f17976d84` coordinates directly with main `PRC8` session `9eea79dd-3009-4484-9a6c-afdc7b1ab9e0` (respecting single-writer discipline on `.claude/worktrees/prc8-chinese-semantic-compiler` and `_process/board/rows/PRC8.md`, zero edits to frozen `daoli-kernel`, non-Lean worktree per `CC2`, strictly local per `AGENTS.md` Rule 7).
