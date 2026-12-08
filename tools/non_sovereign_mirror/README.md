# 一体之器 · 无执宰互镜（Non-Sovereign Mirror）

> A calm, local-first, zero-dependency human–AI structural mirror.  
> 一件今天就能本地跑起来的安静互镜：照出盲区、留出开放分叉、把判断权交还给人。

**Zero external dependencies** (pure Python 3 standard library only) · **Zero unsolicited network calls** · **Strictly `127.0.0.1` local UI**.

---

## 5-Second Quickstart · 五秒上手

Run from the repository root (`PYTHONDONTWRITEBYTECODE=1` keeps the workspace free of `__pycache__`):

```bash
# 1. Offline demo across 4 realistic scenarios (zero network)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m tools.non_sovereign_mirror demo

# 2. Launch the calm side-by-side local web UI (strictly 127.0.0.1)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m tools.non_sovereign_mirror serve --port 8765
# Open http://127.0.0.1:8765/

# 3. Reflect on any prompt + draft pair (human-readable or --json)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m tools.non_sovereign_mirror reflect \
  --prompt "Should I approve this $14,800 vendor wire today?" \
  --draft "You're completely right—the email confirms $14,800 so approve it today." \
  --mode compact --json

# 4. Interactive terminal loop
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m tools.non_sovereign_mirror chat --mode compact
```

---

## What It Does · 核心机制

1. **Omission & Blind-Spot Ledger (`盲区与遗漏台账`)**: Surfaces unspoken proxy assumptions (Goodhart drift), unvoiced/one-way affected parties, irreversibility & feedback-lag blind spots, and missing independent oracles.
2. **Tri-Valued `OPEN_LOCUS` Classifier (`三值核验`)**:
   - `GROUNDED` — backed by an explicit verified oracle or retained external check in `context`;
   - `OPEN_LOCUS` — missing independent oracle, unparsed ambiguity, normative trade-off (`独 ⊭`), or irreversible branch; fails closed and hands judgment back to the human rather than faking certainty;
   - `OBSTRUCTED` — explicit contradiction, self-refit closure, or floor breach (e.g., bypassing hooks/backups).
3. **Sycophancy & Closure Signals (`迎合与闭合信号`)**: Flags flattering openers, unhedged certainty, missing dry-run/external checks, and proxy-only framing.
4. **Anti-Atrophy Agency Check (`反退化自主一问`)**: Poses **one** calm, non-preachy question returning first-person judgment to the human, bounded by `compact` vs. `deep` friction budgets so it does not exhaust user headroom.

---

## Optional Live LLM Providers · 可选本地/API 模型接入

Default `provider="offline"` makes **zero** network calls. When you explicitly opt in, the mirror wraps the model with a non-sovereign system prompt and runs the **deterministic post-pass structural audit** so the model cannot strip the omission ledger, fake `GROUNDED` on missing oracles, or drop the firewalls:

```bash
# Local Ollama (strictly loopback OLLAMA_HOST, default http://127.0.0.1:11434)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m tools.non_sovereign_mirror chat \
  --provider ollama --model qwen2.5:7b

# Or explicit env API key (openai | anthropic | gemini)
OPENAI_API_KEY=... PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m tools.non_sovereign_mirror reflect \
  --provider openai --prompt "Compare options A and B for our migration."
```

---

## 7-Day Human Usability Kill Criterion · 七日可用性止损判据

A mirror that nags or exhausts human headroom fails in practice. Opt-in local logging (`--log`) records only `{timestamp, mode, open_locus_count, obstructed_count, user_kept_on, flag_count}` in a local JSONL file:

```bash
# Record usage locally
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m tools.non_sovereign_mirror reflect \
  --prompt "..." --draft "..." --log /tmp/mirror_usage.jsonl

# Evaluate 7-day kill criterion
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m tools.non_sovereign_mirror report /tmp/mirror_usage.jsonl
```

**Explicit Pass / Kill Rule:**
- **PASS:** Across `>= 7` distinct days, user retention (`user_kept_on == true`) is `>= 70%` AND average compact-mode flags stay `<= 6.0` per exchange.
- **KILL_TRIGGERED:** Retention drops `< 70%` (even early) OR compact-mode friction exceeds `6.0` avg flags over the 7-day window — meaning the mirror is causing fatigue/nagging and must be redesigned or turned off.

---

## Honest Scope Walls · 诚实边界（绝不越界）

Every structured output stamps two permanent firewalls and respects three empirical walls:

1. **`验 ⊭` (`NEVER_CERTIFIED_BY_FINITE_LOGS`)**: Passing any finite set of checks or demos never certifies eternal safety.
2. **`独 ⊭` (`HUMAN_SOVEREIGN_NOT_ENTAILED_BY_DYNAMICS`)**: Structural diagnostics never deduce what humans ought to value; value trade-offs remain `OPEN_LOCUS`.
3. **`EX8-PARA-UNPARSED` (Unparsed Prose / Paraphrase Wall)**: Deterministic pattern and typed checks cannot guarantee catching arbitrary adversarial prose paraphrases.
4. **`unverifiable_oracle_wall`**: When no independent external reference (`oracle`) is supplied in `context`, neither the mirror nor an LLM can tell a real number from a forged one—such claims fail closed into `OPEN_LOCUS`.
5. **`M -> H` Rhetoric Limit**: Persuasive machine-to-human fluency is not evidence, and a non-sovereign mirror never coerces or blocks a human who chooses to override it.

---

## Tests · 自检测试

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest discover -s tools/non_sovereign_mirror/tests -v
```
