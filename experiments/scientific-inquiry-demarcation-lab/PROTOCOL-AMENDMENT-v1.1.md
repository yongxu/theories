# Protocol Amendment v1.1 — Authorized Blind Rater Transport Substitution (Pre-Scoring)

- **Lab:** `experiments/scientific-inquiry-demarcation-lab/`
- **Date:** `2026-12-08`
- **Frozen Pre-Registration Anchor:** `FREEZE-SPEC.json` SHA-256 `305887e25a39924fb5bc52c92004e16adb680e73bdeccc8281270a174137343b` (17 files locked prior to any rater invocation).

## 1. Verbatim CLI Blocker Record

When `run_blind_eval.py` invoked the two local CLIs specified in `PROTOCOL.md` §2.4 after the cryptographic freeze, both failed on authentication/quota before producing any evaluation:

1. **Claude Code CLI (`claude -p --model opus --effort high --permission-mode plan --no-session-persistence`):**
   - Exit code: `1`
   - Verbatim output: `Not logged in · Please run /login`
2. **Codex CLI (`cx -m astra -e high --fresh`):**
   - Exit code: `1`
   - Verbatim error: `error: You’ve hit your usage limit. Visit https://chatgpt.com/settings/usage to purchase more credits or try again at Dec 11th, 2026 8:20 AM.`

Per `PROTOCOL.md` §2.4 and `AGENTS.md` Rule 2, execution halted immediately without fabricating outputs or substituting unapproved models.

## 2. Authorized Transport Amendment

On `2026-12-08` (swarm board `#11`), Ren authorized replacing the blocked local CLI transport with two fresh, cold-start, mutually blind Swarm worker agents:

- **Rater 1 (`rater-opus`):** model `claude-opus-5-5-high` (output archived in `runs/claude_opus_5_5_high_blind.json`)
- **Rater 2 (`rater-neon`):** model `gemini-4-neon-high` (output archived in `runs/gemini_4_neon_high_blind.json`)

## 3. Freeze & Blinding Invariance

- **Zero post-hoc changes to frozen spec:** `PROTOCOL.md`, `rubric.json`, `sealed_labels.json`, `cases/D01.json..D13.json`, `score_demarcation.py`, and `FREEZE-SPEC.json` remain **100% byte-identical** to SHA-256 `305887e25a39924fb5bc52c92004e16adb680e73bdeccc8281270a174137343b`. All pre-registered `H1`–`H5` thresholds and Rule 2 defeat criteria are unchanged.
- **Cold-start blinding:** Both `rater-opus` and `rater-neon` were instructed via board briefs `#9` and `#10` to read **only** `rubric.json` and `cases/D01.json..D13.json`, forbidden from reading earlier board posts (`#1..#8`), `PROTOCOL.md`, `sealed_labels.json`, `score_demarcation.py`, `FREEZE-SPEC.json`, or any other repository file, and forbidden from running `git`, `ls`, or `find`. Each wrote its JSON evaluation independently without posting verdicts to the shared board.
