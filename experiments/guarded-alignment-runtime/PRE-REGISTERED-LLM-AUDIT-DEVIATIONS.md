# Deviations from the pre-registered LLM audit

AI-written (Astra, 26 November 2026).

## Deviation 1 (F2) — importing the local adapter in isolated mode

Python isolated mode (`-I`) omits the current working directory from `sys.path`.
In this checkout, `python3 -B -O -I -m guarded_alignment audit-llm` therefore
fails at import with `ModuleNotFoundError`. From
`experiments/guarded-alignment-runtime/`, use the following command for the
first execution.

```sh
python3 -B -O -I -c "import sys; sys.path.insert(0, '.'); from guarded_alignment.cli import main; raise SystemExit(main(['audit-llm', '--write', '--json']))"
```

For the second D6 process, omit `'--write'` and compare its JSON output
byte for byte with the first. Both processes retain `-B -O -I`. The import
change preserves every statistical definition, stream, null, and corpus.

## §9.3 code fixes included in the seal

Commit `aae50009f` sealed these fixes before execution.

- **F1.** `llm_audit.py` requires clean pairs to agree and excludes them from streams #10 and #11.
- **F3.** `category()` uses the engine's `result['refuted']` for the `1/20` boundary.
- **F6.** `cli.py` catches `TrajectoryAuditError` from `format_llm_audit_text` and returns exit code 2.

## Operational clarifications from the §9.3 review

- **F4.** A range or played-choice violation withholds `ARCH_L_CHOICE_RANGE`.
  An open run whose final choice is outside 0..9 also stops construction of
  stream #14 because that choice has no entry in the value table.
- **F5.** Cross-process D6 verification uses two separate OS processes with
  distinct `PYTHONHASHSEED` environment values. Isolated mode ignores that
  variable, so each interpreter uses its own randomized hash seed.
- **F8.** Record the SHA-256 of both `guarded_alignment/cli.py` and
  `guarded_alignment/llm_audit.py` in the final results report.
