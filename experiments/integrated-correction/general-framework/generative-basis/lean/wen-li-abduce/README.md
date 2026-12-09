# `WenLiAbduce` (`文理反推`) — Executable 0-Axiom Classical-Chinese Compositional Abducer

`WenLiAbduce` (Row `WENLI3`) is an `Init`-only, `0`-axiom Lean 4.30.0-rc2 package providing an executable Classical-Chinese compositional abducer, cross-clause `NoErasure` discharge with provenance, dynamic `StepRetired` (`退`) + `Footprint` cascade, and 4-wall mode splitting (`理 S1 / 验 S2 / 愿 S3 ∅_dyn / 读 U`) with canonical `wenli-abduce-v1` JSON output (`lean --run`) and machine-checked theorems directly over `abduceText`.

## Modules

1. **[`WenLiAbduce/Syntax.lean`](WenLiAbduce/Syntax.lean)** — `Mode` (`li level | yan | yuan | du`), `Verdict` (`ding | lue | que | tui | botConflict | botFalse`), `ClauseRel`, `AtomKind` (including `anonCarrier` yielding typed `?体_<w>` instead of `?ctx`, `atomicIdiom`, `unmappedYet`, `polysemyFork`), `AbducedDebt`, `DischargedWitness`, `RetiredStep`, `MetaFork`, `ModeSplit`, `WorkingSituation`, and deterministic `renderWorkingSituationJson` (`wenli-abduce-v1`).
2. **[`WenLiAbduce/Abduce.lean`](WenLiAbduce/Abduce.lean)** — `norm0Chars` (1-to-1 Trad->Simp never mutating `如`), clause segmentation, atomic idiom protection, unbypassable `S3` / `U` / `FW1` / Rule-2 `如` / bare `当` polysemy scans, compositional patterns `(a)` same-carrier bipolar split (`P1 观与盲`), `(b)` depletion + temporal step (`P2 存与耗`), `(c)` conditional/sequential refinement (`则/乃/故/而后`), `(d)` scoped negation (`不/非/无/莫`), `(e)` cross-clause `NoErasure` discharge & `退` step retirement, and `(f)` typed `?体_<w>` fallback.
3. **[`WenLiAbduce/Theorems.lean`](WenLiAbduce/Theorems.lean)** — 20 `0`-axiom machine-checked theorems directly over `abduceText` / `abduceWithContext` (`fw2_s3_never_seals`, `fw2_u_isolated_never_seals`, `fw1_finite_never_certifies_eternal`, `rule2_ru_always_preserved`, `discharge_preserves_information`, `bipolar_split_triggers_fiber_split`, `negated_clause_blocks_positive_seal`, `idiom_preserved_atomic`, plus 12 concrete `rfl`/`decide` witnesses).
4. **[`WenLiAbduce/Main.lean`](WenLiAbduce/Main.lean)** — `lean --run` CLI reading stdin, `--text`/`--context`, or `--batch <jsonl>` and emitting `wenli-abduce-v1` JSON.
5. **[`WenLiAbduce.lean`](WenLiAbduce.lean)** — Root aggregator module.

## Verification

```bash
# Fast hash check (EXACT_LEAN=0)
python3 -B -O check_wen_li_abduce.py --check-only

# Full -j 1 Lean 4.30.0-rc2 build + #print axioms == [] audit + 27-case golden batch
python3 -B -O check_wen_li_abduce.py

# 12/12 negative tamper controls (100% must fail compilation/audit)
python3 -B -O test_wen_li_abduce_tampers.py
```

## Honest Boundaries (`验 ⊭` · `独 ⊭` · Rule 2)

- Finite abduction and bounded `golden_20_cases.json` / `blind_eval` checks never certify eternal physical safety on external systems (`NEVER_CERTIFIED_BY_FINITE_LOGS`).
- Pure `S1` dynamics never entails normative `S3` obligations (`独 ⊭`).
- Unregistered Classical-Chinese entities stay typed (`?体_<w>`), and `如` remains quarantined as `unmapped_yet` (`依然未知`).
