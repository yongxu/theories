# Row `FM2`: Coordinated `/swarm` Full-Map Closure (`2026-12-06 18:45 +07:00`)

## Ren's Verbatim Directive

> /swarm 好的，与其他 session 一起共同推进，和谐地把它做完，要有 situational awareness。

## Situational-Awareness & Harmonious Boundaries (`EXACT_LEAN=0`)

At launch (`ccc49e0d28`), `cfp7-phase2` holds the machine's sole `-j 1` Lean build (`swap 17.46 GiB / 18.00 GiB`), `HC-TRAIN-68` (`SS1-PHASE2`) holds the `HC1` queue head (`SWARM-WT-BATCH3A` waiting), and `UFOLD1`/`UFOLD2`/`PRC10`/`CCE1`/`KRW4`/`CS3`/`BGK2`/`HA4` hold their declared tracks.

To push the remaining full-map gaps to closure **without any conflict or Lean contention**:
1. Queue completed **`FM1`** (`refs/salvage/fm1-fullmap-20261206` @ `361cf75ee3`) as `state: waiting` cleanly behind `HC-TRAIN-68`.
2. Spawn a lean, `EXACT_LEAN=0`, 100%-disjoint `/swarm` (**`Row FM2`**, `order: 221`) across three parallel additive tracks + independent verification:
   - `records-parity`: additive Schema-2 JSON records under `theories/becoming/results/records/` for genuinely unrecorded active non-shell periphery modules (no edits to existing records or `HC1`-rendered `.md` indexes).
   - `tests-ledger`: additive `experiments/*/TESTS_ENTRY.json` staging across completed non-sibling empirical labs missing from `tests.json` (excluding `FM1` and sibling-owned labs; zero edits to `tests.json` or frozen lab files).
   - `open-dynamics`: additive Phase-1 (`EXACT_LEAN=0`) formalization + pre-registered SHA-256 stdlib Python `-B -O` boundary lab for `FM1`'s top `unproved-dynamics` mechanisms (`InstitutionalDynamics.ExitVsVoiceFeedback` for Hirschman exit-vs-voice, `InstitutionalDynamics.GenerationalRateRace` for Ibn Khaldun / Hong Liangji rate races, `experiments/institutional-dynamics-lab/`), with zero edits to `lakefile.toml` or global manifests.
   - `verifier`: independent read-only audit of all three author branches (`0` `lake`/`lean` invocations, `0` `/Users/` paths, `0` `stores.py` flags).
