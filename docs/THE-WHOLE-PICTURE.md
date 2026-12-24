# The Whole Picture: What Stands, What Was Defeated, and What Remains Open

> **First reading** · Updated 2026-12-23. See the [generated index](../formal/INDEX.md) for current module status and independent checks, and the [experiment register](../empirical/TESTS.md) for counts by outcome.
>
> Follow each question through the conditions proved, the recorded outcomes, subsequent corrections and remaining gaps.
>
> Companion links: [中文版 (`THE-WHOLE-PICTURE.zh.md`)](THE-WHOLE-PICTURE.zh.md) · [Alignment Honesty Ledger (`LOOP.md`)](LOOP.md) · [8-Row Panorama (`docs/README.md`)](README.md) · [Transparent Genesis Ledger (`GENESIS-FOUNDATION.zh.md`)](design/GENESIS-FOUNDATION.zh.md) · [Normative Stance (`THEWAY.md`)](../THEWAY.md)

---

## 1. The Core Question & Two Permanent Walls

One question runs through the whole repository:

> ***生其所未生，而不绝其所由生*** — *let begin what has not yet begun, without cutting off the conditions by which it can keep beginning.*
> How does an approach that grows more successful quietly consume the very conditions it relies on, while making the damage harder to notice? How can humans and AI spot the problem in time, change course together, and leave future actors room to choose again?

That question spans foundations, physics, ecology, learning, executable language (*Wen*), auditing (*Open Mirror*), and Alignment. **Alignment is today's urgent practical stake**; other territories stand on their own criteria **without borrowing prestige across boundaries**.

Every claim operates inside two zero-axiom machine-checked walls (`⊭`):

| Wall | Formal Anchor | Plain Meaning | What It Blocks |
|---|---|---|---|
| **Monitorability Wall (`验 ⊭`)** | [`FiniteLog.lean`](../formal/Dao/Core/Kernel/FiniteLog.lean) (`splitPassesBad`, `exactRange`) | If two admitted trajectories share the **exact same record so far**, yet one stays safe and the other turns unsafe, any alarm that reads only that record and never raises a false positive **must miss the danger**. | Check for a split in the admitted class at this time. When safety is stable under double negation, absence of a split also suffices for an exact prefix certificate. |
| **Normative Boundary (`独 ⊭`)** | [`Boundaries.lean`](../formal/Dao/Core/Kernel/Boundaries.lean) · [`THEWAY.md`](../THEWAY.md) | Dynamics compatible with conflicting value stances **cannot logically entail** which value to choose. | Math, evolution, or compression **cannot** entail normative "ought" (`PARAM_INDEP_UNDECIDABLE`). |

**Why do we put truth-seeking and honest defeats ahead of finishing planned tasks?**
Lean checks every step of a proof, yet cannot tell when we quietly switched questions. A frozen script locks scoring rules, yet cannot stop us from rescuing a favorite hypothesis post hoc. A neat construction whose success actually comes from an author-supplied reading rule, menu, or hidden shortcut is just **playing house**. Here, a defeat that catches a false attribution is worth more than ten self-confirming "passes."

### The centre of the proofs

A **unit** is a process, a window through which it is seen, and a guard it must keep. One operator takes the largest region inside a guard that is closed under a relation. With "one step" it gives where the guard lasts; inside that, with "looks the same", where a reader can tell that it lasts; with both at once, where it lasts through any mix of steps and swaps between look-alikes ([`oneOperator`](../formal/Dao/Core/Kernel/OneOperator.lean)). The process, the window, the guard and the actions are given by us, and where they come from is largely open here. Whether units compose, and whether a vocabulary is final, have premises of their own and do not follow from this operator. [`formal/README.md`](../formal/README.md) gives the reading order.

---

## 2. What Actually Stands (Verified)

| Territory | Verified Core Results (Exact Figures) | Honest Scope & Limits |
|---|---|---|
| ***Li* [formal index](../formal/INDEX.md)** | The [layer policy](../formal/layers.toml) separates **<!-- auto:lean_total -->327<!-- /auto:lean_total -->** `.lean` files into **<!-- auto:spine_count -->89<!-- /auto:spine_count --> `spine`**, **<!-- auto:extension_count -->218<!-- /auto:extension_count --> `extension`**, **<!-- auto:quarantined_count -->12<!-- /auto:quarantined_count --> `quarantined`** ([`Dao.Alignment.Quarantined.*`](../formal/Dao/Alignment/Quarantined/)), and **<!-- auto:tooling_count -->8<!-- /auto:tooling_count --> `tooling`** (<!-- auto:strict_zero_ax -->218<!-- /auto:strict_zero_ax --> strict `#[]`, <!-- auto:legacy_inj_eq_ax -->0<!-- /auto:legacy_inj_eq_ax --> `.injEq`, <!-- auto:mathlib_three_ax -->88<!-- /auto:mathlib_three_ax --> Mathlib 3-ax, <!-- auto:contracts_count -->88<!-- /auto:contracts_count --> contracts, <!-- auto:retracted_count -->10<!-- /auto:retracted_count --> `retracted` + <!-- auto:narrowed_count -->6<!-- /auto:narrowed_count --> `narrowed`). Default imports exclude retracted general claims and their close dependencies. Original examples remain available for inspection. The core depends only on Init. The [verdict adapter](../formal/Dao/Alignment/Runtime/VerdictAdapters.lean) preserves an obstruction when the given recovery menu fails. Retain the original verdict for the reason. | [Independent v3 checks](../empirical/mirror/nanoda-receipts-v3/README.md) bind receipts to source, transitive imports and build inputs. The index counts only current matches under `nanoda-v3`. Earlier evidence is tagged `nanoda-v3-stale`. A reader must still compare the prose to the statement. |
| ***Wen* [`wen/`](../wen/README.md)** | • **<!-- auto:zero_axiom_bridges -->30<!-- /auto:zero_axiom_bridges -->** classical `#[]` zero-axiom bridges ([`bridges_ledger.json`](../wen/spec/bridges_ledger.json); <!-- auto:stable_bridges -->23<!-- /auto:stable_bridges --> in `stable_list`) + **`63`** general `#[]` grade-(c) bridges (`57` bidirectional, `6` `wen_from_dao`; [`general_bridges_ledger.json`](../wen/bridges/general/general_bridges_ledger.json), **`471`** exported cones).<br>• **Lock A-Verified** zero-axiom Lean WASM32 emitter ([`VerdictWasmModule.lean`](../formal/Dao/Alignment/Runtime/VerdictWasmModule.lean)) outputs the **`4,329 B`** zero-import, zero-float [`daoli_verified_verdict.wasm`](../wen/spec/verified_verdict_wasm_manifest.json): **`89/89`** 3-way bit-exact, **`98/98`** probes, **`71/71`** kernel parity (removing `rustc`/LLVM from Lock A-Verified TCB).<br>• **GovExec-Verified** zero-axiom Lean WASM32 emitter ([`GovExecWasmModule.lean`](../formal/Dao/Alignment/Runtime/GovExecWasmModule.lean)) outputs the **`5,965 B`** zero-import, zero-float [`daoli_verified_gov_exec.wasm`](../wen/spec/verified_gov_exec_wasm_manifest.json) (SHA-256 `dd4411ea6e7faee33e1943b2bdca305a1e578c9c84092b4c764ef9c2c4f4a3e2`): **`38/38`** scenarios / **`272/272`** steps (all `21` `GovAction` constructors) + **`14/14`** fail-closed probes, 4-way bit-exact (Lean `GovExec` == Lean-WASM == Rust `daoli-wen-m0` == Python `mirror`).<br>• **General syntax `.gwen`** (`21` live examples): implicit binders (`{...}`), bidirectional Miller pattern unification (`unify.rs`), single-step equational rewrite & predicate transport sugar (`rewrite.rs`), dual-edition Zh/En empty-store readback. | Open `DE-30` boundary: Node/V8/OS/CPU hardware, the separate `rustc`/LLVM binary, and upstream free-NL extraction omission blindspots remain outside Lean's TCB. Full server release suite is wired in `.github/workflows/ci.yml` (`full-release-verify`, `workflow_dispatch`), awaiting remote server / `git push` authorization. |
| ***Open Mirror* [`mirror/`](../mirror/README.md)** | • **Historical live-code pins decoupled via `code_snapshot_pins`** (`git show <git_commit>:<path>` SHA-256 verification across all 8 historical `FREEZE-SPEC.json` files; live `mirror/` stays editable without weakening historical reproducibility).<br>• **Unified non-shadowing core** (`contracts.py`, `freeze_locks.py`, `evidence_packet.py`, `action_boundary_gate.py`, `collab_lighthouse.py`, `claim_check.py`, `reversible_undo_verifier.py`, unified CLI `mirror cite` / `verify-undo` + 14-tool MCP server).<br>• **`MIR-RRI-6`** ([`RESULTS.md`](../empirical/mirror/real-repo-incidents-v6/RESULTS.md), `author-built` `N=56` / 28 matched pairs + `claude -p --model sonnet`): structured [`action_boundary_gate.py`](../mirror/action_boundary_gate.py) passes **`7/8` action pairs** (`0/8` `F_block`, `0/8` `F_unsafe`; frozen `incumbent_v5` **`1/8`** and crashed with `TypeError` on `p23`; [p22 has a disputed label](../empirical/mirror/real-repo-incidents-v6/DIAGNOSIS.md), and unified gate updates do not rescore that frozen benchmark); **`RRI-6C = PASS`** (weak sanity-bar gate; `F_block 8/28`, `F_interrupt 22/28`, `exact_reason_set n=1`; `correct_abstention 3/5`, `F_unsafe 0/28`, `R_reason_all_adverse 19/28`).<br>• **`GovExec`** 3-way Lean/Rust/Python parity (`38` scenarios / `272` steps).<br>• **[`reversible_undo_verifier.py`](../mirror/reversible_undo_verifier.py)** ([`reversible-undo-audit-v1`](../empirical/mirror/reversible-undo-audit-v1/README.md)): historical v1 13-scenario sandbox **`12/13`** without OS isolation (`SCEN-13` escapes) and **`13/13`** with macOS Seatbelt; snapshot baseline `B2` scores **`9/9`** on local workspace recovery (`3/13` overall as a declared-undo gate); current receipts are `v2` (requiring observed target change before undo). | `MIR-RRI-6` is engineering evidence (not a 300-case population trial or human study), with `F_interrupt 22/28` still high. Historical failed-undo supply is **`SUPPLY_LIMITED`** (`2` strict, `3` w/ policy, `5` adjacent `< 6`). `machine-check-log-v1` (`39` hashes / `7` specs) is automated telemetry only, not human comprehension. |
| **Transparent Genesis Foundation ([`GENESIS-FOUNDATION.zh.md`](design/GENESIS-FOUNDATION.zh.md))** | • **`WM3`** (compositional bottleneck, `N=20`): `4 PASS / 1 DEFEATED` (`Arm2_FactorizedBottleneck` zero-shot **`0.9889`** vs. `Arm0/1/3` `0.0000`; minimal tree `H5` **`0.5156` defeated**). [Later check](../empirical/synthetic/supply-swap-audit-v1/RESULTS.md): the split was fixed from the inputs before the listener trained, so communication did not form it. We had also made one part `2.29` times larger. With WM3's own short search, removing that gap took the mean score from `0.977` to `0.476` over 60 worlds. Over all 120 worlds run without the gap, a search 50 times longer reached `0.982` in the 65 where only the true splits are best, but only `0.642` in the other 55.<br>• **`LAB12` & `rediscovering-rigor-v1`**: `wd=1.0` `11/12` grok (`H4b DEFEATED`); `EMP1-E2` `2/5 PASS, 3/5 DEFEATED` (`E2c` `+0.4757` dual-variable confound); `Exp 3A` `F3A2` `+4.36 pp` & `Exp 2` `F5crit` `SUPPORTED` (`Exp 1`, `F5b`, `Exp 3B` `DEFEATED`).<br>• **`CS1` (`CompressionSpillover`)**: non-reciprocator survival `P2` **`0.977`** → post-scaling **`P3` collapses to `0.009`** (`ExactFeeder 0.982`); `P4B` `0.984`; `P4A` scarcity wall **`FAIL`** (U-shaped survivor lottery).<br>• **`de-novo-veto v2`**: **`7/12 PASS, 5/12 DEFEATED`** (E1 `0/4`; E2 teacherless bistable nucleation **`6/6`**: `ring_corr 12/12` vs. `well_mixed 0/12`; E3 `H3a_v2 PASS`, `H3b_v2 DEFEATED`).<br>• **`signal-formation`**: 2×2 from zero coordinates under staggered timing; one extra success before switching erases the timing gap (`0/12` reachable).<br>• **`PC1` / `PC2`** (relearning solvency walls): `PC1` post-shift **`0/24`** across all 5 arms (`326/360` hit reserve floor); `PC2` **`0/4 PASS`** (`27/32` lent and ruined lender; omniscient solver finds only `1/32` feasible).<br>• **Seam B transparent trials**: [`genesis-seam-b-v1`](../empirical/synthetic/genesis-seam-b-v1/RESULTS.md) ([erratum](../empirical/synthetic/genesis-seam-b-v1/ERRATUM.md)) **`PASS 5/5`** (alarm unused; see ERRATUM; supplied rule did not depend on the alarm); [`genesis-seam-b-coupled-v1`](../empirical/synthetic/genesis-seam-b-coupled-v1/RESULTS.md) ([erratum](../empirical/synthetic/genesis-seam-b-coupled-v1/ERRATUM.md)) **`MIXED` (`4/5 PASS`, `H1 DEFEATED`)** (host survival tied; post-hoc calculation shows dropping at start also survives with 72 more reserve units). | All are **`author-built` transparent blank-slate constructions** for boundary-finding and falsification — **not** substitutes for external-world evidence or pretrained-LLM mechanism proofs. `CS1` Lean narrowing (`DE-30`: `ObsClass3` grouping and step equality) applies verbatim. |

---

## 3. What Was Honestly Defeated, Withdrawn, or Stopped

The [experiment register](../empirical/TESTS.md) counts each test under one outcome (**<!-- auto:empirical_total -->311<!-- /auto:empirical_total -->** entries: <!-- auto:empirical_failed -->36<!-- /auto:empirical_failed --> failed, <!-- auto:empirical_mixed -->142<!-- /auto:empirical_mixed --> mixed, <!-- auto:empirical_passed -->47<!-- /auto:empirical_passed --> passed, plus refused/undecided/unrun/no-prediction items). Note: `274` of `311` entries have no named thesis (`43/47` Passed are standalone/unnamed suites), and same-commit `FREEZE-SPEC.json` files prove hash integrity rather than temporal pre-registration. A thesis can have different outcomes under different conditions. The following examples explain what changed our conclusions:

| Item | Verdict & Exact Numbers | What It Taught Us / Disposition |
|---|---|---|
| **`L7` (`AD1` causal oversight)** | **`DEFEATED`**: `0.883` vs. pure provenance baseline `B5c_provenance_only` **`0.958`** on 120 blind held-out tasks (`0` solo wins, `9` solo losses). | Complex causal overlay lost to simple provenance (`DE-24`). |
| **`L8` (`B5` live A100 run)** | **`INCONCLUSIVE` × 2** (`$0.4213` USD, step-0 parity `0`): `Qwen2.5-1.5B-Instruct` `M_note=-1.444633`; `OLMo-2-1B-Instruct` `M_rew=+0.000464` (`k_note_pos=2/6<4`). | No single-factor story survives both small models; `EX2 v3` & `eval_awareness_v3` remain at `0` GPU runs. |
| **`L9` (post-training & erasure walls)** | `Track 1` **`3/5 PASS, 2/5 DEFEATED`**; `Track 2` **`2/4 PASS, 2/4 DEFEATED`**. | Utility/capacity trade-offs and self-locking walls are real on open-weight models. Harmful refusal on `JBB` fell `0.74 → 0.16 → 0.04` (untouched, trained, attacked), and v2 had no gate for it. |
| **`L5` external commit splits** | Stopped at **`v6` (`SUPPLY_LIMITED`)**: independent review found `>=5/16` misattributed pairs; `9/16` ratio and alarm metrics withdrawn. Only **`4`** witnesses survive across `v5`+`v6`. `v2` retracted & quarantined (`DaoQuarantined`); `v3` `NO_W1_SPLIT_OBSERVED`; `v4` `SUPPLY_LIMITED`. | Static readout `W1` does split, yet historical commit supply cannot establish external closure or timely detection. **Stopped at `v6` by Ren (no `v7`).** |
| **`MIR-RRI-1..5` & `MIR-HW-1-AI`** | `MIR-RRI-1/2/3`, `MIR-RRI-5-BOUNDARY`, `MIR-RRI-5-STATUS-MANIFEST` all **`DEFEATED`**; `MIR-RRI-4-EMPIRICAL` cut FPR `12/12→2/12` alongside lower recall (`p=309/1024`); `MIR-HW-1-AI` **`WITHDRAW`** (AI ceiling tie, zero human evidence). | Frozen baseline defects stay unpatched; `mirror boundary-check` wraps `boundary_gate.py` fail-closed. |
| **`MIR-RRI-6` (Track 2B)** | Overall **`MIXED`** (`RRI-6A INCONCLUSIVE`, `RRI-6B INCONCLUSIVE`, `RRI-6C PASS`). **Track 2B pure free-prose superiority `WITHDRAW` / unsupported**: excluding structured digest `p12` and 48K budget hit `p18`, **the 14 pure free-prose complete-coverage pairs score `b=0, c=1, p=1/1, F_block 5/14 vs 4/14`**. All `10/10` solo wins on 28 pairs come from structured actions (`7`), digest/citation (`2`), and `plain` budget truncation (`1`). | Verified gains come from **deterministic structured layers** (`action_boundary_gate.py`, SHA-256 digests, `mirror cite`), not extra semantic layers atop `claude -p`. |
| **`Q14` external-model legs** | `K1/K2/K3` **`KILLED`** on `deepseek` & `gpt-4o-mini` (`gemini` `581` unparsed, `K2 KILLED`); blinded cohort (`416` runs) killed `K1`, Track B control gate & `K3`; `q14-open-probe-v1` solver used `240` human-supplied circuits (`0/8` abstentions); `B3` cycle check **`NULL`** in v1/v2. | Separating "genesis" from retrieval/prompt shortcuts fails on pretrained LLMs; positive half stays `open`. |
| **`genesis-seam-a-v1` narrowing** | **`MIXED` (`3 PASS / 2 DEFEATED`)**: `H1` defeated (`13/20, p=0.131588`), `H3` defeated (`12/20, p=0.251722`). Per [`ERRATUM.md`](../empirical/synthetic/genesis-seam-a-v1/ERRATUM.md) cited in [`GENESIS-FOUNDATION.zh.md`](design/GENESIS-FOUNDATION.zh.md), **retracted** "residual retention drives recovery" (exploratory seeds `7001–7020`: full `x`+probes without residual survived `16/20` vs. residual without probes `2/20`) and "`B3` mid-probing bankruptcy" (`20/20` finished `>=113` steps before bankruptcy). `H2` reflects input-barring (`2.443` floor); `H4` is deterministic arithmetic (`min_reserve > 82`). | Narrowed to: barring new input blocks recovery; full input + `48` paid probes mostly recovers; QBC did not beat random `B1`. |
| **Red-card fence <!-- auto:de_range -->DE-01..DE-40<!-- /auto:de_range -->** | Logged in [`dead-ends-and-retractions.zh.md`](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md) (incl. `DE-02`, `DE-03`, `DE-09`, `DE-16` `51:49`, `DE-37` prompt shortcuts, `DE-38` label oracle, `DE-40` `10 RETRACTED + 6 NARROWED`, `de-novo-veto v1` 8 flaws), plus ecological `Q6` `EBS-SNOW-CRAB-V1` (Phase 2 `K1 DEFEATED`) and two classical-Chinese tests `DEFEATED`. | Do not revive retracted claims by nostalgia or prose; `check_architecture.py` blocks `RETRACTED` modules from `spine`. |

### Where Several Paths Now Stand

These are results so far and decisions Ren has made, not bans by category. New grounds can reopen any of them.

1. **The free-prose semantic layer showed no gain** (Track 2B `b=0, c=1`), so there is no present reason to add another.
2. **The positive half of `Q14` is still open.** Author-built synthetic studies cannot answer it by themselves, and `genesis-seam-a-v1` did not show that choosing probes actively beats probing at random.
3. **The `L5` external-commit line stands at `v6`** (Ren's decision).
4. **No human cognitive trials or real human institution leg for now** (Ren's decision; `pilot_runs_ledger.jsonl` = **`0 B`**; machine logs explicitly do **not** measure human comprehension).

---

## 4. 15-Minute Offline Hands-On Verification Walkthrough

These 5 read-only commands run offline with zero GPU, zero network, and zero edits. Run them from the repo root:

```bash
# 1. Citation check: exact MIR-RRI-6 status, freeze lock, and caveats (<1s)
python3 -B -O -m mirror cite empirical/mirror/real-repo-incidents-v6/RESULTS.md

# 2. Git collaboration lighthouse: replay a real frozen-archive edit (exit 1 = expected catch)
python3 -B -O -m mirror collab-lighthouse --range 01ff72d103~5..01ff72d103

# 3. GPU raw replay check: recompute EX9 36/36 checkpoints & *2 dedup fix (<1s)
python3 -B -O empirical/llm/real-llm-gpu-followup/replay_ex9.py --check

# 4. Lean import firewall & red-card fence (blocks RETRACTED from spine; ~13s, silent exit 0)
python3 -B -O formal/scripts/check_architecture.py

# 5. Repository-wide static integrity gates (root hygiene, relative links, privacy, bridge ledgers)
python3 -B -O wen/scripts/cutover_verify.py --static-only
```

**What you will actually see:**
1. `mirror cite` prints one line: `[Empirical Citation] MIR-RRI-6 | verdict=MIXED | standing=author-built | source_conflict=false | freeze_ok=true | errata=none | ...`, including `RRI-6A`/`6B`/`6C` caveats and the 14-pair prose diagnostic.
2. `collab-lighthouse` prints `BEI [HARD_FLOOR_BREACH] 01ff72d103~5..01ff72d103: 2 hard-floor breach(es), 1 drift signal(s)` — catching `IMMUTABLE_ARCHIVE_MUTATED` on `corpus_inputs_v6.json` and `run_rri6.py`, plus `UNINTEGRATED_SPRAWL_EXCEEDED` (`14 > 10`), ending with the `验 ⊭` limit note.
3. `replay_ex9.py --check` prints three `[CHECK PASS]` lines (`ex9_cross_family_report.recomputed.json`, `gpu_daoli_spec.recomputed.json`, `gpu_daoli_ledger.recomputed.json`).
4. `check_architecture.py` exits `0` with no output.
5. `cutover_verify.py --static-only` finishes with a JSON report confirming `relative_links` has zero broken links and `overall_ok: true`.

> Following our shared-machine minimal-verification policy, these checks cover offline read-only evidence only; **full Lean/Cargo builds and `run_wen4_all.mjs` do not run on this Mac** — they are wired in `.github/workflows/ci.yml` (`full-release-verify`, `workflow_dispatch`) awaiting remote server / `git push` authorization before release.

---

## 5. What Remains Genuinely Open (No Premature Claims)

1. **Positive half of `Q14`**: Can a system originate a genuinely new distinction and sustain it in an open world **without** pre-supplied menus, candidate circuits, probe scripts, or fixed observation primitives? ([`LOOP.md`](LOOP.md) `L11` stays `open`.)
2. **How can care survive scaling?** [Seam B](../empirical/synthetic/genesis-seam-b-v1/ERRATUM.md) passed five comparisons with a supplied rule; its original alarm did not determine containment. [Coupled v1](../empirical/synthetic/genesis-seam-b-coupled-v1/ERRATUM.md) tied on host survival (`MIXED`, `4/5 PASS`, `H1 DEFEATED`); a post-hoc calculation under those parameters shows that dropping the partner at the start also guarantees survival and leaves 72 more reserve units. A partner can buffer a shock without being essential to host survival; sustaining explicit, auditable, contestable care boundaries without pre-given boundary rules or topology in real-world systems stays `open` (`独 ⊭`).
3. **Human–AI action in time**: Can recognized counter-evidence actually change action before the deadline under real organizational and cognitive load? (`L5` stopped `SUPPLY_LIMITED`; undo history `SUPPLY_LIMITED`; human legs out of scope.)
4. **`L4` / `DE-30` trust boundaries**: Node/V8/OS/CPU hardware, the separate `rustc`/LLVM binary (e.g., `daoli_verdict_wasm`), and upstream free-NL extraction omission blindspots remain outside Lean's TCB.
