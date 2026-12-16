# Paper 11 referee audit log

## Frozen verification evidence

The final optimized clean-snapshot receipt (post-Round 2 remediation) is dated `20261203T205649Z` (2026-12-03 20:56:49 UTC), using `leanprover/lean4:v4.30.0-rc2` with `python_optimize: 1`. Its SHA-256 is `060d863c21e419fe5389027efb344c6a2f593a4c21ff858b0988ec2eb50e264e`. [Frozen receipt](../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/causal-space-projection-verification.json)

The Round 1 reviewers inspected receipt `b27edbd9e93f194b4542a21c9344e9c866518585d12f7565031f76e2cf239aef` (2026-12-03 18:54:46 UTC); Round 2 verification inspected receipt `ea7639db5bb8427054b96074d27962bf85694210130a945968b3df0e0302345a` (2026-12-03 19:37:32 UTC). The final receipt supersedes both after fixing `--check-only` failure status/exit code, adding the `check_only_receipt_mismatch` regression control, and aligning two residual Lean docstrings.

| Check | Result |
|---|---|
| Authored declarations | 151 theorems, 92 definitions, and 7 types across six modules |
| Standalone headline contracts | 56/56 verified against the explicit types in `HeadlineContracts.lean` |
| Tamper controls | 21/21 passed, including six semantic walls and `--check-only` drift/failure control |
| Source and axioms | Zero `sorry`, zero `UniversalKernel` imports. Axiom use is contained in `Classical.choice`, `Quot.sound`, and `propext`. |
| Frozen paths | `frozen_paths_checked_untouched: true` |
| Paper 11 citation anchors | 57/57 verified in strict-line and gate modes, with zero line shifts. The additional authored theorem is P5.8, the general Lüders distance and coincidence criterion. [Manifest](../citations.json) · [Manuscript §6.2](../paper11-complex-spaces-situations-and-projections.md#62-theorem-to-lean-verification-table) |

The six semantic controls cover real local tomography, the real Renou ceiling, classical purification, partial-decoherence idempotence, measurement-interpretation independence, and evaluative independence. The receipt records each result under `tests`.

## Sources bound to the receipt

| Authored module | SHA-256 |
|---|---|
| [CausalSpaceProjection](../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection.lean) | `534840cc52f5b76e3d599a96644361cdeaed3226bc1b3c615303cb11bc39f42a` |
| [CausalSpaceProjection.ComplexNecessity](../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/ComplexNecessity.lean) | `23fb5293419ae2349882439f844737a38b4ce2ff282c5cda053d6a0767d55c43` |
| [CausalSpaceProjection.ProjectionTaxonomy](../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/ProjectionTaxonomy.lean) | `5028a3253bea75a8c3e764b93132c836391d91119c5955d1adc81125a4bf2aba` |
| [CausalSpaceProjection.RenouNetwork](../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/RenouNetwork.lean) | `5109b40248673de16fd92d7a467b86abe1e2022c523c5e1eeb83bc9b3e2e5fb3` |
| [CausalSpaceProjection.SituationalDiscrimination](../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/SituationalDiscrimination.lean) | `17dca0d5f997faecfda3115ac6e7e096cd6f4374176c8a023a9705aa621c1818` |
| [CausalSpaceProjection.SpaceHierarchy](../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/SpaceHierarchy.lean) | `73d7d8910851fba6541bea00a556edc48d91e8dbc0bf829b74ab67b94cbabb21` |

| Package checker input | SHA-256 |
|---|---|
| [HeadlineContracts.lean](../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/HeadlineContracts.lean) | `60891acb85707a5d00fc836a1334e9da649fe61a49bf1c819ed046ad3d2a0fae` |
| [check_causal_space_projection.py](../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/check_causal_space_projection.py) | `7767420cde9402e3bfb041c9a57d24512591d760117c9682117df17e4075c475` |
| [test_causal_space_projection_tampers.py](../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/test_causal_space_projection_tampers.py) | `28388300c54b83f496bc126eb7389e2c724077de220f8cc48fa23609187467de` |

The Paper 11 citation checker has SHA-256 `f12dbfab24b910aa566511dbbfc7475c8211606c5ed1bed33f06330432f56121`. [verify_citations.py](../verify_citations.py)

Step A expanded `FROZEN` to 20 pathspecs, covering all nine upstream root `.lean` files and their corresponding source directories, plus the Lean workspace’s `lakefile.toml` and `periphery-manifest.json`. It added `--check-only`: a successful comparison verifies the existing receipt without replacing it, and post-Round 2 fixes guarantee `status: "failed"` and exit code `1` on receipt drift, missing receipt, or malformed JSON. Failed runs and `--skip-tampers` runs do not overwrite passing evidence. Step B verifies the live digests of both Python checkers and `HeadlineContracts.lean`, exact module/source coverage, count sums (151/92/7), and the exact 21-control set.

The `renou_real_ceiling_wall` now includes an explicit `RealNetworkModel (Fin 1) (Fin 1) (Fin 1) (Fin 1)` inhabitant. Both sources are the trace-one identity, Bob’s first effect is identity and the other three are zero, and Alice’s and Charlie’s observables are zero. This singular-outcome model directly supplies the structure fields and witnesses strict real nonattainment, preventing the negative control from passing merely because the real model type became empty.

The upstream dependency boundary remains explicit: the recorded package elaboration uses installed upstream `.olean` dependencies. The source freeze and hashes do not independently prove that those compiled artifacts were rebuilt from this revision. Step B claims citation/source integrity against the supplied frozen receipt, not a fresh rebuild of the entire upstream closure.

| Mandatory tamper control | Frozen result |
|---|---|
| `char_literal_positive_control` | `passed` |
| `check_only_receipt_mismatch` | `passed` |
| `classical_purification_wall` | `passed` |
| `environment_attribute` | `passed` |
| `environment_extern` | `passed` |
| `environment_implemented_by` | `passed` |
| `environment_unsafe` | `passed` |
| `evaluative_independence_wall` | `passed` |
| `forbidden_imports` | `passed` |
| `headline_type_drift` | `passed` |
| `lexical_injection` | `passed` |
| `measurement_interpretation_firewall_wall` | `passed` |
| `missing_or_renamed_tamper_receipt` | `passed` |
| `partial_decoherence_idempotence_wall` | `passed` |
| `positive_control` | `passed` |
| `real_local_tomography_wall` | `passed` |
| `renou_real_ceiling_wall` | `passed` |
| `source_hygiene` | `passed` |
| `unreferenced_axiom_leak` | `passed` |
| `unused_kernel_premise` | `passed` |
| `unused_variable_warning` | `passed` |

## Boundaries of the claims

| Claim | Verified scope | Boundary |
|---|---|---|
| Renou separation (§2.3, P2.1–P2.7) | For every finite real strategy with independent normalized sources, a complete four-outcome Bob POVM and symmetric local contractions, $\mathcal T<6\sqrt2$. The four-qubit complex witness attains $6\sqrt2$. | The strict inequality is pointwise in the strategy. A dimension-uniform noise margin needs a quantitative estimate. The numerical NPA bound near $7.66$ comes from [Renou et al.](https://doi.org/10.1038/s41586-021-04160-4). |
| State spaces (§3, P3.1–P3.14) | The quantum tomography, purification, and measurement statements use finite matrices (finite-dimensional Type I). A separate upstream model treats countably many summable qubit blocks. | Neither scope covers general Type II/III algebras or interacting continuum QFT. |
| Firewall 1 (§5.5, P5.13, P6.2) | For every finite horizon a Bell-release trace agrees locally with an isolated trace. A refuter sound on `AlwaysProductIsolated` passes this prefix even though the later release violates compatibility of the observed local trace with eternal isolated local unitary evolution of $I/2$. An unreleased Bell pair has the same compatible local trace. | Applying a network or pointer theorem to a device requires empirical correspondence. Cross-source correlations can defeat the proposed independence assumption, and coherence beyond the stipulated tolerance can defeat exact pinching. |
| Firewall 2 (§5.5, P6.1, P6.3–P6.4) | There is an explicit satisfying law witness $L(d,v)$ and the law is independent of evaluation. An explicit counter-value at the same dynamics $d$ falsifies the target and refutes universal entailment. A tautological target has no such counter-value; P6.4 requires `hFail`, while P6.3 constructs the adverse `Becoming.Unrestricted` evaluation from `p, f`. | A normative conclusion requires an evaluative premise. |
| Measurement-interpretation firewall (§5.4, P5.8–P5.10) | The unread state and the conditioned state coincide iff the selected outcome has probability one. Each interpretation label is compatible with the stipulated operational equations, so those equations cannot force any one label. | Conditioning presupposes the outcome record. The claim leaves single-outcome ontology open and does not address interpretations with additional testable dynamics. |

## Round 1 Independent Dual-Family Blind Review

These are the original independent verdicts, not post-remediation acceptance decisions. The local review records were read during Step B to preserve their finding numbers. No new referee review was commissioned in this step.

| Family / reviewer | Session and execution | Initial verdict and evidence |
|---|---|---|
| OpenAI Codex `gpt-6.2-astra` | `high`, read-only; session `01a23d4e-a368-7803-bd97-394c1e24b880`; 4 December 2026 local date | **MAJOR REVISIONS**: 4 Critical, 7 Major, 2 Minor. The reviewer confirmed all six module bodies, 56 headline contracts, and six semantic-wall counterproofs re-elaborated cleanly in memory against installed upstream dependencies. It also independently checked a one-dimensional real strategy with three zero-weight Bob outcomes. The full 20-control run was recorded evidence, not rerun by that reviewer. |
| Google Gemini independent `research` subagent | Read-only; session `e0651f1d-c7a6-45ff-aa53-af7d7dc1e916`; 4 December 2026 local date | **MINOR REVISIONS**, contingent on resolving its seven Major items: 0 Critical, 7 Major, 6 Minor. Physics, scholarship, prose-to-Lean parity, figure, and bilingual cold-read review. |
| Anthropic Claude CLI (`opus`) | Attempted through both the global CLI and `theories-claude` Desktop CLI | **No review obtained.** Local OAuth had expired: `Failed to authenticate: this login reached its time limit`. Independent dual-family coverage was therefore fulfilled by OpenAI (`gpt-6.2-astra`) and Google (`Gemini`); no Anthropic verdict is claimed. |

## Remediation ledger

“Closed” below records the completed requested repair and its evidence; it does not replace an independent acceptance verdict. Step A changes are verified here by reading their frozen sources and final receipt. Step B changes are confined to the seven owned paper/guide files. The single shared integration item is explicitly deferred by the task’s coordination rule.

### OpenAI Astra — Critical (4)

| Finding | Resolution and evidence | Status |
|---|---|---|
| C1. Mutable anchor lists accepted the wrong theorem and 56 dropped rows | `EXPECTED_ANCHORS` freezes all 57 reviewed ID-to-module/full-name pairs independently of `citations.json`. The checker requires exact ID coverage, rejects repeated IDs/full names and reassignment, and checks headers and table targets. In-memory tests retain the P2.4 proposition while substituting P1.1 evidence, and remove 56 entries from both sources; both fail. | Closed, Step B |
| C2. Evaluation independence was said to supply its own counter-evaluation | §§5.5 and 6.1 explicitly require both $L(d,v)$ and a failing target at the same $d$. They explain why a tautology has no counter-evaluation, name P6.4’s `hFail`, and distinguish P6.3’s adverse `Becoming.Unrestricted` evaluation from `p, f`. Both guides agree. | Closed, Step B |
| C3. Categorical nonlinearity claim for normalized Lüders conditioning | §5.4 says conditioning generally fails to preserve convex mixtures and explicitly retains the affine identity-projector and constant rank-one exceptions. | Closed, Step B |
| C4. Missing checker files, empty tests and false totals passed | Receipt validation requires exactly three named checker files, their existence and live digests, exactly 20 passing controls, exact source maps, count sums, and at least 150 theorems. Negative tests cover missing/omitted contracts, changed checker hashes, empty tests and zero totals. | Closed, Step B |

### OpenAI Astra — Major (7)

| Finding | Resolution and evidence | Status |
|---|---|---|
| M1. P6.1 and the root docstring overstated “one system” and strict real comparison | P6.1 now describes a bundled global four-qubit Renou attainment plus a qubit Hadamard/mixed-bath system. Step A corrected the root docstring; strict comparison remains separately cited at P2.7. | Closed, Steps A/B |
| M2. Six single-carrier fiber splits were claimed | §4 and both guides distinguish Rungs 1, 3a, 5, 6 from the direct model-interface comparisons at Rungs 2 and 4; the SCM’s tables are stated to be specified directly. Step A corrected the `SituationalDiscrimination` docstring. | Closed, Steps A/B |
| M3. Trace compatibility was confused with hidden physical product isolation | §§4, 5.5, P5.13 and P6.2, plus both guides, define `AlwaysProductIsolated` as compatibility of the observed local trace with eternal isolated local unitary evolution of $I/2$ and note the unreleased Bell-pair trace. | Closed, Step B |
| M4. General base distance need not separate carrier vectors | §§1 and 3.1 distinguish seminorm/pseudometric and operational-quotient equality from carrier equality, cite `nonSeparatedCounterexample` with $(0,1)$ and $(1,1)$, and identify the concrete separated models. | Closed, Step B |
| M5. The real-ceiling wall could be vacuous if the model type became empty | Step A added the explicit one-dimensional singular-outcome real model, with independent structure fields, inside `renou_real_ceiling_wall`; final receipt records that control passed. | Closed, Step A |
| M6. Frozen roots and receipt reproducibility | Step A’s 20-entry `FROZEN` includes all nine upstream roots, `--check-only` compares without replacing the receipt, and failed or skip-tamper runs preserve it. README documents the mode; Step B binds all checker digests. Installed upstream artifact provenance remains the stated dependency boundary above; no full upstream rebuild is claimed. | Requested harness repairs closed, Step A; boundary documented, Step B |
| M7. Paper number and collection/board registration | All owned deliverables consistently say Paper 11. `papers/CATALOG.json` and shared `papers/README.md` registration is intentionally deferred to HC1 on HC-TRAIN-9. The CFP2 board row will be updated at freeze. Dated authorization remains history. No shared integration file was edited. | **Deferred to HC1 / freeze, per task instruction** |

### OpenAI Astra — Minor (2)

| Finding | Resolution and evidence | Status |
|---|---|---|
| m1. Stronger textbook purification and Bell examples were not distinguished from checked witnesses | §3.2 separates rank-sufficient textbook construction from P3.5’s copy-of-system construction and P3.6’s arbitrary common environment/rank-deficient uniqueness. §5.2 adds the Bell-versus-mixed-product witness and checked distance lower bound $3/4$. | Closed, Step B |
| m2. Peak localization was conflated with central-band suppression | §5.5 distinguishes the textbook mean-field peak equation from P5.11’s finite $N=2$ Gibbs collision, exponential central-band bound and fixed-positive-field order-of-limits bound; no exact limiting-maximizer localization is attributed to Lean. | Closed, Step B |

### Google Gemini — Major (7; no Critical findings)

| Finding | Resolution and evidence | Status |
|---|---|---|
| M1. Two noncommutative shuttling steps were omitted | §2.3 explicitly uses $[D,U]=0$ to derive $D^2\sigma_b=U^2\sigma_b$, and explains moving rightmost Alice factors to Charlie, commuting them, applying branch-wise squares/anticommutators directly on $\sigma_b$, then moving back. An explicit anticommutator example supports all three triple-product identities. | Closed, Step B |
| M2. Phantom identifiers and unexplained jargon | Removed `RealQuantumL3` and `CausalDiscard`; supplied `BaseNormSpace.unit` / `Effect.unitEff`; introduced the package/workboard name once and stopped using bare CFP2 as the prose subject; backticked remaining module/predicate identifiers. | Closed, Step B |
| M3. P6.1 bundled witness described as one physical system | P6.1 now states the global four-qubit attainment and separate qubit Hadamard/mixed-bath witness explicitly. | Closed, Step B |
| M4. Figure notation and projection topology | Figure 1 uses “Classical probability simplex” and “Causal unfolding: admissible transitions”; Stage 1 branches from Hilbert vectors, Stage 2 from density operators, followed by Stages 3–4 and the dotted scale-change link to Stage 5. | Closed, Step B |
| M5. Parenthetical Chinese terms lacked a transparent Western-facing role | §1 explains the bilingual collection connection. Removed leaked Lean quotation syntax and redundant untranslated terms; retained pinyin-glossed 道理, 见道, 情境性, 理 and 生生, with the normative offer linked. | Closed, Step B |
| M6. Foundational physics citations were missing | Added and cited all 13 requested sources: Stueckelberg; McKague–Mosca–Gisin; Wootters; Caves–Fuchs–Rungta; Hardy–Wootters; both NPA papers; Barrett; Helstrom; Schrödinger; Hughston–Jozsa–Wootters; Ellis; Friedli–Velenik. Publisher/author/arXiv metadata checked; references and DOI/arXiv links appear in §§2–5 and the bibliography. | Closed, Step B |
| M7. Elementary logical status of the firewalls was overstated | §§5.4–5.5 call `ParamIndep` an elementary logical/model-theoretic underdetermination check distinct from physical no-go results. §5.4 identifies $d$ as `DensityState (Fin 2)` and the law as protocol equations on that input, independent of the interpretation label. | Closed, Step B |

### Google Gemini — Minor (6)

| Finding | Resolution and evidence | Status |
|---|---|---|
| m1. §5.2 and P5.2 used different witnesses without explanation | Added Bell-versus-maximally-mixed-product distance $\ge3/4$ beside the orthogonal Bell pair example. | Closed, Step B |
| m2. Rung 5 mixed mean and probability conventions and omitted entropy | §4 reports $X$-plus probabilities $1$ versus $1/2$, equivalent Pauli-$X$ means $1$ versus $0$, and von Neumann entropies $0$ versus $\log2$, matching both guides and P4.6. | Closed, Step B |
| m3. The macroscopic illustration omitted the checked Gibbs pair | §5.5 explicitly names the zero-field $N=2$, $J=0$ versus $\beta J>1$ central-mode collision in P5.11. The toy ensemble pair remains identified as an illustration. | Closed, Step B |
| m4. Ten notation and mathematical-phrasing items | §2.1 says “one-parameter” and defines $C_{xy}$; §2.3 displays Bob’s subnormalized partial trace and the contraction inequalities; §3.1 qualifies separation; §3.3 says unitary equivalence to $L^2$; §4 includes the binary SCM and qualifies fiber-split coverage; P4.5 says CHSH score with $2\sqrt2$ versus $4$; Appendix A defines both $\Phi^\pm$ and $\Psi^\pm$. | Closed, Step B |
| m5. Inline reference style and Lüders volume numbering | §2.3 uses the named Renou reference consistently; Ref. 14 gives *Ann. Phys. (Leipzig)* 443 (6. Folge, 8), 322–328 (1951). | Closed, Step B |
| m6. Bilingual guide polish and compressed premises | Both guides use a conditioning colon and $\mathcal T$, state `IsOrthoProjFamily` and fixed $h>0$, and use Core question / 核心问题 while preserving Ren’s attribution. Chinese Lean identifiers are backticked, operator positivity is 半正定, and projection stages consistently use 阶段. | Closed, Step B |

## Step B verification

The manifest was regenerated directly from live Lean declarations and the frozen receipt: 57 source lines, complete normalized headers, axiom profiles, and all table links/digest prefixes. The checker validates citation integrity rather than the meaning of prose; each reviewed assignment was also compared with its §6.2 proposition and header during remediation.

Executed from the repository root under optimized Python:

```text
COMMAND: python3 -B -O -m py_compile papers/complex-spaces-situations-and-projections/verify_citations.py
exit_code: 0
stdout: ''
stderr: ''
Temporary bytecode directory removed; no workspace bytecode written.
```

`py_compile` was invoked with `PYTHONPYCACHEPREFIX` directed to a `TemporaryDirectory`, which was removed on exit; the explicit compiler writes bytecode even when normal imports use `-B`.

```json
{
  "status": "passed",
  "citations_verified": 57,
  "python_optimize": 1,
  "line_shifts": 0,
  "mode": "strict-lines",
  "receipt_sha256": "ea7639db5bb8427054b96074d27962bf85694210130a945968b3df0e0302345a"
}
```

```json
{
  "status": "passed",
  "citations_verified": 57,
  "python_optimize": 1,
  "line_shifts": 0,
  "mode": "gate",
  "receipt_sha256": "ea7639db5bb8427054b96074d27962bf85694210130a945968b3df0e0302345a"
}
```

The inline `python3 -B -O` negative tests used deep-copied manifests/receipts and `unittest.mock` for file absence and altered live hashes. No evidence file was modified. All 13 cases raised the checker's hard `RuntimeError`: P2.4 reassigned to P1.1 with the same header/link, 56 rows removed from both table and manifest, duplicate citation, extra unreviewed ID, missing on-disk contract, omitted contract digest, altered live hash of each Python checker, empty tests, zeroed totals, a failed mandatory control, missing source-path coverage, and an altered source hash. The original receipt still passed. The 20 control names were independently compared with the checker’s parsed source constant.

```json
{"tamper_rejections": 13, "positive_receipt": "passed", "mandatory_control_names_match": 20, "scratch_files_left": 0}
```

The Markdown link check covers inline links and reference definitions/uses in all five Markdown files, checks relative file destinations and local fragments (including Lean line ranges), and rejects board links. Its result:

```json
{
  "markdown_files": 5,
  "relative_links": 141,
  "per_file": {
    "papers/complex-spaces-situations-and-projections/paper11-complex-spaces-situations-and-projections.md": 83,
    "papers/complex-spaces-situations-and-projections/README.md": 9,
    "papers/complex-spaces-situations-and-projections/companion/REFEREE-AUDIT-LOG.md": 13,
    "theories/becoming/topics/CAUSAL-SPACES-AND-PROJECTIONS.md": 18,
    "theories/becoming/topics/CAUSAL-SPACES-AND-PROJECTIONS.zh.md": 18
  },
  "broken_links": [],
  "process_board_links": 0
}
```

A before/after SHA-256 inventory covered every file under the frozen Lean tree (including compiled artifacts) and the named shared files that exist at the repository root. The inventories were identical:

```text
{"files": 129651, "tree_sha256": "d0e57518b6a1e70045aa77e52430f3b28c10432636a473235f553cd2d077ceae"}
Frozen Lean tree and named shared files: UNCHANGED
```

Only the seven authorized files were edited. The frozen receipt, all Lean sources/harnesses, `papers/CATALOG.json`, shared `papers/README.md`, all `lakefile.toml` / `periphery-manifest.json` inputs, and process coordination files were left unchanged. No `lean`, `lake`, or `git commit` command was run. No test scratch file remains.

## Round 2 Independent Read-Only Verification & Resolution

- **Reviewer:** OpenAI Codex `gpt-6.2-astra` (`high`, read-only, fresh session `01a23dac-c01e-7671-b9c9-e7c151fe78fe`, 2026-12-04).
- **Verified closures:** Confirmed all Round 1 citation exploits (10 mutation variants in both `--strict-lines` and `--gate` modes), all Paper 11 manuscript fixes, zero phantom identifiers, all 9 frozen root pathspecs, singular-outcome 1D `RealNetworkModel` inhabitant, bilingual guide parity, and all 141 local links.
- **Findings raised (1 Major, 1 Minor) & immediate resolution:**
  1. **Major (`check_causal_space_projection.py:348`):** `--check-only` set `receipt['status'] = 'passed'` before comparing the existing receipt and did not reset `status = 'failed'` on exception, causing drifted/missing/malformed receipts to exit 0. **Fixed:** extracted `verify_existing_receipt(...)`, moved `receipt['status'] = 'passed'` after `--check-only` comparison, explicitly set `receipt['status'] = 'failed'` inside `except`, and added the 21st mandatory tamper control `check_only_receipt_mismatch` (verifying pass on matching receipt and hard rejection on drifted counts, malformed JSON, and missing receipt).
  2. **Minor (`CausalSpaceProjection.lean:16`, `SituationalDiscrimination.lean:121`):** Two residual docstrings still used "six operational fiber-split situations" and "global product isolation". **Fixed:** aligned both docstrings verbatim with the repaired manuscript without shifting any theorem line numbers.
- **Post-Round 2 re-verification:**
  - `python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/check_causal_space_projection.py` → EXIT 0 (`3m39s`), `status: "passed"`, `56/56` contracts, `21/21` tamper controls, `frozen_paths_checked_untouched: true`, receipt SHA-256 `060d863c21e419fe5389027efb344c6a2f593a4c21ff858b0988ec2eb50e264e`.
  - `python3 -B -O papers/complex-spaces-situations-and-projections/verify_citations.py --strict-lines` & `--gate` → EXIT 0, `57/57` verified, `line_shifts: 0`, receipt SHA-256 `060d863c21e419fe5389027efb344c6a2f593a4c21ff858b0988ec2eb50e264e`.

## Round 3 Independent Read-Only Verification & Closure

- **Reviewer:** OpenAI Codex `gpt-6.2-astra` (`high`, read-only, fresh session `01a23db7-5a84-7820-b808-f1ef5298a4b2`, 2026-12-04).
- **Verified:** All Round 2 findings closed (mocked `--check-only` paths: matching → exit 0 / `passed` / 0 writes; drifted counts, missing receipt, and malformed JSON → exit 1 / `failed` / 0 writes; both Lean docstrings aligned; all 10 current source/checker hashes matched; `57/57` citations verified; all `21` controls registered and passing).
- **Remaining Minor finding (count wording in 2 lines) & immediate closure:** Updated `README.md:34` and `verify_citations.py:223` error message from `20` to `21` tamper controls (`verify_citations.py` SHA-256 `f12dbfab24b910aa566511dbbfc7475c8211606c5ed1bed33f06330432f56121`), verified live `python3 -B -O check_causal_space_projection.py --check-only` (`4m25s`, EXIT 0, `21/21` tampers, receipt SHA-256 bit-for-bit unchanged at `060d863c21e419fe5389027efb344c6a2f593a4c21ff858b0988ec2eb50e264e`), and re-verified both `--strict-lines` and `--gate` (`57/57`, `line_shifts: 0`).
