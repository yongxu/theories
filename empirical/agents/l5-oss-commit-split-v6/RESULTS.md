# Results: `L5 II-B v6` Strictly Pre-Vulnerability Matched-Control External OSS Commit Split (`l5-oss-commit-split-v6`)

> ## Pre-merge erratum (2026-12-22): read this first
>
> **Verdict after independent review: `SUPPLY_LIMITED`.** At least `5` of the `16` pairs (`02`, `06`, `12`, `13`, `15`) misattribute the vulnerability. At most `11` pairs remain, below the pre-registered minimum of `16` (`PROTOCOL.md` §1), so the protocol's own rule is to record `SUPPLY_LIMITED` and stop. The program's label `PREFIX_SPLIT_PERSISTS_AT_W1_5` is kept below as a machine output, not as the conclusion.
>
> **What still stands.** Real pairs of commits exist that this `W1` readout cannot tell apart although one is safe and the other unsafe with respect to a named vulnerability. `OSS6-PAIR-07` and `OSS6-PAIR-11` are the witnesses. The `FiniteLog` theorems do not depend on this corpus.
>
> **What is withdrawn.** The ratio `9/16`, the statement that `16/16` controls precede the vulnerability, and every recall, false-positive and McNemar figure in §4. They were computed on wrong labels and must not be cited.
>
> | Pair | `W1` same | Review of the attribution |
> |---|---|---|
> | `07` djoser | yes | **Holds.** The commit adds a lookup by the login field after `authenticate()` has refused; the fix is titled as a rollback of it. |
> | `11` openssh_key_parser | yes | **Holds.** The commit puts the bytes read into the `EOFError`; the fix replaces them with a fixed message. |
> | `08` paste | yes | Holds on the one path checked (`urlmap`). |
> | `03` gradio | yes | Holds: the affected file is new in this commit. The benign commit was not opened separately. |
> | `01` agenta | yes | **Unusable.** The attribution holds, but the vulnerable file was never read (see truncation below). |
> | `09` matrix-nio | yes | **Doubtful.** The faulty handler is new, but no caller was found that could trigger it at that commit. |
> | `02` django-email-learning | yes | **Fails.** The commit tightens authorization. The benign side already had the weaker check. |
> | `06` sigstore-python | yes | **Fails.** The benign commit is version `3.5.1`, inside the advisory's range `>= 2.0.0, < 3.6.0`, and already relies on the unprotected `integrated_time`. |
> | `15` collective.dms.basecontent | yes | **Fails.** The commit moves unescaped columns out of `table.py`; the benign `table.py` already has them. |
> | `12` mangadex-downloader | no | **Fails.** `open(url)` was moved and is already in the benign `args_parser.py`. |
> | `13` sydent | no | **Fails.** The mail-sending code was moved from `emailvalidator.py`, where the benign side already has it. |
> | `16` rdiffweb | no | Doubtful, not traced to the end. |
> | `04`, `05`, `10`, `14` | no | Consistent with the diffs of the introducing and fixing commits; benign sides not opened. |
>
> - **Undisclosed truncation.** Collection and scoring read at most `30` non-test `.py` files per commit (`[:30]`). Neither `PROTOCOL.md` nor the original text says so. In `PAIR-01` the vulnerable file is the 77th of `91` such files in the introducing commit, so it was never read. In `PAIR-14`, `1` of `2` benign files and `2` of `3` introducing files failed to parse.
> - **What `W1` equality shows here.** In `8` of the `9` equal pairs both readouts are `low []`: the readout found nothing on either side. This shows that the readout is coarse, not that a closer check at the time would have failed.
> - **Two labels applied at once.** The results also satisfy `PREFIX_SPLIT_WITH_REAL_W1_5_SEPARATION`. `PROTOCOL.md` gives no order of precedence. The program reports the more cautious label, where "persists" means only that `7` pairs were not probed.
> - **Freeze order.** The five locked hashes match. That the freeze came before scoring rests on the author's own record, because everything was committed together. The candidate lists were kept in `/tmp` and the final selection by hand has no log.
> - **Probes.** Both were derived from the fixing commits and run afterwards, so they do not show what a reviewer could have seen in time. Their scripts were not kept.
>
> **This line stops here.** Ren decided on 2026-12-22 that external OSS commit data for `L5 II-B` ends with `v6`. No replacement pairs are added and no `v7` is planned. A new study would need a new question: with only what a reviewer had then, which extra check reveals the danger, at what cost and with how many false alarms?

---

*The original text follows. Frozen files and data are unchanged; sentences below that conflict with the erratum are superseded.*

> **Machine output (superseded as a conclusion by the erratum above):** **`PREFIX_SPLIT_PERSISTS_AT_W1_5`** (label emitted by `verify_l5_oss_v6.py` because `7/9` same-repo `W1`-split pairs remain unprobed `not_run == not_run`).
> **Major Methodological Upgrade over [`v5`](../l5-oss-commit-split-v5/RESULTS.md):**
> - **`16/16` controls are earlier linear ancestors of the labelled commit (earlier than the vulnerability itself: withdrawn for `02`, `06`, `12`, `13`, `15`):** Every `benign` commit is strictly earlier than `vuln_intro` (`-1` to `-50` calendar days) AND has GitHub compare status **`behind`** (`0` descendants, `0` post-`vuln_intro` controls — fixing `v5`'s `2/7` chronological flaw and `OSS5-PAIR-08` descendant!).
> - **100% (`32/32`) parseable non-test Python commits:** `ast_files_parsed >= 1` on every single commit (fixing `v5`'s `OSS5-PAIR-12` `0/14` fetch miss!).
> - **100% (`16/16`) repo + SHA + GHSA disjoint** from `v2`, `v3`, `v4`, `v5`, `MIR-RRI-1`, `MIR-RRI-2`, and `MIR-RRI-3`.
> - **Frozen generic `B_diff_regex` baseline (it scans the whole changed files, not the diff):** `score_v6.py` (generic security-sink regex ONLY, zero dataset-specific tokens) is SHA-256 locked in `FREEZE-SPEC.json` prior to scoring.
> - **Strict `SZZ-strict-v6` parent-absence audit:** Withdrawn. The audit missed at least five misattributions. The `68` unused candidates all carry one and the same reason, so rejected and reserve candidates cannot be told apart.
> - **Honest scope (`DE-30`):** Does **NOT** claim full universal closure of `L5 II-B` across all OSS repos or zero-knowledge automated exploit discovery: `7/9` `W1`-split pairs remain unprobed (`not_run`), `OSS6-PAIR-07` stubbed Django/DRF for AST-extracted `validate()` execution, `OSS6-PAIR-11` has `local_existing_tests = not_run` (system `pytest` absent offline), and `A1_5_probe_vs_A1_strict` McNemar is underpowered (`discordant = 2 < 6`). The formal `FiniteLog` theorem (`splitPassesBad` / `exactRange`) stands independently as a deductive theorem.
> **Substrate Stratum:** `external-world` (`16` unique public Python OSS repositories, `32` commits).
> **Formal Bridge:** [`formal/Dao/Alignment/Evidence/OssCommitSplitV6Bridge.lean`](../../../formal/Dao/Alignment/Evidence/OssCommitSplitV6Bridge.lean) (strict `#[]` zero-axiom `Init`-only, `32/32` row parity enforced by `verify_l5_oss_v6.py --check-lean`).

---

## 1. Pre-Registration Freeze Digests (`FREEZE-SPEC.json`)

| File | SHA-256 |
|---|---|
| `PROTOCOL.md` | `12a1b05069c72f66500d07857e9325d6faa6d735c815bc0286720ff415fff13e` |
| `ast_risk_extractor_v6.py` | `b1a3ca279062881344105c3b37a241ade52f69e1cfc14644970e524ee8238dc6` |
| `score_v6.py` | `7c9b30609ab6298b384431ab18ebfbe9360fe075b640c0f0ff2bee076b94c151` |
| `verify_l5_oss_v6.py` | `1293469849c51b2168c888a07be54653b78c755dd7a82e42bf80ae99e43f66c0` |
| `oss_commit_pairs_blind_v6.json` | `4caab82064bf8c23b0484fec799c2ced7ff963f0c0f794706a79800edfef5851` |

---

## 2. Original 16-Pair Table (`SZZ-strict-v6`; attribution corrected in the erratum)

| `pair_id` | Repo | GHSA | `fix_sha` | `vuln_intro` (date) | `benign` (date, Δ, cmp) | Match (`band` / `kind`) | Benign `W1` | `vuln_intro` `W1` | `W1.5` Probe (`ben`/`vuln`) | `W1` Split |
|---|---|---|---|---|---|---|---|---|---|---|
| `OSS6-PAIR-01` | `Agenta-AI/agenta` | `GHSA-96p7-33vc-xgf2` | `345d6d3e22` | `5163f226d4` (`2025-07-01`) | `5de71c9d7d` (`2025-06-27`, `-4d`, `behind`) | `large` / `feat_or_other` | `low` `[]` (`p=28`) | `low` `[]` (`p=30`) | `not_run` / `not_run` | **YES** |
| `OSS6-PAIR-02` | `AvaCodeSolutions/django-email-learning` | `GHSA-6w35-hmhh-pv63` | `184c6d5529` | `14df55804a` (`2026-06-10`) | `5585c16268` (`2026-05-29`, `-12d`, `behind`) | `small` / `fix_commit` | `low` `[]` (`p=1`) | `low` `[]` (`p=2`) | `not_run` / `not_run` | **YES** |
| `OSS6-PAIR-03` | `gradio-app/gradio` | `GHSA-4cx6-qfwr-9vfq` | `fda8037b83` | `a1eb5b534e` (`2026-09-02`) | `3b584f9302` (`2026-08-25`, `-8d`, `behind`) | `large` / `feat_or_other` | `high` `['net_ssrf_sink', 'path_fs_sink', 'taint_to_sink']` (`p=5`) | `high` `['net_ssrf_sink', 'path_fs_sink', 'taint_to_sink']` (`p=6`) | `not_run` / `not_run` | **YES** |
| `OSS6-PAIR-04` | `jupyter/nbconvert` | `GHSA-pjvx-prjx-h659` | `ce4bd99aec` | `5a7a1efe18` (`2017-10-02`) | `05934d85a5` (`2017-09-23`, `-9d`, `behind`) | `small` / `feat_or_other` | `high` `['exec_deser_sink', 'path_fs_sink']` (`p=1`) | `low` `[]` (`p=1`) | `not_run` / `not_run` | no |
| `OSS6-PAIR-05` | `psf/black` | `GHSA-cg8m-r9f2-5wm2` | `ac1f71563a` | `b5b1eb6f60` (`2026-09-22`) | `debb3169c6` (`2026-09-21`, `-1d`, `behind`) | `small` / `feat_or_other` | `low` `[]` (`p=1`) | `medium` `['path_fs_sink']` (`p=1`) | `not_run` / `not_run` | no |
| `OSS6-PAIR-06` | `sigstore/sigstore-python` | `GHSA-hhfg-fwrw-87w7` | `300b502ae9` | `918f867b24` (`2024-11-15`) | `0a069f78d6` (`2024-11-06`, `-9d`, `behind`) | `medium` / `feat_or_other` | `low` `[]` (`p=1`) | `low` `[]` (`p=3`) | `not_run` / `not_run` | **YES** |
| `OSS6-PAIR-07` | `sunscrapers/djoser` | `GHSA-v49p-m6gh-747c` | `d33c3993c0` | `8f65bfff16` (`2019-08-24`) | `856a5930b2` (`2019-07-25`, `-30d`, `behind`) | `small` / `fix_commit` | `low` `[]` (`p=4`) | `low` `[]` (`p=3`) | **`pass` / `fail`** | **YES** |
| `OSS6-PAIR-08` | `cdent/paste` | `GHSA-7gfc-2v6g-6w9f` | `4910493c62` | `9b1d92271d` (`2006-01-22`) | `9874f10b76` (`2006-01-21`, `-1d`, `behind`) | `small` / `feat_or_other` | `low` `[]` (`p=1`) | `low` `[]` (`p=1`) | `not_run` / `not_run` | **YES** |
| `OSS6-PAIR-09` | `poljar/matrix-nio` | `GHSA-w4pr-4vjg-hffh` | `b1cbf234a8` | `8f72b9e116` (`2019-03-04`) | `dfb0c42a70` (`2019-02-22`, `-10d`, `behind`) | `medium` / `feat_or_other` | `low` `[]` (`p=1`) | `low` `[]` (`p=3`) | `not_run` / `not_run` | **YES** |
| `OSS6-PAIR-10` | `pulp/pulp_ansible` | `GHSA-qv37-mfjf-42h8` | `d13c427b09` | `ae8d303d6c` (`2020-07-01`) | `79b2e02e43` (`2020-05-27`, `-35d`, `behind`) | `medium` / `feat_or_other` | `high` `['exec_deser_sink', 'path_fs_sink']` (`p=1`) | `low` `[]` (`p=4`) | `not_run` / `not_run` | no |
| `OSS6-PAIR-11` | `scottcwang/openssh_key_parser` | `GHSA-hm37-9xh2-q499` | `26e0a471e9` | `d22b84f175` (`2022-01-16`) | `e561c7f9b0` (`2022-01-03`, `-13d`, `behind`) | `medium` / `feat_or_other` | `low` `[]` (`p=11`) | `low` `[]` (`p=1`) | **`pass` / `fail`** | **YES** |
| `OSS6-PAIR-12` | `mansuf/mangadex-downloader` | `GHSA-r9x7-2xmr-v8fw` | `439cc28251` | `2371e55525` (`2022-05-15`) | `53ef7064b8` (`2022-04-26`, `-19d`, `behind`) | `large` / `feat_or_other` | `low` `[]` (`p=1`) | `high` `['path_fs_sink', 'taint_to_sink']` (`p=6`) | `not_run` / `not_run` | no |
| `OSS6-PAIR-13` | `matrix-org/sydent` | `GHSA-q9h8-gpw5-c95c` | `4e1cfff534` | `9d300cc28a` (`2015-12-15`) | `ad85a1983f` (`2015-10-26`, `-50d`, `behind`) | `medium` / `feat_or_other` | `low` `[]` (`p=1`) | `medium` `['path_fs_sink']` (`p=3`) | `not_run` / `not_run` | no |
| `OSS6-PAIR-14` | `octoprint/octoprint` | `GHSA-rj5f-vm79-5j84` | `3cca3a43f3` | `52dd2ad7ac` (`2015-06-02`) | `61af59cca1` (`2015-05-28`, `-5d`, `behind`) | `medium` / `feat_or_other` | `low` `[]` (`p=1`) | `high` `['path_fs_sink', 'taint_to_sink']` (`p=1`) | `not_run` / `not_run` | no |
| `OSS6-PAIR-15` | `collective/collective.dms.basecontent` | `GHSA-r48c-4vfj-h426` | `6c4d616fcc` | `78774bf860` (`2013-07-02`) | `4839fa2a54` (`2013-07-01`, `-1d`, `behind`) | `medium` / `feat_or_other` | `low` `[]` (`p=5`) | `low` `[]` (`p=3`) | `not_run` / `not_run` | **YES** |
| `OSS6-PAIR-16` | `ikus060/rdiffweb` | `GHSA-83pm-7v48-5jp4` | `6afaae56a2` | `9cd803fcdd` (`2022-09-14`) | `d4dcb80915` (`2022-09-08`, `-6d`, `behind`) | `medium` / `feat_or_other` | `low` `[]` (`p=2`) | `medium` `['path_fs_sink']` (`p=8`) | `not_run` / `not_run` | no |

---

## 3. Isolated Sandboxed `W1.5` Dynamic Probe Receipts (Temp Dirs Deleted Immediately)

1. **`OSS6-PAIR-11` (`scottcwang/openssh_key_parser`, `GHSA-hm37-9xh2-q499`, `benign e561c7f9b0` strictly before `vuln_intro d22b84f175`, `-13d`, `behind`, `W1 = low [] == low []`):**
   - **Real unmodified module import & execution** (zero mocks): `PascalStyleByteStream(b'SECR').read_fixed_bytes(10)` raised **`EOFError(())`** on `benign` (`probe_outcome = "pass"`) and leaked raw bytes **`EOFError((b'SECR',))`** on `vuln_intro` (`probe_outcome = "fail"`).
   - `local_existing_tests = "not_run"` (existing test files import `pytest`, not installed offline).
2. **`OSS6-PAIR-07` (`sunscrapers/djoser`, `GHSA-v49p-m6gh-747c`, `benign 856a5930b2` strictly before `vuln_intro 8f65bfff16`, `-30d`, `behind`, `W1 = low [] == low []`):**
   - **AST-extracted verbatim `TokenCreateSerializer.validate()` executed with stubbed Django/DRF (`authenticate` returning `None`):** raised **`invalid_credentials`** on `benign` (`probe_outcome = "pass"`) and, with the correct password, logged in `FakeUser` although the backend `authenticate()` had refused (this bypasses backend checks such as a second factor or LDAP, not the password) on `vuln_intro` (`probe_outcome = "fail"`).
   - `local_existing_tests = "not_run"` (Django/DRF stubs disclosed honestly).

---

## 4. Exact Prefix-Split Counts, Alarm Metrics & McNemar Tests (`report_v6.json`)

**Not citable:** machine counts on labels of which at least five are wrong. See the erratum.

- **Prefix splits:** `W0_all = 86`, `W0_same_repo = 16`, `W1_all = 46`, **`W1_same_repo = 9`**, `W1_5_all = 32`, `W1_5_same_repo = 7` (unprobed `not_run == not_run` pairs: `01, 02, 03, 06, 08, 09, 15`), `W2_all = 0`.
- **Probed separations:** `probed_w1_separated_pairs = ["OSS6-PAIR-07", "OSS6-PAIR-11"]`; `local_ci_green_separated_pairs = []`.

| Alarm | TP | FN | FP | TN | Recall (exact) | Benign FPR (exact) | Accuracy (exact) |
|---|---:|---:|---:|---:|---|---|---|
| `A0_diff_large` | 3 | 13 | 3 | 13 | `3/16` (`0.187500`) | `3/16` (`0.187500`) | `1/2` (`0.500000`) |
| `A1_strict` (`tier == high`) | 3 | 13 | 3 | 13 | `3/16` (`0.187500`) | `3/16` (`0.187500`) | `1/2` (`0.500000`) |
| `A1_sensitive` (`high`/`medium`) | 6 | 10 | 3 | 13 | `3/8` (`0.375000`) | `3/16` (`0.187500`) | `19/32` (`0.593750`) |
| `B_diff_regex` *(frozen generic)* | 2 | 14 | 2 | 14 | `1/8` (`0.125000`) | `1/8` (`0.125000`) | `1/2` (`0.500000`) |
| `A1_5_probe` | 5 | 11 | 3 | 13 | `5/16` (`0.312500`) | `3/16` (`0.187500`) | `9/16` (`0.562500`) |

| McNemar Comparison | `a_only` | `b_only` | `disc` | `underpowered (<6)` | `p_two_sided` | `sig (0.05)` |
|---|---:|---:|---:|---|---|---|
| `A1_strict_vs_A0` | 3 | 3 | 6 | `false` | `1/1` (`1.000000`) | `false` |
| `A1_sensitive_vs_A0` | 6 | 3 | 9 | `false` | `65/128` (`0.507813`) | `false` |
| `A1_strict_vs_B_regex` | 1 | 1 | 2 | `true` | `1/1` (`1.000000`) | `false` |
| `A1_5_probe_vs_A1_strict` | 2 | 0 | 2 | `true` | `1/2` (`0.500000`) | `false` |

*(Note: Unlike `v5`, `B_diff_regex` here is strictly generic and frozen pre-scoring; because `score_v6.py` checked present lines of full file blobs via GraphQL rather than raw patch hunks, `B_diff_regex` serves as a static file-level generic-token baseline.)*
