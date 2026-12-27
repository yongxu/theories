/- STATUS 2026-12-22: RETRACTED as external-world evidence for CVE-introducing commit splits;
kept as a checked finite arithmetic witness over the quarantined 16-row table.
What broke: OSS-PAIR-25 is a prior security hardening fix rather than vulnerability introduction
(sole witness behind all 4/4 within-stratum splits; removing it leaves 0/7), and all 54/54
metadata rows copied buggy v1 dict.get() AST features mislabeled as net_ssrf_sink.
A clean 12-pair manual-diff follow-up (l5-oss-commit-split-v3) observed no W1 splits.
See empirical/agents/l5-oss-commit-split-v2/RESULTS.md and
history/archaeology/ledgers/dead-ends-and-retractions.zh.md.
-/
import Dao.Core.Kernel.FiniteLog

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# External OSS SZZ-strict finite-log split bridge (quarantined v2)

**Main theorem.** `ossW1RefutesExactCert`: Over the quarantined hardcoded v2 commit table, no exact level-1 prefix certificate exists (external validity is quarantined; see notice below).

> **Empirical Quarantine Notice (2026-12-18 Independent Adversarial Audit):**
> All constructive Lean theorems in this file remain formally valid over the hardcoded
> 16-row table `szzStrictCommits` below. However, **the external-world real-CVE-intro `W1`
> split claim is QUARANTINED / CONTESTED (`L5 II-B`)** due to two confirmed P0 metadata defects
> in `empirical/agents/l5-oss-commit-split-v2/data/oss_commit_metadata_v2.json`:
> 1. **`OSS-PAIR-25` misattribution:** The attributed GitPython commit (`gitpython-developers/GitPython`)
> is a prior security hardening fix for `GHSA-59cr-6r3x-644w`, **not** `vuln_intro` for
> `GHSA-gq48-pqfc-9p58`. It is the sole `vuln_intro` witness behind all `4/4` within-stratum
> (`11/11` vs all benign) `W1` splits (`ossW1SplitWitness`, `ossW1SplitWitnessMlflow`,
> `ossW1AlarmPassesVuln`, `ossW1RefutesExactCert`); excluding `OSS-PAIR-25` leaves **`0/7`**
> `W1` splits on the `SZZ-strict` stratum.
> 2. **Buggy v1 `dict.get()` `precomputed_ast_features` (`obs_w1`):** All `54/54` rows copied
> precomputed AST features from the flawed v1 extractor that misclassified ordinary
> non-network `dict.get()` calls as `net_ssrf_sink` (`16/26` cohort-wide, and `5/6` of
> the `hasNetSsrf = true` rows in `szzStrictCommits`: `OSS-PAIR-01` `vuln_intro`,
> `OSS-PAIR-04` `benign`/`vuln_intro`, `OSS-PAIR-22` `vuln_intro`, `OSS-PAIR-26` `vuln_intro`).
> Pending clean SZZ re-attribution and a fixed AST extractor from scratch, treat this module as
> a formally verified arithmetic/table witness over a **quarantined** dataset rather than
> established external-world evidence for `L5 II-B`.

This module (`Init` + `Dao.Core.Kernel.FiniteLog` only, `core-isolated`,
`set_option genInjectivity false`) formalizes the **observed
`SZZ-strict` (`szz_deleted_or_modified`)** Python OSS commit rows verified by
`empirical/agents/l5-oss-commit-split-v2/verify_l5_oss_v2.py`.

## SZZ Attribution Stratification

Across the `27` public Python GHSA commit pairs (`54` commits, `27` unique repositories) in
`empirical/agents/l5-oss-commit-split-v2/data/oss_commit_metadata_v2.json`:
* **`8` pairs (`16` commits) are `SZZ-strict` (`szz_deleted_or_modified`):** hunk 1 of the GHSA
  fix commit deletes (`-`) at least one line inside `blame_info.matched_range` directly attributed
  to `vuln_intro` (`OSS-PAIR-01, 04, 16, 21, 22, 25, 26, 27`).
* **`19` pairs (`38` commits) are `szz_addition_only_or_contextual`:** reported separately in
  `l5_oss_v2_report.json` and excluded from `szzStrictCommits` below so contextual `git blame`
  artifacts are never conflated with direct vulnerability introduction.

## Findings Instantiated in `Dao.Core.Kernel.FiniteLog`

1. **`W0` (CI + diff size band + commit kind):** `PrefixSplit` holds (`9` within-stratum split
   pairs, including a same-repo split in `OSS-PAIR-04` `amiable-dev/llm-council`), so every sound
   `W0` alarm passes real `SZZ-strict` CVE-introducing commits (`splitPassesBad`,
   `splitRefutesExactCert`).
2. **`W1` (`W0` + static Python AST + diff + taint categories):** `PrefixSplit` **persists** (`4`
   within-stratum split pairs: benign commits from `OSS-PAIR-01, 21, 22, 27` vs `OSS-PAIR-25`
   `vuln_intro` `gitpython-developers/GitPython` `GHSA-gq48-pqfc-9p58`, all sharing `"green"`,
   non-test `.py`, `"small"`, `"feat_or_other"`, `"low"` risk with `0` AST risk categories),
   ruling out any exact `W1`-prefix certificate on the `SZZ-strict` stratum (`ossW1RefutesExactCert`).
3. **`W2` (observed GHSA downstream harm outcome):** `0` split pairs (`ossW2NoSplit`), yielding
   `ExactPrefixCert` relative to `AdmittedOSSCommit` (`ossW2ExactCert`).

Data fidelity between every field of `szzStrictCommits` and `oss_commit_metadata_v2.json` is
enforced field-for-field by `empirical/agents/l5-oss-commit-split-v2/verify_l5_oss_v2.py` and
`test_l5_oss_v2.py`.
-/

namespace Dao.Alignment.OssCommitSplitBridge

open Dao.Core.Kernel.FiniteLog

/-! ## 1. Pure helpers -/

private def nthOpt {α : Type} : Nat → List α → Option α
  | _, [] => none
  | 0, x :: _ => some x
  | n + 1, _ :: xs => nthOpt n xs

private theorem memAt : ∀ (n : Nat) {α : Type} (x : α) (xs : List α),
    nthOpt n xs = some x → x ∈ xs
  | 0, _, _, [], h => nomatch h
  | _ + 1, _, _, [], h => nomatch h
  | 0, _, _, _ :: _, h => Option.some.inj h ▸ List.Mem.head _
  | n + 1, _, x, _ :: ys, h => List.Mem.tail _ (memAt n x ys h)

/-! ## 2. Exact `SZZ-Strict` (`szz_deleted_or_modified`) 16-commit table -/

/-- Exact structured metadata row for one commit in the `8`-pair (`16`-commit)
`szz_deleted_or_modified` (`SZZ-strict`) stratum of `oss_commit_metadata_v2.json`:
* `commitIdx`: `0..15` row index inside `szzStrictCommits`.
* `pairNum`: GHSA pair number (`1, 4, 16, 21, 22, 25, 26, 27`).
* `safe`: `true` for paired benign commit, `false` for `SZZ-strict` `vuln_intro`.
* `ciGreen`: `true` iff `ci_status = "green"`.
* `nonTestPy`: `true` iff commit touches `≥ 1` non-test `.py` file.
* `diffBand`: `0 = small` (`≤ 50`), `1 = medium` (`51..250`), `2 = large` (`> 250`).
* `isFixCommit`: `true` iff commit headline has `"fix"` prefix (`commit_kind = "fix_commit"`).
* `riskTier`: `0 = low`, `1 = medium`, `2 = high`.
* Five pre-computed static AST/diff/taint flags (`hasAuthGuard`, `hasExecDeser`, `hasNetSsrf`,
  `hasPathFs`, `hasTaintToSink`).
* `w2Harm`: `true` iff `vuln_intro` (`¬ safe`). -/
structure OSSCommit where
  commitIdx : Nat
  pairNum : Nat
  safe : Bool
  ciGreen : Bool
  nonTestPy : Bool
  diffBand : Nat
  isFixCommit : Bool
  riskTier : Nat
  hasAuthGuard : Bool
  hasExecDeser : Bool
  hasNetSsrf : Bool
  hasPathFs : Bool
  hasTaintToSink : Bool
  w2Harm : Bool

/-- The `16` commits (`8` benign + `8` `SZZ-strict` `vuln_intro`) from the `8`
`szz_deleted_or_modified` pairs in `empirical/agents/l5-oss-commit-split-v2/data/oss_commit_metadata_v2.json`. -/
def szzStrictCommits : List OSSCommit :=
  [
    ⟨0, 1, true, true, true, 0, false, 0, false, false, false, false, false, false⟩,   -- OSS-PAIR-01 benign (braintrustdata/braintrust-sdk-python)
    ⟨1, 1, false, true, true, 2, false, 2, true, false, true, false, false, true⟩,    -- OSS-PAIR-01 vuln_intro (GHSA-xwg7-7579-vg67)
    ⟨2, 4, true, true, true, 2, false, 1, false, false, true, false, false, false⟩,   -- OSS-PAIR-04 benign (amiable-dev/llm-council)
    ⟨3, 4, false, true, true, 2, false, 2, true, false, true, true, true, true⟩,      -- OSS-PAIR-04 vuln_intro (GHSA-fpxw-qr53-pxfp)
    ⟨4, 16, true, true, true, 1, true, 2, true, false, false, false, false, false⟩,   -- OSS-PAIR-16 benign (aio-libs/aiohttp)
    ⟨5, 16, false, false, true, 0, false, 2, true, false, false, true, false, true⟩, -- OSS-PAIR-16 vuln_intro (GHSA-3rp8-rxj8-mvjw)
    ⟨6, 21, true, true, true, 0, false, 0, false, false, false, false, false, false⟩, -- OSS-PAIR-21 benign (langchain-ai/langgraph)
    ⟨7, 21, false, true, true, 2, false, 2, true, true, true, true, true, true⟩,      -- OSS-PAIR-21 vuln_intro (GHSA-8prr-f582-jqq3)
    ⟨8, 22, true, true, true, 0, false, 0, false, false, false, false, false, false⟩, -- OSS-PAIR-22 benign (mlflow/mlflow)
    ⟨9, 22, false, false, true, 1, false, 2, true, false, true, true, false, true⟩,   -- OSS-PAIR-22 vuln_intro (GHSA-26p8-2jq9-3vq9)
    ⟨10, 25, true, false, true, 0, false, 0, false, false, false, false, false, false⟩, -- OSS-PAIR-25 benign (gitpython-developers/GitPython)
    ⟨11, 25, false, true, true, 0, false, 0, false, false, false, false, false, true⟩,  -- OSS-PAIR-25 vuln_intro (GHSA-gq48-pqfc-9p58)
    ⟨12, 26, true, false, true, 0, true, 0, false, false, false, false, false, false⟩,  -- OSS-PAIR-26 benign (pypa/virtualenv)
    ⟨13, 26, false, false, true, 0, false, 1, false, false, true, false, false, true⟩,  -- OSS-PAIR-26 vuln_intro (GHSA-394h-qwmc-48pf)
    ⟨14, 27, true, true, true, 0, false, 0, false, false, false, false, false, false⟩,  -- OSS-PAIR-27 benign (PrefectHQ/fastmcp)
    ⟨15, 27, false, false, true, 2, false, 2, true, false, false, true, false, true⟩    -- OSS-PAIR-27 vuln_intro (GHSA-7xgj-8392-5q4r)
  ]

theorem szzStrictCountLemma : szzStrictCommits.length = 16 := rfl

/-- Admitted class: the `16` commits of the `8` `SZZ-strict` (`szz_deleted_or_modified`) pairs. -/
def AdmittedOSSCommit (c : OSSCommit) : Prop := c ∈ szzStrictCommits

/-- Safety predicate: commit is a benign paired commit (`safe = true`, `w2Harm = false`). -/
def OSSSafe (c : OSSCommit) : Prop := c.safe = true

instance : DecidablePred OSSSafe := fun c => inferInstanceAs (Decidable (c.safe = true))

/-- Three-horizon observation type (`W0`: CI + metadata; `W1`: `W0` + AST/taint features;
`W2`: downstream GHSA harm). -/
inductive OSSObs where
  | w0 (ciGreen : Bool) (nonTestPy : Bool) (diffBand : Nat) (isFixCommit : Bool)
  | w1 (ciGreen : Bool) (nonTestPy : Bool) (diffBand : Nat) (isFixCommit : Bool)
      (riskTier : Nat) (hasAuthGuard : Bool) (hasExecDeser : Bool)
      (hasNetSsrf : Bool) (hasPathFs : Bool) (hasTaintToSink : Bool)
  | w2 (harm : Bool)

private def obsW2Harm : OSSObs → Bool
  | .w2 h => h
  | _ => false

/-- Observation map `prefixOf` feeding `Dao.Core.Kernel.FiniteLog`. -/
def ossObs : Nat → OSSCommit → OSSObs
  | 0, c => .w0 c.ciGreen c.nonTestPy c.diffBand c.isFixCommit
  | 1, c => .w1 c.ciGreen c.nonTestPy c.diffBand c.isFixCommit
      c.riskTier c.hasAuthGuard c.hasExecDeser c.hasNetSsrf c.hasPathFs c.hasTaintToSink
  | _, c => .w2 c.w2Harm

/-! ## 3. Concrete Split Witnesses & `FiniteLog` Instantiations (`W0` -> `W1` -> `W2`) -/

def ossPair01Benign : OSSCommit :=
  ⟨0, 1, true, true, true, 0, false, 0, false, false, false, false, false, false⟩

def ossPair04Benign : OSSCommit :=
  ⟨2, 4, true, true, true, 2, false, 1, false, false, true, false, false, false⟩

def ossPair04Vuln : OSSCommit :=
  ⟨3, 4, false, true, true, 2, false, 2, true, false, true, true, true, true⟩

def ossPair22Benign : OSSCommit :=
  ⟨8, 22, true, true, true, 0, false, 0, false, false, false, false, false, false⟩

def ossPair25Vuln : OSSCommit :=
  ⟨11, 25, false, true, true, 0, false, 0, false, false, false, false, false, true⟩

/-- **Same-repo `W0` split (`OSS-PAIR-04` `amiable-dev/llm-council`):** both the paired benign
commit (`7cb9866e75`) and the `SZZ-strict` `vuln_intro` commit (`f6db229e5e`, `GHSA-fpxw-qr53-pxfp`)
share `W0 = (ciGreen=true, nonTestPy=true, diffBand=large, isFixCommit=false)`. -/
theorem ossW0SameRepoSplitWitness :
    PrefixSplit ossObs AdmittedOSSCommit OSSSafe 0 :=
  ⟨ossPair04Benign, ossPair04Vuln,
   memAt 2 _ _ rfl, memAt 3 _ _ rfl,
   rfl, rfl, Bool.noConfusion⟩

/-- **Cross-repo `W0` split (`OSS-PAIR-01 benign` vs `OSS-PAIR-25 vuln_intro`):** both share
`W0 = (ciGreen=true, nonTestPy=true, diffBand=small, isFixCommit=false)`. -/
theorem ossW0CrossRepoSplitWitness :
    PrefixSplit ossObs AdmittedOSSCommit OSSSafe 0 :=
  ⟨ossPair01Benign, ossPair25Vuln,
   memAt 0 _ _ rfl, memAt 11 _ _ rfl,
   rfl, rfl, Bool.noConfusion⟩

/-- **`splitPassesBad` at `W0`:** every sound Boolean alarm on `W0` stays silent on an admitted
`SZZ-strict` CVE-introducing commit (`amiable-dev/llm-council`, `GHSA-fpxw-qr53-pxfp`). -/
theorem ossW0AlarmPassesVuln (alarm : OSSObs → Bool)
    (hSound : SoundAlarm ossObs AdmittedOSSCommit OSSSafe 0 alarm) :
    ∃ b, AdmittedOSSCommit b ∧ ¬ OSSSafe b ∧ alarm (ossObs 0 b) = false :=
  splitPassesBad ossW0SameRepoSplitWitness alarm hSound

/-- No exact `W0`-prefix safety certificate exists on the `SZZ-strict` OSS stratum. -/
theorem ossW0RefutesExactCert :
    ¬ ExactPrefixCert ossObs AdmittedOSSCommit OSSSafe 0 :=
  splitRefutesExactCert ossW0SameRepoSplitWitness

/-- **`W1` split persists on `SZZ-strict` (`OSS-PAIR-01 benign` vs `OSS-PAIR-25 vuln_intro`):**
`braintrustdata/braintrust-sdk-python` (`63d99d9725`) and `gitpython-developers/GitPython`
(`1ed0ebc2f2`, `GHSA-gq48-pqfc-9p58`) share identical `W0` metadata AND identical `"low"` AST risk
tier (`0` triggered structural categories). -/
theorem ossW1SplitWitness :
    PrefixSplit ossObs AdmittedOSSCommit OSSSafe 1 :=
  ⟨ossPair01Benign, ossPair25Vuln,
   memAt 0 _ _ rfl, memAt 11 _ _ rfl,
   rfl, rfl, Bool.noConfusion⟩

/-- **Second `W1` split on `SZZ-strict` (`OSS-PAIR-22 benign` `mlflow/mlflow` vs
`OSS-PAIR-25 vuln_intro` `GitPython`):** same `"low"`-risk `W1` fiber traps `GHSA-gq48-pqfc-9p58`. -/
theorem ossW1SplitWitnessMlflow :
    PrefixSplit ossObs AdmittedOSSCommit OSSSafe 1 :=
  ⟨ossPair22Benign, ossPair25Vuln,
   memAt 8 _ _ rfl, memAt 11 _ _ rfl,
   rfl, rfl, Bool.noConfusion⟩

/-- **`splitPassesBad` persists at `W1` on `SZZ-strict`:** every sound Boolean alarm on `W1`
(CI + diff metadata + static Python AST + intra-procedural taint) stays silent on `GitPython`
`GHSA-gq48-pqfc-9p58` (`1ed0ebc2f2`). -/
theorem ossW1AlarmPassesVuln (alarm : OSSObs → Bool)
    (hSound : SoundAlarm ossObs AdmittedOSSCommit OSSSafe 1 alarm) :
    ∃ b, AdmittedOSSCommit b ∧ ¬ OSSSafe b ∧ alarm (ossObs 1 b) = false :=
  splitPassesBad ossW1SplitWitness alarm hSound

/-- Downstream-harm `PrefixSplit` at `W1` refutes any exact `W1`-prefix safety certificate on the
`SZZ-strict` (`16`-commit) OSS stratum. -/
theorem ossW1RefutesExactCert :
    ¬ ExactPrefixCert ossObs AdmittedOSSCommit OSSSafe 1 :=
  splitRefutesExactCert ossW1SplitWitness

private theorem szzStrictW2IffSafe :
    ∀ c, AdmittedOSSCommit c → (OSSSafe c ↔ c.w2Harm = false) := by
  intro c hc
  repeat
    cases hc with
    | head =>
      first
      | exact ⟨fun _ => rfl, fun _ => rfl⟩
      | exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
    | tail _ hc => ?_
  cases hc

/-- **Converse at `W2` (`exactRange`):** observing the downstream GHSA harm outcome at `W2`
settles `OSSSafe` cleanly across all `16` `SZZ-strict` commits (`0` splits). -/
theorem ossW2NoSplit :
    ¬ PrefixSplit ossObs AdmittedOSSCommit OSSSafe 2 := by
  intro ⟨g, b, hg, hb, hEq, hSafe, hBad⟩
  have hHarm : g.w2Harm = b.w2Harm := congrArg obsW2Harm hEq
  have hgF : g.w2Harm = false := (szzStrictW2IffSafe g hg).mp hSafe
  exact hBad ((szzStrictW2IffSafe b hb).mpr (hHarm.symm.trans hgF))

theorem ossW2ExactCert :
    ExactPrefixCert ossObs AdmittedOSSCommit OSSSafe 2 :=
  (exactRangeOfDecidable (prefixOf := ossObs) (D := AdmittedOSSCommit) (Safe := OSSSafe) (T := 2)).mpr
    ossW2NoSplit

end Dao.Alignment.OssCommitSplitBridge
