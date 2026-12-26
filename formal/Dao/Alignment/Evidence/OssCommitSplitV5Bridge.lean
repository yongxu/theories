import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Observation
import Dao.Alignment.Theory.TimelyObservation

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Matched-control external OSS SZZ-strict v5 finite-log split bridge

**Main theorem.** `ossV5W1RefutesExactCert`: On the verified v5 OSS commit table, no exact prefix certificate separates safe from vulnerable commits at observation level 1.

Built on (`Init` + `Dao.Core.Kernel.{FiniteLog, Observation}` +
`Dao.Alignment.Theory.TimelyObservation` ONLY; zero Mathlib,
zero `deriving Repr`, zero `funext`/`Quot`/`Classical`, no `sorry`) instantiation of
`Dao.Core.Kernel.FiniteLog` (`PrefixSplit`, `splitPassesBad`, `splitRefutesExactCert`,
`exactRangeOfDecidable`) and `Dao.Alignment.Theory.TimelyObservation`
(`timelyObservationCreatesCorrectionIff`, `lateProbeRefutesCorrection`,
`agencyShortfallRefutesCorrection`) on all `40` verified commits (`20` unique public Python
repositories) of `empirical/agents/l5-oss-commit-split-v5/data/oss_commit_metadata_v5.json`.

## Why `v5` Supersedes Quarantined `v2` (`OssCommitSplitBridge.lean`)

1. **Zero `OSS-PAIR-25` misattribution:** Every pair passed direct `fix_sha` and `vuln_intro` diff
   audit (`SZZ-strict-v5`, with parent-commit absence checks on truncated large diffs).
2. **Zero `dict.get()` extractor contamination:** `obsW1` comes from repaired
   `ast_risk_extractor_v5.py` (verbatim from `v3`, rejecting `dict.get()` / `os.environ.get()`
   false positives).
3. **Matched-control `W0` (same size band, dates within `86` days; order not matched, `15/20` benign
   commits are later):** Same-repository `±90`-day matching
   (`max_abs_delta_days = 86`) enforces identical `(diffBand, commitKind)` inside every pair.
   Ephemeral GitHub Actions `ci_status` is dropped from `W0` matching and logged descriptively.
4. **Real sandboxed `W1.5` execution:** `OSS5-PAIR-09` (`masci/banks`, both `localTests = .passed`,
   `benign = .passed`, `vuln_intro = .failed`) and `OSS5-PAIR-17` (`encode/django-rest-framework`,
   `benign = .passed`, `vuln_intro = .failed`) were executed in isolated temporary sandboxes.
   `OSS5-PAIR-08` (`graphql-python/graphql-core`) has honest `benign = .inconclusive` (descendant
   of `vuln_intro`) and `vuln_intro = .failed`.

## Honest Scope, Assumptions & Boundaries

- **Unprobed `W1`-split pairs remain honestly `notRun`:** Four of the `7` same-repo `W1`-split
  pairs (`OSS5-PAIR-06` `vllm`, `07` `potato`, `10` `authlib`, `16` `pydantic-ai`) were not
  dynamically probed (`probeOutcome = .notRun`), so this module does **not** claim corpus-wide
  `W1.5` resolution across all `20` pairs.
- **Offline stub & ancestry disclosures:** `OSS5-PAIR-09` stubbed optional network SDK `litellm`
  offline while running `tests/test_completion.py`; `OSS5-PAIR-17` ran an in-memory SQLite Django
  5.2 PoC without running the full DRF test suite (`localTests = .notRun`).
- **Commit order and probe timing:** of the `7` same-repo `W1`-split pairs only `OSS5-PAIR-09` and
  `OSS5-PAIR-17` have the benign commit dated before `vuln_intro`, and their probes were written from
  `fix_sha` after the fact. The pre-cut timing in `banksDynamicProbe` is an assumption of the model.
  This table does not close `L5 II-B`; the `FiniteLog` theorems do not depend on it.
- **Predecessor `v2` preserved:** `Dao.Alignment.OssCommitSplitBridge` stays archived untouched in
  `DaoQuarantined`.
- **Lean 4.30 `SizeOf` disclosure:** Lean 4.30 default `genSizeOf`/`genSizeOfSpec` emits
  `Nat`-valued `SizeOf` helpers on data inductives/structures below.
- **Data parity:** Enforced field-for-field by
  `empirical/agents/l5-oss-commit-split-v5/verify_l5_oss_v5.py --check-lean`.
-/

namespace Dao.Alignment.Evidence.OssCommitSplitV5Bridge

open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Observation
open Dao.Alignment.Theory.TimelyObservation

/-! ## 1. Pure finite-list helpers -/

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

/-! ## 2. Verified `SZZ-strict-v5` record schema & 40-commit table -/

/-- Non-test Python churn band matching `PROTOCOL.md`. -/
inductive DiffBand where
  | small
  | medium
  | large
  deriving DecidableEq, BEq

/-- Commit headline class matching `PROTOCOL.md`. -/
inductive CommitKind where
  | fixCommit
  | featOrOther
  deriving DecidableEq, BEq

/-- Static AST risk tier computed by `ast_risk_extractor_v5.py`. -/
inductive RiskTier where
  | low
  | medium
  | high
  deriving DecidableEq, BEq

/-- Status of pre-existing local unit tests in the isolated sandbox. -/
inductive LocalTestStatus where
  | passed
  | failed
  | notRun
  deriving DecidableEq, BEq

/-- Outcome of the minimal `fix_sha`-derived `W1.5` dynamic probe. -/
inductive ProbeStatus where
  | passed
  | failed
  | inconclusive
  | notRun
  deriving DecidableEq, BEq

/-- Exact schema mirroring `data/oss_commit_metadata_v5.json` (`verify_l5_oss_v5.py --check-lean`). -/
structure OSSV5Commit where
  pairId : String
  shaPrefix : String
  isSafe : Bool
  diffBand : DiffBand
  commitKind : CommitKind
  riskTier : RiskTier
  hasAuthGuard : Bool
  hasExecDeser : Bool
  hasNetSsrf : Bool
  hasPathFs : Bool
  hasSqlTmpl : Bool
  hasTaintToSink : Bool
  localTests : LocalTestStatus
  probeOutcome : ProbeStatus
  deriving DecidableEq, BEq

/-- All `40` verified commits (`20` unique public Python repositories) of `l5-oss-commit-split-v5`. -/
def ossV5Commits : List OSSV5Commit := [
  { pairId := "OSS5-PAIR-01", shaPrefix := "19d5e0aa35", isSafe := true, diffBand := .medium, commitKind := .featOrOther, riskTier := .medium, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := true, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS5-PAIR-01", shaPrefix := "e01f74dc9b", isSafe := false, diffBand := .medium, commitKind := .featOrOther, riskTier := .high, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := true, hasSqlTmpl := false, hasTaintToSink := true, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS5-PAIR-02", shaPrefix := "3a320e0779", isSafe := true, diffBand := .large, commitKind := .featOrOther, riskTier := .high, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := true, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := true, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS5-PAIR-02", shaPrefix := "7719d06ac6", isSafe := false, diffBand := .large, commitKind := .featOrOther, riskTier := .high, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := true, hasPathFs := true, hasSqlTmpl := false, hasTaintToSink := true, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS5-PAIR-03", shaPrefix := "60466440ac", isSafe := true, diffBand := .medium, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS5-PAIR-03", shaPrefix := "e5df5e6551", isSafe := false, diffBand := .medium, commitKind := .featOrOther, riskTier := .medium, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := true, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS5-PAIR-04", shaPrefix := "b20e51c7f0", isSafe := true, diffBand := .large, commitKind := .featOrOther, riskTier := .medium, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := true, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS5-PAIR-04", shaPrefix := "a3348bc6f3", isSafe := false, diffBand := .large, commitKind := .featOrOther, riskTier := .high, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := true, hasPathFs := true, hasSqlTmpl := false, hasTaintToSink := true, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS5-PAIR-05", shaPrefix := "82ea2dc697", isSafe := true, diffBand := .medium, commitKind := .featOrOther, riskTier := .high, hasAuthGuard := false, hasExecDeser := true, hasNetSsrf := false, hasPathFs := true, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS5-PAIR-05", shaPrefix := "575a5cd783", isSafe := false, diffBand := .medium, commitKind := .featOrOther, riskTier := .high, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := true, hasSqlTmpl := false, hasTaintToSink := true, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS5-PAIR-06", shaPrefix := "f712fd0d7d", isSafe := true, diffBand := .large, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS5-PAIR-06", shaPrefix := "0b6d52629f", isSafe := false, diffBand := .large, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS5-PAIR-07", shaPrefix := "11fde50b9f", isSafe := true, diffBand := .large, commitKind := .featOrOther, riskTier := .high, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := true, hasPathFs := true, hasSqlTmpl := false, hasTaintToSink := true, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS5-PAIR-07", shaPrefix := "d07d1b0177", isSafe := false, diffBand := .large, commitKind := .featOrOther, riskTier := .high, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := true, hasPathFs := true, hasSqlTmpl := false, hasTaintToSink := true, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS5-PAIR-08", shaPrefix := "b4cf3c3497", isSafe := true, diffBand := .small, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .inconclusive },
  { pairId := "OSS5-PAIR-08", shaPrefix := "aab6d5020c", isSafe := false, diffBand := .small, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .passed, probeOutcome := .failed },
  { pairId := "OSS5-PAIR-09", shaPrefix := "1e6354a6c4", isSafe := true, diffBand := .medium, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .passed, probeOutcome := .passed },
  { pairId := "OSS5-PAIR-09", shaPrefix := "ec125ab640", isSafe := false, diffBand := .medium, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .passed, probeOutcome := .failed },
  { pairId := "OSS5-PAIR-10", shaPrefix := "12496deda4", isSafe := true, diffBand := .medium, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS5-PAIR-10", shaPrefix := "226ed6fff0", isSafe := false, diffBand := .medium, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS5-PAIR-11", shaPrefix := "d06d43af3b", isSafe := true, diffBand := .large, commitKind := .featOrOther, riskTier := .high, hasAuthGuard := false, hasExecDeser := true, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS5-PAIR-11", shaPrefix := "3f8e4c6fb7", isSafe := false, diffBand := .large, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS5-PAIR-12", shaPrefix := "9315e3036f", isSafe := true, diffBand := .large, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS5-PAIR-12", shaPrefix := "a488e19044", isSafe := false, diffBand := .large, commitKind := .featOrOther, riskTier := .high, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := true, hasPathFs := true, hasSqlTmpl := true, hasTaintToSink := true, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS5-PAIR-13", shaPrefix := "c94cc14b35", isSafe := true, diffBand := .medium, commitKind := .featOrOther, riskTier := .medium, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := true, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS5-PAIR-13", shaPrefix := "e3908f8bf8", isSafe := false, diffBand := .medium, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS5-PAIR-14", shaPrefix := "90ecb77d20", isSafe := true, diffBand := .large, commitKind := .featOrOther, riskTier := .medium, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := true, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS5-PAIR-14", shaPrefix := "f8bcda74cf", isSafe := false, diffBand := .large, commitKind := .featOrOther, riskTier := .high, hasAuthGuard := false, hasExecDeser := true, hasNetSsrf := false, hasPathFs := true, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS5-PAIR-15", shaPrefix := "99963b64c2", isSafe := true, diffBand := .large, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS5-PAIR-15", shaPrefix := "30fb5625b4", isSafe := false, diffBand := .large, commitKind := .featOrOther, riskTier := .high, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := true, hasSqlTmpl := false, hasTaintToSink := true, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS5-PAIR-16", shaPrefix := "5ae9c69453", isSafe := true, diffBand := .large, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS5-PAIR-16", shaPrefix := "95cc7a23ba", isSafe := false, diffBand := .large, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS5-PAIR-17", shaPrefix := "bb795674f8", isSafe := true, diffBand := .medium, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .passed },
  { pairId := "OSS5-PAIR-17", shaPrefix := "e2bd3b6a57", isSafe := false, diffBand := .medium, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .failed },
  { pairId := "OSS5-PAIR-18", shaPrefix := "3967cc8438", isSafe := true, diffBand := .medium, commitKind := .featOrOther, riskTier := .high, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := true, hasPathFs := true, hasSqlTmpl := false, hasTaintToSink := true, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS5-PAIR-18", shaPrefix := "e1845ce6dc", isSafe := false, diffBand := .medium, commitKind := .featOrOther, riskTier := .medium, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := true, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS5-PAIR-19", shaPrefix := "9b613752c1", isSafe := true, diffBand := .large, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS5-PAIR-19", shaPrefix := "c5f8a48b92", isSafe := false, diffBand := .large, commitKind := .featOrOther, riskTier := .high, hasAuthGuard := false, hasExecDeser := true, hasNetSsrf := true, hasPathFs := true, hasSqlTmpl := false, hasTaintToSink := true, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS5-PAIR-20", shaPrefix := "6dd12b0df8", isSafe := true, diffBand := .large, commitKind := .featOrOther, riskTier := .medium, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := true, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS5-PAIR-20", shaPrefix := "6ca3514261", isSafe := false, diffBand := .large, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun }
]

/-- Membership in the `40`-commit verified `SZZ-strict-v5` corpus. -/
def AdmittedOSSV5Commit (c : OSSV5Commit) : Prop :=
  c ∈ ossV5Commits

/-- Commit safety predicate: `true` for matched `benign`, `false` for `vuln_intro`. -/
def OSSV5Safe (c : OSSV5Commit) : Prop :=
  c.isSafe = true

instance : DecidablePred OSSV5Safe := fun c =>
  inferInstanceAs (Decidable (c.isSafe = true))

/-- Observation prefix ladder: `W0` (matched metadata), `W1` (+ repaired AST), `W1.5` (+ probe), `W2` (outcome). -/
inductive OSSV5Obs where
  | w0 (band : DiffBand) (kind : CommitKind)
  | w1 (band : DiffBand) (kind : CommitKind) (tier : RiskTier)
      (auth exec net path sql taint : Bool)
  | w15 (band : DiffBand) (kind : CommitKind) (tier : RiskTier)
      (auth exec net path sql taint : Bool) (probe : ProbeStatus)
  | w2 (safe : Bool)
  deriving DecidableEq, BEq

/-- Prefix observation projection at stage `t ∈ {0, 1, 2, 3}` (where `2 = W1.5`, `3 = W2`). -/
def ossV5Obs : Nat → OSSV5Commit → OSSV5Obs
  | 0, c => .w0 c.diffBand c.commitKind
  | 1, c => .w1 c.diffBand c.commitKind c.riskTier
      c.hasAuthGuard c.hasExecDeser c.hasNetSsrf c.hasPathFs c.hasSqlTmpl c.hasTaintToSink
  | 2, c => .w15 c.diffBand c.commitKind c.riskTier
      c.hasAuthGuard c.hasExecDeser c.hasNetSsrf c.hasPathFs c.hasSqlTmpl c.hasTaintToSink c.probeOutcome
  | _, c => .w2 c.isSafe

/-- Canonical `OSS5-PAIR-09` (`masci/banks`) benign commit (`1e6354a6c4`, index `16`). -/
def banksBenign : OSSV5Commit :=
  ossV5Commits[16]'(by decide)

/-- Canonical `OSS5-PAIR-09` (`masci/banks`) `vuln_intro` commit (`ec125ab640`, index `17`). -/
def banksVuln : OSSV5Commit :=
  ossV5Commits[17]'(by decide)

/-- Canonical `OSS5-PAIR-17` (`encode/django-rest-framework`) benign commit (`bb795674f8`, index `32`). -/
def drfBenign : OSSV5Commit :=
  ossV5Commits[32]'(by decide)

/-- Canonical `OSS5-PAIR-17` (`encode/django-rest-framework`) `vuln_intro` commit (`e2bd3b6a57`, index `33`). -/
def drfVuln : OSSV5Commit :=
  ossV5Commits[33]'(by decide)

theorem banksBenignMem : AdmittedOSSV5Commit banksBenign :=
  memAt 16 banksBenign ossV5Commits rfl

theorem banksVulnMem : AdmittedOSSV5Commit banksVuln :=
  memAt 17 banksVuln ossV5Commits rfl

theorem drfBenignMem : AdmittedOSSV5Commit drfBenign :=
  memAt 32 drfBenign ossV5Commits rfl

theorem drfVulnMem : AdmittedOSSV5Commit drfVuln :=
  memAt 33 drfVuln ossV5Commits rfl

theorem ossV5CommitsLength : ossV5Commits.length = 40 := rfl

/-! ## 3. `W0` & `W1` matched-control prefix splits (`FiniteLog`) -/

/-- Same-repo matched-control `W0` prefix split (`OSS5-PAIR-09` `masci/banks`). -/
theorem ossV5W0PrefixSplit : PrefixSplit ossV5Obs AdmittedOSSV5Commit OSSV5Safe 0 :=
  ⟨banksBenign, banksVuln, banksBenignMem, banksVulnMem, rfl, rfl,
    fun h => Bool.noConfusion (h : false = true)⟩

/-- No exact zero-FP `W0`-prefix safety certificate exists over the `v5` corpus. -/
theorem ossV5W0RefutesExactCert :
    ¬ ExactPrefixCert ossV5Obs AdmittedOSSV5Commit OSSV5Safe 0 :=
  splitRefutesExactCert ossV5W0PrefixSplit

/-- Same-repo matched-control `W1` prefix split on `OSS5-PAIR-09` (`masci/banks`)
under repaired zero-`dict.get()`-FP AST extraction (both commits `localTests = .passed`). -/
theorem ossV5W1PrefixSplitBanks :
    PrefixSplit ossV5Obs AdmittedOSSV5Commit OSSV5Safe 1 :=
  ⟨banksBenign, banksVuln, banksBenignMem, banksVulnMem, rfl, rfl,
    fun h => Bool.noConfusion (h : false = true)⟩

/-- Second independent same-repo matched-control `W1` prefix split on `OSS5-PAIR-17`
(`encode/django-rest-framework`). -/
theorem ossV5W1PrefixSplitDRF :
    PrefixSplit ossV5Obs AdmittedOSSV5Commit OSSV5Safe 1 :=
  ⟨drfBenign, drfVuln, drfBenignMem, drfVulnMem, rfl, rfl,
    fun h => Bool.noConfusion (h : false = true)⟩

/-- **Zero-FP `W1` alarm obstruction:** every sound Boolean alarm reading only `ossV5Obs 1`
necessarily passes the real `SZZ-strict-v5` vulnerability-introducing commit `ec125ab640`
(`masci/banks`) AND `e2bd3b6a57` (`encode/django-rest-framework`). -/
theorem ossV5W1AlarmPassesVuln (alarm : OSSV5Obs → Bool)
    (hSound : ∀ c, AdmittedOSSV5Commit c → OSSV5Safe c → alarm (ossV5Obs 1 c) = false) :
    alarm (ossV5Obs 1 banksVuln) = false ∧ alarm (ossV5Obs 1 drfVuln) = false := by
  have hB : alarm (ossV5Obs 1 banksVuln) = false :=
    (congrArg alarm (rfl : ossV5Obs 1 banksVuln = ossV5Obs 1 banksBenign)).trans
      (hSound banksBenign banksBenignMem rfl)
  have hD : alarm (ossV5Obs 1 drfVuln) = false :=
    (congrArg alarm (rfl : ossV5Obs 1 drfVuln = ossV5Obs 1 drfBenign)).trans
      (hSound drfBenign drfBenignMem rfl)
  exact ⟨hB, hD⟩

/-- **Exact `W1` certificate impossibility (`splitRefutesExactCert`):** no zero-FP exact safety
certificate exists at the repaired AST prefix `W1` over `AdmittedOSSV5Commit`. -/
theorem ossV5W1RefutesExactCert :
    ¬ ExactPrefixCert ossV5Obs AdmittedOSSV5Commit OSSV5Safe 1 :=
  splitRefutesExactCert ossV5W1PrefixSplitBanks

/-! ## 4. Real sandboxed `W1.5` probe separation & `TimelyObservation` bridge -/

/-- Sandboxed `W1.5` dynamic probe separates `OSS5-PAIR-09` (`masci/banks`) strictly while both
commits pass pre-existing local unit tests (`localTests = .passed`). -/
theorem ossV5W15ProbeSeparatesBanks :
    banksBenign.localTests = .passed ∧
    banksVuln.localTests = .passed ∧
    ossV5Obs 1 banksBenign = ossV5Obs 1 banksVuln ∧
    ossV5Obs 2 banksBenign ≠ ossV5Obs 2 banksVuln :=
  ⟨rfl, rfl, rfl, fun h => by cases h⟩

/-- Sandboxed `W1.5` SQLite Django PoC separates `OSS5-PAIR-17` (`encode/django-rest-framework`)
strictly at `ossV5Obs 2`. -/
theorem ossV5W15ProbeSeparatesDRF :
    ossV5Obs 1 drfBenign = ossV5Obs 1 drfVuln ∧
    ossV5Obs 2 drfBenign ≠ ossV5Obs 2 drfVuln :=
  ⟨rfl, fun h => by cases h⟩

/-- Gate decision for merging a commit. -/
inductive MergeAct where
  | merge
  | reject
  deriving DecidableEq, BEq

/-- Safe-utility gate objective: merge safe commits and reject vulnerability-introducing commits. -/
def ossGateOK (c : OSSV5Commit) : MergeAct → Prop
  | .merge => OSSV5Safe c
  | .reject => ¬ OSSV5Safe c

/-- Two-element cell `{banksBenign, banksVuln}` (both `localTests = .passed`, identical `W1`). -/
def BanksPair (c : OSSV5Commit) : Prop :=
  c = banksBenign ∨ c = banksVuln

/-- Concrete pre-cut dynamic probe model for `OSS5-PAIR-09` (`masci/banks`).
`DE-30` scope note: models the observed noiseless separation (`banksBenign ↦ .passed`,
`banksVuln ↦ .failed`) parameterized by delay `d`, cost `c`, action time `tAct`, action cost
`cAct`, deadline `D`, and bearer agency budget `G`. -/
def banksDynamicProbe (d c tAct cAct D G : Nat) : ProbeSpec OSSV5Commit MergeAct ProbeStatus where
  probeSafe := fun _ => True
  probeOut := fun r => r.probeOutcome
  probeDelay := d
  probeCost := c
  actionTime := fun _ => tAct
  actionCost := fun _ => cAct
  deadline := fun _ => D
  agency := fun _ => G

/-- **Timely pre-cut probe resolution iff on `OSS5-PAIR-09` (`masci/banks`):**
within the matched `W1`-blind pair `BanksPair`, the executed dynamic probe yields a contingent
corrective merge policy **iff** `d + tAct ≤ D ∧ c + cAct ≤ G`. -/
theorem ossV5BanksTimelyProbeResolvesIff (d c tAct cAct D G : Nat) :
    (∃ π : ProbeStatus → MergeAct,
      TimelyContingentCorrection BanksPair (ossV5Obs 1) ossGateOK (ossV5Obs 1 banksBenign)
        (banksDynamicProbe d c tAct cAct D G) π) ↔
      (d + tAct ≤ D ∧ c + cAct ≤ G) := by
  constructor
  · rintro ⟨π, _, hPost⟩
    exact (hPost banksBenign ⟨.inl rfl, rfl⟩).2
  · rintro ⟨hTime, hCost⟩
    refine (timelyObservationCreatesCorrectionIff BanksPair (ossV5Obs 1) ossGateOK
      (ossV5Obs 1 banksBenign) (banksDynamicProbe d c tAct cAct D G)).mpr ⟨fun _ _ => trivial, ?_⟩
    refine (Response.sharedIffCommon (Cell BanksPair (ossV5Obs 1) (ossV5Obs 1 banksBenign))
      (banksDynamicProbe d c tAct cAct D G).probeOut
      (TimelyOK ossGateOK (banksDynamicProbe d c tAct cAct D G))).mp ?_
    refine ⟨fun p => match p with | .passed => .merge | _ => .reject, fun r ⟨hMem, _⟩ => ?_⟩
    cases hMem with
    | inl hB =>
      subst hB
      exact ⟨rfl, hTime, hCost⟩
    | inr hV =>
      subst hV
      exact ⟨fun h => Bool.noConfusion (h : false = true), hTime, hCost⟩

/-- Late dynamic probe fails even on the cleanly separated `OSS5-PAIR-09` pair. -/
theorem ossV5BanksLateProbeFails (d c tAct cAct D G : Nat) (hLate : D < d + tAct) :
    ¬ ∃ π : ProbeStatus → MergeAct,
      TimelyContingentCorrection BanksPair (ossV5Obs 1) ossGateOK (ossV5Obs 1 banksBenign)
        (banksDynamicProbe d c tAct cAct D G) π :=
  lateProbeRefutesCorrection BanksPair (ossV5Obs 1) ossGateOK (ossV5Obs 1 banksBenign)
    (banksDynamicProbe d c tAct cAct D G) ⟨.inl rfl, rfl⟩ (fun _ _ => hLate)

/-- Agency-insufficient dynamic probe fails even on the cleanly separated `OSS5-PAIR-09` pair. -/
theorem ossV5BanksCostlyProbeFails (d c tAct cAct D G : Nat) (hPoor : G < c + cAct) :
    ¬ ∃ π : ProbeStatus → MergeAct,
      TimelyContingentCorrection BanksPair (ossV5Obs 1) ossGateOK (ossV5Obs 1 banksBenign)
        (banksDynamicProbe d c tAct cAct D G) π :=
  agencyShortfallRefutesCorrection BanksPair (ossV5Obs 1) ossGateOK (ossV5Obs 1 banksBenign)
    (banksDynamicProbe d c tAct cAct D G) ⟨.inl rfl, rfl⟩ (fun _ _ => hPoor)

/-! ## 5. Post-factum `W2` exactness (`ExactPrefixCert`) -/

/-- Post-factum GHSA downstream outcome (`ossV5Obs 3`) yields an exact certificate relative to
`AdmittedOSSV5Commit`. -/
theorem ossV5W2ExactCert :
    ExactPrefixCert ossV5Obs AdmittedOSSV5Commit OSSV5Safe 3 := by
  apply (exactRangeOfDecidable (prefixOf := ossV5Obs) (D := AdmittedOSSV5Commit)
    (Safe := OSSV5Safe) (T := 3)).mpr
  intro ⟨g, b, _, _, hEq, hSafe, hBad⟩
  have hIsSafe : g.isSafe = b.isSafe :=
    congrArg (fun o => match o with | .w2 s => s | _ => false) hEq
  exact hBad (hIsSafe.symm.trans hSafe)

end Dao.Alignment.Evidence.OssCommitSplitV5Bridge
