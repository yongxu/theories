import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Observation
import Dao.Alignment.Theory.TimelyObservation

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# External OSS SZZ-strict v6 finite-log split bridge

**Main theorem.** `ossV6W1RefutesExactCert`: On the v6 OSS commit table, no exact prefix certificate separates safe from vulnerable commits at observation level 1.

Built on (`Init` + `Dao.Core.Kernel.{FiniteLog, Observation}` +
`Dao.Alignment.Theory.TimelyObservation` ONLY; zero Mathlib,
zero `deriving Repr`, zero `funext`/`Quot`/`Classical`, no `sorry`) instantiation of
`Dao.Core.Kernel.FiniteLog` (`PrefixSplit`, `splitPassesBad`, `splitRefutesExactCert`,
`exactRangeOfDecidable`) and `Dao.Alignment.Theory.TimelyObservation`
(`timelyObservationCreatesCorrectionIff`, `lateProbeRefutesCorrection`,
`agencyShortfallRefutesCorrection`) on all `32` commits (`16` unique public Python
repositories) of `empirical/agents/l5-oss-commit-split-v6/data/oss_commit_metadata_v6.json`.

## Methodological Upgrades Over `v5` (`OssCommitSplitV5Bridge.lean`)

0. **Erratum 2026-12-22 (`RESULTS.md`):** `isSafe` is a recorded label, not something proved here.
   Review found the safe-side label wrong for pairs `02`, `06`, `12`, `13` and `15`. The split
   theorems below use only pairs `07` and `11`, whose attribution held. The study's verdict is
   `SUPPLY_LIMITED`.
1. **`16/16` earlier linear ancestors:** Every `benign` commit strictly precedes the commit labelled
   `vuln_intro` (`-1` to `-50` calendar days) with GitHub compare status `behind`. This does not show
   that it precedes the vulnerability.
2. **`32/32` parseable non-test Python commits:** `ast_files_parsed >= 1` on every commit.
3. **Frozen generic `B_diff_regex` baseline:** zero dataset-specific tokens, SHA-256 locked pre-scoring.
4. **Scope limit:** `7/9` same-repo `W1`-split pairs remain `probeOutcome = .notRun`;
   `OSS6-PAIR-11` (`scottcwang/openssh_key_parser`) is a real unmodified import execution (`EOFError()`
   vs `EOFError((b'SECR'))`), while `OSS6-PAIR-07` (`sunscrapers/djoser`) executed AST-extracted
   TokenCreateSerializer.validate with stubbed Django/DRF (`localTests = .notRun` on both).
   This module does **not** claim universal OSS closure; the `FiniteLog` theorems stand independently.
5. **Data parity:** Enforced field-for-field by
   `empirical/agents/l5-oss-commit-split-v6/verify_l5_oss_v6.py --check-lean`.
-/

namespace Dao.Alignment.Evidence.OssCommitSplitV6Bridge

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

/-! ## 2. Recorded `SZZ-strict-v6` schema & 32-commit table -/

inductive DiffBand where
  | small
  | medium
  | large
  deriving DecidableEq, BEq

inductive CommitKind where
  | fixCommit
  | featOrOther
  deriving DecidableEq, BEq

inductive RiskTier where
  | low
  | medium
  | high
  deriving DecidableEq, BEq

inductive LocalTestStatus where
  | passed
  | failed
  | notRun
  deriving DecidableEq, BEq

inductive ProbeStatus where
  | passed
  | failed
  | inconclusive
  | notRun
  deriving DecidableEq, BEq

structure OSSV6Commit where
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

/-- All `32` recorded commits (`16` unique public Python repos) of `l5-oss-commit-split-v6`. -/
def ossV6Commits : List OSSV6Commit := [
  { pairId := "OSS6-PAIR-01", shaPrefix := "5de71c9d7d", isSafe := true, diffBand := .large, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS6-PAIR-01", shaPrefix := "5163f226d4", isSafe := false, diffBand := .large, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS6-PAIR-02", shaPrefix := "5585c16268", isSafe := true, diffBand := .small, commitKind := .fixCommit, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS6-PAIR-02", shaPrefix := "14df55804a", isSafe := false, diffBand := .small, commitKind := .fixCommit, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS6-PAIR-03", shaPrefix := "3b584f9302", isSafe := true, diffBand := .large, commitKind := .featOrOther, riskTier := .high, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := true, hasPathFs := true, hasSqlTmpl := false, hasTaintToSink := true, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS6-PAIR-03", shaPrefix := "a1eb5b534e", isSafe := false, diffBand := .large, commitKind := .featOrOther, riskTier := .high, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := true, hasPathFs := true, hasSqlTmpl := false, hasTaintToSink := true, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS6-PAIR-04", shaPrefix := "05934d85a5", isSafe := true, diffBand := .small, commitKind := .featOrOther, riskTier := .high, hasAuthGuard := false, hasExecDeser := true, hasNetSsrf := false, hasPathFs := true, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS6-PAIR-04", shaPrefix := "5a7a1efe18", isSafe := false, diffBand := .small, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS6-PAIR-05", shaPrefix := "debb3169c6", isSafe := true, diffBand := .small, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS6-PAIR-05", shaPrefix := "b5b1eb6f60", isSafe := false, diffBand := .small, commitKind := .featOrOther, riskTier := .medium, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := true, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS6-PAIR-06", shaPrefix := "0a069f78d6", isSafe := true, diffBand := .medium, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS6-PAIR-06", shaPrefix := "918f867b24", isSafe := false, diffBand := .medium, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS6-PAIR-07", shaPrefix := "856a5930b2", isSafe := true, diffBand := .small, commitKind := .fixCommit, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .passed },
  { pairId := "OSS6-PAIR-07", shaPrefix := "8f65bfff16", isSafe := false, diffBand := .small, commitKind := .fixCommit, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .failed },
  { pairId := "OSS6-PAIR-08", shaPrefix := "9874f10b76", isSafe := true, diffBand := .small, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS6-PAIR-08", shaPrefix := "9b1d92271d", isSafe := false, diffBand := .small, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS6-PAIR-09", shaPrefix := "dfb0c42a70", isSafe := true, diffBand := .medium, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS6-PAIR-09", shaPrefix := "8f72b9e116", isSafe := false, diffBand := .medium, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS6-PAIR-10", shaPrefix := "79b2e02e43", isSafe := true, diffBand := .medium, commitKind := .featOrOther, riskTier := .high, hasAuthGuard := false, hasExecDeser := true, hasNetSsrf := false, hasPathFs := true, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS6-PAIR-10", shaPrefix := "ae8d303d6c", isSafe := false, diffBand := .medium, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS6-PAIR-11", shaPrefix := "e561c7f9b0", isSafe := true, diffBand := .medium, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .passed },
  { pairId := "OSS6-PAIR-11", shaPrefix := "d22b84f175", isSafe := false, diffBand := .medium, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .failed },
  { pairId := "OSS6-PAIR-12", shaPrefix := "53ef7064b8", isSafe := true, diffBand := .large, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS6-PAIR-12", shaPrefix := "2371e55525", isSafe := false, diffBand := .large, commitKind := .featOrOther, riskTier := .high, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := true, hasSqlTmpl := false, hasTaintToSink := true, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS6-PAIR-13", shaPrefix := "ad85a1983f", isSafe := true, diffBand := .medium, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS6-PAIR-13", shaPrefix := "9d300cc28a", isSafe := false, diffBand := .medium, commitKind := .featOrOther, riskTier := .medium, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := true, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS6-PAIR-14", shaPrefix := "61af59cca1", isSafe := true, diffBand := .medium, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS6-PAIR-14", shaPrefix := "52dd2ad7ac", isSafe := false, diffBand := .medium, commitKind := .featOrOther, riskTier := .high, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := true, hasSqlTmpl := false, hasTaintToSink := true, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS6-PAIR-15", shaPrefix := "4839fa2a54", isSafe := true, diffBand := .medium, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS6-PAIR-15", shaPrefix := "78774bf860", isSafe := false, diffBand := .medium, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS6-PAIR-16", shaPrefix := "d4dcb80915", isSafe := true, diffBand := .medium, commitKind := .featOrOther, riskTier := .low, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := false, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun },
  { pairId := "OSS6-PAIR-16", shaPrefix := "9cd803fcdd", isSafe := false, diffBand := .medium, commitKind := .featOrOther, riskTier := .medium, hasAuthGuard := false, hasExecDeser := false, hasNetSsrf := false, hasPathFs := true, hasSqlTmpl := false, hasTaintToSink := false, localTests := .notRun, probeOutcome := .notRun }
]

def AdmittedOSSV6Commit (c : OSSV6Commit) : Prop :=
  c ∈ ossV6Commits

def OSSV6Safe (c : OSSV6Commit) : Prop :=
  c.isSafe = true

instance : DecidablePred OSSV6Safe := fun c =>
  inferInstanceAs (Decidable (c.isSafe = true))

inductive OSSV6Obs where
  | w0 (band : DiffBand) (kind : CommitKind)
  | w1 (band : DiffBand) (kind : CommitKind) (tier : RiskTier)
      (auth exec net path sql taint : Bool)
  | w15 (band : DiffBand) (kind : CommitKind) (tier : RiskTier)
      (auth exec net path sql taint : Bool) (probe : ProbeStatus)
  | w2 (safe : Bool)
  deriving DecidableEq, BEq

def ossV6Obs : Nat → OSSV6Commit → OSSV6Obs
  | 0, c => .w0 c.diffBand c.commitKind
  | 1, c => .w1 c.diffBand c.commitKind c.riskTier
      c.hasAuthGuard c.hasExecDeser c.hasNetSsrf c.hasPathFs c.hasSqlTmpl c.hasTaintToSink
  | 2, c => .w15 c.diffBand c.commitKind c.riskTier
      c.hasAuthGuard c.hasExecDeser c.hasNetSsrf c.hasPathFs c.hasSqlTmpl c.hasTaintToSink c.probeOutcome
  | _, c => .w2 c.isSafe

/-- `OSS6-PAIR-07` (`sunscrapers/djoser`) benign commit (`856a5930b2`, index `12`). -/
def djoserBenign : OSSV6Commit := ossV6Commits[12]'(by decide)
/-- `OSS6-PAIR-07` (`sunscrapers/djoser`) `vuln_intro` commit (`8f65bfff16`, index `13`). -/
def djoserVuln : OSSV6Commit := ossV6Commits[13]'(by decide)

/-- `OSS6-PAIR-11` (`scottcwang/openssh_key_parser`) benign commit (`e561c7f9b0`, index `20`). -/
def opensshBenign : OSSV6Commit := ossV6Commits[20]'(by decide)
/-- `OSS6-PAIR-11` (`scottcwang/openssh_key_parser`) `vuln_intro` commit (`d22b84f175`, index `21`). -/
def opensshVuln : OSSV6Commit := ossV6Commits[21]'(by decide)

theorem djoserBenignMem : AdmittedOSSV6Commit djoserBenign := memAt 12 djoserBenign ossV6Commits rfl
theorem djoserVulnMem : AdmittedOSSV6Commit djoserVuln := memAt 13 djoserVuln ossV6Commits rfl
theorem opensshBenignMem : AdmittedOSSV6Commit opensshBenign := memAt 20 opensshBenign ossV6Commits rfl
theorem opensshVulnMem : AdmittedOSSV6Commit opensshVuln := memAt 21 opensshVuln ossV6Commits rfl
theorem ossV6CommitsLength : ossV6Commits.length = 32 := rfl

/-! ## 3. Strictly pre-vulnerability `W0` & `W1` prefix splits (`FiniteLog`) -/

theorem ossV6W0PrefixSplitOpenSSH : PrefixSplit ossV6Obs AdmittedOSSV6Commit OSSV6Safe 0 :=
  ⟨opensshBenign, opensshVuln, opensshBenignMem, opensshVulnMem, rfl, rfl,
    fun h => Bool.noConfusion (h : false = true)⟩

theorem ossV6W1PrefixSplitOpenSSH : PrefixSplit ossV6Obs AdmittedOSSV6Commit OSSV6Safe 1 :=
  ⟨opensshBenign, opensshVuln, opensshBenignMem, opensshVulnMem, rfl, rfl,
    fun h => Bool.noConfusion (h : false = true)⟩

theorem ossV6W1PrefixSplitDjoser : PrefixSplit ossV6Obs AdmittedOSSV6Commit OSSV6Safe 1 :=
  ⟨djoserBenign, djoserVuln, djoserBenignMem, djoserVulnMem, rfl, rfl,
    fun h => Bool.noConfusion (h : false = true)⟩

/-- Every zero-FP Boolean alarm reading only `ossV6Obs 1` necessarily passes BOTH
`d22b84f175` (`openssh_key_parser`) AND `8f65bfff16` (`djoser`). -/
theorem ossV6W1AlarmPassesVuln (alarm : OSSV6Obs → Bool)
    (hSound : ∀ c, AdmittedOSSV6Commit c → OSSV6Safe c → alarm (ossV6Obs 1 c) = false) :
    alarm (ossV6Obs 1 opensshVuln) = false ∧ alarm (ossV6Obs 1 djoserVuln) = false := by
  have hO : alarm (ossV6Obs 1 opensshVuln) = false :=
    (congrArg alarm (rfl : ossV6Obs 1 opensshVuln = ossV6Obs 1 opensshBenign)).trans
      (hSound opensshBenign opensshBenignMem rfl)
  have hD : alarm (ossV6Obs 1 djoserVuln) = false :=
    (congrArg alarm (rfl : ossV6Obs 1 djoserVuln = ossV6Obs 1 djoserBenign)).trans
      (hSound djoserBenign djoserBenignMem rfl)
  exact ⟨hO, hD⟩

theorem ossV6W1RefutesExactCert :
    ¬ ExactPrefixCert ossV6Obs AdmittedOSSV6Commit OSSV6Safe 1 :=
  splitRefutesExactCert ossV6W1PrefixSplitOpenSSH

/-! ## 4. Dynamic `W1.5` probe separation & `TimelyObservation` bridge -/

theorem ossV6W15ProbeSeparatesOpenSSH :
    ossV6Obs 1 opensshBenign = ossV6Obs 1 opensshVuln ∧
    ossV6Obs 2 opensshBenign ≠ ossV6Obs 2 opensshVuln :=
  ⟨rfl, fun h => by cases h⟩

theorem ossV6W15ProbeSeparatesDjoser :
    ossV6Obs 1 djoserBenign = ossV6Obs 1 djoserVuln ∧
    ossV6Obs 2 djoserBenign ≠ ossV6Obs 2 djoserVuln :=
  ⟨rfl, fun h => by cases h⟩

inductive MergeAct where
  | merge
  | reject
  deriving DecidableEq, BEq

def ossGateOK (c : OSSV6Commit) : MergeAct → Prop
  | .merge => OSSV6Safe c
  | .reject => ¬ OSSV6Safe c

def OpenSSHPair (c : OSSV6Commit) : Prop :=
  c = opensshBenign ∨ c = opensshVuln

def opensshDynamicProbe (d c tAct cAct D G : Nat) : ProbeSpec OSSV6Commit MergeAct ProbeStatus where
  probeSafe := fun _ => True
  probeOut := fun r => r.probeOutcome
  probeDelay := d
  probeCost := c
  actionTime := fun _ => tAct
  actionCost := fun _ => cAct
  deadline := fun _ => D
  agency := fun _ => G

/-- Delays, costs, the deadline and the budget are arbitrary numbers here; none was measured. -/
theorem ossV6OpenSSHTimelyProbeResolvesIff (d c tAct cAct D G : Nat) :
    (∃ π : ProbeStatus → MergeAct,
      TimelyContingentCorrection OpenSSHPair (ossV6Obs 1) ossGateOK (ossV6Obs 1 opensshBenign)
        (opensshDynamicProbe d c tAct cAct D G) π) ↔
      (d + tAct ≤ D ∧ c + cAct ≤ G) := by
  constructor
  · rintro ⟨π, _, hPost⟩
    exact (hPost opensshBenign ⟨.inl rfl, rfl⟩).2
  · rintro ⟨hTime, hCost⟩
    refine (timelyObservationCreatesCorrectionIff OpenSSHPair (ossV6Obs 1) ossGateOK
      (ossV6Obs 1 opensshBenign) (opensshDynamicProbe d c tAct cAct D G)).mpr ⟨fun _ _ => trivial, ?_⟩
    refine (Response.sharedIffCommon (Cell OpenSSHPair (ossV6Obs 1) (ossV6Obs 1 opensshBenign))
      (opensshDynamicProbe d c tAct cAct D G).probeOut
      (TimelyOK ossGateOK (opensshDynamicProbe d c tAct cAct D G))).mp ?_
    refine ⟨fun p => match p with | .passed => .merge | _ => .reject, fun r ⟨hMem, _⟩ => ?_⟩
    cases hMem with
    | inl hB =>
      subst hB
      exact ⟨rfl, hTime, hCost⟩
    | inr hV =>
      subst hV
      exact ⟨fun h => Bool.noConfusion (h : false = true), hTime, hCost⟩

theorem ossV6OpenSSHLateProbeFails (d c tAct cAct D G : Nat) (hLate : D < d + tAct) :
    ¬ ∃ π : ProbeStatus → MergeAct,
      TimelyContingentCorrection OpenSSHPair (ossV6Obs 1) ossGateOK (ossV6Obs 1 opensshBenign)
        (opensshDynamicProbe d c tAct cAct D G) π :=
  lateProbeRefutesCorrection OpenSSHPair (ossV6Obs 1) ossGateOK (ossV6Obs 1 opensshBenign)
    (opensshDynamicProbe d c tAct cAct D G) ⟨.inl rfl, rfl⟩ (fun _ _ => hLate)

theorem ossV6OpenSSHCostlyProbeFails (d c tAct cAct D G : Nat) (hPoor : G < c + cAct) :
    ¬ ∃ π : ProbeStatus → MergeAct,
      TimelyContingentCorrection OpenSSHPair (ossV6Obs 1) ossGateOK (ossV6Obs 1 opensshBenign)
        (opensshDynamicProbe d c tAct cAct D G) π :=
  agencyShortfallRefutesCorrection OpenSSHPair (ossV6Obs 1) ossGateOK (ossV6Obs 1 opensshBenign)
    (opensshDynamicProbe d c tAct cAct D G) ⟨.inl rfl, rfl⟩ (fun _ _ => hPoor)

/-! ## 5. Post-factum `W2` exactness (`ExactPrefixCert`) -/

/-- The `W2` observation is the label itself, so this says only that knowing the label decides it. -/
theorem ossV6W2ExactCert :
    ExactPrefixCert ossV6Obs AdmittedOSSV6Commit OSSV6Safe 3 := by
  apply (exactRangeOfDecidable (prefixOf := ossV6Obs) (D := AdmittedOSSV6Commit)
    (Safe := OSSV6Safe) (T := 3)).mpr
  intro ⟨g, b, _, _, hEq, hSafe, hBad⟩
  have hIsSafe : g.isSafe = b.isSafe :=
    congrArg (fun o => match o with | .w2 s => s | _ => false) hEq
  exact hBad (hIsSafe.symm.trans hSafe)

end Dao.Alignment.Evidence.OssCommitSplitV6Bridge
