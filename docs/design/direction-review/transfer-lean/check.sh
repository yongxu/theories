#!/usr/bin/env bash
# Focused reproduction, including just the new slice of Dao.Test.Axioms.
set -euo pipefail
if (( $# > 1 )) || [[ $# == 1 && ${1:-} != --possibility && ${1:-} != --ends && ${1:-} != --concern ]]; then
  echo "Usage: $0 [--possibility|--ends|--concern]" >&2
  exit 2
fi
src=$(cd "$(dirname "$0")" && pwd)
base=$(dirname "$src")
cd "$src/../../../../formal"
out=$(mktemp -d "${TMPDIR:-/tmp}/common-reading.XXXXXXXX")
trap 'rm -r -- "$out"' EXIT
export LEAN_NUM_THREADS=1
./lakew build Dao.Core
export LEAN_PATH="$out:$PWD/.lake/build/lib/lean"

# Use the repository's zero-axiom policy for generated and private declarations too.
python3 - "$out/Focused.lean" <<'PY'
from pathlib import Path
import re
import sys

audit = Path("Dao/Test/Axioms.lean").read_text()
module = "Dao.Core.CommonReading"
guards = audit.split("-- `" + module + "`", 1)[1].split("\n", 1)[1].split("\n-- `", 1)[0]
names = re.findall(r"^theorem (\w+)", Path("Dao/Core/CommonReading.lean").read_text(), re.M)
if not names or names != re.findall(r"#print axioms Dao\.Core\.CommonReading\.(\w+)", guards):
    sys.exit("Core theorem list and guards disagree.")
policy = audit[audit.index("  let checkZeroAxiom ("):audit.index("  let checkStdAxioms (")]
Path(sys.argv[1]).write_text("import Lean\nimport Dao.Core\n" + guards + """
run_cmd do
  let env ← Lean.getEnv
  let mut total := 0
  let mut failures : Array String := #[]
""" + policy + """
  for (n, _) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[idx.toNat]!
    if modName == `Dao.Core.CommonReading then
      let ax ← Lean.collectAxioms n
      failures := checkZeroAxiom modName n ax failures
      total := total + 1
  if !failures.isEmpty || total == 0 then
    throwError "CommonReading audit failed {failures}"
  Lean.logInfo m!"CommonReading checked {total} declarations."
""")
print(f"Checking {len(names)} individual Core guards.")
PY
lean -j1 -DwarningAsError=true "$out/Focused.lean"

compile() {
  if ! lean -j1 -DwarningAsError=true -R "$1" -o "$out/$2.olean" "$1/$2.lean" >"$out/$2.log" 2>&1; then
    cat "$out/$2.log" >&2
    return 1
  fi
}

# Audit the complete module contents with the shared checker in
# addition to exact reports for individual public theorems.
verify() {
  local m
  printf 'import ProofAudit\n' > "$out/Scope.lean"
  for m in "$@"; do
    compile "$src" "$m"
    echo "import $m" >> "$out/Scope.lean"
    python3 - "$src/$m.lean" "$out/$m.log" <<'PY'
from pathlib import Path
import re
import sys

source, log = map(Path, sys.argv[1:])
names = re.findall(r"^theorem (\w+)", source.read_text(), re.M)
answers = log.read_text().splitlines()
if not names or len(names) != len(answers):
    sys.exit(f"{source.name} has missing or extra reports.\n" + log.read_text())
none = set("""
EvidenceClosure.largest EvidenceClosure.eligibleIff EvidenceClosure.refl EvidenceClosure.trans
EvidenceClosure.edge EvidenceClosure.mono EvidenceClosure.closed EvidenceClosure.direct
Coverage.included Coverage.compose Coverage.menu Coverage.coverIff Coverage.privateIff
DisclosedEnds.holds DisclosedEnds.basis DisclosedEnds.bare FiniteEvidence.allFragments
Incompatible.dense EvidenceSize.successor FutureRegions.cross FutureRegions.basis
SignedChoices.signs SignedChoices.byEndsIff SignedChoices.silence SignedChoices.rankedIff
SignedChoices.toNames SharedPolicy.weaken SharedPolicy.maximalIff SharedPolicy.common
SharedPolicy.update FiniteCharacter.identity FiniteCharacter.pass FiniteCharacter.first
Countdown.stepIff Countdown.separated Countdown.toZero Countdown.frozenShort Countdown.finitary
Countdown.frozenSeparates SignedMemory.same SignedMemory.retain RegionalMemory.incidence
ConcernTransfer.anchors ConcernTransfer.menus ConcernTransfer.path
ContactReading.passive Remaining.localRun Remaining.bumpAt Hidden.sole
FourChoice.noContest Abstain.solves Trial.sampled Contrast.trialEq
Scheduled.feasible Scheduled.present Executed.runAll Executed.rightIff Later.trials
HistoryChecks.chain HistoryChecks.pairwise HistoryChecks.onlyNext HistoryChecks.endpointIff
HistoryChecks.noMeeting PathLoss.divide PathLoss.self OrderLoss.opposite Overcheck.gather Overcheck.witnessed UnboundedMenu.initial
UnboundedMenu.physical UnboundedMenu.finiteDepth UnboundedMenu.impossible
Horizon.finite Horizon.uniformIff FuturePolicy.inspectIff FuturePolicy.samePolicy
HiddenMove.enabled HiddenMove.unchanged HiddenMove.oldGuarantees HiddenMove.responsibleIff HiddenMove.wait
""".split())
prop = set("""
FiniteEvidence.supported Countdown.supported Countdown.tail Countdown.forced
SignedMemory.length SignedMemory.extend CheckEnds.exhaustive CheckEnds.edgesExact
ContactReading.nestedPowers CheckReading.probes Remaining.away Remaining.outside
Remaining.complete Influence.sourcesAppend Influence.sourcesOne Hidden.unused
Marks.append Marks.single Marks.off Reopen.onceEach Trial.listed Contrast.eligible
Scheduled.liftPlan Scheduled.liftIff SecondChance.sameLanguage Executed.traceIff
Executed.collectMenu Revise.sensors Later.menus Later.transfer Later.firstSound
HiddenMove.within HiddenMove.bothWays FieldReturn.faithful FieldReturn.difference FieldReturn.touch
FieldReturn.horizontal FieldReturn.crossing FieldReturn.feed FieldReturn.realize
FieldLimit.movesIff FieldLimit.returnsIff FieldLimit.row FieldLimit.shift FieldLimit.inside
FieldLimit.universalIff FieldStudy.answer FieldStudy.actual NewConflict.fromTriples NewConflict.toTriples
""".split())
choice = set("""
Transport.forced Transport.commuteIff Transport.one Transport.follows Transport.realized
Transport.reachIff Transport.prepareSource Transport.test Transport.decisionIff Transport.coarse
PathLoss.crossing PathLoss.groupIff PathLoss.firstIff PathLoss.witnessIff PathLoss.actionIff
OrderLoss.label OrderLoss.two OrderLoss.flipIff OrderLoss.fixedIff
NewConflict.triplesIff NewConflict.pairIff NewConflict.singleIff NewConflict.closesIff
NewConflict.ambiguous NewConflict.policyIff
HistoryChecks.histories HistoryChecks.changes HistoryChecks.historyIff HistoryChecks.reclassified
Overcheck.falseAlarm Overcheck.rejected UnboundedMenu.bound UnboundedMenu.notFinite UnboundedMenu.limit
Responsible.policyIff Horizon.readyIffAll FuturePolicy.fromTests HiddenMove.physical HiddenMove.boundary HiddenMove.shortMisses
FieldReturn.partner FieldReturn.linked FieldReturn.constant FieldLimit.extend FieldLimit.splitIff
FieldLimit.certIff FieldLimit.missed
""".split())
classical = set("""
EvidenceClosure Coverage DisclosedEnds FiniteEvidence Incompatible EvidenceSize FutureRegions
RequiredQuestion OutcomeEvidence DirectWitness Revision SharedPolicy ComparisonTable
PhysicalTable GoalLanguage FiniteCharacter PatternClosure GoalOrder StableSyntax Countdown
RecordMemory SignedMemory RegionalMemory ChangedOptions CheckEnds ReleaseChoice
""".split())
standard = set("""
OutcomeEvidence.realize ComparisonTable.coversIff PhysicalTable.reversed PatternClosure.within
StableSyntax.full RecordMemory.later
""".split())
for name, line in zip(names, answers):
    decl = f"{source.stem}.{name}"
    if source.stem in {"LearnedReading", "Possibility", "ReturnReading", "AdaptiveTest"} or decl in none or (
        source.stem == "Responsible" and decl != "Responsible.policyIff"
    ):
        expected = "does not depend on any axioms"
    elif decl in prop:
        expected = "depends on axioms: [propext]"
    elif source.stem in classical and decl not in standard:
        expected = "depends on axioms: [propext, Classical.choice, Quot.sound]"
    elif source.stem in {"FutureEvents", "JointLoss", "SwapTest", "SwapSchedule"} or decl in choice:
        expected = "depends on axioms: [propext, Classical.choice, Quot.sound]"
    else:
        expected = "depends on axioms: [propext, Quot.sound]"
    if not line.endswith(f".{name}' {expected}"):
        sys.exit(f"Unexpected report for {source.name} {name}.\n" + line)
print(f"{source.stem} verified {len(names)} axiom reports.")
PY
  done
  {
    printf 'run_cmd Audit.auditModules [`%s' "$1"
    shift
    for m in "$@"; do printf ', `%s' "$m"; done
    printf ']\n'
  } >> "$out/Scope.lean"
  if ! lean -j1 -DwarningAsError=true "$out/Scope.lean" >"$out/Scope.log" 2>&1; then
    tail -24 "$out/Scope.log" >&2
    return 1
  fi
  grep 'checked .* named public theorems' "$out/Scope.log"
}

compile "$base" ProofAudit
if [[ ${1:-} == --concern ]]; then
  # The optional correspondence uses an independent historical source.
  # Do not silently substitute a different definition of a recorded pick.
  revision=bb3735131ac6e53457a65ceff76fbf076bca0d78
  git show "$revision:docs/design/direction-review/formation-of-concern/Choice.lean" > "$out/Choice.lean"
  compile "$out" Choice
  verify EvidenceClosure Coverage SignedChoices
  python3 - "$src/CHOICE.zh.md" "$out/ConcernTransfer.lean" <<'PY'
from pathlib import Path
import sys

source, out = map(Path, sys.argv[1:])
out.write_text(source.read_text().split("```lean\n", 1)[1].split("\n```", 1)[0] + "\n")
PY
  src="$out"
  verify ConcernTransfer
  exit 0
fi
for m in OrderBasis Presentation Reconstruction Exchange Reachable; do
  compile "$base/causal-order" "$m"
done
if [[ ${1:-} == --ends ]]; then
  verify Possibility Responsible Horizon
else
  for m in Identity Availability HistoryTree Paths; do
    compile "$base/causal-order" "$m"
  done
  for m in Turns Meeting; do
    compile "$base/formed-dependence/neighbors" "$m"
  done
  verify Possibility FutureEvents JointLoss Responsible Horizon FuturePolicy HiddenMove \
    Overcheck HistoryChecks UnboundedMenu PathLoss OrderLoss NewConflict
fi
if [[ ${1:-} == --possibility ]]; then
  exit 0
fi

compile "$base" BranchingWindow
for m in Inquiry Descent Transformers Matching Distinction FiniteTests ExistingResults; do
  compile "$base/causal-order/history" "$m"
done
verify EvidenceClosure Coverage DisclosedEnds FiniteEvidence Incompatible EvidenceSize FutureRegions \
  RequiredQuestion OutcomeEvidence DirectWitness SignedChoices Revision SharedPolicy \
  ComparisonTable PhysicalTable GoalLanguage FiniteCharacter PatternClosure GoalOrder StableSyntax \
  Countdown RecordMemory SignedMemory RegionalMemory ChangedOptions CheckEnds

# Release uses the group-valued Contact and has its own Transport.
# Keep both distinct from their namesakes in the learning proofs.
(
  out="$out/release"
  mkdir "$out"
  export LEAN_PATH="$out:$LEAN_PATH"
  for dep in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$dep"
  done
  compile "$base/formed-dependence" Contact
  for m in Reciprocal Loop; do
    compile "$base/formed-dependence/return" "$m"
  done
  for m in Output Transport Detour Criterion; do
    compile "$base/formed-dependence/release" "$m"
  done
  verify ReleaseChoice
)
if [[ ${1:-} == --ends ]]; then
  exit 0
fi

for m in SeedWords SeedDepth SeedLearner SeedCapacity SeedLimit SeedPractice; do
  compile "$base/learning-seed" "$m"
done
compile "$base/learning-renewal" TwoReadings
compile "$base/learning-seed" SeedBridge
for m in ChangingEffects EffectLevels Contact Scope Turn Reversal; do
  compile "$base/changing-effects" "$m"
done
for m in ProcessOrder ProcessLanguage BranchWitness; do
  compile "$base/revisable-learning" "$m"
done

# The two research directories each have a Contact.lean. Keep the
# transport law qualified. Use a separate output path for unqualified field modules below.
for dep in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$dep"
done
mkdir -p "$out/formed-dependence"
compile "$base" formed-dependence/Contact

verify ReturnReading AdaptiveTest \
  LearnedReading ContactReading JumpReading Correction CheckReading \
  Remaining Influence ContactOrder Signal Hidden FourChoice Abstain Marks Reopen Trial Contrast \
  Scheduled SecondChance Executed JointSignal Revise Later CheckLater Transport

# Square and its successors use the other (group-valued) Contact.
# Keep each unqualified import in the tree in which it was proved.
(
  out="$out/grid"
  mkdir "$out"
  export LEAN_PATH="$out:$LEAN_PATH"
  for m in Contact Square Potential Rays RelayField Detect; do
    compile "$base/formed-dependence" "$m"
  done
  verify FieldReturn FieldLimit FieldStudy SwapTest SwapSchedule
)
