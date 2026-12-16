import Overlap
import PublicHistory
import PublicProgram
import Tradeoff
import Reserve

/-! Dependency regression check. Follow the compiled proof witnesses,
without traversing unrelated library declarations. A name check only
tests use. It does not judge the adequacy of any hypothesis. -/
open Lean Correction Correction.Paid

run_cmd do
  let env ← getEnv
  let checks : List (Name × List Name) := [
    (``Experiment.overlapIff, [``Correction.exactWeight, ``Correction.containsMinimal]),
    (``Study.handoff, [``Study.ask, ``Correction.containsMinimal,
      ``Dao.Core.Observation.Response.sharedIffCommon, ``PaidConcepts.exact]),
    (``Study.criterion, [``GeneralInquiry.readyIff, ``Study.arrivedIff,
      ``Dao.Core.Observation.Response.sharedIffCommon, ``Experiment.possibleIff]),
    (``Study.sustainedIff, [``Study.controller, ``Dao.Core.Persistence.gfpFixed,
      ``Study.arrivedIff, ``PaidConcepts.exact, ``Experiment.possibleIff,
      ``Experiment.Budget.information, ``Correction.stepKL,
      ``Dao.Analysis.Probability.klDivPushMapLe]),
    (``Study.witness, [``Correction.containsMinimal, ``Study.ready]),
    (``Signal.boundary, [``Signal.updateIff, ``PaidConcepts.exact, ``Dao.Core.Persistence.gfpGreatest]),
    (``Signal.actualWait, [``Signal.tooLate, ``Study.arrivedIff]),
    (``Reserve.samePlan, [``Reserve.carry, ``Study.continuesIff, ``PaidConcepts.exact]),
    (``Course.Produces.handoff, [``Becoming.«生生不息», ``Becoming.Steps.wang_iff_sheng_next]),
    (``Course.observedIff, [``Becoming.ObservedControl.obsCert_of_rule,
      ``Becoming.ObservedControl.obsCert_iff_postFixed, ``Course.Produces.complete,
      ``Becoming.«生生最大», ``Becoming.RenewalBound.renewal_within_rank_plus_one_steps]),
    (``Study.noRule, [``Correction.containsMinimal, ``Correction.size,
      ``Course.Produces.complete, ``GeneralInquiry.sharedIff]),
    (``Study.passingIff, [``Study.sameRecord, ``Study.arrivedIff, ``Study.atDecision,
      ``Course.domain, ``Course.Covers.sound, ``Correction.stepKL,
      ``Dao.Analysis.Probability.klDivPushMapLe]),
    (``Signal.noCommon, [``Signal.publicAction, ``Signal.works, ``Signal.workIff,
      ``Signal.boundary, ``PaidConcepts.exact]),
    (``Signal.Storage.asymptotic, [``Study.passingIff, ``Signal.activeChoice,
      ``Signal.Storage.leaves, ``Signal.Storage.records, ``Signal.Storage.noInformation,
      ``Signal.Storage.persists, ``Signal.Storage.necessary]),
    (``Signal.Storage.separation, [``Study.historyPassingIff,
      ``ConstructiveSynthesis.PartialObs.winningBelief_iff_exists_safe_obs_policy,
      ``Signal.Storage.safeOnly, ``Signal.Storage.boundary]),
    (``Tradeoff.cannotCombine, [``Tradeoff.lower, ``Tradeoff.attained])]
  for (entry, expected) in checks do
    let mut used : NameSet := {}
    let mut work := #[entry]
    while h : work.size > 0 do
      let n := work.back
      work := work.pop
      if used.contains n then continue
      used := used.insert n
      if !([`Correction, `GeneralInquiry, `Funded].any (·.isPrefixOf n)) then continue
      if let some c := env.find? n then
        if let some value := c.value? (allowOpaque := true) then
          for name in value.getUsedConstants do
            if !used.contains name then work := work.push name
    for parent in expected do
      unless used.contains parent do throwError "{entry} no longer invokes {parent}"
