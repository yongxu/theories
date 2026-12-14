import Chronology

/-!
Pure trace-level characterization of when all legal executions of a local redistribution
system share a single exact directed acyclic graph (`CausalEventNet` with `Exact` / `Frontier`):
for a fixed law `L` and initial field `s`, reachable site-count multisets are already
closed under pointwise maximum (`complete_max`). Specializing `ProcessOrder`'s general mother
theorem via `enabled_iff_ready` and `ready_mono` recovers the redistribution
`Frontier ↔ MeetClosed` characterization directly (`ProcessOrder.redistribution_*`), from which
closure under pointwise minimum (`MeetClosed L s`) is proved equivalent to every `Trigger L s`
edge being `Necessary L s`, and hence to the existence of an `Exact` `CausalEventNet (V × Nat)`.

In the sufficiency direction, instantiating `ProcessOrder.keepCommon_trace_of_frontier` on
`chronoNet_frontier` yields the order-preserving legal subsequence `keepCommon w v` whose site
counts are the pointwise minimum.
-/

namespace Redistribution
open Dao.Core.Unfolding Dao.Core.CausalPosetAndFeedback

variable {V : Type} [DecidableEq V]

/-- Reachable site-count multisets from `s` under `L` are closed under pointwise minimum:
any two legal finite traces admit a legal finite trace with the pointwise minimum counts. -/
def MeetClosed (L : Law V) (s : Field V) : Prop :=
  ∀ (w v : List V) (t u : Field V),
    Trace (process L) s w t →
    Trace (process L) s v u →
    ∃ (z : List V) (r : Field V),
      Trace (process L) s z r ∧ ∀ p, z.count p = min (w.count p) (v.count p)

end Redistribution

/-! ## Direct recovery of the redistribution criterion from `ProcessOrder` (without `Trigger`) -/

namespace ProcessOrder
open Dao.Core.Unfolding Dao.Core.CausalPosetAndFeedback

section RedistributionRecovery
variable {V : Type} [DecidableEq V]

theorem redistribution_persistent (L : Redistribution.Law V) (s : Redistribution.Field V) :
    Persistent (Redistribution.process L) s := by
  intro w v t u q hw hv hcnt hle hen
  exact Redistribution.enabled_iff_ready.mpr
    (Redistribution.ready_mono hw hv q hcnt hle (Redistribution.enabled_iff_ready.mp hen))

theorem redistribution_possible_iff (L : Redistribution.Law V) (s : Redistribution.Field V)
    (f : V × Nat) :
    Possible (Redistribution.process L) s f ↔ Redistribution.Possible L s f :=
  ⟨fun ⟨w, t, hw, hcnt, hen⟩ => ⟨w, t, hw, hcnt, Redistribution.enabled_iff_ready.mp hen⟩,
   fun ⟨w, t, hw, hcnt, hrt⟩ => ⟨w, t, hw, hcnt, Redistribution.enabled_iff_ready.mpr hrt⟩⟩

theorem redistribution_frontier_iff (L : Redistribution.Law V) (s : Redistribution.Field V)
    (P : V × Nat → V × Nat → Prop) :
    Frontier (Redistribution.process L) s P ↔ Redistribution.Frontier L s P := by
  constructor <;> intro hF f w t hw
  · have h := hF f w t hw
    rw [Redistribution.enabled_iff_ready, redistribution_possible_iff] at h
    exact h
  · have h := hF f w t hw
    rw [← Redistribution.enabled_iff_ready, ← redistribution_possible_iff] at h
    exact h

theorem redistribution_meetClosed_iff (L : Redistribution.Law V) (s : Redistribution.Field V) :
    MeetClosed (Redistribution.process L) s ↔ Redistribution.MeetClosed L s :=
  Iff.rfl

/-- Direct recovery of the redistribution `Frontier ↔ MeetClosed` characterization from the
process-level mother theorem, without invoking any `Trigger` characterization. -/
theorem redistribution_exists_localOrder_frontier_net_iff_meetClosed
    (L : Redistribution.Law V) (s : Redistribution.Field V) :
    (∃ net : CausalEventNet (V × Nat),
      Redistribution.LocalOrder net.prec ∧ Redistribution.Frontier L s net.prec) ↔
      Redistribution.MeetClosed L s := by
  have hnet :
      (∃ net : CausalEventNet (V × Nat),
        Redistribution.LocalOrder net.prec ∧ Redistribution.Frontier L s net.prec) ↔
      (∃ net : CausalEventNet (V × Nat),
        Redistribution.LocalOrder net.prec ∧ Frontier (Redistribution.process L) s net.prec) :=
    ⟨fun ⟨net, hLoc, hF⟩ => ⟨net, hLoc, (redistribution_frontier_iff L s net.prec).mpr hF⟩,
     fun ⟨net, hLoc, hF⟩ => ⟨net, hLoc, (redistribution_frontier_iff L s net.prec).mp hF⟩⟩
  exact hnet.trans
    ((exists_localOrder_frontier_net_iff (Redistribution.process L) s).trans
      ⟨fun ⟨_, hM⟩ => hM, fun hM => ⟨redistribution_persistent L s, hM⟩⟩)

end RedistributionRecovery
end ProcessOrder

namespace Redistribution
open Dao.Core.Unfolding Dao.Core.CausalPosetAndFeedback

variable {V : Type} [DecidableEq V]

/-- Necessity direction: closure under pointwise minimum forces every `Trigger` edge to be
necessary in every legal prefix where its target is ready. -/
theorem meetClosed_imp_trigger_necessary {L : Law V} {s : Field V}
    (hM : MeetClosed L s) {e f : V × Nat} (hT : Trigger L s e f) :
    Necessary L s e f := by
  obtain ⟨net, _, hF⟩ :=
    (ProcessOrder.redistribution_exists_localOrder_frontier_net_iff_meetClosed L s).mpr hM
  exact exact_imp_trigger_necessary (frontier_imp_exact hF) hT

/-- Sufficiency (strengthened): when every `Trigger` edge is necessary, keeping from any
legal trace `w` the occurrences that also appear in any legal trace `v` yields a legal
subsequence `keepCommon w v` with pointwise-minimum site counts. -/
theorem keepCommon_trace {L : Law V} {s t u : Field V} {w v : List V}
    (hAll : ∀ e f, Trigger L s e f → Necessary L s e f)
    (hw : Trace (process L) s w t) (hv : Trace (process L) s v u) :
    ∃ r, Trace (process L) s (keepCommon w v) r :=
  ProcessOrder.keepCommon_trace_of_frontier
    ((ProcessOrder.redistribution_frontier_iff L s _).mpr (chronoNet_frontier hAll)) hw hv

theorem trigger_necessary_imp_meetClosed {L : Law V} {s : Field V}
    (hAll : ∀ e f, Trigger L s e f → Necessary L s e f) :
    MeetClosed L s := fun w v _ _ hw hv =>
  let ⟨r, hr⟩ := keepCommon_trace hAll hw hv
  ⟨keepCommon w v, r, hr, keepCommon_count w v⟩

/-- Pure trace-level criterion for universal necessity of `Trigger` edges. -/
theorem meetClosed_iff_trigger_necessary (L : Law V) (s : Field V) :
    MeetClosed L s ↔ ∀ e f, Trigger L s e f → Necessary L s e f :=
  ⟨fun hM _ _ hT => meetClosed_imp_trigger_necessary hM hT, trigger_necessary_imp_meetClosed⟩

/-- Common-DAG criterion purely from legal traces: an `Exact` `CausalEventNet (V × Nat)`
exists iff the reachable site-count multisets are closed under pointwise minimum. -/
theorem exists_exact_net_iff_meetClosed (L : Law V) (s : Field V) :
    (∃ net : CausalEventNet (V × Nat), Exact L s net.prec) ↔ MeetClosed L s :=
  (exists_exact_net_iff L s).trans (meetClosed_iff_trigger_necessary L s).symm

end Redistribution

namespace Redistribution.Line
open Dao.Core.Unfolding

/-- Concrete failure of `MeetClosed` on `2, 1, 2` (`Release.Grid.twoSources`): the two legal
traces `[-1, 0]` and `[1, 0]` intersect pointwise to `[0]`, which is not a legal trace. -/
theorem twoSources_keepCommon : keepCommon ([-1, 0] : List Int) [1, 0] = [0] := by
  decide

theorem twoSources_not_meetClosed : ¬ MeetClosed lineLaw Release.Grid.twoSources := by
  intro hM
  obtain ⟨⟨t₁, h₁⟩, ⟨t₂, h₂⟩, h₀⟩ := twoSources_either_suffices
  obtain ⟨z, r, hz, hmin⟩ := hM [-1, 0] [1, 0] t₁ t₂ h₁ h₂
  have hzero : ∀ p : Int, z.count p = if p = 0 then 1 else 0 := by
    intro p
    rw [hmin p]
    by_cases h0 : p = 0
    · subst h0; decide
    · rw [if_neg h0]
      by_cases hm1 : p = -1
      · subst hm1; decide
      · rw [List.count_cons_of_ne (Ne.symm hm1), List.count_cons_of_ne (Ne.symm h0), List.count_nil]
        exact Nat.zero_min _
  have hz0 : z = [0] := by
    cases z with
    | nil => have := hzero 0; simp at this
    | cons a zs =>
      have ha : a = 0 := by
        by_cases h : a = 0
        · exact h
        · have := hzero a; rw [if_neg h, List.count_cons_self] at this; omega
      subst ha
      cases zs with
      | nil => rfl
      | cons b bs =>
        have hb := hzero b
        by_cases h : b = 0
        · subst h; simp only [↓reduceIte, List.count_cons_self] at hb; omega
        · rw [if_neg h, List.count_cons_of_ne (fun heq => h heq.symm),
            List.count_cons_self] at hb
          omega
  subst hz0
  exact h₀ ⟨r, hz⟩

end Redistribution.Line
