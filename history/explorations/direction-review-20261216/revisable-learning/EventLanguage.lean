import Chronology
import Intersection
import ProcessLanguage

set_option autoImplicit false

/-!
Word-language generation and uniqueness on `Possible` events for `Redistribution`:

1. For an arbitrary finite site word `w : List V`, `Spells L s P w` states purely from the
   real event domain `Possible L s` and the graph relation `P` (via `SupplyOrder.Occurs` and
   `SupplyOrder.Respects`) that every occurring event in `w` is `Possible L s` and every
   `P`-predecessor occurs strictly earlier in `w`. `spells_iff_split` proves this coincides
   with the split characterization, which via `ProcessOrder.redistribution_possible_iff`
   bridges `Spells L s P` word-by-word to `ProcessLanguage.Spells (process L) s P`
   (`spells_iff_processLanguage`), while `enabled_iff_ready` bridges `Necessary L s` to
   `ProcessOrder.Necessary (process L) s` (`necessary_iff_processOrder`).
2. Generating exactly all legal finite words (`∀ w, Feasible (process L) s w ↔ Spells L s P w`)
   is equivalent unconditionally to `Exact L s P` (without `LocalOrder`), and under `LocalOrder P`
   to `Frontier L s P`. Existence of a locally ordered `CausalEventNet (V × Nat)` generating
   exactly the legal word language specializes `ProcessLanguage.exists_localOrder_spells_net_iff`
   to `MeetClosed L s` (witnessed by `chronoNet`), while `exists_spells_net_iff_meetClosed`
   retains the redistribution-specific `Exact` criterion without `LocalOrder`.
3. Uniqueness on the real event domain (`Possible L s`): downward-closed filtering
   (`exists_spells_downClosed`) and uniqueness of transitive precedence into every possible target
   (`net_prec_iff_necessary_of_spells`, `net_prec_iff_necessary_of_frontier`,
   `spells_net_unique_on_possible`) specialize the general process-level derivations in
   `ProcessLanguage` directly.
4. 1D line specializations: single-source `Line.gridNet` generates exactly all legal words
   on any resting field (and its transitive precedence is uniquely `Necessary` on possible
   targets); by `Line.twoSources_not_meetClosed`, `2, 1, 2` admits no such `CausalEventNet`.
-/

namespace Redistribution
open Dao.Core.Unfolding Dao.Core.CausalPosetAndFeedback Redistribution.SupplyOrder

section
variable {V : Type} [DecidableEq V]

/-! ## 1. Pure graph-spelled finite words (`Spells`) -/

/-- A finite site word `w` is spelled by predecessor relation `P` on the real event domain
`Possible L s`: every occurring event `(p, k)` in `w` is `Possible L s`, and every `P`-edge
into an occurring event is respected in `w`. Does not mention `Feasible`, `Trace`, or `Ready`
of `w`. -/
def Spells (L : Law V) (s : Field V) (P : V × Nat → V × Nat → Prop) (w : List V) : Prop :=
  (∀ f, Occurs w f → Possible L s f) ∧ Respects P w

/-- Split characterization of `Spells`: at every split `w = u ++ [p] ++ v`, the event
`(p, u.count p)` is `Possible L s` and all of its `P`-predecessors have occurred in `u`. -/
theorem spells_iff_split (L : Law V) (s : Field V) (P : V × Nat → V × Nat → Prop) (w : List V) :
    Spells L s P w ↔
      ∀ (u v : List V) (p : V), w = u ++ [p] ++ v →
        Possible L s (p, u.count p) ∧ ∀ e, P e (p, u.count p) → e.2 < u.count e.1 := by
  constructor
  · rintro ⟨hPoss, hResp⟩ u v p rfl
    have hocc : Occurs (u ++ [p] ++ v) (p, u.count p) := by
      unfold Occurs
      simp only [List.count_append, List.count_cons_self, List.count_nil]
      omega
    refine ⟨hPoss _ hocc, fun e hPe => ?_⟩
    have hlt := (lt_prefixBefore_count_iff hocc).mpr (hResp e (p, u.count p) hocc hPe)
    have hpre : prefixBefore (u ++ [p] ++ v) p (u.count p) = u := by
      simpa only [List.append_assoc, List.singleton_append] using prefixBefore_append_eq u v p
    rwa [hpre] at hlt
  · intro hSplit
    refine ⟨fun ⟨p, k⟩ hf => ?_, fun e ⟨p, k⟩ hf hPe => ?_⟩
    · obtain ⟨v, hw, hc⟩ := prefixBefore_split w p k hf
      have hw' : w = prefixBefore w p k ++ [p] ++ v := by
        simpa only [List.append_assoc, List.singleton_append] using hw
      have h := (hSplit (prefixBefore w p k) v p hw').1
      rwa [hc] at h
    · obtain ⟨v, hw, hc⟩ := prefixBefore_split w p k hf
      have hw' : w = prefixBefore w p k ++ [p] ++ v := by
        simpa only [List.append_assoc, List.singleton_append] using hw
      have h := (hSplit (prefixBefore w p k) v p hw').2 e (by rwa [hc])
      exact (lt_prefixBefore_count_iff hf).mp h

/-- Word-by-word bridge between redistribution `Spells` and general `ProcessLanguage.Spells`. -/
theorem spells_iff_processLanguage (L : Law V) (s : Field V)
    (P : V × Nat → V × Nat → Prop) (w : List V) :
    Spells L s P w ↔ ProcessLanguage.Spells (process L) s P w := by
  rw [spells_iff_split]
  constructor <;> intro h u v p hw <;> obtain ⟨hPoss, hPre⟩ := h u v p hw
  · exact ⟨(ProcessOrder.redistribution_possible_iff L s _).mpr hPoss, hPre⟩
  · exact ⟨(ProcessOrder.redistribution_possible_iff L s _).mp hPoss, hPre⟩

/-- Bridge between redistribution `Necessary` and general `ProcessOrder.Necessary`. -/
theorem necessary_iff_processOrder (L : Law V) (s : Field V) (e f : V × Nat) :
    Necessary L s e f ↔ ProcessOrder.Necessary (process L) s e f := by
  constructor <;> intro hN w t hw hcnt h
  · exact hN w t hw hcnt (enabled_iff_ready.mp h)
  · exact hN w t hw hcnt (enabled_iff_ready.mpr h)

/-- Every redistribution process is same-word `Uniform` (via persistence). -/
theorem process_uniform (L : Law V) (s : Field V) :
    ProcessLanguage.Uniform (process L) s :=
  ProcessLanguage.persistent_imp_uniform (ProcessOrder.redistribution_persistent L s)

theorem spells_nil (L : Law V) (s : Field V) (P : V × Nat → V × Nat → Prop) :
    Spells L s P [] :=
  (spells_iff_processLanguage L s P []).mpr (ProcessLanguage.spells_nil (process L) s P)

theorem spells_snoc_iff (L : Law V) (s : Field V) (P : V × Nat → V × Nat → Prop)
    (w : List V) (p : V) :
    Spells L s P (w ++ [p]) ↔
      Spells L s P w ∧ Possible L s (p, w.count p) ∧
        ∀ e, P e (p, w.count p) → e.2 < w.count e.1 := by
  rw [spells_iff_processLanguage, spells_iff_processLanguage,
    ← ProcessOrder.redistribution_possible_iff]
  exact ProcessLanguage.spells_snoc_iff (process L) s P w p

/-! ## 2. Exact word-language equivalence with `Exact`, `Frontier`, and `MeetClosed` -/

theorem feasible_snoc_iff {L : Law V} {s : Field V} {w : List V} {p : V} :
    Feasible (process L) s (w ++ [p]) ↔
      ∃ m, Trace (process L) s w m ∧ Ready L m p := by
  rw [ProcessLanguage.feasible_snoc_iff]
  exact ⟨fun ⟨m, hm, hen⟩ => ⟨m, hm, enabled_iff_ready.mp hen⟩,
    fun ⟨m, hm, hr⟩ => ⟨m, hm, enabled_iff_ready.mpr hr⟩⟩

theorem feasible_snoc_iff_ready {L : Law V} {s t : Field V} {w : List V}
    (hw : Trace (process L) s w t) (p : V) :
    Feasible (process L) s (w ++ [p]) ↔ Ready L t p :=
  (ProcessLanguage.feasible_snoc_iff_enabled_of_uniform
    (process_uniform L s) hw p).trans enabled_iff_ready

/-- Unconditional relation-level characterization: `Spells L s P` coincides with
`Feasible (process L) s` on all finite words iff `Exact L s P`. -/
theorem feasible_iff_spells_iff_exact (L : Law V) (s : Field V)
    (P : V × Nat → V × Nat → Prop) :
    (∀ w : List V, Feasible (process L) s w ↔ Spells L s P w) ↔ Exact L s P := by
  constructor
  · intro hGen f hPoss w t hw hcnt
    have hSpW : Spells L s P w := (hGen w).mp ⟨t, hw⟩
    have hEq := hGen (w ++ [f.1])
    rw [feasible_snoc_iff_ready hw f.1, spells_snoc_iff] at hEq
    have hf : (f.1, w.count f.1) = f := Prod.ext rfl hcnt
    rw [hf] at hEq
    exact ⟨fun hr => (hEq.mp hr).2.2, fun hall => hEq.mpr ⟨hSpW, hPoss, hall⟩⟩
  · intro hE w
    induction w using ProcessLanguage.snoc_ind with
    | nil =>
      exact ⟨fun _ => spells_nil L s P, fun _ => ⟨s, .nil s⟩⟩
    | snoc w p ih =>
      rw [feasible_snoc_iff, spells_snoc_iff]
      constructor
      · rintro ⟨m, hm, hr⟩
        have hPoss : Possible L s (p, w.count p) := ⟨w, m, hm, rfl, hr⟩
        exact ⟨ih.mp ⟨m, hm⟩, hPoss, (hE (p, w.count p) hPoss w m hm rfl).mp hr⟩
      · rintro ⟨hSpW, hPoss, hall⟩
        obtain ⟨m, hm⟩ := ih.mpr hSpW
        exact ⟨m, hm, (hE (p, w.count p) hPoss w m hm rfl).mpr hall⟩

/-- Under `LocalOrder P`, exact word-language generation via `Spells` is equivalent to `Frontier`. -/
theorem feasible_iff_spells_iff_frontier_of_localOrder (L : Law V) (s : Field V)
    {P : V × Nat → V × Nat → Prop} (hLoc : LocalOrder P) :
    (∀ w : List V, Feasible (process L) s w ↔ Spells L s P w) ↔ Frontier L s P :=
  (feasible_iff_spells_iff_exact L s P).trans (frontier_iff_exact_of_localOrder hLoc).symm

/-- Existence of a locally ordered `CausalEventNet` generating exactly all legal finite words
is equivalent to `MeetClosed L s`, specializing `ProcessLanguage.exists_localOrder_spells_net_iff`. -/
theorem exists_localOrder_spells_net_iff_meetClosed (L : Law V) (s : Field V) :
    (∃ net : CausalEventNet (V × Nat),
      LocalOrder net.prec ∧
        ∀ w : List V, Feasible (process L) s w ↔ Spells L s net.prec w) ↔
      MeetClosed L s := by
  have h1 :
      (∃ net : CausalEventNet (V × Nat),
        LocalOrder net.prec ∧
          ∀ w : List V, Feasible (process L) s w ↔ Spells L s net.prec w) ↔
      (∃ net : CausalEventNet (V × Nat),
        LocalOrder net.prec ∧
          ∀ w : List V, Feasible (process L) s w ↔ ProcessLanguage.Spells (process L) s net.prec w) :=
    ⟨fun ⟨net, hLoc, hGen⟩ =>
      ⟨net, hLoc, fun w => (hGen w).trans (spells_iff_processLanguage L s net.prec w)⟩,
     fun ⟨net, hLoc, hGen⟩ =>
      ⟨net, hLoc, fun w => (hGen w).trans (spells_iff_processLanguage L s net.prec w).symm⟩⟩
  have hWP : ProcessLanguage.WordPersistent (process L) s :=
    ((ProcessLanguage.persistent_iff_wordPersistent_and_uniform (process L) s).mp
      (ProcessOrder.redistribution_persistent L s)).1
  exact h1.trans
    ((ProcessLanguage.exists_localOrder_spells_net_iff (process L) s).trans
      ⟨fun ⟨_, hM⟩ => hM, fun hM => ⟨hWP, hM⟩⟩)

/-- Even without `LocalOrder`, existence of a `CausalEventNet` generating all legal words via
`Spells` is already equivalent to `MeetClosed L s`. -/
theorem exists_spells_net_iff_meetClosed (L : Law V) (s : Field V) :
    (∃ net : CausalEventNet (V × Nat),
      ∀ w : List V, Feasible (process L) s w ↔ Spells L s net.prec w) ↔
      MeetClosed L s := by
  have h1 :
      (∃ net : CausalEventNet (V × Nat),
        ∀ w : List V, Feasible (process L) s w ↔ Spells L s net.prec w) ↔
      (∃ net : CausalEventNet (V × Nat), Exact L s net.prec) :=
    ⟨fun ⟨net, hGen⟩ => ⟨net, (feasible_iff_spells_iff_exact L s net.prec).mp hGen⟩,
     fun ⟨net, hE⟩ => ⟨net, (feasible_iff_spells_iff_exact L s net.prec).mpr hE⟩⟩
  exact h1.trans (exists_exact_net_iff_meetClosed L s)

/-- Explicit canonical witness: under `MeetClosed L s`, `chronoNet` generates all legal words. -/
theorem chronoNet_spells {L : Law V} {s : Field V} (hM : MeetClosed L s) (w : List V) :
    Feasible (process L) s w ↔
      Spells L s (chronoNet L s (chronoAcyclic_of_trigger_necessary
        ((meetClosed_iff_trigger_necessary L s).mp hM))).prec w :=
  (feasible_iff_spells_iff_frontier_of_localOrder L s (chronoNet_localOrder L s _)).mpr
    (chronoNet_frontier ((meetClosed_iff_trigger_necessary L s).mp hM)) w

/-! ## 3. Downward-closed filtering and uniqueness on `Possible` events -/

/-- Filtering a `Spells`-valid word `w` to any `P`-downward-closed predicate `D` under
`LocalOrder P` preserves `Spells` and relative order (`Sublist`), and keeps exactly the
occurring events of `w` satisfying `D` without changing their occurrence indices.
Specializes `ProcessLanguage.exists_spells_downClosed`. -/
theorem exists_spells_downClosed {L : Law V} {s : Field V}
    {P : V × Nat → V × Nat → Prop} {D : V × Nat → Prop}
    (hLoc : LocalOrder P) (hDown : ∀ a b, P a b → D b → D a)
    {w : List V} (hw : Spells L s P w) :
    ∃ u : List V, u.Sublist w ∧ Spells L s P u ∧
      ∀ g, Occurs u g ↔ Occurs w g ∧ D g := by
  obtain ⟨u, hsub, hu, hocc⟩ :=
    ProcessLanguage.exists_spells_downClosed hLoc hDown ((spells_iff_processLanguage L s P w).mp hw)
  exact ⟨u, hsub, (spells_iff_processLanguage L s P u).mpr hu, hocc⟩

/-- Uniqueness on the real event domain (`Possible L s`): for any locally ordered
`CausalEventNet (V × Nat)` that generates all legal finite words via `Spells`, its transitive
precedence into any possible target `f` coincides with `Necessary L s`.
Specializes `ProcessLanguage.net_prec_iff_necessary_of_spells`. -/
theorem net_prec_iff_necessary_of_spells {L : Law V} {s : Field V}
    {net : CausalEventNet (V × Nat)} (hLoc : LocalOrder net.prec)
    (hGen : ∀ w : List V, Feasible (process L) s w ↔ Spells L s net.prec w)
    {e f : V × Nat} (hPoss : Possible L s f) :
    net.prec e f ↔ Necessary L s e f :=
  (ProcessLanguage.net_prec_iff_necessary_of_spells hLoc
      (fun w => (hGen w).trans (spells_iff_processLanguage L s net.prec w))
      ((ProcessOrder.redistribution_possible_iff L s f).mpr hPoss)).trans
    (necessary_iff_processOrder L s e f).symm

theorem net_prec_iff_necessary_of_frontier {L : Law V} {s : Field V}
    {net : CausalEventNet (V × Nat)} (hLoc : LocalOrder net.prec)
    (hF : Frontier L s net.prec)
    {e f : V × Nat} (hPoss : Possible L s f) :
    net.prec e f ↔ Necessary L s e f :=
  (ProcessLanguage.net_prec_iff_necessary_of_frontier hLoc
      ((ProcessOrder.redistribution_frontier_iff L s net.prec).mpr hF)
      ((ProcessOrder.redistribution_possible_iff L s f).mpr hPoss)).trans
    (necessary_iff_processOrder L s e f).symm

/-- Any two locally ordered `CausalEventNet`s generating the legal word language agree on all
transitive precedence edges into `Possible L s` events.
Specializes `ProcessLanguage.spells_net_unique_on_possible`. -/
theorem spells_net_unique_on_possible {L : Law V} {s : Field V}
    {net₁ net₂ : CausalEventNet (V × Nat)}
    (hLoc₁ : LocalOrder net₁.prec) (hLoc₂ : LocalOrder net₂.prec)
    (hGen₁ : ∀ w : List V, Feasible (process L) s w ↔ Spells L s net₁.prec w)
    (hGen₂ : ∀ w : List V, Feasible (process L) s w ↔ Spells L s net₂.prec w)
    {e f : V × Nat} (hPoss : Possible L s f) :
    net₁.prec e f ↔ net₂.prec e f :=
  ProcessLanguage.spells_net_unique_on_possible hLoc₁ hLoc₂
    (fun w => (hGen₁ w).trans (spells_iff_processLanguage L s net₁.prec w))
    (fun w => (hGen₂ w).trans (spells_iff_processLanguage L s net₂.prec w))
    ((ProcessOrder.redistribution_possible_iff L s f).mpr hPoss)

/-- Under `MeetClosed L s`, `ChronoPath L s` coincides with `Necessary L s` on all possible
targets. -/
theorem chronoPath_iff_necessary_of_meetClosed {L : Law V} {s : Field V}
    (hM : MeetClosed L s) {e f : V × Nat} (hPoss : Possible L s f) :
    ChronoPath L s e f ↔ Necessary L s e f :=
  net_prec_iff_necessary_of_spells
    (chronoNet_localOrder L s _) (chronoNet_spells hM) hPoss

end
end Redistribution

/-! ## 4. 1D line specializations (`Line.gridNet` and `2, 1, 2`) -/

namespace Redistribution.Line
open Dao.Core.Unfolding Dao.Core.CausalPosetAndFeedback

/-- Single-source 1D line (`Line.gridNet`) generates exactly all legal finite words on any
resting field with one grain added at `0`. -/
theorem grid_spells {s : Release.Field} (r : Release.Rest s) (w : List Int) :
    Feasible (process lineLaw) (Release.add s 0) w ↔
      Spells lineLaw (Release.add s 0) gridNet.prec w :=
  (feasible_iff_spells_iff_frontier_of_localOrder lineLaw (Release.add s 0)
    gridNet_localOrder).mpr (grid_frontier r) w

theorem grid_release_feasible_iff_spells {s : Release.Field} (r : Release.Rest s) (w : List Int) :
    (∃ t, Generative.Trace Release.line (Release.add s 0) w t) ↔
      Spells lineLaw (Release.add s 0) gridNet.prec w :=
  ⟨fun ⟨t, ht⟩ => (grid_spells r w).mp ⟨t, trace_iff.mp ht⟩,
   fun hSp => let ⟨t, ht⟩ := (grid_spells r w).mpr hSp; ⟨t, trace_iff.mpr ht⟩⟩

theorem grid_meetClosed {s : Release.Field} (r : Release.Rest s) :
    MeetClosed lineLaw (Release.add s 0) :=
  (exists_localOrder_spells_net_iff_meetClosed lineLaw (Release.add s 0)).mp
    ⟨gridNet, gridNet_localOrder, grid_spells r⟩

/-- `Line.gridNet` gives the unique locally ordered transitive causal order on the possible
targets of any single-source resting field. -/
theorem grid_prec_iff_necessary {s : Release.Field} (r : Release.Rest s)
    {e f : Int × Nat} (hPoss : Possible lineLaw (Release.add s 0) f) :
    gridNet.prec e f ↔ Necessary lineLaw (Release.add s 0) e f :=
  net_prec_iff_necessary_of_spells gridNet_localOrder (grid_spells r) hPoss

/-- `2, 1, 2` (`Release.Grid.twoSources`) admits no locally ordered `CausalEventNet` generating
all and only its legal finite words, directly from `twoSources_not_meetClosed`. -/
theorem twoSources_no_localOrder_spells_net :
    ¬ ∃ net : CausalEventNet (Int × Nat),
      LocalOrder net.prec ∧
        ∀ w : List Int,
          Feasible (process lineLaw) Release.Grid.twoSources w ↔
            Spells lineLaw Release.Grid.twoSources net.prec w :=
  fun h => twoSources_not_meetClosed
    ((exists_localOrder_spells_net_iff_meetClosed lineLaw Release.Grid.twoSources).mp h)

/-- Even without `LocalOrder`, `2, 1, 2` admits no `CausalEventNet` generating its legal word
language via `Spells`. -/
theorem twoSources_no_spells_net :
    ¬ ∃ net : CausalEventNet (Int × Nat),
      ∀ w : List Int,
        Feasible (process lineLaw) Release.Grid.twoSources w ↔
          Spells lineLaw Release.Grid.twoSources net.prec w :=
  fun h => twoSources_not_meetClosed
    ((exists_spells_net_iff_meetClosed lineLaw Release.Grid.twoSources).mp h)

end Redistribution.Line
