import Chronology
import Intersection

set_option autoImplicit false

/-!
Word-language generation and uniqueness on `Possible` events for `Redistribution`:

1. For an arbitrary finite site word `w : List V`, `Spells L s P w` states purely from the
   real event domain `Possible L s` and the graph relation `P` (via `SupplyOrder.Occurs` and
   `SupplyOrder.Respects`) that every occurring event in `w` is `Possible L s` and every
   `P`-predecessor occurs strictly earlier in `w`. `spells_iff_split` proves this coincides
   with the split characterization: for every `w = u ++ [p] ++ v`, `(p, u.count p)` is
   `Possible L s` and all its `P`-predecessors have already occurred in `u`.
2. Generating exactly all legal finite words (`∀ w, Feasible (process L) s w ↔ Spells L s P w`)
   is equivalent unconditionally to `Exact L s P`, and under `LocalOrder P` to `Frontier L s P`.
   Consequently, a locally ordered `CausalEventNet (V × Nat)` generating exactly the legal word
   language exists iff `MeetClosed L s` (witnessed by `chronoNet`).
3. Uniqueness on the real event domain (`Possible L s`): for any locally ordered
   `CausalEventNet (V × Nat)` generating all legal words via `Spells`, its strict precedence
   into every possible event `f` is uniquely forced to be `Necessary L s`
   (`net_prec_iff_necessary_of_spells`, `spells_net_unique_on_possible`), proved by filtering
   a witness prefix of `f` to its `net.prec`-ancestors while preserving order and occurrence
   indices (`exists_spells_downClosed`).
4. 1D line specializations: single-source `Line.gridNet` generates exactly all legal words
   on any resting field (and is uniquely `Necessary` on possible events); by
   `Line.twoSources_not_meetClosed`, `2, 1, 2` admits no such `CausalEventNet`.
-/

namespace Redistribution
open Dao.Core.Unfolding Dao.Core.CausalPosetAndFeedback Redistribution.SupplyOrder

private theorem snoc_ind {α : Type} {motive : List α → Prop}
    (nil : motive []) (snoc : ∀ w a, motive w → motive (w ++ [a])) (w : List α) :
    motive w := by
  rw [← List.reverse_reverse w]
  induction w.reverse with
  | nil => exact nil
  | cons a rv ih => rw [List.reverse_cons]; exact snoc rv.reverse a ih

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

theorem spells_nil (L : Law V) (s : Field V) (P : V × Nat → V × Nat → Prop) :
    Spells L s P [] :=
  ⟨fun _ h => absurd h (by simp [Occurs]), fun _ _ h => absurd h (by simp [Occurs])⟩

theorem spells_snoc_iff (L : Law V) (s : Field V) (P : V × Nat → V × Nat → Prop)
    (w : List V) (p : V) :
    Spells L s P (w ++ [p]) ↔
      Spells L s P w ∧ Possible L s (p, w.count p) ∧
        ∀ e, P e (p, w.count p) → e.2 < w.count e.1 := by
  rw [spells_iff_split, spells_iff_split]
  constructor
  · intro h
    refine ⟨fun u v q hw => h u (v ++ [p]) q (by rw [hw]; simp [List.append_assoc]),
      h w [] p (by simp)⟩
  · rintro ⟨hw, hPoss, hPre⟩ u v q heq
    induction v using snoc_ind with
    | nil =>
      simp only [List.append_nil] at heq
      have hlen := congrArg List.length heq
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      have ⟨h1, h2⟩ := List.append_inj heq (by omega)
      have hqp : p = q := by simpa using h2
      subst h1; subst hqp
      exact ⟨hPoss, hPre⟩
    | snoc v' r _ =>
      have heq' : w ++ [p] = (u ++ [q] ++ v') ++ [r] := by
        simpa [List.append_assoc] using heq
      have hlen := congrArg List.length heq'
      have ⟨h1, _⟩ := List.append_inj heq' (by
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega)
      exact hw u v' q h1

/-! ## 2. Exact word-language equivalence with `Exact`, `Frontier`, and `MeetClosed` -/

theorem feasible_snoc_iff {L : Law V} {s : Field V} {w : List V} {p : V} :
    Feasible (process L) s (w ++ [p]) ↔
      ∃ m, Trace (process L) s w m ∧ Ready L m p := by
  rw [feasibleAppendIff]
  constructor
  · rintro ⟨m, hm, _, ht⟩
    exact ⟨m, hm, (traceSingletonIff.mp ht).1⟩
  · rintro ⟨m, hm, hr⟩
    exact ⟨m, hm, fire L m p, traceSingletonIff.mpr ⟨hr, rfl⟩⟩

theorem feasible_snoc_iff_ready {L : Law V} {s t : Field V} {w : List V}
    (hw : Trace (process L) s w t) (p : V) :
    Feasible (process L) s (w ++ [p]) ↔ Ready L t p := by
  rw [feasible_snoc_iff]
  refine ⟨fun ⟨m, hm, hr⟩ => ?_, fun hr => ⟨t, hw, hr⟩⟩
  have heq : m p = t p := stock_eq_of_count_eq hm hw (fun _ => rfl) p
  unfold Ready at hr ⊢
  omega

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
    induction w using snoc_ind with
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
is equivalent to `MeetClosed L s`. -/
theorem exists_localOrder_spells_net_iff_meetClosed (L : Law V) (s : Field V) :
    (∃ net : CausalEventNet (V × Nat),
      LocalOrder net.prec ∧
        ∀ w : List V, Feasible (process L) s w ↔ Spells L s net.prec w) ↔
      MeetClosed L s := by
  have h1 :
      (∃ net : CausalEventNet (V × Nat),
        LocalOrder net.prec ∧
          ∀ w : List V, Feasible (process L) s w ↔ Spells L s net.prec w) ↔
      (∃ net : CausalEventNet (V × Nat), LocalOrder net.prec ∧ Frontier L s net.prec) :=
    ⟨fun ⟨net, hLoc, hGen⟩ =>
      ⟨net, hLoc, (feasible_iff_spells_iff_frontier_of_localOrder L s hLoc).mp hGen⟩,
     fun ⟨net, hLoc, hF⟩ =>
      ⟨net, hLoc, (feasible_iff_spells_iff_frontier_of_localOrder L s hLoc).mpr hF⟩⟩
  exact h1.trans
    ((exists_localOrder_frontier_net_iff L s).trans (meetClosed_iff_trigger_necessary L s).symm)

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
occurring events of `w` satisfying `D` without changing their occurrence indices. -/
theorem exists_spells_downClosed {L : Law V} {s : Field V}
    {P : V × Nat → V × Nat → Prop} {D : V × Nat → Prop}
    (hLoc : LocalOrder P) (hDown : ∀ a b, P a b → D b → D a)
    {w : List V} (hw : Spells L s P w) :
    ∃ u : List V, u.Sublist w ∧ Spells L s P u ∧
      ∀ g, Occurs u g ↔ Occurs w g ∧ D g := by
  induction w using snoc_ind with
  | nil =>
    exact ⟨[], .slnil, spells_nil L s P, fun _ => by simp [Occurs]⟩
  | snoc w p ih =>
    obtain ⟨hw', hPoss, hPre⟩ := (spells_snoc_iff L s P w p).mp hw
    obtain ⟨u, hsub, hu, hocc⟩ := ih hw'
    by_cases hDp : D (p, w.count p)
    · have hcnt : u.count p = w.count p := by
        apply Nat.le_antisymm
        · apply Nat.le_of_not_lt
          intro hgt
          exact Nat.lt_irrefl _ ((hocc (p, w.count p)).mp hgt).1
        · apply Nat.le_of_not_lt
          intro hlt
          exact Nat.lt_irrefl _ ((hocc (p, u.count p)).mpr
            ⟨hlt, hDown _ _ (hLoc p (u.count p) (w.count p) hlt) hDp⟩)
      refine ⟨u ++ [p], hsub.append (.refl [p]), ?_, ?_⟩
      · refine (spells_snoc_iff L s P u p).mpr ⟨hu, by rwa [hcnt], fun e hPe => ?_⟩
        rw [hcnt] at hPe
        exact (hocc e).mpr ⟨hPre e hPe, hDown e (p, w.count p) hPe hDp⟩
      · intro ⟨q, k⟩
        unfold Occurs
        dsimp only
        rw [count_snoc, count_snoc]
        by_cases hpq : p = q
        · subst hpq
          simp only [↓reduceIte, hcnt]
          refine ⟨fun hk => ⟨hk, ?_⟩, fun h => h.1⟩
          by_cases hkeq : k = w.count p
          · exact hkeq ▸ hDp
          · exact hDown _ _ (hLoc p k (w.count p) (by omega)) hDp
        · simp only [hpq, ↓reduceIte, Nat.add_zero]
          exact hocc (q, k)
    · refine ⟨u, hsub.trans (List.sublist_append_left w [p]), hu, ?_⟩
      intro ⟨q, k⟩
      unfold Occurs
      dsimp only
      rw [count_snoc]
      by_cases hpq : p = q
      · subst hpq
        simp only [↓reduceIte]
        constructor
        · intro hk
          obtain ⟨hkw, hDk⟩ := (hocc (p, k)).mp hk
          exact ⟨Nat.lt_succ_of_lt hkw, hDk⟩
        · rintro ⟨hk, hDk⟩
          have hne : k ≠ w.count p := fun hEq => hDp (hEq ▸ hDk)
          exact (hocc (p, k)).mpr ⟨by show k < w.count p; omega, hDk⟩
      · simp only [hpq, ↓reduceIte, Nat.add_zero]
        exact hocc (q, k)

/-- Uniqueness on the real event domain (`Possible L s`): for any locally ordered
`CausalEventNet (V × Nat)` that generates all legal finite words via `Spells`, its strict
precedence into any possible event `f` coincides with `Necessary L s`. -/
theorem net_prec_iff_necessary_of_spells {L : Law V} {s : Field V}
    {net : CausalEventNet (V × Nat)} (hLoc : LocalOrder net.prec)
    (hGen : ∀ w : List V, Feasible (process L) s w ↔ Spells L s net.prec w)
    {e f : V × Nat} (hPoss : Possible L s f) :
    net.prec e f ↔ Necessary L s e f := by
  have hE : Exact L s net.prec := (feasible_iff_spells_iff_exact L s net.prec).mp hGen
  constructor
  · exact ((exactIff L s net.prec).mp hE).2 e f hPoss
  · intro hNec
    obtain ⟨w, t, hw, hcnt, hrf⟩ := hPoss
    have hSpW : Spells L s net.prec w := (hGen w).mp ⟨t, hw⟩
    obtain ⟨u, _, hSpU, hocc⟩ := exists_spells_downClosed hLoc
      (D := fun g => net.prec g f) (fun _ _ hab hbf => net.precTrans hab hbf) hSpW
    have hcntU : u.count f.1 = f.2 := by
      apply Nat.le_antisymm
      · apply Nat.le_of_not_lt
        intro hgt
        have hlt : f.2 < w.count f.1 := ((hocc f).mp hgt).1
        omega
      · apply Nat.le_of_not_lt
        intro hlt
        have hP : net.prec (f.1, u.count f.1) f := by
          rcases f with ⟨q, k⟩
          exact hLoc q (u.count q) k hlt
        exact Nat.lt_irrefl _ ((hocc (f.1, u.count f.1)).mpr
          ⟨by show u.count f.1 < w.count f.1; omega, hP⟩)
    obtain ⟨r, hu⟩ := (hGen u).mpr hSpU
    have hrfU : Ready L r f.1 := by
      refine (hE f ⟨w, t, hw, hcnt, hrf⟩ u r hu hcntU).mpr fun g hPg => ?_
      have hgw : g.2 < w.count g.1 := (hE f ⟨w, t, hw, hcnt, hrf⟩ w t hw hcnt).mp hrf g hPg
      exact (hocc g).mpr ⟨hgw, hPg⟩
    exact ((hocc e).mp (hNec u r hu hcntU hrfU)).2

theorem net_prec_iff_necessary_of_frontier {L : Law V} {s : Field V}
    {net : CausalEventNet (V × Nat)} (hLoc : LocalOrder net.prec)
    (hF : Frontier L s net.prec)
    {e f : V × Nat} (hPoss : Possible L s f) :
    net.prec e f ↔ Necessary L s e f :=
  net_prec_iff_necessary_of_spells hLoc
    ((feasible_iff_spells_iff_frontier_of_localOrder L s hLoc).mpr hF) hPoss

/-- Any two locally ordered `CausalEventNet`s generating the legal word language agree on all
precedence edges into `Possible L s` events. -/
theorem spells_net_unique_on_possible {L : Law V} {s : Field V}
    {net₁ net₂ : CausalEventNet (V × Nat)}
    (hLoc₁ : LocalOrder net₁.prec) (hLoc₂ : LocalOrder net₂.prec)
    (hGen₁ : ∀ w : List V, Feasible (process L) s w ↔ Spells L s net₁.prec w)
    (hGen₂ : ∀ w : List V, Feasible (process L) s w ↔ Spells L s net₂.prec w)
    {e f : V × Nat} (hPoss : Possible L s f) :
    net₁.prec e f ↔ net₂.prec e f :=
  (net_prec_iff_necessary_of_spells hLoc₁ hGen₁ hPoss).trans
    (net_prec_iff_necessary_of_spells hLoc₂ hGen₂ hPoss).symm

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

/-- `Line.gridNet` is the unique locally ordered causal order on the possible events of any
single-source resting field. -/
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
