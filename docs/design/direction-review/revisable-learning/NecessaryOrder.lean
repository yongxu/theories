import EventDependency

/-!
Strong conjunction-of-predecessors characterization for local redistribution:
separates "the predecessor list determines readiness" (`Reads`, allowing
disjunctive alternatives) from "every predecessor is required and all together
suffice" (`Exact` on the domain of actually `Possible` events).

An impossible event `f = (q, k)` (never ready as the `(k + 1)`-st firing at `q`
after any reachable prefix) lies outside the event domain: it is never ready,
whereas universal quantification over predecessors is vacuously true when no
predecessor exists. On `Possible` events, there exists a `CausalEventNet (V × Nat)`
satisfying `Exact L s net.prec` iff every `Trigger L s e f` edge is `Necessary L s e f`.
-/

namespace Redistribution
open Dao.Core.Unfolding Dao.Core.CausalPosetAndFeedback

variable {V : Type} [DecidableEq V]

/-- Event `f = (q, k)` (the `(k + 1)`-st firing at `q`) is actually possible:
some reachable legal prefix has `k` prior firings at `q` with `q` ready next. -/
def Possible (L : Law V) (s : Field V) (f : V × Nat) : Prop :=
  ∃ (w : List V) (t : Field V),
    Trace (process L) s w t ∧ w.count f.1 = f.2 ∧ Ready L t f.1

/-- Strong all-predecessors-required condition on the domain of `Possible` events:
at every reachable prefix with `f.2` prior firings at `f.1`, `f.1` is ready iff
every `P`-predecessor of `f` has already occurred. Impossible events are excluded. -/
def Exact (L : Law V) (s : Field V) (P : V × Nat → V × Nat → Prop) : Prop :=
  ∀ (f : V × Nat), Possible L s f →
    ∀ (w : List V) (t : Field V),
      Trace (process L) s w t → w.count f.1 = f.2 →
      (Ready L t f.1 ↔ ∀ e, P e f → e.2 < w.count e.1)

/-- Event `e` is necessary for `f`: in every reachable prefix where `f` is ready
as the next firing at `f.1`, `e` has already occurred. -/
def Necessary (L : Law V) (s : Field V) (e f : V × Nat) : Prop :=
  ∀ (w : List V) (t : Field V),
    Trace (process L) s w t → w.count f.1 = f.2 → Ready L t f.1 →
    e.2 < w.count e.1

/-- `Exact` implies `Reads` everywhere (impossible events are never ready on either side). -/
theorem exact_imp_reads {L : Law V} {s : Field V} {P : V × Nat → V × Nat → Prop}
    (hE : Exact L s P) : Reads L s P := by
  intro w v t u q hw hv hcnt hagree
  constructor
  · intro hrt
    have hP : Possible L s (q, w.count q) := ⟨w, t, hw, rfl, hrt⟩
    exact (hE (q, w.count q) hP v u hv hcnt.symm).mpr fun e hPe =>
      (hagree e hPe).mp ((hE (q, w.count q) hP w t hw rfl).mp hrt e hPe)
  · intro hru
    have hP : Possible L s (q, w.count q) := ⟨v, u, hv, hcnt.symm, hru⟩
    exact (hE (q, w.count q) hP w t hw rfl).mpr fun e hPe =>
      (hagree e hPe).mpr ((hE (q, w.count q) hP v u hv hcnt.symm).mp hru e hPe)

/-- If `P` reads readiness and every `P`-predecessor of a possible event is
necessary, then `P` is `Exact`. -/
theorem exact_of_reads_and_necessary {L : Law V} {s : Field V}
    {P : V × Nat → V × Nat → Prop}
    (hR : Reads L s P)
    (hN : ∀ e f, Possible L s f → P e f → Necessary L s e f) :
    Exact L s P := by
  intro f hPoss w t hw hcnt
  constructor
  · exact fun hrt e hPe => hN e f hPoss hPe w t hw hcnt hrt
  · intro hall
    obtain ⟨v, u, hv, hcntv, hru⟩ := hPoss
    have hagree : ∀ e, P e (f.1, w.count f.1) →
        (e.2 < w.count e.1 ↔ e.2 < v.count e.1) := by
      intro e hPe'
      have hPe : P e f := (Prod.ext rfl hcnt : (f.1, w.count f.1) = f) ▸ hPe'
      exact ⟨fun _ => hN e f ⟨v, u, hv, hcntv, hru⟩ hPe v u hv hcntv hru, fun _ => hall e hPe⟩
    exact (hR w v t u f.1 hw hv (hcnt.trans hcntv.symm) hagree).mpr hru

/-- Relation-level separation between `Reads` (predecessor list determines readiness)
and `Exact` (reads readiness and imposes only necessary predecessors on possible events). -/
theorem exactIff (L : Law V) (s : Field V) (P : V × Nat → V × Nat → Prop) :
    Exact L s P ↔
      Reads L s P ∧ ∀ e f, Possible L s f → P e f → Necessary L s e f :=
  ⟨fun hE => ⟨exact_imp_reads hE, fun e f hPoss hPe w t hw hcnt hrt =>
      (hE f hPoss w t hw hcnt).mp hrt e hPe⟩,
   fun ⟨hR, hN⟩ => exact_of_reads_and_necessary hR hN⟩

/-- Necessity direction: any `Exact` relation forces every `Trigger` edge to be necessary. -/
theorem exact_imp_trigger_necessary {L : Law V} {s : Field V}
    {P : V × Nat → V × Nat → Prop} (hE : Exact L s P)
    {e f : V × Nat} (hT : Trigger L s e f) : Necessary L s e f := by
  have hPe : P e f := (readsIff L s P).mp (exact_imp_reads hE) e f hT
  exact fun w t hw hcnt hrt => (hE f ⟨w, t, hw, hcnt, hrt⟩ w t hw hcnt).mp hrt e hPe

/-- Every `Trigger` target is actually possible. -/
theorem trigger_target_possible {L : Law V} {s : Field V} {e f : V × Nat}
    (hT : Trigger L s e f) : Possible L s f := by
  rcases hT with ⟨w, t, hw, hne, _, hf, hre, _, hrf'⟩
  refine ⟨w ++ [e.1], fire L t e.1,
    traceAppendIff.mpr ⟨t, hw, traceSingletonIff.mpr ⟨hre, rfl⟩⟩, ?_, hrf'⟩
  rw [count_snoc, if_neg hne, Nat.add_zero, hf]

theorem triggerPath_target_possible {L : Law V} {s : Field V} {e f : V × Nat}
    (hP : TriggerPath L s e f) : Possible L s f := by
  induction hP with
  | single hT => exact trigger_target_possible hT
  | step _ _ ih => exact ih

/-- From any legal trace where `e` has occurred, extract the legal prefix just
before `e` fires, where `e` is ready next and all site counts are no larger. -/
theorem prefix_before_event {L : Law V} {s t : Field V} {w : List V} {e : V × Nat}
    (hw : Trace (process L) s w t) (hocc : e.2 < w.count e.1) :
    ∃ (u : List V) (r : Field V),
      Trace (process L) s u r ∧ u.count e.1 = e.2 ∧ Ready L r e.1 ∧
        ∀ p, u.count p ≤ w.count p := by
  rw [← List.reverse_reverse w] at hw hocc ⊢
  generalize w.reverse = rv at hw hocc ⊢
  induction rv generalizing t with
  | nil => simp at hocc
  | cons a rv ih =>
    rw [List.reverse_cons] at hw hocc ⊢
    obtain ⟨m, hpre, hlast⟩ := traceAppendIff.mp hw
    obtain ⟨hra, _⟩ := traceSingletonIff.mp hlast
    by_cases hlt : e.2 < rv.reverse.count e.1
    · obtain ⟨u, r, hu, hcnt, hre, hle⟩ := ih hpre hlt
      exact ⟨u, r, hu, hcnt, hre, fun p =>
        Nat.le_trans (hle p) (by rw [count_snoc]; split <;> omega)⟩
    · rw [count_snoc] at hocc
      by_cases hae : a = e.1
      · subst hae; rw [if_pos rfl] at hocc
        exact ⟨rv.reverse, m, hpre, by omega, hra, fun p => by rw [count_snoc]; split <;> omega⟩
      · rw [if_neg hae] at hocc; omega

/-- Necessity is transitive via prefix extraction and monotonicity of occurred events. -/
theorem necessary_trans {L : Law V} {s : Field V} {a b c : V × Nat}
    (hab : Necessary L s a b) (hbc : Necessary L s b c) : Necessary L s a c := by
  intro w t hw hcnt hrc
  obtain ⟨u, r, hu, hcntb, hrb, hle⟩ := prefix_before_event hw (hbc w t hw hcnt hrc)
  exact Nat.lt_of_lt_of_le (hab u r hu hcntb hrb) (hle a.1)

/-- No actually possible event can be necessary for itself. -/
theorem necessary_irrefl_of_possible {L : Law V} {s : Field V} {e : V × Nat}
    (hPoss : Possible L s e) : ¬ Necessary L s e e := by
  rcases hPoss with ⟨w, t, hw, hcnt, hre⟩
  exact fun hN => by have := hN w t hw hcnt hre; omega

/-- Universal necessity propagates from `Trigger` to `TriggerPath`. -/
theorem triggerPath_necessary {L : Law V} {s : Field V}
    (hAll : ∀ e f, Trigger L s e f → Necessary L s e f)
    {a b : V × Nat} (hP : TriggerPath L s a b) : Necessary L s a b :=
  TriggerPath.le_of_trans hAll necessary_trans hP

/-- Cycles in `Trigger` are impossible when every `Trigger` edge is necessary,
because every `TriggerPath` target is actually possible. -/
theorem acyclic_of_trigger_necessary {L : Law V} {s : Field V}
    (hAll : ∀ e f, Trigger L s e f → Necessary L s e f) : Acyclic L s :=
  fun _ hloop => necessary_irrefl_of_possible
    (triggerPath_target_possible hloop) (triggerPath_necessary hAll hloop)

/-- When every `Trigger` edge is necessary, `triggerNet` satisfies `Exact`. -/
theorem triggerNet_exact {L : Law V} {s : Field V}
    (hAll : ∀ e f, Trigger L s e f → Necessary L s e f) :
    Exact L s (triggerNet L s (acyclic_of_trigger_necessary hAll)).prec :=
  exact_of_reads_and_necessary
    (triggerNet_reads L s (acyclic_of_trigger_necessary hAll))
    (fun _ _ _ hP => triggerPath_necessary hAll hP)

/-- Main characterization: a `CausalEventNet (V × Nat)` satisfying `Exact` on all
possible events exists iff every `Trigger` edge is necessary. Contrast with
`exists_net_iff_acyclic`, where `Reads` requires only acyclicity of `Trigger`. -/
theorem exists_exact_net_iff (L : Law V) (s : Field V) :
    (∃ net : CausalEventNet (V × Nat), Exact L s net.prec) ↔
      ∀ e f, Trigger L s e f → Necessary L s e f :=
  ⟨fun ⟨_, hE⟩ _ _ hT => exact_imp_trigger_necessary hE hT,
   fun hAll => ⟨triggerNet L s (acyclic_of_trigger_necessary hAll), triggerNet_exact hAll⟩⟩

end Redistribution
