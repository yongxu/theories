import Redistribution
import Dao.Core.CausalPosetAndFeedback

/-!
Stage 1 mother theorem for local redistribution on an arbitrary site type `V`:
a relation `P` on events `V × Nat` (where `(p, k)` is the `(k + 1)`-st firing at `p`)
determines readiness of every next local release across all reachable prefixes (`Reads L s P`)
if and only if `P` contains every single-step enabling edge (`Trigger L s`).
Consequently, a common strict partial order `net : CausalEventNet (V × Nat)` satisfying
`Reads L s net.prec` exists if and only if `Trigger L s` is acyclic, with the transitive
closure of `Trigger L s` as the least such strict partial order. At the general process level,
`ProcessOrder.persistent_imp_reads_all` records that `ProcessOrder.Persistent` implies
universal `EventDependency.Reads` for `Enabled`.
-/

namespace EventDependency
open Dao.Core.Unfolding

section Generic
variable {S A : Type} [DecidableEq A]

/-- Single-step enabling edge between events `(a, k)` (the `(k + 1)`-st occurrence of `a`)
for a process with readiness predicate `ready` and successor function `step`. -/
def Trigger (proc : Process S A) (ready : S → A → Prop) (step : S → A → S)
    (s : S) (e f : A × Nat) : Prop :=
  ∃ (w : List A) (t : S),
    Trace proc s w t ∧
    e.1 ≠ f.1 ∧
    e.2 = w.count e.1 ∧
    f.2 = w.count f.1 ∧
    ready t e.1 ∧
    ¬ ready t f.1 ∧
    ready (step t e.1) f.1

/-- Single-step readiness-changing edge between distinct-action events `(a, k)`:
after some reachable prefix `w`, firing `e` is ready and flips `f`'s readiness in either direction. -/
def Flip (proc : Process S A) (ready : S → A → Prop) (step : S → A → S)
    (s : S) (e f : A × Nat) : Prop :=
  ∃ (w : List A) (t : S),
    Trace proc s w t ∧
    e.1 ≠ f.1 ∧
    e.2 = w.count e.1 ∧
    f.2 = w.count f.1 ∧
    ready t e.1 ∧
    ¬ (ready t f.1 ↔ ready (step t e.1) f.1)

/-- Readiness of every next occurrence `(q, w.count q)` is determined across all
reachable prefixes solely by which `P`-predecessors have already occurred. -/
def Reads (proc : Process S A) (ready : S → A → Prop)
    (s : S) (P : A × Nat → A × Nat → Prop) : Prop :=
  ∀ (w v : List A) (t u : S) (q : A),
    Trace proc s w t →
    Trace proc s v u →
    w.count q = v.count q →
    (∀ e, P e (q, w.count q) → (e.2 < w.count e.1 ↔ e.2 < v.count e.1)) →
    (ready t q ↔ ready u q)

theorem trigger_imp_flip {proc : Process S A} {ready : S → A → Prop} {step : S → A → S}
    {s : S} {e f : A × Nat} (h : Trigger proc ready step s e f) :
    Flip proc ready step s e f := by
  rcases h with ⟨w, t, hw, hne, he, hf, hre, hnrf, hrf'⟩
  exact ⟨w, t, hw, hne, he, hf, hre, fun hiff => hnrf (hiff.mpr hrf')⟩

/-- General necessity: any relation reading readiness must retain every single-step `Flip` edge. -/
theorem reads_imp_flip {proc : Process S A} {ready : S → A → Prop} {step : S → A → S}
    {s : S} {P : A × Nat → A × Nat → Prop}
    (hR : Reads proc ready s P) {e f : A × Nat} (hF : Flip proc ready step s e f)
    (hstep : ∀ t a, ready t a → proc.step t a (step t a)) :
    P e f := by
  rcases hF with ⟨w, t, hw, hne, he, hf, hre, hflip⟩
  apply Classical.byContradiction
  intro hnotP
  have hv : Trace proc s (w ++ [e.1]) (step t e.1) :=
    traceAppendIff.mpr ⟨t, hw, traceSingletonIff.mpr (hstep t e.1 hre)⟩
  have hcnt : w.count f.1 = (w ++ [e.1]).count f.1 := by
    rw [Redistribution.count_snoc, if_neg hne, Nat.add_zero]
  have hagree : ∀ x, P x (f.1, w.count f.1) →
      (x.2 < w.count x.1 ↔ x.2 < (w ++ [e.1]).count x.1) := by
    intro x hPx
    rw [Redistribution.count_snoc]
    by_cases hx1 : e.1 = x.1
    · rw [if_pos hx1]
      have hx2 : x.2 ≠ w.count x.1 := by
        intro hEq
        apply hnotP
        have hxe : x = e := Prod.ext hx1.symm (by rw [hEq, ← hx1, he])
        have hfe : (f.1, w.count f.1) = f := Prod.ext rfl hf.symm
        rwa [← hxe, ← hfe]
      constructor <;> omega
    · rw [if_neg hx1, Nat.add_zero]
  exact hflip (hR w (w ++ [e.1]) t (step t e.1) f.1 hw hv hcnt hagree)

theorem reads_imp_trigger {proc : Process S A} {ready : S → A → Prop} {step : S → A → S}
    {s : S} {P : A × Nat → A × Nat → Prop}
    (hR : Reads proc ready s P) {e f : A × Nat} (hT : Trigger proc ready step s e f)
    (hstep : ∀ t a, ready t a → proc.step t a (step t a)) :
    P e f :=
  reads_imp_flip hR (trigger_imp_flip hT) hstep

end Generic
end EventDependency

namespace Redistribution
open Dao.Core.Unfolding Dao.Core.CausalPosetAndFeedback

variable {V : Type} [DecidableEq V]

/-- Single-step enabling edge between events `(p, k)` (the `(k + 1)`-st firing at `p`):
after some reachable prefix `w`, firing `e` is legal and flips `f` from unready to ready. -/
abbrev Trigger (L : Law V) (s : Field V) (e f : V × Nat) : Prop :=
  EventDependency.Trigger (process L) (Ready L) (fire L) s e f

/-- Single-step readiness-changing edge between distinct-site events `(p, k)`. -/
abbrev Flip (L : Law V) (s : Field V) (e f : V × Nat) : Prop :=
  EventDependency.Flip (process L) (Ready L) (fire L) s e f

/-- Readiness of every next local release `(q, w.count q)` is determined across all
reachable prefixes solely by which `P`-predecessors have already fired. -/
abbrev Reads (L : Law V) (s : Field V) (P : V × Nat → V × Nat → Prop) : Prop :=
  EventDependency.Reads (process L) (Ready L) s P

/-- Necessity: any relation reading readiness must retain every `Trigger` edge. -/
theorem reads_imp_trigger {L : Law V} {s : Field V} {P : V × Nat → V × Nat → Prop}
    (hR : Reads L s P) {e f : V × Nat} (hT : Trigger L s e f) : P e f :=
  EventDependency.reads_imp_trigger hR hT (fun _ _ hr => ⟨hr, rfl⟩)

/-- Along a `q`-free completion turning `q` from unready to ready, the first flipping step
yields a `Trigger` edge into `(q, w.count q)` whose index lies in `[w.count, (w ++ z).count)`. -/
private theorem exists_trigger_of_flip {L : Law V} {s : Field V} {q : V}
    {w z : List V} {t r : Field V}
    (hw : Trace (process L) s w t) (hz : Trace (process L) t z r)
    (hqz : z.count q = 0) (hnrt : ¬ Ready L t q) (hrr : Ready L r q) :
    ∃ e : V × Nat, Trigger L s e (q, w.count q) ∧
      w.count e.1 ≤ e.2 ∧ e.2 < (w ++ z).count e.1 := by
  induction hz generalizing w with
  | nil => exact absurd hrr hnrt
  | @cons x _ _ a as hstep _ ih =>
    obtain ⟨hra, rfl⟩ := hstep
    have haq : a ≠ q := by
      intro h
      subst h
      rw [List.count_cons_self] at hqz
      omega
    have hasq : as.count q = 0 := by
      rwa [List.count_cons_of_ne haq] at hqz
    by_cases hrm : Ready L (fire L x a) q
    · refine ⟨(a, w.count a), ⟨w, x, hw, haq, rfl, rfl, hra, hnrt, hrm⟩, Nat.le_refl _, ?_⟩
      dsimp only
      rw [List.count_append, List.count_cons_self]
      omega
    · have hw' : Trace (process L) s (w ++ [a]) (fire L x a) :=
        traceAppendIff.mpr ⟨x, hw, traceSingletonIff.mpr ⟨hra, rfl⟩⟩
      obtain ⟨e, htrig, hle, hlt⟩ := ih hw' hasq hrm hrr
      have hcntq : (w ++ [a]).count q = w.count q := by
        rw [count_snoc, if_neg haq, Nat.add_zero]
      rw [hcntq] at htrig
      refine ⟨e, htrig, ?_, ?_⟩
      · rw [count_snoc] at hle
        split at hle <;> omega
      · rw [List.append_assoc] at hlt
        exact hlt

private theorem ready_imp_of_trigger_sub {L : Law V} {s : Field V}
    {P : V × Nat → V × Nat → Prop} (hTP : ∀ e f, Trigger L s e f → P e f)
    {w v : List V} {t u : Field V} {q : V}
    (hw : Trace (process L) s w t) (hv : Trace (process L) s v u)
    (hcnt : w.count q = v.count q)
    (hagree : ∀ e, P e (q, w.count q) → (e.2 < w.count e.1 ↔ e.2 < v.count e.1))
    (hru : Ready L u q) : Ready L t q := by
  by_cases hrt : Ready L t q
  · exact hrt
  · obtain ⟨z, r, hz, hmax⟩ := complete_max hw hv
    have hwz : Trace (process L) s (w ++ z) r := traceAppendIff.mpr ⟨t, hw, hz⟩
    have hcntMax : v.count q = (w ++ z).count q := by
      rw [hmax q]
      omega
    have hleMax : ∀ p, v.count p ≤ (w ++ z).count p := by
      intro p
      rw [hmax p]
      exact Nat.le_max_right _ _
    have hrr : Ready L r q := ready_mono hv hwz q hcntMax hleMax hru
    have hqz : z.count q = 0 := by
      have h := hmax q
      rw [List.count_append] at h
      omega
    obtain ⟨e, htrig, hle, hlt⟩ := exists_trigger_of_flip hw hz hqz hrt hrr
    have hPe : P e (q, w.count q) := hTP e (q, w.count q) htrig
    have hltMax : e.2 < max (w.count e.1) (v.count e.1) := by
      rwa [hmax e.1] at hlt
    have hltv : e.2 < v.count e.1 := by omega
    have hltw : e.2 < w.count e.1 := (hagree e hPe).mpr hltv
    omega

/-- Sufficiency: containing all `Trigger` edges guarantees `Reads L s P`. -/
theorem trigger_imp_reads {L : Law V} {s : Field V} {P : V × Nat → V × Nat → Prop}
    (hTP : ∀ e f, Trigger L s e f → P e f) : Reads L s P := by
  intro w v t u q hw hv hcnt hagree
  constructor
  · exact ready_imp_of_trigger_sub hTP hv hw hcnt.symm (fun e hPe =>
      (hagree e (hcnt.symm ▸ hPe)).symm)
  · exact ready_imp_of_trigger_sub hTP hw hv hcnt hagree

/-- Main characterization: `Reads L s P` holds iff `P` contains every `Trigger L s` edge. -/
theorem readsIff (L : Law V) (s : Field V) (P : V × Nat → V × Nat → Prop) :
    Reads L s P ↔ ∀ e f, Trigger L s e f → P e f :=
  ⟨fun hR _ _ hT => reads_imp_trigger hR hT, trigger_imp_reads⟩

/-- Non-empty finite directed path in `Trigger L s` (transitive closure of `Trigger L s`). -/
inductive TriggerPath (L : Law V) (s : Field V) : V × Nat → V × Nat → Prop where
  | single {e f} : Trigger L s e f → TriggerPath L s e f
  | step {e g f} : Trigger L s e g → TriggerPath L s g f → TriggerPath L s e f

theorem TriggerPath.trans {L : Law V} {s : Field V} {a b c : V × Nat}
    (hab : TriggerPath L s a b) (hbc : TriggerPath L s b c) : TriggerPath L s a c := by
  induction hab with
  | single h => exact .step h hbc
  | step h _ ih => exact .step h (ih hbc)

theorem TriggerPath.le_of_trans {L : Law V} {s : Field V}
    {R : V × Nat → V × Nat → Prop}
    (hsub : ∀ e f, Trigger L s e f → R e f)
    (htrans : ∀ {a b c}, R a b → R b c → R a c)
    {a b : V × Nat} (h : TriggerPath L s a b) : R a b := by
  induction h with
  | single hT => exact hsub _ _ hT
  | step hT _ ih => exact htrans (hsub _ _ hT) ih

/-- `Trigger L s` is acyclic when no event has a non-empty directed path back to itself. -/
def Acyclic (L : Law V) (s : Field V) : Prop :=
  ∀ e, ¬ TriggerPath L s e e

/-- The strict partial order generated by `TriggerPath L s` when `Trigger L s` is acyclic. -/
def triggerNet (L : Law V) (s : Field V) (hA : Acyclic L s) : CausalEventNet (V × Nat) where
  prec := TriggerPath L s
  precIrrefl := hA
  precTrans := TriggerPath.trans

theorem triggerNet_reads (L : Law V) (s : Field V) (hA : Acyclic L s) :
    Reads L s (triggerNet L s hA).prec :=
  (readsIff L s (TriggerPath L s)).mpr (fun _ _ hT => .single hT)

theorem triggerPath_sub_of_reads {L : Law V} {s : Field V}
    {net : CausalEventNet (V × Nat)} (hR : Reads L s net.prec)
    {e f : V × Nat} (hP : TriggerPath L s e f) : net.prec e f :=
  TriggerPath.le_of_trans ((readsIff L s net.prec).mp hR) net.precTrans hP

/-- Minimality: `triggerNet L s hA` is contained in every `CausalEventNet` reading readiness. -/
theorem triggerNet_least (L : Law V) (s : Field V) (hA : Acyclic L s)
    {net : CausalEventNet (V × Nat)} (hR : Reads L s net.prec)
    {e f : V × Nat} (hP : (triggerNet L s hA).prec e f) : net.prec e f :=
  triggerPath_sub_of_reads hR hP

/-- Common strict partial order criterion: a `CausalEventNet (V × Nat)` reading readiness
exists iff `Trigger L s` is acyclic. -/
theorem exists_net_iff_acyclic (L : Law V) (s : Field V) :
    (∃ net : CausalEventNet (V × Nat), Reads L s net.prec) ↔ Acyclic L s := by
  constructor
  · rintro ⟨net, hR⟩ e hloop
    exact net.precIrrefl e (triggerPath_sub_of_reads hR hloop)
  · intro hA
    exact ⟨triggerNet L s hA, triggerNet_reads L s hA⟩

end Redistribution

namespace ProcessOrder
open Dao.Core.Unfolding

section
variable {S A : Type} [DecidableEq A]

/-- Persistence implies that `Enabled` at any reachable end-state depends only on the multiset
of occurred events (the universal relation `Reads`). -/
theorem persistent_imp_reads_all {proc : Process S A} {s : S}
    (hP : Persistent proc s) :
    EventDependency.Reads proc (Enabled proc) s (fun _ _ => True) := by
  intro w v t u q hw hv hcnt hagree
  have hle_wv : ∀ p, w.count p ≤ v.count p := fun p =>
    Nat.le_of_not_lt fun hlt => Nat.lt_irrefl _ ((hagree (p, v.count p) trivial).mp hlt)
  have hle_vw : ∀ p, v.count p ≤ w.count p := fun p =>
    Nat.le_of_not_lt fun hlt => Nat.lt_irrefl _ ((hagree (p, w.count p) trivial).mpr hlt)
  exact ⟨hP w v t u q hw hv hcnt hle_wv, hP v w u t q hv hw hcnt.symm hle_vw⟩

end
end ProcessOrder
