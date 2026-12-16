import SupplyOrder
import Ancestry

set_option autoImplicit false

/-!
Named-occurrence supply unfolding for finite executions of `Redistribution.Law`.
Unlike `SupplyOrder` (`Event V → List V`), which fixes each source site's earliest firings by count,
`osup : Event V → List (Event V)` lists duplicate-free concrete occurrences `(q, j)`, allowing
`(q, 0)` vs `(q, 1)` of the same site as distinct minimal supply witnesses for the same firing.
Scope: for `e = (p, k)` (the `(k + 1)`-th firing at `p`), `Sufficient L s e ((osup e).map Prod.fst)`
is a single witness for cumulative received shares covering total demand `(k + 1) * threshold p`
of the first `k + 1` firings at `p`; it does not identify individual grains.
-/

namespace Redistribution.OccurrenceSupply
open Dao.Core.Unfolding Dao.Core.CausalPosetAndFeedback Redistribution.SupplyOrder

section
variable {V : Type} [DecidableEq V]

/-! ## Canonical occurrences and duplicate-free projection bound -/

def canonical : List V → List (Event V)
  | [] => []
  | x :: xs => (x, xs.count x) :: canonical xs

theorem mem_canonical_iff (c : List V) (e : Event V) : e ∈ canonical c ↔ Occurs c e := by
  induction c with
  | nil => simp [canonical, Occurs]
  | cons x xs ih =>
    simp only [canonical, List.mem_cons, ih, Occurs]
    by_cases hx : x = e.1
    · subst hx; rw [List.count_cons_self]
      exact ⟨fun h => h.elim (fun heq => by rw [heq]; dsimp only; omega) (fun _ => by omega),
        fun hlt =>
          if heq : e.2 = xs.count e.1 then Or.inl (Prod.ext rfl heq) else Or.inr (by omega)⟩
    · rw [List.count_cons_of_ne hx]
      exact ⟨fun h => h.elim (fun heq => absurd (congrArg Prod.fst heq).symm hx) id, Or.inr⟩

theorem canonical_nodup (c : List V) : (canonical c).Nodup := by
  induction c with
  | nil => exact List.nodup_nil
  | cons _ xs ih =>
    exact List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl _ ((mem_canonical_iff xs _).mp h), ih⟩

theorem canonical_map_fst (c : List V) : (canonical c).map Prod.fst = c := by
  induction c with | nil => rfl | cons _ _ ih => simp [canonical, ih]

private theorem count_map_fst_erase {m : List (Event V)} {a : Event V} (ha : a ∈ m) (q : V) :
    (m.map Prod.fst).count q =
      ((m.erase a).map Prod.fst).count q + if a.1 = q then 1 else 0 := by
  induction m with
  | nil => cases ha
  | cons b bs ih =>
    by_cases hba : b = a
    · subst hba
      simp only [List.erase_cons_head, List.map_cons, List.count_cons, beq_iff_eq]
    · have hmem : a ∈ bs := by
        cases ha with | head => exact absurd rfl hba | tail _ h => exact h
      simp only [List.erase_cons, beq_false_of_ne hba, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.count_cons, ih hmem]
      omega

private theorem count_map_fst_le_of_nodup_subset :
    ∀ {l m : List (Event V)}, l.Nodup → (∀ e ∈ l, e ∈ m) →
      ∀ q, (l.map Prod.fst).count q ≤ (m.map Prod.fst).count q
  | [], _, _, _, _ => Nat.zero_le _
  | a :: as, m, hnd, hsub, q => by
    obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd
    have ih := count_map_fst_le_of_nodup_subset has_nd (fun e he =>
      (List.mem_erase_of_ne (fun h : e = a => ha_not (h ▸ he))).mpr
        (hsub e (List.mem_cons_of_mem a he))) q
    rw [count_map_fst_erase (hsub a (by simp)) q, List.map_cons, List.count_cons]
    simp only [beq_iff_eq]; split <;> omega

theorem count_map_fst_le_of_nodup_occurs {l : List (Event V)} {c : List V}
    (hnodup : l.Nodup) (hocc : ∀ e ∈ l, Occurs c e) (q : V) :
    (l.map Prod.fst).count q ≤ c.count q := by
  have hle := count_map_fst_le_of_nodup_subset hnodup
    (fun e he => (mem_canonical_iff c e).mpr (hocc e he)) q
  rwa [canonical_map_fst] at hle

/-! ## Named-occurrence edges, prefix compatibility, and `CausalEventNet` -/

def OccEdge (osup : Event V → List (Event V)) (e₁ e₂ : Event V) : Prop :=
  (e₁.1 = e₂.1 ∧ e₁.2 < e₂.2) ∨ e₁ ∈ osup e₂

abbrev project (osup : Event V → List (Event V)) : Event V → List V :=
  fun e => (osup e).map Prod.fst

variable {L : Law V} {s : Field V}

structure ValidOccSupply (L : Law V) (s : Field V) (U : List V)
    (osup : Event V → List (Event V)) : Prop where
  nodup : ∀ e, Occurs U e → (osup e).Nodup
  closed : ∀ e, Occurs U e → ∀ e' ∈ osup e, Occurs U e'
  sufficient : ∀ e, Occurs U e → Sufficient L s e (project osup e)
  acyclic : ∀ e, Occurs U e → ¬ TransClos (OccEdge osup) e e

def occSupplyNet {U : List V} {osup : Event V → List (Event V)}
    (h : ValidOccSupply L s U osup) : CausalEventNet (Occ U) where
  prec a b := TransClos (OccEdge osup) a.1 b.1
  precIrrefl a := h.acyclic a.1 a.2
  precTrans hab hbc := TransClos.trans hab hbc

theorem respects_occEdge_iff_prefix {osup : Event V → List (Event V)} {v : List V} :
    Respects (OccEdge osup) v ↔
      ∀ e, Occurs v e → ∀ e' ∈ osup e, Occurs (prefixBefore v e.1 e.2) e' := by
  refine ⟨fun hresp e he e' he' => (lt_prefixBefore_count_iff he).mpr (hresp e' e he (Or.inr he')),
    fun hpre e₁ e₂ he₂ hedge => ?_⟩
  cases hedge with
  | inl hloc =>
    exact (respects_directEdge_iff_prefix (sup := fun _ => []).mpr (fun _ _ _ => Nat.zero_le _))
      e₁ e₂ he₂ (Or.inl hloc)
  | inr hmem => exact (lt_prefixBefore_count_iff he₂).mp (hpre e₂ he₂ e₁ hmem)

theorem acyclic_of_respects {osup : Event V → List (Event V)} {v : List V}
    (hresp : Respects (OccEdge osup) v) :
    ∀ e, Occurs v e → ¬ TransClos (OccEdge osup) e e :=
  fun e he hcyc => Nat.lt_irrefl _ (respects_transClos_iff.mpr hresp e e he hcyc).2

theorem project_count_le_prefix_of_respects {osup : Event V → List (Event V)} {v : List V}
    (hnd : ∀ e, Occurs v e → (osup e).Nodup) (hresp : Respects (OccEdge osup) v)
    {e : Event V} (he : Occurs v e) (q : V) :
    (project osup e).count q ≤ (prefixBefore v e.1 e.2).count q :=
  count_map_fst_le_of_nodup_occurs (hnd e he) (respects_occEdge_iff_prefix.mp hresp e he) q

theorem respects_directEdge_project_of_respects {osup : Event V → List (Event V)} {v : List V}
    (hnd : ∀ e, Occurs v e → (osup e).Nodup) (hresp : Respects (OccEdge osup) v) :
    Respects (DirectEdge (project osup)) v :=
  respects_directEdge_iff_prefix.mpr fun _ he q => project_count_le_prefix_of_respects hnd hresp he q

theorem trace_of_respects_occ {osup : Event V → List (Event V)} {v : List V}
    (hnd : ∀ e, Occurs v e → (osup e).Nodup)
    (hsuf : ∀ e, Occurs v e → Sufficient L s e (project osup e))
    (hresp : Respects (OccEdge osup) v) : Feasible (process L) s v :=
  trace_of_respects hsuf (respects_directEdge_project_of_respects hnd hresp)

theorem validOccSupply_of_respects {w : List V} {osup : Event V → List (Event V)}
    (hnd : ∀ e, Occurs w e → (osup e).Nodup)
    (hsuf : ∀ e, Occurs w e → Sufficient L s e (project osup e))
    (hresp : Respects (OccEdge osup) w) : ValidOccSupply L s w osup :=
  ⟨hnd, fun e he e' he' => (hresp e' e he (Or.inr he')).1, hsuf, acyclic_of_respects hresp⟩

theorem respects_iff_occSupplyNet {U v : List V} {osup : Event V → List (Event V)}
    (h : ValidOccSupply L s U osup) (hcnt : ∀ q, v.count q = U.count q) :
    Respects (OccEdge osup) v ↔
      ∀ a b : Occ U, (occSupplyNet h).prec a b → time v a.1 < time v b.1 := by
  have hocc : ∀ e, Occurs v e ↔ Occurs U e := fun e => by simp [Occurs, hcnt e.1]
  refine ⟨fun hresp a b hab =>
      (respects_transClos_iff.mpr hresp a.1 b.1 ((hocc b.1).mpr b.2) hab).2,
    fun hnet e₁ e₂ he₂ hedge => ?_⟩
  have he₂U := (hocc e₂).mp he₂
  have he₁U : Occurs U e₁ := match hedge with
    | .inl hloc => by unfold Occurs at he₂U ⊢; rw [hloc.1]; omega
    | .inr hmem => h.closed e₂ he₂U e₁ hmem
  exact ⟨(hocc e₁).mpr he₁U, hnet ⟨e₁, he₁U⟩ ⟨e₂, he₂U⟩ (.single hedge)⟩

/-- Any count-preserving reordering respecting `occSupplyNet hval` is a legal `Trace` with
final field `t`. -/
theorem reorder_same_final_occ {t : Field V} {w v : List V} {osup : Event V → List (Event V)}
    (hw : Trace (process L) s w t) (hval : ValidOccSupply L s w osup)
    (hcnt : ∀ q, v.count q = w.count q)
    (hnet : ∀ a b : Occ w, (occSupplyNet hval).prec a b → time v a.1 < time v b.1) :
    Trace (process L) s v t := by
  have hocc : ∀ e, Occurs v e → Occurs w e := fun e he => by
    unfold Occurs at he ⊢; rw [← hcnt e.1]; exact he
  obtain ⟨t', hv⟩ := trace_of_respects_occ (fun e he => hval.nodup e (hocc e he))
    (fun e he => hval.sufficient e (hocc e he)) ((respects_iff_occSupplyNet hval hcnt).mpr hnet)
  exact (funext (stock_eq_of_count_eq hv hw hcnt) : t' = t) ▸ hv

/-! ## Bridge to `ValidSupply`, linearization, unfolding, and bidirectional `iff`s -/

private theorem count_map_fst_filter (xs : List (Event V)) (p : V) :
    ((xs.filter (fun e => decide (e.1 = p))).map Prod.fst).count p = (xs.map Prod.fst).count p := by
  induction xs with | nil => rfl | cons a _ ih => by_cases h : a.1 = p <;> simp [h, ih]

private theorem directEdge_project_to_transClos_occEdge {osup : Event V → List (Event V)}
    {e₁ e₂ : Event V} (hnd : (osup e₂).Nodup) (hedge : DirectEdge (project osup) e₁ e₂) :
    TransClos (OccEdge osup) e₁ e₂ := by
  cases hedge with
  | inl hloc => exact .single (.inl hloc)
  | inr hsup =>
    match hf : (osup e₂).find? (fun e' => decide (e'.1 = e₁.1 ∧ e₁.2 ≤ e'.2)) with
    | some e' =>
      have hmem := List.mem_of_find?_eq_some hf
      obtain ⟨h1, h2⟩ := by simpa only [decide_eq_true_eq] using List.find?_some hf
      exact if heq : e₁.2 = e'.2 then .single (.inr (Prod.ext h1.symm heq ▸ hmem))
        else .tail (.single (.inl ⟨h1.symm, by omega⟩)) (.inr hmem)
    | none =>
      have hocc : ∀ e' ∈ (osup e₂).filter (fun e' => decide (e'.1 = e₁.1)),
          Occurs (List.replicate e₁.2 e₁.1) e' := fun e' he' => by
        obtain ⟨hm, h1⟩ := by simpa only [List.mem_filter, decide_eq_true_eq] using he'
        have hno := by simpa only [decide_eq_true_eq] using List.find?_eq_none.mp hf e' hm
        unfold Occurs; rw [h1, List.count_replicate_self]
        exact Nat.lt_of_not_ge fun hge => hno ⟨h1, hge⟩
      have hle := count_map_fst_le_of_nodup_occurs (hnd.filter _) hocc e₁.1
      rw [count_map_fst_filter, List.count_replicate_self] at hle
      dsimp only [project] at hsup; omega

private theorem transClos_directEdge_project_aux {U : List V} {osup : Event V → List (Event V)}
    (h : ValidOccSupply L s U osup) {a b : Event V}
    (htc : TransClos (DirectEdge (project osup)) a b) (hb : Occurs U b) :
    Occurs U a ∧ TransClos (OccEdge osup) a b := by
  have step : ∀ {x y}, Occurs U y → DirectEdge (project osup) x y → Occurs U x :=
    fun hy hedge => match hedge with
      | .inl hloc => by unfold Occurs at hy ⊢; rw [hloc.1]; omega
      | .inr hsup =>
        Nat.lt_of_lt_of_le hsup (count_map_fst_le_of_nodup_occurs (h.nodup _ hy) (h.closed _ hy) _)
  induction htc with
  | single hedge =>
    exact ⟨step hb hedge, directEdge_project_to_transClos_occEdge (h.nodup _ hb) hedge⟩
  | tail _ hedge ih =>
    obtain ⟨ha, hpath⟩ := ih (step hb hedge)
    exact ⟨ha, TransClos.trans hpath (directEdge_project_to_transClos_occEdge (h.nodup _ hb) hedge)⟩

theorem validOccSupply_to_validSupply {U : List V} {osup : Event V → List (Event V)}
    (h : ValidOccSupply L s U osup) : ValidSupply L s U (project osup) :=
  ⟨fun e he q => count_map_fst_le_of_nodup_occurs (h.nodup e he) (h.closed e he) q,
   h.sufficient, fun e he hcyc => h.acyclic e he (transClos_directEdge_project_aux h hcyc he).2⟩

theorem occSupplyNet_refines_supplyNet {U : List V} {osup : Event V → List (Event V)}
    (h : ValidOccSupply L s U osup) {a b : Occ U}
    (hab : (supplyNet (validOccSupply_to_validSupply h)).prec a b) :
    (occSupplyNet h).prec a b :=
  (transClos_directEdge_project_aux h hab b.2).2

theorem exists_minimal_occSupply_of_trace {t : Field V} {w : List V}
    (h : Trace (process L) s w t) :
    ∃ osup : Event V → List (Event V), ValidOccSupply L s w osup ∧
      (∀ e, Occurs w e → MinimalSupply L s e (project osup e)) ∧ Respects (OccEdge osup) w := by
  obtain ⟨sup, _, hmin, hresp⟩ := exists_minimal_supply_of_trace h
  let osup : Event V → List (Event V) := fun e => canonical (sup e)
  have hresp' : Respects (OccEdge osup) w := respects_occEdge_iff_prefix.mpr fun e he e' he' =>
    Nat.lt_of_lt_of_le ((mem_canonical_iff (sup e) e').mp he')
      (respects_directEdge_iff_prefix.mp hresp e he e'.1)
  have hmin' : ∀ e, Occurs w e → MinimalSupply L s e (project osup e) := fun e he => by
    simpa only [project, osup, canonical_map_fst] using hmin e he
  exact ⟨osup,
    validOccSupply_of_respects (fun e _ => canonical_nodup (sup e))
      (fun e he => (hmin' e he).1) hresp',
    hmin', hresp'⟩

theorem feasible_iff_exists_minimal_occSupply {w : List V} :
    Feasible (process L) s w ↔ ∃ osup : Event V → List (Event V),
      (∀ e, Occurs w e → (osup e).Nodup ∧ MinimalSupply L s e (project osup e)) ∧
      Respects (OccEdge osup) w :=
  ⟨fun ⟨_, ht⟩ =>
    let ⟨osup, hval, hm, hr⟩ := exists_minimal_occSupply_of_trace ht
    ⟨osup, fun e he => ⟨hval.nodup e he, hm e he⟩, hr⟩,
   fun ⟨_, hm, hr⟩ =>
    trace_of_respects_occ (fun e he => (hm e he).1) (fun e he => (hm e he).2.1) hr⟩

/-- Any acyclic `ValidOccSupply` on `U` linearizes to a legal `Trace` with the same site counts
directly respecting `OccEdge osup` (not merely its count projection). -/
theorem exists_linearization_of_validOccSupply {U : List V} {osup : Event V → List (Event V)}
    (h : ValidOccSupply L s U osup) :
    ∃ v t, (∀ q, v.count q = U.count q) ∧ Respects (OccEdge osup) v ∧ Trace (process L) s v t := by
  obtain ⟨v, hcnt, hresp⟩ := exists_linearization U (OccEdge osup)
    (fun _ _ _ hlt _ => Or.inl ⟨rfl, hlt⟩)
    (fun e₁ e₂ he₂ hedge => match hedge with
      | .inl hloc => by unfold Occurs at he₂ ⊢; rw [hloc.1]; omega
      | .inr hmem => h.closed e₂ he₂ e₁ hmem)
    h.acyclic
  have hocc : ∀ e, Occurs v e → Occurs U e := fun e he => by
    unfold Occurs at he ⊢; rw [← hcnt e.1]; exact he
  obtain ⟨t, ht⟩ := trace_of_respects_occ
    (fun e he => h.nodup e (hocc e he)) (fun e he => h.sufficient e (hocc e he)) hresp
  exact ⟨v, t, hcnt, hresp, ht⟩

theorem exists_trace_with_counts_iff_validOccSupply {U : List V} :
    (∃ v t, Trace (process L) s v t ∧ ∀ q, v.count q = U.count q) ↔
      ∃ osup : Event V → List (Event V), ValidOccSupply L s U osup := by
  refine ⟨fun ⟨v, _, hv, hcnt⟩ => ?_, fun ⟨_, hval⟩ =>
    let ⟨v, t, hcnt, _, hv⟩ := exists_linearization_of_validOccSupply hval; ⟨v, t, hv, hcnt⟩⟩
  obtain ⟨osup, hval, _, _⟩ := exists_minimal_occSupply_of_trace hv
  have hocc : ∀ e, Occurs U e ↔ Occurs v e := fun e => by simp [Occurs, hcnt e.1]
  exact ⟨osup, ⟨fun e he => hval.nodup e ((hocc e).mp he),
    fun e he e' he' => (hocc e').mpr (hval.closed e ((hocc e).mp he) e' he'),
    fun e he => hval.sufficient e ((hocc e).mp he),
    fun e he => hval.acyclic e ((hocc e).mp he)⟩⟩

/-! ## Necessary order via named-occurrence supply paths -/

private theorem necessary_imp_all_validOccSupply_path {e f : Event V}
    (hNec : Necessary L s e f) :
    ∀ (U : List V) (osup : Event V → List (Event V)),
      ValidOccSupply L s U osup → Occurs U f → TransClos (OccEdge osup) e f :=
  fun U osup hval hf =>
    (transClos_directEdge_project_aux hval
      ((Ancestry.necessary_iff_all_validSupply_path L s e f).mp hNec
        U (project osup) (validOccSupply_to_validSupply hval) hf) hf).2

private theorem necessary_of_all_minimal_validOccSupply_path {e f : Event V}
    (hMin : ∀ (U : List V) (osup : Event V → List (Event V)),
      ValidOccSupply L s U osup →
      (∀ g, Occurs U g → MinimalSupply L s g (project osup g)) →
      Occurs U f → TransClos (OccEdge osup) e f) :
    Necessary L s e f := by
  intro w t hw hcnt hrf
  obtain ⟨osup, hval, hmin, hresp⟩ := exists_minimal_occSupply_of_trace
    (traceAppendIff.mpr ⟨t, hw, traceSingletonIff.mpr ⟨hrf, rfl⟩⟩)
  have hf' : Occurs (w ++ [f.1]) f := by
    unfold Occurs; rw [List.count_append, List.count_cons_self, List.count_nil, hcnt]; omega
  have hlt := (lt_prefixBefore_count_iff hf').mpr
    (respects_transClos_iff.mpr hresp e f hf' (hMin (w ++ [f.1]) osup hval hmin hf'))
  rwa [← hcnt, prefixBefore_append_eq] at hlt

/-- `Necessary L s e f` holds iff every finite `ValidOccSupply` containing `f` has a non-empty
directed path `TransClos (OccEdge osup) e f` (path rather than direct `OccEdge`, since `osup`
may cite a later occurrence than the earliest; vacuous on both sides when `¬ Possible L s f`). -/
theorem necessary_iff_all_validOccSupply_path (L : Law V) (s : Field V) (e f : Event V) :
    Necessary L s e f ↔ ∀ (U : List V) (osup : Event V → List (Event V)),
      ValidOccSupply L s U osup → Occurs U f → TransClos (OccEdge osup) e f :=
  ⟨necessary_imp_all_validOccSupply_path,
   fun h => necessary_of_all_minimal_validOccSupply_path fun U osup hval _ hf => h U osup hval hf⟩

/-- Pointwise-minimal sharpening: `Necessary L s e f` holds iff every pointwise-minimal
`ValidOccSupply` containing `f` has a non-empty directed path `TransClos (OccEdge osup) e f`
(path rather than direct `OccEdge`, even on the same multiset when `osup` selects a later
occurrence than the earliest; vacuous on both sides when `¬ Possible L s f`). -/
theorem necessary_iff_all_minimal_validOccSupply_path (L : Law V) (s : Field V) (e f : Event V) :
    Necessary L s e f ↔ ∀ (U : List V) (osup : Event V → List (Event V)),
      ValidOccSupply L s U osup →
      (∀ g, Occurs U g → MinimalSupply L s g (project osup g)) →
      Occurs U f → TransClos (OccEdge osup) e f :=
  ⟨fun hN U osup hval _ hf => necessary_imp_all_validOccSupply_path hN U osup hval hf,
   necessary_of_all_minimal_validOccSupply_path⟩

/-! ## Boundary witnesses: `Nodup` and later-occurrence sources -/

/-- Without `Nodup`, repeating `(false, 0)` twice passes projected `MinimalSupply` and
`Respects (OccEdge osup)` on `[false, true]`, yet no legal trace `[false, true]` exists
(sender starts at 2, threshold 2, sends 1; receiver starts at 0, needs 2). -/
theorem duplicate_occurrence_unsound :
    ∃ (L : Law Bool) (s : Field Bool) (osup : Event Bool → List (Event Bool)),
      (∀ e, Occurs [false, true] e → MinimalSupply L s e (project osup e)) ∧
      Respects (OccEdge osup) [false, true] ∧ ¬ Feasible (process L) s [false, true] := by
  let L : Law Bool := ⟨fun _ => 2, fun b => if b then [] else [true], fun _ => Nat.zero_lt_two,
    fun b => by cases b <;> decide, fun b => by cases b <;> decide⟩
  let s : Field Bool := fun b => if b then 0 else 2
  let osup : Event Bool → List (Event Bool) :=
    fun e => if e = (true, 0) then [(false, 0), (false, 0)] else []
  refine ⟨L, s, osup, fun ⟨b, k⟩ he => ?_,
    respects_occEdge_iff_prefix.mpr fun ⟨b, k⟩ he e' he' => ?_, fun ⟨_, ht⟩ => ?_⟩
  · cases b <;> (simp [Occurs] at he; subst he)
    · exact ⟨by decide, fun _ hx => nomatch hx⟩
    · exact ⟨by decide, fun x hx => by
        rw [show x = false by simpa [project, osup] using hx]; decide⟩
  · cases b <;> (simp [Occurs] at he; subst he)
    · simp [osup] at he'
    · rw [show e' = (false, 0) by simpa [osup] using he']; simp [Occurs, prefixBefore]
  · obtain ⟨_, ⟨_, rfl⟩, ht'⟩ := traceConsIff.mp ht
    obtain ⟨_, ⟨hr, _⟩, _⟩ := traceConsIff.mp ht'
    simp [Ready, fire, L, s] at hr

/-- Even for a pointwise-minimal `ValidOccSupply`, `osup` may cite a later occurrence
`(false, 1)` rather than the earliest `(false, 0)`: `Necessary L s (false, 0) (true, 0)` holds
(so `TransClos (OccEdge osup)` holds via `(false, 0) → (false, 1) → (true, 0)`), yet the
direct edge `OccEdge osup (false, 0) (true, 0)` fails. -/
theorem later_source_not_direct_occEdge :
    ∃ (L : Law Bool) (s : Field Bool) (U : List Bool) (osup : Event Bool → List (Event Bool)),
      ValidOccSupply L s U osup ∧
      (∀ g, Occurs U g → MinimalSupply L s g (project osup g)) ∧
      Occurs U (true, 0) ∧
      Necessary L s (false, 0) (true, 0) ∧
      ¬ OccEdge osup (false, 0) (true, 0) := by
  let L : Law Bool := ⟨fun _ => 1, fun b => if b then [] else [true], fun _ => Nat.zero_lt_one,
    fun b => by cases b <;> decide, fun b => by cases b <;> decide⟩
  let s : Field Bool := fun b => if b then 0 else 2
  let U : List Bool := [false, false, true]
  let osup : Event Bool → List (Event Bool) :=
    fun e => if e = (true, 0) then [(false, 1)] else []
  have hnd : ∀ e, Occurs U e → (osup e).Nodup := fun ⟨b, k⟩ _ => by
    by_cases h : (b, k) = (true, 0) <;> simp [osup, h]
  have hmin : ∀ g, Occurs U g → MinimalSupply L s g (project osup g) := fun ⟨b, k⟩ hg => by
    cases b
    · have hk : k = 0 ∨ k = 1 := by simp [Occurs, U] at hg; omega
      rcases hk with rfl | rfl <;> exact ⟨by decide, fun _ hx => nomatch hx⟩
    · simp [Occurs, U] at hg; subst hg
      exact ⟨by decide, fun x hx => by
        rw [show x = false by simpa [project, osup] using hx]; decide⟩
  have hresp : Respects (OccEdge osup) U :=
    respects_occEdge_iff_prefix.mpr fun ⟨b, k⟩ he e' he' => by
      cases b
      · simp [osup] at he'
      · simp [Occurs, U] at he; subst he
        rw [show e' = (false, 1) by simpa [osup] using he']
        simp [Occurs, prefixBefore, U]
  refine ⟨L, s, U, osup,
    validOccSupply_of_respects hnd (fun g hg => (hmin g hg).1) hresp,
    hmin, by simp [Occurs, U], ?_, by simp [OccEdge, osup]⟩
  intro w t hw hcnt hr
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have hwNil : w = [] := by
    cases w with
    | nil => rfl
    | cons b bs =>
      cases b
      · simp [List.count_cons_self] at h0
      · simp [List.count_cons_self] at hcnt
  subst hwNil; cases hw; simp [Ready, L, s] at hr

end
end Redistribution.OccurrenceSupply
