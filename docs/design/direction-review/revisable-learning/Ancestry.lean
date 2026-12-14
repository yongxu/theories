import NecessaryOrder
import SupplyOrder

set_option autoImplicit false

/-!
Confluence of Step 1 (`NecessaryOrder`) and Step 3 (`SupplyOrder`) for local
redistribution `Redistribution.Law` on an arbitrary site type `V`.

Main mother theorem (`necessary_iff_all_validSupply_path`,
`necessary_iff_all_minimal_validSupply_path`): `Necessary L s e f` holds iff every
finite `ValidSupply L s U sup` containing `f`—equivalently every pointwise-minimal
`ValidSupply` containing `f`—has a non-empty directed path `TransClos (DirectEdge sup) e f`.
- Universal over ALL valid (or pointwise-minimal) supply graphs containing `f`, and
  expressed via non-empty paths (`TransClos`), not direct edges (`DirectEdge`).
- Never assumes realizability of `ValidSupply`; uses `SupplyOrder`'s bidirectional results.
- Vacuous on both sides when `¬ Possible L s f` (`possible_iff_exists_validSupply`,
  `vacuous_of_not_possible`).
- Public intermediate result: any `DirectEdge sup`-downward-closed subset of a
  `ValidSupply` executes independently with the exact same multiplicities
  (`exists_trace_of_downClosed_subset`, `exists_trace_of_downClosed`).
-/

namespace Redistribution.Ancestry

open Dao.Core.Unfolding Dao.Core.CausalPosetAndFeedback Redistribution Redistribution.SupplyOrder

variable {V : Type} [DecidableEq V]

/-! ## 1. Downward-closed subsets of a `ValidSupply` and independent executability -/

/-- `P` is downward closed on `U` under `DirectEdge sup`: every same-site predecessor
and every supply predecessor in `sup e₂` of an occurring `P`-event `e₂` satisfies `P`. -/
def DownClosed (U : List V) (sup : Event V → List V) (P : Event V → Prop) : Prop :=
  ∀ e₁ e₂, Occurs U e₂ → DirectEdge sup e₁ e₂ → P e₂ → P e₁

private theorem occurs_cons_iff {a : V} {u : List V} {e : Event V} :
    Occurs (a :: u) e ↔ Occurs u e ∨ e = (a, u.count a) := by
  cases e with | mk p k =>
  unfold Occurs; dsimp only
  by_cases hap : a = p
  · subst hap; rw [List.count_cons_self]
    exact ⟨fun h => if hk : k = u.count a then Or.inr (hk ▸ rfl) else Or.inl (by omega),
      fun h => h.elim (fun h => by omega) (fun heq => by cases heq; omega)⟩
  · rw [List.count_cons_of_ne hap]
    exact ⟨Or.inl, fun h => h.elim id (fun heq => absurd (Prod.mk.inj heq).1.symm hap)⟩

/-- Any locally downward-closed predicate `P` on `U` (`j < k` and `P (p, k)` imply
`P (p, j)`) is the exact occurrence set of some finite list `W`. -/
theorem exists_submultiset_of_local_downClosed (U : List V) {P : Event V → Prop}
    (hloc : ∀ p j k, j < k → Occurs U (p, k) → P (p, k) → P (p, j)) :
    ∃ W : List V, ∀ e, Occurs W e ↔ Occurs U e ∧ P e := by
  induction U with
  | nil => exact ⟨[], fun _ => by simp [Occurs]⟩
  | cons a u ih =>
    obtain ⟨W', hW'⟩ := ih fun p j k hjk hku hPk =>
      hloc p j k hjk (occurs_cons_iff.mpr (Or.inl hku)) hPk
    by_cases hPa : P (a, u.count a)
    · have hcnt_a : W'.count a = u.count a := Nat.le_antisymm
        (Nat.le_of_not_lt fun hgt => Nat.lt_irrefl _ ((hW' (a, u.count a)).mp hgt).1)
        (Nat.le_of_not_lt fun hlt => Nat.lt_irrefl _ ((hW' (a, W'.count a)).mpr
          ⟨hlt, hloc a (W'.count a) (u.count a) hlt (occurs_cons_iff.mpr (Or.inr rfl)) hPa⟩))
      refine ⟨a :: W', fun e => ?_⟩
      rw [occurs_cons_iff, hW', hcnt_a, occurs_cons_iff]
      exact ⟨fun h => h.elim (fun ⟨hu, hP⟩ => ⟨Or.inl hu, hP⟩) (fun heq => ⟨Or.inr heq, heq ▸ hPa⟩),
        fun ⟨h, hP⟩ => h.elim (fun hu => Or.inl ⟨hu, hP⟩) Or.inr⟩
    · refine ⟨W', fun e => ?_⟩
      rw [hW', occurs_cons_iff]
      exact ⟨fun ⟨hu, hP⟩ => ⟨Or.inl hu, hP⟩,
        fun ⟨h, hP⟩ => h.elim (fun hu => ⟨hu, hP⟩) (fun heq => absurd (heq ▸ hP) hPa)⟩

/-- Restricting `ValidSupply L s U sup` to any `DirectEdge sup`-closed sub-multiset `W`
preserves `ValidSupply` (and pointwise minimality if present on `U`). -/
theorem validSupply_of_downClosed_subset {L : Law V} {s : Field V} {U W : List V}
    {sup : Event V → List V} (hval : ValidSupply L s U sup) (hle : ∀ q, W.count q ≤ U.count q)
    (hdown : ∀ e₁ e₂, Occurs W e₂ → DirectEdge sup e₁ e₂ → Occurs W e₁) :
    ValidSupply L s W sup where
  closed e heW q := Nat.le_of_not_lt fun hlt => Nat.lt_irrefl _ (hdown (q, W.count q) e heW (Or.inr hlt))
  sufficient e heW := hval.sufficient e (Nat.lt_of_lt_of_le heW (hle e.1))
  acyclic e heW := hval.acyclic e (Nat.lt_of_lt_of_le heW (hle e.1))

/-- Independent executability (multiset form): any `DirectEdge sup`-closed sub-multiset
`W` of a `ValidSupply L s U sup` linearizes to a legal `Trace` from `s` with exact counts
`∀ q, v.count q = W.count q` and respecting `DirectEdge sup` (no realizability of `U`
or minimality of `sup` assumed). -/
theorem exists_trace_of_downClosed_subset {L : Law V} {s : Field V} {U W : List V}
    {sup : Event V → List V} (hval : ValidSupply L s U sup) (hle : ∀ q, W.count q ≤ U.count q)
    (hdown : ∀ e₁ e₂, Occurs W e₂ → DirectEdge sup e₁ e₂ → Occurs W e₁) :
    ∃ v t, (∀ q, v.count q = W.count q) ∧ Respects (DirectEdge sup) v ∧ Trace (process L) s v t :=
  exists_linearization_of_validSupply (validSupply_of_downClosed_subset hval hle hdown)

/-- Independent executability (predicate form): any `DownClosed U sup P` subset of a
`ValidSupply L s U sup` executes independently as a legal `Trace` with exact occurrence
set `{e ∈ Occ U | P e}` (uniquely fixing all site multiplicities) and respecting `DirectEdge sup`. -/
theorem exists_trace_of_downClosed {L : Law V} {s : Field V} {U : List V}
    {sup : Event V → List V} {P : Event V → Prop}
    (hval : ValidSupply L s U sup) (hdown : DownClosed U sup P) :
    ∃ v t, (∀ e, Occurs v e ↔ Occurs U e ∧ P e) ∧
      Respects (DirectEdge sup) v ∧ Trace (process L) s v t := by
  obtain ⟨W, hW⟩ := exists_submultiset_of_local_downClosed U
    (fun p j k hjk hku hPk => hdown (p, j) (p, k) hku (Or.inl ⟨rfl, hjk⟩) hPk)
  obtain ⟨v, t, hcnt, hresp, hv⟩ := exists_trace_of_downClosed_subset hval
    (fun q => Nat.le_of_not_lt fun hlt => Nat.lt_irrefl _ ((hW (q, U.count q)).mp hlt).1)
    (fun e₁ e₂ he₂ hedge => by
      obtain ⟨he₂U, hP₂⟩ := (hW e₂).mp he₂
      exact (hW e₁).mpr ⟨match hedge with
        | .inl hloc => by unfold Occurs at he₂U ⊢; rw [hloc.1]; omega
        | .inr hsup => Nat.lt_of_lt_of_le hsup (hval.closed e₂ he₂U e₁.1),
        hdown e₁ e₂ he₂U hedge hP₂⟩)
  exact ⟨v, t, fun e => by rw [← hW e]; unfold Occurs; rw [hcnt e.1], hresp, hv⟩

/-! ## 2. Possibility vs existence of a `ValidSupply` (vacuity boundary) -/

/-- `f` is `Possible` iff some finite `ValidSupply` contains `f`. -/
theorem possible_iff_exists_validSupply (L : Law V) (s : Field V) (f : Event V) :
    Possible L s f ↔
      ∃ (U : List V) (sup : Event V → List V), ValidSupply L s U sup ∧ Occurs U f := by
  constructor
  · rintro ⟨w, t, hw, hcnt, hrf⟩
    obtain ⟨sup, hval⟩ := (exists_trace_with_counts_iff_validSupply (L := L) (s := s)
      (U := w ++ [f.1])).mp ⟨w ++ [f.1], fire L t f.1,
        traceAppendIff.mpr ⟨t, hw, traceSingletonIff.mpr ⟨hrf, rfl⟩⟩, fun _ => rfl⟩
    exact ⟨w ++ [f.1], sup, hval, by
      unfold Occurs; rw [List.count_append, List.count_cons_self, List.count_nil, hcnt]; omega⟩
  · rintro ⟨U, sup, hval, hf⟩
    obtain ⟨v, t, hv, hcnt⟩ := exists_trace_with_counts_iff_validSupply.mpr ⟨sup, hval⟩
    obtain ⟨u, r, hu, hcntu, hrf, _⟩ := prefix_before_event hv (by rw [hcnt f.1]; exact hf)
    exact ⟨u, r, hu, hcntu, hrf⟩

/-- When `¬ Possible L s f`, both sides hold vacuously for every `e` (including `e = f`). -/
theorem vacuous_of_not_possible {L : Law V} {s : Field V} {e f : Event V}
    (hnot : ¬ Possible L s f) :
    Necessary L s e f ∧ ∀ (U : List V) (sup : Event V → List V),
      ValidSupply L s U sup → Occurs U f → TransClos (DirectEdge sup) e f :=
  ⟨fun w t hw hcnt hrf => absurd ⟨w, t, hw, hcnt, hrf⟩ hnot,
   fun U sup hval hf => absurd ((possible_iff_exists_validSupply L s f).mpr ⟨U, sup, hval, hf⟩) hnot⟩

/-! ## 3. Main mother theorem: `Necessary` iff universal supply-graph ancestry -/

private theorem necessary_imp_all_validSupply_path {L : Law V} {s : Field V} {e f : Event V}
    (hNec : Necessary L s e f) :
    ∀ (U : List V) (sup : Event V → List V),
      ValidSupply L s U sup → Occurs U f → TransClos (DirectEdge sup) e f := by
  intro U sup hval hf
  obtain ⟨v, t, hocc, _, hv⟩ := exists_trace_of_downClosed hval
    (P := fun g => g = f ∨ TransClos (DirectEdge sup) g f) fun _ _ _ hedge hP₂ =>
      Or.inr (hP₂.elim (fun heq => heq ▸ .single hedge) (fun htc => .trans (.single hedge) htc))
  obtain ⟨u, r, hu, hcnt, hrf, hle⟩ := prefix_before_event hv ((hocc f).mpr ⟨hf, Or.inl rfl⟩)
  have heu : e.2 < u.count e.1 := hNec u r hu hcnt hrf
  exact ((hocc e).mp (Nat.lt_of_lt_of_le heu (hle e.1))).2.resolve_left (fun heq => by subst heq; omega)

private theorem necessary_of_all_minimal_validSupply_path {L : Law V} {s : Field V} {e f : Event V}
    (hMin : ∀ (U : List V) (sup : Event V → List V),
      ValidSupply L s U sup → (∀ g, Occurs U g → MinimalSupply L s g (sup g)) →
      Occurs U f → TransClos (DirectEdge sup) e f) :
    Necessary L s e f := by
  intro w t hw hcnt hrf
  obtain ⟨sup, hval, hmin, hresp⟩ := exists_minimal_supply_of_trace
    (traceAppendIff.mpr ⟨t, hw, traceSingletonIff.mpr ⟨hrf, rfl⟩⟩)
  have hf' : Occurs (w ++ [f.1]) f := by
    unfold Occurs; rw [List.count_append, List.count_cons_self, List.count_nil, hcnt]; omega
  have hlt := (lt_prefixBefore_count_iff hf').mpr
    (respects_transClos_iff.mpr hresp e f hf' (hMin (w ++ [f.1]) sup hval hmin hf'))
  rwa [← hcnt, prefixBefore_append_eq] at hlt

/-- Main mother theorem: `Necessary L s e f` holds iff every finite `ValidSupply` containing
`f` has a non-empty directed path from `e` to `f` (vacuous when `¬ Possible L s f`). -/
theorem necessary_iff_all_validSupply_path (L : Law V) (s : Field V) (e f : Event V) :
    Necessary L s e f ↔ ∀ (U : List V) (sup : Event V → List V),
      ValidSupply L s U sup → Occurs U f → TransClos (DirectEdge sup) e f :=
  ⟨necessary_imp_all_validSupply_path,
   fun h => necessary_of_all_minimal_validSupply_path fun U sup hval _ hf => h U sup hval hf⟩

/-- Pointwise-minimal sharpening: quantifying only over pointwise-minimal `ValidSupply`
graphs containing `f` is equivalent to `Necessary L s e f` (and to all `ValidSupply`). -/
theorem necessary_iff_all_minimal_validSupply_path (L : Law V) (s : Field V) (e f : Event V) :
    Necessary L s e f ↔ ∀ (U : List V) (sup : Event V → List V),
      ValidSupply L s U sup → (∀ g, Occurs U g → MinimalSupply L s g (sup g)) →
      Occurs U f → TransClos (DirectEdge sup) e f :=
  ⟨fun hN U sup hval _ hf => necessary_imp_all_validSupply_path hN U sup hval hf,
   necessary_of_all_minimal_validSupply_path⟩

/-- Step 1 + Step 3 bridge: an `Exact` strict partial order on `Possible` events exists
iff every `Trigger` edge persists as a non-empty path in every `ValidSupply` containing `f`. -/
theorem exists_exact_net_iff_trigger_all_validSupply_path (L : Law V) (s : Field V) :
    (∃ net : CausalEventNet (Event V), Exact L s net.prec) ↔
      ∀ e f, Trigger L s e f → ∀ (U : List V) (sup : Event V → List V),
        ValidSupply L s U sup → Occurs U f → TransClos (DirectEdge sup) e f := by
  simp only [exists_exact_net_iff, necessary_iff_all_validSupply_path]

end Redistribution.Ancestry
