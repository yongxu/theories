import Redistribution
import Dao.Core.CausalPosetAndFeedback

set_option autoImplicit false

/-!
Cumulative supply-order unfolding for finite executions of any `Redistribution.Law`.
Event `(p, k)` is the `(k + 1)`-th firing at `p` (`k` prior firings). `Sufficient L s (p, k) c`
means `s p + received L c p ≥ (k + 1) * threshold p`: cumulative feasibility only, without
tracking grain identity, requiring `c` to be executable, or claiming a unique causal DAG.
-/

namespace Redistribution.SupplyOrder
open Dao.Core.Unfolding Dao.Core.CausalPosetAndFeedback

abbrev Event (V : Type) := V × Nat

section
variable {V : Type} [DecidableEq V]

def Occurs (w : List V) (e : Event V) : Prop := e.2 < w.count e.1

abbrev Occ (w : List V) := { e : Event V // Occurs w e }

/-- Prefix of `w` strictly before the `(k + 1)`-th occurrence of `p`. -/
def prefixBefore : List V → V → Nat → List V
  | [], _, _ => []
  | a :: as, p, k =>
    if a = p then match k with | 0 => [] | k + 1 => a :: prefixBefore as p k
    else a :: prefixBefore as p k

/-- Position of occurrence `e` in `w` (meaningful when `Occurs w e`). -/
def time (w : List V) (e : Event V) : Nat := (prefixBefore w e.1 e.2).length

theorem prefixBefore_split : ∀ (w : List V) (p : V) (k : Nat), k < w.count p →
    ∃ suf, w = prefixBefore w p k ++ p :: suf ∧ (prefixBefore w p k).count p = k
  | [], _, _, hk => by simp at hk
  | a :: as, p, k, hk => by
    by_cases hap : a = p
    · subst hap; cases k with
      | zero => exact ⟨as, by simp [prefixBefore], by simp [prefixBefore]⟩
      | succ k =>
        obtain ⟨suf, hw, hc⟩ := prefixBefore_split as a k (by rw [List.count_cons_self] at hk; omega)
        exact ⟨suf, by simp [prefixBefore]; exact hw,
          by simp only [prefixBefore, ↓reduceIte, List.count_cons_self, hc]⟩
    · obtain ⟨suf, hw, hc⟩ := prefixBefore_split as p k (by rw [List.count_cons_of_ne hap] at hk; exact hk)
      exact ⟨suf, by simp [prefixBefore, hap]; exact hw,
        by simp only [prefixBefore, hap, ↓reduceIte, List.count_cons_of_ne hap, hc]⟩

theorem prefixBefore_append_eq : ∀ (u suf : List V) (p : V), prefixBefore (u ++ p :: suf) p (u.count p) = u
  | [], _, _ => by simp [prefixBefore]
  | a :: as, suf, p => by
    by_cases hap : a = p
    · subst hap; simp [prefixBefore, List.count_cons_self, prefixBefore_append_eq as suf a]
    · simp [prefixBefore, hap, List.count_cons_of_ne hap, prefixBefore_append_eq as suf p]

private theorem prefixBefore_append_of_lt (u suf : List V) (p : V) (k : Nat) (hk : k < u.count p) :
    prefixBefore (u ++ suf) p k = prefixBefore u p k := by
  obtain ⟨s', hu, hc⟩ := prefixBefore_split u p k hk
  have h := prefixBefore_append_eq (prefixBefore u p k) (s' ++ suf) p; rw [hc] at h
  conv => lhs; rw [hu, List.append_assoc, List.cons_append]
  exact h

omit [DecidableEq V] in
private theorem prefix_split_of_lt_length : ∀ {u v s₁ s₂ : List V} {a b : V},
    u ++ a :: s₁ = v ++ b :: s₂ → v.length < u.length → ∃ mid, u = v ++ b :: mid
  | [], _, _, _, _, _, _, hlt => by simp at hlt
  | x :: xs, [], _, _, _, _, heq, _ => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
    exact ⟨xs, by simp [heq.1]⟩
  | x :: xs, y :: ys, _, _, _, _, heq, hlt => by
    simp only [List.cons_append, List.cons.injEq] at heq
    obtain ⟨mid, hm⟩ := prefix_split_of_lt_length heq.2 (by simp at hlt; omega)
    exact ⟨mid, by simp [heq.1, hm]⟩

theorem lt_prefixBefore_count_iff {w : List V} {e₁ e₂ : Event V} (h₂ : Occurs w e₂) :
    e₁.2 < (prefixBefore w e₂.1 e₂.2).count e₁.1 ↔ Occurs w e₁ ∧ time w e₁ < time w e₂ := by
  obtain ⟨suf₂, hw₂, _⟩ := prefixBefore_split w e₂.1 e₂.2 h₂
  refine ⟨fun hlt => ?_, fun ⟨h₁, hlt⟩ => ?_⟩
  · have hpre : prefixBefore w e₁.1 e₁.2 = prefixBefore (prefixBefore w e₂.1 e₂.2) e₁.1 e₁.2 := by
      conv => lhs; rw [hw₂]
      exact prefixBefore_append_of_lt _ (e₂.1 :: suf₂) e₁.1 e₁.2 hlt
    obtain ⟨_, hs₁, _⟩ := prefixBefore_split (prefixBefore w e₂.1 e₂.2) e₁.1 e₁.2 hlt
    have := congrArg List.length hs₁; simp only [List.length_append, List.length_cons] at this
    exact ⟨by unfold Occurs; rw [hw₂, List.count_append]; omega, by unfold time; rw [hpre]; omega⟩
  · obtain ⟨_, hw₁, hc₁⟩ := prefixBefore_split w e₁.1 e₁.2 h₁
    obtain ⟨mid, hmid⟩ := prefix_split_of_lt_length (hw₂.symm.trans hw₁) hlt
    rw [hmid, List.count_append, hc₁, List.count_cons_self]; omega

/-! ## Cumulative supply sufficiency and minimality -/
variable {L : Law V} {s : Field V}

/-- Pure cumulative supply sufficiency for `e = (p, k)` from finite multiset `c` (no trace legality assumed). -/
def Sufficient (L : Law V) (s : Field V) (e : Event V) (c : List V) : Prop :=
  ((e.2 + 1 : Nat) : Int) * (L.threshold e.1 : Int) ≤ s e.1 + (received L c e.1 : Int)

instance (L : Law V) (s : Field V) (e : Event V) (c : List V) : Decidable (Sufficient L s e c) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- `c` is minimal for cumulative sufficiency at `e`: removing any firing breaks it. -/
def MinimalSupply (L : Law V) (s : Field V) (e : Event V) (c : List V) : Prop :=
  Sufficient L s e c ∧ ∀ x ∈ c, ¬ Sufficient L s e (c.erase x)

theorem sufficient_mono {e : Event V} {c₁ c₂ : List V} (hle : ∀ q, c₁.count q ≤ c₂.count q)
    (hsuf : Sufficient L s e c₁) : Sufficient L s e c₂ := by
  unfold Sufficient at *; have := received_mono L hle e.1; omega

private theorem count_erase_le_self (c : List V) (x q : V) : (c.erase x).count q ≤ c.count q := by
  by_cases h : q = x
  · subst h; rw [List.count_erase_self]; omega
  · rw [List.count_erase_of_ne h]; exact Nat.le_refl _

/-- Minimality under single-occurrence removal equals minimality under count decrease. -/
theorem minimalSupply_iff_submultiset {e : Event V} {c : List V} :
    MinimalSupply L s e c ↔ Sufficient L s e c ∧
      ∀ c' : List V, (∀ q, c'.count q ≤ c.count q) → (∃ q, c'.count q < c.count q) → ¬ Sufficient L s e c' := by
  refine ⟨fun ⟨hsuf, hmin⟩ => ⟨hsuf, fun c' hle ⟨x, hx⟩ hsuf' =>
    hmin x (List.count_pos_iff.mp (by omega)) (sufficient_mono (fun q => ?_) hsuf')⟩,
    fun ⟨hsuf, hsub⟩ => ⟨hsuf, fun x hx => hsub (c.erase x) (count_erase_le_self c x)
      ⟨x, by have := List.count_pos_iff.mpr hx; rw [List.count_erase_self]; omega⟩⟩⟩
  by_cases hqx : q = x
  · subst hqx; rw [List.count_erase_self]; omega
  · rw [List.count_erase_of_ne hqx]; exact hle q

/-- Any shortest sufficient sub-multiset is in particular a `MinimalSupply`. -/
theorem minimalSupply_of_min_length {e : Event V} {u c : List V} (hle : ∀ q, c.count q ≤ u.count q)
    (hsuf : Sufficient L s e c) (hmin : ∀ c', (∀ q, c'.count q ≤ u.count q) → Sufficient L s e c' → c.length ≤ c'.length) :
    MinimalSupply L s e c := ⟨hsuf, fun x hx hs => by
  have := hmin (c.erase x) (fun q => Nat.le_trans (count_erase_le_self c x q) (hle q)) hs
  rw [List.length_erase_of_mem hx] at this; have := List.length_pos_of_mem hx; omega⟩

/-- Every firing in a minimal supply delivers a positive share to `e.1` (hence `x ≠ e.1`). -/
theorem minimalSupply_pos_share {e : Event V} {c : List V} (hmin : MinimalSupply L s e c) {x : V} (hx : x ∈ c) :
    0 < (L.send x).count e.1 ∧ x ≠ e.1 := by
  have hpos : 0 < (L.send x).count e.1 := match Nat.eq_zero_or_pos ((L.send x).count e.1) with
    | .inr h => h
    | .inl h0 => absurd
        (by have hs := hmin.1; unfold Sufficient at hs ⊢; rw [received_erase_of_mem L hx e.1, h0] at hs; omega)
        (hmin.2 x hx)
  exact ⟨hpos, fun hEq => by subst hEq; exact L.other e.1 (List.count_pos_iff.mp hpos)⟩

private def prune (L : Law V) (s : Field V) (e : Event V) : Nat → List V → List V
  | 0, u => u
  | n + 1, u => match u.find? (fun x => decide (Sufficient L s e (u.erase x))) with
    | none => u | some x => prune L s e n (u.erase x)

/-- Constructively prune any sufficient multiset `u` to a minimal sufficient supply. -/
def pruneSupply (L : Law V) (s : Field V) (e : Event V) (u : List V) : List V := prune L s e u.length u

private theorem prune_spec (L : Law V) (s : Field V) (e : Event V) :
    ∀ n u, u.length ≤ n → Sufficient L s e u →
      (∀ q, (prune L s e n u).count q ≤ u.count q) ∧ MinimalSupply L s e (prune L s e n u)
  | 0, [], _, hsuf => ⟨fun _ => Nat.le_refl _, hsuf, fun _ h => nomatch h⟩
  | 0, _ :: _, hlen, _ => by simp at hlen
  | n + 1, u, hlen, hsuf => by
    unfold prune; match hf : u.find? (fun x => decide (Sufficient L s e (u.erase x))) with
    | none => exact ⟨fun _ => Nat.le_refl _, hsuf, fun x hx hs => by
        have := List.find?_eq_none.mp hf x hx; simp only [decide_eq_true_eq] at this; exact this hs⟩
    | some x =>
      have hx := List.mem_of_find?_eq_some hf
      obtain ⟨hle, hmin⟩ := prune_spec L s e n (u.erase x)
        (by rw [List.length_erase_of_mem hx]; have := List.length_pos_of_mem hx; omega)
        (by simpa only [decide_eq_true_eq] using List.find?_some hf)
      exact ⟨fun q => Nat.le_trans (hle q) (count_erase_le_self u x q), hmin⟩

theorem pruneSupply_spec (L : Law V) (s : Field V) (e : Event V) (u : List V) (hsuf : Sufficient L s e u) :
    (∀ q, (pruneSupply L s e u).count q ≤ u.count q) ∧ MinimalSupply L s e (pruneSupply L s e u) :=
  prune_spec L s e u.length u (Nat.le_refl _) hsuf

/-! ## Direct supply edges, `CausalEventNet`, and order respect -/

/-- Direct edge `e₁ → e₂`: local site order (`e₁.1 = e₂.1 ∧ e₁.2 < e₂.2`) or supply edge. -/
def DirectEdge (sup : Event V → List V) (e₁ e₂ : Event V) : Prop :=
  (e₁.1 = e₂.1 ∧ e₁.2 < e₂.2) ∨ e₁.2 < (sup e₂).count e₁.1

inductive TransClos {α : Type} (R : α → α → Prop) : α → α → Prop where
  | single {a b : α} : R a b → TransClos R a b
  | tail {a b c : α} : TransClos R a b → R b c → TransClos R a c

theorem TransClos.trans {α : Type} {R : α → α → Prop} {a b c : α} (hab : TransClos R a b) (hbc : TransClos R b c) :
    TransClos R a c := by induction hbc with | single h => exact .tail hab h | tail _ h ih => exact .tail ih h

def Respects (R : Event V → Event V → Prop) (v : List V) : Prop :=
  ∀ e₁ e₂, Occurs v e₂ → R e₁ e₂ → Occurs v e₁ ∧ time v e₁ < time v e₂

/-- Valid cumulative supply DAG on finite multiset `U` (without assuming `U` is executable). -/
structure ValidSupply (L : Law V) (s : Field V) (U : List V) (sup : Event V → List V) : Prop where
  closed : ∀ e, Occurs U e → ∀ q, (sup e).count q ≤ U.count q
  sufficient : ∀ e, Occurs U e → Sufficient L s e (sup e)
  acyclic : ∀ e, Occurs U e → ¬ TransClos (DirectEdge sup) e e

/-- Strict causal event net (`CausalEventNet`) on `Occ U` induced by `ValidSupply`. -/
def supplyNet {U : List V} {sup : Event V → List V} (h : ValidSupply L s U sup) : CausalEventNet (Occ U) where
  prec a b := TransClos (DirectEdge sup) a.1 b.1
  precIrrefl a := h.acyclic a.1 a.2
  precTrans hab hbc := TransClos.trans hab hbc

theorem respects_directEdge_iff_prefix {sup : Event V → List V} {v : List V} :
    Respects (DirectEdge sup) v ↔ ∀ e, Occurs v e → ∀ q, (sup e).count q ≤ (prefixBefore v e.1 e.2).count q := by
  refine ⟨fun hresp e he q => ?_, fun hpre e₁ e₂ he₂ hedge => (lt_prefixBefore_count_iff he₂).mp ?_⟩
  · cases hcnt : (sup e).count q with
    | zero => exact Nat.zero_le _
    | succ j =>
      have := (lt_prefixBefore_count_iff he).mpr (hresp (q, j) e he (Or.inr (by dsimp only; omega)))
      dsimp only at this; omega
  · cases hedge with
    | inl hloc => obtain ⟨_, _, hc₂⟩ := prefixBefore_split v e₂.1 e₂.2 he₂; rw [hloc.1, hc₂]; exact hloc.2
    | inr hsup => exact Nat.lt_of_lt_of_le hsup (hpre e₂ he₂ e₁.1)

theorem respects_transClos_iff {R : Event V → Event V → Prop} {v : List V} : Respects (TransClos R) v ↔ Respects R v := by
  refine ⟨fun h e₁ e₂ he₂ hr => h e₁ e₂ he₂ (.single hr), fun h e₁ e₂ he₂ htc => ?_⟩
  induction htc with
  | single hr => exact h _ _ he₂ hr
  | tail _ hr ih => obtain ⟨hb, hbt⟩ := h _ _ he₂ hr; obtain ⟨ha, hat⟩ := ih hb; exact ⟨ha, Nat.lt_trans hat hbt⟩

theorem respects_iff_supplyNet {U v : List V} {sup : Event V → List V}
    (h : ValidSupply L s U sup) (hcnt : ∀ q, v.count q = U.count q) :
    Respects (DirectEdge sup) v ↔ ∀ a b : Occ U, (supplyNet h).prec a b → time v a.1 < time v b.1 := by
  have hocc : ∀ e, Occurs v e ↔ Occurs U e := fun e => by simp [Occurs, hcnt e.1]
  refine ⟨fun hresp a b hab => (respects_transClos_iff.mpr hresp a.1 b.1 ((hocc b.1).mpr b.2) hab).2,
    fun hnet e₁ e₂ he₂ hedge => ?_⟩
  have he₂U := (hocc e₂).mp he₂
  have he₁U : Occurs U e₁ := match hedge with
    | .inl hloc => by unfold Occurs at he₂U ⊢; rw [hloc.1]; omega
    | .inr hsup => Nat.lt_of_lt_of_le hsup (h.closed e₂ he₂U e₁.1)
  exact ⟨(hocc e₁).mpr he₁U, hnet ⟨e₁, he₁U⟩ ⟨e₂, he₂U⟩ (.single hedge)⟩

/-! ## Forward unfolding, reordering soundness, and converse linearization -/

private theorem ready_iff_sufficient {m : Field V} {u : List V} (h : Trace (process L) s u m) (p : V) :
    Ready L m p ↔ Sufficient L s (p, u.count p) u := by
  unfold Ready Sufficient; dsimp only; rw [account h p]
  have hc : ((u.count p + 1 : Nat) : Int) = (u.count p : Int) + 1 := by omega
  have : ((u.count p + 1 : Nat) : Int) * (L.threshold p : Int) =
      (u.count p : Int) * (L.threshold p : Int) + (L.threshold p : Int) := by
    rw [hc, Int.add_mul, Int.one_mul]
  omega

/-- Every legal `Trace` unfolds to a minimal, prefix-compatible `ValidSupply` DAG. -/
theorem exists_minimal_supply_of_trace {t : Field V} {w : List V} (h : Trace (process L) s w t) :
    ∃ sup : Event V → List V, ValidSupply L s w sup ∧
      (∀ e, Occurs w e → MinimalSupply L s e (sup e)) ∧ Respects (DirectEdge sup) w := by
  let sup : Event V → List V := fun e => pruneSupply L s e (prefixBefore w e.1 e.2)
  have hspec : ∀ e, Occurs w e → (∀ q, (sup e).count q ≤ (prefixBefore w e.1 e.2).count q) ∧ MinimalSupply L s e (sup e) :=
    fun e he => pruneSupply_spec L s e _ (by
      obtain ⟨_, hw, hc⟩ := prefixBefore_split w e.1 e.2 he; rw [hw] at h
      obtain ⟨_, hpre, hrest⟩ := traceAppendIff.mp h; obtain ⟨_, hstep, _⟩ := traceConsIff.mp hrest
      simpa [hc] using (ready_iff_sufficient hpre e.1).mp hstep.1)
  have hresp := respects_directEdge_iff_prefix.mpr (fun e he => (hspec e he).1)
  refine ⟨sup, ⟨fun e he q => ?_, fun e he => (hspec e he).2.1, fun e he hcyc =>
    Nat.lt_irrefl _ (respects_transClos_iff.mpr hresp e e he hcyc).2⟩, fun e he => (hspec e he).2, hresp⟩
  obtain ⟨_, hw, _⟩ := prefixBefore_split w e.1 e.2 he
  have := (hspec e he).1 q; rw [hw, List.count_append]; dsimp only [sup] at *; omega

/-- Any word respecting a sufficient supply assignment is a legal `Trace`. -/
theorem trace_of_respects {sup : Event V → List V} {v : List V}
    (hsuf : ∀ e, Occurs v e → Sufficient L s e (sup e)) (hresp : Respects (DirectEdge sup) v) : Feasible (process L) s v := by
  suffices ∀ (suf pre : List V) (m : Field V), v = pre ++ suf → Trace (process L) s pre m → Feasible (process L) s v from
    this v [] s rfl (.nil s)
  intro suf; induction suf with
  | nil => intro pre m hv hm; rw [List.append_nil] at hv; exact hv ▸ ⟨m, hm⟩
  | cons p suf ih =>
    intro pre m hv hm
    have hocc : Occurs v (p, pre.count p) := by
      unfold Occurs; dsimp only; rw [hv, List.count_append, List.count_cons_self]; omega
    have hle : ∀ q, (sup (p, pre.count p)).count q ≤ pre.count q := by
      simpa [hv ▸ prefixBefore_append_eq pre suf p] using respects_directEdge_iff_prefix.mp hresp (p, pre.count p) hocc
    exact ih (pre ++ [p]) (fire L m p) (by rw [hv, List.append_assoc]; rfl)
      (traceAppendIff.mpr ⟨m, hm, traceSingletonIff.mpr
        ⟨(ready_iff_sufficient hm p).mpr (sufficient_mono hle (hsuf _ hocc)), rfl⟩⟩)

/-- Any count-preserving reordering respecting `supplyNet hval` is a legal `Trace` with final field `t`. -/
theorem reorder_same_final {t : Field V} {w v : List V} {sup : Event V → List V}
    (hw : Trace (process L) s w t) (hval : ValidSupply L s w sup) (hcnt : ∀ q, v.count q = w.count q)
    (hnet : ∀ a b : Occ w, (supplyNet hval).prec a b → time v a.1 < time v b.1) : Trace (process L) s v t := by
  obtain ⟨t', hv⟩ := trace_of_respects
    (fun e he => hval.sufficient e (by unfold Occurs at he ⊢; rw [← hcnt e.1]; exact he))
    ((respects_iff_supplyNet hval hcnt).mpr hnet)
  exact (funext (stock_eq_of_count_eq hv hw hcnt) : t' = t) ▸ hv

omit [DecidableEq V] in
private theorem exists_minimal_mem {α : Type} (R : α → α → Prop) (htrans : ∀ {a b c}, R a b → R b c → R a c) :
    ∀ {l : List α}, l ≠ [] → (∀ x ∈ l, ¬ R x x) → ∃ m ∈ l, ∀ x ∈ l, ¬ R x m
  | [], hne, _ => absurd rfl hne
  | [a], _, hirr => ⟨a, by simp, fun x hx => by simp at hx; subst hx; exact hirr x (by simp)⟩
  | a :: b :: bs, _, hirr => by
    obtain ⟨m, hm, hmin⟩ := exists_minimal_mem R htrans (l := b :: bs) (by simp)
      (fun x hx => hirr x (List.mem_cons_of_mem a hx))
    by_cases ham : R a m
    · exact ⟨a, by simp, fun x hx hxa => by
        cases hx with
        | head => exact hirr a (by simp) hxa
        | tail _ hx' => exact hmin x hx' (htrans hxa ham)⟩
    · exact ⟨m, List.mem_cons_of_mem a hm, fun x hx hxm => by
        cases hx with
        | head => exact ham hxm
        | tail _ hx' => exact hmin x hx' hxm⟩

private theorem linearize_aux {U : List V} {R : Event V → Event V → Prop}
    (hloc : ∀ p j k, j < k → Occurs U (p, k) → R (p, j) (p, k))
    (hclosed : ∀ e₁ e₂, Occurs U e₂ → R e₁ e₂ → Occurs U e₁)
    (hacyc : ∀ e, Occurs U e → ¬ TransClos R e e) :
    ∀ (n : Nat) (v rem : List V), rem.length ≤ n → (∀ r, v.count r + rem.count r = U.count r) →
      Respects R v → ∃ w, (∀ r, w.count r = U.count r) ∧ Respects R w
  | _, v, [], _, hpart, hresp => ⟨v, fun r => by simpa using hpart r, hresp⟩
  | 0, _, _ :: _, hlen, _, _ => by simp at hlen
  | n + 1, v, p₀ :: rest, hlen, hpart, hresp => by
    have hocc : ∀ x ∈ p₀ :: rest, Occurs U (x, v.count x) := fun x hx => by
      have := List.count_pos_iff.mpr hx; have := hpart x; unfold Occurs; dsimp only; omega
    obtain ⟨q, hq_mem, hq_min⟩ := exists_minimal_mem (fun x y => TransClos R (x, v.count x) (y, v.count y))
      TransClos.trans (l := p₀ :: rest) (by simp) (fun x hx => hacyc _ (hocc x hx))
    have hq_pred : ∀ e₁, R e₁ (q, v.count q) → Occurs v e₁ := fun ⟨p, k⟩ hr =>
      Nat.lt_of_not_ge fun hge => by
        dsimp only at hge
        have hpU : Occurs U (p, k) := hclosed (p, k) (q, v.count q) (hocc q hq_mem) hr
        have hmem : p ∈ p₀ :: rest := List.count_pos_iff.mp (by
          have := hpart p; unfold Occurs at hpU; dsimp only at hpU; omega)
        by_cases heq : v.count p = k
        · exact hq_min p hmem (.single (by rw [heq]; exact hr))
        · exact hq_min p hmem (.tail (.single (hloc p (v.count p) k (by omega) hpU)) hr)
    refine linearize_aux hloc hclosed hacyc n (v ++ [q]) ((p₀ :: rest).erase q)
      (by rw [List.length_erase_of_mem hq_mem]; simp only [List.length_cons] at hlen ⊢; omega)
      (fun r => by
        have := hpart r; rw [List.count_append]
        by_cases hrq : r = q
        · subst hrq; have := List.count_pos_iff.mpr hq_mem; rw [List.count_erase_self, List.count_cons_self]; simp; omega
        · rw [List.count_erase_of_ne hrq, List.count_cons_of_ne (fun h => hrq h.symm)]; simp; omega)
      (fun e₁ e₂ he₂ hr => (lt_prefixBefore_count_iff he₂).mp <| by
        by_cases hv : Occurs v e₂
        · rw [prefixBefore_append_of_lt v [q] e₂.1 e₂.2 hv]
          exact (lt_prefixBefore_count_iff hv).mpr (hresp e₁ e₂ hv hr)
        · have heq : e₂ = (q, v.count q) := by
            unfold Occurs at he₂ hv; rw [List.count_append] at he₂
            by_cases hq : q = e₂.1
            · subst hq; rw [List.count_cons_self] at he₂; exact Prod.ext rfl (by simp at he₂; omega)
            · rw [List.count_cons_of_ne hq] at he₂; simp at he₂; exact absurd he₂ hv
          rcases heq with rfl
          rw [prefixBefore_append_eq v [] q]
          exact hq_pred e₁ hr)

/-- Any event relation `R` containing strict same-site order, downward-closed on `U`, and acyclic on `U`
linearizes to a word `v` with the same site counts as `U` that respects `R`. -/
theorem exists_linearization (U : List V) (R : Event V → Event V → Prop)
    (hloc : ∀ p j k, j < k → Occurs U (p, k) → R (p, j) (p, k))
    (hclosed : ∀ e₁ e₂, Occurs U e₂ → R e₁ e₂ → Occurs U e₁)
    (hacyc : ∀ e, Occurs U e → ¬ TransClos R e e) :
    ∃ v : List V, (∀ q, v.count q = U.count q) ∧ Respects R v :=
  linearize_aux hloc hclosed hacyc U.length [] U (Nat.le_refl _) (fun _ => by simp)
    (fun _ _ he => absurd he (by simp [Occurs]))

/-- Any acyclic `ValidSupply` on `U` linearizes to a legal `Trace` respecting the DAG. -/
theorem exists_linearization_of_validSupply {U : List V} {sup : Event V → List V} (h : ValidSupply L s U sup) :
    ∃ v t, (∀ q, v.count q = U.count q) ∧ Respects (DirectEdge sup) v ∧ Trace (process L) s v t := by
  obtain ⟨v, hcnt, hresp⟩ := exists_linearization U (DirectEdge sup)
    (fun _ _ _ hlt _ => Or.inl ⟨rfl, hlt⟩)
    (fun e₁ e₂ he₂ hedge => match hedge with
      | .inl hloc => by unfold Occurs at he₂ ⊢; rw [hloc.1]; omega
      | .inr hsup => Nat.lt_of_lt_of_le hsup (h.closed e₂ he₂ e₁.1))
    h.acyclic
  obtain ⟨t, ht⟩ := trace_of_respects
    (fun e he => h.sufficient e (by unfold Occurs at he ⊢; rw [← hcnt e.1]; exact he)) hresp
  exact ⟨v, t, hcnt, hresp, ht⟩

/-! ## Exact bidirectional characterizations -/

theorem feasible_iff_exists_minimal_supply {w : List V} :
    Feasible (process L) s w ↔
      ∃ sup : Event V → List V, (∀ e, Occurs w e → MinimalSupply L s e (sup e)) ∧ Respects (DirectEdge sup) w :=
  ⟨fun ⟨_, ht⟩ => let ⟨sup, _, hm, hr⟩ := exists_minimal_supply_of_trace ht; ⟨sup, hm, hr⟩,
   fun ⟨_, hm, hr⟩ => trace_of_respects (fun e he => (hm e he).1) hr⟩

theorem exists_trace_with_counts_iff_validSupply {U : List V} :
    (∃ v t, Trace (process L) s v t ∧ ∀ q, v.count q = U.count q) ↔ ∃ sup : Event V → List V, ValidSupply L s U sup := by
  refine ⟨fun ⟨v, t, hv, hcnt⟩ => ?_, fun ⟨_, hval⟩ =>
    let ⟨v, t, hcnt, _, hv⟩ := exists_linearization_of_validSupply hval; ⟨v, t, hv, hcnt⟩⟩
  obtain ⟨sup, hval, _, _⟩ := exists_minimal_supply_of_trace hv
  have hocc : ∀ e, Occurs U e → Occurs v e := fun e he => by unfold Occurs at he ⊢; rw [hcnt e.1]; exact he
  exact ⟨sup, ⟨fun e he q => by rw [← hcnt q]; exact hval.closed e (hocc e he) q,
    fun e he => hval.sufficient e (hocc e he), fun e he => hval.acyclic e (hocc e he)⟩⟩

end
end Redistribution.SupplyOrder
