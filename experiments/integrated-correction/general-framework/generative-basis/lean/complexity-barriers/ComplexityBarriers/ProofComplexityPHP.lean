import Becoming.Kernel.FiniteCounting
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify

/-!
# General resolution requires exponentially many lines for PHP

A proof line may cite any two earlier lines. At each of ⌊n/2⌋ steps, a double
count selects a pigeon–hole pair whose restriction deletes at least 1/27 of
the remaining wide lines, counted with multiplicity. The critical-assignment
swap bound forces at least one wide line in the final refutation. This gives
the Haken–Beame–Pitassi exponential size bound for n ≥ 6.
-/

namespace ComplexityBarriers

abbrev Literal (V : Type*) := V × Bool
abbrev Clause (V : Type*) := Finset (Literal V)

def phpEvalLit {V : Type*} (α : V → Bool) (l : Literal V) : Bool :=
  if l.2 then α l.1 else !(α l.1)

def SatisfiesClause {V : Type*} (α : V → Bool) (C : Clause V) : Prop :=
  ∃ l ∈ C, phpEvalLit α l = true

def SatisfiesCNF {V : Type*} (α : V → Bool) (F : Set (Clause V)) : Prop :=
  ∀ C ∈ F, SatisfiesClause α C

def resolvent {V : Type*} [DecidableEq V] (A B : Clause V) (v : V) : Clause V :=
  A.erase (v, true) ∪ B.erase (v, false)

inductive ResStep {V : Type*} [DecidableEq V] (F : Set (Clause V))
    (prior : List (Clause V)) : Clause V → Prop
  | initial {C} (h : C ∈ F) : ResStep F prior C
  | weaken {A C} (ha : A ∈ prior) (h : A ⊆ C) : ResStep F prior C
  | resolve {A B} (v : V) (ha : A ∈ prior) (hb : B ∈ prior)
      (hp : (v, true) ∈ A) (hn : (v, false) ∈ B) : ResStep F prior (resolvent A B v)

/-- Appending a line makes the entire earlier prefix available for reuse. -/
inductive ResProof {V : Type*} [DecidableEq V] (F : Set (Clause V)) : List (Clause V) → Prop
  | nil : ResProof F []
  | snoc {prior C} (prev : ResProof F prior) (step : ResStep F prior C) :
      ResProof F (prior ++ [C])

def ResRefutation {V : Type*} [DecidableEq V] (F : Set (Clause V)) (π : List (Clause V)) : Prop :=
  ResProof F π ∧ ∅ ∈ π

theorem satisfiesClause_of_subset {V : Type*} {α : V → Bool} {A C : Clause V}
    (h : A ⊆ C) : SatisfiesClause α A → SatisfiesClause α C :=
  fun ⟨l, hl, ht⟩ => ⟨l, h hl, ht⟩

theorem satisfies_resolvent {V : Type*} [DecidableEq V] {α : V → Bool} {A B : Clause V}
    (v : V) (ha : SatisfiesClause α A) (hb : SatisfiesClause α B) :
    SatisfiesClause α (resolvent A B v) := by
  cases hv : α v with
  | false =>
    obtain ⟨l, hl, ht⟩ := ha
    have hne : l ≠ (v, true) := by rintro rfl; simp [phpEvalLit, hv] at ht
    exact ⟨l, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hl⟩), ht⟩
  | true =>
    obtain ⟨l, hl, ht⟩ := hb
    have hne : l ≠ (v, false) := by rintro rfl; simp [phpEvalLit, hv] at ht
    exact ⟨l, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hl⟩), ht⟩

theorem resolution_sound {V : Type*} [DecidableEq V] {F : Set (Clause V)}
    {π : List (Clause V)} (hr : ResRefutation F π) : ¬ ∃ α, SatisfiesCNF α F := by
  rintro ⟨α, hα⟩
  obtain ⟨proof, empty⟩ := hr
  have valid : ∀ C ∈ π, SatisfiesClause α C := by
    clear empty
    induction proof with
    | nil => simp
    | snoc prev step ih =>
      intro C hc
      rcases List.mem_append.mp hc with hold | hnew
      · exact ih C hold
      · obtain rfl := List.mem_singleton.mp hnew
        cases step with
        | initial h => exact hα _ h
        | weaken ha h => exact satisfiesClause_of_subset h (ih _ ha)
        | resolve v ha hb _ _ => exact satisfies_resolvent v (ih _ ha) (ih _ hb)
  simpa [SatisfiesClause] using valid ∅ empty

/-! ## Pigeonhole clauses and the finite-counting obstruction -/

abbrev PHPVar (n : ℕ) := Fin (n + 1) × Fin n

def pigeonClause (n : ℕ) (i : Fin (n + 1)) : Clause (PHPVar n) :=
  Finset.univ.image fun j => ((i, j), true)

def holeClause (n : ℕ) (i k : Fin (n + 1)) (j : Fin n) : Clause (PHPVar n) :=
  {((i, j), false), ((k, j), false)}

def phpCNF (n : ℕ) : Set (Clause (PHPVar n)) :=
  {C | (∃ i, C = pigeonClause n i) ∨ ∃ i k j, i ≠ k ∧ C = holeClause n i k j}

theorem php_unsatisfiable (n : ℕ) : ¬ ∃ α, SatisfiesCNF α (phpCNF n) := by
  rintro ⟨α, hα⟩
  have assigned (i : Fin (n + 1)) : ∃ j : Fin n, α (i, j) = true := by
    obtain ⟨l, hl, ht⟩ := hα _ (Or.inl ⟨i, rfl⟩)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hl
    exact ⟨j, ht⟩
  choose f hf using assigned
  have inj : Function.Injective f := by
    intro i k e
    by_contra ne
    obtain ⟨l, hl, ht⟩ := hα _ (Or.inr ⟨i, k, f k, ne, rfl⟩)
    have hi : α (i, f k) = true := by rw [← e]; exact hf i
    simp only [holeClause, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;> simp [phpEvalLit, hi, hf] at ht
  have distinct {V : Type} (xs : List V) (h : xs.Nodup) : Becoming.Distinct xs := by
    induction xs with
    | nil => trivial
    | cons x xs ih =>
      exact ⟨(List.nodup_cons.mp h).1, ih (List.nodup_cons.mp h).2⟩
  exact Becoming.Kernel.FiniteCounting.no_injective_into_shorter_list
    (xs := List.finRange (n+1)) (ys := List.finRange n)
    (distinct _ (List.nodup_finRange _)) f (by simp)
    (fun _ _ _ _ eq => inj eq) (by simp)

/-- Build a semantic tree for a finite unsatisfiable CNF. A node blocks the
assignment outside its free variables. Each child extends the proof prefix, so
both sibling clauses are available when their parent resolves on the split. -/
theorem finite_resolution_complete {V : Type*} [Fintype V] [DecidableEq V]
    {F : Set (Clause V)} (unsat : ¬ ∃ α, SatisfiesCNF α F) :
    ∃ lines, ResRefutation F lines := by
  classical
  let block (free : Finset V) (α : V → Bool) : Clause V :=
    Finset.univ.filter fun l => l.1 ∉ free ∧ phpEvalLit α l = false
  have tree (free : Finset V) (α : V → Bool) (prior : List (Clause V)) (valid : ResProof F prior) :
      ∃ added, ResProof F (prior ++ added) ∧ block free α ∈ added := by
    induction free using Finset.induction_on generalizing α prior with
    | empty =>
      have fails : ¬ ∀ C ∈ F, SatisfiesClause α C := fun h => unsat ⟨α, h⟩
      push Not at fails
      obtain ⟨C, ax, falsified⟩ := fails
      have sub : C ⊆ block ∅ α := by
        intro l hl
        have hf : phpEvalLit α l ≠ true := fun ht => falsified ⟨l, hl, ht⟩
        simp [block, Bool.eq_false_iff.mpr hf]
      refine ⟨[C, block ∅ α], ?_, by simp⟩
      simpa using (valid.snoc (.initial ax)).snoc (.weaken (by simp) sub)
    | insert v free fresh ih =>
      let child (b : Bool) := block free (Function.update α v b)
      obtain ⟨left, hl, ml⟩ := ih (Function.update α v false) prior valid
      obtain ⟨right, hr, mr⟩ := ih (Function.update α v true) (prior ++ left) hl
      have step : ResStep F ((prior ++ left) ++ right)
          (resolvent (child false) (child true) v) :=
        .resolve v (List.mem_append_left _ (List.mem_append_right _ ml))
          (List.mem_append_right _ mr) (by simp [child, block, phpEvalLit, fresh])
          (by simp [child, block, phpEvalLit, fresh])
      have parent : resolvent (child false) (child true) v = block (insert v free) α := by
        ext ⟨w, sign⟩
        by_cases same : w = v
        · subst w
          cases sign <;> simp [child, block, resolvent, phpEvalLit]
        · simp [child, block, resolvent, phpEvalLit, same]
      rw [parent] at step
      exact ⟨left ++ right ++ [block (insert v free) α],
        by simpa only [List.append_assoc] using hr.snoc step, by simp⟩
  obtain ⟨lines, valid, root⟩ := tree Finset.univ (fun _ => false) [] .nil
  exact ⟨lines, by simpa using valid, by simpa [block] using root⟩

theorem php_resolution_refutation_exists (n : ℕ) : ∃ lines, ResRefutation (phpCNF n) lines :=
  finite_resolution_complete (php_unsatisfiable n)

/-! ## Critical assignments and the swap bound -/

/-- A critical assignment bijects all pigeons other than the missing pigeon with the holes. -/
structure CriticalAssign (m : ℕ) where
  missing : Fin (m + 1)
  bij : {i : Fin (m + 1) // i ≠ missing} ≃ Fin m

/-- Each hole has exactly one owner. Reading the inverse bijection gives its truth assignment. -/
def critEval {m : ℕ} (a : CriticalAssign m) (v : PHPVar m) : Bool :=
  decide ((a.bij.symm v.2).val = v.1)

theorem critEval_eq {m : ℕ} (a : CriticalAssign m) (i : Fin (m+1)) (j : Fin m) :
    critEval a (i,j) = if h : i ≠ a.missing then decide (a.bij ⟨i,h⟩ = j) else false := by
  by_cases h : i ≠ a.missing
  · simp only [critEval, dif_pos h]
    apply decide_eq_decide.mpr
    constructor
    · intro he
      have e : a.bij.symm j = ⟨i,h⟩ := Subtype.ext he
      rw [← e, a.bij.apply_symm_apply]
    · intro he
      rw [← he, a.bij.symm_apply_apply]
  · have eq := Classical.not_not.mp h
    simp [critEval, eq, (a.bij.symm j).property]

def monoGrid (m : ℕ) (C : Clause (PHPVar m)) : Finset (PHPVar m) :=
  Finset.univ.filter (fun v => (v, true) ∈ C ∨ ∃ k : Fin (m+1), k ≠ v.1 ∧ ((k,v.2),false) ∈ C)

theorem mem_monoGrid {m : ℕ} {C : Clause (PHPVar m)} {i : Fin (m+1)} {j : Fin m} :
    (i,j) ∈ monoGrid m C ↔ ((i,j),true) ∈ C ∨ ∃ k, k ≠ i ∧ ((k,j),false) ∈ C := by
  simp [monoGrid]

theorem monoGrid_equiv_on_critical {m : ℕ} (C : Clause (PHPVar m)) (a : CriticalAssign m) :
    SatisfiesClause (critEval a) C ↔ ∃ v ∈ monoGrid m C, critEval a v = true := by
  constructor
  · rintro ⟨⟨⟨i,j⟩,b⟩, hC, ht⟩
    cases b with
    | true => exact ⟨(i,j), mem_monoGrid.mpr (.inl hC), ht⟩
    | false =>
      have hn : (a.bij.symm j).val ≠ i := by simpa [phpEvalLit, critEval] using ht
      exact ⟨(_, j), mem_monoGrid.mpr (.inr ⟨i, hn.symm, hC⟩), by simp [critEval]⟩
  · rintro ⟨⟨i,j⟩, hG, ht⟩
    have he : (a.bij.symm j).val = i := by simpa [critEval] using ht
    rcases mem_monoGrid.mp hG with h | ⟨k, hki, h⟩
    · exact ⟨_, h, ht⟩
    · exact ⟨_, h, by simp [phpEvalLit, critEval, he, hki.symm]⟩

noncomputable def critPigeons (m : ℕ) (C : Clause (PHPVar m)) : Finset (Fin (m+1)) := by
  classical
  exact Finset.univ.filter (fun p => ∃ b, ¬ SatisfiesClause (critEval ⟨p,b⟩) C)

theorem mem_critPigeons {m : ℕ} {C : Clause (PHPVar m)} {p : Fin (m+1)} :
    p ∈ critPigeons m C ↔ ∃ b, ¬ SatisfiesClause (critEval ⟨p,b⟩) C := by
  classical
  simp [critPigeons]

noncomputable def comp (m : ℕ) (C : Clause (PHPVar m)) := (critPigeons m C).card

theorem comp_hole_eq_zero {m : ℕ} {i k : Fin (m+1)} (j : Fin m) (hik : i ≠ k) :
    comp m (holeClause m i k j) = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨b,h⟩ := mem_critPigeons.mp hp
  apply h
  by_cases hi : (b.symm j).val = i
  · exact ⟨((k,j),false), by simp [holeClause], by simp [phpEvalLit, critEval, hi, hik]⟩
  · exact ⟨((i,j),false), by simp [holeClause], by simp [phpEvalLit, critEval, hi]⟩

theorem comp_pigeon_le_one (m : ℕ) (i : Fin (m+1)) : comp m (pigeonClause m i) ≤ 1 := by
  suffices critPigeons m (pigeonClause m i) ⊆ {i} by
    simpa [comp] using Finset.card_le_card this
  intro p hp
  obtain ⟨b,h⟩ := mem_critPigeons.mp hp
  by_contra hn
  have hip : i ≠ p := by simpa [eq_comm] using hn
  let t : {k : Fin (m+1) // k ≠ p} := ⟨i, hip⟩
  exact h ⟨((i,b t),true), by simp [pigeonClause], by simp [phpEvalLit, critEval, t]⟩

theorem comp_empty_eq_succ (m : ℕ) : comp m ∅ = m + 1 := by
  have hu : critPigeons m ∅ = Finset.univ := by
    apply Finset.eq_univ_of_forall
    exact fun p => mem_critPigeons.mpr ⟨(finSuccAboveEquiv p).symm, by simp [SatisfiesClause]⟩
  simp [comp, hu]

theorem comp_weakening_le {m : ℕ} {A B : Clause (PHPVar m)} (h : A ⊆ B) :
    comp m B ≤ comp m A := by
  apply Finset.card_le_card
  intro p hp
  obtain ⟨b,hb⟩ := mem_critPigeons.mp hp
  exact mem_critPigeons.mpr ⟨b, fun ⟨l,hl,ht⟩ => hb ⟨l,h hl,ht⟩⟩

theorem comp_resolvent_le_add {m : ℕ} (A B : Clause (PHPVar m)) (v : PHPVar m) :
    comp m (resolvent A B v) ≤ comp m A + comp m B := by
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro p hp
  obtain ⟨b,hb⟩ := mem_critPigeons.mp hp
  by_cases ha : SatisfiesClause (critEval ⟨p,b⟩) A
  · exact Finset.mem_union_right _ (mem_critPigeons.mpr ⟨b, fun hs => hb (satisfies_resolvent v ha hs)⟩)
  · exact Finset.mem_union_left _ (mem_critPigeons.mpr ⟨b, ha⟩)

/-- Reassign the hole owned by `q` to the previously missing `p`. Every other hole
keeps its owner, so satisfaction after the swap forces this one cell into the grid. -/
theorem swap_cell_mem_monoGrid {m : ℕ} {C : Clause (PHPVar m)} {p q : Fin (m+1)}
    (b : {i : Fin (m+1) // i ≠ p} ≃ Fin m)
    (hfalse : ¬ SatisfiesClause (critEval ⟨p,b⟩) C)
    (hq : q ∉ critPigeons m C) (hqp : q ≠ p) : (p, b ⟨q,hqp⟩) ∈ monoGrid m C := by
  let e : {i : Fin (m+1) // i ≠ p} ≃ {i : Fin (m+1) // i ≠ q} :=
    (Equiv.swap p q).subtypeEquiv (fun i => by
      change i ≠ p ↔ Equiv.swap p q i ≠ q
      calc
        i ≠ p ↔ Equiv.swap p q i ≠ Equiv.swap p q p :=
          (Equiv.swap p q).injective.ne_iff.symm
        _ ↔ Equiv.swap p q i ≠ q := by rw [Equiv.swap_apply_left])
  let a : CriticalAssign m := ⟨q, e.symm.trans b⟩
  have hs : SatisfiesClause (critEval a) C := by
    by_contra hn
    exact hq (mem_critPigeons.mpr ⟨_, hn⟩)
  obtain ⟨⟨i,j⟩, hcell, ht⟩ := (monoGrid_equiv_on_critical C a).mp hs
  have he : Equiv.swap p q (b.symm j).val = i := of_decide_eq_true ht
  by_cases h : (b.symm j).val = q
  · have hi : p = i := by simpa [h] using he
    have hb : b.symm j = ⟨q,hqp⟩ := Subtype.ext h
    have hj : j = b ⟨q,hqp⟩ := by rw [← hb, b.apply_symm_apply]
    simpa [hi, hj] using hcell
  · have hi : (b.symm j).val = i := by
      rwa [Equiv.swap_apply_of_ne_of_ne (b.symm j).property h] at he
    exact (hfalse ((monoGrid_equiv_on_critical C ⟨p,b⟩).mpr
      ⟨(i,j), hcell, decide_eq_true hi⟩)).elim

/-- Distinct pairs consisting of a critical missing pigeon and a noncritical pigeon
give distinct cells of the monotone grid. -/
theorem monoGrid_card_ge_comp_prod (m : ℕ) (C : Clause (PHPVar m)) :
    comp m C * (m + 1 - comp m C) ≤ (monoGrid m C).card := by
  classical
  let S := critPigeons m C
  have witness (p : ↥S) := mem_critPigeons.mp p.property
  choose b hb using witness
  have ne (p : ↥S) (q : ↥(Sᶜ)) : q.val ≠ p.val := by
    exact fun he => (Finset.mem_compl.mp q.property) (he ▸ p.property)
  let f (x : ↥S × ↥(Sᶜ)) : ↥(monoGrid m C) :=
    ⟨(x.1.val, b x.1 ⟨x.2.val, ne x.1 x.2⟩),
      swap_cell_mem_monoGrid (b x.1) (hb x.1) (Finset.mem_compl.mp x.2.property) (ne x.1 x.2)⟩
  have inj : Function.Injective f := by
    rintro ⟨p,q⟩ ⟨r,s⟩ h
    have hpr : p = r := Subtype.ext (congrArg (fun z => z.val.1) h)
    subst r
    have hqs := (b p).injective (congrArg (fun z => z.val.2) h)
    have hval : q.val = s.val := congrArg (fun t : {i : Fin (m+1) // i ≠ p.val} => t.val) hqs
    exact Prod.ext rfl (Subtype.ext hval)
  simpa [S, comp, Finset.card_compl] using Fintype.card_le_of_injective f inj

/-! ## A wide clause in every refutation -/
/-- Before the first line above a third of the pigeons, both parents are
at or below that threshold. Resolution can at most add their complexities. -/
theorem exists_medium_comp_clause {m : ℕ} (hm : 2 ≤ m) {π : List (Clause (PHPVar m))}
    (h : ResRefutation (phpCNF m) π) :
    ∃ C ∈ π, (m + 1) / 3 < comp m C ∧ comp m C ≤ 2 * ((m + 1) / 3) := by
  classical
  let t := (m + 1) / 3
  have dichotomy {lines : List (Clause (PHPVar m))} (hp : ResProof (phpCNF m) lines) :
      (∀ C ∈ lines, comp m C ≤ t) ∨ ∃ C ∈ lines, t < comp m C ∧ comp m C ≤ 2 * t := by
    induction hp with
    | nil => exact Or.inl (by simp)
    | @snoc prior C prev step ih =>
      rcases ih with small | ⟨D, hd, bounds⟩
      · by_cases hc : comp m C ≤ t
        · left
          intro D hd
          rcases List.mem_append.mp hd with old | new
          · exact small D old
          · simpa only [List.mem_singleton.mp new] using hc
        · right
          refine ⟨C, by simp, Nat.lt_of_not_ge hc, ?_⟩
          cases step with
          | initial hf =>
            rcases hf with ⟨i, rfl⟩ | ⟨i, k, j, ne, rfl⟩
            · have h₁ := comp_pigeon_le_one m i
              dsimp [t] at *
              omega
            · rw [comp_hole_eq_zero j ne]
              omega
          | weaken ha sub =>
            exact (comp_weakening_le sub).trans ((small _ ha).trans (by omega))
          | resolve v ha hb _ _ =>
            exact (comp_resolvent_le_add _ _ v).trans (by have := small _ ha; have := small _ hb; omega)
      · exact Or.inr ⟨D, List.mem_append_left _ hd, bounds⟩
  obtain small | found := dichotomy h.1
  · have he := small ∅ h.2
    rw [comp_empty_eq_succ] at he
    dsimp [t] at he
    omega
  · exact found

theorem php_refutation_has_large_monoGrid {m : ℕ} (hm : 3 ≤ m)
    {π : List (Clause (PHPVar m))} (h : ResRefutation (phpCNF m) π) :
    ∃ C ∈ π, 9 * (monoGrid m C).card ≥ 2 * m * m := by
  obtain ⟨C, hc, hlo, hhi⟩ := exists_medium_comp_clause (by omega : 2 ≤ m) h
  refine ⟨C, hc, ?_⟩
  let k := comp m C
  change (m + 1) / 3 < k at hlo
  change k ≤ 2 * ((m + 1) / 3) at hhi
  have hk : k ≤ m + 1 := by omega
  have ha : m + 1 ≤ 3 * k := by omega
  have hb : 3 * k ≤ 2 * (m + 1) := by omega
  have grid := monoGrid_card_ge_comp_prod m C
  change k * (m + 1 - k) ≤ _ at grid
  zify [hk] at ha hb grid ⊢
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),
    (show (0 : ℤ) ≤ m by positivity)]

/-! ## Matching restrictions preserve refutations -/

/-- The literals made true by matching one pigeon to one hole. -/
def matchingTrue {m : ℕ} (i : Fin (m+2)) (j : Fin (m+1)) :
    Literal (PHPVar (m+1)) → Prop
  | ((a,b), true) => a = i ∧ b = j
  | ((a,b), false) => (a = i ∧ b ≠ j) ∨ (a ≠ i ∧ b = j)

def liftPHPVar {m : ℕ} (i : Fin (m+2)) (j : Fin (m+1))
    (v : PHPVar m) : PHPVar (m+1) := (i.succAbove v.1, j.succAbove v.2)

theorem liftPHPVar_injective {m : ℕ} (i : Fin (m+2)) (j : Fin (m+1)) :
    Function.Injective (liftPHPVar i j) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  exact Prod.ext (Fin.succAbove_right_injective (congrArg Prod.fst h))
    (Fin.succAbove_right_injective (congrArg Prod.snd h))

def pullClause {m : ℕ} (i : Fin (m+2)) (j : Fin (m+1))
    (C : Clause (PHPVar (m+1))) : Clause (PHPVar m) :=
  Finset.univ.filter fun l => (liftPHPVar i j l.1, l.2) ∈ C

@[simp] theorem mem_pullClause {m i j C} {l : Literal (PHPVar m)} :
    l ∈ pullClause i j C ↔ (liftPHPVar i j l.1, l.2) ∈ C := by simp [pullClause]

noncomputable def restrictClause {m : ℕ} (i : Fin (m+2)) (j : Fin (m+1))
    (C : Clause (PHPVar (m+1))) : Option (Clause (PHPVar m)) := by
  classical
  exact if ∃ l ∈ C, matchingTrue i j l then none else some (pullClause i j C)

theorem restrictClause_none_of_mem {m : ℕ} {i j C}
    (h : (i,j) ∈ monoGrid (m+1) C) : restrictClause i j C = none := by
  classical
  suffices ∃ l ∈ C, matchingTrue i j l by simp [restrictClause, this]
  rcases mem_monoGrid.mp h with hp | ⟨k,hk,hn⟩
  · exact ⟨_,hp,⟨rfl,rfl⟩⟩
  · exact ⟨_,hn,Or.inr ⟨hk,rfl⟩⟩

theorem restrictClause_some_iff {m : ℕ} {i j C} {D : Clause (PHPVar m)} :
    restrictClause i j C = some D ↔
      (∀ l ∈ C, ¬ matchingTrue i j l) ∧ pullClause i j C = D := by
  classical
  unfold restrictClause
  split_ifs with h
  · constructor
    · intro e
      cases e
    · intro hs
      obtain ⟨l,hl,ht⟩ := h
      exact False.elim (hs.1 l hl ht)
  · exact ⟨fun e => ⟨fun l hl ht => h ⟨l,hl,ht⟩, Option.some.inj e⟩,
      fun hs => congrArg some hs.2⟩

theorem restrictClause_monoGrid_le {m : ℕ} {i j C} {D : Clause (PHPVar m)}
    (h : restrictClause i j C = some D) :
    (monoGrid m D).card ≤ (monoGrid (m+1) C).card := by
  obtain ⟨_, rfl⟩ := restrictClause_some_iff.mp h
  apply Finset.card_le_card_of_injOn (liftPHPVar i j) _ (liftPHPVar_injective i j).injOn
  rintro ⟨a,b⟩ hab
  apply mem_monoGrid.mpr
  rcases mem_monoGrid.mp hab with hp | ⟨k,hk,hn⟩
  · exact Or.inl (mem_pullClause.mp hp)
  · exact Or.inr ⟨i.succAbove k, fun e => hk (Fin.succAbove_right_injective e),
      mem_pullClause.mp hn⟩

theorem pullClause_initial {m : ℕ} {i j C}
    (hC : C ∈ phpCNF (m+1)) (hs : ∀ l ∈ C, ¬ matchingTrue i j l) :
    pullClause i j C ∈ phpCNF m := by
  rcases hC with ⟨a,rfl⟩ | ⟨a,b,t,hab,rfl⟩
  · have ha : a ≠ i := by
      rintro rfl
      exact hs ((a,j),true) (by simp [pigeonClause]) ⟨rfl,rfl⟩
    obtain ⟨x,rfl⟩ := Fin.exists_succAbove_eq ha
    refine Or.inl ⟨x,?_⟩
    ext ⟨⟨u,v⟩,s⟩
    simp [pigeonClause,liftPHPVar]
  · have ht : t ≠ j := by
      rintro rfl
      by_cases h : a = i
      · exact hs ((b,t),false) (by simp [holeClause])
          (Or.inr ⟨by grind,rfl⟩)
      · exact hs ((a,t),false) (by simp [holeClause]) (Or.inr ⟨h,rfl⟩)
    have ha : a ≠ i := fun e =>
      hs ((a,t),false) (by simp [holeClause]) (Or.inl ⟨e,ht⟩)
    have hb : b ≠ i := fun e =>
      hs ((b,t),false) (by simp [holeClause]) (Or.inl ⟨e,ht⟩)
    obtain ⟨x,rfl⟩ := Fin.exists_succAbove_eq ha
    obtain ⟨y,rfl⟩ := Fin.exists_succAbove_eq hb
    obtain ⟨z,rfl⟩ := Fin.exists_succAbove_eq ht
    refine Or.inr ⟨x,y,z,fun e => hab (congrArg _ e),?_⟩
    ext ⟨⟨u,v⟩,s⟩
    simp [holeClause,liftPHPVar]

/-- An earlier parent survives whenever every literal except a non-true pivot
is present in the surviving conclusion. -/
theorem restrict_parent_mem {m : ℕ} {i j} {prior : List (Clause (PHPVar (m+1)))}
    {A C : Clause (PHPVar (m+1))} {l : Literal (PHPVar (m+1))}
    (ha : A ∈ prior) (hs : ∀ x ∈ C, ¬ matchingTrue i j x)
    (he : A.erase l ⊆ C) (hl : ¬ matchingTrue i j l) :
    pullClause i j A ∈ prior.filterMap (restrictClause i j) := by
  apply List.mem_filterMap.mpr
  refine ⟨A,ha,restrictClause_some_iff.mpr ⟨?_,rfl⟩⟩
  intro x hx
  by_cases eq : x = l
  · simpa [eq] using hl
  · exact hs x (he (Finset.mem_erase.mpr ⟨eq,hx⟩))

theorem pullClause_subset_of_pivot_fixed {m : ℕ} {i j} {A C : Clause (PHPVar (m+1))}
    {v : PHPVar (m+1)} {s : Bool} (he : A.erase (v,s) ⊆ C)
    (hv : ∀ w : PHPVar m, liftPHPVar i j w ≠ v) :
    pullClause i j A ⊆ pullClause i j C := by
  rintro ⟨w,t⟩ hw
  apply mem_pullClause.mpr
  apply he
  exact Finset.mem_erase.mpr ⟨fun e => hv w (congrArg Prod.fst e),mem_pullClause.mp hw⟩

theorem pullClause_resolvent {m : ℕ} (i j) (A B : Clause (PHPVar (m+1)))
    (w : PHPVar m) :
    resolvent (pullClause i j A) (pullClause i j B) w =
      pullClause i j (resolvent A B (liftPHPVar i j w)) := by
  ext ⟨u,s⟩
  simp [resolvent, (liftPHPVar_injective i j).eq_iff]

theorem matchingTrue_lift_false {m : ℕ} (i j) (w : PHPVar m) (s : Bool) :
    ¬ matchingTrue i j (liftPHPVar i j w,s) := by
  cases s <;> simp [matchingTrue,liftPHPVar,Fin.succAbove_ne]

theorem pullClause_resolution_step {m : ℕ} {i j} {prior : List (Clause (PHPVar (m+1)))}
    {A B : Clause (PHPVar (m+1))} {v : PHPVar (m+1)}
    (ha : A ∈ prior) (hb : B ∈ prior) (hp : (v,true) ∈ A) (hn : (v,false) ∈ B)
    (hs : ∀ l ∈ resolvent A B v, ¬ matchingTrue i j l) :
    ResStep (phpCNF m) (prior.filterMap (restrictClause i j))
      (pullClause i j (resolvent A B v)) := by
  have hA : A.erase (v,true) ⊆ resolvent A B v := Finset.subset_union_left
  have hB : B.erase (v,false) ⊆ resolvent A B v := Finset.subset_union_right
  by_cases hfree : ∃ w : PHPVar m, liftPHPVar i j w = v
  · obtain ⟨w,rfl⟩ := hfree
    rw [← pullClause_resolvent]
    exact .resolve w
      (restrict_parent_mem ha hs hA (matchingTrue_lift_false i j w true))
      (restrict_parent_mem hb hs hB (matchingTrue_lift_false i j w false))
      (mem_pullClause.mpr hp) (mem_pullClause.mpr hn)
  · have hfixed : ∀ w, liftPHPVar i j w ≠ v := fun w e => hfree ⟨w,e⟩
    by_cases hpv : matchingTrue i j (v,true)
    · have hnv : ¬ matchingTrue i j (v,false) := by
        obtain ⟨a,b⟩ := v
        simp_all [matchingTrue]
      exact .weaken (restrict_parent_mem hb hs hB hnv)
        (pullClause_subset_of_pivot_fixed hB hfixed)
    · exact .weaken (restrict_parent_mem ha hs hA hpv)
        (pullClause_subset_of_pivot_fixed hA hfixed)

theorem restrictStep {m : ℕ} {i j} {prior : List (Clause (PHPVar (m+1)))}
    {C D} (st : ResStep (phpCNF (m+1)) prior C) (hr : restrictClause i j C = some D) :
    ResStep (phpCNF m) (prior.filterMap (restrictClause i j)) D := by
  obtain ⟨hs,rfl⟩ := restrictClause_some_iff.mp hr
  cases st with
  | initial hC => exact .initial (pullClause_initial hC hs)
  | weaken ha hac =>
    apply ResStep.weaken (List.mem_filterMap.mpr
      ⟨_,ha,restrictClause_some_iff.mpr ⟨fun l hl => hs l (hac hl),rfl⟩⟩)
    exact fun _ hl => mem_pullClause.mpr (hac (mem_pullClause.mp hl))
  | resolve v ha hb hp hn => exact pullClause_resolution_step ha hb hp hn hs

theorem restrictProof_is_refutation {m : ℕ} {π : List (Clause (PHPVar (m+1)))}
    (i : Fin (m+2)) (j : Fin (m+1)) (h : ResRefutation (phpCNF (m+1)) π) :
    ResRefutation (phpCNF m) (π.filterMap (restrictClause i j)) := by
  obtain ⟨hπ,he⟩ := h
  constructor
  · clear he
    induction hπ with
    | nil => exact .nil
    | @snoc prior C _ st ih =>
      rw [List.filterMap_append]
      cases hr : restrictClause i j C with
      | none => simpa [hr] using ih
      | some D => simpa [hr] using ResProof.snoc ih (restrictStep st hr)
  · apply List.mem_filterMap.mpr
    refine ⟨∅,he,restrictClause_some_iff.mpr ⟨by simp,?_⟩⟩
    ext
    simp

/-! ## Counting wide lines under iterated restrictions -/

/-- Count occurrences, so repeated proof lines are charged separately. -/
noncomputable def largeClauseCount {m : ℕ} (W : ℕ) : List (Clause (PHPVar m)) → ℕ
  | [] => 0
  | C :: lines => (if W ≤ (monoGrid m C).card then 1 else 0) + largeClauseCount W lines

/-- Large clauses discharged by the positive pair in the monotone expansion. -/
noncomputable def largeHitCount {m : ℕ} (W : ℕ) (x : PHPVar m) : List (Clause (PHPVar m)) → ℕ
  | [] => 0
  | C :: lines => (if W ≤ (monoGrid m C).card ∧ x ∈ monoGrid m C then 1 else 0) +
      largeHitCount W x lines

theorem sum_largeHitCount {m : ℕ} (W : ℕ) (lines : List (Clause (PHPVar m))) :
    W * largeClauseCount W lines ≤ ∑ x, largeHitCount W x lines := by
  classical
  induction lines with
  | nil => simp [largeClauseCount, largeHitCount]
  | cons C lines ih =>
    rw [largeClauseCount, Nat.mul_add]
    simp only [largeHitCount, Finset.sum_add_distrib]
    apply Nat.add_le_add _ ih
    by_cases h : W ≤ (monoGrid m C).card
    · simp [h]
    · simp [h]

theorem largeClauseCount_restrict_add_hits {m : ℕ} (W : ℕ)
    (i : Fin (m+2)) (j : Fin (m+1)) (lines : List (Clause (PHPVar (m+1)))) :
    largeClauseCount W (lines.filterMap (restrictClause i j)) + largeHitCount W (i,j) lines ≤
      largeClauseCount W lines := by
  induction lines with
  | nil => simp [largeClauseCount, largeHitCount]
  | cons C lines ih =>
    rw [largeClauseCount, largeHitCount]
    cases h : restrictClause i j C with
    | none =>
      simp only [List.filterMap_cons, h]
      split <;> split <;> omega
    | some D =>
      have hmiss : (i,j) ∉ monoGrid (m+1) C := fun hit => by
        rw [restrictClause_none_of_mem hit] at h
        contradiction
      have hsize := restrictClause_monoGrid_le h
      simp only [List.filterMap_cons, h, largeClauseCount, hmiss, and_false,
        if_false, zero_add]
      split <;> split <;> omega

/-- Double-count incidences and choose a pair maximizing the number of hits. -/
theorem greedy_matching_shrinks_large_clauses {m : ℕ} (W : ℕ)
    (lines : List (Clause (PHPVar (m+1)))) :
    ∃ (i : Fin (m+2)) (j : Fin (m+1)),
      W * largeClauseCount W lines ≤ (m+2) * (m+1) * largeHitCount W (i,j) lines ∧
      (m+2) * (m+1) * largeClauseCount W (lines.filterMap (restrictClause i j)) ≤
        ((m+2) * (m+1) - W) * largeClauseCount W lines := by
  classical
  let G := (m+2) * (m+1)
  obtain ⟨x, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (PHPVar (m+1)))
    (fun x => largeHitCount W x lines) Finset.univ_nonempty
  have havg : W * largeClauseCount W lines ≤ G * largeHitCount W x lines := calc
    _ ≤ ∑ y, largeHitCount W y lines := sum_largeHitCount W lines
    _ ≤ ∑ _y : PHPVar (m+1), largeHitCount W x lines := Finset.sum_le_sum hmax
    _ = _ := by simp [G, PHPVar]
  refine ⟨x.1, x.2, havg, ?_⟩
  have h := Nat.mul_le_mul_left G (largeClauseCount_restrict_add_hits W x.1 x.2 lines)
  rw [Nat.mul_add] at h
  change W * largeClauseCount W lines ≤ G * largeHitCount W (x.1,x.2) lines at havg
  change G * _ ≤ (G - W) * _
  rw [Nat.sub_mul]
  omega

theorem largeClauseCount_le_length {m : ℕ} (W : ℕ) (lines : List (Clause (PHPVar m))) :
    largeClauseCount W lines ≤ lines.length := by
  induction lines with
  | nil => simp [largeClauseCount]
  | cons C lines ih => simp only [largeClauseCount, List.length_cons]; split <;> omega

theorem largeClauseCount_pos_of_mem {m W : ℕ} {lines : List (Clause (PHPVar m))}
    {C : Clause (PHPVar m)} (hc : C ∈ lines) (hw : W ≤ (monoGrid m C).card) :
    0 < largeClauseCount W lines := by
  induction lines with
  | nil => simp at hc
  | cons D lines ih =>
    rcases List.mem_cons.mp hc with rfl | h
    · simp [largeClauseCount, hw]
    · have := ih h
      simp only [largeClauseCount]
      omega

/-- Iterate a single width threshold down to a terminal grid of size `t`. -/
theorem php_iterated_largeClauseCount {t W : ℕ} (ht : 3 ≤ t)
    (hW : W = (2*t*t+8)/9) (r : ℕ)
    (hgrid : (t+r+1)*(t+r) ≤ 27*W) {lines : List (Clause (PHPVar (t+r)))}
    (hp : ResRefutation (phpCNF (t+r)) lines) :
    27^r ≤ 26^r * largeClauseCount W lines := by
  induction r with
  | zero =>
    obtain ⟨C, hc, hw⟩ := php_refutation_has_large_monoGrid ht hp
    have hthreshold : W ≤ (monoGrid t C).card := by omega
    simpa using largeClauseCount_pos_of_mem hc hthreshold
  | succ r ih =>
    let m := t+r
    let G := (m+2)*(m+1)
    obtain ⟨i, j, _, hshrink⟩ := greedy_matching_shrinks_large_clauses (m:=m) W lines
    let lines' := lines.filterMap (restrictClause i j)
    have hprev : (t+r+1)*(t+r) ≤ 27*W :=
      (Nat.mul_le_mul (by omega : t+r+1 ≤ t+(r+1)+1) (by omega : t+r ≤ t+(r+1))).trans hgrid
    have hrec := ih hprev (restrictProof_is_refutation i j hp)
    have hratio : 27 * largeClauseCount W lines' ≤ 26 * largeClauseCount W lines := by
      have hg : G ≤ 27*W := hgrid
      have hsub : 27 * (G-W) ≤ 26 * G := by omega
      apply Nat.le_of_mul_le_mul_left (c := G) _ (by dsimp [G]; positivity)
      calc
        G * (27 * largeClauseCount W lines') = 27 * (G * largeClauseCount W lines') := by ring
        _ ≤ 27 * ((G-W)*largeClauseCount W lines) := Nat.mul_le_mul_left 27 hshrink
        _ ≤ G * (26 * largeClauseCount W lines) := by
          calc
            _ = (27 * (G-W))*largeClauseCount W lines := by ring
            _ ≤ (26 * G)*largeClauseCount W lines := Nat.mul_le_mul_right _ hsub
            _ = _ := by ring
    calc
      27^(r+1) = 27^r*27 := pow_succ _ _
      _ ≤ (26^r * largeClauseCount W lines')*27 := Nat.mul_le_mul_right _ hrec
      _ = 26^r * (27 * largeClauseCount W lines') := by ring
      _ ≤ 26^r * (26 * largeClauseCount W lines) := Nat.mul_le_mul_left _ hratio
      _ = _ := by rw [pow_succ]; ring

theorem php_resolution_exponential_lower_bound_nat (n : ℕ) (hn : 6 ≤ n)
    (lines : List (Clause (PHPVar n))) (hp : ResRefutation (phpCNF n) lines) :
    27^(n/2) ≤ 26^(n/2) * lines.length := by
  let r := n/2
  let t := n-r
  let W := (2*t*t+8)/9
  have ht : 3 ≤ t := by dsimp [t,r]; omega
  have hn2 : n ≤ 2*t := by dsimp [t,r]; omega
  have hgrid : (n+1)*n ≤ 27*W := by
    have hround : 2*t*t ≤ 9*W := by dsimp [W]; omega
    have hmul := Nat.mul_le_mul (Nat.succ_le_succ hn2) hn2
    nlinarith [Nat.mul_le_mul_left t ht]
  have htr : t+r = n := by dsimp [t,r]; omega
  have hlower : ∀ (Q : List (Clause (PHPVar (t+r)))), ResRefutation (phpCNF (t+r)) Q →
      27^r ≤ 26^r * Q.length := by
    intro Q hQ
    exact (php_iterated_largeClauseCount ht (W:=W) rfl r (by simpa only [htr] using hgrid)
      hQ).trans (Nat.mul_le_mul_left _ (largeClauseCount_le_length W Q))
  rw [htr] at hlower
  exact hlower lines hp

theorem php_resolution_exponential_lower_bound (n : ℕ) (hn : 6 ≤ n)
    (lines : List (Clause (PHPVar n))) (hp : ResRefutation (phpCNF n) lines) :
    ((27 : ℝ)/26)^(n/2) ≤ (lines.length : ℝ) := by
  rw [div_pow, div_le_iff₀ (by positivity)]
  rw [mul_comm]
  exact_mod_cast php_resolution_exponential_lower_bound_nat n hn lines hp

theorem php_resolution_size_exp_real (n : ℕ) (hn : 6 ≤ n)
    (lines : List (Clause (PHPVar n))) (hp : ResRefutation (phpCNF n) lines) :
    ((36 : ℝ)/35)^(n/2) ≤ (lines.length : ℝ) := by
  exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (36:ℝ)/35 ≤ 27/26) _).trans
    (php_resolution_exponential_lower_bound n hn lines hp)

theorem php_resolution_size_exp_nat (n : ℕ) (hn : 6 ≤ n)
    (lines : List (Clause (PHPVar n))) (hp : ResRefutation (phpCNF n) lines) :
    36^(n/2) ≤ 35^(n/2) * lines.length := by
  have h := php_resolution_size_exp_real n hn lines hp
  rw [div_pow, div_le_iff₀ (by positivity), mul_comm] at h
  exact_mod_cast h

theorem php_resolution_superpolynomial (k c : ℕ) :
    ∃ n : ℕ, 6 ≤ n ∧ ∀ lines : List (Clause (PHPVar n)),
      ResRefutation (phpCNF n) lines → ¬ lines.length ≤ c*(n+1)^k := by
  let a : ℝ := c * 3^k + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 27/26)
  have he := hlim.eventually (gt_mem_nhds (show 0 < 1/a by positivity))
  obtain ⟨t, ht, hsmall⟩ := ((Filter.eventually_ge_atTop (3 : ℕ)).and he).exists
  have hpow : 0 < ((27:ℝ)/26)^t := by positivity
  change (t:ℝ)^k / ((27:ℝ)/26)^t < 1/a at hsmall
  have hlarge : a*(t:ℝ)^k < ((27:ℝ)/26)^t := by
    rw [div_lt_div_iff₀ hpow ha] at hsmall
    linarith
  refine ⟨2*t, by omega, ?_⟩
  intro lines hp hlen
  have hbound := php_resolution_exponential_lower_bound (2*t) (by omega) lines hp
  rw [show 2*t/2=t by omega] at hbound
  have hlen' : (lines.length:ℝ) ≤ (c:ℝ) * ((2*t+1:ℕ):ℝ)^k := by exact_mod_cast hlen
  have hbase : ((2*t+1:ℕ):ℝ) ≤ 3*(t:ℝ) := by exact_mod_cast (show 2*t+1 ≤ 3*t by omega)
  have hpower := pow_le_pow_left₀ (by positivity) hbase k
  rw [mul_pow] at hpower
  dsimp [a] at hlarge
  nlinarith [mul_le_mul_of_nonneg_left hpower (by positivity : (0:ℝ) ≤ c),
    pow_nonneg (by positivity : (0:ℝ) ≤ t) k]

end ComplexityBarriers
