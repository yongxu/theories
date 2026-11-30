import LayerJoins.ContextJoin

namespace LayerJoins.GlobalTables

open Becoming
open ObservationalFidelity (FinDist)
open scoped BigOperators

noncomputable section

variable {K C V U : Type*}

/-- An assignment of a value to each claim in context `k`. -/
abbrev Readout (within : K → C → Prop) (k : K) (V : Type*) := {c // within k c} → V

/-- The restriction of a global readout `v` to the claims in context `k`. -/
def restrict (within : K → C → Prop) (k : K) (v : C → V) : Readout within k V :=
  fun c => v c.val

/-- Every test weight at every point is zero or one. -/
def Sharp (M : C → V → U → ℝ) : Prop := ∀ c a u, M c a u = 0 ∨ M c a u = 1

variable [Fintype C] [DecidableEq C] [Fintype V]

/-- A probability distribution on local readouts for each context. -/
abbrev ContextTables (within : K → C → Prop) [∀ k, DecidablePred (within k)] (V : Type*)
    [Fintype V] := (k : K) → FinDist (Readout within k V)

variable {within : K → C → Prop} [∀ k, DecidablePred (within k)]

/-- A global readout belongs to the support in context `k` when its restriction has positive weight. -/
def tableSupport (μ : ContextTables within V) (k : K) (v : C → V) : Prop :=
  0 < (μ k).w (restrict within k v)

/-- The context tables are the restriction marginals of one probability distribution on global readouts. -/
def HasGlobalTable (μ : ContextTables within V) : Prop :=
  ∃ ν : FinDist (C → V), ∀ k, FiniteProb.pushforward (restrict within k) ν = μ k

/-- For any family of context tables, membership in the support of each table depends only
on the values assigned to claims in that context. -/
theorem tableSupport_local (μ : ContextTables within V) : Local within (tableSupport μ) := by
  intro k v v' agree
  have e : restrict within k v = restrict within k v' := funext fun c => agree c.val c.property
  simp only [tableSupport, e, imp_self]

theorem exists_positive_weight {X : Type*} [Fintype X] (p : FinDist X) : ∃ x, 0 < p.w x := by
  have h : 0 < ∑ x, p.w x := p.sum_eq_one.symm ▸ zero_lt_one
  simpa using (Finset.sum_pos_iff_of_nonneg (fun x _ => p.nonneg x)).mp h

theorem weight_le_pushforward {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y) (p : FinDist X) (x : X) : p.w x ≤ (FiniteProb.pushforward f p).w (f x) := by
  classical
  change _ ≤ ∑ z, if f z = f x then p.w z else 0
  exact le_trans (by simp : p.w x ≤ if f x = f x then p.w x else 0)
    (Finset.single_le_sum (f := fun z => if f z = f x then p.w z else 0)
      (fun z _ => by dsimp only; split_ifs <;> simp [p.nonneg]) (Finset.mem_univ x))

/-- If no global readout lies in the support of every context table, the tables have no global extension. -/
theorem not_hasGlobalTable_of_noGlobal (μ : ContextTables within V) :
    NoGlobal (tableSupport μ) → ¬ HasGlobalTable μ := by
  rintro none ⟨ν, marg⟩
  obtain ⟨v, hv⟩ := exists_positive_weight ν
  exact none ⟨v, fun k => by
    unfold tableSupport
    rw [← marg k]
    exact hv.trans_le (weight_le_pushforward _ ν v)⟩

/-- At every point, the single-claim marginal of each context table equals the test for that claim. -/
def Marginals (J : U → ContextTables within V) (M : C → V → U → ℝ) : Prop :=
  ∀ u k (c : {c // within k c}) a,
    (FiniteProb.pushforward (fun t : Readout within k V => t c) (J u k)).w a = M c a u

variable [Fintype U]

/-- The context tables obtained by averaging the pointwise tables `J u` with state weights `p.w u`. -/
def averagedTables (p : FinDist U) (J : U → ContextTables within V) : ContextTables within V :=
  fun k => ObservationalFidelity.pushKernel (fun u => J u k) p

/-- In a finite probability distribution with an atom of mass one, every other point has weight zero. -/
theorem weight_zero_off_unit_atom {X : Type*} [Fintype X] (p : FinDist X)
    {x y : X} (hx : p.w x = 1) (hne : y ≠ x) : p.w y = 0 := by
  classical
  have hsum := Finset.sum_erase_add (s := Finset.univ) p.w (Finset.mem_univ x)
  have hy := Finset.single_le_sum (f := p.w) (fun z _ => p.nonneg z)
    (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ y⟩)
  linarith [p.sum_eq_one, p.nonneg y]

/-- Let the points, claims and values be finite, with decidable claim equality and context membership.
If the tests are sharp and normalized at every point and each context table there has those tests
as its single-claim marginals, averaging the tables in any state gives tables with a global extension. -/
theorem hasGlobalTable_of_sharp (p : FinDist U) (J : U → ContextTables within V)
    (M : C → V → U → ℝ) (norm : ∀ c u, ∑ a, M c a u = 1)
    (sharp : Sharp M) (marg : Marginals J M) : HasGlobalTable (averagedTables p J) := by
  classical
  let test (u : U) (c : C) : FinDist V :=
    ⟨fun a => M c a u, fun a => by rcases sharp c a u with h | h <;> simp [h], norm c u⟩
  choose φ hpos using fun u c => exists_positive_weight (test u c)
  have unitMass (u : U) (c : C) : (test u c).w (φ u c) = 1 :=
    (sharp c (φ u c) u).resolve_left (ne_of_gt (hpos u c))
  have off (u : U) (k : K) (t : Readout within k V) (ht : t ≠ restrict within k (φ u)) :
      (J u k).w t = 0 := by
    obtain ⟨c, hc⟩ : ∃ c, t c ≠ φ u c.val := by
      by_contra! h
      exact ht (funext h)
    have le := weight_le_pushforward (fun s : Readout within k V => s c) (J u k) t
    rw [marg u k c (t c)] at le
    exact le_antisymm (le.trans_eq (weight_zero_off_unit_atom (test u c) (unitMass u c) hc))
      ((J u k).nonneg t)
  refine ⟨FiniteProb.pushforward φ p, fun k => ?_⟩
  rw [← FiniteProb.pushforward_comp]
  apply FiniteProb.FinDist.ext
  intro t
  apply Finset.sum_congr rfl
  intro u _
  simp only [Function.comp_apply]
  split_ifs with e
  · subst t
    have hsum := (J u k).sum_eq_one
    rw [Finset.sum_eq_single (restrict within k (φ u)) (fun t _ ht => off u k t ht)
      (fun h => (h (Finset.mem_univ _)).elim)] at hsum
    simp [hsum]
  · simp [off u k t (Ne.symm e)]

/-- Let the points, claims and values be finite, with decidable claim equality and context membership.
If the tests are sharp and normalized at every point and the context tables there have those tests
as their single-claim marginals, the averaged tables satisfy `¬ NoGlobal` on their support in any state. -/
theorem not_noGlobal_of_sharp (p : FinDist U) (J : U → ContextTables within V)
    (M : C → V → U → ℝ) (norm : ∀ c u, ∑ a, M c a u = 1)
    (sharp : Sharp M) (marg : Marginals J M) : ¬ NoGlobal (tableSupport (averagedTables p J)) :=
  fun none => not_hasGlobalTable_of_noGlobal _ none (hasGlobalTable_of_sharp p J M norm sharp marg)

open Specker (Box Opening)

scoped instance boxEq : DecidableEq Box := Classical.decEq _
scoped instance openingEq : DecidableEq Opening := Classical.decEq _

scoped instance boxes : Fintype Box :=
  ⟨{.a, .b, .c}, fun box => by cases box <;> simp⟩

scoped instance openings : Fintype Opening :=
  ⟨{.ab, .bc, .ca}, fun k => by cases k <;> simp⟩

scoped instance withinDecidable (k : Opening) : DecidablePred (Specker.within k) :=
  fun box => inferInstanceAs (Decidable (box = Specker.first k ∨ box = Specker.second k))

abbrev PairReadout (k : Opening) := Readout Specker.within k Bool

theorem second_ne_first (k : Opening) : Specker.second k ≠ Specker.first k := by
  cases k <;> intro eq <;> cases eq

def pairCoords (k : Opening) : PairReadout k ≃ Bool × Bool where
  toFun t := (t ⟨Specker.first k, .inl rfl⟩, t ⟨Specker.second k, .inr rfl⟩)
  invFun b box := if box.val = Specker.first k then b.1 else b.2
  left_inv t := by
    funext ⟨box, hc⟩
    rcases hc with h₁ | h₂
    · subst box
      simp
    · subst box
      simp [second_ne_first k]
  right_inv b := by
    simp [second_ne_first k]

theorem sum_pair_coords (k : Opening) (f : Bool × Bool → ℝ) :
    ∑ t : PairReadout k, f (pairCoords k t) =
      f (true, true) + f (true, false) + (f (false, true) + f (false, false)) := by
  rw [(pairCoords k).sum_comp, Fintype.sum_prod_type]
  simp

/-- Each agreeing entry has weight e and each disagreeing entry has weight 1/2 − e. -/
def pairWeight (e : ℝ) (b : Bool × Bool) : ℝ := if b.1 = b.2 then e else 1 / 2 - e

/-- For `0 ≤ e ≤ 1/2`, each of Specker's three pair openings assigns weight `e` to each
agreeing readout and `1/2 − e` to each disagreeing readout. -/
def triangle (e : ℝ) (he : e ∈ Set.Icc 0 (1 / 2 : ℝ)) : ContextTables Specker.within Bool :=
  fun k => {
    w := fun t => pairWeight e (pairCoords k t)
    nonneg := fun t => by unfold pairWeight; split_ifs <;> linarith [he.1, he.2]
    sum_eq_one := by rw [sum_pair_coords]; norm_num [pairWeight] }

/-- The test on the one-point space assigning probability `1/2` to each Boolean value for each box. -/
def fairTest (_ : Box) (_ : Bool) (_ : Unit) : ℝ := 1 / 2

/-- For a distribution on a finite source and a map to a finite target with decidable equality,
the pushforward weight at a value equals the sum of the weights in its fiber. -/
theorem pushforward_weight {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (p : FinDist X) (a : Y) :
    (FiniteProb.pushforward f p).w a = ∑ x, if f x = a then p.w x else 0 := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : f x = a <;> simp [h]

theorem triangle_fair (e : ℝ) (he : e ∈ Set.Icc 0 (1 / 2 : ℝ)) :
    Marginals (fun _ : Unit => triangle e he) fairTest := by
  intro _ k ⟨box, hc⟩ a
  rw [pushforward_weight]
  rcases hc with h | h <;> subst box
  · refine (sum_pair_coords k (fun b => if b.1 = a then pairWeight e b else 0)).trans ?_
    cases a <;> norm_num [pairWeight, fairTest]
  · refine (sum_pair_coords k (fun b => if b.2 = a then pairWeight e b else 0)).trans ?_
    cases a <;> norm_num [pairWeight, fairTest]

/-- For Specker's three Boolean boxes and three pair openings on a one-point space, the perfectly
disagreeing tables have normalized fair tests as their single-box marginals. These tests fail
sharpness, and the tables averaged in the one-point state have no supported global readout. -/
theorem sharp_needed :
    let J := fun _ : Unit => triangle 0 (by norm_num)
    (∀ box u, ∑ a, fairTest box a u = 1) ∧ Marginals J fairTest ∧ ¬ Sharp fairTest ∧
      NoGlobal (tableSupport (averagedTables (FiniteProb.diracDist ()) J)) := by
  dsimp only
  refine ⟨fun _ _ => by norm_num [Fintype.sum_bool, fairTest], triangle_fair _ _, ?_, ?_⟩
  · intro h
    rcases h .a true () with h | h <;> norm_num [fairTest] at h
  · rintro ⟨v, hv⟩
    apply Specker.noGlobal
    refine ⟨v, fun k eq => ?_⟩
    have h := hv k
    unfold tableSupport averagedTables at h
    rw [ObservationalFidelity.pushKernel_diracDist_eq] at h
    change 0 < (if v (Specker.first k) = v (Specker.second k) then (0 : ℝ) else 1 / 2 - 0) at h
    simp [eq] at h

def agreement (k : Opening) (t : PairReadout k) : Bool :=
  decide ((pairCoords k t).1 = (pairCoords k t).2)

/-- For any Boolean tables on the three pair openings of Specker's three boxes, if the tables
have a global extension, the sum of the three probabilities of agreement is at least one. -/
theorem triangle_agreement_bound (μ : ContextTables Specker.within Bool) (global : HasGlobalTable μ) :
    1 ≤ ∑ k, (FiniteProb.pushforward (agreement k) (μ k)).w true := by
  classical
  obtain ⟨ν, marg⟩ := global
  have bound := LayerJoins.classical_not_sure Specker.noGlobal (fun box (v : Box → Bool) => v box) ν
  have mass (k : Opening) :
      (∑ v : Box → Bool, if Specker.support k v then 0 else ν.w v) =
        (FiniteProb.pushforward (agreement k) (μ k)).w true := by
    calc
      _ = (FiniteProb.pushforward (agreement k ∘ restrict Specker.within k) ν).w true := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases h : v (Specker.first k) = v (Specker.second k) <;>
          simp [Specker.support, agreement, pairCoords, restrict, h]
      _ = (FiniteProb.pushforward (agreement k) (μ k)).w true := by
        rw [FiniteProb.pushforward_comp, marg k]
  change 1 ≤ ∑ k, ∑ v : Box → Bool, (if Specker.support k v then 0 else ν.w v) at bound
  simpa only [mass] using bound

/-- For Specker's three Boolean boxes and three pair openings in the one-point state, let each
agreeing entry have weight `1/10` and each disagreeing entry weight `2/5`. The single-box
marginals are fair, the support satisfies `¬ NoGlobal`, and the tables have no global extension. -/
theorem noisy_triangle :
    let μ := triangle (1 / 10) (by norm_num)
    Marginals (fun _ : Unit => μ) fairTest ∧ ¬ NoGlobal (tableSupport μ) ∧ ¬ HasGlobalTable μ := by
  dsimp only
  refine ⟨triangle_fair _ _, fun none => none ⟨fun _ => false, fun k => ?_⟩, fun h => ?_⟩
  · change 0 < (if false = false then (1 / 10 : ℝ) else 1 / 2 - 1 / 10)
    norm_num
  · have bound := triangle_agreement_bound _ h
    have mass (k : Opening) :
        (FiniteProb.pushforward (agreement k) (triangle (1 / 10) (by norm_num) k)).w true = 1 / 5 := by
      rw [pushforward_weight]
      refine (sum_pair_coords k (fun b =>
        if decide (b.1 = b.2) = true then pairWeight (1 / 10) b else 0)).trans ?_
      norm_num [pairWeight]
    have card : Fintype.card Opening = 3 := by
      change ({Opening.ab, .bc, .ca} : Finset Opening).card = 3
      simp
    norm_num [mass, card] at bound

/-- The six strict orders of A, B and C, with alternatives listed from most to least preferred. -/
inductive Order3 where
  | abc | acb | bac | bca | cab | cba

/-- The six order weights are nonnegative, sum to one, and give probabilities `p`, `q`, `r`
for A over B, B over C and C over A, respectively. -/
def Reproduces (w : Order3 → ℝ) (p q r : ℝ) : Prop :=
  (∀ o, 0 ≤ w o) ∧
  w .abc + w .acb + w .bac + w .bca + w .cab + w .cba = 1 ∧
  w .abc + w .acb + w .cab = p ∧
  w .abc + w .bac + w .bca = q ∧
  w .bca + w .cab + w .cba = r

/-- Six explicit order weights for the cyclic comparison rates `p`, `q`, `r`. -/
def rankings_weights (p q r : ℝ) : Order3 → ℝ :=
  let both := max 0 (p + q - 1)
  let neither := 1 - p - q + both
  let caOnlyAB := min (p - both) (r - neither)
  let caOnlyBC := r - neither - caOnlyAB
  fun
  | .abc => both
  | .acb => p - both - caOnlyAB
  | .bac => q - both - caOnlyBC
  | .bca => caOnlyBC
  | .cab => caOnlyAB
  | .cba => neither

/-- For unit-interval rates whose sum is between one and two, the displayed
weights form a probability distribution with exactly those comparison rates. -/
theorem rankings_weights_reproduce {p q r : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 1)
    (hs : 1 ≤ p + q + r ∧ p + q + r ≤ 2) :
    Reproduces (rankings_weights p q r) p q r := by
  constructor
  · intro o
    cases o <;> unfold rankings_weights <;> dsimp only <;>
      simp only [max_def, min_def] <;> split_ifs <;>
      linarith [hp.1, hp.2, hq.1, hq.2, hr.1, hr.2, hs.1, hs.2]
  · unfold rankings_weights
    exact ⟨by ring, by ring, by ring, by ring⟩

/-- For `p`, `q`, `r` in `[0,1]`, a probability distribution over the six strict orders gives
rates `p`, `q`, `r` for A over B, B over C and C over A exactly when `1 ≤ p + q + r ≤ 2`. -/
theorem rankings_mixture_iff {p q r : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 1) :
    (∃ w, Reproduces w p q r) ↔ 1 ≤ p + q + r ∧ p + q + r ≤ 2 := by
  constructor
  · rintro ⟨w, nonneg, total, hab, hbc, hca⟩
    constructor
    · linarith [nonneg .abc, nonneg .bca, nonneg .cab]
    · linarith [nonneg .acb, nonneg .bac, nonneg .cba]
  · exact fun hs => ⟨rankings_weights p q r, rankings_weights_reproduce hp hq hr hs⟩

/-- Weight `1/3` on each of ABC, BCA and CAB gives rates `2/3`, `2/3`, `2/3`
for A over B, B over C and C over A. -/
theorem rankings_two_thirds :
    Reproduces (fun | .abc | .bca | .cab => (1 / 3 : ℝ) | _ => 0)
      (2 / 3) (2 / 3) (2 / 3) := by
  constructor
  · intro o
    cases o <;> norm_num
  · norm_num

/-- No probability distribution over the six strict orders gives rates `9/10`, `9/10`, `9/10`
for A over B, B over C and C over A. -/
theorem rankings_nine_tenths :
    ¬ ∃ w, Reproduces w (9 / 10) (9 / 10) (9 / 10) := by
  intro h
  have bound := (rankings_mixture_iff (by norm_num) (by norm_num) (by norm_num)).mp h
  norm_num at bound

end
end LayerJoins.GlobalTables

#print axioms LayerJoins.GlobalTables.not_hasGlobalTable_of_noGlobal
#print axioms LayerJoins.GlobalTables.hasGlobalTable_of_sharp
#print axioms LayerJoins.GlobalTables.not_noGlobal_of_sharp
#print axioms LayerJoins.GlobalTables.sharp_needed
#print axioms LayerJoins.GlobalTables.triangle_agreement_bound
#print axioms LayerJoins.GlobalTables.noisy_triangle
#print axioms LayerJoins.GlobalTables.rankings_weights_reproduce
#print axioms LayerJoins.GlobalTables.rankings_mixture_iff
#print axioms LayerJoins.GlobalTables.rankings_nine_tenths
