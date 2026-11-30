import Becoming.SelectionPace
import Becoming.Population
import Becoming.CrossSituational

/-!
# Selection pace: the cap laws asked of the carriers alone, and the carriers' joint law in layers

Two items of chapter 04's open line for §4 that extend `Becoming.SelectionPace` (row EV29, lane
`inflow`, the add-on). Neither says anything about inflow into a lineage as a whole; both are about
which members' inflow bounds an exactly transmitted amount.

* **The cap law asked of the carriers alone** (`total_within_factor_of_carriers`).
  `SelectionPace.total_within_factor` bounds an exactly transmitted total by `k` times the last one
  a step, asking balance, standing, a cap on the parent's standing and a cap on what flows into its
  lineage of every parent, though a parent whose amount is nothing adds nothing to either total.
  Exact transmission is required of the whole generation. The flow and standing premises concern only carriers (`SelectionPace.carriers`, the members at which
  the amount is not zero): members that do not carry the amount may be uncapped and fed without
  bound. `total_within_factor` is its case (`total_within_factor_of_all`, a check), and the power
  form over a stretch follows by the same induction (`total_within_power_of_carriers`:
  `sum T ≤ k ^ T * sum 0`).
* **The carriers' joint law for an amount above one, in layers** (`total_within_layers`). Read the
  amount at layer `j` as one where it reaches `j` (`layered`, `mark (j < 1 + amount)`); an amount of
  at most `A` is the number of layers `1 … A` it reaches (`layers_count`, from `steps_below`), so a
  generation's total is its layers' totals summed (`layers_sum`). Each layer's amount is zero or one,
  inherits exact transmission of the amount, and its carriers are carriers of the amount
  (`layered_carrier`), so `SelectionPace.share_within_joint` holds of each layer. Summed: across a
  step with exact transmission, the flow balancing on the carriers and their offspring, offspring
  standing at `m` or more, carriers capped at `m`, amounts at most `A`,
  `m * sum (t + 1) ≤ m * sum t + layeredInflow`, the inflow into each layer's joint lineage summed
  over the layers. Within each layer what passes between carrying lineages is netted, so the
  layers' inflow is at most the carried inflow (`layered_within_carried`), which counts it in full;
  `layeredInflow_one` identifies the first layer's inflow summand with the original joint carrier inflow.

Reading: each layer computes each participant's positive net gift to that layer's joint lineage.
Argued example: if one participant takes a unit only from a condition counted once at layer one
and gives it only to a condition counted once at layers one, two and three, it contributes zero
inflow at layer one and one unit at each of layers two and three.
No axiom.
-/

namespace Becoming

namespace SelectionPace

open SelectionTerm

variable {X : Type} {L : Flow X X} {W : Web X X}

/-- A member at which the amount is not zero is a carrier. -/
theorem mem_carriers_of {G : Generations X} {t : Nat} {p : X} (mp : p ∈ G.family t)
    {n : Nat} (amount : G.amount t p = n + 1) : p ∈ carriers G t :=
  ListTests.mem_filter_iff.mpr ⟨mp, congrArg nonzero amount⟩

/-- **The cap law asked of the carriers alone.** Across a step with exact transmission, where for
each carrier `p` of generation `t` the flow balances on `p` and its offspring, each offspring comes
to stand at `m` or more, `p` stands at no more than `m` before the step, `m > 0`, and what flows
into `p`'s lineage with `m` is at most `k * m`: the next total is at most `k` times this one. -/
theorem total_within_factor_of_carriers {G : Generations X} {t m k : Nat}
    (balanced : ∀ p, p ∈ carriers G t → L.BalancesOn W (lineage [p] (G.kids t)) t)
    (arise : ∀ p c, p ∈ carriers G t → c ∈ G.kids t p → W.ComesToStand t c)
    (stands : ∀ p c, p ∈ carriers G t → c ∈ G.kids t p → m ≤ W.level (t + 1) c)
    (exact : Exact (G.family t) (G.kids t) (G.amount t) (G.amount (t + 1)))
    (capped : ∀ p, p ∈ carriers G t → W.level t p ≤ m) (positive : 0 < m)
    (fed : ∀ p, p ∈ carriers G t → L.inflow (lineage [p] (G.kids t)) t + m ≤ k * m) :
    G.sum (t + 1) ≤ k * G.sum t :=
  Nat.le_trans (Nat.le_of_eq (sum_exact exact))
    (Nat.le_trans
      (total_le (q := fun p => k * G.amount t p) _ fun p mp =>
        show (G.kids t p).length * G.amount t p ≤ k * G.amount t p from
        match h : G.amount t p with
        | 0 => Nat.le_of_eq ((Nat.mul_zero _).trans (Nat.mul_zero k).symm)
        | n + 1 =>
          have carrier := mem_carriers_of mp h
          Nat.mul_le_mul_right (n + 1)
            (parent_within_factor (balanced p carrier) (fun c mc => arise p c carrier mc)
              (fun c mc => stands p c carrier mc) (capped p carrier) positive (fed p carrier)))
      (Nat.le_of_eq (total_mul k _ _)))

/-- **The parents' law as the case.** The statement of `SelectionPace.total_within_factor`, proved
from `total_within_factor_of_carriers`: a check that the carriers' law generalizes it. -/
theorem total_within_factor_of_all {G : Generations X} {t m k : Nat}
    (balanced : L.BalancesOn W (lineage (G.family t) (G.kids t)) t)
    (arise : ∀ p c, p ∈ G.family t → c ∈ G.kids t p → W.ComesToStand t c)
    (stands : ∀ p c, p ∈ G.family t → c ∈ G.kids t p → m ≤ W.level (t + 1) c)
    (exact : Exact (G.family t) (G.kids t) (G.amount t) (G.amount (t + 1)))
    (capped : ∀ p, p ∈ G.family t → W.level t p ≤ m) (positive : 0 < m)
    (fed : ∀ p, p ∈ G.family t → L.inflow (lineage [p] (G.kids t)) t + m ≤ k * m) :
    G.sum (t + 1) ≤ k * G.sum t :=
  total_within_factor_of_carriers
    (fun _ carrier c mc => balanced c (lineage_sub (mem_carriers carrier) c mc))
    (fun p c carrier mc => arise p c (mem_carriers carrier) mc)
    (fun p c carrier mc => stands p c (mem_carriers carrier) mc) exact
    (fun p carrier => capped p (mem_carriers carrier)) positive
    (fun p carrier => fed p (mem_carriers carrier))

/-- **And by at most `k ^ T` over `T` steps, asked of the carriers alone.** Where each step before
`T` meets the premises of `total_within_factor_of_carriers`, the final total is at most `k ^ T`
times the first. -/
theorem total_within_power_of_carriers {G : Generations X} {m k : Nat} (positive : 0 < m) :
    ∀ T : Nat,
      (∀ t p, t < T → p ∈ carriers G t → L.BalancesOn W (lineage [p] (G.kids t)) t) →
      (∀ t p c, t < T → p ∈ carriers G t → c ∈ G.kids t p → W.ComesToStand t c) →
      (∀ t p c, t < T → p ∈ carriers G t → c ∈ G.kids t p → m ≤ W.level (t + 1) c) →
      (∀ t, t < T → Exact (G.family t) (G.kids t) (G.amount t) (G.amount (t + 1))) →
      (∀ t p, t < T → p ∈ carriers G t → W.level t p ≤ m) →
      (∀ t p, t < T → p ∈ carriers G t → L.inflow (lineage [p] (G.kids t)) t + m ≤ k * m) →
      G.sum T ≤ k ^ T * G.sum 0 := by
  intro T balanced arise stands exact capped fed
  have step (t : Nat) (lt : t < T) : G.sum (t + 1) ≤ k * G.sum t :=
    total_within_factor_of_carriers (fun p => balanced t p lt)
      (fun p c => arise t p c lt) (fun p c => stands t p c lt) (exact t lt)
      (fun p => capped t p lt) positive (fun p => fed t p lt)
  clear balanced arise stands exact capped fed
  induction T with
  | zero => exact Nat.le_of_eq (Nat.one_mul _).symm
  | succ n ih =>
    calc G.sum (n + 1) ≤ k * G.sum n := step n (Nat.lt_succ_self _)
      _ ≤ k * (k ^ n * G.sum 0) := Nat.mul_le_mul_left _ (ih fun t lt => step t (Nat.lt_succ_of_lt lt))
      _ = k ^ (n + 1) * G.sum 0 := by rw [Nat.pow_succ, ← mul_assoc_nat, Nat.mul_comm k (k ^ n)]

/-! ## The carriers' joint law, in layers -/

/-- The same generations with the amount read at layer `j`: one where the amount reaches `j`
(`j < 1 + amount`), zero where it does not. -/
def layered (G : Generations X) (j : Nat) : Generations X where
  first := G.first
  kids := G.kids
  amount t p := mark (j < 1 + G.amount t p)

/-- The layered generations have the same families as the generations. -/
theorem layered_family (G : Generations X) (j : Nat) : ∀ t, (layered G j).family t = G.family t
  | 0 => rfl
  | t + 1 => congrArg (fun l : List X => l.flatMap (G.kids t)) (layered_family G j t)

/-- Over the layers `1 … A`: what flows into the joint lineage of the members whose amount reaches
the layer, summed over the layers. -/
def layeredInflow (L : Flow X X) (G : Generations X) (A t : Nat) : Nat :=
  total (steps 1 A) fun j => L.inflow (lineage (carriers (layered G j) t) (G.kids t)) t

/-- The first layer counts precisely the positive amounts, even when some exceed one. -/
theorem layeredInflow_one (L : Flow X X) (G : Generations X) (t : Nat) :
    layeredInflow L G 1 t = L.inflow (lineage (carriers G t) (G.kids t)) t := by
  have same : carriers (layered G 1) t = carriers G t := by
    unfold carriers
    rw [layered_family]
    apply CrossSituational.filter_congr
    intro p
    change nonzero (mark (1 < 1 + G.amount t p)) = nonzero (G.amount t p)
    cases G.amount t p with
    | zero => rfl
    | succ n => rw [mark_one (Nat.add_lt_add_left (Nat.succ_pos n) 1)]; rfl
  change L.inflow (lineage (carriers (layered G 1) t) (G.kids t)) t + 0 = _
  rw [same, Nat.add_zero]

/-- A positive test of a count is a positive count. -/
theorem pos_of_nonzero : ∀ {n : Nat}, nonzero n = true → 0 < n
  | 0, h => Bool.noConfusion h
  | _ + 1, _ => Nat.succ_pos _

/-- At a layer from one on, a carrier of the layer carries the amount. -/
theorem layered_carrier {G : Generations X} {j t : Nat} (from_one : 1 ≤ j) {p : X}
    (mp : p ∈ carriers (layered G j) t) : p ∈ carriers G t :=
  have both := ListTests.mem_filter_iff.mp mp
  have listed : p ∈ G.family t := Eq.subst (motive := fun l => p ∈ l) (layered_family G j t) both.1
  have reaches : j < 1 + G.amount t p := mark_pos.mp (pos_of_nonzero both.2)
  match h : G.amount t p with
  | 0 => absurd (Nat.lt_of_le_of_lt from_one
      (Eq.subst (motive := fun x => j < 1 + x) h reaches)) (Nat.lt_irrefl 1)
  | _ + 1 => mem_carriers_of listed h

/-- An amount of at most `A` is the number of layers `1 … A` it reaches. -/
theorem layers_count {a A : Nat} (within : a ≤ A) :
    total (steps 1 A) (fun j => mark (j < 1 + a)) = a :=
  match le_dest within with
  | ⟨r, split⟩ => Eq.subst (motive := fun n => total (steps 1 n) (fun j => mark (j < 1 + a)) = a)
      split.symm (steps_below r)

/-- Amounts of at most `A` total, over the layers, the generation's total. -/
theorem layers_sum {G : Generations X} {t A : Nat}
    (bounded : ∀ p, p ∈ G.family t → G.amount t p ≤ A) :
    total (steps 1 A) (fun j => (layered G j).sum t) = G.sum t :=
  (total_congr (fun j => congrArg (fun l => total l ((layered G j).amount t))
      (layered_family G j t)) (steps 1 A)).trans
    ((total_swap (fun j p => mark (j < 1 + G.amount t p)) (G.family t) (steps 1 A)).trans
      (total_congr_on fun p mp => layers_count (bounded p mp)))

/-- **The carriers' joint law for an amount above one, in layers.** Across a step with exact
transmission, where the flow balances on the carriers and their offspring, each offspring comes to
stand at `m` or more, each carrier stands at no more than `m`, and every amount of the generation
is at most `A`: `m` times the next total is at most `m` times this one with the inflow into each
layer's joint lineage, summed over the layers `1 … A`. At one layer the inflow summand is the joint inflow by `layeredInflow_one`. -/
theorem total_within_layers {G : Generations X} {t m A : Nat}
    (balanced : L.BalancesOn W (lineage (carriers G t) (G.kids t)) t)
    (arise : ∀ p k, p ∈ carriers G t → k ∈ G.kids t p → W.ComesToStand t k)
    (stands : ∀ p k, p ∈ carriers G t → k ∈ G.kids t p → m ≤ W.level (t + 1) k)
    (exact : Exact (G.family t) (G.kids t) (G.amount t) (G.amount (t + 1)))
    (capped : ∀ p, p ∈ carriers G t → W.level t p ≤ m)
    (bounded : ∀ p, p ∈ G.family t → G.amount t p ≤ A) :
    m * G.sum (t + 1) ≤ m * G.sum t + layeredInflow L G A t :=
  have next : ∀ k, k ∈ G.family (t + 1) → G.amount (t + 1) k ≤ A := fun k mk =>
    match Reproduction.mem_flatMap_cases (show k ∈ (G.family t).flatMap (G.kids t) from mk) with
    | ⟨p, mp, mkp⟩ => Nat.le_trans (Nat.le_of_eq (exact p mp k mkp)) (bounded p mp)
  have each : ∀ j, j ∈ steps 1 A →
      m * (layered G j).sum (t + 1) ≤
        m * (layered G j).sum t + L.inflow (lineage (carriers (layered G j) t) (G.kids t)) t :=
    fun j mj =>
      have sub : ∀ p, p ∈ carriers (layered G j) t → p ∈ carriers G t :=
        fun _ mp => layered_carrier (between_of_mem_steps mj).1 mp
      share_within_joint (G := layered G j)
        (fun c mc => balanced c (lineage_mono sub c mc))
        (fun p k mp mk => arise p k (sub p mp) mk)
        (fun p k mp mk => stands p k (sub p mp) mk)
        (fun p mp k mk => congrArg (fun a => mark (j < 1 + a))
          (exact p (Eq.subst (motive := fun l => p ∈ l) (layered_family G j t) mp) k mk))
        (fun p mp => capped p (sub p mp))
        (fun _ _ => mark_le_one _)
  calc m * G.sum (t + 1)
      = total (steps 1 A) (fun j => m * (layered G j).sum (t + 1)) :=
        (congrArg (m * ·) (layers_sum next).symm).trans (total_mul m _ _).symm
    _ ≤ total (steps 1 A) (fun j => m * (layered G j).sum t +
          L.inflow (lineage (carriers (layered G j) t) (G.kids t)) t) := total_le _ each
    _ = m * G.sum t + layeredInflow L G A t :=
        (total_add _ _ _).trans (congrArg (· + layeredInflow L G A t)
          ((total_mul m _ _).trans (congrArg (m * ·) (layers_sum bounded))))

/-- **The layers draw at most the carried inflow.** Where every amount of the generation is at most
`A`, the layers' inflow is at most the carried inflow: what passes between carrying lineages is
netted within each layer, where `carriedInflow` counts it in full. -/
theorem layered_within_carried {G : Generations X} {t A : Nat}
    (bounded : ∀ p, p ∈ G.family t → G.amount t p ≤ A) :
    layeredInflow L G A t ≤ carriedInflow L G t :=
  Nat.le_trans (total_le _ fun j _ => joint_within_carried (L := L) (layered G j) t)
    (Nat.le_of_eq (calc
      total (steps 1 A) (fun j => carriedInflow L (layered G j) t)
          = total (steps 1 A) (fun j => total (G.family t) fun p =>
              L.inflow (lineage [p] (G.kids t)) t * mark (j < 1 + G.amount t p)) :=
            total_congr (fun j => (congrArg (fun l => total l fun p =>
                (layered G j).amount t p * L.inflow (lineage [p] (G.kids t)) t)
              (layered_family G j t)).trans
              (total_congr (fun _ => Nat.mul_comm _ _) _)) _
      _ = total (G.family t) (fun p => total (steps 1 A) fun j =>
              L.inflow (lineage [p] (G.kids t)) t * mark (j < 1 + G.amount t p)) :=
            total_swap (fun j p => L.inflow (lineage [p] (G.kids t)) t *
              mark (j < 1 + G.amount t p)) (G.family t) (steps 1 A)
      _ = carriedInflow L G t :=
            total_congr_on fun p mp => (total_mul _ _ _).trans
              ((congrArg (L.inflow (lineage [p] (G.kids t)) t * ·) (layers_count (bounded p mp))).trans
                (Nat.mul_comm _ _))))

end SelectionPace

end Becoming
