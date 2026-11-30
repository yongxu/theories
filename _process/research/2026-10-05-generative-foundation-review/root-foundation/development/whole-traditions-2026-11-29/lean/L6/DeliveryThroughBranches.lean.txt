import Becoming.Continuity

/-!
On a finite outward tree with one source, whole-unit promises can be delivered in one
period exactly when the supply covers all withdrawals and each edge can carry the promises
below it. Local balance assumes no loss or storage. The source may leave supply unused.
Sending each subtree its sum constructs the delivery and every delivery has these inflows.

Lansing and Kremer model Balinese subaks copying planting schedules (*American Anthropologist*
95, 1993, figs. 7–10). At Soprong two villages took turns on a shared lateral, and the system
had some storage (Ounvichit et al., *Southeast Asian Studies* 46, 2008, pp. 150–52, 155–56).
Row WT uses the shared lateral to pose a one-period design question (reads/unopened.md §E.2).
The fork, its capacities and withdrawals, and the second inlet are hypothetical.
Gale's capacitated supply–demand feasibility theorem for general networks remains to be formalized.
-/

namespace Becoming.DeliveryThroughBranches

/-- Every nonroot has one parent. A decreasing natural rank along outward edges rules
out cycles. Every vertex occurs exactly once in the list used to total withdrawals. -/
structure Tree (V : Type) where
  sites : List V
  distinct : Distinct sites
  listed : ∀ v, v ∈ sites
  root : V
  parent : V → Option V
  root_free : parent root = none
  attached : ∀ v, v ≠ root → ∃ p, parent v = some p
  rank : V → Nat
  descends : ∀ p v, parent v = some p → rank v < rank p

variable {V : Type} [DecidableEq V] (T : Tree V)

/-- The coordinate at a child is the amount entering from its parent. -/
def move (inflow : V → Nat) (a b : V) : Nat :=
  if T.parent b = some a then inflow b else 0

def relation (a b : V) : Bool := decide (T.parent b = some a)

/-- Amount withdrawn here plus all amounts sent to immediate children. -/
def required (promise inflow : V → Nat) (v : V) : Nat :=
  promise v + total T.sites (move T inflow v)

/-- Total of promises through the first n levels starting at v. Each child has just one
parent and is counted once in its parent's sum. -/
def through (promise : V → Nat) : Nat → V → Nat
  | 0 => fun _ => 0
  | n + 1 => required T promise (through promise n)

/-- Rank bounds the number of edges in a path below v. -/
def subtreeSum (promise : V → Nat) (v : V) : Nat :=
  through T promise (T.rank v + 1) v

private theorem required_congr {promise f g : V → Nat} {p : V}
    (agree : ∀ b, T.parent b = some p → f b = g b) :
    required T promise f p = required T promise g p := by
  apply congrArg (promise p + ·)
  apply total_congr_on
  intro b _
  unfold move
  split
  next h => exact agree b h
  next => rfl

private theorem through_eq {d : V → Nat} : ∀ n m v, T.rank v < n → T.rank v < m →
    through T d n v = through T d m v
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, m + 1, v, hn, hm =>
    required_congr T fun b h =>
      through_eq n m b (Nat.lt_of_lt_of_le (T.descends v b h) (Nat.le_of_lt_succ hn))
        (Nat.lt_of_lt_of_le (T.descends v b h) (Nat.le_of_lt_succ hm))

/-- Sending the sum below each child balances the withdrawal and outflow at every node. -/
theorem subtree_balances (d : V → Nat) (v : V) :
    required T d (subtreeSum T d) v = subtreeSum T d v :=
  required_congr T fun b h =>
    through_eq T _ _ b (Nat.lt_succ_self _) (T.descends v b h)

/-- Local balance forces the inflow at every vertex, including the root draw. -/
theorem inflow_eq_subtree {d f : V → Nat} (balance : ∀ v, required T d f v = f v) (v : V) :
    f v = subtreeSum T d v := by
  have exactAt : ∀ n b, T.rank b < n → through T d n b = f b := by
    intro n
    induction n with
    | zero => exact fun b h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro p hp
      exact (required_congr T fun b h => ih b
        (Nat.lt_of_lt_of_le (T.descends p b h) (Nat.le_of_lt_succ hp))).trans (balance p)
  exact (exactAt _ v (Nat.lt_succ_self _)).symm

private theorem received {f : V → Nat} {v p : V} (hp : T.parent v = some p) :
    total T.sites (fun a => move T f a v) = f v := by
  calc
    _ = total T.sites (Continuity.edge (some p) (f v)) := by
      apply total_congr_on
      intro a _
      unfold move
      rw [hp]
      change (if some p = some a then f v else 0) = (if a = p then f v else 0)
      by_cases h : a = p
      · subst a
        rw [if_pos rfl, if_pos rfl]
      · rw [if_neg (fun e => h (Option.some.inj e).symm), if_neg h]
    _ = _ := Continuity.total_edge T.distinct (T.listed p)

/-- With the root draw as the initial stock and withdrawals as the final stocks, the actual
directed edge amounts form a balancing transfer in Continuity's sense. -/
theorem balancing_of_local {d f : V → Nat} (balance : ∀ v, required T d f v = f v) :
    Continuity.Balancing (relation T) T.sites (Continuity.edge (some T.root) (f T.root)) d
      (move T f) := by
  refine ⟨?_, fun a b _ => ⟨T.listed a, T.listed b⟩, ?_⟩
  · intro a b pos
    by_cases h : T.parent b = some a
    · have forward : relation T a b = true := decide_eq_true h
      unfold Continuity.adj
      rw [forward]
      rfl
    · unfold move at pos
      rw [if_neg h] at pos
      exact absurd pos (Nat.lt_irrefl 0)
  · intro v _
    change required T d f v = _
    rw [balance v]
    by_cases hr : v = T.root
    · subst v
      have dry : total T.sites (fun a => move T f a T.root) = 0 := by
        apply total_eq_zero
        intro a _
        unfold move
        rw [T.root_free]
        exact if_neg (fun e => nomatch e)
      rw [dry, Nat.add_zero]
      exact (if_pos rfl).symm
    · obtain ⟨p, hp⟩ := T.attached v hr
      rw [received T hp]
      change f v = (if v = T.root then f T.root else 0) + f v
      rw [if_neg hr, Nat.zero_add]

/-- The delivery proof takes the whole tree as its closed family to show that the root draw
equals total withdrawals. The only other closed family on this connected tree is empty. -/
theorem conserved_of_local {d f : V → Nat} (balance : ∀ v, required T d f v = f v) :
    Continuity.ConservedOn (relation T) T.sites (Continuity.edge (some T.root) (f T.root)) d :=
  (Continuity.balancing_iff T.distinct).mp ⟨move T f, balancing_of_local T balance⟩

/-- The subtree at the root accounts for all listed withdrawals. -/
theorem root_sum_eq_total (d : V → Nat) : subtreeSum T d T.root = total T.sites d := by
  have allSites := conserved_of_local T (subtree_balances T d) (fun _ => true)
    (fun _ _ _ _ _ => rfl)
  have whole : total T.sites d =
      total T.sites (Continuity.edge (some T.root) (subtreeSum T d T.root)) := allSites
  exact (whole.trans (Continuity.total_edge T.distinct (T.listed T.root))).symm

/-- Cap is indexed by the child of the edge. The root coordinate of f is the amount drawn.
An additional inlet, when present, contributes locally at its vertex in the same units. -/
def Delivers (supply : Nat) (cap d extra f : V → Nat) : Prop :=
  f T.root ≤ supply ∧ (∀ p v, T.parent v = some p → f v ≤ cap v) ∧
    ∀ v, required T d f v = f v + extra v

/-- Delivery from the root alone exists exactly when supply covers total demand and each
edge can carry the sum of the withdrawals in its child's subtree. -/
theorem delivery_iff (supply : Nat) (cap d : V → Nat) :
    (∃ f, Delivers T supply cap d (fun _ => 0) f) ↔
      total T.sites d ≤ supply ∧ (∀ p v, T.parent v = some p → subtreeSum T d v ≤ cap v) := by
  constructor
  · intro ⟨f, source, capacity, balance⟩
    have forced := inflow_eq_subtree T (f := f) (d := d) balance
    exact ⟨(root_sum_eq_total T d ▸ forced T.root ▸ source), fun p v h =>
      forced v ▸ capacity p v h⟩
  · intro ⟨source, capacity⟩
    exact ⟨subtreeSum T d, (root_sum_eq_total T d).symm ▸ source, capacity, subtree_balances T d⟩


namespace Fork

inductive Site where
  | source | junction | leftFarm | rightFarm

instance : DecidableEq Site := by
  intro a b
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => nomatch h)

open Site

/-- A common inlet feeds a junction, which branches to two terminal farms. -/
def canal : Tree Site where
  sites := [source, junction, leftFarm, rightFarm]
  distinct := ⟨ListTests.contains_false_iff.mp rfl, ListTests.contains_false_iff.mp rfl,
    ListTests.contains_false_iff.mp rfl, ListTests.not_mem_nil, trivial⟩
  listed := by intro v; cases v <;> exact ListTests.contains_true_iff.mp rfl
  root := source
  parent
    | .source => none
    | .junction => some source
    | .leftFarm | .rightFarm => some junction
  root_free := rfl
  attached := by
    intro v h
    cases v with
    | source => exact absurd rfl h
    | junction => exact ⟨source, rfl⟩
    | leftFarm | rightFarm => exact ⟨junction, rfl⟩
  rank
    | .source => 2
    | .junction => 1
    | .leftFarm | .rightFarm => 0
  descends := by intro p v; cases p <;> cases v <;> decide

def terminalPromises : Site → Nat
  | .source | .junction => 0
  | .leftFarm | .rightFarm => 1

/-- Two farms each need one unit. A source of two covers both promises, but a common inlet
of capacity one cannot deliver them together. Reading §E.2 sets this one-period design case
beside the observed rotation on a shared lateral at Soprong (Ounvichit et al., 2008, pp. 150–52, 155–56). -/
theorem two_farms_exceed_inlet :
    total canal.sites terminalPromises = 2 ∧
      ¬ ∃ f, Delivers canal 2 (fun _ => 1) terminalPromises (fun _ => 0) f := by
  refine ⟨by decide, fun feasible => ?_⟩
  have inlet := ((delivery_iff canal _ _ _).mp feasible).2 source junction rfl
  exact absurd inlet (by decide)

/-- A farm at the junction takes one and passes two to the terminal farms. The common
inlet carries three, and each final edge carries one. A one-period design case inspired
by the Soprong lateral, Ounvichit et al. (2008), pp. 150–52, 155–56. -/
theorem three_farms_supplied :
    ∃ f, Delivers canal 3 (fun v => if v = junction then 3 else 1)
      (fun v => if v = source then 0 else 1) (fun _ => 0) f := by
  apply (delivery_iff canal _ _ _).mpr
  exact ⟨by decide, by intro p v; cases p <;> cases v <;> decide⟩

/-- A hypothetical second inlet supplies one unit at the junction. Both farms then receive
one while the common edge carries just one. Reading §E.2 proposes this change to the model.
The Soprong study reports rotation and some storage (Ounvichit et al., 2008, pp. 150–52, 155–56). -/
theorem second_inlet_supplies_shortfall :
    (∃ f, Delivers canal 2 (fun _ => 1) terminalPromises
      (fun v => if v = junction then 1 else 0) f) ∧
      canal.parent junction = some source ∧ 1 < subtreeSum canal terminalPromises junction := by
  refine ⟨⟨fun _ => 1, by decide, ?_, ?_⟩, rfl, by decide⟩
  · intro _ _ _
    exact Nat.le_refl 1
  · intro v
    cases v <;> decide

end Fork

end Becoming.DeliveryThroughBranches
