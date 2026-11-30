import Becoming.ConditionalWeights
import Becoming.SituationTraces

/-!
# A critical weight on the binary tree: three regimes of being joined to depth `n`

`Becoming.WebEnsembles` reads webs whose links are kept by independent steps: connection events
are positively correlated and their share rises with the kept share, for every finite web, and it
says what it leaves out: "a critical probability on a lattice". This module proves a critical
weight where it is in reach, on the binary tree, with natural weights and no division.

The setting. A configuration of depth `n` is a full binary tree of depth `n` whose links are each
kept or dropped (`Tree`), and `confs n` lists each such tree exactly once (`mem_confs`,
`full_of_mem`, `distinct_confs`); a kept link weighs `p`, a dropped one `q`, and a
configuration weighs the product over its links (`weight`). The root is joined to depth `n`
where some line of kept links runs from the root to a leaf (`joined`). `whole p q n` is the
weight of all configurations, `reached p q n` the weight of those joined, `cut p q n` of those not
joined (`reached_add_cut`). The share of being joined is `reached : whole`.

* **The recursion is a theorem about the ensemble** (target 1). The configurations of depth
  `n + 1` are pairs of branches, a branch being a link with the configuration below it. So the
  whole squares, `whole (n+1) = ((p+q)·whole n)²` (`whole_succ`), and **the two subtrees'
  failures multiply**: `cut (n+1) = (p·cut n + q·whole n)²` (`cut_succ`); both by proof term
  through `ConditionalWeights.mass_product` (independent parts multiply). Hence
  `reached (n+1) + (p·reached n)² = p·reached n · 2(p+q)·whole n` (`reached_succ`), the recursion
  `S' = pS(2(p+q)T − pS)` stated without subtraction.
* **Below: a first-moment count** (target 2). The weighted number of kept lines from the root to
  depth `n` is exactly `(2p)^n·whole n / (p+q)^n` (`moment_closed`, through `mass_product`), and
  being joined weighs at most it (`reached_le_moment`, through `ConditionalWeights.
  mass_le_of_entries`). So `reached n · (p+q)^n ≤ (2p)^n · whole n` for all `p`, `q`, `n`
  (`share_le_first_moment`): where `2p < p + q` the share falls geometrically. The matching lower
  bound is in `Becoming.TreeSubcritical`: for `p < q`, with `c + p = q`, the share at depth `n` is
  at least `(2q+p)c/(2q²)` times `(2p/(p+q))^n` (`subcritical_rate`).
* **Above: a floor** (target 3). Where `q < p`, written `c + q = p`,
  `c·(p+q)·whole n ≤ p²·reached n` at every depth (`share_floor`): the share never falls below
  `(p−q)(p+q)/p²`. **The two bounds squeeze the share to the floor** (the limit itself is not
  stated as a real number):
  `p²·reached n·(p+q)^n ≤ (c·(p+q)·(p+q)^n + (2q)^n·q²)·whole n` (`floor_limit`), so the share
  exceeds the floor by at most `(q/p)²·(2q/(p+q))^n`, which falls geometrically where `q < p`.
* **The share never rises**, for every `p`, `q`, `n`:
  `reached (n+1)·whole n ≤ reached n·whole (n+1)` (`share_nonrising`).
* **At and below the threshold: `1/n`** (target 4). For `p ≤ q`,
  `(n+4)·reached n ≤ 4·whole n` (`share_le_four_over`; in the proof, the reciprocal of the share
  grows by at least `1/4` a level); for `q ≤ p`, `3·whole n ≤ (n+3)·reached n` (`threshold_floor`;
  in the proof, the reciprocal grows by at most `1/3`), with `3` the best constant of that shape
  (`Witness.three_sharp`). So at the threshold the share is between `3/(n+3)` and `4/(n+4)`
  (`at_threshold`).
* **The regimes are exclusive** (target 5). For `p ≤ q` and `0 < p + q`, every positive floor
  `a : b` fails at depth `4b` (`share_falls`). So a positive floor holds at every depth exactly
  when `q < p` (`floor_iff`).
* **Reading, marked as one** (target 7). Read as a lineage in which each member has two possible
  continuers, each kept with share `p/(p+q)`, the mean number of continuers is `2p/(p+q)`, and
  `p + q < 2p` exactly when `q < p`. So, read so, the lineage persists with a positive share at
  every depth exactly when its mean number of continuers exceeds one
  (`persists_iff_mean_above_one`): the counting form of the criterion for a binary branching
  lineage. That an actual lineage meets the premises (independent continuers, one weight for
  all) is not claimed. Row WD's `RuinAndTime.allIn` is the neighbour with one continuer: the
  all-win courses weigh `p^n` of `(p+q)^n`, a share that falls for every `q > 0`; it is cited, not
  called.

Joins attempted (target 6). The failures of the two subtrees multiply by proof term through
`ConditionalWeights.mass_product`, and in the form of Harris's inequality
(`mass A · mass B ≤ mass (A ∧ B) · whole`) the events "the left branch fails" and "the right
branch fails" meet it with equality (`subtree_failures_independent`). That this is the equality
case of `Correlation.harris` is a recognition at a remove: that law is for rising events on
`Typicality.courses`, these two are falling events on disjoint coordinates of a listing of trees,
and it is not called. Target 2 is a first-moment count by proof term through
`ConditionalWeights.mass_le_of_entries` and `mass_product`; `Flow.count_le` and
`VotedElimination.survivors_first_moment` are its stock neighbours, not called. The coding into the kept-links web of `WebEnsembles` is proved in
`Becoming.TreeWeb`. Each course of the prescribed length occurs once (`code_count_once`).
On a full depth-`n` configuration the joined test equals root reach from the leaves at step
`n` (`joined_root`). With common natural weights on kept and dropped links, coding preserves
every course event's mass (`code_mass`). The joined share is nondecreasing at fixed depth
when `p * q' ≤ p' * q` (`reached_share_mono`, through `WebEnsembles.kept_share_mono`).
Under common natural link weights the all-kept path events from the root to any two vertices
are positively correlated, as are their complements (`keptPaths_correlate`, through
`WebEnsembles.ensemble_correlate`).

Tests: `whole`, `reached`, `cut` and the first moment at depths 0 to 2 for `(p, q)` equal to
`(1, 1)`, `(2, 1)` and `(1, 2)` by `decide` on the ensemble, and at depth 3 through the recursion
(`Witness`).

Not here: lattices (Kesten's `1/2` on the square lattice), the giant component of a random graph,
the limit of the share as a real number, and the extinction probability of a branching process as
the least fixed point of its generating function. Every statement is a finite statement for each
`n`, in natural numbers.
-/

namespace Becoming
namespace TreeThreshold

open ConditionalWeights

/-! ## The ensemble -/

/-- A full binary tree whose links are each kept (`true`) or dropped (`false`): a leaf, or a node
with a link and a subtree on each side. -/
inductive Tree : Type
  | leaf : Tree
  | node : Bool → Tree → Bool → Tree → Tree

/-- A kept link weighs `p`, a dropped one `q`. -/
def linkWeight (p q : Nat) : Bool → Nat
  | true => p
  | false => q

/-- The weight of a configuration: the product of the weights of its links. -/
def weight (p q : Nat) : Tree → Nat
  | .leaf => 1
  | .node a l b r => (linkWeight p q a * weight p q l) * (linkWeight p q b * weight p q r)

/-- The root is joined to the leaves by a line of kept links. -/
def joined : Tree → Bool
  | .leaf => true
  | .node a l b r => (a && joined l) || (b && joined r)

/-- A branch: a link and the configuration below it. Its weight. -/
def branchWeight (p q : Nat) (x : Bool × Tree) : Nat := linkWeight p q x.1 * weight p q x.2

/-- A branch joins where its link is kept and its configuration is joined. -/
def branchJoined (x : Bool × Tree) : Bool := x.1 && joined x.2

/-- The branches over listed configurations: each configuration under a kept and a dropped link. -/
def branches (l : List Tree) : List (Bool × Tree) := openSteps [true, false] l

/-- Two branches make a configuration one level deeper. -/
def graft (x : (Bool × Tree) × (Bool × Tree)) : Tree := .node x.1.1 x.1.2 x.2.1 x.2.2

/-- The configurations of depth `n`: the leaf, then every pair of branches over the configurations
of depth `n - 1`. It lists each tree of depth `n` exactly once: `mem_confs`, `full_of_mem` and
`distinct_confs`. -/
def confs : Nat → List Tree
  | 0 => [.leaf]
  | n + 1 => (openSteps (branches (confs n)) (branches (confs n))).map graft

/-- The weight of all configurations of depth `n` (`T n`). -/
def whole (p q n : Nat) : Nat := mass (confs n) (weight p q) (fun _ => true)

/-- The weight of the configurations of depth `n` in which the root is joined to depth `n`
(`S n`). -/
def reached (p q n : Nat) : Nat := mass (confs n) (weight p q) joined

/-- The weight of the configurations of depth `n` in which it is not. -/
def cut (p q n : Nat) : Nat := mass (confs n) (weight p q) (fun t => !joined t)

theorem whole_zero (p q : Nat) : whole p q 0 = 1 := rfl

theorem reached_zero (p q : Nat) : reached p q 0 = 1 := rfl

/-! ## Each tree of depth `n` once -/

/-- A tree of depth exactly `n`: a leaf at depth `0`, a node over two trees of depth `n` at depth
`n + 1`. -/
def Full : Nat → Tree → Prop
  | 0, .leaf => True
  | 0, .node _ _ _ _ => False
  | _ + 1, .leaf => False
  | n + 1, .node _ l _ r => Full n l ∧ Full n r

theorem mem_branches (a : Bool) {t : Tree} {l : List Tree} (h : t ∈ l) : (a, t) ∈ branches l :=
  mem_openSteps (ListTests.mem_bools a) h

/-- **Every tree of depth `n` is listed.** -/
theorem mem_confs : ∀ (n : Nat) (t : Tree), Full n t → t ∈ confs n
  | 0, .leaf, _ => .head _
  | 0, .node _ _ _ _, h => False.elim h
  | _ + 1, .leaf, h => False.elim h
  | n + 1, .node a l b r, ⟨hl, hr⟩ =>
    ListTests.mem_map_of (f := graft)
      (mem_openSteps (mem_branches a (mem_confs n l hl)) (mem_branches b (mem_confs n r hr)))

/-- **Only trees of depth `n` are listed.** -/
theorem full_of_mem : ∀ (n : Nat) (t : Tree), t ∈ confs n → Full n t
  | 0, _, .head _ => trivial
  | 0, _, .tail _ h => nomatch h
  | n + 1, _, h => match preimage_of_mem_map h with
    | ⟨x, mx, hx⟩ => by
      subst hx
      exact ⟨full_of_mem n x.1.2 (FinerTraces.of_mem_openSteps (FinerTraces.of_mem_openSteps mx).1).2,
        full_of_mem n x.2.2 (FinerTraces.of_mem_openSteps (FinerTraces.of_mem_openSteps mx).2).2⟩

theorem graft_inj : ∀ {x y : (Bool × Tree) × (Bool × Tree)}, graft x = graft y → x = y
  | ((_, _), (_, _)), ((_, _), (_, _)), h => by
    injection h with h1 h2 h3 h4
    subst h1 h2 h3 h4
    rfl

theorem distinct_bools : Distinct [true, false] :=
  ⟨fun m => (match m with | .tail _ h => nomatch h), (fun m => nomatch m), trivial⟩

theorem distinct_branches {l : List Tree} (h : Distinct l) : Distinct (branches l) :=
  SituationTraces.distinct_openSteps distinct_bools h

/-- **No tree is listed twice** (`SituationTraces.distinct_openSteps`, `distinct_map_on`). With
`mem_confs` and `full_of_mem`, `confs n` lists each tree of depth `n` exactly once. -/
theorem distinct_confs : ∀ n, Distinct (confs n)
  | 0 => ⟨(fun m => nomatch m), trivial⟩
  | n + 1 => distinct_map_on (fun _ _ _ _ same => graft_inj same)
      (SituationTraces.distinct_openSteps (distinct_branches (distinct_confs n))
        (distinct_branches (distinct_confs n)))

/-- Joined and not joined make the whole (`ConditionalWeights.mass_split`). -/
theorem reached_add_cut (p q n : Nat) : reached p q n + cut p q n = whole p q n :=
  (mass_split joined (weight p q) (fun _ => true) (confs n)).symm

/-! ## Masses over branches and pairs -/

theorem mul_congr {a b c d : Nat} (h₁ : a = b) (h₂ : c = d) : a * c = b * d :=
  (congrArg (· * c) h₁).trans (congrArg (b * ·) h₂)

/-- Masses with every entry counted and equal weights agree. -/
theorem mass_congr_true {Ω : Type} {w w' : Ω → Nat} (same : ∀ x, w x = w' x) :
    ∀ l : List Ω, mass l w (fun _ => true) = mass l w' (fun _ => true)
  | [] => rfl
  | x :: l => Naturals.add_congr (same x) (mass_congr_true same l)

/-- With every entry counted, the mass of a sum of weights is the sum of the masses. -/
theorem mass_plus {Ω : Type} (f g : Ω → Nat) :
    ∀ l : List Ω, mass l (fun x => f x + g x) (fun _ => true) =
      mass l f (fun _ => true) + mass l g (fun _ => true)
  | [] => rfl
  | x :: l => (congrArg (f x + g x + ·) (mass_plus f g l)).trans (Nat.add_add_add_comm _ _ _ _)

/-- Weights that are all zero weigh nothing. -/
theorem mass_zero_true {Ω : Type} : ∀ l : List Ω, mass l (fun _ => 0) (fun _ => true) = 0
  | [] => rfl
  | _ :: l => (Nat.zero_add _).trans (mass_zero_true l)

/-- The mass over branches: the kept branches and the dropped ones. -/
theorem mass_branches_any (v : Bool × Tree → Nat) (e : Bool × Tree → Bool) (l : List Tree) :
    mass (branches l) v e =
      mass l (fun t => v (true, t)) (fun t => e (true, t)) +
        mass l (fun t => v (false, t)) (fun t => e (false, t)) :=
  (mass_append v e (l.map fun t => (true, t)) (l.map (fun t => (false, t)) ++ [])).trans
    (Naturals.add_congr (mass_map (fun t => (true, t)) v e l)
      ((mass_append v e (l.map fun t => (false, t)) []).trans
        ((Nat.add_zero _).trans (mass_map (fun t => (false, t)) v e l))))

/-- The mass over branches under the branch weight: `p` times the kept part, `q` times the dropped
part. -/
theorem mass_branches (p q : Nat) (e : Bool × Tree → Bool) (l : List Tree) :
    mass (branches l) (branchWeight p q) e =
      p * mass l (weight p q) (fun t => e (true, t)) +
        q * mass l (weight p q) (fun t => e (false, t)) :=
  (mass_branches_any (branchWeight p q) e l).trans
    (Naturals.add_congr (mass_mul_left p (weight p q) _ l) (mass_mul_left q (weight p q) _ l))

/-- All branches over depth `n` weigh `(p + q)` times the whole. -/
theorem branch_whole (p q n : Nat) :
    mass (branches (confs n)) (branchWeight p q) (fun _ => true) = (p + q) * whole p q n :=
  (mass_branches p q (fun _ => true) (confs n)).trans (Becoming.add_mul_split p q _).symm

/-- The branches that do not join: kept over a cut configuration, or dropped. -/
theorem branch_cut (p q n : Nat) :
    mass (branches (confs n)) (branchWeight p q) (fun x => !branchJoined x) =
      p * cut p q n + q * whole p q n :=
  mass_branches p q _ (confs n)

/-- The mass over depth `n + 1` is the mass over pairs of branches, each pair weighing the product
of its branches' weights. -/
theorem mass_succ (p q n : Nat) (e : Tree → Bool) :
    mass (confs (n + 1)) (weight p q) e =
      mass (openSteps (branches (confs n)) (branches (confs n)))
        (fun x => branchWeight p q x.1 * branchWeight p q x.2) (fun x => e (graft x)) :=
  mass_map graft (weight p q) e _

theorem not_or_and : ∀ a b : Bool, (!(a || b)) = (!a && !b)
  | true, _ => rfl
  | false, _ => rfl

/-! ## The recursion (target 1) -/

/-- **The whole squares.** `whole (n+1) = ((p+q)·whole n)²`, through
`ConditionalWeights.mass_product`. -/
theorem whole_succ (p q n : Nat) :
    whole p q (n + 1) = ((p + q) * whole p q n) * ((p + q) * whole p q n) :=
  (mass_succ p q n (fun _ => true)).trans
    ((mass_product (branchWeight p q) (branchWeight p q) (fun _ => true) (fun _ => true)
        (branches (confs n)) (branches (confs n))).trans
      (mul_congr (branch_whole p q n) (branch_whole p q n)))

/-- **The two subtrees' failures multiply.** The root is cut from depth `n + 1` exactly where
both branches fail, and the branches are independent parts: `cut (n+1) = (p·cut n + q·whole n)²`,
by proof term through `ConditionalWeights.mass_product`. -/
theorem cut_succ (p q n : Nat) :
    cut p q (n + 1) = (p * cut p q n + q * whole p q n) * (p * cut p q n + q * whole p q n) :=
  (mass_succ p q n (fun t => !joined t)).trans
    ((mass_congr (w := fun x : (Bool × Tree) × (Bool × Tree) =>
          branchWeight p q x.1 * branchWeight p q x.2)
        (e := fun x => !(branchJoined x.1 || branchJoined x.2))
        (w' := fun x => branchWeight p q x.1 * branchWeight p q x.2)
        (e' := fun x => !branchJoined x.1 && !branchJoined x.2)
        (fun x => congrArg
          (fun z : Bool => if z = true then branchWeight p q x.1 * branchWeight p q x.2 else 0)
          (not_or_and (branchJoined x.1) (branchJoined x.2))) _).trans
      ((mass_product (branchWeight p q) (branchWeight p q) (fun x => !branchJoined x)
          (fun x => !branchJoined x) (branches (confs n)) (branches (confs n))).trans
        (mul_congr (branch_cut p q n) (branch_cut p q n))))

/-- The left branch fails: its link is dropped or the configuration below it is not joined. -/
def leftFails : Tree → Bool
  | .leaf => false
  | .node a l _ _ => !(a && joined l)

/-- The right branch fails. -/
def rightFails : Tree → Bool
  | .leaf => false
  | .node _ _ b r => !(b && joined r)

theorem left_fails_mass (p q n : Nat) :
    mass (confs (n + 1)) (weight p q) leftFails =
      (p * cut p q n + q * whole p q n) * ((p + q) * whole p q n) :=
  (mass_succ p q n leftFails).trans
    ((mass_first (branchWeight p q) (branchWeight p q) (fun x => !branchJoined x)
        (branches (confs n)) (branches (confs n))).trans
      (mul_congr (branch_cut p q n) (branch_whole p q n)))

theorem right_fails_mass (p q n : Nat) :
    mass (confs (n + 1)) (weight p q) rightFails =
      ((p + q) * whole p q n) * (p * cut p q n + q * whole p q n) :=
  (mass_succ p q n rightFails).trans
    ((mass_product (branchWeight p q) (branchWeight p q) (fun _ => true)
        (fun x => !branchJoined x) (branches (confs n)) (branches (confs n))).trans
      (mul_congr (branch_whole p q n) (branch_cut p q n)))

theorem both_fail_mass (p q n : Nat) :
    mass (confs (n + 1)) (weight p q) (fun t => leftFails t && rightFails t) =
      (p * cut p q n + q * whole p q n) * (p * cut p q n + q * whole p q n) :=
  (mass_succ p q n (fun t => leftFails t && rightFails t)).trans
    ((mass_product (branchWeight p q) (branchWeight p q) (fun x => !branchJoined x)
        (fun x => !branchJoined x) (branches (confs n)) (branches (confs n))).trans
      (mul_congr (branch_cut p q n) (branch_cut p q n)))

/-- **The subtrees' failures meet Harris's inequality with equality.** On depth `n + 1`,
`mass (left fails ∧ right fails) · whole = mass (left fails) · mass (right fails)`, by proof term
through `ConditionalWeights.mass_product` and `mass_first`. It has the form of
`Correlation.harris` (`mass A · mass B ≤ mass (A ∧ B) · whole`) with equality. That law is for
rising events on `Typicality.courses`; these two events are falling (failures), on disjoint
coordinates, on a listing of trees. So reading this as Harris's equality case is a recognition at
that remove; `Correlation.harris` is not called. -/
theorem subtree_failures_independent (p q n : Nat) :
    mass (confs (n + 1)) (weight p q) (fun t => leftFails t && rightFails t) * whole p q (n + 1) =
      mass (confs (n + 1)) (weight p q) leftFails * mass (confs (n + 1)) (weight p q) rightFails := by
  rw [both_fail_mass, whole_succ, left_fails_mass, right_fails_mass,
    Nat.mul_comm ((p + q) * whole p q n) (p * cut p q n + q * whole p q n)]
  exact Naturals.mul_mul_mul_comm _ _ _ _

/-- A difference of squares without subtraction: where `Y + D = X`,
`(X + D)·Y + D·D = X·X`. -/
theorem sq_gap {X Y D : Nat} (h : Y + D = X) : (X + D) * Y + D * D = X * X := by
  subst h
  rw [Becoming.add_mul_split (Y + D) D Y, Nat.mul_add (Y + D) Y D, Becoming.add_mul_split Y D D,
    Nat.mul_comm D Y, Nat.add_assoc ((Y + D) * Y) (Y * D) (D * D)]

/-- A branch's whole weight is what joins below a kept link with what fails. -/
theorem branch_split (p q n : Nat) :
    (p + q) * whole p q n = p * reached p q n + (p * cut p q n + q * whole p q n) :=
  calc (p + q) * whole p q n = p * whole p q n + q * whole p q n := Becoming.add_mul_split p q _
    _ = p * (reached p q n + cut p q n) + q * whole p q n := by rw [reached_add_cut]
    _ = p * reached p q n + p * cut p q n + q * whole p q n := by
        rw [Nat.mul_add p (reached p q n) (cut p q n)]
    _ = p * reached p q n + (p * cut p q n + q * whole p q n) := Nat.add_assoc _ _ _

/-- **What is joined at depth `n + 1`**, with `A = (p+q)·whole n` the weight of a branch,
`B = p·reached n` of a joining branch and `H = p·cut n + q·whole n` of a failing one:
`reached (n+1) = (A + H)·B`, that is `A² − H²`. -/
theorem reached_succ_eq (p q n : Nat) :
    reached p q (n + 1) =
      ((p + q) * whole p q n + (p * cut p q n + q * whole p q n)) * (p * reached p q n) := by
  have sum := reached_add_cut p q (n + 1)
  rw [cut_succ p q n, whole_succ p q n] at sum
  exact Becoming.add_right_cancel _ (sum.trans (sq_gap (branch_split p q n).symm).symm)

theorem succ_form {A B H R : Nat} (hA : A = B + H) (hR : R = (A + H) * B) :
    R + B * B = B * (2 * A) := by
  have hY : A + H + B = A + A := by rw [Nat.add_assoc, Nat.add_comm H B, ← hA]
  calc R + B * B = (A + H) * B + B * B := by rw [hR]
    _ = (A + H + B) * B := (Becoming.add_mul_split (A + H) B B).symm
    _ = (A + A) * B := by rw [hY]
    _ = B * (2 * A) := by rw [Nat.two_mul, Nat.mul_comm (A + A) B]

/-- **Target 1, the recursion of what is joined, without subtraction**:
`reached (n+1) + (p·reached n)² = p·reached n · 2·(p+q)·whole n`, that is
`S' = pS·(2(p+q)T − pS)`. A theorem about the ensemble, through `reached_succ_eq`. -/
theorem reached_succ (p q n : Nat) :
    reached p q (n + 1) + p * reached p q n * (p * reached p q n) =
      p * reached p q n * (2 * ((p + q) * whole p q n)) :=
  succ_form (branch_split p q n) (reached_succ_eq p q n)

/-! ## Below: the first-moment count (target 2) -/

/-- The number of lines of kept links from the root to the leaves. -/
def lines : Tree → Nat
  | .leaf => 1
  | .node a l b r => (bif a then lines l else 0) + (bif b then lines r else 0)

/-- The lines through a branch. -/
def branchLines (x : Bool × Tree) : Nat := bif x.1 then lines x.2 else 0

/-- The first moment: the configurations of depth `n` weighted by their number of kept lines. -/
def moment (p q n : Nat) : Nat := mass (confs n) (fun t => weight p q t * lines t) (fun _ => true)

theorem moment_zero (p q : Nat) : moment p q 0 = 1 := rfl

/-- A joined configuration has a kept line. -/
theorem lines_pos : ∀ t : Tree, joined t = true → 0 < lines t
  | .leaf, _ => Nat.succ_pos 0
  | .node a l b r, h =>
    match ListTests.or_cases h with
    | .inl left => by
      have ha : a = true := (bool_of_and_true left).1
      subst ha
      exact Nat.lt_of_lt_of_le (lines_pos l (bool_of_and_true left).2) (Nat.le_add_right _ _)
    | .inr right => by
      have hb : b = true := (bool_of_and_true right).1
      subst hb
      exact Nat.lt_of_lt_of_le (lines_pos r (bool_of_and_true right).2) (Nat.le_add_left _ _)

theorem entry_le (p q : Nat) (t : Tree) :
    (if joined t = true then weight p q t else 0) ≤ weight p q t * lines t := by
  cases h : joined t with
  | false => exact Nat.zero_le _
  | true =>
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one (weight p q t)).symm)
      (Nat.mul_le_mul_left (weight p q t) (lines_pos t h))

/-- **Being joined weighs at most the first moment**, entry by entry
(`ConditionalWeights.mass_le_of_entries`). Stock neighbours: `Flow.count_le` (the number of
positive members is at most their total) and `VotedElimination.survivors_first_moment` (the first
moment of surviving rules over independent records). This weighted form is a call of neither. -/
theorem reached_le_moment (p q n : Nat) : reached p q n ≤ moment p q n :=
  mass_le_of_entries (w := weight p q) (e := joined)
    (w' := fun t => weight p q t * lines t) (e' := fun _ => true) (fun t => entry_le p q t)
    (confs n)

/-- The branches weighted by their lines weigh `p` times the first moment below. -/
theorem branch_moment (p q n : Nat) :
    mass (branches (confs n)) (fun x => branchWeight p q x * branchLines x) (fun _ => true) =
      p * moment p q n :=
  (mass_branches_any _ (fun _ => true) (confs n)).trans
    ((Naturals.add_congr
      ((mass_congr_true (w' := fun t => p * (weight p q t * lines t))
          (fun t => Becoming.mul_assoc_nat p (weight p q t) (lines t)) (confs n)).trans
        (mass_mul_left p (fun t => weight p q t * lines t) (fun _ => true) (confs n)))
      (mass_zero_true (confs n))).trans (Nat.add_zero _))

theorem spread_lines (a b c d : Nat) : a * b * (c + d) = a * c * b + a * (b * d) := by
  rw [Nat.mul_add, Naturals.mul_right_comm a b c, Becoming.mul_assoc_nat a b d]

/-- The first moment one level deeper: a line runs through the left branch or the right one,
and the branches are independent parts (`ConditionalWeights.mass_product`, twice). -/
theorem moment_succ (p q n : Nat) :
    moment p q (n + 1) =
      p * moment p q n * ((p + q) * whole p q n) + (p + q) * whole p q n * (p * moment p q n) :=
  (mass_map graft (fun t => weight p q t * lines t) (fun _ => true)
      (openSteps (branches (confs n)) (branches (confs n)))).trans
    ((mass_congr_true
        (fun x : (Bool × Tree) × (Bool × Tree) => spread_lines (branchWeight p q x.1)
          (branchWeight p q x.2) (branchLines x.1) (branchLines x.2))
        (openSteps (branches (confs n)) (branches (confs n)))).trans
      ((mass_plus
          (fun x : (Bool × Tree) × (Bool × Tree) =>
            branchWeight p q x.1 * branchLines x.1 * branchWeight p q x.2)
          (fun x => branchWeight p q x.1 * (branchWeight p q x.2 * branchLines x.2))
          (openSteps (branches (confs n)) (branches (confs n)))).trans
        (Naturals.add_congr
          ((mass_product (fun y => branchWeight p q y * branchLines y) (branchWeight p q)
              (fun _ => true) (fun _ => true) (branches (confs n)) (branches (confs n))).trans
            (mul_congr (branch_moment p q n) (branch_whole p q n)))
          ((mass_product (branchWeight p q) (fun y => branchWeight p q y * branchLines y)
              (fun _ => true) (fun _ => true) (branches (confs n)) (branches (confs n))).trans
            (mul_congr (branch_whole p q n) (branch_moment p q n))))))

theorem twice_form (p M A : Nat) : p * M * A + A * (p * M) = 2 * p * M * A := by
  rw [Nat.mul_comm A (p * M), ← Nat.two_mul (p * M * A), ← Becoming.mul_assoc_nat 2 (p * M) A,
    ← Becoming.mul_assoc_nat 2 p M]

theorem moment_step {c M A G s K W : Nat} (ih : M * G = K * W) (hA : A = s * W) :
    c * M * A * (G * s) = K * c * (A * A) :=
  calc c * M * A * (G * s) = c * M * G * (A * s) := Naturals.mul_mul_mul_comm (c * M) A G s
    _ = c * (M * G) * (A * s) := by rw [Becoming.mul_assoc_nat c M G]
    _ = c * (K * W) * (A * s) := by rw [ih]
    _ = K * (c * W) * (A * s) := by rw [Becoming.mul_turn c K W]
    _ = K * (c * W * (A * s)) := Becoming.mul_assoc_nat _ _ _
    _ = K * (c * A * (W * s)) := by rw [Naturals.mul_mul_mul_comm c W A s]
    _ = K * (c * (A * (s * W))) := by rw [Becoming.mul_assoc_nat c A (W * s), Nat.mul_comm W s]
    _ = K * c * (A * (s * W)) := (Becoming.mul_assoc_nat _ _ _).symm
    _ = K * c * (A * A) := by rw [← hA]

/-- **The first moment, exactly**: the weighted number of kept lines to depth `n`, times
`(p+q)^n`, is `(2p)^n` times the whole. -/
theorem moment_closed (p q : Nat) : ∀ n, moment p q n * (p + q) ^ n = (2 * p) ^ n * whole p q n
  | 0 => by rw [moment_zero, whole_zero, Nat.pow_zero, Nat.pow_zero]
  | n + 1 => by
    rw [moment_succ, whole_succ p q n, Nat.pow_succ, Nat.pow_succ,
      twice_form p (moment p q n) ((p + q) * whole p q n)]
    exact moment_step (moment_closed p q n) rfl

/-- **Target 2: below.** For all `p`, `q`, `n`, `reached n · (p+q)^n ≤ (2p)^n · whole n`: the
share of being joined is at most `(2p/(p+q))^n`, a first-moment count (`reached_le_moment`,
`moment_closed`). Where `2p < p + q` it falls geometrically. -/
theorem share_le_first_moment (p q n : Nat) :
    reached p q n * (p + q) ^ n ≤ (2 * p) ^ n * whole p q n :=
  Nat.le_trans (Nat.mul_le_mul_right _ (reached_le_moment p q n)) (Nat.le_of_eq (moment_closed p q n))

/-! ## Above: a floor (target 3) -/

/-- Where `v ≤ u` and `v + a = u + b`, `v·(v + 2a) ≤ u·(u + 2b)`: `x ↦ x(2K − x)` rises up to
`K`. -/
theorem grow {v u a b : Nat} (le : v ≤ u) (same : v + a = u + b) :
    v * (v + a + a) ≤ u * (u + b + b) := by
  obtain ⟨d, hu⟩ := Becoming.le_dest le
  subst hu
  have ha : a = d + b := Naturals.add_left_cancel (same.trans (Nat.add_assoc v d b))
  subst ha
  have e : v + (d + b) + (d + b) = v + d + b + b + d := by
    rw [← Nat.add_assoc v d b, ← Nat.add_assoc (v + d + b) d b, Nat.add_right_comm (v + d + b) d b]
  rw [e, Nat.mul_add v (v + d + b + b) d, Becoming.add_mul_split v d (v + d + b + b)]
  exact Nat.add_le_add_left (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm v d))
    (Nat.mul_le_mul_left d (Nat.le_trans (Nat.le_add_right v d)
      (Nat.le_trans (Nat.le_add_right (v + d) b) (Nat.le_add_right (v + d + b) b))))) _

theorem above_core {A B H c q p : Nat} (hA : A = B + H) (gap : c + q = p) (hv : c * A ≤ p * B) :
    c * (p + q) * (A * A) ≤ p * p * ((A + H) * B) := by
  have L : c * (p + q) * (A * A) = c * A * (c * A + q * A + q * A) := by
    rw [← gap, Naturals.mul_mul_mul_comm c (c + q + q) A A, Becoming.add_mul_split (c + q) q A,
      Becoming.add_mul_split c q A]
  have R : p * p * ((A + H) * B) = p * B * (p * B + p * H + p * H) := by
    rw [hA, Naturals.mul_mul_mul_comm p p (B + H + H) B, Nat.mul_comm (p * (B + H + H)) (p * B),
      Nat.mul_add p (B + H) H, Nat.mul_add p B H]
  have K : c * A + q * A = p * B + p * H := by
    rw [← Becoming.add_mul_split c q A, gap, hA, Nat.mul_add p B H]
  rw [L, R]
  exact grow hv K

theorem base_floor {p q c : Nat} (gap : c + q = p) : c * (p + q) ≤ p * p :=
  calc c * (p + q) = c * p + c * q := Nat.mul_add c p q
    _ ≤ c * p + q * p := Nat.add_le_add_left (Nat.le_trans
        (Nat.mul_le_mul_right q (gap ▸ Nat.le_add_right c q)) (Nat.le_of_eq (Nat.mul_comm p q))) _
    _ = (c + q) * p := (Becoming.add_mul_split c q p).symm
    _ = p * p := by rw [gap]

/-- **Target 3: above.** Where `q < p`, written `c + q = p` (so `c = p − q`),
`c·(p+q)·whole n ≤ p²·reached n` at every depth: the share of being joined never falls below
`(p−q)(p+q)/p²`. It is also the limit: `floor_limit` bounds the share from above by the floor
plus a term falling like `(2q/(p+q))^n`. -/
theorem share_floor {p q c : Nat} (gap : c + q = p) :
    ∀ n, c * (p + q) * whole p q n ≤ p * p * reached p q n
  | 0 => by
    rw [whole_zero, reached_zero, Nat.mul_one, Nat.mul_one]
    exact base_floor gap
  | n + 1 => by
    have hv : c * ((p + q) * whole p q n) ≤ p * (p * reached p q n) :=
      calc c * ((p + q) * whole p q n) = c * (p + q) * whole p q n :=
            (Becoming.mul_assoc_nat _ _ _).symm
        _ ≤ p * p * reached p q n := share_floor gap n
        _ = p * (p * reached p q n) := Becoming.mul_assoc_nat _ _ _
    rw [whole_succ, reached_succ_eq]
    exact above_core (branch_split p q n) gap hv

/-! ## At and below the threshold (target 4) -/

theorem four_sq (A : Nat) : (A + A) * (A + A) = 4 * (A * A) := by
  rw [← Nat.two_mul A]
  exact Naturals.mul_mul_mul_comm 2 A 2 A

theorem four_mul (X : Nat) : 4 * X = 2 * (X + X) :=
  (Becoming.add_mul_split 2 2 X).trans (Nat.mul_add 2 X X).symm

theorem succ_mul' (k X : Nat) : (k + 1) * X = k * X + X :=
  (Becoming.add_mul_split k 1 X).trans (congrArg (k * X + ·) (Nat.one_mul X))

theorem upper_core {A B H m : Nat} (hA : A = B + H) (hyp : m * B ≤ A + A) :
    (m + 1) * ((A + H) * B) ≤ 4 * (A * A) := by
  have hY : A + H + B = A + A := by rw [Nat.add_assoc, Nat.add_comm H B, ← hA]
  calc (m + 1) * ((A + H) * B) = (A + H) * ((m + 1) * B) := Becoming.mul_turn _ _ _
    _ ≤ (A + H) * (A + A + B) := Nat.mul_le_mul_left _
        (Nat.le_trans (Nat.le_of_eq (succ_mul' m B)) (Nat.add_le_add_right hyp B))
    _ = (A + A + B) * (A + H) := Nat.mul_comm _ _
    _ ≤ (A + A + B) * (A + H) + B * B := Nat.le_add_right _ _
    _ = (A + A) * (A + A) := sq_gap hY
    _ = 4 * (A * A) := four_sq A

theorem upper_hyp {p q R W m : Nat} (le : p ≤ q) (ih : m * R ≤ 4 * W) :
    m * (p * R) ≤ (p + q) * W + (p + q) * W :=
  Nat.le_of_mul_le_mul_left
    (calc 2 * (m * (p * R)) = 2 * p * (m * R) := by
            rw [Becoming.mul_turn m p R, ← Becoming.mul_assoc_nat 2 p (m * R)]
      _ ≤ (p + q) * (m * R) := Nat.mul_le_mul_right _
          (Nat.le_trans (Nat.le_of_eq (Nat.two_mul p)) (Nat.add_le_add_left le p))
      _ ≤ (p + q) * (4 * W) := Nat.mul_le_mul_left _ ih
      _ = 4 * ((p + q) * W) := Becoming.mul_turn _ _ _
      _ = 2 * ((p + q) * W + (p + q) * W) := four_mul _)
    (Nat.succ_pos 1)

/-- **Target 4, upper side, for every `p ≤ q`.** `(n+4)·reached n ≤ 4·whole n`: the share of
being joined is at most `4/(n+4)`. At `p = q` this is the upper half of the `1/n` law. -/
theorem share_le_four_over {p q : Nat} (le : p ≤ q) :
    ∀ n, (n + 4) * reached p q n ≤ 4 * whole p q n
  | 0 => Nat.le_refl _
  | n + 1 => by
    have hB := upper_hyp (R := reached p q n) (W := whole p q n) le (share_le_four_over le n)
    rw [whole_succ, reached_succ_eq]
    exact upper_core (branch_split p q n) hB

theorem three_mul (A : Nat) : 3 * A = A + A + A :=
  (succ_mul' 2 A).trans (congrArg (· + A) (Nat.two_mul A))

theorem four_sum (A : Nat) : A + A + A + A = 4 * A :=
  ((succ_mul' 3 A).trans (congrArg (· + A) (three_mul A))).symm

/-- `x ↦ x·(Z + (A − x))` rises: where `σ + e = A`, `Z·(Z + A) ≤ (Z + σ)·(Z + e)`. -/
theorem key3 {Z σ e A : Nat} (h : σ + e = A) : Z * (Z + A) ≤ (Z + σ) * (Z + e) :=
  calc Z * (Z + A) = Z * Z + Z * A := Nat.mul_add Z Z A
    _ = Z * Z + Z * (σ + e) := by rw [h]
    _ = Z * Z + Z * e + Z * σ := by
        rw [Nat.mul_add Z σ e, Nat.add_comm (Z * σ) (Z * e), Nat.add_assoc]
    _ = Z * (Z + e) + σ * Z := by rw [Nat.mul_add Z Z e, Nat.mul_comm Z σ]
    _ ≤ Z * (Z + e) + σ * (Z + e) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left σ (Nat.le_add_right Z e)) _
    _ = (Z + σ) * (Z + e) := (Becoming.add_mul_split Z σ (Z + e)).symm

theorem four_form (B H : Nat) :
    (B + B) * (B + B + (H + H) + (H + H)) = 4 * (B * (B + H + H)) := by
  rw [Nat.add_add_add_comm B B H H, Nat.add_add_add_comm (B + H) (B + H) H H, ← Nat.two_mul B,
    ← Nat.two_mul (B + H + H)]
  exact Naturals.mul_mul_mul_comm 2 B 2 (B + H + H)

/-- The step of the lower bound, with `A` a branch, `B` a joining branch, `H` a failing one and
`σ = (p+q)·reached n`: where `σ ≤ A`, `σ ≤ 2B` (that is `q ≤ p`) and `3A ≤ m·σ`,
`3A² ≤ (m+1)·(A + H)·B`. The share's reciprocal grows by at most `1/3` a level. -/
theorem lower3_core {A B H σ m : Nat} (hA : A = B + H) (hσA : σ ≤ A) (hσB : σ ≤ B + B)
    (hyp : 3 * A ≤ m * σ) : 3 * (A * A) ≤ (m + 1) * ((A + H) * B) := by
  obtain ⟨e, he'⟩ := Becoming.le_dest hσA
  have he : σ + e = A := he'.symm
  cases Nat.eq_zero_or_pos σ with
  | inl h0 =>
    have hA0 : A = 0 := match Nat.eq_zero_or_pos A with
      | .inl z => z
      | .inr pos => absurd (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 2) pos)
          (Nat.le_trans hyp (Nat.le_of_eq (by rw [h0, Nat.mul_zero])))) (Nat.lt_irrefl 0)
    rw [hA0]
    exact Nat.zero_le _
  | inr hpos =>
    have s1 : σ + (A + e) = A + A := by rw [Nat.add_comm A e, ← Nat.add_assoc, he]
    have s2 : B + B + (H + H) = A + A := by rw [hA, Nat.add_add_add_comm B B H H]
    have G := grow hσB (s1.trans s2.symm)
    have s3 : σ + (A + e) + (A + e) = A + A + A + e := by
      rw [s1, ← Nat.add_assoc (A + A) A e]
    have R4 : (B + B) * (B + B + (H + H) + (H + H)) = 4 * ((A + H) * B) := by
      rw [four_form B H, hA, Nat.mul_comm (B + H + H) B]
    have G' : σ * (A + A + A + e) ≤ 4 * ((A + H) * B) := by
      rw [← s3, ← R4]
      exact G
    have K := key3 (Z := A + A + A) he
    have hZ : A + A + A + σ ≤ (m + 1) * σ :=
      Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.le_of_eq (three_mul A).symm) hyp) σ)
        (Nat.le_of_eq (succ_mul' m σ).symm)
    have I1 : (A + A + A) * (A + A + A + A) = 4 * (3 * (A * A)) := by
      rw [four_sum A, ← three_mul A, Naturals.mul_mul_mul_comm 3 A 4 A, Nat.mul_comm 3 4,
        ← Becoming.mul_assoc_nat 4 3 (A * A)]
    have Q : σ * (4 * (3 * (A * A))) ≤ σ * (4 * ((m + 1) * ((A + H) * B))) :=
      calc σ * (4 * (3 * (A * A))) = σ * ((A + A + A) * (A + A + A + A)) := by rw [I1]
        _ ≤ σ * ((A + A + A + σ) * (A + A + A + e)) := Nat.mul_le_mul_left σ K
        _ = (A + A + A + σ) * (σ * (A + A + A + e)) := Becoming.mul_turn _ _ _
        _ ≤ (A + A + A + σ) * (4 * ((A + H) * B)) := Nat.mul_le_mul_left _ G'
        _ ≤ (m + 1) * σ * (4 * ((A + H) * B)) := Nat.mul_le_mul_right _ hZ
        _ = σ * (4 * ((m + 1) * ((A + H) * B))) := by
            rw [Nat.mul_comm (m + 1) σ, Becoming.mul_assoc_nat σ (m + 1),
              Becoming.mul_turn (m + 1) 4]
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left Q hpos) (Nat.succ_pos 3)

theorem reached_le_whole (p q n : Nat) : reached p q n ≤ whole p q n :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (reached_add_cut p q n))

/-- **Target 4, lower side, at and above the threshold.** For `q ≤ p`,
`3·whole n ≤ (n+3)·reached n`: the share of being joined is at least `3/(n+3)`. The constant `3`
is the best of this shape: at `p = q = 1`, depth 1, it holds with equality
(`Witness.three_sharp`). -/
theorem threshold_floor {p q : Nat} (le : q ≤ p) : ∀ n, 3 * whole p q n ≤ (n + 3) * reached p q n
  | 0 => Nat.le_refl _
  | n + 1 => by
    have hyp : 3 * ((p + q) * whole p q n) ≤ (n + 3) * ((p + q) * reached p q n) :=
      calc 3 * ((p + q) * whole p q n) = (p + q) * (3 * whole p q n) := Becoming.mul_turn _ _ _
        _ ≤ (p + q) * ((n + 3) * reached p q n) := Nat.mul_le_mul_left _ (threshold_floor le n)
        _ = (n + 3) * ((p + q) * reached p q n) := Becoming.mul_turn _ _ _
    have hσA : (p + q) * reached p q n ≤ (p + q) * whole p q n :=
      Nat.mul_le_mul_left _ (reached_le_whole p q n)
    have hσB : (p + q) * reached p q n ≤ p * reached p q n + p * reached p q n :=
      Nat.le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left le p))
        (Nat.le_of_eq (Becoming.add_mul_split p p _))
    rw [whole_succ, reached_succ_eq]
    exact lower3_core (branch_split p q n) hσA hσB hyp

/-- **Target 4: at the threshold the share falls like `1/n`.** At `p = q`, for every `n`,
`3·whole n ≤ (n+3)·reached n` and `(n+4)·reached n ≤ 4·whole n`: the share lies between
`3/(n+3)` and `4/(n+4)`, neither geometric nor bounded below. -/
theorem at_threshold (p n : Nat) :
    3 * whole p p n ≤ (n + 3) * reached p p n ∧ (n + 4) * reached p p n ≤ 4 * whole p p n :=
  ⟨threshold_floor (Nat.le_refl p) n, share_le_four_over (Nat.le_refl p) n⟩

/-! ## The share never rises, and above the threshold it settles on the floor -/

/-- Below or above the threshold, `p·A ≤ q·A + p·B` for a branch `A = (p+q)·whole n` and a
joining branch `B = p·reached n`: above it this is `share_floor`, below it immediate. -/
theorem floor_step (p q n : Nat) :
    p * ((p + q) * whole p q n) ≤ q * ((p + q) * whole p q n) + p * (p * reached p q n) :=
  match Nat.lt_or_ge q p with
  | .inl lt => match Becoming.le_dest (Nat.le_of_lt lt) with
    | ⟨m, hp⟩ =>
      have gap : m + q = p := (Nat.add_comm m q).trans hp.symm
      have hv : m * ((p + q) * whole p q n) ≤ p * (p * reached p q n) :=
        calc m * ((p + q) * whole p q n) = m * (p + q) * whole p q n :=
              (Becoming.mul_assoc_nat _ _ _).symm
          _ ≤ p * p * reached p q n := share_floor gap n
          _ = p * (p * reached p q n) := Becoming.mul_assoc_nat _ _ _
      calc p * ((p + q) * whole p q n) = (m + q) * ((p + q) * whole p q n) := by rw [gap]
        _ = m * ((p + q) * whole p q n) + q * ((p + q) * whole p q n) :=
            Becoming.add_mul_split _ _ _
        _ ≤ p * (p * reached p q n) + q * ((p + q) * whole p q n) := Nat.add_le_add_right hv _
        _ = q * ((p + q) * whole p q n) + p * (p * reached p q n) := Nat.add_comm _ _
  | .inr ge => Nat.le_trans (Nat.mul_le_mul_right _ ge) (Nat.le_add_right _ _)

theorem nonrising_core {A H W R p q : Nat} (hAW : A = (p + q) * W) (hA : A = p * R + H)
    (fl : p * A ≤ q * A + p * (p * R)) : (A + H) * (p * R) * W ≤ R * (A * A) := by
  have key : p * H ≤ q * A := by
    have h1 : p * (p * R) + p * H ≤ p * (p * R) + q * A := by
      rw [← Nat.mul_add p (p * R) H, ← hA, Nat.add_comm (p * (p * R)) (q * A)]
      exact fl
    exact Naturals.le_of_add_le_add_left h1
  have hc : (A + H) * p ≤ A * (p + q) :=
    calc (A + H) * p = A * p + H * p := Becoming.add_mul_split A H p
      _ ≤ A * p + A * q := Nat.add_le_add_left (by
          rw [Nat.mul_comm H p, Nat.mul_comm A q]
          exact key) _
      _ = A * (p + q) := (Nat.mul_add A p q).symm
  calc (A + H) * (p * R) * W = R * ((A + H) * p * W) := by
        rw [← Becoming.mul_assoc_nat (A + H) p R, Naturals.mul_right_comm ((A + H) * p) R W,
          Nat.mul_comm ((A + H) * p * W) R]
    _ ≤ R * (A * (p + q) * W) := Nat.mul_le_mul_left R (Nat.mul_le_mul_right W hc)
    _ = R * (A * A) := by rw [Becoming.mul_assoc_nat A (p + q) W, ← hAW]

/-- **The share of being joined never rises**, for every `p`, `q`, `n`:
`reached (n+1)·whole n ≤ reached n·whole (n+1)`. Above the threshold the proof uses the floor
(`share_floor`, through `floor_step`). -/
theorem share_nonrising (p q n : Nat) :
    reached p q (n + 1) * whole p q n ≤ reached p q n * whole p q (n + 1) := by
  rw [reached_succ_eq p q n, whole_succ p q n]
  exact nonrising_core rfl (branch_split p q n) (floor_step p q n)

/-- Where `P + D = V + U`, `P·(V + D) + D·D = V·(V + U) + U·D`. -/
theorem gap_identity {P D V U : Nat} (h : P + D = V + U) :
    P * (V + D) + D * D = V * (V + U) + U * D :=
  calc P * (V + D) + D * D = P * V + P * D + D * D := by rw [Nat.mul_add P V D]
    _ = P * V + (P + D) * D := by rw [Nat.add_assoc, ← Becoming.add_mul_split P D D]
    _ = P * V + (V + U) * D := by rw [h]
    _ = P * V + (V * D + U * D) := by rw [Becoming.add_mul_split V U D]
    _ = V * P + V * D + U * D := by rw [Nat.mul_comm P V, Nat.add_assoc]
    _ = V * (P + D) + U * D := by rw [Nat.mul_add V P D]
    _ = V * (V + U) + U * D := by rw [h]

theorem limit_core {p q c W R H G K D A : Nat} (gap : c + q = p) (hAW : A = (p + q) * W)
    (hA : A = p * R + H) (hD : p * p * R = c * (p + q) * W + D)
    (ih : p * p * R * G ≤ (c * (p + q) * G + K * (q * q)) * W) :
    p * p * ((A + H) * (p * R)) * (G * (p + q)) ≤
      (c * (p + q) * (G * (p + q)) + K * (2 * q) * (q * q)) * (A * A) := by
  have f1 : p * (p * R) = c * A + D := by
    rw [← Becoming.mul_assoc_nat p p R, hD, Becoming.mul_assoc_nat c (p + q) W, ← hAW]
  have g1 : c * A + q * A = c * A + (D + p * H) :=
    calc c * A + q * A = (c + q) * A := (Becoming.add_mul_split c q A).symm
      _ = p * (p * R + H) := by rw [gap, ← hA]
      _ = p * (p * R) + p * H := Nat.mul_add _ _ _
      _ = c * A + D + p * H := by rw [f1]
      _ = c * A + (D + p * H) := Nat.add_assoc _ _ _
  have g2 : D + p * H = q * A := (Naturals.add_left_cancel g1).symm
  have f3 : p * (A + H) + D = c * A + (q * A + q * A) :=
    calc p * (A + H) + D = p * A + p * H + D := by rw [Nat.mul_add p A H]
      _ = p * A + (D + p * H) := by rw [Nat.add_assoc (p * A) (p * H) D, Nat.add_comm (p * H) D]
      _ = p * A + q * A := by rw [g2]
      _ = c * A + q * A + q * A := by rw [← gap, Becoming.add_mul_split c q A]
      _ = c * A + (q * A + q * A) := Nat.add_assoc _ _ _
  have hV : c * A + (q * A + q * A) = (p + q) * A := by
    rw [← Nat.add_assoc, ← Becoming.add_mul_split c q A, ← Becoming.add_mul_split (c + q) q A, gap]
  have hDG : D * G ≤ K * (q * q) * W := by
    have h1 := ih
    rw [hD, Becoming.add_mul_split (c * (p + q) * W) D G,
      Becoming.add_mul_split (c * (p + q) * G) (K * (q * q)) W,
      Naturals.mul_right_comm (c * (p + q)) W G] at h1
    exact Naturals.le_of_add_le_add_left h1
  have e1 : (q * A + q * A) * D * (G * (p + q)) = (q * A + q * A) * ((p + q) * (D * G)) := by
    rw [Becoming.mul_assoc_nat (q * A + q * A) D (G * (p + q)), ← Becoming.mul_assoc_nat D G (p + q),
      Nat.mul_comm (D * G) (p + q)]
  have e2 : c * A * (c * A + (q * A + q * A)) * (G * (p + q)) =
      c * (p + q) * (G * (p + q)) * (A * A) := by
    rw [hV, Naturals.mul_mul_mul_comm c A (p + q) A,
      Naturals.mul_right_comm (c * (p + q)) (A * A) (G * (p + q))]
  have e3 : (q * A + q * A) * ((p + q) * (K * (q * q) * W)) = K * (2 * q) * (q * q) * (A * A) := by
    rw [Becoming.mul_turn (p + q) (K * (q * q)) W, ← hAW, ← Nat.two_mul (q * A),
      ← Becoming.mul_assoc_nat 2 q A, Naturals.mul_mul_mul_comm (2 * q) A (K * (q * q)) A,
      ← Becoming.mul_assoc_nat (2 * q) K (q * q), Nat.mul_comm (2 * q) K]
  calc p * p * ((A + H) * (p * R)) * (G * (p + q))
      = p * (A + H) * (c * A + D) * (G * (p + q)) := by
        rw [Naturals.mul_mul_mul_comm p p (A + H) (p * R), f1]
    _ ≤ (c * A * (c * A + (q * A + q * A)) + (q * A + q * A) * D) * (G * (p + q)) :=
        Nat.mul_le_mul_right _
          (Nat.le_trans (Nat.le_add_right _ (D * D)) (Nat.le_of_eq (gap_identity f3)))
    _ = c * A * (c * A + (q * A + q * A)) * (G * (p + q)) + (q * A + q * A) * D * (G * (p + q)) :=
        Becoming.add_mul_split _ _ _
    _ ≤ c * A * (c * A + (q * A + q * A)) * (G * (p + q)) +
          (q * A + q * A) * ((p + q) * (K * (q * q) * W)) :=
        Nat.add_le_add_left (Nat.le_trans (Nat.le_of_eq e1)
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hDG))) _
    _ = c * (p + q) * (G * (p + q)) * (A * A) + K * (2 * q) * (q * q) * (A * A) := by
        rw [e2, e3]
    _ = (c * (p + q) * (G * (p + q)) + K * (2 * q) * (q * q)) * (A * A) :=
        (Becoming.add_mul_split _ _ _).symm

/-- **Above the threshold the floor is the limit, approached geometrically.** Where `c + q = p`
(so `c = p − q`), for every `n`,
`p²·reached n·(p+q)^n ≤ (c·(p+q)·(p+q)^n + (2q)^n·q²)·whole n`, with equality at `n = 0`: the
share exceeds the floor `(p−q)(p+q)/p²` by at most `(q/p)²·(2q/(p+q))^n`. With `share_floor`
the share lies between the floor and that bound, which tends to the floor where `q < p`.
In the proof the gap above the floor is multiplied each level by at most `2q·(p+q)·whole n`
(`gap_identity`, `limit_core`). -/
theorem floor_limit {p q c : Nat} (gap : c + q = p) :
    ∀ n, p * p * reached p q n * (p + q) ^ n ≤
      (c * (p + q) * (p + q) ^ n + (2 * q) ^ n * (q * q)) * whole p q n
  | 0 => by
    have e1 : p * p * reached p q 0 * (p + q) ^ 0 = p * p := by
      rw [reached_zero, Nat.pow_zero, Nat.mul_one, Nat.mul_one]
    have e2 : (c * (p + q) * (p + q) ^ 0 + (2 * q) ^ 0 * (q * q)) * whole p q 0 =
        (p + q) * c + q * q := by
      rw [whole_zero, Nat.pow_zero, Nat.pow_zero, Nat.mul_one, Nat.one_mul, Nat.mul_one,
        Nat.mul_comm c (p + q)]
    rw [e1, e2, sq_gap (X := p) (Y := c) (D := q) gap]
    exact Nat.le_refl _
  | n + 1 => by
    obtain ⟨D, hD⟩ := Becoming.le_dest (share_floor gap n)
    rw [reached_succ_eq, whole_succ, Nat.pow_succ, Nat.pow_succ]
    exact limit_core gap rfl (branch_split p q n) hD (floor_limit gap n)

/-! ## The regimes are exclusive (target 5) -/

theorem whole_pos {p q : Nat} (pos : 0 < p + q) : ∀ n, 0 < whole p q n
  | 0 => Nat.succ_pos 0
  | n + 1 => by
    rw [whole_succ]
    exact Nat.mul_pos (Nat.mul_pos pos (whole_pos pos n)) (Nat.mul_pos pos (whole_pos pos n))

/-- **Target 5: no positive floor at or below the threshold.** For `p ≤ q` with `0 < p + q`,
every positive floor `a : b` fails at depth `4b`: `b·reached (4b) < a·whole (4b)`. Through
`share_le_four_over`. The depth `4b` is explicit; it is not claimed to be the least. -/
theorem share_falls {p q : Nat} (le : p ≤ q) (pos : 0 < p + q) (a b : Nat) (ha : 0 < a) :
    b * reached p q (4 * b) < a * whole p q (4 * b) := by
  have h4 : 4 * ((b + 1) * reached p q (4 * b)) ≤ 4 * whole p q (4 * b) := by
    rw [← Becoming.mul_assoc_nat, Nat.mul_add 4 b 1]
    exact share_le_four_over le (4 * b)
  have hb : (b + 1) * reached p q (4 * b) ≤ whole p q (4 * b) :=
    Nat.le_of_mul_le_mul_left h4 (Nat.succ_pos 3)
  have wpos := whole_pos pos (4 * b)
  cases Nat.eq_zero_or_pos (reached p q (4 * b)) with
  | inl h0 =>
    rw [h0, Nat.mul_zero]
    exact Nat.mul_pos ha wpos
  | inr hr =>
    exact calc b * reached p q (4 * b) < b * reached p q (4 * b) + reached p q (4 * b) :=
          Nat.lt_add_of_pos_right hr
      _ = (b + 1) * reached p q (4 * b) := (succ_mul' b _).symm
      _ ≤ whole p q (4 * b) := hb
      _ = 1 * whole p q (4 * b) := (Nat.one_mul _).symm
      _ ≤ a * whole p q (4 * b) := Nat.mul_le_mul_right _ ha

/-- **The three regimes are exclusive.** With `0 < p + q`, a positive floor `a : b` on the share
of being joined holds at every depth exactly when `q < p`: above the threshold `share_floor`
gives one, at and below it `share_falls` refutes every one. -/
theorem floor_iff {p q : Nat} (pos : 0 < p + q) :
    (∃ a b, 0 < a ∧ ∀ n, a * whole p q n ≤ b * reached p q n) ↔ q < p :=
  ⟨fun ⟨a, b, ha, floor⟩ => match Nat.lt_or_ge q p with
    | .inl lt => lt
    | .inr ge => (Nat.lt_irrefl _
        (Nat.lt_of_lt_of_le (share_falls ge pos a b ha) (floor (4 * b)))).elim,
   fun lt => match Becoming.le_dest (Nat.le_of_lt lt) with
    | ⟨m, hp⟩ =>
      have gap : m + q = p := (Nat.add_comm m q).trans hp.symm
      have mpos : 0 < m := match Nat.eq_zero_or_pos m with
        | .inr h => h
        | .inl h0 => (Nat.lt_irrefl q (Nat.lt_of_lt_of_le lt
            (Nat.le_of_eq (hp.trans (congrArg (q + ·) h0))))).elim
      ⟨m * (p + q), p * p, Nat.mul_pos mpos pos, share_floor gap⟩⟩

/-- **Reading, marked as one (target 7).** Read the tree as a lineage in which each member has
two possible continuers, each kept with share `p/(p+q)`: the mean number of continuers is
`2p/(p+q)`, above one exactly where `p + q < p + p`. Read so, the lineage keeps a positive share of
being continued to every depth exactly when its mean number of continuers exceeds one. What is
proved is `floor_iff` with its right side restated; that an actual lineage meets the premises is
not claimed. Row WD's `RuinAndTime.allIn` (one continuer, all-win share `p^n` of `(p+q)^n`) is the
neighbour, cited, not called. -/
theorem persists_iff_mean_above_one {p q : Nat} (pos : 0 < p + q) :
    (∃ a b, 0 < a ∧ ∀ n, a * whole p q n ≤ b * reached p q n) ↔ p + q < p + p :=
  (floor_iff pos).trans Naturals.add_lt_add_left_iff.symm

/-! ## Witnesses: computed values -/

namespace Witness

/-- At `p = q = 1`, depths 0 to 2, on the ensemble itself. -/
theorem values_even :
    whole 1 1 0 = 1 ∧ reached 1 1 0 = 1 ∧ whole 1 1 1 = 4 ∧ reached 1 1 1 = 3 ∧
      whole 1 1 2 = 64 ∧ reached 1 1 2 = 39 ∧ cut 1 1 2 = 25 := by decide

/-- At `p = 2`, `q = 1`, depths 0 to 2. -/
theorem values_above :
    whole 2 1 0 = 1 ∧ reached 2 1 0 = 1 ∧ whole 2 1 1 = 9 ∧ reached 2 1 1 = 8 ∧
      whole 2 1 2 = 729 ∧ reached 2 1 2 = 608 ∧ cut 2 1 2 = 121 := by decide

/-- At `p = 1`, `q = 2`, depths 0 to 2. -/
theorem values_below :
    whole 1 2 0 = 1 ∧ reached 1 2 0 = 1 ∧ whole 1 2 1 = 9 ∧ reached 1 2 1 = 5 ∧
      whole 1 2 2 = 729 ∧ reached 1 2 2 = 245 ∧ cut 1 2 2 = 484 := by decide

/-- The constant `3` of `threshold_floor` cannot be raised: at `p = q = 1`, depth 1, the bound
holds with equality (`3·4 = 4·3`). -/
theorem three_sharp : 3 * whole 1 1 1 = (1 + 3) * reached 1 1 1 := by decide

/-- The first moment at `p = 2`, `q = 1` and at `p = 1`, `q = 2`, depths 1 and 2. -/
theorem moments :
    moment 2 1 1 = 12 ∧ moment 2 1 2 = 1296 ∧ moment 1 2 1 = 6 ∧ moment 1 2 2 = 324 := by
  decide

/-- Depth 3 at `p = q = 1`, through the recursion from the depth-2 values. -/
theorem depth_three_even : whole 1 1 3 = 16384 ∧ reached 1 1 3 = 8463 :=
  ⟨(whole_succ 1 1 2).trans (by rw [values_even.2.2.2.2.1] <;> decide),
   (reached_succ_eq 1 1 2).trans
     (by rw [values_even.2.2.2.2.1, values_even.2.2.2.2.2.1, values_even.2.2.2.2.2.2] <;> decide)⟩

/-- Depth 3 at `p = 2`, `q = 1`. -/
theorem depth_three_above : whole 2 1 3 = 4782969 ∧ reached 2 1 3 = 3840128 :=
  ⟨(whole_succ 2 1 2).trans (by rw [values_above.2.2.2.2.1] <;> decide),
   (reached_succ_eq 2 1 2).trans
     (by rw [values_above.2.2.2.2.1, values_above.2.2.2.2.2.1, values_above.2.2.2.2.2.2] <;> decide)⟩

/-- Depth 3 at `p = 1`, `q = 2`. -/
theorem depth_three_below : whole 1 2 3 = 4782969 ∧ reached 1 2 3 = 1011605 :=
  ⟨(whole_succ 1 2 2).trans (by rw [values_below.2.2.2.2.1] <;> decide),
   (reached_succ_eq 1 2 2).trans
     (by rw [values_below.2.2.2.2.1, values_below.2.2.2.2.2.1, values_below.2.2.2.2.2.2] <;> decide)⟩

end Witness

end TreeThreshold
end Becoming
