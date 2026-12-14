import FinitePrior
import ClosureBoundary

/-!
# UnboundedPorts: Infinite-Only Redirection Witnesses and Exact Port Boundaries

This module shows that dropping `FinitePorts P` allows even a determinate (hence `FiniteOutputs`)
local formation law `R : Law P (ULift.{u} Nat)` to admit run-robust redirection failure
(`RobustChange R`) while admitting no finitely covered diagram witness (`¬ FiniteRobustChange R`),
establishing the exact universal boundaries for reducing `RobustChange` to `FiniteRobustChange`:

- `exists_determinate_infinite_only`: whenever `Tree P` is nonempty and some constructor `a` has
  no finite port cover, extending `Height.law P` by outputting `0` on unbounded strictly positive
  input tuples yields a determinate law `R` with `RobustChange R` and `¬ FiniteRobustChange R`.
  Every finitely covered diagram has uniformly bounded node values, so redirecting ports there
  always falls back into the bounded `Height.law P` branch and remains feasible. By contrast, an
  unbounded strictly positive tuple on `a` succeeds (`0`) whereas replacing one port by `0`
  destroys strict positivity while keeping the inputs unbounded, producing a `SourceGap R` and
  hence `RobustChange R`.
- `universal_finite_change_determinate_iff`:
  `(∀ V R, Determinate R → RobustChange R → FiniteRobustChange R) ↔ (Nonempty (Tree P) → FinitePorts P)`.
- `universal_finite_change_finiteOutputs_iff`:
  `(∀ V R, FiniteOutputs R → RobustChange R → FiniteRobustChange R) ↔ (Nonempty (Tree P) → FinitePorts P)`.

Scope note: the counterexample law is constructed solely to refute the universal finite-witness
reduction over infinite-port signatures; it does not claim that every determinate law on an
infinite-port signature lacks finite witnesses.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

/-- Counterexample law over `ULift.{u} Nat`: agrees with `Height.law P` on bounded input tuples
(returning the least strict natural upper bound), and outputs `0` on input tuples that have no
uniform strict natural upper bound yet are strictly positive on every port. -/
private def posOrHeightLaw {S : Type u} (P : S → Type u) : Law P (ULift.{u} Nat) :=
  fun a g w =>
    Height.law P a g w ∨
      ((¬ ∃ n : Nat, ∀ i, (g i).down < n) ∧ (∀ i, 0 < (g i).down) ∧ w = ULift.up 0)

/-- The two branches of `posOrHeightLaw P` are mutually exclusive (bounded vs. unbounded inputs),
so `posOrHeightLaw P` remains determinate. -/
private theorem posOrHeightLaw_determinate {S : Type u} (P : S → Type u) :
    Determinate (posOrHeightLaw P) := by
  intro _ _ v w hv hw
  rcases hv with hv | ⟨hnb, _, hv0⟩
  · rcases hw with hw | ⟨hnb, _, _⟩
    · exact Height.determinate P hv hw
    · exact False.elim (hnb ⟨v.down, hv.1⟩)
  · rcases hw with hw | ⟨_, _, hw0⟩
    · exact False.elim (hnb ⟨w.down, hw.1⟩)
    · exact hv0.trans hw0.symm

/-- Every `Nat`-valued function on a finite list admits a strict natural upper bound. -/
private theorem list_nat_bound {M : Type u} (f : M → Nat) (l : List M) :
    ∃ b : Nat, ∀ m, m ∈ l → f m < b := by
  induction l with
  | nil =>
    refine ⟨0, fun _ hm => ?_⟩
    cases hm
  | cons x xs ih =>
    rcases ih with ⟨b, hb⟩
    refine ⟨f x + b + 1, fun m hm => ?_⟩
    cases hm with
    | head => omega
    | tail _ hxs =>
      have hmb : f m < b := hb m hxs
      omega

/-- On any finitely covered diagram, every run of `posOrHeightLaw P` has uniformly bounded node
values, so any redirected wiring still admits a bounded `Height.law P` output. Hence
`posOrHeightLaw P` has no `FiniteRobustChange`. -/
private theorem posOrHeightLaw_not_finiteRobustChange {S : Type u} (P : S → Type u) :
    ¬ FiniteRobustChange (posOrHeightLaw P) := by
  rintro ⟨M, U, n, p, a, s, hw, hcov, hopens, hnotfeas⟩
  rcases (opensAfter_iff U (posOrHeightLaw P) n p a s hw).mp hopens with ⟨_, _, _, hfeas⟩
  rcases (U.extend_feasible_iff a s (posOrHeightLaw P)).mp hfeas with ⟨x, hx, _⟩
  rcases hcov with ⟨l, hl⟩
  rcases list_nat_bound (fun m => (x m).down) l with ⟨b, hb⟩
  have hheight : ∃ w, Height.law P a (fun i => x (Diagram.redirect s n p i)) w :=
    (Height.law_output_iff P a (fun i => x (Diagram.redirect s n p i))).mpr
      ⟨b, fun i => hb (Diagram.redirect s n p i) (hl (Diagram.redirect s n p i) True.intro)⟩
  rcases hheight with ⟨w, hw_height⟩
  exact hnotfeas ((U.extend_feasible_iff a (Diagram.redirect s n p) (posOrHeightLaw P)).mpr
    ⟨x, hx, w, Or.inl hw_height⟩)

/-- Whenever `Tree P` is nonempty and constructor `a` has an input port `i₀`, every natural number
is reachable under `posOrHeightLaw P` (zero at a leaf, and `k + 1` by filling all ports of `a`
with `k`). -/
private theorem posOrHeightLaw_reachable {S : Type u} {P : S → Type u} {a : S}
    (ht : Nonempty (Tree P)) (i₀ : P a) (v : ULift.{u} Nat) :
    ReachableValue (posOrHeightLaw P) v := by
  cases v with
  | up k =>
    suffices h : ∀ n : Nat, ∃ t : Tree P, Builds (posOrHeightLaw P) t (ULift.up n) by
      exact (reachableValue_iff (posOrHeightLaw P) (ULift.up k)).mpr (h k)
    intro n
    induction n with
    | zero =>
      rcases exists_leaf ht with ⟨b, hb⟩
      refine ⟨leaf b hb, (builds_empty_ports (posOrHeightLaw P) hb
        (fun i => False.elim (hb i)) (ULift.up 0)).mpr (Or.inl ?_)⟩
      exact ⟨fun i => False.elim (hb i), fun m _ => Nat.zero_le m⟩
    | succ m ih =>
      rcases ih with ⟨t, ht_m⟩
      refine ⟨.node a (fun _ => t),
        (builds_node (posOrHeightLaw P) a (fun _ => t) (ULift.up (m + 1))).mpr
          ⟨fun _ => ULift.up m, Or.inl ?_, fun _ => ht_m⟩⟩
      exact ⟨fun _ => Nat.lt_succ_self m, fun _ hn => hn i₀⟩

/-- On an infinite-port constructor `a` of a nonempty tree signature, `posOrHeightLaw P` admits a
`SourceGap` (hence `FixedChange` and, by determinacy, `RobustChange`): an unbounded strictly
positive tuple `f i = d i + 1` outputs `0`, whereas replacing a single port `i₀` by `0` leaves
the tuple unbounded while breaking strict positivity. -/
private theorem posOrHeightLaw_robustChange {S : Type u} {P : S → Type u} {a : S}
    (ht : Nonempty (Tree P)) (hi : ¬ ∃ l : List (P a), ∀ i, i ∈ l) :
    RobustChange (posOrHeightLaw P) := by
  rcases unbounded_index hi with ⟨d, hd⟩
  rcases hd 0 with ⟨i₀, _⟩
  let f : P a → ULift.{u} Nat := fun i => ULift.up (d i + 1)
  let g : P a → ULift.{u} Nat := replace f i₀ (ULift.up 0)
  have hsg : SourceGap (posOrHeightLaw P) := by
    refine ⟨a, f, g, f i₀, ULift.up 0,
      fun i => posOrHeightLaw_reachable ht i₀ (f i),
      fun i => posOrHeightLaw_reachable ht i₀ (g i),
      ?_, ?_, ?_⟩
    · intro i
      by_cases hEq : i = i₀
      · right
        refine ⟨congrArg f hEq, ?_⟩
        rw [hEq]
        exact replace_self f i₀ (ULift.up 0)
      · left
        exact (replace_other f (ULift.up 0) hEq).symm
    · refine ⟨ULift.up 0, Or.inr ⟨?_, fun i => Nat.zero_lt_succ (d i), rfl⟩⟩
      rintro ⟨n, hn⟩
      rcases hd n with ⟨i, hni⟩
      have hfi : d i + 1 < n := hn i
      omega
    · rintro ⟨z, hz⟩
      rcases hz with hheight | ⟨_, hpos, _⟩
      · rcases hd (z.down + d i₀) with ⟨i, hi_gt⟩
        have hne : i ≠ i₀ := fun hEq => by
          rw [hEq] at hi_gt
          omega
        have hgi : g i = f i := replace_other f (ULift.up 0) hne
        have hlt : (g i).down < z.down := hheight.1 i
        rw [hgi] at hlt
        have hfi : d i + 1 < z.down := hlt
        omega
      · have h0 : 0 < (g i₀).down := hpos i₀
        have hgi0 : g i₀ = ULift.up 0 := replace_self f i₀ (ULift.up 0)
        rw [hgi0] at h0
        exact Nat.lt_irrefl 0 h0
  have hfix : FixedChange (posOrHeightLaw P) :=
    (fixedChange_iff_sourceGap (posOrHeightLaw P)).mpr hsg
  exact (robustChange_iff_fixed (posOrHeightLaw_determinate P)).mpr hfix

/-- Any `RobustChange` witness unfolds its well-founded past diagram at `U.root` to yield a tree. -/
private theorem nonempty_tree_of_robustChange {S V : Type u} {P : S → Type u} {R : Law P V}
    (h : RobustChange R) : Nonempty (Tree P) := by
  rcases h with ⟨_, U, _, _, _, _, hw, _, _, _, _, _⟩
  rcases U.unfolds_iff.mpr hw with ⟨t, _⟩
  exact ⟨t U.root⟩

/-- Whenever `Tree P` is nonempty and some constructor `a` has infinitely many ports, there exists
a determinate local law over `ULift.{u} Nat` exhibiting `RobustChange` with no finite-diagram
witness (`¬ FiniteRobustChange`). -/
theorem exists_determinate_infinite_only {S : Type u} {P : S → Type u} {a : S}
    (ht : Nonempty (Tree P)) (hi : ¬ ∃ l : List (P a), ∀ i, i ∈ l) :
    ∃ R : Law P (ULift.{u} Nat), Determinate R ∧ RobustChange R ∧ ¬ FiniteRobustChange R :=
  ⟨posOrHeightLaw P,
    posOrHeightLaw_determinate P,
    posOrHeightLaw_robustChange ht hi,
    posOrHeightLaw_not_finiteRobustChange P⟩

/-- Exact universal boundary for finite redirection witnesses among determinate laws:
`Determinate R → RobustChange R → FiniteRobustChange R` holds for every law `R` on `P`
if and only if `FinitePorts P` holds whenever `Tree P` is nonempty. -/
theorem universal_finite_change_determinate_iff {S : Type u} (P : S → Type u) :
    (∀ (V : Type u) (R : Law P V), Determinate R → RobustChange R → FiniteRobustChange R) ↔
      (Nonempty (Tree P) → FinitePorts P) := by
  constructor
  · intro hall ht a
    apply Classical.byContradiction
    intro hi
    rcases exists_determinate_infinite_only (a := a) ht hi with ⟨R, hdet, hrc, hnf⟩
    exact hnf (hall (ULift.{u} Nat) R hdet hrc)
  · intro hfin _ R hdet hrc
    have hp : FinitePorts P := hfin (nonempty_tree_of_robustChange hrc)
    exact (robustChange_iff_finiteRobustChange R hp (finiteOutputs_of_determinate hdet)).mp hrc

/-- Exact universal boundary for finite redirection witnesses among finitely-branching laws:
`FiniteOutputs R → RobustChange R → FiniteRobustChange R` holds for every law `R` on `P`
if and only if `FinitePorts P` holds whenever `Tree P` is nonempty. -/
theorem universal_finite_change_finiteOutputs_iff {S : Type u} (P : S → Type u) :
    (∀ (V : Type u) (R : Law P V), FiniteOutputs R → RobustChange R → FiniteRobustChange R) ↔
      (Nonempty (Tree P) → FinitePorts P) := by
  constructor
  · intro hall
    exact (universal_finite_change_determinate_iff P).mp fun V R hdet hrc =>
      hall V R (finiteOutputs_of_determinate hdet) hrc
  · intro hfin _ R hfo hrc
    have hp : FinitePorts P := hfin (nonempty_tree_of_robustChange hrc)
    exact (robustChange_iff_finiteRobustChange R hp hfo).mp hrc

end Intrinsic.Formation
