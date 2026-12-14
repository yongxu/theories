import GeneratedChange
import Height
import InfiniteIndex
import PortBoundary

/-!
# ChangeBoundary: Exact Universal Boundaries for Redirection Effects

This module establishes the exact signature-level boundaries separating value-level `LocalGap`,
fixed-run redirection (`FixedChange`), and run-robust redirection (`RobustChange`) over arbitrary
port signatures `P : S → Type u`:

- `Height.no_sourceGap` and `Height.has_localGap`: on any nonempty signature with an infinite-port
  constructor, the determinate law `Height.law P` exhibits `LocalGap` while admitting no
  `SourceGap` (and hence no `FixedChange` or `RobustChange`).
- `universal_fixedChange_iff` and `universal_robustChange_iff`: `LocalGap R → FixedChange R` holds
  for every law `R` (and `LocalGap R → RobustChange R` holds for every determinate law `R`) if and
  only if `Nonempty (Tree P) → FinitePorts P`.
- `universal_reselection_iff`: `FixedChange R → RobustChange R` holds for every (possibly
  nondeterministic) law `R` if and only if `Nonempty (Tree P) → ∀ a, P a → False`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S : Type u}

/-- Replacing a single value `v` by `w` across any subset of ports cannot destroy a strict natural
upper bound, so `Height.law P` never admits a `SourceGap`. -/
theorem Height.no_sourceGap (P : S → Type u) : ¬ SourceGap (Height.law P) := by
  rintro ⟨a, f, g, _, w, _, _, hpair, hok, hfail⟩
  rcases (Height.law_output_iff P a f).mp hok with ⟨n, hn⟩
  apply hfail
  refine (Height.law_output_iff P a g).mpr ⟨n + w.down + 1, fun i => ?_⟩
  rcases hpair i with heq | ⟨_, hgw⟩
  · have hfi : (f i).down < n := hn i
    rw [← heq]
    omega
  · rw [hgw]
    omega

/-- On any nonempty tree signature with an infinite-port constructor `a`, `Height.law P` has a
value-level `LocalGap` (witnessed by finite towers of unbounded height vs. constant leaf inputs). -/
theorem Height.has_localGap {P : S → Type u} {a : S} (ht : Nonempty (Tree P))
    (hi : ¬ ∃ l : List (P a), ∀ i, i ∈ l) : LocalGap (Height.law P) := by
  apply localGap_of_incompatible
  apply (incompatible_iff_not_free (Height.law P)).mpr
  intro hfree
  rcases exists_leaf ht with ⟨b, hb⟩
  let t₀ : Tree P := leaf b hb
  rcases Height.leaf_bounded hb with ⟨m, hm⟩
  have hposf : Possible (Height.law P) (.node a (fun _ => t₀)) :=
    (Height.possible_iff (.node a (fun _ => t₀))).mpr
      (Height.node_bounded_iff.mpr ⟨m, fun _ => hm⟩)
  rcases unbounded_index hi with ⟨d, hd⟩
  let g : P a → Tree P := fun i => tower a (d i) t₀
  have hg : ∀ i, Possible (Height.law P) (g i) := fun i =>
    (Height.possible_iff (g i)).mpr (Height.tower_bounded (d i) ⟨m, hm⟩)
  have hposg : Possible (Height.law P) (.node a g) :=
    hfree a ⟨fun _ => t₀, hposf⟩ g hg
  rcases Height.node_bounded_iff.mp ((Height.possible_iff (.node a g)).mp hposg) with ⟨n, hn⟩
  rcases hd n with ⟨i, hni⟩
  have hle : d i ≤ n := Height.tower_le i (hn i)
  omega

private theorem nonempty_tree_of_localGap {P : S → Type u} {V : Type u} {R : Law P V}
    (h : LocalGap R) : Nonempty (Tree P) := by
  rcases h with ⟨a, f, g, hf, _, hok, hfail⟩
  by_cases hne : Nonempty (P a)
  · rcases hne with ⟨i⟩
    rcases (reachableValue_iff R (f i)).mp (hf i) with ⟨t, _⟩
    exact ⟨t⟩
  · have hfg : f = g := funext fun i => False.elim (hne ⟨i⟩)
    rw [hfg] at hok
    exact False.elim (hfail hok)

private theorem finitePorts_of_height_fixed {P : S → Type u}
    (h : LocalGap (Height.law P) → FixedChange (Height.law P)) :
    Nonempty (Tree P) → FinitePorts P := fun ht a =>
  Classical.byContradiction fun hi =>
    Height.no_sourceGap P (h (Height.has_localGap (a := a) ht hi)).sourceGap

/-- Universal boundary for fixed-run redirection: every law with a `LocalGap` exhibits
`FixedChange` iff `FinitePorts P` holds whenever `Tree P` is nonempty. -/
theorem universal_fixedChange_iff (P : S → Type u) :
    (∀ (V : Type u) (R : Law P V), LocalGap R → FixedChange R) ↔
      (Nonempty (Tree P) → FinitePorts P) := by
  constructor
  · intro hall
    exact finitePorts_of_height_fixed (hall (ULift.{u} Nat) (Height.law P))
  · intro hfin _ R hgap
    exact (fixedChange_iff_localGap_of_finitePorts R
      (hfin (nonempty_tree_of_localGap hgap))).mpr hgap

/-- Universal boundary for run-robust redirection on determinate laws: every determinate law with
a `LocalGap` exhibits `RobustChange` iff `FinitePorts P` holds whenever `Tree P` is nonempty. -/
theorem universal_robustChange_iff (P : S → Type u) :
    (∀ (V : Type u) (R : Law P V), Determinate R → LocalGap R → RobustChange R) ↔
      (Nonempty (Tree P) → FinitePorts P) := by
  constructor
  · intro hall
    exact finitePorts_of_height_fixed fun hgap =>
      (hall (ULift.{u} Nat) (Height.law P) (Height.determinate P) hgap).fixed
  · intro hfin V R hd hgap
    exact (robustChange_iff_fixed hd).mpr ((universal_fixedChange_iff P).mpr hfin V R hgap)

/-- Exact nondeterminism boundary: `FixedChange R → RobustChange R` holds universally across all
(possibly nondeterministic) laws on `P` iff no constructor has any ports whenever `Tree P` is
nonempty (in which case `FixedChange R` is vacuously impossible). -/
theorem universal_reselection_iff (P : S → Type u) :
    (∀ (V : Type u) (R : Law P V), FixedChange R → RobustChange R) ↔
      (Nonempty (Tree P) → ∀ a, P a → False) := by
  constructor
  · intro hall ht a₀ i₀
    let R : Law P (ULift.{u} Bool) := fun _ f _ => ∀ i, (f i).down = false
    rcases exists_leaf ht with ⟨b, hb⟩
    have hreach : ∀ v : ULift.{u} Bool, ReachableValue R v := fun v =>
      (reachableValue_iff R v).mpr
        ⟨leaf b hb, (builds_empty_ports R hb (fun i => False.elim (hb i)) v).mpr
          (fun i => False.elim (hb i))⟩
    have hsg : SourceGap R := by
      refine ⟨a₀, fun _ => ULift.up false, fun _ => ULift.up true,
        ULift.up false, ULift.up true,
        fun _ => hreach (ULift.up false),
        fun _ => hreach (ULift.up true),
        fun _ => Or.inr ⟨rfl, rfl⟩,
        ⟨ULift.up false, fun _ => rfl⟩, ?_⟩
      rintro ⟨_, hbad⟩
      have htf : true = false := hbad i₀
      cases htf
    have hfix : FixedChange R := (fixedChange_iff_sourceGap R).mpr hsg
    rcases hall (ULift.{u} Bool) R hfix with ⟨_, U, n, p, a, s, _, _, _, _, _, hnfeas⟩
    have hx : U.Runs R (fun _ => ULift.up false) := fun _ _ => rfl
    exact hnfeas ((U.extend_feasible_iff a (Diagram.redirect s n p) R).mpr
      ⟨fun _ => ULift.up false, hx, ULift.up false, fun _ => rfl⟩)
  · intro hno _ R hfix
    rcases sourceGap_witness hfix.sourceGap with ⟨a, f, _, _, _, hf, _, _, _, _, i, _⟩
    rcases (reachableValue_iff R (f i)).mp (hf i) with ⟨t, _⟩
    exact False.elim (hno ⟨t⟩ a i)

end Intrinsic.Formation
