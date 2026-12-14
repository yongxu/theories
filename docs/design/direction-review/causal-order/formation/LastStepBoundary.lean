import NeedsWidth
import DelayedInput

/-!
# LastStepBoundary: Exact Signature Boundary for Final-Step Width Breakdown

Upgrades `exists_delayed_input` to an exact signature-level equivalence across formation
laws on `P : S → Type u` over arbitrary carriers `V : Type u` whose target `a` satisfies
`HasFiniteUse R a` (while `other_wide_of_no_use` itself holds across all formation laws):

- `other_wide_of_no_use`: for any law `R` and width `k`, if `a` is enabled under `Possible R`
  yet cannot fire from full-history width-bounded values `ReachableValue (widthLaw R k)` alone,
  then some distinct constructor `d ≠ a` has strictly more than `k` ports (`MorePorts P d k`).
- `exists_delayed_input_iff`: a formation law `R` on `P` with `HasFiniteUse R a`,
  `Enabled (Possible R) a`, `¬ CanUseValues R a (FewInputValue R k)`, and
  `¬ ActivityBeyond R a (FewInputValue R k)` exists if and only if
  `0 < k ∧ Nonempty (Tree P) ∧ MorePorts P a 1 ∧ ∃ d, d ≠ a ∧ MorePorts P d k`.

Scope note: `exists_delayed_input_iff` is a signature-level existence boundary across formation
laws on `P` over arbitrary carriers `V` with `HasFiniteUse R a` (whereas `other_wide_of_no_use`
holds across all laws); it does not claim that every individual law `R` on such a signature
fails `ActivityBeyond R a (FewInputValue R k)`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

/-- If `a` is enabled under `Possible R` yet cannot fire using only values reachable under
the full-history width bound `widthLaw R k`, then some distinct constructor `d ≠ a` has
strictly more than `k` ports. -/
theorem other_wide_of_no_use {S V : Type u} {P : S → Type u} {R : Law P V} {a : S} {k : Nat}
    (ha : Enabled (Possible R) a)
    (hnoG : ¬ CanUseValues R a (ReachableValue (widthLaw R k))) :
    ∃ d, d ≠ a ∧ MorePorts P d k := by
  refine Classical.byContradiction fun hno => ?_
  have hnarrow : ∀ e : S, e ≠ a → AtMostInputs k (fun i : P e => i) := fun e hne =>
    Classical.byContradiction fun hwide => hno ⟨e, hne, hwide⟩
  have hbuildW : ∀ (t : Tree P) (v : V), Builds R t v → Builds (widthLaw R k) t v := by
    intro t
    induction t with
    | node e f ih =>
      intro v hb
      rcases (builds_node R e f v).mp hb with ⟨g, hR, hkids⟩
      have hkidsW : ∀ i, Builds (widthLaw R k) (f i) (g i) := fun i => ih i (g i) (hkids i)
      have hreachG : ∀ i, ReachableValue (widthLaw R k) (g i) := fun i =>
        (reachableValue_iff (widthLaw R k) (g i)).mpr ⟨f i, hkidsW i⟩
      by_cases hea : e = a
      · subst hea
        exact False.elim (hnoG ⟨v, ⟨g, hR, hreachG⟩⟩)
      · have hAtMost : AtMostInputs k g := (hnarrow e hea).map g
        exact (builds_node (widthLaw R k) e f v).mpr ⟨g, ⟨hR, hAtMost⟩, hkidsW⟩
  rcases ha with ⟨f, v, hbuild⟩
  rcases (builds_node R a f v).mp hbuild with ⟨g, hR, hkids⟩
  have hreachG : ∀ i, ReachableValue (widthLaw R k) (g i) := fun i =>
    (reachableValue_iff (widthLaw R k) (g i)).mpr ⟨f i, hbuildW (f i) (g i) (hkids i)⟩
  exact hnoG ⟨v, ⟨g, hR, hreachG⟩⟩

private theorem activityBeyond_of_atMostOnePort {S V : Type u} {P : S → Type u}
    {R : Law P V} {a : S} {X : V → Prop}
    (hnot2 : ¬ MorePorts P a 1) (hnoX : ¬ CanUseValues R a X)
    (hActEmpty : ActivityBeyond R a (fun _ => False)) :
    ActivityBeyond R a X := by
  have hsub : ∀ i j : P a, i = j := fun i j =>
    Classical.byContradiction fun hne => hnot2 ((morePorts_one_iff (P := P) a).mpr ⟨i, j, hne⟩)
  rcases hActEmpty with ⟨M, U, n, p, s, hw, ho, hnoEmpty⟩
  refine ⟨M, U, n, p, s, hw, ho, fun y hy g hg hRg => ?_⟩
  by_cases hX : ∃ i : P a, X (g i)
  · rcases hX with ⟨i₀, hi₀⟩
    rcases hRg with ⟨w, hwR⟩
    have hgX : ∀ i : P a, X (g i) := fun i => by
      rw [hsub i i₀]
      exact hi₀
    exact hnoX ⟨w, ⟨g, hwR, hgX⟩⟩
  · refine hnoEmpty y hy g (fun i => ?_) hRg
    rcases hg i with hXi | hq
    · exact False.elim (hX ⟨i, hXi⟩)
    · exact Or.inr hq

/-- Exact signature-level boundary across formation laws on `P` over arbitrary carriers
`V : Type u` with `HasFiniteUse R a`: there exists a carrier `V` and law `R : Law P V`
where `a` has finite use, is enabled, and cannot fire from `FewInputValue R k` alone yet still
fails `ActivityBeyond R a (FewInputValue R k)` if and only if `k > 0`, `Tree P` is nonempty,
`a` has more than one port, and some distinct constructor `d ≠ a` has more than `k` ports.
This characterizes signatures admitting such a law, not every individual law on `P`. -/
theorem exists_delayed_input_iff {S : Type u} (P : S → Type u) (a : S) (k : Nat) :
    (∃ (V : Type u) (R : Law P V), HasFiniteUse R a ∧ Enabled (Possible R) a ∧
      ¬ CanUseValues R a (FewInputValue R k) ∧ ¬ ActivityBeyond R a (FewInputValue R k)) ↔
      0 < k ∧ Nonempty (Tree P) ∧ MorePorts P a 1 ∧ ∃ d, d ≠ a ∧ MorePorts P d k := by
  constructor
  · rintro ⟨V, R, hf, ha, hnoF, hnoAct⟩
    have hk : 0 < k := by
      cases k with
      | zero =>
        exact False.elim (hnoAct ((activityBeyond_origins_iff R a hf).mpr ⟨ha, hnoF⟩))
      | succ n =>
        exact Nat.zero_lt_succ n
    have ht : Nonempty (Tree P) := by
      rcases ha with ⟨f, _, _⟩
      exact ⟨.node a f⟩
    have hnoG : ¬ CanUseValues R a (ReachableValue (widthLaw R k)) := fun hcan =>
      hnoF (CanUseValues.mono hcan (fun _ hv => width_reachable_few hv))
    have hActG : ActivityBeyond R a (ReachableValue (widthLaw R k)) :=
      (activityBeyond_widthLaw_iff R a k hf).mpr ⟨ha, hnoG⟩
    have hActEmpty : ActivityBeyond R a (fun _ => False) :=
      hActG.antitone fun _ hfalse => False.elim hfalse
    have hports : MorePorts P a 1 := Classical.byContradiction fun hnot2 =>
      hnoAct (activityBeyond_of_atMostOnePort hnot2 hnoF hActEmpty)
    exact ⟨hk, ht, hports, other_wide_of_no_use ha hnoG⟩
  · rintro ⟨hk, ht, ha, d, hne, hd⟩
    exact exists_delayed_input hk ht ha hne hd

end Intrinsic.Formation
