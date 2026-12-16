import WidthPool
import EssentialLimit

/-!
# NeedsWidth: Historical Input-Width Requirement for Enabling an Activity

For an arbitrary fixed formation law `R : Law P V`, this module characterizes when
enabling a target activity `a : S` (outside the prior diagram `D`) requires at least
one step with strictly more than `k` distinct input values somewhere in the causal
history feeding `a`:

- `NeedsWidth R a k` states that in every well-founded `R`-run `x` and wiring `s`
  enabling `a`, at least one node `m` in the prerequisite cone `Cone D (s i)` of some
  actual input `s i` (including `s i` itself, not an unrelated node elsewhere in `D`)
  receives strictly more than `k` distinct input values. The witnessing port `i` and
  node `m` may vary with the run and wiring. It holds vacuously when `Enabled (Possible R) a`
  fails.
- `needsWidth_iff` proves `NeedsWidth R a k ↔ ¬ CanUseValues R a (ReachableValue (widthLaw R k))`
  without finiteness assumptions.
- `activityBeyond_widthLaw_iff`, `activityBeyond_origins_iff`, and
  `activityBeyond_iff_needsWidth` connect `NeedsWidth R a k` to `ActivityBeyond` via
  `enabled_has_seed` and `width_pool`; `HasFiniteUse R a` is used only to construct
  `ActivityBeyond` from `Enabled (Possible R) a` and the negative-use hypothesis.

Scope note: `NeedsWidth` only forces a `> k`-width step somewhere in the prerequisite
cone of an actual input of `a`; it does not say that the final enabling node `n`
itself must have `> k` distinct inputs, nor does it treat arbitrary nodes of `D` as
ancestors of `a`. For a witness of `ActivityBeyond R a (FewInputValue R k)`, the
specific `n` does exceed `k`, by `cannot_start_before_ne` and `not_few_width`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V : Type u} {P : S → Type u} {R : Law P V} {a : S}

private theorem width_reachable_implies_reachable {k : Nat} {v : V}
    (hv : ReachableValue (widthLaw R k) v) : ReachableValue R v := by
  rcases (width_reachable_iff R k v).mp hv with ⟨_, U, x, hw, hx, hroot, _⟩
  have hclosed : U.Closed (fun _ => True) := fun _ _ _ => True.intro
  have hxOn : U.RunsOn R (fun _ => True) x := fun m _ => hx m
  exact present_reachable hw hclosed hxOn ⟨U.root, True.intro, hroot⟩

/-- Any activity `a` enabled under `Possible R` witnesses at least one zero-input seed
value `FewInputValue R 0 v`. -/
theorem enabled_has_seed (ha : Enabled (Possible R) a) : ∃ v, FewInputValue R 0 v := by
  rcases ha with ⟨_, _, hbuild⟩
  rcases exists_leaf_step_of_builds hbuild with ⟨d, g, v, hd, hR⟩
  exact ⟨v, (fewInputValue_zero_iff R v).mpr ⟨d, g, hd, hR⟩⟩

/-- Under `HasFiniteUse R a`, `ActivityBeyond R a (ReachableValue (widthLaw R k))` holds
if and only if `a` is enabled and cannot fire from `widthLaw R k`-reachable values alone. -/
theorem activityBeyond_widthLaw_iff (R : Law P V) (a : S) (k : Nat) (hf : HasFiniteUse R a) :
    ActivityBeyond R a (ReachableValue (widthLaw R k)) ↔
      Enabled (Possible R) a ∧ ¬ CanUseValues R a (ReachableValue (widthLaw R k)) := by
  constructor
  · intro h
    rcases h.necessary_onset with ⟨hen, hnot, _⟩
    exact ⟨hen, hnot⟩
  · rintro ⟨hen, hnot⟩
    rcases enabled_has_seed hen with ⟨v, hv⟩
    have hpool : RealizesPool R (ReachableValue (widthLaw R k)) :=
      width_pool R k ⟨v, width_reachable_of_seed hv k⟩
    exact (activityBeyond_iff_of_realizesPool hf hpool).mpr ⟨hen, hnot⟩

/-- Specialization of `activityBeyond_widthLaw_iff` to `k = 0`: under `HasFiniteUse R a`,
`ActivityBeyond R a (FewInputValue R 0)` holds iff `a` is enabled and cannot fire from
zero-input origin values alone. -/
theorem activityBeyond_origins_iff (R : Law P V) (a : S) (hf : HasFiniteUse R a) :
    ActivityBeyond R a (FewInputValue R 0) ↔
      Enabled (Possible R) a ∧ ¬ CanUseValues R a (FewInputValue R 0) := by
  have hEq : ReachableValue (widthLaw R 0) = FewInputValue R 0 :=
    funext fun v => propext (width_zero_iff R v)
  rw [← hEq]
  exact activityBeyond_widthLaw_iff R a 0 hf

/-- Every well-founded `R`-run `x` and wiring `s` enabling `a` (outside `D`) must contain
at least one step `m` with strictly more than `k` distinct input values inside the
prerequisite cone `Cone D (s i)` of some actual input `s i` (including `s i` itself, not
an unrelated branch). The witnessing port `i` and node `m` may vary with the run and
wiring; this holds vacuously when `Enabled (Possible R) a` fails, and does not require
the final enabling node itself to exceed width `k`. -/
def NeedsWidth (R : Law P V) (a : S) (k : Nat) : Prop :=
  ∀ (M : Type u) (D : Diagram P M) (x : M → V) (s : P a → M), WellFounded D.Earlier →
    D.Runs R x → (∃ w, R a (fun i => x (s i)) w) →
      ∃ (i : P a) (m : M), Cone D (s i) m ∧ ¬ AtMostInputs k (fun j => x (D.src m j))

/-- `NeedsWidth R a k` holds if and only if `a` cannot fire using only values reachable
under `widthLaw R k`. -/
theorem needsWidth_iff (R : Law P V) (a : S) (k : Nat) :
    NeedsWidth R a k ↔ ¬ CanUseValues R a (ReachableValue (widthLaw R k)) := by
  constructor
  · intro hneeds hcan
    have hcanR : CanUseValues R a (ReachableValue R) :=
      CanUseValues.mono hcan (fun _ hv => width_reachable_implies_reachable hv)
    have hen : Enabled (Possible R) a := (canUseValues_iff_enabled R a).mp hcanR
    rcases enabled_has_seed hen with ⟨v₀, hv₀⟩
    have hv₀k : ReachableValue (widthLaw R k) v₀ := width_reachable_of_seed hv₀ k
    rcases (reachableValue_iff (widthLaw R k) v₀).mp hv₀k with ⟨_, ht₀⟩
    rcases certificate_of_builds ht₀ with ⟨o, _⟩
    let D : Diagram P (Certificate (widthLaw R k)) := catalogue o
    let x : Certificate (widthLaw R k) → V := Sigma.fst
    have hwD : WellFounded D.Earlier := catalogue_wf o
    have hrunsW : D.Runs (widthLaw R k) x := catalogue_runs o
    have hrunsR : D.Runs R x := fun c => (hrunsW c).1
    have hpres : CanUseValues R a (Present x (fun _ => True)) := by
      refine CanUseValues.mono hcan fun v hv => ?_
      rcases (reachableValue_iff (widthLaw R k) v).mp hv with ⟨_, ht⟩
      rcases certificate_of_builds ht with ⟨c, hc⟩
      exact ⟨c, True.intro, hc⟩
    rcases (canUseValues_present_iff R a x (fun _ => True)).mp hpres with ⟨s, _, hok⟩
    rcases hneeds (Certificate (widthLaw R k)) D x s hwD hrunsR hok with ⟨_, m, _, hwide⟩
    exact hwide (hrunsW m).2
  · intro hnot M D x s hw hruns hok
    exact Classical.byContradiction fun hno => by
      have hall : ∀ (i : P a) (m : M), Cone D (s i) m →
          AtMostInputs k (fun j => x (D.src m j)) := fun i m hm =>
        Classical.byContradiction fun hwide => hno ⟨i, m, hm, hwide⟩
      have hreach : ∀ i : P a, ReachableValue (widthLaw R k) (x (s i)) := fun i => by
        have hrunsCone : D.RunsOn (widthLaw R k) (Cone D (s i)) x :=
          fun m hm => ⟨hruns m, hall i m hm⟩
        exact present_reachable hw (closed_cone D (s i)) hrunsCone
          ⟨s i, mem_cone_self D (s i), rfl⟩
      rcases hok with ⟨w, hwR⟩
      exact hnot ⟨w, ⟨fun i => x (s i), hwR, hreach⟩⟩

/-- Under `HasFiniteUse R a`, `ActivityBeyond R a (ReachableValue (widthLaw R k))` is
equivalent to `a` being enabled and satisfying `NeedsWidth R a k` (requiring at least one
`> k`-width step in some actual input's prerequisite cone in every enabling run, rather
than requiring the final opening node `n` itself to have `> k` distinct inputs). -/
theorem activityBeyond_iff_needsWidth (R : Law P V) (a : S) (k : Nat) (hf : HasFiniteUse R a) :
    ActivityBeyond R a (ReachableValue (widthLaw R k)) ↔
      Enabled (Possible R) a ∧ NeedsWidth R a k :=
  ⟨fun h =>
      let ⟨hen, hnot⟩ := (activityBeyond_widthLaw_iff R a k hf).mp h
      ⟨hen, (needsWidth_iff R a k).mpr hnot⟩,
    fun ⟨hen, hneeds⟩ =>
      (activityBeyond_widthLaw_iff R a k hf).mpr ⟨hen, (needsWidth_iff R a k).mp hneeds⟩⟩

end Intrinsic.Formation
