import RewiredCuts
import FinitePrior

/-!
# Essential: Universal Pre-Occurrence Irreplaceability Across All Earlier Sources

Strengthens single-source pre-occurrence redirection failure (`¬ PriorAvailable U R n p a s`) to
universal irreplaceability across the entire nonempty earlier cut `A = U \ {n}`:

- **Uniform single-source replacement:** for each candidate older node `q ≠ n` in `A`, every port
  of `a` that reads `n` is uniformly redirected to that same `q` (`Diagram.redirect s n q`). This
  does *not* allow different `n`-reading ports of `a` to pick distinct earlier nodes `q_i`, nor
  does it permit arbitrarily rewiring non-`n` input ports of `a`.
- **Nonempty earlier cut with side branches preserved:** `OpensAfter U R n p a s` ensures `n` is
  maximal in `U`, `A = U \ {n}` is nonempty (witnessed by `p ≠ n`), and `s` reads `n` on at least
  one port. All remaining constraints of `U` on `A` — including arbitrary side branches alongside
  the prerequisites of `n` — as well as all non-`n` wirings of `a` are kept intact.
- **Independent vs. fixed earlier-cut runs:**
  - `Essential R` requires that for every `q ≠ n`, `¬ PriorAvailable U R n q a s` — allowing a
    fresh legal `R`-run on the entire earlier cut `A` to be chosen independently for each attempted
    replacement `q`.
  - `FixedEssential R` tests all replacements `q ≠ n` against a single fixed `R`-run `x` of `U`.
  - `FiniteEssential R` additionally requires `U`'s node carrier to be finitely covered
    (`Covered (fun _ : M => True)`), which coincides on well-founded diagrams with empty-cut
    reachability (`ReachableOpening`).
- **Port-mask decomposition:** `fillInputs`, `Accepts`, `redirect_fillInputs`, and `split_wiring`
  factor any wiring `s` reading `n` into a nonempty mask `W : I → Prop` of `n`-ports and a
  background wiring `b : I → X` avoiding `n`, separating the uniformly redirected ports from the
  preserved ports purely in terms of `R`'s generated closure.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V N : Type u} {P : S → Type u}

/-- Some opening in a nonempty earlier past, with no *single* older node able to replace all reads of the last occurrence, even allowing a fresh legal run of that earlier past for each attempted replacement. -/
def Essential (R : Law P V) : Prop :=
  ∃ (M : Type u) (U : Diagram P M) (n p : M) (a : S) (s : P a → M),
    WellFounded U.Earlier ∧ OpensAfter U R n p a s ∧
    ∀ q : M, q ≠ n → ¬ PriorAvailable U R n q a s

/-- Fixed-run counterpart of `Essential R`: on some well-founded diagram `U` with an opening
`OpensAfter U R n p a s`, a single valid `R`-run `x` of `U` allows `a` to fire from `s`, yet
blocks `a` whenever all `n`-reading ports of `s` are uniformly redirected to any single earlier
node `q ≠ n` (keeping all other ports of `a` and all side branches of `U` fixed). -/
def FixedEssential (R : Law P V) : Prop :=
  ∃ (M : Type u) (U : Diagram P M) (n p : M) (a : S) (s : P a → M),
    WellFounded U.Earlier ∧ OpensAfter U R n p a s ∧
      ∃ x : M → V, U.Runs R x ∧ (∃ w, R a (fun i => x (s i)) w) ∧
        ∀ q : M, q ≠ n → ¬ ∃ w, R a (fun i => x (Diagram.redirect s n q i)) w

/-- Finite-diagram counterpart of `Essential R`, requiring the carrier of `U` to be finitely
covered (`Covered (fun _ : M => True)`). -/
def FiniteEssential (R : Law P V) : Prop :=
  ∃ (M : Type u) (U : Diagram P M) (n p : M) (a : S) (s : P a → M),
    WellFounded U.Earlier ∧ Covered (fun _ : M => True) ∧ OpensAfter U R n p a s ∧
    ∀ q : M, q ≠ n → ¬ PriorAvailable U R n q a s

/-- Uniformly fill every port in the mask `W` with `v`, while preserving the background map `b` on
all ports outside `W`. -/
noncomputable def fillInputs {I X : Type u} (W : I → Prop) (b : I → X) (v : X) : I → X :=
  open Classical in fun i => if W i then v else b i

/-- Constructor `a` can fire under `R` when its `W`-masked input ports are uniformly supplied with
value `v` and its remaining ports keep the background values `b`. -/
def Accepts (R : Law P V) (a : S) (W : P a → Prop) (b : P a → V) (v : V) : Prop :=
  ∃ w, R a (fillInputs W b v) w

/-- On a port belonging to `W`, `fillInputs W b v` returns `v`. -/
theorem fillInputs_of_mem {I X : Type u} {W : I → Prop} {i : I} (hi : W i)
    (b : I → X) (v : X) : fillInputs W b v i = v := by
  unfold fillInputs
  exact if_pos hi

/-- On a port outside `W`, `fillInputs W b v` returns the background value `b i`. -/
theorem fillInputs_of_not_mem {I X : Type u} {W : I → Prop} {i : I} (hi : ¬W i)
    (b : I → X) (v : X) : fillInputs W b v i = b i := by
  unfold fillInputs
  exact if_neg hi

/-- Post-composing `fillInputs W b v` with `f` commutes with filling `f v` over `f ∘ b`. -/
theorem fillInputs_map {I X Y : Type u} (W : I → Prop) (b : I → X) (v : X) (f : X → Y) :
    (fun i => f (fillInputs W b v i)) = fillInputs W (fun i => f (b i)) (f v) := by
  funext i
  rcases Classical.em (W i) with hi | hi
  · rw [fillInputs_of_mem hi b v, fillInputs_of_mem hi (fun j => f (b j)) (f v)]
  · rw [fillInputs_of_not_mem hi b v, fillInputs_of_not_mem hi (fun j => f (b j)) (f v)]

/-- When the background wiring `b` avoids `n`, redirecting all `n`-ports of `fillInputs W b n` to
`q` simply replaces the uniform masked input `n` by `q`. -/
theorem redirect_fillInputs {I X : Type u} (W : I → Prop) (b : I → X) {n : X}
    (hb : ∀ i, b i ≠ n) (q : X) :
    Diagram.redirect (fillInputs W b n) n q = fillInputs W b q := by
  funext i
  rcases Classical.em (W i) with hi | hi
  · have hmem : fillInputs W b n i = n := fillInputs_of_mem hi b n
    rw [Diagram.redirect_eq (fillInputs W b n) q hmem, fillInputs_of_mem hi b q]
  · have hnot : fillInputs W b n i = b i := fillInputs_of_not_mem hi b n
    have hne : fillInputs W b n i ≠ n := by
      rw [hnot]
      exact hb i
    rw [Diagram.redirect_ne (fillInputs W b n) q hne, hnot, fillInputs_of_not_mem hi b q]

/-- Any wiring `s` reading `n` on at least one port (with a distinct alternative `p ≠ n`) splits
into a nonempty mask `W i := (s i = n)` and an `n`-avoiding background wiring
`b := Diagram.redirect s n p` such that `s = fillInputs W b n`. -/
theorem split_wiring {I X : Type u} (s : I → X) {n p : X} (hp : p ≠ n) (hs : ∃ i, s i = n) :
    ∃ (W : I → Prop) (b : I → X), (∃ i, W i) ∧ (∀ i, b i ≠ n) ∧ s = fillInputs W b n := by
  refine ⟨fun i => s i = n, Diagram.redirect s n p, hs, ?_, ?_⟩
  · intro i
    rcases Classical.em (s i = n) with hi | hi
    · rw [Diagram.redirect_eq s p hi]
      exact hp
    · rw [Diagram.redirect_ne s p hi]
      exact hi
  · funext i
    rcases Classical.em (s i = n) with hi | hi
    · rw [fillInputs_of_mem (W := fun j => s j = n) hi (Diagram.redirect s n p) n]
      exact hi
    · rw [fillInputs_of_not_mem (W := fun j => s j = n) hi (Diagram.redirect s n p) n]
      exact (Diagram.redirect_ne s p hi).symm

/-- Every finite-diagram essential opening is in particular an `Essential` opening. -/
theorem FiniteEssential.essential {R : Law P V} (h : FiniteEssential R) : Essential R := by
  rcases h with ⟨M, U, n, p, a, s, hw, _, hopens, hno⟩
  exact ⟨M, U, n, p, a, s, hw, hopens, hno⟩

/-- Universal pre-occurrence irreplaceability implies single-source `RobustChange R`, specializing
to the witnessed distinct earlier node `p ≠ n`. -/
theorem Essential.robust {R : Law P V} (h : Essential R) : RobustChange R := by
  rcases h with ⟨M, U, n, p, a, s, hw, hopens, hno⟩
  rcases (opensAfter_iff U R n p a s hw).mp hopens with ⟨_, hpn, _, _⟩
  exact (robustChange_iff_prior R).mpr ⟨M, U, n, p, a, s, hw, hopens, hno p hpn⟩

/-- Universal pre-occurrence irreplaceability implies fixed-run universal irreplaceability on any
witnessing run of the feasible extension `U.extend a s`. -/
theorem Essential.fixed {R : Law P V} (h : Essential R) : FixedEssential R := by
  rcases h with ⟨M, U, n, p, a, s, hw, hopens, hno⟩
  rcases (opensAfter_iff U R n p a s hw).mp hopens with ⟨_, _, _, hfeas⟩
  rcases (U.extend_feasible_iff a s R).mp hfeas with ⟨x, hx, hwit⟩
  refine ⟨M, U, n, p, a, s, hw, hopens, x, hx, hwit, fun q hqn hq => ?_⟩
  exact hno q hqn ⟨x, fun m _ => hx m, hq⟩

/-- Fixed-run universal irreplaceability implies single-source `FixedChange R`, specializing to
the witnessed distinct earlier node `p ≠ n`. -/
theorem FixedEssential.fixedChange {R : Law P V} (h : FixedEssential R) : FixedChange R := by
  rcases h with ⟨M, U, n, p, a, s, hw, hopens, x, hx, hwit, hno⟩
  rcases (opensAfter_iff U R n p a s hw).mp hopens with ⟨_, hpn, _, _⟩
  exact (fixedChange_iff_opening R).mpr ⟨M, U, n, p, a, s, hw, hopens, x, hx, hwit, hno p hpn⟩

/-- Under a determinate law `R`, allowing an independent fresh run of `U \ {n}` for each
attempted single-source replacement `q ≠ n` coincides with testing every `q ≠ n` against the
unique fixed run of `U`. -/
theorem essential_iff_fixedEssential {R : Law P V} (hd : Determinate R) :
    Essential R ↔ FixedEssential R := by
  constructor
  · exact Essential.fixed
  · rintro ⟨M, U, n, p, a, s, hw, hopens, x, hx, _, hno⟩
    rcases (opensAfter_iff U R n p a s hw).mp hopens with ⟨hmax, _, hsi, hfeas⟩
    refine ⟨M, U, n, p, a, s, hw, hopens, fun q hqn hprior => ?_⟩
    have hopens_q : OpensAfter U R n q a s :=
      (opensAfter_iff U R n q a s hw).mpr ⟨hmax, hqn, hsi, hfeas⟩
    have hred : (U.extend a (Diagram.redirect s n q)).Feasible R :=
      (priorAvailable_iff_redirected_of_determinate hw hopens_q hd).mp hprior
    rcases (U.extend_feasible_iff a (Diagram.redirect s n q) R).mp hred with ⟨y, hy, hzy⟩
    have hyx : y = x := U.runs_unique_of_determinate hw hd hy hx
    rw [hyx] at hzy
    exact hno q hqn hzy

/-- `FiniteEssential R` holds if and only if some well-founded diagram witness has an
empty-cut-reachable opening `ReachableOpening U R n p a s` for which no single earlier node
`q ≠ n` is prior-available to replace all `n`-reads of `s`. -/
theorem finiteEssential_iff_reachable (R : Law P V) :
    FiniteEssential R ↔
      ∃ (M : Type u) (U : Diagram P M) (n p : M) (a : S) (s : P a → M),
        WellFounded U.Earlier ∧ ReachableOpening U R n p a s ∧
        ∀ q : M, q ≠ n → ¬ PriorAvailable U R n q a s := by
  constructor
  · rintro ⟨M, U, n, p, a, s, hw, hcov, hopens, hno⟩
    exact ⟨M, U, n, p, a, s, hw, (reachableOpening_iff hw).mpr ⟨hcov, hopens⟩, hno⟩
  · rintro ⟨M, U, n, p, a, s, hw, hreach, hno⟩
    rcases (reachableOpening_iff hw).mp hreach with ⟨hcov, hopens⟩
    exact ⟨M, U, n, p, a, s, hw, hcov, hopens, hno⟩

end Intrinsic.Formation
