import EssentialInputs
import EarlierChoice
import PortBoundary

/-!
# JointNovelty: Joint Irreplaceability Despite Full Pointwise Interchangeability

This module establishes the exact cross-law signature boundary for `DistinguishesSource`:

- `exists_joint_novelty`: whenever `Tree P` is nonempty and some constructor `a` has two
  distinct ports `i ≠ j`, the parameterized boolean law `nonConstLaw P` (permitting any
  output whenever inputs are non-constant at multi-port constructors, and unconstrained at
  constructors with at most one port) has `FiniteOutputs`, makes every pair of values
  pointwise interchangeable (`∀ v w, Relabels R v w`) via identity and boolean negation
  simulations, builds every formation tree at every value (`∀ t v, Builds R t v`), and
  still admits a finitely covered well-founded opening that no single earlier node can
  replace (`FiniteEssential R`), constructed via `finiteEssential_of_prior` on a
  single-leaf prior diagram.
- `universal_distinguishesSource_iff`: across all carriers `V : Type u` and laws
  `R : Law P V`, `DistinguishesSource R` holds universally if and only if every constructor
  has at most one port whenever `Tree P` is nonempty
  (`Nonempty (Tree P) → ∀ a (i j : P a), i = j`).

Scope note: `nonConstLaw P` is a parameterized signature-level counterexample refuting the
universal implication across all laws on `P`; it does not claim that every individual law
on a multi-port signature fails `DistinguishesSource`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

private theorem covered_ulift_bool : Covered (fun _ : ULift.{u} Bool => True) := by
  refine ⟨[ULift.up false, ULift.up true], fun v _ => ?_⟩
  cases v with
  | up b =>
    cases b with
    | false => exact List.Mem.head [ULift.up true]
    | true => exact List.Mem.tail (ULift.up false) (List.Mem.head [])

/-- Parameterized law on `ULift.{u} Bool`: outputs are arbitrary, while inputs must be
non-constant on every constructor possessing two distinct ports. -/
private def nonConstLaw {S : Type u} (P : S → Type u) : Law P (ULift.{u} Bool) :=
  fun d g _ => (∀ k l : P d, k = l) ∨ ∃ k l : P d, g k ≠ g l

private def flipBool (v : ULift.{u} Bool) : ULift.{u} Bool :=
  ULift.up (Bool.not v.down)

private theorem flipBool_inj {x y : ULift.{u} Bool} (h : flipBool x = flipBool y) : x = y := by
  rcases x with ⟨b₁⟩
  rcases y with ⟨b₂⟩
  cases b₁ <;> cases b₂
  · rfl
  · have h' : true = false := congrArg ULift.down h
    cases h'
  · have h' : false = true := congrArg ULift.down h
    cases h'
  · rfl

private theorem simulates_flip {S : Type u} (P : S → Type u) :
    Simulates (nonConstLaw P) (nonConstLaw P) (fun x y => y = flipBool x) := by
  intro d f g v hR hfg
  refine ⟨flipBool v, ?_, rfl⟩
  rcases hR with hsub | ⟨k, l, hne⟩
  · exact Or.inl hsub
  · refine Or.inr ⟨k, l, fun hEq => hne ?_⟩
    rw [hfg k, hfg l] at hEq
    exact flipBool_inj hEq

private theorem relabels_nonConstLaw {S : Type u} (P : S → Type u)
    (v w : ULift.{u} Bool) : Relabels (nonConstLaw P) v w := by
  rcases v with ⟨bv⟩
  rcases w with ⟨bw⟩
  cases bv <;> cases bw
  · exact relabels_refl (nonConstLaw P) (ULift.up false)
  · exact (relabels_iff_simulates (nonConstLaw P) (ULift.up false) (ULift.up true)).mpr
      ⟨fun x y => y = flipBool x, simulates_flip P, rfl⟩
  · exact (relabels_iff_simulates (nonConstLaw P) (ULift.up true) (ULift.up false)).mpr
      ⟨fun x y => y = flipBool x, simulates_flip P, rfl⟩
  · exact relabels_refl (nonConstLaw P) (ULift.up true)

private theorem builds_nonConstLaw {S : Type u} (P : S → Type u) :
    ∀ (t : Tree P) (v : ULift.{u} Bool), Builds (nonConstLaw P) t v := by
  intro t
  induction t with
  | node d kids ih =>
    intro v
    rcases Classical.em (∀ k l : P d, k = l) with hsub | hnot
    · exact (builds_node (nonConstLaw P) d kids v).mpr
        ⟨fun _ => ULift.up false, Or.inl hsub, fun k => ih k (ULift.up false)⟩
    · have hex : ∃ k l : P d, k ≠ l :=
        Classical.byContradiction fun hno =>
          hnot fun k l => Classical.byContradiction fun hkl => hno ⟨k, l, hkl⟩
      rcases hex with ⟨k₀, l₀, hkl⟩
      let g : P d → ULift.{u} Bool :=
        fillInputs (fun k => k = k₀) (fun _ => ULift.up false) (ULift.up true)
      refine (builds_node (nonConstLaw P) d kids v).mpr
        ⟨g, Or.inr ⟨k₀, l₀, ?_⟩, fun k => ih k (g k)⟩
      have hk : g k₀ = ULift.up true :=
        fillInputs_of_mem (W := fun k => k = k₀) rfl (fun _ => ULift.up false) (ULift.up true)
      have hl : g l₀ = ULift.up false :=
        fillInputs_of_not_mem (W := fun k => k = k₀) hkl.symm
          (fun _ => ULift.up false) (ULift.up true)
      intro hEq
      have hbad : true = false := congrArg ULift.down (hk.symm.trans (hEq.trans hl))
      cases hbad

private theorem finiteEssential_nonConstLaw {S : Type u} {P : S → Type u}
    (ht : Nonempty (Tree P)) {a : S} {i j : P a} (hne : i ≠ j) :
    FiniteEssential (nonConstLaw P) := by
  rcases exists_leaf ht with ⟨b, hb⟩
  let D : Diagram P PUnit.{u + 1} := {
    root := PUnit.unit
    op := fun _ => b
    src := fun _ k => False.elim (hb k)
  }
  have hw : WellFounded D.Earlier :=
    WellFounded.intro fun m =>
      Acc.intro m fun _ h => by
        rcases h with ⟨k, _⟩
        exact False.elim (hb k)
  have hfin : Covered (fun _ : PUnit.{u + 1} => True) := by
    refine ⟨[PUnit.unit], fun m _ => ?_⟩
    cases m
    exact List.Mem.head []
  let bg : P a → PUnit.{u + 1} := fun _ => PUnit.unit
  let u : P b → PUnit.{u + 1} := fun k => False.elim (hb k)
  let x : PUnit.{u + 1} → ULift.{u} Bool := fun _ => ULift.up false
  have hx : D.Runs (nonConstLaw P) x := fun _ => Or.inl fun k _ => False.elim (hb k)
  have hv : nonConstLaw P b (fun k => x (u k)) (ULift.up true) :=
    Or.inl fun k _ => False.elim (hb k)
  have hok : Accepts (nonConstLaw P) a (fun k => k = i) (fun k => x (bg k)) (ULift.up true) := by
    refine ⟨ULift.up false, Or.inr ⟨i, j, ?_⟩⟩
    have hi : fillInputs (fun k => k = i) (fun k => x (bg k)) (ULift.up true) i = ULift.up true :=
      fillInputs_of_mem (W := fun k => k = i) rfl (fun k => x (bg k)) (ULift.up true)
    have hj : fillInputs (fun k => k = i) (fun k => x (bg k)) (ULift.up true) j = ULift.up false :=
      fillInputs_of_not_mem (W := fun k => k = i) hne.symm (fun k => x (bg k)) (ULift.up true)
    intro hEq
    have hcontra : true = false := congrArg ULift.down (hi.symm.trans (hEq.trans hj))
    cases hcontra
  have hbad : ∀ y : PUnit.{u + 1} → ULift.{u} Bool, D.Runs (nonConstLaw P) y →
      ∀ q : PUnit.{u + 1},
        ¬ Accepts (nonConstLaw P) a (fun k => k = i) (fun k => y (bg k)) (y q) := by
    intro y _ q hacc
    cases q
    rcases hacc with ⟨_, hsub | ⟨k, l, hkl⟩⟩
    · exact hne (hsub i j)
    · have hconst : ∀ m : P a,
          fillInputs (fun r => r = i) (fun r => y (bg r)) (y PUnit.unit) m = y PUnit.unit := by
        intro m
        rcases Classical.em (m = i) with hm | hm
        · exact fillInputs_of_mem (W := fun r => r = i) hm (fun r => y (bg r)) (y PUnit.unit)
        · exact fillInputs_of_not_mem (W := fun r => r = i) hm (fun r => y (bg r)) (y PUnit.unit)
      exact hkl ((hconst k).trans (hconst l).symm)
  exact finiteEssential_of_prior (a := a) (W := fun k => k = i) hw hfin ⟨i, rfl⟩ bg u hx hv hok hbad

/-- Whenever `Tree P` is nonempty and some constructor `a` has two distinct ports `i ≠ j`,
there is a finite-output local law over `ULift.{u} Bool` under which every pair of values is
pointwise `Relabels`-interchangeable and every formation tree builds every value, yet a finite
well-founded opening still occurs that no single earlier node can replace (`FiniteEssential R`). -/
theorem exists_joint_novelty {S : Type u} {P : S → Type u} (ht : Nonempty (Tree P))
    {a : S} {i j : P a} (hne : i ≠ j) :
    ∃ R : Law P (ULift.{u} Bool), FiniteOutputs R ∧
      (∀ v w, Relabels R v w) ∧ (∀ t v, Builds R t v) ∧ FiniteEssential R :=
  ⟨nonConstLaw P,
    finiteOutputs_of_covered covered_ulift_bool,
    relabels_nonConstLaw P,
    builds_nonConstLaw P,
    finiteEssential_nonConstLaw ht hne⟩

/-- Exact universal cross-law signature boundary for `DistinguishesSource`:
universal pre-occurrence irreplaceability forces single-source substitutability separation
(`¬ Relabels R (x n) (x q)`) across every carrier `V : Type u` and law `R : Law P V`
if and only if, whenever `Tree P` is nonempty, every constructor has at most one port. -/
theorem universal_distinguishesSource_iff {S : Type u} (P : S → Type u) :
    (∀ (V : Type u) (R : Law P V), DistinguishesSource R) ↔
      (Nonempty (Tree P) → ∀ a (i j : P a), i = j) := by
  constructor
  · intro hall ht a i j
    apply Classical.byContradiction
    intro hne
    rcases exists_joint_novelty ht hne with ⟨R, _, hrel, _, hfin⟩
    rcases hfin.essential with ⟨M, U, n, p, a', s, hw, hopens, hno⟩
    rcases (opensAfter_iff U R n p a' s hw).mp hopens with ⟨_, hpn, _, hfeas⟩
    rcases (U.extend_feasible_iff a' s R).mp hfeas with ⟨x, hx, hfire⟩
    exact hall (ULift.{u} Bool) R M U n p a' s hw hopens hno x hx hfire p hpn
      (hrel (x n) (x p))
  · intro hsub V R
    rcases Classical.em (Nonempty (Tree P)) with ht | hnt
    · exact ((universal_coherent_iff P).mpr (hsub ht) V R).distinguishesSource
    · intro _ U _ _ _ _ hw
      rcases U.unfolds_iff.mpr hw with ⟨t, _⟩
      exact False.elim (hnt ⟨t U.root⟩)

end Intrinsic.Formation
