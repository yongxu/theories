import ChainLifting
import RewiredCuts
import FiniteObstruction

/-!
# OneSource: Collapse of Diagram-Level and Fixed-Witness Gaps Under a Single Global Port

When the port signature `P : S → Type u` has at most one port occurrence across the entire
signature (`∀ i j : Sigma P, i = j`), every constructor has at most one port (so `FinitePorts P`
holds unconditionally): every node has at most one immediate prerequisite, while arbitrary
fan-out, shared ancestors, and infinite past diagrams are all permitted. Downstream finite
continuation constraints depend only on the consecutive step length of the unique ported
constructor `a` (`ChainFrom R a`), never assuming independent branches. Via
`lift_chain_of_one_port` from `ChainLifting`:

- `finitePorts_of_one_port`: every single-port signature satisfies `FinitePorts P`.
- `constant_extension_iff_of_one_port`: extending a feasible unfolding diagram `U` by a
  ported constructor `a` reading node `p` on all ports is feasible iff `.node a (fun _ => t p)`
  is tree-level `Possible R`, without any finite-output restriction.
- `priorAvailable_iff_redirected_of_one_port`: on any fixed well-founded opening
  `OpensAfter U R n p a s`, pre-occurrence availability `PriorAvailable U R n p a s` coincides
  with feasibility of the redirected extension `U.extend a (Diagram.redirect s n p)`.
- `Incompatible.robustChange` (imported from `FiniteObstruction.lean`, not defined here):
  derived from the stronger `Incompatible.finiteRobustChange` under `FinitePorts P` alone
  (without assuming a single global port, determinacy, or `FiniteOutputs R`), which yields a
  finite witness and drops via `FiniteRobustChange.robust` to `RobustChange R`.
- `robustChange_iff_incompatible_of_one_port`: run-robust redirection failure `RobustChange R`
  coincides with offer-level tree incompatibility `Incompatible R`, without determinacy or
  finite-output hypotheses.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

/-- A signature with at most one port occurrence globally has finite ports at every constructor. -/
theorem finitePorts_of_one_port {S : Type u} {P : S → Type u}
    (hP : ∀ i j : Sigma P, i = j) : FinitePorts P := by
  intro a
  by_cases hne : Nonempty (P a)
  · rcases hne with ⟨i₀⟩
    refine ⟨[i₀], fun i => ?_⟩
    rw [port_eq_of_one_port hP i₀ i]
    exact List.Mem.head []
  · exact ⟨[], fun i => False.elim (hne ⟨i⟩)⟩

section

variable {S V N : Type u} {P : S → Type u}

/-- Under a single global port occurrence, extending a feasible unfolding diagram `U` by a
ported constructor `a` reading node `p` is feasible if and only if `.node a (fun _ => t p)`
is possible as a standalone formation tree. -/
theorem constant_extension_iff_of_one_port (hP : ∀ i j : Sigma P, i = j) {a : S} (i : P a)
    {U : Diagram P N} {R : Law P V} {t : N → Tree P} (ht : U.Unfolds t) (hf : U.Feasible R)
    (p : N) :
    (U.extend a (fun _ => p)).Feasible R ↔ Possible R (.node a (fun _ => t p)) := by
  constructor
  · intro h
    rcases (U.extend_feasible_iff a (fun _ => p) R).mp h with ⟨x, hx, w, hw⟩
    exact ⟨w, (builds_node R a (fun _ => t p) w).mpr
      ⟨fun _ => x p, hw, fun _ => U.runs_builds ht hx p⟩⟩
  · rintro ⟨w, hw⟩
    rcases (builds_node R a (fun _ => t p) w).mp hw with ⟨g, hRg, hkids⟩
    have hg : g = fun _ => g i := funext fun j => congrArg g (port_eq_of_one_port hP i j)
    rw [hg] at hRg
    have hchain : ChainFrom R a (g i) 1 :=
      show ∃ w', R a (fun _ => g i) w' ∧ True from ⟨w, hRg, True.intro⟩
    rcases lift_chain_of_one_port hP i ht hf p (hkids i) hchain with ⟨x, hx, hx1⟩
    have hx1' : ∃ w', R a (fun _ => x p) w' ∧ True := hx1
    rcases hx1' with ⟨w', hw', _⟩
    exact (U.extend_feasible_iff a (fun _ => p) R).mpr ⟨x, hx, w', hw'⟩

/-- Under a single global port occurrence, for any fixed well-founded opening
`OpensAfter U R n p a s`, pre-occurrence availability `PriorAvailable U R n p a s` coincides
with feasibility of the redirected extension `U.extend a (Diagram.redirect s n p)`. -/
theorem priorAvailable_iff_redirected_of_one_port (hP : ∀ i j : Sigma P, i = j)
    {U : Diagram P N} {R : Law P V} {n p : N} {a : S} {s : P a → N}
    (hw : WellFounded U.Earlier) (h : OpensAfter U R n p a s) :
    PriorAvailable U R n p a s ↔ (U.extend a (Diagram.redirect s n p)).Feasible R := by
  rcases (opensAfter_iff U R n p a s hw).mp h with ⟨hmax, hpn, ⟨i, hi⟩, hfeas⟩
  have hf : U.Feasible R := by
    rcases (U.extend_feasible_iff a s R).mp hfeas with ⟨x₀, hx₀, _⟩
    exact ⟨x₀, hx₀⟩
  have hs : ∀ j : P a, s j = n :=
    fun j => (congrArg s (port_eq_of_one_port hP i j)).trans hi
  have hred : Diagram.redirect s n p = fun _ => p :=
    funext fun j => Diagram.redirect_eq s p (hs j)
  constructor
  · rintro ⟨x, hx, z, hz⟩
    have hargs : (fun j => x (Diagram.redirect s n p j)) = fun _ => x p :=
      funext fun j => congrArg x (Diagram.redirect_eq s p (hs j))
    rw [hargs] at hz
    rcases U.unfolds_iff.mpr hw with ⟨t, ht⟩
    have hclosed : U.Closed (fun m => m ≠ n) := fun m _ j hEq => hmax m ⟨j, hEq⟩
    let p' : {m : N // m ≠ n} := ⟨p, hpn⟩
    let U' : Diagram P {m : N // m ≠ n} := U.restrict hclosed p'
    have ht' : U'.Unfolds (fun m => t m.val) := fun m => ht m.val
    have hx' : U'.Runs R (fun m => x m.val) := fun m => hx m.val m.property
    have hbp : Builds R (t p) (x p) := U'.runs_builds ht' hx' p'
    have hpos : Possible R (.node a (fun _ => t p)) :=
      ⟨z, (builds_node R a (fun _ => t p) z).mpr ⟨fun _ => x p, hz, fun _ => hbp⟩⟩
    rw [hred]
    exact (constant_extension_iff_of_one_port hP i ht hf p).mpr hpos
  · exact PriorAvailable.of_redirected

end

section

variable {S V : Type u} {P : S → Type u}

/-- Under a single global port occurrence, run-robust redirection failure `RobustChange R`
is equivalent to offer-level tree incompatibility `Incompatible R`, without determinacy or
finite-output assumptions. -/
theorem robustChange_iff_incompatible_of_one_port (hP : ∀ i j : Sigma P, i = j) (R : Law P V) :
    RobustChange R ↔ Incompatible R := by
  constructor
  · rintro ⟨M, U, n, p, a, s, hw, _, _, ⟨i, hi⟩, hfeas, hnfeas⟩
    rcases U.unfolds_iff.mpr hw with ⟨t, ht⟩
    rcases (U.extend_feasible_iff a s R).mp hfeas with ⟨x, hx, z, hz⟩
    have hf : U.Feasible R := ⟨x, hx⟩
    have hpos_p : Possible R (t p) := ⟨x p, U.runs_builds ht hx p⟩
    have hen_a : Enabled (Possible R) a :=
      ⟨fun j => t (s j), z,
        (builds_node R a (fun j => t (s j)) z).mpr
          ⟨fun j => x (s j), hz, fun j => U.runs_builds ht hx (s j)⟩⟩
    have hs : ∀ j : P a, s j = n :=
      fun j => (congrArg s (port_eq_of_one_port hP i j)).trans hi
    have hred : Diagram.redirect s n p = fun _ => p :=
      funext fun j => Diagram.redirect_eq s p (hs j)
    rw [hred] at hnfeas
    have hnotpos : ¬ Possible R (.node a (fun _ => t p)) := fun hpos =>
      hnfeas ((constant_extension_iff_of_one_port hP i ht hf p).mpr hpos)
    refine (incompatible_iff_not_free R).mpr fun hfree => ?_
    exact hnotpos (hfree a hen_a (fun _ => t p) (fun _ => hpos_p))
  · intro hinc
    exact hinc.robustChange (finitePorts_of_one_port hP)

end

end Intrinsic.Formation
