import WidthBoundary
import OneSourceBoundary

/-!
# SeedBoundary: Exact Zero-Input (`k = 0`) Signature Boundary for Essential Openings Beyond Seeds

Completes the signature-level characterization of `EssentialBeyond R (FewInputValue R k)` at the
zero-input boundary `k = 0` (excluding values producible directly by portless constructors):

- `essential_no_edges_of_one_port`: under at most one global port occurrence
  (`∀ i j : Sigma P, i = j`), any well-founded opening whose `n`-reads cannot be uniformly
  replaced by any earlier node `q ≠ n` (`∀ q ≠ n, ¬ PriorAvailable U R n q a s`) forces every
  node of `U` to be portless (`∀ m, P (U.op m) → False`).
- `exists_essentialBeyond_seed_iff`: **across all carriers `V : Type u` and local laws
  `R : Law P V`** (a signature-level existential characterization, not a criterion for a fixed
  law `R`), there exist `V` and `R` admitting `EssentialBeyond R (FewInputValue R 0)` if and only
  if `Nonempty (Tree P)` and the signature possesses at least two distinct global port
  occurrences (`∃ i j : Sigma P, i ≠ j`) — either on the same constructor (reduced via
  `exists_essentialBeyond_width_iff` at `k = 1` and `EssentialBeyond.antitone`) or on two
  distinct constructors (reduced via `exists_activityBeyond_width_iff` at `k = 0` and
  `ActivityBeyond.essentialBeyond`).
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

/-- Under a signature with at most one global port occurrence (`∀ i j : Sigma P, i = j`), if an
opening `(U, n, p, a, s)` on a well-founded diagram `U` cannot be uniformly redirected to any
earlier node `q ≠ n`, then no node in `U` has any input port (`∀ m, P (U.op m) → False`). -/
theorem essential_no_edges_of_one_port {S V M : Type u} {P : S → Type u}
    (hP : ∀ i j : Sigma P, i = j)
    {U : Diagram P M} {R : Law P V} {n p : M} {a : S} {s : P a → M}
    (hw : WellFounded U.Earlier) (ho : OpensAfter U R n p a s)
    (hno : ∀ q, q ≠ n → ¬ PriorAvailable U R n q a s) :
    ∀ m, P (U.op m) → False := by
  rcases (opensAfter_iff U R n p a s hw).mp ho with ⟨hmax, _, hsi, hfeas⟩
  intro m i
  by_cases hqn : U.src m i = n
  · exact hmax m ⟨i, hqn⟩
  · have hoq : OpensAfter U R n (U.src m i) a s :=
      (opensAfter_iff U R n (U.src m i) a s hw).mpr ⟨hmax, hqn, hsi, hfeas⟩
    have hbad : ¬ (U.extend a (Diagram.redirect s n (U.src m i))).Feasible R :=
      fun hred => hno (U.src m i) hqn (PriorAvailable.of_redirected hred)
    exact no_successor_of_failed_redirect_of_one_port hP hw hoq hbad m ⟨i, rfl⟩

/-- Exact zero-input (`k = 0`) signature boundary for essential openings beyond zero-input seeds:
**across all carriers `V : Type u` and local laws `R : Law P V`** (not for a fixed law `R`),
there exist `V` and `R` with `EssentialBeyond R (FewInputValue R 0)` if and only if
`Nonempty (Tree P)` and `Sigma P` has at least two distinct global port occurrences. -/
theorem exists_essentialBeyond_seed_iff {S : Type u} (P : S → Type u) :
    (∃ (V : Type u) (R : Law P V), EssentialBeyond R (FewInputValue R 0)) ↔
    Nonempty (Tree P) ∧ ∃ i j : Sigma P, i ≠ j := by
  constructor
  · rintro ⟨V, R, h⟩
    refine ⟨h.needs_more_ports.1, Classical.byContradiction fun hno2 => ?_⟩
    have hP : ∀ i j : Sigma P, i = j := fun i j =>
      Classical.byContradiction fun hij => hno2 ⟨i, j, hij⟩
    rcases h with ⟨M, U, n, p, a, W, b, hw, _, hb, hopens, hno⟩
    have hnoPrior : ∀ q, q ≠ n → ¬ PriorAvailable U R n q a (fillInputs W b n) := by
      rintro q hqn ⟨y, hy, w, hw'⟩
      have harg : (fun i => y (Diagram.redirect (fillInputs W b n) n q i)) =
          fillInputs W (fun i => y (b i)) (y q) :=
        (congrArg (fun (u : P a → M) i => y (u i)) (redirect_fillInputs W b hb q)).trans
          (fillInputs_map W b q y)
      rw [harg] at hw'
      exact hno y hy (y q) (Or.inr ⟨q, hqn, rfl⟩) ⟨w, hw'⟩
    have hnoPort : P (U.op n) → False :=
      essential_no_edges_of_one_port hP hw hopens hnoPrior n
    rcases (opensAfter_iff U R n p a (fillInputs W b n) hw).mp hopens with ⟨_, _, _, hfeas⟩
    rcases (U.extend_feasible_iff a (fillInputs W b n) R).mp hfeas with ⟨x, hx, hok⟩
    have hnotfew : ¬ FewInputValue R 0 (x n) := (new_value_not_extra hno hx hok).1
    exact hnotfew
      ((fewInputValue_zero_iff R (x n)).mpr ⟨U.op n, fun i => x (U.src n i), hnoPort, hx n⟩)
  · rintro ⟨ht, ⟨d, i⟩, ⟨a, j⟩, hij⟩
    by_cases hda : d = a
    · subst a
      have hneq : i ≠ j := fun hEq => hij (by cases hEq; rfl)
      have hmore1 : MorePorts P d 1 := (morePorts_one_iff d).mpr ⟨i, j, hneq⟩
      rcases (exists_essentialBeyond_width_iff P (k := 1) (by decide)).mpr ⟨ht, d, hmore1⟩ with
        ⟨V, R, h1⟩
      refine ⟨V, R, h1.antitone ?_⟩
      rintro v ⟨c, f, hR, hreach, ⟨l, hlen, hmem⟩⟩
      exact ⟨c, f, hR, hreach, ⟨l, Nat.le_trans hlen (Nat.zero_le 1), hmem⟩⟩
    · have hmore0 : MorePorts P d 0 := by
        rintro ⟨l, hlen, hmem⟩
        cases l with
        | nil => cases hmem i
        | cons _ rest =>
          rw [List.length_cons] at hlen
          exact Nat.not_succ_le_zero rest.length hlen
      rcases (exists_activityBeyond_width_iff P a 0).mpr ⟨ht, ⟨j⟩, d, hda, hmore0⟩ with
        ⟨V, R, hact⟩
      exact ⟨V, R, hact.essentialBeyond⟩

end Intrinsic.Formation
