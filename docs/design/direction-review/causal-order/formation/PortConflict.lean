import PriorChange
import FiniteRange
import PortBoundary

/-!
# PortConflict: Fixed-Occurrence Post-Redirection Failure with Pre-Occurrence Availability

This module constructs a parameterized separation witness for any signature `(S, P)`
with `Nonempty (Tree P)` and any two distinct constructor-port pairs `σ ≠ τ : Sigma P`
(covering both two ports of the same constructor and ports of distinct constructors,
with no `FinitePorts P` assumption):

- `conflictLaw σ τ : Law P (ULift.{u} Bool)` requires input `false` on port `σ` and
  input `true` on port `τ`, leaving outputs arbitrary. It has `FiniteOutputs` and makes
  every independent formation tree realizable at every output (`∀ t, Possible R t`).
- On a finite (`Covered`), well-founded diagram `U` obtained by extending three
  independent zero-input nodes `p, q, r` with a maximal `τ.1`-node `n` (reading `p` on
  `τ.2` and `q` elsewhere), followed by a `σ.1`-step `s` (reading `n` on `σ.2` and `r`
  elsewhere):
  - `OpensAfter U R n p a s` holds;
  - `PriorAvailable U R n p a s` holds (before `n` occurs, setting `p = false` and
    `r = true` satisfies the redirected step);
  - `¬ (U.extend a (Diagram.redirect s n p)).Feasible R` holds (keeping `n` in `U`
    forces `p = true` via `n`'s port `τ`, conflicting with `p = false` forced by the
    redirected step's port `σ`).

Scope and limitations:
- This witnesses that, for a fixed occurrence `(U, n, p, a, s)`, retaining `n` in `U`
  can independently cause post-occurrence redirection failure even when pre-occurrence
  redirection succeeds, matching the existential-across-witnesses scope of `PriorChange`.
- Because `∀ t, Possible R t`, the failure is a pure joint-sharing conflict on the
  shared prerequisite `p` rather than an individual tree-level impossibility.
- This is an existential witness under `Nonempty (Tree P)` and `σ ≠ τ`; it does not
  claim that every law with `RobustChange` exhibits such a gap at a fixed occurrence,
  nor does it apply when `Sigma P` has at most one port.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

private theorem sigma_snd_eq {S : Type u} {P : S → Type u} {a : S} {i j : P a}
    (h : (⟨a, i⟩ : Sigma P) = ⟨a, j⟩) : i = j :=
  eq_of_heq ((congrArg (fun z : Sigma P => HEq i z.2) h).mp (HEq.refl i))

private theorem covered_ulift_bool : Covered (fun _ : ULift.{u} Bool => True) := by
  refine ⟨[ULift.up false, ULift.up true], fun v _ => ?_⟩
  cases v with
  | up b =>
    cases b with
    | false => exact List.Mem.head [ULift.up true]
    | true => exact List.Mem.tail (ULift.up false) (List.Mem.head [])

/-- Law requiring `false` on constructor-port pair `σ` and `true` on `τ`, with arbitrary output. -/
private def conflictLaw {S : Type u} {P : S → Type u} (σ τ : Sigma P) :
    Law P (ULift.{u} Bool) :=
  fun b g _ =>
    (∀ i : P b, (⟨b, i⟩ : Sigma P) = σ → g i = ULift.up false) ∧
    (∀ i : P b, (⟨b, i⟩ : Sigma P) = τ → g i = ULift.up true)

private noncomputable def conflictInput {S : Type u} {P : S → Type u}
    (σ : Sigma P) (b : S) : P b → ULift.{u} Bool :=
  open Classical in
  fun i => if (⟨b, i⟩ : Sigma P) = σ then ULift.up false else ULift.up true

private theorem conflictInput_eq {S : Type u} {P : S → Type u}
    {σ : Sigma P} {b : S} {i : P b} (h : (⟨b, i⟩ : Sigma P) = σ) :
    conflictInput σ b i = ULift.up false := by
  unfold conflictInput
  exact if_pos h

private theorem conflictInput_ne {S : Type u} {P : S → Type u}
    {σ : Sigma P} {b : S} {i : P b} (h : (⟨b, i⟩ : Sigma P) ≠ σ) :
    conflictInput σ b i = ULift.up true := by
  unfold conflictInput
  exact if_neg h

private theorem builds_conflictLaw {S : Type u} {P : S → Type u}
    {σ τ : Sigma P} (hne : σ ≠ τ) :
    ∀ (t : Tree P) (v : ULift.{u} Bool), Builds (conflictLaw σ τ) t v := by
  intro t
  induction t with
  | node b kids ih =>
    intro v
    refine (builds_node (conflictLaw σ τ) b kids v).mpr
      ⟨conflictInput σ b, ?_, fun i => ih i (conflictInput σ b i)⟩
    constructor
    · intro i hi
      exact conflictInput_eq hi
    · intro i hi
      exact conflictInput_ne (fun hσ => hne (hσ.symm.trans hi))

private theorem possible_conflictLaw {S : Type u} {P : S → Type u}
    {σ τ : Sigma P} (hne : σ ≠ τ) (t : Tree P) :
    Possible (conflictLaw σ τ) t :=
  ⟨ULift.up false, builds_conflictLaw hne t (ULift.up false)⟩

private noncomputable def portWire {I N : Type u} (i₀ : I) (atPort other : N) : I → N :=
  open Classical in
  fun i => if i = i₀ then atPort else other

private theorem portWire_self {I N : Type u} (i₀ : I) (atPort other : N) :
    portWire i₀ atPort other i₀ = atPort := by
  unfold portWire
  exact if_pos rfl

private theorem portWire_ne {I N : Type u} {i₀ i : I} (atPort other : N) (h : i ≠ i₀) :
    portWire i₀ atPort other i = other := by
  unfold portWire
  exact if_neg h

private def baseVal (pVal : ULift.{u} Bool) : Option (ULift.{u} Bool) → ULift.{u} Bool
  | none => pVal
  | some b => b

/-- Whenever `Tree P` is nonempty and `σ ≠ τ : Sigma P` are two distinct constructor-port
pairs (no `FinitePorts P` assumption and no restriction to ports of the same constructor),
there exists a finitely-branching law `R` under which every tree is possible, together with
a finite well-founded diagram `U` and a maximal node `n` where `(a, s)` opens after `n` and
redirection from `n` to `p` succeeds prior to `n` (`PriorAvailable`) yet fails once `n` is
retained in `U`. -/
theorem exists_prior_conflict {S : Type u} {P : S → Type u} (ht : Nonempty (Tree P)) {σ τ : Sigma P} (hne : σ ≠ τ) :
    ∃ (R : Law P (ULift.{u} Bool)), FiniteOutputs R ∧ (∀ t, Possible R t) ∧
    ∃ (M : Type u) (U : Diagram P M) (n p : M) (a : S) (s : P a → M),
        WellFounded U.Earlier ∧ Covered (fun _ : M => True) ∧ OpensAfter U R n p a s ∧
        PriorAvailable U R n p a s ∧ ¬ (U.extend a (Diagram.redirect s n p)).Feasible R := by
  rcases σ with ⟨aσ, iσ⟩
  rcases τ with ⟨aτ, iτ⟩
  rcases exists_leaf ht with ⟨z, hz⟩
  let R : Law P (ULift.{u} Bool) := conflictLaw ⟨aσ, iσ⟩ ⟨aτ, iτ⟩
  let p₀ : Option (ULift.{u} Bool) := none
  let q₀ : Option (ULift.{u} Bool) := some (ULift.up false)
  let r₀ : Option (ULift.{u} Bool) := some (ULift.up true)
  let T : Diagram P (Option (ULift.{u} Bool)) := {
    root := p₀
    op := fun _ => z
    src := fun _ i => False.elim (hz i)
  }
  let f : P aτ → Option (ULift.{u} Bool) := portWire iτ p₀ q₀
  let U : Diagram P (Option (Option (ULift.{u} Bool))) := T.extend aτ f
  let s : P aσ → Option (Option (ULift.{u} Bool)) := portWire iσ none (some r₀)
  have hwT : WellFounded T.Earlier :=
    WellFounded.intro fun m =>
      Acc.intro m fun _ h => by
        rcases h with ⟨i, _⟩
        exact False.elim (hz i)
  have hwU : WellFounded U.Earlier := T.extend_wf aτ f hwT
  have hcovU : Covered (fun _ : Option (Option (ULift.{u} Bool)) => True) :=
    covered_option_of_covered (covered_option_of_covered covered_ulift_bool)
  have hrunsT : ∀ x : Option (ULift.{u} Bool) → ULift.{u} Bool, T.Runs R x :=
    fun _ _ => ⟨fun i => False.elim (hz i), fun i => False.elim (hz i)⟩
  have hfeas : (U.extend aσ s).Feasible R := by
    let xBase : Option (ULift.{u} Bool) → ULift.{u} Bool := baseVal (ULift.up true)
    let x : Option (Option (ULift.{u} Bool)) → ULift.{u} Bool :=
      Diagram.extendVal xBase (ULift.up false)
    refine (U.extend_feasible_iff aσ s R).mpr ⟨x, ?_, ULift.up false, ?_⟩
    · refine (T.extend_runs aτ f xBase (ULift.up false)).mpr ⟨hrunsT xBase, ?_⟩
      constructor
      · intro i hi
        have hi_ne : i ≠ iτ := fun hEq =>
          hne (hi.symm.trans (congrArg (fun k : P aτ => (⟨aτ, k⟩ : Sigma P)) hEq))
        show xBase (f i) = ULift.up false
        rw [show f i = q₀ from portWire_ne p₀ q₀ hi_ne]
        rfl
      · intro i hi
        have hEq : i = iτ := sigma_snd_eq hi
        show xBase (f i) = ULift.up true
        rw [hEq, show f iτ = p₀ from portWire_self iτ p₀ q₀]
        rfl
    · constructor
      · intro i hi
        have hEq : i = iσ := sigma_snd_eq hi
        show x (s i) = ULift.up false
        rw [hEq, show s iσ = none from portWire_self iσ none (some r₀)]
        rfl
      · intro i hi
        have hi_ne : i ≠ iσ := fun hEq =>
          hne ((congrArg (fun k : P aσ => (⟨aσ, k⟩ : Sigma P)) hEq.symm).trans hi)
        show x (s i) = ULift.up true
        rw [show s i = some r₀ from portWire_ne none (some r₀) hi_ne]
        rfl
  have hopens : OpensAfter U R none (some p₀) aσ s :=
    (opensAfter_iff U R none (some p₀) aσ s hwU).mpr
      ⟨extend_not_earlier_none T aτ f,
       (by intro hEq; cases hEq),
       ⟨iσ, portWire_self iσ none (some r₀)⟩,
       hfeas⟩
  have hprior : PriorAvailable U R none (some p₀) aσ s := by
    let yBase : Option (ULift.{u} Bool) → ULift.{u} Bool := baseVal (ULift.up false)
    let y : Option (Option (ULift.{u} Bool)) → ULift.{u} Bool :=
      Diagram.extendVal yBase (ULift.up false)
    refine ⟨y, ?_, ULift.up false, ?_⟩
    · intro m hm
      cases m with
      | none => exact False.elim (hm rfl)
      | some _ => exact ⟨fun i => False.elim (hz i), fun i => False.elim (hz i)⟩
    · constructor
      · intro i hi
        have hEq : i = iσ := sigma_snd_eq hi
        have hsi : s i = none := by
          rw [hEq]
          exact portWire_self iσ none (some r₀)
        show y (Diagram.redirect s none (some p₀) i) = ULift.up false
        rw [Diagram.redirect_eq s (some p₀) hsi]
        rfl
      · intro i hi
        have hi_ne : i ≠ iσ := fun hEq =>
          hne ((congrArg (fun k : P aσ => (⟨aσ, k⟩ : Sigma P)) hEq.symm).trans hi)
        have hsi : s i = some r₀ := portWire_ne none (some r₀) hi_ne
        have hsi_ne : s i ≠ none := by
          rw [hsi]
          intro hEq
          cases hEq
        show y (Diagram.redirect s none (some p₀) i) = ULift.up true
        rw [Diagram.redirect_ne s (some p₀) hsi_ne, hsi]
        rfl
  have hnotfeas : ¬ (U.extend aσ (Diagram.redirect s none (some p₀))).Feasible R := by
    intro hred
    rcases (U.extend_feasible_iff aσ (Diagram.redirect s none (some p₀)) R).mp hred with
      ⟨w, hw, _, hv⟩
    have htrue : w (some p₀) = ULift.up true := by
      have hτ : w (some (f iτ)) = ULift.up true := (hw none).2 iτ rfl
      rw [show f iτ = p₀ from portWire_self iτ p₀ q₀] at hτ
      exact hτ
    have hfalse : w (some p₀) = ULift.up false := by
      have hσ : w (Diagram.redirect s none (some p₀) iσ) = ULift.up false := hv.1 iσ rfl
      rw [Diagram.redirect_eq s (some p₀) (portWire_self iσ none (some r₀))] at hσ
      exact hσ
    have hbad : false = true := congrArg ULift.down (hfalse.symm.trans htrue)
    cases hbad
  exact ⟨R, finiteOutputs_of_covered covered_ulift_bool, possible_conflictLaw hne,
    Option (Option (ULift.{u} Bool)), U, none, some p₀, aσ, s,
    hwU, hcovU, hopens, hprior, hnotfeas⟩

end Intrinsic.Formation
