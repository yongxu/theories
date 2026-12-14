import PriorChange
import ClosureBoundary

/-!
# InfinitePast: Robust Redirection Without Any Finite-Diagram Witness

This module shows that across arbitrary local formation laws on a nonempty tree signature
`P : S → Type u`, `RobustChange R` does not universally reduce to a finite-diagram witness
`FiniteRobustChange R` whenever at least two distinct constructor-port positions `σ ≠ τ : Sigma P`
exist (whether on the same constructor or on different constructors, and for arbitrary — possibly
infinite — port types).

Construction and main results:
- `infinitePastLaw σ : Law P (Option (ULift.{u} Nat))` (with `none` standing for `∞`): at every
  constructor `b` and port `k : P b`, a finite input `some z` on the distinguished position
  `⟨b, k⟩ = σ` requires a strictly smaller finite output `some m` (`m.down < z.down`), whereas any
  other position `⟨b, k⟩ ≠ σ` forbids `none`.
- `infinitePastLaw_finite_feasible`, `infinitePastLaw_allFiniteWirings`, and
  `infinitePastLaw_not_finiteRobustChange`: every finitely covered well-founded diagram is feasible
  under `infinitePastLaw σ` by lifting a run of `strictBelow P` (obtained from
  `(strictBelow_allExtensions P).finiteWirings`) through `Option.some`. Because extending a finitely
  covered well-founded diagram by any redirected step remains finitely covered and well-founded,
  `FiniteRobustChange (infinitePastLaw σ)` is impossible.
- `infinitePastLaw_robustChange` and `exists_infinite_only_change`: on a well-founded diagram
  containing an infinite forward chain `c 0 → c 1 → ...` along `σ.2` together with auxiliary
  zero-port nodes `q` and `n`, any valid run forces `c 0` to take value `none` (otherwise strong
  induction on the finite rank along `σ.2` yields a contradiction), while `c k = none`,
  `q = n = some 1` is a valid run allowing `τ.1` (wired to `n`) to output `some 0`; redirecting
  `n` to `c 0` violates the non-`σ` constraint at port `τ.2`.

Scope note: this parameterized family serves purely as a counterexample refuting the universal
implication `RobustChange R → FiniteRobustChange R` without assuming finite ports, decidability,
or any additional constructors beyond `ht : Nonempty (Tree P)` and `σ ≠ τ`.

Clarification on the infinity: here the infinity refers to the infinite forward chain already
emanating from `p = c 0` inside the existing diagram `U`, not to `n`, `p`, or the target node
having infinitely many predecessors (`n` and `p` are both zero-port leaves). Both the
whole-diagram joint-assignment requirement (`U.Runs`) and the fact that the zero-port
constructor admits infinitely many outputs are essential to this counterexample.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

/-- Counterexample local law parameterized by a distinguished constructor-port position
`σ : Sigma P`, over values `Option (ULift.{u} Nat)` (`none` representing `∞`):
- on `⟨b, k⟩ = σ`, any finite input `some z` requires a strictly smaller finite output `some m`
  with `m.down < z.down` (while `none` leaves the output unconstrained);
- on `⟨b, k⟩ ≠ σ`, the input cannot be `none`. -/
def infinitePastLaw {S : Type u} {P : S → Type u} (σ : Sigma P) :
    Law P (Option (ULift.{u} Nat)) :=
  fun b f w =>
    ∀ k : P b,
      ((⟨b, k⟩ : Sigma P) = σ → ∀ z : ULift.{u} Nat, f k = some z →
        ∃ m : ULift.{u} Nat, w = some m ∧ m.down < z.down) ∧
      ((⟨b, k⟩ : Sigma P) ≠ σ → f k ≠ none)

private theorem strictBelow_enabled {S : Type u} {P : S → Type u}
    (ht : Nonempty (Tree P)) (c : S) :
    Enabled (Possible (strictBelow P)) c := by
  rcases exists_leaf ht with ⟨b, hb⟩
  have hleaf : Builds (strictBelow P) (leaf b hb) (ULift.up 1) :=
    (builds_empty_ports (strictBelow P) hb (fun i => False.elim (hb i)) (ULift.up 1)).mpr
      (fun i => False.elim (hb i))
  exact ⟨fun _ => leaf b hb, ULift.up 0,
    (builds_node (strictBelow P) c (fun _ => leaf b hb) (ULift.up 0)).mpr
      ⟨fun _ => ULift.up 1, fun _ => Nat.zero_lt_succ 0, fun _ => hleaf⟩⟩

/-- Every finitely covered well-founded diagram is feasible under `infinitePastLaw σ`, obtained by
lifting a strictly descending `ULift.{u} Nat` run of `strictBelow P` through `Option.some`. -/
theorem infinitePastLaw_finite_feasible {S : Type u} {P : S → Type u}
    (ht : Nonempty (Tree P)) (σ : Sigma P) {M : Type u} (D : Diagram P M)
    (hw : WellFounded D.Earlier) (hcov : Covered (fun _ : M => True)) :
    D.Feasible (infinitePastLaw σ) := by
  have hfeas : D.Feasible (strictBelow P) :=
    (strictBelow_allExtensions P).finiteWirings M D hw hcov (fun m => strictBelow_enabled ht (D.op m))
  rcases hfeas with ⟨x, hx⟩
  refine ⟨fun m => some (x m), fun n k => ⟨?_, ?_⟩⟩
  · intro _ z hz
    injection hz with hzx
    refine ⟨x n, rfl, ?_⟩
    rw [← hzx]
    exact hx n k
  · intro _ hnone
    cases hnone

/-- Whenever `Tree P` is nonempty, `infinitePastLaw σ` makes every finitely covered well-founded
diagram feasible (`AllFiniteWirings`). -/
theorem infinitePastLaw_allFiniteWirings {S : Type u} {P : S → Type u}
    (ht : Nonempty (Tree P)) (σ : Sigma P) :
    AllFiniteWirings (infinitePastLaw σ) :=
  fun _ D hw hcov _ => infinitePastLaw_finite_feasible ht σ D hw hcov

/-- Whenever `Tree P` is nonempty, `infinitePastLaw σ` admits no finite-diagram robust
redirection failure (`¬ FiniteRobustChange`). -/
theorem infinitePastLaw_not_finiteRobustChange {S : Type u} {P : S → Type u}
    (ht : Nonempty (Tree P)) (σ : Sigma P) :
    ¬ FiniteRobustChange (infinitePastLaw σ) := by
  rintro ⟨_, U, n, p, a, s, hw, hcov, _, hnotfeas⟩
  exact hnotfeas (infinitePastLaw_finite_feasible ht σ
    (U.extend a (Diagram.redirect s n p))
    (U.extend_wf a (Diagram.redirect s n p) hw)
    (covered_option_of_covered hcov))

private theorem sigma_mk_snd_eq {S : Type u} {P : S → Type u} (σ : Sigma P) :
    (⟨σ.1, σ.2⟩ : Sigma P) = σ := by
  cases σ
  rfl

private theorem sigma_snd_eq {S : Type u} {P : S → Type u} {σ : Sigma P} {i : P σ.1}
    (h : (⟨σ.1, i⟩ : Sigma P) = σ) : i = σ.2 := by
  cases σ with
  | mk _ _ => exact eq_of_heq (Sigma.mk.inj h).2

private def chainNatOp {S : Type u} {P : S → Type u} (b : S) (σ : Sigma P) : Nat → S
  | 0 => b
  | _ + 1 => σ.1

private def chainOp {S : Type u} {P : S → Type u} (b : S) (σ : Sigma P) :
    Option (ULift.{u} Nat) → S
  | none => b
  | some k => chainNatOp b σ k.down

private noncomputable def chainStepSrc {S : Type u} {P : S → Type u} (σ : Sigma P) (k : Nat) :
    P σ.1 → Option (ULift.{u} Nat) :=
  open Classical in
  fun i => if i = σ.2 then some (ULift.up k) else none

private theorem chainStepSrc_eq {S : Type u} {P : S → Type u} (σ : Sigma P) (k : Nat) :
    chainStepSrc σ k σ.2 = some (ULift.up k) := by
  unfold chainStepSrc
  exact if_pos rfl

private theorem chainStepSrc_ne {S : Type u} {P : S → Type u} (σ : Sigma P) (k : Nat)
    {i : P σ.1} (hi : i ≠ σ.2) :
    chainStepSrc σ k i = none := by
  unfold chainStepSrc
  exact if_neg hi

private noncomputable def chainNatSrc {S : Type u} {P : S → Type u} (b : S) (hb : P b → False)
    (σ : Sigma P) : ∀ k : Nat, P (chainNatOp b σ k) → Option (ULift.{u} Nat)
  | 0 => fun i => False.elim (hb i)
  | k + 1 => chainStepSrc σ k

private noncomputable def chainSrc {S : Type u} {P : S → Type u} (b : S) (hb : P b → False)
    (σ : Sigma P) : ∀ m : Option (ULift.{u} Nat), P (chainOp b σ m) → Option (ULift.{u} Nat)
  | none => fun i => False.elim (hb i)
  | some k => chainNatSrc b hb σ k.down

private noncomputable def chainBase {S : Type u} {P : S → Type u} (b : S) (hb : P b → False)
    (σ : Sigma P) : Diagram P (Option (ULift.{u} Nat)) where
  root := none
  op := chainOp b σ
  src := chainSrc b hb σ

private theorem chainBase_wf {S : Type u} {P : S → Type u} (b : S) (hb : P b → False)
    (σ : Sigma P) : WellFounded (chainBase b hb σ).Earlier := by
  have hq : Acc (chainBase b hb σ).Earlier none := by
    refine Acc.intro (r := (chainBase b hb σ).Earlier) none fun _ hy => ?_
    rcases hy with ⟨i, _⟩
    exact False.elim (hb i)
  have hc : ∀ k : Nat, Acc (chainBase b hb σ).Earlier (some (ULift.up k)) := by
    intro k
    induction k with
    | zero =>
      refine Acc.intro (r := (chainBase b hb σ).Earlier) (some (ULift.up 0)) fun _ hy => ?_
      rcases hy with ⟨i, _⟩
      exact False.elim (hb i)
    | succ k ih =>
      refine Acc.intro (r := (chainBase b hb σ).Earlier) (some (ULift.up (k + 1))) fun y hy => ?_
      change ∃ i : P σ.1, chainStepSrc σ k i = y at hy
      rcases hy with ⟨i, hi⟩
      by_cases hieq : i = σ.2
      · rw [← hi, hieq, chainStepSrc_eq]
        exact ih
      · rw [← hi, chainStepSrc_ne σ k hieq]
        exact hq
  refine WellFounded.intro fun m => ?_
  cases m with
  | none => exact hq
  | some k =>
    cases k with
    | up n => exact hc n

private def chainBaseVal : Option (ULift.{u} Nat) → Option (ULift.{u} Nat)
  | none => some (ULift.up 1)
  | some _ => none

private theorem chainBase_runs {S : Type u} {P : S → Type u} (b : S) (hb : P b → False)
    (σ : Sigma P) :
    (chainBase b hb σ).Runs (infinitePastLaw σ) chainBaseVal.{u} := by
  intro m
  cases m with
  | none =>
    intro i
    exact False.elim (hb i)
  | some k =>
    cases k with
    | up n =>
      cases n with
      | zero =>
        intro i
        exact False.elim (hb i)
      | succ k =>
        change infinitePastLaw σ σ.1 (fun i => chainBaseVal.{u} (chainStepSrc σ k i)) none
        intro i
        constructor
        · intro hEq z hz
          have hi : i = σ.2 := sigma_snd_eq hEq
          change chainBaseVal.{u} (chainStepSrc σ k i) = some z at hz
          rw [hi, chainStepSrc_eq] at hz
          change none = some z at hz
          cases hz
        · intro hne
          have hi : i ≠ σ.2 :=
            fun h => hne ((congrArg (fun j : P σ.1 => (⟨σ.1, j⟩ : Sigma P)) h).trans (sigma_mk_snd_eq σ))
          change chainBaseVal.{u} (chainStepSrc σ k i) ≠ none
          rw [chainStepSrc_ne σ k hi]
          intro hnone
          change some (ULift.up 1) = none at hnone
          cases hnone

private theorem chainBase_runs_chain_none {S : Type u} {P : S → Type u}
    (b : S) (hb : P b → False) (σ : Sigma P)
    {x : Option (ULift.{u} Nat) → Option (ULift.{u} Nat)}
    (hx : (chainBase b hb σ).Runs (infinitePastLaw σ) x) :
    ∀ (m : Nat) (k : Nat), x (some (ULift.up k)) ≠ some (ULift.up m) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro k hkm
    have hstep : infinitePastLaw σ σ.1 (fun i => x (chainStepSrc σ k i))
        (x (some (ULift.up (k + 1)))) :=
      hx (some (ULift.up (k + 1)))
    have harg : x (chainStepSrc σ k σ.2) = some (ULift.up m) := by
      rw [chainStepSrc_eq]
      exact hkm
    rcases (hstep σ.2).1 (sigma_mk_snd_eq σ) (ULift.up m) harg with ⟨r, hr_eq, hr_lt⟩
    cases r with
    | up d => exact ih d hr_lt (k + 1) hr_eq

private theorem chainBase_runs_c0_none {S : Type u} {P : S → Type u}
    (b : S) (hb : P b → False) (σ : Sigma P)
    {x : Option (ULift.{u} Nat) → Option (ULift.{u} Nat)}
    (hx : (chainBase b hb σ).Runs (infinitePastLaw σ) x) :
    x (some (ULift.up 0)) = none := by
  cases hval : x (some (ULift.up 0)) with
  | none => rfl
  | some z =>
    cases z with
    | up m => exact False.elim (chainBase_runs_chain_none b hb σ hx m 0 hval)

/-- Whenever `Tree P` is nonempty and `σ ≠ τ`, `infinitePastLaw σ` exhibits `RobustChange` on
an infinite well-founded past diagram. -/
theorem infinitePastLaw_robustChange {S : Type u} {P : S → Type u}
    (ht : Nonempty (Tree P)) {σ τ : Sigma P} (hdiff : σ ≠ τ) :
    RobustChange (infinitePastLaw σ) := by
  rcases exists_leaf ht with ⟨b, hb⟩
  let T : Diagram P (Option (ULift.{u} Nat)) := chainBase b hb σ
  let U : Diagram P (Option (Option (ULift.{u} Nat))) := T.extend b (fun i => False.elim (hb i))
  let n : Option (Option (ULift.{u} Nat)) := none
  let p : Option (Option (ULift.{u} Nat)) := some (some (ULift.up 0))
  let s : P τ.1 → Option (Option (ULift.{u} Nat)) := fun _ => n
  have hwU : WellFounded U.Earlier :=
    T.extend_wf b (fun i => False.elim (hb i)) (chainBase_wf b hb σ)
  have hmax : ∀ m, ¬ U.Earlier n m :=
    extend_not_earlier_none T b (fun i => False.elim (hb i))
  have hpn : p ≠ n := by
    intro hEq
    unfold p n at hEq
    cases hEq
  have huse : ∃ i : P τ.1, s i = n := ⟨τ.2, rfl⟩
  have hfeas : (U.extend τ.1 s).Feasible (infinitePastLaw σ) := by
    refine (U.extend_feasible_iff τ.1 s (infinitePastLaw σ)).mpr ?_
    let x : Option (Option (ULift.{u} Nat)) → Option (ULift.{u} Nat) :=
      Diagram.extendVal chainBaseVal.{u} (some (ULift.up 1))
    refine ⟨x, ?_, some (ULift.up 0), ?_⟩
    · exact (T.extend_runs b (fun i => False.elim (hb i)) chainBaseVal.{u} (some (ULift.up 1))).mpr
        ⟨chainBase_runs b hb σ, fun i => False.elim (hb i)⟩
    · intro _
      constructor
      · intro _ z hz
        change some (ULift.up 1) = some z at hz
        injection hz with hz'
        refine ⟨ULift.up 0, rfl, ?_⟩
        rw [← hz']
        exact Nat.zero_lt_succ 0
      · intro _ hnone
        change some (ULift.up 1) = none at hnone
        cases hnone
  have hnotfeas : ¬ (U.extend τ.1 (Diagram.redirect s n p)).Feasible (infinitePastLaw σ) := by
    intro hred
    rcases (U.extend_feasible_iff τ.1 (Diagram.redirect s n p) (infinitePastLaw σ)).mp hred with
      ⟨y, hy, _, hw⟩
    have hT : T.Runs (infinitePastLaw σ) (fun m => y (some m)) := fun m => hy (some m)
    have hc0 : y p = none := chainBase_runs_c0_none b hb σ hT
    have hτne : (⟨τ.1, τ.2⟩ : Sigma P) ≠ σ :=
      fun hEq => hdiff ((sigma_mk_snd_eq τ).symm.trans hEq).symm
    have hred_eq : Diagram.redirect s n p τ.2 = p := Diagram.redirect_eq s p rfl
    have hnotnone : y (Diagram.redirect s n p τ.2) ≠ none := (hw τ.2).2 hτne
    rw [hred_eq] at hnotnone
    exact hnotnone hc0
  exact ⟨Option (Option (ULift.{u} Nat)), U, n, p, τ.1, s, hwU, hmax, hpn, huse, hfeas, hnotfeas⟩

/-- Whenever `Tree P` is nonempty and at least two distinct constructor-port positions `σ ≠ τ`
exist (possibly on the same constructor, with arbitrary port cardinalities), there is a local
formation law satisfying `AllFiniteWirings` and `RobustChange` while admitting no finite-diagram
robust witness (`¬ FiniteRobustChange`). -/
theorem exists_infinite_only_change {S : Type u} {P : S → Type u}
    (ht : Nonempty (Tree P)) {σ τ : Sigma P} (hdiff : σ ≠ τ) :
    ∃ R : Law P (Option (ULift.{u} Nat)), AllFiniteWirings R ∧ RobustChange R ∧ ¬ FiniteRobustChange R :=
  ⟨infinitePastLaw σ,
    infinitePastLaw_allFiniteWirings ht σ,
    infinitePastLaw_robustChange ht hdiff,
    infinitePastLaw_not_finiteRobustChange ht σ⟩

end Intrinsic.Formation
