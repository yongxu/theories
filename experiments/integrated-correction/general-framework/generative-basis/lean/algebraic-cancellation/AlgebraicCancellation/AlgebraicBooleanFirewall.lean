import AlgebraicCancellation.ArithmeticCircuits
import AlgebraicCancellation.SignImpossibilityAndLowerBounds
import AlgebraicCancellation.BosonSamplingPermanent
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import ProjectionAudit.Core
import OperationalSpace.Base

/-! Logical models of separation, proof interpretation and evaluative independence. -/
namespace AlgebraicCancellation
open Becoming

structure ComplexityWorld where
  vpNeVnp : Prop
  pNeNp : Prop
  npNotInPpoly : Prop
  grh : Prop

def BurgisserImplication (w : ComplexityWorld) : Prop :=
  (w.grh ∧ w.npNotInPpoly) → w.vpNeVnp

/-- Either Boolean polarity can vary at a fixed satisfying algebraic coordinate. -/
theorem algebraic_sep_cannot_entail_boolean_sep (law : Prop → Prop) (holds : law True) :
    ¬ (∀ w : ComplexityWorld, law w.vpNeVnp → w.pNeNp) ∧
    ¬ (∀ w : ComplexityWorld, law w.vpNeVnp → ¬ w.pNeNp) := by
  have ind : Kernel.Modal.ParamIndep (fun (a : Prop) (_ : Prop) => law a) := fun _ _ _ h => h
  constructor
  · intro h
    exact ind.cannot_entail (v := True) (Target := id) holds (v₀ := False) (fun x => x)
      (fun a b => h ⟨a, b, False, True⟩)
  · intro h
    exact ind.cannot_entail (v := True) (Target := Not) holds (v₀ := True) (fun x => x True.intro)
      (fun a b => h ⟨a, b, False, True⟩)

theorem burgisser_and_vp_ne_vnp_not_sufficient_for_boolean :
    ∃ w : ComplexityWorld, w.grh ∧ w.vpNeVnp ∧ BurgisserImplication w ∧
      ¬ w.pNeNp ∧ ¬ w.npNotInPpoly :=
  ⟨⟨True, False, False, True⟩, True.intro, True.intro, fun _ => True.intro, id, id⟩

structure FormalProofArtifact (Formal Intended : Type*) where
  formalStatement : Formal
  kernelVerdict : Prop
  intended : Intended → Prop

def machineView {F I : Type*} :
    ProjectionAudit.VerbalProjection (FormalProofArtifact F I) (F × Prop) (I → Prop) :=
  ⟨fun a => (a.formalStatement, a.kernelVerdict), fun a => a.intended⟩

def IsFaithful {F I : Type*} (semantics : F → I → Prop) (a : FormalProofArtifact F I) : Prop :=
  ∀ j, semantics a.formalStatement j ↔ a.intended j

def interpretedTruth {F I : Type*} (semantics : F → I → Prop) (i : I) (a : FormalProofArtifact F I) : Prop :=
  IsFaithful semantics a ∧ a.intended i

/-- Both records carry the same formal statement and positive verdict label.
Their intended predicates are the statement's interpretation and its complement. -/
theorem kernel_verdict_situational_for_interpreted_truth {F I : Type*}
    (semantics : F → I → Prop) (stmt : F) (i : I) (hSem : semantics stmt i) :
    ∃ a b : FormalProofArtifact F I,
      machineView.verbal a = (stmt, True) ∧ machineView.verbal b = (stmt, True) ∧
      interpretedTruth semantics i a ∧ ¬ interpretedTruth semantics i b :=
  ⟨⟨stmt, True, semantics stmt⟩, ⟨stmt, True, fun j => ¬ semantics stmt j⟩,
    rfl, rfl, ⟨fun _ => Iff.rfl, hSem⟩, fun h => ((h.1 i).mp hSem) hSem⟩

theorem machine_view_cannot_certify_interpreted_truth {F I : Type*}
    (semantics : F → I → Prop) (stmt : F) (i : I) (hSem : semantics stmt i)
    (cert : F × Prop → Prop) :
    ¬ ((∀ a : FormalProofArtifact F I, interpretedTruth semantics i a → cert (machineView.verbal a)) ∧
       (∀ a : FormalProofArtifact F I, cert (machineView.verbal a) → interpretedTruth semantics i a)) := by
  obtain ⟨a, b, ha, hb, yes, no⟩ := kernel_verdict_situational_for_interpreted_truth semantics stmt i hSem
  exact (ProjectionAudit.situational_refutes_verbal_cert (ha.trans hb.symm) yes no cert).2.2

/-- A classifier may internally represent an artifact in any way, provided equal machine
views give the same positive classifications. -/
theorem machine_view_closed_classifier {F I : Type*}
    (semantics : F → I → Prop) (stmt : F) (i : I) (hSem : semantics stmt i)
    (cert : FormalProofArtifact F I → Prop)
    (closed : Kernel.Modal.Closed (fun a b => machineView.verbal a = machineView.verbal b) cert) :
    ¬ ((∀ a, interpretedTruth semantics i a → cert a) ∧ (∀ a, cert a → interpretedTruth semantics i a)) := by
  obtain ⟨a, b, ha, hb, yes, no⟩ := kernel_verdict_situational_for_interpreted_truth semantics stmt i hSem
  exact (FinitePrefixFirewall.agree_refutes_exact_classifier
    (Agree := fun a b : FormalProofArtifact F I => machineView.verbal a = machineView.verbal b)
    (TailProp := interpretedTruth semantics i) (u₁ := a) (u₂ := b) (ha.trans hb.symm) yes no cert closed).2.2

inductive CancellationExperiment
  | scaling (n : ℕ)
  | monotone (n : ℕ) (C : MonotoneArithDAG n)
  | ordered (n : ℕ) (B : NonCommABP ℚ n) (alternating : Bool)
  | interference

def cancellationPrediction : CancellationExperiment → Prop
  | .scaling n => 3 ≤ n → ¬ ∃ S : Matrix (Fin n) (Fin n) ℤ,
      ∀ X, X.permanent = (Matrix.hadamard S X).det
  | .monotone n C => 3 ≤ n → C.evalWith MvPolynomial.C MvPolynomial.X = permPoly n →
      2 ^ (n / 3) ≤ C.size
  | .ordered n B alternating => B.coeff = (if alternating then ncDet n else ncPerm n) →
      2 ^ n ≤ ∑ k, B.width k
  | .interference => hadamardBS.permanent = 0 ∧ hadamardBS.det = -1

def AlgebraicCancellationLaw : Prop := ∀ e, cancellationPrediction e

theorem algebraicCancellationLaw_holds : AlgebraicCancellationLaw
  | .scaling _ => fun hn => polya_impossibility_ge_three hn (by decide)
  | .monotone _ C => fun hn h => (jerrum_snir hn C h).2
  | .ordered _ B false => nisan_ncPerm_total_size B
  | .ordered _ B true => nisan_ncDet_total_size B
  | .interference => ⟨hong_ou_mandel_interference.1, hong_ou_mandel_interference.2.1⟩

structure AlgebraicCancellationSystem where
  dim : ℕ
  beamsplitter : Matrix (Fin 2) (Fin 2) ℂ

structure AlgebraicSystemLaw (d : AlgebraicCancellationSystem) : Prop where
  dimension : 3 ≤ d.dim
  scaling : ¬ ∃ S : Matrix (Fin d.dim) (Fin d.dim) ℤ,
    ∀ X, X.permanent = (Matrix.hadamard S X).det
  monotone : ∀ C : MonotoneArithDAG d.dim,
    C.evalWith MvPolynomial.C MvPolynomial.X = permPoly d.dim →
      d.dim.choose (d.dim / 3) ≤ C.size ∧ 2 ^ (d.dim / 3) ≤ C.size
  orderedPerm : ∀ B : NonCommABP ℚ d.dim, B.coeff = ncPerm d.dim → 2 ^ d.dim ≤ ∑ k, B.width k
  orderedDet : ∀ B : NonCommABP ℚ d.dim, B.coeff = ncDet d.dim → 2 ^ d.dim ≤ ∑ k, B.width k
  interference : QuantumOperatorLayer.IsUnitary d.beamsplitter ∧
    d.beamsplitter.permanent = 0 ∧ d.beamsplitter.det = -1

noncomputable def algebraicCancellationWitness {P F : Type} (p : P) (f : F) :
    OperationalSpace.MetaethicalFirewallWitness P F AlgebraicCancellationSystem where
  Law := AlgebraicSystemLaw
  d := ⟨3, hadamardBS⟩
  holds := {
    dimension := by decide
    scaling := polya_impossibility_ge_three (by decide) (by decide)
    monotone := jerrum_snir (by decide)
    orderedPerm := nisan_ncPerm_total_size
    orderedDet := nisan_ncDet_total_size
    interference := ⟨hadamardBS_isUnitary, hong_ou_mandel_interference.1,
      hong_ou_mandel_interference.2.1⟩ }
  p := p
  f := f
  adverseEval := fun _ t _ => t ≠ 0
  notUnrestricted := fun hall => hall (p, 0, f) rfl

theorem algebraic_cancellation_firewall_not_entails {P F : Type} (p : P) (f : F) :
    let w := algebraicCancellationWitness p f
    ¬ (∀ d' (sig : P → ℕ → F → Prop), w.Law d' → Unrestricted sig) ∧
      ¬ Unrestricted w.adverseEval :=
  OperationalSpace.metaethical_firewall_universal (algebraicCancellationWitness p f)

theorem algebraic_cancellation_cannot_entail_target {V : Type*} (target : V → Prop)
    (v₀ : V) (fails : ¬ target v₀) : ¬ (∀ d v, AlgebraicSystemLaw d → target v) :=
  Kernel.Modal.ParamIndep.cannot_entail (law := fun d (_ : V) => AlgebraicSystemLaw d)
    (fun _ _ _ h => h) (v := v₀) (algebraicCancellationWitness () ()).holds fails

end AlgebraicCancellation
