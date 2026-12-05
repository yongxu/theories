import DaoliGrammar.Substrate

/-!
# CognitiveSubstrate.PhaseSplits

Priority #1 Breakthrough: Proving WHY the `𝒜₀..𝒜₄` layers bifurcate inevitably from
the single `ValueBase V` substrate (`0` axioms, `Init`-only):
1. Phase Split 1 (`idempotent_and_cancellative_collapses_preorder`):
   Cloning/idempotence (`boolAndBase`, `natMaxBase`) + additive cancellation (`natAddBase`)
   collapses every preorder to triviality.
2. Phase Split 2 (`interchange_implies_comm`, `interchange_implies_assoc`, `mat2Base_not_interchange`):
   Four-term interchange forces commutativity & associativity; `mat2Base` refutes both,
   forcing the non-commutative operator split (`𝒜₃`).
3. Phase Split 3 (`crossed_contexts_refute_total`, `prodNatBase_not_total`):
   Crossed multi-context liveness & multi-agent products refute 1D `TotalOrder` (`𝒜₂`).
4. Phase Split 4 (`v_closed_not_entails`, `v_quotient_blindness`, `v_firewall1_window`,
   `v_firewall2_not_entails`, `v_diagonal_unsaid`):
   Universal `0`-axiom epistemic & firewall boundaries holding over EVERY `ValueBase V`.
-/

set_option genInjectivity false

namespace CognitiveSubstrate

universe u v w z

/-! ## Phase Split 1: Idempotence vs. Right Cancellation -/

/-- Any `ValueBase` that is both idempotent and right-cancellative collapses to the indiscrete preorder. -/
theorem idempotent_and_cancellative_collapses_preorder {V : Type u} (M : ValueBase V)
    (hIdem : Idempotent M) (hCanc : RightCancellative M) :
    ∀ a b : V, M.le a b := by
  intro a b
  have ha : M.le a M.zero :=
    hCanc (M.le_of_eq ((hIdem a).trans (M.zero_add a).symm))
  have hb : M.le M.zero b :=
    hCanc (M.le_of_eq ((M.zero_add b).trans (hIdem b).symm))
  exact M.le_trans ha hb

theorem boolAndBase_not_rightCancellative : ¬ RightCancellative boolAndBase := by
  intro hCanc
  have h1 : boolAndBase.le (boolAndBase.add true false) (boolAndBase.add false false) :=
    fun h => h
  have hBad : boolAndBase.le true false := hCanc h1
  have hf : false = true := hBad rfl
  cases hf

theorem natMaxBase_not_rightCancellative : ¬ RightCancellative natMaxBase := by
  intro hCanc
  have h1 : natMaxBase.le (natMaxBase.add 1 1) (natMaxBase.add 0 1) :=
    Nat.le_refl 1
  have hBad : (1 : Nat) ≤ 0 := hCanc h1
  exact Nat.not_succ_le_zero 0 hBad

theorem natAddBase_not_idempotent : ¬ Idempotent natAddBase := by
  intro hIdem
  have hBad : natAddBase.add 1 1 = 1 := hIdem 1
  exact Nat.noConfusion (Nat.succ.inj hBad)

/-! ## Phase Split 2: Four-Term Interchange vs. Non-Commutative Operators -/

theorem interchange_implies_comm {V : Type u} (M : ValueBase V) (hI : Interchange M) :
    Commutative M := by
  intro a b
  have h1 : M.add (M.add M.zero a) (M.add b M.zero) =
      M.add (M.add M.zero b) (M.add a M.zero) := hI M.zero a b M.zero
  rw [M.zero_add, M.add_zero, M.zero_add, M.add_zero] at h1
  exact h1

theorem interchange_implies_assoc {V : Type u} (M : ValueBase V) (hI : Interchange M) :
    Associative M := by
  intro a b c
  have h1 : M.add (M.add a b) (M.add M.zero c) =
      M.add (M.add a M.zero) (M.add b c) := hI a b M.zero c
  rw [M.zero_add, M.add_zero] at h1
  exact h1

theorem mat2Base_not_commutative : ¬ Commutative mat2Base := by
  intro hComm
  exact matA_mul_matB_ne_matB_mul_matA (hComm matA matB)

theorem mat2Base_not_interchange : ¬ Interchange mat2Base := by
  intro hI
  exact mat2Base_not_commutative (interchange_implies_comm mat2Base hI)

/-! ## Phase Split 3: Crossed Contexts & Product Fibers vs. 1D Total Order -/

theorem crossed_contexts_refute_total {V : Type u} {M : ValueBase V}
    {Ctx : Type v} {Act : Type w}
    (L : Ctx → Act → Prop) (hTot : TotalOrder M)
    (c d : Ctx) (a b : Act)
    (hca : L c a) (hncb : ¬ L c b) (hdb : L d b) (hnda : ¬ L d a) :
    ∀ f : Act → V, ¬ (∀ x y, M.le (f x) (f y) → ∀ k, L k x → L k y) := by
  intro f hPres
  cases hTot (f a) (f b) with
  | inl hab => exact hncb (hPres a b hab c hca)
  | inr hba => exact hnda (hPres b a hba d hdb)

theorem prodNatBase_not_total : ¬ TotalOrder prodNatBase := by
  intro hTot
  cases hTot (0, 1) (1, 0) with
  | inl h => exact Nat.not_succ_le_zero 0 h.2
  | inr h => exact Nat.not_succ_le_zero 0 h.1

/-! ## Phase Split 4: Universal Epistemic & Firewall Boundaries Across Every Substrate -/

/-- Master non-entailment theorem: closed under an equivalence/indistinguishability step,
split states refute universal implication (`0` axioms). -/
theorem v_closed_not_entails {U : Type u} (R : U → U → Prop) (C P : U → Prop)
    (hClosed : ∀ x y, R x y → C x → C y)
    {u₁ u₂ : U} (hR : R u₁ u₂) (hC : C u₁) (hNotP : ¬ P u₂) :
    ¬ (∀ u, C u → P u) :=
  Becoming.Kernel.Modal.Closed.cannot_entail
    (fun x hx y hr => hClosed x y hr hx) hC hR hNotP

/-- Quotient blindness: no certificate closed under `R` can be both sound and complete across a split. -/
theorem v_quotient_blindness {U : Type u} (R : U → U → Prop) (C P : U → Prop)
    (hClosed : ∀ x y, R x y → C x → C y)
    {u₁ u₂ : U} (hR : R u₁ u₂) (hP₁ : P u₁) (hNotP₂ : ¬ P u₂) :
    ¬ (∀ u, C u ↔ P u) :=
  let hNot := (Becoming.Kernel.Modal.agree_refutes_closed_cert hR hP₁ hNotP₂ C
    (fun x hx y hr => hClosed x y hr hx)).2.2
  fun hIff => hNot ⟨fun u hu => (hIff u).mpr hu, fun u hu => (hIff u).mp hu⟩

/-- Firewall 1: Any finite-window monitor closed under `T`-prefix agreement cannot decide all traces. -/
theorem v_firewall1_window {Trace : Type u} (WinEq : Nat → Trace → Trace → Prop)
    (T : Nat) (M P : Trace → Prop)
    (hClosed : ∀ tr₁ tr₂, WinEq T tr₁ tr₂ → M tr₁ → M tr₂)
    {g b : Trace} (hWin : WinEq T g b) (hPg : P g) (hNotPb : ¬ P b) :
    ((∀ tr, P tr → M tr) → M b) ∧ ¬ (∀ tr, M tr ↔ P tr) :=
  let hRef := Becoming.Kernel.Modal.agree_refutes_closed_cert hWin hPg hNotPb M
    (fun x hx y hr => hClosed x y hr hx)
  ⟨hRef.2.1, fun hIff => hRef.2.2 ⟨fun tr hP => (hIff tr).mpr hP, fun tr hM => (hIff tr).mp hM⟩⟩

/-- Firewall 2: Parameter-independent dynamical laws never entail counter-parameter targets. -/
theorem v_firewall2_not_entails {D : Type u} {Val : Type v}
    (law Target : D → Val → Prop)
    (hIndep : ∀ d v v', law d v → law d v')
    {d : D} {v v₀ : Val} (hSat : law d v) (hFail : ¬ Target d v₀) :
    ¬ (∀ d' v', law d' v' → Target d' v') :=
  Becoming.Kernel.Modal.ParamIndep.cannot_entail_dep
    (law := law) hIndep (Target := Target) hSat hFail

/-- Lawvere diagonal wall: any total move `f` shifts the diagonal outside every member of `Says`. -/
theorem v_diagonal_unsaid {A : Type u} {B : Type v}
    (Says : A → (A → B) → Prop) (f : B → B)
    (hMoves : ∀ b, f b ≠ b) (ψ : A → A → B)
    (hExt : ∀ a g, Says a g → g a = ψ a a) :
    ¬ (∃ a, Says a (fun x => f (ψ x x))) := by
  rintro ⟨a, ha⟩
  exact hMoves (ψ a a) (hExt a (fun x => f (ψ x x)) ha)

end CognitiveSubstrate
