import Becoming.Kernel.Modal

/-!
# ProjectionAudit.Core — Fiber-Split Situationality, Loss Accounting & Premise Ablation

Row `PRC3` (3 December 2026). Strictly `0`-axiom (`[]`), `Init`-only formalization directly atop
`Becoming.Kernel.Modal` (Board Rule 9: reuses `Closed`, `factorizing_cert_iff_closed`,
`agree_refutes_closed_cert`, `reads_off_iff_fibers`, and `widening_refines_separates`).

Formalizes the exact relationship between a full formal dynamic specification `Full`, its pure
verbal / literary projection `verbal : Full → Verbal` (`π_lang`), and its explicit dropped
information ledger `dropped : Full → Loss` (`Ker(π_lang)`):

1. **Verbal Invariance vs. Situationality (`verbalInvariant_iff_closed`, `situational_refutes_verbal_cert`):**
   A dynamic property `Holds : Full → Prop` is captured by a purely verbal rule iff it is
   `Modal.Closed` under verbal fiber equality `verbal x = verbal y`; any fiber split
   (`Situational verbal Holds`) refutes every verbal-only certificate as both sound and complete.
2. **Reconstructive Loss Attribution & Constructive Coordinate Localization:**
   Under `LosslessPairing`, every situational split differs in `dropped`; when `dropped` decomposes
   into `n` decidable coordinates (`Fin n → Full → Val`), any situational split constructively
   localizes an explicit differing coordinate `∃ i : Fin n, coord i x₁ ≠ coord i x₂` (`0` axioms,
   no `Classical.choice`). Widening `verbal` by `dropped` restores exactness (`widening_by_dropped_restores_exactness`).
3. **Premise Ablation Exactness (`benign_drop_preserves_verbalInvariant`, `ablation_split_certifies_situational`):**
   Dropping a premise entailed by kept premises introduces zero new situational splits, whereas an
   ablation counterexample pair certifies that the dropped premise is an essential situational
   dependency of the verbal statement.
-/

namespace ProjectionAudit

open Becoming.Kernel.Modal

universe u v w z

/-! ## 1. Paired Verbal Projection & Loss Ledger -/

set_option genInjectivity false in
/-- Paired representation of a full dynamic structure `Full`:
its pure verbal projection `verbal : Full → Verbal` (`π_lang`) and its explicit
dropped-information ledger `dropped : Full → Loss` (`Ker(π_lang)`). -/
structure VerbalProjection (Full : Type u) (Verbal : Type v) (Loss : Type w) where
  verbal : Full → Verbal
  dropped : Full → Loss

/-- Two full dynamic specifications share the same pure verbal projection. -/
def VerbalEq {Full : Type u} {Verbal : Type v} (verbal : Full → Verbal) (x y : Full) : Prop :=
  verbal x = verbal y

/-- A property `Holds` is **situational** relative to `verbal` when two full specifications
project to the exact same verbal expression yet take opposite truth values. -/
def Situational {Full : Type u} {Verbal : Type v}
    (verbal : Full → Verbal) (Holds : Full → Prop) : Prop :=
  ∃ x₁ x₂, verbal x₁ = verbal x₂ ∧ Holds x₁ ∧ ¬ Holds x₂

/-- A property `Holds` is **verbally invariant** relative to `verbal` when some rule reading only
the verbal surface `Verbal` is both sound and complete for `Holds`. -/
def VerbalInvariant {Full : Type u} {Verbal : Type v}
    (verbal : Full → Verbal) (Holds : Full → Prop) : Prop :=
  ∃ cert : Verbal → Prop, ∀ x, cert (verbal x) ↔ Holds x

/-- `(verbal, dropped)` is **lossless** when knowing both the verbal expression and the dropped
ledger uniquely reconstructs the full dynamic specification. -/
def LosslessPairing {Full : Type u} {Verbal : Type v} {Loss : Type w}
    (vp : VerbalProjection Full Verbal Loss) : Prop :=
  ∀ x y, vp.verbal x = vp.verbal y → vp.dropped x = vp.dropped y → x = y

/-- Every rule factoring through `verbal` is `Modal.Closed` under `VerbalEq verbal`. -/
theorem verbal_cert_closed {Full : Type u} {Verbal : Type v}
    (verbal : Full → Verbal) (cert : Verbal → Prop) :
    Closed (VerbalEq verbal) (fun x => cert (verbal x)) :=
  fun _ hx _ hEq => Eq.subst (motive := cert) hEq hx

/-! ## 2. Exact Fiber-Split Characterization (via `Becoming.Kernel.Modal`) -/

/-- **Verbal Invariance Biconditional (`verbalInvariant_iff_closed`, `0` axioms):**
`Holds` admits an exact verbal-only certificate iff `Holds` is `Modal.Closed` under verbal fiber
equality `VerbalEq verbal`. Routed directly through `Modal.reads_off_iff_fibers`. -/
theorem verbalInvariant_iff_closed {Full : Type u} {Verbal : Type v}
    (verbal : Full → Verbal) (Holds : Full → Prop) :
    VerbalInvariant verbal Holds ↔ Closed (VerbalEq verbal) Holds :=
  ⟨fun ⟨cert, hCert⟩ =>
     (factorizing_cert_iff_closed (Agree := VerbalEq verbal) (PropU := Holds)).mp
       ⟨fun x => cert (verbal x), verbal_cert_closed verbal cert, hCert⟩,
   fun hClosed =>
     match (reads_off_iff_fibers verbal Holds).mpr
       (fun s t hEq => ⟨fun hs => hClosed s hs t hEq, fun ht => hClosed t ht s hEq.symm⟩) with
     | ⟨d, hd⟩ => ⟨d, fun x => (hd x).symm⟩⟩

/-- **Situationality Refutes Every Verbal-Only Rule (`situational_refutes_verbal_cert`, `0` axioms):**
Direct specialization of `Modal.agree_refutes_closed_cert`: whenever `x₁, x₂` share the same verbal
expression while `Holds x₁` and `¬ Holds x₂`, any verbal-only certificate `cert : Verbal → Prop`
fails soundness, fails completeness, and cannot be both. -/
theorem situational_refutes_verbal_cert {Full : Type u} {Verbal : Type v}
    {verbal : Full → Verbal} {Holds : Full → Prop}
    {x₁ x₂ : Full} (hEq : verbal x₁ = verbal x₂) (hYes : Holds x₁) (hNo : ¬ Holds x₂)
    (cert : Verbal → Prop) :
    ((∀ x, cert (verbal x) → Holds x) → ¬ cert (verbal x₁)) ∧
    ((∀ x, Holds x → cert (verbal x)) → cert (verbal x₂)) ∧
    ¬ ((∀ x, Holds x → cert (verbal x)) ∧ (∀ x, cert (verbal x) → Holds x)) :=
  agree_refutes_closed_cert (Agree := VerbalEq verbal) (PropU := Holds)
    hEq hYes hNo (fun x => cert (verbal x)) (verbal_cert_closed verbal cert)

/-- Any situational split rules out verbal invariance. -/
theorem situational_not_verbalInvariant {Full : Type u} {Verbal : Type v}
    {verbal : Full → Verbal} {Holds : Full → Prop}
    (hSit : Situational verbal Holds) : ¬ VerbalInvariant verbal Holds :=
  fun ⟨cert, hCert⟩ =>
    match hSit with
    | ⟨_, _, hEq, hYes, hNo⟩ =>
      (situational_refutes_verbal_cert hEq hYes hNo cert).2.2
        ⟨fun x hx => (hCert x).mpr hx, fun x hx => (hCert x).mp hx⟩

/-! ## 3. Loss Attribution, Constructive Coordinate Localization & Widening Restoration -/

/-- Under a lossless `(verbal, dropped)` pairing, every situational pair `(x₁, x₂)` must differ in
its dropped ledger `dropped x₁ ≠ dropped x₂`. -/
theorem situational_witnesses_dropped_diff {Full : Type u} {Verbal : Type v} {Loss : Type w}
    (vp : VerbalProjection Full Verbal Loss) (hLossless : LosslessPairing vp)
    {Holds : Full → Prop} {x₁ x₂ : Full}
    (hEq : vp.verbal x₁ = vp.verbal x₂) (hYes : Holds x₁) (hNo : ¬ Holds x₂) :
    vp.dropped x₁ ≠ vp.dropped x₂ :=
  fun hDropEq =>
    have hFullEq : x₁ = x₂ := hLossless x₁ x₂ hEq hDropEq
    hNo (Eq.subst (motive := Holds) hFullEq hYes)

/-- Constructive search on `Fin n` (`0` axioms, no `Classical.choice`): if two `Fin n`-indexed
vectors are not everywhere equal and equality is decidable at each coordinate, constructively
exhibits an explicit differing coordinate `i : Fin n`. -/
theorem exists_diff_fin_coord {Val : Type z}
    (decEq : ∀ a b : Val, Decidable (a = b)) :
    ∀ {n : Nat} (f g : Fin n → Val),
      (¬ ∀ i : Fin n, f i = g i) → ∃ i : Fin n, f i ≠ g i
  | 0, _, _, hNotAll =>
    False.elim (hNotAll fun i => Fin.elim0 i)
  | n + 1, f, g, hNotAll =>
    match decEq (f ⟨0, Nat.zero_lt_succ n⟩) (g ⟨0, Nat.zero_lt_succ n⟩) with
    | isFalse hNe => ⟨⟨0, Nat.zero_lt_succ n⟩, hNe⟩
    | isTrue hHead =>
      have hTailNotAll : ¬ ∀ j : Fin n, f j.succ = g j.succ := fun hTail =>
        hNotAll fun i =>
          match i with
          | ⟨0, _⟩ => hHead
          | ⟨k + 1, hk⟩ => hTail ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      match exists_diff_fin_coord decEq (fun j => f j.succ) (fun j => g j.succ) hTailNotAll with
      | ⟨j, hj⟩ => ⟨j.succ, hj⟩

/-- **Constructive Dropped-Coordinate Localization (`situational_localizes_dropped_coord`, `0` axioms):**
When the dropped ledger consists of `n` decidable coordinates `coord : Fin n → Full → Val`
completing `verbal` to a lossless description, every situational split `(x₁, x₂)` constructively
pinpoints a specific dropped coordinate `i : Fin n` on which `x₁` and `x₂` disagree. -/
theorem situational_localizes_dropped_coord {Full : Type u} {Verbal : Type v} {Val : Type z}
    {n : Nat} (verbal : Full → Verbal) (coord : Fin n → Full → Val)
    (decEq : ∀ a b : Val, Decidable (a = b))
    (hComplete : ∀ x y, verbal x = verbal y → (∀ i : Fin n, coord i x = coord i y) → x = y)
    {Holds : Full → Prop} {x₁ x₂ : Full}
    (hEq : verbal x₁ = verbal x₂) (hYes : Holds x₁) (hNo : ¬ Holds x₂) :
    ∃ i : Fin n, coord i x₁ ≠ coord i x₂ :=
  exists_diff_fin_coord decEq (fun i => coord i x₁) (fun i => coord i x₂) fun hAll =>
    hNo (Eq.subst (motive := Holds) (hComplete x₁ x₂ hEq hAll) hYes)

theorem paired_projection_verbalInvariant {Full : Type u} {Verbal : Type v} {Loss : Type w}
    (vp : VerbalProjection Full Verbal Loss) (hLossless : LosslessPairing vp) (Holds : Full → Prop) :
    VerbalInvariant (fun x => (vp.verbal x, vp.dropped x)) Holds :=
  (verbalInvariant_iff_closed _ _).mpr fun x hx y h =>
    Eq.subst (motive := Holds) (hLossless x y (congrArg Prod.fst h) (congrArg Prod.snd h)) hx

/-- **Widening by Dropped Ledger Restores Exactness (`widening_by_dropped_restores_exactness`, `0` axioms):**
Re-exposing the dropped ledger via `fun x => (vp.verbal x, vp.dropped x)` strictly refines
`VerbalEq vp.verbal`, restores an exact closed certificate for every predicate `Holds`, and
separates every situational split `(x₁, x₂)`. Routed through `Modal.widening_refines_separates`. -/
theorem widening_by_dropped_restores_exactness {Full : Type u} {Verbal : Type v} {Loss : Type w}
    (vp : VerbalProjection Full Verbal Loss) (hLossless : LosslessPairing vp)
    {Holds : Full → Prop} {x₁ x₂ : Full}
    (hEq : vp.verbal x₁ = vp.verbal x₂) (hYes : Holds x₁) (hNo : ¬ Holds x₂) :
    VerbalInvariant (fun x => (vp.verbal x, vp.dropped x)) Holds ∧
    (∀ cert : Full → Prop, Closed (VerbalEq vp.verbal) cert →
      Closed (VerbalEq (fun x => (vp.verbal x, vp.dropped x))) cert) ∧
    (¬ ∃ cert : Full → Prop, Closed (VerbalEq vp.verbal) cert ∧ ∀ x, cert x ↔ Holds x) ∧
    (¬ VerbalEq (fun x => (vp.verbal x, vp.dropped x)) x₁ x₂) ∧
    (∃ a b, VerbalEq vp.verbal a b ∧ ¬ VerbalEq (fun x => (vp.verbal x, vp.dropped x)) a b) :=
  have hRefines : ∀ x y, VerbalEq (fun z => (vp.verbal z, vp.dropped z)) x y → VerbalEq vp.verbal x y :=
    fun _ _ h => congrArg Prod.fst h
  have hInv := paired_projection_verbalInvariant vp hLossless Holds
  ⟨hInv, widening_refines_separates hRefines hEq hYes hNo
    ⟨Holds, (verbalInvariant_iff_closed _ _).mp hInv, fun _ => Iff.rfl⟩⟩

/-! ## 4. Premise Ablation Soundness (Benign Compression vs. Certified Situational Dependency) -/

/-- **Benign Compression (`benign_drop_preserves_equivalence`, `0` axioms):**
When a dropped premise `DroppedPrem` is entailed by the kept premises `Kept`, omitting
`DroppedPrem` leaves the conditional statement logically equivalent everywhere. -/
theorem benign_drop_preserves_equivalence {Full : Type u}
    (Kept DroppedPrem Concl : Full → Prop)
    (hRedundant : ∀ x, Kept x → DroppedPrem x) :
    ∀ x, ((Kept x ∧ DroppedPrem x) → Concl x) ↔ (Kept x → Concl x) :=
  fun x => ⟨fun h hk => h ⟨hk, hRedundant x hk⟩, fun h hkd => h hkd.1⟩

/-- Dropping an entailed premise preserves verbal invariance without introducing new splits. -/
theorem benign_drop_preserves_verbalInvariant {Full : Type u} {Verbal : Type v}
    (verbal : Full → Verbal) (Kept DroppedPrem Concl : Full → Prop)
    (hRedundant : ∀ x, Kept x → DroppedPrem x)
    (hInv : VerbalInvariant verbal (fun x => (Kept x ∧ DroppedPrem x) → Concl x)) :
    VerbalInvariant verbal (fun x => Kept x → Concl x) :=
  match hInv with
  | ⟨cert, hCert⟩ =>
    ⟨cert, fun x => (hCert x).trans (benign_drop_preserves_equivalence Kept DroppedPrem Concl hRedundant x)⟩

/-- **Premise Ablation Certifies Situationality (`ablation_split_certifies_situational`, `0` axioms):**
When two states `x₁, x₂` agree on `verbal` and both satisfy the kept verbal conditions `Kept`,
while `x₁` satisfies `DroppedPrem` and `Concl` whereas `x₂` violates both, `DroppedPrem` is a
certified situational dependency: `Concl` is situational relative to `verbal`, `Kept → Concl` is
refuted, and no verbal-only certificate captures `Concl`. -/
theorem ablation_split_certifies_situational {Full : Type u} {Verbal : Type v}
    {verbal : Full → Verbal} {Kept DroppedPrem Concl : Full → Prop}
    {x₁ x₂ : Full}
    (hEq : verbal x₁ = verbal x₂)
    (hKept₁ : Kept x₁) (hKept₂ : Kept x₂)
    (hDrop₁ : DroppedPrem x₁) (hDrop₂ : ¬ DroppedPrem x₂)
    (hYes : Concl x₁) (hNo : ¬ Concl x₂) :
    Situational verbal Concl ∧
    (¬ VerbalInvariant verbal Concl) ∧
    (¬ ∀ x, Kept x → Concl x) ∧
    (Kept x₁ ∧ DroppedPrem x₁ ∧ Concl x₁) ∧
    (Kept x₂ ∧ ¬ DroppedPrem x₂ ∧ ¬ Concl x₂) :=
  have hSit : Situational verbal Concl := ⟨x₁, x₂, hEq, hYes, hNo⟩
  ⟨hSit,
   situational_not_verbalInvariant hSit,
   fun hAll => hNo (hAll x₂ hKept₂),
   ⟨hKept₁, hDrop₁, hYes⟩,
   ⟨hKept₂, hDrop₂, hNo⟩⟩

theorem ablation_individual_necessity {Full : Type u} {Verbal : Type v}
    {verbal : Full → Verbal} {Kept OtherPrems DroppedPrem Concl : Full → Prop} {x y : Full}
    (hEq : verbal x = verbal y) (hx : Kept x ∧ OtherPrems x) (hy : Kept y ∧ OtherPrems y)
    (hp : DroppedPrem x) (hnp : ¬ DroppedPrem y) (hc : Concl x) (hnc : ¬ Concl y) :
    Situational verbal Concl ∧ ¬ ∀ z, (Kept z ∧ OtherPrems z) → Concl z :=
  have result := ablation_split_certifies_situational hEq hx hy hp hnp hc hnc
  ⟨result.1, result.2.2.1⟩

end ProjectionAudit
