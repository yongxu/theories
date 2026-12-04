/-
Cognitive-Generative Grammar (CGG v1.0) — Flagship Metatheory (T1-T7).
All proofs are strictly constructive and Init-only (0 axioms: []).
-/
import CognitiveGrammar.Semantics

set_option genInjectivity false

namespace CognitiveGrammar

universe u v

/-! ## Elementary Boolean & Nat Helpers (Zero-Axiom) -/

theorem bool_and_true {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> constructor <;> intro h
  all_goals first | exact ⟨rfl, rfl⟩ | rfl | exact Bool.noConfusion h | exact Bool.noConfusion h.1 | exact Bool.noConfusion h.2

theorem natEq_refl (n : Nat) : natEq n n = true := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih

theorem eq_of_natEq {m n : Nat} : natEq m n = true → m = n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => intro _; rfl
    | succ _ => intro h; cases h
  | succ m ih =>
    cases n with
    | zero => intro h; cases h
    | succ n =>
      intro h
      exact congrArg Nat.succ (ih h)

theorem natLe_refl (n : Nat) : natLe n n = true := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih

theorem natLe_min_left (a b : Nat) : natLe (natMin a b) a = true := by
  unfold natMin
  cases h : natLe a b with
  | true => exact natLe_refl a
  | false =>
    induction a generalizing b with
    | zero => cases h
    | succ a ih =>
      cases b with
      | zero => rfl
      | succ b => exact ih b h

theorem natLe_min_right (a b : Nat) : natLe (natMin a b) b = true := by
  unfold natMin
  cases h : natLe a b with
  | true => exact h
  | false => exact natLe_refl b

theorem natMin_comm (a b : Nat) : natMin a b = natMin b a := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => rfl
  | succ a ih =>
    cases b with
    | zero => rfl
    | succ b =>
      unfold natMin
      change (match natLe a b with | true => a + 1 | false => b + 1) =
             (match natLe b a with | true => b + 1 | false => a + 1)
      cases h1 : natLe a b <;> cases h2 : natLe b a
      · -- both false impossible
        exfalso
        clear ih
        induction a generalizing b with
        | zero => cases h1
        | succ a ih2 =>
          cases b with
          | zero => cases h2
          | succ b => exact ih2 b h1 h2
      · rfl
      · rfl
      · -- both true -> a = b
        have heq : a = b := by
          clear ih
          induction a generalizing b with
          | zero =>
            cases b with
            | zero => rfl
            | succ b => cases h2
          | succ a ih2 =>
            cases b with
            | zero => cases h1
            | succ b => exact congrArg Nat.succ (ih2 b h1 h2)
        subst heq
        rfl

/-! ## T1: Exact Lossless Higher-Order Reification (Abstraction II) -/

theorem reify_unfold_id {α : Type u} {β : Type v} (f : α → β) :
    unfoldDyn (reifyDyn f) = f :=
  rfl

theorem unfold_reify_id {α : Type u} {β : Type v} (obj : DynObj α β) :
    reifyDyn (unfoldDyn obj) = obj :=
  rfl

theorem metaApply_reify {α : Type u} {β : Type v} {γ : Type u}
    (F : DynObj (DynObj α β) γ) (f : α → β) :
    metaApply F f = F.fn ⟨f⟩ :=
  rfl

theorem orderTower_lift_unfold {n : Nat} {α : Type u}
    (f : OrderTower n α → OrderTower n α) :
    unfoldStep (liftStep f) = f :=
  rfl

theorem shengTower_roundtrip {α : Type u} (step : α → α) :
    unfoldStep (buildShengTower step).stage2Object = step :=
  rfl

/-! ## T2: Coarse-Graining Blindness & Exact Nominalization (Abstraction I) -/

theorem coarsening_blindness {X : Type u} {S : Type v}
    (π : X → S) (P : X → Prop)
    (hfac : FactorsThrough π P) {x y : X} (hmerge : π x = π y) :
    P x ↔ P y := by
  rcases hfac with ⟨Q, hQ⟩
  have hx := hQ x
  have hy := hQ y
  rw [hmerge] at hx
  exact Iff.trans hx hy.symm

theorem exact_nominalization_iff_fiber_constant {X : Type u} {S : Type v}
    (π : X → S) (sec : S → X) (hsec : HasSection π sec) (P : X → Prop) :
    FactorsThrough π P ↔ (∀ x y, π x = π y → (P x ↔ P y)) := by
  constructor
  · intro hfac x y hmerge
    exact coarsening_blindness π P hfac hmerge
  · intro hconst
    refine ⟨fun s => P (sec s), fun x => ?_⟩
    exact hconst x (sec (π x)) (hsec x).symm

theorem lossTag_le_refl (l : LossTag) : LossTag.le l l = true := by
  cases l with
  | exact => rfl
  | coarsened => rfl
  | finiteWindow h => exact natLe_refl h

theorem coarsening_loss_monotone_left (l r : LossTag) :
    LossTag.le l (LossTag.join l r) = true := by
  cases l with
  | exact => rfl
  | coarsened =>
    cases r with
    | exact => rfl
    | coarsened => rfl
    | finiteWindow _ => rfl
  | finiteWindow h1 =>
    cases r with
    | exact => exact natLe_refl h1
    | coarsened => exact natLe_refl h1
    | finiteWindow h2 => exact natLe_min_left h1 h2

theorem coarsening_loss_monotone_right (l r : LossTag) :
    LossTag.le r (LossTag.join l r) = true := by
  cases r with
  | exact => rfl
  | coarsened =>
    cases l with
    | exact => rfl
    | coarsened => rfl
    | finiteWindow _ => rfl
  | finiteWindow h2 =>
    cases l with
    | exact => exact natLe_refl h2
    | coarsened => exact natLe_refl h2
    | finiteWindow h1 => exact natLe_min_right h1 h2

theorem lossTag_join_comm (l r : LossTag) :
    LossTag.join l r = LossTag.join r l := by
  cases l with
  | exact =>
    cases r <;> rfl
  | coarsened =>
    cases r <;> rfl
  | finiteWindow h1 =>
    cases r with
    | exact => rfl
    | coarsened => rfl
    | finiteWindow h2 => exact congrArg LossTag.finiteWindow (natMin_comm h1 h2)

/-! ## T3: Dynamics-as-Structure & River Persistence (河流定理) -/

theorem closed_along_reach {α : Type u} (R : Rel α) (P : α → Prop)
    (hclosed : closedPred R P) {x y : α} (hx : P x) (hreach : Reach R x y) :
    P y := by
  induction hreach with
  | refl _ => exact hx
  | step hxy _ ih => exact ih (hclosed _ hx _ hxy)

theorem gfp_greatest_invariant {α : Type u} (R : Rel α) (G K : α → Prop)
    (hguard : ∀ x, K x → G x) (hclosed : closedPred R K) :
    ∀ x, K x → Gfp (guardBoxOp R G) x := by
  intro x hx
  refine ⟨K, ?_, hx⟩
  intro y hy
  exact ⟨hguard y hy, hclosed y hy⟩

theorem gfp_fixed {α : Type u} (F : (α → Prop) → (α → Prop))
    (hmono : MonotoneOp F) (x : α) :
    Gfp F x ↔ F (Gfp F) x := by
  constructor
  · intro hx
    rcases hx with ⟨K, hpost, hKx⟩
    have hin : ∀ y, K y → Gfp F y := fun y hy => ⟨K, hpost, hy⟩
    exact hmono K (Gfp F) hin x (hpost x hKx)
  · intro hF
    let K : α → Prop := fun y => Gfp F y ∨ F (Gfp F) y
    have hsub : ∀ z, Gfp F z → K z := fun z hz => Or.inl hz
    have hpost : PostFixed F K := by
      intro y hy
      cases hy with
      | inl hG =>
        rcases hG with ⟨K0, hK0, hK0y⟩
        have hin : ∀ z, K0 z → K z := fun z hz => hsub z ⟨K0, hK0, hz⟩
        exact hmono K0 K hin y (hK0 y hK0y)
      | inr hFG =>
        exact hmono (Gfp F) K hsub y hFG
    exact ⟨K, hpost, Or.inr hF⟩

theorem river_guardBox_monotone (G : RiverState → Prop) :
    MonotoneOp (guardBoxOp (contRel riverStepRel riverClass) G) := by
  intro P Q hPQ x hx
  exact ⟨hx.1, fun y hy => hPQ y (hx.2 y hy)⟩

theorem river_persists_while_parts_always_change (s : RiverState) (n : Nat) :
    (riverIter s n).shape = s.shape ∧ riverStep (riverIter s n) ≠ riverIter s n := by
  induction n with
  | zero =>
    constructor
    · rfl
    · intro heq
      have h : (riverStep s).waterId = s.waterId := congrArg RiverState.waterId heq
      exact Nat.ne_of_gt (Nat.lt_succ_self s.waterId) h
  | succ k ih =>
    constructor
    · exact ih.1
    · intro heq
      have h : (riverStep (riverIter s (k + 1))).waterId = (riverIter s (k + 1)).waterId :=
        congrArg RiverState.waterId heq
      exact Nat.ne_of_gt (Nat.lt_succ_self _) h

theorem river_cont_gfp (s0 : RiverState) :
    Gfp (guardBoxOp (contRel riverStepRel riverClass) (fun s => s.shape = s0.shape)) s0 := by
  refine gfp_greatest_invariant (contRel riverStepRel riverClass)
    (fun s => s.shape = s0.shape) (fun s => s.shape = s0.shape)
    (fun _ h => h) ?_ s0 rfl
  intro x hx y hy
  exact hy.2.symm.trans hx

/-! ## T4: Lawvere Self-Reification Diagonal Wall -/

theorem self_reification_diagonal_wall {A : Type u} {B : Type v}
    (say : A → A → B) (shift : B → B) (hmove : ∀ b, shift b ≠ b) :
    ¬ ∃ a, ∀ x, say a x = shift (say x x) := by
  intro h
  rcases h with ⟨a, ha⟩
  exact hmove (say a a) (ha a).symm

theorem prop_self_reification_incomplete {A : Type u} (repr : A → (A → Prop)) :
    ¬ ∃ a, ∀ x, repr a x ↔ ¬ repr x x := by
  intro h
  rcases h with ⟨a, ha⟩
  have hdiag := ha a
  exact (hdiag.mp (hdiag.mpr (fun hself => hdiag.mp hself hself)))
    (hdiag.mpr (fun hself => hdiag.mp hself hself))

/-! ## T5: Dual Firewalls & Taint Lattice Laws -/

private theorem memNat_true_of_append_left (x : Nat) (xs ys : List Nat) :
    memNat x xs = true → memNat x (xs ++ ys) = true := by
  induction xs with
  | nil => intro h; cases h
  | cons a rest ih =>
    intro h
    change (match natEq x a with | true => true | false => memNat x (rest ++ ys)) = true
    cases hEq : natEq x a with
    | true => rfl
    | false =>
      change (match natEq x a with | true => true | false => memNat x rest) = true at h
      rw [hEq] at h
      exact ih h

private theorem memNat_true_of_append_right (x : Nat) (xs ys : List Nat) :
    memNat x ys = true → memNat x (xs ++ ys) = true := by
  induction xs with
  | nil => intro h; exact h
  | cons a rest ih =>
    intro h
    change (match natEq x a with | true => true | false => memNat x (rest ++ ys)) = true
    cases natEq x a with
    | true => rfl
    | false => exact ih h

private theorem memNat_subset {x : Nat} {xs ys : List Nat} :
    memNat x xs = true → subsetNat xs ys = true → memNat x ys = true := by
  induction xs with
  | nil => intro h _; cases h
  | cons a rest ih =>
    intro hmem hsub
    have hpair := bool_and_true.mp hsub
    change (match natEq x a with | true => true | false => memNat x rest) = true at hmem
    cases hEq : natEq x a with
    | true =>
      have hxa := eq_of_natEq hEq
      subst hxa
      exact hpair.1
    | false =>
      rw [hEq] at hmem
      exact ih hmem hpair.2

private theorem subsetNat_of_forall {xs ys : List Nat}
    (h : ∀ x, memNat x xs = true → memNat x ys = true) :
    subsetNat xs ys = true := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    apply bool_and_true.mpr
    constructor
    · apply h
      change (match natEq a a with | true => true | false => memNat a rest) = true
      rw [natEq_refl a]
    · apply ih
      intro x hx
      apply h
      change (match natEq x a with | true => true | false => memNat x rest) = true
      cases natEq x a with
      | true => rfl
      | false => exact hx

theorem subsetNat_refl (xs : List Nat) : subsetNat xs xs = true :=
  subsetNat_of_forall (fun _ h => h)

theorem subsetNat_trans {xs ys zs : List Nat}
    (h1 : subsetNat xs ys = true) (h2 : subsetNat ys zs = true) :
    subsetNat xs zs = true :=
  subsetNat_of_forall (fun _ hx => memNat_subset (memNat_subset hx h1) h2)

theorem subsetNat_append_left (xs ys : List Nat) :
    subsetNat xs (xs ++ ys) = true :=
  subsetNat_of_forall (fun x hx => memNat_true_of_append_left x xs ys hx)

theorem subsetNat_append_right (xs ys : List Nat) :
    subsetNat ys (xs ++ ys) = true :=
  subsetNat_of_forall (fun x hx => memNat_true_of_append_right x xs ys hx)

theorem stratum_le_refl (s : Stratum) : Stratum.le s s = true := by
  cases s <;> rfl

theorem stratum_le_trans {a b c : Stratum}
    (h1 : Stratum.le a b = true) (h2 : Stratum.le b c = true) :
    Stratum.le a c = true := by
  cases a <;> cases b <;> cases c <;>
    first | rfl | exact Bool.noConfusion h1 | exact Bool.noConfusion h2

theorem stratum_join_le_left (a b : Stratum) :
    Stratum.le a (Stratum.join a b) = true := by
  cases a <;> cases b <;> rfl

theorem stratum_join_le_right (a b : Stratum) :
    Stratum.le b (Stratum.join a b) = true := by
  cases a <;> cases b <;> rfl

theorem taint_le_refl (t : Taint) : Taint.le t t = true := by
  apply bool_and_true.mpr
  constructor
  · apply bool_and_true.mpr
    exact ⟨stratum_le_refl _, subsetNat_refl _⟩
  · exact subsetNat_refl _

theorem taint_le_trans {a b c : Taint}
    (h1 : Taint.le a b = true) (h2 : Taint.le b c = true) :
    Taint.le a c = true := by
  have p1 := bool_and_true.mp h1
  have q1 := bool_and_true.mp p1.1
  have p2 := bool_and_true.mp h2
  have q2 := bool_and_true.mp p2.1
  apply bool_and_true.mpr
  constructor
  · apply bool_and_true.mpr
    exact ⟨stratum_le_trans q1.1 q2.1, subsetNat_trans q1.2 q2.2⟩
  · exact subsetNat_trans p1.2 p2.2

theorem taint_join_le_left (a b : Taint) :
    Taint.le a (Taint.join a b) = true := by
  apply bool_and_true.mpr
  constructor
  · apply bool_and_true.mpr
    exact ⟨stratum_join_le_left _ _, subsetNat_append_left _ _⟩
  · exact subsetNat_append_left _ _

theorem taint_join_le_right (a b : Taint) :
    Taint.le b (Taint.join a b) = true := by
  apply bool_and_true.mpr
  constructor
  · apply bool_and_true.mpr
    exact ⟨stratum_join_le_right _ _, subsetNat_append_right _ _⟩
  · exact subsetNat_append_right _ _

theorem cleanS1_join {a b : Taint}
    (ha : a.isCleanS1 = true) (hb : b.isCleanS1 = true) :
    (Taint.join a b).isCleanS1 = true := by
  cases a with | mk sa oa ea =>
  cases b with | mk sb ob eb =>
  cases sa <;> cases oa <;> cases ea <;> cases sb <;> cases ob <;> cases eb <;>
    first | rfl | exact Bool.noConfusion ha | exact Bool.noConfusion hb

theorem cleanS1_comb_seq {a b : CGGExpr}
    (ha : a.isCleanS1 = true) (hb : b.isCleanS1 = true) :
    (CGGExpr.seq a b).isCleanS1 = true :=
  cleanS1_join ha hb

theorem firewall2_param_indep_not_entails {D : Type u} {V : Type v}
    (law : D → V → Prop) (target : D → V → Prop)
    (hind : ParamIndep law) {d : D} {v v0 : V}
    (hwit : law d v) (hcounter : ¬ target d v0) :
    ¬ (∀ d' v', law d' v' → target d' v') := by
  intro hent
  exact hcounter (hent d v0 (hind d v v0 hwit))

theorem firewall1_finite_prefix_cannot_certify_eternal {A : Type u}
    (T : Nat) (M P : (Nat → A) → Prop)
    (hclosed : WindowClosed T M) {tr1 tr2 : Nat → A}
    (hwin : WindowEq T tr1 tr2) (hp1 : P tr1) (hp2 : ¬ P tr2) :
    ¬ (∀ tr, M tr ↔ P tr) := by
  intro hiff
  have hm1 : M tr1 := (hiff tr1).mpr hp1
  have hm2 : M tr2 := hclosed tr1 tr2 hwin hm1
  exact hp2 ((hiff tr2).mp hm2)

/-! ## T6: Classical Chinese Combinator Algebra (能 / 所 / 相 / 生生) -/

theorem dom_converse_iff_cod {α : Type u} (R : Rel α) (x : α) :
    domProjSem (converseRel R) x ↔ codProjSem R x :=
  Iff.rfl

theorem cod_converse_iff_dom {α : Type u} (R : Rel α) (x : α) :
    codProjSem (converseRel R) x ↔ domProjSem R x :=
  Iff.rfl

theorem mutual_symm {α : Type u} (R : Rel α) {x y : α} :
    mutualRel R x y → mutualRel R y x :=
  fun h => ⟨h.2, h.1⟩

theorem mutual_iff_meet_converse {α : Type u} (R : Rel α) (x y : α) :
    mutualRel R x y ↔ meetRel R (converseRel R) x y :=
  Iff.rfl

theorem gfp_renewal_fixed {α : Type u} (R : Rel α) (E : ClassRel α) (G : α → Prop) (x : α) :
    Gfp (guardBoxOp (contRel R E) G) x ↔
      guardBoxOp (contRel R E) G (Gfp (guardBoxOp (contRel R E) G)) x := by
  apply gfp_fixed
  intro P Q hPQ y hy
  exact ⟨hy.1, fun z hz => hPQ z (hy.2 z hz)⟩

/-! ## T7: Faithful PRC2 Construction Embedding -/

theorem prc2_embed_preserves_cleanS1 (c : PRC2Constr) (a b : CGGExpr)
    (ha : a.isCleanS1 = true) (hb : b.isCleanS1 = true) :
    (embedPRC2 c a b).isCleanS1 = true := by
  cases c
  · exact cleanS1_join ha hb
  · exact cleanS1_join ha hb
  · exact cleanS1_join hb ha
  · exact cleanS1_join ha hb
  · exact cleanS1_join ha hb

theorem prc2_embed_preserves_loss (c : PRC2Constr) (a b : CGGExpr) :
    (embedPRC2 c a b).loss = LossTag.join a.loss b.loss := by
  cases c
  · rfl
  · rfl
  · exact lossTag_join_comm b.loss a.loss
  · rfl
  · rfl

theorem prc2_embed_family_exact (c : PRC2Constr) (a b : CGGExpr) :
    (embedPRC2 c a b).family =
      match c with
      | .modify => .boundaryQual
      | .object => .projectionRole
      | .subjectPred => .projectionRole
      | .resultative => .composeCoupling
      | .coordinate => .composeCoupling := by
  cases c <;> rfl

end CognitiveGrammar
