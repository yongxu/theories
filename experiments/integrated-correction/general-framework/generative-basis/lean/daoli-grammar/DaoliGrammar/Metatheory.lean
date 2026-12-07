/-
Cognitive-Generative Grammar (CGG v1.0) — Flagship Metatheory (T1-T7).
All proofs are strictly constructive and Init-only (0 axioms: []).
-/
import DaoliGrammar.Semantics

set_option genInjectivity false

namespace CognitiveGrammar

universe u v

/-! ## Elementary Boolean & Nat Helpers (Aliases onto CognitiveSubstrate) -/

abbrev bool_and_true {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true :=
  CognitiveSubstrate.bool_and_true

abbrev natEq_refl (n : Nat) : natEq n n = true :=
  CognitiveSubstrate.natEq_refl n

abbrev eq_of_natEq {m n : Nat} : natEq m n = true → m = n :=
  CognitiveSubstrate.eq_of_natEq

abbrev natLe_refl (n : Nat) : natLe n n = true :=
  CognitiveSubstrate.natLe_refl n

abbrev natLe_min_left (a b : Nat) : natLe (natMin a b) a = true :=
  CognitiveSubstrate.natLe_min_left a b

abbrev natLe_min_right (a b : Nat) : natLe (natMin a b) b = true :=
  CognitiveSubstrate.natLe_min_right a b

abbrev natMin_comm (a b : Nat) : natMin a b = natMin b a :=
  CognitiveSubstrate.natMin_comm a b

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
    P y :=
  Reach.recOn (motive := fun a b => P a → P b) hreach (fun _ h => h)
    (fun hab _ ih ha => ih (hclosed _ ha _ hab)) hx

theorem gfp_greatest_invariant {α : Type u} (R : Rel α) (G K : α → Prop)
    (hguard : ∀ x, K x → G x) (hclosed : closedPred R K) :
    ∀ x, K x → Gfp (guardBoxOp R G) x :=
  Becoming.Kernel.Modal.gfp_greatest (fun y hy => ⟨hguard y hy, hclosed y hy⟩)

theorem gfp_fixed {α : Type u} (F : (α → Prop) → (α → Prop))
    (hmono : MonotoneOp F) (x : α) :
    Gfp F x ↔ F (Gfp F) x :=
  Becoming.Kernel.Modal.gfp_fixed hmono x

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
    (hind : Becoming.Kernel.Modal.ParamIndep law) {d : D} {v v0 : V}
    (hwit : law d v) (hcounter : ¬ target d v0) :
    ¬ (∀ d' v', law d' v' → target d' v') :=
  Becoming.Kernel.Modal.ParamIndep.cannot_entail_dep hind hwit hcounter

theorem firewall1_finite_prefix_cannot_certify_eternal {A : Type u}
    (T : Nat) (M P : (Nat → A) → Prop)
    (hclosed : WindowClosed T M) {tr1 tr2 : Nat → A}
    (hwin : WindowEq T tr1 tr2) (hp1 : P tr1) (hp2 : ¬ P tr2) :
    ¬ (∀ tr, M tr ↔ P tr) :=
  let hRef := Becoming.Kernel.Modal.agree_refutes_closed_cert hwin hp1 hp2 M hclosed
  fun hiff => hRef.2.2 ⟨fun u hu => (hiff u).mpr hu, fun u hu => (hiff u).mp hu⟩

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

/-! ## T8: Canonical Wall 3 AST Lossless Codec & 8-Generator Padoa Independence -/

def encodeStratum : Stratum → Nat
  | .s1 => 0
  | .s2 => 1
  | .s3 => 2
  | .u => 3

def decodeStratum? : Nat → Option Stratum
  | 0 => some .s1
  | 1 => some .s2
  | 2 => some .s3
  | 3 => some .u
  | _ + 4 => none

theorem decodeStratum_encodeStratum (s : Stratum) :
    decodeStratum? (encodeStratum s) = some s := by
  cases s <;> rfl

def encodeRoleSlot : RoleSlot → Nat
  | .agent => 0
  | .patient => 1
  | .subject => 2
  | .means => 3
  | .target => 4
  | .context => 5
  | .rel => 6
  | .scale => 7
  | .domain => 8
  | .result => 9
  | .body => 10

def decodeRoleSlot? : Nat → Option RoleSlot
  | 0 => some .agent
  | 1 => some .patient
  | 2 => some .subject
  | 3 => some .means
  | 4 => some .target
  | 5 => some .context
  | 6 => some .rel
  | 7 => some .scale
  | 8 => some .domain
  | 9 => some .result
  | 10 => some .body
  | _ + 11 => none

theorem decodeRoleSlot_encodeRoleSlot (r : RoleSlot) :
    decodeRoleSlot? (encodeRoleSlot r) = some r := by
  cases r <;> rfl

def encodeNatList : List Nat → List Nat
  | [] => [0]
  | x :: xs => 1 :: x :: encodeNatList xs

def decodeNatListAux : Nat → List Nat → Option (List Nat × List Nat)
  | 0, _ => none
  | fuel + 1, toks =>
    match toks with
    | [] => none
    | tag :: tail =>
      match tag with
      | 0 => some ([], tail)
      | 1 =>
        match tail with
        | [] => none
        | x :: rest =>
          match decodeNatListAux fuel rest with
          | some (xs, rem) => some (x :: xs, rem)
          | none => none
      | _ + 2 => none

theorem encodeNatList_pos : ∀ xs : List Nat, 1 ≤ (encodeNatList xs).length
  | [] => Nat.le_refl 1
  | _ :: _ => Nat.succ_le_succ (Nat.zero_le _)

theorem decodeNatListAux_encodeNatList (xs rest : List Nat) :
    ∀ fuel : Nat, (encodeNatList xs).length ≤ fuel →
      decodeNatListAux fuel (encodeNatList xs ++ rest) = some (xs, rest) := by
  induction xs with
  | nil =>
    intro fuel hfuel
    cases fuel with
    | zero => cases hfuel
    | succ k => rfl
  | cons x xs ih =>
    intro fuel hfuel
    cases fuel with
    | zero => cases hfuel
    | succ k =>
      have hk : (encodeNatList xs).length ≤ k :=
        Nat.le_trans (Nat.le_succ _) (Nat.le_of_succ_le_succ hfuel)
      change decodeNatListAux (k + 1) (1 :: x :: (encodeNatList xs ++ rest)) =
        some (x :: xs, rest)
      show (match decodeNatListAux k (encodeNatList xs ++ rest) with
        | some (ys, rem) => some (x :: ys, rem)
        | none => none) = some (x :: xs, rest)
      rw [ih k hk]

def encodeLossTag : LossTag → List Nat
  | .exact => [0]
  | .coarsened => [1]
  | .finiteWindow h => [2, h]

def decodeLossTagAux : List Nat → Option (LossTag × List Nat)
  | [] => none
  | tag :: tail =>
    match tag with
    | 0 => some (.exact, tail)
    | 1 => some (.coarsened, tail)
    | 2 =>
      match tail with
      | [] => none
      | h :: rest => some (.finiteWindow h, rest)
    | _ + 3 => none

theorem decodeLossTagAux_encodeLossTag (l : LossTag) (rest : List Nat) :
    decodeLossTagAux (encodeLossTag l ++ rest) = some (l, rest) := by
  cases l <;> rfl

/-- Canonical Wall 3 AST spanning `K_1..K_5` plus separated `K_6a`, `K_6b`, `K_6c`. -/
inductive Wall3AST where
  | atom (sym : CombinatorSymbol) (nameId : Nat) (st : Stratum)
  | appPi (fn arg : Wall3AST)
  | sigmaRefine (dom cod : Wall3AST) (role : RoleSlot)
  | prodSym (left right : Wall3AST) (taint : Taint)
  | quotientFiber (base : Wall3AST) (loss : LossTag)
  | fixpoint (seed step : Wall3AST)
  | fw1Gate (window : Nat) (body : Wall3AST)
  | fw2Gate (paramId : Nat) (body : Wall3AST)
  | wall4Gate (stage : Nat) (body : Wall3AST)

def encodeWall3AST : Wall3AST → List Nat
  | .atom sym nameId st => [0, sym.constId, nameId, encodeStratum st]
  | .appPi fn arg => 1 :: (encodeWall3AST fn ++ encodeWall3AST arg)
  | .sigmaRefine d c r => 2 :: encodeRoleSlot r :: (encodeWall3AST d ++ encodeWall3AST c)
  | .prodSym l r t =>
    3 :: encodeStratum t.stratum ::
      (encodeNatList t.offers ++ encodeNatList t.effVars ++ encodeWall3AST l ++ encodeWall3AST r)
  | .quotientFiber b l => 4 :: (encodeLossTag l ++ encodeWall3AST b)
  | .fixpoint s st => 5 :: (encodeWall3AST s ++ encodeWall3AST st)
  | .fw1Gate w b => 6 :: w :: encodeWall3AST b
  | .fw2Gate p b => 7 :: p :: encodeWall3AST b
  | .wall4Gate s b => 8 :: s :: encodeWall3AST b

theorem encodeWall3AST_pos : ∀ t : Wall3AST, 1 ≤ (encodeWall3AST t).length
  | .atom _ _ _ => Nat.succ_le_succ (Nat.zero_le _)
  | .appPi _ _ => Nat.succ_le_succ (Nat.zero_le _)
  | .sigmaRefine _ _ _ => Nat.succ_le_succ (Nat.zero_le _)
  | .prodSym _ _ _ => Nat.succ_le_succ (Nat.zero_le _)
  | .quotientFiber _ _ => Nat.succ_le_succ (Nat.zero_le _)
  | .fixpoint _ _ => Nat.succ_le_succ (Nat.zero_le _)
  | .fw1Gate _ _ => Nat.succ_le_succ (Nat.zero_le _)
  | .fw2Gate _ _ => Nat.succ_le_succ (Nat.zero_le _)
  | .wall4Gate _ _ => Nat.succ_le_succ (Nat.zero_le _)

def decodeWall3Aux : Nat → List Nat → Option (Wall3AST × List Nat)
  | 0, _ => none
  | fuel + 1, toks =>
    match toks with
    | [] => none
    | tag :: tail =>
      match tag with
      | 0 =>
        match tail with
        | [] => none
        | cid :: tail1 =>
          match tail1 with
          | [] => none
          | nid :: tail2 =>
            match tail2 with
            | [] => none
            | stCode :: rest =>
              match CombinatorSymbol.ofConstId? cid with
              | none => none
              | some sym =>
                match decodeStratum? stCode with
                | none => none
                | some st => some (.atom sym nid st, rest)
      | 1 =>
        match decodeWall3Aux fuel tail with
        | none => none
        | some (fn, rem1) =>
          match decodeWall3Aux fuel rem1 with
          | none => none
          | some (arg, rem2) => some (.appPi fn arg, rem2)
      | 2 =>
        match tail with
        | [] => none
        | rCode :: rest =>
          match decodeRoleSlot? rCode with
          | none => none
          | some r =>
            match decodeWall3Aux fuel rest with
            | none => none
            | some (d, rem1) =>
              match decodeWall3Aux fuel rem1 with
              | none => none
              | some (c, rem2) => some (.sigmaRefine d c r, rem2)
      | 3 =>
        match tail with
        | [] => none
        | stCode :: rest =>
          match decodeStratum? stCode with
          | none => none
          | some st =>
            match decodeNatListAux fuel rest with
            | none => none
            | some (offs, rem1) =>
              match decodeNatListAux fuel rem1 with
              | none => none
              | some (effs, rem2) =>
                match decodeWall3Aux fuel rem2 with
                | none => none
                | some (l, rem3) =>
                  match decodeWall3Aux fuel rem3 with
                  | none => none
                  | some (r, rem4) =>
                    some (.prodSym l r { stratum := st, offers := offs, effVars := effs }, rem4)
      | 4 =>
        match decodeLossTagAux tail with
        | none => none
        | some (l, rem1) =>
          match decodeWall3Aux fuel rem1 with
          | none => none
          | some (b, rem2) => some (.quotientFiber b l, rem2)
      | 5 =>
        match decodeWall3Aux fuel tail with
        | none => none
        | some (s, rem1) =>
          match decodeWall3Aux fuel rem1 with
          | none => none
          | some (st, rem2) => some (.fixpoint s st, rem2)
      | 6 =>
        match tail with
        | [] => none
        | w :: rest =>
          match decodeWall3Aux fuel rest with
          | none => none
          | some (b, rem) => some (.fw1Gate w b, rem)
      | 7 =>
        match tail with
        | [] => none
        | p :: rest =>
          match decodeWall3Aux fuel rest with
          | none => none
          | some (b, rem) => some (.fw2Gate p b, rem)
      | 8 =>
        match tail with
        | [] => none
        | s :: rest =>
          match decodeWall3Aux fuel rest with
          | none => none
          | some (b, rem) => some (.wall4Gate s b, rem)
      | _ + 9 => none

def decodeWall3AST (toks : List Nat) : Option Wall3AST :=
  match decodeWall3Aux toks.length toks with
  | none => none
  | some (t, rem) =>
    match rem with
    | [] => some t
    | _ :: _ => none

private theorem le_of_add_le_left {a b k : Nat} (h : a + b ≤ k) : a ≤ k :=
  Nat.le_trans (Nat.le_add_right a b) h

private theorem le_of_add_le_right {a b k : Nat} (h : a + b ≤ k) : b ≤ k :=
  Nat.le_trans (Nat.le_add_left b a) h

theorem decodeWall3Aux_encodeWall3AST (t : Wall3AST) :
    ∀ rest : List Nat, ∀ fuel : Nat, (encodeWall3AST t).length ≤ fuel →
      decodeWall3Aux fuel (encodeWall3AST t ++ rest) = some (t, rest) := by
  induction t with
  | atom sym nid st =>
    intro rest fuel hfuel
    cases fuel with
    | zero => cases hfuel
    | succ k =>
      change decodeWall3Aux (k + 1) (0 :: sym.constId :: nid :: encodeStratum st :: rest) =
        some (.atom sym nid st, rest)
      dsimp only [decodeWall3Aux]
      rw [combinatorSymbol_ofConstId_roundtrip sym]
      dsimp only
      rw [decodeStratum_encodeStratum st]
  | appPi fn arg ihFn ihArg =>
    intro rest fuel hfuel
    cases fuel with
    | zero => cases hfuel
    | succ k =>
      have hLen : (encodeWall3AST fn ++ encodeWall3AST arg).length + 1 ≤ k + 1 := hfuel
      have hSum : (encodeWall3AST fn).length + (encodeWall3AST arg).length ≤ k := by
        rw [← CognitiveSubstrate.listLengthAppend (encodeWall3AST fn) (encodeWall3AST arg)]
        exact Nat.le_of_succ_le_succ hLen
      have hFn : (encodeWall3AST fn).length ≤ k := le_of_add_le_left hSum
      have hArg : (encodeWall3AST arg).length ≤ k := le_of_add_le_right hSum
      change decodeWall3Aux (k + 1) (1 :: ((encodeWall3AST fn ++ encodeWall3AST arg) ++ rest)) =
        some (.appPi fn arg, rest)
      rw [CognitiveSubstrate.listAppendAssoc (encodeWall3AST fn) (encodeWall3AST arg) rest]
      dsimp only [decodeWall3Aux]
      rw [ihFn (encodeWall3AST arg ++ rest) k hFn]
      dsimp only
      rw [ihArg rest k hArg]
  | sigmaRefine d c r ihD ihC =>
    intro rest fuel hfuel
    cases fuel with
    | zero => cases hfuel
    | succ k =>
      have hLen : ((encodeWall3AST d ++ encodeWall3AST c).length + 1) + 1 ≤ k + 1 := hfuel
      have hSum : (encodeWall3AST d).length + (encodeWall3AST c).length ≤ k := by
        rw [← CognitiveSubstrate.listLengthAppend (encodeWall3AST d) (encodeWall3AST c)]
        exact Nat.le_trans (Nat.le_succ _) (Nat.le_of_succ_le_succ hLen)
      have hD : (encodeWall3AST d).length ≤ k := le_of_add_le_left hSum
      have hC : (encodeWall3AST c).length ≤ k := le_of_add_le_right hSum
      change decodeWall3Aux (k + 1)
          (2 :: encodeRoleSlot r :: ((encodeWall3AST d ++ encodeWall3AST c) ++ rest)) =
        some (.sigmaRefine d c r, rest)
      rw [CognitiveSubstrate.listAppendAssoc (encodeWall3AST d) (encodeWall3AST c) rest]
      dsimp only [decodeWall3Aux]
      rw [decodeRoleSlot_encodeRoleSlot r]
      dsimp only
      rw [ihD (encodeWall3AST c ++ rest) k hD]
      dsimp only
      rw [ihC rest k hC]
  | prodSym l r t ihL ihR =>
    intro rest fuel hfuel
    cases fuel with
    | zero => cases hfuel
    | succ k =>
      have hLen :
          (((encodeNatList t.offers ++ encodeNatList t.effVars ++
              encodeWall3AST l ++ encodeWall3AST r).length) + 1) + 1 ≤ k + 1 := hfuel
      have hTot :
          ((encodeNatList t.offers).length + (encodeNatList t.effVars).length) +
            ((encodeWall3AST l).length + (encodeWall3AST r).length) ≤ k := by
        rw [← CognitiveSubstrate.listLengthAppend (encodeNatList t.offers) (encodeNatList t.effVars)]
        rw [← CognitiveSubstrate.listLengthAppend (encodeWall3AST l) (encodeWall3AST r)]
        rw [← CognitiveSubstrate.listLengthAppend
          (encodeNatList t.offers ++ encodeNatList t.effVars)
          (encodeWall3AST l ++ encodeWall3AST r)]
        rw [← CognitiveSubstrate.listAppendAssoc
          (encodeNatList t.offers ++ encodeNatList t.effVars)
          (encodeWall3AST l) (encodeWall3AST r)]
        exact Nat.le_trans (Nat.le_succ _) (Nat.le_of_succ_le_succ hLen)
      have hLeftLists : (encodeNatList t.offers).length + (encodeNatList t.effVars).length ≤ k :=
        le_of_add_le_left hTot
      have hRightAsts : (encodeWall3AST l).length + (encodeWall3AST r).length ≤ k :=
        le_of_add_le_right hTot
      have hOff : (encodeNatList t.offers).length ≤ k := le_of_add_le_left hLeftLists
      have hEff : (encodeNatList t.effVars).length ≤ k := le_of_add_le_right hLeftLists
      have hL : (encodeWall3AST l).length ≤ k := le_of_add_le_left hRightAsts
      have hR : (encodeWall3AST r).length ≤ k := le_of_add_le_right hRightAsts
      change decodeWall3Aux (k + 1)
          (3 :: encodeStratum t.stratum ::
            (((encodeNatList t.offers ++ encodeNatList t.effVars) ++
              encodeWall3AST l ++ encodeWall3AST r) ++ rest)) =
        some (.prodSym l r t, rest)
      rw [CognitiveSubstrate.listAppendAssoc _ (encodeWall3AST r) rest]
      rw [CognitiveSubstrate.listAppendAssoc _ (encodeWall3AST l) (encodeWall3AST r ++ rest)]
      rw [CognitiveSubstrate.listAppendAssoc (encodeNatList t.offers) (encodeNatList t.effVars)
        (encodeWall3AST l ++ (encodeWall3AST r ++ rest))]
      dsimp only [decodeWall3Aux]
      rw [decodeStratum_encodeStratum t.stratum]
      dsimp only
      rw [decodeNatListAux_encodeNatList t.offers
        (encodeNatList t.effVars ++ (encodeWall3AST l ++ (encodeWall3AST r ++ rest))) k hOff]
      dsimp only
      rw [decodeNatListAux_encodeNatList t.effVars
        (encodeWall3AST l ++ (encodeWall3AST r ++ rest)) k hEff]
      dsimp only
      rw [ihL (encodeWall3AST r ++ rest) k hL]
      dsimp only
      rw [ihR rest k hR]
  | quotientFiber b l ihB =>
    intro rest fuel hfuel
    cases fuel with
    | zero => cases hfuel
    | succ k =>
      have hLen : (encodeLossTag l ++ encodeWall3AST b).length + 1 ≤ k + 1 := hfuel
      have hSum : (encodeLossTag l).length + (encodeWall3AST b).length ≤ k := by
        rw [← CognitiveSubstrate.listLengthAppend (encodeLossTag l) (encodeWall3AST b)]
        exact Nat.le_of_succ_le_succ hLen
      have hB : (encodeWall3AST b).length ≤ k := le_of_add_le_right hSum
      change decodeWall3Aux (k + 1) (4 :: ((encodeLossTag l ++ encodeWall3AST b) ++ rest)) =
        some (.quotientFiber b l, rest)
      rw [CognitiveSubstrate.listAppendAssoc (encodeLossTag l) (encodeWall3AST b) rest]
      dsimp only [decodeWall3Aux]
      rw [decodeLossTagAux_encodeLossTag l (encodeWall3AST b ++ rest)]
      dsimp only
      rw [ihB rest k hB]
  | fixpoint s st ihS ihSt =>
    intro rest fuel hfuel
    cases fuel with
    | zero => cases hfuel
    | succ k =>
      have hLen : (encodeWall3AST s ++ encodeWall3AST st).length + 1 ≤ k + 1 := hfuel
      have hSum : (encodeWall3AST s).length + (encodeWall3AST st).length ≤ k := by
        rw [← CognitiveSubstrate.listLengthAppend (encodeWall3AST s) (encodeWall3AST st)]
        exact Nat.le_of_succ_le_succ hLen
      have hS : (encodeWall3AST s).length ≤ k := le_of_add_le_left hSum
      have hSt : (encodeWall3AST st).length ≤ k := le_of_add_le_right hSum
      change decodeWall3Aux (k + 1) (5 :: ((encodeWall3AST s ++ encodeWall3AST st) ++ rest)) =
        some (.fixpoint s st, rest)
      rw [CognitiveSubstrate.listAppendAssoc (encodeWall3AST s) (encodeWall3AST st) rest]
      dsimp only [decodeWall3Aux]
      rw [ihS (encodeWall3AST st ++ rest) k hS]
      dsimp only
      rw [ihSt rest k hSt]
  | fw1Gate w b ihB =>
    intro rest fuel hfuel
    cases fuel with
    | zero => cases hfuel
    | succ k =>
      have hLen : ((encodeWall3AST b).length + 1) + 1 ≤ k + 1 := hfuel
      have hB : (encodeWall3AST b).length ≤ k :=
        Nat.le_trans (Nat.le_succ _) (Nat.le_of_succ_le_succ hLen)
      change decodeWall3Aux (k + 1) (6 :: w :: (encodeWall3AST b ++ rest)) =
        some (.fw1Gate w b, rest)
      dsimp only [decodeWall3Aux]
      rw [ihB rest k hB]
  | fw2Gate p b ihB =>
    intro rest fuel hfuel
    cases fuel with
    | zero => cases hfuel
    | succ k =>
      have hLen : ((encodeWall3AST b).length + 1) + 1 ≤ k + 1 := hfuel
      have hB : (encodeWall3AST b).length ≤ k :=
        Nat.le_trans (Nat.le_succ _) (Nat.le_of_succ_le_succ hLen)
      change decodeWall3Aux (k + 1) (7 :: p :: (encodeWall3AST b ++ rest)) =
        some (.fw2Gate p b, rest)
      dsimp only [decodeWall3Aux]
      rw [ihB rest k hB]
  | wall4Gate s b ihB =>
    intro rest fuel hfuel
    cases fuel with
    | zero => cases hfuel
    | succ k =>
      have hLen : ((encodeWall3AST b).length + 1) + 1 ≤ k + 1 := hfuel
      have hB : (encodeWall3AST b).length ≤ k :=
        Nat.le_trans (Nat.le_succ _) (Nat.le_of_succ_le_succ hLen)
      change decodeWall3Aux (k + 1) (8 :: s :: (encodeWall3AST b ++ rest)) =
        some (.wall4Gate s b, rest)
      dsimp only [decodeWall3Aux]
      rw [ihB rest k hB]

/-- **Canonical Wall 3 AST Lossless Round-Trip (`0` axioms):**
Prefix-free serialization and bounded-fuel decoding recover every `Wall3AST` identically. -/
theorem wall3_ast_decode_encode_roundtrip (t : Wall3AST) :
    decodeWall3AST (encodeWall3AST t) = some t := by
  unfold decodeWall3AST
  have h := decodeWall3Aux_encodeWall3AST t [] (encodeWall3AST t).length (Nat.le_refl _)
  have hAppend : encodeWall3AST t ++ [] = encodeWall3AST t := by
    induction encodeWall3AST t with
    | nil => rfl
    | cons _ _ ih => exact congrArg (_ :: ·) ih
  rw [hAppend] at h
  rw [h]

/-! ## Padoa Two-Model Independence Across All 8 Wall 3 Generators (`K_1..K_5 + K_6a/b/c`) -/

def semRelChain2 (x y : Nat) : Bool :=
  (natEq x 0 && natEq y 1) || (natEq x 1 && natEq y 2)

def semRelAsym (x y : Nat) : Bool :=
  natEq x 0 && natEq y 1

def semReach3 (R : Nat → Nat → Bool) (x y : Nat) : Bool :=
  R x y || (R x 0 && R 0 y) || (R x 1 && R 1 y) || (R x 2 && R 2 y)

def semAtomRel : Nat → (Nat → Nat → Bool)
  | 0 => semRelChain2
  | 1 => semRelAsym
  | 2 => fun x _ => natEq x 0
  | 3 => fun _ _ => false
  | _ + 4 => fun _ _ => true

/-- Semantic relational interpretation over `Nat → Nat → Bool` probed at `(probeX, probeY)`. -/
structure Wall3Interp where
  probeX : Nat
  probeY : Nat
  evalAtom : CombinatorSymbol → Nat → Stratum → (Nat → Nat → Bool)
  opK1App : (Nat → Nat → Bool) → (Nat → Nat → Bool) → (Nat → Nat → Bool)
  opK2Sigma : (Nat → Nat → Bool) → (Nat → Nat → Bool) → RoleSlot → (Nat → Nat → Bool)
  opK3Prod : (Nat → Nat → Bool) → (Nat → Nat → Bool) → Taint → (Nat → Nat → Bool)
  opK4Quot : (Nat → Nat → Bool) → LossTag → (Nat → Nat → Bool)
  opK5Fix : (Nat → Nat → Bool) → (Nat → Nat → Bool) → (Nat → Nat → Bool)
  opK6aFw1 : Nat → (Nat → Nat → Bool) → (Nat → Nat → Bool)
  opK6bFw2 : Nat → (Nat → Nat → Bool) → (Nat → Nat → Bool)
  opK6cWall4 : Nat → (Nat → Nat → Bool) → (Nat → Nat → Bool)

def evalSemWall3 (I : Wall3Interp) : Wall3AST → (Nat → Nat → Bool)
  | .atom sym n st => I.evalAtom sym n st
  | .appPi fn arg => I.opK1App (evalSemWall3 I fn) (evalSemWall3 I arg)
  | .sigmaRefine d c r => I.opK2Sigma (evalSemWall3 I d) (evalSemWall3 I c) r
  | .prodSym l r t => I.opK3Prod (evalSemWall3 I l) (evalSemWall3 I r) t
  | .quotientFiber b l => I.opK4Quot (evalSemWall3 I b) l
  | .fixpoint s st => I.opK5Fix (evalSemWall3 I s) (evalSemWall3 I st)
  | .fw1Gate w b => I.opK6aFw1 w (evalSemWall3 I b)
  | .fw2Gate p b => I.opK6bFw2 p (evalSemWall3 I b)
  | .wall4Gate s b => I.opK6cWall4 s (evalSemWall3 I b)

def evalWall3 (I : Wall3Interp) (t : Wall3AST) : Bool :=
  evalSemWall3 I t I.probeX I.probeY

def genId : Wall3Generator → Nat
  | .leaf => 0
  | .k1 => 1
  | .k2 => 2
  | .k3 => 3
  | .k4 => 4
  | .k5 => 5
  | .k6a => 6
  | .k6b => 7
  | .k6c => 8

def genNeq (a b : Wall3Generator) : Bool :=
  Bool.not (natEq (genId a) (genId b))

def Wall3AST.withoutGen (g : Wall3Generator) : Wall3AST → Bool
  | .atom _ _ _ => true
  | .appPi fn arg => genNeq g .k1 && fn.withoutGen g && arg.withoutGen g
  | .sigmaRefine d c _ => genNeq g .k2 && d.withoutGen g && c.withoutGen g
  | .prodSym l r _ => genNeq g .k3 && l.withoutGen g && r.withoutGen g
  | .quotientFiber b _ => genNeq g .k4 && b.withoutGen g
  | .fixpoint s st => genNeq g .k5 && s.withoutGen g && st.withoutGen g
  | .fw1Gate _ b => genNeq g .k6a && b.withoutGen g
  | .fw2Gate _ b => genNeq g .k6b && b.withoutGen g
  | .wall4Gate _ b => genNeq g .k6c && b.withoutGen g

theorem evalSemWall3_agree_without (g : Wall3Generator) (I₁ I₂ : Wall3Interp)
    (hAtom : I₁.evalAtom = I₂.evalAtom)
    (hK1 : genNeq g .k1 = true → I₁.opK1App = I₂.opK1App)
    (hK2 : genNeq g .k2 = true → I₁.opK2Sigma = I₂.opK2Sigma)
    (hK3 : genNeq g .k3 = true → I₁.opK3Prod = I₂.opK3Prod)
    (hK4 : genNeq g .k4 = true → I₁.opK4Quot = I₂.opK4Quot)
    (hK5 : genNeq g .k5 = true → I₁.opK5Fix = I₂.opK5Fix)
    (hK6a : genNeq g .k6a = true → I₁.opK6aFw1 = I₂.opK6aFw1)
    (hK6b : genNeq g .k6b = true → I₁.opK6bFw2 = I₂.opK6bFw2)
    (hK6c : genNeq g .k6c = true → I₁.opK6cWall4 = I₂.opK6cWall4) :
    ∀ t : Wall3AST, t.withoutGen g = true → evalSemWall3 I₁ t = evalSemWall3 I₂ t := by
  intro t ht
  induction t with
  | atom sym n st =>
    change I₁.evalAtom sym n st = I₂.evalAtom sym n st
    rw [hAtom]
  | appPi fn arg ihFn ihArg =>
    have h1 := CognitiveSubstrate.bool_and_true.mp ht
    have h2 := CognitiveSubstrate.bool_and_true.mp h1.1
    change I₁.opK1App (evalSemWall3 I₁ fn) (evalSemWall3 I₁ arg) =
      I₂.opK1App (evalSemWall3 I₂ fn) (evalSemWall3 I₂ arg)
    rw [hK1 h2.1, ihFn h2.2, ihArg h1.2]
  | sigmaRefine d c r ihD ihC =>
    have h1 := CognitiveSubstrate.bool_and_true.mp ht
    have h2 := CognitiveSubstrate.bool_and_true.mp h1.1
    change I₁.opK2Sigma (evalSemWall3 I₁ d) (evalSemWall3 I₁ c) r =
      I₂.opK2Sigma (evalSemWall3 I₂ d) (evalSemWall3 I₂ c) r
    rw [hK2 h2.1, ihD h2.2, ihC h1.2]
  | prodSym l r t ihL ihR =>
    have h1 := CognitiveSubstrate.bool_and_true.mp ht
    have h2 := CognitiveSubstrate.bool_and_true.mp h1.1
    change I₁.opK3Prod (evalSemWall3 I₁ l) (evalSemWall3 I₁ r) t =
      I₂.opK3Prod (evalSemWall3 I₂ l) (evalSemWall3 I₂ r) t
    rw [hK3 h2.1, ihL h2.2, ihR h1.2]
  | quotientFiber b l ihB =>
    have h1 := CognitiveSubstrate.bool_and_true.mp ht
    change I₁.opK4Quot (evalSemWall3 I₁ b) l = I₂.opK4Quot (evalSemWall3 I₂ b) l
    rw [hK4 h1.1, ihB h1.2]
  | fixpoint s st ihS ihSt =>
    have h1 := CognitiveSubstrate.bool_and_true.mp ht
    have h2 := CognitiveSubstrate.bool_and_true.mp h1.1
    change I₁.opK5Fix (evalSemWall3 I₁ s) (evalSemWall3 I₁ st) =
      I₂.opK5Fix (evalSemWall3 I₂ s) (evalSemWall3 I₂ st)
    rw [hK5 h2.1, ihS h2.2, ihSt h1.2]
  | fw1Gate w b ihB =>
    have h1 := CognitiveSubstrate.bool_and_true.mp ht
    change I₁.opK6aFw1 w (evalSemWall3 I₁ b) = I₂.opK6aFw1 w (evalSemWall3 I₂ b)
    rw [hK6a h1.1, ihB h1.2]
  | fw2Gate p b ihB =>
    have h1 := CognitiveSubstrate.bool_and_true.mp ht
    change I₁.opK6bFw2 p (evalSemWall3 I₁ b) = I₂.opK6bFw2 p (evalSemWall3 I₂ b)
    rw [hK6b h1.1, ihB h1.2]
  | wall4Gate s b ihB =>
    have h1 := CognitiveSubstrate.bool_and_true.mp ht
    change I₁.opK6cWall4 s (evalSemWall3 I₁ b) = I₂.opK6cWall4 s (evalSemWall3 I₂ b)
    rw [hK6c h1.1, ihB h1.2]

theorem evalWall3_agree_without (g : Wall3Generator) (I₁ I₂ : Wall3Interp)
    (hX : I₁.probeX = I₂.probeX) (hY : I₁.probeY = I₂.probeY)
    (hAtom : I₁.evalAtom = I₂.evalAtom)
    (hK1 : genNeq g .k1 = true → I₁.opK1App = I₂.opK1App)
    (hK2 : genNeq g .k2 = true → I₁.opK2Sigma = I₂.opK2Sigma)
    (hK3 : genNeq g .k3 = true → I₁.opK3Prod = I₂.opK3Prod)
    (hK4 : genNeq g .k4 = true → I₁.opK4Quot = I₂.opK4Quot)
    (hK5 : genNeq g .k5 = true → I₁.opK5Fix = I₂.opK5Fix)
    (hK6a : genNeq g .k6a = true → I₁.opK6aFw1 = I₂.opK6aFw1)
    (hK6b : genNeq g .k6b = true → I₁.opK6bFw2 = I₂.opK6bFw2)
    (hK6c : genNeq g .k6c = true → I₁.opK6cWall4 = I₂.opK6cWall4) :
    ∀ t : Wall3AST, t.withoutGen g = true → evalWall3 I₁ t = evalWall3 I₂ t := by
  intro t ht
  have hSem := evalSemWall3_agree_without g I₁ I₂ hAtom hK1 hK2 hK3 hK4 hK5 hK6a hK6b hK6c t ht
  unfold evalWall3
  rw [hSem, hX, hY]

theorem padoa_undefinable_of_split {g : Wall3Generator} {w : Wall3AST}
    {I₁ I₂ : Wall3Interp}
    (hAgree : ∀ t : Wall3AST, t.withoutGen g = true → evalWall3 I₁ t = evalWall3 I₂ t)
    (hSplit : evalWall3 I₁ w ≠ evalWall3 I₂ w) :
    ∀ u : Wall3AST, u.withoutGen g = true → ¬ (∀ I : Wall3Interp, evalWall3 I u = evalWall3 I w) :=
  fun u hu hEq => hSplit ((hEq I₁).symm.trans ((hAgree u hu).trans (hEq I₂)))

def RoleSlot.isDomain : RoleSlot → Bool
  | .domain => true
  | .agent => false
  | .patient => false
  | .subject => false
  | .means => false
  | .target => false
  | .context => false
  | .rel => false
  | .scale => false
  | .result => false
  | .body => false

def baseWall3Interp : Wall3Interp where
  probeX := 0
  probeY := 1
  evalAtom _ nid _ := semAtomRel nid
  opK1App F A x y := F x (match A x y with | true => 1 | false => 0)
  opK2Sigma D C r x y := match r.isDomain with | true => D x y && C x y | false => C x y
  opK3Prod L R _ x y := L x y && R y x
  opK4Quot B _ x _ := B x 0
  opK5Fix _ R x y := semReach3 R x y
  opK6aFw1 w B x y := B x y && natLe 1 w
  opK6bFw2 _ B x y := B x y
  opK6cWall4 lvl B x y := B x y && natLe lvl 1

private def baseWitnessAtom : Wall3AST := .atom .coreRoot 1 .s1

/-- `K_1` (`App / Π`) Padoa independence: two semantic models (`fun F A x y => F x (idx A)` vs
constant `fun _ _ _ _ => true`) agree on `K_2..K_6c` and atoms while splitting on `.appPi`,
paired with `Becoming.Kernel.Modal.ParamIndep.cannot_entail_dep` over application dependence. -/
theorem wall3_k1_app_pi_independent :
    (∃ (I₁ I₂ : Wall3Interp) (w : Wall3AST),
      (∀ t, t.withoutGen .k1 = true → evalWall3 I₁ t = evalWall3 I₂ t) ∧
      evalWall3 I₁ w ≠ evalWall3 I₂ w ∧
      ∀ u, u.withoutGen .k1 = true → ¬ (∀ I, evalWall3 I u = evalWall3 I w)) ∧
    ¬ (∀ (d : Bool) (f : Bool → Bool), d = true → f false = true) := by
  refine ⟨?_, ?_⟩
  · let I₁ := { baseWall3Interp with probeX := 0, probeY := 0 }
    let I₂ := { I₁ with opK1App := fun _ _ _ _ => true }
    let w : Wall3AST := .appPi (.atom .k1App 1 .s1) (.atom .coreRoot 3 .s1)
    have hAgree : ∀ t, t.withoutGen .k1 = true → evalWall3 I₁ t = evalWall3 I₂ t :=
      evalWall3_agree_without .k1 I₁ I₂ rfl rfl rfl (fun h => Bool.noConfusion h)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    have hSplit : evalWall3 I₁ w ≠ evalWall3 I₂ w := fun h => Bool.noConfusion h
    exact ⟨I₁, I₂, w, hAgree, hSplit, padoa_undefinable_of_split hAgree hSplit⟩
  · exact Becoming.Kernel.Modal.ParamIndep.cannot_entail_dep
      (law := fun (d : Bool) (_ : Bool → Bool) => d = true)
      (fun _ _ _ h => h)
      (Target := fun (_ : Bool) (f : Bool → Bool) => f false = true)
      (d := true) (v := fun _ => true) (v₀ := fun x => x) rfl
      (fun h => Bool.noConfusion h)

/-- `K_2` (`Σ / Restrict`) Padoa independence: refined `{b : Bool // b = true}` vs unrefined carrier
holding `K_1, K_3..K_6c` fixed, paired with `ParamIndep.cannot_entail_dep`. -/
theorem wall3_k2_sigma_refine_independent :
    (∃ (I₁ I₂ : Wall3Interp) (w : Wall3AST),
      (∀ t, t.withoutGen .k2 = true → evalWall3 I₁ t = evalWall3 I₂ t) ∧
      evalWall3 I₁ w ≠ evalWall3 I₂ w ∧
      ∀ u, u.withoutGen .k2 = true → ¬ (∀ I, evalWall3 I u = evalWall3 I w)) ∧
    ((∀ b : {b : Bool // b = true}, b.1 = true) ∧ ¬ (∀ b : Bool, b = true)) := by
  refine ⟨?_, ⟨fun b => b.2, fun hAll => Bool.noConfusion (hAll false)⟩⟩
  · let I₁ := baseWall3Interp
    let I₂ := { baseWall3Interp with opK2Sigma := fun _ C _ x y => C x y }
    let w : Wall3AST := .sigmaRefine (.atom .k2Restrict 3 .s1) (.atom .coreRoot 4 .s1) .domain
    have hAgree : ∀ t, t.withoutGen .k2 = true → evalWall3 I₁ t = evalWall3 I₂ t :=
      evalWall3_agree_without .k2 I₁ I₂ rfl rfl rfl (fun _ => rfl) (fun h => Bool.noConfusion h)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    have hSplit : evalWall3 I₁ w ≠ evalWall3 I₂ w := fun h => Bool.noConfusion h
    exact ⟨I₁, I₂, w, hAgree, hSplit, padoa_undefinable_of_split hAgree hSplit⟩

/-- `K_3` (`× / 相` Symmetric Mutual Product) Padoa independence: `R x y && R y x` vs `R x y`
on asymmetric `semRelAsym (0,1)=true, (1,0)=false`, paired with `ParamIndep.cannot_entail_dep`. -/
theorem wall3_k3_prod_sym_independent :
    (∃ (I₁ I₂ : Wall3Interp) (w : Wall3AST),
      (∀ t, t.withoutGen .k3 = true → evalWall3 I₁ t = evalWall3 I₂ t) ∧
      evalWall3 I₁ w ≠ evalWall3 I₂ w ∧
      ∀ u, u.withoutGen .k3 = true → ¬ (∀ I, evalWall3 I u = evalWall3 I w)) ∧
    ¬ (∀ (R : Nat → Nat → Bool) (symCheck : Bool), R 0 1 = true → symCheck = R 1 0 → symCheck = true) := by
  refine ⟨?_, ?_⟩
  · let I₁ := baseWall3Interp
    let I₂ := { baseWall3Interp with opK3Prod := fun L _ _ x y => L x y }
    let w : Wall3AST := .prodSym baseWitnessAtom baseWitnessAtom Taint.cleanS1
    have hAgree : ∀ t, t.withoutGen .k3 = true → evalWall3 I₁ t = evalWall3 I₂ t :=
      evalWall3_agree_without .k3 I₁ I₂ rfl rfl rfl (fun _ => rfl) (fun _ => rfl)
        (fun h => Bool.noConfusion h) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    have hSplit : evalWall3 I₁ w ≠ evalWall3 I₂ w := fun h => Bool.noConfusion h
    exact ⟨I₁, I₂, w, hAgree, hSplit, padoa_undefinable_of_split hAgree hSplit⟩
  · intro hAll
    exact Bool.noConfusion (hAll semRelAsym false rfl rfl)

/-- `K_4` (`Quot / 类`) Padoa independence: `Prod.fst` quotient projection (`B x 0`) vs collapsed
`const true`, paired with `ParamIndep.cannot_entail_dep` over fiber collapse. -/
theorem wall3_k4_quotient_fiber_independent :
    (∃ (I₁ I₂ : Wall3Interp) (w : Wall3AST),
      (∀ t, t.withoutGen .k4 = true → evalWall3 I₁ t = evalWall3 I₂ t) ∧
      evalWall3 I₁ w ≠ evalWall3 I₂ w ∧
      ∀ u, u.withoutGen .k4 = true → ¬ (∀ I, evalWall3 I u = evalWall3 I w)) ∧
    ¬ (∀ (p q : Nat × Nat), p.1 = q.1 → p.2 = q.2) := by
  refine ⟨?_, fun hAll => Nat.noConfusion (hAll (0, 0) (0, 1) rfl)⟩
  · let I₁ := { baseWall3Interp with probeX := 1, probeY := 1 }
    let I₂ := { I₁ with opK4Quot := fun _ _ _ _ => true }
    let w : Wall3AST := .quotientFiber baseWitnessAtom .exact
    have hAgree : ∀ t, t.withoutGen .k4 = true → evalWall3 I₁ t = evalWall3 I₂ t :=
      evalWall3_agree_without .k4 I₁ I₂ rfl rfl rfl (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun h => Bool.noConfusion h) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    have hSplit : evalWall3 I₁ w ≠ evalWall3 I₂ w := fun h => Bool.noConfusion h
    exact ⟨I₁, I₂, w, hAgree, hSplit, padoa_undefinable_of_split hAgree hSplit⟩

/-- `K_5` (`Gfp / Reach`) Padoa independence: transitive `semReach3` vs 1-step `semRelChain2`
at `(0, 2)`, proving 1-step edge equality does not entail 2-step transitive reachability. -/
theorem wall3_k5_fixpoint_independent :
    (∃ (I₁ I₂ : Wall3Interp) (w : Wall3AST),
      (∀ t, t.withoutGen .k5 = true → evalWall3 I₁ t = evalWall3 I₂ t) ∧
      evalWall3 I₁ w ≠ evalWall3 I₂ w ∧
      ∀ u, u.withoutGen .k5 = true → ¬ (∀ I, evalWall3 I u = evalWall3 I w)) ∧
    ¬ (∀ x y : Nat, semRelChain2 x y = true ↔ semReach3 semRelChain2 x y = true) := by
  refine ⟨?_, fun hAll => Bool.noConfusion ((hAll 0 2).mpr rfl)⟩
  · let I₁ := { baseWall3Interp with probeX := 0, probeY := 2 }
    let I₂ := { I₁ with opK5Fix := fun _ R x y => R x y }
    let w : Wall3AST := .fixpoint (.atom .k5Reach 0 .s1) (.atom .k5Reach 0 .s1)
    have hAgree : ∀ t, t.withoutGen .k5 = true → evalWall3 I₁ t = evalWall3 I₂ t :=
      evalWall3_agree_without .k5 I₁ I₂ rfl rfl rfl (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl) (fun h => Bool.noConfusion h)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    have hSplit : evalWall3 I₁ w ≠ evalWall3 I₂ w := fun h => Bool.noConfusion h
    exact ⟨I₁, I₂, w, hAgree, hSplit, padoa_undefinable_of_split hAgree hSplit⟩

theorem wall3_k6a_fw1_gate_independent :
    (∃ (I₁ I₂ : Wall3Interp) (w : Wall3AST),
      (∀ t, t.withoutGen .k6a = true → evalWall3 I₁ t = evalWall3 I₂ t) ∧
      evalWall3 I₁ w ≠ evalWall3 I₂ w ∧
      ∀ u, u.withoutGen .k6a = true → ¬ (∀ I, evalWall3 I u = evalWall3 I w)) ∧
    (∀ (T : Nat) (M P : (Nat → Bool) → Prop),
      WindowClosed T M →
      ∀ (tr1 tr2 : Nat → Bool), WindowEq T tr1 tr2 → P tr1 → ¬ P tr2 →
      ¬ (∀ tr, M tr ↔ P tr)) := by
  refine ⟨?_, fun T M P hClosed tr1 tr2 hWin hp1 hp2 =>
    firewall1_finite_prefix_cannot_certify_eternal T M P hClosed hWin hp1 hp2⟩
  let I₁ := { baseWall3Interp with opK6aFw1 := fun w B x y => B x y && natLe 1 w }
  let I₂ := { baseWall3Interp with opK6aFw1 := fun w _ _ _ => natEq w 0 }
  let w : Wall3AST := .fw1Gate 1 baseWitnessAtom
  have hAgree : ∀ t, t.withoutGen .k6a = true → evalWall3 I₁ t = evalWall3 I₂ t :=
    evalWall3_agree_without .k6a I₁ I₂ rfl rfl rfl (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun h => Bool.noConfusion h) (fun _ => rfl) (fun _ => rfl)
  have hSplit : evalWall3 I₁ w ≠ evalWall3 I₂ w := fun h => Bool.noConfusion h
  exact ⟨I₁, I₂, w, hAgree, hSplit, padoa_undefinable_of_split hAgree hSplit⟩

theorem wall3_k6b_fw2_gate_independent :
    (∃ (I₁ I₂ : Wall3Interp) (w : Wall3AST),
      (∀ t, t.withoutGen .k6b = true → evalWall3 I₁ t = evalWall3 I₂ t) ∧
      evalWall3 I₁ w ≠ evalWall3 I₂ w ∧
      ∀ u, u.withoutGen .k6b = true → ¬ (∀ I, evalWall3 I u = evalWall3 I w)) ∧
    (∀ (D : Type u) (V : Type v) (law target : D → V → Prop),
      Becoming.Kernel.Modal.ParamIndep law → ∀ (d : D) (v v0 : V), law d v → ¬ target d v0 →
      ¬ (∀ d' v', law d' v' → target d' v')) := by
  refine ⟨?_, fun _ _ law target hInd _ _ _ hWit hCounter =>
    Becoming.Kernel.Modal.ParamIndep.cannot_entail_dep hInd hWit hCounter⟩
  let I₁ := baseWall3Interp
  let I₂ := { baseWall3Interp with opK6bFw2 := fun _ _ _ _ => false }
  let w : Wall3AST := .fw2Gate 0 baseWitnessAtom
  have hAgree : ∀ t, t.withoutGen .k6b = true → evalWall3 I₁ t = evalWall3 I₂ t :=
    evalWall3_agree_without .k6b I₁ I₂ rfl rfl rfl (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun h => Bool.noConfusion h) (fun _ => rfl)
  have hSplit : evalWall3 I₁ w ≠ evalWall3 I₂ w := fun h => Bool.noConfusion h
  exact ⟨I₁, I₂, w, hAgree, hSplit, padoa_undefinable_of_split hAgree hSplit⟩

theorem wall3_k6c_wall4_gate_independent :
    (∃ (I₁ I₂ : Wall3Interp) (w : Wall3AST),
      (∀ t, t.withoutGen .k6c = true → evalWall3 I₁ t = evalWall3 I₂ t) ∧
      evalWall3 I₁ w ≠ evalWall3 I₂ w ∧
      ∀ u, u.withoutGen .k6c = true → ¬ (∀ I, evalWall3 I u = evalWall3 I w)) ∧
    (∀ {A : Type u} {B : Type v} {same : B → B → Prop} {f : B → B},
      Becoming.Kernel.Diagonal.Moves same f →
      ∀ (ψ : A → A → B),
        ¬ Becoming.Kernel.Diagonal.Says same ψ (Becoming.Kernel.Diagonal.gap f ψ)) := by
  refine ⟨?_, fun hMoves ψ => Becoming.Kernel.Diagonal.gap_unsaid hMoves ψ⟩
  let I₁ := { baseWall3Interp with opK6cWall4 := fun lvl B x y => B x y && natLe lvl 1 }
  let I₂ := { baseWall3Interp with opK6cWall4 := fun lvl B x y => B x y && natLe lvl 0 }
  let w : Wall3AST := .wall4Gate 1 baseWitnessAtom
  have hAgree : ∀ t, t.withoutGen .k6c = true → evalWall3 I₁ t = evalWall3 I₂ t :=
    evalWall3_agree_without .k6c I₁ I₂ rfl rfl rfl (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hSplit : evalWall3 I₁ w ≠ evalWall3 I₂ w := fun h => Bool.noConfusion h
  exact ⟨I₁, I₂, w, hAgree, hSplit, padoa_undefinable_of_split hAgree hSplit⟩

end CognitiveGrammar
