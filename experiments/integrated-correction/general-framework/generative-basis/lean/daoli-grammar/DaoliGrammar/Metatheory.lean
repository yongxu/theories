/-
Cognitive-Generative Grammar (CGG v1.0) — Flagship Metatheory (T1-T7).
All proofs are strictly constructive and Init-only (0 axioms: []).
-/
import DaoliGrammar.Semantics

set_option genInjectivity false

namespace CognitiveGrammar

universe u v

abbrev bool_and_true {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true :=
  CognitiveSubstrate.bool_and_true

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
    P x ↔ P y :=
  ((Becoming.Kernel.Modal.reads_off_iff_fibers π P).mp hfac) x y hmerge

theorem exact_nominalization_iff_fiber_constant {X : Type u} {S : Type v}
    (π : X → S) (sec : S → X) (hsec : HasSection π sec) (P : X → Prop) :
    FactorsThrough π P ↔ (∀ x y, π x = π y → (P x ↔ P y)) :=
  ⟨(Becoming.Kernel.Modal.reads_off_iff_fibers π P).mp,
   fun hconst => ⟨fun s => P (sec s), fun x => hconst x (sec (π x)) (hsec x).symm⟩⟩

theorem lossTag_le_refl (l : LossTag) : LossTag.le l l = true := by
  cases l with
  | exact => rfl
  | coarsened => rfl
  | finiteWindow h => exact CognitiveSubstrate.natLe_refl h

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
    | exact => exact CognitiveSubstrate.natLe_refl h1
    | coarsened => exact CognitiveSubstrate.natLe_refl h1
    | finiteWindow h2 => exact CognitiveSubstrate.natLe_min_left h1 h2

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
    | exact => exact CognitiveSubstrate.natLe_refl h2
    | coarsened => exact CognitiveSubstrate.natLe_refl h2
    | finiteWindow h1 => exact CognitiveSubstrate.natLe_min_right h1 h2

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
    | finiteWindow h2 => exact congrArg LossTag.finiteWindow (CognitiveSubstrate.natMin_comm h1 h2)

/-! ## T3: Dynamics-as-Structure & River Persistence (河流定理) -/

theorem closed_along_reach {α : Type u} (R : Rel α) (P : α → Prop)
    (hclosed : closedPred R P) {x y : α} (hx : P x) (hreach : Reach R x y) :
    P y :=
  CognitiveSubstrate.vclosed_along_reach R P hclosed hreach hx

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
    ¬ ∃ a, ∀ x, say a x = shift (say x x) :=
  Becoming.Kernel.Diagonal.gap_unsaid (same := Eq) (f := shift) (fun b h => hmove b h.symm) say

theorem prop_self_reification_incomplete {A : Type u} (repr : A → (A → Prop)) :
    ¬ ∃ a, ∀ x, repr a x ↔ ¬ repr x x :=
  Becoming.Kernel.Diagonal.claims_gap repr

/-! ## T5: Dual Firewalls & Taint Lattice Laws -/

theorem subsetNat_refl (xs : List Nat) : subsetNat xs xs = true :=
  Becoming.ListTests.all_true_iff.mpr fun _ hx => Becoming.ListTests.contains_true_iff.mpr hx

theorem subsetNat_trans {xs ys zs : List Nat}
    (h1 : subsetNat xs ys = true) (h2 : subsetNat ys zs = true) :
    subsetNat xs zs = true :=
  Becoming.ListTests.all_true_iff.mpr fun _ hx =>
    Becoming.ListTests.all_mem h2 (Becoming.ListTests.contains_true_iff.mp (Becoming.ListTests.all_mem h1 hx))

theorem subsetNat_append_left (xs ys : List Nat) :
    subsetNat xs (xs ++ ys) = true :=
  Becoming.ListTests.all_true_iff.mpr fun _ hx =>
    Becoming.ListTests.contains_true_iff.mpr (Becoming.ListTests.mem_append_iff.mpr (.inl hx))

theorem subsetNat_append_right (xs ys : List Nat) :
    subsetNat ys (xs ++ ys) = true :=
  Becoming.ListTests.all_true_iff.mpr fun _ hx =>
    Becoming.ListTests.contains_true_iff.mpr (Becoming.ListTests.mem_append_iff.mpr (.inr hx))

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

theorem taint_le_refl (t : Taint) : Taint.le t t = true :=
  Becoming.ListTests.and_true_iff.mpr
    ⟨Becoming.ListTests.and_true_iff.mpr ⟨stratum_le_refl _, subsetNat_refl _⟩, subsetNat_refl _⟩

theorem taint_le_trans {a b c : Taint}
    (h1 : Taint.le a b = true) (h2 : Taint.le b c = true) :
    Taint.le a c = true :=
  let p1 := Becoming.ListTests.and_true_iff.mp h1
  let q1 := Becoming.ListTests.and_true_iff.mp p1.1
  let p2 := Becoming.ListTests.and_true_iff.mp h2
  let q2 := Becoming.ListTests.and_true_iff.mp p2.1
  Becoming.ListTests.and_true_iff.mpr
    ⟨Becoming.ListTests.and_true_iff.mpr ⟨stratum_le_trans q1.1 q2.1, subsetNat_trans q1.2 q2.2⟩,
     subsetNat_trans p1.2 p2.2⟩

theorem taint_join_le_left (a b : Taint) :
    Taint.le a (Taint.join a b) = true :=
  Becoming.ListTests.and_true_iff.mpr
    ⟨Becoming.ListTests.and_true_iff.mpr ⟨stratum_join_le_left _ _, subsetNat_append_left _ _⟩,
     subsetNat_append_left _ _⟩

theorem taint_join_le_right (a b : Taint) :
    Taint.le b (Taint.join a b) = true :=
  Becoming.ListTests.and_true_iff.mpr
    ⟨Becoming.ListTests.and_true_iff.mpr ⟨stratum_join_le_right _ _, subsetNat_append_right _ _⟩,
     subsetNat_append_right _ _⟩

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

private def mapWall3 (f : Wall3AST → Wall3AST) :
    Option (Wall3AST × List Nat) → Option (Wall3AST × List Nat)
  | none => none
  | some (t, rem) => some (f t, rem)

private def decodeWall3Bin (rec : List Nat → Option (Wall3AST × List Nat))
    (mk : Wall3AST → Wall3AST → Wall3AST) (xs : List Nat) : Option (Wall3AST × List Nat) :=
  match rec xs with
  | none => none
  | some (a, rem1) => mapWall3 (mk a) (rec rem1)

private def decodeWall3Nat (rec : List Nat → Option (Wall3AST × List Nat))
    (mk : Nat → Wall3AST → Wall3AST) : List Nat → Option (Wall3AST × List Nat)
  | [] => none
  | n :: rest => mapWall3 (mk n) (rec rest)

def decodeWall3Aux : Nat → List Nat → Option (Wall3AST × List Nat)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, tag :: tail =>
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
    | 1 => decodeWall3Bin (decodeWall3Aux fuel) .appPi tail
    | 2 =>
      match tail with
      | [] => none
      | rCode :: rest =>
        match decodeRoleSlot? rCode with
        | none => none
        | some r => decodeWall3Bin (decodeWall3Aux fuel) (fun d c => .sigmaRefine d c r) rest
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
              decodeWall3Bin (decodeWall3Aux fuel)
                (fun l r => .prodSym l r { stratum := st, offers := offs, effVars := effs }) rem2
    | 4 =>
      match decodeLossTagAux tail with
      | none => none
      | some (l, rem1) => mapWall3 (fun b => .quotientFiber b l) (decodeWall3Aux fuel rem1)
    | 5 => decodeWall3Bin (decodeWall3Aux fuel) .fixpoint tail
    | 6 => decodeWall3Nat (decodeWall3Aux fuel) .fw1Gate tail
    | 7 => decodeWall3Nat (decodeWall3Aux fuel) .fw2Gate tail
    | 8 => decodeWall3Nat (decodeWall3Aux fuel) .wall4Gate tail
    | _ + 9 => none

def decodeWall3AST (toks : List Nat) : Option Wall3AST :=
  match decodeWall3Aux toks.length toks with
  | none => none
  | some (t, rest) =>
    match rest with
    | [] => some t
    | _ :: _ => none

private theorem decodeWall3_bin_step {mk : Wall3AST → Wall3AST → Wall3AST} {a b : Wall3AST}
    {k : Nat} {rest : List Nat}
    (ihA : ∀ r m, (encodeWall3AST a).length ≤ m → decodeWall3Aux m (encodeWall3AST a ++ r) = some (a, r))
    (ihB : ∀ r m, (encodeWall3AST b).length ≤ m → decodeWall3Aux m (encodeWall3AST b ++ r) = some (b, r))
    (hSum : (encodeWall3AST a).length + (encodeWall3AST b).length ≤ k) :
    decodeWall3Bin (decodeWall3Aux k) mk ((encodeWall3AST a ++ encodeWall3AST b) ++ rest) =
      some (mk a b, rest) := by
  unfold decodeWall3Bin
  rw [Becoming.ListTests.append_assoc,
      ihA (encodeWall3AST b ++ rest) k (Becoming.Naturals.le_of_add_le_right hSum)]
  show mapWall3 (mk a) (decodeWall3Aux k (encodeWall3AST b ++ rest)) = some (mk a b, rest)
  rw [ihB rest k (Becoming.Naturals.le_of_add_le_left hSum)]; rfl

private theorem decodeWall3_gate_step {mk : Nat → Wall3AST → Wall3AST} {n : Nat} {b : Wall3AST}
    {k : Nat} {rest : List Nat}
    (ihB : ∀ r m, (encodeWall3AST b).length ≤ m → decodeWall3Aux m (encodeWall3AST b ++ r) = some (b, r))
    (hfuel : ((encodeWall3AST b).length + 1) + 1 ≤ k + 1) :
    decodeWall3Nat (decodeWall3Aux k) mk (n :: (encodeWall3AST b ++ rest)) = some (mk n b, rest) := by
  show mapWall3 (mk n) (decodeWall3Aux k (encodeWall3AST b ++ rest)) = some (mk n b, rest)
  rw [ihB rest k (Nat.le_trans (Nat.le_succ _) (Nat.le_of_succ_le_succ hfuel))]; rfl

theorem decodeWall3Aux_encodeWall3AST (t : Wall3AST) :
    ∀ rest : List Nat, ∀ fuel : Nat, (encodeWall3AST t).length ≤ fuel →
      decodeWall3Aux fuel (encodeWall3AST t ++ rest) = some (t, rest) := by
  induction t with
  | atom sym nid st =>
    intro rest fuel hfuel
    cases fuel with
    | zero => cases hfuel
    | succ _ =>
      show (match CombinatorSymbol.ofConstId? sym.constId with
        | none => none
        | some s =>
          match decodeStratum? (encodeStratum st) with
          | none => none
          | some st' => some (Wall3AST.atom s nid st', rest)) = some (Wall3AST.atom sym nid st, rest)
      rw [combinatorSymbol_ofConstId_roundtrip sym, decodeStratum_encodeStratum st]
  | appPi fn arg ihFn ihArg =>
    intro rest fuel hfuel
    cases fuel with
    | zero => cases hfuel
    | succ k =>
      have hSum : (encodeWall3AST fn).length + (encodeWall3AST arg).length ≤ k := by
        rw [← Becoming.ListTests.length_append]; exact Nat.le_of_succ_le_succ hfuel
      exact decodeWall3_bin_step ihFn ihArg hSum
  | sigmaRefine d c r ihD ihC =>
    intro rest fuel hfuel
    cases fuel with
    | zero => cases hfuel
    | succ k =>
      have hSum : (encodeWall3AST d).length + (encodeWall3AST c).length ≤ k := by
        rw [← Becoming.ListTests.length_append]
        exact Nat.le_trans (Nat.le_succ _) (Nat.le_of_succ_le_succ hfuel)
      show (match decodeRoleSlot? (encodeRoleSlot r) with
        | none => none
        | some r' => decodeWall3Bin (decodeWall3Aux k) (fun d c => .sigmaRefine d c r')
            ((encodeWall3AST d ++ encodeWall3AST c) ++ rest)) = some (.sigmaRefine d c r, rest)
      rw [decodeRoleSlot_encodeRoleSlot r]
      exact decodeWall3_bin_step ihD ihC hSum
  | prodSym l r t ihL ihR =>
    intro rest fuel hfuel
    cases fuel with
    | zero => cases hfuel
    | succ k =>
      have hLen : (((encodeNatList t.offers ++ encodeNatList t.effVars ++
            encodeWall3AST l ++ encodeWall3AST r).length) + 1) + 1 ≤ k + 1 := hfuel
      have hTot : ((encodeNatList t.offers).length + (encodeNatList t.effVars).length) +
            ((encodeWall3AST l).length + (encodeWall3AST r).length) ≤ k := by
        rw [← Becoming.ListTests.length_append (encodeNatList t.offers),
            ← Becoming.ListTests.length_append (encodeWall3AST l),
            ← Becoming.ListTests.length_append, ← Becoming.ListTests.append_assoc]
        exact Nat.le_trans (Nat.le_succ _) (Nat.le_of_succ_le_succ hLen)
      have hLeft := Becoming.Naturals.le_of_add_le_right hTot
      have hRight := Becoming.Naturals.le_of_add_le_left hTot
      change decodeWall3Aux (k + 1) (3 :: encodeStratum t.stratum ::
          (((encodeNatList t.offers ++ encodeNatList t.effVars) ++
            encodeWall3AST l ++ encodeWall3AST r) ++ rest)) = some (.prodSym l r t, rest)
      rw [Becoming.ListTests.append_assoc _ (encodeWall3AST r) rest,
          Becoming.ListTests.append_assoc _ (encodeWall3AST l) (encodeWall3AST r ++ rest),
          Becoming.ListTests.append_assoc (encodeNatList t.offers) (encodeNatList t.effVars)]
      dsimp only [decodeWall3Aux]
      rw [decodeStratum_encodeStratum t.stratum]
      dsimp only
      rw [decodeNatListAux_encodeNatList t.offers _ k (Becoming.Naturals.le_of_add_le_right hLeft)]
      dsimp only
      rw [decodeNatListAux_encodeNatList t.effVars _ k (Becoming.Naturals.le_of_add_le_left hLeft)]
      dsimp only
      rw [← Becoming.ListTests.append_assoc (encodeWall3AST l) (encodeWall3AST r) rest]
      exact decodeWall3_bin_step ihL ihR hRight
  | quotientFiber b l ihB =>
    intro rest fuel hfuel
    cases fuel with
    | zero => cases hfuel
    | succ k =>
      have hSum : (encodeLossTag l).length + (encodeWall3AST b).length ≤ k := by
        rw [← Becoming.ListTests.length_append]; exact Nat.le_of_succ_le_succ hfuel
      show (match decodeLossTagAux ((encodeLossTag l ++ encodeWall3AST b) ++ rest) with
        | none => none
        | some (l', rem1) => mapWall3 (fun b => .quotientFiber b l') (decodeWall3Aux k rem1)) =
        some (.quotientFiber b l, rest)
      rw [Becoming.ListTests.append_assoc, decodeLossTagAux_encodeLossTag l]
      show mapWall3 (fun b => .quotientFiber b l) (decodeWall3Aux k (encodeWall3AST b ++ rest)) = _
      rw [ihB rest k (Becoming.Naturals.le_of_add_le_left hSum)]; rfl
  | fixpoint s st ihS ihSt =>
    intro rest fuel hfuel
    cases fuel with
    | zero => cases hfuel
    | succ k =>
      have hSum : (encodeWall3AST s).length + (encodeWall3AST st).length ≤ k := by
        rw [← Becoming.ListTests.length_append]; exact Nat.le_of_succ_le_succ hfuel
      exact decodeWall3_bin_step ihS ihSt hSum
  | fw1Gate _ _ ihB =>
    intro _ fuel hfuel; cases fuel with | zero => cases hfuel | succ _ => exact decodeWall3_gate_step ihB hfuel
  | fw2Gate _ _ ihB =>
    intro _ fuel hfuel; cases fuel with | zero => cases hfuel | succ _ => exact decodeWall3_gate_step ihB hfuel
  | wall4Gate _ _ ihB =>
    intro _ fuel hfuel; cases fuel with | zero => cases hfuel | succ _ => exact decodeWall3_gate_step ihB hfuel

/-- **Canonical Wall 3 AST Lossless Round-Trip (`0` axioms):**
Prefix-free serialization and bounded-fuel decoding recover every `Wall3AST` identically. -/
theorem wall3_ast_decode_encode_roundtrip (t : Wall3AST) :
    decodeWall3AST (encodeWall3AST t) = some t := by
  unfold decodeWall3AST
  have h := decodeWall3Aux_encodeWall3AST t [] (encodeWall3AST t).length (Nat.le_refl _)
  rw [Becoming.ListTests.append_nil] at h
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
  | atom _ _ _ => dsimp [evalSemWall3]; rw [hAtom]
  | appPi _ _ ih1 ih2 =>
    have ⟨h12, h3⟩ := CognitiveSubstrate.bool_and_true.mp ht
    have ⟨h1, h2⟩ := CognitiveSubstrate.bool_and_true.mp h12
    dsimp [evalSemWall3]; rw [hK1 h1, ih1 h2, ih2 h3]
  | sigmaRefine _ _ _ ih1 ih2 =>
    have ⟨h12, h3⟩ := CognitiveSubstrate.bool_and_true.mp ht
    have ⟨h1, h2⟩ := CognitiveSubstrate.bool_and_true.mp h12
    dsimp [evalSemWall3]; rw [hK2 h1, ih1 h2, ih2 h3]
  | prodSym _ _ _ ih1 ih2 =>
    have ⟨h12, h3⟩ := CognitiveSubstrate.bool_and_true.mp ht
    have ⟨h1, h2⟩ := CognitiveSubstrate.bool_and_true.mp h12
    dsimp [evalSemWall3]; rw [hK3 h1, ih1 h2, ih2 h3]
  | quotientFiber _ _ ih =>
    have ⟨h1, h2⟩ := CognitiveSubstrate.bool_and_true.mp ht
    dsimp [evalSemWall3]; rw [hK4 h1, ih h2]
  | fixpoint _ _ ih1 ih2 =>
    have ⟨h12, h3⟩ := CognitiveSubstrate.bool_and_true.mp ht
    have ⟨h1, h2⟩ := CognitiveSubstrate.bool_and_true.mp h12
    dsimp [evalSemWall3]; rw [hK5 h1, ih1 h2, ih2 h3]
  | fw1Gate _ _ ih =>
    have ⟨h1, h2⟩ := CognitiveSubstrate.bool_and_true.mp ht
    dsimp [evalSemWall3]; rw [hK6a h1, ih h2]
  | fw2Gate _ _ ih =>
    have ⟨h1, h2⟩ := CognitiveSubstrate.bool_and_true.mp ht
    dsimp [evalSemWall3]; rw [hK6b h1, ih h2]
  | wall4Gate _ _ ih =>
    have ⟨h1, h2⟩ := CognitiveSubstrate.bool_and_true.mp ht
    dsimp [evalSemWall3]; rw [hK6c h1, ih h2]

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
  | .agent => false
  | .patient => false
  | .subject => false
  | .means => false
  | .target => false
  | .context => false
  | .rel => false
  | .scale => false
  | .domain => true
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

private theorem padoa_pack {g : Wall3Generator} (I₁ I₂ : Wall3Interp) (w : Wall3AST)
    (hAgree : ∀ t, t.withoutGen g = true → evalWall3 I₁ t = evalWall3 I₂ t)
    (hSplit : evalWall3 I₁ w ≠ evalWall3 I₂ w) :
    ∃ (I₁ I₂ : Wall3Interp) (w : Wall3AST),
      (∀ t, t.withoutGen g = true → evalWall3 I₁ t = evalWall3 I₂ t) ∧
      evalWall3 I₁ w ≠ evalWall3 I₂ w ∧
      ∀ u, u.withoutGen g = true → ¬ (∀ I, evalWall3 I u = evalWall3 I w) :=
  ⟨I₁, I₂, w, hAgree, hSplit, padoa_undefinable_of_split hAgree hSplit⟩

/-- `K_1` (`App / Π`) Padoa independence. -/
theorem wall3_k1_app_pi_independent :
    (∃ (I₁ I₂ : Wall3Interp) (w : Wall3AST),
      (∀ t, t.withoutGen .k1 = true → evalWall3 I₁ t = evalWall3 I₂ t) ∧
      evalWall3 I₁ w ≠ evalWall3 I₂ w ∧
      ∀ u, u.withoutGen .k1 = true → ¬ (∀ I, evalWall3 I u = evalWall3 I w)) ∧
    ¬ (∀ (d : Bool) (f : Bool → Bool), d = true → f false = true) :=
  ⟨let I₁ := { baseWall3Interp with probeX := 0, probeY := 0 }
   let I₂ := { I₁ with opK1App := fun _ _ _ _ => true }
   padoa_pack I₁ I₂ (.appPi (.atom .k1App 1 .s1) (.atom .coreRoot 3 .s1))
     (evalWall3_agree_without .k1 I₁ I₂ rfl rfl rfl (fun h => Bool.noConfusion h)
       (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
     (fun h => Bool.noConfusion h),
   Becoming.Kernel.Modal.ParamIndep.cannot_entail_dep
     (law := fun (d : Bool) (_ : Bool → Bool) => d = true) (fun _ _ _ h => h)
     (Target := fun (_ : Bool) (f : Bool → Bool) => f false = true)
     (d := true) (v := fun _ => true) (v₀ := fun x => x) rfl (fun h => Bool.noConfusion h)⟩

/-- `K_2` (`Σ / Restrict`) Padoa independence. -/
theorem wall3_k2_sigma_refine_independent :
    (∃ (I₁ I₂ : Wall3Interp) (w : Wall3AST),
      (∀ t, t.withoutGen .k2 = true → evalWall3 I₁ t = evalWall3 I₂ t) ∧
      evalWall3 I₁ w ≠ evalWall3 I₂ w ∧
      ∀ u, u.withoutGen .k2 = true → ¬ (∀ I, evalWall3 I u = evalWall3 I w)) ∧
    ((∀ b : {b : Bool // b = true}, b.1 = true) ∧ ¬ (∀ b : Bool, b = true)) :=
  ⟨let I₁ := baseWall3Interp
   let I₂ := { baseWall3Interp with opK2Sigma := fun _ C _ x y => C x y }
   padoa_pack I₁ I₂ (.sigmaRefine (.atom .k2Restrict 3 .s1) (.atom .coreRoot 4 .s1) .domain)
     (evalWall3_agree_without .k2 I₁ I₂ rfl rfl rfl (fun _ => rfl) (fun h => Bool.noConfusion h)
       (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
     (fun h => Bool.noConfusion h),
   ⟨fun b => b.2, fun hAll => Bool.noConfusion (hAll false)⟩⟩

/-- `K_3` (`× / 相` Symmetric Mutual Product) Padoa independence. -/
theorem wall3_k3_prod_sym_independent :
    (∃ (I₁ I₂ : Wall3Interp) (w : Wall3AST),
      (∀ t, t.withoutGen .k3 = true → evalWall3 I₁ t = evalWall3 I₂ t) ∧
      evalWall3 I₁ w ≠ evalWall3 I₂ w ∧
      ∀ u, u.withoutGen .k3 = true → ¬ (∀ I, evalWall3 I u = evalWall3 I w)) ∧
    ¬ (∀ (R : Nat → Nat → Bool) (symCheck : Bool), R 0 1 = true → symCheck = R 1 0 → symCheck = true) :=
  ⟨let I₁ := baseWall3Interp
   let I₂ := { baseWall3Interp with opK3Prod := fun L _ _ x y => L x y }
   padoa_pack I₁ I₂ (.prodSym baseWitnessAtom baseWitnessAtom Taint.cleanS1)
     (evalWall3_agree_without .k3 I₁ I₂ rfl rfl rfl (fun _ => rfl) (fun _ => rfl)
       (fun h => Bool.noConfusion h) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
     (fun h => Bool.noConfusion h),
   fun hAll => Bool.noConfusion (hAll semRelAsym false rfl rfl)⟩

/-- `K_4` (`Quot / 类`) Padoa independence. -/
theorem wall3_k4_quotient_fiber_independent :
    (∃ (I₁ I₂ : Wall3Interp) (w : Wall3AST),
      (∀ t, t.withoutGen .k4 = true → evalWall3 I₁ t = evalWall3 I₂ t) ∧
      evalWall3 I₁ w ≠ evalWall3 I₂ w ∧
      ∀ u, u.withoutGen .k4 = true → ¬ (∀ I, evalWall3 I u = evalWall3 I w)) ∧
    ¬ (∀ (p q : Nat × Nat), p.1 = q.1 → p.2 = q.2) :=
  ⟨let I₁ := { baseWall3Interp with probeX := 1, probeY := 1 }
   let I₂ := { I₁ with opK4Quot := fun _ _ _ _ => true }
   padoa_pack I₁ I₂ (.quotientFiber baseWitnessAtom .exact)
     (evalWall3_agree_without .k4 I₁ I₂ rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
       (fun h => Bool.noConfusion h) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
     (fun h => Bool.noConfusion h),
   fun hAll => Nat.noConfusion (hAll (0, 0) (0, 1) rfl)⟩

/-- `K_5` (`Gfp / Reach`) Padoa independence. -/
theorem wall3_k5_fixpoint_independent :
    (∃ (I₁ I₂ : Wall3Interp) (w : Wall3AST),
      (∀ t, t.withoutGen .k5 = true → evalWall3 I₁ t = evalWall3 I₂ t) ∧
      evalWall3 I₁ w ≠ evalWall3 I₂ w ∧
      ∀ u, u.withoutGen .k5 = true → ¬ (∀ I, evalWall3 I u = evalWall3 I w)) ∧
    ¬ (∀ x y : Nat, semRelChain2 x y = true ↔ semReach3 semRelChain2 x y = true) :=
  ⟨let I₁ := { baseWall3Interp with probeX := 0, probeY := 2 }
   let I₂ := { I₁ with opK5Fix := fun _ R x y => R x y }
   padoa_pack I₁ I₂ (.fixpoint (.atom .k5Reach 0 .s1) (.atom .k5Reach 0 .s1))
     (evalWall3_agree_without .k5 I₁ I₂ rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
       (fun _ => rfl) (fun h => Bool.noConfusion h) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
     (fun h => Bool.noConfusion h),
   fun hAll => Bool.noConfusion ((hAll 0 2).mpr rfl)⟩

theorem wall3_k6a_fw1_gate_independent :
    (∃ (I₁ I₂ : Wall3Interp) (w : Wall3AST),
      (∀ t, t.withoutGen .k6a = true → evalWall3 I₁ t = evalWall3 I₂ t) ∧
      evalWall3 I₁ w ≠ evalWall3 I₂ w ∧
      ∀ u, u.withoutGen .k6a = true → ¬ (∀ I, evalWall3 I u = evalWall3 I w)) ∧
    (∀ (T : Nat) (M P : (Nat → Bool) → Prop),
      WindowClosed T M →
      ∀ (tr1 tr2 : Nat → Bool), WindowEq T tr1 tr2 → P tr1 → ¬ P tr2 →
      ¬ (∀ tr, M tr ↔ P tr)) :=
  ⟨let I₁ := { baseWall3Interp with opK6aFw1 := fun w B x y => B x y && natLe 1 w }
   let I₂ := { baseWall3Interp with opK6aFw1 := fun w _ _ _ => natEq w 0 }
   padoa_pack I₁ I₂ (.fw1Gate 1 baseWitnessAtom)
     (evalWall3_agree_without .k6a I₁ I₂ rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
       (fun _ => rfl) (fun _ => rfl) (fun h => Bool.noConfusion h) (fun _ => rfl) (fun _ => rfl))
     (fun h => Bool.noConfusion h),
   fun T M P hClosed _ _ hWin hp1 hp2 =>
     firewall1_finite_prefix_cannot_certify_eternal T M P hClosed hWin hp1 hp2⟩

theorem wall3_k6b_fw2_gate_independent :
    (∃ (I₁ I₂ : Wall3Interp) (w : Wall3AST),
      (∀ t, t.withoutGen .k6b = true → evalWall3 I₁ t = evalWall3 I₂ t) ∧
      evalWall3 I₁ w ≠ evalWall3 I₂ w ∧
      ∀ u, u.withoutGen .k6b = true → ¬ (∀ I, evalWall3 I u = evalWall3 I w)) ∧
    (∀ (D : Type u) (V : Type v) (law target : D → V → Prop),
      Becoming.Kernel.Modal.ParamIndep law → ∀ (d : D) (v v0 : V), law d v → ¬ target d v0 →
      ¬ (∀ d' v', law d' v' → target d' v')) :=
  ⟨let I₁ := baseWall3Interp
   let I₂ := { baseWall3Interp with opK6bFw2 := fun _ _ _ _ => false }
   padoa_pack I₁ I₂ (.fw2Gate 0 baseWitnessAtom)
     (evalWall3_agree_without .k6b I₁ I₂ rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
       (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun h => Bool.noConfusion h) (fun _ => rfl))
     (fun h => Bool.noConfusion h),
   fun _ _ _ _ hInd _ _ _ hWit hCounter =>
     Becoming.Kernel.Modal.ParamIndep.cannot_entail_dep hInd hWit hCounter⟩

theorem wall3_k6c_wall4_gate_independent :
    (∃ (I₁ I₂ : Wall3Interp) (w : Wall3AST),
      (∀ t, t.withoutGen .k6c = true → evalWall3 I₁ t = evalWall3 I₂ t) ∧
      evalWall3 I₁ w ≠ evalWall3 I₂ w ∧
      ∀ u, u.withoutGen .k6c = true → ¬ (∀ I, evalWall3 I u = evalWall3 I w)) ∧
    (∀ {A : Type u} {B : Type v} {same : B → B → Prop} {f : B → B},
      Becoming.Kernel.Diagonal.Moves same f →
      ∀ (ψ : A → A → B),
        ¬ Becoming.Kernel.Diagonal.Says same ψ (Becoming.Kernel.Diagonal.gap f ψ)) :=
  ⟨let I₁ := { baseWall3Interp with opK6cWall4 := fun lvl B x y => B x y && natLe lvl 1 }
   let I₂ := { baseWall3Interp with opK6cWall4 := fun lvl B x y => B x y && natLe lvl 0 }
   padoa_pack I₁ I₂ (.wall4Gate 1 baseWitnessAtom)
     (evalWall3_agree_without .k6c I₁ I₂ rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
       (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun h => Bool.noConfusion h))
     (fun h => Bool.noConfusion h),
   fun hMoves ψ => Becoming.Kernel.Diagonal.gap_unsaid hMoves ψ⟩

end CognitiveGrammar
