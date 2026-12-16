import DaoliUCIC.LevelAlgebra
import DaoliUCIC.TaintLattice
import DaoliUCIC.Syntax
import DaoliUCIC.Typing
import DaoliUCIC.Soundness

set_option warningAsError true
set_option genInjectivity false
set_option backward.match.sparseCases false

namespace DaoliUCIC

theorem obstruction_p1_1_universe_cycle (v : Nat → Nat) :
    (Level.param 0).eval v = (Level.succ (.param 0)).eval v → False :=
  fun h => Nat.succ_ne_self (v 0) h.symm

namespace ObstructionTerms

abbrev emptyTy := Term.constSimple 0

/-- The negative field and the nondependent case eliminator, specialized to
return the field type. Both are ordinary applications in the object language. -/
def badTy := Term.constSimple 2
def fieldTy := Term.piClean badTy emptyTy
def badMk := Term.constSimple 3
def badRec := Term.const 4 [.zero] []
def badMotive := Term.lam .domain .cleanS1 .cleanS1 badTy fieldTy
def badMinor := Term.lamClean fieldTy (.var 0)
def unpack := badRec.mkApps [badMotive, badMinor]
def diagonal := Term.lamClean badTy (.app (.app unpack (.var 0)) (.var 0))
def badBoom := Term.app diagonal (.app badMk diagonal)

/-- Use the ordinary schema compiler, including its dependent recursor. The
single field is a proposition and contains Bad to the left of an arrow. -/
def negativeSpec : InductiveSpec where
  id := 2
  recId := 4
  levelParams := 0
  effParams := 0
  declaredEff := .cleanS1
  params := []
  indices := []
  resultLevel := .zero
  ctors := [(3, ⟨2, 0, 0, [StandardInductives.field fieldTy], [], []⟩)]
  fieldIsProp := [[true]]
  mutualCount := 1

def negativeEnv := negativeSpec.extend VerifiedEnv.withEmpty
abbrev HasTypeWithNonPos := HasType negativeEnv

private theorem fieldProp (ctx : Ctx) : HasTypeWithNonPos ctx fieldTy .prop .cleanS1 :=
  .conv ((SpecChecker.infer 3 negativeEnv ctx fieldTy).get (by rfl)).typed
    (.symm (.sortEq (l₁ := .zero) rfl)) .sort rfl rfl

private theorem motiveTyped (ctx : Ctx) : HasTypeWithNonPos ctx badMotive
    (.pi .domain .cleanS1 .cleanS1 badTy .prop) .cleanS1 :=
  .lam ((SpecChecker.infer 1 negativeEnv ctx badTy).get (by rfl)).typed
    (fieldProp _) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl rfl rfl rfl

private theorem badMotiveBeta {ctx a} (ha : HasTypeWithNonPos ctx a badTy .cleanS1) :
    DefEq negativeEnv ctx (.app badMotive a) fieldTy .prop .cleanS1 :=
  .beta (.app (motiveTyped ctx) ha rfl rfl) (fieldProp ctx) ⟨⟨rfl,rfl⟩, all_true.mp rfl⟩

private theorem minorTyped (ctx : Ctx) : HasTypeWithNonPos ctx badMinor
    (.piClean fieldTy (.app badMotive (.app badMk (.var 0)))) .cleanS1 := by
  let c : Ctx := ⟨fieldTy, .cleanS1, none⟩ :: ctx
  have val : HasTypeWithNonPos c (.var 0) fieldTy .cleanS1 :=
    ((SpecChecker.infer 1 negativeEnv c (.var 0)).get (by rfl)).typed
  have arg : HasTypeWithNonPos c (.app badMk (.var 0)) badTy .cleanS1 :=
    ((SpecChecker.infer 2 negativeEnv c (.app badMk (.var 0))).get (by rfl)).typed
  exact .lam (fieldProp ctx)
    (.conv val (.symm (badMotiveBeta arg)) (.app (motiveTyped c) arg rfl rfl) rfl rfl)
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl rfl rfl rfl

private theorem unpackTyped (ctx : Ctx) : HasTypeWithNonPos ctx unpack
    (.pi .elim .cleanS1 .cleanS1 badTy (.app badMotive (.var 0))) .cleanS1 :=
  .app (.app ((SpecChecker.infer 1 negativeEnv ctx badRec).get (by rfl)).typed
    (motiveTyped ctx) rfl rfl) (minorTyped ctx) rfl rfl

theorem diagonalTyped : HasTypeWithNonPos [] diagonal fieldTy .cleanS1 := by
  let c : Ctx := [⟨badTy, .cleanS1, none⟩]
  have x : HasTypeWithNonPos c (.var 0) badTy .cleanS1 :=
    ((SpecChecker.infer 1 negativeEnv c (.var 0)).get (by rfl)).typed
  have exposed : HasTypeWithNonPos c (.app unpack (.var 0)) fieldTy .cleanS1 :=
    .conv (.app (unpackTyped c) x rfl rfl) (badMotiveBeta x) (fieldProp c) rfl rfl
  exact .lam ((SpecChecker.infer 1 negativeEnv [] badTy).get (by rfl)).typed
    (.app exposed x rfl rfl) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl rfl rfl rfl

def fixTy : Term :=
  .piClean (.sort (.param 0)) (.piClean (.piClean (.var 0) (.var 1)) (.var 1))

/-- The recursive source is λ A f, f (fix A f). -/
def fixBody : Term :=
  .lamClean (.sort (.param 0)) (.lamClean (.piClean (.var 0) (.var 1))
    (.app (.var 0) ((Term.const 2 [.param 0] []).mkApps [.var 1, .var 0])))

def fixDecl : Decl := ⟨2, 1, 0, .cleanS1, fixTy, .def_ fixBody false⟩
def fixEnv := VerifiedEnv.withEmpty.addDecl fixDecl

def fixBoom := Term.app (.app (.const 2 [.zero] []) emptyTy) (.lamClean emptyTy (.var 0))

theorem fixInput_rejected :
    ¬ acceptsDeclInput VerifiedEnv.withEmpty (.def_ fixDecl fixBody false .partial_) :=
  reject_partial_def _ _ _ _

end ObstructionTerms

open ObstructionTerms

theorem obstruction_p1_2_non_positive_inductive :
    HasTypeWithNonPos [] badBoom emptyTy .cleanS1 :=
  .app diagonalTyped (.app ((SpecChecker.infer 1 negativeEnv [] badMk).get (by rfl)).typed
    diagonalTyped rfl rfl) rfl rfl

/-- Trees with one branching shape for each code in the proposed small universe. -/
inductive BoxTree (Box : Type) (unbox : Box → Type) : Type where
  | node (b : Box) (children : unbox b → BoxTree Box unbox)

namespace BoxTree

def Child {Box unbox} (t : BoxTree Box unbox) : BoxTree Box unbox → Prop
  | .node _ children => ∃ i, children i = t

theorem childAcc {Box unbox} (t : BoxTree Box unbox) : Acc Child t := by
  induction t with
  | node _ children ih =>
    apply Acc.intro
    intro _ ⟨i, eq⟩
    exact eq ▸ ih i

theorem noSelfChild {Box unbox} (t : BoxTree Box unbox) : ¬ Child t t := by
  induction childAcc t with
  | intro t _ ih =>
    intro h
    exact ih t h h

end BoxTree

/-- Code the small tree type itself. A node branching over all trees has
itself as a child, contradicting structural accessibility. -/
theorem obstruction_p1_3_impredicative_type0_ctor (Box : Type)
    (mk : Type → Box) (unbox : Box → Type) (beta : ∀ A, unbox (mk A) = A) : False := by
  let T := BoxTree Box unbox
  let branch := cast (beta T)
  let root : T := .node (mk T) branch
  apply BoxTree.noSelfChild root
  refine ⟨cast (beta T).symm root, ?_⟩
  exact Eq.recOn (motive := fun A h => ∀ x : A, cast h (cast h.symm x) = x)
    (beta T) (fun _ => rfl) root

theorem obstruction_p1_5_partial_fixpoint :
    HasType fixEnv [] fixBoom emptyTy .cleanS1 :=
  ((SpecChecker.infer 8 fixEnv [] fixBoom).get (by rfl)).typed

/-- The two beta laws for a tag-reading large eliminator contradict ordinary
proof irrelevance even for Or True True. -/
theorem or_tag_impossible (tag : Or True True → Bool)
    (left : tag (.inl trivial) = true) (right : tag (.inr trivial) = false) : False :=
  Bool.noConfusion (left.symm.trans right)

namespace LargeOr

open VerifiedEnv

/-- A nondependent instance of the forbidden recursor, at Type 0. Its arguments
are P, Q, result type, left branch, right branch, and major premise. The
existing iota rule runs with exactly the original Or constructor metadata. -/
def recTy : Term :=
  .piClean .prop (.piClean .prop (.piClean .type0
    (.piClean (.piClean (.var 2) (.var 1))
      (.piClean (.piClean (.var 2) (.var 2))
        (.piClean ((Term.constSimple 13).mkApps [.var 4, .var 3]) (.var 3))))))

def recDecl : Decl := ⟨23, 0, 0, .cleanS1, recTy,
  .recursor ⟨13, 2, 0, 2, true, [14, 15]⟩⟩

def env := standard.addDecl recDecl

abbrev P := equalityAtNat
abbrev w := reflAtNat
abbrev disj := (Term.constSimple 13).mkApps [P, P]
abbrev left := (Term.constSimple 14).mkApps [P, P, w]
abbrev right := (Term.constSimple 15).mkApps [P, P, w]
abbrev wrap (x : Term) := Term.lamClean P x
abbrev project (R x y : Term) := (Term.constSimple 23).mkApps [P,P,R,wrap x,wrap y]

local macro "cert" t:term : term =>
  `(((SpecChecker.infer 16 env [] $t).get (by rfl)).typed)
local macro "bounds" : term =>
  `(⟨⟨rfl, rfl⟩, DaoliUCIC.all_true.mp (by rfl)⟩)

private theorem tagCong (R x y : Term)
    (fnTy : HasType env [] (project R x y) (.piClean disj R) .cleanS1)
    (hl : HasType env [] (.app (project R x y) left) (R.substTop left) .cleanS1)
    (hr : HasType env [] (.app (project R x y) right) (R.substTop left) .cleanS1) :
    DefEq env [] (.app (project R x y) left) (.app (project R x y) right)
      (R.substTop left) .cleanS1 :=
  .appCong (.refl fnTy) (.proofIrrel (eff := .cleanS1) (cert disj) (cert left) (cert right) bounds)
    hl hr bounds

private theorem leftStep (R x y : Term)
    (source : HasType env [] (.app (project R x y) left) R .cleanS1)
    (target : HasType env [] (.app (wrap x) w) R .cleanS1) :
    DefEq env [] (.app (project R x y) left) (.app (wrap x) w) R .cleanS1 := by
  exact .iota (rd := recDecl) (cd := (env.lookup 14).get (by rfl))
    (ls := []) (cls := []) (es := []) (params := [P,P]) (motive := R)
    (minors := [wrap x,wrap y]) (indices := []) (fields := [w]) (ihs := [])
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (cert (Term.constSimple 23)) (cert (Term.constSimple 14)) source target bounds

private theorem rightStep (R x y : Term)
    (source : HasType env [] (.app (project R x y) right) R .cleanS1)
    (target : HasType env [] (.app (wrap y) w) R .cleanS1) :
    DefEq env [] (.app (project R x y) right) (.app (wrap y) w) R .cleanS1 := by
  exact .iota (rd := recDecl) (cd := (env.lookup 15).get (by rfl))
    (ls := []) (cls := []) (es := []) (params := [P,P]) (motive := R)
    (minors := [wrap x,wrap y]) (indices := []) (fields := [w]) (ihs := [])
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (cert (Term.constSimple 23)) (cert (Term.constSimple 15)) source target bounds

/-- Both branches compute by the existing iota and beta rules. The two major
premises are definitionally equal by the existing same-proposition rule. -/
local macro "collapse" R:term "," x:term "," y:term : tactic =>
  `(tactic| (
    have l := leftStep $R $x $y (cert ((project $R $x $y).app left)) (cert ((wrap $x).app w))
    have r := rightStep $R $x $y (cert ((project $R $x $y).app right)) (cert ((wrap $y).app w))
    have c := tagCong $R $x $y (cert (project $R $x $y))
      (cert ((project $R $x $y).app left)) (cert ((project $R $x $y).app right))
    have bl : DefEq env [] (.app (wrap $x) w) $x $R .cleanS1 :=
      .beta (cert ((wrap $x).app w)) (cert $x) bounds
    have br : DefEq env [] (.app (wrap $y) w) $y $R .cleanS1 :=
      .beta (cert ((wrap $y).app w)) (cert $y) bounds
    exact .trans (.symm bl) (.trans (.symm l) (.trans c (.trans r br rfl) rfl) rfl) rfl))

theorem boolCollapse : DefEq env [] (.constSimple 7) (.constSimple 6) (.constSimple 5) .cleanS1 := by
  collapse (.constSimple 5), (.constSimple 7), (.constSimple 6)

abbrev boolTy := Term.constSimple 5
abbrev ff := Term.constSimple 6
abbrev tt := Term.constSimple 7
abbrev eqTrue := (Term.const 17 [.succ .zero] []).mkApps [boolTy, tt]
def reflTrue := (Term.const 18 [.succ .zero] []).mkApps [boolTy, tt]

theorem boolEqualityProof : HasType env [] reflTrue (.app eqTrue ff) .cleanS1 :=
  .conv (cert reflTrue)
    (.appCong (eff := .cleanS1) (.refl (cert eqTrue)) boolCollapse
      (cert (.app eqTrue tt)) (cert (.app eqTrue ff)) bounds)
    (cert (.app eqTrue ff)) rfl rfl

/-- The ordinary Bool recursor separates its two tags by returning Empty at
false and the inhabited proposition P at true. -/
abbrev motive := Term.lam .domain .cleanS1 .cleanS1 boolTy .prop
abbrev boolRec := Term.const 8 [.succ .zero] []
abbrev select := boolRec.mkApps [motive, emptyTy, P]

private theorem motiveBeta {b : Term} (hb : HasType env [] b boolTy .cleanS1) :
    DefEq env [] (.app motive b) .prop .type0 .cleanS1 :=
  .beta (.app (cert motive) hb rfl rfl) .sort bounds

private theorem minorTyped {b t : Term} (hb : HasType env [] b boolTy .cleanS1)
    (ht : HasType env [] t .prop .cleanS1) : HasType env [] t (.app motive b) .cleanS1 :=
  .conv ht (.symm (motiveBeta hb)) (.app (cert motive) hb rfl rfl) rfl rfl

private theorem selectTyped : HasType env [] select
    (.pi .elim .cleanS1 .cleanS1 boolTy (.app motive (.var 0))) .cleanS1 := by
  exact .app (.app (cert (.app boolRec motive)) (minorTyped (cert ff) (cert emptyTy)) rfl rfl)
    (minorTyped (cert tt) (cert P)) rfl rfl

private theorem selectValue {b : Term} (hb : HasType env [] b boolTy .cleanS1) :
    HasType env [] (.app select b) .prop .cleanS1 :=
  .conv (.app selectTyped hb rfl rfl) (motiveBeta hb) .sort rfl rfl

local macro "selectStep" id:num "," b:term "," minor:term : tactic =>
  `(tactic| exact DefEq.iota
    (rd := (env.lookup 8).get (by rfl)) (cd := (env.lookup $id).get (by rfl))
    (ls := [.succ .zero]) (cls := []) (es := []) (params := []) (motive := motive)
    (minors := [emptyTy, P]) (indices := []) (fields := []) (ihs := [])
    (minor := $minor)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (cert boolRec) (cert $b) (selectValue (cert $b)) (cert $minor) bounds)

theorem propCollapse : DefEq env [] P emptyTy .prop .cleanS1 := by
  have l : DefEq env [] (.app select tt) P .prop .cleanS1 := by selectStep 7, tt, P
  have r : DefEq env [] (.app select ff) emptyTy .prop .cleanS1 := by selectStep 6, ff, emptyTy
  have c : DefEq env [] (.app select tt) (.app select ff) .prop .cleanS1 :=
    .appCong (.refl selectTyped) boolCollapse (selectValue (cert tt)) (selectValue (cert ff)) bounds
  exact .trans (.symm l) (.trans c r rfl) rfl

end LargeOr

theorem obstruction_p1_4_prop_large_elim_or :
    HasType LargeOr.env [] LargeOr.w emptyTy .cleanS1 :=
  .conv ((SpecChecker.infer 8 LargeOr.env [] LargeOr.w).get (by rfl)).typed
    LargeOr.propCollapse ((SpecChecker.infer 1 LargeOr.env [] emptyTy).get (by rfl)).typed rfl rfl

/-- A two-valued interpretation of the proposed comparison, using genuine
heterogeneous equality. All inhabited fibers compare. The false fiber is empty. -/
def ProofFiber : Bool → Prop
  | true => True
  | false => False

theorem heterogeneous_irrel_countermodel :
    (∀ (P Q : Bool) (p : ProofFiber P) (q : ProofFiber Q), HEq p q) ∧
    Nonempty (ProofFiber true) ∧ ¬ Nonempty (ProofFiber false) := by
  refine ⟨?_, ⟨trivial⟩, fun ⟨h⟩ => h⟩
  intro P Q p q
  cases P <;> cases Q <;> first | exact False.elim p | exact False.elim q | rfl

/-- Propositional extensionality, supplied as a premise, already gives
heterogeneous equality between any two existing native proofs. -/
theorem heterogeneous_irrel_of_prop_ext
    (ext : ∀ P Q : Prop, (P ↔ Q) → P = Q) (P Q : Prop) (p : P) (q : Q) : HEq p q := by
  cases ext P Q ⟨fun _ => q, fun _ => p⟩
  rfl

/-- The stronger rule identifying the propositions themselves does transport
an existing proof to Empty. Its only extra premise for the target is formation. -/
inductive UnrestrictedPropConversion (env : Env) : Term → Term → Prop where
  | base : HasType env [] e T .cleanS1 → UnrestrictedPropConversion env e T
  | convert : UnrestrictedPropConversion env e P →
      HasType env [] P .prop .cleanS1 → HasType env [] Q .prop .cleanS1 →
      UnrestrictedPropConversion env e Q

theorem obstruction_unrestricted_prop_conversion :
    UnrestrictedPropConversion VerifiedEnv.standard VerifiedEnv.reflAtNat emptyTy :=
  .convert (.base VerifiedEnv.reflAtNat_typed)
    ((SpecChecker.infer 8 VerifiedEnv.standard [] VerifiedEnv.equalityAtNat).get (by rfl)).typed
    ((SpecChecker.infer 1 VerifiedEnv.standard [] emptyTy).get (by rfl)).typed

end DaoliUCIC
