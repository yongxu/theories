import Init

set_option autoImplicit false
set_option genInjectivity false

namespace Erase
noncomputable section

/-- Keys are the obligations of a logical (non-U) effect. An S2 effect
    contains level2 and an S3 effect contains both level2 and level3. -/
inductive Key where
  | level2 | level3 | reading | offer (id : Nat) | effectVar (id : Nat)
abbrev Effect := Key → Prop
def clean : Effect := fun _ => False
def join (x y : Effect) : Effect := fun k => x k ∨ y k
-- Ordinary inclusion gives monotonic rank and both independent ID subsets.
-- Reverse inclusion of the reading token isolates U in the other direction.
def le_taint (x y : Effect) : Prop :=
  (y .reading → x .reading) ∧ (∀ k, x k → y k)

inductive Ty where
  | value | proof | arrow (dom cod : Ty)

/-- This phase consumes unique slot numbers from name resolution. The
    context covers globals, binders and captures. Binder annotations carry
    latent effects from elaboration; all referenced slots have a type. -/
inductive Binding where
  | bind (ty : Ty) (effect : Effect)
abbrev Scope := Nat → Binding
def typeOf : Binding → Ty :=
  Binding.rec (motive := fun _ => Ty) (fun t _ => t)
def effectOf : Binding → Effect :=
  Binding.rec (motive := fun _ => Effect) (fun _ q => q)
def capture_eff (s : Scope) : List Nat → Effect :=
  List.rec (motive := fun _ => Effect) clean
    (fun i _ rest => join (effectOf (s i)) rest)

/-- The effect index is computed by the constructor; elaboration of a
    source tree checks it throughout the tree. Names have resolved slots. -/
inductive Source : Effect → Type where
  | lit (n : Nat) : Source clean
  | evidence (q : Effect) : Source q
  | var (i : Nat) (t : Ty) (q : Effect) : Source q
  | letE (x : Nat) (d : Ty) (b v k : Effect) :
      Source v → Source k → Source (join b (join v k))
  | lam (x : Nat) (b k c : Effect) (xs : List Nat) :
      Source k → Source (join c (join b k))
  | app (d : Ty) (f a : Effect) :
      Source f → Source a → Source (join f a)

/-- The call instructions below bind the callee to a temporary, bind a
    retained argument to the next temporary and call through those registers.
    The erased forms carry only the discarded effect and retained code. -/
inductive Anf : Effect → Type where
  | lit (n : Nat) : Anf clean
  | evidence (q : Effect) : Anf q
  | var (x : Nat) (q : Effect) : Anf q
  | bindSource (x : Nat) (b v k : Effect) : Anf v → Anf k → Anf (join b (join v k))
  | deadLet (b v k : Effect) : Anf k → Anf (join b (join v k))
  | closure (x : Nat) (xs : List Nat) (c b k : Effect) : Anf k → Anf (join c (join b k))
  | call1 (f a : Effect) : Anf f → Anf a → Anf (join f a)
  | call0 (f a : Effect) : Anf f → Anf (join f a)

def selectCode (q : Effect) (t : Ty) (retained omitted : Anf q) : Anf q :=
  Ty.rec (motive := fun _ => Anf q) retained omitted
    (fun _ _ _ _ => retained) t

def lowerTree : ∀ q, Source q → Anf q :=
  @Source.rec (fun q _ => Anf q)
    Anf.lit Anf.evidence
    (fun x t q => selectCode q t (.var x q) (.evidence q))
    (fun x d b v k _ _ iv ik =>
      selectCode _ d (.bindSource x b v k iv ik) (.deadLet b v k ik))
    (fun x b k c xs _ ik => .closure x xs c b k ik)
    (fun d f a _ _ ifn ia =>
      selectCode _ d (.call1 f a ifn ia) (.call0 f a ifn))

-- Each package contains intrinsically effect-indexed syntax. Source effects are
-- indices computed by the constructors, including all erased children.
inductive Expr where
  | resolved (q : Effect) (tree : Source q)

inductive AnfExpr where
  | emit (q : Effect) (code : Anf q)

def anf_eff : AnfExpr → Effect :=
  AnfExpr.rec (motive := fun _ => Effect) (fun q _ => q)
def expr_eff (_s : Scope) : Expr → Effect :=
  Expr.rec (motive := fun _ => Effect) (fun q _ => q)

inductive Result where
  | ok (a : AnfExpr) | error

def checkedCode (s : Scope) : (e : Expr) → Anf (expr_eff s e) :=
  Expr.rec (motive := fun e => Anf (expr_eff s e))
    (fun q tree => lowerTree q tree)

def lower_all (s : Scope) (e : Expr) : Result :=
  .ok (.emit (expr_eff s e) (checkedCode s e))

/-- Read the normalized input independently of lowering. In the resolved
    context each binder slot already has its declaration's type. -/
def hasType (s : Scope) : ∀ q, Source q → Ty → Prop :=
  @Source.rec (fun _ _ => Ty → Prop)
    (fun _ t => t = .value)
    (fun _ t => t = .proof)
    (fun x declared q t => t = declared ∧ declared = typeOf (s x) ∧ q = effectOf (s x))
    (fun x d _ _ _ _ _ v k t => typeOf (s x) = d ∧ v d ∧ k t)
    (fun x _ _ c xs _ k t => c = capture_eff s xs ∧ ∃ r, t = .arrow (typeOf (s x)) r ∧ k r)
    (fun d _ _ _ _ f a t => f (.arrow d t) ∧ a d)

inductive WellTypedLowerable (s : Scope) : Expr → Prop where
  | checked (q : Effect) (term : Source q) (t : Ty) :
      hasType s q term t → (q .reading → False) →
      WellTypedLowerable s (.resolved q term)

theorem emit_sound (q : Effect) (code : Anf q) :
    ∃ a, Result.ok (.emit q code) = .ok a ∧ le_taint q (anf_eff a) :=
  ⟨.emit q code, rfl, (fun h => h), (fun _ h => h)⟩

theorem taint_preserved_across_erasure_and_lowering (s : Scope) (e : Expr) :
    WellTypedLowerable s e →
    ∃ a, lower_all s e = .ok a ∧ le_taint (expr_eff s e) (anf_eff a) :=
  fun _ => emit_sound (expr_eff s e) (checkedCode s e)

end
end Erase
