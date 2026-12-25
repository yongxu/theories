import Dao.Core.WenSemantics.XingUnifiedMeta

/-!
# Descriptive Inductive Families and Curried Term Calculus

Curried de Bruijn term calculus (`DTm`), local-let contexts (`DCtxEntry`), global signatures with
checked hidden bodies (`DSig`), and descriptive inductive declarations (`IndDesc`, `CtorDesc`,
`DescField`) matching the descriptive inductive format of KERNEL-0 §2.3 and the telescope
synthesis order (`params · motive · minors · indices · major`) of `daoli-wen-li/src/inductive.rs`.

**Main theorems.** `indDescAlwaysStrictlyPositive`, `indDescAlwaysParamUniform`,
`nonUniformCtorUnrepresentable`, `negArrowCtorUnrepresentable`: every constructor of every
descriptive inductive declaration expands to a raw constructor telescope that is strictly positive
and applies every recursive self-reference literally to the declared parameter variables in order;
consequently, neither non-uniform parameter substitution nor negative self-occurrences can be
represented in `IndDesc`.

## Scope & Contents

1. **Curried Term Calculus (`DTm`), Contexts (`DCtxEntry`), and Signatures (`DSig`):**
   Curried `ctor` and `recTm` heads (all arguments applied via `app`), local `let`-transparent
   contexts, and signatures distinguishing checked hidden bodies (`isHidden`) from posited items.
2. **Descriptive Inductive Families (`IndDesc`, `CtorDesc`, `DescField`):**
   Dependent parameter (`ParamTel`) and index (`IdxTel`) telescopes, non-recursive (`plain`) and
   recursive (`recField`) fields where the family head, its universe levels, and its parameter
   arguments are synthesized by the kernel rather than written by authors.
3. **De Bruijn Shifting, Substitution, Universe Instantiation & Wall Monotonicity:**
   `shift`, `substAt`, `substTop`, `instUnivTm`, `isClosedAt`, `wallOfTm`, and their algebraic
   laws (`shiftZero`, `shiftAdd`, `shiftShift`, `substShift`, `shiftSubst`, `substComp`,
   `instUnivId`, `instUnivComp`, `shiftClosedEq`, `isClosedAtMono`, `instUnivClosed`).
4. **Telescope Synthesis (`indArity`, `ctorType`, `motiveType`, `minorType`, `recType`,
   `mkIhTerm`, `mkIhValue`):**
   Exact curried recursor and ι-reduction inductive hypothesis synthesis with universe-instantiation
   naturality lemmas.
5. **Well-Formedness (`CtorUnivOk`, `LargeElimOk`, `IndDescWf`, `DescEnvWf`, `DescSigWf`):**
   Tag stratification, binder scoping, universe parameter bounds, syntactic declared field universe
   bounds (`CtorUnivOk`), large elimination gating, declaration ordering, and hidden-body admission
   under the pure wall. Note that `IndDescWf` checks syntactic scoping and declared-level bounds
   only; verifying that each constructor field actually has its declared sort under `DHasType` is
   enforced separately by `XingDescTyping.DescEnvTypesWf` (`fieldsTyped`).
6. **Format-Level Unrepresentability (`RawStrictlyPositiveAndUniform`):**
   Expansion of `IndDesc` into raw `SelfInd`-bearing syntax (`RawTm`), unconditional proofs of
   strict positivity and literal parameter uniformity, and non-vacuity unrepresentability witnesses.
7. **Concrete `wen-native` Witnesses (`wenCoreDescEnvWf`):**
   `descFalse`, `descTrue`, `descEq`, `descBool`, `descNat`, `descAnd`, `descOr`, `descProd`,
   `descSum`, `descExists`, `descSigma`, `descList`, `descTrace`, `descLTrace`, and
   `descOrderedScale`, each verified for parameter/index arities, `CtorUnivOk`, `LargeElimOk`,
   and full `IndDescWf`.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

namespace Dao.Core.WenSemantics.XingDesc

open Dao.Core.WenSemantics.XingUnifiedMeta (
  XingLevel evalLevel instLevel levelAt LevelEq LevelListEq
  levelLeq levelIsAlwaysZero levelNeverZero
  instLevelId instLevelComp instLevelEval instLevelZeroPreserved levelAtMap
  levelEqRefl levelEqSymm levelEqTrans
  levelListEqRefl levelListEqSymm levelListEqTrans levelListEqLen levelListEqAt levelListEqMap
  WallMask wallJoin wallLe
  wallLeRefl wallLeTrans wallLeAntisymm wallLeLi wallLeJoinLeft wallLeJoinRight
  wallJoinLub wallJoinMono wallJoinComm wallJoinAssoc wallJoinLiLeft wallJoinLiRight
  natBle natBlt natEqBool natCmp NatCmp natMax imaxNat
)

/-! ## 1. Structural Arithmetic, Boolean & List Helpers -/

private theorem congr2 {α β γ : Type} (f : α → β → γ)
    {a₁ a₂ : α} {b₁ b₂ : β} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    f a₁ b₁ = f a₂ b₂ :=
  match ha, hb with
  | rfl, rfl => rfl

private theorem congr3 {α β γ δ : Type} (f : α → β → γ → δ)
    {a₁ a₂ : α} {b₁ b₂ : β} {c₁ c₂ : γ} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    f a₁ b₁ c₁ = f a₂ b₂ c₂ :=
  match ha, hb, hc with
  | rfl, rfl, rfl => rfl

private theorem natBleTrueLe : ∀ {m n : Nat}, natBle m n = true → m ≤ n
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => Nat.succ_le_succ (natBleTrueLe h)

private theorem natBleOfLe : ∀ {m n : Nat}, m ≤ n → natBle m n = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | m + 1, n + 1, h => by
    change natBle m n = true
    exact natBleOfLe (Nat.le_of_succ_le_succ h)

private theorem natBleFalseLt : ∀ {m n : Nat}, natBle m n = false → n < m
  | 0, _, h => Bool.noConfusion h
  | _ + 1, 0, _ => Nat.succ_pos _
  | _ + 1, _ + 1, h => Nat.succ_lt_succ (natBleFalseLt h)

private theorem natBleOfLt : ∀ {m n : Nat}, n < m → natBle m n = false
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | m + 1, n + 1, h => by
    change natBle m n = false
    exact natBleOfLt (Nat.lt_of_succ_lt_succ h)

private theorem natBltTrueLt {m n : Nat} (h : natBlt m n = true) : m < n :=
  natBleTrueLe h

private theorem natBltOfLt {m n : Nat} (h : m < n) : natBlt m n = true :=
  natBleOfLe h

private theorem natEqBoolTrue : ∀ {m n : Nat}, natEqBool m n = true → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (natEqBoolTrue h)

private theorem natEqBoolRefl : ∀ (n : Nat), natEqBool n n = true
  | 0 => rfl
  | n + 1 => natEqBoolRefl n

private theorem natCmpLtSpec : ∀ {k j : Nat}, natCmp k j = .lt → k < j
  | 0, 0, h => NatCmp.noConfusion h
  | 0, _ + 1, _ => Nat.succ_pos _
  | _ + 1, 0, h => NatCmp.noConfusion h
  | _ + 1, _ + 1, h => Nat.succ_lt_succ (natCmpLtSpec h)

private theorem natCmpEqSpec : ∀ {k j : Nat}, natCmp k j = .eq → k = j
  | 0, 0, _ => rfl
  | 0, _ + 1, h => NatCmp.noConfusion h
  | _ + 1, 0, h => NatCmp.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (natCmpEqSpec h)

private theorem natCmpGtSpec : ∀ {k j : Nat}, natCmp k j = .gt → j < k
  | 0, 0, h => NatCmp.noConfusion h
  | 0, _ + 1, h => NatCmp.noConfusion h
  | _ + 1, 0, _ => Nat.succ_pos _
  | _ + 1, _ + 1, h => Nat.succ_lt_succ (natCmpGtSpec h)

private theorem natCmpOfLt : ∀ {k j : Nat}, k < j → natCmp k j = .lt
  | 0, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, n + 1, h => by
    change natCmp m n = .lt
    exact natCmpOfLt (Nat.lt_of_succ_lt_succ h)

private theorem natCmpOfEq : ∀ {k j : Nat}, k = j → natCmp k j = .eq
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Nat.noConfusion h
  | _ + 1, 0, h => Nat.noConfusion h
  | m + 1, n + 1, h => by
    change natCmp m n = .eq
    exact natCmpOfEq (Nat.succ.inj h)

private theorem natCmpOfGt : ∀ {k j : Nat}, j < k → natCmp k j = .gt
  | 0, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | m + 1, n + 1, h => by
    change natCmp m n = .gt
    exact natCmpOfGt (Nat.lt_of_succ_lt_succ h)

private theorem natPredAdd : ∀ {k d : Nat}, 0 < k → (k - 1) + d = (k + d) - 1
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, d, _ => congrArg (fun x => x - 1) (Nat.succ_add k d).symm

private theorem natPredAddOne : ∀ {k : Nat}, 0 < k → (k - 1) + 1 = k
  | 0, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _ => rfl

private theorem natPredLt : ∀ {k j : Nat}, k < j + 1 → 0 < k → k - 1 < j
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, h, _ => Nat.lt_of_succ_lt_succ h

private theorem natPredGt : ∀ {k j : Nat}, j + 1 < k → j < k - 1
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, h => Nat.lt_of_succ_lt_succ h

private theorem natLtAddRight : ∀ {k m : Nat} (d : Nat), k < m → k < m + d :=
  fun d h => Nat.lt_of_lt_of_le h (Nat.le_add_right _ d)

private theorem natLePredOfLt : ∀ {j k : Nat}, j < k → j ≤ k - 1
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | _, _ + 1, h => Nat.le_of_succ_le_succ h

private theorem natMaxLeftLe : ∀ (a b : Nat), a ≤ natMax a b
  | 0, _ => Nat.zero_le _
  | a + 1, 0 => Nat.le_refl (a + 1)
  | a + 1, b + 1 => Nat.succ_le_succ (natMaxLeftLe a b)

private theorem natMaxRightLe : ∀ (a b : Nat), b ≤ natMax a b
  | 0, b => Nat.le_refl b
  | _ + 1, 0 => Nat.zero_le _
  | a + 1, b + 1 => Nat.succ_le_succ (natMaxRightLe a b)

private theorem natMaxIdem : ∀ (a : Nat), natMax a a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (natMaxIdem a)

private theorem natMaxSuccOne (a : Nat) : natMax (a + 1) 1 = a + 1 := by
  change natMax a 0 + 1 = a + 1
  cases a <;> rfl

private theorem boolAndTrue {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · exact ⟨rfl, rfl⟩

private theorem boolAndIntro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

private theorem boolOrFalse {a b : Bool} (h : (a || b) = false) : a = false ∧ b = false := by
  cases a <;> cases b
  · exact ⟨rfl, rfl⟩
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h

private theorem boolOrFalseIntro {a b : Bool} (ha : a = false) (hb : b = false) :
    (a || b) = false := by
  rw [ha, hb]; rfl

private theorem listAppendNil {α : Type} : ∀ (xs : List α), xs ++ [] = xs
  | [] => rfl
  | x :: xs => congrArg (List.cons x) (listAppendNil xs)

private theorem listLengthAppend {α : Type} :
    ∀ (xs ys : List α), (xs ++ ys).length = xs.length + ys.length
  | [], ys => (Nat.zero_add ys.length).symm
  | _ :: xs, ys =>
    (congrArg Nat.succ (listLengthAppend xs ys)).trans (Nat.succ_add xs.length ys.length).symm

private theorem listMapLen {α β : Type} (f : α → β) :
    ∀ (xs : List α), (xs.map f).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (listMapLen f xs)

private theorem listMapId {α : Type} (f : α → α) (hf : ∀ x, f x = x) :
    ∀ (xs : List α), xs.map f = xs
  | [] => rfl
  | x :: xs => congr2 List.cons (hf x) (listMapId f hf xs)

private theorem listMapComp {α β γ : Type} (f : β → γ) (g : α → β) :
    ∀ (xs : List α), (xs.map g).map f = xs.map (fun x => f (g x))
  | [] => rfl
  | _ :: xs => congrArg (List.cons _) (listMapComp f g xs)

private theorem listMapAppend {α β : Type} (f : α → β) :
    ∀ (xs ys : List α), (xs ++ ys).map f = xs.map f ++ ys.map f
  | [], _ => rfl
  | _ :: xs, ys => congrArg (List.cons _) (listMapAppend f xs ys)

/-- Structural total lookup returning `Option`. -/
def listGetOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGetOpt xs n

/-- Structural prefix take. -/
def listTake {α : Type} : Nat → List α → List α
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: xs => x :: listTake n xs

/-! ## 2. Curried Term Calculus (`DTm`), Contexts (`DCtxEntry`), and Signatures (`DSig`) -/

/-- Curried de Bruijn term calculus: constructors (`ctor`) and recursors (`recTm`) are bare
    heads; all parameters, motives, minors, indices, fields, and major arguments are supplied via
    curried `app`. -/
inductive DTm where
  | var (idx : Nat)
  | sort (lvl : XingLevel)
  | const (id : Nat) (lvls : List XingLevel)
  | ind (tag : Nat) (lvls : List XingLevel)
  | pi (dom cod : DTm)
  | lam (dom body : DTm)
  | app (fn arg : DTm)
  | letBind (ty val body : DTm)
  | fix (ty body : DTm)
  | ctor (tag ctorIdx : Nat) (lvls : List XingLevel)
  | recTm (tag : Nat) (lvls : List XingLevel)

/-- Local `let`-transparent context entry (`bind` = lambda/pi binder, `defn` = local `let`). -/
inductive DCtxEntry where
  | bind (ty : DTm)
  | defn (ty val : DTm)

/-- Global signature with checked hidden bodies (`isHidden`: body checked at admission, never
    unfolded during conversion) and per-item epistemic wall masks. -/
structure DSig where
  arity : Nat → Nat
  tyOf : Nat → Option DTm
  defOf : Nat → Option DTm
  isHidden : Nat → Bool
  wallOf : Nat → WallMask

/-- Transparent unfolding body for δ-reduction: returns `none` when the constant is hidden. -/
def DSig.unfoldOf (sig : DSig) (id : Nat) : Option DTm :=
  match sig.isHidden id with
  | true => none
  | false => sig.defOf id

/-- Structural projections and injectivity lemmas on `DTm` (avoiding generated injectivity). -/
def DTm.getVarIdx : DTm → Nat → Nat
  | .var k, _ => k
  | _, d => d

def DTm.getSortLvl : DTm → XingLevel → XingLevel
  | .sort l, _ => l
  | _, d => d

def DTm.getPiDom : DTm → DTm → DTm
  | .pi a _, _ => a
  | _, d => d

def DTm.getPiCod : DTm → DTm → DTm
  | .pi _ b, _ => b
  | _, d => d

def DTm.getAppFn : DTm → DTm → DTm
  | .app f _, _ => f
  | _, d => d

def DTm.getAppArg : DTm → DTm → DTm
  | .app _ a, _ => a
  | _, d => d

theorem dVarIdxInj {k₁ k₂ : Nat} (h : DTm.var k₁ = DTm.var k₂) : k₁ = k₂ :=
  congrArg (fun t => DTm.getVarIdx t k₁) h

theorem dSortLvlInj {l₁ l₂ : XingLevel} (h : DTm.sort l₁ = DTm.sort l₂) : l₁ = l₂ :=
  congrArg (fun t => DTm.getSortLvl t l₁) h

theorem dPiDomInj {a₁ a₂ b₁ b₂ : DTm} (h : DTm.pi a₁ b₁ = DTm.pi a₂ b₂) : a₁ = a₂ :=
  congrArg (fun t => DTm.getPiDom t a₁) h

theorem dPiCodInj {a₁ a₂ b₁ b₂ : DTm} (h : DTm.pi a₁ b₁ = DTm.pi a₂ b₂) : b₁ = b₂ :=
  congrArg (fun t => DTm.getPiCod t b₁) h

theorem dAppFnInj {f₁ f₂ a₁ a₂ : DTm} (h : DTm.app f₁ a₁ = DTm.app f₂ a₂) : f₁ = f₂ :=
  congrArg (fun t => DTm.getAppFn t f₁) h

theorem dAppArgInj {f₁ f₂ a₁ a₂ : DTm} (h : DTm.app f₁ a₁ = DTm.app f₂ a₂) : a₁ = a₂ :=
  congrArg (fun t => DTm.getAppArg t a₁) h

/-! ## 3. Descriptive Inductive Families (`IndDesc`, `CtorDesc`, `DescField`) -/

/-- Dependent parameter telescope `[(A₀, u₀), …, (A_{P-1}, u_{P-1})]`:
    `A_k` lives in scope of `p₀, …, p_{k-1}` and never names the inductive being declared. -/
abbrev ParamTel := List (DTm × XingLevel)

/-- Dependent index telescope `[(I₀, v₀), …, (I_{M-1}, v_{M-1})]`:
    `I_k` lives in scope of `p₀, …, p_{P-1}, i₀, …, i_{k-1}` and never names the inductive. -/
abbrev IdxTel := List (DTm × XingLevel)

/-- Constructor field in descriptive inductive format (KERNEL-0 §2.3):
    - `plain ty lvl`: non-recursive field of type `ty : Sort lvl` (never names the family).
    - `recField binders retIndices`: recursive field denoting
      `Π b₀ … b_{K-1}, SelfInd params retIndices`; the inductive head, its universe levels,
      and its parameter arguments are filled in by the kernel and cannot be authored by users. -/
inductive DescField where
  | plain (ty : DTm) (lvl : XingLevel)
  | recField (binders : List (DTm × XingLevel)) (retIndices : List DTm)

/-- Constructor descriptor: dependent telescope of fields followed by the return indices
    of `SelfInd params retIndices`. -/
structure CtorDesc where
  fields : List DescField
  retIndices : List DTm

/-- Descriptive inductive family declaration (KERNEL-0 §2.3). -/
structure IndDesc where
  univParams : Nat
  params : ParamTel
  indices : IdxTel
  resultLvl : XingLevel
  ctors : List CtorDesc
  largeElim : Bool

/-- Registered descriptive inductive environment indexed by nominal tag. -/
abbrev DescIndEnv := Nat → Option IndDesc

/-- Lookup constructor `ci` in a list of constructor descriptors. -/
def getCtorDesc : List CtorDesc → Nat → Option CtorDesc
  | [], _ => none
  | c :: _, 0 => some c
  | _ :: cs, i + 1 => getCtorDesc cs i

/-- Lookup constructor `ci` of inductive `tag` in a descriptive inductive environment. -/
def lookupCtorDesc (env : DescIndEnv) (tag ci : Nat) : Option CtorDesc :=
  match env tag with
  | none => none
  | some d => getCtorDesc d.ctors ci

/-! ## 4. De Bruijn Algebra (`shift`, `substAt`, `substTop`, `instUnivTm`, `isClosedAt`, `wallOfTm`) -/

/-- Exact de Bruijn index shift on `DTm`. -/
def shift (d c : Nat) : DTm → DTm
  | .var k =>
    match natBle c k with
    | true => .var (k + d)
    | false => .var k
  | .sort l => .sort l
  | .const id ls => .const id ls
  | .ind tag ls => .ind tag ls
  | .pi dom cod => .pi (shift d c dom) (shift d (c + 1) cod)
  | .lam dom body => .lam (shift d c dom) (shift d (c + 1) body)
  | .app fn arg => .app (shift d c fn) (shift d c arg)
  | .letBind ty val body => .letBind (shift d c ty) (shift d c val) (shift d (c + 1) body)
  | .fix ty body => .fix (shift d c ty) (shift d (c + 1) body)
  | .ctor tag ci ls => .ctor tag ci ls
  | .recTm tag ls => .recTm tag ls

/-- Pointwise de Bruijn shift on a list of terms. -/
def shiftList (d c : Nat) : List DTm → List DTm
  | [] => []
  | t :: ts => shift d c t :: shiftList d c ts

/-- Capture-avoiding single-variable substitution on `DTm`. -/
def substAt (j : Nat) (s : DTm) : DTm → DTm
  | .var k =>
    match natCmp k j with
    | .lt => .var k
    | .eq => s
    | .gt => .var (k - 1)
  | .sort l => .sort l
  | .const id ls => .const id ls
  | .ind tag ls => .ind tag ls
  | .pi dom cod => .pi (substAt j s dom) (substAt (j + 1) (shift 1 0 s) cod)
  | .lam dom body => .lam (substAt j s dom) (substAt (j + 1) (shift 1 0 s) body)
  | .app fn arg => .app (substAt j s fn) (substAt j s arg)
  | .letBind ty val body =>
    .letBind (substAt j s ty) (substAt j s val) (substAt (j + 1) (shift 1 0 s) body)
  | .fix ty body => .fix (substAt j s ty) (substAt (j + 1) (shift 1 0 s) body)
  | .ctor tag ci ls => .ctor tag ci ls
  | .recTm tag ls => .recTm tag ls

/-- Pointwise single-variable substitution on a list of terms. -/
def substAtList (j : Nat) (s : DTm) : List DTm → List DTm
  | [] => []
  | t :: ts => substAt j s t :: substAtList j s ts

/-- Substitute `s` for de Bruijn variable `0`. -/
def substTop (s t : DTm) : DTm := substAt 0 s t

/-- Simultaneous universe parameter instantiation on `DTm`. -/
def instUnivTm (sub : Nat → XingLevel) : DTm → DTm
  | .var k => .var k
  | .sort l => .sort (instLevel sub l)
  | .const id ls => .const id (ls.map (instLevel sub))
  | .ind tag ls => .ind tag (ls.map (instLevel sub))
  | .pi dom cod => .pi (instUnivTm sub dom) (instUnivTm sub cod)
  | .lam dom body => .lam (instUnivTm sub dom) (instUnivTm sub body)
  | .app fn arg => .app (instUnivTm sub fn) (instUnivTm sub arg)
  | .letBind ty val body =>
    .letBind (instUnivTm sub ty) (instUnivTm sub val) (instUnivTm sub body)
  | .fix ty body => .fix (instUnivTm sub ty) (instUnivTm sub body)
  | .ctor tag ci ls => .ctor tag ci (ls.map (instLevel sub))
  | .recTm tag ls => .recTm tag (ls.map (instLevel sub))

/-- Pointwise universe parameter instantiation on a list of terms. -/
def instUnivList (sub : Nat → XingLevel) : List DTm → List DTm
  | [] => []
  | t :: ts => instUnivTm sub t :: instUnivList sub ts

/-- Syntactic closedness predicate: every free de Bruijn variable is strictly `< bound`. -/
def isClosedAt (bound : Nat) : DTm → Bool
  | .var k => natBlt k bound
  | .sort _ => true
  | .const _ _ => true
  | .ind _ _ => true
  | .pi d c => isClosedAt bound d && isClosedAt (bound + 1) c
  | .lam d b => isClosedAt bound d && isClosedAt (bound + 1) b
  | .app f a => isClosedAt bound f && isClosedAt bound a
  | .letBind t v b => isClosedAt bound t && isClosedAt bound v && isClosedAt (bound + 1) b
  | .fix t b => isClosedAt bound t && isClosedAt (bound + 1) b
  | .ctor _ _ _ => true
  | .recTm _ _ => true

/-- Pointwise closedness predicate on a list of terms. -/
def isClosedAtList (bound : Nat) : List DTm → Bool
  | [] => true
  | t :: ts => isClosedAt bound t && isClosedAtList bound ts

/-- Context lookup for variable types (shifting up by `k + 1` past bound entries). -/
def lookupTy : List DCtxEntry → Nat → Option DTm
  | [], _ => none
  | .bind A :: _, 0 => some (shift 1 0 A)
  | .defn A _ :: _, 0 => some (shift 1 0 A)
  | _ :: Γ, k + 1 => (lookupTy Γ k).map (shift 1 0)

/-- Context lookup for transparent local `let` values (shifting up by `k + 1`). -/
def lookupVal : List DCtxEntry → Nat → Option DTm
  | [], _ => none
  | .bind _ :: _, 0 => none
  | .defn _ v :: _, 0 => some (shift 1 0 v)
  | _ :: Γ, k + 1 => (lookupVal Γ k).map (shift 1 0)

/-- Monotonic 4-bit epistemic wall taint of a curried `DTm` term under signature `sig`. -/
def wallOfTm (sig : DSig) : DTm → WallMask
  | .var _ => WallMask.li
  | .sort _ => WallMask.li
  | .const id _ => sig.wallOf id
  | .ind _ _ => WallMask.li
  | .pi d c => wallJoin (wallOfTm sig d) (wallOfTm sig c)
  | .lam d b => wallJoin (wallOfTm sig d) (wallOfTm sig b)
  | .app f a => wallJoin (wallOfTm sig f) (wallOfTm sig a)
  | .letBind t v b => wallJoin (wallOfTm sig t) (wallJoin (wallOfTm sig v) (wallOfTm sig b))
  | .fix t b => wallJoin WallMask.yunBit (wallJoin (wallOfTm sig t) (wallOfTm sig b))
  | .ctor _ _ _ => WallMask.li
  | .recTm _ _ => WallMask.li

/-- Joined wall taint of a list of terms. -/
def wallOfList (sig : DSig) : List DTm → WallMask
  | [] => WallMask.li
  | t :: ts => wallJoin (wallOfTm sig t) (wallOfList sig ts)

/-- Total term list lookup defaulting to `Sort 0`. -/
def getTmOrSort0 : List DTm → Nat → DTm
  | [], _ => .sort .zero
  | t :: _, 0 => t
  | _ :: ts, n + 1 => getTmOrSort0 ts n

/-! ### List Length, Append & Identity Laws -/

theorem shiftListLen (d c : Nat) : ∀ xs : List DTm, (shiftList d c xs).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (shiftListLen d c xs)

theorem substAtListLen (j : Nat) (s : DTm) : ∀ xs : List DTm, (substAtList j s xs).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (substAtListLen j s xs)

theorem instUnivListLen (sub : Nat → XingLevel) :
    ∀ xs : List DTm, (instUnivList sub xs).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (instUnivListLen sub xs)

theorem shiftListAppend (d c : Nat) :
    ∀ xs ys : List DTm, shiftList d c (xs ++ ys) = shiftList d c xs ++ shiftList d c ys
  | [], _ => rfl
  | _ :: xs, ys => congrArg (List.cons _) (shiftListAppend d c xs ys)

theorem substAtListAppend (j : Nat) (s : DTm) :
    ∀ xs ys : List DTm, substAtList j s (xs ++ ys) = substAtList j s xs ++ substAtList j s ys
  | [], _ => rfl
  | _ :: xs, ys => congrArg (List.cons _) (substAtListAppend j s xs ys)

theorem instUnivListAppend (sub : Nat → XingLevel) :
    ∀ xs ys : List DTm, instUnivList sub (xs ++ ys) = instUnivList sub xs ++ instUnivList sub ys
  | [], _ => rfl
  | _ :: xs, ys => congrArg (List.cons _) (instUnivListAppend sub xs ys)

theorem shiftZero : ∀ (c : Nat) (t : DTm), shift 0 c t = t
  | c, .var k => by
    show (match natBle c k with | true => DTm.var (k + 0) | false => DTm.var k) = DTm.var k
    cases natBle c k <;> rfl
  | _, .sort _ => rfl
  | _, .const _ _ => rfl
  | _, .ind _ _ => rfl
  | c, .pi d b => congr2 DTm.pi (shiftZero c d) (shiftZero (c + 1) b)
  | c, .lam d b => congr2 DTm.lam (shiftZero c d) (shiftZero (c + 1) b)
  | c, .app f a => congr2 DTm.app (shiftZero c f) (shiftZero c a)
  | c, .letBind t v b => congr3 DTm.letBind (shiftZero c t) (shiftZero c v) (shiftZero (c + 1) b)
  | c, .fix t b => congr2 DTm.fix (shiftZero c t) (shiftZero (c + 1) b)
  | _, .ctor _ _ _ => rfl
  | _, .recTm _ _ => rfl

theorem shiftListZero : ∀ (c : Nat) (xs : List DTm), shiftList 0 c xs = xs
  | _, [] => rfl
  | c, x :: xs => congr2 List.cons (shiftZero c x) (shiftListZero c xs)

theorem shiftAdd (d₁ d₂ : Nat) :
    ∀ (c : Nat) (t : DTm), shift d₂ c (shift d₁ c t) = shift (d₁ + d₂) c t
  | c, .var k => by
    cases h : natBle c k
    · change shift d₂ c (match natBle c k with | true => DTm.var (k + d₁) | false => DTm.var k) =
        (match natBle c k with | true => DTm.var (k + (d₁ + d₂)) | false => DTm.var k)
      rw [h]
      change (match natBle c k with | true => DTm.var (k + d₂) | false => DTm.var k) = DTm.var k
      rw [h]
    · have hle' : c ≤ k + d₁ := Nat.le_trans (natBleTrueLe h) (Nat.le_add_right k d₁)
      change shift d₂ c (match natBle c k with | true => DTm.var (k + d₁) | false => DTm.var k) =
        (match natBle c k with | true => DTm.var (k + (d₁ + d₂)) | false => DTm.var k)
      rw [h]
      change (match natBle c (k + d₁) with | true => DTm.var (k + d₁ + d₂) | false => DTm.var (k + d₁)) =
        DTm.var (k + (d₁ + d₂))
      rw [natBleOfLe hle']
      exact congrArg DTm.var (Nat.add_assoc k d₁ d₂)
  | _, .sort _ => rfl
  | _, .const _ _ => rfl
  | _, .ind _ _ => rfl
  | c, .pi d b => congr2 DTm.pi (shiftAdd d₁ d₂ c d) (shiftAdd d₁ d₂ (c + 1) b)
  | c, .lam d b => congr2 DTm.lam (shiftAdd d₁ d₂ c d) (shiftAdd d₁ d₂ (c + 1) b)
  | c, .app f a => congr2 DTm.app (shiftAdd d₁ d₂ c f) (shiftAdd d₁ d₂ c a)
  | c, .letBind t v b =>
    congr3 DTm.letBind (shiftAdd d₁ d₂ c t) (shiftAdd d₁ d₂ c v) (shiftAdd d₁ d₂ (c + 1) b)
  | c, .fix t b => congr2 DTm.fix (shiftAdd d₁ d₂ c t) (shiftAdd d₁ d₂ (c + 1) b)
  | _, .ctor _ _ _ => rfl
  | _, .recTm _ _ => rfl

theorem shiftListAdd (d₁ d₂ : Nat) :
    ∀ (c : Nat) (xs : List DTm), shiftList d₂ c (shiftList d₁ c xs) = shiftList (d₁ + d₂) c xs
  | _, [] => rfl
  | c, x :: xs => congr2 List.cons (shiftAdd d₁ d₂ c x) (shiftListAdd d₁ d₂ c xs)

theorem shiftShift (d₁ d₂ : Nat) :
    ∀ (c₁ c₂ : Nat), c₁ ≤ c₂ → ∀ (t : DTm),
      shift d₂ (c₂ + d₁) (shift d₁ c₁ t) = shift d₁ c₁ (shift d₂ c₂ t)
  | c₁, c₂, hle, .var k => by
    cases h1 : natBle c₁ k
    · have hk_lt_c2 : k < c₂ := Nat.lt_of_lt_of_le (natBleFalseLt h1) hle
      have h2 : natBle c₂ k = false := natBleOfLt hk_lt_c2
      have h3 : natBle (c₂ + d₁) k = false := natBleOfLt (natLtAddRight d₁ hk_lt_c2)
      show shift d₂ (c₂ + d₁) (match natBle c₁ k with | true => DTm.var (k + d₁) | false => DTm.var k) =
        shift d₁ c₁ (match natBle c₂ k with | true => DTm.var (k + d₂) | false => DTm.var k)
      rw [h1, h2]
      show (match natBle (c₂ + d₁) k with | true => DTm.var (k + d₂) | false => DTm.var k) =
        (match natBle c₁ k with | true => DTm.var (k + d₁) | false => DTm.var k)
      rw [h3, h1]
    · cases h2 : natBle c₂ k
      · have h3 : natBle (c₂ + d₁) (k + d₁) = false :=
          natBleOfLt (Nat.add_lt_add_right (natBleFalseLt h2) d₁)
        show shift d₂ (c₂ + d₁) (match natBle c₁ k with | true => DTm.var (k + d₁) | false => DTm.var k) =
          shift d₁ c₁ (match natBle c₂ k with | true => DTm.var (k + d₂) | false => DTm.var k)
        rw [h1, h2]
        show (match natBle (c₂ + d₁) (k + d₁) with | true => DTm.var (k + d₁ + d₂) | false => DTm.var (k + d₁)) =
          (match natBle c₁ k with | true => DTm.var (k + d₁) | false => DTm.var k)
        rw [h3, h1]
      · have hc2_le_k : c₂ ≤ k := natBleTrueLe h2
        have h3 : natBle (c₂ + d₁) (k + d₁) = true := natBleOfLe (Nat.add_le_add_right hc2_le_k d₁)
        have h4 : natBle c₁ (k + d₂) = true :=
          natBleOfLe (Nat.le_trans hle (Nat.le_trans hc2_le_k (Nat.le_add_right k d₂)))
        show shift d₂ (c₂ + d₁) (match natBle c₁ k with | true => DTm.var (k + d₁) | false => DTm.var k) =
          shift d₁ c₁ (match natBle c₂ k with | true => DTm.var (k + d₂) | false => DTm.var k)
        rw [h1, h2]
        show (match natBle (c₂ + d₁) (k + d₁) with | true => DTm.var (k + d₁ + d₂) | false => DTm.var (k + d₁)) =
          (match natBle c₁ (k + d₂) with | true => DTm.var (k + d₂ + d₁) | false => DTm.var (k + d₂))
        rw [h3, h4]
        exact congrArg DTm.var
          ((Nat.add_assoc k d₁ d₂).trans
            ((congrArg (Nat.add k) (Nat.add_comm d₁ d₂)).trans
              (Nat.add_assoc k d₂ d₁).symm))
  | _, _, _, .sort _ => rfl
  | _, _, _, .const _ _ => rfl
  | _, _, _, .ind _ _ => rfl
  | c₁, c₂, hle, .pi d b => by
    have ih := shiftShift d₁ d₂ (c₁ + 1) (c₂ + 1) (Nat.succ_le_succ hle) b
    rw [Nat.succ_add c₂ d₁] at ih
    exact congr2 DTm.pi (shiftShift d₁ d₂ c₁ c₂ hle d) ih
  | c₁, c₂, hle, .lam d b => by
    have ih := shiftShift d₁ d₂ (c₁ + 1) (c₂ + 1) (Nat.succ_le_succ hle) b
    rw [Nat.succ_add c₂ d₁] at ih
    exact congr2 DTm.lam (shiftShift d₁ d₂ c₁ c₂ hle d) ih
  | c₁, c₂, hle, .app f a =>
    congr2 DTm.app (shiftShift d₁ d₂ c₁ c₂ hle f) (shiftShift d₁ d₂ c₁ c₂ hle a)
  | c₁, c₂, hle, .letBind t v b => by
    have ih := shiftShift d₁ d₂ (c₁ + 1) (c₂ + 1) (Nat.succ_le_succ hle) b
    rw [Nat.succ_add c₂ d₁] at ih
    exact congr3 DTm.letBind (shiftShift d₁ d₂ c₁ c₂ hle t) (shiftShift d₁ d₂ c₁ c₂ hle v) ih
  | c₁, c₂, hle, .fix t b => by
    have ih := shiftShift d₁ d₂ (c₁ + 1) (c₂ + 1) (Nat.succ_le_succ hle) b
    rw [Nat.succ_add c₂ d₁] at ih
    exact congr2 DTm.fix (shiftShift d₁ d₂ c₁ c₂ hle t) ih
  | _, _, _, .ctor _ _ _ => rfl
  | _, _, _, .recTm _ _ => rfl

theorem shiftListShift (d₁ d₂ : Nat) :
    ∀ (c₁ c₂ : Nat), c₁ ≤ c₂ → ∀ (xs : List DTm),
      shiftList d₂ (c₂ + d₁) (shiftList d₁ c₁ xs) = shiftList d₁ c₁ (shiftList d₂ c₂ xs)
  | _, _, _, [] => rfl
  | c₁, c₂, hle, x :: xs =>
    congr2 List.cons (shiftShift d₁ d₂ c₁ c₂ hle x) (shiftListShift d₁ d₂ c₁ c₂ hle xs)

theorem substShift (j : Nat) (s : DTm) :
    ∀ (t : DTm), substAt j s (shift 1 j t) = t
  | .var k => by
    cases hb : natBle j k
    · have hk_lt_j : k < j := natBleFalseLt hb
      change substAt j s (match natBle j k with | true => DTm.var (k + 1) | false => DTm.var k) = DTm.var k
      rw [hb]
      change (match natCmp k j with | .lt => DTm.var k | .eq => s | .gt => DTm.var (k - 1)) = DTm.var k
      rw [natCmpOfLt hk_lt_j]
    · have hj_lt_k1 : j < k + 1 := Nat.lt_succ_of_le (natBleTrueLe hb)
      change substAt j s (match natBle j k with | true => DTm.var (k + 1) | false => DTm.var k) = DTm.var k
      rw [hb]
      change (match natCmp (k + 1) j with | .lt => DTm.var (k + 1) | .eq => s | .gt => DTm.var ((k + 1) - 1)) =
        DTm.var k
      rw [natCmpOfGt hj_lt_k1]
      rfl
  | .sort _ => rfl
  | .const _ _ => rfl
  | .ind _ _ => rfl
  | .pi d b => congr2 DTm.pi (substShift j s d) (substShift (j + 1) (shift 1 0 s) b)
  | .lam d b => congr2 DTm.lam (substShift j s d) (substShift (j + 1) (shift 1 0 s) b)
  | .app f a => congr2 DTm.app (substShift j s f) (substShift j s a)
  | .letBind t v b =>
    congr3 DTm.letBind (substShift j s t) (substShift j s v) (substShift (j + 1) (shift 1 0 s) b)
  | .fix t b => congr2 DTm.fix (substShift j s t) (substShift (j + 1) (shift 1 0 s) b)
  | .ctor _ _ _ => rfl
  | .recTm _ _ => rfl

theorem substListShift (j : Nat) (s : DTm) :
    ∀ (xs : List DTm), substAtList j s (shiftList 1 j xs) = xs
  | [] => rfl
  | x :: xs => congr2 List.cons (substShift j s x) (substListShift j s xs)

theorem shiftSubstLe (d c j : Nat) (hle : c ≤ j) (s : DTm) :
    ∀ (t : DTm), shift d c (substAt j s t) = substAt (j + d) (shift d c s) (shift d c t)
  | .var k => by
    cases hc : natCmp k j
    · have hk_lt_j : k < j := natCmpLtSpec hc
      cases hb : natBle c k
      · change shift d c (match natCmp k j with | .lt => DTm.var k | .eq => s | .gt => DTm.var (k - 1)) =
          substAt (j + d) (shift d c s) (match natBle c k with | true => DTm.var (k + d) | false => DTm.var k)
        rw [hc, hb]
        change (match natBle c k with | true => DTm.var (k + d) | false => DTm.var k) =
          (match natCmp k (j + d) with | .lt => DTm.var k | .eq => shift d c s | .gt => DTm.var (k - 1))
        rw [hb, natCmpOfLt (natLtAddRight d hk_lt_j)]
      · change shift d c (match natCmp k j with | .lt => DTm.var k | .eq => s | .gt => DTm.var (k - 1)) =
          substAt (j + d) (shift d c s) (match natBle c k with | true => DTm.var (k + d) | false => DTm.var k)
        rw [hc, hb]
        change (match natBle c k with | true => DTm.var (k + d) | false => DTm.var k) =
          (match natCmp (k + d) (j + d) with | .lt => DTm.var (k + d) | .eq => shift d c s | .gt => DTm.var (k + d - 1))
        rw [hb, natCmpOfLt (Nat.add_lt_add_right hk_lt_j d)]
    · have hk_eq : k = j := natCmpEqSpec hc
      rw [hk_eq]
      change shift d c (match natCmp j j with | .lt => DTm.var j | .eq => s | .gt => DTm.var (j - 1)) =
        substAt (j + d) (shift d c s) (match natBle c j with | true => DTm.var (j + d) | false => DTm.var j)
      rw [natCmpOfEq rfl, natBleOfLe hle]
      change shift d c s =
        (match natCmp (j + d) (j + d) with | .lt => DTm.var (j + d) | .eq => shift d c s | .gt => DTm.var (j + d - 1))
      rw [natCmpOfEq rfl]
    · have hj_lt_k : j < k := natCmpGtSpec hc
      have hc_le_k1 : c ≤ k - 1 := Nat.le_trans hle (natLePredOfLt hj_lt_k)
      have hc_le_k : c ≤ k := Nat.le_of_lt (Nat.lt_of_le_of_lt hle hj_lt_k)
      change shift d c (match natCmp k j with | .lt => DTm.var k | .eq => s | .gt => DTm.var (k - 1)) =
        substAt (j + d) (shift d c s) (match natBle c k with | true => DTm.var (k + d) | false => DTm.var k)
      rw [hc, natBleOfLe hc_le_k]
      change (match natBle c (k - 1) with | true => DTm.var (k - 1 + d) | false => DTm.var (k - 1)) =
        (match natCmp (k + d) (j + d) with | .lt => DTm.var (k + d) | .eq => shift d c s | .gt => DTm.var (k + d - 1))
      rw [natBleOfLe hc_le_k1, natCmpOfGt (Nat.add_lt_add_right hj_lt_k d)]
      exact congrArg DTm.var (natPredAdd (Nat.lt_of_le_of_lt (Nat.zero_le j) hj_lt_k))
  | .sort _ => rfl
  | .const _ _ => rfl
  | .ind _ _ => rfl
  | .pi dom cod => by
    have ih := shiftSubstLe d (c + 1) (j + 1) (Nat.succ_le_succ hle) (shift 1 0 s) cod
    rw [Nat.succ_add j d, shiftShift 1 d 0 c (Nat.zero_le c) s] at ih
    exact congr2 DTm.pi (shiftSubstLe d c j hle s dom) ih
  | .lam dom body => by
    have ih := shiftSubstLe d (c + 1) (j + 1) (Nat.succ_le_succ hle) (shift 1 0 s) body
    rw [Nat.succ_add j d, shiftShift 1 d 0 c (Nat.zero_le c) s] at ih
    exact congr2 DTm.lam (shiftSubstLe d c j hle s dom) ih
  | .app f a => congr2 DTm.app (shiftSubstLe d c j hle s f) (shiftSubstLe d c j hle s a)
  | .letBind ty v b => by
    have ih := shiftSubstLe d (c + 1) (j + 1) (Nat.succ_le_succ hle) (shift 1 0 s) b
    rw [Nat.succ_add j d, shiftShift 1 d 0 c (Nat.zero_le c) s] at ih
    exact congr3 DTm.letBind (shiftSubstLe d c j hle s ty) (shiftSubstLe d c j hle s v) ih
  | .fix ty b => by
    have ih := shiftSubstLe d (c + 1) (j + 1) (Nat.succ_le_succ hle) (shift 1 0 s) b
    rw [Nat.succ_add j d, shiftShift 1 d 0 c (Nat.zero_le c) s] at ih
    exact congr2 DTm.fix (shiftSubstLe d c j hle s ty) ih
  | .ctor _ _ _ => rfl
  | .recTm _ _ => rfl

/-- Standard shift-over-substitution commutation (`c ≤ j`). -/
theorem shiftSubst (d c j : Nat) (hle : c ≤ j) (s t : DTm) :
    shift d c (substAt j s t) = substAt (j + d) (shift d c s) (shift d c t) :=
  shiftSubstLe d c j hle s t

theorem shiftListSubstLe (d c j : Nat) (hle : c ≤ j) (s : DTm) :
    ∀ (xs : List DTm),
      shiftList d c (substAtList j s xs) = substAtList (j + d) (shift d c s) (shiftList d c xs)
  | [] => rfl
  | x :: xs => congr2 List.cons (shiftSubstLe d c j hle s x) (shiftListSubstLe d c j hle s xs)

theorem shiftSubstGe (d c j : Nat) (hle : j ≤ c) (s : DTm) :
    ∀ (t : DTm), shift d c (substAt j s t) = substAt j (shift d c s) (shift d (c + 1) t)
  | .var k => by
    cases hc : natCmp k j
    · have hk_lt_j : k < j := natCmpLtSpec hc
      have hk_lt_c : k < c := Nat.lt_of_lt_of_le hk_lt_j hle
      change shift d c (match natCmp k j with | .lt => DTm.var k | .eq => s | .gt => DTm.var (k - 1)) =
        substAt j (shift d c s) (match natBle (c + 1) k with | true => DTm.var (k + d) | false => DTm.var k)
      rw [hc, natBleOfLt (Nat.lt_succ_of_lt hk_lt_c)]
      change (match natBle c k with | true => DTm.var (k + d) | false => DTm.var k) =
        (match natCmp k j with | .lt => DTm.var k | .eq => shift d c s | .gt => DTm.var (k - 1))
      rw [natBleOfLt hk_lt_c, hc]
    · have hk_eq : k = j := natCmpEqSpec hc
      rw [hk_eq]
      change shift d c (match natCmp j j with | .lt => DTm.var j | .eq => s | .gt => DTm.var (j - 1)) =
        substAt j (shift d c s) (match natBle (c + 1) j with | true => DTm.var (j + d) | false => DTm.var j)
      rw [natCmpOfEq rfl, natBleOfLt (Nat.lt_succ_of_le hle)]
      change shift d c s =
        (match natCmp j j with | .lt => DTm.var j | .eq => shift d c s | .gt => DTm.var (j - 1))
      rw [natCmpOfEq rfl]
    · have hj_lt_k : j < k := natCmpGtSpec hc
      have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le j) hj_lt_k
      cases hb : natBle c (k - 1)
      · have hk1_lt_c : k - 1 < c := natBleFalseLt hb
        have hk_lt_c1 : k < c + 1 := by
          have h1 : (k - 1) + 1 < c + 1 := Nat.succ_lt_succ hk1_lt_c
          rw [natPredAddOne hk_pos] at h1; exact h1
        change shift d c (match natCmp k j with | .lt => DTm.var k | .eq => s | .gt => DTm.var (k - 1)) =
          substAt j (shift d c s) (match natBle (c + 1) k with | true => DTm.var (k + d) | false => DTm.var k)
        rw [hc, natBleOfLt hk_lt_c1]
        change (match natBle c (k - 1) with | true => DTm.var (k - 1 + d) | false => DTm.var (k - 1)) =
          (match natCmp k j with | .lt => DTm.var k | .eq => shift d c s | .gt => DTm.var (k - 1))
        rw [hb, hc]
      · have hc_le_k1 : c ≤ k - 1 := natBleTrueLe hb
        have hc1_le_k : c + 1 ≤ k := by
          have h1 : c + 1 ≤ (k - 1) + 1 := Nat.succ_le_succ hc_le_k1
          rw [natPredAddOne hk_pos] at h1; exact h1
        have hj_lt_kd : j < k + d := natLtAddRight d hj_lt_k
        change shift d c (match natCmp k j with | .lt => DTm.var k | .eq => s | .gt => DTm.var (k - 1)) =
          substAt j (shift d c s) (match natBle (c + 1) k with | true => DTm.var (k + d) | false => DTm.var k)
        rw [hc, natBleOfLe hc1_le_k]
        change (match natBle c (k - 1) with | true => DTm.var (k - 1 + d) | false => DTm.var (k - 1)) =
          (match natCmp (k + d) j with | .lt => DTm.var (k + d) | .eq => shift d c s | .gt => DTm.var (k + d - 1))
        rw [hb, natCmpOfGt hj_lt_kd]
        exact congrArg DTm.var (natPredAdd hk_pos)
  | .sort _ => rfl
  | .const _ _ => rfl
  | .ind _ _ => rfl
  | .pi dom cod => by
    have ih := shiftSubstGe d (c + 1) (j + 1) (Nat.succ_le_succ hle) (shift 1 0 s) cod
    rw [shiftShift 1 d 0 c (Nat.zero_le c) s] at ih
    exact congr2 DTm.pi (shiftSubstGe d c j hle s dom) ih
  | .lam dom body => by
    have ih := shiftSubstGe d (c + 1) (j + 1) (Nat.succ_le_succ hle) (shift 1 0 s) body
    rw [shiftShift 1 d 0 c (Nat.zero_le c) s] at ih
    exact congr2 DTm.lam (shiftSubstGe d c j hle s dom) ih
  | .app f a => congr2 DTm.app (shiftSubstGe d c j hle s f) (shiftSubstGe d c j hle s a)
  | .letBind ty v b => by
    have ih := shiftSubstGe d (c + 1) (j + 1) (Nat.succ_le_succ hle) (shift 1 0 s) b
    rw [shiftShift 1 d 0 c (Nat.zero_le c) s] at ih
    exact congr3 DTm.letBind (shiftSubstGe d c j hle s ty) (shiftSubstGe d c j hle s v) ih
  | .fix ty b => by
    have ih := shiftSubstGe d (c + 1) (j + 1) (Nat.succ_le_succ hle) (shift 1 0 s) b
    rw [shiftShift 1 d 0 c (Nat.zero_le c) s] at ih
    exact congr2 DTm.fix (shiftSubstGe d c j hle s ty) ih
  | .ctor _ _ _ => rfl
  | .recTm _ _ => rfl

theorem shiftListSubstGe (d c j : Nat) (hle : j ≤ c) (s : DTm) :
    ∀ (xs : List DTm),
      shiftList d c (substAtList j s xs) = substAtList j (shift d c s) (shiftList d (c + 1) xs)
  | [] => rfl
  | x :: xs => congr2 List.cons (shiftSubstGe d c j hle s x) (shiftListSubstGe d c j hle s xs)

/-- Substitution composition law (`j ≤ i`). -/
theorem substComp (j i : Nat) (hle : j ≤ i) (s u : DTm) :
    ∀ (t : DTm),
      substAt i s (substAt j u t) =
      substAt j (substAt i s u) (substAt (i + 1) (shift 1 j s) t)
  | .var k => by
    cases hcmp : natCmp k j
    · have hk_lt_j : k < j := natCmpLtSpec hcmp
      have hk_lt_i : k < i := Nat.lt_of_lt_of_le hk_lt_j hle
      change substAt i s (match natCmp k j with | .lt => DTm.var k | .eq => u | .gt => DTm.var (k - 1)) =
        substAt j (substAt i s u) (match natCmp k (i + 1) with | .lt => DTm.var k | .eq => shift 1 j s | .gt => DTm.var (k - 1))
      rw [hcmp, natCmpOfLt (Nat.lt_succ_of_lt hk_lt_i)]
      change (match natCmp k i with | .lt => DTm.var k | .eq => s | .gt => DTm.var (k - 1)) =
        (match natCmp k j with | .lt => DTm.var k | .eq => substAt i s u | .gt => DTm.var (k - 1))
      rw [natCmpOfLt hk_lt_i, hcmp]
    · have hk_eq : k = j := natCmpEqSpec hcmp
      rw [hk_eq]
      change substAt i s (match natCmp j j with | .lt => DTm.var j | .eq => u | .gt => DTm.var (j - 1)) =
        substAt j (substAt i s u) (match natCmp j (i + 1) with | .lt => DTm.var j | .eq => shift 1 j s | .gt => DTm.var (j - 1))
      rw [natCmpOfEq rfl, natCmpOfLt (Nat.lt_succ_of_le hle)]
      change substAt i s u =
        (match natCmp j j with | .lt => DTm.var j | .eq => substAt i s u | .gt => DTm.var (j - 1))
      rw [natCmpOfEq rfl]
    · have hj_lt_k : j < k := natCmpGtSpec hcmp
      cases hc2 : natCmp k (i + 1)
      · have hk1_lt_i : k - 1 < i :=
          natPredLt (natCmpLtSpec hc2) (Nat.lt_of_le_of_lt (Nat.zero_le j) hj_lt_k)
        change substAt i s (match natCmp k j with | .lt => DTm.var k | .eq => u | .gt => DTm.var (k - 1)) =
          substAt j (substAt i s u) (match natCmp k (i + 1) with | .lt => DTm.var k | .eq => shift 1 j s | .gt => DTm.var (k - 1))
        rw [hcmp, hc2]
        change (match natCmp (k - 1) i with | .lt => DTm.var (k - 1) | .eq => s | .gt => DTm.var (k - 1 - 1)) =
          (match natCmp k j with | .lt => DTm.var k | .eq => substAt i s u | .gt => DTm.var (k - 1))
        rw [natCmpOfLt hk1_lt_i, hcmp]
      · have hk_eq : k = i + 1 := natCmpEqSpec hc2
        rw [hk_eq]
        change substAt i s (match natCmp (i + 1) j with | .lt => DTm.var (i + 1) | .eq => u | .gt => DTm.var (i + 1 - 1)) =
          substAt j (substAt i s u) (match natCmp (i + 1) (i + 1) with | .lt => DTm.var (i + 1) | .eq => shift 1 j s | .gt => DTm.var (i + 1 - 1))
        rw [natCmpOfGt (Nat.lt_succ_of_le hle), natCmpOfEq rfl]
        change (match natCmp i i with | .lt => DTm.var i | .eq => s | .gt => DTm.var (i - 1)) =
          substAt j (substAt i s u) (shift 1 j s)
        rw [natCmpOfEq rfl]
        exact (substShift j (substAt i s u) s).symm
      · have hi_lt_k1 : i < k - 1 := natPredGt (natCmpGtSpec hc2)
        have hj_lt_k1 : j < k - 1 := Nat.lt_of_le_of_lt hle hi_lt_k1
        change substAt i s (match natCmp k j with | .lt => DTm.var k | .eq => u | .gt => DTm.var (k - 1)) =
          substAt j (substAt i s u) (match natCmp k (i + 1) with | .lt => DTm.var k | .eq => shift 1 j s | .gt => DTm.var (k - 1))
        rw [hcmp, hc2]
        change (match natCmp (k - 1) i with | .lt => DTm.var (k - 1) | .eq => s | .gt => DTm.var (k - 1 - 1)) =
          (match natCmp (k - 1) j with | .lt => DTm.var (k - 1) | .eq => substAt i s u | .gt => DTm.var (k - 1 - 1))
        rw [natCmpOfGt hi_lt_k1, natCmpOfGt hj_lt_k1]
  | .sort _ => rfl
  | .const _ _ => rfl
  | .ind _ _ => rfl
  | .pi d b => by
    have hs := shiftSubstLe 1 0 i (Nat.zero_le i) s u
    have hc := shiftShift 1 1 0 j (Nat.zero_le j) s
    have ih := substComp (j + 1) (i + 1) (Nat.succ_le_succ hle) (shift 1 0 s) (shift 1 0 u) b
    rw [← hs, hc] at ih
    exact congr2 DTm.pi (substComp j i hle s u d) ih
  | .lam d b => by
    have hs := shiftSubstLe 1 0 i (Nat.zero_le i) s u
    have hc := shiftShift 1 1 0 j (Nat.zero_le j) s
    have ih := substComp (j + 1) (i + 1) (Nat.succ_le_succ hle) (shift 1 0 s) (shift 1 0 u) b
    rw [← hs, hc] at ih
    exact congr2 DTm.lam (substComp j i hle s u d) ih
  | .app f a => congr2 DTm.app (substComp j i hle s u f) (substComp j i hle s u a)
  | .letBind t v b => by
    have hs := shiftSubstLe 1 0 i (Nat.zero_le i) s u
    have hc := shiftShift 1 1 0 j (Nat.zero_le j) s
    have ih := substComp (j + 1) (i + 1) (Nat.succ_le_succ hle) (shift 1 0 s) (shift 1 0 u) b
    rw [← hs, hc] at ih
    exact congr3 DTm.letBind (substComp j i hle s u t) (substComp j i hle s u v) ih
  | .fix t b => by
    have hs := shiftSubstLe 1 0 i (Nat.zero_le i) s u
    have hc := shiftShift 1 1 0 j (Nat.zero_le j) s
    have ih := substComp (j + 1) (i + 1) (Nat.succ_le_succ hle) (shift 1 0 s) (shift 1 0 u) b
    rw [← hs, hc] at ih
    exact congr2 DTm.fix (substComp j i hle s u t) ih
  | .ctor _ _ _ => rfl
  | .recTm _ _ => rfl

theorem substListComp (j i : Nat) (hle : j ≤ i) (s u : DTm) :
    ∀ (xs : List DTm),
      substAtList i s (substAtList j u xs) =
      substAtList j (substAt i s u) (substAtList (i + 1) (shift 1 j s) xs)
  | [] => rfl
  | x :: xs => congr2 List.cons (substComp j i hle s u x) (substListComp j i hle s u xs)

theorem substTopComp (i : Nat) (s u t : DTm) :
    substAt i s (substTop u t) = substTop (substAt i s u) (substAt (i + 1) (shift 1 0 s) t) :=
  substComp 0 i (Nat.zero_le i) s u t

private theorem mapInstLevelId :
    ∀ ls : List XingLevel, ls.map (instLevel XingLevel.param) = ls
  | [] => rfl
  | l :: ls => congr2 List.cons (instLevelId l) (mapInstLevelId ls)

private theorem mapInstLevelComp (s₁ s₂ : Nat → XingLevel) :
    ∀ ls : List XingLevel,
      (ls.map (instLevel s₁)).map (instLevel s₂) =
      ls.map (instLevel (fun p => instLevel s₂ (s₁ p)))
  | [] => rfl
  | l :: ls => congr2 List.cons (instLevelComp s₁ s₂ l) (mapInstLevelComp s₁ s₂ ls)

theorem instUnivId : ∀ (t : DTm), instUnivTm XingLevel.param t = t
  | .var _ => rfl
  | .sort l => congrArg DTm.sort (instLevelId l)
  | .const id ls => congrArg (DTm.const id) (mapInstLevelId ls)
  | .ind tag ls => congrArg (DTm.ind tag) (mapInstLevelId ls)
  | .pi d c => congr2 DTm.pi (instUnivId d) (instUnivId c)
  | .lam d b => congr2 DTm.lam (instUnivId d) (instUnivId b)
  | .app f a => congr2 DTm.app (instUnivId f) (instUnivId a)
  | .letBind t v b => congr3 DTm.letBind (instUnivId t) (instUnivId v) (instUnivId b)
  | .fix t b => congr2 DTm.fix (instUnivId t) (instUnivId b)
  | .ctor tag ci ls => congrArg (DTm.ctor tag ci) (mapInstLevelId ls)
  | .recTm tag ls => congrArg (DTm.recTm tag) (mapInstLevelId ls)

theorem instUnivListId : ∀ (xs : List DTm), instUnivList XingLevel.param xs = xs
  | [] => rfl
  | x :: xs => congr2 List.cons (instUnivId x) (instUnivListId xs)

theorem instUnivComp (s₁ s₂ : Nat → XingLevel) :
    ∀ (t : DTm),
      instUnivTm s₂ (instUnivTm s₁ t) =
      instUnivTm (fun p => instLevel s₂ (s₁ p)) t
  | .var _ => rfl
  | .sort l => congrArg DTm.sort (instLevelComp s₁ s₂ l)
  | .const id ls => congrArg (DTm.const id) (mapInstLevelComp s₁ s₂ ls)
  | .ind tag ls => congrArg (DTm.ind tag) (mapInstLevelComp s₁ s₂ ls)
  | .pi d c => congr2 DTm.pi (instUnivComp s₁ s₂ d) (instUnivComp s₁ s₂ c)
  | .lam d b => congr2 DTm.lam (instUnivComp s₁ s₂ d) (instUnivComp s₁ s₂ b)
  | .app f a => congr2 DTm.app (instUnivComp s₁ s₂ f) (instUnivComp s₁ s₂ a)
  | .letBind t v b =>
    congr3 DTm.letBind (instUnivComp s₁ s₂ t) (instUnivComp s₁ s₂ v) (instUnivComp s₁ s₂ b)
  | .fix t b => congr2 DTm.fix (instUnivComp s₁ s₂ t) (instUnivComp s₁ s₂ b)
  | .ctor tag ci ls => congrArg (DTm.ctor tag ci) (mapInstLevelComp s₁ s₂ ls)
  | .recTm tag ls => congrArg (DTm.recTm tag) (mapInstLevelComp s₁ s₂ ls)

theorem instUnivListComp (s₁ s₂ : Nat → XingLevel) :
    ∀ (xs : List DTm),
      instUnivList s₂ (instUnivList s₁ xs) =
      instUnivList (fun p => instLevel s₂ (s₁ p)) xs
  | [] => rfl
  | x :: xs => congr2 List.cons (instUnivComp s₁ s₂ x) (instUnivListComp s₁ s₂ xs)

theorem instUnivShift (sub : Nat → XingLevel) (d c : Nat) :
    ∀ t : DTm, instUnivTm sub (shift d c t) = shift d c (instUnivTm sub t)
  | .var k => by
    show instUnivTm sub (match natBle c k with | true => DTm.var (k + d) | false => DTm.var k) =
      (match natBle c k with | true => DTm.var (k + d) | false => DTm.var k)
    cases natBle c k <;> rfl
  | .sort _ => rfl
  | .const _ _ => rfl
  | .ind _ _ => rfl
  | .pi dom cod => congr2 DTm.pi (instUnivShift sub d c dom) (instUnivShift sub d (c + 1) cod)
  | .lam dom body => congr2 DTm.lam (instUnivShift sub d c dom) (instUnivShift sub d (c + 1) body)
  | .app f a => congr2 DTm.app (instUnivShift sub d c f) (instUnivShift sub d c a)
  | .letBind t v b =>
    congr3 DTm.letBind (instUnivShift sub d c t) (instUnivShift sub d c v)
      (instUnivShift sub d (c + 1) b)
  | .fix t b => congr2 DTm.fix (instUnivShift sub d c t) (instUnivShift sub d (c + 1) b)
  | .ctor _ _ _ => rfl
  | .recTm _ _ => rfl

theorem instUnivShiftList (sub : Nat → XingLevel) (d c : Nat) :
    ∀ xs : List DTm, instUnivList sub (shiftList d c xs) = shiftList d c (instUnivList sub xs)
  | [] => rfl
  | x :: xs => congr2 List.cons (instUnivShift sub d c x) (instUnivShiftList sub d c xs)

theorem instUnivSubst (sub : Nat → XingLevel) (j : Nat) (s : DTm) :
    ∀ t : DTm, instUnivTm sub (substAt j s t) = substAt j (instUnivTm sub s) (instUnivTm sub t)
  | .var k => by
    show instUnivTm sub (match natCmp k j with | .lt => DTm.var k | .eq => s | .gt => DTm.var (k - 1)) =
      (match natCmp k j with | .lt => DTm.var k | .eq => instUnivTm sub s | .gt => DTm.var (k - 1))
    cases natCmp k j <;> rfl
  | .sort _ => rfl
  | .const _ _ => rfl
  | .ind _ _ => rfl
  | .pi d c => by
    have ih := instUnivSubst sub (j + 1) (shift 1 0 s) c
    rw [instUnivShift sub 1 0 s] at ih
    exact congr2 DTm.pi (instUnivSubst sub j s d) ih
  | .lam d b => by
    have ih := instUnivSubst sub (j + 1) (shift 1 0 s) b
    rw [instUnivShift sub 1 0 s] at ih
    exact congr2 DTm.lam (instUnivSubst sub j s d) ih
  | .app f a => congr2 DTm.app (instUnivSubst sub j s f) (instUnivSubst sub j s a)
  | .letBind t v b => by
    have ih := instUnivSubst sub (j + 1) (shift 1 0 s) b
    rw [instUnivShift sub 1 0 s] at ih
    exact congr3 DTm.letBind (instUnivSubst sub j s t) (instUnivSubst sub j s v) ih
  | .fix t b => by
    have ih := instUnivSubst sub (j + 1) (shift 1 0 s) b
    rw [instUnivShift sub 1 0 s] at ih
    exact congr2 DTm.fix (instUnivSubst sub j s t) ih
  | .ctor _ _ _ => rfl
  | .recTm _ _ => rfl

theorem instUnivSubstList (sub : Nat → XingLevel) (j : Nat) (s : DTm) :
    ∀ xs : List DTm,
      instUnivList sub (substAtList j s xs) =
      substAtList j (instUnivTm sub s) (instUnivList sub xs)
  | [] => rfl
  | x :: xs => congr2 List.cons (instUnivSubst sub j s x) (instUnivSubstList sub j s xs)

theorem isClosedAtMono :
    ∀ {b₁ b₂ : Nat}, b₁ ≤ b₂ → ∀ t : DTm, isClosedAt b₁ t = true → isClosedAt b₂ t = true
  | _, _, hle, .var _, h => natBltOfLt (Nat.lt_of_lt_of_le (natBltTrueLt h) hle)
  | _, _, _, .sort _, _ => rfl
  | _, _, _, .const _ _, _ => rfl
  | _, _, _, .ind _ _, _ => rfl
  | _, _, hle, .pi d c, h =>
    have ⟨hd, hc⟩ := boolAndTrue h
    boolAndIntro (isClosedAtMono hle d hd) (isClosedAtMono (Nat.succ_le_succ hle) c hc)
  | _, _, hle, .lam d b, h =>
    have ⟨hd, hb⟩ := boolAndTrue h
    boolAndIntro (isClosedAtMono hle d hd) (isClosedAtMono (Nat.succ_le_succ hle) b hb)
  | _, _, hle, .app f a, h =>
    have ⟨hf, ha⟩ := boolAndTrue h
    boolAndIntro (isClosedAtMono hle f hf) (isClosedAtMono hle a ha)
  | _, _, hle, .letBind t v b, h =>
    have ⟨h1, hb⟩ := boolAndTrue h
    have ⟨ht, hv⟩ := boolAndTrue h1
    boolAndIntro (boolAndIntro (isClosedAtMono hle t ht) (isClosedAtMono hle v hv))
      (isClosedAtMono (Nat.succ_le_succ hle) b hb)
  | _, _, hle, .fix t b, h =>
    have ⟨ht, hb⟩ := boolAndTrue h
    boolAndIntro (isClosedAtMono hle t ht) (isClosedAtMono (Nat.succ_le_succ hle) b hb)
  | _, _, _, .ctor _ _ _, _ => rfl
  | _, _, _, .recTm _ _, _ => rfl

theorem isClosedAtMonoList :
    ∀ {b₁ b₂ : Nat}, b₁ ≤ b₂ → ∀ xs : List DTm,
      isClosedAtList b₁ xs = true → isClosedAtList b₂ xs = true
  | _, _, _, [], _ => rfl
  | _, _, hle, x :: xs, h =>
    have ⟨hx, hxs⟩ := boolAndTrue h
    boolAndIntro (isClosedAtMono hle x hx) (isClosedAtMonoList hle xs hxs)

theorem shiftClosedEq (d : Nat) :
    ∀ (bound : Nat) (t : DTm), isClosedAt bound t = true → shift d bound t = t
  | bound, .var k, h => by
    change (match natBle bound k with | true => DTm.var (k + d) | false => DTm.var k) = DTm.var k
    rw [natBleOfLt (natBltTrueLt h)]
  | _, .sort _, _ => rfl
  | _, .const _ _, _ => rfl
  | _, .ind _ _, _ => rfl
  | bound, .pi d' c, h =>
    have ⟨hd, hc⟩ := boolAndTrue h
    congr2 DTm.pi (shiftClosedEq d bound d' hd) (shiftClosedEq d (bound + 1) c hc)
  | bound, .lam d' b, h =>
    have ⟨hd, hb⟩ := boolAndTrue h
    congr2 DTm.lam (shiftClosedEq d bound d' hd) (shiftClosedEq d (bound + 1) b hb)
  | bound, .app f a, h =>
    have ⟨hf, ha⟩ := boolAndTrue h
    congr2 DTm.app (shiftClosedEq d bound f hf) (shiftClosedEq d bound a ha)
  | bound, .letBind t v b, h =>
    have ⟨h1, hb⟩ := boolAndTrue h
    have ⟨ht, hv⟩ := boolAndTrue h1
    congr3 DTm.letBind (shiftClosedEq d bound t ht) (shiftClosedEq d bound v hv)
      (shiftClosedEq d (bound + 1) b hb)
  | bound, .fix t b, h =>
    have ⟨ht, hb⟩ := boolAndTrue h
    congr2 DTm.fix (shiftClosedEq d bound t ht) (shiftClosedEq d (bound + 1) b hb)
  | _, .ctor _ _ _, _ => rfl
  | _, .recTm _ _, _ => rfl

theorem shiftClosedEqList (d : Nat) :
    ∀ (bound : Nat) (xs : List DTm), isClosedAtList bound xs = true → shiftList d bound xs = xs
  | _, [], _ => rfl
  | bound, x :: xs, h =>
    have ⟨hx, hxs⟩ := boolAndTrue h
    congr2 List.cons (shiftClosedEq d bound x hx) (shiftClosedEqList d bound xs hxs)

theorem substClosedEq (s : DTm) :
    ∀ (bound : Nat) (t : DTm), isClosedAt bound t = true → substAt bound s t = t
  | bound, .var k, h => by
    change (match natCmp k bound with | .lt => DTm.var k | .eq => s | .gt => DTm.var (k - 1)) = DTm.var k
    rw [natCmpOfLt (natBltTrueLt h)]
  | _, .sort _, _ => rfl
  | _, .const _ _, _ => rfl
  | _, .ind _ _, _ => rfl
  | bound, .pi d c, h =>
    have ⟨hd, hc⟩ := boolAndTrue h
    congr2 DTm.pi (substClosedEq s bound d hd) (substClosedEq (shift 1 0 s) (bound + 1) c hc)
  | bound, .lam d b, h =>
    have ⟨hd, hb⟩ := boolAndTrue h
    congr2 DTm.lam (substClosedEq s bound d hd) (substClosedEq (shift 1 0 s) (bound + 1) b hb)
  | bound, .app f a, h =>
    have ⟨hf, ha⟩ := boolAndTrue h
    congr2 DTm.app (substClosedEq s bound f hf) (substClosedEq s bound a ha)
  | bound, .letBind t v b, h =>
    have ⟨h1, hb⟩ := boolAndTrue h
    have ⟨ht, hv⟩ := boolAndTrue h1
    congr3 DTm.letBind (substClosedEq s bound t ht) (substClosedEq s bound v hv)
      (substClosedEq (shift 1 0 s) (bound + 1) b hb)
  | bound, .fix t b, h =>
    have ⟨ht, hb⟩ := boolAndTrue h
    congr2 DTm.fix (substClosedEq s bound t ht) (substClosedEq (shift 1 0 s) (bound + 1) b hb)
  | _, .ctor _ _ _, _ => rfl
  | _, .recTm _ _, _ => rfl

theorem substClosedEqList (s : DTm) :
    ∀ (bound : Nat) (xs : List DTm), isClosedAtList bound xs = true → substAtList bound s xs = xs
  | _, [], _ => rfl
  | bound, x :: xs, h =>
    have ⟨hx, hxs⟩ := boolAndTrue h
    congr2 List.cons (substClosedEq s bound x hx) (substClosedEqList s bound xs hxs)

theorem instUnivClosed (sub : Nat → XingLevel) :
    ∀ (bound : Nat) (t : DTm), isClosedAt bound t = true → isClosedAt bound (instUnivTm sub t) = true
  | _, .var _, h => h
  | _, .sort _, _ => rfl
  | _, .const _ _, _ => rfl
  | _, .ind _ _, _ => rfl
  | bound, .pi d c, h =>
    have ⟨hd, hc⟩ := boolAndTrue h
    boolAndIntro (instUnivClosed sub bound d hd) (instUnivClosed sub (bound + 1) c hc)
  | bound, .lam d b, h =>
    have ⟨hd, hb⟩ := boolAndTrue h
    boolAndIntro (instUnivClosed sub bound d hd) (instUnivClosed sub (bound + 1) b hb)
  | bound, .app f a, h =>
    have ⟨hf, ha⟩ := boolAndTrue h
    boolAndIntro (instUnivClosed sub bound f hf) (instUnivClosed sub bound a ha)
  | bound, .letBind t v b, h =>
    have ⟨h1, hb⟩ := boolAndTrue h
    have ⟨ht, hv⟩ := boolAndTrue h1
    boolAndIntro (boolAndIntro (instUnivClosed sub bound t ht) (instUnivClosed sub bound v hv))
      (instUnivClosed sub (bound + 1) b hb)
  | bound, .fix t b, h =>
    have ⟨ht, hb⟩ := boolAndTrue h
    boolAndIntro (instUnivClosed sub bound t ht) (instUnivClosed sub (bound + 1) b hb)
  | _, .ctor _ _ _, _ => rfl
  | _, .recTm _ _, _ => rfl

theorem instUnivClosedList (sub : Nat → XingLevel) :
    ∀ (bound : Nat) (xs : List DTm),
      isClosedAtList bound xs = true → isClosedAtList bound (instUnivList sub xs) = true
  | _, [], _ => rfl
  | bound, x :: xs, h =>
    have ⟨hx, hxs⟩ := boolAndTrue h
    boolAndIntro (instUnivClosed sub bound x hx) (instUnivClosedList sub bound xs hxs)

/-! ### Wall Monotonicity on `DTm` -/

private theorem wallJoinDistRight (a b s : WallMask) :
    wallLe (wallJoin (wallJoin a s) (wallJoin b s)) (wallJoin (wallJoin a b) s) :=
  wallJoinLub
    (wallJoinLub (wallLeTrans (wallLeJoinLeft a b) (wallLeJoinLeft _ s)) (wallLeJoinRight _ s))
    (wallJoinLub (wallLeTrans (wallLeJoinRight a b) (wallLeJoinLeft _ s)) (wallLeJoinRight _ s))

private theorem wallJoinDist3Right (a b c s : WallMask) :
    wallLe (wallJoin (wallJoin a s) (wallJoin (wallJoin b s) (wallJoin c s)))
           (wallJoin (wallJoin a (wallJoin b c)) s) :=
  wallJoinLub
    (wallJoinLub (wallLeTrans (wallLeJoinLeft a (wallJoin b c)) (wallLeJoinLeft _ s)) (wallLeJoinRight _ s))
    (wallJoinLub
      (wallJoinLub
        (wallLeTrans (wallLeTrans (wallLeJoinLeft b c) (wallLeJoinRight a _)) (wallLeJoinLeft _ s))
        (wallLeJoinRight _ s))
      (wallJoinLub
        (wallLeTrans (wallLeTrans (wallLeJoinRight b c) (wallLeJoinRight a _)) (wallLeJoinLeft _ s))
        (wallLeJoinRight _ s)))

private theorem wallJoinDistFixRight (a b s : WallMask) :
    wallLe (wallJoin WallMask.yunBit (wallJoin (wallJoin a s) (wallJoin b s)))
           (wallJoin (wallJoin WallMask.yunBit (wallJoin a b)) s) :=
  wallJoinLub
    (wallLeTrans (wallLeJoinLeft WallMask.yunBit (wallJoin a b)) (wallLeJoinLeft _ s))
    (wallJoinLub
      (wallJoinLub
        (wallLeTrans (wallLeTrans (wallLeJoinLeft a b) (wallLeJoinRight WallMask.yunBit _)) (wallLeJoinLeft _ s))
        (wallLeJoinRight _ s))
      (wallJoinLub
        (wallLeTrans (wallLeTrans (wallLeJoinRight a b) (wallLeJoinRight WallMask.yunBit _)) (wallLeJoinLeft _ s))
        (wallLeJoinRight _ s)))

theorem wallOfShift (sig : DSig) (d c : Nat) :
    ∀ t : DTm, wallOfTm sig (shift d c t) = wallOfTm sig t
  | .var k => by
    show wallOfTm sig (match natBle c k with | true => DTm.var (k + d) | false => DTm.var k) = WallMask.li
    cases natBle c k <;> rfl
  | .sort _ => rfl
  | .const _ _ => rfl
  | .ind _ _ => rfl
  | .pi dom cod => congr2 wallJoin (wallOfShift sig d c dom) (wallOfShift sig d (c + 1) cod)
  | .lam dom body => congr2 wallJoin (wallOfShift sig d c dom) (wallOfShift sig d (c + 1) body)
  | .app f a => congr2 wallJoin (wallOfShift sig d c f) (wallOfShift sig d c a)
  | .letBind t v b =>
    congr2 wallJoin (wallOfShift sig d c t)
      (congr2 wallJoin (wallOfShift sig d c v) (wallOfShift sig d (c + 1) b))
  | .fix t b =>
    congrArg (wallJoin WallMask.yunBit)
      (congr2 wallJoin (wallOfShift sig d c t) (wallOfShift sig d (c + 1) b))
  | .ctor _ _ _ => rfl
  | .recTm _ _ => rfl

theorem wallOfShiftList (sig : DSig) (d c : Nat) :
    ∀ xs : List DTm, wallOfList sig (shiftList d c xs) = wallOfList sig xs
  | [] => rfl
  | x :: xs => congr2 wallJoin (wallOfShift sig d c x) (wallOfShiftList sig d c xs)

theorem wallOfInstUniv (sig : DSig) (sub : Nat → XingLevel) :
    ∀ t : DTm, wallOfTm sig (instUnivTm sub t) = wallOfTm sig t
  | .var _ => rfl
  | .sort _ => rfl
  | .const _ _ => rfl
  | .ind _ _ => rfl
  | .pi d c => congr2 wallJoin (wallOfInstUniv sig sub d) (wallOfInstUniv sig sub c)
  | .lam d b => congr2 wallJoin (wallOfInstUniv sig sub d) (wallOfInstUniv sig sub b)
  | .app f a => congr2 wallJoin (wallOfInstUniv sig sub f) (wallOfInstUniv sig sub a)
  | .letBind t v b =>
    congr2 wallJoin (wallOfInstUniv sig sub t)
      (congr2 wallJoin (wallOfInstUniv sig sub v) (wallOfInstUniv sig sub b))
  | .fix t b =>
    congrArg (wallJoin WallMask.yunBit)
      (congr2 wallJoin (wallOfInstUniv sig sub t) (wallOfInstUniv sig sub b))
  | .ctor _ _ _ => rfl
  | .recTm _ _ => rfl

theorem wallOfSubstLe (sig : DSig) :
    ∀ (j : Nat) (s t : DTm),
      wallLe (wallOfTm sig (substAt j s t)) (wallJoin (wallOfTm sig t) (wallOfTm sig s))
  | j, s, .var k => by
    show wallLe (wallOfTm sig (match natCmp k j with | .lt => DTm.var k | .eq => s | .gt => DTm.var (k - 1)))
      (wallJoin WallMask.li (wallOfTm sig s))
    cases natCmp k j
    · exact wallLeLi _
    · exact wallLeJoinRight _ _
    · exact wallLeLi _
  | _, _, .sort _ => wallLeLi _
  | _, _, .const _ _ => wallLeJoinLeft _ _
  | _, _, .ind _ _ => wallLeLi _
  | j, s, .pi d c => by
    have hd := wallOfSubstLe sig j s d
    have hc := wallOfSubstLe sig (j + 1) (shift 1 0 s) c
    rw [wallOfShift sig 1 0 s] at hc
    exact wallLeTrans (wallJoinMono hd hc) (wallJoinDistRight _ _ _)
  | j, s, .lam d b => by
    have hd := wallOfSubstLe sig j s d
    have hb := wallOfSubstLe sig (j + 1) (shift 1 0 s) b
    rw [wallOfShift sig 1 0 s] at hb
    exact wallLeTrans (wallJoinMono hd hb) (wallJoinDistRight _ _ _)
  | j, s, .app f a =>
    wallLeTrans (wallJoinMono (wallOfSubstLe sig j s f) (wallOfSubstLe sig j s a))
      (wallJoinDistRight _ _ _)
  | j, s, .letBind t v b => by
    have ht := wallOfSubstLe sig j s t
    have hv := wallOfSubstLe sig j s v
    have hb := wallOfSubstLe sig (j + 1) (shift 1 0 s) b
    rw [wallOfShift sig 1 0 s] at hb
    exact wallLeTrans (wallJoinMono ht (wallJoinMono hv hb)) (wallJoinDist3Right _ _ _ _)
  | j, s, .fix t b => by
    have ht := wallOfSubstLe sig j s t
    have hb := wallOfSubstLe sig (j + 1) (shift 1 0 s) b
    rw [wallOfShift sig 1 0 s] at hb
    exact wallLeTrans (wallJoinMono (wallLeRefl _) (wallJoinMono ht hb)) (wallJoinDistFixRight _ _ _)
  | _, _, .ctor _ _ _ => wallLeLi _
  | _, _, .recTm _ _ => wallLeLi _

theorem wallOfTmSigMono {sig₁ sig₂ : DSig} (h : ∀ id, wallLe (sig₁.wallOf id) (sig₂.wallOf id)) :
    ∀ t : DTm, wallLe (wallOfTm sig₁ t) (wallOfTm sig₂ t)
  | .var _ => wallLeRefl _
  | .sort _ => wallLeRefl _
  | .const id _ => h id
  | .ind _ _ => wallLeRefl _
  | .pi d c => wallJoinMono (wallOfTmSigMono h d) (wallOfTmSigMono h c)
  | .lam d b => wallJoinMono (wallOfTmSigMono h d) (wallOfTmSigMono h b)
  | .app f a => wallJoinMono (wallOfTmSigMono h f) (wallOfTmSigMono h a)
  | .letBind t v b =>
    wallJoinMono (wallOfTmSigMono h t) (wallJoinMono (wallOfTmSigMono h v) (wallOfTmSigMono h b))
  | .fix t b =>
    wallJoinMono (wallLeRefl _) (wallJoinMono (wallOfTmSigMono h t) (wallOfTmSigMono h b))
  | .ctor _ _ _ => wallLeRefl _
  | .recTm _ _ => wallLeRefl _

theorem wallOfListAppend (sig : DSig) :
    ∀ xs ys : List DTm, wallOfList sig (xs ++ ys) = wallJoin (wallOfList sig xs) (wallOfList sig ys)
  | [], ys => (wallJoinLiLeft (wallOfList sig ys)).symm
  | x :: xs, ys =>
    (congrArg (wallJoin (wallOfTm sig x)) (wallOfListAppend sig xs ys)).trans
      (wallJoinAssoc _ _ _).symm

/-! ## 5. Telescope Synthesis (`daoli-wen-li/src/inductive.rs` Order: `params · motive · minors · indices · major`) -/

/-- Left-associated curried application `fn a₀ a₁ … a_{n-1}`. -/
def appList : DTm → List DTm → DTm
  | fn, [] => fn
  | fn, a :: as => appList (.app fn a) as

/-- Right-associated dependent product telescope `Π (d₀) (d₁) …, body`. -/
def mkPis : List DTm → DTm → DTm
  | [], body => body
  | d :: ds, body => .pi d (mkPis ds body)

/-- Right-associated lambda telescope `λ (d₀) (d₁) …, body`. -/
def mkLams : List DTm → DTm → DTm
  | [], body => body
  | d :: ds, body => .lam d (mkLams ds body)

/-- Variable spine `[var (offset + n - 1), …, var offset]` representing `n` binders sitting
    `offset` binders behind the current position. -/
def paramVars : Nat → Nat → List DTm
  | 0, _ => []
  | n + 1, offset => .var (offset + n) :: paramVars n offset

/-- Shift a dependent telescope `[T₀, T₁, …]` by `d` starting at cutoff `c`, incrementing
    the cutoff by `1` after each binder domain. -/
def shiftTel (d : Nat) : Nat → List DTm → List DTm
  | _, [] => []
  | c, t :: ts => shift d c t :: shiftTel d (c + 1) ts

/-- Substitute arguments `[a₀, …, a_{n-1}]` (living in the outer context) for the `n` binders
    sitting directly outside `c` inner binders (`a₀` replaces `var (c + n - 1)`, `a_{n-1}`
    replaces `var c`). -/
def substArgs (c : Nat) : List DTm → DTm → DTm
  | [], t => t
  | a :: as, t =>
    substArgs c as (substAt (c + as.length) (shift (c + as.length) 0 a) t)

/-- Substitute arguments `[a₀, …, a_{n-1}]` into a dependent telescope `[B₀, …, B_{K-1}]`
    sitting above those `n` binders. -/
def substArgsTel (c : Nat) (args : List DTm) : List DTm → List DTm
  | [] => []
  | t :: ts => substArgs c args t :: substArgsTel (c + 1) args ts

/-- Required number of universe arguments to `recTm tag lvls` (matching `ind_inst` in `inductive.rs`):
    `univParams + 1` (motive level followed by inductive levels) when `largeElim = true`,
    and `univParams` (inductive levels only, motive fixed at `Prop`) when `largeElim = false`. -/
def recLevelArity (d : IndDesc) : Nat :=
  match d.largeElim with
  | true => d.univParams + 1
  | false => d.univParams

/-- Extract the motive universe level from recursor level arguments. -/
def recMotiveLvl (d : IndDesc) (recLvls : List XingLevel) : XingLevel :=
  match d.largeElim with
  | true =>
    match recLvls with
    | ml :: _ => ml
    | [] => .zero
  | false => .zero

/-- Extract the inductive universe level arguments from recursor level arguments. -/
def recIndLvls (d : IndDesc) (recLvls : List XingLevel) : List XingLevel :=
  match d.largeElim with
  | true =>
    match recLvls with
    | _ :: ls => ls
    | [] => []
  | false => recLvls

/-- Count recursive fields in a constructor's field list. -/
def countRecFields : List DescField → Nat
  | [] => 0
  | .plain _ _ :: fs => countRecFields fs
  | .recField _ _ :: fs => countRecFields fs + 1

/-- Inductive family arity: `Π params, Π indices, Sort resultLvl`, instantiated at `lvls`. -/
def indArity (d : IndDesc) (lvls : List XingLevel) : DTm :=
  let sub := levelAt lvls
  mkPis (instUnivList sub (d.params.map Prod.fst) ++ instUnivList sub (d.indices.map Prod.fst))
    (.sort (instLevel sub d.resultLvl))

/-- Synthesized type of constructor field `j` (living in `[x_{j-1}, …, x₀, p_{P-1}, …, p₀]`).
    For `recField binders retIndices`, the kernel fills in `Ind tag lvls (paramVars P (j + K)) retIndices`. -/
def ctorFieldType (tag : Nat) (lvls : List XingLevel) (numParams fieldIdx : Nat) : DescField → DTm
  | .plain ty _ => instUnivTm (levelAt lvls) ty
  | .recField binders retIndices =>
    let sub := levelAt lvls
    let bTys := instUnivList sub (binders.map Prod.fst)
    let pArgs := paramVars numParams (fieldIdx + binders.length)
    let iArgs := instUnivList sub retIndices
    mkPis bTys (appList (.ind tag lvls) (pArgs ++ iArgs))

/-- Synthesize all field types of a constructor starting from field index `j`. -/
def ctorFieldTypes (tag : Nat) (lvls : List XingLevel) (numParams : Nat) :
    Nat → List DescField → List DTm
  | _, [] => []
  | j, f :: fs =>
    ctorFieldType tag lvls numParams j f :: ctorFieldTypes tag lvls numParams (j + 1) fs

/-- Synthesized full type of constructor `c` of inductive `d` at nominal tag `tag` and levels `lvls`:
    `Π params, Π fields, Ind tag lvls params retIndices`. -/
def ctorType (tag : Nat) (d : IndDesc) (c : CtorDesc) (lvls : List XingLevel) : DTm :=
  let sub := levelAt lvls
  let pTys := instUnivList sub (d.params.map Prod.fst)
  let fTys := ctorFieldTypes tag lvls d.params.length 0 c.fields
  let ret := appList (.ind tag lvls)
    (paramVars d.params.length c.fields.length ++ instUnivList sub c.retIndices)
  mkPis pTys (mkPis fTys ret)

/-- Synthesized motive type (living in `[p_{P-1}, …, p₀]`):
    `Π (i₀ : I₀) … (i_{M-1} : I_{M-1}), Ind tag lvls p₀ … p_{P-1} i₀ … i_{M-1} → Sort ml`. -/
def motiveType (tag : Nat) (d : IndDesc) (lvls : List XingLevel) (ml : XingLevel) : DTm :=
  let sub := levelAt lvls
  let P := d.params.length
  let M := d.indices.length
  let idxTys := instUnivList sub (d.indices.map Prod.fst)
  let majorDom := appList (.ind tag lvls) (paramVars P M ++ paramVars M 0)
  mkPis idxTys (.pi majorDom (.sort ml))

/-- Synthesize the type of an inductive hypothesis for a recursive field:
    `Π (b₀ : B₀) … (b_{K-1} : B_{K-1}), motive retIndices (fieldVal b₀ … b_{K-1})`.
    `motive` and `fieldVal` live in the outer context; `binderTys` is a telescope above that
    context; `retIndices` live under all `binderTys`. -/
def mkIhTerm (motive fieldVal : DTm) (binderTys retIndices : List DTm) : DTm :=
  let k := binderTys.length
  let m' := shift k 0 motive
  let fApp := appList (shift k 0 fieldVal) (paramVars k 0)
  mkPis binderTys (appList m' (retIndices ++ [fApp]))

/-- Synthesize the value of an inductive hypothesis for ι-reduction:
    `λ (b₀ : B₀) … (b_{K-1} : B_{K-1}), recPrefix retIndices (fieldVal b₀ … b_{K-1})`,
    where `recPrefix = appList (recTm tag recLvls) (params ++ [motive] ++ minors)`. -/
def mkIhValue (recPrefix fieldVal : DTm) (binderTys retIndices : List DTm) : DTm :=
  let k := binderTys.length
  let p' := shift k 0 recPrefix
  let fApp := appList (shift k 0 fieldVal) (paramVars k 0)
  mkLams binderTys (appList p' (retIndices ++ [fApp]))

/-- Synthesize the shifted field binder types of minor `ci` (living in `[m, p_{P-1}, …, p₀]`). -/
def minorFieldTypes (tag : Nat) (lvls : List XingLevel) (numParams : Nat) :
    Nat → List DescField → List DTm
  | _, [] => []
  | j, f :: fs =>
    shift 1 j (ctorFieldType tag lvls numParams j f) ::
      minorFieldTypes tag lvls numParams (j + 1) fs

/-- Synthesize the IH binder types of minor `ci` after all `numFields` fields have been bound
    (tracking field index `j` and number of earlier IHs `r`). -/
def minorIhTypes (lvls : List XingLevel) (numFields : Nat) :
    Nat → Nat → List DescField → List DTm
  | _, _, [] => []
  | j, r, .plain _ _ :: fs => minorIhTypes lvls numFields (j + 1) r fs
  | j, r, .recField binders retIndices :: fs =>
    let sub := levelAt lvls
    let k := binders.length
    let bTys := shiftTel (r + (numFields - j)) 0 (shiftTel 1 j (instUnivList sub (binders.map Prod.fst)))
    let rIdxs := shiftList (r + (numFields - j)) k (shiftList 1 (j + k) (instUnivList sub retIndices))
    let ihTy := mkIhTerm (.var (r + numFields)) (.var (r + (numFields - 1 - j))) bTys rIdxs
    ihTy :: minorIhTypes lvls numFields (j + 1) (r + 1) fs

/-- Synthesized minor premise type for constructor `ci` (`c : CtorDesc`) living in
    `[m, p_{P-1}, …, p₀]`:
    `Π fields, Π ihs, m retIndices (ctor tag ci lvls params fields)`. -/
def minorType (tag ci : Nat) (d : IndDesc) (c : CtorDesc) (lvls : List XingLevel) : DTm :=
  let sub := levelAt lvls
  let P := d.params.length
  let F := c.fields.length
  let R := countRecFields c.fields
  let fTys := minorFieldTypes tag lvls P 0 c.fields
  let ihTys := minorIhTypes lvls F 0 0 c.fields
  let retIdxs := shiftList R 0 (shiftList 1 F (instUnivList sub c.retIndices))
  let target := appList (.ctor tag ci lvls) (paramVars P (R + F + 1) ++ paramVars F R)
  let ret := appList (.var (R + F)) (retIdxs ++ [target])
  mkPis fTys (mkPis ihTys ret)

/-- Synthesize all minor premise types for `recType`, shifting minor `ci` by `ci` past earlier minors. -/
def minorTypes (tag : Nat) (d : IndDesc) (lvls : List XingLevel) :
    Nat → List CtorDesc → List DTm
  | _, [] => []
  | ci, c :: cs =>
    shift ci 0 (minorType tag ci d c lvls) :: minorTypes tag d lvls (ci + 1) cs

/-- Synthesized full recursor type matching `daoli-wen-li/src/inductive.rs` argument order
    `params · motive · minors · indices · major → motive indices major`. -/
def recType (tag : Nat) (d : IndDesc) (recLvls : List XingLevel) : DTm :=
  let lvls := recIndLvls d recLvls
  let ml := recMotiveLvl d recLvls
  let sub := levelAt lvls
  let P := d.params.length
  let C := d.ctors.length
  let M := d.indices.length
  let pTys := instUnivList sub (d.params.map Prod.fst)
  let mTy := motiveType tag d lvls ml
  let mins := minorTypes tag d lvls 0 d.ctors
  let idxTys := shiftTel (1 + C) 0 (instUnivList sub (d.indices.map Prod.fst))
  let majorDom := appList (.ind tag lvls) (paramVars P (M + C + 1) ++ paramVars M 0)
  let ret := appList (.var (1 + M + C)) (paramVars M 1 ++ [.var 0])
  mkPis pTys (.pi mTy (mkPis mins (mkPis idxTys (.pi majorDom ret))))

/-- Build the list of ι-reduction IH values for constructor fields `fs` given concrete
    `params`, `fields`, and `recPrefix = appList (recTm tag recLvls) (params ++ [motive] ++ minors)`. -/
def buildIhs (lvls : List XingLevel) (recPrefix : DTm) (params fields : List DTm) :
    Nat → List DescField → List DTm
  | _, [] => []
  | j, .plain _ _ :: fs => buildIhs lvls recPrefix params fields (j + 1) fs
  | j, .recField binders retIndices :: fs =>
    let sub := levelAt lvls
    let prefixArgs := params ++ listTake j fields
    let bTys := substArgsTel 0 prefixArgs (instUnivList sub (binders.map Prod.fst))
    let rIdxs := (instUnivList sub retIndices).map (substArgs binders.length prefixArgs)
    let ihVal := mkIhValue recPrefix (getTmOrSort0 fields j) bTys rIdxs
    ihVal :: buildIhs lvls recPrefix params fields (j + 1) fs

/-- Right-hand side of ι-reduction for
    `recTm tag recLvls params motive minors indices (ctor tag ci clvls params fields)`:
    `minor_ci fields ihs`. -/
def iotaRhs (tag ci : Nat) (d : IndDesc) (c : CtorDesc) (recLvls : List XingLevel)
    (params : List DTm) (motive : DTm) (minors fields : List DTm) : DTm :=
  let lvls := recIndLvls d recLvls
  let recPrefix := appList (.recTm tag recLvls) (params ++ [motive] ++ minors)
  let ihs := buildIhs lvls recPrefix params fields 0 c.fields
  appList (getTmOrSort0 minors ci) (fields ++ ihs)

/-! ### Algebraic & Universe-Instantiation Naturality Lemmas for Telescopes -/

theorem shiftAppList (d c : Nat) (fn : DTm) :
    ∀ xs : List DTm, shift d c (appList fn xs) = appList (shift d c fn) (shiftList d c xs)
  | [] => rfl
  | x :: xs => shiftAppList d c (.app fn x) xs

theorem substAppList (j : Nat) (s fn : DTm) :
    ∀ xs : List DTm, substAt j s (appList fn xs) = appList (substAt j s fn) (substAtList j s xs)
  | [] => rfl
  | x :: xs => substAppList j s (.app fn x) xs

theorem instUnivAppList (sub : Nat → XingLevel) (fn : DTm) :
    ∀ xs : List DTm, instUnivTm sub (appList fn xs) = appList (instUnivTm sub fn) (instUnivList sub xs)
  | [] => rfl
  | x :: xs => instUnivAppList sub (.app fn x) xs

theorem wallOfAppList (sig : DSig) (fn : DTm) :
    ∀ xs : List DTm, wallOfTm sig (appList fn xs) = wallJoin (wallOfTm sig fn) (wallOfList sig xs)
  | [] => (wallJoinLiRight (wallOfTm sig fn)).symm
  | x :: xs =>
    (wallOfAppList sig (.app fn x) xs).trans (wallJoinAssoc _ _ _)

theorem shiftMkPis (d : Nat) :
    ∀ (c : Nat) (ts : List DTm) (ret : DTm),
      shift d c (mkPis ts ret) = mkPis (shiftTel d c ts) (shift d (c + ts.length) ret)
  | _, [], _ => rfl
  | c, t :: ts, ret => by
    change DTm.pi (shift d c t) (shift d (c + 1) (mkPis ts ret)) =
      DTm.pi (shift d c t) (mkPis (shiftTel d (c + 1) ts) (shift d (c + (ts.length + 1)) ret))
    rw [shiftMkPis d (c + 1) ts ret]
    have hidx : (c + 1) + ts.length = c + (ts.length + 1) :=
      (Nat.add_assoc c 1 ts.length).trans (congrArg (Nat.add c) (Nat.add_comm 1 ts.length))
    rw [hidx]

theorem shiftMkLams (d : Nat) :
    ∀ (c : Nat) (ts : List DTm) (body : DTm),
      shift d c (mkLams ts body) = mkLams (shiftTel d c ts) (shift d (c + ts.length) body)
  | _, [], _ => rfl
  | c, t :: ts, body => by
    change DTm.lam (shift d c t) (shift d (c + 1) (mkLams ts body)) =
      DTm.lam (shift d c t) (mkLams (shiftTel d (c + 1) ts) (shift d (c + (ts.length + 1)) body))
    rw [shiftMkLams d (c + 1) ts body]
    have hidx : (c + 1) + ts.length = c + (ts.length + 1) :=
      (Nat.add_assoc c 1 ts.length).trans (congrArg (Nat.add c) (Nat.add_comm 1 ts.length))
    rw [hidx]

theorem instUnivMkPis (sub : Nat → XingLevel) :
    ∀ (ds : List DTm) (ret : DTm),
      instUnivTm sub (mkPis ds ret) = mkPis (instUnivList sub ds) (instUnivTm sub ret)
  | [], _ => rfl
  | _ :: ds, ret => congrArg (DTm.pi _) (instUnivMkPis sub ds ret)

theorem instUnivMkLams (sub : Nat → XingLevel) :
    ∀ (ds : List DTm) (body : DTm),
      instUnivTm sub (mkLams ds body) = mkLams (instUnivList sub ds) (instUnivTm sub body)
  | [], _ => rfl
  | _ :: ds, body => congrArg (DTm.lam _) (instUnivMkLams sub ds body)

theorem wallOfMkPis (sig : DSig) :
    ∀ (ds : List DTm) (ret : DTm),
      wallOfTm sig (mkPis ds ret) = wallJoin (wallOfList sig ds) (wallOfTm sig ret)
  | [], ret => (wallJoinLiLeft (wallOfTm sig ret)).symm
  | d :: ds, ret =>
    (congrArg (wallJoin (wallOfTm sig d)) (wallOfMkPis sig ds ret)).trans
      (wallJoinAssoc _ _ _).symm

theorem wallOfMkLams (sig : DSig) :
    ∀ (ds : List DTm) (body : DTm),
      wallOfTm sig (mkLams ds body) = wallJoin (wallOfList sig ds) (wallOfTm sig body)
  | [], body => (wallJoinLiLeft (wallOfTm sig body)).symm
  | d :: ds, body =>
    (congrArg (wallJoin (wallOfTm sig d)) (wallOfMkLams sig ds body)).trans
      (wallJoinAssoc _ _ _).symm

theorem paramVarsLen : ∀ (n offset : Nat), (paramVars n offset).length = n
  | 0, _ => rfl
  | n + 1, offset => congrArg Nat.succ (paramVarsLen n offset)

theorem instUnivParamVars (sub : Nat → XingLevel) :
    ∀ (n offset : Nat), instUnivList sub (paramVars n offset) = paramVars n offset
  | 0, _ => rfl
  | n + 1, offset => congrArg (List.cons (DTm.var (offset + n))) (instUnivParamVars sub n offset)

theorem instUnivShiftTel (sub : Nat → XingLevel) (d : Nat) :
    ∀ (c : Nat) (ts : List DTm),
      instUnivList sub (shiftTel d c ts) = shiftTel d c (instUnivList sub ts)
  | _, [] => rfl
  | c, t :: ts => congr2 List.cons (instUnivShift sub d c t) (instUnivShiftTel sub d (c + 1) ts)

theorem recMotiveLvlMap (sub : Nat → XingLevel) (d : IndDesc) (recLvls : List XingLevel) :
    recMotiveLvl d (recLvls.map (instLevel sub)) = instLevel sub (recMotiveLvl d recLvls) := by
  unfold recMotiveLvl
  cases d.largeElim with
  | false => rfl
  | true =>
    cases recLvls with
    | nil => rfl
    | cons ml ls => rfl

theorem recIndLvlsMap (sub : Nat → XingLevel) (d : IndDesc) (recLvls : List XingLevel) :
    recIndLvls d (recLvls.map (instLevel sub)) = (recIndLvls d recLvls).map (instLevel sub) := by
  unfold recIndLvls
  cases d.largeElim with
  | false => rfl
  | true =>
    cases recLvls with
    | nil => rfl
    | cons ml ls => rfl

private theorem instUnivTmPointwise {s₁ s₂ : Nat → XingLevel} (hEq : ∀ p, s₁ p = s₂ p) :
    ∀ t : DTm, instUnivTm s₁ t = instUnivTm s₂ t := by
  have hLvl : ∀ l : XingLevel, instLevel s₁ l = instLevel s₂ l := by
    intro l
    induction l with
    | zero => rfl
    | param p => exact hEq p
    | succ a ih => exact congrArg XingLevel.succ ih
    | max a b iha ihb => exact congr2 XingLevel.max iha ihb
    | imax a b iha ihb => exact congr2 XingLevel.imax iha ihb
  have hLs : ∀ ls : List XingLevel, ls.map (instLevel s₁) = ls.map (instLevel s₂) := by
    intro ls
    induction ls with
    | nil => rfl
    | cons l ls ih => exact congr2 List.cons (hLvl l) ih
  intro t
  induction t with
  | var _ => rfl
  | sort l => exact congrArg DTm.sort (hLvl l)
  | const id ls => exact congrArg (DTm.const id) (hLs ls)
  | ind tag ls => exact congrArg (DTm.ind tag) (hLs ls)
  | pi a b iha ihb => exact congr2 DTm.pi iha ihb
  | lam a b iha ihb => exact congr2 DTm.lam iha ihb
  | app f a ihf iha => exact congr2 DTm.app ihf iha
  | letBind ty v b iht ihv ihb => exact congr3 DTm.letBind iht ihv ihb
  | fix ty b iht ihb => exact congr2 DTm.fix iht ihb
  | ctor tag ci ls => exact congrArg (DTm.ctor tag ci) (hLs ls)
  | recTm tag ls => exact congrArg (DTm.recTm tag) (hLs ls)

private theorem instLevelPointwise {s₁ s₂ : Nat → XingLevel} (hEq : ∀ p, s₁ p = s₂ p) :
    ∀ l : XingLevel, instLevel s₁ l = instLevel s₂ l
  | .zero => rfl
  | .param p => hEq p
  | .succ a => congrArg XingLevel.succ (instLevelPointwise hEq a)
  | .max a b => congr2 XingLevel.max (instLevelPointwise hEq a) (instLevelPointwise hEq b)
  | .imax a b => congr2 XingLevel.imax (instLevelPointwise hEq a) (instLevelPointwise hEq b)

private theorem instUnivListPointwise {s₁ s₂ : Nat → XingLevel} (hEq : ∀ p, s₁ p = s₂ p) :
    ∀ xs : List DTm, instUnivList s₁ xs = instUnivList s₂ xs
  | [] => rfl
  | x :: xs => congr2 List.cons (instUnivTmPointwise hEq x) (instUnivListPointwise hEq xs)

private theorem instUnivTmLevelAt (sub : Nat → XingLevel) (lvls : List XingLevel) (t : DTm) :
    instUnivTm sub (instUnivTm (levelAt lvls) t) =
      instUnivTm (levelAt (lvls.map (instLevel sub))) t :=
  (instUnivComp (levelAt lvls) sub t).trans
    (instUnivTmPointwise (fun p => (levelAtMap sub lvls p).symm) t)

private theorem instUnivListLevelAt (sub : Nat → XingLevel) (lvls : List XingLevel) (xs : List DTm) :
    instUnivList sub (instUnivList (levelAt lvls) xs) =
      instUnivList (levelAt (lvls.map (instLevel sub))) xs :=
  (instUnivListComp (levelAt lvls) sub xs).trans
    (instUnivListPointwise (fun p => (levelAtMap sub lvls p).symm) xs)

private theorem instLevelLevelAt (sub : Nat → XingLevel) (lvls : List XingLevel) (l : XingLevel) :
    instLevel sub (instLevel (levelAt lvls) l) =
      instLevel (levelAt (lvls.map (instLevel sub))) l :=
  (instLevelComp (levelAt lvls) sub l).trans
    (instLevelPointwise (fun p => (levelAtMap sub lvls p).symm) l)

theorem instUnivIndArity (sub : Nat → XingLevel) (d : IndDesc) (lvls : List XingLevel) :
    instUnivTm sub (indArity d lvls) = indArity d (lvls.map (instLevel sub)) := by
  unfold indArity
  rw [instUnivMkPis, instUnivListAppend, instUnivListLevelAt, instUnivListLevelAt]
  exact congrArg (mkPis _) (congrArg DTm.sort (instLevelLevelAt sub lvls d.resultLvl))

theorem instUnivCtorFieldType (sub : Nat → XingLevel) (tag : Nat) (lvls : List XingLevel)
    (numParams fieldIdx : Nat) (f : DescField) :
    instUnivTm sub (ctorFieldType tag lvls numParams fieldIdx f) =
      ctorFieldType tag (lvls.map (instLevel sub)) numParams fieldIdx f := by
  cases f with
  | plain ty lvl =>
    unfold ctorFieldType
    exact instUnivTmLevelAt sub lvls ty
  | recField binders retIndices =>
    unfold ctorFieldType
    rw [instUnivMkPis, instUnivListLevelAt, instUnivAppList, instUnivListAppend,
        instUnivParamVars, instUnivListLevelAt]
    rfl

theorem instUnivCtorFieldTypes (sub : Nat → XingLevel) (tag : Nat) (lvls : List XingLevel)
    (numParams : Nat) :
    ∀ (j : Nat) (fs : List DescField),
      instUnivList sub (ctorFieldTypes tag lvls numParams j fs) =
        ctorFieldTypes tag (lvls.map (instLevel sub)) numParams j fs
  | _, [] => rfl
  | j, f :: fs =>
    congr2 List.cons (instUnivCtorFieldType sub tag lvls numParams j f)
      (instUnivCtorFieldTypes sub tag lvls numParams (j + 1) fs)

theorem instUnivCtorType (sub : Nat → XingLevel) (tag : Nat) (d : IndDesc) (c : CtorDesc)
    (lvls : List XingLevel) :
    instUnivTm sub (ctorType tag d c lvls) = ctorType tag d c (lvls.map (instLevel sub)) := by
  unfold ctorType
  rw [instUnivMkPis, instUnivListLevelAt, instUnivMkPis, instUnivCtorFieldTypes,
      instUnivAppList, instUnivListAppend, instUnivParamVars, instUnivListLevelAt]
  rfl

theorem instUnivMotiveType (sub : Nat → XingLevel) (tag : Nat) (d : IndDesc)
    (lvls : List XingLevel) (ml : XingLevel) :
    instUnivTm sub (motiveType tag d lvls ml) =
      motiveType tag d (lvls.map (instLevel sub)) (instLevel sub ml) := by
  unfold motiveType
  rw [instUnivMkPis, instUnivListLevelAt]
  change mkPis _ (DTm.pi (instUnivTm sub (appList (DTm.ind tag lvls) _)) (DTm.sort (instLevel sub ml))) = _
  rw [instUnivAppList, instUnivListAppend, instUnivParamVars, instUnivParamVars]
  rfl

theorem instUnivMkIhTerm (sub : Nat → XingLevel) (motive fieldVal : DTm)
    (binderTys retIndices : List DTm) :
    instUnivTm sub (mkIhTerm motive fieldVal binderTys retIndices) =
      mkIhTerm (instUnivTm sub motive) (instUnivTm sub fieldVal)
        (instUnivList sub binderTys) (instUnivList sub retIndices) := by
  unfold mkIhTerm
  rw [instUnivMkPis, instUnivAppList, instUnivShift, instUnivListAppend,
      instUnivListLen]
  change mkPis _ (appList _ (_ ++ [instUnivTm sub (appList (shift binderTys.length 0 fieldVal) (paramVars binderTys.length 0))])) = _
  rw [instUnivAppList, instUnivShift, instUnivParamVars]

theorem instUnivMkIhValue (sub : Nat → XingLevel) (recPrefix fieldVal : DTm)
    (binderTys retIndices : List DTm) :
    instUnivTm sub (mkIhValue recPrefix fieldVal binderTys retIndices) =
      mkIhValue (instUnivTm sub recPrefix) (instUnivTm sub fieldVal)
        (instUnivList sub binderTys) (instUnivList sub retIndices) := by
  unfold mkIhValue
  rw [instUnivMkLams, instUnivAppList, instUnivShift, instUnivListAppend,
      instUnivListLen]
  change mkLams _ (appList _ (_ ++ [instUnivTm sub (appList (shift binderTys.length 0 fieldVal) (paramVars binderTys.length 0))])) = _
  rw [instUnivAppList, instUnivShift, instUnivParamVars]

theorem instUnivMinorFieldTypes (sub : Nat → XingLevel) (tag : Nat) (lvls : List XingLevel)
    (numParams : Nat) :
    ∀ (j : Nat) (fs : List DescField),
      instUnivList sub (minorFieldTypes tag lvls numParams j fs) =
        minorFieldTypes tag (lvls.map (instLevel sub)) numParams j fs
  | _, [] => rfl
  | j, f :: fs => by
    unfold minorFieldTypes
    change instUnivTm sub (shift 1 j (ctorFieldType tag lvls numParams j f)) ::
        instUnivList sub (minorFieldTypes tag lvls numParams (j + 1) fs) = _
    rw [instUnivShift, instUnivCtorFieldType, instUnivMinorFieldTypes]

theorem instUnivMinorIhTypes (sub : Nat → XingLevel) (lvls : List XingLevel) (numFields : Nat) :
    ∀ (j r : Nat) (fs : List DescField),
      instUnivList sub (minorIhTypes lvls numFields j r fs) =
        minorIhTypes (lvls.map (instLevel sub)) numFields j r fs
  | _, _, [] => rfl
  | j, r, .plain _ _ :: fs => instUnivMinorIhTypes sub lvls numFields (j + 1) r fs
  | j, r, .recField binders retIndices :: fs => by
    unfold minorIhTypes
    change instUnivTm sub (mkIhTerm _ _ _ _) ::
        instUnivList sub (minorIhTypes lvls numFields (j + 1) (r + 1) fs) = _
    rw [instUnivMkIhTerm, instUnivShiftTel, instUnivShiftTel, instUnivListLevelAt,
        instUnivShiftList, instUnivShiftList, instUnivListLevelAt,
        instUnivMinorIhTypes]
    rfl

theorem instUnivMinorType (sub : Nat → XingLevel) (tag ci : Nat) (d : IndDesc) (c : CtorDesc)
    (lvls : List XingLevel) :
    instUnivTm sub (minorType tag ci d c lvls) =
      minorType tag ci d c (lvls.map (instLevel sub)) := by
  unfold minorType
  rw [instUnivMkPis, instUnivMinorFieldTypes, instUnivMkPis, instUnivMinorIhTypes,
      instUnivAppList, instUnivListAppend, instUnivShiftList, instUnivShiftList,
      instUnivListLevelAt]
  change mkPis _ (mkPis _ (appList _ (_ ++ [instUnivTm sub (appList (DTm.ctor tag ci lvls) _)]))) = _
  rw [instUnivAppList, instUnivListAppend, instUnivParamVars, instUnivParamVars]
  rfl

theorem instUnivMinorTypes (sub : Nat → XingLevel) (tag : Nat) (d : IndDesc)
    (lvls : List XingLevel) :
    ∀ (ci : Nat) (cs : List CtorDesc),
      instUnivList sub (minorTypes tag d lvls ci cs) =
        minorTypes tag d (lvls.map (instLevel sub)) ci cs
  | _, [] => rfl
  | ci, c :: cs => by
    unfold minorTypes
    change instUnivTm sub (shift ci 0 (minorType tag ci d c lvls)) ::
        instUnivList sub (minorTypes tag d lvls (ci + 1) cs) = _
    rw [instUnivShift, instUnivMinorType, instUnivMinorTypes]

theorem instUnivRecType (sub : Nat → XingLevel) (tag : Nat) (d : IndDesc)
    (recLvls : List XingLevel) :
    instUnivTm sub (recType tag d recLvls) = recType tag d (recLvls.map (instLevel sub)) := by
  unfold recType
  rw [recIndLvlsMap, recMotiveLvlMap]
  rw [instUnivMkPis, instUnivListLevelAt]
  change mkPis _ (DTm.pi (instUnivTm sub (motiveType tag d _ _))
    (instUnivTm sub (mkPis (minorTypes tag d _ 0 d.ctors)
      (mkPis (shiftTel (1 + d.ctors.length) 0 _)
        (DTm.pi (appList (DTm.ind tag _) _) (appList (DTm.var _) _)))))) = _
  rw [instUnivMotiveType, instUnivMkPis, instUnivMinorTypes, instUnivMkPis,
      instUnivShiftTel, instUnivListLevelAt]
  change mkPis _ (DTm.pi _ (mkPis _ (mkPis _
    (DTm.pi (instUnivTm sub (appList (DTm.ind tag _) _))
      (instUnivTm sub (appList (DTm.var _) _)))))) = _
  rw [instUnivAppList, instUnivListAppend, instUnivParamVars, instUnivParamVars,
      instUnivAppList, instUnivListAppend, instUnivParamVars]
  rfl

/-! ## 6. Well-Formedness Predicates (`CtorUnivOk`, `LargeElimOk`, `DescEnvWf`, `DescSigWf`) -/

/-- Universe level of a descriptive field under an inductive family living in `Sort resultLvl`.
    - `plain _ lvl`: `lvl`.
    - `recField binders _`: `imax w₀ (imax w₁ (… resultLvl))`. -/
def descFieldLvl (resultLvl : XingLevel) : DescField → XingLevel
  | .plain _ lvl => lvl
  | .recField binders _ => (binders.map Prod.snd).foldr .imax resultLvl

/-- Constructor field universe bound (`LiError::CtorUniverse` in `daoli-wen-li/src/inductive.rs`):
    unless `resultLvl` is always `Prop`, every field must live at a universe `≤ resultLvl`. -/
def CtorUnivOk (resultLvl : XingLevel) (fields : List DescField) : Prop :=
  levelIsAlwaysZero resultLvl ∨
    ∀ f, f ∈ fields → levelLeq (descFieldLvl resultLvl f) resultLvl

/-- Large elimination gate (`large` in `daoli-wen-li/src/inductive.rs`):
    `largeElim = true` is allowed only if the family is never a proposition, has zero
    constructors, or has exactly one constructor whose fields are all propositions. -/
def LargeElimOk (d : IndDesc) : Prop :=
  d.largeElim = true →
    levelNeverZero d.resultLvl ∨
    d.ctors = [] ∨
    ∃ c, d.ctors = [c] ∧
      ∀ f, f ∈ c.fields → levelIsAlwaysZero (descFieldLvl d.resultLvl f)

/-- All universe parameter indices in a `XingLevel` are strictly `< bound`. -/
def lvlParamsLt (bound : Nat) : XingLevel → Bool
  | .zero => true
  | .param p => natBlt p bound
  | .succ l => lvlParamsLt bound l
  | .max a b => lvlParamsLt bound a && lvlParamsLt bound b
  | .imax a b => lvlParamsLt bound a && lvlParamsLt bound b

def lvlListParamsLt (bound : Nat) : List XingLevel → Bool
  | [] => true
  | l :: ls => lvlParamsLt bound l && lvlListParamsLt bound ls

/-- All universe parameter indices appearing in a `DTm` are strictly `< bound`. -/
def tmUnivsLt (bound : Nat) : DTm → Bool
  | .var _ => true
  | .sort l => lvlParamsLt bound l
  | .const _ ls => lvlListParamsLt bound ls
  | .ind _ ls => lvlListParamsLt bound ls
  | .pi d c => tmUnivsLt bound d && tmUnivsLt bound c
  | .lam d b => tmUnivsLt bound d && tmUnivsLt bound b
  | .app f a => tmUnivsLt bound f && tmUnivsLt bound a
  | .letBind t v b => tmUnivsLt bound t && tmUnivsLt bound v && tmUnivsLt bound b
  | .fix t b => tmUnivsLt bound t && tmUnivsLt bound b
  | .ctor _ _ ls => lvlListParamsLt bound ls
  | .recTm _ ls => lvlListParamsLt bound ls

def tmListUnivsLt (bound : Nat) : List DTm → Bool
  | [] => true
  | t :: ts => tmUnivsLt bound t && tmListUnivsLt bound ts

/-- Every inductive tag (`ind`/`ctor`/`recTm`) occurring syntactically in `t` is strictly `< bound`.
    Used for tag stratification: an inductive at `tag` may only mention strictly earlier tags. -/
def tmIndsLt (bound : Nat) : DTm → Bool
  | .var _ => true
  | .sort _ => true
  | .const _ _ => true
  | .ind t _ => natBlt t bound
  | .pi d c => tmIndsLt bound d && tmIndsLt bound c
  | .lam d b => tmIndsLt bound d && tmIndsLt bound b
  | .app f a => tmIndsLt bound f && tmIndsLt bound a
  | .letBind t v b => tmIndsLt bound t && tmIndsLt bound v && tmIndsLt bound b
  | .fix t b => tmIndsLt bound t && tmIndsLt bound b
  | .ctor t _ _ => natBlt t bound
  | .recTm t _ => natBlt t bound

def tmListIndsLt (bound : Nat) : List DTm → Bool
  | [] => true
  | t :: ts => tmIndsLt bound t && tmListIndsLt bound ts

/-- Syntactic occurrence of constant `cid` in a `DTm`. -/
def tmMentionsConst (cid : Nat) : DTm → Bool
  | .var _ => false
  | .sort _ => false
  | .const id _ => natEqBool cid id
  | .ind _ _ => false
  | .pi d c => tmMentionsConst cid d || tmMentionsConst cid c
  | .lam d b => tmMentionsConst cid d || tmMentionsConst cid b
  | .app f a => tmMentionsConst cid f || tmMentionsConst cid a
  | .letBind t v b => tmMentionsConst cid t || tmMentionsConst cid v || tmMentionsConst cid b
  | .fix t b => tmMentionsConst cid t || tmMentionsConst cid b
  | .ctor _ _ _ => false
  | .recTm _ _ => false

def tmListMentionsConst (cid : Nat) : List DTm → Bool
  | [] => false
  | t :: ts => tmMentionsConst cid t || tmListMentionsConst cid ts

def telMentionsConst (cid : Nat) : List (DTm × XingLevel) → Bool
  | [] => false
  | (ty, _) :: rest => tmMentionsConst cid ty || telMentionsConst cid rest

def descFieldMentionsConst (cid : Nat) : DescField → Bool
  | .plain ty _ => tmMentionsConst cid ty
  | .recField binders retIndices =>
    telMentionsConst cid binders || tmListMentionsConst cid retIndices

def descFieldsMentionsConst (cid : Nat) : List DescField → Bool
  | [] => false
  | f :: fs => descFieldMentionsConst cid f || descFieldsMentionsConst cid fs

def ctorDescMentionsConst (cid : Nat) (c : CtorDesc) : Bool :=
  descFieldsMentionsConst cid c.fields || tmListMentionsConst cid c.retIndices

def ctorsDescMentionsConst (cid : Nat) : List CtorDesc → Bool
  | [] => false
  | c :: cs => ctorDescMentionsConst cid c || ctorsDescMentionsConst cid cs

def indDescMentionsConst (cid : Nat) (d : IndDesc) : Bool :=
  telMentionsConst cid d.params ||
  telMentionsConst cid d.indices ||
  ctorsDescMentionsConst cid d.ctors

/-- Syntactic scoping, tag-stratification, and universe-parameter check for a telescope. -/
def telWfBool (tag univBound : Nat) : Nat → List (DTm × XingLevel) → Bool
  | _, [] => true
  | depth, (ty, lvl) :: rest =>
    isClosedAt depth ty &&
    tmIndsLt tag ty &&
    tmUnivsLt univBound ty &&
    lvlParamsLt univBound lvl &&
    telWfBool tag univBound (depth + 1) rest

/-- Syntactic scoping, index-arity, tag-stratification, and universe check for a field. -/
def descFieldWfBool (tag univBound numIndices depth : Nat) : DescField → Bool
  | .plain ty lvl =>
    isClosedAt depth ty &&
    tmIndsLt tag ty &&
    tmUnivsLt univBound ty &&
    lvlParamsLt univBound lvl
  | .recField binders retIndices =>
    telWfBool tag univBound depth binders &&
    natEqBool retIndices.length numIndices &&
    isClosedAtList (depth + binders.length) retIndices &&
    tmListIndsLt tag retIndices &&
    tmListUnivsLt univBound retIndices

def descFieldsWfBool (tag univBound numIndices : Nat) : Nat → List DescField → Bool
  | _, [] => true
  | depth, f :: fs =>
    descFieldWfBool tag univBound numIndices depth f &&
    descFieldsWfBool tag univBound numIndices (depth + 1) fs

/-- Syntactic scoping, index-arity, tag-stratification, and universe check for a constructor. -/
def ctorDescWfBool (tag univBound numParams numIndices : Nat) (c : CtorDesc) : Bool :=
  descFieldsWfBool tag univBound numIndices numParams c.fields &&
  natEqBool c.retIndices.length numIndices &&
  isClosedAtList (numParams + c.fields.length) c.retIndices &&
  tmListIndsLt tag c.retIndices &&
  tmListUnivsLt univBound c.retIndices

def ctorsDescWfBool (tag univBound numParams numIndices : Nat) : List CtorDesc → Bool
  | [] => true
  | c :: cs =>
    ctorDescWfBool tag univBound numParams numIndices c &&
    ctorsDescWfBool tag univBound numParams numIndices cs

/-- Complete syntactic well-formedness and declared-level guards for a descriptive inductive
    declaration at nominal tag `tag` (actual field-type sort checking against declared field levels
    is enforced separately by `DescEnvTypesWf.fieldsTyped` in `XingDescTyping`):
    - dependent parameter and index telescopes are well-scoped, tag-stratified (`< tag`), and
      universe-parameter bounded;
    - every constructor's fields and return indices match `params.length` / `indices.length`,
      respect binder depth, mention only tags `< tag`, and stay within `univParams`;
    - every constructor satisfies syntactic `CtorUnivOk`;
    - the family satisfies `LargeElimOk`. -/
structure IndDescWf (tag : Nat) (d : IndDesc) : Prop where
  paramsWf : telWfBool tag d.univParams 0 d.params = true
  indicesWf : telWfBool tag d.univParams d.params.length d.indices = true
  resultLvlWf : lvlParamsLt d.univParams d.resultLvl = true
  ctorsWf : ctorsDescWfBool tag d.univParams d.params.length d.indices.length d.ctors = true
  ctorUnivOk : ∀ c, c ∈ d.ctors → CtorUnivOk d.resultLvl c.fields
  largeElimOk : LargeElimOk d

/-- Well-formed descriptive inductive environment. -/
def DescEnvWf (env : DescIndEnv) : Prop :=
  ∀ tag d, env tag = some d → IndDescWf tag d

/-- Pure-wall check on a descriptive inductive declaration (all embedded terms have `WallMask.li`). -/
def telWallLi (sig : DSig) : List (DTm × XingLevel) → Prop
  | [] => True
  | (ty, _) :: rest => wallOfTm sig ty = WallMask.li ∧ telWallLi sig rest

def descFieldWallLi (sig : DSig) : DescField → Prop
  | .plain ty _ => wallOfTm sig ty = WallMask.li
  | .recField binders retIndices => telWallLi sig binders ∧ wallOfList sig retIndices = WallMask.li

def IndDescWallLi (sig : DSig) (d : IndDesc) : Prop :=
  telWallLi sig d.params ∧
  telWallLi sig d.indices ∧
  ∀ c, c ∈ d.ctors →
    (∀ f, f ∈ c.fields → descFieldWallLi sig f) ∧ wallOfList sig c.retIndices = WallMask.li

def DescEnvWallLi (env : DescIndEnv) (sig : DSig) : Prop :=
  ∀ tag d, env tag = some d → IndDescWallLi sig d

/-- Transitive reference relation through defined constant bodies (`sig.defOf`). -/
inductive DescConstReaches (sig : DSig) : Nat → Nat → Prop where
  | base {src dst : Nat} {d : DTm} :
      sig.defOf src = some d →
      tmMentionsConst dst d = true →
      DescConstReaches sig src dst
  | step {src mid dst : Nat} {d : DTm} :
      DescConstReaches sig src mid →
      sig.defOf mid = some d →
      tmMentionsConst dst d = true →
      DescConstReaches sig src dst

/-- Transitive reference relation through transparent (unfoldable) constant bodies (`sig.unfoldOf`). -/
inductive DescConstUnfoldReaches (sig : DSig) : Nat → Nat → Prop where
  | base {src dst : Nat} {d : DTm} :
      sig.unfoldOf src = some d →
      tmMentionsConst dst d = true →
      DescConstUnfoldReaches sig src dst
  | step {src mid dst : Nat} {d : DTm} :
      DescConstUnfoldReaches sig src mid →
      sig.unfoldOf mid = some d →
      tmMentionsConst dst d = true →
      DescConstUnfoldReaches sig src dst

/-- Defined constants form no self-referential or mutual cycles. -/
def DescSigDefAcyclic (sig : DSig) : Prop :=
  ∀ id, ¬ DescConstReaches sig id id

/-- Constants are declared in strict rank order: every constant occurring in `sig.tyOf id` or
    `sig.defOf id` (including checked hidden bodies) has strictly smaller rank than `id`. -/
def DescSigDeclOrdered (sig : DSig) : Prop :=
  ∃ rank : Nat → Nat, ∀ id t, (sig.tyOf id = some t ∨ sig.defOf id = some t) →
    ∀ c, tmMentionsConst c t = true → rank c < rank id

theorem DescSigDeclOrdered.acyclic {sig : DSig} (h : DescSigDeclOrdered sig) :
    DescSigDefAcyclic sig := by
  have ⟨rank, hr⟩ := h
  have down : ∀ {a b : Nat}, DescConstReaches sig a b → rank b < rank a := by
    intro a b hab
    induction hab with
    | base hd hm => exact hr _ _ (.inr hd) _ hm
    | step _ hd hm ih => exact Nat.lt_trans (hr _ _ (.inr hd) _ hm) ih
  exact fun id hid => Nat.lt_irrefl _ (down hid)

/-- Every transparent constant reachable by δ-unfolding from any declaration inside inductive `tag`
    exposes only inductive tags strictly `< tag`. Hidden constants never unfold in conversion. -/
def DescIndFieldsConstSafe (env : DescIndEnv) (sig : DSig) : Prop :=
  ∀ tag d, env tag = some d →
    ∀ cid, indDescMentionsConst cid d = true →
      (∀ body, sig.unfoldOf cid = some body → tmIndsLt tag body = true) ∧
      (∀ cid' body', DescConstUnfoldReaches sig cid cid' →
        sig.unfoldOf cid' = some body' → tmIndsLt tag body' = true)

/-- Well-formed global signature `DSig`:
    - types and bodies are closed and respect declared universe parameter arity;
    - bodies are bounded by the constant's wall mask;
    - declarations are strictly rank-ordered (`DescSigDeclOrdered`);
    - `noAxiomLi`: no constant without a checked body (`defOf = none`) is permitted under
      `WallMask.li` — whereas checked hidden constants (`defOf = some body`, `isHidden = true`)
      ARE permitted under `WallMask.li` (matching `daoli-wen-li`'s `Body::Hidden` vs `Body::Posited`);
    - transparent constants referenced from inductive declarations preserve tag stratification. -/
structure DescSigWf (env : DescIndEnv) (sig : DSig) : Prop where
  closedTy : ∀ id ty, sig.tyOf id = some ty → isClosedAt 0 ty = true
  closedDef : ∀ id body, sig.defOf id = some body → isClosedAt 0 body = true
  univTy : ∀ id ty, sig.tyOf id = some ty → tmUnivsLt (sig.arity id) ty = true
  univDef : ∀ id body, sig.defOf id = some body → tmUnivsLt (sig.arity id) body = true
  wallBound : ∀ id body, sig.defOf id = some body → wallLe (wallOfTm sig body) (sig.wallOf id)
  declOrdered : DescSigDeclOrdered sig
  noAxiomLi : ∀ id ty, sig.tyOf id = some ty → sig.defOf id = none → sig.wallOf id ≠ WallMask.li
  fieldsConstSafe : DescIndFieldsConstSafe env sig

/-- Witness: a checked hidden constant (`defOf = some _`, `isHidden = true`, `unfoldOf = none`)
    is permitted under `WallMask.li` by `DescSigWf`. -/
def hiddenLiSig : DSig where
  arity := fun _ => 0
  tyOf := fun id => match id with | 0 => some (.pi (.sort .zero) (.sort .zero)) | _ => none
  defOf := fun id => match id with | 0 => some (.lam (.sort .zero) (.var 0)) | _ => none
  isHidden := fun id => match id with | 0 => true | _ => false
  wallOf := fun _ => WallMask.li

theorem hiddenLiSigNeverUnfolds : hiddenLiSig.unfoldOf 0 = none := rfl

theorem hiddenConstAllowedUnderLi : DescSigWf (fun _ => none) hiddenLiSig where
  closedTy := fun id ty h => by
    cases id with
    | zero => cases h; rfl
    | succ _ => cases h
  closedDef := fun id body h => by
    cases id with
    | zero => cases h; rfl
    | succ _ => cases h
  univTy := fun id ty h => by
    cases id with
    | zero => cases h; rfl
    | succ _ => cases h
  univDef := fun id body h => by
    cases id with
    | zero => cases h; rfl
    | succ _ => cases h
  wallBound := fun id body h => by
    cases id with
    | zero => cases h; exact wallLeRefl WallMask.li
    | succ _ => cases h
  declOrdered := ⟨fun n => n, fun id t ht c hm => by
    cases id with
    | zero =>
      cases ht with
      | inl h => cases h; exact Bool.noConfusion hm
      | inr h => cases h; exact Bool.noConfusion hm
    | succ _ =>
      cases ht with
      | inl h => cases h
      | inr h => cases h⟩
  noAxiomLi := fun id ty hty hdef => by
    cases id with
    | zero => cases hdef
    | succ _ => cases hty
  fieldsConstSafe := fun _ _ h => by cases h

/-- Witness: a posited/axiom constant (`defOf = none`) under `WallMask.li` is refused by `DescSigWf`. -/
def positedLiSig : DSig where
  arity := fun _ => 0
  tyOf := fun id => match id with | 0 => some (.sort .zero) | _ => none
  defOf := fun _ => none
  isHidden := fun _ => false
  wallOf := fun _ => WallMask.li

theorem positedConstRefusedUnderLi : ¬ DescSigWf (fun _ => none) positedLiSig :=
  fun h => h.noAxiomLi 0 (.sort .zero) rfl rfl rfl

/-! ## 7. Unrepresentability Theorems: Strict Positivity & Literal Parameter Uniformity by Format -/

/-- Raw constructor term syntax where authors may write `selfInd` directly (modelling the
    pre-descriptive `Xing::SelfInd` representation in `daoli-wen-li/src/inductive.rs`). -/
inductive RawTm where
  | selfInd
  | var (idx : Nat)
  | sort (lvl : XingLevel)
  | const (id : Nat) (lvls : List XingLevel)
  | ind (tag : Nat) (lvls : List XingLevel)
  | pi (dom cod : RawTm)
  | lam (dom body : RawTm)
  | app (fn arg : RawTm)
  | letBind (ty val body : RawTm)
  | fix (ty body : RawTm)
  | ctor (tag ctorIdx : Nat) (lvls : List XingLevel)
  | recTm (tag : Nat) (lvls : List XingLevel)

/-- Canonical embedding of `DTm` into `RawTm` (never emits `selfInd`). -/
def DTm.toRaw : DTm → RawTm
  | .var k => .var k
  | .sort l => .sort l
  | .const id ls => .const id ls
  | .ind tag ls => .ind tag ls
  | .pi d c => .pi d.toRaw c.toRaw
  | .lam d b => .lam d.toRaw b.toRaw
  | .app f a => .app f.toRaw a.toRaw
  | .letBind t v b => .letBind t.toRaw v.toRaw b.toRaw
  | .fix t b => .fix t.toRaw b.toRaw
  | .ctor tag ci ls => .ctor tag ci ls
  | .recTm tag ls => .recTm tag ls

def rawAppList : RawTm → List RawTm → RawTm
  | fn, [] => fn
  | fn, a :: as => rawAppList (.app fn a) as

def rawMkPis : List RawTm → RawTm → RawTm
  | [], body => body
  | d :: ds, body => .pi d (rawMkPis ds body)

/-- Literal parameter variable spine in `RawTm`: `[var (offset + n - 1), …, var offset]`. -/
def rawParamVars : Nat → Nat → List RawTm
  | 0, _ => []
  | n + 1, offset => .var (offset + n) :: rawParamVars n offset

/-- Does `selfInd` occur anywhere syntactically in a `RawTm`? (Matches `mentions_self`.) -/
def rawMentionsSelf : RawTm → Bool
  | .selfInd => true
  | .var _ => false
  | .sort _ => false
  | .const _ _ => false
  | .ind _ _ => false
  | .pi d c => rawMentionsSelf d || rawMentionsSelf c
  | .lam d b => rawMentionsSelf d || rawMentionsSelf b
  | .app f a => rawMentionsSelf f || rawMentionsSelf a
  | .letBind t v b => rawMentionsSelf t || rawMentionsSelf v || rawMentionsSelf b
  | .fix t b => rawMentionsSelf t || rawMentionsSelf b
  | .ctor _ _ _ => false
  | .recTm _ _ => false

def rawListNoSelf : List RawTm → Bool
  | [] => true
  | t :: ts => (!rawMentionsSelf t) && rawListNoSelf ts

theorem toRawNoSelf : ∀ t : DTm, rawMentionsSelf t.toRaw = false
  | .var _ => rfl
  | .sort _ => rfl
  | .const _ _ => rfl
  | .ind _ _ => rfl
  | .pi d c => boolOrFalseIntro (toRawNoSelf d) (toRawNoSelf c)
  | .lam d b => boolOrFalseIntro (toRawNoSelf d) (toRawNoSelf b)
  | .app f a => boolOrFalseIntro (toRawNoSelf f) (toRawNoSelf a)
  | .letBind t v b => boolOrFalseIntro (boolOrFalseIntro (toRawNoSelf t) (toRawNoSelf v)) (toRawNoSelf b)
  | .fix t b => boolOrFalseIntro (toRawNoSelf t) (toRawNoSelf b)
  | .ctor _ _ _ => rfl
  | .recTm _ _ => rfl

theorem toRawListNoSelf : ∀ xs : List DTm, rawListNoSelf (xs.map DTm.toRaw) = true
  | [] => rfl
  | x :: xs => by
    change ((!rawMentionsSelf x.toRaw) && rawListNoSelf (xs.map DTm.toRaw)) = true
    rw [toRawNoSelf x]
    exact toRawListNoSelf xs

theorem rawParamVarsNoSelf : ∀ (n offset : Nat), rawListNoSelf (rawParamVars n offset) = true
  | 0, _ => rfl
  | n + 1, offset => rawParamVarsNoSelf n offset

theorem rawListNoSelfAppend :
    ∀ {xs ys : List RawTm},
      rawListNoSelf xs = true → rawListNoSelf ys = true → rawListNoSelf (xs ++ ys) = true
  | [], _, _, hy => hy
  | _ :: _, _, hx, hy =>
    have ⟨hx0, hxs⟩ := boolAndTrue hx
    boolAndIntro hx0 (rawListNoSelfAppend hxs hy)

/-- Expand a `DescField` into the raw `SelfInd`-bearing field type a user would have written. -/
def expandDescField (numParams fieldIdx : Nat) : DescField → RawTm
  | .plain ty _ => ty.toRaw
  | .recField binders retIndices =>
    rawMkPis ((binders.map Prod.fst).map DTm.toRaw)
      (rawAppList .selfInd
        (rawParamVars numParams (fieldIdx + binders.length) ++ retIndices.map DTm.toRaw))

def expandDescFields (numParams : Nat) : Nat → List DescField → List RawTm
  | _, [] => []
  | j, f :: fs => expandDescField numParams j f :: expandDescFields numParams (j + 1) fs

/-- Expand a constructor descriptor `c` of `d : IndDesc` into a full raw constructor telescope
    `Π params, Π fields, selfInd params retIndices`. -/
def expandCtorDesc (d : IndDesc) (c : CtorDesc) : RawTm :=
  rawMkPis ((d.params.map Prod.fst).map DTm.toRaw)
    (rawMkPis (expandDescFields d.params.length 0 c.fields)
      (rawAppList .selfInd
        (rawParamVars d.params.length c.fields.length ++ c.retIndices.map DTm.toRaw)))

/-- Instantiate `selfInd ↦ ind tag lvls` and universe levels `lvls` in a `RawTm`. -/
def instantiateSelf (tag : Nat) (lvls : List XingLevel) : RawTm → DTm
  | .selfInd => .ind tag lvls
  | .var k => .var k
  | .sort l => .sort (instLevel (levelAt lvls) l)
  | .const id ls => .const id (ls.map (instLevel (levelAt lvls)))
  | .ind t ls => .ind t (ls.map (instLevel (levelAt lvls)))
  | .pi d c => .pi (instantiateSelf tag lvls d) (instantiateSelf tag lvls c)
  | .lam d b => .lam (instantiateSelf tag lvls d) (instantiateSelf tag lvls b)
  | .app f a => .app (instantiateSelf tag lvls f) (instantiateSelf tag lvls a)
  | .letBind t v b =>
    .letBind (instantiateSelf tag lvls t) (instantiateSelf tag lvls v) (instantiateSelf tag lvls b)
  | .fix t b => .fix (instantiateSelf tag lvls t) (instantiateSelf tag lvls b)
  | .ctor t ci ls => .ctor t ci (ls.map (instLevel (levelAt lvls)))
  | .recTm t ls => .recTm t (ls.map (instLevel (levelAt lvls)))

private theorem instantiateSelfToRaw (tag : Nat) (lvls : List XingLevel) :
    ∀ t : DTm, instantiateSelf tag lvls t.toRaw = instUnivTm (levelAt lvls) t
  | .var _ => rfl
  | .sort _ => rfl
  | .const _ _ => rfl
  | .ind _ _ => rfl
  | .pi d c => congr2 DTm.pi (instantiateSelfToRaw tag lvls d) (instantiateSelfToRaw tag lvls c)
  | .lam d b => congr2 DTm.lam (instantiateSelfToRaw tag lvls d) (instantiateSelfToRaw tag lvls b)
  | .app f a => congr2 DTm.app (instantiateSelfToRaw tag lvls f) (instantiateSelfToRaw tag lvls a)
  | .letBind t v b =>
    congr3 DTm.letBind (instantiateSelfToRaw tag lvls t) (instantiateSelfToRaw tag lvls v)
      (instantiateSelfToRaw tag lvls b)
  | .fix t b => congr2 DTm.fix (instantiateSelfToRaw tag lvls t) (instantiateSelfToRaw tag lvls b)
  | .ctor _ _ _ => rfl
  | .recTm _ _ => rfl

private theorem instantiateSelfToRawList (tag : Nat) (lvls : List XingLevel) :
    ∀ xs : List DTm,
      (xs.map DTm.toRaw).map (instantiateSelf tag lvls) = instUnivList (levelAt lvls) xs
  | [] => rfl
  | x :: xs => congr2 List.cons (instantiateSelfToRaw tag lvls x) (instantiateSelfToRawList tag lvls xs)

private theorem instantiateSelfRawParamVars (tag : Nat) (lvls : List XingLevel) :
    ∀ (n offset : Nat),
      (rawParamVars n offset).map (instantiateSelf tag lvls) = paramVars n offset
  | 0, _ => rfl
  | n + 1, offset =>
    congrArg (List.cons (DTm.var (offset + n))) (instantiateSelfRawParamVars tag lvls n offset)

private theorem instantiateSelfRawAppList (tag : Nat) (lvls : List XingLevel) (fn : RawTm) :
    ∀ xs : List RawTm,
      instantiateSelf tag lvls (rawAppList fn xs) =
        appList (instantiateSelf tag lvls fn) (xs.map (instantiateSelf tag lvls))
  | [] => rfl
  | x :: xs => instantiateSelfRawAppList tag lvls (.app fn x) xs

private theorem instantiateSelfRawMkPis (tag : Nat) (lvls : List XingLevel) :
    ∀ (ds : List RawTm) (ret : RawTm),
      instantiateSelf tag lvls (rawMkPis ds ret) =
        mkPis (ds.map (instantiateSelf tag lvls)) (instantiateSelf tag lvls ret)
  | [], _ => rfl
  | d :: ds, ret => congrArg (DTm.pi (instantiateSelf tag lvls d)) (instantiateSelfRawMkPis tag lvls ds ret)

private theorem instantiateSelfExpandField (tag : Nat) (lvls : List XingLevel)
    (numParams fieldIdx : Nat) (f : DescField) :
    instantiateSelf tag lvls (expandDescField numParams fieldIdx f) =
      ctorFieldType tag lvls numParams fieldIdx f := by
  cases f with
  | plain ty lvl => exact instantiateSelfToRaw tag lvls ty
  | recField binders retIndices =>
    unfold expandDescField ctorFieldType
    rw [instantiateSelfRawMkPis, instantiateSelfToRawList, instantiateSelfRawAppList,
        listMapAppend, instantiateSelfRawParamVars, instantiateSelfToRawList]
    rfl

private theorem instantiateSelfExpandFields (tag : Nat) (lvls : List XingLevel) (numParams : Nat) :
    ∀ (j : Nat) (fs : List DescField),
      (expandDescFields numParams j fs).map (instantiateSelf tag lvls) =
        ctorFieldTypes tag lvls numParams j fs
  | _, [] => rfl
  | j, f :: fs =>
    congr2 List.cons (instantiateSelfExpandField tag lvls numParams j f)
      (instantiateSelfExpandFields tag lvls numParams (j + 1) fs)

/-- Exact semantic agreement: instantiating `selfInd` in the raw expansion of `CtorDesc` yields
    the synthesized `ctorType` verbatim. -/
theorem instantiateSelfExpandCtorEqCtorType (tag : Nat) (d : IndDesc) (c : CtorDesc)
    (lvls : List XingLevel) :
    instantiateSelf tag lvls (expandCtorDesc d c) = ctorType tag d c lvls := by
  unfold expandCtorDesc ctorType
  rw [instantiateSelfRawMkPis, instantiateSelfToRawList, instantiateSelfRawMkPis,
      instantiateSelfExpandFields, instantiateSelfRawAppList, listMapAppend,
      instantiateSelfRawParamVars, instantiateSelfToRawList]
  rfl

/-- Exact literal-parameter condition matching `literal_params` in `daoli-wen-li/src/inductive.rs`:
    at binder depth `depth` (with the `numParams` parameter variables bound at outer depths
    `0 .. numParams - 1`), argument `i < numParams` must literally be `RawTm.var (depth - 1 - i)`. -/
def RawLiteralParams (numParams depth : Nat) (pArgs : List RawTm) : Prop :=
  numParams ≤ depth ∧
  pArgs.length = numParams ∧
  ∀ i, i < numParams → listGetOpt pArgs i = some (.var (depth - 1 - i))

/-- Syntactic strict positivity on a raw constructor field type (no reduction). -/
inductive RawFieldStrictlyPositive : RawTm → Prop where
  | nonRec {t : RawTm} :
      rawMentionsSelf t = false →
      RawFieldStrictlyPositive t
  | selfApp {args : List RawTm} :
      rawListNoSelf args = true →
      RawFieldStrictlyPositive (rawAppList .selfInd args)
  | posPi {dom cod : RawTm} :
      rawMentionsSelf dom = false →
      RawFieldStrictlyPositive cod →
      RawFieldStrictlyPositive (.pi dom cod)

/-- Syntactic strict positivity on the fields + return head of an expanded constructor. -/
inductive RawCtorFieldsStrictlyPositive : RawTm → Prop where
  | ret {args : List RawTm} :
      rawListNoSelf args = true →
      RawCtorFieldsStrictlyPositive (rawAppList .selfInd args)
  | field {dom cod : RawTm} :
      RawFieldStrictlyPositive dom →
      RawCtorFieldsStrictlyPositive cod →
      RawCtorFieldsStrictlyPositive (.pi dom cod)

/-- Syntactic strict positivity on a full raw constructor telescope (peeling `remParams`
    parameter binders, none mentioning `selfInd`, followed by strictly positive fields and return). -/
inductive RawCtorStrictlyPositive : Nat → RawTm → Prop where
  | zero {body : RawTm} :
      RawCtorFieldsStrictlyPositive body →
      RawCtorStrictlyPositive 0 body
  | param {rem : Nat} {dom cod : RawTm} :
      rawMentionsSelf dom = false →
      RawCtorStrictlyPositive rem cod →
      RawCtorStrictlyPositive (rem + 1) (.pi dom cod)

/-- Syntactic literal parameter uniformity on a raw constructor field at binder depth `depth`:
    every `selfInd` occurrence is strictly positive AND literally applied to the constructor's
    exact parameter variables in order (`RawLiteralParams numParams depth`). -/
inductive RawFieldParamUniform (numParams : Nat) : Nat → RawTm → Prop where
  | nonRec {depth : Nat} {t : RawTm} :
      rawMentionsSelf t = false →
      RawFieldParamUniform numParams depth t
  | selfApp {depth : Nat} {pArgs iArgs : List RawTm} :
      RawLiteralParams numParams depth pArgs →
      rawListNoSelf iArgs = true →
      RawFieldParamUniform numParams depth (rawAppList .selfInd (pArgs ++ iArgs))
  | posPi {depth : Nat} {dom cod : RawTm} :
      rawMentionsSelf dom = false →
      RawFieldParamUniform numParams (depth + 1) cod →
      RawFieldParamUniform numParams depth (.pi dom cod)

/-- Syntactic literal parameter uniformity on the fields + return head of an expanded constructor. -/
inductive RawCtorFieldsParamUniform (numParams : Nat) : Nat → RawTm → Prop where
  | ret {depth : Nat} {pArgs iArgs : List RawTm} :
      RawLiteralParams numParams depth pArgs →
      rawListNoSelf iArgs = true →
      RawCtorFieldsParamUniform numParams depth (rawAppList .selfInd (pArgs ++ iArgs))
  | field {depth : Nat} {dom cod : RawTm} :
      RawFieldParamUniform numParams depth dom →
      RawCtorFieldsParamUniform numParams (depth + 1) cod →
      RawCtorFieldsParamUniform numParams depth (.pi dom cod)

/-- Syntactic literal parameter uniformity on a full raw constructor telescope starting at
    binder depth `depth` with `remParams` parameter binders remaining. -/
inductive RawCtorParamUniform (numParams : Nat) : Nat → Nat → RawTm → Prop where
  | zero {depth : Nat} {body : RawTm} :
      RawCtorFieldsParamUniform numParams depth body →
      RawCtorParamUniform numParams 0 depth body
  | param {rem depth : Nat} {dom cod : RawTm} :
      rawMentionsSelf dom = false →
      RawCtorParamUniform numParams rem (depth + 1) cod →
      RawCtorParamUniform numParams (rem + 1) depth (.pi dom cod)

/-- Combined syntactic predicate over expanded constructor telescopes:
    strictly positive AND literally parameter-uniform, with no `selfInd` in params, binder
    domains, or index arguments. -/
def RawStrictlyPositiveAndUniform (numParams : Nat) (t : RawTm) : Prop :=
  RawCtorStrictlyPositive numParams t ∧ RawCtorParamUniform numParams numParams 0 t

private theorem rawParamVarsLen : ∀ (n offset : Nat), (rawParamVars n offset).length = n
  | 0, _ => rfl
  | n + 1, offset => congrArg Nat.succ (rawParamVarsLen n offset)

private theorem natSubPred (a : Nat) : ∀ (i : Nat), (a - 1) - i = a - (i + 1)
  | 0 => rfl
  | i + 1 => congrArg Nat.pred (natSubPred a i)

private theorem rawParamVarsGetOpt (offset : Nat) :
    ∀ (n i : Nat), i < n →
      listGetOpt (rawParamVars n offset) i = some (.var ((n + offset) - 1 - i))
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi => by
    cases i with
    | zero =>
      change some (RawTm.var (offset + n)) = some (RawTm.var (((n + 1) + offset) - 1 - 0))
      have h1 : (n + 1) + offset = (n + offset) + 1 := Nat.succ_add n offset
      rw [h1]
      exact congrArg (fun x => some (RawTm.var x)) (Nat.add_comm offset n)
    | succ i' =>
      change listGetOpt (rawParamVars n offset) i' =
        some (RawTm.var (((n + 1) + offset) - 1 - (i' + 1)))
      rw [rawParamVarsGetOpt offset n i' (Nat.lt_of_succ_lt_succ hi)]
      have h1 : (n + 1) + offset = (n + offset) + 1 := Nat.succ_add n offset
      rw [h1]
      exact congrArg (fun x => some (RawTm.var x)) (natSubPred (n + offset) i')

private theorem rawParamVarsLiteral (n offset : Nat) :
    RawLiteralParams n (n + offset) (rawParamVars n offset) :=
  ⟨Nat.le_add_right n offset, rawParamVarsLen n offset,
    fun i hi => rawParamVarsGetOpt offset n i hi⟩

private theorem expandDescFieldStrictlyPositive (numParams fieldIdx : Nat) (f : DescField) :
    RawFieldStrictlyPositive (expandDescField numParams fieldIdx f) := by
  cases f with
  | plain ty lvl =>
    exact .nonRec (toRawNoSelf ty)
  | recField binders retIndices =>
    unfold expandDescField
    have hret : RawFieldStrictlyPositive
        (rawAppList .selfInd (rawParamVars numParams (fieldIdx + binders.length) ++ retIndices.map DTm.toRaw)) :=
      .selfApp (rawListNoSelfAppend (rawParamVarsNoSelf _ _) (toRawListNoSelf retIndices))
    have wrap : ∀ (bs : List (DTm × XingLevel)) (body : RawTm),
        RawFieldStrictlyPositive body →
        RawFieldStrictlyPositive (rawMkPis ((bs.map Prod.fst).map DTm.toRaw) body) := by
      intro bs
      induction bs with
      | nil => intro _ hb; exact hb
      | cons b bs ih =>
        intro body hb
        exact .posPi (toRawNoSelf b.1) (ih body hb)
    exact wrap binders _ hret

private theorem expandDescFieldsStrictlyPositive (numParams : Nat) :
    ∀ (j : Nat) (fs : List DescField) (ret : RawTm),
      RawCtorFieldsStrictlyPositive ret →
      RawCtorFieldsStrictlyPositive (rawMkPis (expandDescFields numParams j fs) ret)
  | _, [], _, hret => hret
  | j, f :: fs, ret, hret =>
    .field (expandDescFieldStrictlyPositive numParams j f)
      (expandDescFieldsStrictlyPositive numParams (j + 1) fs ret hret)

/-- Unconditional strict positivity: EVERY constructor of EVERY `d : IndDesc` expands to a
    strictly positive raw constructor telescope. -/
theorem indDescAlwaysStrictlyPositive (d : IndDesc) (c : CtorDesc) :
    RawCtorStrictlyPositive d.params.length (expandCtorDesc d c) := by
  unfold expandCtorDesc
  have hret : RawCtorFieldsStrictlyPositive
      (rawAppList .selfInd (rawParamVars d.params.length c.fields.length ++ c.retIndices.map DTm.toRaw)) :=
    .ret (rawListNoSelfAppend (rawParamVarsNoSelf _ _) (toRawListNoSelf c.retIndices))
  have hbody : RawCtorFieldsStrictlyPositive
      (rawMkPis (expandDescFields d.params.length 0 c.fields)
        (rawAppList .selfInd (rawParamVars d.params.length c.fields.length ++ c.retIndices.map DTm.toRaw))) :=
    expandDescFieldsStrictlyPositive d.params.length 0 c.fields _ hret
  have wrap : ∀ (ps : List (DTm × XingLevel)) (body : RawTm),
      RawCtorFieldsStrictlyPositive body →
      RawCtorStrictlyPositive ps.length (rawMkPis ((ps.map Prod.fst).map DTm.toRaw) body) := by
    intro ps
    induction ps with
    | nil => intro _ hb; exact .zero hb
    | cons p ps ih =>
      intro body hb
      exact .param (toRawNoSelf p.1) (ih body hb)
  exact wrap d.params _ hbody

private theorem expandDescFieldParamUniform (numParams fieldIdx : Nat) (f : DescField) :
    RawFieldParamUniform numParams (numParams + fieldIdx) (expandDescField numParams fieldIdx f) := by
  cases f with
  | plain ty lvl =>
    exact .nonRec (toRawNoSelf ty)
  | recField binders retIndices =>
    unfold expandDescField
    have wrap : ∀ (bs : List (DTm × XingLevel)) (depth : Nat) (body : RawTm),
        RawFieldParamUniform numParams (depth + bs.length) body →
        RawFieldParamUniform numParams depth (rawMkPis ((bs.map Prod.fst).map DTm.toRaw) body) := by
      intro bs
      induction bs with
      | nil => intro _ _ hb; exact hb
      | cons b bs ih =>
        intro depth body hb
        have hidx : (depth + 1) + bs.length = depth + (b :: bs).length :=
          (Nat.add_assoc depth 1 bs.length).trans (congrArg (Nat.add depth) (Nat.add_comm 1 bs.length))
        rw [← hidx] at hb
        exact .posPi (toRawNoSelf b.1) (ih (depth + 1) body hb)
    apply wrap binders (numParams + fieldIdx)
    rw [Nat.add_assoc numParams fieldIdx binders.length]
    exact .selfApp (rawParamVarsLiteral numParams (fieldIdx + binders.length))
      (toRawListNoSelf retIndices)

private theorem expandDescFieldsParamUniform (numParams : Nat) :
    ∀ (fs : List DescField) (j : Nat) (ret : RawTm),
      RawCtorFieldsParamUniform numParams (numParams + (j + fs.length)) ret →
      RawCtorFieldsParamUniform numParams (numParams + j)
        (rawMkPis (expandDescFields numParams j fs) ret)
  | [], _, _, hret => hret
  | f :: fs, j, ret, hret => by
    have hidx : (j + 1) + fs.length = j + (f :: fs).length :=
      (Nat.add_assoc j 1 fs.length).trans (congrArg (Nat.add j) (Nat.add_comm 1 fs.length))
    rw [← hidx] at hret
    have hstep := expandDescFieldsParamUniform numParams fs (j + 1) ret hret
    rw [← Nat.add_assoc numParams j 1] at hstep
    exact .field (expandDescFieldParamUniform numParams j f) hstep

/-- Unconditional literal parameter uniformity: EVERY constructor of EVERY `d : IndDesc` expands
    to a raw constructor telescope where every `selfInd` occurrence is applied literally to the
    constructor's exact parameter variables in order. -/
theorem indDescAlwaysParamUniform (d : IndDesc) (c : CtorDesc) :
    RawCtorParamUniform d.params.length d.params.length 0 (expandCtorDesc d c) := by
  unfold expandCtorDesc
  have hret : RawCtorFieldsParamUniform d.params.length (d.params.length + c.fields.length)
      (rawAppList .selfInd (rawParamVars d.params.length c.fields.length ++ c.retIndices.map DTm.toRaw)) :=
    .ret (rawParamVarsLiteral d.params.length c.fields.length) (toRawListNoSelf c.retIndices)
  have hret0 : RawCtorFieldsParamUniform d.params.length (d.params.length + (0 + c.fields.length))
      (rawAppList .selfInd (rawParamVars d.params.length c.fields.length ++ c.retIndices.map DTm.toRaw)) := by
    rw [Nat.zero_add]; exact hret
  have hbody : RawCtorFieldsParamUniform d.params.length d.params.length
      (rawMkPis (expandDescFields d.params.length 0 c.fields)
        (rawAppList .selfInd (rawParamVars d.params.length c.fields.length ++ c.retIndices.map DTm.toRaw))) :=
    expandDescFieldsParamUniform d.params.length c.fields 0 _ hret0
  have wrap : ∀ (ps : List (DTm × XingLevel)) (depth : Nat) (body : RawTm),
      RawCtorFieldsParamUniform (depth + ps.length) (depth + ps.length) body →
      RawCtorParamUniform (depth + ps.length) ps.length depth
        (rawMkPis ((ps.map Prod.fst).map DTm.toRaw) body) := by
    intro ps
    induction ps with
    | nil => intro _ _ hb; exact .zero hb
    | cons p ps ih =>
      intro depth body hb
      have hidx : (depth + 1) + ps.length = depth + (p :: ps).length :=
        (Nat.add_assoc depth 1 ps.length).trans (congrArg (Nat.add depth) (Nat.add_comm 1 ps.length))
      rw [← hidx] at hb
      rw [← hidx]
      exact .param (toRawNoSelf p.1) (ih (depth + 1) body hb)
  have hbody' : RawCtorFieldsParamUniform (0 + d.params.length) (0 + d.params.length)
      (rawMkPis (expandDescFields d.params.length 0 c.fields)
        (rawAppList .selfInd (rawParamVars d.params.length c.fields.length ++ c.retIndices.map DTm.toRaw))) := by
    rw [Nat.zero_add]; exact hbody
  have hres := wrap d.params 0 _ hbody'
  rw [Nat.zero_add] at hres
  exact hres

/-- Combined theorem: every constructor of every `d : IndDesc` satisfies
    `RawStrictlyPositiveAndUniform`. -/
theorem indDescAlwaysStrictlyPositiveAndUniform (d : IndDesc) (c : CtorDesc) :
    RawStrictlyPositiveAndUniform d.params.length (expandCtorDesc d c) :=
  ⟨indDescAlwaysStrictlyPositive d c, indDescAlwaysParamUniform d c⟩

/-- Neither parameter domains nor index domains of any `IndDesc` can mention `selfInd`. -/
theorem indDescParamsAndIndicesNoSelf (d : IndDesc) :
    rawListNoSelf ((d.params.map Prod.fst).map DTm.toRaw) = true ∧
    rawListNoSelf ((d.indices.map Prod.fst).map DTm.toRaw) = true :=
  ⟨toRawListNoSelf (d.params.map Prod.fst), toRawListNoSelf (d.indices.map Prod.fst)⟩

/-! ### Non-Vacuity & Explicit Format Unrepresentability Witnesses -/

private def rawGetPiDom : RawTm → RawTm → RawTm
  | .pi d _, _ => d
  | _, dflt => dflt

private def rawGetPiCod : RawTm → RawTm → RawTm
  | .pi _ c, _ => c
  | _, dflt => dflt

private def rawGetAppFn : RawTm → RawTm → RawTm
  | .app f _, _ => f
  | _, dflt => dflt

private def rawGetAppArg : RawTm → RawTm → RawTm
  | .app _ a, _ => a
  | _, dflt => dflt

private theorem rawAppListNotPi : ∀ (fn : RawTm) (args : List RawTm),
    (match fn with | .pi _ _ => false | _ => true) = true →
    ∀ d c : RawTm, rawAppList fn args ≠ .pi d c
  | .pi _ _, _, hfn, _, _, _ => Bool.noConfusion hfn
  | .selfInd, [], _, _, _, h => RawTm.noConfusion h
  | .var _, [], _, _, _, h => RawTm.noConfusion h
  | .sort _, [], _, _, _, h => RawTm.noConfusion h
  | .const _ _, [], _, _, _, h => RawTm.noConfusion h
  | .ind _ _, [], _, _, _, h => RawTm.noConfusion h
  | .lam _ _, [], _, _, _, h => RawTm.noConfusion h
  | .app _ _, [], _, _, _, h => RawTm.noConfusion h
  | .letBind _ _ _, [], _, _, _, h => RawTm.noConfusion h
  | .fix _ _, [], _, _, _, h => RawTm.noConfusion h
  | .ctor _ _ _, [], _, _, _, h => RawTm.noConfusion h
  | .recTm _ _, [], _, _, _, h => RawTm.noConfusion h
  | .selfInd, a :: as, _, d, c, h => rawAppListNotPi (.app .selfInd a) as rfl d c h
  | .var k, a :: as, _, d, c, h => rawAppListNotPi (.app (.var k) a) as rfl d c h
  | .sort l, a :: as, _, d, c, h => rawAppListNotPi (.app (.sort l) a) as rfl d c h
  | .const id ls, a :: as, _, d, c, h => rawAppListNotPi (.app (.const id ls) a) as rfl d c h
  | .ind t ls, a :: as, _, d, c, h => rawAppListNotPi (.app (.ind t ls) a) as rfl d c h
  | .lam x y, a :: as, _, d, c, h => rawAppListNotPi (.app (.lam x y) a) as rfl d c h
  | .app x y, a :: as, _, d, c, h => rawAppListNotPi (.app (.app x y) a) as rfl d c h
  | .letBind x y z, a :: as, _, d, c, h => rawAppListNotPi (.app (.letBind x y z) a) as rfl d c h
  | .fix x y, a :: as, _, d, c, h => rawAppListNotPi (.app (.fix x y) a) as rfl d c h
  | .ctor t ci ls, a :: as, _, d, c, h => rawAppListNotPi (.app (.ctor t ci ls) a) as rfl d c h
  | .recTm t ls, a :: as, _, d, c, h => rawAppListNotPi (.app (.recTm t ls) a) as rfl d c h

private theorem rawAppListEqSingleApp {x y : RawTm} :
    ∀ {xs : List RawTm}, rawAppList (.app .selfInd x) xs = .app .selfInd y → xs = [] ∧ x = y
  | [], h =>
    ⟨rfl, congrArg (fun t => rawGetAppArg t x) h⟩
  | z :: zs, h => by
    have haux : ∀ (u v w : RawTm) (ws : List RawTm),
        rawAppList (.app (.app u v) w) ws = .app .selfInd y → False := by
      intro u v w ws
      induction ws generalizing u v w with
      | nil =>
        intro heq
        have hf : RawTm.app u v = RawTm.selfInd := congrArg (fun t => rawGetAppFn t .selfInd) heq
        exact RawTm.noConfusion hf
      | cons w' ws ih =>
        intro heq
        exact ih (.app u v) w w' heq
    exact False.elim (haux .selfInd x z zs h)

/-- Non-vacuity witness 1: `RawFieldStrictlyPositive` rejects negative self-occurrence
    `(SelfInd → Prop) → SelfInd`. -/
theorem rawRejectsNegSelfInDom :
    ¬ RawFieldStrictlyPositive (.pi (.pi .selfInd (.sort .zero)) .selfInd) := by
  intro hp
  have aux : ∀ t : RawTm, RawFieldStrictlyPositive t →
      t = .pi (.pi .selfInd (.sort .zero)) .selfInd → False := by
    intro t ht heq
    match ht with
    | .nonRec hclean =>
      rw [heq] at hclean; exact Bool.noConfusion hclean
    | .selfApp _ =>
      exact rawAppListNotPi .selfInd _ rfl _ _ heq
    | .posPi (dom := dom) hdom _ =>
      have hdeq : dom = RawTm.pi .selfInd (.sort .zero) := congrArg (fun u => rawGetPiDom u .selfInd) heq
      rw [hdeq] at hdom
      exact Bool.noConfusion hdom
  exact aux _ hp rfl

/-- Non-vacuity witness 2: `RawFieldStrictlyPositive` rejects `SelfInd` inside an argument
    (`SelfInd SelfInd`). -/
theorem rawRejectsSelfInArg :
    ¬ RawFieldStrictlyPositive (.app .selfInd .selfInd) := by
  intro hp
  have aux : ∀ t : RawTm, RawFieldStrictlyPositive t → t = .app .selfInd .selfInd → False := by
    intro t ht heq
    match ht with
    | .nonRec hclean =>
      rw [heq] at hclean; exact Bool.noConfusion hclean
    | .selfApp (args := args) hclean =>
      cases args with
      | nil => exact RawTm.noConfusion heq
      | cons a as =>
        have ⟨_, ha⟩ := rawAppListEqSingleApp heq
        rw [ha] at hclean
        exact Bool.noConfusion hclean
    | .posPi _ _ =>
      exact RawTm.noConfusion heq
  exact aux _ hp rfl

/-- Raw constructor with a negative arrow field: `(SelfInd → Prop) → SelfInd`. -/
def badNegArrowRawCtor : RawTm :=
  .pi (.pi (.pi .selfInd (.sort .zero)) .selfInd) .selfInd

/-- Format-level unrepresentability 1: no parameterless `IndDesc` constructor can ever expand to
    the negative-arrow constructor `badNegArrowRawCtor`. -/
theorem negArrowCtorUnrepresentable (d : IndDesc) (c : CtorDesc) (hp : d.params.length = 0) :
    expandCtorDesc d c ≠ badNegArrowRawCtor := by
  intro heq
  have hsp := indDescAlwaysStrictlyPositive d c
  rw [hp, heq] at hsp
  cases hsp with
  | zero hf =>
    have aux : ∀ t : RawTm, RawCtorFieldsStrictlyPositive t → t = badNegArrowRawCtor → False := by
      intro t ht h
      match ht with
      | .ret _ => exact rawAppListNotPi .selfInd _ rfl _ _ h
      | .field (dom := dom) hdom _ =>
        have hdeq : dom = RawTm.pi (.pi .selfInd (.sort .zero)) .selfInd :=
          congrArg (fun u => rawGetPiDom u .selfInd) h
        rw [hdeq] at hdom
        exact rawRejectsNegSelfInDom hdom
    exact aux _ hf rfl

/-- Raw constructor with a non-uniform parameter substitution:
    `Π (A : Type 0), SelfInd Prop → SelfInd A` (instantiates parameter `A` with `Prop` instead of
    the literal parameter variable `var 0`). -/
def badNonUniformRawCtor : RawTm :=
  .pi (.sort (.succ .zero)) (.pi (.app .selfInd (.sort .zero)) (.app .selfInd (.var 1)))

/-- Non-vacuity witness 3: `RawCtorParamUniform` rejects `badNonUniformRawCtor`. -/
theorem rawRejectsNonUniformParam :
    ¬ RawCtorParamUniform 1 1 0 badNonUniformRawCtor := by
  intro hu
  have auxField : ∀ (d : Nat) (v : RawTm), RawFieldParamUniform 1 d v →
      d = 1 → v = RawTm.app .selfInd (.sort .zero) → False := by
    intro d v hv hd heq2
    cases hv with
    | nonRec hclean =>
      rw [heq2] at hclean; exact Bool.noConfusion hclean
    | @selfApp _ pArgs _ hlit _ =>
      rw [hd] at hlit
      have ⟨_, hlen, hget⟩ := hlit
      cases pArgs with
      | nil => exact Nat.noConfusion hlen
      | cons p0 ps =>
        have hp0 : listGetOpt (p0 :: ps) 0 = some (.var 0) := hget 0 (Nat.succ_pos 0)
        have hp0eq : p0 = .var 0 := Option.some.inj hp0
        have ⟨_, hEqArg⟩ := rawAppListEqSingleApp heq2
        rw [hp0eq] at hEqArg
        exact RawTm.noConfusion hEqArg
    | posPi _ _ =>
      exact RawTm.noConfusion heq2
  have auxFields : ∀ (d : Nat) (u : RawTm), RawCtorFieldsParamUniform 1 d u →
      d = 1 → u = RawTm.pi (.app .selfInd (.sort .zero)) (.app .selfInd (.var 1)) → False := by
    intro d u hu2 hd h
    cases hu2 with
    | ret _ _ => exact rawAppListNotPi .selfInd _ rfl _ _ h
    | @field _ dom _ hdom _ =>
      have hdeq : dom = RawTm.app .selfInd (.sort .zero) :=
        congrArg (fun w => rawGetPiDom w .selfInd) h
      exact auxField _ _ hdom hd hdeq
  have auxParam0 : ∀ (rem d : Nat) (u : RawTm), RawCtorParamUniform 1 rem d u →
      rem = 0 → d = 1 → u = RawTm.pi (.app .selfInd (.sort .zero)) (.app .selfInd (.var 1)) → False := by
    intro rem d u ht hrem hd heq
    cases ht with
    | zero hfields => exact auxFields _ _ hfields hd heq
    | param _ _ => exact Nat.noConfusion hrem
  have auxParam1 : ∀ (rem d : Nat) (t : RawTm), RawCtorParamUniform 1 rem d t →
      rem = 1 → d = 0 → t = badNonUniformRawCtor → False := by
    intro rem d t ht hrem hd heq
    cases ht with
    | zero _ => exact Nat.noConfusion hrem
    | @param rem' _ _ cod _ hrest =>
      have hrem0 : rem' = 0 := Nat.succ.inj hrem
      have hd1 : d + 1 = 1 := congrArg Nat.succ hd
      have hcod : cod = RawTm.pi (.app .selfInd (.sort .zero)) (.app .selfInd (.var 1)) :=
        congrArg (fun u => rawGetPiCod u .selfInd) heq
      exact auxParam0 _ _ _ hrest hrem0 hd1 hcod
  exact auxParam1 1 0 badNonUniformRawCtor hu rfl rfl rfl

/-- Format-level unrepresentability 2: no 1-parameter `IndDesc` constructor can ever expand to
    the non-uniform parameter constructor `badNonUniformRawCtor`. -/
theorem nonUniformCtorUnrepresentable (d : IndDesc) (c : CtorDesc) (hp : d.params.length = 1) :
    expandCtorDesc d c ≠ badNonUniformRawCtor := by
  intro heq
  have hu := indDescAlwaysParamUniform d c
  rw [hp, heq] at hu
  exact rawRejectsNonUniformParam hu

/-! ## 8. Concrete `wen-native` Witnesses (`IndDesc`, `CtorUnivOk`, `LargeElimOk`, `IndDescWf`) -/

/-- Canonical stratified nominal tags for the 15 flagship `wen-native` inductive families. -/
def tagFalse : Nat := 0
def tagTrue : Nat := 1
def tagEq : Nat := 2
def tagBool : Nat := 3
def tagNat : Nat := 4
def tagAnd : Nat := 5
def tagOr : Nat := 6
def tagProd : Nat := 7
def tagSum : Nat := 8
def tagExists : Nat := 9
def tagSigma : Nat := 10
def tagList : Nat := 11
def tagTrace : Nat := 12
def tagLTrace : Nat := 13
def tagOrderedScale : Nat := 14

private theorem levelZeroAlwaysZero : levelIsAlwaysZero .zero := fun _ => rfl

private theorem levelSuccNeverZero (l : XingLevel) : levelNeverZero (.succ l) :=
  fun _ h => Nat.noConfusion h

private theorem levelLeqRefl (l : XingLevel) : levelLeq l l :=
  fun _ => Nat.le_refl _

private theorem levelLeqZero (l : XingLevel) : levelLeq .zero l :=
  fun _ => Nat.zero_le _

/-- 1. `False` (`00_c0_bootstrap.wenz`: `空|False`, 0 params, 0 indices, 0 ctors, `Prop`, largeElim). -/
def descFalse : IndDesc where
  univParams := 0
  params := []
  indices := []
  resultLvl := .zero
  ctors := []
  largeElim := true

theorem descFalseArities : descFalse.params.length = 0 ∧ descFalse.indices.length = 0 := ⟨rfl, rfl⟩
theorem descFalseCtorUnivOk : ∀ c, c ∈ descFalse.ctors → CtorUnivOk descFalse.resultLvl c.fields :=
  fun _ h => nomatch h
theorem descFalseLargeElimOk : LargeElimOk descFalse := fun _ => .inr (.inl rfl)
theorem descFalseWf : IndDescWf tagFalse descFalse :=
  ⟨rfl, rfl, rfl, rfl, descFalseCtorUnivOk, descFalseLargeElimOk⟩

/-- 2. `True` (`00_c0_bootstrap.wenz`: `真|True`, 0 params, 0 indices, 1 nullary ctor, `Prop`, largeElim). -/
def descTrue : IndDesc where
  univParams := 0
  params := []
  indices := []
  resultLvl := .zero
  ctors := [{ fields := [], retIndices := [] }]
  largeElim := true

theorem descTrueArities : descTrue.params.length = 0 ∧ descTrue.indices.length = 0 := ⟨rfl, rfl⟩
theorem descTrueCtorUnivOk : ∀ c, c ∈ descTrue.ctors → CtorUnivOk descTrue.resultLvl c.fields :=
  fun _ _ => .inl levelZeroAlwaysZero
theorem descTrueLargeElimOk : LargeElimOk descTrue :=
  fun _ => .inr (.inr ⟨{ fields := [], retIndices := [] }, rfl, fun _ h => nomatch h⟩)
theorem descTrueWf : IndDescWf tagTrue descTrue :=
  ⟨rfl, rfl, rfl, rfl, descTrueCtorUnivOk, descTrueLargeElimOk⟩

/-- 3. `Eq` (`00_c0_bootstrap.wenz`: `同|Eq [u] (A : Sort u) (a : A) : A → Prop`, indexed, largeElim). -/
def descEq : IndDesc where
  univParams := 1
  params := [(.sort (.param 0), .succ (.param 0)), (.var 0, .param 0)]
  indices := [(.var 1, .param 0)]
  resultLvl := .zero
  ctors := [{ fields := [], retIndices := [.var 0] }]
  largeElim := true

theorem descEqArities : descEq.params.length = 2 ∧ descEq.indices.length = 1 := ⟨rfl, rfl⟩
theorem descEqCtorUnivOk : ∀ c, c ∈ descEq.ctors → CtorUnivOk descEq.resultLvl c.fields :=
  fun _ _ => .inl levelZeroAlwaysZero
theorem descEqLargeElimOk : LargeElimOk descEq :=
  fun _ => .inr (.inr ⟨{ fields := [], retIndices := [.var 0] }, rfl, fun _ h => nomatch h⟩)
theorem descEqWf : IndDescWf tagEq descEq :=
  ⟨rfl, rfl, rfl, rfl, descEqCtorUnivOk, descEqLargeElimOk⟩

/-- 4. `Bool` (`00_c0_bootstrap.wenz`: `然否|Bool`, 0 params, 0 indices, 2 nullary ctors, `Type 0`). -/
def descBool : IndDesc where
  univParams := 0
  params := []
  indices := []
  resultLvl := .succ .zero
  ctors := [{ fields := [], retIndices := [] }, { fields := [], retIndices := [] }]
  largeElim := true

theorem descBoolArities : descBool.params.length = 0 ∧ descBool.indices.length = 0 := ⟨rfl, rfl⟩
theorem descBoolCtorUnivOk : ∀ c, c ∈ descBool.ctors → CtorUnivOk descBool.resultLvl c.fields := by
  intro c hc
  cases hc with
  | head => exact .inr (fun _ hf => nomatch hf)
  | tail _ hc =>
    cases hc with
    | head => exact .inr (fun _ hf => nomatch hf)
    | tail _ hc => exact nomatch hc
theorem descBoolLargeElimOk : LargeElimOk descBool := fun _ => .inl (levelSuccNeverZero .zero)
theorem descBoolWf : IndDescWf tagBool descBool :=
  ⟨rfl, rfl, rfl, rfl, descBoolCtorUnivOk, descBoolLargeElimOk⟩

/-- 5. `Nat` (`00_c0_bootstrap.wenz`: `数|Nat`, recursive `succ`, `Type 0`). -/
def descNat : IndDesc where
  univParams := 0
  params := []
  indices := []
  resultLvl := .succ .zero
  ctors := [
    { fields := [], retIndices := [] },
    { fields := [.recField [] []], retIndices := [] }
  ]
  largeElim := true

theorem descNatArities : descNat.params.length = 0 ∧ descNat.indices.length = 0 := ⟨rfl, rfl⟩
theorem descNatCtorUnivOk : ∀ c, c ∈ descNat.ctors → CtorUnivOk descNat.resultLvl c.fields := by
  intro c hc
  cases hc with
  | head => exact .inr (fun _ hf => nomatch hf)
  | tail _ hc =>
    cases hc with
    | head =>
      refine .inr (fun f hf => ?_)
      cases hf with
      | head => exact levelLeqRefl (.succ .zero)
      | tail _ hf => exact nomatch hf
    | tail _ hc => exact nomatch hc
theorem descNatLargeElimOk : LargeElimOk descNat := fun _ => .inl (levelSuccNeverZero .zero)
theorem descNatWf : IndDescWf tagNat descNat :=
  ⟨rfl, rfl, rfl, rfl, descNatCtorUnivOk, descNatLargeElimOk⟩

/-- 6. `And` (`00_c0_bootstrap.wenz`: `合|And (A B : Prop) : Prop`, 1 ctor with all-`Prop` fields). -/
def descAnd : IndDesc where
  univParams := 0
  params := [(.sort .zero, .succ .zero), (.sort .zero, .succ .zero)]
  indices := []
  resultLvl := .zero
  ctors := [{ fields := [.plain (.var 1) .zero, .plain (.var 1) .zero], retIndices := [] }]
  largeElim := true

theorem descAndArities : descAnd.params.length = 2 ∧ descAnd.indices.length = 0 := ⟨rfl, rfl⟩
theorem descAndCtorUnivOk : ∀ c, c ∈ descAnd.ctors → CtorUnivOk descAnd.resultLvl c.fields :=
  fun _ _ => .inl levelZeroAlwaysZero
theorem descAndLargeElimOk : LargeElimOk descAnd := by
  intro _
  refine .inr (.inr ⟨{ fields := [.plain (.var 1) .zero, .plain (.var 1) .zero], retIndices := [] }, rfl, ?_⟩)
  intro f hf
  cases hf with
  | head => exact levelZeroAlwaysZero
  | tail _ hf =>
    cases hf with
    | head => exact levelZeroAlwaysZero
    | tail _ hf => exact nomatch hf
theorem descAndWf : IndDescWf tagAnd descAnd :=
  ⟨rfl, rfl, rfl, rfl, descAndCtorUnivOk, descAndLargeElimOk⟩

/-- 7. `Or` (`00_c0_bootstrap.wenz`: `分命|Or (A B : Prop) : Prop`, 2 ctors, `largeElim = false`). -/
def descOr : IndDesc where
  univParams := 0
  params := [(.sort .zero, .succ .zero), (.sort .zero, .succ .zero)]
  indices := []
  resultLvl := .zero
  ctors := [
    { fields := [.plain (.var 1) .zero], retIndices := [] },
    { fields := [.plain (.var 0) .zero], retIndices := [] }
  ]
  largeElim := false

theorem descOrArities : descOr.params.length = 2 ∧ descOr.indices.length = 0 := ⟨rfl, rfl⟩
theorem descOrCtorUnivOk : ∀ c, c ∈ descOr.ctors → CtorUnivOk descOr.resultLvl c.fields :=
  fun _ _ => .inl levelZeroAlwaysZero
theorem descOrLargeElimOk : LargeElimOk descOr := fun h => Bool.noConfusion h
theorem descOrWf : IndDescWf tagOr descOr :=
  ⟨rfl, rfl, rfl, rfl, descOrCtorUnivOk, descOrLargeElimOk⟩

/-- 8. `Prod` (`00_c0_bootstrap.wenz`: `积|Prod [u v] (A : Type u) (B : Type v) : Type (max u v)`). -/
def descProd : IndDesc where
  univParams := 2
  params := [
    (.sort (.succ (.param 0)), .succ (.succ (.param 0))),
    (.sort (.succ (.param 1)), .succ (.succ (.param 1)))
  ]
  indices := []
  resultLvl := .succ (.max (.param 0) (.param 1))
  ctors := [{
    fields := [.plain (.var 1) (.succ (.param 0)), .plain (.var 1) (.succ (.param 1))],
    retIndices := []
  }]
  largeElim := true

theorem descProdArities : descProd.params.length = 2 ∧ descProd.indices.length = 0 := ⟨rfl, rfl⟩
theorem descProdCtorUnivOk : ∀ c, c ∈ descProd.ctors → CtorUnivOk descProd.resultLvl c.fields := by
  intro c hc
  cases hc with
  | head =>
    refine .inr (fun f hf => ?_)
    cases hf with
    | head => exact fun val => Nat.succ_le_succ (natMaxLeftLe (val 0) (val 1))
    | tail _ hf =>
      cases hf with
      | head => exact fun val => Nat.succ_le_succ (natMaxRightLe (val 0) (val 1))
      | tail _ hf => exact nomatch hf
  | tail _ hc => exact nomatch hc
theorem descProdLargeElimOk : LargeElimOk descProd :=
  fun _ => .inl (levelSuccNeverZero (.max (.param 0) (.param 1)))
theorem descProdWf : IndDescWf tagProd descProd :=
  ⟨rfl, rfl, rfl, rfl, descProdCtorUnivOk, descProdLargeElimOk⟩

/-- 9. `Sum` (`00_c0_bootstrap.wenz`: `分|Sum [u v] (A : Type u) (B : Type v) : Type (max u v)`). -/
def descSum : IndDesc where
  univParams := 2
  params := [
    (.sort (.succ (.param 0)), .succ (.succ (.param 0))),
    (.sort (.succ (.param 1)), .succ (.succ (.param 1)))
  ]
  indices := []
  resultLvl := .succ (.max (.param 0) (.param 1))
  ctors := [
    { fields := [.plain (.var 1) (.succ (.param 0))], retIndices := [] },
    { fields := [.plain (.var 0) (.succ (.param 1))], retIndices := [] }
  ]
  largeElim := true

theorem descSumArities : descSum.params.length = 2 ∧ descSum.indices.length = 0 := ⟨rfl, rfl⟩
theorem descSumCtorUnivOk : ∀ c, c ∈ descSum.ctors → CtorUnivOk descSum.resultLvl c.fields := by
  intro c hc
  cases hc with
  | head =>
    refine .inr (fun f hf => ?_)
    cases hf with
    | head => exact fun val => Nat.succ_le_succ (natMaxLeftLe (val 0) (val 1))
    | tail _ hf => exact nomatch hf
  | tail _ hc =>
    cases hc with
    | head =>
      refine .inr (fun f hf => ?_)
      cases hf with
      | head => exact fun val => Nat.succ_le_succ (natMaxRightLe (val 0) (val 1))
      | tail _ hf => exact nomatch hf
    | tail _ hc => exact nomatch hc
theorem descSumLargeElimOk : LargeElimOk descSum :=
  fun _ => .inl (levelSuccNeverZero (.max (.param 0) (.param 1)))
theorem descSumWf : IndDescWf tagSum descSum :=
  ⟨rfl, rfl, rfl, rfl, descSumCtorUnivOk, descSumLargeElimOk⟩

/-- 10. `Exists` (`00_c0_bootstrap.wenz`: `有|Exists [u] (A : Sort u) (P : A → Prop) : Prop`,
    `largeElim = false` because witness `w : A` has universe `u`). -/
def descExists : IndDesc where
  univParams := 1
  params := [
    (.sort (.param 0), .succ (.param 0)),
    (.pi (.var 0) (.sort .zero), .imax (.param 0) (.succ .zero))
  ]
  indices := []
  resultLvl := .zero
  ctors := [{
    fields := [.plain (.var 1) (.param 0), .plain (.app (.var 1) (.var 0)) .zero],
    retIndices := []
  }]
  largeElim := false

theorem descExistsArities : descExists.params.length = 2 ∧ descExists.indices.length = 0 := ⟨rfl, rfl⟩
theorem descExistsCtorUnivOk : ∀ c, c ∈ descExists.ctors → CtorUnivOk descExists.resultLvl c.fields :=
  fun _ _ => .inl levelZeroAlwaysZero
theorem descExistsLargeElimOk : LargeElimOk descExists := fun h => Bool.noConfusion h
theorem descExistsWf : IndDescWf tagExists descExists :=
  ⟨rfl, rfl, rfl, rfl, descExistsCtorUnivOk, descExistsLargeElimOk⟩

/-- Sanity check: setting `largeElim := true` on `Exists` violates `LargeElimOk`. -/
theorem existsLargeElimRefused : ¬ LargeElimOk { descExists with largeElim := true } := by
  intro h
  cases h rfl with
  | inl hnz => exact hnz (fun _ => 0) rfl
  | inr hrest =>
    cases hrest with
    | inl hnil => cases hnil
    | inr hsingle =>
      have ⟨c, hceq, hall⟩ := hsingle
      have hc0 : c = { fields := [.plain (.var 1) (.param 0), .plain (.app (.var 1) (.var 0)) .zero], retIndices := [] } :=
        List.cons.inj hceq |>.1.symm
      rw [hc0] at hall
      have hw0 : levelIsAlwaysZero (.param 0) := hall (.plain (.var 1) (.param 0)) (.head _)
      exact Nat.noConfusion (hw0 (fun _ => 1))

/-- 11. `Sigma` (`00_c0_bootstrap.wenz`: `依积|Sigma [u v] (A : Type u) (B : A → Type v) : Type (max u v)`). -/
def descSigma : IndDesc where
  univParams := 2
  params := [
    (.sort (.succ (.param 0)), .succ (.succ (.param 0))),
    (.pi (.var 0) (.sort (.succ (.param 1))), .imax (.succ (.param 0)) (.succ (.succ (.param 1))))
  ]
  indices := []
  resultLvl := .succ (.max (.param 0) (.param 1))
  ctors := [{
    fields := [.plain (.var 1) (.succ (.param 0)), .plain (.app (.var 1) (.var 0)) (.succ (.param 1))],
    retIndices := []
  }]
  largeElim := true

theorem descSigmaArities : descSigma.params.length = 2 ∧ descSigma.indices.length = 0 := ⟨rfl, rfl⟩
theorem descSigmaCtorUnivOk : ∀ c, c ∈ descSigma.ctors → CtorUnivOk descSigma.resultLvl c.fields := by
  intro c hc
  cases hc with
  | head =>
    refine .inr (fun f hf => ?_)
    cases hf with
    | head => exact fun val => Nat.succ_le_succ (natMaxLeftLe (val 0) (val 1))
    | tail _ hf =>
      cases hf with
      | head => exact fun val => Nat.succ_le_succ (natMaxRightLe (val 0) (val 1))
      | tail _ hf => exact nomatch hf
  | tail _ hc => exact nomatch hc
theorem descSigmaLargeElimOk : LargeElimOk descSigma :=
  fun _ => .inl (levelSuccNeverZero (.max (.param 0) (.param 1)))
theorem descSigmaWf : IndDescWf tagSigma descSigma :=
  ⟨rfl, rfl, rfl, rfl, descSigmaCtorUnivOk, descSigmaLargeElimOk⟩

/-- 12. `List` (`01_c1_four_laws.wenz`: `列表|List [u] (A : Type u) : Type u`). -/
def descList : IndDesc where
  univParams := 1
  params := [(.sort (.succ (.param 0)), .succ (.succ (.param 0)))]
  indices := []
  resultLvl := .succ (.param 0)
  ctors := [
    { fields := [], retIndices := [] },
    { fields := [.plain (.var 0) (.succ (.param 0)), .recField [] []], retIndices := [] }
  ]
  largeElim := true

theorem descListArities : descList.params.length = 1 ∧ descList.indices.length = 0 := ⟨rfl, rfl⟩
theorem descListCtorUnivOk : ∀ c, c ∈ descList.ctors → CtorUnivOk descList.resultLvl c.fields := by
  intro c hc
  cases hc with
  | head => exact .inr (fun _ hf => nomatch hf)
  | tail _ hc =>
    cases hc with
    | head =>
      refine .inr (fun f hf => ?_)
      cases hf with
      | head => exact levelLeqRefl (.succ (.param 0))
      | tail _ hf =>
        cases hf with
        | head => exact levelLeqRefl (.succ (.param 0))
        | tail _ hf => exact nomatch hf
    | tail _ hc => exact nomatch hc
theorem descListLargeElimOk : LargeElimOk descList :=
  fun _ => .inl (levelSuccNeverZero (.param 0))
theorem descListWf : IndDescWf tagList descList :=
  ⟨rfl, rfl, rfl, rfl, descListCtorUnivOk, descListLargeElimOk⟩

/-- 13. `Trace` (`01_c1_four_laws.wenz`: `迹|Trace [u] (S : Type u) (R : S → S → Prop) (s : S) : S → Prop`,
    indexed + recursive). -/
def descTrace : IndDesc where
  univParams := 1
  params := [
    (.sort (.succ (.param 0)), .succ (.succ (.param 0))),
    (.pi (.var 0) (.pi (.var 1) (.sort .zero)),
      .imax (.succ (.param 0)) (.imax (.succ (.param 0)) (.succ .zero))),
    (.var 1, .succ (.param 0))
  ]
  indices := [(.var 2, .succ (.param 0))]
  resultLvl := .zero
  ctors := [
    { fields := [], retIndices := [.var 0] },
    { fields := [
        .plain (.var 2) (.succ (.param 0)),
        .plain (.var 3) (.succ (.param 0)),
        .recField [] [.var 1],
        .plain (.app (.app (.var 4) (.var 2)) (.var 1)) .zero
      ],
      retIndices := [.var 2] }
  ]
  largeElim := false

theorem descTraceArities : descTrace.params.length = 3 ∧ descTrace.indices.length = 1 := ⟨rfl, rfl⟩
theorem descTraceCtorUnivOk : ∀ c, c ∈ descTrace.ctors → CtorUnivOk descTrace.resultLvl c.fields :=
  fun _ _ => .inl levelZeroAlwaysZero
theorem descTraceLargeElimOk : LargeElimOk descTrace := fun h => Bool.noConfusion h
theorem descTraceWf : IndDescWf tagTrace descTrace :=
  ⟨rfl, rfl, rfl, rfl, descTraceCtorUnivOk, descTraceLargeElimOk⟩

/-- 14. `LTrace` (`01_c1_four_laws.wenz`: `标迹|LTrace [u v] (S : Type u) (A : Type v) (L : S → A → S → Prop) : S → List A → S → Prop`,
    3 indices + recursive, referencing `descList` at `tagList < tagLTrace`). -/
def descLTrace : IndDesc where
  univParams := 2
  params := [
    (.sort (.succ (.param 0)), .succ (.succ (.param 0))),
    (.sort (.succ (.param 1)), .succ (.succ (.param 1))),
    (.pi (.var 1) (.pi (.var 1) (.pi (.var 3) (.sort .zero))),
      .imax (.succ (.param 0)) (.imax (.succ (.param 1)) (.imax (.succ (.param 0)) (.succ .zero))))
  ]
  indices := [
    (.var 2, .succ (.param 0)),
    (.app (.ind tagList [.param 1]) (.var 2), .succ (.param 1)),
    (.var 4, .succ (.param 0))
  ]
  resultLvl := .zero
  ctors := [
    { fields := [.plain (.var 2) (.succ (.param 0))],
      retIndices := [.var 0, .app (.ctor tagList 0 [.param 1]) (.var 2), .var 0] },
    { fields := [
        .plain (.var 2) (.succ (.param 0)),
        .plain (.var 3) (.succ (.param 0)),
        .plain (.var 4) (.succ (.param 0)),
        .plain (.var 4) (.succ (.param 1)),
        .plain (.app (.ind tagList [.param 1]) (.var 5)) (.succ (.param 1)),
        .plain (appList (.var 5) [.var 4, .var 1, .var 3]) .zero,
        .recField [] [.var 4, .var 1, .var 3]
      ],
      retIndices := [
        .var 6,
        appList (.ctor tagList 1 [.param 1]) [.var 8, .var 3, .var 2],
        .var 4
      ] }
  ]
  largeElim := false

theorem descLTraceArities : descLTrace.params.length = 3 ∧ descLTrace.indices.length = 3 := ⟨rfl, rfl⟩
theorem descLTraceCtorUnivOk : ∀ c, c ∈ descLTrace.ctors → CtorUnivOk descLTrace.resultLvl c.fields :=
  fun _ _ => .inl levelZeroAlwaysZero
theorem descLTraceLargeElimOk : LargeElimOk descLTrace := fun h => Bool.noConfusion h
theorem descLTraceWf : IndDescWf tagLTrace descLTrace :=
  ⟨rfl, rfl, rfl, rfl, descLTraceCtorUnivOk, descLTraceLargeElimOk⟩

/-- 15. `OrderedScale` (`00_c0_bootstrap.wenz`: `量|OrderedScale [u] (V : Type u) : Type u`,
    9 dependent fields referencing `descEq` at `tagEq < tagOrderedScale`). -/
def descOrderedScale : IndDesc :=
  let u1 : XingLevel := .succ (.param 0)
  let u2 : XingLevel := .succ u1
  { univParams := 1
    params := [(.sort u1, u2)]
    indices := []
    resultLvl := u1
    ctors := [{
      fields := [
        -- zero : V
        .plain (.var 0) u1,
        -- plus : V → V → V
        .plain (.pi (.var 1) (.pi (.var 2) (.var 3))) (.imax u1 (.imax u1 u1)),
        -- le : V → V → Prop
        .plain (.pi (.var 2) (.pi (.var 3) (.sort .zero))) (.imax u1 (.imax u1 (.succ .zero))),
        -- unit_one : V
        .plain (.var 3) u1,
        -- refl_le : ∀ (a : V), le a a
        .plain (.pi (.var 4) (appList (.var 2) [.var 0, .var 0])) (.imax u1 .zero),
        -- trans_le : ∀ (a b c : V), le a b → le b c → le a c
        .plain (.pi (.var 5) (.pi (.var 6) (.pi (.var 7)
          (.pi (appList (.var 5) [.var 2, .var 1])
            (.pi (appList (.var 6) [.var 2, .var 1])
              (appList (.var 7) [.var 4, .var 2])))))) .zero,
        -- zero_add : ∀ (a : V), Eq (u+1) V (plus zero a) a
        .plain (.pi (.var 6)
          (appList (.ind tagEq [u1]) [.var 7, appList (.var 5) [.var 6, .var 0], .var 0])) .zero,
        -- add_zero : ∀ (a : V), Eq (u+1) V (plus a zero) a
        .plain (.pi (.var 7)
          (appList (.ind tagEq [u1]) [.var 8, appList (.var 6) [.var 0, .var 7], .var 0])) .zero,
        -- plus_mono : ∀ (a b c d : V), le a b → le c d → le (plus a c) (plus b d)
        .plain (.pi (.var 8) (.pi (.var 9) (.pi (.var 10) (.pi (.var 11)
          (.pi (appList (.var 9) [.var 3, .var 2])
            (.pi (appList (.var 10) [.var 2, .var 1])
              (appList (.var 11)
                [appList (.var 12) [.var 5, .var 3],
                 appList (.var 12) [.var 4, .var 2]]))))))) .zero
      ]
      retIndices := []
    }]
    largeElim := true }

theorem descOrderedScaleArities :
    descOrderedScale.params.length = 1 ∧ descOrderedScale.indices.length = 0 := ⟨rfl, rfl⟩

theorem descOrderedScaleCtorUnivOk :
    ∀ c, c ∈ descOrderedScale.ctors → CtorUnivOk descOrderedScale.resultLvl c.fields := by
  intro c hc
  cases hc with
  | head =>
    refine .inr (fun f hf => ?_)
    cases hf with
    | head => exact levelLeqRefl (.succ (.param 0))
    | tail _ hf =>
      cases hf with
      | head =>
        intro val
        change imaxNat (val 0 + 1) (imaxNat (val 0 + 1) (val 0 + 1)) ≤ val 0 + 1
        change natMax (val 0 + 1) (natMax (val 0 + 1) (val 0 + 1)) ≤ val 0 + 1
        rw [natMaxIdem, natMaxIdem]
        exact Nat.le_refl _
      | tail _ hf =>
        cases hf with
        | head =>
          intro val
          change imaxNat (val 0 + 1) (imaxNat (val 0 + 1) 1) ≤ val 0 + 1
          change natMax (val 0 + 1) (natMax (val 0 + 1) 1) ≤ val 0 + 1
          rw [natMaxSuccOne, natMaxIdem]
          exact Nat.le_refl _
        | tail _ hf =>
          cases hf with
          | head => exact levelLeqRefl (.succ (.param 0))
          | tail _ hf =>
            cases hf with
            | head => exact fun _ => Nat.zero_le _
            | tail _ hf =>
              cases hf with
              | head => exact levelLeqZero _
              | tail _ hf =>
                cases hf with
                | head => exact levelLeqZero _
                | tail _ hf =>
                  cases hf with
                  | head => exact levelLeqZero _
                  | tail _ hf =>
                    cases hf with
                    | head => exact levelLeqZero _
                    | tail _ hf => exact nomatch hf
  | tail _ hc => exact nomatch hc

theorem descOrderedScaleLargeElimOk : LargeElimOk descOrderedScale :=
  fun _ => .inl (levelSuccNeverZero (.param 0))

theorem descOrderedScaleWf : IndDescWf tagOrderedScale descOrderedScale :=
  ⟨rfl, rfl, rfl, rfl, descOrderedScaleCtorUnivOk, descOrderedScaleLargeElimOk⟩

/-- Unified descriptive inductive environment containing all 15 flagship `wen-native` families
    at their stratified nominal tags `0..14`. -/
def wenCoreDescEnv : DescIndEnv
  | 0 => some descFalse
  | 1 => some descTrue
  | 2 => some descEq
  | 3 => some descBool
  | 4 => some descNat
  | 5 => some descAnd
  | 6 => some descOr
  | 7 => some descProd
  | 8 => some descSum
  | 9 => some descExists
  | 10 => some descSigma
  | 11 => some descList
  | 12 => some descTrace
  | 13 => some descLTrace
  | 14 => some descOrderedScale
  | _ => none

/-- All 15 flagship `wen-native` inductive declarations simultaneously satisfy `DescEnvWf`. -/
theorem wenCoreDescEnvWf : DescEnvWf wenCoreDescEnv := by
  intro tag d h
  match tag with
  | 0 => cases h; exact descFalseWf
  | 1 => cases h; exact descTrueWf
  | 2 => cases h; exact descEqWf
  | 3 => cases h; exact descBoolWf
  | 4 => cases h; exact descNatWf
  | 5 => cases h; exact descAndWf
  | 6 => cases h; exact descOrWf
  | 7 => cases h; exact descProdWf
  | 8 => cases h; exact descSumWf
  | 9 => cases h; exact descExistsWf
  | 10 => cases h; exact descSigmaWf
  | 11 => cases h; exact descListWf
  | 12 => cases h; exact descTraceWf
  | 13 => cases h; exact descLTraceWf
  | 14 => cases h; exact descOrderedScaleWf
  | _ + 15 => cases h

end Dao.Core.WenSemantics.XingDesc
