set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Unified Xing Dependent, Inductive and Local-let Metatheory

**Main theorem.** `uConvChurchRosser`: under closed signatures and well-formed inductive environments, convertible `UTm` terms have a common reduct up to level equivalence.

**Main theorem.** `uXingSubjectReduction`: under well-formed signatures, definitions, inductive environments, and contexts, one-step `β + ζ + ι + δ_local + δ_const` reduction preserves typing.

Constructive (`Init`-only, without `sorry` or `.injEq`) unification of `XingDependentMeta`
(`Pi`/`imax`/`Fix`/`WallMask`/universe polymorphism) and `XingInductiveMeta`
(`StrictPos`/`Ind`/`Ctor`/`Rec`/ι/`largeElim` gating) with **local `let`-transparent contexts**
matching `wen/crates/daoli-wen-li/src/check.rs` (`Ctx::bind` and `Ctx::define`):

1. **Universe Levels (`XingLevel`, `evalLevel`, `instLevel`, `LevelEq`, `levelNorm`):**
   `zero`, `param`, `succ`, `max`, `imax` with semantic equivalence, impredicative `imax u 0 ≡ 0`,
   `levelIsAlwaysZero`, and sound local normalization. `imaxZeroRight`, `imaxSuccRight`,
   `instLevelEval`, and `instLevelId` back the four `XingLevelBridge` general bridges.
2. **Four-Bit Monotonic Epistemic Wall Lattice (`WallMask`, `wallJoin`, `wallLe`, `wallOf`):**
   Exact 4-bit encoding matching `daoli-wen-ti/src/wall.rs` (`LI = 0`, `YAN = 1`, `YUAN = 2`,
   `WEN = 4`, `YUN = 8`). Proves lattice laws and monotonic taint preservation.
3. **Inductive Schema, Strict Positivity & Nominal Tag Separation (`IndTy`, `StrictPos`, `IndDecl`):**
   Proves `strictPosRejectsSelfInDom`, `strictPosRejectsNegArrow`, `instUnivPreservesStrictPos`,
   `canLargeElim`, and `equalShapeDistinctTagSeparated`.
4. **Unified Term Syntax (`UTm`), Local-`let` Contexts (`CtxEntry`), and Exact Algebra:**
   Covers `var`, `sort`, `const`, `ind`, `pi`, `lam`, `app`, `letBind`, `fix`, `ctor`, and `recTm`
   with `CtxEntry := bind ty | defn ty val` matching `check.rs`'s `Ctx::bind` / `Ctx::define`.
5. **Contextual Reduction (`UStep`, `UParStep`, `devCtx`, `UConv`) & Confluence:**
   Covers `β + ζ + ι + δ_local + δ_const` (never unfolding `fix` in conversion), proves:
   - `uParStepDiamond` (via generalized Takahashi triangle `uParStepTriangleGen` with `VarDevOk`)
   - `uConvChurchRosser`
   - `uConvSortInj`, `uConvPiInj`, `uConvIndInj`, `uConvCtorInj`
6. **Unified Dependent Typing (`UHasType`), Preservation & Wall Gating:**
   - `uWeakening`, `uSubstPreservesTyping`, `uInstUnivPreservesTyping`
   - `uWallTaintMonotonic` (plus `uWallTaintMonotonicExec` and `uWallLiPreserved`)
   - `uHasTypeValidType` (regularity), `uCtxConvBind` and `uCtxConvDefn` (context conversion)
   - `uXingSubjectReduction` (full `β + ζ + ι + δ_local + δ_const` preservation in one judgment)
   - `uLocalLetTransparencyWitness` (concrete derivation requiring local `let` unfolding in `UConv`,
     with explicit negative witness under syntactic-only `bind`)
   - `uFixInLiWallRefused` (non-vacuous witness that `fix` is refused outside `WallMask.yun`)
   - `posCounterexampleRejected`, `posCounterexampleDeltaRejected`, `posCounterexampleMutualRejected`,
     `posCounterexamplePosArrowRejected`, `sigDefCycleRejected` (regression witnesses rejecting
     the `Empty`-inhabitation counterexample and its bypasses)
7. **Computable Executable Reference Evaluator & Checker:**
   `uEvalStep`, `uWhnfFuel`, `uConvFuel`, `uInferFuel`, and soundness theorem `uWhnfFuelSound`
   connecting the fuel-bounded evaluator back to `USteps` and `UConv`.

## Honest Scope & Known Gaps

- **Consistency and normalization are not proved.** Subject reduction and confluence use only part
  of the well-formedness conditions, so they do not show that the conditions suffice. A
  constant with `tyOf` but no `defOf` counts as an axiom, and `SigWf` refuses it under the pure wall
  only. Rust's hidden items (body checked, never unfolded, allowed under the pure wall) have no
  counterpart here.
- **What the conditions are for.** `EnvWf` asks for closed fields, tag stratification
  (`allFieldsIndsLt`, against negative and mutual occurrences), the field universe bound
  (`CtorUnivOk`) and the large elimination gate (`LargeElimOk`). `EnvTypesWf` makes the field levels
  used there the real ones. `SigWf` asks that constants are declared in order (`SigDeclOrdered`),
  that none under the pure wall is opaque, and that unfolding cannot smuggle in a negative
  occurrence (`IndFieldsConstSafe`). `XingEnvBoundary` proves that without the universe bound,
  without the gate, or with acyclicity in place of the order, some constructor-less inductive type
  has a closed inhabitant.
- **Relation to Rust `daoli-wen-li`.** The shape and universe conditions are modelled on `inductive.rs`,
  which computes levels and the elimination flag itself, where this model states them as hypotheses.
  Declaration order is modelled on `law.rs` (`ForwardItemRef`), which keeps one order for constants and
  inductives together; `SigDeclOrdered` orders constants only. Rust also checks the number of level
  arguments of inductives, constructors and recursors, which the rules here do not (missing ones read
  as `0`), and it allows constant and field types with a non-`LI` taint, which `SigWf` and `EnvTypesWf`
  refuse. No equivalence or refinement is proved.
- **Function η-equivalence:** Rust `daoli-wen-li` includes function η-equivalence in conversion,
  whereas this Lean model (`UStep`/`UParStep`/`UConv`) does **not** include η-equivalence.
- **Inductive declarations are narrower than in Rust:** `IndEntry` has no parameters or indices, and
  field types are closed, so a field cannot depend on an earlier one.
- **The executable functions are sound for these rules, not complete:** `uWhnfFuel` has its theorem
  here, `uConvFuel` in `XingConvSound`, and `uInferFuel` in `XingInferSound`, where the signature, the
  inductive types and the context must be well formed. `uConvFuel` is proved to miss some convertible
  terms (`XingConvSound.uConvFuelMissesEqual`); completeness is proved for none of them.
-/

namespace Dao.Core.WenSemantics.XingUnifiedMeta

/-! ## 1. Rank-0 Structural Arithmetic, Boolean & List Helpers -/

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

private theorem congr4 {α β γ δ ε : Type} (f : α → β → γ → δ → ε)
    {a₁ a₂ : α} {b₁ b₂ : β} {c₁ c₂ : γ} {d₁ d₂ : δ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂) :
    f a₁ b₁ c₁ d₁ = f a₂ b₂ c₂ d₂ :=
  match ha, hb, hc, hd with
  | rfl, rfl, rfl, rfl => rfl

/-- Structural boolean `≤` on `Nat` (zero axioms). -/
def natBle : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | m + 1, n + 1 => natBle m n

/-- Structural boolean `<` on `Nat`. -/
def natBlt (m n : Nat) : Bool := natBle (m + 1) n

/-- Structural boolean `=` on `Nat`. -/
def natEqBool : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | m + 1, n + 1 => natEqBool m n

/-- Three-way comparison outcome for `natCmp`. -/
inductive NatCmp where
  | lt
  | eq
  | gt

/-- Structural three-way comparison on `Nat`. -/
def natCmp : Nat → Nat → NatCmp
  | 0, 0 => .eq
  | 0, _ + 1 => .lt
  | _ + 1, 0 => .gt
  | m + 1, n + 1 => natCmp m n

/-- Structural maximum on `Nat` (avoids `propext` from `Nat.max`). -/
def natMax : Nat → Nat → Nat
  | 0, b => b
  | a + 1, 0 => a + 1
  | a + 1, b + 1 => natMax a b + 1

/-- Impredicative maximum on natural universe levels (`imax a 0 = 0`, `imax a (b+1) = max a (b+1)`). -/
def imaxNat (a b : Nat) : Nat :=
  match b with
  | 0 => 0
  | b' + 1 => natMax a (b' + 1)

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

private theorem natEqBoolOfEq {m n : Nat} (h : m = n) : natEqBool m n = true := by
  rw [h]; exact natEqBoolRefl n

private theorem natEqBoolFalseOfLt : ∀ {m n : Nat}, m < n → natEqBool m n = false
  | 0, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, n + 1, h => by
    change natEqBool m n = false
    exact natEqBoolFalseOfLt (Nat.lt_of_succ_lt_succ h)

private theorem natEqBoolFalseOfGt : ∀ {m n : Nat}, n < m → natEqBool m n = false
  | 0, 0, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | 0, _ + 1, h => absurd h (Nat.not_lt_zero _)
  | m + 1, n + 1, h => by
    change natEqBool m n = false
    exact natEqBoolFalseOfGt (Nat.lt_of_succ_lt_succ h)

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

private theorem natAddSubRight : ∀ (m n : Nat), (m + n) - n = m
  | _, 0 => rfl
  | m, n + 1 => by
    rw [Nat.add_succ, Nat.succ_sub_succ]
    exact natAddSubRight m n

private theorem natMaxZeroRight : ∀ (a : Nat), natMax a 0 = a
  | 0 => rfl
  | _ + 1 => rfl

private theorem natMaxIdem : ∀ (a : Nat), natMax a a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (natMaxIdem a)

private theorem natMaxComm : ∀ (a b : Nat), natMax a b = natMax b a
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => congrArg Nat.succ (natMaxComm a b)

private theorem natMaxAssoc : ∀ (a b c : Nat), natMax (natMax a b) c = natMax a (natMax b c)
  | 0, _, _ => rfl
  | _ + 1, 0, _ => rfl
  | _ + 1, _ + 1, 0 => rfl
  | a + 1, b + 1, c + 1 => congrArg Nat.succ (natMaxAssoc a b c)

private theorem imaxNatZeroLeft : ∀ (b : Nat), imaxNat 0 b = b
  | 0 => rfl
  | _ + 1 => rfl

private theorem imaxNatIdem : ∀ (a : Nat), imaxNat a a = a
  | 0 => rfl
  | a + 1 => natMaxIdem (a + 1)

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

private theorem listAppendNil {α : Type} : ∀ (xs : List α), xs ++ [] = xs
  | [] => rfl
  | x :: xs => congrArg (List.cons x) (listAppendNil xs)

private theorem listAppendAssoc {α : Type} :
    ∀ (xs ys zs : List α), (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
  | [], _, _ => rfl
  | x :: xs, ys, zs => congrArg (List.cons x) (listAppendAssoc xs ys zs)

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

private theorem listReverseAuxAppend {α : Type} :
    ∀ (xs ys zs : List α), List.reverseAux xs (ys ++ zs) = List.reverseAux xs ys ++ zs
  | [], _, _ => rfl
  | x :: xs, ys, zs => listReverseAuxAppend xs (x :: ys) zs

private theorem listReverseConsClean {α : Type} (x : α) (xs : List α) :
    (x :: xs).reverse = xs.reverse ++ [x] := by
  change List.reverseAux xs [x] = List.reverseAux xs [] ++ [x]
  exact listReverseAuxAppend xs [] [x]

private theorem listMapAppend {α β : Type} (f : α → β) :
    ∀ (xs ys : List α), (xs ++ ys).map f = xs.map f ++ ys.map f
  | [], _ => rfl
  | _ :: xs, ys => congrArg (List.cons _) (listMapAppend f xs ys)

/-! ## 2. Universe Levels (`XingLevel`, `evalLevel`, `instLevel`, `LevelEq`, `levelNorm`) -/

/-- Universe level syntax matching `daoli-wen-li/src/level.rs`. -/
inductive XingLevel where
  | zero
  | param (idx : Nat)
  | succ (lvl : XingLevel)
  | max (lhs rhs : XingLevel)
  | imax (lhs rhs : XingLevel)

/-- Semantic evaluation of a universe level under a parameter valuation. -/
def evalLevel (val : Nat → Nat) : XingLevel → Nat
  | .zero => 0
  | .param p => val p
  | .succ l => evalLevel val l + 1
  | .max a b => natMax (evalLevel val a) (evalLevel val b)
  | .imax a b => imaxNat (evalLevel val a) (evalLevel val b)

/-- Simultaneous universe parameter substitution. -/
def instLevel (sub : Nat → XingLevel) : XingLevel → XingLevel
  | .zero => .zero
  | .param p => sub p
  | .succ l => .succ (instLevel sub l)
  | .max a b => .max (instLevel sub a) (instLevel sub b)
  | .imax a b => .imax (instLevel sub a) (instLevel sub b)

/-- Lookup in a finite universe instantiation list (defaults to `.zero`). -/
def levelAt : List XingLevel → Nat → XingLevel
  | [], _ => .zero
  | l :: _, 0 => l
  | _ :: ls, k + 1 => levelAt ls k

/-- Semantic equality across all parameter valuations. -/
def LevelEq (a b : XingLevel) : Prop :=
  ∀ val : Nat → Nat, evalLevel val a = evalLevel val b

/-- A universe level is semantically always `0` (`Prop`). -/
def levelIsAlwaysZero (l : XingLevel) : Prop :=
  ∀ val : Nat → Nat, evalLevel val l = 0

/-- Semantic order on universe levels (`level_leq` in `level.rs`). -/
def levelLeq (a b : XingLevel) : Prop :=
  ∀ val : Nat → Nat, Nat.le (evalLevel val a) (evalLevel val b)

/-- A universe level that is `0` (`Prop`) under no valuation (`!level_can_be_zero` in `level.rs`). -/
def levelNeverZero (l : XingLevel) : Prop :=
  ∀ val : Nat → Nat, evalLevel val l = 0 → False

/-- Syntactic conservative check for always-zero (`Prop`) levels. -/
def isZeroSyn : XingLevel → Bool
  | .zero => true
  | .imax _ b => isZeroSyn b
  | .max a b => isZeroSyn a && isZeroSyn b
  | .succ _ => false
  | .param _ => false

theorem isZeroSynSound : ∀ {l : XingLevel}, isZeroSyn l = true → levelIsAlwaysZero l
  | .zero, _, _ => rfl
  | .succ _, h, _ => Bool.noConfusion h
  | .param _, h, _ => Bool.noConfusion h
  | .max a b, h, val => by
    have ⟨ha, hb⟩ := boolAndTrue h
    change natMax (evalLevel val a) (evalLevel val b) = 0
    rw [isZeroSynSound ha val, isZeroSynSound hb val]
    rfl
  | .imax a b, h, val => by
    change imaxNat (evalLevel val a) (evalLevel val b) = 0
    rw [isZeroSynSound (l := b) h val]
    rfl

/-- Pointwise universe-level list equality modulo `LevelEq`. -/
inductive LevelListEq : List XingLevel → List XingLevel → Prop where
  | nil : LevelListEq [] []
  | cons {a b : XingLevel} {as bs : List XingLevel} :
      LevelEq a b → LevelListEq as bs → LevelListEq (a :: as) (b :: bs)

/-- Structural boolean equality on `XingLevel`. -/
def levelEqBool : XingLevel → XingLevel → Bool
  | .zero, .zero => true
  | .param p, .param q => natEqBool p q
  | .succ a, .succ b => levelEqBool a b
  | .max a₁ b₁, .max a₂ b₂ => levelEqBool a₁ a₂ && levelEqBool b₁ b₂
  | .imax a₁ b₁, .imax a₂ b₂ => levelEqBool a₁ a₂ && levelEqBool b₁ b₂
  | _, _ => false

private theorem levelEqBoolSound : ∀ {a b : XingLevel}, levelEqBool a b = true → a = b
  | .zero, .zero, _ => rfl
  | .param p, .param q, h => congrArg XingLevel.param (natEqBoolTrue h)
  | .succ a, .succ b, h => congrArg XingLevel.succ (levelEqBoolSound h)
  | .max a₁ b₁, .max a₂ b₂, h =>
    have ⟨h1, h2⟩ := boolAndTrue h
    congr2 XingLevel.max (levelEqBoolSound h1) (levelEqBoolSound h2)
  | .imax a₁ b₁, .imax a₂ b₂, h =>
    have ⟨h1, h2⟩ := boolAndTrue h
    congr2 XingLevel.imax (levelEqBoolSound h1) (levelEqBoolSound h2)
  | .zero, .param _, h => Bool.noConfusion h
  | .zero, .succ _, h => Bool.noConfusion h
  | .zero, .max _ _, h => Bool.noConfusion h
  | .zero, .imax _ _, h => Bool.noConfusion h
  | .param _, .zero, h => Bool.noConfusion h
  | .param _, .succ _, h => Bool.noConfusion h
  | .param _, .max _ _, h => Bool.noConfusion h
  | .param _, .imax _ _, h => Bool.noConfusion h
  | .succ _, .zero, h => Bool.noConfusion h
  | .succ _, .param _, h => Bool.noConfusion h
  | .succ _, .max _ _, h => Bool.noConfusion h
  | .succ _, .imax _ _, h => Bool.noConfusion h
  | .max _ _, .zero, h => Bool.noConfusion h
  | .max _ _, .param _, h => Bool.noConfusion h
  | .max _ _, .succ _, h => Bool.noConfusion h
  | .max _ _, .imax _ _, h => Bool.noConfusion h
  | .imax _ _, .zero, h => Bool.noConfusion h
  | .imax _ _, .param _, h => Bool.noConfusion h
  | .imax _ _, .succ _, h => Bool.noConfusion h
  | .imax _ _, .max _ _, h => Bool.noConfusion h

theorem levelEqRefl (a : XingLevel) : LevelEq a a := fun _ => rfl
theorem levelEqSymm {a b : XingLevel} (h : LevelEq a b) : LevelEq b a := fun v => (h v).symm
theorem levelEqTrans {a b c : XingLevel} (h1 : LevelEq a b) (h2 : LevelEq b c) : LevelEq a c :=
  fun v => (h1 v).trans (h2 v)
theorem levelEqSucc {a b : XingLevel} (h : LevelEq a b) : LevelEq (.succ a) (.succ b) :=
  fun v => congrArg Nat.succ (h v)
theorem levelEqMax {a₁ a₂ b₁ b₂ : XingLevel} (ha : LevelEq a₁ a₂) (hb : LevelEq b₁ b₂) :
    LevelEq (.max a₁ b₁) (.max a₂ b₂) :=
  fun v => congr2 natMax (ha v) (hb v)
theorem levelEqImax {a₁ a₂ b₁ b₂ : XingLevel} (ha : LevelEq a₁ a₂) (hb : LevelEq b₁ b₂) :
    LevelEq (.imax a₁ b₁) (.imax a₂ b₂) :=
  fun v => congr2 imaxNat (ha v) (hb v)

theorem instLevelEval (val : Nat → Nat) (sub : Nat → XingLevel) :
    ∀ (l : XingLevel), evalLevel val (instLevel sub l) = evalLevel (fun p => evalLevel val (sub p)) l
  | .zero => rfl
  | .param _ => rfl
  | .succ l => congrArg Nat.succ (instLevelEval val sub l)
  | .max a b => congr2 natMax (instLevelEval val sub a) (instLevelEval val sub b)
  | .imax a b => congr2 imaxNat (instLevelEval val sub a) (instLevelEval val sub b)

theorem instLevelId : ∀ (l : XingLevel), instLevel XingLevel.param l = l
  | .zero => rfl
  | .param _ => rfl
  | .succ l => congrArg XingLevel.succ (instLevelId l)
  | .max a b => congr2 XingLevel.max (instLevelId a) (instLevelId b)
  | .imax a b => congr2 XingLevel.imax (instLevelId a) (instLevelId b)

theorem instLevelComp (s₁ s₂ : Nat → XingLevel) :
    ∀ (l : XingLevel),
      instLevel s₂ (instLevel s₁ l) = instLevel (fun p => instLevel s₂ (s₁ p)) l
  | .zero => rfl
  | .param _ => rfl
  | .succ l => congrArg XingLevel.succ (instLevelComp s₁ s₂ l)
  | .max a b => congr2 XingLevel.max (instLevelComp s₁ s₂ a) (instLevelComp s₁ s₂ b)
  | .imax a b => congr2 XingLevel.imax (instLevelComp s₁ s₂ a) (instLevelComp s₁ s₂ b)

theorem instLevelCongr {s₁ s₂ : Nat → XingLevel} (h : ∀ p, LevelEq (s₁ p) (s₂ p)) :
    ∀ (l : XingLevel), LevelEq (instLevel s₁ l) (instLevel s₂ l) := by
  intro l val
  rw [instLevelEval val s₁ l, instLevelEval val s₂ l]
  have hgen : ∀ (l' : XingLevel) (v₁ v₂ : Nat → Nat),
      (∀ p, v₁ p = v₂ p) → evalLevel v₁ l' = evalLevel v₂ l' := by
    intro l'
    induction l' with
    | zero => intro _ _ _; rfl
    | param p => intro _ _ hv; exact hv p
    | succ a ih => intro v₁ v₂ hv; exact congrArg Nat.succ (ih v₁ v₂ hv)
    | max a b iha ihb => intro v₁ v₂ hv; exact congr2 natMax (iha v₁ v₂ hv) (ihb v₁ v₂ hv)
    | imax a b iha ihb => intro v₁ v₂ hv; exact congr2 imaxNat (iha v₁ v₂ hv) (ihb v₁ v₂ hv)
  exact hgen l _ _ (fun p => h p val)

theorem instLevelZeroPreserved (sub : Nat → XingLevel) {l : XingLevel}
    (h : levelIsAlwaysZero l) : levelIsAlwaysZero (instLevel sub l) := by
  intro val
  rw [instLevelEval val sub l]
  exact h (fun p => evalLevel val (sub p))

theorem levelAtMap (sub : Nat → XingLevel) :
    ∀ (ls : List XingLevel) (p : Nat),
      levelAt (ls.map (instLevel sub)) p = instLevel sub (levelAt ls p)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ls, k + 1 => levelAtMap sub ls k

theorem levelListEqRefl : ∀ (ls : List XingLevel), LevelListEq ls ls
  | [] => .nil
  | l :: ls => .cons (levelEqRefl l) (levelListEqRefl ls)

theorem levelListEqSymm : ∀ {ls₁ ls₂ : List XingLevel}, LevelListEq ls₁ ls₂ → LevelListEq ls₂ ls₁
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (levelEqSymm h) (levelListEqSymm hs)

theorem levelListEqTrans :
    ∀ {ls₁ ls₂ ls₃ : List XingLevel}, LevelListEq ls₁ ls₂ → LevelListEq ls₂ ls₃ → LevelListEq ls₁ ls₃
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h1 hs1, .cons h2 hs2 => .cons (levelEqTrans h1 h2) (levelListEqTrans hs1 hs2)

theorem levelListEqLen : ∀ {ls₁ ls₂ : List XingLevel}, LevelListEq ls₁ ls₂ → ls₁.length = ls₂.length
  | _, _, .nil => rfl
  | _, _, .cons _ hs => congrArg Nat.succ (levelListEqLen hs)

theorem levelListEqAt :
    ∀ {ls₁ ls₂ : List XingLevel}, LevelListEq ls₁ ls₂ → ∀ p, LevelEq (levelAt ls₁ p) (levelAt ls₂ p)
  | _, _, .nil, _ => levelEqRefl .zero
  | _, _, .cons h _, 0 => h
  | _, _, .cons _ hs, p + 1 => levelListEqAt hs p

theorem levelListEqMap (sub : Nat → XingLevel) :
    ∀ {ls₁ ls₂ : List XingLevel}, LevelListEq ls₁ ls₂ →
      LevelListEq (ls₁.map (instLevel sub)) (ls₂.map (instLevel sub))
  | _, _, .nil => .nil
  | _, _, .cons h hs =>
    .cons (fun val => by
      rw [instLevelEval val sub _, instLevelEval val sub _]
      exact h (fun p => evalLevel val (sub p)))
    (levelListEqMap sub hs)

theorem imaxZeroRight (a : XingLevel) : LevelEq (.imax a .zero) .zero := fun _ => rfl

theorem imaxSuccRight (a b : XingLevel) : LevelEq (.imax a (.succ b)) (.max a (.succ b)) :=
  fun _ => rfl

private def normMax (a b : XingLevel) : XingLevel :=
  match a with
  | .zero => b
  | _ =>
    match b with
    | .zero => a
    | _ =>
      match levelEqBool a b with
      | true => b
      | false => .max a b

private theorem normMaxSound (a b : XingLevel) : LevelEq (normMax a b) (.max a b) := by
  intro val
  cases a with
  | zero => rfl
  | param _ | succ _ | max _ _ | imax _ _ =>
    cases b with
    | zero => exact (natMaxZeroRight _).symm
    | param _ | succ _ | max _ _ | imax _ _ =>
      unfold normMax
      cases he : levelEqBool _ _ with
      | false => rfl
      | true =>
        rw [levelEqBoolSound he]
        exact (natMaxIdem _).symm

/-- Sound local universe normalization matching `daoli-wen-li/src/level.rs`. -/
def levelNorm : XingLevel → XingLevel
  | .zero => .zero
  | .param p => .param p
  | .succ a => .succ (levelNorm a)
  | .max a b => normMax (levelNorm a) (levelNorm b)
  | .imax a b =>
    let na := levelNorm a
    let nb := levelNorm b
    match nb with
    | .zero => .zero
    | .succ _ => normMax na nb
    | _ =>
      match na with
      | .zero => nb
      | _ =>
        match levelEqBool na nb with
        | true => nb
        | false => .imax na nb

theorem levelNormSound : ∀ (l : XingLevel), LevelEq (levelNorm l) l
  | .zero => levelEqRefl .zero
  | .param p => levelEqRefl (.param p)
  | .succ a => levelEqSucc (levelNormSound a)
  | .max a b => levelEqTrans (normMaxSound (levelNorm a) (levelNorm b))
      (levelEqMax (levelNormSound a) (levelNormSound b))
  | .imax a b => by
    have iha := levelNormSound a
    have ihb := levelNormSound b
    have hstep : ∀ (na nb : XingLevel),
        LevelEq (match nb with
          | .zero => .zero
          | .succ _ => normMax na nb
          | _ =>
            match na with
            | .zero => nb
            | _ =>
              match levelEqBool na nb with
              | true => nb
              | false => .imax na nb) (.imax na nb) := by
      intro na nb val
      cases nb with
      | zero => rfl
      | succ b' => exact normMaxSound na (.succ b') val
      | param _ | max _ _ | imax _ _ =>
        cases na with
        | zero => exact (imaxNatZeroLeft _).symm
        | param _ | succ _ | max _ _ | imax _ _ =>
          cases he : levelEqBool _ _ with
          | false => rfl
          | true =>
            rw [levelEqBoolSound he]
            exact (imaxNatIdem _).symm
    exact levelEqTrans (hstep (levelNorm a) (levelNorm b)) (levelEqImax iha ihb)

/-- Structural level equality check after normalization (used in `uConvFuel`). -/
def levelEqNormBool (a b : XingLevel) : Bool :=
  levelEqBool (levelNorm a) (levelNorm b)

theorem levelEqNormBoolSound {a b : XingLevel} (h : levelEqNormBool a b = true) :
    LevelEq a b :=
  have heq : levelNorm a = levelNorm b := levelEqBoolSound h
  levelEqTrans (levelEqSymm (levelNormSound a))
    (fun val => (congrArg (evalLevel val) heq).trans (levelNormSound b val))

def levelListEqNormBool : List XingLevel → List XingLevel → Bool
  | [], [] => true
  | a :: as, b :: bs => levelEqNormBool a b && levelListEqNormBool as bs
  | _, _ => false

theorem levelListEqNormBoolSound :
    ∀ {as bs : List XingLevel}, levelListEqNormBool as bs = true → LevelListEq as bs
  | [], [], _ => .nil
  | _ :: _, [], h => Bool.noConfusion h
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, _ :: _, h =>
    have ⟨h1, h2⟩ := boolAndTrue h
    .cons (levelEqNormBoolSound h1) (levelListEqNormBoolSound h2)

/-! ## 3. Four-Bit Monotonic Epistemic Wall Lattice (`WallMask`) -/

/-- Four-bit orthogonal epistemic taint mask (`LI` is all `false`, i.e. `0`). -/
structure WallMask where
  yan  : Bool
  yuan : Bool
  wen  : Bool
  yun  : Bool

def WallMask.li : WallMask := ⟨false, false, false, false⟩
def WallMask.yanBit : WallMask := ⟨true, false, false, false⟩
def WallMask.yuanBit : WallMask := ⟨false, true, false, false⟩
def WallMask.wenBit : WallMask := ⟨false, false, true, false⟩
def WallMask.yunBit : WallMask := ⟨false, false, false, true⟩

/-- Exact 4-bit encoding matching `daoli-wen-ti/src/wall.rs`. -/
def wallMaskToBits (w : WallMask) : Nat :=
  (match w.yan  with | true => 1 | false => 0) +
  (match w.yuan with | true => 2 | false => 0) +
  (match w.wen  with | true => 4 | false => 0) +
  (match w.yun  with | true => 8 | false => 0)

def wallJoin (a b : WallMask) : WallMask :=
  ⟨Bool.or a.yan b.yan, Bool.or a.yuan b.yuan, Bool.or a.wen b.wen, Bool.or a.yun b.yun⟩

def boolLe (a b : Bool) : Prop := a = true → b = true

def wallLe (a b : WallMask) : Prop :=
  boolLe a.yan b.yan ∧ boolLe a.yuan b.yuan ∧ boolLe a.wen b.wen ∧ boolLe a.yun b.yun

def wallLeBool (a b : WallMask) : Bool :=
  (!a.yan || b.yan) && (!a.yuan || b.yuan) && (!a.wen || b.wen) && (!a.yun || b.yun)

private theorem boolLeOfImpBool {a b : Bool} (h : (!a || b) = true) : boolLe a b := by
  cases a <;> cases b
  · intro hx; exact Bool.noConfusion hx
  · intro hx; exact Bool.noConfusion hx
  · exact Bool.noConfusion h
  · intro _; rfl

theorem wallLeBoolSound {a b : WallMask} (h : wallLeBool a b = true) : wallLe a b :=
  have ⟨h123, h4⟩ := boolAndTrue h
  have ⟨h12, h3⟩ := boolAndTrue h123
  have ⟨h1, h2⟩ := boolAndTrue h12
  ⟨boolLeOfImpBool h1, boolLeOfImpBool h2, boolLeOfImpBool h3, boolLeOfImpBool h4⟩

private theorem wallMaskExt {a b : WallMask}
    (h1 : a.yan = b.yan) (h2 : a.yuan = b.yuan) (h3 : a.wen = b.wen) (h4 : a.yun = b.yun) :
    a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; cases h4; rfl

private theorem boolLeAntisymm {x y : Bool} (h1 : boolLe x y) (h2 : boolLe y x) : x = y := by
  cases x <;> cases y
  · rfl
  · exact h2 rfl
  · exact (h1 rfl).symm
  · rfl

private theorem boolLeOrLeft (x y : Bool) : boolLe x (Bool.or x y) := by
  cases x <;> cases y <;> intro h <;> first | rfl | exact Bool.noConfusion h

private theorem boolLeOrRight (x y : Bool) : boolLe y (Bool.or x y) := by
  cases x <;> cases y <;> intro h <;> first | rfl | exact Bool.noConfusion h

private theorem boolOrMono {x₁ x₂ y₁ y₂ : Bool} (hx : boolLe x₁ x₂) (hy : boolLe y₁ y₂) :
    boolLe (Bool.or x₁ y₁) (Bool.or x₂ y₂) := by
  cases x₁ <;> cases y₁
  · intro h; exact Bool.noConfusion h
  · intro _; rw [hy rfl]; cases x₂ <;> rfl
  · intro _; rw [hx rfl]; rfl
  · intro _; rw [hx rfl]; rfl

private theorem boolOrLub {x y z : Bool} (hx : boolLe x z) (hy : boolLe y z) :
    boolLe (Bool.or x y) z := by
  cases x <;> cases y
  · intro h; exact Bool.noConfusion h
  · intro _; exact hy rfl
  · intro _; exact hx rfl
  · intro _; exact hx rfl

private theorem boolOrComm (x y : Bool) : Bool.or x y = Bool.or y x := by cases x <;> cases y <;> rfl
private theorem boolOrAssoc (x y z : Bool) : Bool.or (Bool.or x y) z = Bool.or x (Bool.or y z) := by
  cases x <;> cases y <;> cases z <;> rfl
private theorem boolOrFalseLeft (x : Bool) : Bool.or false x = x := by cases x <;> rfl

theorem wallJoinComm (a b : WallMask) : wallJoin a b = wallJoin b a :=
  wallMaskExt (boolOrComm a.yan b.yan) (boolOrComm a.yuan b.yuan)
    (boolOrComm a.wen b.wen) (boolOrComm a.yun b.yun)

theorem wallJoinAssoc (a b c : WallMask) :
    wallJoin (wallJoin a b) c = wallJoin a (wallJoin b c) :=
  wallMaskExt (boolOrAssoc a.yan b.yan c.yan) (boolOrAssoc a.yuan b.yuan c.yuan)
    (boolOrAssoc a.wen b.wen c.wen) (boolOrAssoc a.yun b.yun c.yun)

theorem wallLeRefl (a : WallMask) : wallLe a a :=
  ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩

theorem wallLeTrans {a b c : WallMask} (h1 : wallLe a b) (h2 : wallLe b c) : wallLe a c :=
  ⟨fun h => h2.1 (h1.1 h), fun h => h2.2.1 (h1.2.1 h),
   fun h => h2.2.2.1 (h1.2.2.1 h), fun h => h2.2.2.2 (h1.2.2.2 h)⟩

theorem wallLeAntisymm {a b : WallMask} (h1 : wallLe a b) (h2 : wallLe b a) : a = b :=
  wallMaskExt (boolLeAntisymm h1.1 h2.1) (boolLeAntisymm h1.2.1 h2.2.1)
    (boolLeAntisymm h1.2.2.1 h2.2.2.1) (boolLeAntisymm h1.2.2.2 h2.2.2.2)

theorem wallLeLi (a : WallMask) : wallLe WallMask.li a :=
  ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h,
   fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

theorem wallLeJoinLeft (a b : WallMask) : wallLe a (wallJoin a b) :=
  ⟨boolLeOrLeft a.yan b.yan, boolLeOrLeft a.yuan b.yuan,
   boolLeOrLeft a.wen b.wen, boolLeOrLeft a.yun b.yun⟩

theorem wallLeJoinRight (a b : WallMask) : wallLe b (wallJoin a b) :=
  ⟨boolLeOrRight a.yan b.yan, boolLeOrRight a.yuan b.yuan,
   boolLeOrRight a.wen b.wen, boolLeOrRight a.yun b.yun⟩

theorem wallJoinLub {a b c : WallMask} (ha : wallLe a c) (hb : wallLe b c) :
    wallLe (wallJoin a b) c :=
  ⟨boolOrLub ha.1 hb.1, boolOrLub ha.2.1 hb.2.1,
   boolOrLub ha.2.2.1 hb.2.2.1, boolOrLub ha.2.2.2 hb.2.2.2⟩

theorem wallJoinMono {a₁ a₂ b₁ b₂ : WallMask} (ha : wallLe a₁ a₂) (hb : wallLe b₁ b₂) :
    wallLe (wallJoin a₁ b₁) (wallJoin a₂ b₂) :=
  ⟨boolOrMono ha.1 hb.1, boolOrMono ha.2.1 hb.2.1,
   boolOrMono ha.2.2.1 hb.2.2.1, boolOrMono ha.2.2.2 hb.2.2.2⟩

/-! ## 4. Inductive Schema, Strict Positivity & Nominal Tag Separation -/

/-- Type expressions appearing inside `Ind.ctor_tys` (including `selfInd`). -/
inductive IndTy where
  | sort (lvl : XingLevel)
  | var (idx : Nat)
  | selfInd
  | base (id : Nat)
  | pi (dom cod : IndTy)
  | app (fn arg : IndTy)

def mkIndApps : IndTy → List IndTy → IndTy
  | fn, [] => fn
  | fn, a :: as => mkIndApps (.app fn a) as

def mentionsSelf : IndTy → Bool
  | .sort _ => false
  | .var _ => false
  | .selfInd => true
  | .base _ => false
  | .pi d c => mentionsSelf d || mentionsSelf c
  | .app f a => mentionsSelf f || mentionsSelf a

def allClean : List IndTy → Bool
  | [] => true
  | a :: as => (!mentionsSelf a) && allClean as

def instUnivIndTy (sub : Nat → XingLevel) : IndTy → IndTy
  | .sort l => .sort (instLevel sub l)
  | .var k => .var k
  | .selfInd => .selfInd
  | .base id => .base id
  | .pi d c => .pi (instUnivIndTy sub d) (instUnivIndTy sub c)
  | .app f a => .app (instUnivIndTy sub f) (instUnivIndTy sub a)

theorem instUnivIndTyMentionsSelf (sub : Nat → XingLevel) :
    ∀ t : IndTy, mentionsSelf (instUnivIndTy sub t) = mentionsSelf t
  | .sort _ => rfl
  | .var _ => rfl
  | .selfInd => rfl
  | .base _ => rfl
  | .pi d c => congr2 Bool.or (instUnivIndTyMentionsSelf sub d) (instUnivIndTyMentionsSelf sub c)
  | .app f a => congr2 Bool.or (instUnivIndTyMentionsSelf sub f) (instUnivIndTyMentionsSelf sub a)

theorem instUnivMkIndApps (sub : Nat → XingLevel) (fn : IndTy) :
    ∀ xs : List IndTy,
      instUnivIndTy sub (mkIndApps fn xs) =
      mkIndApps (instUnivIndTy sub fn) (xs.map (instUnivIndTy sub))
  | [] => rfl
  | x :: xs => instUnivMkIndApps sub (.app fn x) xs

theorem instUnivAllClean (sub : Nat → XingLevel) :
    ∀ xs : List IndTy, allClean (xs.map (instUnivIndTy sub)) = allClean xs
  | [] => rfl
  | x :: xs =>
    congr2 Bool.and
      (congrArg Bool.not (instUnivIndTyMentionsSelf sub x))
      (instUnivAllClean sub xs)

/-- Strict positivity predicate modelled on `daoli-wen-li/src/inductive.rs`, but weaker: at a
    self-reference it does not require the parameter arguments to be the constructor's own
    parameter variables, which Rust does (`literal_params`). -/
inductive StrictPos (nArgs : Nat) : IndTy → Prop where
  | nonRec (t : IndTy) (h : mentionsSelf t = false) : StrictPos nArgs t
  | selfApp (args : List IndTy) (hlen : args.length = nArgs) (hclean : allClean args = true) :
      StrictPos nArgs (mkIndApps .selfInd args)
  | posArrow (dom cod : IndTy) (hdom : mentionsSelf dom = false) (hcod : StrictPos nArgs cod) :
      StrictPos nArgs (.pi dom cod)

private theorem mkIndAppsNotPi : ∀ (fn : IndTy) (args : List IndTy),
    (match fn with | .pi _ _ => false | _ => true) = true →
    ∀ d c : IndTy, mkIndApps fn args ≠ .pi d c
  | .pi _ _, _, hfn, _, _, _ => Bool.noConfusion hfn
  | .sort _, [], _, _, _, h => IndTy.noConfusion h
  | .var _, [], _, _, _, h => IndTy.noConfusion h
  | .selfInd, [], _, _, _, h => IndTy.noConfusion h
  | .base _, [], _, _, _, h => IndTy.noConfusion h
  | .app _ _, [], _, _, _, h => IndTy.noConfusion h
  | .sort _, a :: as, _, d, c, h => mkIndAppsNotPi (.app (.sort _) a) as rfl d c h
  | .var _, a :: as, _, d, c, h => mkIndAppsNotPi (.app (.var _) a) as rfl d c h
  | .selfInd, a :: as, _, d, c, h => mkIndAppsNotPi (.app .selfInd a) as rfl d c h
  | .base _, a :: as, _, d, c, h => mkIndAppsNotPi (.app (.base _) a) as rfl d c h
  | .app _ _, a :: as, _, d, c, h => mkIndAppsNotPi (.app (.app _ _) a) as rfl d c h

theorem strictPosRejectsSelfInDom {nArgs : Nat} {dom cod : IndTy}
    (hdom : mentionsSelf dom = true) : ¬ StrictPos nArgs (.pi dom cod) := by
  intro hp
  have aux : ∀ t : IndTy, StrictPos nArgs t → t = .pi dom cod → False := by
    intro t ht
    cases ht with
    | nonRec _ hclean =>
      intro heq; rw [heq] at hclean
      have ⟨hf, _⟩ := boolOrFalse hclean
      rw [hdom] at hf; exact Bool.noConfusion hf
    | selfApp args _ _ => intro heq; exact mkIndAppsNotPi .selfInd args rfl dom cod heq
    | posArrow d _ hd _ =>
      intro heq
      have hdeq : d = dom := congrArg (fun u => match u with | .pi x _ => x | _ => dom) heq
      rw [hdeq, hdom] at hd; exact Bool.noConfusion hd
  exact aux (.pi dom cod) hp rfl

theorem strictPosRejectsNegArrow :
    ¬ StrictPos 0 (.pi (.pi .selfInd (.base 0)) .selfInd) :=
  strictPosRejectsSelfInDom rfl

theorem instUnivPreservesStrictPos (sub : Nat → XingLevel) {nArgs : Nat} {t : IndTy}
    (h : StrictPos nArgs t) : StrictPos nArgs (instUnivIndTy sub t) := by
  induction h with
  | nonRec u hu =>
    apply StrictPos.nonRec; rw [instUnivIndTyMentionsSelf sub u]; exact hu
  | selfApp xs hlen hclean =>
    rw [instUnivMkIndApps sub .selfInd xs]
    apply StrictPos.selfApp (xs.map (instUnivIndTy sub))
    · rw [listMapLen]; exact hlen
    · rw [instUnivAllClean]; exact hclean
  | posArrow dom _ hdom _ ih =>
    apply StrictPos.posArrow
    · rw [instUnivIndTyMentionsSelf sub dom]; exact hdom
    · exact ih

/-- Simplified large-elimination gate on `IndDecl`. It agrees with `daoli-wen-li/src/inductive.rs`
    when the arity level is syntactically zero or can never be zero. For a level that is zero only
    under some assignments (e.g. `param u`) this returns `true`, while Rust refuses when there are two
    or more constructors, or one constructor with a non-`Prop` field. The typing rules do not use it;
    the condition on environments is `LargeElimOk`. -/
def canLargeElim (arityLvl : XingLevel) (ctorCount : Nat) (singletonAllProp : Bool) : Bool :=
  match isZeroSyn arityLvl with
  | false => true
  | true =>
    match ctorCount with
    | 0 => true
    | 1 => singletonAllProp
    | _ + 2 => false

/-- Inductive declaration with nominal `tag` separation. -/
structure IndDecl where
  tag : Nat
  numParams : Nat
  arity : IndTy
  arityLvl : XingLevel
  ctorTys : List IndTy
  largeElim : Bool

theorem equalShapeDistinctTagSeparated (d₁ d₂ : IndDecl)
    (_hParams : d₁.numParams = d₂.numParams)
    (_hArity : d₁.arity = d₂.arity)
    (_hCtors : d₁.ctorTys = d₂.ctorTys)
    (hTag : d₁.tag ≠ d₂.tag) : d₁ ≠ d₂ :=
  fun h => hTag (congrArg IndDecl.tag h)

/-! ## 5. Unified `Xing` Terms (`UTm`), Local-`let` Contexts & Exact Algebra -/

/-- Unified de Bruijn term calculus combining `XingDependentMeta` (`sort`, `var`, `const`,
    `pi`, `lam`, `app`, `letBind`, `fix`) and `XingInductiveMeta` (`ind`, `ctor`, `recTm`). -/
inductive UTm where
  | var (idx : Nat)
  | sort (lvl : XingLevel)
  | const (id : Nat) (lvls : List XingLevel)
  | ind (tag : Nat) (lvls : List XingLevel)
  | pi (dom cod : UTm)
  | lam (dom body : UTm)
  | app (fn arg : UTm)
  | letBind (ty val body : UTm)
  | fix (ty body : UTm)
  | ctor (tag ctorIdx : Nat) (lvls : List XingLevel) (args : List UTm)
  | recTm (tag : Nat) (motiveLvl : XingLevel) (lvls : List XingLevel)
          (motive : UTm) (minors : List UTm) (major : UTm)

/-- Local `let`-transparent context entry matching `daoli-wen-li/src/check.rs`:
    `bind` corresponds to `Ctx::bind(ty)`, `defn` corresponds to `Ctx::define(ty, val)`. -/
inductive CtxEntry where
  | bind (ty : UTm)
  | defn (ty val : UTm)

/-- Explicit syntactic discriminator and projections (zero `.injEq` / zero `propext`). -/
def UTm.isLam : UTm → Bool
  | .lam _ _ => true
  | _ => false

def UTm.isCtor : UTm → Bool
  | .ctor _ _ _ _ => true
  | _ => false

def UTm.getSortLvl : UTm → XingLevel → XingLevel
  | .sort l, _ => l
  | _, dflt => dflt

def UTm.getPiDom : UTm → UTm → UTm
  | .pi d _, _ => d
  | _, dflt => dflt

def UTm.getPiCod : UTm → UTm → UTm
  | .pi _ c, _ => c
  | _, dflt => dflt

def UTm.getIndTag : UTm → Nat → Nat
  | .ind t _, _ => t
  | _, dflt => dflt

def UTm.getIndLvls : UTm → List XingLevel → List XingLevel
  | .ind _ ls, _ => ls
  | _, dflt => dflt

def UTm.getCtorTag : UTm → Nat → Nat
  | .ctor t _ _ _, _ => t
  | _, dflt => dflt

def UTm.getCtorIdx : UTm → Nat → Nat
  | .ctor _ c _ _, _ => c
  | _, dflt => dflt

def UTm.getCtorLvls : UTm → List XingLevel → List XingLevel
  | .ctor _ _ ls _, _ => ls
  | _, dflt => dflt

def UTm.getVarIdx : UTm → Nat → Nat
  | .var k, _ => k
  | _, dflt => dflt

theorem sortLvlInj {l₁ l₂ : XingLevel} (h : UTm.sort l₁ = UTm.sort l₂) : l₁ = l₂ :=
  congrArg (fun t => UTm.getSortLvl t l₁) h

theorem piDomInj {A₁ A₂ B₁ B₂ : UTm} (h : UTm.pi A₁ B₁ = UTm.pi A₂ B₂) : A₁ = A₂ :=
  congrArg (fun t => UTm.getPiDom t A₁) h

theorem piCodInj {A₁ A₂ B₁ B₂ : UTm} (h : UTm.pi A₁ B₁ = UTm.pi A₂ B₂) : B₁ = B₂ :=
  congrArg (fun t => UTm.getPiCod t B₁) h

theorem indTagInj {t₁ t₂ : Nat} {l₁ l₂ : List XingLevel} (h : UTm.ind t₁ l₁ = UTm.ind t₂ l₂) :
    t₁ = t₂ :=
  congrArg (fun t => UTm.getIndTag t t₁) h

theorem indLvlsInj {t₁ t₂ : Nat} {l₁ l₂ : List XingLevel} (h : UTm.ind t₁ l₁ = UTm.ind t₂ l₂) :
    l₁ = l₂ :=
  congrArg (fun t => UTm.getIndLvls t l₁) h

theorem ctorTagInj {t₁ t₂ c₁ c₂ : Nat} {l₁ l₂ : List XingLevel} {a₁ a₂ : List UTm}
    (h : UTm.ctor t₁ c₁ l₁ a₁ = UTm.ctor t₂ c₂ l₂ a₂) : t₁ = t₂ :=
  congrArg (fun t => UTm.getCtorTag t t₁) h

theorem ctorIdxInj {t₁ t₂ c₁ c₂ : Nat} {l₁ l₂ : List XingLevel} {a₁ a₂ : List UTm}
    (h : UTm.ctor t₁ c₁ l₁ a₁ = UTm.ctor t₂ c₂ l₂ a₂) : c₁ = c₂ :=
  congrArg (fun t => UTm.getCtorIdx t c₁) h

theorem ctorLvlsInj {t₁ t₂ c₁ c₂ : Nat} {l₁ l₂ : List XingLevel} {a₁ a₂ : List UTm}
    (h : UTm.ctor t₁ c₁ l₁ a₁ = UTm.ctor t₂ c₂ l₂ a₂) : l₁ = l₂ :=
  congrArg (fun t => UTm.getCtorLvls t l₁) h

def mkApps : UTm → List UTm → UTm
  | fn, [] => fn
  | fn, a :: as => mkApps (.app fn a) as

def mkLams : List UTm → UTm → UTm
  | [], body => body
  | d :: ds, body => .lam d (mkLams ds body)

def mkPis : List UTm → UTm → UTm
  | [], body => body
  | d :: ds, body => .pi d (mkPis ds body)

def revVars : Nat → List UTm
  | 0 => []
  | n + 1 => .var n :: revVars n

def getTmOrSort0 : List UTm → Nat → UTm
  | [], _ => .sort .zero
  | t :: _, 0 => t
  | _ :: ts, n + 1 => getTmOrSort0 ts n

/-- Exact de Bruijn index shift helper. -/
def shiftIdx (c k : Nat) : Nat :=
  match natBle c k with
  | true => k + 1
  | false => k

private theorem shiftIdxSucc (c k : Nat) :
    shiftIdx (c + 1) (k + 1) = shiftIdx c k + 1 := by
  unfold shiftIdx
  change (match natBle c k with | true => k + 1 + 1 | false => k + 1) =
    (match natBle c k with | true => k + 1 | false => k) + 1
  cases natBle c k <;> rfl

mutual
  /-- Exact de Bruijn shift on `UTm` and `List UTm`. -/
  def shift (d c : Nat) : UTm → UTm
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
    | .ctor tag ci ls args => .ctor tag ci ls (shiftList d c args)
    | .recTm tag ml ls m mins maj =>
      .recTm tag ml ls (shift d c m) (shiftList d c mins) (shift d c maj)

  def shiftList (d c : Nat) : List UTm → List UTm
    | [] => []
    | t :: ts => shift d c t :: shiftList d c ts
end

mutual
  /-- Capture-avoiding single-variable substitution on `UTm` and `List UTm`. -/
  def substAt (j : Nat) (s : UTm) : UTm → UTm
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
    | .ctor tag ci ls args => .ctor tag ci ls (substAtList j s args)
    | .recTm tag ml ls m mins maj =>
      .recTm tag ml ls (substAt j s m) (substAtList j s mins) (substAt j s maj)

  def substAtList (j : Nat) (s : UTm) : List UTm → List UTm
    | [] => []
    | t :: ts => substAt j s t :: substAtList j s ts
end

mutual
  /-- Simultaneous universe parameter instantiation on `UTm` and `List UTm`. -/
  def instUnivTm (sub : Nat → XingLevel) : UTm → UTm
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
    | .ctor tag ci ls args => .ctor tag ci (ls.map (instLevel sub)) (instUnivList sub args)
    | .recTm tag ml ls m mins maj =>
      .recTm tag (instLevel sub ml) (ls.map (instLevel sub))
        (instUnivTm sub m) (instUnivList sub mins) (instUnivTm sub maj)

  def instUnivList (sub : Nat → XingLevel) : List UTm → List UTm
    | [] => []
    | t :: ts => instUnivTm sub t :: instUnivList sub ts
end

theorem shiftVarEq (c k : Nat) : shift 1 c (.var k) = .var (shiftIdx c k) := by
  unfold shift shiftIdx; cases natBle c k <;> rfl

theorem shiftListLen (d c : Nat) : ∀ xs : List UTm, (shiftList d c xs).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (shiftListLen d c xs)

theorem substAtListLen (j : Nat) (s : UTm) : ∀ xs : List UTm, (substAtList j s xs).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (substAtListLen j s xs)

theorem instUnivListLen (sub : Nat → XingLevel) :
    ∀ xs : List UTm, (instUnivList sub xs).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (instUnivListLen sub xs)

theorem shiftListAppend (d c : Nat) :
    ∀ xs ys : List UTm, shiftList d c (xs ++ ys) = shiftList d c xs ++ shiftList d c ys
  | [], _ => rfl
  | _ :: xs, ys => congrArg (List.cons _) (shiftListAppend d c xs ys)

theorem substAtListAppend (j : Nat) (s : UTm) :
    ∀ xs ys : List UTm, substAtList j s (xs ++ ys) = substAtList j s xs ++ substAtList j s ys
  | [], _ => rfl
  | _ :: xs, ys => congrArg (List.cons _) (substAtListAppend j s xs ys)

theorem instUnivListAppend (sub : Nat → XingLevel) :
    ∀ xs ys : List UTm, instUnivList sub (xs ++ ys) = instUnivList sub xs ++ instUnivList sub ys
  | [], _ => rfl
  | _ :: xs, ys => congrArg (List.cons _) (instUnivListAppend sub xs ys)

theorem shiftGetTm (d c : Nat) :
    ∀ (xs : List UTm) (i : Nat),
      shift d c (getTmOrSort0 xs i) = getTmOrSort0 (shiftList d c xs) i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => shiftGetTm d c xs i

theorem substAtGetTm (j : Nat) (s : UTm) :
    ∀ (xs : List UTm) (i : Nat),
      substAt j s (getTmOrSort0 xs i) = getTmOrSort0 (substAtList j s xs) i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => substAtGetTm j s xs i

theorem instUnivGetTm (sub : Nat → XingLevel) :
    ∀ (xs : List UTm) (i : Nat),
      instUnivTm sub (getTmOrSort0 xs i) = getTmOrSort0 (instUnivList sub xs) i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => instUnivGetTm sub xs i

theorem shiftMkApps (d c : Nat) (fn : UTm) :
    ∀ xs : List UTm, shift d c (mkApps fn xs) = mkApps (shift d c fn) (shiftList d c xs)
  | [] => rfl
  | x :: xs => shiftMkApps d c (.app fn x) xs

theorem substMkApps (j : Nat) (s fn : UTm) :
    ∀ xs : List UTm, substAt j s (mkApps fn xs) = mkApps (substAt j s fn) (substAtList j s xs)
  | [] => rfl
  | x :: xs => substMkApps j s (.app fn x) xs

theorem instUnivMkApps (sub : Nat → XingLevel) (fn : UTm) :
    ∀ xs : List UTm, instUnivTm sub (mkApps fn xs) = mkApps (instUnivTm sub fn) (instUnivList sub xs)
  | [] => rfl
  | x :: xs => instUnivMkApps sub (.app fn x) xs

theorem shiftRevVars : ∀ (d c k : Nat), k ≤ c → shiftList d c (revVars k) = revVars k
  | _, _, 0, _ => rfl
  | d, c, k + 1, hle => by
    have hlt : k < c := hle
    have hble : natBle c k = false := natBleOfLt hlt
    change (match natBle c k with | true => UTm.var (k + d) | false => UTm.var k) ::
      shiftList d c (revVars k) = UTm.var k :: revVars k
    rw [hble]
    exact congrArg (List.cons (.var k)) (shiftRevVars d c k (Nat.le_of_lt hlt))

theorem substRevVars : ∀ (j : Nat) (s : UTm) (k : Nat), k ≤ j → substAtList j s (revVars k) = revVars k
  | _, _, 0, _ => rfl
  | j, s, k + 1, hle => by
    have hlt : k < j := hle
    change (match natCmp k j with | .lt => UTm.var k | .eq => s | .gt => UTm.var (k - 1)) ::
      substAtList j s (revVars k) = UTm.var k :: revVars k
    rw [natCmpOfLt hlt]
    exact congrArg (List.cons (.var k)) (substRevVars j s k (Nat.le_of_lt hlt))

theorem instUnivRevVars (sub : Nat → XingLevel) : ∀ (k : Nat), instUnivList sub (revVars k) = revVars k
  | 0 => rfl
  | k + 1 => congrArg (List.cons (UTm.var k)) (instUnivRevVars sub k)

mutual
  theorem shiftZero : ∀ (c : Nat) (t : UTm), shift 0 c t = t
    | c, .var k => by
      show (match natBle c k with | true => UTm.var (k + 0) | false => UTm.var k) = UTm.var k
      cases natBle c k <;> rfl
    | _, .sort _ => rfl
    | _, .const _ _ => rfl
    | _, .ind _ _ => rfl
    | c, .pi d b => congr2 UTm.pi (shiftZero c d) (shiftZero (c + 1) b)
    | c, .lam d b => congr2 UTm.lam (shiftZero c d) (shiftZero (c + 1) b)
    | c, .app f a => congr2 UTm.app (shiftZero c f) (shiftZero c a)
    | c, .letBind t v b => congr3 UTm.letBind (shiftZero c t) (shiftZero c v) (shiftZero (c + 1) b)
    | c, .fix t b => congr2 UTm.fix (shiftZero c t) (shiftZero (c + 1) b)
    | c, .ctor tag ci ls args => congrArg (UTm.ctor tag ci ls) (shiftListZero c args)
    | c, .recTm tag ml ls m mins maj =>
      congr3 (UTm.recTm tag ml ls) (shiftZero c m) (shiftListZero c mins) (shiftZero c maj)

  theorem shiftListZero : ∀ (c : Nat) (xs : List UTm), shiftList 0 c xs = xs
    | _, [] => rfl
    | c, x :: xs => congr2 List.cons (shiftZero c x) (shiftListZero c xs)
end

mutual
  theorem shiftAdd (d₁ d₂ : Nat) :
      ∀ (c : Nat) (t : UTm), shift d₂ c (shift d₁ c t) = shift (d₁ + d₂) c t
    | c, .var k => by
      cases h : natBle c k
      · change shift d₂ c (match natBle c k with | true => UTm.var (k + d₁) | false => UTm.var k) =
          (match natBle c k with | true => UTm.var (k + (d₁ + d₂)) | false => UTm.var k)
        rw [h]
        change (match natBle c k with | true => UTm.var (k + d₂) | false => UTm.var k) = UTm.var k
        rw [h]
      · have hle' : c ≤ k + d₁ := Nat.le_trans (natBleTrueLe h) (Nat.le_add_right k d₁)
        change shift d₂ c (match natBle c k with | true => UTm.var (k + d₁) | false => UTm.var k) =
          (match natBle c k with | true => UTm.var (k + (d₁ + d₂)) | false => UTm.var k)
        rw [h]
        change (match natBle c (k + d₁) with | true => UTm.var (k + d₁ + d₂) | false => UTm.var (k + d₁)) =
          UTm.var (k + (d₁ + d₂))
        rw [natBleOfLe hle']
        exact congrArg UTm.var (Nat.add_assoc k d₁ d₂)
    | _, .sort _ => rfl
    | _, .const _ _ => rfl
    | _, .ind _ _ => rfl
    | c, .pi d b => congr2 UTm.pi (shiftAdd d₁ d₂ c d) (shiftAdd d₁ d₂ (c + 1) b)
    | c, .lam d b => congr2 UTm.lam (shiftAdd d₁ d₂ c d) (shiftAdd d₁ d₂ (c + 1) b)
    | c, .app f a => congr2 UTm.app (shiftAdd d₁ d₂ c f) (shiftAdd d₁ d₂ c a)
    | c, .letBind t v b =>
      congr3 UTm.letBind (shiftAdd d₁ d₂ c t) (shiftAdd d₁ d₂ c v) (shiftAdd d₁ d₂ (c + 1) b)
    | c, .fix t b => congr2 UTm.fix (shiftAdd d₁ d₂ c t) (shiftAdd d₁ d₂ (c + 1) b)
    | c, .ctor tag ci ls args => congrArg (UTm.ctor tag ci ls) (shiftListAdd d₁ d₂ c args)
    | c, .recTm tag ml ls m mins maj =>
      congr3 (UTm.recTm tag ml ls) (shiftAdd d₁ d₂ c m) (shiftListAdd d₁ d₂ c mins) (shiftAdd d₁ d₂ c maj)

  theorem shiftListAdd (d₁ d₂ : Nat) :
      ∀ (c : Nat) (xs : List UTm), shiftList d₂ c (shiftList d₁ c xs) = shiftList (d₁ + d₂) c xs
    | _, [] => rfl
    | c, x :: xs => congr2 List.cons (shiftAdd d₁ d₂ c x) (shiftListAdd d₁ d₂ c xs)
end

mutual
  theorem shiftShift (d₁ d₂ : Nat) :
      ∀ (c₁ c₂ : Nat), c₁ ≤ c₂ → ∀ (t : UTm),
        shift d₂ (c₂ + d₁) (shift d₁ c₁ t) = shift d₁ c₁ (shift d₂ c₂ t)
    | c₁, c₂, hle, .var k => by
      cases h1 : natBle c₁ k
      · have hk_lt_c2 : k < c₂ := Nat.lt_of_lt_of_le (natBleFalseLt h1) hle
        have h2 : natBle c₂ k = false := natBleOfLt hk_lt_c2
        have h3 : natBle (c₂ + d₁) k = false := natBleOfLt (natLtAddRight d₁ hk_lt_c2)
        show shift d₂ (c₂ + d₁) (match natBle c₁ k with | true => UTm.var (k + d₁) | false => UTm.var k) =
          shift d₁ c₁ (match natBle c₂ k with | true => UTm.var (k + d₂) | false => UTm.var k)
        rw [h1, h2]
        show (match natBle (c₂ + d₁) k with | true => UTm.var (k + d₂) | false => UTm.var k) =
          (match natBle c₁ k with | true => UTm.var (k + d₁) | false => UTm.var k)
        rw [h3, h1]
      · cases h2 : natBle c₂ k
        · have h3 : natBle (c₂ + d₁) (k + d₁) = false :=
            natBleOfLt (Nat.add_lt_add_right (natBleFalseLt h2) d₁)
          show shift d₂ (c₂ + d₁) (match natBle c₁ k with | true => UTm.var (k + d₁) | false => UTm.var k) =
            shift d₁ c₁ (match natBle c₂ k with | true => UTm.var (k + d₂) | false => UTm.var k)
          rw [h1, h2]
          show (match natBle (c₂ + d₁) (k + d₁) with | true => UTm.var (k + d₁ + d₂) | false => UTm.var (k + d₁)) =
            (match natBle c₁ k with | true => UTm.var (k + d₁) | false => UTm.var k)
          rw [h3, h1]
        · have hc2_le_k : c₂ ≤ k := natBleTrueLe h2
          have h3 : natBle (c₂ + d₁) (k + d₁) = true := natBleOfLe (Nat.add_le_add_right hc2_le_k d₁)
          have h4 : natBle c₁ (k + d₂) = true :=
            natBleOfLe (Nat.le_trans hle (Nat.le_trans hc2_le_k (Nat.le_add_right k d₂)))
          show shift d₂ (c₂ + d₁) (match natBle c₁ k with | true => UTm.var (k + d₁) | false => UTm.var k) =
            shift d₁ c₁ (match natBle c₂ k with | true => UTm.var (k + d₂) | false => UTm.var k)
          rw [h1, h2]
          show (match natBle (c₂ + d₁) (k + d₁) with | true => UTm.var (k + d₁ + d₂) | false => UTm.var (k + d₁)) =
            (match natBle c₁ (k + d₂) with | true => UTm.var (k + d₂ + d₁) | false => UTm.var (k + d₂))
          rw [h3, h4]
          exact congrArg UTm.var
            ((Nat.add_assoc k d₁ d₂).trans
              ((congrArg (Nat.add k) (Nat.add_comm d₁ d₂)).trans
                (Nat.add_assoc k d₂ d₁).symm))
    | _, _, _, .sort _ => rfl
    | _, _, _, .const _ _ => rfl
    | _, _, _, .ind _ _ => rfl
    | c₁, c₂, hle, .pi d b => by
      have ih := shiftShift d₁ d₂ (c₁ + 1) (c₂ + 1) (Nat.succ_le_succ hle) b
      rw [Nat.succ_add c₂ d₁] at ih
      exact congr2 UTm.pi (shiftShift d₁ d₂ c₁ c₂ hle d) ih
    | c₁, c₂, hle, .lam d b => by
      have ih := shiftShift d₁ d₂ (c₁ + 1) (c₂ + 1) (Nat.succ_le_succ hle) b
      rw [Nat.succ_add c₂ d₁] at ih
      exact congr2 UTm.lam (shiftShift d₁ d₂ c₁ c₂ hle d) ih
    | c₁, c₂, hle, .app f a =>
      congr2 UTm.app (shiftShift d₁ d₂ c₁ c₂ hle f) (shiftShift d₁ d₂ c₁ c₂ hle a)
    | c₁, c₂, hle, .letBind t v b => by
      have ih := shiftShift d₁ d₂ (c₁ + 1) (c₂ + 1) (Nat.succ_le_succ hle) b
      rw [Nat.succ_add c₂ d₁] at ih
      exact congr3 UTm.letBind (shiftShift d₁ d₂ c₁ c₂ hle t) (shiftShift d₁ d₂ c₁ c₂ hle v) ih
    | c₁, c₂, hle, .fix t b => by
      have ih := shiftShift d₁ d₂ (c₁ + 1) (c₂ + 1) (Nat.succ_le_succ hle) b
      rw [Nat.succ_add c₂ d₁] at ih
      exact congr2 UTm.fix (shiftShift d₁ d₂ c₁ c₂ hle t) ih
    | c₁, c₂, hle, .ctor tag ci ls args =>
      congrArg (UTm.ctor tag ci ls) (shiftListShift d₁ d₂ c₁ c₂ hle args)
    | c₁, c₂, hle, .recTm tag ml ls m mins maj =>
      congr3 (UTm.recTm tag ml ls)
        (shiftShift d₁ d₂ c₁ c₂ hle m) (shiftListShift d₁ d₂ c₁ c₂ hle mins) (shiftShift d₁ d₂ c₁ c₂ hle maj)

  theorem shiftListShift (d₁ d₂ : Nat) :
      ∀ (c₁ c₂ : Nat), c₁ ≤ c₂ → ∀ (xs : List UTm),
        shiftList d₂ (c₂ + d₁) (shiftList d₁ c₁ xs) = shiftList d₁ c₁ (shiftList d₂ c₂ xs)
    | _, _, _, [] => rfl
    | c₁, c₂, hle, x :: xs =>
      congr2 List.cons (shiftShift d₁ d₂ c₁ c₂ hle x) (shiftListShift d₁ d₂ c₁ c₂ hle xs)
end

mutual
  theorem shiftSubstLe (d c j : Nat) (hle : c ≤ j) (s : UTm) :
      ∀ (t : UTm), shift d c (substAt j s t) = substAt (j + d) (shift d c s) (shift d c t)
    | .var k => by
      cases hc : natCmp k j
      · have hk_lt_j : k < j := natCmpLtSpec hc
        cases hb : natBle c k
        · change shift d c (match natCmp k j with | .lt => UTm.var k | .eq => s | .gt => UTm.var (k - 1)) =
            substAt (j + d) (shift d c s) (match natBle c k with | true => UTm.var (k + d) | false => UTm.var k)
          rw [hc, hb]
          change (match natBle c k with | true => UTm.var (k + d) | false => UTm.var k) =
            (match natCmp k (j + d) with | .lt => UTm.var k | .eq => shift d c s | .gt => UTm.var (k - 1))
          rw [hb, natCmpOfLt (natLtAddRight d hk_lt_j)]
        · change shift d c (match natCmp k j with | .lt => UTm.var k | .eq => s | .gt => UTm.var (k - 1)) =
            substAt (j + d) (shift d c s) (match natBle c k with | true => UTm.var (k + d) | false => UTm.var k)
          rw [hc, hb]
          change (match natBle c k with | true => UTm.var (k + d) | false => UTm.var k) =
            (match natCmp (k + d) (j + d) with | .lt => UTm.var (k + d) | .eq => shift d c s | .gt => UTm.var (k + d - 1))
          rw [hb, natCmpOfLt (Nat.add_lt_add_right hk_lt_j d)]
      · have hk_eq : k = j := natCmpEqSpec hc
        rw [hk_eq]
        change shift d c (match natCmp j j with | .lt => UTm.var j | .eq => s | .gt => UTm.var (j - 1)) =
          substAt (j + d) (shift d c s) (match natBle c j with | true => UTm.var (j + d) | false => UTm.var j)
        rw [natCmpOfEq rfl, natBleOfLe hle]
        change shift d c s =
          (match natCmp (j + d) (j + d) with | .lt => UTm.var (j + d) | .eq => shift d c s | .gt => UTm.var (j + d - 1))
        rw [natCmpOfEq rfl]
      · have hj_lt_k : j < k := natCmpGtSpec hc
        have hc_le_k1 : c ≤ k - 1 := Nat.le_trans hle (natLePredOfLt hj_lt_k)
        have hc_le_k : c ≤ k := Nat.le_of_lt (Nat.lt_of_le_of_lt hle hj_lt_k)
        change shift d c (match natCmp k j with | .lt => UTm.var k | .eq => s | .gt => UTm.var (k - 1)) =
          substAt (j + d) (shift d c s) (match natBle c k with | true => UTm.var (k + d) | false => UTm.var k)
        rw [hc, natBleOfLe hc_le_k]
        change (match natBle c (k - 1) with | true => UTm.var (k - 1 + d) | false => UTm.var (k - 1)) =
          (match natCmp (k + d) (j + d) with | .lt => UTm.var (k + d) | .eq => shift d c s | .gt => UTm.var (k + d - 1))
        rw [natBleOfLe hc_le_k1, natCmpOfGt (Nat.add_lt_add_right hj_lt_k d)]
        exact congrArg UTm.var (natPredAdd (Nat.lt_of_le_of_lt (Nat.zero_le j) hj_lt_k))
    | .sort _ => rfl
    | .const _ _ => rfl
    | .ind _ _ => rfl
    | .pi dom cod => by
      have ih := shiftSubstLe d (c + 1) (j + 1) (Nat.succ_le_succ hle) (shift 1 0 s) cod
      rw [Nat.succ_add j d, shiftShift 1 d 0 c (Nat.zero_le c) s] at ih
      exact congr2 UTm.pi (shiftSubstLe d c j hle s dom) ih
    | .lam dom body => by
      have ih := shiftSubstLe d (c + 1) (j + 1) (Nat.succ_le_succ hle) (shift 1 0 s) body
      rw [Nat.succ_add j d, shiftShift 1 d 0 c (Nat.zero_le c) s] at ih
      exact congr2 UTm.lam (shiftSubstLe d c j hle s dom) ih
    | .app f a => congr2 UTm.app (shiftSubstLe d c j hle s f) (shiftSubstLe d c j hle s a)
    | .letBind ty v b => by
      have ih := shiftSubstLe d (c + 1) (j + 1) (Nat.succ_le_succ hle) (shift 1 0 s) b
      rw [Nat.succ_add j d, shiftShift 1 d 0 c (Nat.zero_le c) s] at ih
      exact congr3 UTm.letBind (shiftSubstLe d c j hle s ty) (shiftSubstLe d c j hle s v) ih
    | .fix ty b => by
      have ih := shiftSubstLe d (c + 1) (j + 1) (Nat.succ_le_succ hle) (shift 1 0 s) b
      rw [Nat.succ_add j d, shiftShift 1 d 0 c (Nat.zero_le c) s] at ih
      exact congr2 UTm.fix (shiftSubstLe d c j hle s ty) ih
    | .ctor tag ci ls args => congrArg (UTm.ctor tag ci ls) (shiftListSubstLe d c j hle s args)
    | .recTm tag ml ls m mins maj =>
      congr3 (UTm.recTm tag ml ls)
        (shiftSubstLe d c j hle s m) (shiftListSubstLe d c j hle s mins) (shiftSubstLe d c j hle s maj)

  theorem shiftListSubstLe (d c j : Nat) (hle : c ≤ j) (s : UTm) :
      ∀ (xs : List UTm),
        shiftList d c (substAtList j s xs) = substAtList (j + d) (shift d c s) (shiftList d c xs)
    | [] => rfl
    | x :: xs => congr2 List.cons (shiftSubstLe d c j hle s x) (shiftListSubstLe d c j hle s xs)
end

mutual
  theorem shiftSubstGe (d c j : Nat) (hle : j ≤ c) (s : UTm) :
      ∀ (t : UTm), shift d c (substAt j s t) = substAt j (shift d c s) (shift d (c + 1) t)
    | .var k => by
      cases hc : natCmp k j
      · have hk_lt_j : k < j := natCmpLtSpec hc
        have hk_lt_c : k < c := Nat.lt_of_lt_of_le hk_lt_j hle
        change shift d c (match natCmp k j with | .lt => UTm.var k | .eq => s | .gt => UTm.var (k - 1)) =
          substAt j (shift d c s) (match natBle (c + 1) k with | true => UTm.var (k + d) | false => UTm.var k)
        rw [hc, natBleOfLt (Nat.lt_succ_of_lt hk_lt_c)]
        change (match natBle c k with | true => UTm.var (k + d) | false => UTm.var k) =
          (match natCmp k j with | .lt => UTm.var k | .eq => shift d c s | .gt => UTm.var (k - 1))
        rw [natBleOfLt hk_lt_c, hc]
      · have hk_eq : k = j := natCmpEqSpec hc
        rw [hk_eq]
        change shift d c (match natCmp j j with | .lt => UTm.var j | .eq => s | .gt => UTm.var (j - 1)) =
          substAt j (shift d c s) (match natBle (c + 1) j with | true => UTm.var (j + d) | false => UTm.var j)
        rw [natCmpOfEq rfl, natBleOfLt (Nat.lt_succ_of_le hle)]
        change shift d c s =
          (match natCmp j j with | .lt => UTm.var j | .eq => shift d c s | .gt => UTm.var (j - 1))
        rw [natCmpOfEq rfl]
      · have hj_lt_k : j < k := natCmpGtSpec hc
        have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le j) hj_lt_k
        cases hb : natBle c (k - 1)
        · have hk1_lt_c : k - 1 < c := natBleFalseLt hb
          have hk_lt_c1 : k < c + 1 := by
            have h1 : (k - 1) + 1 < c + 1 := Nat.succ_lt_succ hk1_lt_c
            rw [natPredAddOne hk_pos] at h1; exact h1
          change shift d c (match natCmp k j with | .lt => UTm.var k | .eq => s | .gt => UTm.var (k - 1)) =
            substAt j (shift d c s) (match natBle (c + 1) k with | true => UTm.var (k + d) | false => UTm.var k)
          rw [hc, natBleOfLt hk_lt_c1]
          change (match natBle c (k - 1) with | true => UTm.var (k - 1 + d) | false => UTm.var (k - 1)) =
            (match natCmp k j with | .lt => UTm.var k | .eq => shift d c s | .gt => UTm.var (k - 1))
          rw [hb, hc]
        · have hc_le_k1 : c ≤ k - 1 := natBleTrueLe hb
          have hc1_le_k : c + 1 ≤ k := by
            have h1 : c + 1 ≤ (k - 1) + 1 := Nat.succ_le_succ hc_le_k1
            rw [natPredAddOne hk_pos] at h1; exact h1
          have hj_lt_kd : j < k + d := natLtAddRight d hj_lt_k
          change shift d c (match natCmp k j with | .lt => UTm.var k | .eq => s | .gt => UTm.var (k - 1)) =
            substAt j (shift d c s) (match natBle (c + 1) k with | true => UTm.var (k + d) | false => UTm.var k)
          rw [hc, natBleOfLe hc1_le_k]
          change (match natBle c (k - 1) with | true => UTm.var (k - 1 + d) | false => UTm.var (k - 1)) =
            (match natCmp (k + d) j with | .lt => UTm.var (k + d) | .eq => shift d c s | .gt => UTm.var (k + d - 1))
          rw [hb, natCmpOfGt hj_lt_kd]
          exact congrArg UTm.var (natPredAdd hk_pos)
    | .sort _ => rfl
    | .const _ _ => rfl
    | .ind _ _ => rfl
    | .pi dom cod => by
      have ih := shiftSubstGe d (c + 1) (j + 1) (Nat.succ_le_succ hle) (shift 1 0 s) cod
      rw [shiftShift 1 d 0 c (Nat.zero_le c) s] at ih
      exact congr2 UTm.pi (shiftSubstGe d c j hle s dom) ih
    | .lam dom body => by
      have ih := shiftSubstGe d (c + 1) (j + 1) (Nat.succ_le_succ hle) (shift 1 0 s) body
      rw [shiftShift 1 d 0 c (Nat.zero_le c) s] at ih
      exact congr2 UTm.lam (shiftSubstGe d c j hle s dom) ih
    | .app f a => congr2 UTm.app (shiftSubstGe d c j hle s f) (shiftSubstGe d c j hle s a)
    | .letBind ty v b => by
      have ih := shiftSubstGe d (c + 1) (j + 1) (Nat.succ_le_succ hle) (shift 1 0 s) b
      rw [shiftShift 1 d 0 c (Nat.zero_le c) s] at ih
      exact congr3 UTm.letBind (shiftSubstGe d c j hle s ty) (shiftSubstGe d c j hle s v) ih
    | .fix ty b => by
      have ih := shiftSubstGe d (c + 1) (j + 1) (Nat.succ_le_succ hle) (shift 1 0 s) b
      rw [shiftShift 1 d 0 c (Nat.zero_le c) s] at ih
      exact congr2 UTm.fix (shiftSubstGe d c j hle s ty) ih
    | .ctor tag ci ls args => congrArg (UTm.ctor tag ci ls) (shiftListSubstGe d c j hle s args)
    | .recTm tag ml ls m mins maj =>
      congr3 (UTm.recTm tag ml ls)
        (shiftSubstGe d c j hle s m) (shiftListSubstGe d c j hle s mins) (shiftSubstGe d c j hle s maj)

  theorem shiftListSubstGe (d c j : Nat) (hle : j ≤ c) (s : UTm) :
      ∀ (xs : List UTm),
        shiftList d c (substAtList j s xs) = substAtList j (shift d c s) (shiftList d (c + 1) xs)
    | [] => rfl
    | x :: xs => congr2 List.cons (shiftSubstGe d c j hle s x) (shiftListSubstGe d c j hle s xs)
end

mutual
  theorem substShiftCancel (j : Nat) (s : UTm) :
      ∀ (t : UTm), substAt j s (shift 1 j t) = t
    | .var k => by
      cases hb : natBle j k
      · have hk_lt_j : k < j := natBleFalseLt hb
        change substAt j s (match natBle j k with | true => UTm.var (k + 1) | false => UTm.var k) = UTm.var k
        rw [hb]
        change (match natCmp k j with | .lt => UTm.var k | .eq => s | .gt => UTm.var (k - 1)) = UTm.var k
        rw [natCmpOfLt hk_lt_j]
      · have hj_lt_k1 : j < k + 1 := Nat.lt_succ_of_le (natBleTrueLe hb)
        change substAt j s (match natBle j k with | true => UTm.var (k + 1) | false => UTm.var k) = UTm.var k
        rw [hb]
        change (match natCmp (k + 1) j with | .lt => UTm.var (k + 1) | .eq => s | .gt => UTm.var ((k + 1) - 1)) =
          UTm.var k
        rw [natCmpOfGt hj_lt_k1]
        rfl
    | .sort _ => rfl
    | .const _ _ => rfl
    | .ind _ _ => rfl
    | .pi d b => congr2 UTm.pi (substShiftCancel j s d) (substShiftCancel (j + 1) (shift 1 0 s) b)
    | .lam d b => congr2 UTm.lam (substShiftCancel j s d) (substShiftCancel (j + 1) (shift 1 0 s) b)
    | .app f a => congr2 UTm.app (substShiftCancel j s f) (substShiftCancel j s a)
    | .letBind t v b =>
      congr3 UTm.letBind (substShiftCancel j s t) (substShiftCancel j s v)
        (substShiftCancel (j + 1) (shift 1 0 s) b)
    | .fix t b => congr2 UTm.fix (substShiftCancel j s t) (substShiftCancel (j + 1) (shift 1 0 s) b)
    | .ctor tag ci ls args => congrArg (UTm.ctor tag ci ls) (substListShiftCancel j s args)
    | .recTm tag ml ls m mins maj =>
      congr3 (UTm.recTm tag ml ls)
        (substShiftCancel j s m) (substListShiftCancel j s mins) (substShiftCancel j s maj)

  theorem substListShiftCancel (j : Nat) (s : UTm) :
      ∀ (xs : List UTm), substAtList j s (shiftList 1 j xs) = xs
    | [] => rfl
    | x :: xs => congr2 List.cons (substShiftCancel j s x) (substListShiftCancel j s xs)
end

mutual
  theorem substComm (j i : Nat) (hle : j ≤ i) (s u : UTm) :
      ∀ (t : UTm),
        substAt i s (substAt j u t) =
        substAt j (substAt i s u) (substAt (i + 1) (shift 1 j s) t)
    | .var k => by
      cases hcmp : natCmp k j
      · have hk_lt_j : k < j := natCmpLtSpec hcmp
        have hk_lt_i : k < i := Nat.lt_of_lt_of_le hk_lt_j hle
        change substAt i s (match natCmp k j with | .lt => UTm.var k | .eq => u | .gt => UTm.var (k - 1)) =
          substAt j (substAt i s u) (match natCmp k (i + 1) with | .lt => UTm.var k | .eq => shift 1 j s | .gt => UTm.var (k - 1))
        rw [hcmp, natCmpOfLt (Nat.lt_succ_of_lt hk_lt_i)]
        change (match natCmp k i with | .lt => UTm.var k | .eq => s | .gt => UTm.var (k - 1)) =
          (match natCmp k j with | .lt => UTm.var k | .eq => substAt i s u | .gt => UTm.var (k - 1))
        rw [natCmpOfLt hk_lt_i, hcmp]
      · have hk_eq : k = j := natCmpEqSpec hcmp
        rw [hk_eq]
        change substAt i s (match natCmp j j with | .lt => UTm.var j | .eq => u | .gt => UTm.var (j - 1)) =
          substAt j (substAt i s u) (match natCmp j (i + 1) with | .lt => UTm.var j | .eq => shift 1 j s | .gt => UTm.var (j - 1))
        rw [natCmpOfEq rfl, natCmpOfLt (Nat.lt_succ_of_le hle)]
        change substAt i s u =
          (match natCmp j j with | .lt => UTm.var j | .eq => substAt i s u | .gt => UTm.var (j - 1))
        rw [natCmpOfEq rfl]
      · have hj_lt_k : j < k := natCmpGtSpec hcmp
        cases hc2 : natCmp k (i + 1)
        · have hk1_lt_i : k - 1 < i :=
            natPredLt (natCmpLtSpec hc2) (Nat.lt_of_le_of_lt (Nat.zero_le j) hj_lt_k)
          change substAt i s (match natCmp k j with | .lt => UTm.var k | .eq => u | .gt => UTm.var (k - 1)) =
            substAt j (substAt i s u) (match natCmp k (i + 1) with | .lt => UTm.var k | .eq => shift 1 j s | .gt => UTm.var (k - 1))
          rw [hcmp, hc2]
          change (match natCmp (k - 1) i with | .lt => UTm.var (k - 1) | .eq => s | .gt => UTm.var (k - 1 - 1)) =
            (match natCmp k j with | .lt => UTm.var k | .eq => substAt i s u | .gt => UTm.var (k - 1))
          rw [natCmpOfLt hk1_lt_i, hcmp]
        · have hk_eq : k = i + 1 := natCmpEqSpec hc2
          rw [hk_eq]
          change substAt i s (match natCmp (i + 1) j with | .lt => UTm.var (i + 1) | .eq => u | .gt => UTm.var (i + 1 - 1)) =
            substAt j (substAt i s u) (match natCmp (i + 1) (i + 1) with | .lt => UTm.var (i + 1) | .eq => shift 1 j s | .gt => UTm.var (i + 1 - 1))
          rw [natCmpOfGt (Nat.lt_succ_of_le hle), natCmpOfEq rfl]
          change (match natCmp i i with | .lt => UTm.var i | .eq => s | .gt => UTm.var (i - 1)) =
            substAt j (substAt i s u) (shift 1 j s)
          rw [natCmpOfEq rfl]
          exact (substShiftCancel j (substAt i s u) s).symm
        · have hi_lt_k1 : i < k - 1 := natPredGt (natCmpGtSpec hc2)
          have hj_lt_k1 : j < k - 1 := Nat.lt_of_le_of_lt hle hi_lt_k1
          change substAt i s (match natCmp k j with | .lt => UTm.var k | .eq => u | .gt => UTm.var (k - 1)) =
            substAt j (substAt i s u) (match natCmp k (i + 1) with | .lt => UTm.var k | .eq => shift 1 j s | .gt => UTm.var (k - 1))
          rw [hcmp, hc2]
          change (match natCmp (k - 1) i with | .lt => UTm.var (k - 1) | .eq => s | .gt => UTm.var (k - 1 - 1)) =
            (match natCmp (k - 1) j with | .lt => UTm.var (k - 1) | .eq => substAt i s u | .gt => UTm.var (k - 1 - 1))
          rw [natCmpOfGt hi_lt_k1, natCmpOfGt hj_lt_k1]
    | .sort _ => rfl
    | .const _ _ => rfl
    | .ind _ _ => rfl
    | .pi d b => by
      have hs := shiftSubstLe 1 0 i (Nat.zero_le i) s u
      have hc := shiftShift 1 1 0 j (Nat.zero_le j) s
      have ih := substComm (j + 1) (i + 1) (Nat.succ_le_succ hle) (shift 1 0 s) (shift 1 0 u) b
      rw [← hs, hc] at ih
      exact congr2 UTm.pi (substComm j i hle s u d) ih
    | .lam d b => by
      have hs := shiftSubstLe 1 0 i (Nat.zero_le i) s u
      have hc := shiftShift 1 1 0 j (Nat.zero_le j) s
      have ih := substComm (j + 1) (i + 1) (Nat.succ_le_succ hle) (shift 1 0 s) (shift 1 0 u) b
      rw [← hs, hc] at ih
      exact congr2 UTm.lam (substComm j i hle s u d) ih
    | .app f a => congr2 UTm.app (substComm j i hle s u f) (substComm j i hle s u a)
    | .letBind t v b => by
      have hs := shiftSubstLe 1 0 i (Nat.zero_le i) s u
      have hc := shiftShift 1 1 0 j (Nat.zero_le j) s
      have ih := substComm (j + 1) (i + 1) (Nat.succ_le_succ hle) (shift 1 0 s) (shift 1 0 u) b
      rw [← hs, hc] at ih
      exact congr3 UTm.letBind (substComm j i hle s u t) (substComm j i hle s u v) ih
    | .fix t b => by
      have hs := shiftSubstLe 1 0 i (Nat.zero_le i) s u
      have hc := shiftShift 1 1 0 j (Nat.zero_le j) s
      have ih := substComm (j + 1) (i + 1) (Nat.succ_le_succ hle) (shift 1 0 s) (shift 1 0 u) b
      rw [← hs, hc] at ih
      exact congr2 UTm.fix (substComm j i hle s u t) ih
    | .ctor tag ci ls args => congrArg (UTm.ctor tag ci ls) (substListComm j i hle s u args)
    | .recTm tag ml ls m mins maj =>
      congr3 (UTm.recTm tag ml ls)
        (substComm j i hle s u m) (substListComm j i hle s u mins) (substComm j i hle s u maj)

  theorem substListComm (j i : Nat) (hle : j ≤ i) (s u : UTm) :
      ∀ (xs : List UTm),
        substAtList i s (substAtList j u xs) =
        substAtList j (substAt i s u) (substAtList (i + 1) (shift 1 j s) xs)
    | [] => rfl
    | x :: xs => congr2 List.cons (substComm j i hle s u x) (substListComm j i hle s u xs)
end

theorem substCommZero (i : Nat) (s u t : UTm) :
    substAt i s (substAt 0 u t) = substAt 0 (substAt i s u) (substAt (i + 1) (shift 1 0 s) t) :=
  substComm 0 i (Nat.zero_le i) s u t

mutual
  /-- Syntactic closedness predicate (`freeVarIdx < bound`). -/
  def isClosedAt (bound : Nat) : UTm → Bool
    | .var k => natBlt k bound
    | .sort _ => true
    | .const _ _ => true
    | .ind _ _ => true
    | .pi d c => isClosedAt bound d && isClosedAt (bound + 1) c
    | .lam d b => isClosedAt bound d && isClosedAt (bound + 1) b
    | .app f a => isClosedAt bound f && isClosedAt bound a
    | .letBind t v b => isClosedAt bound t && isClosedAt bound v && isClosedAt (bound + 1) b
    | .fix t b => isClosedAt bound t && isClosedAt (bound + 1) b
    | .ctor _ _ _ args => isClosedAtList bound args
    | .recTm _ _ _ m mins maj =>
      isClosedAt bound m && isClosedAtList bound mins && isClosedAt bound maj

  def isClosedAtList (bound : Nat) : List UTm → Bool
    | [] => true
    | t :: ts => isClosedAt bound t && isClosedAtList bound ts
end

mutual
  theorem isClosedAtMono :
      ∀ {b₁ b₂ : Nat}, b₁ ≤ b₂ → ∀ t : UTm, isClosedAt b₁ t = true → isClosedAt b₂ t = true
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
    | _, _, hle, .ctor _ _ _ args, h => isClosedAtMonoList hle args h
    | _, _, hle, .recTm _ _ _ m mins maj, h =>
      have ⟨h1, hmaj⟩ := boolAndTrue h
      have ⟨hm, hmins⟩ := boolAndTrue h1
      boolAndIntro (boolAndIntro (isClosedAtMono hle m hm) (isClosedAtMonoList hle mins hmins))
        (isClosedAtMono hle maj hmaj)

  theorem isClosedAtMonoList :
      ∀ {b₁ b₂ : Nat}, b₁ ≤ b₂ → ∀ xs : List UTm, isClosedAtList b₁ xs = true → isClosedAtList b₂ xs = true
    | _, _, _, [], _ => rfl
    | _, _, hle, x :: xs, h =>
      have ⟨hx, hxs⟩ := boolAndTrue h
      boolAndIntro (isClosedAtMono hle x hx) (isClosedAtMonoList hle xs hxs)
end

mutual
  theorem shiftClosedEq (d : Nat) :
      ∀ (bound : Nat) (t : UTm), isClosedAt bound t = true → shift d bound t = t
    | bound, .var k, h => by
      change (match natBle bound k with | true => UTm.var (k + d) | false => UTm.var k) = UTm.var k
      rw [natBleOfLt (natBltTrueLt h)]
    | _, .sort _, _ => rfl
    | _, .const _ _, _ => rfl
    | _, .ind _ _, _ => rfl
    | bound, .pi d' c, h =>
      have ⟨hd, hc⟩ := boolAndTrue h
      congr2 UTm.pi (shiftClosedEq d bound d' hd) (shiftClosedEq d (bound + 1) c hc)
    | bound, .lam d' b, h =>
      have ⟨hd, hb⟩ := boolAndTrue h
      congr2 UTm.lam (shiftClosedEq d bound d' hd) (shiftClosedEq d (bound + 1) b hb)
    | bound, .app f a, h =>
      have ⟨hf, ha⟩ := boolAndTrue h
      congr2 UTm.app (shiftClosedEq d bound f hf) (shiftClosedEq d bound a ha)
    | bound, .letBind t v b, h =>
      have ⟨h1, hb⟩ := boolAndTrue h
      have ⟨ht, hv⟩ := boolAndTrue h1
      congr3 UTm.letBind (shiftClosedEq d bound t ht) (shiftClosedEq d bound v hv)
        (shiftClosedEq d (bound + 1) b hb)
    | bound, .fix t b, h =>
      have ⟨ht, hb⟩ := boolAndTrue h
      congr2 UTm.fix (shiftClosedEq d bound t ht) (shiftClosedEq d (bound + 1) b hb)
    | bound, .ctor tag ci ls args, h =>
      congrArg (UTm.ctor tag ci ls) (shiftClosedEqList d bound args h)
    | bound, .recTm tag ml ls m mins maj, h =>
      have ⟨h1, hmaj⟩ := boolAndTrue h
      have ⟨hm, hmins⟩ := boolAndTrue h1
      congr3 (UTm.recTm tag ml ls) (shiftClosedEq d bound m hm)
        (shiftClosedEqList d bound mins hmins) (shiftClosedEq d bound maj hmaj)

  theorem shiftClosedEqList (d : Nat) :
      ∀ (bound : Nat) (xs : List UTm), isClosedAtList bound xs = true → shiftList d bound xs = xs
    | _, [], _ => rfl
    | bound, x :: xs, h =>
      have ⟨hx, hxs⟩ := boolAndTrue h
      congr2 List.cons (shiftClosedEq d bound x hx) (shiftClosedEqList d bound xs hxs)
end

mutual
  theorem substClosedEq (s : UTm) :
      ∀ (bound : Nat) (t : UTm), isClosedAt bound t = true → substAt bound s t = t
    | bound, .var k, h => by
      change (match natCmp k bound with | .lt => UTm.var k | .eq => s | .gt => UTm.var (k - 1)) = UTm.var k
      rw [natCmpOfLt (natBltTrueLt h)]
    | _, .sort _, _ => rfl
    | _, .const _ _, _ => rfl
    | _, .ind _ _, _ => rfl
    | bound, .pi d c, h =>
      have ⟨hd, hc⟩ := boolAndTrue h
      congr2 UTm.pi (substClosedEq s bound d hd) (substClosedEq (shift 1 0 s) (bound + 1) c hc)
    | bound, .lam d b, h =>
      have ⟨hd, hb⟩ := boolAndTrue h
      congr2 UTm.lam (substClosedEq s bound d hd) (substClosedEq (shift 1 0 s) (bound + 1) b hb)
    | bound, .app f a, h =>
      have ⟨hf, ha⟩ := boolAndTrue h
      congr2 UTm.app (substClosedEq s bound f hf) (substClosedEq s bound a ha)
    | bound, .letBind t v b, h =>
      have ⟨h1, hb⟩ := boolAndTrue h
      have ⟨ht, hv⟩ := boolAndTrue h1
      congr3 UTm.letBind (substClosedEq s bound t ht) (substClosedEq s bound v hv)
        (substClosedEq (shift 1 0 s) (bound + 1) b hb)
    | bound, .fix t b, h =>
      have ⟨ht, hb⟩ := boolAndTrue h
      congr2 UTm.fix (substClosedEq s bound t ht) (substClosedEq (shift 1 0 s) (bound + 1) b hb)
    | bound, .ctor tag ci ls args, h =>
      congrArg (UTm.ctor tag ci ls) (substClosedEqList s bound args h)
    | bound, .recTm tag ml ls m mins maj, h =>
      have ⟨h1, hmaj⟩ := boolAndTrue h
      have ⟨hm, hmins⟩ := boolAndTrue h1
      congr3 (UTm.recTm tag ml ls) (substClosedEq s bound m hm)
        (substClosedEqList s bound mins hmins) (substClosedEq s bound maj hmaj)

  theorem substClosedEqList (s : UTm) :
      ∀ (bound : Nat) (xs : List UTm), isClosedAtList bound xs = true → substAtList bound s xs = xs
    | _, [], _ => rfl
    | bound, x :: xs, h =>
      have ⟨hx, hxs⟩ := boolAndTrue h
      congr2 List.cons (substClosedEq s bound x hx) (substClosedEqList s bound xs hxs)
end

mutual
  theorem instUnivClosed (sub : Nat → XingLevel) :
      ∀ (bound : Nat) (t : UTm), isClosedAt bound t = true → isClosedAt bound (instUnivTm sub t) = true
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
    | bound, .ctor _ _ _ args, h => instUnivClosedList sub bound args h
    | bound, .recTm _ _ _ m mins maj, h =>
      have ⟨h1, hmaj⟩ := boolAndTrue h
      have ⟨hm, hmins⟩ := boolAndTrue h1
      boolAndIntro (boolAndIntro (instUnivClosed sub bound m hm) (instUnivClosedList sub bound mins hmins))
        (instUnivClosed sub bound maj hmaj)

  theorem instUnivClosedList (sub : Nat → XingLevel) :
      ∀ (bound : Nat) (xs : List UTm),
        isClosedAtList bound xs = true → isClosedAtList bound (instUnivList sub xs) = true
    | _, [], _ => rfl
    | bound, x :: xs, h =>
      have ⟨hx, hxs⟩ := boolAndTrue h
      boolAndIntro (instUnivClosed sub bound x hx) (instUnivClosedList sub bound xs hxs)
end

mutual
  theorem instUnivShift (sub : Nat → XingLevel) (d c : Nat) :
      ∀ t : UTm, instUnivTm sub (shift d c t) = shift d c (instUnivTm sub t)
    | .var k => by
      show instUnivTm sub (match natBle c k with | true => UTm.var (k + d) | false => UTm.var k) =
        (match natBle c k with | true => UTm.var (k + d) | false => UTm.var k)
      cases natBle c k <;> rfl
    | .sort _ => rfl
    | .const _ _ => rfl
    | .ind _ _ => rfl
    | .pi dom cod => congr2 UTm.pi (instUnivShift sub d c dom) (instUnivShift sub d (c + 1) cod)
    | .lam dom body => congr2 UTm.lam (instUnivShift sub d c dom) (instUnivShift sub d (c + 1) body)
    | .app f a => congr2 UTm.app (instUnivShift sub d c f) (instUnivShift sub d c a)
    | .letBind t v b =>
      congr3 UTm.letBind (instUnivShift sub d c t) (instUnivShift sub d c v)
        (instUnivShift sub d (c + 1) b)
    | .fix t b => congr2 UTm.fix (instUnivShift sub d c t) (instUnivShift sub d (c + 1) b)
    | .ctor tag ci ls args =>
      congrArg (UTm.ctor tag ci (ls.map (instLevel sub))) (instUnivShiftList sub d c args)
    | .recTm tag ml ls m mins maj =>
      congr3 (UTm.recTm tag (instLevel sub ml) (ls.map (instLevel sub)))
        (instUnivShift sub d c m) (instUnivShiftList sub d c mins) (instUnivShift sub d c maj)

  theorem instUnivShiftList (sub : Nat → XingLevel) (d c : Nat) :
      ∀ xs : List UTm, instUnivList sub (shiftList d c xs) = shiftList d c (instUnivList sub xs)
    | [] => rfl
    | x :: xs => congr2 List.cons (instUnivShift sub d c x) (instUnivShiftList sub d c xs)
end

mutual
  theorem instUnivSubst (sub : Nat → XingLevel) (j : Nat) (s : UTm) :
      ∀ t : UTm, instUnivTm sub (substAt j s t) = substAt j (instUnivTm sub s) (instUnivTm sub t)
    | .var k => by
      show instUnivTm sub (match natCmp k j with | .lt => UTm.var k | .eq => s | .gt => UTm.var (k - 1)) =
        (match natCmp k j with | .lt => UTm.var k | .eq => instUnivTm sub s | .gt => UTm.var (k - 1))
      cases natCmp k j <;> rfl
    | .sort _ => rfl
    | .const _ _ => rfl
    | .ind _ _ => rfl
    | .pi d c => by
      have ih := instUnivSubst sub (j + 1) (shift 1 0 s) c
      rw [instUnivShift sub 1 0 s] at ih
      exact congr2 UTm.pi (instUnivSubst sub j s d) ih
    | .lam d b => by
      have ih := instUnivSubst sub (j + 1) (shift 1 0 s) b
      rw [instUnivShift sub 1 0 s] at ih
      exact congr2 UTm.lam (instUnivSubst sub j s d) ih
    | .app f a => congr2 UTm.app (instUnivSubst sub j s f) (instUnivSubst sub j s a)
    | .letBind t v b => by
      have ih := instUnivSubst sub (j + 1) (shift 1 0 s) b
      rw [instUnivShift sub 1 0 s] at ih
      exact congr3 UTm.letBind (instUnivSubst sub j s t) (instUnivSubst sub j s v) ih
    | .fix t b => by
      have ih := instUnivSubst sub (j + 1) (shift 1 0 s) b
      rw [instUnivShift sub 1 0 s] at ih
      exact congr2 UTm.fix (instUnivSubst sub j s t) ih
    | .ctor tag ci ls args =>
      congrArg (UTm.ctor tag ci (ls.map (instLevel sub))) (instUnivSubstList sub j s args)
    | .recTm tag ml ls m mins maj =>
      congr3 (UTm.recTm tag (instLevel sub ml) (ls.map (instLevel sub)))
        (instUnivSubst sub j s m) (instUnivSubstList sub j s mins) (instUnivSubst sub j s maj)

  theorem instUnivSubstList (sub : Nat → XingLevel) (j : Nat) (s : UTm) :
      ∀ xs : List UTm,
        instUnivList sub (substAtList j s xs) =
        substAtList j (instUnivTm sub s) (instUnivList sub xs)
    | [] => rfl
    | x :: xs => congr2 List.cons (instUnivSubst sub j s x) (instUnivSubstList sub j s xs)
end

private theorem mapInstLevelComp (s₁ s₂ : Nat → XingLevel) :
    ∀ ls : List XingLevel,
      (ls.map (instLevel s₁)).map (instLevel s₂) =
      ls.map (instLevel (fun p => instLevel s₂ (s₁ p)))
  | [] => rfl
  | l :: ls => congr2 List.cons (instLevelComp s₁ s₂ l) (mapInstLevelComp s₁ s₂ ls)

mutual
  theorem instUnivComp (s₁ s₂ : Nat → XingLevel) :
      ∀ t : UTm,
        instUnivTm s₂ (instUnivTm s₁ t) =
        instUnivTm (fun p => instLevel s₂ (s₁ p)) t
    | .var _ => rfl
    | .sort l => congrArg UTm.sort (instLevelComp s₁ s₂ l)
    | .const id ls => congrArg (UTm.const id) (mapInstLevelComp s₁ s₂ ls)
    | .ind tag ls => congrArg (UTm.ind tag) (mapInstLevelComp s₁ s₂ ls)
    | .pi d c => congr2 UTm.pi (instUnivComp s₁ s₂ d) (instUnivComp s₁ s₂ c)
    | .lam d b => congr2 UTm.lam (instUnivComp s₁ s₂ d) (instUnivComp s₁ s₂ b)
    | .app f a => congr2 UTm.app (instUnivComp s₁ s₂ f) (instUnivComp s₁ s₂ a)
    | .letBind t v b =>
      congr3 UTm.letBind (instUnivComp s₁ s₂ t) (instUnivComp s₁ s₂ v) (instUnivComp s₁ s₂ b)
    | .fix t b => congr2 UTm.fix (instUnivComp s₁ s₂ t) (instUnivComp s₁ s₂ b)
    | .ctor tag ci ls args =>
      congr2 (UTm.ctor tag ci) (mapInstLevelComp s₁ s₂ ls) (instUnivCompList s₁ s₂ args)
    | .recTm tag ml ls m mins maj => by
      change UTm.recTm tag (instLevel s₂ (instLevel s₁ ml)) ((ls.map (instLevel s₁)).map (instLevel s₂))
          (instUnivTm s₂ (instUnivTm s₁ m)) (instUnivList s₂ (instUnivList s₁ mins))
          (instUnivTm s₂ (instUnivTm s₁ maj)) =
        UTm.recTm tag (instLevel (fun p => instLevel s₂ (s₁ p)) ml)
          (ls.map (instLevel (fun p => instLevel s₂ (s₁ p))))
          (instUnivTm (fun p => instLevel s₂ (s₁ p)) m)
          (instUnivList (fun p => instLevel s₂ (s₁ p)) mins)
          (instUnivTm (fun p => instLevel s₂ (s₁ p)) maj)
      rw [instLevelComp s₁ s₂ ml, mapInstLevelComp s₁ s₂ ls]
      exact congr3 (UTm.recTm tag (instLevel (fun p => instLevel s₂ (s₁ p)) ml)
          (ls.map (instLevel (fun p => instLevel s₂ (s₁ p)))))
        (instUnivComp s₁ s₂ m) (instUnivCompList s₁ s₂ mins) (instUnivComp s₁ s₂ maj)

  theorem instUnivCompList (s₁ s₂ : Nat → XingLevel) :
      ∀ xs : List UTm,
        instUnivList s₂ (instUnivList s₁ xs) =
        instUnivList (fun p => instLevel s₂ (s₁ p)) xs
    | [] => rfl
    | x :: xs => congr2 List.cons (instUnivComp s₁ s₂ x) (instUnivCompList s₁ s₂ xs)
end

theorem shiftMkPisClosed (d : Nat) :
    ∀ (ds : List UTm) (c : Nat) (ret : UTm),
      isClosedAtList c ds = true →
      shift d c (mkPis ds ret) = mkPis ds (shift d (c + ds.length) ret)
  | [], c, ret, _ => rfl
  | a :: as, c, ret, h => by
    have ⟨ha, has⟩ := boolAndTrue h
    change UTm.pi (shift d c a) (shift d (c + 1) (mkPis as ret)) =
      UTm.pi a (mkPis as (shift d (c + (as.length + 1)) ret))
    rw [shiftClosedEq d c a ha,
        shiftMkPisClosed d as (c + 1) ret (isClosedAtMonoList (Nat.le_succ c) as has)]
    have hidx : (c + 1) + as.length = c + (as.length + 1) :=
      (Nat.add_assoc c 1 as.length).trans
        (congrArg (Nat.add c) (Nat.add_comm 1 as.length))
    rw [hidx]

theorem substMkPisClosed (s : UTm) :
    ∀ (ds : List UTm) (j : Nat) (ret : UTm),
      isClosedAtList j ds = true →
      substAt j s (mkPis ds ret) = mkPis ds (substAt (j + ds.length) (shift ds.length 0 s) ret)
  | [], j, ret, _ => by
    change substAt j s ret = substAt (j + 0) (shift 0 0 s) ret
    rw [Nat.add_zero, shiftZero 0 s]
  | a :: as, j, ret, h => by
    have ⟨ha, has⟩ := boolAndTrue h
    change UTm.pi (substAt j s a) (substAt (j + 1) (shift 1 0 s) (mkPis as ret)) =
      UTm.pi a (mkPis as (substAt (j + (as.length + 1)) (shift (as.length + 1) 0 s) ret))
    rw [substClosedEq s j a ha,
        substMkPisClosed (shift 1 0 s) as (j + 1) ret (isClosedAtMonoList (Nat.le_succ j) as has),
        shiftAdd 1 as.length 0 s]
    have hidx : (j + 1) + as.length = j + (as.length + 1) :=
      (Nat.add_assoc j 1 as.length).trans (congrArg (Nat.add j) (Nat.add_comm 1 as.length))
    have hlen : 1 + as.length = as.length + 1 := Nat.add_comm 1 as.length
    rw [hidx, hlen]

theorem shiftMkLamsClosed (d : Nat) :
    ∀ (ds : List UTm) (c : Nat) (body : UTm),
      isClosedAtList c ds = true →
      shift d c (mkLams ds body) = mkLams ds (shift d (c + ds.length) body)
  | [], c, body, _ => rfl
  | a :: as, c, body, h => by
    have ⟨ha, has⟩ := boolAndTrue h
    change UTm.lam (shift d c a) (shift d (c + 1) (mkLams as body)) =
      UTm.lam a (mkLams as (shift d (c + (as.length + 1)) body))
    rw [shiftClosedEq d c a ha,
        shiftMkLamsClosed d as (c + 1) body (isClosedAtMonoList (Nat.le_succ c) as has)]
    have hidx : (c + 1) + as.length = c + (as.length + 1) :=
      (Nat.add_assoc c 1 as.length).trans (congrArg (Nat.add c) (Nat.add_comm 1 as.length))
    rw [hidx]

theorem substMkLamsClosed (s : UTm) :
    ∀ (ds : List UTm) (j : Nat) (body : UTm),
      isClosedAtList j ds = true →
      substAt j s (mkLams ds body) = mkLams ds (substAt (j + ds.length) (shift ds.length 0 s) body)
  | [], j, body, _ => by
    change substAt j s body = substAt (j + 0) (shift 0 0 s) body
    rw [Nat.add_zero, shiftZero 0 s]
  | a :: as, j, body, h => by
    have ⟨ha, has⟩ := boolAndTrue h
    change UTm.lam (substAt j s a) (substAt (j + 1) (shift 1 0 s) (mkLams as body)) =
      UTm.lam a (mkLams as (substAt (j + (as.length + 1)) (shift (as.length + 1) 0 s) body))
    rw [substClosedEq s j a ha,
        substMkLamsClosed (shift 1 0 s) as (j + 1) body (isClosedAtMonoList (Nat.le_succ j) as has),
        shiftAdd 1 as.length 0 s]
    have hidx : (j + 1) + as.length = j + (as.length + 1) :=
      (Nat.add_assoc j 1 as.length).trans (congrArg (Nat.add j) (Nat.add_comm 1 as.length))
    have hlen : 1 + as.length = as.length + 1 := Nat.add_comm 1 as.length
    rw [hidx, hlen]

theorem instUnivMkPis (sub : Nat → XingLevel) :
    ∀ (ds : List UTm) (ret : UTm),
      instUnivTm sub (mkPis ds ret) = mkPis (instUnivList sub ds) (instUnivTm sub ret)
  | [], _ => rfl
  | _ :: ds, ret => congrArg (UTm.pi _) (instUnivMkPis sub ds ret)

theorem instUnivMkLams (sub : Nat → XingLevel) :
    ∀ (ds : List UTm) (body : UTm),
      instUnivTm sub (mkLams ds body) = mkLams (instUnivList sub ds) (instUnivTm sub body)
  | [], _ => rfl
  | _ :: ds, body => congrArg (UTm.lam _) (instUnivMkLams sub ds body)

/-! ### Global Signature (`Sig`), Inductive Environment (`IndEnv`), Wall & Level Equality -/

/-- Universe-polymorphic global signature matching `daoli-wen-li/src/check.rs`. -/
structure Sig where
  arity : Nat → Nat
  tyOf : Nat → Option UTm
  defOf : Nat → Option UTm
  wallOf : Nat → WallMask

/-- Closed constructor field specification (matching `XingInductiveMeta.lean`). -/
inductive FieldSpec where
  | nonRec (ty : UTm) (lvl : XingLevel)
  | directRec
  | posArrow (doms : List UTm) (domLvls : List XingLevel)

structure CtorSpec where
  fields : List FieldSpec

structure IndEntry where
  arityLvl : XingLevel
  ctors : List CtorSpec
  largeElim : Bool

/-- Registered inductive environment indexed by nominal tag. -/
abbrev IndEnv := Nat → Option IndEntry

def getCtorSpec : List CtorSpec → Nat → Option CtorSpec
  | [], _ => none
  | c :: _, 0 => some c
  | _ :: cs, i + 1 => getCtorSpec cs i

def lookupCtorSpec (env : IndEnv) (tag ci : Nat) : Option CtorSpec :=
  match env tag with
  | none => none
  | some entry => getCtorSpec entry.ctors ci

def fieldSpecClosed : FieldSpec → Bool
  | .nonRec ty _ => isClosedAt 0 ty
  | .directRec => true
  | .posArrow doms _ => isClosedAtList 0 doms

def allFieldsClosed : List FieldSpec → Bool
  | [] => true
  | f :: fs => fieldSpecClosed f && allFieldsClosed fs

mutual
  /-- Every inductive tag (`ind`/`ctor`/`recTm`) occurring syntactically in `t`
      is strictly below `bound`. -/
  def tmIndsLt (bound : Nat) : UTm → Bool
    | .var _ => true
    | .sort _ => true
    | .const _ _ => true
    | .ind t _ => natBlt t bound
    | .pi d c => tmIndsLt bound d && tmIndsLt bound c
    | .lam d b => tmIndsLt bound d && tmIndsLt bound b
    | .app f a => tmIndsLt bound f && tmIndsLt bound a
    | .letBind t v b => tmIndsLt bound t && tmIndsLt bound v && tmIndsLt bound b
    | .fix t b => tmIndsLt bound t && tmIndsLt bound b
    | .ctor t _ _ args => natBlt t bound && tmListIndsLt bound args
    | .recTm t _ _ m mins maj =>
      natBlt t bound && tmIndsLt bound m && tmListIndsLt bound mins && tmIndsLt bound maj

  def tmListIndsLt (bound : Nat) : List UTm → Bool
    | [] => true
    | t :: ts => tmIndsLt bound t && tmListIndsLt bound ts
end

/-- Strict positivity and tag stratification for a constructor field specification:
    non-recursive fields and `posArrow` domains may only mention inductive tags `< tag`,
    preventing direct self-occurrence (negative or otherwise) and mutual `tag' ≥ tag` cycles.
    Recursive occurrences of `tag` are permitted only via `.directRec` or the implicit
    positive codomain of `.posArrow`. -/
def fieldSpecIndsLt (tag : Nat) : FieldSpec → Bool
  | .nonRec ty _ => tmIndsLt tag ty
  | .directRec => true
  | .posArrow doms _ => tmListIndsLt tag doms

def allFieldsIndsLt (tag : Nat) : List FieldSpec → Bool
  | [] => true
  | f :: fs => fieldSpecIndsLt tag f && allFieldsIndsLt tag fs

mutual
  /-- Whether constant `cid` occurs syntactically anywhere in `t`. -/
  def tmMentionsConst (cid : Nat) : UTm → Bool
    | .var _ => false
    | .sort _ => false
    | .const id _ => natEqBool cid id
    | .ind _ _ => false
    | .pi d c => tmMentionsConst cid d || tmMentionsConst cid c
    | .lam d b => tmMentionsConst cid d || tmMentionsConst cid b
    | .app f a => tmMentionsConst cid f || tmMentionsConst cid a
    | .letBind t v b =>
      tmMentionsConst cid t || tmMentionsConst cid v || tmMentionsConst cid b
    | .fix t b => tmMentionsConst cid t || tmMentionsConst cid b
    | .ctor _ _ _ args => tmListMentionsConst cid args
    | .recTm _ _ _ m mins maj =>
      tmMentionsConst cid m || tmListMentionsConst cid mins || tmMentionsConst cid maj

  def tmListMentionsConst (cid : Nat) : List UTm → Bool
    | [] => false
    | t :: ts => tmMentionsConst cid t || tmListMentionsConst cid ts
end

/-- Whether constant `cid` occurs syntactically in a non-recursive field or `posArrow` domain. -/
def fieldSpecMentionsConst (cid : Nat) : FieldSpec → Bool
  | .nonRec ty _ => tmMentionsConst cid ty
  | .directRec => false
  | .posArrow doms _ => tmListMentionsConst cid doms

/-- Transitive reference relation through transparent `sig.defOf` bodies. -/
inductive ConstReaches (sig : Sig) : Nat → Nat → Prop where
  | base {src dst : Nat} {d : UTm} :
      sig.defOf src = some d →
      tmMentionsConst dst d = true →
      ConstReaches sig src dst
  | step {src mid dst : Nat} {d : UTm} :
      ConstReaches sig src mid →
      sig.defOf mid = some d →
      tmMentionsConst dst d = true →
      ConstReaches sig src dst

/-- Transparent constant definitions form no self-referential or mutual cycles. -/
def SigDefAcyclic (sig : Sig) : Prop :=
  ∀ id, ¬ ConstReaches sig id id

/-- Constants are declared one after another: the type and the body of each mention only constants
    of smaller rank. This is stronger than `SigDefAcyclic`, which allows the endless chain
    `c₀ := c₁`, `c₁ := c₂`, … (`XingEnvBoundary.declOrderNeeded`). -/
def SigDeclOrdered (sig : Sig) : Prop :=
  ∃ rank : Nat → Nat, ∀ id t, (sig.tyOf id = some t ∨ sig.defOf id = some t) →
    ∀ c, tmMentionsConst c t = true → rank c < rank id

theorem SigDeclOrdered.acyclic {sig : Sig} (h : SigDeclOrdered sig) : SigDefAcyclic sig := by
  have ⟨rank, hr⟩ := h
  have down : ∀ {a b : Nat}, ConstReaches sig a b → rank b < rank a := by
    intro a b hab
    induction hab with
    | base hd hm => exact hr _ _ (.inr hd) _ hm
    | step _ hd hm ih => exact Nat.lt_trans (hr _ _ (.inr hd) _ hm) ih
  exact fun id hid => Nat.lt_irrefl _ (down hid)

/-- Every transparent constant reachable (directly or through any chain of `sig.defOf` unfoldings)
    from a non-recursive field or `posArrow` domain of inductive `tag` has all inductive tags
    in its definition body strictly `< tag`. -/
def IndFieldsConstSafe (env : IndEnv) (sig : Sig) : Prop :=
  ∀ tag entry, env tag = some entry →
    ∀ spec, (∃ ci, getCtorSpec entry.ctors ci = some spec) →
      ∀ f, f ∈ spec.fields →
        ∀ cid, fieldSpecMentionsConst cid f = true →
          (∀ d, sig.defOf cid = some d → tmIndsLt tag d = true) ∧
          (∀ cid' d', ConstReaches sig cid cid' → sig.defOf cid' = some d' → tmIndsLt tag d' = true)

def fieldTm (tag : Nat) (lvls : List XingLevel) : FieldSpec → UTm
  | .nonRec ty _ => instUnivTm (levelAt lvls) ty
  | .directRec => .ind tag lvls
  | .posArrow doms _ => mkPis (instUnivList (levelAt lvls) doms) (.ind tag lvls)

def ihFn (tag : Nat) (ml : XingLevel) (lvls : List XingLevel)
    (motive : UTm) (minors : List UTm) (f : FieldSpec) (x : UTm) : Option UTm :=
  match f with
  | .nonRec _ _ => none
  | .directRec => some (.recTm tag ml lvls motive minors x)
  | .posArrow doms _ =>
    let k := doms.length
    some (mkLams (instUnivList (levelAt lvls) doms)
      (.recTm tag ml lvls (shift k 0 motive) (shiftList k 0 minors)
        (mkApps (shift k 0 x) (revVars k))))

def buildIhs (tag : Nat) (ml : XingLevel) (lvls : List XingLevel)
    (motive : UTm) (minors : List UTm) : List FieldSpec → List UTm → List UTm
  | [], _ => []
  | _ :: _, [] => []
  | f :: fs, a :: as =>
    match ihFn tag ml lvls motive minors f a with
    | none => buildIhs tag ml lvls motive minors fs as
    | some ih => ih :: buildIhs tag ml lvls motive minors fs as

/-- Right-hand side of ι-reduction for `recTm tag ml lvls motive minors (ctor tag ci clvls args)`. -/
def iotaRhs (tag ci : Nat) (ml : XingLevel) (lvls : List XingLevel)
    (motive : UTm) (minors args : List UTm) (fs : List FieldSpec) : UTm :=
  mkApps (getTmOrSort0 minors ci) (args ++ buildIhs tag ml lvls motive minors fs args)

mutual
  /-- Monotonic 4-bit epistemic wall taint of a term under signature `sig`. -/
  def wallOfTm (sig : Sig) : UTm → WallMask
    | .var _ => WallMask.li
    | .sort _ => WallMask.li
    | .const id _ => sig.wallOf id
    | .ind _ _ => WallMask.li
    | .pi d c => wallJoin (wallOfTm sig d) (wallOfTm sig c)
    | .lam d b => wallJoin (wallOfTm sig d) (wallOfTm sig b)
    | .app f a => wallJoin (wallOfTm sig f) (wallOfTm sig a)
    | .letBind t v b => wallJoin (wallOfTm sig t) (wallJoin (wallOfTm sig v) (wallOfTm sig b))
    | .fix t b => wallJoin WallMask.yunBit (wallJoin (wallOfTm sig t) (wallOfTm sig b))
    | .ctor _ _ _ args => wallOfList sig args
    | .recTm _ _ _ m mins maj =>
      wallJoin (wallOfTm sig m) (wallJoin (wallOfList sig mins) (wallOfTm sig maj))

  def wallOfList (sig : Sig) : List UTm → WallMask
    | [] => WallMask.li
    | t :: ts => wallJoin (wallOfTm sig t) (wallOfList sig ts)
end

/-- `FieldSpec` types contain zero non-`LI` taint (pure `理` inductive signatures). -/
def fieldSpecWallLi (sig : Sig) : FieldSpec → Prop
  | .nonRec ty _ => wallOfTm sig ty = WallMask.li
  | .directRec => True
  | .posArrow doms _ => wallOfList sig doms = WallMask.li

/-- Universe of a constructor field of an inductive living in `Sort arity`: the declared level of a
    non-recursive field, `arity` for a direct recursive field, and
    `imax d₁ (imax d₂ (… arity))` for `Π (_ : D₁) (_ : D₂) …, Self`. -/
def fieldLvl (arity : XingLevel) : FieldSpec → XingLevel
  | .nonRec _ l => l
  | .directRec => arity
  | .posArrow _ dlvls => dlvls.foldr .imax arity

/-- Constructor field universe bound (`LiError::CtorUniverse` in `inductive.rs`): unless the
    inductive is always a proposition, no field may live in a larger universe than it does. -/
def CtorUnivOk (arity : XingLevel) (fields : List FieldSpec) : Prop :=
  levelIsAlwaysZero arity ∨ ∀ f, f ∈ fields → levelLeq (fieldLvl arity f) arity

/-- Large elimination gate (`large` in `inductive.rs`): an entry with a constructor may set
    `largeElim` only if it is never a proposition, or that constructor is its only one and all
    of its fields are propositions. An entry without constructors may always set it. -/
def LargeElimOk (entry : IndEntry) (spec : CtorSpec) : Prop :=
  entry.largeElim = true →
    levelNeverZero entry.arityLvl ∨
      (entry.ctors.length = 1 ∧
        ∀ f, f ∈ spec.fields → levelIsAlwaysZero (fieldLvl entry.arityLvl f))

/-- Admission conditions on constructor shapes, as in `daoli-wen-li/src/inductive.rs`: closed
    fields, strict positivity by tag stratification, the field universe bound and the large
    elimination gate. Confluence and subject reduction use only closedness. The other three
    are there to keep the empty type from being inhabited; that they suffice is not proved.
    `XingEnvBoundary` gives a closed inhabitant when either of the last two is dropped. -/
def EnvWf (env : IndEnv) : Prop :=
  ∀ tag entry, env tag = some entry →
    ∀ spec, (∃ ci, getCtorSpec entry.ctors ci = some spec) →
      allFieldsClosed spec.fields = true ∧ allFieldsIndsLt tag spec.fields = true ∧
        CtorUnivOk entry.arityLvl spec.fields ∧ LargeElimOk entry spec

def EnvWallLi (env : IndEnv) (sig : Sig) : Prop :=
  ∀ tag entry, env tag = some entry →
    ∀ spec, (∃ ci, getCtorSpec entry.ctors ci = some spec) →
      ∀ f, f ∈ spec.fields → fieldSpecWallLi sig f

def SigClosed (sig : Sig) : Prop :=
  ∀ id d, sig.defOf id = some d → isClosedAt 0 d = true

def SigWallBound (sig : Sig) : Prop :=
  ∀ id d, sig.defOf id = some d → wallLe (wallOfTm sig d) (sig.wallOf id)

/-- Context lookup for types (shifting up by `k + 1` as we pass binders). -/
def lookupTy : List CtxEntry → Nat → Option UTm
  | [], _ => none
  | .bind A :: _, 0 => some (shift 1 0 A)
  | .defn A _ :: _, 0 => some (shift 1 0 A)
  | _ :: Γ, k + 1 => (lookupTy Γ k).map (shift 1 0)

/-- Context lookup for transparent local `let` values (shifting up by `k + 1`). -/
def lookupVal : List CtxEntry → Nat → Option UTm
  | [], _ => none
  | .bind _ :: _, 0 => none
  | .defn _ v :: _, 0 => some (shift 1 0 v)
  | _ :: Γ, k + 1 => (lookupVal Γ k).map (shift 1 0)

mutual
  /-- Term equality up to semantic `LevelEq` (bisimulation for universe levels). -/
  inductive TermLevelEq : UTm → UTm → Prop where
    | var (k : Nat) : TermLevelEq (.var k) (.var k)
    | sort {l₁ l₂ : XingLevel} : LevelEq l₁ l₂ → TermLevelEq (.sort l₁) (.sort l₂)
    | const (id : Nat) {l₁ l₂ : List XingLevel} :
        LevelListEq l₁ l₂ → TermLevelEq (.const id l₁) (.const id l₂)
    | ind (tag : Nat) {l₁ l₂ : List XingLevel} :
        LevelListEq l₁ l₂ → TermLevelEq (.ind tag l₁) (.ind tag l₂)
    | pi {a₁ a₂ b₁ b₂ : UTm} :
        TermLevelEq a₁ a₂ → TermLevelEq b₁ b₂ → TermLevelEq (.pi a₁ b₁) (.pi a₂ b₂)
    | lam {a₁ a₂ b₁ b₂ : UTm} :
        TermLevelEq a₁ a₂ → TermLevelEq b₁ b₂ → TermLevelEq (.lam a₁ b₁) (.lam a₂ b₂)
    | app {f₁ f₂ a₁ a₂ : UTm} :
        TermLevelEq f₁ f₂ → TermLevelEq a₁ a₂ → TermLevelEq (.app f₁ a₁) (.app f₂ a₂)
    | letBind {t₁ t₂ v₁ v₂ b₁ b₂ : UTm} :
        TermLevelEq t₁ t₂ → TermLevelEq v₁ v₂ → TermLevelEq b₁ b₂ →
        TermLevelEq (.letBind t₁ v₁ b₁) (.letBind t₂ v₂ b₂)
    | fix {t₁ t₂ b₁ b₂ : UTm} :
        TermLevelEq t₁ t₂ → TermLevelEq b₁ b₂ → TermLevelEq (.fix t₁ b₁) (.fix t₂ b₂)
    | ctor (tag ci : Nat) {l₁ l₂ : List XingLevel} {a₁ a₂ : List UTm} :
        LevelListEq l₁ l₂ → TermListLevelEq a₁ a₂ →
        TermLevelEq (.ctor tag ci l₁ a₁) (.ctor tag ci l₂ a₂)
    | recTm (tag : Nat) {ml₁ ml₂ : XingLevel} {l₁ l₂ : List XingLevel}
            {m₁ m₂ maj₁ maj₂ : UTm} {ms₁ ms₂ : List UTm} :
        LevelEq ml₁ ml₂ → LevelListEq l₁ l₂ →
        TermLevelEq m₁ m₂ → TermListLevelEq ms₁ ms₂ → TermLevelEq maj₁ maj₂ →
        TermLevelEq (.recTm tag ml₁ l₁ m₁ ms₁ maj₁) (.recTm tag ml₂ l₂ m₂ ms₂ maj₂)

  inductive TermListLevelEq : List UTm → List UTm → Prop where
    | nil : TermListLevelEq [] []
    | cons {x₁ x₂ : UTm} {xs₁ xs₂ : List UTm} :
        TermLevelEq x₁ x₂ → TermListLevelEq xs₁ xs₂ → TermListLevelEq (x₁ :: xs₁) (x₂ :: xs₂)
end

/-! ## 6. Auxiliary `ihFn`/`buildIhs`/`iotaRhs`, Wall & `TermLevelEq` Lemmas -/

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

theorem wallJoinLiLeft (a : WallMask) : wallJoin WallMask.li a = a :=
  wallMaskExt (boolOrFalseLeft a.yan) (boolOrFalseLeft a.yuan)
    (boolOrFalseLeft a.wen) (boolOrFalseLeft a.yun)

theorem wallJoinLiRight (a : WallMask) : wallJoin a WallMask.li = a :=
  (wallJoinComm a WallMask.li).trans (wallJoinLiLeft a)

mutual
  theorem wallOfShift (sig : Sig) (d c : Nat) :
      ∀ t : UTm, wallOfTm sig (shift d c t) = wallOfTm sig t
    | .var k => by
      show wallOfTm sig (match natBle c k with | true => UTm.var (k + d) | false => UTm.var k) = WallMask.li
      cases natBle c k <;> rfl
    | .sort _ => rfl
    | .const _ _ => rfl
    | .ind _ _ => rfl
    | .pi a b => congr2 wallJoin (wallOfShift sig d c a) (wallOfShift sig d (c + 1) b)
    | .lam a b => congr2 wallJoin (wallOfShift sig d c a) (wallOfShift sig d (c + 1) b)
    | .app f a => congr2 wallJoin (wallOfShift sig d c f) (wallOfShift sig d c a)
    | .letBind t v b =>
      congr2 wallJoin (wallOfShift sig d c t)
        (congr2 wallJoin (wallOfShift sig d c v) (wallOfShift sig d (c + 1) b))
    | .fix t b =>
      congrArg (wallJoin WallMask.yunBit)
        (congr2 wallJoin (wallOfShift sig d c t) (wallOfShift sig d (c + 1) b))
    | .ctor _ _ _ args => wallOfListShift sig d c args
    | .recTm _ _ _ m mins maj =>
      congr2 wallJoin (wallOfShift sig d c m)
        (congr2 wallJoin (wallOfListShift sig d c mins) (wallOfShift sig d c maj))

  theorem wallOfListShift (sig : Sig) (d c : Nat) :
      ∀ xs : List UTm, wallOfList sig (shiftList d c xs) = wallOfList sig xs
    | [] => rfl
    | x :: xs => congr2 wallJoin (wallOfShift sig d c x) (wallOfListShift sig d c xs)
end

mutual
  theorem wallOfSubstLe (sig : Sig) (j : Nat) (s : UTm) :
      ∀ t : UTm, wallLe (wallOfTm sig (substAt j s t)) (wallJoin (wallOfTm sig t) (wallOfTm sig s))
    | .var k => by
      show wallLe (wallOfTm sig (match natCmp k j with
        | .lt => UTm.var k | .eq => s | .gt => UTm.var (k - 1)))
        (wallJoin WallMask.li (wallOfTm sig s))
      cases natCmp k j
      · exact wallLeLi _
      · exact wallLeJoinRight _ _
      · exact wallLeLi _
    | .sort _ => wallLeLi _
    | .const id _ => wallLeJoinLeft (sig.wallOf id) _
    | .ind _ _ => wallLeLi _
    | .pi a b => by
      have ihb := wallOfSubstLe sig (j + 1) (shift 1 0 s) b
      rw [wallOfShift sig 1 0 s] at ihb
      exact wallLeTrans (wallJoinMono (wallOfSubstLe sig j s a) ihb) (wallJoinDistRight _ _ _)
    | .lam a b => by
      have ihb := wallOfSubstLe sig (j + 1) (shift 1 0 s) b
      rw [wallOfShift sig 1 0 s] at ihb
      exact wallLeTrans (wallJoinMono (wallOfSubstLe sig j s a) ihb) (wallJoinDistRight _ _ _)
    | .app f a =>
      wallLeTrans (wallJoinMono (wallOfSubstLe sig j s f) (wallOfSubstLe sig j s a)) (wallJoinDistRight _ _ _)
    | .letBind t v b => by
      have ihb := wallOfSubstLe sig (j + 1) (shift 1 0 s) b
      rw [wallOfShift sig 1 0 s] at ihb
      exact wallLeTrans
        (wallJoinMono (wallOfSubstLe sig j s t) (wallJoinMono (wallOfSubstLe sig j s v) ihb))
        (wallJoinDist3Right _ _ _ _)
    | .fix t b => by
      have ihb := wallOfSubstLe sig (j + 1) (shift 1 0 s) b
      rw [wallOfShift sig 1 0 s] at ihb
      exact wallLeTrans
        (wallJoinMono (wallLeRefl _) (wallJoinMono (wallOfSubstLe sig j s t) ihb))
        (wallJoinDistFixRight _ _ _)
    | .ctor _ _ _ args => wallOfListSubstLe sig j s args
    | .recTm _ _ _ m mins maj =>
      wallLeTrans
        (wallJoinMono (wallOfSubstLe sig j s m)
          (wallJoinMono (wallOfListSubstLe sig j s mins) (wallOfSubstLe sig j s maj)))
        (wallJoinDist3Right _ _ _ _)

  theorem wallOfListSubstLe (sig : Sig) (j : Nat) (s : UTm) :
      ∀ xs : List UTm,
        wallLe (wallOfList sig (substAtList j s xs)) (wallJoin (wallOfList sig xs) (wallOfTm sig s))
    | [] => wallLeLi _
    | x :: xs =>
      wallLeTrans (wallJoinMono (wallOfSubstLe sig j s x) (wallOfListSubstLe sig j s xs))
        (wallJoinDistRight _ _ _)
end

mutual
  theorem wallOfInstUniv (sig : Sig) (sub : Nat → XingLevel) :
      ∀ t : UTm, wallOfTm sig (instUnivTm sub t) = wallOfTm sig t
    | .var _ => rfl
    | .sort _ => rfl
    | .const _ _ => rfl
    | .ind _ _ => rfl
    | .pi a b => congr2 wallJoin (wallOfInstUniv sig sub a) (wallOfInstUniv sig sub b)
    | .lam a b => congr2 wallJoin (wallOfInstUniv sig sub a) (wallOfInstUniv sig sub b)
    | .app f a => congr2 wallJoin (wallOfInstUniv sig sub f) (wallOfInstUniv sig sub a)
    | .letBind t v b =>
      congr2 wallJoin (wallOfInstUniv sig sub t)
        (congr2 wallJoin (wallOfInstUniv sig sub v) (wallOfInstUniv sig sub b))
    | .fix t b =>
      congrArg (wallJoin WallMask.yunBit)
        (congr2 wallJoin (wallOfInstUniv sig sub t) (wallOfInstUniv sig sub b))
    | .ctor _ _ _ args => wallOfListInstUniv sig sub args
    | .recTm _ _ _ m mins maj =>
      congr2 wallJoin (wallOfInstUniv sig sub m)
        (congr2 wallJoin (wallOfListInstUniv sig sub mins) (wallOfInstUniv sig sub maj))

  theorem wallOfListInstUniv (sig : Sig) (sub : Nat → XingLevel) :
      ∀ xs : List UTm, wallOfList sig (instUnivList sub xs) = wallOfList sig xs
    | [] => rfl
    | x :: xs => congr2 wallJoin (wallOfInstUniv sig sub x) (wallOfListInstUniv sig sub xs)
end

private theorem wallOfListAppend (sig : Sig) :
    ∀ xs ys : List UTm, wallOfList sig (xs ++ ys) = wallJoin (wallOfList sig xs) (wallOfList sig ys)
  | [], ys => (wallJoinLiLeft (wallOfList sig ys)).symm
  | x :: xs, ys => by
    show wallJoin (wallOfTm sig x) (wallOfList sig (xs ++ ys)) =
      wallJoin (wallJoin (wallOfTm sig x) (wallOfList sig xs)) (wallOfList sig ys)
    rw [wallOfListAppend sig xs ys]
    exact (wallJoinAssoc (wallOfTm sig x) (wallOfList sig xs) (wallOfList sig ys)).symm

private theorem wallOfMkApps (sig : Sig) :
    ∀ (fn : UTm) (xs : List UTm),
      wallOfTm sig (mkApps fn xs) = wallJoin (wallOfTm sig fn) (wallOfList sig xs)
  | fn, [] => (wallJoinLiRight (wallOfTm sig fn)).symm
  | fn, x :: xs => by
    show wallOfTm sig (mkApps (.app fn x) xs) =
      wallJoin (wallOfTm sig fn) (wallJoin (wallOfTm sig x) (wallOfList sig xs))
    rw [wallOfMkApps sig (.app fn x) xs]
    exact wallJoinAssoc (wallOfTm sig fn) (wallOfTm sig x) (wallOfList sig xs)

private theorem wallOfMkLams (sig : Sig) :
    ∀ (ds : List UTm) (body : UTm),
      wallOfTm sig (mkLams ds body) = wallJoin (wallOfList sig ds) (wallOfTm sig body)
  | [], body => (wallJoinLiLeft (wallOfTm sig body)).symm
  | d :: ds, body => by
    show wallJoin (wallOfTm sig d) (wallOfTm sig (mkLams ds body)) =
      wallJoin (wallJoin (wallOfTm sig d) (wallOfList sig ds)) (wallOfTm sig body)
    rw [wallOfMkLams sig ds body]
    exact (wallJoinAssoc (wallOfTm sig d) (wallOfList sig ds) (wallOfTm sig body)).symm

private theorem wallOfRevVars (sig : Sig) : ∀ k : Nat, wallOfList sig (revVars k) = WallMask.li
  | 0 => rfl
  | k + 1 => by
    show wallJoin WallMask.li (wallOfList sig (revVars k)) = WallMask.li
    rw [wallOfRevVars sig k]; rfl

private theorem wallOfGetTmLe (sig : Sig) :
    ∀ (xs : List UTm) (i : Nat), wallLe (wallOfTm sig (getTmOrSort0 xs i)) (wallOfList sig xs)
  | [], _ => wallLeLi _
  | x :: xs, 0 => wallLeJoinLeft (wallOfTm sig x) (wallOfList sig xs)
  | x :: xs, i + 1 => wallLeTrans (wallOfGetTmLe sig xs i) (wallLeJoinRight (wallOfTm sig x) _)

private theorem wallOfBuildIhsLe (sig : Sig) (tag : Nat) (ml : XingLevel) (lvls : List XingLevel)
    (motive : UTm) (mins : List UTm) :
    ∀ (fs : List FieldSpec) (args : List UTm),
      (∀ f, f ∈ fs → fieldSpecWallLi sig f) →
      wallLe (wallOfList sig (buildIhs tag ml lvls motive mins fs args))
             (wallJoin (wallOfTm sig motive) (wallJoin (wallOfList sig mins) (wallOfList sig args)))
  | [], _, _ => wallLeLi _
  | _ :: _, [], _ => wallLeLi _
  | f :: fs, a :: as, hfs => by
    have ih := wallOfBuildIhsLe sig tag ml lvls motive mins fs as (fun g hg => hfs g (List.Mem.tail _ hg))
    have ihW : wallLe (wallOfList sig (buildIhs tag ml lvls motive mins fs as))
        (wallJoin (wallOfTm sig motive) (wallJoin (wallOfList sig mins) (wallOfList sig (a :: as)))) :=
      wallLeTrans ih (wallJoinMono (wallLeRefl _) (wallJoinMono (wallLeRefl _) (wallLeJoinRight _ _)))
    cases f with
    | nonRec _ _ => exact ihW
    | directRec =>
      have hhead : wallLe (wallOfTm sig (.recTm tag ml lvls motive mins a))
          (wallJoin (wallOfTm sig motive) (wallJoin (wallOfList sig mins) (wallOfList sig (a :: as)))) :=
        wallJoinMono (wallLeRefl _) (wallJoinMono (wallLeRefl _) (wallLeJoinLeft _ _))
      exact wallJoinLub hhead ihW
    | posArrow doms _ =>
      have hli : wallOfList sig doms = WallMask.li := hfs (.posArrow doms _) (List.Mem.head _)
      have hhead : wallLe
          (wallOfTm sig (mkLams (instUnivList (levelAt lvls) doms)
            (.recTm tag ml lvls (shift doms.length 0 motive) (shiftList doms.length 0 mins)
              (mkApps (shift doms.length 0 a) (revVars doms.length)))))
          (wallJoin (wallOfTm sig motive) (wallJoin (wallOfList sig mins) (wallOfList sig (a :: as)))) := by
        rw [wallOfMkLams, wallOfListInstUniv, hli, wallJoinLiLeft]
        change wallLe
          (wallJoin (wallOfTm sig (shift doms.length 0 motive))
            (wallJoin (wallOfList sig (shiftList doms.length 0 mins))
              (wallOfTm sig (mkApps (shift doms.length 0 a) (revVars doms.length))))) _
        rw [wallOfShift, wallOfListShift, wallOfMkApps, wallOfShift, wallOfRevVars, wallJoinLiRight]
        exact wallJoinMono (wallLeRefl _) (wallJoinMono (wallLeRefl _) (wallLeJoinLeft _ _))
      exact wallJoinLub hhead ihW

theorem wallOfIotaRhsLe (sig : Sig) (tag ci : Nat) (ml : XingLevel) (lvls : List XingLevel)
    (motive : UTm) (mins args : List UTm) (fs : List FieldSpec)
    (hfs : ∀ f, f ∈ fs → fieldSpecWallLi sig f) :
    wallLe (wallOfTm sig (iotaRhs tag ci ml lvls motive mins args fs))
           (wallJoin (wallOfTm sig motive) (wallJoin (wallOfList sig mins) (wallOfList sig args))) := by
  unfold iotaRhs
  rw [wallOfMkApps, wallOfListAppend]
  refine wallJoinLub ?_ (wallJoinLub ?_ (wallOfBuildIhsLe sig tag ml lvls motive mins fs args hfs))
  · exact wallLeTrans (wallOfGetTmLe sig mins ci)
      (wallLeTrans (wallLeJoinLeft _ _) (wallLeJoinRight _ _))
  · exact wallLeTrans (wallLeJoinRight _ _) (wallLeJoinRight _ _)

/-! ### `shift`/`substAt`/`instUnivTm` on `fieldTm`, `ihFn`, `buildIhs`, `iotaRhs` -/

theorem shiftFieldTmClosed (d c tag : Nat) (lvls : List XingLevel) (f : FieldSpec)
    (hcl : fieldSpecClosed f = true) :
    shift d c (fieldTm tag lvls f) = fieldTm tag lvls f := by
  cases f with
  | nonRec ty _ =>
    exact shiftClosedEq d c (instUnivTm (levelAt lvls) ty)
      (isClosedAtMono (Nat.zero_le c) _ (instUnivClosed (levelAt lvls) 0 ty hcl))
  | directRec => rfl
  | posArrow doms _ =>
    rw [fieldTm, shiftMkPisClosed d (instUnivList (levelAt lvls) doms) c _
        (isClosedAtMonoList (Nat.zero_le c) _ (instUnivClosedList (levelAt lvls) 0 doms hcl))]
    rfl

theorem substFieldTmClosed (j : Nat) (s : UTm) (tag : Nat) (lvls : List XingLevel) (f : FieldSpec)
    (hcl : fieldSpecClosed f = true) :
    substAt j s (fieldTm tag lvls f) = fieldTm tag lvls f := by
  cases f with
  | nonRec ty _ =>
    exact substClosedEq s j (instUnivTm (levelAt lvls) ty)
      (isClosedAtMono (Nat.zero_le j) _ (instUnivClosed (levelAt lvls) 0 ty hcl))
  | directRec => rfl
  | posArrow doms _ =>
    rw [fieldTm, substMkPisClosed s (instUnivList (levelAt lvls) doms) j _
        (isClosedAtMonoList (Nat.zero_le j) _ (instUnivClosedList (levelAt lvls) 0 doms hcl))]
    rfl

private theorem instLevelPtwise {s₁ s₂ : Nat → XingLevel} (hs : ∀ p, s₁ p = s₂ p) :
    ∀ l : XingLevel, instLevel s₁ l = instLevel s₂ l
  | .zero => rfl
  | .param p => hs p
  | .succ a => congrArg XingLevel.succ (instLevelPtwise hs a)
  | .max a b => congr2 XingLevel.max (instLevelPtwise hs a) (instLevelPtwise hs b)
  | .imax a b => congr2 XingLevel.imax (instLevelPtwise hs a) (instLevelPtwise hs b)

private theorem mapInstLevelPtwise {s₁ s₂ : Nat → XingLevel} (hs : ∀ p, s₁ p = s₂ p) :
    ∀ ls : List XingLevel, ls.map (instLevel s₁) = ls.map (instLevel s₂)
  | [] => rfl
  | l :: ls => congr2 List.cons (instLevelPtwise hs l) (mapInstLevelPtwise hs ls)

mutual
  private theorem instUnivTmPtwise {s₁ s₂ : Nat → XingLevel} (hs : ∀ p, s₁ p = s₂ p) :
      ∀ u : UTm, instUnivTm s₁ u = instUnivTm s₂ u
    | .var _ => rfl
    | .sort l => congrArg UTm.sort (instLevelPtwise hs l)
    | .const id ls => congrArg (UTm.const id) (mapInstLevelPtwise hs ls)
    | .ind tag ls => congrArg (UTm.ind tag) (mapInstLevelPtwise hs ls)
    | .pi d c => congr2 UTm.pi (instUnivTmPtwise hs d) (instUnivTmPtwise hs c)
    | .lam d b => congr2 UTm.lam (instUnivTmPtwise hs d) (instUnivTmPtwise hs b)
    | .app f a => congr2 UTm.app (instUnivTmPtwise hs f) (instUnivTmPtwise hs a)
    | .letBind t v b =>
      congr3 UTm.letBind (instUnivTmPtwise hs t) (instUnivTmPtwise hs v) (instUnivTmPtwise hs b)
    | .fix t b => congr2 UTm.fix (instUnivTmPtwise hs t) (instUnivTmPtwise hs b)
    | .ctor tag ci ls args =>
      congr2 (UTm.ctor tag ci) (mapInstLevelPtwise hs ls) (instUnivListPtwise hs args)
    | .recTm tag ml ls m mins maj => by
      change UTm.recTm tag (instLevel s₁ ml) (ls.map (instLevel s₁))
          (instUnivTm s₁ m) (instUnivList s₁ mins) (instUnivTm s₁ maj) =
        UTm.recTm tag (instLevel s₂ ml) (ls.map (instLevel s₂))
          (instUnivTm s₂ m) (instUnivList s₂ mins) (instUnivTm s₂ maj)
      rw [instLevelPtwise hs ml, mapInstLevelPtwise hs ls]
      exact congr3 (UTm.recTm tag (instLevel s₂ ml) (ls.map (instLevel s₂)))
        (instUnivTmPtwise hs m) (instUnivListPtwise hs mins) (instUnivTmPtwise hs maj)

  private theorem instUnivListPtwise {s₁ s₂ : Nat → XingLevel} (hs : ∀ p, s₁ p = s₂ p) :
      ∀ us : List UTm, instUnivList s₁ us = instUnivList s₂ us
    | [] => rfl
    | x :: xs => congr2 List.cons (instUnivTmPtwise hs x) (instUnivListPtwise hs xs)
end

private theorem instUnivCompLevelAt (sub : Nat → XingLevel) (lvls : List XingLevel) (t : UTm) :
    instUnivTm sub (instUnivTm (levelAt lvls) t) =
    instUnivTm (levelAt (lvls.map (instLevel sub))) t :=
  (instUnivComp (levelAt lvls) sub t).trans
    (instUnivTmPtwise (fun p => (levelAtMap sub lvls p).symm) t)

private theorem instUnivCompListLevelAt (sub : Nat → XingLevel) (lvls : List XingLevel) (xs : List UTm) :
    instUnivList sub (instUnivList (levelAt lvls) xs) =
    instUnivList (levelAt (lvls.map (instLevel sub))) xs :=
  (instUnivCompList (levelAt lvls) sub xs).trans
    (instUnivListPtwise (fun p => (levelAtMap sub lvls p).symm) xs)

theorem instUnivFieldTm (sub : Nat → XingLevel) (tag : Nat) (lvls : List XingLevel) (f : FieldSpec) :
    instUnivTm sub (fieldTm tag lvls f) = fieldTm tag (lvls.map (instLevel sub)) f := by
  cases f with
  | nonRec ty _ => exact instUnivCompLevelAt sub lvls ty
  | directRec => rfl
  | posArrow doms _ =>
    show instUnivTm sub (mkPis (instUnivList (levelAt lvls) doms) (.ind tag lvls)) =
      mkPis (instUnivList (levelAt (lvls.map (instLevel sub))) doms) (.ind tag (lvls.map (instLevel sub)))
    rw [instUnivMkPis, instUnivCompListLevelAt]
    rfl

theorem shiftIhFnClosed (d c tag : Nat) (ml : XingLevel) (lvls : List XingLevel)
    (motive : UTm) (minors : List UTm) (f : FieldSpec) (x : UTm)
    (hcl : fieldSpecClosed f = true) :
    shift d c (match ihFn tag ml lvls motive minors f x with | some t => t | none => .sort .zero) =
    (match ihFn tag ml lvls (shift d c motive) (shiftList d c minors) f (shift d c x) with
      | some t => t | none => .sort .zero) := by
  cases f with
  | nonRec _ _ => rfl
  | directRec => rfl
  | posArrow doms _ =>
    have hdoms : isClosedAtList c (instUnivList (levelAt lvls) doms) = true :=
      isClosedAtMonoList (Nat.zero_le c) _ (instUnivClosedList (levelAt lvls) 0 doms hcl)
    have hlen : (instUnivList (levelAt lvls) doms).length = doms.length :=
      instUnivListLen (levelAt lvls) doms
    have hm : shift d (c + doms.length) (shift doms.length 0 motive) =
        shift doms.length 0 (shift d c motive) :=
      shiftShift doms.length d 0 c (Nat.zero_le c) motive
    have hmins : shiftList d (c + doms.length) (shiftList doms.length 0 minors) =
        shiftList doms.length 0 (shiftList d c minors) :=
      shiftListShift doms.length d 0 c (Nat.zero_le c) minors
    have hx : shift d (c + doms.length) (shift doms.length 0 x) =
        shift doms.length 0 (shift d c x) :=
      shiftShift doms.length d 0 c (Nat.zero_le c) x
    have hv : shiftList d (c + doms.length) (revVars doms.length) = revVars doms.length :=
      shiftRevVars d (c + doms.length) doms.length (Nat.le_add_left doms.length c)
    show shift d c (mkLams (instUnivList (levelAt lvls) doms)
        (.recTm tag ml lvls (shift doms.length 0 motive) (shiftList doms.length 0 minors)
          (mkApps (shift doms.length 0 x) (revVars doms.length)))) =
      mkLams (instUnivList (levelAt lvls) doms)
        (.recTm tag ml lvls (shift doms.length 0 (shift d c motive))
          (shiftList doms.length 0 (shiftList d c minors))
          (mkApps (shift doms.length 0 (shift d c x)) (revVars doms.length)))
    rw [shiftMkLamsClosed d (instUnivList (levelAt lvls) doms) c _ hdoms, hlen]
    apply congrArg (mkLams (instUnivList (levelAt lvls) doms))
    change UTm.recTm tag ml lvls (shift d (c + doms.length) (shift doms.length 0 motive))
        (shiftList d (c + doms.length) (shiftList doms.length 0 minors))
        (shift d (c + doms.length) (mkApps (shift doms.length 0 x) (revVars doms.length))) = _
    rw [hm, hmins, shiftMkApps, hx, hv]

theorem substIhFnClosed (j : Nat) (s : UTm) (tag : Nat) (ml : XingLevel) (lvls : List XingLevel)
    (motive : UTm) (minors : List UTm) (f : FieldSpec) (x : UTm)
    (hcl : fieldSpecClosed f = true) :
    substAt j s (match ihFn tag ml lvls motive minors f x with | some t => t | none => .sort .zero) =
    (match ihFn tag ml lvls (substAt j s motive) (substAtList j s minors) f (substAt j s x) with
      | some t => t | none => .sort .zero) := by
  cases f with
  | nonRec _ _ => rfl
  | directRec => rfl
  | posArrow doms _ =>
    have hdoms : isClosedAtList j (instUnivList (levelAt lvls) doms) = true :=
      isClosedAtMonoList (Nat.zero_le j) _ (instUnivClosedList (levelAt lvls) 0 doms hcl)
    have hlen : (instUnivList (levelAt lvls) doms).length = doms.length :=
      instUnivListLen (levelAt lvls) doms
    have hm : substAt (j + doms.length) (shift doms.length 0 s) (shift doms.length 0 motive) =
        shift doms.length 0 (substAt j s motive) :=
      (shiftSubstLe doms.length 0 j (Nat.zero_le j) s motive).symm
    have hmins : substAtList (j + doms.length) (shift doms.length 0 s) (shiftList doms.length 0 minors) =
        shiftList doms.length 0 (substAtList j s minors) :=
      (shiftListSubstLe doms.length 0 j (Nat.zero_le j) s minors).symm
    have hx : substAt (j + doms.length) (shift doms.length 0 s) (shift doms.length 0 x) =
        shift doms.length 0 (substAt j s x) :=
      (shiftSubstLe doms.length 0 j (Nat.zero_le j) s x).symm
    have hv : substAtList (j + doms.length) (shift doms.length 0 s) (revVars doms.length) = revVars doms.length :=
      substRevVars (j + doms.length) (shift doms.length 0 s) doms.length (Nat.le_add_left doms.length j)
    show substAt j s (mkLams (instUnivList (levelAt lvls) doms)
        (.recTm tag ml lvls (shift doms.length 0 motive) (shiftList doms.length 0 minors)
          (mkApps (shift doms.length 0 x) (revVars doms.length)))) =
      mkLams (instUnivList (levelAt lvls) doms)
        (.recTm tag ml lvls (shift doms.length 0 (substAt j s motive))
          (shiftList doms.length 0 (substAtList j s minors))
          (mkApps (shift doms.length 0 (substAt j s x)) (revVars doms.length)))
    rw [substMkLamsClosed s (instUnivList (levelAt lvls) doms) j _ hdoms, hlen]
    apply congrArg (mkLams (instUnivList (levelAt lvls) doms))
    change UTm.recTm tag ml lvls
        (substAt (j + doms.length) (shift doms.length 0 s) (shift doms.length 0 motive))
        (substAtList (j + doms.length) (shift doms.length 0 s) (shiftList doms.length 0 minors))
        (substAt (j + doms.length) (shift doms.length 0 s) (mkApps (shift doms.length 0 x) (revVars doms.length))) = _
    rw [hm, hmins, substMkApps, hx, hv]

theorem instUnivIhFn (sub : Nat → XingLevel) (tag : Nat) (ml : XingLevel) (lvls : List XingLevel)
    (motive : UTm) (minors : List UTm) (f : FieldSpec) (x : UTm) :
    instUnivTm sub (match ihFn tag ml lvls motive minors f x with | some t => t | none => .sort .zero) =
    (match ihFn tag (instLevel sub ml) (lvls.map (instLevel sub))
        (instUnivTm sub motive) (instUnivList sub minors) f (instUnivTm sub x) with
      | some t => t | none => .sort .zero) := by
  cases f with
  | nonRec _ _ => rfl
  | directRec => rfl
  | posArrow doms _ =>
    show instUnivTm sub (mkLams (instUnivList (levelAt lvls) doms)
        (.recTm tag ml lvls (shift doms.length 0 motive) (shiftList doms.length 0 minors)
          (mkApps (shift doms.length 0 x) (revVars doms.length)))) =
      mkLams (instUnivList (levelAt (lvls.map (instLevel sub))) doms)
        (.recTm tag (instLevel sub ml) (lvls.map (instLevel sub))
          (shift doms.length 0 (instUnivTm sub motive))
          (shiftList doms.length 0 (instUnivList sub minors))
          (mkApps (shift doms.length 0 (instUnivTm sub x)) (revVars doms.length)))
    rw [instUnivMkLams, instUnivCompListLevelAt]
    apply congrArg (mkLams (instUnivList (levelAt (lvls.map (instLevel sub))) doms))
    change UTm.recTm tag (instLevel sub ml) (lvls.map (instLevel sub))
        (instUnivTm sub (shift doms.length 0 motive))
        (instUnivList sub (shiftList doms.length 0 minors))
        (instUnivTm sub (mkApps (shift doms.length 0 x) (revVars doms.length))) = _
    rw [instUnivShift, instUnivShiftList, instUnivMkApps, instUnivShift, instUnivRevVars]

theorem shiftBuildIhsClosed (d c tag : Nat) (ml : XingLevel) (lvls : List XingLevel)
    (motive : UTm) (minors : List UTm) :
    ∀ (fs : List FieldSpec) (args : List UTm),
      allFieldsClosed fs = true →
      shiftList d c (buildIhs tag ml lvls motive minors fs args) =
      buildIhs tag ml lvls (shift d c motive) (shiftList d c minors) fs (shiftList d c args)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | f :: fs, a :: as, h => by
    have ⟨hf, hfs⟩ := boolAndTrue h
    have ih := shiftBuildIhsClosed d c tag ml lvls motive minors fs as hfs
    cases f with
    | nonRec _ _ => exact ih
    | directRec => exact congr2 List.cons rfl ih
    | posArrow doms _ =>
      exact congr2 List.cons (shiftIhFnClosed d c tag ml lvls motive minors (.posArrow doms _) a hf) ih

theorem substBuildIhsClosed (j : Nat) (s : UTm) (tag : Nat) (ml : XingLevel) (lvls : List XingLevel)
    (motive : UTm) (minors : List UTm) :
    ∀ (fs : List FieldSpec) (args : List UTm),
      allFieldsClosed fs = true →
      substAtList j s (buildIhs tag ml lvls motive minors fs args) =
      buildIhs tag ml lvls (substAt j s motive) (substAtList j s minors) fs (substAtList j s args)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | f :: fs, a :: as, h => by
    have ⟨hf, hfs⟩ := boolAndTrue h
    have ih := substBuildIhsClosed j s tag ml lvls motive minors fs as hfs
    cases f with
    | nonRec _ _ => exact ih
    | directRec => exact congr2 List.cons rfl ih
    | posArrow doms _ =>
      exact congr2 List.cons (substIhFnClosed j s tag ml lvls motive minors (.posArrow doms _) a hf) ih

theorem instUnivBuildIhs (sub : Nat → XingLevel) (tag : Nat) (ml : XingLevel) (lvls : List XingLevel)
    (motive : UTm) (minors : List UTm) :
    ∀ (fs : List FieldSpec) (args : List UTm),
      instUnivList sub (buildIhs tag ml lvls motive minors fs args) =
      buildIhs tag (instLevel sub ml) (lvls.map (instLevel sub))
        (instUnivTm sub motive) (instUnivList sub minors) fs (instUnivList sub args)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | f :: fs, a :: as => by
    have ih := instUnivBuildIhs sub tag ml lvls motive minors fs as
    cases f with
    | nonRec _ _ => exact ih
    | directRec => exact congr2 List.cons rfl ih
    | posArrow doms dlvls =>
      exact congr2 List.cons (instUnivIhFn sub tag ml lvls motive minors (.posArrow doms dlvls) a) ih

theorem shiftIotaRhsClosed (d c tag ci : Nat) (ml : XingLevel) (lvls : List XingLevel)
    (motive : UTm) (minors args : List UTm) (fs : List FieldSpec) (hcl : allFieldsClosed fs = true) :
    shift d c (iotaRhs tag ci ml lvls motive minors args fs) =
    iotaRhs tag ci ml lvls (shift d c motive) (shiftList d c minors) (shiftList d c args) fs := by
  unfold iotaRhs
  rw [shiftMkApps, shiftListAppend, shiftGetTm, shiftBuildIhsClosed d c tag ml lvls motive minors fs args hcl]

theorem substIotaRhsClosed (j : Nat) (s : UTm) (tag ci : Nat) (ml : XingLevel) (lvls : List XingLevel)
    (motive : UTm) (minors args : List UTm) (fs : List FieldSpec) (hcl : allFieldsClosed fs = true) :
    substAt j s (iotaRhs tag ci ml lvls motive minors args fs) =
    iotaRhs tag ci ml lvls (substAt j s motive) (substAtList j s minors) (substAtList j s args) fs := by
  unfold iotaRhs
  rw [substMkApps, substAtListAppend, substAtGetTm, substBuildIhsClosed j s tag ml lvls motive minors fs args hcl]

theorem instUnivIotaRhs (sub : Nat → XingLevel) (tag ci : Nat) (ml : XingLevel) (lvls : List XingLevel)
    (motive : UTm) (minors args : List UTm) (fs : List FieldSpec) :
    instUnivTm sub (iotaRhs tag ci ml lvls motive minors args fs) =
    iotaRhs tag ci (instLevel sub ml) (lvls.map (instLevel sub))
      (instUnivTm sub motive) (instUnivList sub minors) (instUnivList sub args) fs := by
  unfold iotaRhs
  rw [instUnivMkApps, instUnivListAppend, instUnivGetTm, instUnivBuildIhs]

/-! ## 7. Context Lookup, `TermLevelEq`, Reduction, `devCtx`, Confluence & Injectivity -/

/-- Shift a context entry at cutoff `c`. -/
def shiftEntry (d c : Nat) : CtxEntry → CtxEntry
  | .bind A => .bind (shift d c A)
  | .defn A v => .defn (shift d c A) (shift d c v)

/-- Shift every entry in prefix `Γ₁` (relative to the end of `Γ₁`, so each entry is shifted
    at cutoff `rest.length`). -/
def shiftCtx (d : Nat) : List CtxEntry → List CtxEntry
  | [] => []
  | e :: rest => shiftEntry d rest.length e :: shiftCtx d rest

/-- Substitute `s` for the variable at index `j` into a context entry. -/
def substEntry (j : Nat) (s : UTm) : CtxEntry → CtxEntry
  | .bind A => .bind (substAt j s A)
  | .defn A v => .defn (substAt j s A) (substAt j s v)

/-- Substitute `s` (in base context `Γ₂`) for the variable immediately following prefix `Γ₁`. -/
def substCtx (s : UTm) : List CtxEntry → List CtxEntry
  | [] => []
  | e :: rest => substEntry rest.length (shift rest.length 0 s) e :: substCtx s rest

/-- Universe-instantiate a context entry and context. -/
def instUnivEntry (sub : Nat → XingLevel) : CtxEntry → CtxEntry
  | .bind A => .bind (instUnivTm sub A)
  | .defn A v => .defn (instUnivTm sub A) (instUnivTm sub v)

def instUnivCtx (sub : Nat → XingLevel) : List CtxEntry → List CtxEntry
  | [] => []
  | e :: rest => instUnivEntry sub e :: instUnivCtx sub rest

/-- Prepend a prefix context onto a base context. -/
def shiftCtxLen (d : Nat) : ∀ Γ : List CtxEntry, (shiftCtx d Γ).length = Γ.length
  | [] => rfl
  | _ :: Γ => congrArg Nat.succ (shiftCtxLen d Γ)

theorem substCtxLen (s : UTm) : ∀ Γ : List CtxEntry, (substCtx s Γ).length = Γ.length
  | [] => rfl
  | _ :: Γ => congrArg Nat.succ (substCtxLen s Γ)

theorem instUnivCtxLen (sub : Nat → XingLevel) :
    ∀ Γ : List CtxEntry, (instUnivCtx sub Γ).length = Γ.length
  | [] => rfl
  | _ :: Γ => congrArg Nat.succ (instUnivCtxLen sub Γ)

private theorem optionMapShiftAdd (d₁ d₂ c : Nat) :
    ∀ o : Option UTm, (o.map (shift d₁ c)).map (shift d₂ c) = o.map (shift (d₁ + d₂) c)
  | none => rfl
  | some t => congrArg some (shiftAdd d₁ d₂ c t)

private theorem optionMapShiftShift (d₁ d₂ c₁ c₂ : Nat) (hle : c₁ ≤ c₂) :
    ∀ o : Option UTm,
      (o.map (shift d₁ c₁)).map (shift d₂ (c₂ + d₁)) =
      (o.map (shift d₂ c₂)).map (shift d₁ c₁)
  | none => rfl
  | some t => congrArg some (shiftShift d₁ d₂ c₁ c₂ hle t)

private theorem optionMapShiftSubstLe (d c j : Nat) (hle : c ≤ j) (s : UTm) :
    ∀ o : Option UTm,
      (o.map (substAt j s)).map (shift d c) =
      (o.map (shift d c)).map (substAt (j + d) (shift d c s))
  | none => rfl
  | some t => congrArg some (shiftSubstLe d c j hle s t)

private theorem optionMapShiftSubstGe (d c j : Nat) (hle : j ≤ c) (s : UTm) :
    ∀ o : Option UTm,
      (o.map (substAt j s)).map (shift d c) =
      (o.map (shift d (c + 1))).map (substAt j (shift d c s))
  | none => rfl
  | some t => congrArg some (shiftSubstGe d c j hle s t)

private theorem optionMapSubstShiftCancel (j : Nat) (s : UTm) :
    ∀ o : Option UTm, (o.map (shift 1 j)).map (substAt j s) = o
  | none => rfl
  | some t => congrArg some (substShiftCancel j s t)

private theorem optionMapInstUnivShift (sub : Nat → XingLevel) (d c : Nat) :
    ∀ o : Option UTm, (o.map (shift d c)).map (instUnivTm sub) = (o.map (instUnivTm sub)).map (shift d c)
  | none => rfl
  | some t => congrArg some (instUnivShift sub d c t)

private theorem lookupTyShiftInsert :
    ∀ (Γ₁ Γ₂ : List CtxEntry) (e : CtxEntry) (k : Nat),
      lookupTy (shiftCtx 1 Γ₁ ++ e :: Γ₂) (shiftIdx Γ₁.length k) =
      (lookupTy (Γ₁ ++ Γ₂) k).map (shift 1 Γ₁.length)
  | [], Γ₂, e, k => by
    cases e <;> rfl
  | .bind B :: Γ₁, Γ₂, e, 0 => by
    change some (shift 1 0 (shift 1 Γ₁.length B)) = some (shift 1 (Γ₁.length + 1) (shift 1 0 B))
    exact congrArg some (shiftShift 1 1 0 Γ₁.length (Nat.zero_le _) B).symm
  | .defn B _ :: Γ₁, Γ₂, e, 0 => by
    change some (shift 1 0 (shift 1 Γ₁.length B)) = some (shift 1 (Γ₁.length + 1) (shift 1 0 B))
    exact congrArg some (shiftShift 1 1 0 Γ₁.length (Nat.zero_le _) B).symm
  | .bind _ :: Γ₁, Γ₂, e, k + 1 => by
    change lookupTy (shiftEntry 1 Γ₁.length _ :: (shiftCtx 1 Γ₁ ++ e :: Γ₂)) (shiftIdx (Γ₁.length + 1) (k + 1)) =
      (lookupTy (Γ₁ ++ Γ₂) k |>.map (shift 1 0)).map (shift 1 (Γ₁.length + 1))
    rw [shiftIdxSucc]
    change (lookupTy (shiftCtx 1 Γ₁ ++ e :: Γ₂) (shiftIdx Γ₁.length k)).map (shift 1 0) =
      ((lookupTy (Γ₁ ++ Γ₂) k).map (shift 1 0)).map (shift 1 (Γ₁.length + 1))
    rw [lookupTyShiftInsert Γ₁ Γ₂ e k]
    exact (optionMapShiftShift 1 1 0 Γ₁.length (Nat.zero_le _) (lookupTy (Γ₁ ++ Γ₂) k)).symm
  | .defn _ _ :: Γ₁, Γ₂, e, k + 1 => by
    change lookupTy (shiftEntry 1 Γ₁.length _ :: (shiftCtx 1 Γ₁ ++ e :: Γ₂)) (shiftIdx (Γ₁.length + 1) (k + 1)) =
      (lookupTy (Γ₁ ++ Γ₂) k |>.map (shift 1 0)).map (shift 1 (Γ₁.length + 1))
    rw [shiftIdxSucc]
    change (lookupTy (shiftCtx 1 Γ₁ ++ e :: Γ₂) (shiftIdx Γ₁.length k)).map (shift 1 0) =
      ((lookupTy (Γ₁ ++ Γ₂) k).map (shift 1 0)).map (shift 1 (Γ₁.length + 1))
    rw [lookupTyShiftInsert Γ₁ Γ₂ e k]
    exact (optionMapShiftShift 1 1 0 Γ₁.length (Nat.zero_le _) (lookupTy (Γ₁ ++ Γ₂) k)).symm

private theorem lookupValShiftInsert :
    ∀ (Γ₁ Γ₂ : List CtxEntry) (e : CtxEntry) (k : Nat),
      lookupVal (shiftCtx 1 Γ₁ ++ e :: Γ₂) (shiftIdx Γ₁.length k) =
      (lookupVal (Γ₁ ++ Γ₂) k).map (shift 1 Γ₁.length)
  | [], Γ₂, e, k => by
    cases e <;> rfl
  | .bind _ :: Γ₁, Γ₂, e, 0 => rfl
  | .defn _ v :: Γ₁, Γ₂, e, 0 => by
    change some (shift 1 0 (shift 1 Γ₁.length v)) = some (shift 1 (Γ₁.length + 1) (shift 1 0 v))
    exact congrArg some (shiftShift 1 1 0 Γ₁.length (Nat.zero_le _) v).symm
  | .bind _ :: Γ₁, Γ₂, e, k + 1 => by
    change lookupVal (shiftEntry 1 Γ₁.length _ :: (shiftCtx 1 Γ₁ ++ e :: Γ₂)) (shiftIdx (Γ₁.length + 1) (k + 1)) =
      (lookupVal (Γ₁ ++ Γ₂) k |>.map (shift 1 0)).map (shift 1 (Γ₁.length + 1))
    rw [shiftIdxSucc]
    change (lookupVal (shiftCtx 1 Γ₁ ++ e :: Γ₂) (shiftIdx Γ₁.length k)).map (shift 1 0) =
      ((lookupVal (Γ₁ ++ Γ₂) k).map (shift 1 0)).map (shift 1 (Γ₁.length + 1))
    rw [lookupValShiftInsert Γ₁ Γ₂ e k]
    exact (optionMapShiftShift 1 1 0 Γ₁.length (Nat.zero_le _) (lookupVal (Γ₁ ++ Γ₂) k)).symm
  | .defn _ _ :: Γ₁, Γ₂, e, k + 1 => by
    change lookupVal (shiftEntry 1 Γ₁.length _ :: (shiftCtx 1 Γ₁ ++ e :: Γ₂)) (shiftIdx (Γ₁.length + 1) (k + 1)) =
      (lookupVal (Γ₁ ++ Γ₂) k |>.map (shift 1 0)).map (shift 1 (Γ₁.length + 1))
    rw [shiftIdxSucc]
    change (lookupVal (shiftCtx 1 Γ₁ ++ e :: Γ₂) (shiftIdx Γ₁.length k)).map (shift 1 0) =
      ((lookupVal (Γ₁ ++ Γ₂) k).map (shift 1 0)).map (shift 1 (Γ₁.length + 1))
    rw [lookupValShiftInsert Γ₁ Γ₂ e k]
    exact (optionMapShiftShift 1 1 0 Γ₁.length (Nat.zero_le _) (lookupVal (Γ₁ ++ Γ₂) k)).symm

private theorem lookupTyInstUniv (sub : Nat → XingLevel) :
    ∀ (Γ : List CtxEntry) (k : Nat),
      lookupTy (instUnivCtx sub Γ) k = (lookupTy Γ k).map (instUnivTm sub)
  | [], _ => rfl
  | .bind A :: _, 0 => congrArg some (instUnivShift sub 1 0 A).symm
  | .defn A _ :: _, 0 => congrArg some (instUnivShift sub 1 0 A).symm
  | .bind _ :: Γ, k + 1 => by
    change (lookupTy (instUnivCtx sub Γ) k).map (shift 1 0) =
      ((lookupTy Γ k).map (shift 1 0)).map (instUnivTm sub)
    rw [lookupTyInstUniv sub Γ k]
    exact (optionMapInstUnivShift sub 1 0 (lookupTy Γ k)).symm
  | .defn _ _ :: Γ, k + 1 => by
    change (lookupTy (instUnivCtx sub Γ) k).map (shift 1 0) =
      ((lookupTy Γ k).map (shift 1 0)).map (instUnivTm sub)
    rw [lookupTyInstUniv sub Γ k]
    exact (optionMapInstUnivShift sub 1 0 (lookupTy Γ k)).symm

private theorem lookupValInstUniv (sub : Nat → XingLevel) :
    ∀ (Γ : List CtxEntry) (k : Nat),
      lookupVal (instUnivCtx sub Γ) k = (lookupVal Γ k).map (instUnivTm sub)
  | [], _ => rfl
  | .bind _ :: _, 0 => rfl
  | .defn _ v :: _, 0 => congrArg some (instUnivShift sub 1 0 v).symm
  | .bind _ :: Γ, k + 1 => by
    change (lookupVal (instUnivCtx sub Γ) k).map (shift 1 0) =
      ((lookupVal Γ k).map (shift 1 0)).map (instUnivTm sub)
    rw [lookupValInstUniv sub Γ k]
    exact (optionMapInstUnivShift sub 1 0 (lookupVal Γ k)).symm
  | .defn _ _ :: Γ, k + 1 => by
    change (lookupVal (instUnivCtx sub Γ) k).map (shift 1 0) =
      ((lookupVal Γ k).map (shift 1 0)).map (instUnivTm sub)
    rw [lookupValInstUniv sub Γ k]
    exact (optionMapInstUnivShift sub 1 0 (lookupVal Γ k)).symm

private theorem lookupTySubstLt :
    ∀ (Γ₁ Γ₂ : List CtxEntry) (e : CtxEntry) (s : UTm) (k : Nat),
      k < Γ₁.length →
      lookupTy (substCtx s Γ₁ ++ Γ₂) k =
      (lookupTy (Γ₁ ++ e :: Γ₂) k).map (substAt Γ₁.length (shift Γ₁.length 0 s))
  | [], _, _, _, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | .bind B :: Γ₁, Γ₂, _, s, 0, _ => by
    change some (shift 1 0 (substAt Γ₁.length (shift Γ₁.length 0 s) B)) =
      some (substAt (Γ₁.length + 1) (shift (Γ₁.length + 1) 0 s) (shift 1 0 B))
    rw [shiftSubstLe 1 0 Γ₁.length (Nat.zero_le _) (shift Γ₁.length 0 s) B,
        shiftAdd Γ₁.length 1 0 s]
  | .defn B _ :: Γ₁, Γ₂, _, s, 0, _ => by
    change some (shift 1 0 (substAt Γ₁.length (shift Γ₁.length 0 s) B)) =
      some (substAt (Γ₁.length + 1) (shift (Γ₁.length + 1) 0 s) (shift 1 0 B))
    rw [shiftSubstLe 1 0 Γ₁.length (Nat.zero_le _) (shift Γ₁.length 0 s) B,
        shiftAdd Γ₁.length 1 0 s]
  | .bind _ :: Γ₁, Γ₂, e, s, k + 1, hlt => by
    change (lookupTy (substCtx s Γ₁ ++ Γ₂) k).map (shift 1 0) =
      ((lookupTy (Γ₁ ++ e :: Γ₂) k).map (shift 1 0)).map (substAt (Γ₁.length + 1) (shift (Γ₁.length + 1) 0 s))
    rw [lookupTySubstLt Γ₁ Γ₂ e s k (Nat.lt_of_succ_lt_succ hlt),
        optionMapShiftSubstLe 1 0 Γ₁.length (Nat.zero_le _) (shift Γ₁.length 0 s),
        shiftAdd Γ₁.length 1 0 s]
  | .defn _ _ :: Γ₁, Γ₂, e, s, k + 1, hlt => by
    change (lookupTy (substCtx s Γ₁ ++ Γ₂) k).map (shift 1 0) =
      ((lookupTy (Γ₁ ++ e :: Γ₂) k).map (shift 1 0)).map (substAt (Γ₁.length + 1) (shift (Γ₁.length + 1) 0 s))
    rw [lookupTySubstLt Γ₁ Γ₂ e s k (Nat.lt_of_succ_lt_succ hlt),
        optionMapShiftSubstLe 1 0 Γ₁.length (Nat.zero_le _) (shift Γ₁.length 0 s),
        shiftAdd Γ₁.length 1 0 s]

private theorem lookupTySubstGt :
    ∀ (Γ₁ Γ₂ : List CtxEntry) (e : CtxEntry) (s : UTm) (k : Nat),
      Γ₁.length < k →
      lookupTy (substCtx s Γ₁ ++ Γ₂) (k - 1) =
      (lookupTy (Γ₁ ++ e :: Γ₂) k).map (substAt Γ₁.length (shift Γ₁.length 0 s))
  | [], _, _, _, 0, hgt => absurd hgt (Nat.not_lt_zero _)
  | [], Γ₂, e, s, k + 1, _ => by
    cases e <;> (
      change lookupTy Γ₂ k = ((lookupTy Γ₂ k).map (shift 1 0)).map (substAt 0 (shift 0 0 s))
      rw [shiftZero 0 s]
      exact (optionMapSubstShiftCancel 0 s (lookupTy Γ₂ k)).symm)
  | _ :: _, _, _, _, 0, hgt => absurd hgt (Nat.not_lt_zero _)
  | .bind _ :: Γ₁, Γ₂, e, s, k + 1, hgt => by
    have hgt' : Γ₁.length < k := Nat.lt_of_succ_lt_succ hgt
    have ih := lookupTySubstGt Γ₁ Γ₂ e s k hgt'
    cases k with
    | zero => exact absurd hgt' (Nat.not_lt_zero _)
    | succ k' =>
      change (lookupTy (substCtx s Γ₁ ++ Γ₂) k').map (shift 1 0) =
        ((lookupTy (Γ₁ ++ e :: Γ₂) (k' + 1)).map (shift 1 0)).map (substAt (Γ₁.length + 1) (shift (Γ₁.length + 1) 0 s))
      have ih' : lookupTy (substCtx s Γ₁ ++ Γ₂) k' =
          (lookupTy (Γ₁ ++ e :: Γ₂) (k' + 1)).map (substAt Γ₁.length (shift Γ₁.length 0 s)) := ih
      rw [ih', optionMapShiftSubstLe 1 0 Γ₁.length (Nat.zero_le _) (shift Γ₁.length 0 s),
          shiftAdd Γ₁.length 1 0 s]
  | .defn _ _ :: Γ₁, Γ₂, e, s, k + 1, hgt => by
    have hgt' : Γ₁.length < k := Nat.lt_of_succ_lt_succ hgt
    have ih := lookupTySubstGt Γ₁ Γ₂ e s k hgt'
    cases k with
    | zero => exact absurd hgt' (Nat.not_lt_zero _)
    | succ k' =>
      change (lookupTy (substCtx s Γ₁ ++ Γ₂) k').map (shift 1 0) =
        ((lookupTy (Γ₁ ++ e :: Γ₂) (k' + 1)).map (shift 1 0)).map (substAt (Γ₁.length + 1) (shift (Γ₁.length + 1) 0 s))
      have ih' : lookupTy (substCtx s Γ₁ ++ Γ₂) k' =
          (lookupTy (Γ₁ ++ e :: Γ₂) (k' + 1)).map (substAt Γ₁.length (shift Γ₁.length 0 s)) := ih
      rw [ih', optionMapShiftSubstLe 1 0 Γ₁.length (Nat.zero_le _) (shift Γ₁.length 0 s),
          shiftAdd Γ₁.length 1 0 s]

private theorem lookupTySubstEq :
    ∀ (Γ₁ Γ₂ : List CtxEntry) (A : UTm) (e : CtxEntry),
      (match e with | .bind T => T = A | .defn T _ => T = A) →
      lookupTy (Γ₁ ++ e :: Γ₂) Γ₁.length = some (shift (Γ₁.length + 1) 0 A)
  | [], _, A, .bind T, h => by subst h; rfl
  | [], _, A, .defn T _, h => by subst h; rfl
  | .bind _ :: Γ₁, Γ₂, A, e, h => by
    change (lookupTy (Γ₁ ++ e :: Γ₂) Γ₁.length).map (shift 1 0) = some (shift (Γ₁.length + 1 + 1) 0 A)
    rw [lookupTySubstEq Γ₁ Γ₂ A e h]
    exact congrArg some (shiftAdd (Γ₁.length + 1) 1 0 A)
  | .defn _ _ :: Γ₁, Γ₂, A, e, h => by
    change (lookupTy (Γ₁ ++ e :: Γ₂) Γ₁.length).map (shift 1 0) = some (shift (Γ₁.length + 1 + 1) 0 A)
    rw [lookupTySubstEq Γ₁ Γ₂ A e h]
    exact congrArg some (shiftAdd (Γ₁.length + 1) 1 0 A)

private theorem lookupValSubstLt :
    ∀ (Γ₁ Γ₂ : List CtxEntry) (e : CtxEntry) (s : UTm) (k : Nat),
      k < Γ₁.length →
      lookupVal (substCtx s Γ₁ ++ Γ₂) k =
      (lookupVal (Γ₁ ++ e :: Γ₂) k).map (substAt Γ₁.length (shift Γ₁.length 0 s))
  | [], _, _, _, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | .bind _ :: _, _, _, _, 0, _ => rfl
  | .defn _ v :: Γ₁, Γ₂, _, s, 0, _ => by
    change some (shift 1 0 (substAt Γ₁.length (shift Γ₁.length 0 s) v)) =
      some (substAt (Γ₁.length + 1) (shift (Γ₁.length + 1) 0 s) (shift 1 0 v))
    rw [shiftSubstLe 1 0 Γ₁.length (Nat.zero_le _) (shift Γ₁.length 0 s) v,
        shiftAdd Γ₁.length 1 0 s]
  | .bind _ :: Γ₁, Γ₂, e, s, k + 1, hlt => by
    change (lookupVal (substCtx s Γ₁ ++ Γ₂) k).map (shift 1 0) =
      ((lookupVal (Γ₁ ++ e :: Γ₂) k).map (shift 1 0)).map (substAt (Γ₁.length + 1) (shift (Γ₁.length + 1) 0 s))
    rw [lookupValSubstLt Γ₁ Γ₂ e s k (Nat.lt_of_succ_lt_succ hlt),
        optionMapShiftSubstLe 1 0 Γ₁.length (Nat.zero_le _) (shift Γ₁.length 0 s),
        shiftAdd Γ₁.length 1 0 s]
  | .defn _ _ :: Γ₁, Γ₂, e, s, k + 1, hlt => by
    change (lookupVal (substCtx s Γ₁ ++ Γ₂) k).map (shift 1 0) =
      ((lookupVal (Γ₁ ++ e :: Γ₂) k).map (shift 1 0)).map (substAt (Γ₁.length + 1) (shift (Γ₁.length + 1) 0 s))
    rw [lookupValSubstLt Γ₁ Γ₂ e s k (Nat.lt_of_succ_lt_succ hlt),
        optionMapShiftSubstLe 1 0 Γ₁.length (Nat.zero_le _) (shift Γ₁.length 0 s),
        shiftAdd Γ₁.length 1 0 s]

private theorem lookupValSubstGt :
    ∀ (Γ₁ Γ₂ : List CtxEntry) (e : CtxEntry) (s : UTm) (k : Nat),
      Γ₁.length < k →
      lookupVal (substCtx s Γ₁ ++ Γ₂) (k - 1) =
      (lookupVal (Γ₁ ++ e :: Γ₂) k).map (substAt Γ₁.length (shift Γ₁.length 0 s))
  | [], _, _, _, 0, hgt => absurd hgt (Nat.not_lt_zero _)
  | [], Γ₂, e, s, k + 1, _ => by
    cases e <;> (
      change lookupVal Γ₂ k = ((lookupVal Γ₂ k).map (shift 1 0)).map (substAt 0 (shift 0 0 s))
      rw [shiftZero 0 s]
      exact (optionMapSubstShiftCancel 0 s (lookupVal Γ₂ k)).symm)
  | _ :: _, _, _, _, 0, hgt => absurd hgt (Nat.not_lt_zero _)
  | .bind _ :: Γ₁, Γ₂, e, s, k + 1, hgt => by
    have hgt' : Γ₁.length < k := Nat.lt_of_succ_lt_succ hgt
    have ih := lookupValSubstGt Γ₁ Γ₂ e s k hgt'
    cases k with
    | zero => exact absurd hgt' (Nat.not_lt_zero _)
    | succ k' =>
      change (lookupVal (substCtx s Γ₁ ++ Γ₂) k').map (shift 1 0) =
        ((lookupVal (Γ₁ ++ e :: Γ₂) (k' + 1)).map (shift 1 0)).map (substAt (Γ₁.length + 1) (shift (Γ₁.length + 1) 0 s))
      have ih' : lookupVal (substCtx s Γ₁ ++ Γ₂) k' =
          (lookupVal (Γ₁ ++ e :: Γ₂) (k' + 1)).map (substAt Γ₁.length (shift Γ₁.length 0 s)) := ih
      rw [ih', optionMapShiftSubstLe 1 0 Γ₁.length (Nat.zero_le _) (shift Γ₁.length 0 s),
          shiftAdd Γ₁.length 1 0 s]
  | .defn _ _ :: Γ₁, Γ₂, e, s, k + 1, hgt => by
    have hgt' : Γ₁.length < k := Nat.lt_of_succ_lt_succ hgt
    have ih := lookupValSubstGt Γ₁ Γ₂ e s k hgt'
    cases k with
    | zero => exact absurd hgt' (Nat.not_lt_zero _)
    | succ k' =>
      change (lookupVal (substCtx s Γ₁ ++ Γ₂) k').map (shift 1 0) =
        ((lookupVal (Γ₁ ++ e :: Γ₂) (k' + 1)).map (shift 1 0)).map (substAt (Γ₁.length + 1) (shift (Γ₁.length + 1) 0 s))
      have ih' : lookupVal (substCtx s Γ₁ ++ Γ₂) k' =
          (lookupVal (Γ₁ ++ e :: Γ₂) (k' + 1)).map (substAt Γ₁.length (shift Γ₁.length 0 s)) := ih
      rw [ih', optionMapShiftSubstLe 1 0 Γ₁.length (Nat.zero_le _) (shift Γ₁.length 0 s),
          shiftAdd Γ₁.length 1 0 s]

private theorem lookupValSubstEqBind :
    ∀ (Γ₁ Γ₂ : List CtxEntry) (A : UTm),
      lookupVal (Γ₁ ++ .bind A :: Γ₂) Γ₁.length = none
  | [], _, _ => rfl
  | .bind _ :: Γ₁, Γ₂, A => by
    change (lookupVal (Γ₁ ++ .bind A :: Γ₂) Γ₁.length).map (shift 1 0) = none
    rw [lookupValSubstEqBind Γ₁ Γ₂ A]; rfl
  | .defn _ _ :: Γ₁, Γ₂, A => by
    change (lookupVal (Γ₁ ++ .bind A :: Γ₂) Γ₁.length).map (shift 1 0) = none
    rw [lookupValSubstEqBind Γ₁ Γ₂ A]; rfl

private theorem lookupValSubstEqDefn :
    ∀ (Γ₁ Γ₂ : List CtxEntry) (A v : UTm),
      lookupVal (Γ₁ ++ .defn A v :: Γ₂) Γ₁.length = some (shift (Γ₁.length + 1) 0 v)
  | [], _, _, _ => rfl
  | .bind _ :: Γ₁, Γ₂, A, v => by
    change (lookupVal (Γ₁ ++ .defn A v :: Γ₂) Γ₁.length).map (shift 1 0) =
      some (shift (Γ₁.length + 1 + 1) 0 v)
    rw [lookupValSubstEqDefn Γ₁ Γ₂ A v]
    exact congrArg some (shiftAdd (Γ₁.length + 1) 1 0 v)
  | .defn _ _ :: Γ₁, Γ₂, A, v => by
    change (lookupVal (Γ₁ ++ .defn A v :: Γ₂) Γ₁.length).map (shift 1 0) =
      some (shift (Γ₁.length + 1 + 1) 0 v)
    rw [lookupValSubstEqDefn Γ₁ Γ₂ A v]
    exact congrArg some (shiftAdd (Γ₁.length + 1) 1 0 v)

private theorem shiftSubstCancelShiftN :
    ∀ (n : Nat) (s v : UTm),
      substAt n (shift n 0 s) (shift (n + 1) 0 v) = shift n 0 v
  | 0, s, v => by
    rw [shiftZero 0 s, shiftZero 0 v]
    exact substShiftCancel 0 s v
  | n + 1, s, v => by
    have h1 : shift (n + 1 + 1) 0 v = shift 1 0 (shift (n + 1) 0 v) := (shiftAdd (n + 1) 1 0 v).symm
    have h2 : shift (n + 1) 0 s = shift 1 0 (shift n 0 s) := (shiftAdd n 1 0 s).symm
    have h3 : shift (n + 1) 0 v = shift 1 0 (shift n 0 v) := (shiftAdd n 1 0 v).symm
    calc substAt (n + 1) (shift (n + 1) 0 s) (shift (n + 1 + 1) 0 v)
        = substAt (n + 1) (shift 1 0 (shift n 0 s)) (shift 1 0 (shift (n + 1) 0 v)) := by rw [h1, h2]
      _ = shift 1 0 (substAt n (shift n 0 s) (shift (n + 1) 0 v)) :=
          (shiftSubstLe 1 0 n (Nat.zero_le n) (shift n 0 s) (shift (n + 1) 0 v)).symm
      _ = shift 1 0 (shift n 0 v) := congrArg (shift 1 0) (shiftSubstCancelShiftN n s v)
      _ = shift (n + 1) 0 v := h3.symm

/-- Context wall bound: every `defn` entry's value respects wall ceiling `w`. -/
def CtxWallBound (sig : Sig) (w : WallMask) (Γ : List CtxEntry) : Prop :=
  ∀ k v, lookupVal Γ k = some v → wallLe (wallOfTm sig v) w

theorem ctxWallBoundBind (sig : Sig) (w : WallMask) {Γ : List CtxEntry} (A : UTm)
    (h : CtxWallBound sig w Γ) : CtxWallBound sig w (.bind A :: Γ) := by
  intro k v hv
  cases k with
  | zero => cases hv
  | succ k' =>
    change (lookupVal Γ k').map (shift 1 0) = some v at hv
    cases hl : lookupVal Γ k' with
    | none => rw [hl] at hv; cases hv
    | some v0 =>
      rw [hl] at hv
      have heq : shift 1 0 v0 = v := Option.some.inj hv
      rw [← heq, wallOfShift]
      exact h k' v0 hl

theorem ctxWallBoundDefn (sig : Sig) (w : WallMask) {Γ : List CtxEntry} (A v : UTm)
    (hv : wallLe (wallOfTm sig v) w) (h : CtxWallBound sig w Γ) :
    CtxWallBound sig w (.defn A v :: Γ) := by
  intro k u hu
  cases k with
  | zero =>
    have heq : shift 1 0 v = u := Option.some.inj hu
    rw [← heq, wallOfShift]; exact hv
  | succ k' =>
    change (lookupVal Γ k').map (shift 1 0) = some u at hu
    cases hl : lookupVal Γ k' with
    | none => rw [hl] at hu; cases hu
    | some v0 =>
      rw [hl] at hu
      have heq : shift 1 0 v0 = u := Option.some.inj hu
      rw [← heq, wallOfShift]
      exact h k' v0 hl

/-! ### `TermLevelEq` Laws -/

mutual
  theorem termLevelEqRefl : ∀ t : UTm, TermLevelEq t t
    | .var k => .var k
    | .sort l => .sort (levelEqRefl l)
    | .const id ls => .const id (levelListEqRefl ls)
    | .ind tag ls => .ind tag (levelListEqRefl ls)
    | .pi a b => .pi (termLevelEqRefl a) (termLevelEqRefl b)
    | .lam a b => .lam (termLevelEqRefl a) (termLevelEqRefl b)
    | .app f a => .app (termLevelEqRefl f) (termLevelEqRefl a)
    | .letBind t v b => .letBind (termLevelEqRefl t) (termLevelEqRefl v) (termLevelEqRefl b)
    | .fix t b => .fix (termLevelEqRefl t) (termLevelEqRefl b)
    | .ctor tag ci ls args => .ctor tag ci (levelListEqRefl ls) (termListLevelEqRefl args)
    | .recTm tag ml ls m mins maj =>
      .recTm tag (levelEqRefl ml) (levelListEqRefl ls)
        (termLevelEqRefl m) (termListLevelEqRefl mins) (termLevelEqRefl maj)

  theorem termListLevelEqRefl : ∀ xs : List UTm, TermListLevelEq xs xs
    | [] => .nil
    | x :: xs => .cons (termLevelEqRefl x) (termListLevelEqRefl xs)
end

mutual
  theorem termLevelEqSymm : ∀ {a b : UTm}, TermLevelEq a b → TermLevelEq b a
    | _, _, .var k => .var k
    | _, _, .sort h => .sort (levelEqSymm h)
    | _, _, .const id h => .const id (levelListEqSymm h)
    | _, _, .ind tag h => .ind tag (levelListEqSymm h)
    | _, _, .pi ha hb => .pi (termLevelEqSymm ha) (termLevelEqSymm hb)
    | _, _, .lam ha hb => .lam (termLevelEqSymm ha) (termLevelEqSymm hb)
    | _, _, .app hf ha => .app (termLevelEqSymm hf) (termLevelEqSymm ha)
    | _, _, .letBind ht hv hb => .letBind (termLevelEqSymm ht) (termLevelEqSymm hv) (termLevelEqSymm hb)
    | _, _, .fix ht hb => .fix (termLevelEqSymm ht) (termLevelEqSymm hb)
    | _, _, .ctor tag ci hl ha => .ctor tag ci (levelListEqSymm hl) (termListLevelEqSymm ha)
    | _, _, .recTm tag hml hl hm hms hmaj =>
      .recTm tag (levelEqSymm hml) (levelListEqSymm hl)
        (termLevelEqSymm hm) (termListLevelEqSymm hms) (termLevelEqSymm hmaj)

  theorem termListLevelEqSymm : ∀ {xs ys : List UTm}, TermListLevelEq xs ys → TermListLevelEq ys xs
    | _, _, .nil => .nil
    | _, _, .cons h hs => .cons (termLevelEqSymm h) (termListLevelEqSymm hs)
end

mutual
  theorem termLevelEqTrans : ∀ {a b c : UTm}, TermLevelEq a b → TermLevelEq b c → TermLevelEq a c
    | _, _, _, .var k, .var _ => .var k
    | _, _, _, .sort h1, .sort h2 => .sort (levelEqTrans h1 h2)
    | _, _, _, .const id h1, .const _ h2 => .const id (levelListEqTrans h1 h2)
    | _, _, _, .ind tag h1, .ind _ h2 => .ind tag (levelListEqTrans h1 h2)
    | _, _, _, .pi ha1 hb1, .pi ha2 hb2 => .pi (termLevelEqTrans ha1 ha2) (termLevelEqTrans hb1 hb2)
    | _, _, _, .lam ha1 hb1, .lam ha2 hb2 => .lam (termLevelEqTrans ha1 ha2) (termLevelEqTrans hb1 hb2)
    | _, _, _, .app hf1 ha1, .app hf2 ha2 => .app (termLevelEqTrans hf1 hf2) (termLevelEqTrans ha1 ha2)
    | _, _, _, .letBind ht1 hv1 hb1, .letBind ht2 hv2 hb2 =>
      .letBind (termLevelEqTrans ht1 ht2) (termLevelEqTrans hv1 hv2) (termLevelEqTrans hb1 hb2)
    | _, _, _, .fix ht1 hb1, .fix ht2 hb2 => .fix (termLevelEqTrans ht1 ht2) (termLevelEqTrans hb1 hb2)
    | _, _, _, .ctor tag ci hl1 ha1, .ctor _ _ hl2 ha2 =>
      .ctor tag ci (levelListEqTrans hl1 hl2) (termListLevelEqTrans ha1 ha2)
    | _, _, _, .recTm tag hml1 hl1 hm1 hms1 hmaj1, .recTm _ hml2 hl2 hm2 hms2 hmaj2 =>
      .recTm tag (levelEqTrans hml1 hml2) (levelListEqTrans hl1 hl2)
        (termLevelEqTrans hm1 hm2) (termListLevelEqTrans hms1 hms2) (termLevelEqTrans hmaj1 hmaj2)

  theorem termListLevelEqTrans :
      ∀ {xs ys zs : List UTm}, TermListLevelEq xs ys → TermListLevelEq ys zs → TermListLevelEq xs zs
    | _, _, _, .nil, .nil => .nil
    | _, _, _, .cons h1 hs1, .cons h2 hs2 => .cons (termLevelEqTrans h1 h2) (termListLevelEqTrans hs1 hs2)
end

private theorem termListLevelEqLen :
    ∀ {xs ys : List UTm}, TermListLevelEq xs ys → xs.length = ys.length
  | _, _, .nil => rfl
  | _, _, .cons _ hs => congrArg Nat.succ (termListLevelEqLen hs)

private theorem termListLevelEqAppend :
    ∀ {xs₁ xs₂ ys₁ ys₂ : List UTm},
      TermListLevelEq xs₁ xs₂ → TermListLevelEq ys₁ ys₂ →
      TermListLevelEq (xs₁ ++ ys₁) (xs₂ ++ ys₂)
  | _, _, _, _, .nil, hy => hy
  | _, _, _, _, .cons hx hxs, hy => .cons hx (termListLevelEqAppend hxs hy)

private theorem termLevelEqGetTm :
    ∀ {xs ys : List UTm}, TermListLevelEq xs ys → ∀ i,
      TermLevelEq (getTmOrSort0 xs i) (getTmOrSort0 ys i)
  | _, _, .nil, _ => termLevelEqRefl _
  | _, _, .cons h _, 0 => h
  | _, _, .cons _ hs, i + 1 => termLevelEqGetTm hs i

private theorem termLevelEqMkApps :
    ∀ {f₁ f₂ : UTm} {xs₁ xs₂ : List UTm},
      TermLevelEq f₁ f₂ → TermListLevelEq xs₁ xs₂ →
      TermLevelEq (mkApps f₁ xs₁) (mkApps f₂ xs₂)
  | _, _, _, _, hf, .nil => hf
  | f₁, f₂, x₁ :: xs₁, x₂ :: xs₂, hf, .cons hx hxs =>
    termLevelEqMkApps (f₁ := .app f₁ x₁) (f₂ := .app f₂ x₂) (.app hf hx) hxs

private theorem termLevelEqMkLams :
    ∀ {ds₁ ds₂ : List UTm} {b₁ b₂ : UTm},
      TermListLevelEq ds₁ ds₂ → TermLevelEq b₁ b₂ →
      TermLevelEq (mkLams ds₁ b₁) (mkLams ds₂ b₂)
  | _, _, _, _, .nil, hb => hb
  | _, _, _, _, .cons hd hds, hb => .lam hd (termLevelEqMkLams hds hb)

private theorem termLevelEqMkPis :
    ∀ {ds₁ ds₂ : List UTm} {r₁ r₂ : UTm},
      TermListLevelEq ds₁ ds₂ → TermLevelEq r₁ r₂ →
      TermLevelEq (mkPis ds₁ r₁) (mkPis ds₂ r₂)
  | _, _, _, _, .nil, hr => hr
  | _, _, _, _, .cons hd hds, hr => .pi hd (termLevelEqMkPis hds hr)

mutual
  theorem termLevelEqShift (d c : Nat) :
      ∀ {a b : UTm}, TermLevelEq a b → TermLevelEq (shift d c a) (shift d c b)
    | _, _, .var k => termLevelEqRefl _
    | _, _, .sort h => .sort h
    | _, _, .const id h => .const id h
    | _, _, .ind tag h => .ind tag h
    | _, _, .pi ha hb => .pi (termLevelEqShift d c ha) (termLevelEqShift d (c + 1) hb)
    | _, _, .lam ha hb => .lam (termLevelEqShift d c ha) (termLevelEqShift d (c + 1) hb)
    | _, _, .app hf ha => .app (termLevelEqShift d c hf) (termLevelEqShift d c ha)
    | _, _, .letBind ht hv hb =>
      .letBind (termLevelEqShift d c ht) (termLevelEqShift d c hv) (termLevelEqShift d (c + 1) hb)
    | _, _, .fix ht hb => .fix (termLevelEqShift d c ht) (termLevelEqShift d (c + 1) hb)
    | _, _, .ctor tag ci hl ha => .ctor tag ci hl (termListLevelEqShift d c ha)
    | _, _, .recTm tag hml hl hm hms hmaj =>
      .recTm tag hml hl (termLevelEqShift d c hm) (termListLevelEqShift d c hms) (termLevelEqShift d c hmaj)

  theorem termListLevelEqShift (d c : Nat) :
      ∀ {xs ys : List UTm}, TermListLevelEq xs ys → TermListLevelEq (shiftList d c xs) (shiftList d c ys)
    | _, _, .nil => .nil
    | _, _, .cons h hs => .cons (termLevelEqShift d c h) (termListLevelEqShift d c hs)
end

mutual
  theorem termLevelEqSubst :
      ∀ (j : Nat) {s₁ s₂ a b : UTm},
        TermLevelEq s₁ s₂ → TermLevelEq a b → TermLevelEq (substAt j s₁ a) (substAt j s₂ b)
    | j, _, _, _, _, hs, .var k => by
      show TermLevelEq (match natCmp k j with | .lt => UTm.var k | .eq => _ | .gt => UTm.var (k - 1))
        (match natCmp k j with | .lt => UTm.var k | .eq => _ | .gt => UTm.var (k - 1))
      cases natCmp k j
      · exact .var k
      · exact hs
      · exact .var (k - 1)
    | _, _, _, _, _, _, .sort h => .sort h
    | _, _, _, _, _, _, .const id h => .const id h
    | _, _, _, _, _, _, .ind tag h => .ind tag h
    | j, _, _, _, _, hs, .pi ha hb =>
      .pi (termLevelEqSubst j hs ha) (termLevelEqSubst (j + 1) (termLevelEqShift 1 0 hs) hb)
    | j, _, _, _, _, hs, .lam ha hb =>
      .lam (termLevelEqSubst j hs ha) (termLevelEqSubst (j + 1) (termLevelEqShift 1 0 hs) hb)
    | j, _, _, _, _, hs, .app hf ha =>
      .app (termLevelEqSubst j hs hf) (termLevelEqSubst j hs ha)
    | j, _, _, _, _, hs, .letBind ht hv hb =>
      .letBind (termLevelEqSubst j hs ht) (termLevelEqSubst j hs hv)
        (termLevelEqSubst (j + 1) (termLevelEqShift 1 0 hs) hb)
    | j, _, _, _, _, hs, .fix ht hb =>
      .fix (termLevelEqSubst j hs ht) (termLevelEqSubst (j + 1) (termLevelEqShift 1 0 hs) hb)
    | j, _, _, _, _, hs, .ctor tag ci hl ha =>
      .ctor tag ci hl (termListLevelEqSubst j hs ha)
    | j, _, _, _, _, hs, .recTm tag hml hl hm hms hmaj =>
      .recTm tag hml hl (termLevelEqSubst j hs hm)
        (termListLevelEqSubst j hs hms) (termLevelEqSubst j hs hmaj)

  theorem termListLevelEqSubst :
      ∀ (j : Nat) {s₁ s₂ : UTm} {xs ys : List UTm},
        TermLevelEq s₁ s₂ → TermListLevelEq xs ys →
        TermListLevelEq (substAtList j s₁ xs) (substAtList j s₂ ys)
    | _, _, _, _, _, _, .nil => .nil
    | j, _, _, _, _, hs, .cons h hxs =>
      .cons (termLevelEqSubst j hs h) (termListLevelEqSubst j hs hxs)
end

private theorem mapLevelListEqCongr {s₁ s₂ : Nat → XingLevel} (hs : ∀ p, LevelEq (s₁ p) (s₂ p)) :
    ∀ ls : List XingLevel, LevelListEq (ls.map (instLevel s₁)) (ls.map (instLevel s₂))
  | [] => .nil
  | l :: ls => .cons (instLevelCongr hs l) (mapLevelListEqCongr hs ls)

mutual
  theorem termLevelEqInstUniv {s₁ s₂ : Nat → XingLevel} (hs : ∀ p, LevelEq (s₁ p) (s₂ p)) :
      ∀ t : UTm, TermLevelEq (instUnivTm s₁ t) (instUnivTm s₂ t)
    | .var k => .var k
    | .sort l => .sort (instLevelCongr hs l)
    | .const id ls => .const id (mapLevelListEqCongr hs ls)
    | .ind tag ls => .ind tag (mapLevelListEqCongr hs ls)
    | .pi d c => .pi (termLevelEqInstUniv hs d) (termLevelEqInstUniv hs c)
    | .lam d b => .lam (termLevelEqInstUniv hs d) (termLevelEqInstUniv hs b)
    | .app f a => .app (termLevelEqInstUniv hs f) (termLevelEqInstUniv hs a)
    | .letBind t v b =>
      .letBind (termLevelEqInstUniv hs t) (termLevelEqInstUniv hs v) (termLevelEqInstUniv hs b)
    | .fix t b => .fix (termLevelEqInstUniv hs t) (termLevelEqInstUniv hs b)
    | .ctor tag ci ls args => .ctor tag ci (by
      induction ls with
      | nil => exact .nil
      | cons l ls ih => exact .cons (instLevelCongr hs l) ih) (termListLevelEqInstUniv hs args)
    | .recTm tag ml ls m mins maj =>
      .recTm tag (instLevelCongr hs ml) (by
        induction ls with
        | nil => exact .nil
        | cons l ls ih => exact .cons (instLevelCongr hs l) ih)
        (termLevelEqInstUniv hs m) (termListLevelEqInstUniv hs mins) (termLevelEqInstUniv hs maj)

  theorem termListLevelEqInstUniv {s₁ s₂ : Nat → XingLevel} (hs : ∀ p, LevelEq (s₁ p) (s₂ p)) :
      ∀ xs : List UTm, TermListLevelEq (instUnivList s₁ xs) (instUnivList s₂ xs)
    | [] => .nil
    | x :: xs => .cons (termLevelEqInstUniv hs x) (termListLevelEqInstUniv hs xs)
end

private theorem termListLevelEqBuildIhs {tag : Nat} {ml₁ ml₂ : XingLevel} {l₁ l₂ : List XingLevel}
    {m₁ m₂ : UTm} {ms₁ ms₂ : List UTm}
    (hml : LevelEq ml₁ ml₂) (hl : LevelListEq l₁ l₂)
    (hm : TermLevelEq m₁ m₂) (hms : TermListLevelEq ms₁ ms₂) :
    ∀ (fs : List FieldSpec) {a₁ a₂ : List UTm},
      TermListLevelEq a₁ a₂ →
      TermListLevelEq (buildIhs tag ml₁ l₁ m₁ ms₁ fs a₁) (buildIhs tag ml₂ l₂ m₂ ms₂ fs a₂)
  | [], _, _, _ => .nil
  | _ :: _, _, _, .nil => .nil
  | f :: fs, _, _, .cons ha has => by
    have ih := termListLevelEqBuildIhs (tag := tag) hml hl hm hms fs has
    cases f with
    | nonRec _ _ => exact ih
    | directRec => exact .cons (.recTm tag hml hl hm hms ha) ih
    | posArrow doms _ =>
      have hdoms : TermListLevelEq (instUnivList (levelAt l₁) doms) (instUnivList (levelAt l₂) doms) :=
        termListLevelEqInstUniv (levelListEqAt hl) doms
      have hrec : TermLevelEq
          (.recTm tag ml₁ l₁ (shift doms.length 0 m₁) (shiftList doms.length 0 ms₁)
            (mkApps (shift doms.length 0 _) (revVars doms.length)))
          (.recTm tag ml₂ l₂ (shift doms.length 0 m₂) (shiftList doms.length 0 ms₂)
            (mkApps (shift doms.length 0 _) (revVars doms.length))) :=
        .recTm tag hml hl (termLevelEqShift _ 0 hm) (termListLevelEqShift _ 0 hms)
          (termLevelEqMkApps (termLevelEqShift _ 0 ha) (termListLevelEqRefl _))
      exact .cons (termLevelEqMkLams hdoms hrec) ih

private theorem termLevelEqIotaRhs {tag ci : Nat} {ml₁ ml₂ : XingLevel} {l₁ l₂ : List XingLevel}
    {m₁ m₂ : UTm} {ms₁ ms₂ a₁ a₂ : List UTm} (fs : List FieldSpec)
    (hml : LevelEq ml₁ ml₂) (hl : LevelListEq l₁ l₂)
    (hm : TermLevelEq m₁ m₂) (hms : TermListLevelEq ms₁ ms₂) (ha : TermListLevelEq a₁ a₂) :
    TermLevelEq (iotaRhs tag ci ml₁ l₁ m₁ ms₁ a₁ fs) (iotaRhs tag ci ml₂ l₂ m₂ ms₂ a₂ fs) :=
  termLevelEqMkApps (termLevelEqGetTm hms ci)
    (termListLevelEqAppend ha (termListLevelEqBuildIhs hml hl hm hms fs ha))

mutual
  theorem termLevelEqWall (sig : Sig) :
      ∀ {a b : UTm}, TermLevelEq a b → wallOfTm sig a = wallOfTm sig b
    | _, _, .var _ => rfl
    | _, _, .sort _ => rfl
    | _, _, .const _ _ => rfl
    | _, _, .ind _ _ => rfl
    | _, _, .pi ha hb => congr2 wallJoin (termLevelEqWall sig ha) (termLevelEqWall sig hb)
    | _, _, .lam ha hb => congr2 wallJoin (termLevelEqWall sig ha) (termLevelEqWall sig hb)
    | _, _, .app hf ha => congr2 wallJoin (termLevelEqWall sig hf) (termLevelEqWall sig ha)
    | _, _, .letBind ht hv hb =>
      congr2 wallJoin (termLevelEqWall sig ht)
        (congr2 wallJoin (termLevelEqWall sig hv) (termLevelEqWall sig hb))
    | _, _, .fix ht hb =>
      congrArg (wallJoin WallMask.yunBit)
        (congr2 wallJoin (termLevelEqWall sig ht) (termLevelEqWall sig hb))
    | _, _, .ctor _ _ _ ha => termListLevelEqWall sig ha
    | _, _, .recTm _ _ _ hm hms hmaj =>
      congr2 wallJoin (termLevelEqWall sig hm)
        (congr2 wallJoin (termListLevelEqWall sig hms) (termLevelEqWall sig hmaj))

  theorem termListLevelEqWall (sig : Sig) :
      ∀ {xs ys : List UTm}, TermListLevelEq xs ys → wallOfList sig xs = wallOfList sig ys
    | _, _, .nil => rfl
    | _, _, .cons h hs => congr2 wallJoin (termLevelEqWall sig h) (termListLevelEqWall sig hs)
end

/-! ### Single-Step (`UStep`), Operational (`UExecStep`), Parallel (`UParStep`) & `UConv` -/

mutual
  /-- Contextual single-step reduction covering `β + ζ + ι + δ_local + δ_const`
      (never unfolds `fix`). -/
  inductive UStep (env : IndEnv) (sig : Sig) : List CtxEntry → UTm → UTm → Prop where
    | beta (Γ : List CtxEntry) (dom body arg : UTm) :
        UStep env sig Γ (.app (.lam dom body) arg) (substAt 0 arg body)
    | zeta (Γ : List CtxEntry) (ty val body : UTm) :
        UStep env sig Γ (.letBind ty val body) (substAt 0 val body)
    | deltaLocal (Γ : List CtxEntry) (k : Nat) (val : UTm) :
        lookupVal Γ k = some val →
        UStep env sig Γ (.var k) val
    | deltaConst (Γ : List CtxEntry) (id : Nat) (ls : List XingLevel) (d : UTm) :
        sig.defOf id = some d → ls.length = sig.arity id →
        UStep env sig Γ (.const id ls) (instUnivTm (levelAt ls) d)
    | iota (Γ : List CtxEntry) (tag ci : Nat) (ml : XingLevel) (lvls clvls : List XingLevel)
           (motive : UTm) (minors args : List UTm) (spec : CtorSpec) :
        lookupCtorSpec env tag ci = some spec →
        args.length = spec.fields.length →
        ci < minors.length →
        UStep env sig Γ (.recTm tag ml lvls motive minors (.ctor tag ci clvls args))
                        (iotaRhs tag ci ml lvls motive minors args spec.fields)
    | piDom {Γ : List CtxEntry} {d d' c : UTm} :
        UStep env sig Γ d d' → UStep env sig Γ (.pi d c) (.pi d' c)
    | piCod {Γ : List CtxEntry} {d c c' : UTm} :
        UStep env sig (.bind d :: Γ) c c' → UStep env sig Γ (.pi d c) (.pi d c')
    | lamDom {Γ : List CtxEntry} {d d' b : UTm} :
        UStep env sig Γ d d' → UStep env sig Γ (.lam d b) (.lam d' b)
    | lamBody {Γ : List CtxEntry} {d b b' : UTm} :
        UStep env sig (.bind d :: Γ) b b' → UStep env sig Γ (.lam d b) (.lam d b')
    | appFun {Γ : List CtxEntry} {f f' a : UTm} :
        UStep env sig Γ f f' → UStep env sig Γ (.app f a) (.app f' a)
    | appArg {Γ : List CtxEntry} {f a a' : UTm} :
        UStep env sig Γ a a' → UStep env sig Γ (.app f a) (.app f a')
    | letTy {Γ : List CtxEntry} {t t' v b : UTm} :
        UStep env sig Γ t t' → UStep env sig Γ (.letBind t v b) (.letBind t' v b)
    | letVal {Γ : List CtxEntry} {t v v' b : UTm} :
        UStep env sig Γ v v' → UStep env sig Γ (.letBind t v b) (.letBind t v' b)
    | letBody {Γ : List CtxEntry} {t v b b' : UTm} :
        UStep env sig (.defn t v :: Γ) b b' → UStep env sig Γ (.letBind t v b) (.letBind t v b')
    | fixTy {Γ : List CtxEntry} {t t' b : UTm} :
        UStep env sig Γ t t' → UStep env sig Γ (.fix t b) (.fix t' b)
    | fixBody {Γ : List CtxEntry} {t b b' : UTm} :
        UStep env sig (.bind t :: Γ) b b' → UStep env sig Γ (.fix t b) (.fix t b')
    | ctorArgs {Γ : List CtxEntry} {tag ci : Nat} {ls : List XingLevel} {as as' : List UTm} :
        UStepList env sig Γ as as' → UStep env sig Γ (.ctor tag ci ls as) (.ctor tag ci ls as')
    | recMotive {Γ : List CtxEntry} {tag : Nat} {ml : XingLevel} {ls : List XingLevel}
                {m m' maj : UTm} {mins : List UTm} :
        UStep env sig Γ m m' →
        UStep env sig Γ (.recTm tag ml ls m mins maj) (.recTm tag ml ls m' mins maj)
    | recMinors {Γ : List CtxEntry} {tag : Nat} {ml : XingLevel} {ls : List XingLevel}
                {m maj : UTm} {mins mins' : List UTm} :
        UStepList env sig Γ mins mins' →
        UStep env sig Γ (.recTm tag ml ls m mins maj) (.recTm tag ml ls m mins' maj)
    | recMajor {Γ : List CtxEntry} {tag : Nat} {ml : XingLevel} {ls : List XingLevel}
               {m maj maj' : UTm} {mins : List UTm} :
        UStep env sig Γ maj maj' →
        UStep env sig Γ (.recTm tag ml ls m mins maj) (.recTm tag ml ls m mins maj')

  inductive UStepList (env : IndEnv) (sig : Sig) : List CtxEntry → List UTm → List UTm → Prop where
    | head {Γ : List CtxEntry} {x x' : UTm} {xs : List UTm} :
        UStep env sig Γ x x' → UStepList env sig Γ (x :: xs) (x' :: xs)
    | tail {Γ : List CtxEntry} {x : UTm} {xs xs' : List UTm} :
        UStepList env sig Γ xs xs' → UStepList env sig Γ (x :: xs) (x :: xs')
end

/-- Reflexive-transitive closure of `UStep`. -/
inductive USteps (env : IndEnv) (sig : Sig) (Γ : List CtxEntry) : UTm → UTm → Prop where
  | refl (t : UTm) : USteps env sig Γ t t
  | step {a b c : UTm} : UStep env sig Γ a b → USteps env sig Γ b c → USteps env sig Γ a c

/-- Operational reduction extending `UStep` with `fix` unfolding (never in conversion). -/
inductive UExecStep (env : IndEnv) (sig : Sig) (Γ : List CtxEntry) : UTm → UTm → Prop where
  | pure {t t' : UTm} : UStep env sig Γ t t' → UExecStep env sig Γ t t'
  | fixUnfold (ty body : UTm) :
      UExecStep env sig Γ (.fix ty body) (substAt 0 (.fix ty body) body)

/-- Contextual conversion relation (`β + ζ + ι + δ_local + δ_const` + `TermLevelEq`). -/
inductive UConv (env : IndEnv) (sig : Sig) (Γ : List CtxEntry) : UTm → UTm → Prop where
  | refl (t : UTm) : UConv env sig Γ t t
  | step {t u : UTm} : UStep env sig Γ t u → UConv env sig Γ t u
  | level {t u : UTm} : TermLevelEq t u → UConv env sig Γ t u
  | symm {t u : UTm} : UConv env sig Γ t u → UConv env sig Γ u t
  | trans {t u v : UTm} : UConv env sig Γ t u → UConv env sig Γ u v → UConv env sig Γ t v

mutual
  /-- Wall taint monotonicity across `UStep` under a wall-bounded context `w`. -/
  theorem uWallTaintMonotonic (env : IndEnv) (sig : Sig)
      (hwb : SigWallBound sig) (hewb : EnvWallLi env sig) :
      ∀ {w : WallMask} {Γ : List CtxEntry} {t t' : UTm},
        CtxWallBound sig w Γ → UStep env sig Γ t t' → wallLe (wallOfTm sig t) w →
        wallLe (wallOfTm sig t') w
    | _, _, _, _, _, .beta _ _ body arg, ht =>
      wallLeTrans (wallOfSubstLe sig 0 arg body)
        (wallJoinLub
          (wallLeTrans (wallLeJoinRight _ _) (wallLeTrans (wallLeJoinLeft _ _) ht))
          (wallLeTrans (wallLeJoinRight _ _) ht))
    | _, _, _, _, _, .zeta _ _ val body, ht =>
      wallLeTrans (wallOfSubstLe sig 0 val body)
        (wallJoinLub
          (wallLeTrans (wallLeJoinRight _ _) (wallLeTrans (wallLeJoinRight _ _) ht))
          (wallLeTrans (wallLeJoinLeft _ _) (wallLeTrans (wallLeJoinRight _ _) ht)))
    | _, _, _, _, hcw, .deltaLocal _ k val hk, _ => hcw k val hk
    | _, _, _, _, _, .deltaConst _ id ls d hd _, ht => by
      rw [wallOfInstUniv]
      exact wallLeTrans (hwb id d hd) ht
    | _, _, _, _, _, .iota _ tag ci ml lvls _ motive minors args spec hspec _ _, ht => by
      have hfs : ∀ f, f ∈ spec.fields → fieldSpecWallLi sig f := by
        unfold lookupCtorSpec at hspec
        cases he : env tag with
        | none => rw [he] at hspec; cases hspec
        | some entry =>
          rw [he] at hspec
          exact hewb tag entry he spec ⟨ci, hspec⟩
      exact wallLeTrans (wallOfIotaRhsLe sig tag ci ml lvls motive minors args spec.fields hfs) ht
    | _, _, _, _, hcw, .piDom hs, ht =>
      wallJoinLub (uWallTaintMonotonic env sig hwb hewb hcw hs (wallLeTrans (wallLeJoinLeft _ _) ht))
        (wallLeTrans (wallLeJoinRight _ _) ht)
    | _, _, _, _, hcw, .piCod hs, ht =>
      wallJoinLub (wallLeTrans (wallLeJoinLeft _ _) ht)
        (uWallTaintMonotonic env sig hwb hewb (ctxWallBoundBind sig _ _ hcw) hs
          (wallLeTrans (wallLeJoinRight _ _) ht))
    | _, _, _, _, hcw, .lamDom hs, ht =>
      wallJoinLub (uWallTaintMonotonic env sig hwb hewb hcw hs (wallLeTrans (wallLeJoinLeft _ _) ht))
        (wallLeTrans (wallLeJoinRight _ _) ht)
    | _, _, _, _, hcw, .lamBody hs, ht =>
      wallJoinLub (wallLeTrans (wallLeJoinLeft _ _) ht)
        (uWallTaintMonotonic env sig hwb hewb (ctxWallBoundBind sig _ _ hcw) hs
          (wallLeTrans (wallLeJoinRight _ _) ht))
    | _, _, _, _, hcw, .appFun hs, ht =>
      wallJoinLub (uWallTaintMonotonic env sig hwb hewb hcw hs (wallLeTrans (wallLeJoinLeft _ _) ht))
        (wallLeTrans (wallLeJoinRight _ _) ht)
    | _, _, _, _, hcw, .appArg hs, ht =>
      wallJoinLub (wallLeTrans (wallLeJoinLeft _ _) ht)
        (uWallTaintMonotonic env sig hwb hewb hcw hs (wallLeTrans (wallLeJoinRight _ _) ht))
    | _, _, _, _, hcw, .letTy hs, ht =>
      wallJoinLub (uWallTaintMonotonic env sig hwb hewb hcw hs (wallLeTrans (wallLeJoinLeft _ _) ht))
        (wallLeTrans (wallLeJoinRight _ _) ht)
    | _, _, _, _, hcw, .letVal hs, ht =>
      wallJoinLub (wallLeTrans (wallLeJoinLeft _ _) ht)
        (wallJoinLub
          (uWallTaintMonotonic env sig hwb hewb hcw hs
            (wallLeTrans (wallLeJoinLeft _ _) (wallLeTrans (wallLeJoinRight _ _) ht)))
          (wallLeTrans (wallLeJoinRight _ _) (wallLeTrans (wallLeJoinRight _ _) ht)))
    | _, _, _, _, hcw, .letBody hs, ht =>
      have hv : wallLe (wallOfTm sig _) _ :=
        wallLeTrans (wallLeJoinLeft _ _) (wallLeTrans (wallLeJoinRight _ _) ht)
      wallJoinLub (wallLeTrans (wallLeJoinLeft _ _) ht)
        (wallJoinLub hv
          (uWallTaintMonotonic env sig hwb hewb (ctxWallBoundDefn sig _ _ _ hv hcw) hs
            (wallLeTrans (wallLeJoinRight _ _) (wallLeTrans (wallLeJoinRight _ _) ht))))
    | _, _, _, _, hcw, .fixTy hs, ht =>
      wallJoinLub (wallLeTrans (wallLeJoinLeft _ _) ht)
        (wallJoinLub
          (uWallTaintMonotonic env sig hwb hewb hcw hs
            (wallLeTrans (wallLeJoinLeft _ _) (wallLeTrans (wallLeJoinRight _ _) ht)))
          (wallLeTrans (wallLeJoinRight _ _) (wallLeTrans (wallLeJoinRight _ _) ht)))
    | _, _, _, _, hcw, .fixBody hs, ht =>
      wallJoinLub (wallLeTrans (wallLeJoinLeft _ _) ht)
        (wallJoinLub
          (wallLeTrans (wallLeJoinLeft _ _) (wallLeTrans (wallLeJoinRight _ _) ht))
          (uWallTaintMonotonic env sig hwb hewb (ctxWallBoundBind sig _ _ hcw) hs
            (wallLeTrans (wallLeJoinRight _ _) (wallLeTrans (wallLeJoinRight _ _) ht))))
    | _, _, _, _, hcw, .ctorArgs hs, ht =>
      uWallTaintMonotonicList env sig hwb hewb hcw hs ht
    | _, _, _, _, hcw, .recMotive hs, ht =>
      wallJoinLub (uWallTaintMonotonic env sig hwb hewb hcw hs (wallLeTrans (wallLeJoinLeft _ _) ht))
        (wallLeTrans (wallLeJoinRight _ _) ht)
    | _, _, _, _, hcw, .recMinors hs, ht =>
      wallJoinLub (wallLeTrans (wallLeJoinLeft _ _) ht)
        (wallJoinLub
          (uWallTaintMonotonicList env sig hwb hewb hcw hs
            (wallLeTrans (wallLeJoinLeft _ _) (wallLeJoinRight _ _ |> fun h => wallLeTrans h ht)))
          (wallLeTrans (wallLeJoinRight _ _) (wallLeTrans (wallLeJoinRight _ _) ht)))
    | _, _, _, _, hcw, .recMajor hs, ht =>
      wallJoinLub (wallLeTrans (wallLeJoinLeft _ _) ht)
        (wallJoinLub
          (wallLeTrans (wallLeJoinLeft _ _) (wallLeTrans (wallLeJoinRight _ _) ht))
          (uWallTaintMonotonic env sig hwb hewb hcw hs
            (wallLeTrans (wallLeJoinRight _ _) (wallLeTrans (wallLeJoinRight _ _) ht))))

  theorem uWallTaintMonotonicList (env : IndEnv) (sig : Sig)
      (hwb : SigWallBound sig) (hewb : EnvWallLi env sig) :
      ∀ {w : WallMask} {Γ : List CtxEntry} {xs xs' : List UTm},
        CtxWallBound sig w Γ → UStepList env sig Γ xs xs' → wallLe (wallOfList sig xs) w →
        wallLe (wallOfList sig xs') w
    | _, _, _, _, hcw, .head hs, hxs =>
      wallJoinLub (uWallTaintMonotonic env sig hwb hewb hcw hs (wallLeTrans (wallLeJoinLeft _ _) hxs))
        (wallLeTrans (wallLeJoinRight _ _) hxs)
    | _, _, _, _, hcw, .tail hs, hxs =>
      wallJoinLub (wallLeTrans (wallLeJoinLeft _ _) hxs)
        (uWallTaintMonotonicList env sig hwb hewb hcw hs (wallLeTrans (wallLeJoinRight _ _) hxs))
end

theorem uWallLiPreserved (env : IndEnv) (sig : Sig)
    (hwb : SigWallBound sig) (hewb : EnvWallLi env sig)
    {Γ : List CtxEntry} {t t' : UTm}
    (hcw : CtxWallBound sig WallMask.li Γ) (hs : UStep env sig Γ t t')
    (hli : wallOfTm sig t = WallMask.li) : wallOfTm sig t' = WallMask.li :=
  wallLeAntisymm
    (uWallTaintMonotonic env sig hwb hewb hcw hs (by rw [hli]; exact wallLeRefl _))
    (wallLeLi _)

theorem uWallTaintMonotonicExec (env : IndEnv) (sig : Sig)
    (hwb : SigWallBound sig) (hewb : EnvWallLi env sig)
    {w : WallMask} {Γ : List CtxEntry} {t t' : UTm}
    (hcw : CtxWallBound sig w Γ) (hs : UExecStep env sig Γ t t')
    (ht : wallLe (wallOfTm sig t) w) : wallLe (wallOfTm sig t') w := by
  cases hs with
  | pure hp => exact uWallTaintMonotonic env sig hwb hewb hcw hp ht
  | fixUnfold ty body =>
    have hb : wallLe (wallOfTm sig body) w :=
      wallLeTrans (wallLeJoinRight _ _) (wallLeTrans (wallLeJoinRight _ _) ht)
    exact wallLeTrans (wallOfSubstLe sig 0 (.fix ty body) body) (wallJoinLub hb ht)

/-! ## 8. Parallel Reduction (`UParStep`), Takahashi `devCtx`, Diamond & Church-Rosser -/

theorem uStepsTrans {env : IndEnv} {sig : Sig} {Γ : List CtxEntry} {a b c : UTm}
    (h1 : USteps env sig Γ a b) (h2 : USteps env sig Γ b c) : USteps env sig Γ a c := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact .step hs (ih h2)

theorem uStepsOne {env : IndEnv} {sig : Sig} {Γ : List CtxEntry} {a b : UTm}
    (h : UStep env sig Γ a b) : USteps env sig Γ a b :=
  .step h (.refl b)

private theorem uStepsPi {env : IndEnv} {sig : Sig} {Γ : List CtxEntry} {a a' b b' : UTm}
    (ha : USteps env sig Γ a a') (hb : USteps env sig (.bind a :: Γ) b b') :
    USteps env sig Γ (.pi a b) (.pi a' b') := by
  have h1 : ∀ {x y : UTm}, USteps env sig (.bind a :: Γ) x y → USteps env sig Γ (.pi a x) (.pi a y) := by
    intro x y h; induction h with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (.piCod hs) ih
  have h2 : ∀ {x y : UTm}, USteps env sig Γ x y → USteps env sig Γ (.pi x b') (.pi y b') := by
    intro x y h; induction h with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (.piDom hs) ih
  exact uStepsTrans (h1 hb) (h2 ha)

private theorem uStepsLam {env : IndEnv} {sig : Sig} {Γ : List CtxEntry} {a a' b b' : UTm}
    (ha : USteps env sig Γ a a') (hb : USteps env sig (.bind a :: Γ) b b') :
    USteps env sig Γ (.lam a b) (.lam a' b') := by
  have h1 : ∀ {x y : UTm}, USteps env sig (.bind a :: Γ) x y → USteps env sig Γ (.lam a x) (.lam a y) := by
    intro x y h; induction h with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (.lamBody hs) ih
  have h2 : ∀ {x y : UTm}, USteps env sig Γ x y → USteps env sig Γ (.lam x b') (.lam y b') := by
    intro x y h; induction h with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (.lamDom hs) ih
  exact uStepsTrans (h1 hb) (h2 ha)

private theorem uStepsApp {env : IndEnv} {sig : Sig} {Γ : List CtxEntry} {f f' a a' : UTm}
    (hf : USteps env sig Γ f f') (ha : USteps env sig Γ a a') :
    USteps env sig Γ (.app f a) (.app f' a') := by
  have h1 : ∀ {x y : UTm}, USteps env sig Γ x y → USteps env sig Γ (.app x a) (.app y a) := by
    intro x y h; induction h with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (.appFun hs) ih
  have h2 : ∀ {x y : UTm}, USteps env sig Γ x y → USteps env sig Γ (.app f' x) (.app f' y) := by
    intro x y h; induction h with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (.appArg hs) ih
  exact uStepsTrans (h1 hf) (h2 ha)

private theorem uStepsLet {env : IndEnv} {sig : Sig} {Γ : List CtxEntry} {t t' v v' b b' : UTm}
    (ht : USteps env sig Γ t t') (hv : USteps env sig Γ v v')
    (hb : USteps env sig (.defn t v :: Γ) b b') :
    USteps env sig Γ (.letBind t v b) (.letBind t' v' b') := by
  have h1 : ∀ {x y : UTm}, USteps env sig (.defn t v :: Γ) x y →
      USteps env sig Γ (.letBind t v x) (.letBind t v y) := by
    intro x y h; induction h with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (.letBody hs) ih
  have h2 : ∀ {x y : UTm}, USteps env sig Γ x y →
      USteps env sig Γ (.letBind t x b') (.letBind t y b') := by
    intro x y h; induction h with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (.letVal hs) ih
  have h3 : ∀ {x y : UTm}, USteps env sig Γ x y →
      USteps env sig Γ (.letBind x v' b') (.letBind y v' b') := by
    intro x y h; induction h with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (.letTy hs) ih
  exact uStepsTrans (h1 hb) (uStepsTrans (h2 hv) (h3 ht))

private theorem uStepsFix {env : IndEnv} {sig : Sig} {Γ : List CtxEntry} {t t' b b' : UTm}
    (ht : USteps env sig Γ t t') (hb : USteps env sig (.bind t :: Γ) b b') :
    USteps env sig Γ (.fix t b) (.fix t' b') := by
  have h1 : ∀ {x y : UTm}, USteps env sig (.bind t :: Γ) x y → USteps env sig Γ (.fix t x) (.fix t y) := by
    intro x y h; induction h with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (.fixBody hs) ih
  have h2 : ∀ {x y : UTm}, USteps env sig Γ x y → USteps env sig Γ (.fix x b') (.fix y b') := by
    intro x y h; induction h with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (.fixTy hs) ih
  exact uStepsTrans (h1 hb) (h2 ht)

private theorem uStepsListLift {env : IndEnv} {sig : Sig} {Γ : List CtxEntry}
    {xs ys : List UTm} (h : UStepList env sig Γ xs ys)
    (tag ci : Nat) (ls : List XingLevel) :
    USteps env sig Γ (.ctor tag ci ls xs) (.ctor tag ci ls ys) :=
  uStepsOne (.ctorArgs h)

private theorem uStepsRec {env : IndEnv} {sig : Sig} {Γ : List CtxEntry}
    (tag : Nat) (ml : XingLevel) (ls : List XingLevel)
    {m m' maj maj' : UTm} {mins mins' : List UTm}
    (hm : USteps env sig Γ m m')
    (hmins : ∀ f : List UTm → UTm, (∀ {a b}, UStepList env sig Γ a b → UStep env sig Γ (f a) (f b)) →
      USteps env sig Γ (f mins) (f mins'))
    (hmaj : USteps env sig Γ maj maj') :
    USteps env sig Γ (.recTm tag ml ls m mins maj) (.recTm tag ml ls m' mins' maj') := by
  have h1 : ∀ {x y : UTm}, USteps env sig Γ x y →
      USteps env sig Γ (.recTm tag ml ls x mins maj) (.recTm tag ml ls y mins maj) := by
    intro x y h; induction h with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (.recMotive hs) ih
  have h2 := hmins (fun ms => .recTm tag ml ls m' ms maj) (fun hs => .recMinors hs)
  have h3 : ∀ {x y : UTm}, USteps env sig Γ x y →
      USteps env sig Γ (.recTm tag ml ls m' mins' x) (.recTm tag ml ls m' mins' y) := by
    intro x y h; induction h with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (.recMajor hs) ih
  exact uStepsTrans (h1 hm) (uStepsTrans h2 (h3 hmaj))

mutual
  /-- Parallel reduction covering `β + ζ + ι + δ_local + δ_const` (never unfolds `fix`). -/
  inductive UParStep (env : IndEnv) (sig : Sig) : List CtxEntry → UTm → UTm → Prop where
    | var (Γ : List CtxEntry) (k : Nat) : UParStep env sig Γ (.var k) (.var k)
    | deltaLocal (Γ : List CtxEntry) (k : Nat) (v v' : UTm) :
        lookupVal Γ k = some v →
        UParStep env sig Γ v v' →
        UParStep env sig Γ (.var k) v'
    | sort (Γ : List CtxEntry) (l : XingLevel) : UParStep env sig Γ (.sort l) (.sort l)
    | const (Γ : List CtxEntry) (id : Nat) (ls : List XingLevel) :
        UParStep env sig Γ (.const id ls) (.const id ls)
    | deltaConst (Γ : List CtxEntry) (id : Nat) (ls : List XingLevel) (d : UTm) :
        sig.defOf id = some d → ls.length = sig.arity id →
        UParStep env sig Γ (.const id ls) (instUnivTm (levelAt ls) d)
    | ind (Γ : List CtxEntry) (tag : Nat) (ls : List XingLevel) :
        UParStep env sig Γ (.ind tag ls) (.ind tag ls)
    | pi {Γ : List CtxEntry} {a a' b b' : UTm} :
        UParStep env sig Γ a a' →
        UParStep env sig (.bind a :: Γ) b b' →
        UParStep env sig Γ (.pi a b) (.pi a' b')
    | lam {Γ : List CtxEntry} {a a' b b' : UTm} :
        UParStep env sig Γ a a' →
        UParStep env sig (.bind a :: Γ) b b' →
        UParStep env sig Γ (.lam a b) (.lam a' b')
    | app {Γ : List CtxEntry} {f f' a a' : UTm} :
        UParStep env sig Γ f f' →
        UParStep env sig Γ a a' →
        UParStep env sig Γ (.app f a) (.app f' a')
    | letBind {Γ : List CtxEntry} {t t' v v' b b' : UTm} :
        UParStep env sig Γ t t' →
        UParStep env sig Γ v v' →
        UParStep env sig (.defn t v :: Γ) b b' →
        UParStep env sig Γ (.letBind t v b) (.letBind t' v' b')
    | fix {Γ : List CtxEntry} {t t' b b' : UTm} :
        UParStep env sig Γ t t' →
        UParStep env sig (.bind t :: Γ) b b' →
        UParStep env sig Γ (.fix t b) (.fix t' b')
    | ctor {Γ : List CtxEntry} (tag ci : Nat) (ls : List XingLevel) {args args' : List UTm} :
        UParStepList env sig Γ args args' →
        UParStep env sig Γ (.ctor tag ci ls args) (.ctor tag ci ls args')
    | recTm {Γ : List CtxEntry} (tag : Nat) (ml : XingLevel) (ls : List XingLevel)
            {m m' maj maj' : UTm} {mins mins' : List UTm} :
        UParStep env sig Γ m m' →
        UParStepList env sig Γ mins mins' →
        UParStep env sig Γ maj maj' →
        UParStep env sig Γ (.recTm tag ml ls m mins maj) (.recTm tag ml ls m' mins' maj')
    | beta {Γ : List CtxEntry} {dom b b' a a' : UTm} :
        UParStep env sig (.bind dom :: Γ) b b' →
        UParStep env sig Γ a a' →
        UParStep env sig Γ (.app (.lam dom b) a) (substAt 0 a' b')
    | zeta {Γ : List CtxEntry} {ty v v' b b' : UTm} :
        UParStep env sig Γ v v' →
        UParStep env sig (.defn ty v :: Γ) b b' →
        UParStep env sig Γ (.letBind ty v b) (substAt 0 v' b')
    | iota {Γ : List CtxEntry} (tag ci : Nat) (ml : XingLevel) (lvls clvls : List XingLevel)
           {m m' : UTm} {mins mins' args args' : List UTm} (spec : CtorSpec) :
        lookupCtorSpec env tag ci = some spec →
        args.length = spec.fields.length →
        ci < mins.length →
        UParStep env sig Γ m m' →
        UParStepList env sig Γ mins mins' →
        UParStepList env sig Γ args args' →
        UParStep env sig Γ (.recTm tag ml lvls m mins (.ctor tag ci clvls args))
                           (iotaRhs tag ci ml lvls m' mins' args' spec.fields)

  inductive UParStepList (env : IndEnv) (sig : Sig) : List CtxEntry → List UTm → List UTm → Prop where
    | nil (Γ : List CtxEntry) : UParStepList env sig Γ [] []
    | cons {Γ : List CtxEntry} {x x' : UTm} {xs xs' : List UTm} :
        UParStep env sig Γ x x' → UParStepList env sig Γ xs xs' →
        UParStepList env sig Γ (x :: xs) (x' :: xs')
end

mutual
  theorem uParStepRefl {env : IndEnv} {sig : Sig} :
      ∀ (Γ : List CtxEntry) (t : UTm), UParStep env sig Γ t t
    | Γ, .var k => .var Γ k
    | Γ, .sort l => .sort Γ l
    | Γ, .const id ls => .const Γ id ls
    | Γ, .ind tag ls => .ind Γ tag ls
    | Γ, .pi a b => .pi (uParStepRefl Γ a) (uParStepRefl (.bind a :: Γ) b)
    | Γ, .lam a b => .lam (uParStepRefl Γ a) (uParStepRefl (.bind a :: Γ) b)
    | Γ, .app f a => .app (uParStepRefl Γ f) (uParStepRefl Γ a)
    | Γ, .letBind t v b => .letBind (uParStepRefl Γ t) (uParStepRefl Γ v) (uParStepRefl (.defn t v :: Γ) b)
    | Γ, .fix t b => .fix (uParStepRefl Γ t) (uParStepRefl (.bind t :: Γ) b)
    | Γ, .ctor tag ci ls args => .ctor tag ci ls (uParStepListRefl Γ args)
    | Γ, .recTm tag ml ls m mins maj =>
      .recTm tag ml ls (uParStepRefl Γ m) (uParStepListRefl Γ mins) (uParStepRefl Γ maj)

  theorem uParStepListRefl {env : IndEnv} {sig : Sig} :
      ∀ (Γ : List CtxEntry) (xs : List UTm), UParStepList env sig Γ xs xs
    | Γ, [] => .nil Γ
    | Γ, x :: xs => .cons (uParStepRefl Γ x) (uParStepListRefl Γ xs)
end

theorem uParStepListLen {env : IndEnv} {sig : Sig} :
    ∀ {Γ : List CtxEntry} {xs ys : List UTm}, UParStepList env sig Γ xs ys → xs.length = ys.length
  | _, _, _, .nil _ => rfl
  | _, _, _, .cons _ hs => congrArg Nat.succ (uParStepListLen hs)

theorem uParStepListAppend {env : IndEnv} {sig : Sig} :
    ∀ {Γ : List CtxEntry} {xs₁ xs₂ ys₁ ys₂ : List UTm},
      UParStepList env sig Γ xs₁ xs₂ → UParStepList env sig Γ ys₁ ys₂ →
      UParStepList env sig Γ (xs₁ ++ ys₁) (xs₂ ++ ys₂)
  | _, _, _, _, _, .nil _, hy => hy
  | _, _, _, _, _, .cons h hs, hy => .cons h (uParStepListAppend hs hy)

theorem uParStepGetTm {env : IndEnv} {sig : Sig} :
    ∀ {Γ : List CtxEntry} {xs ys : List UTm}, UParStepList env sig Γ xs ys →
      ∀ i : Nat, UParStep env sig Γ (getTmOrSort0 xs i) (getTmOrSort0 ys i)
  | _, _, _, .nil _, _ => uParStepRefl _ _
  | _, _, _, .cons hx _, 0 => hx
  | _, _, _, .cons _ hs, i + 1 => uParStepGetTm hs i

theorem uParStepMkApps {env : IndEnv} {sig : Sig} :
    ∀ {Γ : List CtxEntry} {f f' : UTm} {xs xs' : List UTm},
      UParStep env sig Γ f f' → UParStepList env sig Γ xs xs' →
      UParStep env sig Γ (mkApps f xs) (mkApps f' xs')
  | _, _, _, _, _, hf, .nil _ => hf
  | _, f, f', x :: _, x' :: _, hf, .cons hx hs =>
    uParStepMkApps (f := .app f x) (f' := .app f' x') (.app hf hx) hs

private theorem uParStepListLiftOne {env : IndEnv} {sig : Sig} {Γ : List CtxEntry}
    {xs ys : List UTm} (h : UParStepList env sig Γ xs ys)
    (f : List UTm → UTm) (hf : ∀ {a b}, UParStepList env sig Γ a b → USteps env sig Γ (f a) (f b)) :
    USteps env sig Γ (f xs) (f ys) :=
  hf h

mutual
  theorem uParStepOfStep {env : IndEnv} {sig : Sig} :
      ∀ {Γ : List CtxEntry} {t t' : UTm}, UStep env sig Γ t t' → UParStep env sig Γ t t'
    | Γ, _, _, .beta _ _ body arg => .beta (uParStepRefl _ body) (uParStepRefl Γ arg)
    | Γ, _, _, .zeta _ _ val body => .zeta (uParStepRefl Γ val) (uParStepRefl _ body)
    | Γ, _, _, .deltaLocal _ k val hk => .deltaLocal Γ k val val hk (uParStepRefl Γ val)
    | _, _, _, .deltaConst Γ id ls d hd hlen => .deltaConst Γ id ls d hd hlen
    | Γ, _, _, .iota _ tag ci ml lvls clvls m mins args spec hspec hlen hci =>
      .iota tag ci ml lvls clvls spec hspec hlen hci
        (uParStepRefl Γ m) (uParStepListRefl Γ mins) (uParStepListRefl Γ args)
    | Γ, _, _, .piDom hs => .pi (uParStepOfStep hs) (uParStepRefl _ _)
    | Γ, _, _, .piCod hs => .pi (uParStepRefl Γ _) (uParStepOfStep hs)
    | Γ, _, _, .lamDom hs => .lam (uParStepOfStep hs) (uParStepRefl _ _)
    | Γ, _, _, .lamBody hs => .lam (uParStepRefl Γ _) (uParStepOfStep hs)
    | Γ, _, _, .appFun hs => .app (uParStepOfStep hs) (uParStepRefl Γ _)
    | Γ, _, _, .appArg hs => .app (uParStepRefl Γ _) (uParStepOfStep hs)
    | Γ, _, _, .letTy hs => .letBind (uParStepOfStep hs) (uParStepRefl Γ _) (uParStepRefl _ _)
    | Γ, _, _, .letVal hs => .letBind (uParStepRefl Γ _) (uParStepOfStep hs) (uParStepRefl _ _)
    | Γ, _, _, .letBody hs => .letBind (uParStepRefl Γ _) (uParStepRefl Γ _) (uParStepOfStep hs)
    | Γ, _, _, .fixTy hs => .fix (uParStepOfStep hs) (uParStepRefl _ _)
    | Γ, _, _, .fixBody hs => .fix (uParStepRefl Γ _) (uParStepOfStep hs)
    | _, _, _, .ctorArgs hs => .ctor _ _ _ (uParStepListOfStepList hs)
    | Γ, _, _, .recMotive hs => .recTm _ _ _ (uParStepOfStep hs) (uParStepListRefl Γ _) (uParStepRefl Γ _)
    | Γ, _, _, .recMinors hs => .recTm _ _ _ (uParStepRefl Γ _) (uParStepListOfStepList hs) (uParStepRefl Γ _)
    | Γ, _, _, .recMajor hs => .recTm _ _ _ (uParStepRefl Γ _) (uParStepListRefl Γ _) (uParStepOfStep hs)

  theorem uParStepListOfStepList {env : IndEnv} {sig : Sig} :
      ∀ {Γ : List CtxEntry} {xs xs' : List UTm}, UStepList env sig Γ xs xs' → UParStepList env sig Γ xs xs'
    | Γ, _, _, .head hs => .cons (uParStepOfStep hs) (uParStepListRefl Γ _)
    | Γ, _, _, .tail hs => .cons (uParStepRefl Γ _) (uParStepListOfStepList hs)
end

private theorem uStepsListHead {env : IndEnv} {sig : Sig} {Γ : List CtxEntry}
    (wrap : List UTm → UTm)
    (hhead : ∀ {x x' : UTm} {xs : List UTm}, UStep env sig Γ x x' → UStep env sig Γ (wrap (x :: xs)) (wrap (x' :: xs)))
    (htail : ∀ {x : UTm} {xs xs' : List UTm}, UStepList env sig Γ xs xs' → UStepList env sig Γ (x :: xs) (x :: xs')) :
    ∀ {xs ys : List UTm},
      (∀ {x x' : UTm} {tl : List UTm}, USteps env sig Γ x x' → USteps env sig Γ (wrap (x :: tl)) (wrap (x' :: tl))) →
      True := fun _ => trivial

private theorem uStepsListLiftCtx {env : IndEnv} {sig : Sig} {Γ : List CtxEntry}
    {xs ys : List UTm}
    (h1 : ∀ {x x' : UTm} {tl : List UTm}, UStep env sig Γ x x' → UStepList env sig Γ (x :: tl) (x' :: tl))
    (h2 : ∀ {x : UTm} {xs xs' : List UTm}, UStepList env sig Γ xs xs' → UStepList env sig Γ (x :: xs) (x :: xs')) :
    True := trivial

private theorem uStepsCtorArgs {env : IndEnv} {sig : Sig} {Γ : List CtxEntry}
    (tag ci : Nat) (ls : List XingLevel)
    {xs ys : List UTm} (h : ∀ {x y : UTm}, UStep env sig Γ x y → USteps env sig Γ x y) : True := trivial

private theorem uStepsFromList {env : IndEnv} {sig : Sig} {Γ : List CtxEntry}
    (f : List UTm → UTm)
    (hf : ∀ {xs xs' : List UTm}, UStepList env sig Γ xs xs' → UStep env sig Γ (f xs) (f xs'))
    {xs ys : List UTm}
    (h : List (UTm × UTm)) : True := trivial

/-- Reflexive-transitive closure of `UParStep`. -/
inductive UParSteps (env : IndEnv) (sig : Sig) (Γ : List CtxEntry) : UTm → UTm → Prop where
  | refl (t : UTm) : UParSteps env sig Γ t t
  | step {a b c : UTm} : UParStep env sig Γ a b → UParSteps env sig Γ b c → UParSteps env sig Γ a c

theorem uParStepsTrans {env : IndEnv} {sig : Sig} {Γ : List CtxEntry} {a b c : UTm}
    (h1 : UParSteps env sig Γ a b) (h2 : UParSteps env sig Γ b c) : UParSteps env sig Γ a c := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact .step hs (ih h2)

theorem uParStepsOfSteps {env : IndEnv} {sig : Sig} {Γ : List CtxEntry} {a b : UTm}
    (h : USteps env sig Γ a b) : UParSteps env sig Γ a b := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (uParStepOfStep hs) ih

private theorem uStepsOfStepList {env : IndEnv} {sig : Sig} {Γ : List CtxEntry}
    {f : List UTm → UTm}
    (hf : ∀ {a b : List UTm}, UStepList env sig Γ a b → UStep env sig Γ (f a) (f b))
    {xs ys : List UTm}
    (hs : UStepList env sig Γ xs ys) : USteps env sig Γ (f xs) (f ys) :=
  uStepsOne (hf hs)

private theorem uStepListMapStep {env : IndEnv} {sig : Sig} {Γ : List CtxEntry}
    (f : List UTm → UTm)
    (hf : ∀ {a b : List UTm}, UStepList env sig Γ a b → UStep env sig Γ (f a) (f b))
    {x x' : UTm} (hx : USteps env sig Γ x x') (pre : List UTm → List UTm)
    (hpre : ∀ {a b : List UTm}, UStepList env sig Γ a b → UStepList env sig Γ (pre a) (pre b))
    (rest : List UTm) :
    USteps env sig Γ (f (pre (x :: rest))) (f (pre (x' :: rest))) := by
  induction hx with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (hf (hpre (.head hs))) ih

private theorem uStepsOfParStepList {env : IndEnv} {sig : Sig} {Γ : List CtxEntry}
    (f : List UTm → UTm)
    (hf : ∀ {a b : List UTm}, UStepList env sig Γ a b → UStep env sig Γ (f a) (f b))
    (stepOne : ∀ {x x' : UTm}, UParStep env sig Γ x x' → USteps env sig Γ x x') :
    ∀ {xs ys : List UTm}, UParStepList env sig Γ xs ys → USteps env sig Γ (f xs) (f ys)
  | _, _, .nil _ => .refl _
  | x :: xs, y :: ys, .cons hx hxs => by
    have h1 : USteps env sig Γ (f (x :: xs)) (f (y :: xs)) :=
      uStepListMapStep f hf (stepOne hx) id (fun h => h) xs
    have h2 : USteps env sig Γ (f (y :: xs)) (f (y :: ys)) :=
      uStepsOfParStepList (fun ts => f (y :: ts)) (fun h => hf (.tail h)) stepOne hxs
    exact uStepsTrans h1 h2

mutual
  theorem uStepsOfParStep {env : IndEnv} {sig : Sig} :
      ∀ {Γ : List CtxEntry} {t t' : UTm}, UParStep env sig Γ t t' → USteps env sig Γ t t'
    | _, _, _, .var _ _ => .refl _
    | Γ, _, _, .deltaLocal _ k v _ hk hv => .step (.deltaLocal Γ k v hk) (uStepsOfParStep hv)
    | _, _, _, .sort _ _ => .refl _
    | _, _, _, .const _ _ _ => .refl _
    | _, _, _, .deltaConst Γ id ls d hd hlen => uStepsOne (.deltaConst Γ id ls d hd hlen)
    | _, _, _, .ind _ _ _ => .refl _
    | _, _, _, .pi ha hb => uStepsPi (uStepsOfParStep ha) (uStepsOfParStep hb)
    | _, _, _, .lam ha hb => uStepsLam (uStepsOfParStep ha) (uStepsOfParStep hb)
    | _, _, _, .app hf ha => uStepsApp (uStepsOfParStep hf) (uStepsOfParStep ha)
    | _, _, _, .letBind ht hv hb => uStepsLet (uStepsOfParStep ht) (uStepsOfParStep hv) (uStepsOfParStep hb)
    | _, _, _, .fix ht hb => uStepsFix (uStepsOfParStep ht) (uStepsOfParStep hb)
    | _, _, _, .ctor tag ci ls hargs =>
      uStepsOfParStepListMut hargs (UTm.ctor tag ci ls) (fun h => .ctorArgs h)
    | Γ, _, _, .recTm tag ml ls hm hmins hmaj =>
      uStepsTrans
        (by
          have h1 : ∀ {x y : UTm}, USteps env sig Γ x y →
              ∀ ms mj, USteps env sig Γ (.recTm tag ml ls x ms mj) (.recTm tag ml ls y ms mj) := by
            intro x y h; induction h with
            | refl _ => intro ms mj; exact .refl _
            | step hs _ ih => intro ms mj; exact .step (.recMotive hs) (ih ms mj)
          exact h1 (uStepsOfParStep hm) _ _)
        (uStepsTrans
          (uStepsOfParStepListMut hmins (fun ms => .recTm tag ml ls _ ms _) (fun h => .recMinors h))
          (by
            have h3 : ∀ {x y : UTm}, USteps env sig Γ x y →
                ∀ m' ms', USteps env sig Γ (.recTm tag ml ls m' ms' x) (.recTm tag ml ls m' ms' y) := by
              intro x y h; induction h with
              | refl _ => intro m' ms'; exact .refl _
              | step hs _ ih => intro m' ms'; exact .step (.recMajor hs) (ih m' ms')
            exact h3 (uStepsOfParStep hmaj) _ _))
    | Γ, _, _, .beta hb ha =>
      uStepsTrans (uStepsApp (uStepsLam (.refl _) (uStepsOfParStep hb)) (uStepsOfParStep ha))
        (uStepsOne (.beta Γ _ _ _))
    | Γ, _, _, .zeta hv hb =>
      uStepsTrans (uStepsLet (.refl _) (uStepsOfParStep hv) (uStepsOfParStep hb))
        (uStepsOne (.zeta Γ _ _ _))
    | Γ, _, _, .iota tag ci ml lvls clvls spec hspec hlen hci hm hmins hargs =>
      have h1 := uStepsTrans
        (by
          have ha : ∀ {x y : UTm}, USteps env sig Γ x y →
              ∀ ms mj, USteps env sig Γ (.recTm tag ml lvls x ms mj) (.recTm tag ml lvls y ms mj) := by
            intro x y h; induction h with
            | refl _ => intro ms mj; exact .refl _
            | step hs _ ih => intro ms mj; exact .step (.recMotive hs) (ih ms mj)
          exact ha (uStepsOfParStep hm) _ _)
        (uStepsTrans
          (uStepsOfParStepListMut hmins (fun ms => .recTm tag ml lvls _ ms _) (fun h => .recMinors h))
          (by
            have hc : ∀ {x y : UTm}, USteps env sig Γ x y →
                ∀ m' ms', USteps env sig Γ (.recTm tag ml lvls m' ms' x) (.recTm tag ml lvls m' ms' y) := by
              intro x y h; induction h with
              | refl _ => intro m' ms'; exact .refl _
              | step hs _ ih => intro m' ms'; exact .step (.recMajor hs) (ih m' ms')
            exact hc (uStepsOfParStepListMut hargs (UTm.ctor tag ci clvls) (fun h => .ctorArgs h)) _ _))
      have hlen' : _ = spec.fields.length := (uParStepListLen hargs).symm.trans hlen
      have hci' : ci < _ := by rw [← uParStepListLen hmins]; exact hci
      uStepsTrans h1 (uStepsOne (.iota Γ tag ci ml lvls clvls _ _ _ spec hspec hlen' hci'))

  private theorem uStepsOfParStepListMut {env : IndEnv} {sig : Sig} :
      ∀ {Γ : List CtxEntry} {xs ys : List UTm}, UParStepList env sig Γ xs ys →
        ∀ (f : List UTm → UTm),
          (∀ {a b : List UTm}, UStepList env sig Γ a b → UStep env sig Γ (f a) (f b)) →
          USteps env sig Γ (f xs) (f ys)
    | _, _, _, .nil _, _, _ => .refl _
    | _, _, _, .cons hx hxs, f, hf =>
      uStepsTrans
        (uStepListMapStep f hf (uStepsOfParStep hx) id (fun h => h) _)
        (uStepsOfParStepListMut hxs (fun ts => f (_ :: ts)) (fun h => hf (.tail h)))
end

theorem uStepsOfParSteps {env : IndEnv} {sig : Sig} {Γ : List CtxEntry} {a b : UTm}
    (h : UParSteps env sig Γ a b) : USteps env sig Γ a b := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact uStepsTrans (uStepsOfParStep hs) ih

/-! ### Clean Mutual `UParStep` Shift, Substitution, Universe Instantiation -/

mutual
  private theorem uParStepShiftAux {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env) :
      ∀ {Γ : List CtxEntry} {t t' : UTm}, UParStep env sig Γ t t' →
        ∀ (P Q : List CtxEntry) (e : CtxEntry), Γ = P ++ Q →
          UParStep env sig (shiftCtx 1 P ++ e :: Q) (shift 1 P.length t) (shift 1 P.length t')
    | _, _, _, .var _ k, _, _, _, _ => by
      rw [shiftVarEq]; exact .var _ _
    | _, _, _, .deltaLocal _ k v _ hk hv, P, Q, e, hΓ => by
      rw [hΓ] at hk
      have hl := lookupValShiftInsert P Q e k
      rw [hk] at hl
      rw [shiftVarEq]
      exact .deltaLocal _ _ _ _ hl (uParStepShiftAux hc he hv P Q e hΓ)
    | _, _, _, .sort _ l, _, _, _, _ => .sort _ l
    | _, _, _, .const _ id ls, _, _, _, _ => .const _ id ls
    | _, _, _, .deltaConst _ id ls d hd hlen, P, _, _, _ => by
      have hcl : isClosedAt P.length (instUnivTm (levelAt ls) d) = true :=
        isClosedAtMono (Nat.zero_le _) _ (instUnivClosed (levelAt ls) 0 d (hc id d hd))
      rw [shiftClosedEq 1 P.length _ hcl]
      exact .deltaConst _ id ls d hd hlen
    | _, _, _, .ind _ tag ls, _, _, _, _ => .ind _ tag ls
    | _, _, _, .pi ha hb, P, Q, e, hΓ =>
      .pi (uParStepShiftAux hc he ha P Q e hΓ)
          (uParStepShiftAux hc he hb (.bind _ :: P) Q e (congrArg (List.cons _) hΓ))
    | _, _, _, .lam ha hb, P, Q, e, hΓ =>
      .lam (uParStepShiftAux hc he ha P Q e hΓ)
           (uParStepShiftAux hc he hb (.bind _ :: P) Q e (congrArg (List.cons _) hΓ))
    | _, _, _, .app hf ha, P, Q, e, hΓ =>
      .app (uParStepShiftAux hc he hf P Q e hΓ) (uParStepShiftAux hc he ha P Q e hΓ)
    | _, _, _, .letBind ht hv hb, P, Q, e, hΓ =>
      .letBind (uParStepShiftAux hc he ht P Q e hΓ)
               (uParStepShiftAux hc he hv P Q e hΓ)
               (uParStepShiftAux hc he hb (.defn _ _ :: P) Q e (congrArg (List.cons _) hΓ))
    | _, _, _, .fix ht hb, P, Q, e, hΓ =>
      .fix (uParStepShiftAux hc he ht P Q e hΓ)
           (uParStepShiftAux hc he hb (.bind _ :: P) Q e (congrArg (List.cons _) hΓ))
    | _, _, _, .ctor tag ci ls hargs, P, Q, e, hΓ =>
      .ctor tag ci ls (uParStepListShiftAux hc he hargs P Q e hΓ)
    | _, _, _, .recTm tag ml ls hm hmins hmaj, P, Q, e, hΓ =>
      .recTm tag ml ls (uParStepShiftAux hc he hm P Q e hΓ)
        (uParStepListShiftAux hc he hmins P Q e hΓ) (uParStepShiftAux hc he hmaj P Q e hΓ)
    | _, _, _, .beta hb ha, P, Q, e, hΓ => by
      rw [shiftSubstGe 1 P.length 0 (Nat.zero_le _) _ _]
      exact .beta (uParStepShiftAux hc he hb (.bind _ :: P) Q e (congrArg (List.cons _) hΓ))
                  (uParStepShiftAux hc he ha P Q e hΓ)
    | _, _, _, .zeta hv hb, P, Q, e, hΓ => by
      rw [shiftSubstGe 1 P.length 0 (Nat.zero_le _) _ _]
      exact .zeta (uParStepShiftAux hc he hv P Q e hΓ)
                  (uParStepShiftAux hc he hb (.defn _ _ :: P) Q e (congrArg (List.cons _) hΓ))
    | _, _, _, .iota tag ci ml lvls clvls spec hspec hlen hci hm hmins hargs, P, Q, e, hΓ => by
      have hcl : allFieldsClosed spec.fields = true := by
        unfold lookupCtorSpec at hspec
        cases hen : env tag with
        | none => rw [hen] at hspec; cases hspec
        | some entry => rw [hen] at hspec; exact (he tag entry hen spec ⟨ci, hspec⟩).1
      rw [shiftIotaRhsClosed 1 P.length tag ci ml lvls _ _ _ spec.fields hcl]
      exact .iota tag ci ml lvls clvls spec hspec
        (by rw [shiftListLen]; exact hlen) (by rw [shiftListLen]; exact hci)
        (uParStepShiftAux hc he hm P Q e hΓ)
        (uParStepListShiftAux hc he hmins P Q e hΓ)
        (uParStepListShiftAux hc he hargs P Q e hΓ)

  private theorem uParStepListShiftAux {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env) :
      ∀ {Γ : List CtxEntry} {xs ys : List UTm}, UParStepList env sig Γ xs ys →
        ∀ (P Q : List CtxEntry) (e : CtxEntry), Γ = P ++ Q →
          UParStepList env sig (shiftCtx 1 P ++ e :: Q) (shiftList 1 P.length xs) (shiftList 1 P.length ys)
    | _, _, _, .nil _, _, _, _, _ => .nil _
    | _, _, _, .cons hx hxs, P, Q, e, hΓ =>
      .cons (uParStepShiftAux hc he hx P Q e hΓ) (uParStepListShiftAux hc he hxs P Q e hΓ)
end

theorem uParStepShiftInsert {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env)
    (Γ₁ Γ₂ : List CtxEntry) (e : CtxEntry) {t t' : UTm}
    (h : UParStep env sig (Γ₁ ++ Γ₂) t t') :
    UParStep env sig (shiftCtx 1 Γ₁ ++ e :: Γ₂) (shift 1 Γ₁.length t) (shift 1 Γ₁.length t') :=
  uParStepShiftAux hc he h Γ₁ Γ₂ e rfl

theorem uParStepShiftHead {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env)
    (Γ : List CtxEntry) (e : CtxEntry) {t t' : UTm}
    (h : UParStep env sig Γ t t') :
    UParStep env sig (e :: Γ) (shift 1 0 t) (shift 1 0 t') :=
  uParStepShiftAux hc he h [] Γ e rfl

private theorem uParStepShiftMany {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env) :
    ∀ (P : List CtxEntry) {Γ : List CtxEntry} {t t' : UTm},
      UParStep env sig Γ t t' →
      UParStep env sig (P ++ Γ) (shift P.length 0 t) (shift P.length 0 t')
  | [], _, _, _, h => by
    change UParStep env sig _ (shift 0 0 _) (shift 0 0 _)
    rw [shiftZero 0 _, shiftZero 0 _]; exact h
  | e :: P, _, _, _, h => by
    have ih := uParStepShiftMany hc he P h
    have hs := uParStepShiftHead hc he (P ++ _) e ih
    rw [shiftAdd P.length 1 0 _, shiftAdd P.length 1 0 _] at hs
    exact hs

/-- Context entry predicate matching substitution of `s` for variable `Γ₁.length`. -/
def EntrySubstMatch (e : CtxEntry) (s : UTm) : Prop :=
  match e with
  | .bind _ => True
  | .defn _ v => v = s

mutual
  private theorem uParStepSubstAux {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env) :
      ∀ {Γ : List CtxEntry} {t t' : UTm}, UParStep env sig Γ t t' →
        ∀ (P Q : List CtxEntry) (e : CtxEntry) {s s' : UTm},
          Γ = P ++ e :: Q → EntrySubstMatch e s → UParStep env sig Q s s' →
          UParStep env sig (substCtx s P ++ Q)
            (substAt P.length (shift P.length 0 s) t)
            (substAt P.length (shift P.length 0 s') t')
    | _, _, _, .var _ k, P, Q, e, s, s', hΓ, _, hs => by
      show UParStep env sig (substCtx s P ++ Q)
        (match natCmp k P.length with | .lt => UTm.var k | .eq => shift P.length 0 s | .gt => UTm.var (k - 1))
        (match natCmp k P.length with | .lt => UTm.var k | .eq => shift P.length 0 s' | .gt => UTm.var (k - 1))
      cases natCmp k P.length
      · exact .var _ k
      · have hsm := uParStepShiftMany hc he (substCtx s P) hs
        rw [substCtxLen s P] at hsm; exact hsm
      · exact .var _ (k - 1)
    | _, _, _, .deltaLocal _ k v _ hk hv, P, Q, e, s, s', hΓ, hmatch, hs => by
      rw [hΓ] at hk
      show UParStep env sig (substCtx s P ++ Q)
        (match natCmp k P.length with | .lt => UTm.var k | .eq => shift P.length 0 s | .gt => UTm.var (k - 1))
        (substAt P.length (shift P.length 0 s') _)
      cases hcmp : natCmp k P.length
      · have hlt : k < P.length := natCmpLtSpec hcmp
        have hl := lookupValSubstLt P Q e s k hlt
        rw [hk] at hl
        exact .deltaLocal _ k _ _ hl (uParStepSubstAux hc he hv P Q e hΓ hmatch hs)
      · have heq : k = P.length := natCmpEqSpec hcmp
        rw [heq] at hk
        cases e with
        | bind _ =>
          rw [lookupValSubstEqBind P Q _] at hk; cases hk
        | defn A val =>
          change val = s at hmatch; subst hmatch
          rw [lookupValSubstEqDefn P Q A val] at hk
          have hveq : shift (P.length + 1) 0 val = v := Option.some.inj hk
          have ih := uParStepSubstAux hc he hv P Q (.defn A val) hΓ rfl hs
          rw [← hveq, shiftSubstCancelShiftN P.length val val] at ih
          exact ih
      · have hgt : P.length < k := natCmpGtSpec hcmp
        have hl := lookupValSubstGt P Q e s k hgt
        rw [hk] at hl
        exact .deltaLocal _ (k - 1) _ _ hl (uParStepSubstAux hc he hv P Q e hΓ hmatch hs)
    | _, _, _, .sort _ l, _, _, _, _, _, _, _, _ => .sort _ l
    | _, _, _, .const _ id ls, _, _, _, _, _, _, _, _ => .const _ id ls
    | _, _, _, .deltaConst _ id ls d hd hlen, P, _, _, _, _, _, _, _ => by
      have hcl : isClosedAt P.length (instUnivTm (levelAt ls) d) = true :=
        isClosedAtMono (Nat.zero_le _) _ (instUnivClosed (levelAt ls) 0 d (hc id d hd))
      rw [substClosedEq _ P.length _ hcl]
      exact .deltaConst _ id ls d hd hlen
    | _, _, _, .ind _ tag ls, _, _, _, _, _, _, _, _ => .ind _ tag ls
    | _, _, _, .pi ha hb, P, Q, e, s, s', hΓ, hmatch, hs => by
      have ihb := uParStepSubstAux hc he hb (.bind _ :: P) Q e (congrArg (List.cons _) hΓ) hmatch hs
      change UParStep env sig _ (substAt (P.length + 1) (shift (P.length + 1) 0 s) _)
        (substAt (P.length + 1) (shift (P.length + 1) 0 s') _) at ihb
      rw [← shiftAdd P.length 1 0 s, ← shiftAdd P.length 1 0 s'] at ihb
      exact .pi (uParStepSubstAux hc he ha P Q e hΓ hmatch hs) ihb
    | _, _, _, .lam ha hb, P, Q, e, s, s', hΓ, hmatch, hs => by
      have ihb := uParStepSubstAux hc he hb (.bind _ :: P) Q e (congrArg (List.cons _) hΓ) hmatch hs
      change UParStep env sig _ (substAt (P.length + 1) (shift (P.length + 1) 0 s) _)
        (substAt (P.length + 1) (shift (P.length + 1) 0 s') _) at ihb
      rw [← shiftAdd P.length 1 0 s, ← shiftAdd P.length 1 0 s'] at ihb
      exact .lam (uParStepSubstAux hc he ha P Q e hΓ hmatch hs) ihb
    | _, _, _, .app hf ha, P, Q, e, s, s', hΓ, hmatch, hs =>
      .app (uParStepSubstAux hc he hf P Q e hΓ hmatch hs)
           (uParStepSubstAux hc he ha P Q e hΓ hmatch hs)
    | _, _, _, .letBind ht hv hb, P, Q, e, s, s', hΓ, hmatch, hs => by
      have ihb := uParStepSubstAux hc he hb (.defn _ _ :: P) Q e (congrArg (List.cons _) hΓ) hmatch hs
      change UParStep env sig _ (substAt (P.length + 1) (shift (P.length + 1) 0 s) _)
        (substAt (P.length + 1) (shift (P.length + 1) 0 s') _) at ihb
      rw [← shiftAdd P.length 1 0 s, ← shiftAdd P.length 1 0 s'] at ihb
      exact .letBind (uParStepSubstAux hc he ht P Q e hΓ hmatch hs)
                     (uParStepSubstAux hc he hv P Q e hΓ hmatch hs) ihb
    | _, _, _, .fix ht hb, P, Q, e, s, s', hΓ, hmatch, hs => by
      have ihb := uParStepSubstAux hc he hb (.bind _ :: P) Q e (congrArg (List.cons _) hΓ) hmatch hs
      change UParStep env sig _ (substAt (P.length + 1) (shift (P.length + 1) 0 s) _)
        (substAt (P.length + 1) (shift (P.length + 1) 0 s') _) at ihb
      rw [← shiftAdd P.length 1 0 s, ← shiftAdd P.length 1 0 s'] at ihb
      exact .fix (uParStepSubstAux hc he ht P Q e hΓ hmatch hs) ihb
    | _, _, _, .ctor tag ci ls hargs, P, Q, e, s, s', hΓ, hmatch, hs =>
      .ctor tag ci ls (uParStepListSubstAux hc he hargs P Q e hΓ hmatch hs)
    | _, _, _, .recTm tag ml ls hm hmins hmaj, P, Q, e, s, s', hΓ, hmatch, hs =>
      .recTm tag ml ls (uParStepSubstAux hc he hm P Q e hΓ hmatch hs)
        (uParStepListSubstAux hc he hmins P Q e hΓ hmatch hs)
        (uParStepSubstAux hc he hmaj P Q e hΓ hmatch hs)
    | _, _, _, .beta hb ha, P, Q, e, s, s', hΓ, hmatch, hs => by
      have ihb := uParStepSubstAux hc he hb (.bind _ :: P) Q e (congrArg (List.cons _) hΓ) hmatch hs
      have iha := uParStepSubstAux hc he ha P Q e hΓ hmatch hs
      change UParStep env sig _ (substAt (P.length + 1) (shift (P.length + 1) 0 s) _)
        (substAt (P.length + 1) (shift (P.length + 1) 0 s') _) at ihb
      rw [← shiftAdd P.length 1 0 s, ← shiftAdd P.length 1 0 s'] at ihb
      rw [substCommZero P.length (shift P.length 0 s') _ _]
      exact .beta ihb iha
    | _, _, _, .zeta hv hb, P, Q, e, s, s', hΓ, hmatch, hs => by
      have ihv := uParStepSubstAux hc he hv P Q e hΓ hmatch hs
      have ihb := uParStepSubstAux hc he hb (.defn _ _ :: P) Q e (congrArg (List.cons _) hΓ) hmatch hs
      change UParStep env sig _ (substAt (P.length + 1) (shift (P.length + 1) 0 s) _)
        (substAt (P.length + 1) (shift (P.length + 1) 0 s') _) at ihb
      rw [← shiftAdd P.length 1 0 s, ← shiftAdd P.length 1 0 s'] at ihb
      rw [substCommZero P.length (shift P.length 0 s') _ _]
      exact .zeta ihv ihb
    | _, _, _, .iota tag ci ml lvls clvls spec hspec hlen hci hm hmins hargs, P, Q, e, s, s', hΓ, hmatch, hs => by
      have hcl : allFieldsClosed spec.fields = true := by
        unfold lookupCtorSpec at hspec
        cases hen : env tag with
        | none => rw [hen] at hspec; cases hspec
        | some entry => rw [hen] at hspec; exact (he tag entry hen spec ⟨ci, hspec⟩).1
      rw [substIotaRhsClosed P.length (shift P.length 0 s') tag ci ml lvls _ _ _ spec.fields hcl]
      exact .iota tag ci ml lvls clvls spec hspec
        (by rw [substAtListLen]; exact hlen) (by rw [substAtListLen]; exact hci)
        (uParStepSubstAux hc he hm P Q e hΓ hmatch hs)
        (uParStepListSubstAux hc he hmins P Q e hΓ hmatch hs)
        (uParStepListSubstAux hc he hargs P Q e hΓ hmatch hs)

  private theorem uParStepListSubstAux {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env) :
      ∀ {Γ : List CtxEntry} {xs ys : List UTm}, UParStepList env sig Γ xs ys →
        ∀ (P Q : List CtxEntry) (e : CtxEntry) {s s' : UTm},
          Γ = P ++ e :: Q → EntrySubstMatch e s → UParStep env sig Q s s' →
          UParStepList env sig (substCtx s P ++ Q)
            (substAtList P.length (shift P.length 0 s) xs)
            (substAtList P.length (shift P.length 0 s') ys)
    | _, _, _, .nil _, _, _, _, _, _, _, _, _ => .nil _
    | _, _, _, .cons hx hxs, P, Q, e, s, s', hΓ, hmatch, hs =>
      .cons (uParStepSubstAux hc he hx P Q e hΓ hmatch hs)
            (uParStepListSubstAux hc he hxs P Q e hΓ hmatch hs)
end

theorem uParStepSubstTopBind {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env)
    {Γ : List CtxEntry} {dom b b' s s' : UTm}
    (hb : UParStep env sig (.bind dom :: Γ) b b') (hs : UParStep env sig Γ s s') :
    UParStep env sig Γ (substAt 0 s b) (substAt 0 s' b') := by
  have h : UParStep env sig Γ (substAt 0 (shift 0 0 s) b) (substAt 0 (shift 0 0 s') b') :=
    uParStepSubstAux hc he hb [] Γ (.bind dom) rfl trivial hs
  rw [shiftZero 0 s, shiftZero 0 s'] at h
  exact h

theorem uParStepSubstTopDefn {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env)
    {Γ : List CtxEntry} {ty b b' s s' : UTm}
    (hb : UParStep env sig (.defn ty s :: Γ) b b') (hs : UParStep env sig Γ s s') :
    UParStep env sig Γ (substAt 0 s b) (substAt 0 s' b') := by
  have h : UParStep env sig Γ (substAt 0 (shift 0 0 s) b) (substAt 0 (shift 0 0 s') b') :=
    uParStepSubstAux hc he hb [] Γ (.defn ty s) rfl rfl hs
  rw [shiftZero 0 s, shiftZero 0 s'] at h
  exact h

mutual
  theorem uParStepInstUniv {env : IndEnv} {sig : Sig} (sub : Nat → XingLevel) :
      ∀ {Γ : List CtxEntry} {t t' : UTm}, UParStep env sig Γ t t' →
        UParStep env sig (instUnivCtx sub Γ) (instUnivTm sub t) (instUnivTm sub t')
    | _, _, _, .var _ k => .var _ k
    | _, _, _, .deltaLocal Γ k v _ hk hv => by
      have hl := lookupValInstUniv sub Γ k
      rw [hk] at hl
      exact .deltaLocal _ k _ _ hl (uParStepInstUniv sub hv)
    | _, _, _, .sort _ l => .sort _ (instLevel sub l)
    | _, _, _, .const _ id ls => .const _ id (ls.map (instLevel sub))
    | _, _, _, .deltaConst _ id ls d hd hlen => by
      rw [instUnivCompLevelAt]
      exact .deltaConst _ id (ls.map (instLevel sub)) d hd (by rw [listMapLen]; exact hlen)
    | _, _, _, .ind _ tag ls => .ind _ tag (ls.map (instLevel sub))
    | _, _, _, .pi ha hb => .pi (uParStepInstUniv sub ha) (uParStepInstUniv sub hb)
    | _, _, _, .lam ha hb => .lam (uParStepInstUniv sub ha) (uParStepInstUniv sub hb)
    | _, _, _, .app hf ha => .app (uParStepInstUniv sub hf) (uParStepInstUniv sub ha)
    | _, _, _, .letBind ht hv hb =>
      .letBind (uParStepInstUniv sub ht) (uParStepInstUniv sub hv) (uParStepInstUniv sub hb)
    | _, _, _, .fix ht hb => .fix (uParStepInstUniv sub ht) (uParStepInstUniv sub hb)
    | _, _, _, .ctor tag ci ls hargs =>
      .ctor tag ci (ls.map (instLevel sub)) (uParStepListInstUniv sub hargs)
    | _, _, _, .recTm tag ml ls hm hmins hmaj =>
      .recTm tag (instLevel sub ml) (ls.map (instLevel sub))
        (uParStepInstUniv sub hm) (uParStepListInstUniv sub hmins) (uParStepInstUniv sub hmaj)
    | _, _, _, .beta hb ha => by
      rw [instUnivSubst sub 0 _ _]
      exact .beta (uParStepInstUniv sub hb) (uParStepInstUniv sub ha)
    | _, _, _, .zeta hv hb => by
      rw [instUnivSubst sub 0 _ _]
      exact .zeta (uParStepInstUniv sub hv) (uParStepInstUniv sub hb)
    | _, _, _, .iota tag ci ml lvls clvls spec hspec hlen hci hm hmins hargs => by
      rw [instUnivIotaRhs]
      exact .iota tag ci (instLevel sub ml) (lvls.map (instLevel sub)) (clvls.map (instLevel sub))
        spec hspec (by rw [instUnivListLen]; exact hlen) (by rw [instUnivListLen]; exact hci)
        (uParStepInstUniv sub hm) (uParStepListInstUniv sub hmins) (uParStepListInstUniv sub hargs)

  theorem uParStepListInstUniv {env : IndEnv} {sig : Sig} (sub : Nat → XingLevel) :
      ∀ {Γ : List CtxEntry} {xs ys : List UTm}, UParStepList env sig Γ xs ys →
        UParStepList env sig (instUnivCtx sub Γ) (instUnivList sub xs) (instUnivList sub ys)
    | _, _, _, .nil _ => .nil _
    | _, _, _, .cons hx hxs => .cons (uParStepInstUniv sub hx) (uParStepListInstUniv sub hxs)
end

/-! ### Takahashi Complete Development `devCtx` for Local-`let` Transparency -/

def liftVar (f : Nat → UTm) : Nat → UTm
  | 0 => .var 0
  | k + 1 => shift 1 0 (f k)

def defnVar (v : UTm) (f : Nat → UTm) : Nat → UTm
  | 0 => shift 1 0 v
  | k + 1 => shift 1 0 (f k)

mutual
  /-- Complete development of a term parameterized by a variable-development map `f`. -/
  def devWith (env : IndEnv) (sig : Sig) (f : Nat → UTm) : UTm → UTm
    | .var k => f k
    | .sort l => .sort l
    | .const id ls =>
      match sig.defOf id with
      | some d =>
        match natEqBool ls.length (sig.arity id) with
        | true => instUnivTm (levelAt ls) d
        | false => .const id ls
      | none => .const id ls
    | .ind tag ls => .ind tag ls
    | .pi a b => .pi (devWith env sig f a) (devWith env sig (liftVar f) b)
    | .lam a b => .lam (devWith env sig f a) (devWith env sig (liftVar f) b)
    | .app (.lam _ b) a =>
      substAt 0 (devWith env sig f a) (devWith env sig (liftVar f) b)
    | .app fn arg => .app (devWith env sig f fn) (devWith env sig f arg)
    | .letBind _ v b =>
      let dv := devWith env sig f v
      substAt 0 dv (devWith env sig (defnVar dv f) b)
    | .fix t b => .fix (devWith env sig f t) (devWith env sig (liftVar f) b)
    | .ctor tag ci ls args => .ctor tag ci ls (devWithList env sig f args)
    | .recTm tag ml ls m mins (.ctor tag' ci clvls args) =>
      let dm := devWith env sig f m
      let dmins := devWithList env sig f mins
      let dargs := devWithList env sig f args
      match natEqBool tag tag' with
      | true =>
        match lookupCtorSpec env tag ci with
        | some spec =>
          match natEqBool args.length spec.fields.length && natBlt ci mins.length with
          | true => iotaRhs tag ci ml ls dm dmins dargs spec.fields
          | false => .recTm tag ml ls dm dmins (.ctor tag' ci clvls dargs)
        | none => .recTm tag ml ls dm dmins (.ctor tag' ci clvls dargs)
      | false => .recTm tag ml ls dm dmins (.ctor tag' ci clvls dargs)
    | .recTm tag ml ls m mins maj =>
      .recTm tag ml ls (devWith env sig f m) (devWithList env sig f mins) (devWith env sig f maj)

  def devWithList (env : IndEnv) (sig : Sig) (f : Nat → UTm) : List UTm → List UTm
    | [] => []
    | t :: ts => devWith env sig f t :: devWithList env sig f ts
end

/-- Variable-development table derived structurally from local-`let` context `Γ`. -/
def devVar (env : IndEnv) (sig : Sig) : List CtxEntry → Nat → UTm
  | [], k => .var k
  | .bind _ :: Γ, k => liftVar (devVar env sig Γ) k
  | .defn _ v :: Γ, k =>
    let f := devVar env sig Γ
    defnVar (devWith env sig f v) f k

/-- Context-aware Takahashi complete development `t*` covering `β + ζ + ι + δ_local + δ_const`. -/
def devCtx (env : IndEnv) (sig : Sig) (Γ : List CtxEntry) (t : UTm) : UTm :=
  devWith env sig (devVar env sig Γ) t

def devCtxList (env : IndEnv) (sig : Sig) (Γ : List CtxEntry) (xs : List UTm) : List UTm :=
  devWithList env sig (devVar env sig Γ) xs

private theorem devCtxVarNone (env : IndEnv) (sig : Sig) :
    ∀ (Γ : List CtxEntry) (k : Nat), lookupVal Γ k = none → devVar env sig Γ k = .var k
  | [], _, _ => rfl
  | .bind _ :: _, 0, _ => rfl
  | .defn _ _ :: _, 0, h => by cases h
  | .bind _ :: Γ, k + 1, h => by
    cases hl : lookupVal Γ k with
    | some v => change (lookupVal Γ k).map (shift 1 0) = none at h; rw [hl] at h; cases h
    | none =>
      change shift 1 0 (devVar env sig Γ k) = .var (k + 1)
      rw [devCtxVarNone env sig Γ k hl]; rfl
  | .defn _ _ :: Γ, k + 1, h => by
    cases hl : lookupVal Γ k with
    | some v => change (lookupVal Γ k).map (shift 1 0) = none at h; rw [hl] at h; cases h
    | none =>
      change shift 1 0 (devVar env sig Γ k) = .var (k + 1)
      rw [devCtxVarNone env sig Γ k hl]; rfl

private theorem liftVarCongr {f₁ f₂ : Nat → UTm} (h : ∀ k, f₁ k = f₂ k) :
    ∀ k, liftVar f₁ k = liftVar f₂ k
  | 0 => rfl
  | k + 1 => congrArg (shift 1 0) (h k)

private theorem defnVarCongr {v₁ v₂ : UTm} {f₁ f₂ : Nat → UTm} (hv : v₁ = v₂) (hf : ∀ k, f₁ k = f₂ k) :
    ∀ k, defnVar v₁ f₁ k = defnVar v₂ f₂ k
  | 0 => congrArg (shift 1 0) hv
  | k + 1 => congrArg (shift 1 0) (hf k)

mutual
  private theorem devWithCongr (env : IndEnv) (sig : Sig) {f₁ f₂ : Nat → UTm} (h : ∀ k, f₁ k = f₂ k) :
      ∀ t : UTm, devWith env sig f₁ t = devWith env sig f₂ t
    | .var k => h k
    | .sort _ => rfl
    | .const _ _ => rfl
    | .ind _ _ => rfl
    | .pi a b => congr2 UTm.pi (devWithCongr env sig h a) (devWithCongr env sig (liftVarCongr h) b)
    | .lam a b => congr2 UTm.lam (devWithCongr env sig h a) (devWithCongr env sig (liftVarCongr h) b)
    | .app (.lam _ b) a =>
      congr2 (substAt 0) (devWithCongr env sig h a) (devWithCongr env sig (liftVarCongr h) b)
    | .app (.var k) a => congr2 UTm.app (h k) (devWithCongr env sig h a)
    | .app (.sort _) a => congr2 UTm.app rfl (devWithCongr env sig h a)
    | .app (.const _ _) a => congr2 UTm.app rfl (devWithCongr env sig h a)
    | .app (.ind _ _) a => congr2 UTm.app rfl (devWithCongr env sig h a)
    | .app (.pi d c) a =>
      congr2 UTm.app (devWithCongr env sig h (.pi d c)) (devWithCongr env sig h a)
    | .app (.app f' a') a =>
      congr2 UTm.app (devWithCongr env sig h (.app f' a')) (devWithCongr env sig h a)
    | .app (.letBind t v b) a =>
      congr2 UTm.app (devWithCongr env sig h (.letBind t v b)) (devWithCongr env sig h a)
    | .app (.fix t b) a =>
      congr2 UTm.app (devWithCongr env sig h (.fix t b)) (devWithCongr env sig h a)
    | .app (.ctor tag ci ls args) a =>
      congr2 UTm.app (devWithCongr env sig h (.ctor tag ci ls args)) (devWithCongr env sig h a)
    | .app (.recTm tag ml ls m mins maj) a =>
      congr2 UTm.app (devWithCongr env sig h (.recTm tag ml ls m mins maj)) (devWithCongr env sig h a)
    | .letBind _ v b => by
      have hv := devWithCongr env sig h v
      show substAt 0 (devWith env sig f₁ v) (devWith env sig (defnVar (devWith env sig f₁ v) f₁) b) =
        substAt 0 (devWith env sig f₂ v) (devWith env sig (defnVar (devWith env sig f₂ v) f₂) b)
      exact congr2 (substAt 0) hv (devWithCongr env sig (defnVarCongr hv h) b)
    | .fix t b => congr2 UTm.fix (devWithCongr env sig h t) (devWithCongr env sig (liftVarCongr h) b)
    | .ctor tag ci ls args => congrArg (UTm.ctor tag ci ls) (devWithListCongr env sig h args)
    | .recTm tag ml ls m mins (.ctor tag' ci clvls args) => by
      have hm := devWithCongr env sig h m
      have hms := devWithListCongr env sig h mins
      have ha := devWithListCongr env sig h args
      change (match natEqBool tag tag' with
        | true => match lookupCtorSpec env tag ci with
          | some spec => match natEqBool args.length spec.fields.length && natBlt ci mins.length with
            | true => iotaRhs tag ci ml ls (devWith env sig f₁ m) (devWithList env sig f₁ mins) (devWithList env sig f₁ args) spec.fields
            | false => .recTm tag ml ls (devWith env sig f₁ m) (devWithList env sig f₁ mins) (.ctor tag' ci clvls (devWithList env sig f₁ args))
          | none => .recTm tag ml ls (devWith env sig f₁ m) (devWithList env sig f₁ mins) (.ctor tag' ci clvls (devWithList env sig f₁ args))
        | false => .recTm tag ml ls (devWith env sig f₁ m) (devWithList env sig f₁ mins) (.ctor tag' ci clvls (devWithList env sig f₁ args))) =
        (match natEqBool tag tag' with
        | true => match lookupCtorSpec env tag ci with
          | some spec => match natEqBool args.length spec.fields.length && natBlt ci mins.length with
            | true => iotaRhs tag ci ml ls (devWith env sig f₂ m) (devWithList env sig f₂ mins) (devWithList env sig f₂ args) spec.fields
            | false => .recTm tag ml ls (devWith env sig f₂ m) (devWithList env sig f₂ mins) (.ctor tag' ci clvls (devWithList env sig f₂ args))
          | none => .recTm tag ml ls (devWith env sig f₂ m) (devWithList env sig f₂ mins) (.ctor tag' ci clvls (devWithList env sig f₂ args))
        | false => .recTm tag ml ls (devWith env sig f₂ m) (devWithList env sig f₂ mins) (.ctor tag' ci clvls (devWithList env sig f₂ args)))
      cases natEqBool tag tag' with
      | false => dsimp only; exact congr3 (UTm.recTm tag ml ls) hm hms (congrArg (UTm.ctor tag' ci clvls) ha)
      | true =>
        dsimp only
        cases lookupCtorSpec env tag ci with
        | none => dsimp only; exact congr3 (UTm.recTm tag ml ls) hm hms (congrArg (UTm.ctor tag' ci clvls) ha)
        | some spec =>
          dsimp only
          cases hchk : natEqBool args.length spec.fields.length && natBlt ci mins.length with
          | false =>
            dsimp only
            exact congr3 (UTm.recTm tag ml ls) hm hms (congrArg (UTm.ctor tag' ci clvls) ha)
          | true =>
            dsimp only
            exact congr3 (fun dm dms da => iotaRhs tag ci ml ls dm dms da spec.fields) hm hms ha
    | .recTm tag ml ls m mins (.var k) =>
      congr3 (UTm.recTm tag ml ls) (devWithCongr env sig h m) (devWithListCongr env sig h mins) (h k)
    | .recTm tag ml ls m mins (.sort _) =>
      congr3 (UTm.recTm tag ml ls) (devWithCongr env sig h m) (devWithListCongr env sig h mins) rfl
    | .recTm tag ml ls m mins (.const _ _) =>
      congr3 (UTm.recTm tag ml ls) (devWithCongr env sig h m) (devWithListCongr env sig h mins) rfl
    | .recTm tag ml ls m mins (.ind _ _) =>
      congr3 (UTm.recTm tag ml ls) (devWithCongr env sig h m) (devWithListCongr env sig h mins) rfl
    | .recTm tag ml ls m mins (.pi d c) =>
      congr3 (UTm.recTm tag ml ls) (devWithCongr env sig h m) (devWithListCongr env sig h mins)
        (devWithCongr env sig h (.pi d c))
    | .recTm tag ml ls m mins (.lam d b) =>
      congr3 (UTm.recTm tag ml ls) (devWithCongr env sig h m) (devWithListCongr env sig h mins)
        (devWithCongr env sig h (.lam d b))
    | .recTm tag ml ls m mins (.app f' a') =>
      congr3 (UTm.recTm tag ml ls) (devWithCongr env sig h m) (devWithListCongr env sig h mins)
        (devWithCongr env sig h (.app f' a'))
    | .recTm tag ml ls m mins (.letBind t v b) =>
      congr3 (UTm.recTm tag ml ls) (devWithCongr env sig h m) (devWithListCongr env sig h mins)
        (devWithCongr env sig h (.letBind t v b))
    | .recTm tag ml ls m mins (.fix t b) =>
      congr3 (UTm.recTm tag ml ls) (devWithCongr env sig h m) (devWithListCongr env sig h mins)
        (devWithCongr env sig h (.fix t b))
    | .recTm tag ml ls m mins (.recTm t' ml' ls' m' ms' maj') =>
      congr3 (UTm.recTm tag ml ls) (devWithCongr env sig h m) (devWithListCongr env sig h mins)
        (devWithCongr env sig h (.recTm t' ml' ls' m' ms' maj'))

  private theorem devWithListCongr (env : IndEnv) (sig : Sig) {f₁ f₂ : Nat → UTm} (h : ∀ k, f₁ k = f₂ k) :
      ∀ xs : List UTm, devWithList env sig f₁ xs = devWithList env sig f₂ xs
    | [] => rfl
    | x :: xs => congr2 List.cons (devWithCongr env sig h x) (devWithListCongr env sig h xs)
end

mutual
  private theorem devWithShift (env : IndEnv) (sig : Sig) (hc : SigClosed sig) (he : EnvWf env) :
      ∀ (c : Nat) {f₁ f₂ : Nat → UTm},
        (∀ k, f₂ (shiftIdx c k) = shift 1 c (f₁ k)) →
        (∀ k, k < c → f₂ k = shift 1 c (f₁ k)) →
        ∀ t : UTm, devWith env sig f₂ (shift 1 c t) = shift 1 c (devWith env sig f₁ t)
    | c, f₁, f₂, hsh, _, .var k => by
      rw [shiftVarEq]; exact hsh k
    | _, _, _, _, _, .sort _ => rfl
    | c, _, _, _, _, .const id ls => by
      change (match sig.defOf id with
        | some d => match natEqBool ls.length (sig.arity id) with
          | true => instUnivTm (levelAt ls) d | false => .const id ls
        | none => .const id ls) =
        shift 1 c (match sig.defOf id with
        | some d => match natEqBool ls.length (sig.arity id) with
          | true => instUnivTm (levelAt ls) d | false => .const id ls
        | none => .const id ls)
      cases hd : sig.defOf id with
      | none => rfl
      | some d =>
        cases natEqBool ls.length (sig.arity id) with
        | false => rfl
        | true =>
          have hcl : isClosedAt c (instUnivTm (levelAt ls) d) = true :=
            isClosedAtMono (Nat.zero_le _) _ (instUnivClosed (levelAt ls) 0 d (hc id d hd))
          exact (shiftClosedEq 1 c _ hcl).symm
    | _, _, _, _, _, .ind _ _ => rfl
    | c, f₁, f₂, hsh, hlt, .pi a b => by
      have hsh' : ∀ k, liftVar f₂ (shiftIdx (c + 1) k) = shift 1 (c + 1) (liftVar f₁ k) := by
        intro k; cases k with
        | zero => rfl
        | succ k' =>
          rw [shiftIdxSucc]
          change shift 1 0 (f₂ (shiftIdx c k')) = shift 1 (c + 1) (shift 1 0 (f₁ k'))
          rw [hsh k']
          exact (shiftShift 1 1 0 c (Nat.zero_le c) (f₁ k')).symm
      have hlt' : ∀ k, k < c + 1 → liftVar f₂ k = shift 1 (c + 1) (liftVar f₁ k) := by
        intro k hk; cases k with
        | zero => rfl
        | succ k' =>
          change shift 1 0 (f₂ k') = shift 1 (c + 1) (shift 1 0 (f₁ k'))
          rw [hlt k' (Nat.lt_of_succ_lt_succ hk)]
          exact (shiftShift 1 1 0 c (Nat.zero_le c) (f₁ k')).symm
      exact congr2 UTm.pi (devWithShift env sig hc he c hsh hlt a)
        (devWithShift env sig hc he (c + 1) hsh' hlt' b)
    | c, f₁, f₂, hsh, hlt, .lam a b => by
      have hsh' : ∀ k, liftVar f₂ (shiftIdx (c + 1) k) = shift 1 (c + 1) (liftVar f₁ k) := by
        intro k; cases k with
        | zero => rfl
        | succ k' =>
          rw [shiftIdxSucc]
          change shift 1 0 (f₂ (shiftIdx c k')) = shift 1 (c + 1) (shift 1 0 (f₁ k'))
          rw [hsh k']
          exact (shiftShift 1 1 0 c (Nat.zero_le c) (f₁ k')).symm
      have hlt' : ∀ k, k < c + 1 → liftVar f₂ k = shift 1 (c + 1) (liftVar f₁ k) := by
        intro k hk; cases k with
        | zero => rfl
        | succ k' =>
          change shift 1 0 (f₂ k') = shift 1 (c + 1) (shift 1 0 (f₁ k'))
          rw [hlt k' (Nat.lt_of_succ_lt_succ hk)]
          exact (shiftShift 1 1 0 c (Nat.zero_le c) (f₁ k')).symm
      exact congr2 UTm.lam (devWithShift env sig hc he c hsh hlt a)
        (devWithShift env sig hc he (c + 1) hsh' hlt' b)
    | c, f₁, f₂, hsh, hlt, .app (.lam _ b) a => by
      have hsh' : ∀ k, liftVar f₂ (shiftIdx (c + 1) k) = shift 1 (c + 1) (liftVar f₁ k) := by
        intro k; cases k with
        | zero => rfl
        | succ k' =>
          rw [shiftIdxSucc]
          change shift 1 0 (f₂ (shiftIdx c k')) = shift 1 (c + 1) (shift 1 0 (f₁ k'))
          rw [hsh k']
          exact (shiftShift 1 1 0 c (Nat.zero_le c) (f₁ k')).symm
      have hlt' : ∀ k, k < c + 1 → liftVar f₂ k = shift 1 (c + 1) (liftVar f₁ k) := by
        intro k hk; cases k with
        | zero => rfl
        | succ k' =>
          change shift 1 0 (f₂ k') = shift 1 (c + 1) (shift 1 0 (f₁ k'))
          rw [hlt k' (Nat.lt_of_succ_lt_succ hk)]
          exact (shiftShift 1 1 0 c (Nat.zero_le c) (f₁ k')).symm
      change substAt 0 (devWith env sig f₂ (shift 1 c a)) (devWith env sig (liftVar f₂) (shift 1 (c + 1) b)) =
        shift 1 c (substAt 0 (devWith env sig f₁ a) (devWith env sig (liftVar f₁) b))
      rw [devWithShift env sig hc he c hsh hlt a,
          devWithShift env sig hc he (c + 1) hsh' hlt' b,
          shiftSubstGe 1 c 0 (Nat.zero_le c)]
    | c, f₁, f₂, hsh, hlt, .app (.var k) a => by
      change devWith env sig f₂ (.app (shift 1 c (.var k)) (shift 1 c a)) =
        .app (shift 1 c (f₁ k)) (shift 1 c (devWith env sig f₁ a))
      rw [shiftVarEq]
      exact congr2 UTm.app (hsh k) (devWithShift env sig hc he c hsh hlt a)
    | c, f₁, f₂, hsh, hlt, .app (.sort _) a =>
      congr2 UTm.app rfl (devWithShift env sig hc he c hsh hlt a)
    | c, f₁, f₂, hsh, hlt, .app (.const id ls) a =>
      congr2 UTm.app (devWithShift env sig hc he c hsh hlt (.const id ls))
        (devWithShift env sig hc he c hsh hlt a)
    | c, f₁, f₂, hsh, hlt, .app (.ind _ _) a =>
      congr2 UTm.app rfl (devWithShift env sig hc he c hsh hlt a)
    | c, f₁, f₂, hsh, hlt, .app (.pi d c') a =>
      congr2 UTm.app (devWithShift env sig hc he c hsh hlt (.pi d c'))
        (devWithShift env sig hc he c hsh hlt a)
    | c, f₁, f₂, hsh, hlt, .app (.app f' a') a =>
      congr2 UTm.app (devWithShift env sig hc he c hsh hlt (.app f' a'))
        (devWithShift env sig hc he c hsh hlt a)
    | c, f₁, f₂, hsh, hlt, .app (.letBind t v b) a =>
      congr2 UTm.app (devWithShift env sig hc he c hsh hlt (.letBind t v b))
        (devWithShift env sig hc he c hsh hlt a)
    | c, f₁, f₂, hsh, hlt, .app (.fix t b) a =>
      congr2 UTm.app (devWithShift env sig hc he c hsh hlt (.fix t b))
        (devWithShift env sig hc he c hsh hlt a)
    | c, f₁, f₂, hsh, hlt, .app (.ctor tag ci ls args) a =>
      congr2 UTm.app (devWithShift env sig hc he c hsh hlt (.ctor tag ci ls args))
        (devWithShift env sig hc he c hsh hlt a)
    | c, f₁, f₂, hsh, hlt, .app (.recTm tag ml ls m mins maj) a =>
      congr2 UTm.app (devWithShift env sig hc he c hsh hlt (.recTm tag ml ls m mins maj))
        (devWithShift env sig hc he c hsh hlt a)
    | c, f₁, f₂, hsh, hlt, .letBind _ v b => by
      have ihv := devWithShift env sig hc he c hsh hlt v
      have hsh' : ∀ k, defnVar (shift 1 c (devWith env sig f₁ v)) f₂ (shiftIdx (c + 1) k) =
          shift 1 (c + 1) (defnVar (devWith env sig f₁ v) f₁ k) := by
        intro k; cases k with
        | zero =>
          change shift 1 0 (shift 1 c (devWith env sig f₁ v)) = shift 1 (c + 1) (shift 1 0 (devWith env sig f₁ v))
          exact (shiftShift 1 1 0 c (Nat.zero_le c) _).symm
        | succ k' =>
          rw [shiftIdxSucc]
          change shift 1 0 (f₂ (shiftIdx c k')) = shift 1 (c + 1) (shift 1 0 (f₁ k'))
          rw [hsh k']
          exact (shiftShift 1 1 0 c (Nat.zero_le c) _).symm
      have hlt' : ∀ k, k < c + 1 → defnVar (shift 1 c (devWith env sig f₁ v)) f₂ k =
          shift 1 (c + 1) (defnVar (devWith env sig f₁ v) f₁ k) := by
        intro k hk; cases k with
        | zero =>
          change shift 1 0 (shift 1 c (devWith env sig f₁ v)) = shift 1 (c + 1) (shift 1 0 (devWith env sig f₁ v))
          exact (shiftShift 1 1 0 c (Nat.zero_le c) _).symm
        | succ k' =>
          change shift 1 0 (f₂ k') = shift 1 (c + 1) (shift 1 0 (f₁ k'))
          rw [hlt k' (Nat.lt_of_succ_lt_succ hk)]
          exact (shiftShift 1 1 0 c (Nat.zero_le c) _).symm
      change substAt 0 (devWith env sig f₂ (shift 1 c v))
          (devWith env sig (defnVar (devWith env sig f₂ (shift 1 c v)) f₂) (shift 1 (c + 1) b)) =
        shift 1 c (substAt 0 (devWith env sig f₁ v) (devWith env sig (defnVar (devWith env sig f₁ v) f₁) b))
      rw [ihv, devWithShift env sig hc he (c + 1) hsh' hlt' b, shiftSubstGe 1 c 0 (Nat.zero_le c)]
    | c, f₁, f₂, hsh, hlt, .fix t b => by
      have hsh' : ∀ k, liftVar f₂ (shiftIdx (c + 1) k) = shift 1 (c + 1) (liftVar f₁ k) := by
        intro k; cases k with
        | zero => rfl
        | succ k' =>
          rw [shiftIdxSucc]
          change shift 1 0 (f₂ (shiftIdx c k')) = shift 1 (c + 1) (shift 1 0 (f₁ k'))
          rw [hsh k']
          exact (shiftShift 1 1 0 c (Nat.zero_le c) _).symm
      have hlt' : ∀ k, k < c + 1 → liftVar f₂ k = shift 1 (c + 1) (liftVar f₁ k) := by
        intro k hk; cases k with
        | zero => rfl
        | succ k' =>
          change shift 1 0 (f₂ k') = shift 1 (c + 1) (shift 1 0 (f₁ k'))
          rw [hlt k' (Nat.lt_of_succ_lt_succ hk)]
          exact (shiftShift 1 1 0 c (Nat.zero_le c) _).symm
      exact congr2 UTm.fix (devWithShift env sig hc he c hsh hlt t)
        (devWithShift env sig hc he (c + 1) hsh' hlt' b)
    | c, f₁, f₂, hsh, hlt, .ctor tag ci ls args =>
      congrArg (UTm.ctor tag ci ls) (devWithListShift env sig hc he c hsh hlt args)
    | c, f₁, f₂, hsh, hlt, .recTm tag ml ls m mins (.ctor tag' ci clvls args) => by
      have ihm := devWithShift env sig hc he c hsh hlt m
      have ihms := devWithListShift env sig hc he c hsh hlt mins
      have iha := devWithListShift env sig hc he c hsh hlt args
      show devWith env sig f₂ (.recTm tag ml ls (shift 1 c m) (shiftList 1 c mins)
            (.ctor tag' ci clvls (shiftList 1 c args))) =
        shift 1 c (devWith env sig f₁ (.recTm tag ml ls m mins (.ctor tag' ci clvls args)))
      unfold devWith
      rw [shiftListLen, shiftListLen]
      cases natEqBool tag tag' with
      | false =>
        dsimp only
        exact congr3 (UTm.recTm tag ml ls) ihm ihms (congrArg (UTm.ctor tag' ci clvls) iha)
      | true =>
        dsimp only
        cases hsp : lookupCtorSpec env tag ci with
        | none =>
          dsimp only
          exact congr3 (UTm.recTm tag ml ls) ihm ihms (congrArg (UTm.ctor tag' ci clvls) iha)
        | some spec =>
          dsimp only
          cases hchk : natEqBool args.length spec.fields.length && natBlt ci mins.length with
          | false =>
            dsimp only
            exact congr3 (UTm.recTm tag ml ls) ihm ihms (congrArg (UTm.ctor tag' ci clvls) iha)
          | true =>
            have hcl : allFieldsClosed spec.fields = true := by
              unfold lookupCtorSpec at hsp
              cases hen : env tag with
              | none => rw [hen] at hsp; cases hsp
              | some entry => rw [hen] at hsp; exact (he tag entry hen spec ⟨ci, hsp⟩).1
            dsimp only
            rw [ihm, ihms, iha]
            exact (shiftIotaRhsClosed 1 c tag ci ml ls _ _ _ spec.fields hcl).symm
    | c, f₁, f₂, hsh, hlt, .recTm tag ml ls m mins (.var k) => by
      change devWith env sig f₂ (.recTm tag ml ls (shift 1 c m) (shiftList 1 c mins) (shift 1 c (.var k))) =
        .recTm tag ml ls (shift 1 c (devWith env sig f₁ m)) (shiftList 1 c (devWithList env sig f₁ mins))
          (shift 1 c (f₁ k))
      rw [shiftVarEq]
      exact congr3 (UTm.recTm tag ml ls) (devWithShift env sig hc he c hsh hlt m)
        (devWithListShift env sig hc he c hsh hlt mins) (hsh k)
    | c, f₁, f₂, hsh, hlt, .recTm tag ml ls m mins (.sort _) =>
      congr3 (UTm.recTm tag ml ls) (devWithShift env sig hc he c hsh hlt m)
        (devWithListShift env sig hc he c hsh hlt mins) rfl
    | c, f₁, f₂, hsh, hlt, .recTm tag ml ls m mins (.const id ls') =>
      congr3 (UTm.recTm tag ml ls) (devWithShift env sig hc he c hsh hlt m)
        (devWithListShift env sig hc he c hsh hlt mins) (devWithShift env sig hc he c hsh hlt (.const id ls'))
    | c, f₁, f₂, hsh, hlt, .recTm tag ml ls m mins (.ind _ _) =>
      congr3 (UTm.recTm tag ml ls) (devWithShift env sig hc he c hsh hlt m)
        (devWithListShift env sig hc he c hsh hlt mins) rfl
    | c, f₁, f₂, hsh, hlt, .recTm tag ml ls m mins (.pi d c') =>
      congr3 (UTm.recTm tag ml ls) (devWithShift env sig hc he c hsh hlt m)
        (devWithListShift env sig hc he c hsh hlt mins) (devWithShift env sig hc he c hsh hlt (.pi d c'))
    | c, f₁, f₂, hsh, hlt, .recTm tag ml ls m mins (.lam d b) =>
      congr3 (UTm.recTm tag ml ls) (devWithShift env sig hc he c hsh hlt m)
        (devWithListShift env sig hc he c hsh hlt mins) (devWithShift env sig hc he c hsh hlt (.lam d b))
    | c, f₁, f₂, hsh, hlt, .recTm tag ml ls m mins (.app f' a') =>
      congr3 (UTm.recTm tag ml ls) (devWithShift env sig hc he c hsh hlt m)
        (devWithListShift env sig hc he c hsh hlt mins) (devWithShift env sig hc he c hsh hlt (.app f' a'))
    | c, f₁, f₂, hsh, hlt, .recTm tag ml ls m mins (.letBind t v b) =>
      congr3 (UTm.recTm tag ml ls) (devWithShift env sig hc he c hsh hlt m)
        (devWithListShift env sig hc he c hsh hlt mins) (devWithShift env sig hc he c hsh hlt (.letBind t v b))
    | c, f₁, f₂, hsh, hlt, .recTm tag ml ls m mins (.fix t b) =>
      congr3 (UTm.recTm tag ml ls) (devWithShift env sig hc he c hsh hlt m)
        (devWithListShift env sig hc he c hsh hlt mins) (devWithShift env sig hc he c hsh hlt (.fix t b))
    | c, f₁, f₂, hsh, hlt, .recTm tag ml ls m mins (.recTm t' ml' ls' m' ms' maj') =>
      congr3 (UTm.recTm tag ml ls) (devWithShift env sig hc he c hsh hlt m)
        (devWithListShift env sig hc he c hsh hlt mins)
        (devWithShift env sig hc he c hsh hlt (.recTm t' ml' ls' m' ms' maj'))

  private theorem devWithListShift (env : IndEnv) (sig : Sig) (hc : SigClosed sig) (he : EnvWf env) :
      ∀ (c : Nat) {f₁ f₂ : Nat → UTm},
        (∀ k, f₂ (shiftIdx c k) = shift 1 c (f₁ k)) →
        (∀ k, k < c → f₂ k = shift 1 c (f₁ k)) →
        ∀ xs : List UTm, devWithList env sig f₂ (shiftList 1 c xs) = shiftList 1 c (devWithList env sig f₁ xs)
    | _, _, _, _, _, [] => rfl
    | c, _, _, hsh, hlt, x :: xs =>
      congr2 List.cons (devWithShift env sig hc he c hsh hlt x)
        (devWithListShift env sig hc he c hsh hlt xs)
end

private theorem devCtxShiftHead (env : IndEnv) (sig : Sig) (hc : SigClosed sig) (he : EnvWf env)
    (e : CtxEntry) (Γ : List CtxEntry) (t : UTm) :
    devCtx env sig (e :: Γ) (shift 1 0 t) = shift 1 0 (devCtx env sig Γ t) :=
  devWithShift env sig hc he 0
    (fun _ => by cases e <;> rfl)
    (fun _ hk => absurd hk (Nat.not_lt_zero _)) t

private theorem devCtxVarSome (env : IndEnv) (sig : Sig) (hc : SigClosed sig) (he : EnvWf env) :
    ∀ (Γ : List CtxEntry) (k : Nat) (v : UTm),
      lookupVal Γ k = some v → devVar env sig Γ k = devCtx env sig Γ v
  | [], _, _, h => by cases h
  | .bind _ :: _, 0, _, h => by cases h
  | .defn A v0 :: Γ, 0, v, h => by
    have heq : shift 1 0 v0 = v := Option.some.inj h
    rw [← heq]
    exact (devCtxShiftHead env sig hc he (.defn A v0) Γ v0).symm
  | .bind A :: Γ, k + 1, v, h => by
    change (lookupVal Γ k).map (shift 1 0) = some v at h
    cases hl : lookupVal Γ k with
    | none => rw [hl] at h; cases h
    | some v0 =>
      rw [hl] at h
      have heq : shift 1 0 v0 = v := Option.some.inj h
      rw [← heq]
      change shift 1 0 (devVar env sig Γ k) = devCtx env sig (.bind A :: Γ) (shift 1 0 v0)
      rw [devCtxVarSome env sig hc he Γ k v0 hl]
      exact (devCtxShiftHead env sig hc he (.bind A) Γ v0).symm
  | .defn A u :: Γ, k + 1, v, h => by
    change (lookupVal Γ k).map (shift 1 0) = some v at h
    cases hl : lookupVal Γ k with
    | none => rw [hl] at h; cases h
    | some v0 =>
      rw [hl] at h
      have heq : shift 1 0 v0 = v := Option.some.inj h
      rw [← heq]
      change shift 1 0 (devVar env sig Γ k) = devCtx env sig (.defn A u :: Γ) (shift 1 0 v0)
      rw [devCtxVarSome env sig hc he Γ k v0 hl]
      exact (devCtxShiftHead env sig hc he (.defn A u) Γ v0).symm

/-- Context invariant enabling the generalized Takahashi triangle property for local `let` δ-unfolding. -/
def VarDevOk (env : IndEnv) (sig : Sig) (Γ₁ Γ₂ : List CtxEntry) : Prop :=
  (∀ k, lookupVal Γ₁ k = none → lookupVal Γ₂ k = none) ∧
  (∀ k v₁, lookupVal Γ₁ k = some v₁ →
    ∃ v₂, lookupVal Γ₂ k = some v₂ ∧ UParStep env sig Γ₂ v₂ (devCtx env sig Γ₁ v₁))

private theorem varDevOkBind {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env)
    {Γ₁ Γ₂ : List CtxEntry} (A₁ A₂ : UTm) (h : VarDevOk env sig Γ₁ Γ₂) :
    VarDevOk env sig (.bind A₁ :: Γ₁) (.bind A₂ :: Γ₂) := by
  refine ⟨?_, ?_⟩
  · intro k hk; cases k with
    | zero => rfl
    | succ k' =>
      change (lookupVal Γ₁ k').map (shift 1 0) = none at hk
      cases hl : lookupVal Γ₁ k' with
      | some _ => rw [hl] at hk; cases hk
      | none =>
        change (lookupVal Γ₂ k').map (shift 1 0) = none
        rw [h.1 k' hl]; rfl
  · intro k v₁ hk; cases k with
    | zero => cases hk
    | succ k' =>
      change (lookupVal Γ₁ k').map (shift 1 0) = some v₁ at hk
      cases hl : lookupVal Γ₁ k' with
      | none => rw [hl] at hk; cases hk
      | some u₁ =>
        rw [hl] at hk
        have heq : shift 1 0 u₁ = v₁ := Option.some.inj hk
        have ⟨u₂, hu₂, hst⟩ := h.2 k' u₁ hl
        refine ⟨shift 1 0 u₂, by change (lookupVal Γ₂ k').map (shift 1 0) = _; rw [hu₂]; rfl, ?_⟩
        rw [← heq, devCtxShiftHead env sig hc he (.bind A₁) Γ₁ u₁]
        exact uParStepShiftHead hc he Γ₂ (.bind A₂) hst

private theorem varDevOkDefn {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env)
    {Γ₁ Γ₂ : List CtxEntry} (A₁ A₂ v₁ v₂ : UTm)
    (h : VarDevOk env sig Γ₁ Γ₂)
    (hv : UParStep env sig Γ₂ v₂ (devCtx env sig Γ₁ v₁)) :
    VarDevOk env sig (.defn A₁ v₁ :: Γ₁) (.defn A₂ v₂ :: Γ₂) := by
  refine ⟨?_, ?_⟩
  · intro k hk; cases k with
    | zero => cases hk
    | succ k' =>
      change (lookupVal Γ₁ k').map (shift 1 0) = none at hk
      cases hl : lookupVal Γ₁ k' with
      | some _ => rw [hl] at hk; cases hk
      | none =>
        change (lookupVal Γ₂ k').map (shift 1 0) = none
        rw [h.1 k' hl]; rfl
  · intro k w₁ hk; cases k with
    | zero =>
      have heq : shift 1 0 v₁ = w₁ := Option.some.inj hk
      refine ⟨shift 1 0 v₂, rfl, ?_⟩
      rw [← heq, devCtxShiftHead env sig hc he (.defn A₁ v₁) Γ₁ v₁]
      exact uParStepShiftHead hc he Γ₂ (.defn A₂ v₂) hv
    | succ k' =>
      change (lookupVal Γ₁ k').map (shift 1 0) = some w₁ at hk
      cases hl : lookupVal Γ₁ k' with
      | none => rw [hl] at hk; cases hk
      | some u₁ =>
        rw [hl] at hk
        have heq : shift 1 0 u₁ = w₁ := Option.some.inj hk
        have ⟨u₂, hu₂, hst⟩ := h.2 k' u₁ hl
        refine ⟨shift 1 0 u₂, by change (lookupVal Γ₂ k').map (shift 1 0) = _; rw [hu₂]; rfl, ?_⟩
        rw [← heq, devCtxShiftHead env sig hc he (.defn A₁ v₁) Γ₁ u₁]
        exact uParStepShiftHead hc he Γ₂ (.defn A₂ v₂) hst

private theorem uParStepDevAppNonLam {env : IndEnv} {sig : Sig} {Γ₁ Γ₂ : List CtxEntry}
    {f f' a a' : UTm}
    (ihf : UParStep env sig Γ₂ f' (devCtx env sig Γ₁ f))
    (iha : UParStep env sig Γ₂ a' (devCtx env sig Γ₁ a))
    (hnl : f.isLam = false) :
    UParStep env sig Γ₂ (.app f' a') (devCtx env sig Γ₁ (.app f a)) := by
  cases f with
  | lam _ _ => exact Bool.noConfusion hnl
  | var _ | sort _ | const _ _ | ind _ _ | pi _ _ | app _ _ | letBind _ _ _ | fix _ _
    | ctor _ _ _ _ | recTm _ _ _ _ _ _ => exact .app ihf iha

private theorem uParStepDevRecNonCtor {env : IndEnv} {sig : Sig} {Γ₁ Γ₂ : List CtxEntry}
    (tag : Nat) (ml : XingLevel) (ls : List XingLevel)
    {m m' maj maj' : UTm} {mins mins' : List UTm}
    (ihm : UParStep env sig Γ₂ m' (devCtx env sig Γ₁ m))
    (ihms : UParStepList env sig Γ₂ mins' (devCtxList env sig Γ₁ mins))
    (ihmaj : UParStep env sig Γ₂ maj' (devCtx env sig Γ₁ maj))
    (hnc : maj.isCtor = false) :
    UParStep env sig Γ₂ (.recTm tag ml ls m' mins' maj') (devCtx env sig Γ₁ (.recTm tag ml ls m mins maj)) := by
  cases maj with
  | ctor _ _ _ _ => exact Bool.noConfusion hnc
  | var _ | sort _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _ | letBind _ _ _ | fix _ _
    | recTm _ _ _ _ _ _ => exact .recTm tag ml ls ihm ihms ihmaj

private theorem uParStepListShiftMany {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env) :
    ∀ (P : List CtxEntry) {Γ : List CtxEntry} {xs ys : List UTm},
      UParStepList env sig Γ xs ys →
      UParStepList env sig (P ++ Γ) (shiftList P.length 0 xs) (shiftList P.length 0 ys)
  | [], _, _, _, h => by
    change UParStepList env sig _ (shiftList 0 0 _) (shiftList 0 0 _)
    rw [shiftListZero 0 _, shiftListZero 0 _]; exact h
  | e :: P, _, _, _, h => by
    have ih := uParStepListShiftMany hc he P h
    have hs : UParStepList env sig (e :: (P ++ _))
        (shiftList 1 0 (shiftList P.length 0 _))
        (shiftList 1 0 (shiftList P.length 0 _)) :=
      uParStepListShiftAux hc he ih [] (P ++ _) e rfl
    rw [shiftListAdd P.length 1 0 _, shiftListAdd P.length 1 0 _] at hs
    exact hs

private theorem uParStepMkLams {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env) :
    ∀ (ds : List UTm) {Γ : List CtxEntry} {b b' : UTm},
      UParStep env sig (ds.reverse.map .bind ++ Γ) b b' →
      UParStep env sig Γ (mkLams ds b) (mkLams ds b')
  | [], _, _, _, h => h
  | d :: ds, Γ, b, b', h => by
    have heq : (d :: ds).reverse.map .bind ++ Γ = ds.reverse.map .bind ++ (.bind d :: Γ) := by
      rw [listReverseConsClean, listMapAppend, listAppendAssoc]; rfl
    rw [heq] at h
    exact .lam (uParStepRefl Γ d) (uParStepMkLams hc he ds h)

private theorem listBindRevLen (ds : List UTm) : (ds.reverse.map CtxEntry.bind).length = ds.length := by
  rw [listMapLen]
  have hrev : ∀ xs : List UTm, xs.reverse.length = xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [listReverseConsClean, listLengthAppend, ih]; rfl
  exact hrev ds

private theorem uParStepBuildIhs {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env)
    {Γ : List CtxEntry} (tag : Nat) (ml : XingLevel) (lvls : List XingLevel)
    {m m' : UTm} {mins mins' : List UTm}
    (hm : UParStep env sig Γ m m') (hms : UParStepList env sig Γ mins mins') :
    ∀ (fs : List FieldSpec) {a a' : List UTm},
      UParStepList env sig Γ a a' →
      UParStepList env sig Γ (buildIhs tag ml lvls m mins fs a) (buildIhs tag ml lvls m' mins' fs a')
  | [], _, _, _ => .nil _
  | _ :: _, _, _, .nil _ => .nil _
  | f :: fs, _, _, .cons ha has => by
    have ih := uParStepBuildIhs hc he tag ml lvls hm hms fs has
    cases f with
    | nonRec _ _ => exact ih
    | directRec => exact .cons (.recTm tag ml lvls hm hms ha) ih
    | posArrow doms _ =>
      let ds := instUnivList (levelAt lvls) doms
      let P := ds.reverse.map CtxEntry.bind
      have hlen : P.length = doms.length := (listBindRevLen ds).trans (instUnivListLen (levelAt lvls) doms)
      have hmS := uParStepShiftMany hc he P hm
      have hmsS := uParStepListShiftMany hc he P hms
      have haS := uParStepShiftMany hc he P ha
      rw [hlen] at hmS hmsS haS
      have hrec : UParStep env sig (P ++ Γ)
          (.recTm tag ml lvls (shift doms.length 0 m) (shiftList doms.length 0 mins)
            (mkApps (shift doms.length 0 _) (revVars doms.length)))
          (.recTm tag ml lvls (shift doms.length 0 m') (shiftList doms.length 0 mins')
            (mkApps (shift doms.length 0 _) (revVars doms.length))) :=
        .recTm tag ml lvls hmS hmsS (uParStepMkApps haS (uParStepListRefl _ _))
      exact .cons (uParStepMkLams hc he ds hrec) ih

mutual
  /-- **Generalized Takahashi Triangle Property** for `UParStep` with local `let` δ-transparency. -/
  theorem uParStepTriangleGen {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env) :
      ∀ {Γ₁ Γ₂ : List CtxEntry} {t t' : UTm},
        VarDevOk env sig Γ₁ Γ₂ →
        UParStep env sig Γ₁ t t' →
        UParStep env sig Γ₂ t' (devCtx env sig Γ₁ t)
    | Γ₁, Γ₂, _, _, hvd, .var _ k => by
      cases hl : lookupVal Γ₁ k with
      | none =>
        unfold devCtx devWith
        rw [devCtxVarNone env sig Γ₁ k hl]
        exact .var Γ₂ k
      | some v₁ =>
        unfold devCtx devWith
        rw [devCtxVarSome env sig hc he Γ₁ k v₁ hl]
        have ⟨v₂, hv₂, hst⟩ := hvd.2 k v₁ hl
        exact .deltaLocal Γ₂ k v₂ _ hv₂ hst
    | Γ₁, Γ₂, _, _, hvd, .deltaLocal _ k v₁ _ hl hv => by
      unfold devCtx devWith
      rw [devCtxVarSome env sig hc he Γ₁ k v₁ hl]
      exact uParStepTriangleGen hc he hvd hv
    | _, Γ₂, _, _, _, .sort _ l => .sort Γ₂ l
    | _, Γ₂, _, _, _, .const _ id ls => by
      unfold devCtx devWith
      cases hd : sig.defOf id with
      | none => exact .const Γ₂ id ls
      | some d =>
        cases hl : natEqBool ls.length (sig.arity id) with
        | false => exact .const Γ₂ id ls
        | true => exact .deltaConst Γ₂ id ls d hd (natEqBoolTrue hl)
    | _, Γ₂, _, _, _, .deltaConst _ id ls d hd hlen => by
      unfold devCtx devWith
      rw [hd, hlen, natEqBoolRefl]
      exact uParStepRefl Γ₂ _
    | _, Γ₂, _, _, _, .ind _ tag ls => .ind Γ₂ tag ls
    | _, _, _, _, hvd, .pi ha hb =>
      .pi (uParStepTriangleGen hc he hvd ha)
          (uParStepTriangleGen hc he (varDevOkBind hc he _ _ hvd) hb)
    | _, _, _, _, hvd, .lam ha hb =>
      .lam (uParStepTriangleGen hc he hvd ha)
           (uParStepTriangleGen hc he (varDevOkBind hc he _ _ hvd) hb)
    | Γ₁, Γ₂, _, _, hvd, .app hf ha => by
      have ihf := uParStepTriangleGen hc he hvd hf
      have iha := uParStepTriangleGen hc he hvd ha
      cases hf with
      | lam _ _ =>
        cases ihf with
        | lam _ ihb => exact .beta ihb iha
      | var _ _ | deltaLocal _ _ _ _ _ _ | sort _ _ | const _ _ _ | deltaConst _ _ _ _ _ _
        | ind _ _ _ | pi _ _ | app _ _ | letBind _ _ _ | fix _ _ | ctor _ _ _ _
        | recTm _ _ _ _ _ _ | beta _ _ | zeta _ _ | iota _ _ _ _ _ _ _ _ _ _ _ _ =>
        exact uParStepDevAppNonLam ihf iha rfl
    | _, _, _, _, hvd, .letBind (t := t) (t' := t') (v := v) (v' := v') _ hv hb => by
      have ihv := uParStepTriangleGen hc he hvd hv
      have ihb := uParStepTriangleGen hc he (varDevOkDefn hc he t t' v v' hvd ihv) hb
      exact .zeta ihv ihb
    | _, _, _, _, hvd, .fix ht hb =>
      .fix (uParStepTriangleGen hc he hvd ht)
           (uParStepTriangleGen hc he (varDevOkBind hc he _ _ hvd) hb)
    | _, _, _, _, hvd, .ctor tag ci ls hargs =>
      .ctor tag ci ls (uParStepListTriangleGen hc he hvd hargs)
    | Γ₁, Γ₂, _, _, hvd, .recTm tag ml ls (mins' := mins') hm hmins hmaj => by
      have ihm := uParStepTriangleGen hc he hvd hm
      have ihms := uParStepListTriangleGen hc he hvd hmins
      have ihmaj := uParStepTriangleGen hc he hvd hmaj
      cases hmaj with
      | ctor tag' ci clvls hargs =>
        cases ihmaj with
        | ctor _ _ _ ihargs =>
          change UParStep env sig Γ₂ _
            (match natEqBool tag tag' with
              | true => match lookupCtorSpec env tag ci with
                | some spec => match natEqBool _ spec.fields.length && natBlt ci _ with
                  | true => iotaRhs tag ci ml ls _ _ _ spec.fields
                  | false => .recTm tag ml ls _ _ (.ctor tag' ci clvls _)
                | none => .recTm tag ml ls _ _ (.ctor tag' ci clvls _)
              | false => .recTm tag ml ls _ _ (.ctor tag' ci clvls _))
          cases ht : natEqBool tag tag' with
          | false => dsimp only; exact .recTm tag ml ls ihm ihms (.ctor tag' ci clvls ihargs)
          | true =>
            dsimp only
            have hteq : tag = tag' := natEqBoolTrue ht
            subst hteq
            cases hsp : lookupCtorSpec env tag ci with
            | none => dsimp only; exact .recTm tag ml ls ihm ihms (.ctor tag ci clvls ihargs)
            | some spec =>
              dsimp only
              cases hchk : natEqBool _ spec.fields.length && natBlt ci _ with
              | false => dsimp only; exact .recTm tag ml ls ihm ihms (.ctor tag ci clvls ihargs)
              | true =>
                dsimp only
                have ⟨hlenB, hciB⟩ := boolAndTrue hchk
                have hlen : _ = spec.fields.length :=
                  (uParStepListLen hargs).symm.trans (natEqBoolTrue hlenB)
                have hci : ci < mins'.length := by
                  rw [← uParStepListLen hmins]; exact natBltTrueLt hciB
                exact .iota tag ci ml ls clvls spec hsp hlen hci ihm ihms ihargs
      | var _ _ | deltaLocal _ _ _ _ _ _ | sort _ _ | const _ _ _ | deltaConst _ _ _ _ _ _
        | ind _ _ _ | pi _ _ | lam _ _ | app _ _ | letBind _ _ _ | fix _ _
        | recTm _ _ _ _ _ _ | beta _ _ | zeta _ _ | iota _ _ _ _ _ _ _ _ _ _ _ _ =>
        exact uParStepDevRecNonCtor tag ml ls ihm ihms ihmaj rfl
    | _, _, _, _, hvd, .beta (dom := dom) hb ha =>
      uParStepSubstTopBind hc he (dom := dom)
        (uParStepTriangleGen hc he (varDevOkBind hc he dom dom hvd) hb)
        (uParStepTriangleGen hc he hvd ha)
    | _, _, _, _, hvd, .zeta (ty := ty) (v := v) (v' := v') hv hb => by
      have ihv := uParStepTriangleGen hc he hvd hv
      have ihb := uParStepTriangleGen hc he (varDevOkDefn hc he ty ty v v' hvd ihv) hb
      exact uParStepSubstTopDefn hc he ihb ihv
    | _, _, _, _, hvd, .iota tag ci ml lvls _ spec hspec hlen hci hm hmins hargs => by
      change UParStep env sig _ _
        (match natEqBool tag tag with
          | true => match lookupCtorSpec env tag ci with
            | some spec' => match natEqBool _ spec'.fields.length && natBlt ci _ with
              | true => iotaRhs tag ci ml lvls _ _ _ spec'.fields
              | false => .recTm tag ml lvls _ _ (.ctor tag ci _ _)
            | none => .recTm tag ml lvls _ _ (.ctor tag ci _ _)
          | false => .recTm tag ml lvls _ _ (.ctor tag ci _ _))
      rw [natEqBoolRefl, hspec]
      dsimp only
      rw [natEqBoolOfEq hlen, natBltOfLt hci]
      exact uParStepMkApps (uParStepGetTm (uParStepListTriangleGen hc he hvd hmins) ci)
        (uParStepListAppend (uParStepListTriangleGen hc he hvd hargs)
          (uParStepBuildIhs hc he tag ml lvls
            (uParStepTriangleGen hc he hvd hm)
            (uParStepListTriangleGen hc he hvd hmins)
            spec.fields (uParStepListTriangleGen hc he hvd hargs)))

  theorem uParStepListTriangleGen {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env) :
      ∀ {Γ₁ Γ₂ : List CtxEntry} {xs ys : List UTm},
        VarDevOk env sig Γ₁ Γ₂ →
        UParStepList env sig Γ₁ xs ys →
        UParStepList env sig Γ₂ ys (devCtxList env sig Γ₁ xs)
    | _, _, _, _, _, .nil _ => .nil _
    | _, _, _, _, hvd, .cons hx hxs =>
      .cons (uParStepTriangleGen hc he hvd hx) (uParStepListTriangleGen hc he hvd hxs)
end

private theorem varDevOkRefl {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env) :
    ∀ Γ : List CtxEntry, VarDevOk env sig Γ Γ
  | [] => ⟨fun _ h => h, fun _ _ h => by cases h⟩
  | .bind A :: Γ => varDevOkBind hc he A A (varDevOkRefl hc he Γ)
  | .defn A v :: Γ =>
    have hvd := varDevOkRefl hc he Γ
    have hv := uParStepTriangleGen hc he hvd (uParStepRefl Γ v)
    varDevOkDefn hc he A A v v hvd hv

/-- **Takahashi Triangle Property:** every parallel reduct of `t` parallel-reduces to `devCtx Γ t`. -/
theorem uParStepTriangle {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env)
    {Γ : List CtxEntry} {t t' : UTm} (h : UParStep env sig Γ t t') :
    UParStep env sig Γ t' (devCtx env sig Γ t) :=
  uParStepTriangleGen hc he (varDevOkRefl hc he Γ) h

/-- **Diamond Property for `UParStep`** covering `β + ζ + ι + δ_local + δ_const`
    with transparent local `let` contexts. -/
theorem uParStepDiamond {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env)
    {Γ : List CtxEntry} {t t₁ t₂ : UTm}
    (h1 : UParStep env sig Γ t t₁) (h2 : UParStep env sig Γ t t₂) :
    ∃ u, UParStep env sig Γ t₁ u ∧ UParStep env sig Γ t₂ u :=
  ⟨devCtx env sig Γ t, uParStepTriangle hc he h1, uParStepTriangle hc he h2⟩

private theorem uParStepsStrip {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env)
    {Γ : List CtxEntry} {a b c : UTm}
    (h1 : UParStep env sig Γ a b) (h2 : UParSteps env sig Γ a c) :
    ∃ d, UParSteps env sig Γ b d ∧ UParStep env sig Γ c d := by
  induction h2 generalizing b with
  | refl _ => exact ⟨b, .refl b, h1⟩
  | step hs _ ih =>
    have ⟨m, hbm, hsm⟩ := uParStepDiamond hc he h1 hs
    have ⟨d, hmd, hcd⟩ := ih hsm
    exact ⟨d, .step hbm hmd, hcd⟩

theorem uParStepsConfluence {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env)
    {Γ : List CtxEntry} {a b c : UTm}
    (h1 : UParSteps env sig Γ a b) (h2 : UParSteps env sig Γ a c) :
    ∃ d, UParSteps env sig Γ b d ∧ UParSteps env sig Γ c d := by
  induction h1 generalizing c with
  | refl _ => exact ⟨c, h2, .refl c⟩
  | step hs _ ih =>
    have ⟨m, hmc, hbm⟩ := uParStepsStrip hc he hs h2
    have ⟨d, hbd, hmd⟩ := ih hmc
    exact ⟨d, hbd, .step hbm hmd⟩

/-! ### `TermLevelEq` Simulation & Church-Rosser for `UConv` -/

private theorem uStepListTermLevelEqSim {env : IndEnv} {sig : Sig}
    (stepSim : ∀ {Γ : List CtxEntry} {t₁ t₂ t₁' : UTm},
      TermLevelEq t₁ t₂ → UStep env sig Γ t₁ t₁' → ∃ t₂', UStep env sig Γ t₂ t₂' ∧ TermLevelEq t₁' t₂') :
    ∀ {Γ : List CtxEntry} {xs₁ xs₂ xs₁' : List UTm},
      TermListLevelEq xs₁ xs₂ → UStepList env sig Γ xs₁ xs₁' →
      ∃ xs₂', UStepList env sig Γ xs₂ xs₂' ∧ TermListLevelEq xs₁' xs₂'
  | _, _, _, _, .cons hx hxs, .head hs =>
    have ⟨y', hy', heq⟩ := stepSim hx hs
    ⟨y' :: _, .head hy', .cons heq hxs⟩
  | _, _, _, _, .cons hx hxs, .tail hs =>
    have ⟨ys', hys', heq⟩ := uStepListTermLevelEqSim stepSim hxs hs
    ⟨_ :: ys', .tail hys', .cons hx heq⟩

private inductive CtxLevelEq : List CtxEntry → List CtxEntry → Prop where
  | nil : CtxLevelEq [] []
  | bind {A₁ A₂ : UTm} {Γ₁ Γ₂ : List CtxEntry} :
      TermLevelEq A₁ A₂ → CtxLevelEq Γ₁ Γ₂ → CtxLevelEq (.bind A₁ :: Γ₁) (.bind A₂ :: Γ₂)
  | defn {A₁ A₂ v₁ v₂ : UTm} {Γ₁ Γ₂ : List CtxEntry} :
      TermLevelEq A₁ A₂ → TermLevelEq v₁ v₂ → CtxLevelEq Γ₁ Γ₂ →
      CtxLevelEq (.defn A₁ v₁ :: Γ₁) (.defn A₂ v₂ :: Γ₂)

private theorem ctxLevelEqRefl : ∀ (Γ : List CtxEntry), CtxLevelEq Γ Γ
  | [] => .nil
  | .bind A :: Γ => .bind (termLevelEqRefl A) (ctxLevelEqRefl Γ)
  | .defn A v :: Γ => .defn (termLevelEqRefl A) (termLevelEqRefl v) (ctxLevelEqRefl Γ)

private theorem lookupValCtxLevelEq :
    ∀ {Γ₁ Γ₂ : List CtxEntry}, CtxLevelEq Γ₁ Γ₂ → ∀ k v₁,
      lookupVal Γ₁ k = some v₁ →
      ∃ v₂, lookupVal Γ₂ k = some v₂ ∧ TermLevelEq v₁ v₂
  | _, _, .nil, _, _, h => nomatch h
  | _, _, .bind _ _, 0, _, h => nomatch h
  | _, _, .bind _ hΓ, k + 1, v₁, h => by
    unfold lookupVal at h
    cases hlk : lookupVal _ k with
    | none => rw [hlk] at h; cases h
    | some v₁' =>
      rw [hlk] at h
      have hv := Option.some.inj h; rw [← hv]
      have ⟨v₂', hlk2, heq⟩ := lookupValCtxLevelEq hΓ k v₁' hlk
      exact ⟨shift 1 0 v₂', by unfold lookupVal; rw [hlk2]; rfl, termLevelEqShift 1 0 heq⟩
  | _, _, .defn _ hv _, 0, _, h => by
    have he := Option.some.inj h; rw [← he]
    exact ⟨shift 1 0 _, rfl, termLevelEqShift 1 0 hv⟩
  | _, _, .defn _ _ hΓ, k + 1, v₁, h => by
    unfold lookupVal at h
    cases hlk : lookupVal _ k with
    | none => rw [hlk] at h; cases h
    | some v₁' =>
      rw [hlk] at h
      have hv := Option.some.inj h; rw [← hv]
      have ⟨v₂', hlk2, heq⟩ := lookupValCtxLevelEq hΓ k v₁' hlk
      exact ⟨shift 1 0 v₂', by unfold lookupVal; rw [hlk2]; rfl, termLevelEqShift 1 0 heq⟩

mutual
  private theorem uStepTermLevelEqSimGen {env : IndEnv} {sig : Sig} :
      ∀ {Γ₁ Γ₂ : List CtxEntry} {t₁ t₂ t₁' : UTm},
        CtxLevelEq Γ₁ Γ₂ → TermLevelEq t₁ t₂ → UStep env sig Γ₁ t₁ t₁' →
        ∃ t₂', UStep env sig Γ₂ t₂ t₂' ∧ TermLevelEq t₁' t₂'
    | _, Γ₂, .app (.lam _ _) _, _, _, _, hteq, .beta _ _ _ _ => by
      cases hteq with
      | app hf ha =>
        cases hf with
        | lam _ hb =>
          rename_i d₂ b₂ _
          exact ⟨substAt 0 _ b₂, .beta Γ₂ d₂ b₂ _, termLevelEqSubst 0 ha hb⟩
    | _, Γ₂, .letBind _ _ _, _, _, _, hteq, .zeta _ _ _ _ => by
      cases hteq with
      | letBind _ hv hb =>
        exact ⟨substAt 0 _ _, .zeta Γ₂ _ _ _, termLevelEqSubst 0 hv hb⟩
    | _, Γ₂, _, _, _, hΓ, .var k, .deltaLocal _ _ val hk =>
      have ⟨val₂, hk₂, heq⟩ := lookupValCtxLevelEq hΓ k val hk
      ⟨val₂, .deltaLocal Γ₂ k val₂ hk₂, heq⟩
    | _, Γ₂, .const id _, _, _, _, hteq, .deltaConst _ _ _ d hd hlen => by
      cases hteq with
      | const _ hls =>
        have hlen' : _ = sig.arity id := (levelListEqLen hls).symm.trans hlen
        exact ⟨instUnivTm (levelAt _) d, .deltaConst Γ₂ id _ d hd hlen',
          termLevelEqInstUniv (levelListEqAt hls) d⟩
    | _, Γ₂, _, _, _, hΓ, .recTm tag hml hls hm hms hmaj, hs => by
      cases hs with
      | iota _ _ ci _ _ _ _ _ _ spec hspec hlen hci =>
        cases hmaj with
        | ctor _ _ _ hargs =>
          have hlen' : _ = spec.fields.length := (termListLevelEqLen hargs).symm.trans hlen
          have hci' : ci < _ := (termListLevelEqLen hms) ▸ hci
          exact ⟨iotaRhs tag ci _ _ _ _ _ spec.fields,
            .iota Γ₂ tag ci _ _ _ _ _ _ spec hspec hlen' hci',
            termLevelEqIotaRhs spec.fields hml hls hm hms hargs⟩
      | recMotive hm' =>
        have ⟨m₂', hs', heq⟩ := uStepTermLevelEqSimGen hΓ hm hm'
        exact ⟨.recTm tag _ _ m₂' _ _, .recMotive hs', .recTm tag hml hls heq hms hmaj⟩
      | recMinors hms' =>
        have ⟨ms₂', hs', heq⟩ := uStepListTermLevelEqSimGen hΓ hms hms'
        exact ⟨.recTm tag _ _ _ ms₂' _, .recMinors hs', .recTm tag hml hls hm heq hmaj⟩
      | recMajor hmaj' =>
        have ⟨maj₂', hs', heq⟩ := uStepTermLevelEqSimGen hΓ hmaj hmaj'
        exact ⟨.recTm tag _ _ _ _ maj₂', .recMajor hs', .recTm tag hml hls hm hms heq⟩
    | _, _, _, _, _, hΓ, .pi ha hb, .piDom hs =>
      have ⟨a₂', hs', heq⟩ := uStepTermLevelEqSimGen hΓ ha hs
      ⟨.pi a₂' _, .piDom hs', .pi heq hb⟩
    | _, _, _, _, _, hΓ, .pi ha hb, .piCod hs =>
      have ⟨b₂', hs', heq⟩ := uStepTermLevelEqSimGen (.bind ha hΓ) hb hs
      ⟨.pi _ b₂', .piCod hs', .pi ha heq⟩
    | _, _, _, _, _, hΓ, .lam ha hb, .lamDom hs =>
      have ⟨a₂', hs', heq⟩ := uStepTermLevelEqSimGen hΓ ha hs
      ⟨.lam a₂' _, .lamDom hs', .lam heq hb⟩
    | _, _, _, _, _, hΓ, .lam ha hb, .lamBody hs =>
      have ⟨b₂', hs', heq⟩ := uStepTermLevelEqSimGen (.bind ha hΓ) hb hs
      ⟨.lam _ b₂', .lamBody hs', .lam ha heq⟩
    | _, _, _, _, _, hΓ, .app hf ha, .appFun hs =>
      have ⟨f₂', hs', heq⟩ := uStepTermLevelEqSimGen hΓ hf hs
      ⟨.app f₂' _, .appFun hs', .app heq ha⟩
    | _, _, _, _, _, hΓ, .app hf ha, .appArg hs =>
      have ⟨a₂', hs', heq⟩ := uStepTermLevelEqSimGen hΓ ha hs
      ⟨.app _ a₂', .appArg hs', .app hf heq⟩
    | _, _, _, _, _, hΓ, .letBind ht hv hb, .letTy hs =>
      have ⟨t₂', hs', heq⟩ := uStepTermLevelEqSimGen hΓ ht hs
      ⟨.letBind t₂' _ _, .letTy hs', .letBind heq hv hb⟩
    | _, _, _, _, _, hΓ, .letBind ht hv hb, .letVal hs =>
      have ⟨v₂', hs', heq⟩ := uStepTermLevelEqSimGen hΓ hv hs
      ⟨.letBind _ v₂' _, .letVal hs', .letBind ht heq hb⟩
    | _, _, _, _, _, hΓ, .letBind ht hv hb, .letBody hs =>
      have ⟨b₂', hs', heq⟩ := uStepTermLevelEqSimGen (.defn ht hv hΓ) hb hs
      ⟨.letBind _ _ b₂', .letBody hs', .letBind ht hv heq⟩
    | _, _, _, _, _, hΓ, .fix ht hb, .fixTy hs =>
      have ⟨t₂', hs', heq⟩ := uStepTermLevelEqSimGen hΓ ht hs
      ⟨.fix t₂' _, .fixTy hs', .fix heq hb⟩
    | _, _, _, _, _, hΓ, .fix ht hb, .fixBody hs =>
      have ⟨b₂', hs', heq⟩ := uStepTermLevelEqSimGen (.bind ht hΓ) hb hs
      ⟨.fix _ b₂', .fixBody hs', .fix ht heq⟩
    | _, _, _, _, _, hΓ, .ctor tag ci hls hargs, .ctorArgs hs =>
      have ⟨as₂', hs', heq⟩ := uStepListTermLevelEqSimGen hΓ hargs hs
      ⟨.ctor tag ci _ as₂', .ctorArgs hs', .ctor tag ci hls heq⟩

  private theorem uStepListTermLevelEqSimGen {env : IndEnv} {sig : Sig} :
      ∀ {Γ₁ Γ₂ : List CtxEntry} {xs₁ xs₂ xs₁' : List UTm},
        CtxLevelEq Γ₁ Γ₂ → TermListLevelEq xs₁ xs₂ → UStepList env sig Γ₁ xs₁ xs₁' →
        ∃ xs₂', UStepList env sig Γ₂ xs₂ xs₂' ∧ TermListLevelEq xs₁' xs₂'
    | _, _, _, _, _, hΓ, .cons hx hxs, .head hs =>
      have ⟨y', hy', heq⟩ := uStepTermLevelEqSimGen hΓ hx hs
      ⟨y' :: _, .head hy', .cons heq hxs⟩
    | _, _, _, _, _, hΓ, .cons hx hxs, .tail hs =>
      have ⟨ys', hys', heq⟩ := uStepListTermLevelEqSimGen hΓ hxs hs
      ⟨_ :: ys', .tail hys', .cons hx heq⟩
end

private theorem uStepTermLevelEqSim {env : IndEnv} {sig : Sig}
    {Γ : List CtxEntry} {t₁ t₂ t₁' : UTm}
    (hteq : TermLevelEq t₁ t₂) (hs : UStep env sig Γ t₁ t₁') :
    ∃ t₂', UStep env sig Γ t₂ t₂' ∧ TermLevelEq t₁' t₂' :=
  uStepTermLevelEqSimGen (ctxLevelEqRefl Γ) hteq hs

theorem uStepsTermLevelEqSim {env : IndEnv} {sig : Sig} {Γ : List CtxEntry}
    {t₁ t₂ t₁' : UTm} (heq : TermLevelEq t₁ t₂) (hs : USteps env sig Γ t₁ t₁') :
    ∃ t₂', USteps env sig Γ t₂ t₂' ∧ TermLevelEq t₁' t₂' := by
  induction hs generalizing t₂ with
  | refl _ => exact ⟨t₂, .refl t₂, heq⟩
  | step hstep _ ih =>
    have ⟨m, hm, hmeq⟩ := uStepTermLevelEqSim heq hstep
    have ⟨t₂', hrest, hfinal⟩ := ih hmeq
    exact ⟨t₂', .step hm hrest, hfinal⟩

/-- **Church-Rosser Theorem for `UConv`:** any two convertible terms join under `USteps`
    up to semantic universe-level equality `TermLevelEq`. -/
theorem uConvChurchRosser {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env)
    {Γ : List CtxEntry} {t₁ t₂ : UTm} (h : UConv env sig Γ t₁ t₂) :
    ∃ u₁ u₂, USteps env sig Γ t₁ u₁ ∧ USteps env sig Γ t₂ u₂ ∧ TermLevelEq u₁ u₂ := by
  induction h with
  | refl t => exact ⟨t, t, .refl t, .refl t, termLevelEqRefl t⟩
  | step hs => exact ⟨_, _, uStepsOne hs, .refl _, termLevelEqRefl _⟩
  | level hl => exact ⟨_, _, .refl _, .refl _, hl⟩
  | symm _ ih =>
    have ⟨u₁, u₂, h1, h2, heq⟩ := ih
    exact ⟨u₂, u₁, h2, h1, termLevelEqSymm heq⟩
  | trans _ _ ih1 ih2 =>
    have ⟨a₁, a₂, h1a, h2a, heqa⟩ := ih1
    have ⟨b₁, b₂, h1b, h2b, heqb⟩ := ih2
    have ⟨c, hca, hcb⟩ := uParStepsConfluence hc he (uParStepsOfSteps h2a) (uParStepsOfSteps h1b)
    have hcaS := uStepsOfParSteps hca
    have hcbS := uStepsOfParSteps hcb
    have ⟨a₁', ha₁', heqa'⟩ := uStepsTermLevelEqSim (termLevelEqSymm heqa) hcaS
    have ⟨b₂', hb₂', heqb'⟩ := uStepsTermLevelEqSim heqb hcbS
    exact ⟨a₁', b₂', uStepsTrans h1a ha₁', uStepsTrans h2b hb₂',
      termLevelEqTrans (termLevelEqSymm heqa') heqb'⟩

theorem uConvOfSteps {env : IndEnv} {sig : Sig} {Γ : List CtxEntry} {a b : UTm}
    (h : USteps env sig Γ a b) : UConv env sig Γ a b := by
  induction h with
  | refl t => exact .refl t
  | step hs _ ih => exact .trans (.step hs) ih

theorem uConvOfParSteps {env : IndEnv} {sig : Sig} {Γ : List CtxEntry} {a b : UTm}
    (h : UParSteps env sig Γ a b) : UConv env sig Γ a b :=
  uConvOfSteps (uStepsOfParSteps h)

/-! ### Shape Preservation & Conversion Injectivity (`Sort`, `Pi`, `Ind`, `Ctor`) -/

private theorem uStepsSortInv {env : IndEnv} {sig : Sig} {Γ : List CtxEntry}
    {l : XingLevel} {u : UTm} (h : USteps env sig Γ (.sort l) u) : u = .sort l := by
  have aux : ∀ {a b : UTm}, USteps env sig Γ a b → a = .sort l → b = .sort l := by
    intro a b hab; induction hab with
    | refl _ => intro ha; exact ha
    | step hs _ _ => intro ha; rw [ha] at hs; cases hs
  exact aux h rfl

private theorem uStepsIndInv {env : IndEnv} {sig : Sig} {Γ : List CtxEntry}
    {tag : Nat} {ls : List XingLevel} {u : UTm} (h : USteps env sig Γ (.ind tag ls) u) :
    u = .ind tag ls := by
  have aux : ∀ {a b : UTm}, USteps env sig Γ a b → a = .ind tag ls → b = .ind tag ls := by
    intro a b hab; induction hab with
    | refl _ => intro ha; exact ha
    | step hs _ _ => intro ha; rw [ha] at hs; cases hs
  exact aux h rfl

private theorem lookupValBindIrrel :
    ∀ (P Q : List CtxEntry) (A B : UTm) (k : Nat),
      lookupVal (P ++ .bind A :: Q) k = lookupVal (P ++ .bind B :: Q) k
  | [], _, _, _, 0 => rfl
  | [], _, _, _, _ + 1 => rfl
  | .bind _ :: _, _, _, _, 0 => rfl
  | .defn _ _ :: _, _, _, _, 0 => rfl
  | .bind _ :: P, Q, A, B, k + 1 => congrArg (Option.map (shift 1 0)) (lookupValBindIrrel P Q A B k)
  | .defn _ _ :: P, Q, A, B, k + 1 => congrArg (Option.map (shift 1 0)) (lookupValBindIrrel P Q A B k)

mutual
  private theorem uStepBindIrrelAux {env : IndEnv} {sig : Sig} :
      ∀ {Γ : List CtxEntry} {t t' : UTm}, UStep env sig Γ t t' →
        ∀ (P Q : List CtxEntry) (A B : UTm), Γ = P ++ .bind A :: Q →
          UStep env sig (P ++ .bind B :: Q) t t'
    | _, _, _, .beta _ dom body arg, _, _, _, _, _ => .beta _ dom body arg
    | _, _, _, .zeta _ ty val body, _, _, _, _, _ => .zeta _ ty val body
    | _, _, _, .deltaLocal _ k val hk, P, Q, A, B, hΓ => by
      rw [hΓ, lookupValBindIrrel P Q A B k] at hk
      exact .deltaLocal _ k val hk
    | _, _, _, .deltaConst _ id ls d hd hlen, _, _, _, _, _ => .deltaConst _ id ls d hd hlen
    | _, _, _, .iota _ tag ci ml lvls clvls m mins args spec hspec hlen hci, _, _, _, _, _ =>
      .iota _ tag ci ml lvls clvls m mins args spec hspec hlen hci
    | _, _, _, .piDom hs, P, Q, A, B, hΓ => .piDom (uStepBindIrrelAux hs P Q A B hΓ)
    | _, _, _, .piCod hs, P, Q, A, B, hΓ =>
      .piCod (uStepBindIrrelAux hs (.bind _ :: P) Q A B (congrArg (List.cons _) hΓ))
    | _, _, _, .lamDom hs, P, Q, A, B, hΓ => .lamDom (uStepBindIrrelAux hs P Q A B hΓ)
    | _, _, _, .lamBody hs, P, Q, A, B, hΓ =>
      .lamBody (uStepBindIrrelAux hs (.bind _ :: P) Q A B (congrArg (List.cons _) hΓ))
    | _, _, _, .appFun hs, P, Q, A, B, hΓ => .appFun (uStepBindIrrelAux hs P Q A B hΓ)
    | _, _, _, .appArg hs, P, Q, A, B, hΓ => .appArg (uStepBindIrrelAux hs P Q A B hΓ)
    | _, _, _, .letTy hs, P, Q, A, B, hΓ => .letTy (uStepBindIrrelAux hs P Q A B hΓ)
    | _, _, _, .letVal hs, P, Q, A, B, hΓ => .letVal (uStepBindIrrelAux hs P Q A B hΓ)
    | _, _, _, .letBody hs, P, Q, A, B, hΓ =>
      .letBody (uStepBindIrrelAux hs (.defn _ _ :: P) Q A B (congrArg (List.cons _) hΓ))
    | _, _, _, .fixTy hs, P, Q, A, B, hΓ => .fixTy (uStepBindIrrelAux hs P Q A B hΓ)
    | _, _, _, .fixBody hs, P, Q, A, B, hΓ =>
      .fixBody (uStepBindIrrelAux hs (.bind _ :: P) Q A B (congrArg (List.cons _) hΓ))
    | _, _, _, .ctorArgs hs, P, Q, A, B, hΓ => .ctorArgs (uStepListBindIrrelAux hs P Q A B hΓ)
    | _, _, _, .recMotive hs, P, Q, A, B, hΓ => .recMotive (uStepBindIrrelAux hs P Q A B hΓ)
    | _, _, _, .recMinors hs, P, Q, A, B, hΓ => .recMinors (uStepListBindIrrelAux hs P Q A B hΓ)
    | _, _, _, .recMajor hs, P, Q, A, B, hΓ => .recMajor (uStepBindIrrelAux hs P Q A B hΓ)

  private theorem uStepListBindIrrelAux {env : IndEnv} {sig : Sig} :
      ∀ {Γ : List CtxEntry} {xs xs' : List UTm}, UStepList env sig Γ xs xs' →
        ∀ (P Q : List CtxEntry) (A B : UTm), Γ = P ++ .bind A :: Q →
          UStepList env sig (P ++ .bind B :: Q) xs xs'
    | _, _, _, .head hs, P, Q, A, B, hΓ => .head (uStepBindIrrelAux hs P Q A B hΓ)
    | _, _, _, .tail hs, P, Q, A, B, hΓ => .tail (uStepListBindIrrelAux hs P Q A B hΓ)
end

private theorem uStepsBindIrrel {env : IndEnv} {sig : Sig} {Γ : List CtxEntry}
    {A B t t' : UTm} (h : USteps env sig (.bind A :: Γ) t t') :
    USteps env sig (.bind B :: Γ) t t' := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (uStepBindIrrelAux hs [] Γ A B rfl) ih

theorem uConvBindIrrel {env : IndEnv} {sig : Sig} {Γ : List CtxEntry}
    {A B t t' : UTm} (h : UConv env sig (.bind A :: Γ) t t') :
    UConv env sig (.bind B :: Γ) t t' := by
  induction h with
  | refl t => exact .refl t
  | step hs => exact .step (uStepBindIrrelAux hs [] Γ A B rfl)
  | level hl => exact .level hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

private theorem uStepsPiInv {env : IndEnv} {sig : Sig} {Γ : List CtxEntry}
    {A B u : UTm} (h : USteps env sig Γ (.pi A B) u) :
    ∃ A' B', u = .pi A' B' ∧ USteps env sig Γ A A' ∧ USteps env sig (.bind A :: Γ) B B' := by
  have aux : ∀ {a b : UTm}, USteps env sig Γ a b →
      ∀ X Y, a = .pi X Y → ∃ X' Y', b = .pi X' Y' ∧ USteps env sig Γ X X' ∧ USteps env sig (.bind X :: Γ) Y Y' := by
    intro a b hab; induction hab with
    | refl _ => intro X Y ha; exact ⟨X, Y, ha, .refl X, .refl Y⟩
    | step hs _ ih =>
      intro X Y ha; rw [ha] at hs
      cases hs with
      | piDom hd =>
        have ⟨X', Y', heq, hX', hY'⟩ := ih _ _ rfl
        exact ⟨X', Y', heq, .step hd hX', uStepsBindIrrel hY'⟩
      | piCod hc =>
        have ⟨X', Y', heq, hX', hY'⟩ := ih _ _ rfl
        exact ⟨X', Y', heq, hX', .step hc hY'⟩
  exact aux h A B rfl

/-- **`Pi` injectivity under `UConv`.** -/
theorem uConvPiInj {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env)
    {Γ : List CtxEntry} {A₁ A₂ B₁ B₂ : UTm}
    (h : UConv env sig Γ (.pi A₁ B₁) (.pi A₂ B₂)) :
    UConv env sig Γ A₁ A₂ ∧ UConv env sig (.bind A₁ :: Γ) B₁ B₂ := by
  have ⟨_, _, h1, h2, heq⟩ := uConvChurchRosser hc he h
  have ⟨A₁', B₁', he1, hA1, hB1⟩ := uStepsPiInv h1
  have ⟨A₂', B₂', he2, hA2, hB2⟩ := uStepsPiInv h2
  rw [he1, he2] at heq
  cases heq with
  | pi hAe hBe =>
    refine ⟨.trans (uConvOfSteps hA1) (.trans (.level hAe) (.symm (uConvOfSteps hA2))), ?_⟩
    exact .trans (uConvOfSteps hB1) (.trans (.level hBe) (.symm (uConvBindIrrel (uConvOfSteps hB2))))

theorem uConvPiNotSort {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env)
    {Γ : List CtxEntry} {A B : UTm} {l : XingLevel}
    (h : UConv env sig Γ (.pi A B) (.sort l)) : False := by
  have ⟨_, _, h1, h2, heq⟩ := uConvChurchRosser hc he h
  have ⟨_, _, he1, _, _⟩ := uStepsPiInv h1
  rw [he1, uStepsSortInv h2] at heq
  cases heq

theorem uConvPi {env : IndEnv} {sig : Sig} {Γ : List CtxEntry} {A₁ A₂ B₁ B₂ : UTm}
    (hA : UConv env sig Γ A₁ A₂) (hB : UConv env sig (.bind A₁ :: Γ) B₁ B₂) :
    UConv env sig Γ (.pi A₁ B₁) (.pi A₂ B₂) := by
  have liftA : ∀ {x y : UTm}, UConv env sig Γ x y → UConv env sig Γ (.pi x B₂) (.pi y B₂) := by
    intro x y h; induction h with
    | refl _ => exact .refl _
    | step hs => exact .step (.piDom hs)
    | level hl => exact .level (.pi hl (termLevelEqRefl _))
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  have liftB : ∀ {x y : UTm}, UConv env sig (.bind A₁ :: Γ) x y →
      UConv env sig Γ (.pi A₁ x) (.pi A₁ y) := by
    intro x y h; induction h with
    | refl _ => exact .refl _
    | step hs => exact .step (.piCod hs)
    | level hl => exact .level (.pi (termLevelEqRefl _) hl)
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  exact .trans (liftB hB) (liftA hA)

theorem uConvApp {env : IndEnv} {sig : Sig} {Γ : List CtxEntry} {f₁ f₂ a₁ a₂ : UTm}
    (hf : UConv env sig Γ f₁ f₂) (ha : UConv env sig Γ a₁ a₂) :
    UConv env sig Γ (.app f₁ a₁) (.app f₂ a₂) := by
  have liftF : ∀ {x y : UTm}, UConv env sig Γ x y → UConv env sig Γ (.app x a₁) (.app y a₁) := by
    intro x y h; induction h with
    | refl _ => exact .refl _
    | step hs => exact .step (.appFun hs)
    | level hl => exact .level (.app hl (termLevelEqRefl _))
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  have liftA : ∀ {x y : UTm}, UConv env sig Γ x y → UConv env sig Γ (.app f₂ x) (.app f₂ y) := by
    intro x y h; induction h with
    | refl _ => exact .refl _
    | step hs => exact .step (.appArg hs)
    | level hl => exact .level (.app (termLevelEqRefl _) hl)
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  exact .trans (liftF hf) (liftA ha)

theorem uConvShiftInsert {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env)
    (Γ₁ Γ₂ : List CtxEntry) (e : CtxEntry) {a b : UTm}
    (h : UConv env sig (Γ₁ ++ Γ₂) a b) :
    UConv env sig (shiftCtx 1 Γ₁ ++ e :: Γ₂) (shift 1 Γ₁.length a) (shift 1 Γ₁.length b) := by
  induction h with
  | refl t => exact .refl _
  | step hs => exact uConvOfSteps (uStepsOfParStep (uParStepShiftInsert hc he Γ₁ Γ₂ e (uParStepOfStep hs)))
  | level hl => exact .level (termLevelEqShift 1 Γ₁.length hl)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem uConvShiftHead {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env)
    (Γ : List CtxEntry) (e : CtxEntry) {a b : UTm}
    (h : UConv env sig Γ a b) : UConv env sig (e :: Γ) (shift 1 0 a) (shift 1 0 b) :=
  uConvShiftInsert hc he [] Γ e h

theorem uConvSubstAux {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env)
    (P Q : List CtxEntry) (e : CtxEntry) {s a b : UTm}
    (hmatch : EntrySubstMatch e s)
    (h : UConv env sig (P ++ e :: Q) a b) :
    UConv env sig (substCtx s P ++ Q)
      (substAt P.length (shift P.length 0 s) a) (substAt P.length (shift P.length 0 s) b) := by
  induction h with
  | refl t => exact .refl _
  | step hs =>
    exact uConvOfSteps (uStepsOfParStep
      (uParStepSubstAux hc he (uParStepOfStep hs) P Q e rfl hmatch (uParStepRefl Q s)))
  | level hl => exact .level (termLevelEqSubst P.length (termLevelEqRefl _) hl)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem uConvSubstTopBind {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env)
    {Γ : List CtxEntry} {dom s₁ s₂ a b : UTm}
    (hs : UConv env sig Γ s₁ s₂) (hab : UConv env sig (.bind dom :: Γ) a b) :
    UConv env sig Γ (substAt 0 s₁ a) (substAt 0 s₂ b) := by
  have h1 : UConv env sig Γ (substAt 0 (shift 0 0 s₁) a) (substAt 0 (shift 0 0 s₁) b) :=
    uConvSubstAux hc he [] Γ (.bind dom) trivial hab
  rw [shiftZero 0 s₁] at h1
  have h2 : ∀ {x y : UTm}, UConv env sig Γ x y → UConv env sig Γ (substAt 0 x b) (substAt 0 y b) := by
    intro x y hxy; induction hxy with
    | refl _ => exact .refl _
    | step hst =>
      exact uConvOfSteps (uStepsOfParStep (uParStepSubstTopBind hc he (dom := dom) (uParStepRefl _ b) (uParStepOfStep hst)))
    | level hl => exact .level (termLevelEqSubst 0 hl (termLevelEqRefl b))
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  exact .trans h1 (h2 hs)

theorem uConvSubstTopDefn {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env)
    {Γ : List CtxEntry} {ty s a b : UTm}
    (hab : UConv env sig (.defn ty s :: Γ) a b) :
    UConv env sig Γ (substAt 0 s a) (substAt 0 s b) := by
  have h : UConv env sig Γ (substAt 0 (shift 0 0 s) a) (substAt 0 (shift 0 0 s) b) :=
    uConvSubstAux hc he [] Γ (.defn ty s) rfl hab
  rw [shiftZero 0 s] at h; exact h

mutual
  private theorem termLevelEqInstUnivMap (sub : Nat → XingLevel) :
      ∀ {x y : UTm}, TermLevelEq x y → TermLevelEq (instUnivTm sub x) (instUnivTm sub y)
    | _, _, .var k => .var k
    | _, _, .sort hl => .sort (fun val => by
      rw [instLevelEval val sub _, instLevelEval val sub _]; exact hl _)
    | _, _, .const id hls => .const id (levelListEqMap sub hls)
    | _, _, .ind tag hls => .ind tag (levelListEqMap sub hls)
    | _, _, .pi ha hb => .pi (termLevelEqInstUnivMap sub ha) (termLevelEqInstUnivMap sub hb)
    | _, _, .lam ha hb => .lam (termLevelEqInstUnivMap sub ha) (termLevelEqInstUnivMap sub hb)
    | _, _, .app hf ha => .app (termLevelEqInstUnivMap sub hf) (termLevelEqInstUnivMap sub ha)
    | _, _, .letBind ht hv hb =>
      .letBind (termLevelEqInstUnivMap sub ht) (termLevelEqInstUnivMap sub hv) (termLevelEqInstUnivMap sub hb)
    | _, _, .fix ht hb => .fix (termLevelEqInstUnivMap sub ht) (termLevelEqInstUnivMap sub hb)
    | _, _, .ctor tag ci hls hargs =>
      .ctor tag ci (levelListEqMap sub hls) (termListLevelEqInstUnivMap sub hargs)
    | _, _, .recTm tag hml hls hm hms hmaj =>
      .recTm tag (fun val => by
        rw [instLevelEval val sub _, instLevelEval val sub _]; exact hml _)
        (levelListEqMap sub hls)
        (termLevelEqInstUnivMap sub hm)
        (termListLevelEqInstUnivMap sub hms)
        (termLevelEqInstUnivMap sub hmaj)

  private theorem termListLevelEqInstUnivMap (sub : Nat → XingLevel) :
      ∀ {xs ys : List UTm}, TermListLevelEq xs ys →
        TermListLevelEq (instUnivList sub xs) (instUnivList sub ys)
    | _, _, .nil => .nil
    | _, _, .cons h hs => .cons (termLevelEqInstUnivMap sub h) (termListLevelEqInstUnivMap sub hs)
end

theorem uConvInstUniv {env : IndEnv} {sig : Sig} (sub : Nat → XingLevel)
    {Γ : List CtxEntry} {a b : UTm} (h : UConv env sig Γ a b) :
    UConv env sig (instUnivCtx sub Γ) (instUnivTm sub a) (instUnivTm sub b) := by
  induction h with
  | refl t => exact .refl _
  | step hs => exact uConvOfSteps (uStepsOfParStep (uParStepInstUniv sub (uParStepOfStep hs)))
  | level hl => exact .level (termLevelEqInstUnivMap sub hl)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

private theorem uConvShiftMany {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env) :
    ∀ (P : List CtxEntry) {Γ : List CtxEntry} {a b : UTm},
      UConv env sig Γ a b →
      UConv env sig (P ++ Γ) (shift P.length 0 a) (shift P.length 0 b)
  | [], _, _, _, h => by
    change UConv env sig _ (shift 0 0 _) (shift 0 0 _)
    rw [shiftZero 0 _, shiftZero 0 _]; exact h
  | e :: P, _, _, _, h => by
    have ih := uConvShiftMany hc he P h
    have hs := uConvShiftHead hc he (P ++ _) e ih
    rw [shiftAdd P.length 1 0 _, shiftAdd P.length 1 0 _] at hs
    exact hs

private theorem lookupValDefnConv :
    ∀ (P Q : List CtxEntry) (A₁ A₂ v₁ v₂ : UTm) (k : Nat),
      k ≠ P.length →
      lookupVal (P ++ .defn A₁ v₁ :: Q) k = lookupVal (P ++ .defn A₂ v₂ :: Q) k
  | [], _, _, _, _, _, 0, hne => absurd rfl hne
  | [], _, _, _, _, _, _ + 1, _ => rfl
  | .bind _ :: _, _, _, _, _, _, 0, _ => rfl
  | .defn _ _ :: _, _, _, _, _, _, 0, _ => rfl
  | .bind _ :: P, Q, A₁, A₂, v₁, v₂, k + 1, hne =>
    congrArg (Option.map (shift 1 0))
      (lookupValDefnConv P Q A₁ A₂ v₁ v₂ k (fun heq => hne (congrArg Nat.succ heq)))
  | .defn _ _ :: P, Q, A₁, A₂, v₁, v₂, k + 1, hne =>
    congrArg (Option.map (shift 1 0))
      (lookupValDefnConv P Q A₁ A₂ v₁ v₂ k (fun heq => hne (congrArg Nat.succ heq)))

private theorem uConvLift {env : IndEnv} {sig : Sig} {Γ₁ Γ₂ : List CtxEntry}
    (f : UTm → UTm)
    (hstep : ∀ {x y : UTm}, UStep env sig Γ₁ x y → UStep env sig Γ₂ (f x) (f y))
    (hlev : ∀ {x y : UTm}, TermLevelEq x y → TermLevelEq (f x) (f y))
    {a b : UTm} (h : UConv env sig Γ₁ a b) : UConv env sig Γ₂ (f a) (f b) := by
  induction h with
  | refl t => exact .refl (f t)
  | step hs => exact .step (hstep hs)
  | level hl => exact .level (hlev hl)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

mutual
  private theorem uStepDefnConvAux {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env) :
      ∀ {Γ : List CtxEntry} {t t' : UTm}, UStep env sig Γ t t' →
        ∀ (P Q : List CtxEntry) (A₁ A₂ v₁ v₂ : UTm),
          Γ = P ++ .defn A₁ v₁ :: Q → UConv env sig Q v₁ v₂ →
          UConv env sig (P ++ .defn A₂ v₂ :: Q) t t'
    | _, _, _, .beta _ _ _ _, _, _, _, _, _, _, _, _ => .step (.beta _ _ _ _)
    | _, _, _, .zeta _ _ _ _, _, _, _, _, _, _, _, _ => .step (.zeta _ _ _ _)
    | _, _, _, .deltaLocal _ k val hk, P, Q, A₁, A₂, v₁, v₂, hΓ, hv => by
      rw [hΓ] at hk
      cases hcmp : natCmp k P.length with
      | lt =>
        have hne : k ≠ P.length := fun heq => by
          have := natCmpOfEq heq; rw [hcmp] at this; exact NatCmp.noConfusion this
        rw [lookupValDefnConv P Q A₁ A₂ v₁ v₂ k hne] at hk
        exact .step (.deltaLocal _ k val hk)
      | gt =>
        have hne : k ≠ P.length := fun heq => by
          have := natCmpOfEq heq; rw [hcmp] at this; exact NatCmp.noConfusion this
        rw [lookupValDefnConv P Q A₁ A₂ v₁ v₂ k hne] at hk
        exact .step (.deltaLocal _ k val hk)
      | eq =>
        have heq : k = P.length := natCmpEqSpec hcmp
        rw [heq] at hk ⊢
        rw [lookupValSubstEqDefn P Q A₁ v₁] at hk
        have hveq : shift (P.length + 1) 0 v₁ = val := Option.some.inj hk
        have hstep2 : UStep env sig (P ++ .defn A₂ v₂ :: Q) (.var P.length) (shift (P.length + 1) 0 v₂) :=
          .deltaLocal _ P.length _ (lookupValSubstEqDefn P Q A₂ v₂)
        have hconv := uConvShiftMany hc he (P ++ [.defn A₂ v₂]) (.symm hv)
        rw [listAppendAssoc, listLengthAppend] at hconv
        rw [← hveq]
        exact .trans (.step hstep2) hconv
    | _, _, _, .deltaConst _ id ls d hd hlen, _, _, _, _, _, _, _, _ =>
      .step (.deltaConst _ id ls d hd hlen)
    | _, _, _, .iota _ tag ci ml lvls clvls m mins args spec hspec hlen hci, _, _, _, _, _, _, _, _ =>
      .step (.iota _ tag ci ml lvls clvls m mins args spec hspec hlen hci)
    | _, _, _, .piDom hs, P, Q, A₁, A₂, v₁, v₂, hΓ, hv =>
      uConvPi (uStepDefnConvAux hc he hs P Q A₁ A₂ v₁ v₂ hΓ hv) (.refl _)
    | _, _, _, .piCod hs, P, Q, A₁, A₂, v₁, v₂, hΓ, hv =>
      uConvPi (.refl _) (uStepDefnConvAux hc he hs (.bind _ :: P) Q A₁ A₂ v₁ v₂ (congrArg (List.cons _) hΓ) hv)
    | _, _, _, .lamDom hs, P, Q, A₁, A₂, v₁, v₂, hΓ, hv =>
      uConvLift (fun x => .lam x _) (fun h => .lamDom h) (fun hl => .lam hl (termLevelEqRefl _))
        (uStepDefnConvAux hc he hs P Q A₁ A₂ v₁ v₂ hΓ hv)
    | _, _, _, .lamBody hs, P, Q, A₁, A₂, v₁, v₂, hΓ, hv =>
      uConvLift (fun x => .lam _ x) (fun h => .lamBody h) (fun hl => .lam (termLevelEqRefl _) hl)
        (uStepDefnConvAux hc he hs (.bind _ :: P) Q A₁ A₂ v₁ v₂ (congrArg (List.cons _) hΓ) hv)
    | _, _, _, .appFun hs, P, Q, A₁, A₂, v₁, v₂, hΓ, hv =>
      uConvApp (uStepDefnConvAux hc he hs P Q A₁ A₂ v₁ v₂ hΓ hv) (.refl _)
    | _, _, _, .appArg hs, P, Q, A₁, A₂, v₁, v₂, hΓ, hv =>
      uConvApp (.refl _) (uStepDefnConvAux hc he hs P Q A₁ A₂ v₁ v₂ hΓ hv)
    | _, _, _, .letTy hs, P, Q, A₁, A₂, v₁, v₂, hΓ, hv =>
      uConvLift (fun x => .letBind x _ _) (fun h => .letTy h)
        (fun hl => .letBind hl (termLevelEqRefl _) (termLevelEqRefl _))
        (uStepDefnConvAux hc he hs P Q A₁ A₂ v₁ v₂ hΓ hv)
    | _, _, _, .letVal hs, P, Q, A₁, A₂, v₁, v₂, hΓ, hv =>
      uConvLift (fun x => .letBind _ x _) (fun h => .letVal h)
        (fun hl => .letBind (termLevelEqRefl _) hl (termLevelEqRefl _))
        (uStepDefnConvAux hc he hs P Q A₁ A₂ v₁ v₂ hΓ hv)
    | _, _, _, .letBody hs, P, Q, A₁, A₂, v₁, v₂, hΓ, hv =>
      uConvLift (fun x => .letBind _ _ x) (fun h => .letBody h)
        (fun hl => .letBind (termLevelEqRefl _) (termLevelEqRefl _) hl)
        (uStepDefnConvAux hc he hs (.defn _ _ :: P) Q A₁ A₂ v₁ v₂ (congrArg (List.cons _) hΓ) hv)
    | _, _, _, .fixTy hs, P, Q, A₁, A₂, v₁, v₂, hΓ, hv =>
      uConvLift (fun x => .fix x _) (fun h => .fixTy h) (fun hl => .fix hl (termLevelEqRefl _))
        (uStepDefnConvAux hc he hs P Q A₁ A₂ v₁ v₂ hΓ hv)
    | _, _, _, .fixBody hs, P, Q, A₁, A₂, v₁, v₂, hΓ, hv =>
      uConvLift (fun x => .fix _ x) (fun h => .fixBody h) (fun hl => .fix (termLevelEqRefl _) hl)
        (uStepDefnConvAux hc he hs (.bind _ :: P) Q A₁ A₂ v₁ v₂ (congrArg (List.cons _) hΓ) hv)
    | _, _, _, .ctorArgs hs, P, Q, A₁, A₂, v₁, v₂, hΓ, hv =>
      uStepListDefnConvAux hc he hs P Q A₁ A₂ v₁ v₂ hΓ hv (UTm.ctor _ _ _) (fun h => .ctorArgs h)
        (fun hl => .ctor _ _ (levelListEqRefl _) hl)
    | _, _, _, .recMotive hs, P, Q, A₁, A₂, v₁, v₂, hΓ, hv =>
      uConvLift (fun x => .recTm _ _ _ x _ _) (fun h => .recMotive h)
        (fun hl => .recTm _ (levelEqRefl _) (levelListEqRefl _) hl (termListLevelEqRefl _) (termLevelEqRefl _))
        (uStepDefnConvAux hc he hs P Q A₁ A₂ v₁ v₂ hΓ hv)
    | _, _, _, .recMinors hs, P, Q, A₁, A₂, v₁, v₂, hΓ, hv =>
      uStepListDefnConvAux hc he hs P Q A₁ A₂ v₁ v₂ hΓ hv (fun ms => .recTm _ _ _ _ ms _)
        (fun h => .recMinors h)
        (fun hl => .recTm _ (levelEqRefl _) (levelListEqRefl _) (termLevelEqRefl _) hl (termLevelEqRefl _))
    | _, _, _, .recMajor hs, P, Q, A₁, A₂, v₁, v₂, hΓ, hv =>
      uConvLift (fun x => .recTm _ _ _ _ _ x) (fun h => .recMajor h)
        (fun hl => .recTm _ (levelEqRefl _) (levelListEqRefl _) (termLevelEqRefl _) (termListLevelEqRefl _) hl)
        (uStepDefnConvAux hc he hs P Q A₁ A₂ v₁ v₂ hΓ hv)

  private theorem uStepListDefnConvAux {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env) :
      ∀ {Γ : List CtxEntry} {xs xs' : List UTm}, UStepList env sig Γ xs xs' →
        ∀ (P Q : List CtxEntry) (A₁ A₂ v₁ v₂ : UTm),
          Γ = P ++ .defn A₁ v₁ :: Q → UConv env sig Q v₁ v₂ →
          ∀ (f : List UTm → UTm),
            (∀ {a b}, UStepList env sig (P ++ .defn A₂ v₂ :: Q) a b →
              UStep env sig (P ++ .defn A₂ v₂ :: Q) (f a) (f b)) →
            (∀ {a b}, TermListLevelEq a b → TermLevelEq (f a) (f b)) →
            UConv env sig (P ++ .defn A₂ v₂ :: Q) (f xs) (f xs')
    | _, _, _, .head hs, P, Q, A₁, A₂, v₁, v₂, hΓ, hv, f, hf, hfl =>
      uConvLift (fun x => f (x :: _)) (fun h => hf (.head h))
        (fun hl => hfl (.cons hl (termListLevelEqRefl _)))
        (uStepDefnConvAux hc he hs P Q A₁ A₂ v₁ v₂ hΓ hv)
    | _, _, _, .tail hs, P, Q, A₁, A₂, v₁, v₂, hΓ, hv, f, hf, hfl =>
      uStepListDefnConvAux hc he hs P Q A₁ A₂ v₁ v₂ hΓ hv (fun ts => f (_ :: ts))
        (fun h => hf (.tail h)) (fun hl => hfl (.cons (termLevelEqRefl _) hl))
end

theorem uConvDefnConv {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env)
    (P Q : List CtxEntry) (A₁ A₂ v₁ v₂ : UTm) {a b : UTm}
    (hv : UConv env sig Q v₁ v₂)
    (h : UConv env sig (P ++ .defn A₁ v₁ :: Q) a b) :
    UConv env sig (P ++ .defn A₂ v₂ :: Q) a b := by
  induction h with
  | refl t => exact .refl t
  | step hs => exact uStepDefnConvAux hc he hs P Q A₁ A₂ v₁ v₂ rfl hv
  | level hl => exact .level hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

private theorem uStepsCtorInv {env : IndEnv} {sig : Sig} {Γ : List CtxEntry}
    {tag ci : Nat} {ls : List XingLevel} {args : List UTm} {u : UTm}
    (h : USteps env sig Γ (.ctor tag ci ls args) u) :
    ∃ args', u = .ctor tag ci ls args' := by
  have aux : ∀ {a b : UTm}, USteps env sig Γ a b →
      ∀ xs, a = .ctor tag ci ls xs → ∃ ys, b = .ctor tag ci ls ys := by
    intro a b hab; induction hab with
    | refl _ => intro xs ha; exact ⟨xs, ha⟩
    | step hs _ ih =>
      intro xs ha; rw [ha] at hs
      cases hs with | ctorArgs _ => exact ih _ rfl
  exact aux h args rfl

/-- **`Sort` injectivity modulo `LevelEq`.** -/
theorem uConvSortInj {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env)
    {Γ : List CtxEntry} {l₁ l₂ : XingLevel}
    (h : UConv env sig Γ (.sort l₁) (.sort l₂)) : LevelEq l₁ l₂ := by
  have ⟨_, _, h1, h2, heq⟩ := uConvChurchRosser hc he h
  rw [uStepsSortInv h1, uStepsSortInv h2] at heq
  cases heq with | sort hl => exact hl

/-- **`Ind` injectivity (nominal tag + universe level list).** -/
theorem uConvIndInj {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env)
    {Γ : List CtxEntry} {t₁ t₂ : Nat} {l₁ l₂ : List XingLevel}
    (h : UConv env sig Γ (.ind t₁ l₁) (.ind t₂ l₂)) : t₁ = t₂ ∧ LevelListEq l₁ l₂ := by
  have ⟨_, _, h1, h2, heq⟩ := uConvChurchRosser hc he h
  rw [uStepsIndInv h1, uStepsIndInv h2] at heq
  cases heq with | ind _ hl => exact ⟨rfl, hl⟩

/-- **`Ctor` injectivity (nominal tag + constructor index + universe level list).** -/
theorem uConvCtorInj {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env)
    {Γ : List CtxEntry} {t₁ t₂ c₁ c₂ : Nat} {l₁ l₂ : List XingLevel} {a₁ a₂ : List UTm}
    (h : UConv env sig Γ (.ctor t₁ c₁ l₁ a₁) (.ctor t₂ c₂ l₂ a₂)) :
    t₁ = t₂ ∧ c₁ = c₂ ∧ LevelListEq l₁ l₂ := by
  have ⟨_, _, h1, h2, heq⟩ := uConvChurchRosser hc he h
  have ⟨_, he1⟩ := uStepsCtorInv h1
  have ⟨_, he2⟩ := uStepsCtorInv h2
  rw [he1, he2] at heq
  cases heq with | ctor _ _ hl _ => exact ⟨rfl, rfl, hl⟩

/-! ## 9. Unified Dependent Typing (`UHasType`), Structural Laws & Subject Reduction -/

/-- Recursive IH domain for field argument `x` under motive `motive`. -/
def ihDomain (motive : UTm) (tag : Nat) (lvls : List XingLevel) (f : FieldSpec) (x : UTm) : Option UTm :=
  match f with
  | .nonRec _ _ => none
  | .directRec => some (.app motive x)
  | .posArrow doms _ =>
    let k := doms.length
    some (mkPis (instUnivList (levelAt lvls) doms)
      (.app (shift k 0 motive) (mkApps (shift k 0 x) (revVars k))))

def shiftPairs (d c : Nat) : List (FieldSpec × UTm) → List (FieldSpec × UTm)
  | [] => []
  | (f, x) :: rest => (f, shift d c x) :: shiftPairs d c rest

def substPairs (j : Nat) (s : UTm) : List (FieldSpec × UTm) → List (FieldSpec × UTm)
  | [] => []
  | (f, x) :: rest => (f, substAt j s x) :: substPairs j s rest

def instUnivPairs (sub : Nat → XingLevel) : List (FieldSpec × UTm) → List (FieldSpec × UTm)
  | [] => []
  | (f, x) :: rest => (f, instUnivTm sub x) :: instUnivPairs sub rest

theorem shiftPairsLen (d c : Nat) :
    ∀ ps : List (FieldSpec × UTm), (shiftPairs d c ps).length = ps.length
  | [] => rfl
  | (_, _) :: ps => congrArg Nat.succ (shiftPairsLen d c ps)

private def mkIhPisGo (tag : Nat) (lvls : List XingLevel) :
    Nat → UTm → List (FieldSpec × UTm) → UTm → UTm
  | 0, _, _, ret => ret
  | _ + 1, _, [], ret => ret
  | n + 1, motive, (f, x) :: rest, ret =>
    match ihDomain motive tag lvls f x with
    | none => mkIhPisGo tag lvls n motive rest ret
    | some dom => .pi dom (mkIhPisGo tag lvls n (shift 1 0 motive) (shiftPairs 1 0 rest) (shift 1 0 ret))

/-- Build nested Π-binders for all recursive inductive hypotheses. -/
def mkIhPis (tag : Nat) (lvls : List XingLevel) (motive : UTm)
    (ps : List (FieldSpec × UTm)) (ret : UTm) : UTm :=
  mkIhPisGo tag lvls ps.length motive ps ret

theorem mkIhPisNil (tag : Nat) (lvls : List XingLevel) (motive ret : UTm) :
    mkIhPis tag lvls motive [] ret = ret := rfl

theorem mkIhPisCons (tag : Nat) (lvls : List XingLevel) (motive : UTm)
    (f : FieldSpec) (x : UTm) (rest : List (FieldSpec × UTm)) (ret : UTm) :
    mkIhPis tag lvls motive ((f, x) :: rest) ret =
    (match ihDomain motive tag lvls f x with
      | none => mkIhPis tag lvls motive rest ret
      | some dom => .pi dom (mkIhPis tag lvls (shift 1 0 motive) (shiftPairs 1 0 rest) (shift 1 0 ret))) := by
  unfold mkIhPis
  dsimp only [List.length, mkIhPisGo]
  cases ihDomain motive tag lvls f x with
  | none => rfl
  | some _ => rw [shiftPairsLen]

def mkMinorTypeAux (tag ci : Nat) (lvls : List XingLevel) (motive : UTm)
    (acc : List (FieldSpec × UTm)) : List FieldSpec → UTm
  | [] =>
    let pairs := acc.reverse
    mkIhPis tag lvls motive pairs (.app motive (.ctor tag ci lvls (pairs.map Prod.snd)))
  | f :: fs =>
    .pi (fieldTm tag lvls f)
      (mkMinorTypeAux tag ci lvls (shift 1 0 motive) ((f, .var 0) :: shiftPairs 1 0 acc) fs)

/-- Dependent minor premise type for constructor `ci` of inductive `tag`. -/
def minorType (tag ci : Nat) (lvls : List XingLevel) (motive : UTm) (fields : List FieldSpec) : UTm :=
  mkMinorTypeAux tag ci lvls motive [] fields

/-- Gate on the motive level, given the entry's `largeElim` flag. Rust computes that flag from
    the declaration; here it is supplied with the entry, and `EnvWf` (`LargeElimOk`) requires that
    it be set only where Rust would set it. -/
def allowsMotive (entry : IndEntry) (motiveLvl : XingLevel) : Prop :=
  entry.largeElim = true ∨ levelIsAlwaysZero motiveLvl

theorem allowsMotiveInstUniv (entry : IndEntry) (sub : Nat → XingLevel) {ml : XingLevel}
    (h : allowsMotive entry ml) : allowsMotive entry (instLevel sub ml) :=
  match h with
  | .inl hTrue => .inl hTrue
  | .inr hZero => .inr (instLevelZeroPreserved sub hZero)

private def pairsFieldsClosed : List (FieldSpec × UTm) → Bool
  | [] => true
  | (f, _) :: rest => fieldSpecClosed f && pairsFieldsClosed rest

private theorem pairsFieldsClosedShift (d c : Nat) :
    ∀ ps : List (FieldSpec × UTm), pairsFieldsClosed (shiftPairs d c ps) = pairsFieldsClosed ps
  | [] => rfl
  | (f, _) :: ps => congrArg (fun b => fieldSpecClosed f && b) (pairsFieldsClosedShift d c ps)

private theorem pairsFieldsClosedAppend :
    ∀ ps qs : List (FieldSpec × UTm),
      pairsFieldsClosed (ps ++ qs) = (pairsFieldsClosed ps && pairsFieldsClosed qs)
  | [], qs => by
    show pairsFieldsClosed qs = (true && pairsFieldsClosed qs)
    cases pairsFieldsClosed qs <;> rfl
  | (f, _) :: ps, qs => by
    show (fieldSpecClosed f && pairsFieldsClosed (ps ++ qs)) =
      ((fieldSpecClosed f && pairsFieldsClosed ps) && pairsFieldsClosed qs)
    rw [pairsFieldsClosedAppend ps qs]
    cases fieldSpecClosed f <;> cases pairsFieldsClosed ps <;> cases pairsFieldsClosed qs <;> rfl

private theorem pairsFieldsClosedReverse :
    ∀ ps : List (FieldSpec × UTm), pairsFieldsClosed ps.reverse = pairsFieldsClosed ps
  | [] => rfl
  | (f, x) :: ps => by
    rw [listReverseConsClean, pairsFieldsClosedAppend, pairsFieldsClosedReverse ps]
    show (pairsFieldsClosed ps && (fieldSpecClosed f && true)) = (fieldSpecClosed f && pairsFieldsClosed ps)
    cases fieldSpecClosed f <;> cases pairsFieldsClosed ps <;> rfl

private theorem shiftPairsAdd (d₁ d₂ c : Nat) :
    ∀ ps : List (FieldSpec × UTm),
      shiftPairs d₂ c (shiftPairs d₁ c ps) = shiftPairs (d₁ + d₂) c ps
  | [] => rfl
  | (f, x) :: ps => congr2 List.cons (congrArg (Prod.mk f) (shiftAdd d₁ d₂ c x)) (shiftPairsAdd d₁ d₂ c ps)

private theorem shiftPairsShift (d₁ d₂ c₁ c₂ : Nat) (hle : c₁ ≤ c₂) :
    ∀ ps : List (FieldSpec × UTm),
      shiftPairs d₂ (c₂ + d₁) (shiftPairs d₁ c₁ ps) = shiftPairs d₁ c₁ (shiftPairs d₂ c₂ ps)
  | [] => rfl
  | (f, x) :: ps =>
    congr2 List.cons (congrArg (Prod.mk f) (shiftShift d₁ d₂ c₁ c₂ hle x))
      (shiftPairsShift d₁ d₂ c₁ c₂ hle ps)

private theorem substPairsShiftCancel (j : Nat) (s : UTm) :
    ∀ ps : List (FieldSpec × UTm), substPairs j s (shiftPairs 1 j ps) = ps
  | [] => rfl
  | (f, x) :: ps =>
    congr2 List.cons (congrArg (Prod.mk f) (substShiftCancel j s x)) (substPairsShiftCancel j s ps)

private theorem shiftPairsSubstLe (d c j : Nat) (hle : c ≤ j) (s : UTm) :
    ∀ ps : List (FieldSpec × UTm),
      shiftPairs d c (substPairs j s ps) = substPairs (j + d) (shift d c s) (shiftPairs d c ps)
  | [] => rfl
  | (f, x) :: ps =>
    congr2 List.cons (congrArg (Prod.mk f) (shiftSubstLe d c j hle s x))
      (shiftPairsSubstLe d c j hle s ps)

private theorem shiftPairsSubstGe (d c j : Nat) (hle : j ≤ c) (s : UTm) :
    ∀ ps : List (FieldSpec × UTm),
      shiftPairs d c (substPairs j s ps) = substPairs j (shift d c s) (shiftPairs d (c + 1) ps)
  | [] => rfl
  | (f, x) :: ps =>
    congr2 List.cons (congrArg (Prod.mk f) (shiftSubstGe d c j hle s x))
      (shiftPairsSubstGe d c j hle s ps)

private theorem shiftPairsMapSnd (d c : Nat) :
    ∀ ps : List (FieldSpec × UTm), (shiftPairs d c ps).map Prod.snd = shiftList d c (ps.map Prod.snd)
  | [] => rfl
  | (_, _) :: ps => congrArg (List.cons _) (shiftPairsMapSnd d c ps)

private theorem substPairsMapSnd (j : Nat) (s : UTm) :
    ∀ ps : List (FieldSpec × UTm), (substPairs j s ps).map Prod.snd = substAtList j s (ps.map Prod.snd)
  | [] => rfl
  | (_, _) :: ps => congrArg (List.cons _) (substPairsMapSnd j s ps)

private theorem instUnivPairsMapSnd (sub : Nat → XingLevel) :
    ∀ ps : List (FieldSpec × UTm), (instUnivPairs sub ps).map Prod.snd = instUnivList sub (ps.map Prod.snd)
  | [] => rfl
  | (_, _) :: ps => congrArg (List.cons _) (instUnivPairsMapSnd sub ps)

private theorem shiftPairsAppend (d c : Nat) :
    ∀ ps qs : List (FieldSpec × UTm), shiftPairs d c (ps ++ qs) = shiftPairs d c ps ++ shiftPairs d c qs
  | [], _ => rfl
  | _ :: ps, qs => congrArg (List.cons _) (shiftPairsAppend d c ps qs)

private theorem substPairsAppend (j : Nat) (s : UTm) :
    ∀ ps qs : List (FieldSpec × UTm), substPairs j s (ps ++ qs) = substPairs j s ps ++ substPairs j s qs
  | [], _ => rfl
  | _ :: ps, qs => congrArg (List.cons _) (substPairsAppend j s ps qs)

private theorem instUnivPairsAppend (sub : Nat → XingLevel) :
    ∀ ps qs : List (FieldSpec × UTm),
      instUnivPairs sub (ps ++ qs) = instUnivPairs sub ps ++ instUnivPairs sub qs
  | [], _ => rfl
  | _ :: ps, qs => congrArg (List.cons _) (instUnivPairsAppend sub ps qs)

private theorem shiftPairsReverse (d c : Nat) :
    ∀ ps : List (FieldSpec × UTm), shiftPairs d c ps.reverse = (shiftPairs d c ps).reverse
  | [] => rfl
  | (f, x) :: ps => by
    rw [listReverseConsClean, shiftPairsAppend, shiftPairsReverse d c ps]
    change (shiftPairs d c ps).reverse ++ [(f, shift d c x)] = ((f, shift d c x) :: shiftPairs d c ps).reverse
    rw [listReverseConsClean]

private theorem substPairsReverse (j : Nat) (s : UTm) :
    ∀ ps : List (FieldSpec × UTm), substPairs j s ps.reverse = (substPairs j s ps).reverse
  | [] => rfl
  | (f, x) :: ps => by
    rw [listReverseConsClean, substPairsAppend, substPairsReverse j s ps]
    change (substPairs j s ps).reverse ++ [(f, substAt j s x)] = ((f, substAt j s x) :: substPairs j s ps).reverse
    rw [listReverseConsClean]

private theorem instUnivPairsReverse (sub : Nat → XingLevel) :
    ∀ ps : List (FieldSpec × UTm), instUnivPairs sub ps.reverse = (instUnivPairs sub ps).reverse
  | [] => rfl
  | (f, x) :: ps => by
    rw [listReverseConsClean, instUnivPairsAppend, instUnivPairsReverse sub ps]
    change (instUnivPairs sub ps).reverse ++ [(f, instUnivTm sub x)] =
      ((f, instUnivTm sub x) :: instUnivPairs sub ps).reverse
    rw [listReverseConsClean]

private theorem instUnivShiftPairs (sub : Nat → XingLevel) (d c : Nat) :
    ∀ ps : List (FieldSpec × UTm),
      instUnivPairs sub (shiftPairs d c ps) = shiftPairs d c (instUnivPairs sub ps)
  | [] => rfl
  | (f, x) :: ps =>
    congr2 List.cons (congrArg (Prod.mk f) (instUnivShift sub d c x)) (instUnivShiftPairs sub d c ps)

private theorem instUnivPairsLen (sub : Nat → XingLevel) :
    ∀ ps : List (FieldSpec × UTm), (instUnivPairs sub ps).length = ps.length
  | [] => rfl
  | (_, _) :: ps => congrArg Nat.succ (instUnivPairsLen sub ps)

private theorem substPairsLen (j : Nat) (s : UTm) :
    ∀ ps : List (FieldSpec × UTm), (substPairs j s ps).length = ps.length
  | [] => rfl
  | (_, _) :: ps => congrArg Nat.succ (substPairsLen j s ps)

private theorem shiftIhDomainClosed (d c : Nat) (motive : UTm) (tag : Nat) (lvls : List XingLevel)
    (f : FieldSpec) (x : UTm) (hcl : fieldSpecClosed f = true) :
    (match ihDomain motive tag lvls f x with
      | none => none
      | some dom => some (shift d c dom)) =
    ihDomain (shift d c motive) tag lvls f (shift d c x) := by
  cases f with
  | nonRec _ _ => rfl
  | directRec => rfl
  | posArrow doms _ =>
    have hdoms : isClosedAtList c (instUnivList (levelAt lvls) doms) = true :=
      isClosedAtMonoList (Nat.zero_le c) _ (instUnivClosedList (levelAt lvls) 0 doms hcl)
    have hlen := instUnivListLen (levelAt lvls) doms
    have hm := shiftShift doms.length d 0 c (Nat.zero_le c) motive
    have hx := shiftShift doms.length d 0 c (Nat.zero_le c) x
    have hv := shiftRevVars d (c + doms.length) doms.length (Nat.le_add_left doms.length c)
    show some (shift d c (mkPis (instUnivList (levelAt lvls) doms)
        (.app (shift doms.length 0 motive) (mkApps (shift doms.length 0 x) (revVars doms.length))))) = _
    rw [shiftMkPisClosed d (instUnivList (levelAt lvls) doms) c _ hdoms, hlen]
    apply congrArg (fun t => some (mkPis (instUnivList (levelAt lvls) doms) t))
    change UTm.app (shift d (c + doms.length) (shift doms.length 0 motive))
        (shift d (c + doms.length) (mkApps (shift doms.length 0 x) (revVars doms.length))) = _
    rw [hm, shiftMkApps, hx, hv]

private theorem substIhDomainClosed (j : Nat) (s motive : UTm) (tag : Nat) (lvls : List XingLevel)
    (f : FieldSpec) (x : UTm) (hcl : fieldSpecClosed f = true) :
    (match ihDomain motive tag lvls f x with
      | none => none
      | some dom => some (substAt j s dom)) =
    ihDomain (substAt j s motive) tag lvls f (substAt j s x) := by
  cases f with
  | nonRec _ _ => rfl
  | directRec => rfl
  | posArrow doms _ =>
    have hdoms : isClosedAtList j (instUnivList (levelAt lvls) doms) = true :=
      isClosedAtMonoList (Nat.zero_le j) _ (instUnivClosedList (levelAt lvls) 0 doms hcl)
    have hlen := instUnivListLen (levelAt lvls) doms
    have hm := (shiftSubstLe doms.length 0 j (Nat.zero_le j) s motive).symm
    have hx := (shiftSubstLe doms.length 0 j (Nat.zero_le j) s x).symm
    have hv := substRevVars (j + doms.length) (shift doms.length 0 s) doms.length (Nat.le_add_left doms.length j)
    show some (substAt j s (mkPis (instUnivList (levelAt lvls) doms)
        (.app (shift doms.length 0 motive) (mkApps (shift doms.length 0 x) (revVars doms.length))))) = _
    rw [substMkPisClosed s (instUnivList (levelAt lvls) doms) j _ hdoms, hlen]
    apply congrArg (fun t => some (mkPis (instUnivList (levelAt lvls) doms) t))
    change UTm.app (substAt (j + doms.length) (shift doms.length 0 s) (shift doms.length 0 motive))
        (substAt (j + doms.length) (shift doms.length 0 s) (mkApps (shift doms.length 0 x) (revVars doms.length))) = _
    rw [hm, substMkApps, hx, hv]

private theorem instUnivIhDomain (sub : Nat → XingLevel) (motive : UTm) (tag : Nat)
    (lvls : List XingLevel) (f : FieldSpec) (x : UTm) :
    (match ihDomain motive tag lvls f x with
      | none => none
      | some dom => some (instUnivTm sub dom)) =
    ihDomain (instUnivTm sub motive) tag (lvls.map (instLevel sub)) f (instUnivTm sub x) := by
  cases f with
  | nonRec _ _ => rfl
  | directRec => rfl
  | posArrow doms _ =>
    show some (instUnivTm sub (mkPis (instUnivList (levelAt lvls) doms)
        (.app (shift doms.length 0 motive) (mkApps (shift doms.length 0 x) (revVars doms.length))))) = _
    rw [instUnivMkPis, instUnivCompListLevelAt]
    apply congrArg (fun t => some (mkPis (instUnivList (levelAt (lvls.map (instLevel sub))) doms) t))
    change UTm.app (instUnivTm sub (shift doms.length 0 motive))
        (instUnivTm sub (mkApps (shift doms.length 0 x) (revVars doms.length))) = _
    rw [instUnivShift, instUnivMkApps, instUnivShift, instUnivRevVars]

private theorem shiftMkIhPisClosedAux (d tag : Nat) (lvls : List XingLevel) :
    ∀ (n : Nat) (c : Nat) (motive : UTm) (ps : List (FieldSpec × UTm)) (ret : UTm),
      ps.length ≤ n → pairsFieldsClosed ps = true →
      shift d c (mkIhPis tag lvls motive ps ret) =
      mkIhPis tag lvls (shift d c motive) (shiftPairs d c ps) (shift d c ret)
  | _, _, _, [], ret, _, _ => rfl
  | 0, _, _, _ :: _, _, hle, _ => absurd hle (Nat.not_succ_le_zero _)
  | n + 1, c, motive, (f, x) :: rest, ret, hle, hcl => by
    have ⟨hf, hr⟩ := boolAndTrue hcl
    have hrestLe : rest.length ≤ n := Nat.le_of_succ_le_succ hle
    change shift d c (mkIhPis tag lvls motive ((f, x) :: rest) ret) =
      mkIhPis tag lvls (shift d c motive) ((f, shift d c x) :: shiftPairs d c rest) (shift d c ret)
    rw [mkIhPisCons, mkIhPisCons]
    have hdom := shiftIhDomainClosed d c motive tag lvls f x hf
    cases hd : ihDomain motive tag lvls f x with
    | none =>
      rw [hd] at hdom; rw [← hdom]
      exact shiftMkIhPisClosedAux d tag lvls n c motive rest ret hrestLe hr
    | some dom =>
      rw [hd] at hdom; rw [← hdom]
      have hm := shiftShift 1 d 0 c (Nat.zero_le c) motive
      have hre := shiftShift 1 d 0 c (Nat.zero_le c) ret
      have hps := shiftPairsShift 1 d 0 c (Nat.zero_le c) rest
      change UTm.pi (shift d c dom)
          (shift d (c + 1) (mkIhPis tag lvls (shift 1 0 motive) (shiftPairs 1 0 rest) (shift 1 0 ret))) = _
      rw [shiftMkIhPisClosedAux d tag lvls n (c + 1) _ _ _
            (by rw [shiftPairsLen]; exact hrestLe)
            (by rw [pairsFieldsClosedShift]; exact hr),
          hm, hre, hps]

private theorem shiftMkIhPisClosed (d c tag : Nat) (lvls : List XingLevel) (motive : UTm)
    (ps : List (FieldSpec × UTm)) (ret : UTm) (hcl : pairsFieldsClosed ps = true) :
    shift d c (mkIhPis tag lvls motive ps ret) =
    mkIhPis tag lvls (shift d c motive) (shiftPairs d c ps) (shift d c ret) :=
  shiftMkIhPisClosedAux d tag lvls ps.length c motive ps ret (Nat.le_refl _) hcl

private theorem substMkIhPisClosedAux (tag : Nat) (lvls : List XingLevel) :
    ∀ (n : Nat) (j : Nat) (s motive : UTm) (ps : List (FieldSpec × UTm)) (ret : UTm),
      ps.length ≤ n → pairsFieldsClosed ps = true →
      substAt j s (mkIhPis tag lvls motive ps ret) =
      mkIhPis tag lvls (substAt j s motive) (substPairs j s ps) (substAt j s ret)
  | _, _, _, _, [], ret, _, _ => rfl
  | 0, _, _, _, _ :: _, _, hle, _ => absurd hle (Nat.not_succ_le_zero _)
  | n + 1, j, s, motive, (f, x) :: rest, ret, hle, hcl => by
    have ⟨hf, hr⟩ := boolAndTrue hcl
    have hrestLe : rest.length ≤ n := Nat.le_of_succ_le_succ hle
    change substAt j s (mkIhPis tag lvls motive ((f, x) :: rest) ret) =
      mkIhPis tag lvls (substAt j s motive) ((f, substAt j s x) :: substPairs j s rest) (substAt j s ret)
    rw [mkIhPisCons, mkIhPisCons]
    have hdom := substIhDomainClosed j s motive tag lvls f x hf
    cases hd : ihDomain motive tag lvls f x with
    | none =>
      rw [hd] at hdom; rw [← hdom]
      exact substMkIhPisClosedAux tag lvls n j s motive rest ret hrestLe hr
    | some dom =>
      rw [hd] at hdom; rw [← hdom]
      have hm := (shiftSubstLe 1 0 j (Nat.zero_le j) s motive).symm
      have hre := (shiftSubstLe 1 0 j (Nat.zero_le j) s ret).symm
      have hps := (shiftPairsSubstLe 1 0 j (Nat.zero_le j) s rest).symm
      change UTm.pi (substAt j s dom)
          (substAt (j + 1) (shift 1 0 s)
            (mkIhPis tag lvls (shift 1 0 motive) (shiftPairs 1 0 rest) (shift 1 0 ret))) = _
      rw [substMkIhPisClosedAux tag lvls n (j + 1) (shift 1 0 s) _ _ _
            (by rw [shiftPairsLen]; exact hrestLe)
            (by rw [pairsFieldsClosedShift]; exact hr), hm, hre, hps]

private theorem substMkIhPisClosed (j : Nat) (s : UTm) (tag : Nat) (lvls : List XingLevel) (motive : UTm)
    (ps : List (FieldSpec × UTm)) (ret : UTm) (hcl : pairsFieldsClosed ps = true) :
    substAt j s (mkIhPis tag lvls motive ps ret) =
    mkIhPis tag lvls (substAt j s motive) (substPairs j s ps) (substAt j s ret) :=
  substMkIhPisClosedAux tag lvls ps.length j s motive ps ret (Nat.le_refl _) hcl

private theorem instUnivMkIhPisAux (sub : Nat → XingLevel) (tag : Nat) (lvls : List XingLevel) :
    ∀ (n : Nat) (motive : UTm) (ps : List (FieldSpec × UTm)) (ret : UTm),
      ps.length ≤ n →
      instUnivTm sub (mkIhPis tag lvls motive ps ret) =
      mkIhPis tag (lvls.map (instLevel sub)) (instUnivTm sub motive)
        (instUnivPairs sub ps) (instUnivTm sub ret)
  | _, _, [], ret, _ => rfl
  | 0, _, _ :: _, _, hle => absurd hle (Nat.not_succ_le_zero _)
  | n + 1, motive, (f, x) :: rest, ret, hle => by
    have hrestLe : rest.length ≤ n := Nat.le_of_succ_le_succ hle
    change instUnivTm sub (mkIhPis tag lvls motive ((f, x) :: rest) ret) =
      mkIhPis tag (lvls.map (instLevel sub)) (instUnivTm sub motive)
        ((f, instUnivTm sub x) :: instUnivPairs sub rest) (instUnivTm sub ret)
    rw [mkIhPisCons, mkIhPisCons]
    have hdom := instUnivIhDomain sub motive tag lvls f x
    cases hd : ihDomain motive tag lvls f x with
    | none =>
      rw [hd] at hdom; rw [← hdom]
      exact instUnivMkIhPisAux sub tag lvls n motive rest ret hrestLe
    | some dom =>
      rw [hd] at hdom; rw [← hdom]
      change UTm.pi (instUnivTm sub dom)
          (instUnivTm sub (mkIhPis tag lvls (shift 1 0 motive) (shiftPairs 1 0 rest) (shift 1 0 ret))) = _
      rw [instUnivMkIhPisAux sub tag lvls n _ _ _ (by rw [shiftPairsLen]; exact hrestLe),
          instUnivShift, instUnivShiftPairs, instUnivShift]

private theorem instUnivMkIhPis (sub : Nat → XingLevel) (tag : Nat) (lvls : List XingLevel) (motive : UTm)
    (ps : List (FieldSpec × UTm)) (ret : UTm) :
    instUnivTm sub (mkIhPis tag lvls motive ps ret) =
    mkIhPis tag (lvls.map (instLevel sub)) (instUnivTm sub motive)
      (instUnivPairs sub ps) (instUnivTm sub ret) :=
  instUnivMkIhPisAux sub tag lvls ps.length motive ps ret (Nat.le_refl _)

private theorem shiftMkMinorTypeAux (d c tag ci : Nat) (lvls : List XingLevel) (motive : UTm) :
    ∀ (fs : List FieldSpec) (acc : List (FieldSpec × UTm)),
      allFieldsClosed fs = true → pairsFieldsClosed acc = true →
      shift d c (mkMinorTypeAux tag ci lvls motive acc fs) =
      mkMinorTypeAux tag ci lvls (shift d c motive) (shiftPairs d c acc) fs
  | [], acc, _, hacc => by
    change shift d c (mkIhPis tag lvls motive acc.reverse
        (.app motive (.ctor tag ci lvls (acc.reverse.map Prod.snd)))) =
      mkIhPis tag lvls (shift d c motive) (shiftPairs d c acc).reverse
        (.app (shift d c motive) (.ctor tag ci lvls ((shiftPairs d c acc).reverse.map Prod.snd)))
    rw [shiftMkIhPisClosed d c tag lvls motive acc.reverse _ (by rw [pairsFieldsClosedReverse]; exact hacc),
        shiftPairsReverse]
    change mkIhPis tag lvls (shift d c motive) (shiftPairs d c acc).reverse
        (.app (shift d c motive) (.ctor tag ci lvls (shiftList d c (acc.reverse.map Prod.snd)))) = _
    rw [← shiftPairsMapSnd, shiftPairsReverse]
  | f :: fs, acc, hfs, hacc => by
    have ⟨hf, hrest⟩ := boolAndTrue hfs
    change UTm.pi (shift d c (fieldTm tag lvls f))
        (shift d (c + 1) (mkMinorTypeAux tag ci lvls (shift 1 0 motive) ((f, .var 0) :: shiftPairs 1 0 acc) fs)) = _
    rw [shiftFieldTmClosed d c tag lvls f hf,
        shiftMkMinorTypeAux d (c + 1) tag ci lvls _ fs _ hrest
          (show pairsFieldsClosed ((f, .var 0) :: shiftPairs 1 0 acc) = true from
            boolAndIntro hf (by rw [pairsFieldsClosedShift]; exact hacc)),
        shiftShift 1 d 0 c (Nat.zero_le c) motive]
    change UTm.pi (fieldTm tag lvls f)
        (mkMinorTypeAux tag ci lvls (shift 1 0 (shift d c motive))
          ((f, .var 0) :: shiftPairs d (c + 1) (shiftPairs 1 0 acc)) fs) = _
    rw [shiftPairsShift 1 d 0 c (Nat.zero_le c) acc]
    rfl

private theorem substMkMinorTypeAux (j : Nat) (s : UTm) (tag ci : Nat) (lvls : List XingLevel) (motive : UTm) :
    ∀ (fs : List FieldSpec) (acc : List (FieldSpec × UTm)),
      allFieldsClosed fs = true → pairsFieldsClosed acc = true →
      substAt j s (mkMinorTypeAux tag ci lvls motive acc fs) =
      mkMinorTypeAux tag ci lvls (substAt j s motive) (substPairs j s acc) fs
  | [], acc, _, hacc => by
    change substAt j s (mkIhPis tag lvls motive acc.reverse
        (.app motive (.ctor tag ci lvls (acc.reverse.map Prod.snd)))) =
      mkIhPis tag lvls (substAt j s motive) (substPairs j s acc).reverse
        (.app (substAt j s motive) (.ctor tag ci lvls ((substPairs j s acc).reverse.map Prod.snd)))
    rw [substMkIhPisClosed j s tag lvls motive acc.reverse _ (by rw [pairsFieldsClosedReverse]; exact hacc),
        substPairsReverse]
    change mkIhPis tag lvls (substAt j s motive) (substPairs j s acc).reverse
        (.app (substAt j s motive) (.ctor tag ci lvls (substAtList j s (acc.reverse.map Prod.snd)))) = _
    rw [← substPairsMapSnd, substPairsReverse]
  | f :: fs, acc, hfs, hacc => by
    have ⟨hf, hrest⟩ := boolAndTrue hfs
    change UTm.pi (substAt j s (fieldTm tag lvls f))
        (substAt (j + 1) (shift 1 0 s)
          (mkMinorTypeAux tag ci lvls (shift 1 0 motive) ((f, .var 0) :: shiftPairs 1 0 acc) fs)) = _
    rw [substFieldTmClosed j s tag lvls f hf,
        substMkMinorTypeAux (j + 1) (shift 1 0 s) tag ci lvls _ fs _ hrest
          (show pairsFieldsClosed ((f, .var 0) :: shiftPairs 1 0 acc) = true from
            boolAndIntro hf (by rw [pairsFieldsClosedShift]; exact hacc)),
        ← shiftSubstLe 1 0 j (Nat.zero_le j) s motive]
    change UTm.pi (fieldTm tag lvls f)
        (mkMinorTypeAux tag ci lvls (shift 1 0 (substAt j s motive))
          ((f, .var 0) :: substPairs (j + 1) (shift 1 0 s) (shiftPairs 1 0 acc)) fs) = _
    rw [← shiftPairsSubstLe 1 0 j (Nat.zero_le j) s acc]
    rfl

private theorem instUnivMkMinorTypeAux (sub : Nat → XingLevel) (tag ci : Nat) (lvls : List XingLevel)
    (motive : UTm) :
    ∀ (fs : List FieldSpec) (acc : List (FieldSpec × UTm)),
      instUnivTm sub (mkMinorTypeAux tag ci lvls motive acc fs) =
      mkMinorTypeAux tag ci (lvls.map (instLevel sub)) (instUnivTm sub motive) (instUnivPairs sub acc) fs
  | [], acc => by
    change instUnivTm sub (mkIhPis tag lvls motive acc.reverse
        (.app motive (.ctor tag ci lvls (acc.reverse.map Prod.snd)))) = _
    rw [instUnivMkIhPis, instUnivPairsReverse]
    change mkIhPis tag (lvls.map (instLevel sub)) (instUnivTm sub motive) (instUnivPairs sub acc).reverse
        (.app (instUnivTm sub motive)
          (.ctor tag ci (lvls.map (instLevel sub)) (instUnivList sub (acc.reverse.map Prod.snd)))) =
      mkIhPis tag (lvls.map (instLevel sub)) (instUnivTm sub motive) (instUnivPairs sub acc).reverse
        (.app (instUnivTm sub motive)
          (.ctor tag ci (lvls.map (instLevel sub)) ((instUnivPairs sub acc).reverse.map Prod.snd)))
    rw [← instUnivPairsMapSnd, instUnivPairsReverse]
  | f :: fs, acc => by
    change UTm.pi (instUnivTm sub (fieldTm tag lvls f))
        (instUnivTm sub (mkMinorTypeAux tag ci lvls (shift 1 0 motive) ((f, .var 0) :: shiftPairs 1 0 acc) fs)) = _
    rw [instUnivFieldTm, instUnivMkMinorTypeAux sub tag ci lvls _ fs _, instUnivShift]
    change UTm.pi (fieldTm tag (lvls.map (instLevel sub)) f)
        (mkMinorTypeAux tag ci (lvls.map (instLevel sub)) (shift 1 0 (instUnivTm sub motive))
          ((f, .var 0) :: instUnivPairs sub (shiftPairs 1 0 acc)) fs) = _
    rw [instUnivShiftPairs]
    rfl

private theorem shiftMinorTypeClosed (d c tag ci : Nat) (lvls : List XingLevel) (motive : UTm)
    (fs : List FieldSpec) (hcl : allFieldsClosed fs = true) :
    shift d c (minorType tag ci lvls motive fs) = minorType tag ci lvls (shift d c motive) fs :=
  shiftMkMinorTypeAux d c tag ci lvls motive fs [] hcl rfl

private theorem substMinorTypeClosed (j : Nat) (s : UTm) (tag ci : Nat) (lvls : List XingLevel) (motive : UTm)
    (fs : List FieldSpec) (hcl : allFieldsClosed fs = true) :
    substAt j s (minorType tag ci lvls motive fs) = minorType tag ci lvls (substAt j s motive) fs :=
  substMkMinorTypeAux j s tag ci lvls motive fs [] hcl rfl

private theorem instUnivMinorType (sub : Nat → XingLevel) (tag ci : Nat) (lvls : List XingLevel)
    (motive : UTm) (fs : List FieldSpec) :
    instUnivTm sub (minorType tag ci lvls motive fs) =
    minorType tag ci (lvls.map (instLevel sub)) (instUnivTm sub motive) fs :=
  instUnivMkMinorTypeAux sub tag ci lvls motive fs []

/-! ### Unified Typing Judgment (`UHasType`, `UArgsHaveType`, `UMinorsHaveType`) -/

mutual
  /-- Unified dependent typing judgment combining:
      - `XingDependentMeta`: `Sort`, `Var` (shifting `lookupTy`), `Const` (universe inst + wall bound),
        `Pi` (`imax`), `Lam`, `App`, `Let` (**transparent `CtxEntry.defn`!**), `Fix` (**gated on `WallMask.yun`!**),
        `Conv` (**using `UConv` with `β + ζ + ι + δ_local + δ_const`!**)
      - `XingInductiveMeta`: `Ind`, `Ctor`, `Rec` (**gated on `allowsMotive`!**). -/
  inductive UHasType (env : IndEnv) (sig : Sig) (w : WallMask) :
      List CtxEntry → UTm → UTm → Prop where
    | var {Γ : List CtxEntry} {k : Nat} {A : UTm} :
        lookupTy Γ k = some A → UHasType env sig w Γ (.var k) A
    | sort {Γ : List CtxEntry} (l : XingLevel) :
        UHasType env sig w Γ (.sort l) (.sort (.succ l))
    | const {Γ : List CtxEntry} (id : Nat) (ls : List XingLevel) (ty : UTm) :
        sig.tyOf id = some ty →
        ls.length = sig.arity id →
        wallLe (sig.wallOf id) w →
        UHasType env sig w Γ (.const id ls) (instUnivTm (levelAt ls) ty)
    | pi {Γ : List CtxEntry} {A B : UTm} {l₁ l₂ : XingLevel} :
        UHasType env sig w Γ A (.sort l₁) →
        UHasType env sig w (.bind A :: Γ) B (.sort l₂) →
        UHasType env sig w Γ (.pi A B) (.sort (.imax l₁ l₂))
    | lam {Γ : List CtxEntry} {A B body : UTm} {l : XingLevel} :
        UHasType env sig w Γ A (.sort l) →
        UHasType env sig w (.bind A :: Γ) body B →
        UHasType env sig w Γ (.lam A body) (.pi A B)
    | app {Γ : List CtxEntry} {fn arg A B : UTm} :
        UHasType env sig w Γ fn (.pi A B) →
        UHasType env sig w Γ arg A →
        UHasType env sig w Γ (.app fn arg) (substAt 0 arg B)
    | letBind {Γ : List CtxEntry} {ty val body B : UTm} {l : XingLevel} :
        UHasType env sig w Γ ty (.sort l) →
        UHasType env sig w Γ val ty →
        UHasType env sig w (.defn ty val :: Γ) body B →
        UHasType env sig w Γ (.letBind ty val body) (substAt 0 val B)
    | fix {Γ : List CtxEntry} {ty body : UTm} {l : XingLevel} :
        w.yun = true →
        UHasType env sig w Γ ty (.sort l) →
        UHasType env sig w (.bind ty :: Γ) body (shift 1 0 ty) →
        UHasType env sig w Γ (.fix ty body) ty
    | ind {Γ : List CtxEntry} (tag : Nat) (lvls : List XingLevel) (entry : IndEntry) :
        env tag = some entry →
        UHasType env sig w Γ (.ind tag lvls) (.sort (instLevel (levelAt lvls) entry.arityLvl))
    | ctor {Γ : List CtxEntry} (tag ci : Nat) (lvls : List XingLevel) (args : List UTm)
           (entry : IndEntry) (spec : CtorSpec) :
        env tag = some entry →
        getCtorSpec entry.ctors ci = some spec →
        UArgsHaveType env sig w Γ tag lvls spec.fields args →
        UHasType env sig w Γ (.ctor tag ci lvls args) (.ind tag lvls)
    | recTm {Γ : List CtxEntry} (tag : Nat) (ml : XingLevel) (lvls : List XingLevel)
            (motive : UTm) (minors : List UTm) (major : UTm) (entry : IndEntry) :
        env tag = some entry →
        allowsMotive entry ml →
        UHasType env sig w Γ motive (.pi (.ind tag lvls) (.sort ml)) →
        UMinorsHaveType env sig w Γ tag lvls motive 0 entry.ctors minors →
        UHasType env sig w Γ major (.ind tag lvls) →
        UHasType env sig w Γ (.recTm tag ml lvls motive minors major) (.app motive major)
    | conv {Γ : List CtxEntry} {t A B : UTm} {l : XingLevel} :
        UHasType env sig w Γ t A →
        UHasType env sig w Γ B (.sort l) →
        UConv env sig Γ A B →
        UHasType env sig w Γ t B

  inductive UArgsHaveType (env : IndEnv) (sig : Sig) (w : WallMask) :
      List CtxEntry → Nat → List XingLevel → List FieldSpec → List UTm → Prop where
    | nil {Γ : List CtxEntry} {tag : Nat} {lvls : List XingLevel} :
        UArgsHaveType env sig w Γ tag lvls [] []
    | cons {Γ : List CtxEntry} {tag : Nat} {lvls : List XingLevel}
           {f : FieldSpec} {fs : List FieldSpec} {a : UTm} {as : List UTm} :
        UHasType env sig w Γ a (fieldTm tag lvls f) →
        UArgsHaveType env sig w Γ tag lvls fs as →
        UArgsHaveType env sig w Γ tag lvls (f :: fs) (a :: as)

  inductive UMinorsHaveType (env : IndEnv) (sig : Sig) (w : WallMask) :
      List CtxEntry → Nat → List XingLevel → UTm → Nat → List CtorSpec → List UTm → Prop where
    | nil {Γ : List CtxEntry} {tag : Nat} {lvls : List XingLevel} {motive : UTm} (ci : Nat) :
        UMinorsHaveType env sig w Γ tag lvls motive ci [] []
    | cons {Γ : List CtxEntry} {tag : Nat} {lvls : List XingLevel} {motive : UTm}
           {ci : Nat} {c : CtorSpec} {cs : List CtorSpec} {m : UTm} {ms : List UTm} :
        UHasType env sig w Γ m (minorType tag ci lvls motive c.fields) →
        UMinorsHaveType env sig w Γ tag lvls motive (ci + 1) cs ms →
        UMinorsHaveType env sig w Γ tag lvls motive ci (c :: cs) (m :: ms)
end

/-- Well-formed global signature (closed types/definitions, pure `LI` types, wall-bounded bodies,
    constants in declaration order, no opaque constant under the pure wall, and tag-bounded unfolding
    for constants referenced from inductive fields). -/
structure SigWf (env : IndEnv) (sig : Sig) : Prop where
  closedDef : SigClosed sig
  wallBound : SigWallBound sig
  closedTy : ∀ id ty, sig.tyOf id = some ty → isClosedAt 0 ty = true
  tyValid : ∀ id ty, sig.tyOf id = some ty →
    ∃ l, UHasType env sig WallMask.li [] ty (.sort l)
  declOrdered : SigDeclOrdered sig
  /-- No constant without `defOf` under the pure wall. Rust refuses a posited item there
      (`PositedUnderLi`) but accepts a hidden one, whose body it checks and never unfolds. This model
      cannot tell the two apart, so it refuses both and is stricter than Rust here. -/
  noAxiomLi : ∀ id ty, sig.tyOf id = some ty → sig.defOf id = none → sig.wallOf id ≠ WallMask.li
  fieldsConstSafe : IndFieldsConstSafe env sig

/-- Well-formed local-`let` context under wall ceiling `w`. -/
inductive CtxWf (env : IndEnv) (sig : Sig) (w : WallMask) : List CtxEntry → Prop where
  | nil : CtxWf env sig w []
  | bind {Γ : List CtxEntry} {A : UTm} {l : XingLevel} :
      CtxWf env sig w Γ →
      UHasType env sig w Γ A (.sort l) →
      CtxWf env sig w (.bind A :: Γ)
  | defn {Γ : List CtxEntry} {A v : UTm} {l : XingLevel} :
      CtxWf env sig w Γ →
      UHasType env sig w Γ A (.sort l) →
      UHasType env sig w Γ v A →
      wallLe (wallOfTm sig v) w →
      CtxWf env sig w (.defn A v :: Γ)

mutual
  /-- Wall monotonicity of typing (`w₁ ≤ w₂`). -/
  theorem uHasTypeWallMono {env : IndEnv} {sig : Sig} {w₁ w₂ : WallMask} (hw : wallLe w₁ w₂) :
      ∀ {Γ : List CtxEntry} {t T : UTm}, UHasType env sig w₁ Γ t T → UHasType env sig w₂ Γ t T
    | _, _, _, .var hk => .var hk
    | _, _, _, .sort l => .sort l
    | _, _, _, .const id ls ty ht hlen hwb => .const id ls ty ht hlen (wallLeTrans hwb hw)
    | _, _, _, .pi hA hB => .pi (uHasTypeWallMono hw hA) (uHasTypeWallMono hw hB)
    | _, _, _, .lam hA hb => .lam (uHasTypeWallMono hw hA) (uHasTypeWallMono hw hb)
    | _, _, _, .app hf ha => .app (uHasTypeWallMono hw hf) (uHasTypeWallMono hw ha)
    | _, _, _, .letBind hT hv hb =>
      .letBind (uHasTypeWallMono hw hT) (uHasTypeWallMono hw hv) (uHasTypeWallMono hw hb)
    | _, _, _, .fix hyun hT hb =>
      .fix (hw.2.2.2 hyun) (uHasTypeWallMono hw hT) (uHasTypeWallMono hw hb)
    | _, _, _, .ind tag lvls entry hen => .ind tag lvls entry hen
    | _, _, _, .ctor tag ci lvls args entry spec hen hsp hargs =>
      .ctor tag ci lvls args entry spec hen hsp (uArgsWallMono hw hargs)
    | _, _, _, .recTm tag ml lvls m mins maj entry hen hgate hm hmins hmaj =>
      .recTm tag ml lvls m mins maj entry hen hgate
        (uHasTypeWallMono hw hm) (uMinorsWallMono hw hmins) (uHasTypeWallMono hw hmaj)
    | _, _, _, .conv ht hB hc => .conv (uHasTypeWallMono hw ht) (uHasTypeWallMono hw hB) hc

  theorem uArgsWallMono {env : IndEnv} {sig : Sig} {w₁ w₂ : WallMask} (hw : wallLe w₁ w₂) :
      ∀ {Γ : List CtxEntry} {tag : Nat} {lvls : List XingLevel} {fs : List FieldSpec} {as : List UTm},
        UArgsHaveType env sig w₁ Γ tag lvls fs as → UArgsHaveType env sig w₂ Γ tag lvls fs as
    | _, _, _, _, _, .nil => .nil
    | _, _, _, _, _, .cons h hs => .cons (uHasTypeWallMono hw h) (uArgsWallMono hw hs)

  theorem uMinorsWallMono {env : IndEnv} {sig : Sig} {w₁ w₂ : WallMask} (hw : wallLe w₁ w₂) :
      ∀ {Γ : List CtxEntry} {tag : Nat} {lvls : List XingLevel} {motive : UTm}
        {ci : Nat} {cs : List CtorSpec} {ms : List UTm},
        UMinorsHaveType env sig w₁ Γ tag lvls motive ci cs ms →
        UMinorsHaveType env sig w₂ Γ tag lvls motive ci cs ms
    | _, _, _, _, _, _, _, .nil ci => .nil ci
    | _, _, _, _, _, _, _, .cons h hs => .cons (uHasTypeWallMono hw h) (uMinorsWallMono hw hs)
end

mutual
  /-- Every well-typed term respects the epistemic wall ceiling `w`. -/
  theorem uHasTypeWallBound {env : IndEnv} {sig : Sig} {w : WallMask} :
      ∀ {Γ : List CtxEntry} {t T : UTm}, UHasType env sig w Γ t T → wallLe (wallOfTm sig t) w
    | _, _, _, .var _ => wallLeLi w
    | _, _, _, .sort _ => wallLeLi w
    | _, _, _, .const _ _ _ _ _ hwb => hwb
    | _, _, _, .pi hA hB => wallJoinLub (uHasTypeWallBound hA) (uHasTypeWallBound hB)
    | _, _, _, .lam hA hb => wallJoinLub (uHasTypeWallBound hA) (uHasTypeWallBound hb)
    | _, _, _, .app hf ha => wallJoinLub (uHasTypeWallBound hf) (uHasTypeWallBound ha)
    | _, _, _, .letBind hT hv hb =>
      wallJoinLub (uHasTypeWallBound hT) (wallJoinLub (uHasTypeWallBound hv) (uHasTypeWallBound hb))
    | _, _, _, .fix hyun hT hb =>
      wallJoinLub ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h,
                   fun h => Bool.noConfusion h, fun _ => hyun⟩
        (wallJoinLub (uHasTypeWallBound hT) (uHasTypeWallBound hb))
    | _, _, _, .ind _ _ _ _ => wallLeLi w
    | _, _, _, .ctor _ _ _ _ _ _ _ _ hargs => uArgsWallBound hargs
    | _, _, _, .recTm _ _ _ _ _ _ _ _ _ hm hmins hmaj =>
      wallJoinLub (uHasTypeWallBound hm) (wallJoinLub (uMinorsWallBound hmins) (uHasTypeWallBound hmaj))
    | _, _, _, .conv ht _ _ => uHasTypeWallBound ht

  theorem uArgsWallBound {env : IndEnv} {sig : Sig} {w : WallMask} :
      ∀ {Γ : List CtxEntry} {tag : Nat} {lvls : List XingLevel} {fs : List FieldSpec} {as : List UTm},
        UArgsHaveType env sig w Γ tag lvls fs as → wallLe (wallOfList sig as) w
    | _, _, _, _, _, .nil => wallLeLi w
    | _, _, _, _, _, .cons h hs => wallJoinLub (uHasTypeWallBound h) (uArgsWallBound hs)

  theorem uMinorsWallBound {env : IndEnv} {sig : Sig} {w : WallMask} :
      ∀ {Γ : List CtxEntry} {tag : Nat} {lvls : List XingLevel} {motive : UTm}
        {ci : Nat} {cs : List CtorSpec} {ms : List UTm},
        UMinorsHaveType env sig w Γ tag lvls motive ci cs ms → wallLe (wallOfList sig ms) w
    | _, _, _, _, _, _, _, .nil _ => wallLeLi w
    | _, _, _, _, _, _, _, .cons h hs => wallJoinLub (uHasTypeWallBound h) (uMinorsWallBound hs)
end

mutual
  /-- **Weakening (general insertion), head extension, and prefix weakening.** -/
  theorem uWeakeningInsert {env : IndEnv} {sig : Sig} {w : WallMask}
      (hsig : SigWf env sig) (henv : EnvWf env) :
      ∀ {Γ : List CtxEntry} {t T : UTm}, UHasType env sig w Γ t T →
        ∀ (P Q : List CtxEntry) (e : CtxEntry), Γ = P ++ Q →
          UHasType env sig w (shiftCtx 1 P ++ e :: Q) (shift 1 P.length t) (shift 1 P.length T)
    | _, _, _, .var (k := k) hk, P, Q, e, hΓ => by
      rw [hΓ] at hk
      have hl := lookupTyShiftInsert P Q e k
      rw [hk] at hl
      rw [shiftVarEq]
      exact .var hl
    | _, _, _, .sort l, _, _, _, _ => .sort l
    | _, _, _, .const id ls ty ht hlen hwb, P, _, _, _ => by
      have hcl : isClosedAt P.length (instUnivTm (levelAt ls) ty) = true :=
        isClosedAtMono (Nat.zero_le _) _ (instUnivClosed (levelAt ls) 0 ty (hsig.closedTy id ty ht))
      rw [shiftClosedEq 1 P.length _ hcl]
      exact .const id ls ty ht hlen hwb
    | _, _, _, .pi hA hB, P, Q, e, hΓ =>
      .pi (uWeakeningInsert hsig henv hA P Q e hΓ)
          (uWeakeningInsert hsig henv hB (.bind _ :: P) Q e (congrArg (List.cons _) hΓ))
    | _, _, _, .lam hA hb, P, Q, e, hΓ =>
      .lam (uWeakeningInsert hsig henv hA P Q e hΓ)
           (uWeakeningInsert hsig henv hb (.bind _ :: P) Q e (congrArg (List.cons _) hΓ))
    | _, _, _, .app hf ha, P, Q, e, hΓ => by
      rw [shiftSubstGe 1 P.length 0 (Nat.zero_le _) _ _]
      exact .app (uWeakeningInsert hsig henv hf P Q e hΓ)
                 (uWeakeningInsert hsig henv ha P Q e hΓ)
    | _, _, _, .letBind hT hv hb, P, Q, e, hΓ => by
      rw [shiftSubstGe 1 P.length 0 (Nat.zero_le _) _ _]
      exact .letBind (uWeakeningInsert hsig henv hT P Q e hΓ)
                     (uWeakeningInsert hsig henv hv P Q e hΓ)
                     (uWeakeningInsert hsig henv hb (.defn _ _ :: P) Q e (congrArg (List.cons _) hΓ))
    | _, _, _, .fix hyun hT hb, P, Q, e, hΓ => by
      have ihb := uWeakeningInsert hsig henv hb (.bind _ :: P) Q e (congrArg (List.cons _) hΓ)
      change UHasType env sig w (shiftEntry 1 P.length (.bind _) :: (shiftCtx 1 P ++ e :: Q))
        (shift 1 (P.length + 1) _) (shift 1 (P.length + 1) (shift 1 0 _)) at ihb
      rw [shiftShift 1 1 0 P.length (Nat.zero_le _) _] at ihb
      exact .fix hyun (uWeakeningInsert hsig henv hT P Q e hΓ) ihb
    | _, _, _, .ind tag lvls entry hen, _, _, _, _ => .ind tag lvls entry hen
    | _, _, _, .ctor tag ci lvls args entry spec hen hsp hargs, P, Q, e, hΓ =>
      .ctor tag ci lvls _ entry spec hen hsp
        (uWeakeningInsertArgs hsig henv hargs P Q e hΓ (henv tag entry hen spec ⟨ci, hsp⟩).1)
    | _, _, _, .recTm tag ml lvls m mins maj entry hen hgate hm hmins hmaj, P, Q, e, hΓ =>
      .recTm tag ml lvls _ _ _ entry hen hgate
        (uWeakeningInsert hsig henv hm P Q e hΓ)
        (uWeakeningInsertMinors hsig henv hmins P Q e hΓ (fun ci sp hsp => (henv tag entry hen sp ⟨ci, hsp⟩).1))
        (uWeakeningInsert hsig henv hmaj P Q e hΓ)
    | _, _, _, .conv ht hB hc, P, Q, e, hΓ => by
      rw [hΓ] at hc
      exact .conv (uWeakeningInsert hsig henv ht P Q e hΓ)
                  (uWeakeningInsert hsig henv hB P Q e hΓ)
                  (uConvShiftInsert hsig.closedDef henv P Q e hc)

  theorem uWeakeningInsertArgs {env : IndEnv} {sig : Sig} {w : WallMask}
      (hsig : SigWf env sig) (henv : EnvWf env) :
      ∀ {Γ : List CtxEntry} {tag : Nat} {lvls : List XingLevel} {fs : List FieldSpec} {as : List UTm},
        UArgsHaveType env sig w Γ tag lvls fs as →
        ∀ (P Q : List CtxEntry) (e : CtxEntry), Γ = P ++ Q → allFieldsClosed fs = true →
          UArgsHaveType env sig w (shiftCtx 1 P ++ e :: Q) tag lvls fs (shiftList 1 P.length as)
    | _, _, _, _, _, .nil, _, _, _, _, _ => .nil
    | _, _, _, _, _, .cons ha has, P, Q, e, hΓ, hcl => by
      have ⟨hf, hfs⟩ := boolAndTrue hcl
      have iha := uWeakeningInsert hsig henv ha P Q e hΓ
      rw [shiftFieldTmClosed 1 P.length _ _ _ hf] at iha
      exact .cons iha (uWeakeningInsertArgs hsig henv has P Q e hΓ hfs)

  theorem uWeakeningInsertMinors {env : IndEnv} {sig : Sig} {w : WallMask}
      (hsig : SigWf env sig) (henv : EnvWf env) :
      ∀ {Γ : List CtxEntry} {tag : Nat} {lvls : List XingLevel} {motive : UTm}
        {ci : Nat} {cs : List CtorSpec} {ms : List UTm},
        UMinorsHaveType env sig w Γ tag lvls motive ci cs ms →
        ∀ (P Q : List CtxEntry) (e : CtxEntry), Γ = P ++ Q →
          (∀ j sp, getCtorSpec cs j = some sp → allFieldsClosed sp.fields = true) →
          UMinorsHaveType env sig w (shiftCtx 1 P ++ e :: Q) tag lvls
            (shift 1 P.length motive) ci cs (shiftList 1 P.length ms)
    | _, _, _, _, _, _, _, .nil ci, _, _, _, _, _ => .nil ci
    | _, _, _, _, _, _, _, .cons hm hms, P, Q, e, hΓ, hcl => by
      have ihm := uWeakeningInsert hsig henv hm P Q e hΓ
      rw [shiftMinorTypeClosed 1 P.length _ _ _ _ _ (hcl 0 _ rfl)] at ihm
      exact .cons ihm (uWeakeningInsertMinors hsig henv hms P Q e hΓ (fun j sp hsp => hcl (j + 1) sp hsp))
end

/-- **Weakening (head extension):** extending `Γ` with any `bind`/`defn` entry preserves typing. -/
theorem uWeakening {env : IndEnv} {sig : Sig} {w : WallMask}
    (hsig : SigWf env sig) (henv : EnvWf env)
    (Γ : List CtxEntry) (e : CtxEntry) {t T : UTm}
    (h : UHasType env sig w Γ t T) :
    UHasType env sig w (e :: Γ) (shift 1 0 t) (shift 1 0 T) :=
  uWeakeningInsert hsig henv h [] Γ e rfl

theorem uWeakeningPrefix {env : IndEnv} {sig : Sig} {w : WallMask}
    (hsig : SigWf env sig) (henv : EnvWf env) :
    ∀ (P : List CtxEntry) {Γ : List CtxEntry} {t T : UTm},
      UHasType env sig w Γ t T →
      UHasType env sig w (P ++ Γ) (shift P.length 0 t) (shift P.length 0 T)
  | [], _, _, _, h => by
    change UHasType env sig w _ (shift 0 0 _) (shift 0 0 _)
    rw [shiftZero 0 _, shiftZero 0 _]; exact h
  | e :: P, _, _, _, h => by
    have ih := uWeakeningPrefix hsig henv P h
    have hw := uWeakening hsig henv (P ++ _) e ih
    rw [shiftAdd P.length 1 0 _, shiftAdd P.length 1 0 _] at hw
    exact hw

mutual
  /-- **Substitution Lemma (general position)** for both `.bind A` and `.defn A s` entries. -/
  theorem uSubstPreservesTypingAux {env : IndEnv} {sig : Sig} {w : WallMask}
      (hsig : SigWf env sig) (henv : EnvWf env) :
      ∀ {Γ : List CtxEntry} {t T : UTm}, UHasType env sig w Γ t T →
        ∀ (P Q : List CtxEntry) (e : CtxEntry) (A s : UTm),
          Γ = P ++ e :: Q →
          (match e with | .bind ty => ty = A | .defn ty v => ty = A ∧ v = s) →
          UHasType env sig w Q s A →
          UHasType env sig w (substCtx s P ++ Q)
            (substAt P.length (shift P.length 0 s) t)
            (substAt P.length (shift P.length 0 s) T)
    | _, _, _, .var hk, P, Q, e, A, s, hΓ, hmatch, hs => by
      rw [hΓ] at hk
      show UHasType env sig w (substCtx s P ++ Q)
        (match natCmp _ P.length with | .lt => .var _ | .eq => shift P.length 0 s | .gt => .var (_ - 1)) _
      cases hcmp : natCmp _ P.length with
      | lt =>
        have hl := lookupTySubstLt P Q e s _ (natCmpLtSpec hcmp)
        rw [hk] at hl; exact .var hl
      | gt =>
        have hl := lookupTySubstGt P Q e s _ (natCmpGtSpec hcmp)
        rw [hk] at hl; exact .var hl
      | eq =>
        have heq := natCmpEqSpec hcmp
        rw [heq] at hk
        have hty : (match e with | .bind T => T = A | .defn T _ => T = A) := by
          cases e with | bind _ => exact hmatch | defn _ _ => exact hmatch.1
        have hlu : lookupTy (P ++ e :: Q) P.length = some (shift (P.length + 1) 0 A) := by
          cases e with
          | bind _ => exact lookupTySubstEq P Q A (.bind _) hty
          | defn _ _ => exact lookupTySubstEq P Q A (.defn _ _) hty
        rw [hlu] at hk
        have hAeq := Option.some.inj hk
        rw [← hAeq, shiftSubstCancelShiftN P.length s A]
        have hw := uWeakeningPrefix hsig henv (substCtx s P) hs
        rw [substCtxLen s P] at hw; exact hw
    | _, _, _, .sort l, _, _, _, _, _, _, _, _ => .sort l
    | _, _, _, .const id ls ty ht hlen hwb, P, _, _, _, _, _, _, _ => by
      have hcl : isClosedAt P.length (instUnivTm (levelAt ls) ty) = true :=
        isClosedAtMono (Nat.zero_le _) _ (instUnivClosed (levelAt ls) 0 ty (hsig.closedTy id ty ht))
      rw [substClosedEq _ P.length _ hcl]
      exact .const id ls ty ht hlen hwb
    | _, _, _, .pi hA hB, P, Q, e, A, s, hΓ, hmatch, hs => by
      have ihB := uSubstPreservesTypingAux hsig henv hB (.bind _ :: P) Q e A s (congrArg (List.cons _) hΓ) hmatch hs
      change UHasType env sig w _ (substAt (P.length + 1) (shift (P.length + 1) 0 s) _) _ at ihB
      rw [← shiftAdd P.length 1 0 s] at ihB
      exact .pi (uSubstPreservesTypingAux hsig henv hA P Q e A s hΓ hmatch hs) ihB
    | _, _, _, .lam hA hb, P, Q, e, A, s, hΓ, hmatch, hs => by
      have ihb := uSubstPreservesTypingAux hsig henv hb (.bind _ :: P) Q e A s (congrArg (List.cons _) hΓ) hmatch hs
      change UHasType env sig w _ (substAt (P.length + 1) (shift (P.length + 1) 0 s) _)
        (substAt (P.length + 1) (shift (P.length + 1) 0 s) _) at ihb
      rw [← shiftAdd P.length 1 0 s] at ihb
      exact .lam (uSubstPreservesTypingAux hsig henv hA P Q e A s hΓ hmatch hs) ihb
    | _, _, _, .app hf ha, P, Q, e, A, s, hΓ, hmatch, hs => by
      rw [substCommZero P.length (shift P.length 0 s) _ _]
      exact .app (uSubstPreservesTypingAux hsig henv hf P Q e A s hΓ hmatch hs)
                 (uSubstPreservesTypingAux hsig henv ha P Q e A s hΓ hmatch hs)
    | _, _, _, .letBind hT hv hb, P, Q, e, A, s, hΓ, hmatch, hs => by
      have ihb := uSubstPreservesTypingAux hsig henv hb (.defn _ _ :: P) Q e A s (congrArg (List.cons _) hΓ) hmatch hs
      change UHasType env sig w _ (substAt (P.length + 1) (shift (P.length + 1) 0 s) _)
        (substAt (P.length + 1) (shift (P.length + 1) 0 s) _) at ihb
      rw [← shiftAdd P.length 1 0 s] at ihb
      rw [substCommZero P.length (shift P.length 0 s) _ _]
      exact .letBind (uSubstPreservesTypingAux hsig henv hT P Q e A s hΓ hmatch hs)
                     (uSubstPreservesTypingAux hsig henv hv P Q e A s hΓ hmatch hs) ihb
    | _, _, _, .fix hyun hT hb, P, Q, e, A, s, hΓ, hmatch, hs => by
      have ihb := uSubstPreservesTypingAux hsig henv hb (.bind _ :: P) Q e A s (congrArg (List.cons _) hΓ) hmatch hs
      change UHasType env sig w _ (substAt (P.length + 1) (shift (P.length + 1) 0 s) _)
        (substAt (P.length + 1) (shift (P.length + 1) 0 s) (shift 1 0 _)) at ihb
      rw [← shiftAdd P.length 1 0 s, ← shiftSubstLe 1 0 P.length (Nat.zero_le _) (shift P.length 0 s) _] at ihb
      exact .fix hyun (uSubstPreservesTypingAux hsig henv hT P Q e A s hΓ hmatch hs) ihb
    | _, _, _, .ind tag lvls entry hen, _, _, _, _, _, _, _, _ => .ind tag lvls entry hen
    | _, _, _, .ctor tag ci lvls args entry spec hen hsp hargs, P, Q, e, A, s, hΓ, hmatch, hs =>
      .ctor tag ci lvls _ entry spec hen hsp
        (uSubstPreservesTypingArgs hsig henv hargs P Q e A s hΓ hmatch hs (henv tag entry hen spec ⟨ci, hsp⟩).1)
    | _, _, _, .recTm tag ml lvls m mins maj entry hen hgate hm hmins hmaj, P, Q, e, A, s, hΓ, hmatch, hs =>
      .recTm tag ml lvls _ _ _ entry hen hgate
        (uSubstPreservesTypingAux hsig henv hm P Q e A s hΓ hmatch hs)
        (uSubstPreservesTypingMinors hsig henv hmins P Q e A s hΓ hmatch hs
          (fun ci sp hsp => (henv tag entry hen sp ⟨ci, hsp⟩).1))
        (uSubstPreservesTypingAux hsig henv hmaj P Q e A s hΓ hmatch hs)
    | _, _, _, .conv ht hB hc, P, Q, e, A, s, hΓ, hmatch, hs => by
      rw [hΓ] at hc
      have hm' : EntrySubstMatch e s := by
        cases e with | bind _ => trivial | defn _ _ => exact hmatch.2
      exact .conv (uSubstPreservesTypingAux hsig henv ht P Q e A s hΓ hmatch hs)
                  (uSubstPreservesTypingAux hsig henv hB P Q e A s hΓ hmatch hs)
                  (uConvSubstAux hsig.closedDef henv P Q e hm' hc)

  theorem uSubstPreservesTypingArgs {env : IndEnv} {sig : Sig} {w : WallMask}
      (hsig : SigWf env sig) (henv : EnvWf env) :
      ∀ {Γ : List CtxEntry} {tag : Nat} {lvls : List XingLevel} {fs : List FieldSpec} {as : List UTm},
        UArgsHaveType env sig w Γ tag lvls fs as →
        ∀ (P Q : List CtxEntry) (e : CtxEntry) (A s : UTm),
          Γ = P ++ e :: Q →
          (match e with | .bind ty => ty = A | .defn ty v => ty = A ∧ v = s) →
          UHasType env sig w Q s A → allFieldsClosed fs = true →
          UArgsHaveType env sig w (substCtx s P ++ Q) tag lvls fs (substAtList P.length (shift P.length 0 s) as)
    | _, _, _, _, _, .nil, _, _, _, _, _, _, _, _, _ => .nil
    | _, _, _, _, _, .cons ha has, P, Q, e, A, s, hΓ, hmatch, hs, hcl => by
      have ⟨hf, hfs⟩ := boolAndTrue hcl
      have iha := uSubstPreservesTypingAux hsig henv ha P Q e A s hΓ hmatch hs
      rw [substFieldTmClosed P.length (shift P.length 0 s) _ _ _ hf] at iha
      exact .cons iha (uSubstPreservesTypingArgs hsig henv has P Q e A s hΓ hmatch hs hfs)

  theorem uSubstPreservesTypingMinors {env : IndEnv} {sig : Sig} {w : WallMask}
      (hsig : SigWf env sig) (henv : EnvWf env) :
      ∀ {Γ : List CtxEntry} {tag : Nat} {lvls : List XingLevel} {motive : UTm}
        {ci : Nat} {cs : List CtorSpec} {ms : List UTm},
        UMinorsHaveType env sig w Γ tag lvls motive ci cs ms →
        ∀ (P Q : List CtxEntry) (e : CtxEntry) (A s : UTm),
          Γ = P ++ e :: Q →
          (match e with | .bind ty => ty = A | .defn ty v => ty = A ∧ v = s) →
          UHasType env sig w Q s A →
          (∀ j sp, getCtorSpec cs j = some sp → allFieldsClosed sp.fields = true) →
          UMinorsHaveType env sig w (substCtx s P ++ Q) tag lvls
            (substAt P.length (shift P.length 0 s) motive) ci cs
            (substAtList P.length (shift P.length 0 s) ms)
    | _, _, _, _, _, _, _, .nil ci, _, _, _, _, _, _, _, _, _ => .nil ci
    | _, _, _, _, _, _, _, .cons hm hms, P, Q, e, A, s, hΓ, hmatch, hs, hcl => by
      have ihm := uSubstPreservesTypingAux hsig henv hm P Q e A s hΓ hmatch hs
      rw [substMinorTypeClosed P.length (shift P.length 0 s) _ _ _ _ _ (hcl 0 _ rfl)] at ihm
      exact .cons ihm (uSubstPreservesTypingMinors hsig henv hms P Q e A s hΓ hmatch hs
        (fun j sp hsp => hcl (j + 1) sp hsp))
end

/-- **Substitution preserves typing** (top-level `.bind A`). -/
theorem uSubstPreservesTyping {env : IndEnv} {sig : Sig} {w : WallMask}
    (hsig : SigWf env sig) (henv : EnvWf env)
    {Γ : List CtxEntry} {A B s body : UTm}
    (hb : UHasType env sig w (.bind A :: Γ) body B) (hs : UHasType env sig w Γ s A) :
    UHasType env sig w Γ (substAt 0 s body) (substAt 0 s B) := by
  have h := uSubstPreservesTypingAux hsig henv hb [] Γ (.bind A) A s rfl rfl hs
  change UHasType env sig w Γ (substAt 0 (shift 0 0 s) body) (substAt 0 (shift 0 0 s) B) at h
  rw [shiftZero 0 s] at h; exact h

/-- **Substitution preserves typing** (top-level transparent `.defn A s`, matching ζ-reduction). -/
theorem uSubstPreservesTypingDefn {env : IndEnv} {sig : Sig} {w : WallMask}
    (hsig : SigWf env sig) (henv : EnvWf env)
    {Γ : List CtxEntry} {A B s body : UTm}
    (hb : UHasType env sig w (.defn A s :: Γ) body B) (hs : UHasType env sig w Γ s A) :
    UHasType env sig w Γ (substAt 0 s body) (substAt 0 s B) := by
  have h := uSubstPreservesTypingAux hsig henv hb [] Γ (.defn A s) A s rfl ⟨rfl, rfl⟩ hs
  change UHasType env sig w Γ (substAt 0 (shift 0 0 s) body) (substAt 0 (shift 0 0 s) B) at h
  rw [shiftZero 0 s] at h; exact h

mutual
  /-- **Universe instantiation preserves typing** across all rules including `largeElim` and `WallMask`. -/
  theorem uInstUnivPreservesTyping {env : IndEnv} {sig : Sig} {w : WallMask}
      (sub : Nat → XingLevel) :
      ∀ {Γ : List CtxEntry} {t T : UTm}, UHasType env sig w Γ t T →
        UHasType env sig w (instUnivCtx sub Γ) (instUnivTm sub t) (instUnivTm sub T)
    | Γ, _, _, .var (k := k) hk => by
      have hl := lookupTyInstUniv sub Γ k
      rw [hk] at hl; exact .var hl
    | _, _, _, .sort l => .sort (instLevel sub l)
    | _, _, _, .const id ls ty ht hlen hwb => by
      rw [instUnivCompLevelAt]
      exact .const id (ls.map (instLevel sub)) ty ht (by rw [listMapLen]; exact hlen) hwb
    | _, _, _, .pi hA hB =>
      .pi (uInstUnivPreservesTyping sub hA) (uInstUnivPreservesTyping sub hB)
    | _, _, _, .lam hA hb =>
      .lam (uInstUnivPreservesTyping sub hA) (uInstUnivPreservesTyping sub hb)
    | _, _, _, .app hf ha => by
      rw [instUnivSubst sub 0 _ _]
      exact .app (uInstUnivPreservesTyping sub hf) (uInstUnivPreservesTyping sub ha)
    | _, _, _, .letBind hT hv hb => by
      rw [instUnivSubst sub 0 _ _]
      exact .letBind (uInstUnivPreservesTyping sub hT)
                     (uInstUnivPreservesTyping sub hv)
                     (uInstUnivPreservesTyping sub hb)
    | _, _, _, .fix hyun hT hb => by
      have ihb := uInstUnivPreservesTyping sub hb
      rw [instUnivShift sub 1 0 _] at ihb
      exact .fix hyun (uInstUnivPreservesTyping sub hT) ihb
    | _, _, _, .ind tag lvls entry hen => by
      have hlev : instLevel sub (instLevel (levelAt lvls) entry.arityLvl) =
          instLevel (levelAt (lvls.map (instLevel sub))) entry.arityLvl :=
        (instLevelComp (levelAt lvls) sub entry.arityLvl).trans
          (instLevelPtwise (fun p => (levelAtMap sub lvls p).symm) entry.arityLvl)
      change UHasType env sig w _ (.ind tag (lvls.map (instLevel sub)))
        (.sort (instLevel sub (instLevel (levelAt lvls) entry.arityLvl)))
      rw [hlev]
      exact .ind tag (lvls.map (instLevel sub)) entry hen
    | _, _, _, .ctor tag ci lvls args entry spec hen hsp hargs =>
      .ctor tag ci (lvls.map (instLevel sub)) (instUnivList sub args) entry spec hen hsp
        (uInstUnivPreservesTypingArgs sub hargs)
    | _, _, _, .recTm tag ml lvls m mins maj entry hen hgate hm hmins hmaj =>
      .recTm tag (instLevel sub ml) (lvls.map (instLevel sub))
        (instUnivTm sub m) (instUnivList sub mins) (instUnivTm sub maj) entry hen
        (allowsMotiveInstUniv entry sub hgate)
        (uInstUnivPreservesTyping sub hm)
        (uInstUnivPreservesTypingMinors sub hmins)
        (uInstUnivPreservesTyping sub hmaj)
    | _, _, _, .conv ht hB hc =>
      .conv (uInstUnivPreservesTyping sub ht)
            (uInstUnivPreservesTyping sub hB)
            (uConvInstUniv sub hc)

  theorem uInstUnivPreservesTypingArgs {env : IndEnv} {sig : Sig} {w : WallMask}
      (sub : Nat → XingLevel) :
      ∀ {Γ : List CtxEntry} {tag : Nat} {lvls : List XingLevel} {fs : List FieldSpec} {as : List UTm},
        UArgsHaveType env sig w Γ tag lvls fs as →
        UArgsHaveType env sig w (instUnivCtx sub Γ) tag (lvls.map (instLevel sub)) fs (instUnivList sub as)
    | _, _, _, _, _, .nil => .nil
    | _, _, _, _, _, .cons ha has => by
      have iha := uInstUnivPreservesTyping sub ha
      rw [instUnivFieldTm] at iha
      exact .cons iha (uInstUnivPreservesTypingArgs sub has)

  theorem uInstUnivPreservesTypingMinors {env : IndEnv} {sig : Sig} {w : WallMask}
      (sub : Nat → XingLevel) :
      ∀ {Γ : List CtxEntry} {tag : Nat} {lvls : List XingLevel} {motive : UTm}
        {ci : Nat} {cs : List CtorSpec} {ms : List UTm},
        UMinorsHaveType env sig w Γ tag lvls motive ci cs ms →
        UMinorsHaveType env sig w (instUnivCtx sub Γ) tag (lvls.map (instLevel sub))
          (instUnivTm sub motive) ci cs (instUnivList sub ms)
    | _, _, _, _, _, _, _, .nil ci => .nil ci
    | _, _, _, _, _, _, _, .cons hm hms => by
      have ihm := uInstUnivPreservesTyping sub hm
      rw [instUnivMinorType] at ihm
      exact .cons ihm (uInstUnivPreservesTypingMinors sub hms)
end

/-! ## 10. Regularity, Context Conversion, Inversions & `uXingSubjectReduction` -/

theorem uArgsHaveTypeLen {env : IndEnv} {sig : Sig} {w : WallMask} :
    ∀ {Γ : List CtxEntry} {tag : Nat} {lvls : List XingLevel} {fs : List FieldSpec} {as : List UTm},
      UArgsHaveType env sig w Γ tag lvls fs as → as.length = fs.length
  | _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, .cons _ hs => congrArg Nat.succ (uArgsHaveTypeLen hs)

theorem uMinorsHaveTypeLen {env : IndEnv} {sig : Sig} {w : WallMask} :
    ∀ {Γ : List CtxEntry} {tag : Nat} {lvls : List XingLevel} {motive : UTm}
      {ci : Nat} {cs : List CtorSpec} {ms : List UTm},
      UMinorsHaveType env sig w Γ tag lvls motive ci cs ms → ms.length = cs.length
  | _, _, _, _, _, _, _, .nil _ => rfl
  | _, _, _, _, _, _, _, .cons _ hs => congrArg Nat.succ (uMinorsHaveTypeLen hs)

theorem uMinorsHaveTypeLookup {env : IndEnv} {sig : Sig} {w : WallMask} :
    ∀ {Γ : List CtxEntry} {tag : Nat} {lvls : List XingLevel} {motive : UTm}
      {ci : Nat} {cs : List CtorSpec} {ms : List UTm},
      UMinorsHaveType env sig w Γ tag lvls motive ci cs ms →
      ∀ (j : Nat) (spec : CtorSpec), getCtorSpec cs j = some spec →
        UHasType env sig w Γ (getTmOrSort0 ms j) (minorType tag (ci + j) lvls motive spec.fields)
  | _, _, _, _, _, _, _, .nil _, _, _, h => by cases h
  | _, _, _, _, _, _, _, .cons hm _, 0, _, h => by
    have heq := Option.some.inj h; rw [← heq, Nat.add_zero]; exact hm
  | _, _, _, _, _, _, _, .cons _ hms, j + 1, spec, h => by
    have ihr := uMinorsHaveTypeLookup hms j spec h
    rw [show _ + 1 + j = _ + (j + 1) from (Nat.succ_add _ j).trans (Nat.add_succ _ j).symm] at ihr
    exact ihr

/-- Inversion lemmas for `UHasType` (modulo `UConv`, equation-compiler recursion on mutual `UHasType`). -/
private theorem uPiInvAux {env : IndEnv} {sig : Sig} {w : WallMask} {Γ : List CtxEntry} {A B : UTm} :
    ∀ {u U : UTm}, UHasType env sig w Γ u U → u = .pi A B →
      ∃ l₁ l₂, UHasType env sig w Γ A (.sort l₁) ∧
        UHasType env sig w (.bind A :: Γ) B (.sort l₂) ∧
        UConv env sig Γ (.sort (.imax l₁ l₂)) U
  | _, _, .pi hA hB, heq => by
    rw [piDomInj heq] at hA hB; rw [piCodInj heq] at hB
    exact ⟨_, _, hA, hB, .refl _⟩
  | _, _, .conv ht _ hc, heq =>
    have ⟨l₁, l₂, hA, hB, hcv⟩ := uPiInvAux ht heq
    ⟨l₁, l₂, hA, hB, .trans hcv hc⟩
  | _, _, .var _, h | _, _, .sort _, h | _, _, .const _ _ _ _ _ _, h
    | _, _, .lam _ _, h | _, _, .app _ _, h | _, _, .letBind _ _ _, h
    | _, _, .fix _ _ _, h | _, _, .ind _ _ _ _, h | _, _, .ctor _ _ _ _ _ _ _ _ _, h
    | _, _, .recTm _ _ _ _ _ _ _ _ _ _ _ _, h => by cases h

theorem uPiInv {env : IndEnv} {sig : Sig} {w : WallMask}
    {Γ : List CtxEntry} {A B T : UTm} (h : UHasType env sig w Γ (.pi A B) T) :
    ∃ l₁ l₂, UHasType env sig w Γ A (.sort l₁) ∧
      UHasType env sig w (.bind A :: Γ) B (.sort l₂) ∧
      UConv env sig Γ (.sort (.imax l₁ l₂)) T :=
  uPiInvAux h rfl

private theorem uLamInvAux {env : IndEnv} {sig : Sig} {w : WallMask} {Γ : List CtxEntry} {A b : UTm} :
    ∀ {u U : UTm}, UHasType env sig w Γ u U → u = .lam A b →
      ∃ l B, UHasType env sig w Γ A (.sort l) ∧
        UHasType env sig w (.bind A :: Γ) b B ∧
        UConv env sig Γ (.pi A B) U
  | _, _, .lam hA hb, heq => by
    cases heq
    exact ⟨_, _, hA, hb, .refl _⟩
  | _, _, .conv ht _ hc, heq =>
    have ⟨l, B, hA, hb, hcv⟩ := uLamInvAux ht heq
    ⟨l, B, hA, hb, .trans hcv hc⟩
  | _, _, .var _, h | _, _, .sort _, h | _, _, .const _ _ _ _ _ _, h
    | _, _, .pi _ _, h | _, _, .app _ _, h | _, _, .letBind _ _ _, h
    | _, _, .fix _ _ _, h | _, _, .ind _ _ _ _, h | _, _, .ctor _ _ _ _ _ _ _ _ _, h
    | _, _, .recTm _ _ _ _ _ _ _ _ _ _ _ _, h => by cases h

theorem uLamInv {env : IndEnv} {sig : Sig} {w : WallMask}
    {Γ : List CtxEntry} {A b T : UTm} (h : UHasType env sig w Γ (.lam A b) T) :
    ∃ l B, UHasType env sig w Γ A (.sort l) ∧
      UHasType env sig w (.bind A :: Γ) b B ∧
      UConv env sig Γ (.pi A B) T :=
  uLamInvAux h rfl

private theorem uAppInvAux {env : IndEnv} {sig : Sig} {w : WallMask} {Γ : List CtxEntry} {f a : UTm} :
    ∀ {u U : UTm}, UHasType env sig w Γ u U → u = .app f a →
      ∃ A B, UHasType env sig w Γ f (.pi A B) ∧
        UHasType env sig w Γ a A ∧
        UConv env sig Γ (substAt 0 a B) U
  | _, _, .app hf ha, heq => by
    cases heq
    exact ⟨_, _, hf, ha, .refl _⟩
  | _, _, .conv ht _ hc, heq =>
    have ⟨A, B, hf, ha, hcv⟩ := uAppInvAux ht heq
    ⟨A, B, hf, ha, .trans hcv hc⟩
  | _, _, .var _, h | _, _, .sort _, h | _, _, .const _ _ _ _ _ _, h
    | _, _, .pi _ _, h | _, _, .lam _ _, h | _, _, .letBind _ _ _, h
    | _, _, .fix _ _ _, h | _, _, .ind _ _ _ _, h | _, _, .ctor _ _ _ _ _ _ _ _ _, h
    | _, _, .recTm _ _ _ _ _ _ _ _ _ _ _ _, h => by cases h

theorem uAppInv {env : IndEnv} {sig : Sig} {w : WallMask}
    {Γ : List CtxEntry} {f a T : UTm} (h : UHasType env sig w Γ (.app f a) T) :
    ∃ A B, UHasType env sig w Γ f (.pi A B) ∧
      UHasType env sig w Γ a A ∧
      UConv env sig Γ (substAt 0 a B) T :=
  uAppInvAux h rfl

private theorem uLetInvAux {env : IndEnv} {sig : Sig} {w : WallMask} {Γ : List CtxEntry} {A v b : UTm} :
    ∀ {u U : UTm}, UHasType env sig w Γ u U → u = .letBind A v b →
      ∃ l B, UHasType env sig w Γ A (.sort l) ∧
        UHasType env sig w Γ v A ∧
        UHasType env sig w (.defn A v :: Γ) b B ∧
        UConv env sig Γ (substAt 0 v B) U
  | _, _, .letBind hT hv hb, heq => by
    cases heq
    exact ⟨_, _, hT, hv, hb, .refl _⟩
  | _, _, .conv ht _ hc, heq =>
    have ⟨l, B, hT, hv, hb, hcv⟩ := uLetInvAux ht heq
    ⟨l, B, hT, hv, hb, .trans hcv hc⟩
  | _, _, .var _, h | _, _, .sort _, h | _, _, .const _ _ _ _ _ _, h
    | _, _, .pi _ _, h | _, _, .lam _ _, h | _, _, .app _ _, h
    | _, _, .fix _ _ _, h | _, _, .ind _ _ _ _, h | _, _, .ctor _ _ _ _ _ _ _ _ _, h
    | _, _, .recTm _ _ _ _ _ _ _ _ _ _ _ _, h => by cases h

theorem uLetInv {env : IndEnv} {sig : Sig} {w : WallMask}
    {Γ : List CtxEntry} {A v b T : UTm} (h : UHasType env sig w Γ (.letBind A v b) T) :
    ∃ l B, UHasType env sig w Γ A (.sort l) ∧
      UHasType env sig w Γ v A ∧
      UHasType env sig w (.defn A v :: Γ) b B ∧
      UConv env sig Γ (substAt 0 v B) T :=
  uLetInvAux h rfl

private theorem uFixInvAux {env : IndEnv} {sig : Sig} {w : WallMask} {Γ : List CtxEntry} {A b : UTm} :
    ∀ {u U : UTm}, UHasType env sig w Γ u U → u = .fix A b →
      w.yun = true ∧
        ∃ l, UHasType env sig w Γ A (.sort l) ∧
          UHasType env sig w (.bind A :: Γ) b (shift 1 0 A) ∧
          UConv env sig Γ A U
  | _, _, .fix hyun hT hb, heq => by
    cases heq
    exact ⟨hyun, _, hT, hb, .refl _⟩
  | _, _, .conv ht _ hc, heq =>
    have ⟨hy, l, hT, hb, hcv⟩ := uFixInvAux ht heq
    ⟨hy, l, hT, hb, .trans hcv hc⟩
  | _, _, .var _, h | _, _, .sort _, h | _, _, .const _ _ _ _ _ _, h
    | _, _, .pi _ _, h | _, _, .lam _ _, h | _, _, .app _ _, h
    | _, _, .letBind _ _ _, h | _, _, .ind _ _ _ _, h | _, _, .ctor _ _ _ _ _ _ _ _ _, h
    | _, _, .recTm _ _ _ _ _ _ _ _ _ _ _ _, h => by cases h

theorem uFixInv {env : IndEnv} {sig : Sig} {w : WallMask}
    {Γ : List CtxEntry} {A b T : UTm} (h : UHasType env sig w Γ (.fix A b) T) :
    w.yun = true ∧
      ∃ l, UHasType env sig w Γ A (.sort l) ∧
        UHasType env sig w (.bind A :: Γ) b (shift 1 0 A) ∧
        UConv env sig Γ A T :=
  uFixInvAux h rfl

private theorem uConstInvAux {env : IndEnv} {sig : Sig} {w : WallMask}
    {Γ : List CtxEntry} {id : Nat} {ls : List XingLevel} :
    ∀ {u U : UTm}, UHasType env sig w Γ u U → u = .const id ls →
      ∃ ty, sig.tyOf id = some ty ∧ ls.length = sig.arity id ∧
        wallLe (sig.wallOf id) w ∧ UConv env sig Γ (instUnivTm (levelAt ls) ty) U
  | _, _, .const id' ls' ty ht hlen hwb, heq => by
    cases heq
    exact ⟨ty, ht, hlen, hwb, .refl _⟩
  | _, _, .conv ht _ hc, heq =>
    have ⟨ty, ht', hlen, hwb, hcv⟩ := uConstInvAux ht heq
    ⟨ty, ht', hlen, hwb, .trans hcv hc⟩
  | _, _, .var _, h | _, _, .sort _, h | _, _, .pi _ _, h
    | _, _, .lam _ _, h | _, _, .app _ _, h | _, _, .letBind _ _ _, h
    | _, _, .fix _ _ _, h | _, _, .ind _ _ _ _, h | _, _, .ctor _ _ _ _ _ _ _ _ _, h
    | _, _, .recTm _ _ _ _ _ _ _ _ _ _ _ _, h => by cases h

theorem uConstInv {env : IndEnv} {sig : Sig} {w : WallMask}
    {Γ : List CtxEntry} {id : Nat} {ls : List XingLevel} {T : UTm}
    (h : UHasType env sig w Γ (.const id ls) T) :
    ∃ ty, sig.tyOf id = some ty ∧ ls.length = sig.arity id ∧
      wallLe (sig.wallOf id) w ∧ UConv env sig Γ (instUnivTm (levelAt ls) ty) T :=
  uConstInvAux h rfl

private theorem uCtorInvAux {env : IndEnv} {sig : Sig} {w : WallMask}
    {Γ : List CtxEntry} {tag ci : Nat} {ls : List XingLevel} {args : List UTm} :
    ∀ {u U : UTm}, UHasType env sig w Γ u U → u = .ctor tag ci ls args →
      ∃ entry spec, env tag = some entry ∧ getCtorSpec entry.ctors ci = some spec ∧
        UArgsHaveType env sig w Γ tag ls spec.fields args ∧
        UConv env sig Γ (.ind tag ls) U
  | _, _, .ctor t c l as entry spec hen hsp hargs, heq => by
    cases heq
    exact ⟨entry, spec, hen, hsp, hargs, .refl _⟩
  | _, _, .conv ht _ hc, heq =>
    have ⟨en, sp, hen, hsp, ha, hcv⟩ := uCtorInvAux ht heq
    ⟨en, sp, hen, hsp, ha, .trans hcv hc⟩
  | _, _, .var _, h | _, _, .sort _, h | _, _, .const _ _ _ _ _ _, h
    | _, _, .pi _ _, h | _, _, .lam _ _, h | _, _, .app _ _, h
    | _, _, .letBind _ _ _, h | _, _, .fix _ _ _, h | _, _, .ind _ _ _ _, h
    | _, _, .recTm _ _ _ _ _ _ _ _ _ _ _ _, h => by cases h

theorem uCtorInv {env : IndEnv} {sig : Sig} {w : WallMask}
    {Γ : List CtxEntry} {tag ci : Nat} {ls : List XingLevel} {args : List UTm} {T : UTm}
    (h : UHasType env sig w Γ (.ctor tag ci ls args) T) :
    ∃ entry spec, env tag = some entry ∧ getCtorSpec entry.ctors ci = some spec ∧
      UArgsHaveType env sig w Γ tag ls spec.fields args ∧
      UConv env sig Γ (.ind tag ls) T :=
  uCtorInvAux h rfl

private theorem uVarInvAux {env : IndEnv} {sig : Sig} {w : WallMask} {Γ : List CtxEntry} {k : Nat} :
    ∀ {u U : UTm}, UHasType env sig w Γ u U → u = .var k →
      ∃ A, lookupTy Γ k = some A ∧ UConv env sig Γ A U
  | _, _, .var hk, heq => by
    cases heq
    exact ⟨_, hk, .refl _⟩
  | _, _, .conv ht _ hc, heq =>
    have ⟨A, hk, hcv⟩ := uVarInvAux ht heq
    ⟨A, hk, .trans hcv hc⟩
  | _, _, .sort _, h | _, _, .const _ _ _ _ _ _, h | _, _, .pi _ _, h
    | _, _, .lam _ _, h | _, _, .app _ _, h | _, _, .letBind _ _ _, h
    | _, _, .fix _ _ _, h | _, _, .ind _ _ _ _, h | _, _, .ctor _ _ _ _ _ _ _ _ _, h
    | _, _, .recTm _ _ _ _ _ _ _ _ _ _ _ _, h => by cases h

theorem uVarInv {env : IndEnv} {sig : Sig} {w : WallMask}
    {Γ : List CtxEntry} {k : Nat} {T : UTm} (h : UHasType env sig w Γ (.var k) T) :
    ∃ A, lookupTy Γ k = some A ∧ UConv env sig Γ A T :=
  uVarInvAux h rfl

private theorem uRecInvAux {env : IndEnv} {sig : Sig} {w : WallMask} {Γ : List CtxEntry}
    {tag : Nat} {ml : XingLevel} {lvls : List XingLevel} {motive : UTm} {minors : List UTm} {major : UTm} :
    ∀ {u U : UTm}, UHasType env sig w Γ u U → u = .recTm tag ml lvls motive minors major →
      ∃ entry, env tag = some entry ∧ allowsMotive entry ml ∧
        UHasType env sig w Γ motive (.pi (.ind tag lvls) (.sort ml)) ∧
        UMinorsHaveType env sig w Γ tag lvls motive 0 entry.ctors minors ∧
        UHasType env sig w Γ major (.ind tag lvls) ∧
        UConv env sig Γ (.app motive major) U
  | _, _, .recTm t' ml' l' m' ms' mj' entry hentry hgate hm hmins hmaj, heq => by
    cases heq
    exact ⟨entry, hentry, hgate, hm, hmins, hmaj, .refl _⟩
  | _, _, .conv ht _ hc, heq =>
    have ⟨en, hen, hg, hm, hms, hmj, hcv⟩ := uRecInvAux ht heq
    ⟨en, hen, hg, hm, hms, hmj, .trans hcv hc⟩
  | _, _, .var _, h | _, _, .sort _, h | _, _, .const _ _ _ _ _ _, h
    | _, _, .pi _ _, h | _, _, .lam _ _, h | _, _, .app _ _, h
    | _, _, .letBind _ _ _, h | _, _, .fix _ _ _, h | _, _, .ind _ _ _ _, h
    | _, _, .ctor _ _ _ _ _ _ _ _ _, h => by cases h

theorem uRecInv {env : IndEnv} {sig : Sig} {w : WallMask} {Γ : List CtxEntry}
    {tag : Nat} {ml : XingLevel} {lvls : List XingLevel} {motive : UTm} {minors : List UTm} {major T : UTm}
    (h : UHasType env sig w Γ (.recTm tag ml lvls motive minors major) T) :
    ∃ entry, env tag = some entry ∧ allowsMotive entry ml ∧
      UHasType env sig w Γ motive (.pi (.ind tag lvls) (.sort ml)) ∧
      UMinorsHaveType env sig w Γ tag lvls motive 0 entry.ctors minors ∧
      UHasType env sig w Γ major (.ind tag lvls) ∧
      UConv env sig Γ (.app motive major) T :=
  uRecInvAux h rfl

/-- Regularity: every lookup in a well-formed context yields a well-sorted type. -/
theorem uLookupTyValid {env : IndEnv} {sig : Sig} {w : WallMask}
    (hsig : SigWf env sig) (henv : EnvWf env) :
    ∀ {Γ : List CtxEntry}, CtxWf env sig w Γ →
      ∀ k A, lookupTy Γ k = some A → ∃ l, UHasType env sig w Γ A (.sort l)
  | [], .nil, _, _, h => by cases h
  | .bind B :: Γ, .bind _ hB, 0, A, h => by
    have heq := Option.some.inj h; rw [← heq]
    exact ⟨_, uWeakening hsig henv Γ (.bind B) hB⟩
  | .defn B v :: Γ, .defn _ hB _ _, 0, A, h => by
    have heq := Option.some.inj h; rw [← heq]
    exact ⟨_, uWeakening hsig henv Γ (.defn B v) hB⟩
  | .bind B :: Γ, .bind hwf _, k + 1, A, h => by
    change (lookupTy Γ k).map (shift 1 0) = some A at h
    cases hl : lookupTy Γ k with
    | none => rw [hl] at h; cases h
    | some A0 =>
      rw [hl] at h
      have heq := Option.some.inj h; rw [← heq]
      have ⟨l, hA0⟩ := uLookupTyValid hsig henv hwf k A0 hl
      exact ⟨l, uWeakening hsig henv Γ (.bind B) hA0⟩
  | .defn B v :: Γ, .defn hwf _ _ _, k + 1, A, h => by
    change (lookupTy Γ k).map (shift 1 0) = some A at h
    cases hl : lookupTy Γ k with
    | none => rw [hl] at h; cases h
    | some A0 =>
      rw [hl] at h
      have heq := Option.some.inj h; rw [← heq]
      have ⟨l, hA0⟩ := uLookupTyValid hsig henv hwf k A0 hl
      exact ⟨l, uWeakening hsig henv Γ (.defn B v) hA0⟩

/-- In a well-formed context, every transparent `defn` value has the declared type! -/
theorem uLookupValHasType {env : IndEnv} {sig : Sig} {w : WallMask}
    (hsig : SigWf env sig) (henv : EnvWf env) :
    ∀ {Γ : List CtxEntry}, CtxWf env sig w Γ →
      ∀ k v, lookupVal Γ k = some v →
        ∃ A, lookupTy Γ k = some A ∧ UHasType env sig w Γ v A
  | [], .nil, _, _, h => by cases h
  | .bind _ :: _, .bind _ _, 0, _, h => by cases h
  | .defn A0 v0 :: Γ, .defn _ _ hv0 _, 0, v, h => by
    have heq := Option.some.inj h; rw [← heq]
    exact ⟨shift 1 0 A0, rfl, uWeakening hsig henv Γ (.defn A0 v0) hv0⟩
  | .bind B :: Γ, .bind hwf _, k + 1, v, h => by
    change (lookupVal Γ k).map (shift 1 0) = some v at h
    cases hl : lookupVal Γ k with
    | none => rw [hl] at h; cases h
    | some v0 =>
      rw [hl] at h
      have heq := Option.some.inj h; rw [← heq]
      have ⟨A0, hty0, hv0⟩ := uLookupValHasType hsig henv hwf k v0 hl
      exact ⟨shift 1 0 A0, by change (lookupTy Γ k).map (shift 1 0) = _; rw [hty0]; rfl,
        uWeakening hsig henv Γ (.bind B) hv0⟩
  | .defn B u :: Γ, .defn hwf _ _ _, k + 1, v, h => by
    change (lookupVal Γ k).map (shift 1 0) = some v at h
    cases hl : lookupVal Γ k with
    | none => rw [hl] at h; cases h
    | some v0 =>
      rw [hl] at h
      have heq := Option.some.inj h; rw [← heq]
      have ⟨A0, hty0, hv0⟩ := uLookupValHasType hsig henv hwf k v0 hl
      exact ⟨shift 1 0 A0, by change (lookupTy Γ k).map (shift 1 0) = _; rw [hty0]; rfl,
        uWeakening hsig henv Γ (.defn B u) hv0⟩

theorem ctxWfToWallBound {env : IndEnv} {sig : Sig} {w : WallMask} :
    ∀ {Γ : List CtxEntry}, CtxWf env sig w Γ → CtxWallBound sig w Γ
  | [], .nil => fun _ _ h => by cases h
  | .bind A :: _, .bind hwf _ => ctxWallBoundBind sig w A (ctxWfToWallBound hwf)
  | .defn A v :: _, .defn hwf _ _ hvb => ctxWallBoundDefn sig w A v hvb (ctxWfToWallBound hwf)

/-- **Regularity:** every well-typed term in a well-formed context has a well-sorted type. -/
theorem uHasTypeValidType {env : IndEnv} {sig : Sig} {w : WallMask}
    (hsig : SigWf env sig) (henv : EnvWf env) :
    ∀ {Γ : List CtxEntry} {t T : UTm}, CtxWf env sig w Γ → UHasType env sig w Γ t T →
      ∃ l, UHasType env sig w Γ T (.sort l)
  | _, _, _, hwf, .var hk => uLookupTyValid hsig henv hwf _ _ hk
  | _, _, _, _, .sort l => ⟨.succ (.succ l), .sort (.succ l)⟩
  | Γ, _, _, _, .const id ls ty ht _ _ => by
    have ⟨l, hty⟩ := hsig.tyValid id ty ht
    have hinst := uInstUnivPreservesTyping (levelAt ls) hty
    have hw := uWeakeningPrefix hsig henv Γ (uHasTypeWallMono (wallLeLi w) hinst)
    change UHasType env sig w (Γ ++ []) (shift Γ.length 0 (instUnivTm (levelAt ls) ty)) (.sort (instLevel (levelAt ls) l)) at hw
    rw [listAppendNil, shiftClosedEq Γ.length 0 _ (isClosedAtMono (Nat.zero_le _) _ (instUnivClosed (levelAt ls) 0 ty (hsig.closedTy id ty ht)))] at hw
    exact ⟨instLevel (levelAt ls) l, hw⟩
  | _, _, _, _, .pi _ _ => ⟨_, .sort _⟩
  | _, _, _, hwf, .lam hA hb => by
    have ⟨_, hB⟩ := uHasTypeValidType hsig henv (.bind hwf hA) hb
    exact ⟨_, .pi hA hB⟩
  | _, _, _, hwf, .app hf ha => by
    have ⟨_, hpi⟩ := uHasTypeValidType hsig henv hwf hf
    have ⟨_, _, _, hB, _⟩ := uPiInv hpi
    exact ⟨_, uSubstPreservesTyping hsig henv hB ha⟩
  | _, _, _, hwf, .letBind hT hv hb => by
    have ⟨_, hB⟩ := uHasTypeValidType hsig henv (.defn hwf hT hv (uHasTypeWallBound hv)) hb
    exact ⟨_, uSubstPreservesTypingDefn hsig henv hB hv⟩
  | _, _, _, _, .fix _ hT _ => ⟨_, hT⟩
  | _, _, _, _, .ind _ _ _ _ => ⟨_, .sort _⟩
  | _, _, _, _, .ctor tag _ lvls _ entry _ hen _ _ => ⟨_, .ind tag lvls entry hen⟩
  | _, _, _, _, .recTm _ ml _ _ _ _ _ _ _ hm _ hmaj => ⟨ml, .app hm hmaj⟩
  | _, _, _, _, .conv _ hB _ => ⟨_, hB⟩

/-! ### Context Conversion (`uCtxConvBind` and `uCtxConvDefn`) -/

private theorem lookupTyBindConv :
    ∀ (P Q : List CtxEntry) (A₁ A₂ : UTm) (k : Nat),
      k ≠ P.length → lookupTy (P ++ .bind A₁ :: Q) k = lookupTy (P ++ .bind A₂ :: Q) k
  | [], _, _, _, 0, hne => absurd rfl hne
  | [], _, _, _, _ + 1, _ => rfl
  | .bind _ :: _, _, _, _, 0, _ => rfl
  | .defn _ _ :: _, _, _, _, 0, _ => rfl
  | .bind _ :: P, Q, A₁, A₂, k + 1, hne =>
    congrArg (Option.map (shift 1 0)) (lookupTyBindConv P Q A₁ A₂ k (fun h => hne (congrArg Nat.succ h)))
  | .defn _ _ :: P, Q, A₁, A₂, k + 1, hne =>
    congrArg (Option.map (shift 1 0)) (lookupTyBindConv P Q A₁ A₂ k (fun h => hne (congrArg Nat.succ h)))

private theorem lookupTyDefnConv :
    ∀ (P Q : List CtxEntry) (A₁ A₂ v₁ v₂ : UTm) (k : Nat),
      k ≠ P.length → lookupTy (P ++ .defn A₁ v₁ :: Q) k = lookupTy (P ++ .defn A₂ v₂ :: Q) k
  | [], _, _, _, _, _, 0, hne => absurd rfl hne
  | [], _, _, _, _, _, _ + 1, _ => rfl
  | .bind _ :: _, _, _, _, _, _, 0, _ => rfl
  | .defn _ _ :: _, _, _, _, _, _, 0, _ => rfl
  | .bind _ :: P, Q, A₁, A₂, v₁, v₂, k + 1, hne =>
    congrArg (Option.map (shift 1 0)) (lookupTyDefnConv P Q A₁ A₂ v₁ v₂ k (fun h => hne (congrArg Nat.succ h)))
  | .defn _ _ :: P, Q, A₁, A₂, v₁, v₂, k + 1, hne =>
    congrArg (Option.map (shift 1 0)) (lookupTyDefnConv P Q A₁ A₂ v₁ v₂ k (fun h => hne (congrArg Nat.succ h)))

private theorem uConvBindIrrelAux {env : IndEnv} {sig : Sig}
    (P Q : List CtxEntry) (A B : UTm) {a b : UTm}
    (h : UConv env sig (P ++ .bind A :: Q) a b) :
    UConv env sig (P ++ .bind B :: Q) a b := by
  induction h with
  | refl t => exact .refl t
  | step hs => exact .step (uStepBindIrrelAux hs P Q A B rfl)
  | level hl => exact .level hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

mutual
  private theorem uCtxConvAux {env : IndEnv} {sig : Sig} {w : WallMask}
      (hsig : SigWf env sig) (henv : EnvWf env) :
      ∀ {Γ : List CtxEntry} {t T : UTm}, UHasType env sig w Γ t T →
        ∀ (P Q : List CtxEntry) (e₁ e₂ : CtxEntry) {l : XingLevel},
          Γ = P ++ e₁ :: Q →
          (match e₁, e₂ with
            | .bind A₁, .bind A₂ =>
              UHasType env sig w Q A₁ (.sort l) ∧ UConv env sig Q A₁ A₂
            | .defn A₁ v₁, .defn A₂ v₂ =>
              UHasType env sig w Q A₁ (.sort l) ∧ UConv env sig Q A₁ A₂ ∧ UConv env sig Q v₁ v₂
            | _, _ => False) →
          UHasType env sig w (P ++ e₂ :: Q) t T
    | _, _, _, .var (k := k) hk, P, Q, e₁, e₂, _, hΓ, hrel => by
      rw [hΓ] at hk
      cases hcmp : natCmp k P.length with
      | lt =>
        have hne : k ≠ P.length := fun heq => by
          have := natCmpOfEq heq; rw [hcmp] at this; exact NatCmp.noConfusion this
        cases e₁ with
        | bind A₁ =>
          cases e₂ with
          | bind A₂ => rw [lookupTyBindConv P Q A₁ A₂ k hne] at hk; exact .var hk
          | defn _ _ => exact False.elim hrel
        | defn A₁ v₁ =>
          cases e₂ with
          | bind _ => exact False.elim hrel
          | defn A₂ v₂ => rw [lookupTyDefnConv P Q A₁ A₂ v₁ v₂ k hne] at hk; exact .var hk
      | gt =>
        have hne : k ≠ P.length := fun heq => by
          have := natCmpOfEq heq; rw [hcmp] at this; exact NatCmp.noConfusion this
        cases e₁ with
        | bind A₁ =>
          cases e₂ with
          | bind A₂ => rw [lookupTyBindConv P Q A₁ A₂ k hne] at hk; exact .var hk
          | defn _ _ => exact False.elim hrel
        | defn A₁ v₁ =>
          cases e₂ with
          | bind _ => exact False.elim hrel
          | defn A₂ v₂ => rw [lookupTyDefnConv P Q A₁ A₂ v₁ v₂ k hne] at hk; exact .var hk
      | eq =>
        have heq := natCmpEqSpec hcmp
        rw [heq] at hk ⊢
        cases e₁ with
        | bind A₁ =>
          cases e₂ with
          | defn _ _ => exact False.elim hrel
          | bind A₂ =>
            have ⟨hA1, hcv⟩ := hrel
            rw [lookupTySubstEq P Q A₁ (.bind A₁) rfl] at hk
            have hT := Option.some.inj hk; rw [← hT]
            have hcv' := uConvShiftMany hsig.closedDef henv (P ++ [.bind A₂]) hcv
            rw [listAppendAssoc, listLengthAppend] at hcv'
            have hA1' := uWeakeningPrefix hsig henv (P ++ [.bind A₂]) hA1
            rw [listAppendAssoc, listLengthAppend] at hA1'
            exact .conv (.var (lookupTySubstEq P Q A₂ (.bind A₂) rfl)) hA1' (.symm hcv')
        | defn A₁ v₁ =>
          cases e₂ with
          | bind _ => exact False.elim hrel
          | defn A₂ v₂ =>
            have ⟨hA1, hcv, _⟩ := hrel
            rw [lookupTySubstEq P Q A₁ (.defn A₁ v₁) rfl] at hk
            have hT := Option.some.inj hk; rw [← hT]
            have hcv' := uConvShiftMany hsig.closedDef henv (P ++ [.defn A₂ v₂]) hcv
            rw [listAppendAssoc, listLengthAppend] at hcv'
            have hA1' := uWeakeningPrefix hsig henv (P ++ [.defn A₂ v₂]) hA1
            rw [listAppendAssoc, listLengthAppend] at hA1'
            exact .conv (.var (lookupTySubstEq P Q A₂ (.defn A₂ v₂) rfl)) hA1' (.symm hcv')
    | _, _, _, .sort l, _, _, _, _, _, _, _ => .sort l
    | _, _, _, .const id ls ty ht hlen hwb, _, _, _, _, _, _, _ => .const id ls ty ht hlen hwb
    | _, _, _, .pi hA hB, P, Q, e₁, e₂, _, hΓ, hrel =>
      .pi (uCtxConvAux hsig henv hA P Q e₁ e₂ hΓ hrel)
          (uCtxConvAux hsig henv hB (.bind _ :: P) Q e₁ e₂ (congrArg (List.cons _) hΓ) hrel)
    | _, _, _, .lam hA hb, P, Q, e₁, e₂, _, hΓ, hrel =>
      .lam (uCtxConvAux hsig henv hA P Q e₁ e₂ hΓ hrel)
           (uCtxConvAux hsig henv hb (.bind _ :: P) Q e₁ e₂ (congrArg (List.cons _) hΓ) hrel)
    | _, _, _, .app hf ha, P, Q, e₁, e₂, _, hΓ, hrel =>
      .app (uCtxConvAux hsig henv hf P Q e₁ e₂ hΓ hrel)
           (uCtxConvAux hsig henv ha P Q e₁ e₂ hΓ hrel)
    | _, _, _, .letBind hT hv hb, P, Q, e₁, e₂, _, hΓ, hrel =>
      .letBind (uCtxConvAux hsig henv hT P Q e₁ e₂ hΓ hrel)
               (uCtxConvAux hsig henv hv P Q e₁ e₂ hΓ hrel)
               (uCtxConvAux hsig henv hb (.defn _ _ :: P) Q e₁ e₂ (congrArg (List.cons _) hΓ) hrel)
    | _, _, _, .fix hyun hT hb, P, Q, e₁, e₂, _, hΓ, hrel =>
      .fix hyun (uCtxConvAux hsig henv hT P Q e₁ e₂ hΓ hrel)
           (uCtxConvAux hsig henv hb (.bind _ :: P) Q e₁ e₂ (congrArg (List.cons _) hΓ) hrel)
    | _, _, _, .ind tag lvls entry hen, _, _, _, _, _, _, _ => .ind tag lvls entry hen
    | _, _, _, .ctor tag ci lvls args entry spec hen hsp hargs, P, Q, e₁, e₂, _, hΓ, hrel =>
      .ctor tag ci lvls args entry spec hen hsp (uCtxConvArgsAux hsig henv hargs P Q e₁ e₂ hΓ hrel)
    | _, _, _, .recTm tag ml lvls m mins maj entry hen hgate hm hmins hmaj, P, Q, e₁, e₂, _, hΓ, hrel =>
      .recTm tag ml lvls m mins maj entry hen hgate
        (uCtxConvAux hsig henv hm P Q e₁ e₂ hΓ hrel)
        (uCtxConvMinorsAux hsig henv hmins P Q e₁ e₂ hΓ hrel)
        (uCtxConvAux hsig henv hmaj P Q e₁ e₂ hΓ hrel)
    | _, _, _, .conv ht hB hc, P, Q, e₁, e₂, _, hΓ, hrel => by
      rw [hΓ] at hc
      exact .conv (uCtxConvAux hsig henv ht P Q e₁ e₂ hΓ hrel)
                  (uCtxConvAux hsig henv hB P Q e₁ e₂ hΓ hrel)
                  (by
                    cases e₁ with
                    | bind A₁ =>
                      cases e₂ with
                      | defn _ _ => exact False.elim hrel
                      | bind A₂ => exact uConvBindIrrelAux P Q A₁ A₂ hc
                    | defn A₁ v₁ =>
                      cases e₂ with
                      | bind _ => exact False.elim hrel
                      | defn A₂ v₂ => exact uConvDefnConv hsig.closedDef henv P Q A₁ A₂ v₁ v₂ hrel.2.2 hc)

  private theorem uCtxConvArgsAux {env : IndEnv} {sig : Sig} {w : WallMask}
      (hsig : SigWf env sig) (henv : EnvWf env) :
      ∀ {Γ : List CtxEntry} {tag : Nat} {lvls : List XingLevel} {fs : List FieldSpec} {as : List UTm},
        UArgsHaveType env sig w Γ tag lvls fs as →
        ∀ (P Q : List CtxEntry) (e₁ e₂ : CtxEntry) {l : XingLevel},
          Γ = P ++ e₁ :: Q →
          (match e₁, e₂ with
            | .bind A₁, .bind A₂ =>
              UHasType env sig w Q A₁ (.sort l) ∧ UConv env sig Q A₁ A₂
            | .defn A₁ v₁, .defn A₂ v₂ =>
              UHasType env sig w Q A₁ (.sort l) ∧ UConv env sig Q A₁ A₂ ∧ UConv env sig Q v₁ v₂
            | _, _ => False) →
          UArgsHaveType env sig w (P ++ e₂ :: Q) tag lvls fs as
    | _, _, _, _, _, .nil, _, _, _, _, _, _, _ => .nil
    | _, _, _, _, _, .cons ha has, P, Q, e₁, e₂, _, hΓ, hrel =>
      .cons (uCtxConvAux hsig henv ha P Q e₁ e₂ hΓ hrel)
            (uCtxConvArgsAux hsig henv has P Q e₁ e₂ hΓ hrel)

  private theorem uCtxConvMinorsAux {env : IndEnv} {sig : Sig} {w : WallMask}
      (hsig : SigWf env sig) (henv : EnvWf env) :
      ∀ {Γ : List CtxEntry} {tag : Nat} {lvls : List XingLevel} {motive : UTm}
        {ci : Nat} {cs : List CtorSpec} {ms : List UTm},
        UMinorsHaveType env sig w Γ tag lvls motive ci cs ms →
        ∀ (P Q : List CtxEntry) (e₁ e₂ : CtxEntry) {l : XingLevel},
          Γ = P ++ e₁ :: Q →
          (match e₁, e₂ with
            | .bind A₁, .bind A₂ =>
              UHasType env sig w Q A₁ (.sort l) ∧ UConv env sig Q A₁ A₂
            | .defn A₁ v₁, .defn A₂ v₂ =>
              UHasType env sig w Q A₁ (.sort l) ∧ UConv env sig Q A₁ A₂ ∧ UConv env sig Q v₁ v₂
            | _, _ => False) →
          UMinorsHaveType env sig w (P ++ e₂ :: Q) tag lvls motive ci cs ms
    | _, _, _, _, _, _, _, .nil ci, _, _, _, _, _, _, _ => .nil ci
    | _, _, _, _, _, _, _, .cons hm hms, P, Q, e₁, e₂, _, hΓ, hrel =>
      .cons (uCtxConvAux hsig henv hm P Q e₁ e₂ hΓ hrel)
            (uCtxConvMinorsAux hsig henv hms P Q e₁ e₂ hΓ hrel)
end

theorem uCtxConvBind {env : IndEnv} {sig : Sig} {w : WallMask}
    (hsig : SigWf env sig) (henv : EnvWf env)
    {Γ : List CtxEntry} {A₁ A₂ t T : UTm} {l : XingLevel}
    (hA1 : UHasType env sig w Γ A₁ (.sort l)) (hcv : UConv env sig Γ A₁ A₂)
    (ht : UHasType env sig w (.bind A₁ :: Γ) t T) :
    UHasType env sig w (.bind A₂ :: Γ) t T :=
  uCtxConvAux hsig henv ht [] Γ (.bind A₁) (.bind A₂) rfl ⟨hA1, hcv⟩

theorem uCtxConvDefn {env : IndEnv} {sig : Sig} {w : WallMask}
    (hsig : SigWf env sig) (henv : EnvWf env)
    {Γ : List CtxEntry} {A₁ A₂ v₁ v₂ t T : UTm} {l : XingLevel}
    (hA1 : UHasType env sig w Γ A₁ (.sort l))
    (hcA : UConv env sig Γ A₁ A₂) (hcv : UConv env sig Γ v₁ v₂)
    (ht : UHasType env sig w (.defn A₁ v₁ :: Γ) t T) :
    UHasType env sig w (.defn A₂ v₂ :: Γ) t T :=
  uCtxConvAux hsig henv ht [] Γ (.defn A₁ v₁) (.defn A₂ v₂) rfl ⟨hA1, hcA, hcv⟩

/-! ### `uIotaSubjectReduction` Helpers -/

/-- The binder domains of a `posArrow` field, each typed at the level declared for it. -/
def DomsHaveSorts (env : IndEnv) (sig : Sig) (Γ : List CtxEntry) (lvls : List XingLevel) :
    List UTm → List XingLevel → Prop
  | [], [] => True
  | d :: ds, l :: ls =>
    UHasType env sig WallMask.li Γ (instUnivTm (levelAt lvls) d) (.sort (instLevel (levelAt lvls) l)) ∧
      DomsHaveSorts env sig Γ lvls ds ls
  | _, _ => False

theorem domsHaveSortsMem {env : IndEnv} {sig : Sig} {Γ : List CtxEntry} {lvls : List XingLevel} :
    ∀ {ds : List UTm} {ls : List XingLevel}, DomsHaveSorts env sig Γ lvls ds ls →
      ∀ d, d ∈ ds → ∃ ld, UHasType env sig WallMask.li Γ (instUnivTm (levelAt lvls) d) (.sort ld)
  | [], _, _, _, hd => nomatch hd
  | _ :: _, [], h, _, _ => h.elim
  | _ :: _, _ :: _, h, _, .head _ => ⟨_, h.1⟩
  | _ :: _, _ :: _, h, d, .tail _ hd => domsHaveSortsMem h.2 d hd

/-- Every constructor field is a type at exactly the level its `FieldSpec` declares, so the
    levels compared in `EnvWf` are the real ones. -/
def EnvTypesWf (env : IndEnv) (sig : Sig) : Prop :=
  ∀ tag entry, env tag = some entry →
    ∀ spec, (∃ ci, getCtorSpec entry.ctors ci = some spec) →
      (∀ ty l, .nonRec ty l ∈ spec.fields →
        ∀ Γ lvls, UHasType env sig WallMask.li Γ (instUnivTm (levelAt lvls) ty) (.sort (instLevel (levelAt lvls) l))) ∧
      (∀ doms dlvls, .posArrow doms dlvls ∈ spec.fields →
        ∀ Γ lvls, DomsHaveSorts env sig Γ lvls doms dlvls)

private def zipSpecsArgs : List FieldSpec → List UTm → List (FieldSpec × UTm)
  | [], _ => []
  | _ :: _, [] => []
  | f :: fs, a :: as => (f, a) :: zipSpecsArgs fs as

private theorem zipSpecsArgsMapSnd :
    ∀ (fs : List FieldSpec) (as : List UTm), as.length = fs.length → (zipSpecsArgs fs as).map Prod.snd = as
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | _ :: fs, _ :: as, h => congrArg (List.cons _) (zipSpecsArgsMapSnd fs as (Nat.succ.inj h))

private theorem argsHaveTypeLookup {env : IndEnv} {sig : Sig} {w : WallMask} :
    ∀ {Γ : List CtxEntry} {tag : Nat} {lvls : List XingLevel} {fs : List FieldSpec} {as : List UTm},
      UArgsHaveType env sig w Γ tag lvls fs as →
      ∀ {f : FieldSpec} {x : UTm}, (f, x) ∈ zipSpecsArgs fs as →
        UHasType env sig w Γ x (fieldTm tag lvls f)
  | _, _, _, _, _, .nil, _, _, hm => nomatch hm
  | _, _, _, _, _, .cons ha _, _, _, .head _ => ha
  | _, _, _, _, _, .cons _ has, _, _, .tail _ ht => argsHaveTypeLookup has ht

private theorem memZipSpecsArgs {fs : List FieldSpec} {as : List UTm} {f : FieldSpec} {x : UTm}
    (h : (f, x) ∈ zipSpecsArgs fs as) : f ∈ fs := by
  induction fs generalizing as with
  | nil => cases h
  | cons _ fs ih =>
    cases as with
    | nil => cases h
    | cons _ as =>
      cases h with
      | head => exact List.Mem.head _
      | tail _ ht => exact List.Mem.tail _ (ih ht)

private theorem substIhPisPeel {tag : Nat} {lvls : List XingLevel} {motive ih : UTm}
    (rest : List (FieldSpec × UTm)) (ret : UTm) (hrest : pairsFieldsClosed rest = true) :
    substAt 0 ih (mkIhPis tag lvls (shift 1 0 motive) (shiftPairs 1 0 rest) (shift 1 0 ret)) =
    mkIhPis tag lvls motive rest ret := by
  rw [substMkIhPisClosed 0 ih tag lvls _ _ _ (by rw [pairsFieldsClosedShift]; exact hrest),
      substShiftCancel 0 ih motive, substPairsShiftCancel 0 ih rest, substShiftCancel 0 ih ret]

private theorem applyFieldArgsTyping {env : IndEnv} {sig : Sig} {w : WallMask}
    (hsig : SigWf env sig) (henv : EnvWf env) {Γ : List CtxEntry}
    {tag ci : Nat} {lvls : List XingLevel} {motive : UTm} :
    ∀ (fs : List FieldSpec) (acc : List (FieldSpec × UTm)) (xs : List UTm) {fn : UTm},
      allFieldsClosed fs = true → pairsFieldsClosed acc = true →
      UArgsHaveType env sig w Γ tag lvls fs xs →
      UHasType env sig w Γ fn (mkMinorTypeAux tag ci lvls motive acc fs) →
      let pairs := acc.reverse ++ zipSpecsArgs fs xs
      UHasType env sig w Γ (mkApps fn xs)
        (mkIhPis tag lvls motive pairs (.app motive (.ctor tag ci lvls (pairs.map Prod.snd))))
  | [], acc, [], fn, _, _, .nil, hfn => by
    show UHasType env sig w Γ fn
      (mkIhPis tag lvls motive (acc.reverse ++ []) (.app motive (.ctor tag ci lvls ((acc.reverse ++ []).map Prod.snd))))
    rw [listAppendNil]; exact hfn
  | f :: fs, acc, x :: xs, fn, hfs, hacc, .cons hx hxs, hfn => by
    have ⟨hf, hrest⟩ := boolAndTrue hfs
    have hstep := UHasType.app hfn hx
    rw [substMkMinorTypeAux 0 x tag ci lvls _ fs _ hrest
          (show pairsFieldsClosed ((f, .var 0) :: shiftPairs 1 0 acc) = true from
            boolAndIntro hf (by rw [pairsFieldsClosedShift]; exact hacc)),
        substShiftCancel 0 x motive] at hstep
    change UHasType env sig w Γ (.app fn x)
      (mkMinorTypeAux tag ci lvls motive ((f, x) :: substPairs 0 x (shiftPairs 1 0 acc)) fs) at hstep
    rw [substPairsShiftCancel 0 x acc] at hstep
    have hrec := applyFieldArgsTyping hsig henv fs ((f, x) :: acc) xs hrest (boolAndIntro hf hacc) hxs hstep
    have hpair : ((f, x) :: acc).reverse ++ zipSpecsArgs fs xs =
        acc.reverse ++ zipSpecsArgs (f :: fs) (x :: xs) := by
      rw [listReverseConsClean, listAppendAssoc]; rfl
    dsimp only at hrec ⊢
    rw [hpair] at hrec
    exact hrec

private theorem applyIhsTyping {env : IndEnv} {sig : Sig} {w : WallMask}
    {Γ : List CtxEntry} {tag : Nat} {ml : XingLevel} {lvls : List XingLevel}
    {motive : UTm} {mins : List UTm} :
    ∀ (ps : List (FieldSpec × UTm)) {fn : UTm} {ret : UTm},
      pairsFieldsClosed ps = true →
      (∀ p, p ∈ ps → match ihFn tag ml lvls motive mins p.1 p.2, ihDomain motive tag lvls p.1 p.2 with
        | some ih, some dom => UHasType env sig w Γ ih dom
        | none, none => True
        | _, _ => False) →
      UHasType env sig w Γ fn (mkIhPis tag lvls motive ps ret) →
      UHasType env sig w Γ
        (mkApps fn (ps.foldr (fun p acc => match ihFn tag ml lvls motive mins p.1 p.2 with
          | none => acc | some ih => ih :: acc) [])) ret
  | [], _, _, _, _, hfn => hfn
  | (f, x) :: rest, fn, ret, hcl, hihs, hfn => by
    have ⟨_, hrest⟩ := boolAndTrue hcl
    have hhead := hihs (f, x) (List.Mem.head _)
    have htail : ∀ p, p ∈ rest → match ihFn tag ml lvls motive mins p.1 p.2, ihDomain motive tag lvls p.1 p.2 with
        | some ih, some dom => UHasType env sig w Γ ih dom | none, none => True | _, _ => False :=
      fun p hp => hihs p (List.Mem.tail _ hp)
    rw [mkIhPisCons] at hfn
    cases hfx : ihFn tag ml lvls motive mins f x with
    | none =>
      cases hd : ihDomain motive tag lvls f x with
      | none =>
        rw [hd] at hfn
        show UHasType env sig w Γ
          (mkApps fn (match ihFn tag ml lvls motive mins f x with | none => _ | some ih => ih :: _)) ret
        rw [hfx]
        exact applyIhsTyping rest hrest htail hfn
      | some _ => rw [hfx, hd] at hhead; exact False.elim hhead
    | some ih =>
      cases hd : ihDomain motive tag lvls f x with
      | none => rw [hfx, hd] at hhead; exact False.elim hhead
      | some dom =>
        rw [hfx, hd] at hhead
        rw [hd] at hfn
        have hstep := UHasType.app hfn hhead
        rw [substIhPisPeel rest ret hrest] at hstep
        show UHasType env sig w Γ
          (mkApps fn (match ihFn tag ml lvls motive mins f x with | none => _ | some ih' => ih' :: _)) ret
        rw [hfx]
        exact applyIhsTyping rest hrest htail hstep

private theorem buildIhsEqFoldr (tag : Nat) (ml : XingLevel) (lvls : List XingLevel)
    (motive : UTm) (mins : List UTm) :
    ∀ (fs : List FieldSpec) (args : List UTm),
      buildIhs tag ml lvls motive mins fs args =
      (zipSpecsArgs fs args).foldr (fun p acc =>
        match ihFn tag ml lvls motive mins p.1 p.2 with
        | none => acc | some ih => ih :: acc) []
  | [], _ => rfl
  | _ :: _, [] => rfl
  | f :: fs, a :: as => by
    show (match ihFn tag ml lvls motive mins f a with
        | none => buildIhs tag ml lvls motive mins fs as
        | some t => t :: buildIhs tag ml lvls motive mins fs as) =
      (match ihFn tag ml lvls motive mins f a with
        | none => (zipSpecsArgs fs as).foldr _ []
        | some t => t :: (zipSpecsArgs fs as).foldr _ [])
    rw [buildIhsEqFoldr tag ml lvls motive mins fs as]

private theorem pairsFieldsClosedOfZip :
    ∀ (fs : List FieldSpec) (as : List UTm), allFieldsClosed fs = true →
      pairsFieldsClosed (zipSpecsArgs fs as) = true
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: fs, _ :: as, h =>
    have ⟨hf, hfs⟩ := boolAndTrue h
    boolAndIntro hf (pairsFieldsClosedOfZip fs as hfs)

private theorem shiftRevVarsSnoc : ∀ (k : Nat),
    shiftList 1 0 (revVars k) ++ [.var 0] = revVars (k + 1)
  | 0 => rfl
  | k + 1 => by
    show UTm.var (k + 1) :: (shiftList 1 0 (revVars k) ++ [.var 0]) = UTm.var (k + 1) :: revVars (k + 1)
    exact congrArg (List.cons (.var (k + 1))) (shiftRevVarsSnoc k)

private theorem mkAppsSnoc : ∀ (xs : List UTm) (f a : UTm),
    mkApps f (xs ++ [a]) = .app (mkApps f xs) a
  | [], _, _ => rfl
  | x :: xs, f, a => mkAppsSnoc xs (.app f x) a

private theorem mkAppsShiftRevVarsApp (k : Nat) (x : UTm) :
    .app (mkApps (shift (k + 1) 0 x) (shiftList 1 0 (revVars k))) (.var 0) =
    mkApps (shift (k + 1) 0 x) (revVars (k + 1)) := by
  rw [← mkAppsSnoc, shiftRevVarsSnoc]

private theorem isClosedAtListMem : ∀ {ds : List UTm} {d : UTm},
    isClosedAtList 0 ds = true → d ∈ ds → isClosedAt 0 d = true
  | [], _, _, hm => nomatch hm
  | _ :: _, _, h, .head _ => (boolAndTrue h).1
  | _ :: _, _, h, .tail _ ht => isClosedAtListMem (boolAndTrue h).2 ht

private theorem mkPosArrowIhAux {env : IndEnv} {sig : Sig} {w : WallMask}
    (hsig : SigWf env sig) (henv : EnvWf env)
    {tag : Nat} {ml : XingLevel} {lvls : List XingLevel}
    {entry : IndEntry} (hentry : env tag = some entry) (hgate : allowsMotive entry ml) :
    ∀ (ds : List UTm) (k : Nat) {Γ : List CtxEntry} {motive : UTm} {mins : List UTm} {x : UTm},
      isClosedAtList 0 ds = true →
      (∀ d, d ∈ ds → ∃ ld, UHasType env sig w Γ d (.sort ld)) →
      UHasType env sig w Γ motive (.pi (.ind tag lvls) (.sort ml)) →
      UMinorsHaveType env sig w Γ tag lvls motive 0 entry.ctors mins →
      UHasType env sig w Γ (mkApps (shift k 0 x) (revVars k)) (mkPis ds (.ind tag lvls)) →
      UHasType env sig w Γ
        (mkLams ds (.recTm tag ml lvls (shift ds.length 0 motive) (shiftList ds.length 0 mins)
          (mkApps (shift (k + ds.length) 0 x) (revVars (k + ds.length)))))
        (mkPis ds (.app (shift ds.length 0 motive)
          (mkApps (shift (k + ds.length) 0 x) (revVars (k + ds.length)))))
  | [], k, _, motive, mins, x, _, _, hm, hmins, hx => by
    change UHasType env sig w _
      (.recTm tag ml lvls (shift 0 0 motive) (shiftList 0 0 mins) (mkApps (shift (k + 0) 0 x) (revVars (k + 0))))
      (.app (shift 0 0 motive) (mkApps (shift (k + 0) 0 x) (revVars (k + 0))))
    rw [Nat.add_zero, shiftZero 0 motive, shiftListZero 0 mins]
    exact .recTm tag ml lvls motive mins _ entry hentry hgate hm hmins hx
  | d :: ds, k, Γ, motive, mins, x, hcl, hds, hm, hmins, hx => by
    have ⟨hdCl, hdsCl⟩ := boolAndTrue hcl
    have ⟨ld, hd⟩ := hds d (List.Mem.head _)
    have hm1 : UHasType env sig w (.bind d :: Γ) (shift 1 0 motive)
        (.pi (.ind tag lvls) (.sort ml)) := uWeakening hsig henv Γ (.bind d) hm
    have hmins1 : UMinorsHaveType env sig w (.bind d :: Γ) tag lvls (shift 1 0 motive) 0 entry.ctors
        (shiftList 1 0 mins) :=
      uWeakeningInsertMinors hsig henv hmins [] Γ (.bind d) rfl
        (fun ci sp hsp => (henv tag entry hentry sp ⟨ci, hsp⟩).1)
    have hds1 : ∀ d', d' ∈ ds → ∃ ld', UHasType env sig w (.bind d :: Γ) d' (.sort ld') := by
      intro d' hd'
      have ⟨ld', ht⟩ := hds d' (List.Mem.tail _ hd')
      have hw := uWeakening hsig henv Γ (.bind d) ht
      rw [shiftClosedEq 1 0 d' (isClosedAtListMem hdsCl hd')] at hw
      exact ⟨ld', hw⟩
    have hx1 : UHasType env sig w (.bind d :: Γ) (shift 1 0 (mkApps (shift k 0 x) (revVars k)))
        (shift 1 0 (mkPis (d :: ds) (.ind tag lvls))) :=
      uWeakening hsig henv Γ (.bind d) hx
    rw [shiftMkApps, shiftAdd k 1 0 x,
        show shift 1 0 (mkPis (d :: ds) (.ind tag lvls)) = .pi d (mkPis ds (.ind tag lvls)) from by
          change UTm.pi (shift 1 0 d) (shift 1 1 (mkPis ds (.ind tag lvls))) = _
          rw [shiftClosedEq 1 0 d hdCl,
              shiftMkPisClosed 1 ds 1 (.ind tag lvls) (isClosedAtMonoList (Nat.zero_le 1) ds hdsCl)]
          rfl] at hx1
    have hd0 : UHasType env sig w (.bind d :: Γ) (.var 0) d :=
      .var (by change some (shift 1 0 d) = some d; rw [shiftClosedEq 1 0 d hdCl])
    have hxApp := UHasType.app hx1 hd0
    rw [mkAppsShiftRevVarsApp k x,
        substMkPisClosed (.var 0) ds 0 (.ind tag lvls) hdsCl] at hxApp
    have hrec := mkPosArrowIhAux hsig henv hentry hgate ds (k + 1) hdsCl hds1 hm1 hmins1 hxApp
    have hidx : (k + 1) + ds.length = k + (ds.length + 1) :=
      (Nat.add_assoc k 1 ds.length).trans (congrArg (Nat.add k) (Nat.add_comm 1 ds.length))
    have hdl : 1 + ds.length = ds.length + 1 := Nat.add_comm 1 ds.length
    rw [hidx, shiftAdd 1 ds.length 0 motive, shiftListAdd 1 ds.length 0 mins, hdl] at hrec
    exact .lam hd hrec

private theorem fieldTmLevelEq {tag : Nat} {l₁ l₂ : List XingLevel} (hl : LevelListEq l₁ l₂) (f : FieldSpec) :
    TermLevelEq (fieldTm tag l₁ f) (fieldTm tag l₂ f) := by
  cases f with
  | nonRec ty _ => exact termLevelEqInstUniv (levelListEqAt hl) ty
  | directRec => exact .ind tag hl
  | posArrow doms _ =>
    exact termLevelEqMkPis (termListLevelEqInstUniv (levelListEqAt hl) doms) (.ind tag hl)

private theorem uArgsConvertLvls {env : IndEnv} {sig : Sig} {w : WallMask}
    (hsig : SigWf env sig) (henv : EnvWf env) {Γ : List CtxEntry} {tag : Nat} {l₁ l₂ : List XingLevel}
    (hl : LevelListEq l₁ l₂) :
    ∀ {fs : List FieldSpec} {as : List UTm},
      UArgsHaveType env sig w Γ tag l₁ fs as →
      (∀ f, f ∈ fs → ∃ lf, UHasType env sig w Γ (fieldTm tag l₂ f) (.sort lf)) →
      UArgsHaveType env sig w Γ tag l₂ fs as
  | [], [], .nil, _ => .nil
  | f :: fs, _ :: _, .cons ha has, hfs =>
    have ⟨lf, hlf⟩ := hfs f (List.Mem.head _)
    .cons (.conv ha hlf (.level (fieldTmLevelEq hl f)))
      (uArgsConvertLvls hsig henv hl has (fun g hg => hfs g (List.Mem.tail _ hg)))

/-- **Iota Subject Reduction** (for all `nonRec`, `directRec`, and `posArrow` fields). -/
theorem uIotaSubjectReduction {env : IndEnv} {sig : Sig} {w : WallMask}
    (hsig : SigWf env sig) (henv : EnvWf env) (htwf : EnvTypesWf env sig)
    {Γ : List CtxEntry} {tag ci : Nat} {ml : XingLevel} {lvls clvls : List XingLevel}
    {motive : UTm} {minors args : List UTm} {spec : CtorSpec}
    (hspec : lookupCtorSpec env tag ci = some spec)
    (hrec : UHasType env sig w Γ (.recTm tag ml lvls motive minors (.ctor tag ci clvls args))
                                 (.app motive (.ctor tag ci clvls args)))
    (hargsLvls : ∀ f, f ∈ spec.fields → ∃ lf, UHasType env sig w Γ (fieldTm tag lvls f) (.sort lf)) :
    UHasType env sig w Γ (iotaRhs tag ci ml lvls motive minors args spec.fields)
                         (.app motive (.ctor tag ci lvls args)) := by
  have ⟨entry, hentry, hgate, hm, hmins, hmaj, _⟩ := uRecInv hrec
  have ⟨entry2, spec2, hentry2, hsp2, hargs, hcv⟩ := uCtorInv hmaj
  have heeq : entry2 = entry := Option.some.inj (hentry2.symm.trans hentry)
  rw [heeq] at hsp2
  unfold lookupCtorSpec at hspec; rw [hentry] at hspec
  have hspeq : spec2 = spec := Option.some.inj (hsp2.symm.trans hspec)
  rw [hspeq] at hargs
  have ⟨_, hlvlsEq⟩ := uConvIndInj hsig.closedDef henv hcv
  have hargs' := uArgsConvertLvls hsig henv hlvlsEq hargs hargsLvls
  have hminor := uMinorsHaveTypeLookup hmins ci spec hspec
  rw [Nat.zero_add] at hminor
  have hcl : allFieldsClosed spec.fields = true := (henv tag entry hentry spec ⟨ci, hspec⟩).1
  have hargLen : args.length = spec.fields.length := uArgsHaveTypeLen hargs'
  have hfieldTy := applyFieldArgsTyping hsig henv spec.fields [] args hcl rfl hargs' hminor
  dsimp only at hfieldTy
  have hzipEq : (zipSpecsArgs spec.fields args).map Prod.snd = args :=
    zipSpecsArgsMapSnd spec.fields args hargLen
  change UHasType env sig w Γ (mkApps _ args)
    (mkIhPis tag lvls motive (zipSpecsArgs spec.fields args)
      (.app motive (.ctor tag ci lvls ((zipSpecsArgs spec.fields args).map Prod.snd)))) at hfieldTy
  rw [hzipEq] at hfieldTy
  have hihs : ∀ p, p ∈ zipSpecsArgs spec.fields args →
      match ihFn tag ml lvls motive minors p.1 p.2, ihDomain motive tag lvls p.1 p.2 with
      | some ih, some dom => UHasType env sig w Γ ih dom
      | none, none => True
      | _, _ => False := by
    intro ⟨f, x⟩ hmem
    have hfmem : f ∈ spec.fields := memZipSpecsArgs hmem
    have hx := argsHaveTypeLookup hargs' hmem
    cases f with
    | nonRec _ _ => trivial
    | directRec => exact .recTm tag ml lvls motive minors x entry hentry hgate hm hmins hx
    | posArrow doms dlvls =>
      have hdomCl : isClosedAtList 0 (instUnivList (levelAt lvls) doms) = true := by
        have auxCl : ∀ fs : List FieldSpec, allFieldsClosed fs = true →
            .posArrow doms dlvls ∈ fs → isClosedAtList 0 doms = true := by
          intro fs hfs hfm
          induction fs with
          | nil => cases hfm
          | cons g gs ihg =>
            have ⟨hg, hgs⟩ := boolAndTrue hfs
            cases hfm with
            | head => exact hg
            | tail _ htl => exact ihg hgs htl
        exact instUnivClosedList (levelAt lvls) 0 doms (auxCl spec.fields hcl hfmem)
      have hdsS : ∀ d, d ∈ instUnivList (levelAt lvls) doms →
          ∃ ld, UHasType env sig w Γ d (.sort ld) := by
        intro d hd
        have auxMem : ∀ xs : List UTm, ∀ y, y ∈ instUnivList (levelAt lvls) xs →
            ∃ y0, y0 ∈ xs ∧ y = instUnivTm (levelAt lvls) y0 := by
          intro xs y hy; induction xs with
          | nil => cases hy
          | cons a as iha =>
            cases hy with
            | head => exact ⟨a, List.Mem.head _, rfl⟩
            | tail _ ht' =>
              have ⟨y0, hm0, heq0⟩ := iha ht'
              exact ⟨y0, List.Mem.tail _ hm0, heq0⟩
        have ⟨d0, hd0, heq0⟩ := auxMem doms d hd
        rw [heq0]
        have ⟨ld, hld⟩ := domsHaveSortsMem ((htwf tag entry hentry spec ⟨ci, hspec⟩).2 doms dlvls hfmem Γ lvls) d0 hd0
        exact ⟨ld, uHasTypeWallMono (wallLeLi w) hld⟩
      have hx0 : UHasType env sig w Γ (mkApps (shift 0 0 x) (revVars 0))
          (mkPis (instUnivList (levelAt lvls) doms) (.ind tag lvls)) := by
        rw [shiftZero 0 x]; exact hx
      have hres := mkPosArrowIhAux hsig henv hentry hgate (instUnivList (levelAt lvls) doms) 0
        hdomCl hdsS hm hmins hx0
      rw [instUnivListLen (levelAt lvls) doms, Nat.zero_add] at hres
      exact hres
  have hres := applyIhsTyping (zipSpecsArgs spec.fields args)
    (pairsFieldsClosedOfZip spec.fields args hcl) hihs hfieldTy
  rw [← buildIhsEqFoldr tag ml lvls motive minors spec.fields args] at hres
  have mkAppsAppend : ∀ (f : UTm) (xs ys : List UTm), mkApps (mkApps f xs) ys = mkApps f (xs ++ ys) := by
    intro f xs; induction xs generalizing f with
    | nil => intro ys; rfl
    | cons x xs ih => intro ys; exact ih (.app f x) ys
  rw [mkAppsAppend] at hres
  unfold iotaRhs
  exact hres

/-- Well-formedness of global constant definitions: body matches declared type under `sig.wallOf id`. -/
def SigDefsWf (env : IndEnv) (sig : Sig) : Prop :=
  ∀ id d ty, sig.defOf id = some d → sig.tyOf id = some ty →
    UHasType env sig (sig.wallOf id) [] d ty

/-- Every constructor field, read in any context, is a type. -/
theorem fieldTmSortOfEnv {env : IndEnv} {sig : Sig} {w : WallMask}
    (hsig : SigWf env sig) (henv : EnvWf env)
    (htwf : EnvTypesWf env sig) {tag ci : Nat} {entry : IndEntry} {spec : CtorSpec}
    (hentry : env tag = some entry) (hspec : getCtorSpec entry.ctors ci = some spec)
    (Γ : List CtxEntry) (lvls : List XingLevel) {f : FieldSpec} (hfmem : f ∈ spec.fields) :
    ∃ lf, UHasType env sig w Γ (fieldTm tag lvls f) (.sort lf) := by
  cases f with
  | nonRec ty l =>
    exact ⟨_, uHasTypeWallMono (wallLeLi w) ((htwf tag entry hentry spec ⟨ci, hspec⟩).1 ty l hfmem Γ lvls)⟩
  | directRec => exact ⟨_, .ind tag lvls entry hentry⟩
  | posArrow doms dlvls =>
    have hclF : isClosedAtList 0 doms = true := by
      have auxC : ∀ fs : List FieldSpec, allFieldsClosed fs = true → .posArrow doms dlvls ∈ fs →
          isClosedAtList 0 doms = true := by
        intro fs hfs hfm; induction fs with
        | nil => cases hfm
        | cons g gs ihg =>
          have ⟨hg, hgs⟩ := boolAndTrue hfs
          cases hfm with
          | head => exact hg
          | tail _ ht => exact ihg hgs ht
      exact auxC spec.fields (henv tag entry hentry spec ⟨ci, hspec⟩).1 hfmem
    have auxMkPisCl : ∀ (ds : List UTm) (c : Nat), isClosedAtList c ds = true →
        isClosedAt c (mkPis ds (.ind tag lvls)) = true := by
      intro ds; induction ds with
      | nil => intro _ _; rfl
      | cons d ds ih =>
        intro c hc
        have ⟨hd, hds⟩ := boolAndTrue hc
        exact boolAndIntro hd (ih (c + 1) (isClosedAtMonoList (Nat.le_succ c) ds hds))
    have auxPis : ∀ (ds : List UTm),
        isClosedAtList 0 ds = true →
        (∀ d, d ∈ ds → ∃ ld, UHasType env sig w Γ d (.sort ld)) →
        ∃ lp, UHasType env sig w Γ (mkPis ds (.ind tag lvls)) (.sort lp) := by
      intro ds hclDs hds; induction ds with
      | nil => exact ⟨_, .ind tag lvls entry hentry⟩
      | cons d ds ihd =>
        have ⟨_, hdsCl⟩ := boolAndTrue hclDs
        have ⟨ld, hd⟩ := hds d (List.Mem.head _)
        have ⟨lp, hlp⟩ := ihd hdsCl (fun d' hd' => hds d' (List.Mem.tail _ hd'))
        have hlp1 := uWeakening hsig henv Γ (.bind d) hlp
        rw [shiftClosedEq 1 0 _ (auxMkPisCl ds 0 hdsCl)] at hlp1
        exact ⟨.imax ld lp, .pi hd hlp1⟩
    exact auxPis _ (instUnivClosedList (levelAt lvls) 0 doms hclF) (fun d hd => by
      have auxMem : ∀ xs : List UTm, ∀ y, y ∈ instUnivList (levelAt lvls) xs →
          ∃ y0, y0 ∈ xs ∧ y = instUnivTm (levelAt lvls) y0 := by
        intro xs y hy; induction xs with
        | nil => cases hy
        | cons a as iha =>
          cases hy with
          | head => exact ⟨a, List.Mem.head _, rfl⟩
          | tail _ ht =>
            have ⟨y0, hm0, heq0⟩ := iha ht; exact ⟨y0, List.Mem.tail _ hm0, heq0⟩
      have ⟨d0, hd0, heq0⟩ := auxMem doms d hd
      rw [heq0]
      have ⟨ld, hld⟩ := domsHaveSortsMem ((htwf tag entry hentry spec ⟨ci, hspec⟩).2 doms dlvls hfmem Γ lvls) d0 hd0
      exact ⟨ld, uHasTypeWallMono (wallLeLi w) hld⟩)

private theorem uConvMkPisMotive {env : IndEnv} {sig : Sig}
    (Γ : List CtxEntry) (ds : List UTm) {r₁ r₂ : UTm}
    (h : UConv env sig (ds.reverse.map .bind ++ Γ) r₁ r₂) :
    UConv env sig Γ (mkPis ds r₁) (mkPis ds r₂) := by
  induction ds generalizing Γ with
  | nil => exact h
  | cons d ds ih =>
    have heq : (d :: ds).reverse.map .bind ++ Γ = ds.reverse.map .bind ++ (.bind d :: Γ) := by
      rw [listReverseConsClean, listMapAppend, listAppendAssoc]; rfl
    rw [heq] at h
    exact uConvPi (.refl d) (ih (.bind d :: Γ) h)

private theorem uConvShiftManyBind {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env)
    (P : List CtxEntry) {Γ : List CtxEntry} {a b : UTm} (h : UConv env sig Γ a b) :
    UConv env sig (P ++ Γ) (shift P.length 0 a) (shift P.length 0 b) :=
  uConvShiftMany hc he P h

private theorem uConvIhDomainMotive {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env)
    {Γ : List CtxEntry} {m m' : UTm} (tag : Nat) (lvls : List XingLevel) (f : FieldSpec) (x : UTm)
    (hm : UConv env sig Γ m m') :
    match ihDomain m tag lvls f x, ihDomain m' tag lvls f x with
    | some d1, some d2 => UConv env sig Γ d1 d2
    | none, none => True
    | _, _ => False := by
  cases f with
  | nonRec _ _ => trivial
  | directRec => exact uConvApp hm (.refl x)
  | posArrow doms _ =>
    let ds := instUnivList (levelAt lvls) doms
    let P := ds.reverse.map CtxEntry.bind
    have hlen : P.length = doms.length := (listBindRevLen ds).trans (instUnivListLen (levelAt lvls) doms)
    have hsh := uConvShiftManyBind hc he P hm
    rw [hlen] at hsh
    exact uConvMkPisMotive Γ ds (uConvApp hsh (.refl _))

private theorem uConvMkIhPisMotiveAux {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env)
    (tag : Nat) (lvls : List XingLevel) :
    ∀ (n : Nat) (ps : List (FieldSpec × UTm)) {Γ : List CtxEntry} {m m' ret ret' : UTm},
      ps.length ≤ n →
      UConv env sig Γ m m' → UConv env sig Γ ret ret' →
      UConv env sig Γ (mkIhPis tag lvls m ps ret) (mkIhPis tag lvls m' ps ret')
  | _, [], _, _, _, _, _, _, _, hret => hret
  | 0, _ :: _, _, _, _, _, _, hle, _, _ => absurd hle (Nat.not_succ_le_zero _)
  | n + 1, (f, x) :: rest, Γ, m, m', ret, ret', hle, hm, hret => by
    have hrestLe : rest.length ≤ n := Nat.le_of_succ_le_succ hle
    rw [mkIhPisCons, mkIhPisCons]
    have hdom := uConvIhDomainMotive hc he tag lvls f x hm
    cases hd1 : ihDomain m tag lvls f x with
    | none =>
      cases hd2 : ihDomain m' tag lvls f x with
      | none => exact uConvMkIhPisMotiveAux hc he tag lvls n rest hrestLe hm hret
      | some _ => rw [hd1, hd2] at hdom; exact False.elim hdom
    | some d1 =>
      cases hd2 : ihDomain m' tag lvls f x with
      | none => rw [hd1, hd2] at hdom; exact False.elim hdom
      | some d2 =>
        rw [hd1, hd2] at hdom
        have hm1 := uConvShiftHead hc he Γ (.bind d1) hm
        have hr1 := uConvShiftHead hc he Γ (.bind d1) hret
        exact uConvPi hdom (uConvMkIhPisMotiveAux hc he tag lvls n (shiftPairs 1 0 rest)
          (by rw [shiftPairsLen]; exact hrestLe) hm1 hr1)

private theorem uConvMkIhPisMotive {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env)
    (tag : Nat) (lvls : List XingLevel)
    (ps : List (FieldSpec × UTm)) {Γ : List CtxEntry} {m m' ret ret' : UTm}
    (hm : UConv env sig Γ m m') (hret : UConv env sig Γ ret ret') :
    UConv env sig Γ (mkIhPis tag lvls m ps ret) (mkIhPis tag lvls m' ps ret') :=
  uConvMkIhPisMotiveAux hc he tag lvls ps.length ps (Nat.le_refl _) hm hret

private theorem uConvMkMinorTypeAuxMotive {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env)
    (tag ci : Nat) (lvls : List XingLevel) :
    ∀ (fs : List FieldSpec) (acc : List (FieldSpec × UTm)) {Γ : List CtxEntry} {m m' : UTm},
      UConv env sig Γ m m' →
      UConv env sig Γ (mkMinorTypeAux tag ci lvls m acc fs) (mkMinorTypeAux tag ci lvls m' acc fs)
  | [], acc, _, _, _, hm =>
    uConvMkIhPisMotive hc he tag lvls acc.reverse hm (uConvApp hm (.refl _))
  | f :: fs, acc, Γ, m, m', hm =>
    uConvPi (.refl (fieldTm tag lvls f))
      (uConvMkMinorTypeAuxMotive hc he tag ci lvls fs ((f, .var 0) :: shiftPairs 1 0 acc)
        (uConvShiftHead hc he Γ (.bind (fieldTm tag lvls f)) hm))

private theorem mkIhPisHasSortAux {env : IndEnv} {sig : Sig} {w : WallMask}
    (hsig : SigWf env sig) (henv : EnvWf env)
    {tag : Nat} {lvls : List XingLevel} :
    ∀ (n : Nat) (ps : List (FieldSpec × UTm)) {Γ : List CtxEntry} {motive ret : UTm} {lret : XingLevel},
      ps.length ≤ n → pairsFieldsClosed ps = true →
      (∀ p, p ∈ ps →
        match ihDomain motive tag lvls p.1 p.2 with
        | none => True
        | some dom => ∃ l, UHasType env sig w Γ dom (.sort l)) →
      UHasType env sig w Γ ret (.sort lret) →
      ∃ l, UHasType env sig w Γ (mkIhPis tag lvls motive ps ret) (.sort l)
  | _, [], _, _, _, lret, _, _, _, hret => ⟨lret, hret⟩
  | 0, _ :: _, _, _, _, _, hle, _, _, _ => absurd hle (Nat.not_succ_le_zero _)
  | n + 1, (f, x) :: rest, Γ, motive, ret, lret, hle, hcl, hdoms, hret => by
    have hrestLe : rest.length ≤ n := Nat.le_of_succ_le_succ hle
    have ⟨hf, hrest⟩ := boolAndTrue hcl
    rw [mkIhPisCons]
    have hhead := hdoms (f, x) (List.Mem.head _)
    cases hd : ihDomain motive tag lvls f x with
    | none =>
      exact mkIhPisHasSortAux hsig henv n rest hrestLe hrest (fun p hp => hdoms p (List.Mem.tail _ hp)) hret
    | some dom =>
      rw [hd] at hhead
      have ⟨ld, hld⟩ := hhead
      have hret1 := uWeakening hsig henv Γ (.bind dom) hret
      have htail1 : ∀ p, p ∈ shiftPairs 1 0 rest →
          match ihDomain (shift 1 0 motive) tag lvls p.1 p.2 with
          | none => True
          | some d => ∃ l, UHasType env sig w (.bind dom :: Γ) d (.sort l) := by
        intro ⟨g, y⟩ hmem
        have auxMem : ∀ qs : List (FieldSpec × UTm), ∀ q, q ∈ shiftPairs 1 0 qs →
            ∃ y0, (q.1, y0) ∈ qs ∧ q.2 = shift 1 0 y0 := by
          intro qs q hq; induction qs with
          | nil => cases hq
          | cons p ps ihp =>
            cases hq with
            | head => exact ⟨p.2, List.Mem.head _, rfl⟩
            | tail _ ht =>
              have ⟨y0, hm0, heq0⟩ := ihp ht; exact ⟨y0, List.Mem.tail _ hm0, heq0⟩
        have ⟨y0, hmem0, hy0⟩ := auxMem rest (g, y) hmem
        have hgcl : fieldSpecClosed g = true := by
          have auxC : ∀ qs : List (FieldSpec × UTm), pairsFieldsClosed qs = true →
              (g, y0) ∈ qs → fieldSpecClosed g = true := by
            intro qs hqs hqm; induction qs with
            | nil => cases hqm
            | cons p ps ihp =>
              have ⟨hp, hps⟩ := boolAndTrue hqs
              cases hqm with
              | head => exact hp
              | tail _ ht => exact ihp hps ht
          exact auxC rest hrest hmem0
        have hdSh := shiftIhDomainClosed 1 0 motive tag lvls g y0 hgcl
        have hprev := hdoms (g, y0) (List.Mem.tail _ hmem0)
        rw [hy0, ← hdSh]
        cases h0 : ihDomain motive tag lvls g y0 with
        | none => trivial
        | some d0 =>
          rw [h0] at hprev
          have ⟨ld0, hld0⟩ := hprev
          exact ⟨ld0, uWeakening hsig henv Γ (.bind dom) hld0⟩
      have ⟨lr, hlr⟩ := mkIhPisHasSortAux hsig henv n (shiftPairs 1 0 rest)
        (by rw [shiftPairsLen]; exact hrestLe)
        (by rw [pairsFieldsClosedShift]; exact hrest) htail1 hret1
      exact ⟨.imax ld lr, .pi hld hlr⟩

private theorem mkIhPisHasSort {env : IndEnv} {sig : Sig} {w : WallMask}
    (hsig : SigWf env sig) (henv : EnvWf env)
    {tag : Nat} {ml : XingLevel} {lvls : List XingLevel}
    {entry : IndEntry} (_hentry : env tag = some entry)
    (ps : List (FieldSpec × UTm)) {Γ : List CtxEntry} {motive ret : UTm} {lret : XingLevel}
    (hcl : pairsFieldsClosed ps = true)
    (hdoms : ∀ p, p ∈ ps →
      match ihDomain motive tag lvls p.1 p.2 with
      | none => True
      | some dom => ∃ l, UHasType env sig w Γ dom (.sort l))
    (hret : UHasType env sig w Γ ret (.sort lret)) :
    ∃ l, UHasType env sig w Γ (mkIhPis tag lvls motive ps ret) (.sort l) :=
  mkIhPisHasSortAux hsig henv ps.length ps (Nat.le_refl _) hcl hdoms hret

private theorem ihDomainHasSort {env : IndEnv} {sig : Sig} {w : WallMask}
    (hsig : SigWf env sig) (henv : EnvWf env) (htwf : EnvTypesWf env sig)
    {Γ : List CtxEntry} {tag ci : Nat} {ml : XingLevel} {lvls : List XingLevel}
    {entry : IndEntry} {spec : CtorSpec}
    (hentry : env tag = some entry) (hspec : getCtorSpec entry.ctors ci = some spec)
    {motive : UTm} (hm : UHasType env sig w Γ motive (.pi (.ind tag lvls) (.sort ml)))
    {f : FieldSpec} {x : UTm} (hfmem : f ∈ spec.fields)
    (hcl : fieldSpecClosed f = true)
    (hx : UHasType env sig w Γ x (fieldTm tag lvls f)) :
    match ihDomain motive tag lvls f x with
    | none => True
    | some dom => ∃ l, UHasType env sig w Γ dom (.sort l) := by
  cases f with
  | nonRec _ _ => trivial
  | directRec => exact ⟨ml, .app hm hx⟩
  | posArrow doms dlvls =>
    have hdomCl : isClosedAtList 0 (instUnivList (levelAt lvls) doms) = true :=
      instUnivClosedList (levelAt lvls) 0 doms hcl
    have hdsS : ∀ d, d ∈ instUnivList (levelAt lvls) doms →
        ∃ ld, UHasType env sig w Γ d (.sort ld) := by
      intro d hd
      have auxMem : ∀ xs : List UTm, ∀ y, y ∈ instUnivList (levelAt lvls) xs →
          ∃ y0, y0 ∈ xs ∧ y = instUnivTm (levelAt lvls) y0 := by
        intro xs y hy; induction xs with
        | nil => cases hy
        | cons a as iha =>
          cases hy with
          | head => exact ⟨a, List.Mem.head _, rfl⟩
          | tail _ ht =>
            have ⟨y0, hm0, heq0⟩ := iha ht; exact ⟨y0, List.Mem.tail _ hm0, heq0⟩
      have ⟨d0, hd0, heq0⟩ := auxMem doms d hd
      rw [heq0]
      have ⟨ld, hld⟩ := domsHaveSortsMem ((htwf tag entry hentry spec ⟨ci, hspec⟩).2 doms dlvls hfmem Γ lvls) d0 hd0
      exact ⟨ld, uHasTypeWallMono (wallLeLi w) hld⟩
    have auxPis : ∀ (ds : List UTm) (k : Nat) {Δ : List CtxEntry} {m x0 : UTm},
        isClosedAtList 0 ds = true →
        (∀ d, d ∈ ds → ∃ ld, UHasType env sig w Δ d (.sort ld)) →
        UHasType env sig w Δ m (.pi (.ind tag lvls) (.sort ml)) →
        UHasType env sig w Δ (mkApps (shift k 0 x0) (revVars k)) (mkPis ds (.ind tag lvls)) →
        ∃ l, UHasType env sig w Δ
          (mkPis ds (.app (shift ds.length 0 m)
            (mkApps (shift (k + ds.length) 0 x0) (revVars (k + ds.length))))) (.sort l) := by
      intro ds; induction ds with
      | nil =>
        intro k Δ m x0 _ _ hm0 hx0
        change ∃ l, UHasType env sig w Δ
          (.app (shift 0 0 m) (mkApps (shift (k + 0) 0 x0) (revVars (k + 0)))) (.sort l)
        rw [Nat.add_zero, shiftZero 0 m]
        exact ⟨ml, .app hm0 hx0⟩
      | cons d ds ihd =>
        intro k Δ m x0 hcl' hds' hm0 hx0
        have ⟨hdCl, hdsCl⟩ := boolAndTrue hcl'
        have ⟨ld, hd⟩ := hds' d (List.Mem.head _)
        have hm1 := uWeakening hsig henv Δ (.bind d) hm0
        have hds1 : ∀ d', d' ∈ ds → ∃ ld', UHasType env sig w (.bind d :: Δ) d' (.sort ld') := by
          intro d' hd'
          have ⟨ld', ht⟩ := hds' d' (List.Mem.tail _ hd')
          have hw := uWeakening hsig henv Δ (.bind d) ht
          rw [shiftClosedEq 1 0 d' (isClosedAtListMem hdsCl hd')] at hw
          exact ⟨ld', hw⟩
        have hx1 := uWeakening hsig henv Δ (.bind d) hx0
        rw [shiftMkApps, shiftAdd k 1 0 x0,
            show shift 1 0 (mkPis (d :: ds) (.ind tag lvls)) = .pi d (mkPis ds (.ind tag lvls)) from by
              change UTm.pi (shift 1 0 d) (shift 1 1 (mkPis ds (.ind tag lvls))) = _
              rw [shiftClosedEq 1 0 d hdCl,
                  shiftMkPisClosed 1 ds 1 (.ind tag lvls) (isClosedAtMonoList (Nat.zero_le 1) ds hdsCl)]
              rfl] at hx1
        have hd0 : UHasType env sig w (.bind d :: Δ) (.var 0) d :=
          .var (by change some (shift 1 0 d) = some d; rw [shiftClosedEq 1 0 d hdCl])
        have hxApp := UHasType.app hx1 hd0
        rw [mkAppsShiftRevVarsApp k x0,
            substMkPisClosed (.var 0) ds 0 (.ind tag lvls) hdsCl] at hxApp
        have ⟨lr, hlr⟩ := ihd (k + 1) hdsCl hds1 hm1 hxApp
        have hidx : (k + 1) + ds.length = k + (ds.length + 1) :=
          (Nat.add_assoc k 1 ds.length).trans (congrArg (Nat.add k) (Nat.add_comm 1 ds.length))
        have hdl : 1 + ds.length = ds.length + 1 := Nat.add_comm 1 ds.length
        rw [hidx, shiftAdd 1 ds.length 0 m, hdl] at hlr
        exact ⟨.imax ld lr, .pi hd hlr⟩
    have hx0 : UHasType env sig w Γ (mkApps (shift 0 0 x) (revVars 0))
        (mkPis (instUnivList (levelAt lvls) doms) (.ind tag lvls)) := by
      rw [shiftZero 0 x]; exact hx
    have hres := auxPis (instUnivList (levelAt lvls) doms) 0 hdomCl hdsS hm hx0
    rw [instUnivListLen (levelAt lvls) doms, Nat.zero_add] at hres
    exact hres

private theorem mkMinorTypeAuxSort {env : IndEnv} {sig : Sig} {w : WallMask}
    (hsig : SigWf env sig) (henv : EnvWf env) (htwf : EnvTypesWf env sig)
    {tag ci : Nat} {ml : XingLevel} {lvls : List XingLevel}
    {entry : IndEntry} {spec : CtorSpec}
    (hentry : env tag = some entry) (hspec : getCtorSpec entry.ctors ci = some spec) :
    ∀ (fs : List FieldSpec) (acc : List (FieldSpec × UTm)) {Γ : List CtxEntry} {motive : UTm},
      allFieldsClosed fs = true → pairsFieldsClosed acc = true →
      (∀ f, f ∈ fs → f ∈ spec.fields) →
      (∀ p, p ∈ acc → p.1 ∈ spec.fields ∧ UHasType env sig w Γ p.2 (fieldTm tag lvls p.1)) →
      acc.reverse.map Prod.fst ++ fs = spec.fields →
      UHasType env sig w Γ motive (.pi (.ind tag lvls) (.sort ml)) →
      ∃ l, UHasType env sig w Γ (mkMinorTypeAux tag ci lvls motive acc fs) (.sort l)
  | [], acc, Γ, motive, _, hacc, _, haccTy, hspEq, hm => by
    have hargs : UArgsHaveType env sig w Γ tag lvls spec.fields (acc.reverse.map Prod.snd) := by
      rw [listAppendNil] at hspEq
      rw [← hspEq]
      have auxA : ∀ ps : List (FieldSpec × UTm),
          (∀ p, p ∈ ps → UHasType env sig w Γ p.2 (fieldTm tag lvls p.1)) →
          UArgsHaveType env sig w Γ tag lvls (ps.map Prod.fst) (ps.map Prod.snd) := by
        intro ps hps; induction ps with
        | nil => exact .nil
        | cons p ps ihp => exact .cons (hps p (List.Mem.head _)) (ihp (fun q hq => hps q (List.Mem.tail _ hq)))
      refine auxA acc.reverse (fun p hp => (haccTy p ?_).2)
      have auxR : ∀ qs : List (FieldSpec × UTm), ∀ q, q ∈ qs.reverse → q ∈ qs := by
        intro qs q hq; induction qs with
        | nil => cases hq
        | cons a as iha =>
          rw [listReverseConsClean] at hq
          have auxApp : ∀ xs ys : List (FieldSpec × UTm), q ∈ xs ++ ys → q ∈ xs ∨ q ∈ ys := by
            intro xs ys hm'; induction xs with
            | nil => exact .inr hm'
            | cons x xs ihx =>
              cases hm' with
              | head => exact .inl (List.Mem.head _)
              | tail _ ht =>
                cases ihx ht with
                | inl hl => exact .inl (List.Mem.tail _ hl)
                | inr hr => exact .inr hr
          cases auxApp as.reverse [a] hq with
          | inl hl => exact List.Mem.tail _ (iha hl)
          | inr hr => cases hr with | head => exact List.Mem.head _ | tail _ h0 => cases h0
      exact auxR acc p hp
    have hret : UHasType env sig w Γ (.app motive (.ctor tag ci lvls (acc.reverse.map Prod.snd))) (.sort ml) :=
      .app hm (.ctor tag ci lvls _ entry spec hentry hspec hargs)
    refine mkIhPisHasSort (ml := ml) hsig henv hentry acc.reverse
      (by rw [pairsFieldsClosedReverse]; exact hacc) ?_ hret
    intro p hp
    have hpMem : p ∈ acc := by
      have auxR : ∀ qs : List (FieldSpec × UTm), ∀ q, q ∈ qs.reverse → q ∈ qs := by
        intro qs q hq; induction qs with
        | nil => cases hq
        | cons a as iha =>
          rw [listReverseConsClean] at hq
          have auxApp : ∀ xs ys : List (FieldSpec × UTm), q ∈ xs ++ ys → q ∈ xs ∨ q ∈ ys := by
            intro xs ys hm'; induction xs with
            | nil => exact .inr hm'
            | cons x xs ihx =>
              cases hm' with
              | head => exact .inl (List.Mem.head _)
              | tail _ ht =>
                cases ihx ht with
                | inl hl => exact .inl (List.Mem.tail _ hl)
                | inr hr => exact .inr hr
          cases auxApp as.reverse [a] hq with
          | inl hl => exact List.Mem.tail _ (iha hl)
          | inr hr => cases hr with | head => exact List.Mem.head _ | tail _ h0 => cases h0
      exact auxR acc p hp
    have ⟨hfmem, hpx⟩ := haccTy p hpMem
    have hfcl : fieldSpecClosed p.1 = true := by
      have auxC : ∀ qs : List (FieldSpec × UTm), pairsFieldsClosed qs = true → p ∈ qs → fieldSpecClosed p.1 = true := by
        intro qs hqs hqm; induction qs with
        | nil => cases hqm
        | cons a as iha =>
          have ⟨ha, has⟩ := boolAndTrue hqs
          cases hqm with | head => exact ha | tail _ ht => exact iha has ht
      exact auxC acc hacc hpMem
    exact ihDomainHasSort hsig henv htwf hentry hspec hm hfmem hfcl hpx
  | f :: fs, acc, Γ, motive, hfs, hacc, hfsub, haccTy, hspEq, hm => by
    have ⟨hf, hrest⟩ := boolAndTrue hfs
    have hfmem : f ∈ spec.fields := hfsub f (List.Mem.head _)
    have ⟨lf, hlf⟩ := fieldTmSortOfEnv (w := w) hsig henv htwf hentry hspec Γ lvls hfmem
    have hm1 := uWeakening hsig henv Γ (.bind (fieldTm tag lvls f)) hm
    have hvar0 : UHasType env sig w (.bind (fieldTm tag lvls f) :: Γ) (.var 0) (fieldTm tag lvls f) :=
      .var (by change some (shift 1 0 (fieldTm tag lvls f)) = some _; rw [shiftFieldTmClosed 1 0 tag lvls f hf])
    have hacc1 : ∀ p, p ∈ ((f, .var 0) :: shiftPairs 1 0 acc) →
        p.1 ∈ spec.fields ∧ UHasType env sig w (.bind (fieldTm tag lvls f) :: Γ) p.2 (fieldTm tag lvls p.1) := by
      intro p hp
      cases hp with
      | head => exact ⟨hfmem, hvar0⟩
      | tail _ htl =>
        have auxMem : ∀ qs : List (FieldSpec × UTm), ∀ q, q ∈ shiftPairs 1 0 qs →
            ∃ y0, (q.1, y0) ∈ qs ∧ q.2 = shift 1 0 y0 := by
          intro qs q hq; induction qs with
          | nil => cases hq
          | cons a as iha =>
            cases hq with
            | head => exact ⟨a.2, List.Mem.head _, rfl⟩
            | tail _ ht =>
              have ⟨y0, hm0, heq0⟩ := iha ht; exact ⟨y0, List.Mem.tail _ hm0, heq0⟩
        have ⟨y0, hm0, hy0⟩ := auxMem acc p htl
        have ⟨hgmem, hy⟩ := haccTy (p.1, y0) hm0
        have hgcl : fieldSpecClosed p.1 = true := by
          have auxC : ∀ qs : List (FieldSpec × UTm), pairsFieldsClosed qs = true →
              (p.1, y0) ∈ qs → fieldSpecClosed p.1 = true := by
            intro qs hqs hqm; induction qs with
            | nil => cases hqm
            | cons a as iha =>
              have ⟨ha, has⟩ := boolAndTrue hqs
              cases hqm with | head => exact ha | tail _ ht => exact iha has ht
          exact auxC acc hacc hm0
        have hw := uWeakening hsig henv Γ (.bind (fieldTm tag lvls f)) hy
        rw [shiftFieldTmClosed 1 0 tag lvls p.1 hgcl, ← hy0] at hw
        exact ⟨hgmem, hw⟩
    have hspEq1 : ((f, .var 0) :: shiftPairs 1 0 acc).reverse.map Prod.fst ++ fs = spec.fields := by
      have hmapFst : ∀ ps : List (FieldSpec × UTm), (shiftPairs 1 0 ps).map Prod.fst = ps.map Prod.fst := by
        intro ps; induction ps with
        | nil => rfl
        | cons _ _ ih => exact congrArg (List.cons _) ih
      rw [listReverseConsClean, listMapAppend, listAppendAssoc, ← shiftPairsReverse, hmapFst]
      exact hspEq
    have ⟨lr, hlr⟩ := mkMinorTypeAuxSort hsig henv htwf hentry hspec fs
      ((f, .var 0) :: shiftPairs 1 0 acc) hrest
      (boolAndIntro hf (by rw [pairsFieldsClosedShift]; exact hacc))
      (fun g hg => hfsub g (List.Mem.tail _ hg)) hacc1 hspEq1 hm1
    exact ⟨.imax lf lr, .pi hlf hlr⟩

/-- The type a recursor asks of the branch for a constructor is a type. -/
theorem minorTypeSort {env : IndEnv} {sig : Sig} {w : WallMask}
    (hsig : SigWf env sig) (henv : EnvWf env) (htwf : EnvTypesWf env sig)
    {Γ : List CtxEntry} {tag ci : Nat} {ml : XingLevel} {lvls : List XingLevel}
    {entry : IndEntry} {spec : CtorSpec}
    (hentry : env tag = some entry) (hspec : getCtorSpec entry.ctors ci = some spec)
    {motive : UTm} (hm : UHasType env sig w Γ motive (.pi (.ind tag lvls) (.sort ml))) :
    ∃ l, UHasType env sig w Γ (minorType tag ci lvls motive spec.fields) (.sort l) :=
  mkMinorTypeAuxSort hsig henv htwf hentry hspec spec.fields []
    (henv tag entry hentry spec ⟨ci, hspec⟩).1 rfl (fun _ h => h) (fun _ h => nomatch h) rfl hm

private theorem uMinorsConvertMotive {env : IndEnv} {sig : Sig} {w : WallMask}
    (hsig : SigWf env sig) (henv : EnvWf env) {Γ : List CtxEntry} {tag : Nat} {lvls : List XingLevel}
    {m m' : UTm} (hm : UConv env sig Γ m m') :
    ∀ (ci : Nat) (cs : List CtorSpec) (ms : List UTm),
      UMinorsHaveType env sig w Γ tag lvls m ci cs ms →
      (∀ j sp, getCtorSpec cs j = some sp →
        ∃ l, UHasType env sig w Γ (minorType tag (ci + j) lvls m' sp.fields) (.sort l)) →
      UMinorsHaveType env sig w Γ tag lvls m' ci cs ms
  | _, [], [], .nil ci, _ => .nil ci
  | ci, c :: cs, m0 :: ms, .cons h0 hs, hty => by
    have ⟨l, hl⟩ := hty 0 c rfl
    rw [Nat.add_zero] at hl
    have hcv := uConvMkMinorTypeAuxMotive hsig.closedDef henv tag ci lvls c.fields [] hm
    exact .cons (.conv h0 hl hcv)
      (uMinorsConvertMotive hsig henv hm (ci + 1) cs ms hs (fun j sp hsp => by
        have ⟨lj, hlj⟩ := hty (j + 1) sp hsp
        rw [show ci + (j + 1) = (ci + 1) + j from (Nat.add_succ ci j).trans (Nat.succ_add ci j).symm] at hlj
        exact ⟨lj, hlj⟩))

mutual
  /-- **Unified Subject Reduction (`uXingSubjectReduction`):**
      Single-step `β + ζ + ι + δ_local + δ_const` reduction (with all 15 congruence rules)
      strictly preserves typing in ONE unified `UHasType` judgment with local `let`-transparent contexts! -/
  theorem uXingSubjectReduction {env : IndEnv} {sig : Sig} {w : WallMask}
      (hsig : SigWf env sig) (hdefs : SigDefsWf env sig) (henv : EnvWf env) (htwf : EnvTypesWf env sig) :
      ∀ {Γ : List CtxEntry} {t t' T : UTm},
        CtxWf env sig w Γ → UHasType env sig w Γ t T → UStep env sig Γ t t' →
        UHasType env sig w Γ t' T
    | Γ, .var k, _, T, hwf, ht, .deltaLocal _ _ val hk => by
      have ⟨A, hty, hcv⟩ := uVarInv ht
      have ⟨A2, hty2, hval⟩ := uLookupValHasType hsig henv hwf k val hk
      have hAeq : A2 = A := Option.some.inj (hty2.symm.trans hty)
      rw [hAeq] at hval
      have ⟨_, hT⟩ := uHasTypeValidType hsig henv hwf ht
      exact .conv hval hT hcv
    | Γ, .const id ls, _, T, hwf, ht, .deltaConst _ _ _ d hd hlen => by
      have ⟨ty, hty, _, hwb, hcv⟩ := uConstInv ht
      have hdTy := hdefs id d ty hd hty
      have hdInst := uInstUnivPreservesTyping (levelAt ls) hdTy
      have hdW := uWeakeningPrefix hsig henv Γ (uHasTypeWallMono hwb hdInst)
      change UHasType env sig w (Γ ++ []) (shift Γ.length 0 (instUnivTm (levelAt ls) d)) (shift Γ.length 0 (instUnivTm (levelAt ls) ty)) at hdW
      rw [listAppendNil,
          shiftClosedEq Γ.length 0 _ (isClosedAtMono (Nat.zero_le _) _ (instUnivClosed _ 0 d (hsig.closedDef id d hd))),
          shiftClosedEq Γ.length 0 _ (isClosedAtMono (Nat.zero_le _) _ (instUnivClosed _ 0 ty (hsig.closedTy id ty hty)))] at hdW
      have ⟨_, hT⟩ := uHasTypeValidType hsig henv hwf ht
      exact .conv hdW hT hcv
    | _, .app (.lam _ body) arg, _, _, hwf, ht, .beta _ _ _ _ => by
      have ⟨A, B, hf, ha, hcv⟩ := uAppInv ht
      have ⟨_, B', hdom, hb, hpi⟩ := uLamInv hf
      have ⟨hAeq, hBeq⟩ := uConvPiInj hsig.closedDef henv hpi
      have ha' := UHasType.conv ha hdom (.symm hAeq)
      have hsub := uSubstPreservesTyping hsig henv hb ha'
      have ⟨_, hT⟩ := uHasTypeValidType hsig henv hwf ht
      exact .conv hsub hT (.trans (uConvSubstTopBind hsig.closedDef henv (.refl arg) hBeq) hcv)
    | _, .letBind _ val body, _, _, hwf, ht, .zeta _ _ _ _ => by
      have ⟨_, _, _, hv, hb, hcv⟩ := uLetInv ht
      have hsub := uSubstPreservesTypingDefn hsig henv hb hv
      have ⟨_, hT⟩ := uHasTypeValidType hsig henv hwf ht
      exact .conv hsub hT hcv
    | Γ, .recTm tag ml lvls motive minors (.ctor _ ci clvls args), _, _, hwf, ht,
        .iota _ _ _ _ _ _ _ _ _ spec hspec _ _ => by
      have ⟨entry, hentry, hgate, hm, hmins, hmaj, hcvU⟩ := uRecInv ht
      have ⟨entry2, spec2, hentry2, hsp2, _, hcv⟩ := uCtorInv hmaj
      have heeq := Option.some.inj (hentry2.symm.trans hentry)
      rw [heeq] at hsp2
      unfold lookupCtorSpec at hspec; rw [hentry] at hspec
      have ⟨_, hlvlsEq⟩ := uConvIndInj hsig.closedDef henv hcv
      have hargsLvls : ∀ f, f ∈ spec.fields → ∃ lf, UHasType env sig w Γ (fieldTm tag lvls f) (.sort lf) :=
        fun f hf => fieldTmSortOfEnv hsig henv htwf hentry hspec Γ lvls hf
      have hres := uIotaSubjectReduction hsig henv htwf
        (by unfold lookupCtorSpec; rw [hentry]; exact hspec)
        (.recTm tag ml lvls motive minors (.ctor tag ci clvls args) entry hentry hgate hm hmins hmaj)
        hargsLvls
      have ⟨_, hT⟩ := uHasTypeValidType hsig henv hwf ht
      exact .conv hres hT
        (.trans (uConvApp (.refl motive) (.level (.ctor tag ci (levelListEqSymm hlvlsEq) (termListLevelEqRefl args)))) hcvU)
    | _, _, _, _, hwf, ht, .piDom hs => by
      have ⟨_, _, hA, hB, hcv⟩ := uPiInv ht
      have hA' := uXingSubjectReduction hsig hdefs henv htwf hwf hA hs
      have hB' := uCtxConvBind hsig henv hA (.step hs) hB
      have ⟨_, hT⟩ := uHasTypeValidType hsig henv hwf ht
      exact .conv (.pi hA' hB') hT hcv
    | _, _, _, _, hwf, ht, .piCod hs => by
      have ⟨_, _, hA, hB, hcv⟩ := uPiInv ht
      have hB' := uXingSubjectReduction hsig hdefs henv htwf (.bind hwf hA) hB hs
      have ⟨_, hT⟩ := uHasTypeValidType hsig henv hwf ht
      exact .conv (.pi hA hB') hT hcv
    | _, _, _, _, hwf, ht, .lamDom hs => by
      have ⟨_, B, hA, hb, hcv⟩ := uLamInv ht
      have hA' := uXingSubjectReduction hsig hdefs henv htwf hwf hA hs
      have hb' := uCtxConvBind hsig henv hA (.step hs) hb
      have ⟨_, hT⟩ := uHasTypeValidType hsig henv hwf ht
      exact .conv (.lam hA' hb') hT (.trans (uConvPi (.symm (.step hs)) (.refl B)) hcv)
    | _, _, _, _, hwf, ht, .lamBody hs => by
      have ⟨_, _, hA, hb, hcv⟩ := uLamInv ht
      have hb' := uXingSubjectReduction hsig hdefs henv htwf (.bind hwf hA) hb hs
      have ⟨_, hT⟩ := uHasTypeValidType hsig henv hwf ht
      exact .conv (.lam hA hb') hT hcv
    | _, _, _, _, hwf, ht, .appFun hs => by
      have ⟨_, _, hf, ha, hcv⟩ := uAppInv ht
      have hf' := uXingSubjectReduction hsig hdefs henv htwf hwf hf hs
      have ⟨_, hT⟩ := uHasTypeValidType hsig henv hwf ht
      exact .conv (.app hf' ha) hT hcv
    | _, _, _, _, hwf, ht, .appArg hs => by
      have ⟨A, B, hf, ha, hcv⟩ := uAppInv ht
      have ha' := uXingSubjectReduction hsig hdefs henv htwf hwf ha hs
      have ⟨_, hT⟩ := uHasTypeValidType hsig henv hwf ht
      exact .conv (.app hf ha') hT
        (.trans (uConvSubstTopBind (dom := A) hsig.closedDef henv (.symm (.step hs)) (.refl B)) hcv)
    | _, _, _, _, hwf, ht, .letTy hs => by
      have ⟨_, _, hA, hv, hb, hcv⟩ := uLetInv ht
      have hA' := uXingSubjectReduction hsig hdefs henv htwf hwf hA hs
      have hv' := UHasType.conv hv hA' (.step hs)
      have hb' := uCtxConvDefn hsig henv hA (.step hs) (.refl _) hb
      have ⟨_, hT⟩ := uHasTypeValidType hsig henv hwf ht
      exact .conv (.letBind hA' hv' hb') hT hcv
    | _, _, _, _, hwf, ht, .letVal hs => by
      have ⟨_, B, hA, hv, hb, hcv⟩ := uLetInv ht
      have hv' := uXingSubjectReduction hsig hdefs henv htwf hwf hv hs
      have hb' := uCtxConvDefn hsig henv hA (.refl _) (.step hs) hb
      have ⟨_, hT⟩ := uHasTypeValidType hsig henv hwf ht
      exact .conv (.letBind hA hv' hb') hT
        (.trans (uConvSubstTopBind (dom := .sort .zero) hsig.closedDef henv (.symm (.step hs)) (.refl B)) hcv)
    | _, _, _, _, hwf, ht, .letBody hs => by
      have ⟨_, _, hA, hv, hb, hcv⟩ := uLetInv ht
      have hb' := uXingSubjectReduction hsig hdefs henv htwf (.defn hwf hA hv (uHasTypeWallBound hv)) hb hs
      have ⟨_, hT⟩ := uHasTypeValidType hsig henv hwf ht
      exact .conv (.letBind hA hv hb') hT hcv
    | _, .fix _ _, _, _, hwf, ht, .fixTy (t' := t') hs => by
      have ⟨hyun, _, hA, hb, hcv⟩ := uFixInv ht
      have hA' := uXingSubjectReduction hsig hdefs henv htwf hwf hA hs
      have hb0 := uCtxConvBind hsig henv hA (.step hs) hb
      have hA'1 := uWeakening hsig henv _ (.bind t') hA'
      have hb' := UHasType.conv hb0 hA'1 (uConvShiftHead hsig.closedDef henv _ (.bind t') (.step hs))
      have ⟨_, hT⟩ := uHasTypeValidType hsig henv hwf ht
      exact .conv (.fix hyun hA' hb') hT (.trans (.symm (.step hs)) hcv)
    | _, _, _, _, hwf, ht, .fixBody hs => by
      have ⟨hyun, _, hA, hb, hcv⟩ := uFixInv ht
      have hb' := uXingSubjectReduction hsig hdefs henv htwf (.bind hwf hA) hb hs
      have ⟨_, hT⟩ := uHasTypeValidType hsig henv hwf ht
      exact .conv (.fix hyun hA hb') hT hcv
    | _, _, _, _, hwf, ht, .ctorArgs hs => by
      have ⟨entry, spec, hen, hsp, hargs, hcv⟩ := uCtorInv ht
      have hargs' := uXingSubjectReductionArgs hsig hdefs henv htwf hwf hargs hs
      have ⟨_, hT⟩ := uHasTypeValidType hsig henv hwf ht
      exact .conv (.ctor _ _ _ _ entry spec hen hsp hargs') hT hcv
    | _, _, _, _, hwf, ht, .recMotive hs => by
      have ⟨entry, hentry, hgate, hm, hmins, hmaj, hcvU⟩ := uRecInv ht
      have hm' := uXingSubjectReduction hsig hdefs henv htwf hwf hm hs
      have hmins' := uMinorsConvertMotive hsig henv (.step hs) 0 entry.ctors _ hmins (by
        intro j sp hsp
        rw [Nat.zero_add]
        exact minorTypeSort hsig henv htwf hentry hsp hm')
      have ⟨_, hT⟩ := uHasTypeValidType hsig henv hwf ht
      exact .conv (.recTm _ _ _ _ _ _ entry hentry hgate hm' hmins' hmaj)
        hT (.trans (uConvApp (.symm (.step hs)) (.refl _)) hcvU)
    | _, _, _, _, hwf, ht, .recMinors hs => by
      have ⟨entry, hentry, hgate, hm, hmins, hmaj, hcvU⟩ := uRecInv ht
      have hmins' := uXingSubjectReductionMinors hsig hdefs henv htwf hwf hmins hs
      have ⟨_, hT⟩ := uHasTypeValidType hsig henv hwf ht
      exact .conv (.recTm _ _ _ _ _ _ entry hentry hgate hm hmins' hmaj) hT hcvU
    | _, _, _, _, hwf, ht, .recMajor hs => by
      have ⟨entry, hentry, hgate, hm, hmins, hmaj, hcvU⟩ := uRecInv ht
      have hmaj' := uXingSubjectReduction hsig hdefs henv htwf hwf hmaj hs
      have ⟨_, hT⟩ := uHasTypeValidType hsig henv hwf ht
      exact .conv (.recTm _ _ _ _ _ _ entry hentry hgate hm hmins hmaj')
        hT (.trans (uConvApp (.refl _) (.symm (.step hs))) hcvU)

  theorem uXingSubjectReductionArgs {env : IndEnv} {sig : Sig} {w : WallMask}
      (hsig : SigWf env sig) (hdefs : SigDefsWf env sig) (henv : EnvWf env) (htwf : EnvTypesWf env sig) :
      ∀ {Γ : List CtxEntry} {tag : Nat} {lvls : List XingLevel} {fs : List FieldSpec} {as as' : List UTm},
        CtxWf env sig w Γ → UArgsHaveType env sig w Γ tag lvls fs as → UStepList env sig Γ as as' →
        UArgsHaveType env sig w Γ tag lvls fs as'
    | _, _, _, _, _, _, hwf, .cons ha has, .head hs =>
      .cons (uXingSubjectReduction hsig hdefs henv htwf hwf ha hs) has
    | _, _, _, _, _, _, hwf, .cons ha has, .tail hs =>
      .cons ha (uXingSubjectReductionArgs hsig hdefs henv htwf hwf has hs)

  theorem uXingSubjectReductionMinors {env : IndEnv} {sig : Sig} {w : WallMask}
      (hsig : SigWf env sig) (hdefs : SigDefsWf env sig) (henv : EnvWf env) (htwf : EnvTypesWf env sig) :
      ∀ {Γ : List CtxEntry} {tag : Nat} {lvls : List XingLevel} {motive : UTm}
        {ci : Nat} {cs : List CtorSpec} {ms ms' : List UTm},
        CtxWf env sig w Γ → UMinorsHaveType env sig w Γ tag lvls motive ci cs ms → UStepList env sig Γ ms ms' →
        UMinorsHaveType env sig w Γ tag lvls motive ci cs ms'
    | _, _, _, _, _, _, _, _, hwf, .cons hm hms, .head hs =>
      .cons (uXingSubjectReduction hsig hdefs henv htwf hwf hm hs) hms
    | _, _, _, _, _, _, _, _, hwf, .cons hm hms, .tail hs =>
      .cons hm (uXingSubjectReductionMinors hsig hdefs henv htwf hwf hms hs)
end

/-- `fix` unfolding (operational `UExecStep.fixUnfold`) preserves typing under `WallMask.yun`. -/
theorem uFixUnfoldPreservesTyping {env : IndEnv} {sig : Sig} {w : WallMask}
    (hsig : SigWf env sig) (henv : EnvWf env)
    {Γ : List CtxEntry} {ty body T : UTm}
    (hwf : CtxWf env sig w Γ)
    (ht : UHasType env sig w Γ (.fix ty body) T) :
    UHasType env sig w Γ (substAt 0 (.fix ty body) body) T := by
  have ⟨hyun, _, hty, hb, hcv⟩ := uFixInv ht
  have hfix : UHasType env sig w Γ (.fix ty body) ty := .fix hyun hty hb
  have hsub := uSubstPreservesTyping hsig henv hb hfix
  rw [substShiftCancel 0 (.fix ty body) ty] at hsub
  have ⟨_, hT⟩ := uHasTypeValidType hsig henv hwf ht
  exact .conv hsub hT hcv

theorem uXingExecSubjectReduction {env : IndEnv} {sig : Sig} {w : WallMask}
    (hsig : SigWf env sig) (hdefs : SigDefsWf env sig) (henv : EnvWf env) (htwf : EnvTypesWf env sig)
    {Γ : List CtxEntry} {t t' T : UTm}
    (hwf : CtxWf env sig w Γ) (ht : UHasType env sig w Γ t T) (hs : UExecStep env sig Γ t t') :
    UHasType env sig w Γ t' T := by
  cases hs with
  | pure hp => exact uXingSubjectReduction hsig hdefs henv htwf hwf ht hp
  | fixUnfold _ _ => exact uFixUnfoldPreservesTyping hsig henv hwf ht

/-! ## 11. Non-Vacuous Witnesses (`uLocalLetTransparencyWitness`, `uFixInLiWallRefused`, `propLargeElimGateRefused`) -/

/-- Empty inductive environment and empty signature for pure PTS witnesses. -/
def emptyIndEnv : IndEnv := fun _ => none

def emptySig : Sig where
  arity := fun _ => 0
  tyOf := fun _ => none
  defOf := fun _ => none
  wallOf := fun _ => WallMask.li

theorem emptyIndEnvWf : EnvWf emptyIndEnv := fun _ _ h => by cases h
theorem emptyIndEnvWallLi : EnvWallLi emptyIndEnv emptySig := fun _ _ h => by cases h
theorem emptyIndEnvTypesWf : EnvTypesWf emptyIndEnv emptySig := fun _ _ h => by cases h
theorem emptySigWf : SigWf emptyIndEnv emptySig where
  closedDef := fun _ _ h => by cases h
  wallBound := fun _ _ h => by cases h
  closedTy := fun _ _ h => by cases h
  tyValid := fun _ _ h => by cases h
  declOrdered := ⟨id, fun _ _ h => h.elim (fun h => nomatch h) (fun h => nomatch h)⟩
  noAxiomLi := fun _ _ h => nomatch h
  fieldsConstSafe := fun _ _ h => by cases h

/-- Concrete negative witness: `fix` is strictly REFUSED under pure `WallMask.li`
    (and under every wall mask with `yun = false`). -/
theorem uFixInLiWallRefused (env : IndEnv) (sig : Sig) (Γ : List CtxEntry) (A b T : UTm) :
    ¬ UHasType env sig WallMask.li Γ (.fix A b) T := by
  intro h
  have ⟨hyun, _⟩ := uFixInv h
  exact Bool.noConfusion hyun

/-- Positive counterpart: `fix` IS accepted under `WallMask.yunBit`! -/
theorem uFixInYunWallAccepted (env : IndEnv) (sig : Sig) :
    UHasType env sig WallMask.yunBit [] (.fix (.sort .zero) (.var 0)) (.sort .zero) :=
  .fix rfl (.sort .zero) (.var rfl)

/-- `canLargeElim` is `false` for a 2-constructor `Prop` inductive. The typing rule reads
    `IndEntry.largeElim`, which `EnvWf` constrains through `LargeElimOk`; it does not call this. -/
theorem propLargeElimGateRefused : canLargeElim .zero 2 false = false := rfl

/-- **Transparent local `let` witness (`uLocalLetTransparencyWitness`):**
    1. Positive: `let A : Sort 1 := Sort 0 in (λ f : A → A. f) (λ x : Sort 0. x)` is well-typed
       of type `Sort 0 → Sort 0` under `WallMask.li`, requiring transparent `δ_local` unfolding of
       `var 0` to `Sort 0` inside `UConv`.
    2. Negative (separation): under a syntactic-only `bind` context `[.bind (Sort 1)]`,
       `var 0` is NOT convertible to `Sort 0`, so the same application cannot typecheck without
       local `let` transparency! -/
def localLetWitnessBody : UTm :=
  .app
    (.lam (.pi (.var 0) (.var 1)) (.var 0))
    (.lam (.sort .zero) (.var 0))

def localLetWitnessTm : UTm :=
  .letBind (.sort (.succ .zero)) (.sort .zero) localLetWitnessBody

theorem uLocalLetTransparencyWitness :
    UHasType emptyIndEnv emptySig WallMask.li [] localLetWitnessTm (.pi (.sort .zero) (.sort .zero)) ∧
    ¬ UConv emptyIndEnv emptySig [.bind (.sort (.succ .zero))] (.var 0) (.sort .zero) := by
  constructor
  · have hA0 : UHasType emptyIndEnv emptySig WallMask.li
        [.defn (.sort (.succ .zero)) (.sort .zero)] (.var 0) (.sort (.succ .zero)) :=
      .var rfl
    have hAA : UHasType emptyIndEnv emptySig WallMask.li
        [.defn (.sort (.succ .zero)) (.sort .zero)] (.pi (.var 0) (.var 1))
        (.sort (.imax (.succ .zero) (.succ .zero))) :=
      .pi hA0 (.var rfl)
    have hfn : UHasType emptyIndEnv emptySig WallMask.li
        [.defn (.sort (.succ .zero)) (.sort .zero)]
        (.lam (.pi (.var 0) (.var 1)) (.var 0))
        (.pi (.pi (.var 0) (.var 1)) (.pi (.var 1) (.var 2))) :=
      .lam hAA (.var rfl)
    have harg : UHasType emptyIndEnv emptySig WallMask.li
        [.defn (.sort (.succ .zero)) (.sort .zero)]
        (.lam (.sort .zero) (.var 0))
        (.pi (.sort .zero) (.sort .zero)) :=
      .lam (.sort .zero) (.var rfl)
    have hconv0 : UConv emptyIndEnv emptySig
        [.defn (.sort (.succ .zero)) (.sort .zero)] (.var 0) (.sort .zero) :=
      .step (.deltaLocal _ 0 (.sort .zero) rfl)
    have hconv1 : UConv emptyIndEnv emptySig
        [.bind (.sort .zero), .defn (.sort (.succ .zero)) (.sort .zero)] (.var 1) (.sort .zero) :=
      .step (.deltaLocal _ 1 (.sort .zero) rfl)
    have hconvPi : UConv emptyIndEnv emptySig
        [.defn (.sort (.succ .zero)) (.sort .zero)]
        (.pi (.sort .zero) (.sort .zero))
        (.pi (.var 0) (.var 1)) :=
      .symm (uConvPi hconv0 (uConvBindIrrel hconv1))
    have harg' : UHasType emptyIndEnv emptySig WallMask.li
        [.defn (.sort (.succ .zero)) (.sort .zero)]
        (.lam (.sort .zero) (.var 0))
        (.pi (.var 0) (.var 1)) :=
      .conv harg hAA hconvPi
    have happ := UHasType.app hfn harg'
    have hlet := UHasType.letBind (.sort (.succ .zero)) (.sort .zero) happ
    -- substAt 0 (Sort 0) (pi (var 1) (var 2)) = pi (var 0) (var 1)? Wait: shift of Sort 0 is Sort 0!
    -- Under letBind, body has type substAt 0 (lam (Sort 0) (var 0)) (pi (var 1) (var 2)) = pi (var 0) (var 1).
    -- Then outer substAt 0 (Sort 0) (pi (var 0) (var 1)) = pi (Sort 0) (Sort 0)!
    exact hlet
  · intro hc
    have ⟨_, _, h1, h2, heq⟩ := uConvChurchRosser emptySigWf.closedDef emptyIndEnvWf hc
    have hvarInv : ∀ {u : UTm}, USteps emptyIndEnv emptySig [.bind (.sort (.succ .zero))] (.var 0) u →
        u = .var 0 := by
      intro u hu
      have aux : ∀ {a b : UTm}, USteps emptyIndEnv emptySig [.bind (.sort (.succ .zero))] a b →
          a = .var 0 → b = .var 0 := by
        intro a b hab; induction hab with
        | refl _ => intro ha; exact ha
        | step hs _ _ =>
          intro ha; rw [ha] at hs
          cases hs with
          | deltaLocal _ _ _ hk => cases hk
      exact aux hu rfl
    rw [hvarInv h1, uStepsSortInv h2] at heq
    cases heq

/-! ### Strict-Positivity Counterexample Regression Witnesses -/

/-- Exact `eF`/`eB`/`spec` environment from the non-positive `Empty`-inhabitation counterexample
    (`F = .ind 0 []`, `B = .ind 1 []`, `B.mk : (B → F) → B` as `.nonRec`). -/
def posCounterexampleSpec : CtorSpec :=
  ⟨[.nonRec (.pi (.ind 1 []) (.ind 0 [])) (.imax (.succ .zero) .zero)]⟩

def posCounterexampleEF : IndEntry := ⟨.zero, [], true⟩
def posCounterexampleEB : IndEntry := ⟨.succ .zero, [posCounterexampleSpec], true⟩

def posCounterexampleEnv : IndEnv
  | 0 => some posCounterexampleEF
  | 1 => some posCounterexampleEB
  | _ => none

/-- Direct negative occurrence of `tag = 1` in `.nonRec` is rejected by `EnvWf`. -/
theorem posCounterexampleRejected : ¬ EnvWf posCounterexampleEnv := by
  intro h
  have hpos := (h 1 posCounterexampleEB rfl posCounterexampleSpec ⟨0, rfl⟩).2.1
  exact Bool.noConfusion hpos

/-- Direct negative occurrence of `tag = 1` in `.posArrow` domain is rejected by `EnvWf`. -/
def posArrowCounterexampleSpec : CtorSpec :=
  ⟨[.posArrow [.pi (.ind 1 []) (.ind 0 [])] [.imax (.succ .zero) .zero]]⟩

def posArrowCounterexampleEB : IndEntry := ⟨.succ .zero, [posArrowCounterexampleSpec], true⟩

def posArrowCounterexampleEnv : IndEnv
  | 0 => some posCounterexampleEF
  | 1 => some posArrowCounterexampleEB
  | _ => none

theorem posCounterexamplePosArrowRejected : ¬ EnvWf posArrowCounterexampleEnv := by
  intro h
  have hpos := (h 1 posArrowCounterexampleEB rfl posArrowCounterexampleSpec ⟨0, rfl⟩).2.1
  exact Bool.noConfusion hpos

/-- Mutual inductive cycle (`tag = 0` mentions `tag = 1`, `tag = 1` mentions `tag = 0`)
    is rejected by `EnvWf` tag stratification. -/
def posMutualSpecA : CtorSpec :=
  ⟨[.nonRec (.pi (.ind 1 []) (.sort .zero)) (.imax (.succ .zero) .zero)]⟩

def posMutualSpecB : CtorSpec :=
  ⟨[.nonRec (.ind 0 []) (.succ .zero)]⟩

def posMutualEA : IndEntry := ⟨.succ .zero, [posMutualSpecA], true⟩
def posMutualEB : IndEntry := ⟨.succ .zero, [posMutualSpecB], true⟩

def posMutualEnv : IndEnv
  | 0 => some posMutualEA
  | 1 => some posMutualEB
  | _ => none

theorem posCounterexampleMutualRejected : ¬ EnvWf posMutualEnv := by
  intro h
  have hpos := (h 0 posMutualEA rfl posMutualSpecA ⟨0, rfl⟩).2.1
  exact Bool.noConfusion hpos

/-- Indirect bypass via transparent `sig.defOf 0 := B → F` referenced from `eB` via `.const 0 []`
    is rejected by `SigWf`. -/
def posDeltaSpec : CtorSpec :=
  ⟨[.nonRec (.const 0 []) (.succ .zero)]⟩

def posDeltaEB : IndEntry := ⟨.succ .zero, [posDeltaSpec], true⟩

def posDeltaEnv : IndEnv
  | 0 => some posCounterexampleEF
  | 1 => some posDeltaEB
  | _ => none

def posDeltaSig : Sig where
  arity := fun _ => 0
  tyOf := fun | 0 => some (.sort (.imax (.succ .zero) .zero)) | _ => none
  defOf := fun | 0 => some (.pi (.ind 1 []) (.ind 0 [])) | _ => none
  wallOf := fun _ => WallMask.li

theorem posCounterexampleDeltaRejected : ¬ SigWf posDeltaEnv posDeltaSig := by
  intro hsig
  have hsafe := (hsig.fieldsConstSafe 1 posDeltaEB rfl posDeltaSpec ⟨0, rfl⟩
    (.nonRec (.const 0 []) (.succ .zero)) (List.Mem.head _) 0 rfl).1
  have hbad := hsafe (.pi (.ind 1 []) (.ind 0 [])) rfl
  exact Bool.noConfusion hbad

/-- Self-referential transparent definition `def c0 := c0 → F` is rejected by `SigWf.declOrdered`. -/
def posCyclicSig : Sig where
  arity := fun _ => 0
  tyOf := fun | 0 => some (.sort .zero) | _ => none
  defOf := fun | 0 => some (.pi (.const 0 []) (.ind 0 [])) | _ => none
  wallOf := fun _ => WallMask.li

theorem sigDefCycleRejected : ¬ SigWf emptyIndEnv posCyclicSig := by
  intro hsig
  exact hsig.declOrdered.acyclic 0 (.base rfl rfl)

/-! ## 12. Computable Executable Reference Evaluator & Checker (`uEvalStep`, `uWhnfFuel`, `uConvFuel`, `uInferFuel`) -/

/-- One-step weak-head executable evaluator covering `β + ζ + ι + δ_local + δ_const`. -/
def uEvalStep (env : IndEnv) (sig : Sig) (Γ : List CtxEntry) : UTm → Option UTm
  | .var k => lookupVal Γ k
  | .const id ls =>
    match sig.defOf id with
    | some d =>
      match natEqBool ls.length (sig.arity id) with
      | true => some (instUnivTm (levelAt ls) d)
      | false => none
    | none => none
  | .app (.lam _ body) arg => some (substAt 0 arg body)
  | .app fn arg =>
    match uEvalStep env sig Γ fn with
    | some fn' => some (.app fn' arg)
    | none => none
  | .letBind _ val body => some (substAt 0 val body)
  | .recTm tag ml lvls m mins (.ctor tag' ci clvls args) =>
    match natEqBool tag tag' with
    | true =>
      match lookupCtorSpec env tag ci with
      | some spec =>
        match natEqBool args.length spec.fields.length && natBlt ci mins.length with
        | true => some (iotaRhs tag ci ml lvls m mins args spec.fields)
        | false => none
      | none => none
    | false =>
      match uEvalStep env sig Γ (.ctor tag' ci clvls args) with
      | some maj' => some (.recTm tag ml lvls m mins maj')
      | none => none
  | .recTm tag ml lvls m mins maj =>
    match uEvalStep env sig Γ maj with
    | some maj' => some (.recTm tag ml lvls m mins maj')
    | none => none
  | _ => none

/-- Soundness of single-step executable evaluation with respect to `UStep`. -/
theorem uEvalStepSound (env : IndEnv) (sig : Sig) (Γ : List CtxEntry) :
    ∀ {t t' : UTm}, uEvalStep env sig Γ t = some t' → UStep env sig Γ t t'
  | .var k, _, h => .deltaLocal Γ k _ h
  | .sort _, _, h => by cases h
  | .ind _ _, _, h => by cases h
  | .pi _ _, _, h => by cases h
  | .lam _ _, _, h => by cases h
  | .fix _ _, _, h => by cases h
  | .ctor _ _ _ _, _, h => by cases h
  | .const id ls, _, h => by
    unfold uEvalStep at h
    cases hd : sig.defOf id with
    | none => rw [hd] at h; cases h
    | some d =>
      rw [hd] at h
      cases hl : natEqBool ls.length (sig.arity id) with
      | false => rw [hl] at h; cases h
      | true =>
        rw [hl] at h
        have heq := Option.some.inj h; rw [← heq]
        exact .deltaConst Γ id ls d hd (natEqBoolTrue hl)
  | .app (.lam dom body) arg, _, h => by
    have heq := Option.some.inj h; rw [← heq]; exact .beta Γ dom body arg
  | .app (.var k) arg, _, h => by
    unfold uEvalStep at h
    cases hf : uEvalStep env sig Γ (.var k) with
    | none => rw [hf] at h; cases h
    | some f' =>
      rw [hf] at h; have heq := Option.some.inj h; rw [← heq]
      exact .appFun (uEvalStepSound env sig Γ hf)
  | .app (.sort _) _, _, h => by cases h
  | .app (.const id ls) arg, _, h => by
    unfold uEvalStep at h
    cases hf : uEvalStep env sig Γ (.const id ls) with
    | none => rw [hf] at h; cases h
    | some f' =>
      rw [hf] at h; have heq := Option.some.inj h; rw [← heq]
      exact .appFun (uEvalStepSound env sig Γ hf)
  | .app (.ind _ _) _, _, h => by cases h
  | .app (.pi _ _) _, _, h => by cases h
  | .app (.app f a) arg, _, h => by
    unfold uEvalStep at h
    cases hf : uEvalStep env sig Γ (.app f a) with
    | none => rw [hf] at h; cases h
    | some f' =>
      rw [hf] at h; have heq := Option.some.inj h; rw [← heq]
      exact .appFun (uEvalStepSound env sig Γ hf)
  | .app (.letBind t v b) arg, _, h => by
    unfold uEvalStep at h
    cases hf : uEvalStep env sig Γ (.letBind t v b) with
    | none => rw [hf] at h; cases h
    | some f' =>
      rw [hf] at h; have heq := Option.some.inj h; rw [← heq]
      exact .appFun (uEvalStepSound env sig Γ hf)
  | .app (.fix _ _) _, _, h => by cases h
  | .app (.ctor _ _ _ _) _, _, h => by cases h
  | .app (.recTm tag ml ls m mins maj) arg, _, h => by
    unfold uEvalStep at h
    cases hf : uEvalStep env sig Γ (.recTm tag ml ls m mins maj) with
    | none => rw [hf] at h; cases h
    | some f' =>
      rw [hf] at h; have heq := Option.some.inj h; rw [← heq]
      exact .appFun (uEvalStepSound env sig Γ hf)
  | .letBind ty val body, _, h => by
    have heq := Option.some.inj h; rw [← heq]; exact .zeta Γ ty val body
  | .recTm tag ml lvls m mins (.ctor tag' ci clvls args), _, h => by
    unfold uEvalStep at h
    cases ht : natEqBool tag tag' with
    | false =>
      rw [ht] at h
      cases hm : uEvalStep env sig Γ (.ctor tag' ci clvls args) with
      | none => rw [hm] at h; cases h
      | some mj' => rw [hm] at h; cases hm
    | true =>
      rw [ht] at h
      have hteq := natEqBoolTrue ht; subst hteq
      cases hsp : lookupCtorSpec env tag ci with
      | none => rw [hsp] at h; cases h
      | some spec =>
        rw [hsp] at h
        dsimp only at h
        cases hchk : natEqBool args.length spec.fields.length && natBlt ci mins.length with
        | false => rw [hchk] at h; cases h
        | true =>
          rw [hchk] at h
          have ⟨hlB, hcB⟩ := boolAndTrue hchk
          have heq := Option.some.inj h; rw [← heq]
          exact .iota Γ tag ci ml lvls clvls m mins args spec hsp (natEqBoolTrue hlB) (natBltTrueLt hcB)
  | .recTm tag ml lvls m mins (.var k), _, h => by
    unfold uEvalStep at h
    cases hm : uEvalStep env sig Γ (.var k) with
    | none => rw [hm] at h; cases h
    | some mj' =>
      rw [hm] at h; have heq := Option.some.inj h; rw [← heq]
      exact .recMajor (uEvalStepSound env sig Γ hm)
  | .recTm _ _ _ _ _ (.sort _), _, h => by cases h
  | .recTm tag ml lvls m mins (.const id ls), _, h => by
    unfold uEvalStep at h
    cases hm : uEvalStep env sig Γ (.const id ls) with
    | none => rw [hm] at h; cases h
    | some mj' =>
      rw [hm] at h; have heq := Option.some.inj h; rw [← heq]
      exact .recMajor (uEvalStepSound env sig Γ hm)
  | .recTm _ _ _ _ _ (.ind _ _), _, h => by cases h
  | .recTm _ _ _ _ _ (.pi _ _), _, h => by cases h
  | .recTm _ _ _ _ _ (.lam _ _), _, h => by cases h
  | .recTm tag ml lvls m mins (.app f a), _, h => by
    unfold uEvalStep at h
    cases hm : uEvalStep env sig Γ (.app f a) with
    | none => rw [hm] at h; cases h
    | some mj' =>
      rw [hm] at h; have heq := Option.some.inj h; rw [← heq]
      exact .recMajor (uEvalStepSound env sig Γ hm)
  | .recTm tag ml lvls m mins (.letBind t v b), _, h => by
    unfold uEvalStep at h
    cases hm : uEvalStep env sig Γ (.letBind t v b) with
    | none => rw [hm] at h; cases h
    | some mj' =>
      rw [hm] at h; have heq := Option.some.inj h; rw [← heq]
      exact .recMajor (uEvalStepSound env sig Γ hm)
  | .recTm _ _ _ _ _ (.fix _ _), _, h => by cases h
  | .recTm tag ml lvls m mins (.recTm t' ml' l' m' ms' mj'), _, h => by
    unfold uEvalStep at h
    cases hm : uEvalStep env sig Γ (.recTm t' ml' l' m' ms' mj') with
    | none => rw [hm] at h; cases h
    | some mj' =>
      rw [hm] at h; have heq := Option.some.inj h; rw [← heq]
      exact .recMajor (uEvalStepSound env sig Γ hm)

/-- Fuel-bounded weak-head normal form evaluator (computable, Rank-0, `#[]` axioms). -/
def uWhnfFuel (env : IndEnv) (sig : Sig) (Γ : List CtxEntry) : Nat → UTm → UTm
  | 0, t => t
  | fuel + 1, t =>
    match uEvalStep env sig Γ t with
    | none => t
    | some t' => uWhnfFuel env sig Γ fuel t'

/-- **Soundness of `uWhnfFuel`:** every fuel-bounded evaluation produces a `USteps` reduct. -/
theorem uWhnfFuelStepsSound (env : IndEnv) (sig : Sig) (Γ : List CtxEntry) :
    ∀ (fuel : Nat) (t : UTm), USteps env sig Γ t (uWhnfFuel env sig Γ fuel t)
  | 0, t => .refl t
  | fuel + 1, t => by
    unfold uWhnfFuel
    cases hs : uEvalStep env sig Γ t with
    | none => exact .refl t
    | some t' => exact .step (uEvalStepSound env sig Γ hs) (uWhnfFuelStepsSound env sig Γ fuel t')

/-- **Soundness of `uWhnfFuel`:** connects the executable evaluator directly back to `UConv`
    with strictly `#[]` axioms! -/
theorem uWhnfFuelSound (env : IndEnv) (sig : Sig) (Γ : List CtxEntry) (fuel : Nat) (t : UTm) :
    UConv env sig Γ t (uWhnfFuel env sig Γ fuel t) :=
  uConvOfSteps (uWhnfFuelStepsSound env sig Γ fuel t)

mutual
  /-- Fuel-bounded structural conversion checker modulo `uWhnfFuel`, `levelEqNormBool`,
      and transparent local `let` contexts. -/
  def uConvFuel (env : IndEnv) (sig : Sig) (Γ : List CtxEntry) : Nat → UTm → UTm → Bool
    | 0, _, _ => false
    | fuel + 1, a, b =>
      let wa := uWhnfFuel env sig Γ (fuel + 1) a
      let wb := uWhnfFuel env sig Γ (fuel + 1) b
      match wa, wb with
      | .var i, .var j => natEqBool i j
      | .sort l₁, .sort l₂ => levelEqNormBool l₁ l₂
      | .const i₁ l₁, .const i₂ l₂ => natEqBool i₁ i₂ && levelListEqNormBool l₁ l₂
      | .ind t₁ l₁, .ind t₂ l₂ => natEqBool t₁ t₂ && levelListEqNormBool l₁ l₂
      | .pi a₁ b₁, .pi a₂ b₂ =>
        uConvFuel env sig Γ fuel a₁ a₂ && uConvFuel env sig (.bind a₁ :: Γ) fuel b₁ b₂
      | .lam a₁ b₁, .lam a₂ b₂ =>
        uConvFuel env sig Γ fuel a₁ a₂ && uConvFuel env sig (.bind a₁ :: Γ) fuel b₁ b₂
      | .app f₁ a₁, .app f₂ a₂ =>
        uConvFuel env sig Γ fuel f₁ f₂ && uConvFuel env sig Γ fuel a₁ a₂
      | .letBind t₁ v₁ b₁, .letBind t₂ v₂ b₂ =>
        uConvFuel env sig Γ fuel t₁ t₂ &&
        uConvFuel env sig Γ fuel v₁ v₂ &&
        uConvFuel env sig (.defn t₁ v₁ :: Γ) fuel b₁ b₂
      | .fix t₁ b₁, .fix t₂ b₂ =>
        uConvFuel env sig Γ fuel t₁ t₂ && uConvFuel env sig (.bind t₁ :: Γ) fuel b₁ b₂
      | .ctor t₁ c₁ l₁ as₁, .ctor t₂ c₂ l₂ as₂ =>
        natEqBool t₁ t₂ && natEqBool c₁ c₂ &&
        levelListEqNormBool l₁ l₂ && uConvListFuel env sig Γ fuel as₁ as₂
      | .recTm t₁ ml₁ l₁ m₁ ms₁ mj₁, .recTm t₂ ml₂ l₂ m₂ ms₂ mj₂ =>
        natEqBool t₁ t₂ && levelEqNormBool ml₁ ml₂ && levelListEqNormBool l₁ l₂ &&
        uConvFuel env sig Γ fuel m₁ m₂ && uConvListFuel env sig Γ fuel ms₁ ms₂ &&
        uConvFuel env sig Γ fuel mj₁ mj₂
      | _, _ => false

  def uConvListFuel (env : IndEnv) (sig : Sig) (Γ : List CtxEntry) :
      Nat → List UTm → List UTm → Bool
    | 0, _, _ => false
    | _ + 1, [], [] => true
    | fuel + 1, x :: xs, y :: ys =>
      uConvFuel env sig Γ fuel x y && uConvListFuel env sig Γ fuel xs ys
    | _ + 1, _, _ => false
end

mutual
  /-- Fuel-bounded executable bidirectional type inference modelled on `daoli-wen-li/src/check.rs`
      (with `WallMask.yun` gating for `fix`, `sig.wallOf` checks for `const`, the entry's
      `largeElim` flag for `recTm`, transparent `CtxEntry.defn` for `let`, and `uConvFuel` for
      conversion). `XingInferSound` proves that a type it returns is one `UHasType` allows. -/
  def uInferFuel (env : IndEnv) (sig : Sig) (w : WallMask) (Γ : List CtxEntry) :
      Nat → UTm → Option UTm
    | 0, _ => none
    | fuel + 1, .var k => lookupTy Γ k
    | _ + 1, .sort l => some (.sort (.succ l))
    | _ + 1, .const id ls =>
      match sig.tyOf id with
      | some ty =>
        match natEqBool ls.length (sig.arity id) && wallLeBool (sig.wallOf id) w with
        | true => some (instUnivTm (levelAt ls) ty)
        | false => none
      | none => none
    | _ + 1, .ind tag lvls =>
      match env tag with
      | some entry => some (.sort (instLevel (levelAt lvls) entry.arityLvl))
      | none => none
    | fuel + 1, .pi A B =>
      match uSortOfFuel env sig w Γ fuel A with
      | some l₁ =>
        match uSortOfFuel env sig w (.bind A :: Γ) fuel B with
        | some l₂ => some (.sort (.imax l₁ l₂))
        | none => none
      | none => none
    | fuel + 1, .lam A body =>
      match uSortOfFuel env sig w Γ fuel A with
      | some _ =>
        match uInferFuel env sig w (.bind A :: Γ) fuel body with
        | some B => some (.pi A B)
        | none => none
      | none => none
    | fuel + 1, .app fn arg =>
      match uInferFuel env sig w Γ fuel fn with
      | some fty =>
        match uWhnfFuel env sig Γ (fuel + 1) fty with
        | .pi A B =>
          match uInferFuel env sig w Γ fuel arg with
          | some aty =>
            match uConvFuel env sig Γ fuel aty A with
            | true => some (substAt 0 arg B)
            | false => none
          | none => none
        | _ => none
      | none => none
    | fuel + 1, .letBind ty val body =>
      match uSortOfFuel env sig w Γ fuel ty with
      | some _ =>
        match uInferFuel env sig w Γ fuel val with
        | some vty =>
          match uConvFuel env sig Γ fuel vty ty with
          | true =>
            match uInferFuel env sig w (.defn ty val :: Γ) fuel body with
            | some B => some (substAt 0 val B)
            | none => none
          | false => none
        | none => none
      | none => none
    | fuel + 1, .fix ty body =>
      match w.yun with
      | false => none
      | true =>
        match uSortOfFuel env sig w Γ fuel ty with
        | some _ =>
          match uInferFuel env sig w (.bind ty :: Γ) fuel body with
          | some bty =>
            match uConvFuel env sig (.bind ty :: Γ) fuel bty (shift 1 0 ty) with
            | true => some ty
            | false => none
          | none => none
        | none => none
    | fuel + 1, .ctor tag ci lvls args =>
      match env tag with
      | some entry =>
        match getCtorSpec entry.ctors ci with
        | some spec =>
          match uCheckArgsFuel env sig w Γ fuel tag lvls spec.fields args with
          | true => some (.ind tag lvls)
          | false => none
        | none => none
      | none => none
    | fuel + 1, .recTm tag ml lvls motive minors major =>
      match env tag with
      | some entry =>
        match entry.largeElim || isZeroSyn ml with
        | false => none
        | true =>
          match uInferFuel env sig w Γ fuel motive with
          | some mty =>
            match uConvFuel env sig Γ fuel mty (.pi (.ind tag lvls) (.sort ml)) with
            | false => none
            | true =>
              match uCheckMinorsFuel env sig w Γ fuel tag lvls motive 0 entry.ctors minors with
              | false => none
              | true =>
                match uInferFuel env sig w Γ fuel major with
                | some mjty =>
                  match uConvFuel env sig Γ fuel mjty (.ind tag lvls) with
                  | true => some (.app motive major)
                  | false => none
                | none => none
          | none => none
      | none => none

  def uSortOfFuel (env : IndEnv) (sig : Sig) (w : WallMask) (Γ : List CtxEntry)
      (fuel : Nat) (t : UTm) : Option XingLevel :=
    match fuel with
    | 0 => none
    | f + 1 =>
      match uInferFuel env sig w Γ f t with
      | some ty =>
        match uWhnfFuel env sig Γ (f + 1) ty with
        | .sort l => some l
        | _ => none
      | none => none

  def uCheckArgsFuel (env : IndEnv) (sig : Sig) (w : WallMask) (Γ : List CtxEntry)
      (fuel tag : Nat) (lvls : List XingLevel) : List FieldSpec → List UTm → Bool
    | [], [] => true
    | f :: fs, a :: as =>
      match fuel with
      | 0 => false
      | fu + 1 =>
        match uInferFuel env sig w Γ fu a with
        | some aty =>
          uConvFuel env sig Γ fu aty (fieldTm tag lvls f) &&
          uCheckArgsFuel env sig w Γ fu tag lvls fs as
        | none => false
    | _, _ => false

  def uCheckMinorsFuel (env : IndEnv) (sig : Sig) (w : WallMask) (Γ : List CtxEntry)
      (fuel tag : Nat) (lvls : List XingLevel) (motive : UTm) (ci : Nat) :
      List CtorSpec → List UTm → Bool
    | [], [] => true
    | c :: cs, m :: ms =>
      match fuel with
      | 0 => false
      | fu + 1 =>
        match uInferFuel env sig w Γ fu m with
        | some mty =>
          uConvFuel env sig Γ fu mty (minorType tag ci lvls motive c.fields) &&
          uCheckMinorsFuel env sig w Γ fu tag lvls motive (ci + 1) cs ms
        | none => false
    | _, _ => false
end

end Dao.Core.WenSemantics.XingUnifiedMeta
