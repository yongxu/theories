set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Zero-Axiom Inductive Types, Strict Positivity, Dependent `Rec`, and Boundary Witnesses (`Dao.Core.WenSemantics.XingInductiveMeta`)

Strict Rank-0 `Init`-only (`#[]`, zero `sorry`, zero `propext`, zero `Classical.choice`,
zero `Quot.sound`, zero `.injEq` exemptions) formalization of the inductive fragment of
`daoli-wen-li/src/xing.rs` (`Ind { tag, num_params, arity, ctor_tys }`, `SelfInd`,
`ExtCtor`/`ItemCtor`, `ExtRec`/`ItemRec`) and `daoli-wen-li/src/inductive.rs`
(strict positivity, `large` elimination gate, ι-reduction, and universe instantiation):

1. **Universe Levels (`XingLevel`):**
   `zero`, `succ`, `max`, `imax`, `param`, semantic evaluation `evalLevel`,
   substitution `instLevel`, `levelLeq`, `levelIsAlwaysZero`, and preservation lemmas
   (`instLevelEval`, `instLevelComp`, `instLevelPreservesLeq`, `instLevelZeroPreserved`).
2. **Inductive Schema, Strict Positivity & Nominal Tag Separation:**
   - `IndTy` syntax with `selfInd`, `mentionsSelf`, `mkIndApps`, and `StrictPos`
     (accepting non-recursive, direct recursive, and positive arrow positions;
     rejecting any occurrence of `selfInd` in a binder domain or left of arrow).
   - `IndDecl` (`tag`, `numParams`, `arity`, `arityLvl`, `ctorTys`, `largeElim`,
     `instSelfInd`) and `canLargeElim`, a simplified form of the gate in `inductive.rs`.
   - `equalShapeDistinctTagSeparated` (plus concrete `boolPolarityTagSeparated`).
3. **Self-Contained Dependent Calculus with `Ind`, `SelfInd`, Constructors & `Rec`:**
   - De Bruijn terms `Tm` supporting `var`, `sort`, `ind`, `selfInd`, `pi`, `lam`,
     `app`, `letBind`, `ctor`, and dependent `recTm`.
   - Supports non-recursive inductives (`Bool`, `Pair`), direct recursive inductives
     (`Nat`, `List`), and positive-arrow recursive inductives (`Ord`).
   - Exact `shift`, `substAt`, `instUnivTm`, and commutation laws.
   - Single-step `Step` (β, ζ, ι, plus congruences), parallel reduction `ParStep` /
     `ParStepList`, Takahashi complete development `dev`, triangle property `parStepDev`,
     **`betaZetaIotaDiamond`**, `betaZetaIotaConfluent`, and conversion injectivity
     (`convSortInj`, `convPiInj`, `convIndInj`, `convCtorInj`).
4. **Dependent Typing, Large-Elim Gating, Subject Reduction & Universe Instantiation:**
   - `HasType` with dependent `Pi`/`Lam`/`App`/`Let`/`Conv`/`Ind`/`Ctor`/`Rec` rules
     and `largeElim` gating (`entry.largeElim = true ∨ levelIsAlwaysZero ml = true`).
   - `weakening`, `substPreservesTyping`, `contextConv`, `hasTypeValid`.
   - **`iotaSubjectReduction`** and **`betaZetaIotaSubjectReduction`**.
   - **`indInstUnivPreserves`** (universe level substitution preserves `StrictPos`,
     `IndDecl`, `largeElim` gating, constructor typing, and `HasType`).
5. **Two Sharp Boundary / Counterexample Witnesses (strictly `#[]`):**
   - **`nonPositiveInductiveRefutesConsistency`**: syntactic closed term of `Empty`
     in the unrestricted calculus admitting `(SelfInd → Empty) → SelfInd` AND
     semantic Curry/Mendler refutation of `False`, with the fact that
     `StrictPos` rejects this constructor type as its first conjunct.
   - **`propLargeElimBreaksProofIrrelevance`**: `propLargeElimGateRefused` shows the
     gate refuses `Type` elimination on a 2-constructor `Prop` inductive, while
     bypassing the gate distinguishes `left` and `right` via `disc : TwoProp → Bool`
     (both syntactically via `¬ Conv` and semantically refuting `∀ a b : P, a = b`).
   - **`posCounterexampleRejected`**, **`posCounterexamplePosArrowRejected`**,
     **`posCounterexampleMutualRejected`**: regression witnesses confirming the
     strengthened `EnvWf` rejects direct negative `.nonRec` / `.posArrow` domains
     and mutual `tag 0 ↔ tag 1` cycles.

## Honest Scope & Known Gaps

- **Consistency and normalization are not proved.** `EnvWf` asks for closed fields and tag
  stratification (`allFieldsIndsLt`: non-recursive fields and `posArrow` domains mention only
  inductive tags strictly below the declaring tag, and no raw `.selfInd`), which refuses negative and
  mutual occurrences (`posCounterexampleRejected`). Subject reduction uses only
  the closedness part, together with `EnvTypesWf` (field types are typed).
- **Strict positivity is not enough.** The field universe bound and the large elimination gate are
  stated separately as `EnvUnivWf`: `stdEnv` satisfies it, `unsafePropEnv` does not. For
  `XingUnifiedMeta`, `XingEnvBoundary` proves that without either one the empty type is inhabited.
- **Relation to Rust `daoli-wen-li`.** The conditions are modelled on `inductive.rs`, which computes
  levels and the elimination flag itself, where this model states them as hypotheses. No equivalence
  or refinement is proved. This module has `IndEnv` with no `Sig`/`defOf`, so unfolding of constants
  does not arise here; see `XingUnifiedMeta`.
- **Function η-equivalence:** Rust `daoli-wen-li` includes function η-equivalence in conversion,
  whereas this Lean model (`Step`/`ParStep`/`Conv`) does **not** include η-equivalence.
- **Inductive declarations are narrower than in Rust:** the `IndEntry` used by the typing rules has
  no parameters or indices, and field types are closed, so a field cannot depend on an earlier one.

All proofs are self-contained and compile independently of `XingDependentMeta.lean`.
-/

namespace Dao.Core.WenSemantics.XingInductiveMeta

/-! ## 0. Axiom-Free Natural / Boolean / List Helpers -/

/-- Structural boolean equality on `Nat` (avoids `propext` from `BEq`/`DecidableEq`). -/
def natBeq : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | m + 1, n + 1 => natBeq m n

/-- Structural boolean `≤` on `Nat`. -/
def natBle : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | m + 1, n + 1 => natBle m n

/-- Structural boolean `<` on `Nat`. -/
def natBlt (m n : Nat) : Bool := natBle (m + 1) n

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

private theorem natBeqRefl : ∀ n : Nat, natBeq n n = true
  | 0 => rfl
  | n + 1 => natBeqRefl n

private theorem natBeqTrueEq : ∀ {m n : Nat}, natBeq m n = true → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (natBeqTrueEq h)

private theorem natBeqOfEq {m n : Nat} (h : m = n) : natBeq m n = true := by
  rw [h]; exact natBeqRefl n

private theorem natBleTrueLe : ∀ {m n : Nat}, natBle m n = true → m ≤ n
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => Nat.succ_le_succ (natBleTrueLe h)

private theorem natLeOfSuccLeSucc : ∀ {m n : Nat}, Nat.succ m ≤ Nat.succ n → m ≤ n
  | _, _, h => Nat.le_of_succ_le_succ h

private theorem natLtOfSuccLtSucc : ∀ {m n : Nat}, Nat.succ m < Nat.succ n → m < n
  | _, _, h => Nat.le_of_succ_le_succ h

private theorem natBleOfLe : ∀ {m n : Nat}, m ≤ n → natBle m n = true
  | 0, _, _ => rfl
  | m + 1, 0, h => absurd h (Nat.not_succ_le_zero m)
  | m + 1, n + 1, h => natBleOfLe (m := m) (n := n) (natLeOfSuccLeSucc h)

private theorem natBleFalseLt : ∀ {m n : Nat}, natBle m n = false → n < m
  | 0, _, h => Bool.noConfusion h
  | _ + 1, 0, _ => Nat.succ_pos _
  | _ + 1, _ + 1, h => Nat.succ_lt_succ (natBleFalseLt h)

private theorem natBleOfLt : ∀ {m n : Nat}, n < m → natBle m n = false
  | 0, n, h => absurd h (Nat.not_lt_zero n)
  | _ + 1, 0, _ => rfl
  | m + 1, n + 1, h => natBleOfLt (m := m) (n := n) (natLtOfSuccLtSucc h)

private theorem natBltTrueLt {m n : Nat} (h : natBlt m n = true) : m < n :=
  natBleTrueLe h

private theorem natBltOfLt {m n : Nat} (h : m < n) : natBlt m n = true :=
  natBleOfLe h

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
  | 0, 0, h => absurd h (Nat.not_lt_zero 0)
  | 0, _ + 1, _ => rfl
  | k + 1, 0, h => absurd h (Nat.not_lt_zero (k + 1))
  | k + 1, j + 1, h => natCmpOfLt (k := k) (j := j) (natLtOfSuccLtSucc h)

private theorem natCmpOfEq {k j : Nat} (h : k = j) : natCmp k j = .eq := by
  rw [h]
  exact match j with
    | 0 => rfl
    | n + 1 => natCmpOfEq (k := n) (j := n) rfl

private theorem natCmpOfGt : ∀ {k j : Nat}, j < k → natCmp k j = .gt
  | 0, 0, h => absurd h (Nat.not_lt_zero 0)
  | 0, j + 1, h => absurd h (Nat.not_lt_zero (j + 1))
  | _ + 1, 0, _ => rfl
  | k + 1, j + 1, h => natCmpOfGt (k := k) (j := j) (natLtOfSuccLtSucc h)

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

private theorem listMapId {α : Type} (f : α → α) (hf : ∀ x, f x = x) :
    ∀ xs : List α, xs.map f = xs
  | [] => rfl
  | x :: xs => congr2 List.cons (hf x) (listMapId f hf xs)

private theorem listMapComp {α β γ : Type} (f : β → γ) (g : α → β) :
    ∀ xs : List α, (xs.map g).map f = xs.map (fun x => f (g x))
  | [] => rfl
  | _ :: xs => congrArg (List.cons _) (listMapComp f g xs)

private theorem listMapLen {α β : Type} (f : α → β) :
    ∀ xs : List α, (xs.map f).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (listMapLen f xs)

private theorem listMapAppend {α β : Type} (f : α → β) :
    ∀ xs ys : List α, (xs ++ ys).map f = xs.map f ++ ys.map f
  | [], _ => rfl
  | _ :: xs, ys => congrArg (List.cons _) (listMapAppend f xs ys)

private theorem listAppendNil {α : Type} : ∀ xs : List α, xs ++ [] = xs
  | [] => rfl
  | _ :: xs => congrArg (List.cons _) (listAppendNil xs)

private theorem listAppendAssoc {α : Type} : ∀ xs ys zs : List α, (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
  | [], _, _ => rfl
  | _ :: xs, ys, zs => congrArg (List.cons _) (listAppendAssoc xs ys zs)

private theorem listReverseAuxAppend {α : Type} :
    ∀ (xs ys zs : List α), List.reverseAux xs (ys ++ zs) = List.reverseAux xs ys ++ zs
  | [], _, _ => rfl
  | x :: xs, ys, zs => listReverseAuxAppend xs (x :: ys) zs

private theorem listReverseConsClean {α : Type} (x : α) (xs : List α) :
    (x :: xs).reverse = xs.reverse ++ [x] := by
  change List.reverseAux xs [x] = List.reverseAux xs [] ++ [x]
  exact listReverseAuxAppend xs [] [x]

private theorem listMapReverse {α β : Type} (f : α → β) :
    ∀ xs : List α, xs.reverse.map f = (xs.map f).reverse
  | [] => rfl
  | x :: xs => by
    rw [listReverseConsClean, listMapAppend, listMapReverse f xs]
    change (xs.map f).reverse ++ [f x] = (f x :: xs.map f).reverse
    rw [listReverseConsClean]

private theorem listReverseAppend {α : Type} :
    ∀ xs ys : List α, (xs ++ ys).reverse = ys.reverse ++ xs.reverse
  | [], ys => by
    show ys.reverse = ys.reverse ++ []
    exact (listAppendNil ys.reverse).symm
  | x :: xs, ys => by
    change (x :: (xs ++ ys)).reverse = ys.reverse ++ (x :: xs).reverse
    rw [listReverseConsClean, listReverseConsClean, listReverseAppend xs ys]
    exact listAppendAssoc ys.reverse xs.reverse [x]

private theorem natSubEqSucc {k j : Nat} (h : j < k) : k - 1 + 1 = k := by
  cases k with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ _ => rfl

private theorem natSubAddRight (a b : Nat) : a + b - b = a :=
  match b with
  | 0 => rfl
  | b + 1 => by
    change (a + b).succ - b.succ = a
    rw [Nat.succ_sub_succ]
    exact natSubAddRight a b

private theorem natSubAddAssoc {k j d : Nat} (h : j < k) : (k - 1) + d = (k + d) - 1 := by
  cases k with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ k' =>
    have hs : k' + 1 + d = (k' + d) + 1 := Nat.succ_add k' d
    rw [hs]
    rfl

private theorem natSubSuccLt {k j : Nat} (h : j < k) : k - 1 < k := by
  cases k with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ k' => exact Nat.lt_succ_self k'

private theorem natSubLtRight {k j : Nat} (h : j + 1 < k) : j < k - 1 := by
  cases k with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ _ => exact Nat.lt_of_succ_lt_succ h

private theorem listLenAppend {α : Type} : ∀ xs ys : List α, (xs ++ ys).length = xs.length + ys.length
  | [], ys => (Nat.zero_add ys.length).symm
  | _ :: xs, ys =>
    (congrArg Nat.succ (listLenAppend xs ys)).trans (Nat.succ_add xs.length ys.length).symm

/-! ## 1. Universe Levels & Instantiation (`XingLevel`) -/

/-- Universe level syntax matching `daoli-wen-li/src/level.rs`. -/
inductive XingLevel where
  | zero
  | succ (lvl : XingLevel)
  | max (a b : XingLevel)
  | imax (a b : XingLevel)
  | param (idx : Nat)

/-- Safe lookup into a list of universe levels, defaulting to `zero`. -/
def getLevelOrZero : List XingLevel → Nat → XingLevel
  | [], _ => .zero
  | l :: _, 0 => l
  | _ :: ls, n + 1 => getLevelOrZero ls n

/-- Substitute universe parameter arguments `args` into a `XingLevel`. -/
def instLevel (args : List XingLevel) : XingLevel → XingLevel
  | .zero => .zero
  | .succ l => .succ (instLevel args l)
  | .max a b => .max (instLevel args a) (instLevel args b)
  | .imax a b => .imax (instLevel args a) (instLevel args b)
  | .param idx => getLevelOrZero args idx

/-- Semantic `imax`: `0` when the second argument is `0`, else `max a b`. -/
def evalImax (a b : Nat) : Nat :=
  match b with
  | 0 => 0
  | _ + 1 => Nat.max a b

/-- Evaluate a `XingLevel` under a natural-number valuation `env`. -/
def evalLevel (env : Nat → Nat) : XingLevel → Nat
  | .zero => 0
  | .succ l => evalLevel env l + 1
  | .max a b => Nat.max (evalLevel env a) (evalLevel env b)
  | .imax a b => evalImax (evalLevel env a) (evalLevel env b)
  | .param idx => env idx

/-- Semantic universe inequality across all valuations. -/
def levelLeq (a b : XingLevel) : Prop :=
  ∀ env : Nat → Nat, evalLevel env a ≤ evalLevel env b

/-- A universe level is semantically always `0` (i.e., strictly `Prop`). -/
def levelIsAlwaysZero (l : XingLevel) : Prop :=
  ∀ env : Nat → Nat, evalLevel env l = 0

/-- A universe level that is `0` (`Prop`) under no valuation (`!level_can_be_zero` in `level.rs`). -/
def levelNeverZero (l : XingLevel) : Prop :=
  ∀ env : Nat → Nat, evalLevel env l = 0 → False

/-- Syntactic conservative check for levels guaranteed to be `0` (`Prop`). -/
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
  | .max a b, h, env => by
    have ⟨ha, hb⟩ := boolAndTrue h
    change Nat.max (evalLevel env a) (evalLevel env b) = 0
    rw [isZeroSynSound ha env, isZeroSynSound hb env]
    rfl
  | .imax a b, h, env => by
    show evalImax (evalLevel env a) (evalLevel env b) = 0
    have hb : evalLevel env b = 0 := isZeroSynSound (l := b) h env
    rw [hb]
    rfl

private theorem instLevelGetZero (args : List XingLevel) :
    ∀ (ls : List XingLevel) (n : Nat),
      instLevel args (getLevelOrZero ls n) = getLevelOrZero (ls.map (instLevel args)) n
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ls, n + 1 => instLevelGetZero args ls n

/-- Universe instantiation commutes with evaluation via valuation composition. -/
theorem instLevelEval (args : List XingLevel) (env : Nat → Nat) :
    ∀ l : XingLevel,
      evalLevel env (instLevel args l) =
      evalLevel (fun i => evalLevel env (getLevelOrZero args i)) l
  | .zero => rfl
  | .succ l => congrArg Nat.succ (instLevelEval args env l)
  | .max a b => congr2 Nat.max (instLevelEval args env a) (instLevelEval args env b)
  | .imax a b => congr2 evalImax (instLevelEval args env a) (instLevelEval args env b)
  | .param _ => rfl

/-- Composition law for sequential universe level instantiations. -/
theorem instLevelComp (outer inner : List XingLevel) :
    ∀ l : XingLevel,
      instLevel outer (instLevel inner l) =
      instLevel (inner.map (instLevel outer)) l
  | .zero => rfl
  | .succ l => congrArg XingLevel.succ (instLevelComp outer inner l)
  | .max a b => congr2 XingLevel.max (instLevelComp outer inner a) (instLevelComp outer inner b)
  | .imax a b => congr2 XingLevel.imax (instLevelComp outer inner a) (instLevelComp outer inner b)
  | .param idx => instLevelGetZero outer inner idx

/-- Universe instantiation preserves semantic level inequality. -/
theorem instLevelPreservesLeq (args : List XingLevel) {a b : XingLevel}
    (h : levelLeq a b) : levelLeq (instLevel args a) (instLevel args b) := by
  intro env
  rw [instLevelEval args env a, instLevelEval args env b]
  exact h (fun i => evalLevel env (getLevelOrZero args i))

/-- Universe instantiation preserves always-zero (`Prop`) levels. -/
theorem instLevelZeroPreserved (args : List XingLevel) {l : XingLevel}
    (h : levelIsAlwaysZero l) : levelIsAlwaysZero (instLevel args l) := by
  intro env
  rw [instLevelEval args env l]
  exact h (fun i => evalLevel env (getLevelOrZero args i))

/-! ## 2. Inductive Schema, Strict Positivity, and Nominal Tag Separation -/

/-- Type expressions appearing inside `Ind.ctor_tys` (including `SelfInd`). -/
inductive IndTy where
  | sort (lvl : XingLevel)
  | var (idx : Nat)
  | selfInd
  | base (id : Nat)
  | pi (dom : IndTy) (cod : IndTy)
  | app (fn : IndTy) (arg : IndTy)

/-- Build a left-associated application spine `mkIndApps f [a₁, ..., aₙ]`. -/
def mkIndApps : IndTy → List IndTy → IndTy
  | fn, [] => fn
  | fn, a :: as => mkIndApps (.app fn a) as

/-- Syntactic occurrence check for `SelfInd` (matching `inductive.rs::mentions_self`). -/
def mentionsSelf : IndTy → Bool
  | .sort _ => false
  | .var _ => false
  | .selfInd => true
  | .base _ => false
  | .pi dom cod => mentionsSelf dom || mentionsSelf cod
  | .app fn arg => mentionsSelf fn || mentionsSelf arg

/-- Check that no type expression in a list mentions `SelfInd`. -/
def allClean : List IndTy → Bool
  | [] => true
  | a :: as => (!mentionsSelf a) && allClean as

/-- Universe level substitution on `IndTy`. -/
def instUnivIndTy (args : List XingLevel) : IndTy → IndTy
  | .sort l => .sort (instLevel args l)
  | .var k => .var k
  | .selfInd => .selfInd
  | .base id => .base id
  | .pi d c => .pi (instUnivIndTy args d) (instUnivIndTy args c)
  | .app f a => .app (instUnivIndTy args f) (instUnivIndTy args a)

theorem instUnivIndTyMentionsSelf (args : List XingLevel) :
    ∀ t : IndTy, mentionsSelf (instUnivIndTy args t) = mentionsSelf t
  | .sort _ => rfl
  | .var _ => rfl
  | .selfInd => rfl
  | .base _ => rfl
  | .pi d c => congr2 Bool.or (instUnivIndTyMentionsSelf args d) (instUnivIndTyMentionsSelf args c)
  | .app f a => congr2 Bool.or (instUnivIndTyMentionsSelf args f) (instUnivIndTyMentionsSelf args a)

theorem instUnivMkIndApps (args : List XingLevel) (fn : IndTy) :
    ∀ xs : List IndTy,
      instUnivIndTy args (mkIndApps fn xs) =
      mkIndApps (instUnivIndTy args fn) (xs.map (instUnivIndTy args))
  | [] => rfl
  | x :: xs => instUnivMkIndApps args (.app fn x) xs

theorem instUnivAllClean (args : List XingLevel) :
    ∀ xs : List IndTy, allClean (xs.map (instUnivIndTy args)) = allClean xs
  | [] => rfl
  | x :: xs =>
    congr2 Bool.and
      (congrArg Bool.not (instUnivIndTyMentionsSelf args x))
      (instUnivAllClean args xs)

/-- Strict positivity predicate on recursive field types for an inductive with
    `nArgs = numParams + numIndices` arguments, modelled on
    `inductive.rs::positivity` but weaker: it does not require the parameter arguments of a
    self-reference to be the constructor's own parameter variables (Rust `literal_params`). -/
inductive StrictPos (nArgs : Nat) : IndTy → Prop where
  | nonRec (t : IndTy) (h : mentionsSelf t = false) : StrictPos nArgs t
  | selfApp (args : List IndTy) (hlen : args.length = nArgs) (hclean : allClean args = true) :
      StrictPos nArgs (mkIndApps .selfInd args)
  | posArrow (dom cod : IndTy) (hdom : mentionsSelf dom = false) (hcod : StrictPos nArgs cod) :
      StrictPos nArgs (.pi dom cod)

theorem strictPosSelfDirect : StrictPos 0 .selfInd :=
  StrictPos.selfApp [] rfl rfl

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

/-- `StrictPos` rejects any `.pi dom cod` whose domain mentions `SelfInd`. -/
theorem strictPosRejectsSelfInDom {nArgs : Nat} {dom cod : IndTy}
    (hdom : mentionsSelf dom = true) : ¬ StrictPos nArgs (.pi dom cod) := by
  intro hp
  have aux : ∀ t : IndTy, StrictPos nArgs t → t = .pi dom cod → False := by
    intro t ht
    cases ht with
    | nonRec u hclean =>
      intro heq; rw [heq] at hclean
      have ⟨hf, _⟩ := boolOrFalse hclean
      rw [hdom] at hf
      exact Bool.noConfusion hf
    | selfApp args _ _ =>
      intro heq
      exact mkIndAppsNotPi .selfInd args rfl dom cod heq
    | posArrow d c hd _ =>
      intro heq
      have hdeq : d = dom := congrArg (fun u => match u with | .pi x _ => x | _ => dom) heq
      rw [hdeq, hdom] at hd
      exact Bool.noConfusion hd
  exact aux (.pi dom cod) hp rfl

/-- Concrete rejection of the Curry/Mendler negative field `(SelfInd → False) → SelfInd`. -/
theorem strictPosRejectsNegArrow :
    ¬ StrictPos 0 (.pi (.pi .selfInd (.base 0)) .selfInd) :=
  strictPosRejectsSelfInDom rfl

/-- Universe level substitution preserves `StrictPos`. -/
theorem instUnivPreservesStrictPos (args : List XingLevel) {nArgs : Nat} {t : IndTy}
    (h : StrictPos nArgs t) : StrictPos nArgs (instUnivIndTy args t) := by
  induction h with
  | nonRec u hu =>
    apply StrictPos.nonRec
    rw [instUnivIndTyMentionsSelf args u]
    exact hu
  | selfApp xs hlen hclean =>
    rw [instUnivMkIndApps args .selfInd xs]
    apply StrictPos.selfApp (xs.map (instUnivIndTy args))
    · rw [listMapLen]; exact hlen
    · rw [instUnivAllClean]; exact hclean
  | posArrow dom cod hdom _ ih =>
    apply StrictPos.posArrow
    · rw [instUnivIndTyMentionsSelf args dom]; exact hdom
    · exact ih

/-- Inductive declaration matching `Xing::Ind { tag, num_params, arity, ctor_tys }`
    together with its `largeElim` flag from `inductive.rs`. -/
structure IndDecl where
  tag : Nat
  numParams : Nat
  arity : IndTy
  arityLvl : XingLevel
  ctorTys : List IndTy
  largeElim : Bool

/-- Simplified form of the large-elimination gate in `daoli-wen-li/src/inductive.rs`
    (`!canProp || ctorCount == 0 || (ctorCount == 1 && allPropFields)`). Rust's `canProp` means
    the arity level can be zero; here it is replaced by `isZeroSyn`. The two differ for levels
    that are zero only under some assignments (e.g. `param u`), where this may return `true` and
    Rust `false`. Not connected to `IndEntry.largeElim`. -/
def canLargeElim (arityLvl : XingLevel) (ctorCount : Nat) (singletonAllProp : Bool) : Bool :=
  match isZeroSyn arityLvl with
  | false => true
  | true =>
    match ctorCount with
    | 0 => true
    | 1 => singletonAllProp
    | _ + 2 => false

/-- Instantiate universe parameters inside an `IndDecl` while preserving its nominal `tag`,
    `numParams`, and `largeElim` flag. -/
def IndDecl.instSelfInd (d : IndDecl) (lvlArgs : List XingLevel) : IndDecl :=
  { tag := d.tag
    numParams := d.numParams
    arity := instUnivIndTy lvlArgs d.arity
    arityLvl := instLevel lvlArgs d.arityLvl
    ctorTys := d.ctorTys.map (instUnivIndTy lvlArgs)
    largeElim := d.largeElim }

/-- Two `IndDecl`s with identical parameter count, arity, and constructor shapes
    but distinct nominal `tag`s are provably distinct. -/
theorem equalShapeDistinctTagSeparated (d₁ d₂ : IndDecl)
    (_hParams : d₁.numParams = d₂.numParams)
    (_hArity : d₁.arity = d₂.arity)
    (_hCtors : d₁.ctorTys = d₂.ctorTys)
    (hTag : d₁.tag ≠ d₂.tag) : d₁ ≠ d₂ :=
  fun h => hTag (congrArg IndDecl.tag h)

/-- Concrete nominal separation witness matching `xing.rs`: `Bool` (tag 1) and
    `Polarity` (tag 2) have identical shape yet remain provably distinct. -/
def boolIndDecl : IndDecl :=
  { tag := 1
    numParams := 0
    arity := .sort (.succ .zero)
    arityLvl := .succ .zero
    ctorTys := [.selfInd, .selfInd]
    largeElim := true }

def polarityIndDecl : IndDecl :=
  { tag := 2
    numParams := 0
    arity := .sort (.succ .zero)
    arityLvl := .succ .zero
    ctorTys := [.selfInd, .selfInd]
    largeElim := true }

theorem boolPolarityTagSeparated : boolIndDecl ≠ polarityIndDecl :=
  equalShapeDistinctTagSeparated boolIndDecl polarityIndDecl rfl rfl rfl
    (fun h => Nat.noConfusion (congrArg (fun n => n - 1) h))

/-! ## 3. Self-Contained Dependent Calculus with `Ind`, `SelfInd`, Constructors & `Rec` -/

/-- Core de Bruijn term calculus supporting `sort`, `ind`, `selfInd`, `pi`, `lam`,
    `app`, `letBind`, `ctor`, and dependent eliminator `recTm`. -/
inductive Tm where
  | var (idx : Nat)
  | sort (lvl : XingLevel)
  | ind (tag : Nat) (lvls : List XingLevel)
  | selfInd
  | pi (dom : Tm) (cod : Tm)
  | lam (dom : Tm) (body : Tm)
  | app (fn : Tm) (arg : Tm)
  | letBind (ty : Tm) (val : Tm) (body : Tm)
  | ctor (tag : Nat) (ctorIdx : Nat) (lvls : List XingLevel) (args : List Tm)
  | recTm (tag : Nat) (motiveLvl : XingLevel) (lvls : List XingLevel)
          (motive : Tm) (minors : List Tm) (major : Tm)

/-- Explicit syntactic projections (zero `.injEq` / zero `propext`). -/
def Tm.getSortLvl : Tm → XingLevel → XingLevel
  | .sort l, _ => l
  | _, dflt => dflt

def Tm.getPiDom : Tm → Tm → Tm
  | .pi d _, _ => d
  | _, dflt => dflt

def Tm.getPiCod : Tm → Tm → Tm
  | .pi _ c, _ => c
  | _, dflt => dflt

def Tm.getIndTag : Tm → Nat → Nat
  | .ind tag _, _ => tag
  | _, dflt => dflt

def Tm.getIndLvls : Tm → List XingLevel → List XingLevel
  | .ind _ ls, _ => ls
  | _, dflt => dflt

def Tm.getCtorTag : Tm → Nat → Nat
  | .ctor tag _ _ _, _ => tag
  | _, dflt => dflt

def Tm.getCtorIdx : Tm → Nat → Nat
  | .ctor _ ci _ _, _ => ci
  | _, dflt => dflt

def Tm.getCtorLvls : Tm → List XingLevel → List XingLevel
  | .ctor _ _ ls _, _ => ls
  | _, dflt => dflt

def Tm.getCtorArgs : Tm → List Tm → List Tm
  | .ctor _ _ _ args, _ => args
  | _, dflt => dflt

theorem sortLvlInj {l₁ l₂ : XingLevel} (h : Tm.sort l₁ = Tm.sort l₂) : l₁ = l₂ :=
  congrArg (fun t => Tm.getSortLvl t l₁) h

theorem piDomInj {A₁ A₂ B₁ B₂ : Tm} (h : Tm.pi A₁ B₁ = Tm.pi A₂ B₂) : A₁ = A₂ :=
  congrArg (fun t => Tm.getPiDom t A₁) h

theorem piCodInj {A₁ A₂ B₁ B₂ : Tm} (h : Tm.pi A₁ B₁ = Tm.pi A₂ B₂) : B₁ = B₂ :=
  congrArg (fun t => Tm.getPiCod t B₁) h

theorem indTagInj {t₁ t₂ : Nat} {l₁ l₂ : List XingLevel} (h : Tm.ind t₁ l₁ = Tm.ind t₂ l₂) :
    t₁ = t₂ :=
  congrArg (fun t => Tm.getIndTag t t₁) h

theorem indLvlsInj {t₁ t₂ : Nat} {l₁ l₂ : List XingLevel} (h : Tm.ind t₁ l₁ = Tm.ind t₂ l₂) :
    l₁ = l₂ :=
  congrArg (fun t => Tm.getIndLvls t l₁) h

theorem ctorTagInj {t₁ t₂ c₁ c₂ : Nat} {l₁ l₂ : List XingLevel} {a₁ a₂ : List Tm}
    (h : Tm.ctor t₁ c₁ l₁ a₁ = Tm.ctor t₂ c₂ l₂ a₂) : t₁ = t₂ :=
  congrArg (fun t => Tm.getCtorTag t t₁) h

theorem ctorIdxInj {t₁ t₂ c₁ c₂ : Nat} {l₁ l₂ : List XingLevel} {a₁ a₂ : List Tm}
    (h : Tm.ctor t₁ c₁ l₁ a₁ = Tm.ctor t₂ c₂ l₂ a₂) : c₁ = c₂ :=
  congrArg (fun t => Tm.getCtorIdx t c₁) h

theorem ctorLvlsInj {t₁ t₂ c₁ c₂ : Nat} {l₁ l₂ : List XingLevel} {a₁ a₂ : List Tm}
    (h : Tm.ctor t₁ c₁ l₁ a₁ = Tm.ctor t₂ c₂ l₂ a₂) : l₁ = l₂ :=
  congrArg (fun t => Tm.getCtorLvls t l₁) h

theorem ctorArgsInj {t₁ t₂ c₁ c₂ : Nat} {l₁ l₂ : List XingLevel} {a₁ a₂ : List Tm}
    (h : Tm.ctor t₁ c₁ l₁ a₁ = Tm.ctor t₂ c₂ l₂ a₂) : a₁ = a₂ :=
  congrArg (fun t => Tm.getCtorArgs t a₁) h

/-- Left-associated application spine on `Tm`. -/
def mkApps : Tm → List Tm → Tm
  | fn, [] => fn
  | fn, a :: as => mkApps (.app fn a) as

/-- Right-nested lambda abstraction on `Tm`. -/
def mkLams : List Tm → Tm → Tm
  | [], body => body
  | d :: ds, body => .lam d (mkLams ds body)

/-- Right-nested Π-telescope on `Tm`. -/
def mkPis : List Tm → Tm → Tm
  | [], body => body
  | d :: ds, body => .pi d (mkPis ds body)

/-- Descending de Bruijn variable list `[var (n-1), ..., var 0]`. -/
def revVars : Nat → List Tm
  | 0 => []
  | n + 1 => .var n :: revVars n

/-- Safe positional access defaulting to `.sort .zero` (invariant under shift/subst/inst). -/
def getTmOrSort0 : List Tm → Nat → Tm
  | [], _ => .sort .zero
  | t :: _, 0 => t
  | _ :: ts, n + 1 => getTmOrSort0 ts n

mutual
  /-- Exact de Bruijn shift on `Tm` and `List Tm`. -/
  def shift (d c : Nat) : Tm → Tm
    | .var k =>
      match natBle c k with
      | true => .var (k + d)
      | false => .var k
    | .sort l => .sort l
    | .ind tag lvls => .ind tag lvls
    | .selfInd => .selfInd
    | .pi dom cod => .pi (shift d c dom) (shift d (c + 1) cod)
    | .lam dom body => .lam (shift d c dom) (shift d (c + 1) body)
    | .app fn arg => .app (shift d c fn) (shift d c arg)
    | .letBind ty val body => .letBind (shift d c ty) (shift d c val) (shift d (c + 1) body)
    | .ctor tag ci lvls args => .ctor tag ci lvls (shiftList d c args)
    | .recTm tag ml lvls m mins maj =>
        .recTm tag ml lvls (shift d c m) (shiftList d c mins) (shift d c maj)

  def shiftList (d c : Nat) : List Tm → List Tm
    | [] => []
    | t :: ts => shift d c t :: shiftList d c ts
end

mutual
  /-- Capture-avoiding single-variable substitution on `Tm` and `List Tm`. -/
  def substAt (j : Nat) (s : Tm) : Tm → Tm
    | .var k =>
      match natCmp k j with
      | .lt => .var k
      | .eq => s
      | .gt => .var (k - 1)
    | .sort l => .sort l
    | .ind tag lvls => .ind tag lvls
    | .selfInd => .selfInd
    | .pi dom cod => .pi (substAt j s dom) (substAt (j + 1) (shift 1 0 s) cod)
    | .lam dom body => .lam (substAt j s dom) (substAt (j + 1) (shift 1 0 s) body)
    | .app fn arg => .app (substAt j s fn) (substAt j s arg)
    | .letBind ty val body =>
        .letBind (substAt j s ty) (substAt j s val) (substAt (j + 1) (shift 1 0 s) body)
    | .ctor tag ci lvls args => .ctor tag ci lvls (substAtList j s args)
    | .recTm tag ml lvls m mins maj =>
        .recTm tag ml lvls (substAt j s m) (substAtList j s mins) (substAt j s maj)

  def substAtList (j : Nat) (s : Tm) : List Tm → List Tm
    | [] => []
    | t :: ts => substAt j s t :: substAtList j s ts
end

mutual
  /-- Universe level substitution on `Tm` and `List Tm`. -/
  def instUnivTm (uArgs : List XingLevel) : Tm → Tm
    | .var k => .var k
    | .sort l => .sort (instLevel uArgs l)
    | .ind tag lvls => .ind tag (lvls.map (instLevel uArgs))
    | .selfInd => .selfInd
    | .pi dom cod => .pi (instUnivTm uArgs dom) (instUnivTm uArgs cod)
    | .lam dom body => .lam (instUnivTm uArgs dom) (instUnivTm uArgs body)
    | .app fn arg => .app (instUnivTm uArgs fn) (instUnivTm uArgs arg)
    | .letBind ty val body =>
        .letBind (instUnivTm uArgs ty) (instUnivTm uArgs val) (instUnivTm uArgs body)
    | .ctor tag ci lvls args =>
        .ctor tag ci (lvls.map (instLevel uArgs)) (instUnivList uArgs args)
    | .recTm tag ml lvls m mins maj =>
        .recTm tag (instLevel uArgs ml) (lvls.map (instLevel uArgs))
          (instUnivTm uArgs m) (instUnivList uArgs mins) (instUnivTm uArgs maj)

  def instUnivList (uArgs : List XingLevel) : List Tm → List Tm
    | [] => []
    | t :: ts => instUnivTm uArgs t :: instUnivList uArgs ts
end

/-- Helper: syntactic length invariance. -/
theorem shiftListLen (d c : Nat) : ∀ xs : List Tm, (shiftList d c xs).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (shiftListLen d c xs)

theorem substAtListLen (j : Nat) (s : Tm) : ∀ xs : List Tm, (substAtList j s xs).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (substAtListLen j s xs)

theorem instUnivListLen (uArgs : List XingLevel) :
    ∀ xs : List Tm, (instUnivList uArgs xs).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (instUnivListLen uArgs xs)

theorem shiftGetTm (d c : Nat) :
    ∀ (xs : List Tm) (i : Nat),
      shift d c (getTmOrSort0 xs i) = getTmOrSort0 (shiftList d c xs) i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => shiftGetTm d c xs i

theorem substAtGetTm (j : Nat) (s : Tm) :
    ∀ (xs : List Tm) (i : Nat),
      substAt j s (getTmOrSort0 xs i) = getTmOrSort0 (substAtList j s xs) i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => substAtGetTm j s xs i

theorem instUnivGetTm (uArgs : List XingLevel) :
    ∀ (xs : List Tm) (i : Nat),
      instUnivTm uArgs (getTmOrSort0 xs i) = getTmOrSort0 (instUnivList uArgs xs) i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => instUnivGetTm uArgs xs i

mutual
  /-- Shift-by-zero identity. -/
  theorem shiftZero (c : Nat) : ∀ t : Tm, shift 0 c t = t
    | .var k => by
      show (match natBle c k with | true => Tm.var (k + 0) | false => Tm.var k) = Tm.var k
      cases natBle c k <;> rfl
    | .sort _ => rfl
    | .ind _ _ => rfl
    | .selfInd => rfl
    | .pi d cod => congr2 Tm.pi (shiftZero c d) (shiftZero (c + 1) cod)
    | .lam d b => congr2 Tm.lam (shiftZero c d) (shiftZero (c + 1) b)
    | .app f a => congr2 Tm.app (shiftZero c f) (shiftZero c a)
    | .letBind ty v b => congr3 Tm.letBind (shiftZero c ty) (shiftZero c v) (shiftZero (c + 1) b)
    | .ctor tag ci lvls args => congrArg (Tm.ctor tag ci lvls) (shiftZeroList c args)
    | .recTm tag ml lvls m mins maj =>
        congr3 (Tm.recTm tag ml lvls) (shiftZero c m) (shiftZeroList c mins) (shiftZero c maj)

  theorem shiftZeroList (c : Nat) : ∀ xs : List Tm, shiftList 0 c xs = xs
    | [] => rfl
    | x :: xs => congr2 List.cons (shiftZero c x) (shiftZeroList c xs)
end

mutual
  /-- Consecutive shifts at the same cutoff compose additively. -/
  theorem shiftAdd (d₁ d₂ c : Nat) : ∀ t : Tm, shift d₂ c (shift d₁ c t) = shift (d₁ + d₂) c t
    | .var k => by
      cases h : natBle c k
      · change shift d₂ c (match natBle c k with
            | true => Tm.var (k + d₁) | false => Tm.var k) =
          (match natBle c k with
            | true => Tm.var (k + (d₁ + d₂)) | false => Tm.var k)
        rw [h]
        change (match natBle c k with
          | true => Tm.var (k + d₂) | false => Tm.var k) = Tm.var k
        rw [h]
      · have hble' : natBle c (k + d₁) = true :=
          natBleOfLe (Nat.le_trans (natBleTrueLe h) (Nat.le_add_right k d₁))
        change shift d₂ c (match natBle c k with
            | true => Tm.var (k + d₁) | false => Tm.var k) =
          (match natBle c k with
            | true => Tm.var (k + (d₁ + d₂)) | false => Tm.var k)
        rw [h]
        change (match natBle c (k + d₁) with
          | true => Tm.var (k + d₁ + d₂) | false => Tm.var (k + d₁)) = Tm.var (k + (d₁ + d₂))
        rw [hble']
        exact congrArg Tm.var (Nat.add_assoc k d₁ d₂)
    | .sort _ => rfl
    | .ind _ _ => rfl
    | .selfInd => rfl
    | .pi d cod => congr2 Tm.pi (shiftAdd d₁ d₂ c d) (shiftAdd d₁ d₂ (c + 1) cod)
    | .lam d b => congr2 Tm.lam (shiftAdd d₁ d₂ c d) (shiftAdd d₁ d₂ (c + 1) b)
    | .app f a => congr2 Tm.app (shiftAdd d₁ d₂ c f) (shiftAdd d₁ d₂ c a)
    | .letBind ty v b =>
        congr3 Tm.letBind (shiftAdd d₁ d₂ c ty) (shiftAdd d₁ d₂ c v) (shiftAdd d₁ d₂ (c + 1) b)
    | .ctor tag ci lvls args => congrArg (Tm.ctor tag ci lvls) (shiftAddList d₁ d₂ c args)
    | .recTm tag ml lvls m mins maj =>
        congr3 (Tm.recTm tag ml lvls) (shiftAdd d₁ d₂ c m) (shiftAddList d₁ d₂ c mins) (shiftAdd d₁ d₂ c maj)

  theorem shiftAddList (d₁ d₂ c : Nat) :
      ∀ xs : List Tm, shiftList d₂ c (shiftList d₁ c xs) = shiftList (d₁ + d₂) c xs
    | [] => rfl
    | x :: xs => congr2 List.cons (shiftAdd d₁ d₂ c x) (shiftAddList d₁ d₂ c xs)
end

mutual
  /-- Commutation of shifts when `c₁ ≤ c₂`. -/
  theorem shiftShift (d₁ d₂ c₁ c₂ : Nat) (hle : c₁ ≤ c₂) :
      ∀ t : Tm, shift d₂ (c₂ + d₁) (shift d₁ c₁ t) = shift d₁ c₁ (shift d₂ c₂ t)
    | .var k => by
      cases h1 : natBle c₁ k
      · have hk1 : k < c₁ := natBleFalseLt h1
        have hk2 : k < c₂ := Nat.lt_of_lt_of_le hk1 hle
        have h2 : natBle c₂ k = false := natBleOfLt hk2
        have h3 : natBle (c₂ + d₁) k = false :=
          natBleOfLt (Nat.lt_of_lt_of_le hk2 (Nat.le_add_right c₂ d₁))
        change shift d₂ (c₂ + d₁) (match natBle c₁ k with
            | true => Tm.var (k + d₁) | false => Tm.var k) =
          shift d₁ c₁ (match natBle c₂ k with
            | true => Tm.var (k + d₂) | false => Tm.var k)
        rw [h1, h2]
        change (match natBle (c₂ + d₁) k with
            | true => Tm.var (k + d₂) | false => Tm.var k) =
          (match natBle c₁ k with
            | true => Tm.var (k + d₁) | false => Tm.var k)
        rw [h3, h1]
      · cases h2 : natBle c₂ k
        · have h3 : natBle (c₂ + d₁) (k + d₁) = false :=
            natBleOfLt (Nat.add_lt_add_right (natBleFalseLt h2) d₁)
          change shift d₂ (c₂ + d₁) (match natBle c₁ k with
              | true => Tm.var (k + d₁) | false => Tm.var k) =
            shift d₁ c₁ (match natBle c₂ k with
              | true => Tm.var (k + d₂) | false => Tm.var k)
          rw [h1, h2]
          change (match natBle (c₂ + d₁) (k + d₁) with
              | true => Tm.var (k + d₁ + d₂) | false => Tm.var (k + d₁)) =
            (match natBle c₁ k with
              | true => Tm.var (k + d₁) | false => Tm.var k)
          rw [h3, h1]
        · have hc2k : c₂ ≤ k := natBleTrueLe h2
          have h3 : natBle (c₂ + d₁) (k + d₁) = true :=
            natBleOfLe (Nat.add_le_add_right hc2k d₁)
          have h4 : natBle c₁ (k + d₂) = true :=
            natBleOfLe (Nat.le_trans hle (Nat.le_trans hc2k (Nat.le_add_right k d₂)))
          change shift d₂ (c₂ + d₁) (match natBle c₁ k with
              | true => Tm.var (k + d₁) | false => Tm.var k) =
            shift d₁ c₁ (match natBle c₂ k with
              | true => Tm.var (k + d₂) | false => Tm.var k)
          rw [h1, h2]
          change (match natBle (c₂ + d₁) (k + d₁) with
              | true => Tm.var (k + d₁ + d₂) | false => Tm.var (k + d₁)) =
            (match natBle c₁ (k + d₂) with
              | true => Tm.var (k + d₂ + d₁) | false => Tm.var (k + d₂))
          rw [h3, h4]
          exact congrArg Tm.var
            ((Nat.add_assoc k d₁ d₂).trans
              ((congrArg (Nat.add k) (Nat.add_comm d₁ d₂)).trans
                (Nat.add_assoc k d₂ d₁).symm))
    | .sort _ => rfl
    | .ind _ _ => rfl
    | .selfInd => rfl
    | .pi d cod => by
      have ih := shiftShift d₁ d₂ (c₁ + 1) (c₂ + 1) (Nat.succ_le_succ hle) cod
      rw [Nat.succ_add c₂ d₁] at ih
      exact congr2 Tm.pi (shiftShift d₁ d₂ c₁ c₂ hle d) ih
    | .lam d b => by
      have ih := shiftShift d₁ d₂ (c₁ + 1) (c₂ + 1) (Nat.succ_le_succ hle) b
      rw [Nat.succ_add c₂ d₁] at ih
      exact congr2 Tm.lam (shiftShift d₁ d₂ c₁ c₂ hle d) ih
    | .app f a => congr2 Tm.app (shiftShift d₁ d₂ c₁ c₂ hle f) (shiftShift d₁ d₂ c₁ c₂ hle a)
    | .letBind ty v b => by
      have ih := shiftShift d₁ d₂ (c₁ + 1) (c₂ + 1) (Nat.succ_le_succ hle) b
      rw [Nat.succ_add c₂ d₁] at ih
      exact congr3 Tm.letBind (shiftShift d₁ d₂ c₁ c₂ hle ty) (shiftShift d₁ d₂ c₁ c₂ hle v) ih
    | .ctor tag ci lvls args => congrArg (Tm.ctor tag ci lvls) (shiftShiftList d₁ d₂ c₁ c₂ hle args)
    | .recTm tag ml lvls m mins maj =>
        congr3 (Tm.recTm tag ml lvls) (shiftShift d₁ d₂ c₁ c₂ hle m)
          (shiftShiftList d₁ d₂ c₁ c₂ hle mins) (shiftShift d₁ d₂ c₁ c₂ hle maj)

  theorem shiftShiftList (d₁ d₂ c₁ c₂ : Nat) (hle : c₁ ≤ c₂) :
      ∀ xs : List Tm, shiftList d₂ (c₂ + d₁) (shiftList d₁ c₁ xs) = shiftList d₁ c₁ (shiftList d₂ c₂ xs)
    | [] => rfl
    | x :: xs => congr2 List.cons (shiftShift d₁ d₂ c₁ c₂ hle x) (shiftShiftList d₁ d₂ c₁ c₂ hle xs)
end

/-- Convenience specialization: `shift 1 0 (shift k 0 t) = shift (k + 1) 0 t`. -/
theorem shift1ZeroShift (k : Nat) (t : Tm) :
    shift 1 0 (shift k 0 t) = shift (k + 1) 0 t :=
  shiftAdd k 1 0 t

theorem shiftList1ZeroShift (k : Nat) (xs : List Tm) :
    shiftList 1 0 (shiftList k 0 xs) = shiftList (k + 1) 0 xs :=
  shiftAddList k 1 0 xs

mutual
  /-- Cancellation law: substituting into a freshly weakened term recovers it identically. -/
  theorem substShiftCancel (j : Nat) (s : Tm) :
      ∀ t : Tm, substAt j s (shift 1 j t) = t
    | .var k => by
      cases h : natBle j k
      · have hlt : k < j := natBleFalseLt h
        change substAt j s (match natBle j k with
            | true => Tm.var (k + 1) | false => Tm.var k) = Tm.var k
        rw [h]
        change (match natCmp k j with
            | .lt => Tm.var k | .eq => s | .gt => Tm.var (k - 1)) = Tm.var k
        rw [natCmpOfLt hlt]
      · have hle : j ≤ k := natBleTrueLe h
        have hgt : j < k + 1 := Nat.lt_succ_of_le hle
        change substAt j s (match natBle j k with
            | true => Tm.var (k + 1) | false => Tm.var k) = Tm.var k
        rw [h]
        change (match natCmp (k + 1) j with
            | .lt => Tm.var (k + 1) | .eq => s | .gt => Tm.var ((k + 1) - 1)) = Tm.var k
        rw [natCmpOfGt hgt]
        rfl
    | .sort _ => rfl
    | .ind _ _ => rfl
    | .selfInd => rfl
    | .pi d cod => congr2 Tm.pi (substShiftCancel j s d) (substShiftCancel (j + 1) (shift 1 0 s) cod)
    | .lam d b => congr2 Tm.lam (substShiftCancel j s d) (substShiftCancel (j + 1) (shift 1 0 s) b)
    | .app f a => congr2 Tm.app (substShiftCancel j s f) (substShiftCancel j s a)
    | .letBind ty v b =>
        congr3 Tm.letBind (substShiftCancel j s ty) (substShiftCancel j s v)
          (substShiftCancel (j + 1) (shift 1 0 s) b)
    | .ctor tag ci lvls args => congrArg (Tm.ctor tag ci lvls) (substShiftCancelList j s args)
    | .recTm tag ml lvls m mins maj =>
        congr3 (Tm.recTm tag ml lvls) (substShiftCancel j s m)
          (substShiftCancelList j s mins) (substShiftCancel j s maj)

  theorem substShiftCancelList (j : Nat) (s : Tm) :
      ∀ xs : List Tm, substAtList j s (shiftList 1 j xs) = xs
    | [] => rfl
    | x :: xs => congr2 List.cons (substShiftCancel j s x) (substShiftCancelList j s xs)
end

mutual
  /-- Substitution commutes with outer shift (`c ≤ j`). -/
  theorem shiftSubstLe (d c j : Nat) (hle : c ≤ j) (s : Tm) :
      ∀ t : Tm, shift d c (substAt j s t) = substAt (j + d) (shift d c s) (shift d c t)
    | .var k => by
      cases hcmp : natCmp k j
      · have hk_lt_j : k < j := natCmpLtSpec hcmp
        cases hble : natBle c k
        · change shift d c (match natCmp k j with
              | .lt => Tm.var k | .eq => s | .gt => Tm.var (k - 1)) =
            substAt (j + d) (shift d c s) (match natBle c k with
              | true => Tm.var (k + d) | false => Tm.var k)
          rw [hcmp, hble]
          change (match natBle c k with
              | true => Tm.var (k + d) | false => Tm.var k) =
            (match natCmp k (j + d) with
              | .lt => Tm.var k | .eq => shift d c s | .gt => Tm.var (k - 1))
          rw [hble, natCmpOfLt (Nat.lt_of_lt_of_le hk_lt_j (Nat.le_add_right j d))]
        · change shift d c (match natCmp k j with
              | .lt => Tm.var k | .eq => s | .gt => Tm.var (k - 1)) =
            substAt (j + d) (shift d c s) (match natBle c k with
              | true => Tm.var (k + d) | false => Tm.var k)
          rw [hcmp, hble]
          change (match natBle c k with
              | true => Tm.var (k + d) | false => Tm.var k) =
            (match natCmp (k + d) (j + d) with
              | .lt => Tm.var (k + d) | .eq => shift d c s | .gt => Tm.var (k + d - 1))
          rw [hble, natCmpOfLt (Nat.add_lt_add_right hk_lt_j d)]
      · have hk_eq_j : k = j := natCmpEqSpec hcmp
        rw [hk_eq_j]
        have hble : natBle c j = true := natBleOfLe hle
        change shift d c (match natCmp j j with
            | .lt => Tm.var j | .eq => s | .gt => Tm.var (j - 1)) =
          substAt (j + d) (shift d c s) (match natBle c j with
            | true => Tm.var (j + d) | false => Tm.var j)
        rw [natCmpOfEq rfl, hble]
        change shift d c s =
          (match natCmp (j + d) (j + d) with
            | .lt => Tm.var (j + d) | .eq => shift d c s | .gt => Tm.var (j + d - 1))
        rw [natCmpOfEq rfl]
      · have hj_lt_k : j < k := natCmpGtSpec hcmp
        have hc_le_k1 : c ≤ k - 1 := by
          cases k with
          | zero => exact absurd hj_lt_k (Nat.not_lt_zero _)
          | succ k' => exact Nat.le_trans hle (Nat.le_of_succ_le_succ hj_lt_k)
        have hc_le_k : c ≤ k := Nat.le_trans hle (Nat.le_of_lt hj_lt_k)
        change shift d c (match natCmp k j with
            | .lt => Tm.var k | .eq => s | .gt => Tm.var (k - 1)) =
          substAt (j + d) (shift d c s) (match natBle c k with
            | true => Tm.var (k + d) | false => Tm.var k)
        rw [hcmp, natBleOfLe hc_le_k]
        change (match natBle c (k - 1) with
            | true => Tm.var ((k - 1) + d) | false => Tm.var (k - 1)) =
          (match natCmp (k + d) (j + d) with
            | .lt => Tm.var (k + d) | .eq => shift d c s | .gt => Tm.var ((k + d) - 1))
        rw [natBleOfLe hc_le_k1, natCmpOfGt (Nat.add_lt_add_right hj_lt_k d)]
        exact congrArg Tm.var (natSubAddAssoc hj_lt_k)
    | .sort _ => rfl
    | .ind _ _ => rfl
    | .selfInd => rfl
    | .pi d' cod => by
      have ih := shiftSubstLe d (c + 1) (j + 1) (Nat.succ_le_succ hle) (shift 1 0 s) cod
      have hcomm : shift d (c + 1) (shift 1 0 s) = shift 1 0 (shift d c s) :=
        shiftShift 1 d 0 c (Nat.zero_le c) s
      rw [hcomm, Nat.succ_add j d] at ih
      exact congr2 Tm.pi (shiftSubstLe d c j hle s d') ih
    | .lam d' b => by
      have ih := shiftSubstLe d (c + 1) (j + 1) (Nat.succ_le_succ hle) (shift 1 0 s) b
      have hcomm : shift d (c + 1) (shift 1 0 s) = shift 1 0 (shift d c s) :=
        shiftShift 1 d 0 c (Nat.zero_le c) s
      rw [hcomm, Nat.succ_add j d] at ih
      exact congr2 Tm.lam (shiftSubstLe d c j hle s d') ih
    | .app f a => congr2 Tm.app (shiftSubstLe d c j hle s f) (shiftSubstLe d c j hle s a)
    | .letBind ty v b => by
      have ih := shiftSubstLe d (c + 1) (j + 1) (Nat.succ_le_succ hle) (shift 1 0 s) b
      have hcomm : shift d (c + 1) (shift 1 0 s) = shift 1 0 (shift d c s) :=
        shiftShift 1 d 0 c (Nat.zero_le c) s
      rw [hcomm, Nat.succ_add j d] at ih
      exact congr3 Tm.letBind (shiftSubstLe d c j hle s ty) (shiftSubstLe d c j hle s v) ih
    | .ctor tag ci lvls args => congrArg (Tm.ctor tag ci lvls) (shiftSubstLeList d c j hle s args)
    | .recTm tag ml lvls m mins maj =>
        congr3 (Tm.recTm tag ml lvls) (shiftSubstLe d c j hle s m)
          (shiftSubstLeList d c j hle s mins) (shiftSubstLe d c j hle s maj)

  theorem shiftSubstLeList (d c j : Nat) (hle : c ≤ j) (s : Tm) :
      ∀ xs : List Tm, shiftList d c (substAtList j s xs) = substAtList (j + d) (shift d c s) (shiftList d c xs)
    | [] => rfl
    | x :: xs => congr2 List.cons (shiftSubstLe d c j hle s x) (shiftSubstLeList d c j hle s xs)
end

mutual
  /-- Substitution commutes with inner shift (`j ≤ c`). -/
  theorem shiftSubstGe (d j c : Nat) (hle : j ≤ c) (s : Tm) :
      ∀ t : Tm, shift d c (substAt j s t) = substAt j (shift d c s) (shift d (c + 1) t)
    | .var k => by
      cases hcmp : natCmp k j
      · have hk_lt_j : k < j := natCmpLtSpec hcmp
        have hk_lt_c1 : k < c + 1 := Nat.lt_of_lt_of_le hk_lt_j (Nat.le_trans hle (Nat.le_succ c))
        have hk_lt_c : k < c := Nat.lt_of_lt_of_le hk_lt_j hle
        change shift d c (match natCmp k j with
            | .lt => Tm.var k | .eq => s | .gt => Tm.var (k - 1)) =
          substAt j (shift d c s) (match natBle (c + 1) k with
            | true => Tm.var (k + d) | false => Tm.var k)
        rw [hcmp, natBleOfLt hk_lt_c1]
        change (match natBle c k with
            | true => Tm.var (k + d) | false => Tm.var k) =
          (match natCmp k j with
            | .lt => Tm.var k | .eq => shift d c s | .gt => Tm.var (k - 1))
        rw [natBleOfLt hk_lt_c, hcmp]
      · have hk_eq_j : k = j := natCmpEqSpec hcmp
        rw [hk_eq_j]
        have hlt : j < c + 1 := Nat.lt_succ_of_le hle
        change shift d c (match natCmp j j with
            | .lt => Tm.var j | .eq => s | .gt => Tm.var (j - 1)) =
          substAt j (shift d c s) (match natBle (c + 1) j with
            | true => Tm.var (j + d) | false => Tm.var j)
        rw [natCmpOfEq rfl, natBleOfLt hlt]
        change shift d c s =
          (match natCmp j j with
            | .lt => Tm.var j | .eq => shift d c s | .gt => Tm.var (j - 1))
        rw [natCmpOfEq rfl]
      · have hj_lt_k : j < k := natCmpGtSpec hcmp
        cases hble : natBle (c + 1) k
        · have hk_lt_c1 : k < c + 1 := natBleFalseLt hble
          have hk1_lt_c : k - 1 < c := by
            cases k with
            | zero => exact absurd hj_lt_k (Nat.not_lt_zero _)
            | succ k' => exact Nat.lt_of_succ_lt_succ hk_lt_c1
          change shift d c (match natCmp k j with
              | .lt => Tm.var k | .eq => s | .gt => Tm.var (k - 1)) =
            substAt j (shift d c s) (match natBle (c + 1) k with
              | true => Tm.var (k + d) | false => Tm.var k)
          rw [hcmp, hble]
          change (match natBle c (k - 1) with
              | true => Tm.var ((k - 1) + d) | false => Tm.var (k - 1)) =
            (match natCmp k j with
              | .lt => Tm.var k | .eq => shift d c s | .gt => Tm.var (k - 1))
          rw [natBleOfLt hk1_lt_c, hcmp]
        · have hc1_le_k : c + 1 ≤ k := natBleTrueLe hble
          have hc_le_k1 : c ≤ k - 1 := by
            cases k with
            | zero => exact absurd hc1_le_k (Nat.not_succ_le_zero _)
            | succ k' => exact Nat.le_of_succ_le_succ hc1_le_k
          have hj_lt_kd : j < k + d := Nat.lt_of_lt_of_le hj_lt_k (Nat.le_add_right k d)
          change shift d c (match natCmp k j with
              | .lt => Tm.var k | .eq => s | .gt => Tm.var (k - 1)) =
            substAt j (shift d c s) (match natBle (c + 1) k with
              | true => Tm.var (k + d) | false => Tm.var k)
          rw [hcmp, hble]
          change (match natBle c (k - 1) with
              | true => Tm.var ((k - 1) + d) | false => Tm.var (k - 1)) =
            (match natCmp (k + d) j with
              | .lt => Tm.var (k + d) | .eq => shift d c s | .gt => Tm.var ((k + d) - 1))
          rw [natBleOfLe hc_le_k1, natCmpOfGt hj_lt_kd]
          exact congrArg Tm.var (natSubAddAssoc hj_lt_k)
    | .sort _ => rfl
    | .ind _ _ => rfl
    | .selfInd => rfl
    | .pi d' cod => by
      have ih := shiftSubstGe d (j + 1) (c + 1) (Nat.succ_le_succ hle) (shift 1 0 s) cod
      have hcomm : shift d (c + 1) (shift 1 0 s) = shift 1 0 (shift d c s) :=
        shiftShift 1 d 0 c (Nat.zero_le c) s
      rw [hcomm] at ih
      exact congr2 Tm.pi (shiftSubstGe d j c hle s d') ih
    | .lam d' b => by
      have ih := shiftSubstGe d (j + 1) (c + 1) (Nat.succ_le_succ hle) (shift 1 0 s) b
      have hcomm : shift d (c + 1) (shift 1 0 s) = shift 1 0 (shift d c s) :=
        shiftShift 1 d 0 c (Nat.zero_le c) s
      rw [hcomm] at ih
      exact congr2 Tm.lam (shiftSubstGe d j c hle s d') ih
    | .app f a => congr2 Tm.app (shiftSubstGe d j c hle s f) (shiftSubstGe d j c hle s a)
    | .letBind ty v b => by
      have ih := shiftSubstGe d (j + 1) (c + 1) (Nat.succ_le_succ hle) (shift 1 0 s) b
      have hcomm : shift d (c + 1) (shift 1 0 s) = shift 1 0 (shift d c s) :=
        shiftShift 1 d 0 c (Nat.zero_le c) s
      rw [hcomm] at ih
      exact congr3 Tm.letBind (shiftSubstGe d j c hle s ty) (shiftSubstGe d j c hle s v) ih
    | .ctor tag ci lvls args => congrArg (Tm.ctor tag ci lvls) (shiftSubstGeList d j c hle s args)
    | .recTm tag ml lvls m mins maj =>
        congr3 (Tm.recTm tag ml lvls) (shiftSubstGe d j c hle s m)
          (shiftSubstGeList d j c hle s mins) (shiftSubstGe d j c hle s maj)

  theorem shiftSubstGeList (d j c : Nat) (hle : j ≤ c) (s : Tm) :
      ∀ xs : List Tm, shiftList d c (substAtList j s xs) = substAtList j (shift d c s) (shiftList d (c + 1) xs)
    | [] => rfl
    | x :: xs => congr2 List.cons (shiftSubstGe d j c hle s x) (shiftSubstGeList d j c hle s xs)
end

mutual
  /-- Substitution composition (commutation law for nested β/ζ reductions). -/
  theorem substComm (j i : Nat) (hle : j ≤ i) (s u : Tm) :
      ∀ t : Tm,
        substAt i s (substAt j u t) =
        substAt j (substAt i s u) (substAt (i + 1) (shift 1 j s) t)
    | .var k => by
      cases hcmp : natCmp k j
      · have hk_lt_j : k < j := natCmpLtSpec hcmp
        have hk_lt_i1 : k < i + 1 := Nat.lt_of_lt_of_le hk_lt_j (Nat.le_trans hle (Nat.le_succ i))
        have hk_lt_i : k < i := Nat.lt_of_lt_of_le hk_lt_j hle
        change substAt i s (match natCmp k j with
            | .lt => Tm.var k | .eq => u | .gt => Tm.var (k - 1)) =
          substAt j (substAt i s u) (match natCmp k (i + 1) with
            | .lt => Tm.var k | .eq => shift 1 j s | .gt => Tm.var (k - 1))
        rw [hcmp, natCmpOfLt hk_lt_i1]
        change (match natCmp k i with
            | .lt => Tm.var k | .eq => s | .gt => Tm.var (k - 1)) =
          (match natCmp k j with
            | .lt => Tm.var k | .eq => substAt i s u | .gt => Tm.var (k - 1))
        rw [natCmpOfLt hk_lt_i, hcmp]
      · have hk_eq_j : k = j := natCmpEqSpec hcmp
        rw [hk_eq_j]
        change substAt i s (match natCmp j j with
            | .lt => Tm.var j | .eq => u | .gt => Tm.var (j - 1)) =
          substAt j (substAt i s u) (match natCmp j (i + 1) with
            | .lt => Tm.var j | .eq => shift 1 j s | .gt => Tm.var (j - 1))
        rw [natCmpOfEq rfl, natCmpOfLt (Nat.lt_succ_of_le hle)]
        change substAt i s u =
          (match natCmp j j with
            | .lt => Tm.var j | .eq => substAt i s u | .gt => Tm.var (j - 1))
        rw [natCmpOfEq rfl]
      · have hj_lt_k : j < k := natCmpGtSpec hcmp
        cases hc2 : natCmp k (i + 1)
        · have hk_lt_i1 : k < i + 1 := natCmpLtSpec hc2
          have hk1_lt_i : k - 1 < i := by
            cases k with
            | zero => exact absurd hj_lt_k (Nat.not_lt_zero _)
            | succ k' => exact Nat.lt_of_succ_lt_succ (show k'.succ < i.succ from hk_lt_i1)
          change substAt i s (match natCmp k j with
              | .lt => Tm.var k | .eq => u | .gt => Tm.var (k - 1)) =
            substAt j (substAt i s u) (match natCmp k (i + 1) with
              | .lt => Tm.var k | .eq => shift 1 j s | .gt => Tm.var (k - 1))
          rw [hcmp, hc2]
          change (match natCmp (k - 1) i with
              | .lt => Tm.var (k - 1) | .eq => s | .gt => Tm.var ((k - 1) - 1)) =
            (match natCmp k j with
              | .lt => Tm.var k | .eq => substAt i s u | .gt => Tm.var (k - 1))
          rw [natCmpOfLt hk1_lt_i, hcmp]
        · have hk_eq : k = i + 1 := natCmpEqSpec hc2
          rw [hk_eq]
          change substAt i s (match natCmp (i + 1) j with
              | .lt => Tm.var (i + 1) | .eq => u | .gt => Tm.var ((i + 1) - 1)) =
            substAt j (substAt i s u) (match natCmp (i + 1) (i + 1) with
              | .lt => Tm.var (i + 1) | .eq => shift 1 j s | .gt => Tm.var ((i + 1) - 1))
          rw [natCmpOfGt (Nat.lt_succ_of_le hle), natCmpOfEq rfl]
          change (match natCmp i i with
              | .lt => Tm.var i | .eq => s | .gt => Tm.var (i - 1)) =
            substAt j (substAt i s u) (shift 1 j s)
          rw [natCmpOfEq rfl]
          exact (substShiftCancel j (substAt i s u) s).symm
        · have hi1_lt_k : i + 1 < k := natCmpGtSpec hc2
          have hi_lt_k1 : i < k - 1 := natSubLtRight hi1_lt_k
          have hj_lt_k1 : j < k - 1 := Nat.lt_of_le_of_lt hle hi_lt_k1
          change substAt i s (match natCmp k j with
              | .lt => Tm.var k | .eq => u | .gt => Tm.var (k - 1)) =
            substAt j (substAt i s u) (match natCmp k (i + 1) with
              | .lt => Tm.var k | .eq => shift 1 j s | .gt => Tm.var (k - 1))
          rw [hcmp, hc2]
          change (match natCmp (k - 1) i with
              | .lt => Tm.var (k - 1) | .eq => s | .gt => Tm.var ((k - 1) - 1)) =
            (match natCmp (k - 1) j with
              | .lt => Tm.var (k - 1) | .eq => substAt i s u | .gt => Tm.var ((k - 1) - 1))
          rw [natCmpOfGt hi_lt_k1, natCmpOfGt hj_lt_k1]
    | .sort _ => rfl
    | .ind _ _ => rfl
    | .selfInd => rfl
    | .pi d cod => by
      have hs : shift 1 0 (substAt i s u) = substAt (i + 1) (shift 1 0 s) (shift 1 0 u) :=
        shiftSubstLe 1 0 i (Nat.zero_le i) s u
      have hc : shift 1 (j + 1) (shift 1 0 s) = shift 1 0 (shift 1 j s) :=
        shiftShift 1 1 0 j (Nat.zero_le j) s
      have ih := substComm (j + 1) (i + 1) (Nat.succ_le_succ hle) (shift 1 0 s) (shift 1 0 u) cod
      rw [← hs, hc] at ih
      exact congr2 Tm.pi (substComm j i hle s u d) ih
    | .lam d b => by
      have hs : shift 1 0 (substAt i s u) = substAt (i + 1) (shift 1 0 s) (shift 1 0 u) :=
        shiftSubstLe 1 0 i (Nat.zero_le i) s u
      have hc : shift 1 (j + 1) (shift 1 0 s) = shift 1 0 (shift 1 j s) :=
        shiftShift 1 1 0 j (Nat.zero_le j) s
      have ih := substComm (j + 1) (i + 1) (Nat.succ_le_succ hle) (shift 1 0 s) (shift 1 0 u) b
      rw [← hs, hc] at ih
      exact congr2 Tm.lam (substComm j i hle s u d) ih
    | .app f a => congr2 Tm.app (substComm j i hle s u f) (substComm j i hle s u a)
    | .letBind ty v b => by
      have hs : shift 1 0 (substAt i s u) = substAt (i + 1) (shift 1 0 s) (shift 1 0 u) :=
        shiftSubstLe 1 0 i (Nat.zero_le i) s u
      have hc : shift 1 (j + 1) (shift 1 0 s) = shift 1 0 (shift 1 j s) :=
        shiftShift 1 1 0 j (Nat.zero_le j) s
      have ih := substComm (j + 1) (i + 1) (Nat.succ_le_succ hle) (shift 1 0 s) (shift 1 0 u) b
      rw [← hs, hc] at ih
      exact congr3 Tm.letBind (substComm j i hle s u ty) (substComm j i hle s u v) ih
    | .ctor tag ci lvls args => congrArg (Tm.ctor tag ci lvls) (substCommList j i hle s u args)
    | .recTm tag ml lvls m mins maj =>
        congr3 (Tm.recTm tag ml lvls) (substComm j i hle s u m)
          (substCommList j i hle s u mins) (substComm j i hle s u maj)

  theorem substCommList (j i : Nat) (hle : j ≤ i) (s u : Tm) :
      ∀ xs : List Tm,
        substAtList i s (substAtList j u xs) =
        substAtList j (substAt i s u) (substAtList (i + 1) (shift 1 j s) xs)
    | [] => rfl
    | x :: xs => congr2 List.cons (substComm j i hle s u x) (substCommList j i hle s u xs)
end

/-- Convenience specialization for top-level substitution (`j = 0`). -/
theorem substCommTop (i : Nat) (s u t : Tm) :
    substAt i s (substAt 0 u t) = substAt 0 (substAt i s u) (substAt (i + 1) (shift 1 0 s) t) :=
  substComm 0 i (Nat.zero_le i) s u t

mutual
  /-- Syntactic closedness check (`freeVarIdx < bound`). -/
  def isClosedAt (bound : Nat) : Tm → Bool
    | .var k => natBlt k bound
    | .sort _ => true
    | .ind _ _ => true
    | .selfInd => true
    | .pi d c => isClosedAt bound d && isClosedAt (bound + 1) c
    | .lam d b => isClosedAt bound d && isClosedAt (bound + 1) b
    | .app f a => isClosedAt bound f && isClosedAt bound a
    | .letBind ty v b => isClosedAt bound ty && isClosedAt bound v && isClosedAt (bound + 1) b
    | .ctor _ _ _ args => isClosedAtList bound args
    | .recTm _ _ _ m mins maj =>
        isClosedAt bound m && isClosedAtList bound mins && isClosedAt bound maj

  def isClosedAtList (bound : Nat) : List Tm → Bool
    | [] => true
    | t :: ts => isClosedAt bound t && isClosedAtList bound ts
end

mutual
  /-- Closedness implies invariance under `shift` and `substAt`. -/
  theorem shiftClosedEq (d : Nat) :
      ∀ (bound : Nat) (t : Tm), isClosedAt bound t = true → shift d bound t = t
    | bound, .var k, h => by
      have hlt : k < bound := natBltTrueLt h
      change (match natBle bound k with | true => Tm.var (k + d) | false => Tm.var k) = Tm.var k
      rw [natBleOfLt hlt]
    | _, .sort _, _ => rfl
    | _, .ind _ _, _ => rfl
    | _, .selfInd, _ => rfl
    | bound, .pi dom cod, h =>
      have ⟨hd, hc⟩ := boolAndTrue h
      congr2 Tm.pi (shiftClosedEq d bound dom hd) (shiftClosedEq d (bound + 1) cod hc)
    | bound, .lam dom body, h =>
      have ⟨hd, hb⟩ := boolAndTrue h
      congr2 Tm.lam (shiftClosedEq d bound dom hd) (shiftClosedEq d (bound + 1) body hb)
    | bound, .app fn arg, h =>
      have ⟨hf, ha⟩ := boolAndTrue h
      congr2 Tm.app (shiftClosedEq d bound fn hf) (shiftClosedEq d bound arg ha)
    | bound, .letBind ty val body, h =>
      have ⟨h1, hb⟩ := boolAndTrue h
      have ⟨ht, hv⟩ := boolAndTrue h1
      congr3 Tm.letBind (shiftClosedEq d bound ty ht) (shiftClosedEq d bound val hv)
        (shiftClosedEq d (bound + 1) body hb)
    | bound, .ctor tag ci lvls args, h =>
      congrArg (Tm.ctor tag ci lvls) (shiftClosedEqList d bound args h)
    | bound, .recTm tag ml lvls m mins maj, h =>
      have ⟨h1, hmaj⟩ := boolAndTrue h
      have ⟨hm, hmins⟩ := boolAndTrue h1
      congr3 (Tm.recTm tag ml lvls) (shiftClosedEq d bound m hm)
        (shiftClosedEqList d bound mins hmins) (shiftClosedEq d bound maj hmaj)

  theorem shiftClosedEqList (d : Nat) :
      ∀ (bound : Nat) (xs : List Tm), isClosedAtList bound xs = true → shiftList d bound xs = xs
    | _, [], _ => rfl
    | bound, x :: xs, h =>
      have ⟨hx, hxs⟩ := boolAndTrue h
      congr2 List.cons (shiftClosedEq d bound x hx) (shiftClosedEqList d bound xs hxs)
end

mutual
  theorem substClosedEq (s : Tm) :
      ∀ (bound : Nat) (t : Tm), isClosedAt bound t = true → substAt bound s t = t
    | bound, .var k, h => by
      have hlt : k < bound := natBltTrueLt h
      change (match natCmp k bound with
        | .lt => Tm.var k | .eq => s | .gt => Tm.var (k - 1)) = Tm.var k
      rw [natCmpOfLt hlt]
    | _, .sort _, _ => rfl
    | _, .ind _ _, _ => rfl
    | _, .selfInd, _ => rfl
    | bound, .pi dom cod, h =>
      have ⟨hd, hc⟩ := boolAndTrue h
      congr2 Tm.pi (substClosedEq s bound dom hd) (substClosedEq (shift 1 0 s) (bound + 1) cod hc)
    | bound, .lam dom body, h =>
      have ⟨hd, hb⟩ := boolAndTrue h
      congr2 Tm.lam (substClosedEq s bound dom hd) (substClosedEq (shift 1 0 s) (bound + 1) body hb)
    | bound, .app fn arg, h =>
      have ⟨hf, ha⟩ := boolAndTrue h
      congr2 Tm.app (substClosedEq s bound fn hf) (substClosedEq s bound arg ha)
    | bound, .letBind ty val body, h =>
      have ⟨h1, hb⟩ := boolAndTrue h
      have ⟨ht, hv⟩ := boolAndTrue h1
      congr3 Tm.letBind (substClosedEq s bound ty ht) (substClosedEq s bound val hv)
        (substClosedEq (shift 1 0 s) (bound + 1) body hb)
    | bound, .ctor tag ci lvls args, h =>
      congrArg (Tm.ctor tag ci lvls) (substClosedEqList s bound args h)
    | bound, .recTm tag ml lvls m mins maj, h =>
      have ⟨h1, hmaj⟩ := boolAndTrue h
      have ⟨hm, hmins⟩ := boolAndTrue h1
      congr3 (Tm.recTm tag ml lvls) (substClosedEq s bound m hm)
        (substClosedEqList s bound mins hmins) (substClosedEq s bound maj hmaj)

  theorem substClosedEqList (s : Tm) :
      ∀ (bound : Nat) (xs : List Tm), isClosedAtList bound xs = true → substAtList bound s xs = xs
    | _, [], _ => rfl
    | bound, x :: xs, h =>
      have ⟨hx, hxs⟩ := boolAndTrue h
      congr2 List.cons (substClosedEq s bound x hx) (substClosedEqList s bound xs hxs)
end

mutual
  /-- `isClosedAt` is monotone in the bound. -/
  theorem isClosedAtMono :
      ∀ {b₁ b₂ : Nat}, b₁ ≤ b₂ → ∀ t : Tm, isClosedAt b₁ t = true → isClosedAt b₂ t = true
    | _, _, hle, .var _, h => natBltOfLt (Nat.lt_of_lt_of_le (natBltTrueLt h) hle)
    | _, _, _, .sort _, _ => rfl
    | _, _, _, .ind _ _, _ => rfl
    | _, _, _, .selfInd, _ => rfl
    | _, _, hle, .pi d c, h =>
      have ⟨hd, hc⟩ := boolAndTrue h
      boolAndIntro (isClosedAtMono hle d hd) (isClosedAtMono (Nat.succ_le_succ hle) c hc)
    | _, _, hle, .lam d b, h =>
      have ⟨hd, hb⟩ := boolAndTrue h
      boolAndIntro (isClosedAtMono hle d hd) (isClosedAtMono (Nat.succ_le_succ hle) b hb)
    | _, _, hle, .app f a, h =>
      have ⟨hf, ha⟩ := boolAndTrue h
      boolAndIntro (isClosedAtMono hle f hf) (isClosedAtMono hle a ha)
    | _, _, hle, .letBind ty v b, h =>
      have ⟨h1, hb⟩ := boolAndTrue h
      have ⟨ht, hv⟩ := boolAndTrue h1
      boolAndIntro (boolAndIntro (isClosedAtMono hle ty ht) (isClosedAtMono hle v hv))
        (isClosedAtMono (Nat.succ_le_succ hle) b hb)
    | _, _, hle, .ctor _ _ _ args, h => isClosedAtMonoList hle args h
    | _, _, hle, .recTm _ _ _ m mins maj, h =>
      have ⟨h1, hmaj⟩ := boolAndTrue h
      have ⟨hm, hmins⟩ := boolAndTrue h1
      boolAndIntro (boolAndIntro (isClosedAtMono hle m hm) (isClosedAtMonoList hle mins hmins))
        (isClosedAtMono hle maj hmaj)

  theorem isClosedAtMonoList :
      ∀ {b₁ b₂ : Nat}, b₁ ≤ b₂ → ∀ xs : List Tm, isClosedAtList b₁ xs = true → isClosedAtList b₂ xs = true
    | _, _, _, [], _ => rfl
    | _, _, hle, x :: xs, h =>
      have ⟨hx, hxs⟩ := boolAndTrue h
      boolAndIntro (isClosedAtMono hle x hx) (isClosedAtMonoList hle xs hxs)
end

mutual
  /-- Universe instantiation preserves closedness. -/
  theorem instUnivClosed (uArgs : List XingLevel) :
      ∀ (bound : Nat) (t : Tm), isClosedAt bound t = true → isClosedAt bound (instUnivTm uArgs t) = true
    | _, .var _, h => h
    | _, .sort _, _ => rfl
    | _, .ind _ _, _ => rfl
    | _, .selfInd, _ => rfl
    | bound, .pi d c, h =>
      have ⟨hd, hc⟩ := boolAndTrue h
      boolAndIntro (instUnivClosed uArgs bound d hd) (instUnivClosed uArgs (bound + 1) c hc)
    | bound, .lam d b, h =>
      have ⟨hd, hb⟩ := boolAndTrue h
      boolAndIntro (instUnivClosed uArgs bound d hd) (instUnivClosed uArgs (bound + 1) b hb)
    | bound, .app f a, h =>
      have ⟨hf, ha⟩ := boolAndTrue h
      boolAndIntro (instUnivClosed uArgs bound f hf) (instUnivClosed uArgs bound a ha)
    | bound, .letBind ty v b, h =>
      have ⟨h1, hb⟩ := boolAndTrue h
      have ⟨ht, hv⟩ := boolAndTrue h1
      boolAndIntro (boolAndIntro (instUnivClosed uArgs bound ty ht) (instUnivClosed uArgs bound v hv))
        (instUnivClosed uArgs (bound + 1) b hb)
    | bound, .ctor _ _ _ args, h => instUnivClosedList uArgs bound args h
    | bound, .recTm _ _ _ m mins maj, h =>
      have ⟨h1, hmaj⟩ := boolAndTrue h
      have ⟨hm, hmins⟩ := boolAndTrue h1
      boolAndIntro (boolAndIntro (instUnivClosed uArgs bound m hm) (instUnivClosedList uArgs bound mins hmins))
        (instUnivClosed uArgs bound maj hmaj)

  theorem instUnivClosedList (uArgs : List XingLevel) :
      ∀ (bound : Nat) (xs : List Tm), isClosedAtList bound xs = true → isClosedAtList bound (instUnivList uArgs xs) = true
    | _, [], _ => rfl
    | bound, x :: xs, h =>
      have ⟨hx, hxs⟩ := boolAndTrue h
      boolAndIntro (instUnivClosed uArgs bound x hx) (instUnivClosedList uArgs bound xs hxs)
end

mutual
  /-- Universe instantiation commutes with `shift`, `substAt`, `mkApps`, `mkLams`, `mkPis`, and `revVars`. -/
  theorem instUnivShift (uArgs : List XingLevel) (d c : Nat) :
      ∀ t : Tm, instUnivTm uArgs (shift d c t) = shift d c (instUnivTm uArgs t)
    | .var k => by
      show instUnivTm uArgs (match natBle c k with | true => .var (k + d) | false => .var k) =
        (match natBle c k with | true => .var (k + d) | false => .var k)
      cases natBle c k <;> rfl
    | .sort _ => rfl
    | .ind _ _ => rfl
    | .selfInd => rfl
    | .pi dom cod => congr2 Tm.pi (instUnivShift uArgs d c dom) (instUnivShift uArgs d (c + 1) cod)
    | .lam dom body => congr2 Tm.lam (instUnivShift uArgs d c dom) (instUnivShift uArgs d (c + 1) body)
    | .app fn arg => congr2 Tm.app (instUnivShift uArgs d c fn) (instUnivShift uArgs d c arg)
    | .letBind ty val body =>
        congr3 Tm.letBind (instUnivShift uArgs d c ty) (instUnivShift uArgs d c val)
          (instUnivShift uArgs d (c + 1) body)
    | .ctor tag ci lvls args =>
        congrArg (Tm.ctor tag ci (lvls.map (instLevel uArgs))) (instUnivShiftList uArgs d c args)
    | .recTm tag ml lvls m mins maj =>
        congr3 (Tm.recTm tag (instLevel uArgs ml) (lvls.map (instLevel uArgs)))
          (instUnivShift uArgs d c m) (instUnivShiftList uArgs d c mins) (instUnivShift uArgs d c maj)

  theorem instUnivShiftList (uArgs : List XingLevel) (d c : Nat) :
      ∀ xs : List Tm, instUnivList uArgs (shiftList d c xs) = shiftList d c (instUnivList uArgs xs)
    | [] => rfl
    | x :: xs => congr2 List.cons (instUnivShift uArgs d c x) (instUnivShiftList uArgs d c xs)
end

mutual
  theorem instUnivSubst (uArgs : List XingLevel) (j : Nat) (s : Tm) :
      ∀ t : Tm, instUnivTm uArgs (substAt j s t) = substAt j (instUnivTm uArgs s) (instUnivTm uArgs t)
    | .var k => by
      show instUnivTm uArgs (match natCmp k j with
          | .lt => .var k | .eq => s | .gt => .var (k - 1)) =
        (match natCmp k j with
          | .lt => .var k | .eq => instUnivTm uArgs s | .gt => .var (k - 1))
      cases natCmp k j <;> rfl
    | .sort _ => rfl
    | .ind _ _ => rfl
    | .selfInd => rfl
    | .pi dom cod => by
      have ih := instUnivSubst uArgs (j + 1) (shift 1 0 s) cod
      rw [instUnivShift uArgs 1 0 s] at ih
      exact congr2 Tm.pi (instUnivSubst uArgs j s dom) ih
    | .lam dom body => by
      have ih := instUnivSubst uArgs (j + 1) (shift 1 0 s) body
      rw [instUnivShift uArgs 1 0 s] at ih
      exact congr2 Tm.lam (instUnivSubst uArgs j s dom) ih
    | .app fn arg => congr2 Tm.app (instUnivSubst uArgs j s fn) (instUnivSubst uArgs j s arg)
    | .letBind ty val body => by
      have ih := instUnivSubst uArgs (j + 1) (shift 1 0 s) body
      rw [instUnivShift uArgs 1 0 s] at ih
      exact congr3 Tm.letBind (instUnivSubst uArgs j s ty) (instUnivSubst uArgs j s val) ih
    | .ctor tag ci lvls args =>
        congrArg (Tm.ctor tag ci (lvls.map (instLevel uArgs))) (instUnivSubstList uArgs j s args)
    | .recTm tag ml lvls m mins maj =>
        congr3 (Tm.recTm tag (instLevel uArgs ml) (lvls.map (instLevel uArgs)))
          (instUnivSubst uArgs j s m) (instUnivSubstList uArgs j s mins) (instUnivSubst uArgs j s maj)

  theorem instUnivSubstList (uArgs : List XingLevel) (j : Nat) (s : Tm) :
      ∀ xs : List Tm,
        instUnivList uArgs (substAtList j s xs) =
        substAtList j (instUnivTm uArgs s) (instUnivList uArgs xs)
    | [] => rfl
    | x :: xs => congr2 List.cons (instUnivSubst uArgs j s x) (instUnivSubstList uArgs j s xs)
end

mutual
  /-- Sequential composition of universe instantiation on `Tm` and `List Tm`. -/
  theorem instUnivComp (outer inner : List XingLevel) :
      ∀ t : Tm,
        instUnivTm outer (instUnivTm inner t) =
        instUnivTm (inner.map (instLevel outer)) t
    | .var _ => rfl
    | .sort l => congrArg Tm.sort (instLevelComp outer inner l)
    | .ind tag lvls =>
      congrArg (Tm.ind tag) (by
        rw [listMapComp]
        induction lvls with
        | nil => rfl
        | cons l ls ih => exact congr2 List.cons (instLevelComp outer inner l) ih)
    | .selfInd => rfl
    | .pi d c => congr2 Tm.pi (instUnivComp outer inner d) (instUnivComp outer inner c)
    | .lam d b => congr2 Tm.lam (instUnivComp outer inner d) (instUnivComp outer inner b)
    | .app f a => congr2 Tm.app (instUnivComp outer inner f) (instUnivComp outer inner a)
    | .letBind ty v b =>
        congr3 Tm.letBind (instUnivComp outer inner ty) (instUnivComp outer inner v)
          (instUnivComp outer inner b)
    | .ctor tag ci lvls args =>
      congr2 (Tm.ctor tag ci)
        (by
          rw [listMapComp]
          induction lvls with
          | nil => rfl
          | cons l ls ih => exact congr2 List.cons (instLevelComp outer inner l) ih)
        (instUnivCompList outer inner args)
    | .recTm tag ml lvls m mins maj =>
      have hl : (lvls.map (instLevel inner)).map (instLevel outer) =
          lvls.map (instLevel (inner.map (instLevel outer))) := by
        rw [listMapComp]
        induction lvls with
        | nil => rfl
        | cons l ls ih => exact congr2 List.cons (instLevelComp outer inner l) ih
      by
        show Tm.recTm tag (instLevel outer (instLevel inner ml))
            ((lvls.map (instLevel inner)).map (instLevel outer))
            (instUnivTm outer (instUnivTm inner m))
            (instUnivList outer (instUnivList inner mins))
            (instUnivTm outer (instUnivTm inner maj)) =
          Tm.recTm tag (instLevel (inner.map (instLevel outer)) ml)
            (lvls.map (instLevel (inner.map (instLevel outer))))
            (instUnivTm (inner.map (instLevel outer)) m)
            (instUnivList (inner.map (instLevel outer)) mins)
            (instUnivTm (inner.map (instLevel outer)) maj)
        rw [instLevelComp outer inner ml, hl, instUnivComp outer inner m,
            instUnivCompList outer inner mins, instUnivComp outer inner maj]

  theorem instUnivCompList (outer inner : List XingLevel) :
      ∀ xs : List Tm,
        instUnivList outer (instUnivList inner xs) =
        instUnivList (inner.map (instLevel outer)) xs
    | [] => rfl
    | x :: xs => congr2 List.cons (instUnivComp outer inner x) (instUnivCompList outer inner xs)
end

/-- Commutation helpers for `mkApps`, `mkLams`, `mkPis`, and `revVars`. -/
theorem shiftMkApps (d c : Nat) (fn : Tm) :
    ∀ args : List Tm, shift d c (mkApps fn args) = mkApps (shift d c fn) (shiftList d c args)
  | [] => rfl
  | a :: as => shiftMkApps d c (.app fn a) as

theorem substMkApps (j : Nat) (s fn : Tm) :
    ∀ args : List Tm, substAt j s (mkApps fn args) = mkApps (substAt j s fn) (substAtList j s args)
  | [] => rfl
  | a :: as => substMkApps j s (.app fn a) as

theorem instUnivMkApps (uArgs : List XingLevel) (fn : Tm) :
    ∀ args : List Tm,
      instUnivTm uArgs (mkApps fn args) = mkApps (instUnivTm uArgs fn) (instUnivList uArgs args)
  | [] => rfl
  | a :: as => instUnivMkApps uArgs (.app fn a) as

theorem shiftRevVars (d : Nat) :
    ∀ (k extra : Nat), shiftList d (k + extra) (revVars k) = revVars k
  | 0, _ => rfl
  | k + 1, extra => by
    have hlt : k < (k + 1) + extra :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_add_right (k + 1) extra)
    have hhead : shift d ((k + 1) + extra) (.var k) = .var k := by
      change (match natBle ((k + 1) + extra) k with
        | true => Tm.var (k + d) | false => Tm.var k) = Tm.var k
      rw [natBleOfLt hlt]
    have heq : (k + 1) + extra = k + (extra + 1) := by
      calc (k + 1) + extra = k + (1 + extra) := Nat.add_assoc k 1 extra
        _ = k + (extra + 1) := congrArg (Nat.add k) (Nat.add_comm 1 extra)
    rw [heq] at hhead ⊢
    exact congr2 List.cons hhead (shiftRevVars d k (extra + 1))

theorem substRevVars (s : Tm) :
    ∀ (k extra : Nat), substAtList (k + extra) s (revVars k) = revVars k
  | 0, _ => rfl
  | k + 1, extra => by
    have hlt : k < (k + 1) + extra :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_add_right (k + 1) extra)
    have hhead : substAt ((k + 1) + extra) s (.var k) = .var k := by
      change (match natCmp k ((k + 1) + extra) with
        | .lt => Tm.var k | .eq => s | .gt => Tm.var (k - 1)) = Tm.var k
      rw [natCmpOfLt hlt]
    have heq : (k + 1) + extra = k + (extra + 1) := by
      calc (k + 1) + extra = k + (1 + extra) := Nat.add_assoc k 1 extra
        _ = k + (extra + 1) := congrArg (Nat.add k) (Nat.add_comm 1 extra)
    rw [heq] at hhead ⊢
    exact congr2 List.cons hhead (substRevVars s k (extra + 1))

theorem instUnivRevVars (uArgs : List XingLevel) :
    ∀ k : Nat, instUnivList uArgs (revVars k) = revVars k
  | 0 => rfl
  | k + 1 => congrArg (List.cons (Tm.var k)) (instUnivRevVars uArgs k)

theorem shiftMkLamsClosed (d : Nat) :
    ∀ (doms : List Tm) (c : Nat) (body : Tm),
      isClosedAtList c doms = true →
      shift d c (mkLams doms body) = mkLams doms (shift d (c + doms.length) body)
  | [], c, body, _ => rfl
  | dom :: ds, c, body, h => by
    have ⟨hd, hds⟩ := boolAndTrue h
    have hds' : isClosedAtList (c + 1) ds = true :=
      isClosedAtMonoList (Nat.le_succ c) ds hds
    have hstep := shiftClosedEq d c dom hd
    have ih := shiftMkLamsClosed d ds (c + 1) body hds'
    have heq : (c + 1) + ds.length = c + (ds.length + 1) := by
      calc (c + 1) + ds.length = c + (1 + ds.length) := Nat.add_assoc c 1 ds.length
        _ = c + (ds.length + 1) := congrArg (Nat.add c) (Nat.add_comm 1 ds.length)
    rw [heq] at ih
    exact congr2 Tm.lam hstep ih

theorem substMkLamsClosed (s : Tm) :
    ∀ (doms : List Tm) (c : Nat) (body : Tm),
      isClosedAtList c doms = true →
      substAt c s (mkLams doms body) =
      mkLams doms (substAt (c + doms.length) (shift doms.length 0 s) body)
  | [], c, body, _ => by
    change substAt c s body = substAt c (shift 0 0 s) body
    rw [shiftZero 0 s]
  | dom :: ds, c, body, h => by
    have ⟨hd, hds⟩ := boolAndTrue h
    have hds' : isClosedAtList (c + 1) ds = true :=
      isClosedAtMonoList (Nat.le_succ c) ds hds
    have hstep := substClosedEq s c dom hd
    have ih := substMkLamsClosed (shift 1 0 s) ds (c + 1) body hds'
    have hs : shift ds.length 0 (shift 1 0 s) = shift (ds.length + 1) 0 s := by
      rw [shiftAdd 1 ds.length 0 s, Nat.add_comm 1 ds.length]
    have heq : (c + 1) + ds.length = c + (ds.length + 1) := by
      calc (c + 1) + ds.length = c + (1 + ds.length) := Nat.add_assoc c 1 ds.length
        _ = c + (ds.length + 1) := congrArg (Nat.add c) (Nat.add_comm 1 ds.length)
    rw [hs, heq] at ih
    exact congr2 Tm.lam hstep ih

theorem instUnivMkLams (uArgs : List XingLevel) :
    ∀ (doms : List Tm) (body : Tm),
      instUnivTm uArgs (mkLams doms body) =
      mkLams (instUnivList uArgs doms) (instUnivTm uArgs body)
  | [], _ => rfl
  | _ :: ds, body => congr2 Tm.lam rfl (instUnivMkLams uArgs ds body)

theorem shiftMkPisClosed (d : Nat) :
    ∀ (doms : List Tm) (c : Nat) (body : Tm),
      isClosedAtList c doms = true →
      shift d c (mkPis doms body) = mkPis doms (shift d (c + doms.length) body)
  | [], _, _, _ => rfl
  | dom :: ds, c, body, h => by
    have ⟨hd, hds⟩ := boolAndTrue h
    have hds' : isClosedAtList (c + 1) ds = true :=
      isClosedAtMonoList (Nat.le_succ c) ds hds
    have ih := shiftMkPisClosed d ds (c + 1) body hds'
    have heq : (c + 1) + ds.length = c + (ds.length + 1) := by
      calc (c + 1) + ds.length = c + (1 + ds.length) := Nat.add_assoc c 1 ds.length
        _ = c + (ds.length + 1) := congrArg (Nat.add c) (Nat.add_comm 1 ds.length)
    rw [heq] at ih
    exact congr2 Tm.pi (shiftClosedEq d c dom hd) ih

theorem substMkPisClosed (s : Tm) :
    ∀ (doms : List Tm) (c : Nat) (body : Tm),
      isClosedAtList c doms = true →
      substAt c s (mkPis doms body) =
      mkPis doms (substAt (c + doms.length) (shift doms.length 0 s) body)
  | [], c, body, _ => by
    change substAt c s body = substAt c (shift 0 0 s) body
    rw [shiftZero 0 s]
  | dom :: ds, c, body, h => by
    have ⟨hd, hds⟩ := boolAndTrue h
    have hds' : isClosedAtList (c + 1) ds = true :=
      isClosedAtMonoList (Nat.le_succ c) ds hds
    have ih := substMkPisClosed (shift 1 0 s) ds (c + 1) body hds'
    have hs : shift ds.length 0 (shift 1 0 s) = shift (ds.length + 1) 0 s := by
      rw [shiftAdd 1 ds.length 0 s, Nat.add_comm 1 ds.length]
    have heq : (c + 1) + ds.length = c + (ds.length + 1) := by
      calc (c + 1) + ds.length = c + (1 + ds.length) := Nat.add_assoc c 1 ds.length
        _ = c + (ds.length + 1) := congrArg (Nat.add c) (Nat.add_comm 1 ds.length)
    rw [hs, heq] at ih
    exact congr2 Tm.pi (substClosedEq s c dom hd) ih

theorem instUnivMkPis (uArgs : List XingLevel) :
    ∀ (doms : List Tm) (body : Tm),
      instUnivTm uArgs (mkPis doms body) =
      mkPis (instUnivList uArgs doms) (instUnivTm uArgs body)
  | [], _ => rfl
  | _ :: ds, body => congr2 Tm.pi rfl (instUnivMkPis uArgs ds body)

/-! ## 4. Inductive Signature Environment, ι-Reduction, Parallel Reduction & Diamond -/

/-- Specification of a constructor field (always strictly positive by construction). -/
inductive FieldSpec where
  | nonRec (ty : Tm) (tyLvl : XingLevel)
  | directRec
  | posArrow (doms : List Tm) (domLvls : List XingLevel)

/-- Constructor specification: a list of strictly positive field specs. -/
structure CtorSpec where
  fields : List FieldSpec

/-- Well-formed inductive entry registered in the signature environment. -/
structure IndEntry where
  tag : Nat
  arityLvl : XingLevel
  ctors : List CtorSpec
  largeElim : Bool

/-- Signature environment mapping inductive tags to their registered entries. -/
abbrev IndEnv := Nat → Option IndEntry

/-- Lookup constructor specification `ci` for inductive `tag`. -/
def getCtorSpec : List CtorSpec → Nat → Option CtorSpec
  | [], _ => none
  | c :: _, 0 => some c
  | _ :: cs, n + 1 => getCtorSpec cs n

def lookupCtorSpec (env : IndEnv) (tag ci : Nat) : Option CtorSpec :=
  match env tag with
  | some entry => getCtorSpec entry.ctors ci
  | none => none

/-- Closedness condition on `FieldSpec` parameter types (all closed at depth 0). -/
def fieldSpecClosed : FieldSpec → Bool
  | .nonRec ty _ => isClosedAt 0 ty
  | .directRec => true
  | .posArrow doms _ => isClosedAtList 0 doms

def allFieldsClosed : List FieldSpec → Bool
  | [] => true
  | f :: fs => fieldSpecClosed f && allFieldsClosed fs

mutual
  /-- Every inductive tag (`ind`/`ctor`/`recTm`) occurring syntactically in `t`
      is strictly below `bound`, and raw `.selfInd` is disallowed in non-recursive
      fields / `posArrow` domains. -/
  def tmIndsLt (bound : Nat) : Tm → Bool
    | .var _ => true
    | .sort _ => true
    | .ind t _ => natBlt t bound
    | .selfInd => false
    | .pi d c => tmIndsLt bound d && tmIndsLt bound c
    | .lam d b => tmIndsLt bound d && tmIndsLt bound b
    | .app f a => tmIndsLt bound f && tmIndsLt bound a
    | .letBind t v b => tmIndsLt bound t && tmIndsLt bound v && tmIndsLt bound b
    | .ctor t _ _ args => natBlt t bound && tmListIndsLt bound args
    | .recTm t _ _ m mins maj =>
      natBlt t bound && tmIndsLt bound m && tmListIndsLt bound mins && tmIndsLt bound maj

  def tmListIndsLt (bound : Nat) : List Tm → Bool
    | [] => true
    | t :: ts => tmIndsLt bound t && tmListIndsLt bound ts
end

/-- Strict positivity and tag stratification for a constructor field specification:
    non-recursive fields and `posArrow` domains may only mention inductive tags `< tag`
    (and no raw `.selfInd`), preventing direct self-occurrence (negative or otherwise)
    and mutual `tag' ≥ tag` cycles. Recursive occurrences of `tag` are permitted only
    via `.directRec` or the implicit positive codomain of `.posArrow`. -/
def fieldSpecIndsLt (tag : Nat) : FieldSpec → Bool
  | .nonRec ty _ => tmIndsLt tag ty
  | .directRec => true
  | .posArrow doms _ => tmListIndsLt tag doms

def allFieldsIndsLt (tag : Nat) : List FieldSpec → Bool
  | [] => true
  | f :: fs => fieldSpecIndsLt tag f && allFieldsIndsLt tag fs

/-- Convert a `FieldSpec` to its syntactic `IndTy` so we can prove every `FieldSpec`
    satisfies `StrictPos 0`. -/
def fieldSpecToIndTy : FieldSpec → IndTy
  | .nonRec _ _ => .base 0
  | .directRec => .selfInd
  | .posArrow doms _ =>
    let rec go : List Tm → IndTy
      | [] => .selfInd
      | _ :: ds => .pi (.base 0) (go ds)
    go doms

theorem fieldSpecIsStrictPos : ∀ f : FieldSpec, StrictPos 0 (fieldSpecToIndTy f)
  | .nonRec _ _ => StrictPos.nonRec (.base 0) rfl
  | .directRec => strictPosSelfDirect
  | .posArrow doms _ =>
    have hgo : ∀ ds : List Tm, StrictPos 0 (fieldSpecToIndTy.go ds) := fun ds => by
      induction ds with
      | nil => exact strictPosSelfDirect
      | cons _ _ ih => exact StrictPos.posArrow (.base 0) _ rfl ih
    hgo doms

/-- Build the recursive inductive hypothesis term for a single field argument `x`. -/
def ihFn (tag : Nat) (ml : XingLevel) (lvls : List XingLevel)
    (motive : Tm) (minors : List Tm) (f : FieldSpec) (x : Tm) : Option Tm :=
  match f with
  | .nonRec _ _ => none
  | .directRec => some (.recTm tag ml lvls motive minors x)
  | .posArrow doms _ =>
    let k := doms.length
    some (mkLams (instUnivList lvls doms)
      (.recTm tag ml lvls (shift k 0 motive) (shiftList k 0 minors)
        (mkApps (shift k 0 x) (revVars k))))

/-- Collect all recursive IH terms for a constructor's field specs and arguments. -/
def buildIhs (tag : Nat) (ml : XingLevel) (lvls : List XingLevel)
    (motive : Tm) (minors : List Tm) : List FieldSpec → List Tm → List Tm
  | f :: fs, a :: as =>
    match ihFn tag ml lvls motive minors f a with
    | none => buildIhs tag ml lvls motive minors fs as
    | some ih => ih :: buildIhs tag ml lvls motive minors fs as
  | _, _ => []

/-- Right-hand side of ι-reduction:
    `rec tag ml lvls motive minors (ctor tag ci clvls args) ↦ minor_ci args ihs`. -/
def iotaRhs (tag ci : Nat) (ml : XingLevel) (lvls : List XingLevel)
    (motive : Tm) (minors args : List Tm) (fields : List FieldSpec) : Tm :=
  let minor := getTmOrSort0 minors ci
  let ihs := buildIhs tag ml lvls motive minors fields args
  mkApps (mkApps minor args) ihs

/-- Commutation of `ihFn` with `shift`, `substAt`, and `instUnivTm`. -/
theorem shiftIhFnClosed (d c tag : Nat) (ml : XingLevel) (lvls : List XingLevel)
    (motive : Tm) (minors : List Tm) (f : FieldSpec) (x : Tm)
    (hcl : fieldSpecClosed f = true) :
    shift d c (match ihFn tag ml lvls motive minors f x with | some t => t | none => .sort .zero) =
    (match ihFn tag ml lvls (shift d c motive) (shiftList d c minors) f (shift d c x) with
      | some t => t | none => .sort .zero) := by
  cases f with
  | nonRec _ _ => rfl
  | directRec => rfl
  | posArrow doms _ =>
    let k := doms.length
    have hdoms : isClosedAtList c (instUnivList lvls doms) = true :=
      isClosedAtMonoList (Nat.zero_le c) _ (instUnivClosedList lvls 0 doms hcl)
    have hlen : (instUnivList lvls doms).length = k := instUnivListLen lvls doms
    have hm : shift d (c + k) (shift k 0 motive) = shift k 0 (shift d c motive) :=
      shiftShift k d 0 c (Nat.zero_le c) motive
    have hmins : shiftList d (c + k) (shiftList k 0 minors) = shiftList k 0 (shiftList d c minors) :=
      shiftShiftList k d 0 c (Nat.zero_le c) minors
    have hx : shift d (c + k) (shift k 0 x) = shift k 0 (shift d c x) :=
      shiftShift k d 0 c (Nat.zero_le c) x
    have hv : shiftList d (c + k) (revVars k) = revVars k := by
      have heq : c + k = k + c := Nat.add_comm c k
      rw [heq]; exact shiftRevVars d k c
    show shift d c (mkLams (instUnivList lvls doms)
        (.recTm tag ml lvls (shift k 0 motive) (shiftList k 0 minors)
          (mkApps (shift k 0 x) (revVars k)))) =
      mkLams (instUnivList lvls doms)
        (.recTm tag ml lvls (shift k 0 (shift d c motive)) (shiftList k 0 (shiftList d c minors))
          (mkApps (shift k 0 (shift d c x)) (revVars k)))
    rw [shiftMkLamsClosed d (instUnivList lvls doms) c _ hdoms, hlen]
    apply congrArg (mkLams (instUnivList lvls doms))
    change Tm.recTm tag ml lvls (shift d (c + k) (shift k 0 motive))
        (shiftList d (c + k) (shiftList k 0 minors))
        (shift d (c + k) (mkApps (shift k 0 x) (revVars k))) = _
    rw [hm, hmins, shiftMkApps d (c + k) (shift k 0 x) (revVars k), hx, hv]

theorem substIhFnClosed (j : Nat) (s : Tm) (tag : Nat) (ml : XingLevel) (lvls : List XingLevel)
    (motive : Tm) (minors : List Tm) (f : FieldSpec) (x : Tm)
    (hcl : fieldSpecClosed f = true) :
    substAt j s (match ihFn tag ml lvls motive minors f x with | some t => t | none => .sort .zero) =
    (match ihFn tag ml lvls (substAt j s motive) (substAtList j s minors) f (substAt j s x) with
      | some t => t | none => .sort .zero) := by
  cases f with
  | nonRec _ _ => rfl
  | directRec => rfl
  | posArrow doms _ =>
    let k := doms.length
    have hdoms : isClosedAtList j (instUnivList lvls doms) = true :=
      isClosedAtMonoList (Nat.zero_le j) _ (instUnivClosedList lvls 0 doms hcl)
    have hlen : (instUnivList lvls doms).length = k := instUnivListLen lvls doms
    have hm : substAt (j + k) (shift k 0 s) (shift k 0 motive) = shift k 0 (substAt j s motive) :=
      (shiftSubstLe k 0 j (Nat.zero_le j) s motive).symm
    have hmins : substAtList (j + k) (shift k 0 s) (shiftList k 0 minors) =
        shiftList k 0 (substAtList j s minors) :=
      (shiftSubstLeList k 0 j (Nat.zero_le j) s minors).symm
    have hx : substAt (j + k) (shift k 0 s) (shift k 0 x) = shift k 0 (substAt j s x) :=
      (shiftSubstLe k 0 j (Nat.zero_le j) s x).symm
    have hv : substAtList (j + k) (shift k 0 s) (revVars k) = revVars k := by
      have heq : j + k = k + j := Nat.add_comm j k
      rw [heq]; exact substRevVars (shift k 0 s) k j
    show substAt j s (mkLams (instUnivList lvls doms)
        (.recTm tag ml lvls (shift k 0 motive) (shiftList k 0 minors)
          (mkApps (shift k 0 x) (revVars k)))) =
      mkLams (instUnivList lvls doms)
        (.recTm tag ml lvls (shift k 0 (substAt j s motive)) (shiftList k 0 (substAtList j s minors))
          (mkApps (shift k 0 (substAt j s x)) (revVars k)))
    rw [substMkLamsClosed s (instUnivList lvls doms) j _ hdoms, hlen]
    apply congrArg (mkLams (instUnivList lvls doms))
    change Tm.recTm tag ml lvls (substAt (j + k) (shift k 0 s) (shift k 0 motive))
        (substAtList (j + k) (shift k 0 s) (shiftList k 0 minors))
        (substAt (j + k) (shift k 0 s) (mkApps (shift k 0 x) (revVars k))) = _
    rw [hm, hmins, substMkApps (j + k) (shift k 0 s) (shift k 0 x) (revVars k), hx, hv]

theorem instUnivIhFn (uArgs : List XingLevel) (tag : Nat) (ml : XingLevel) (lvls : List XingLevel)
    (motive : Tm) (minors : List Tm) (f : FieldSpec) (x : Tm) :
    instUnivTm uArgs (match ihFn tag ml lvls motive minors f x with | some t => t | none => .sort .zero) =
    (match ihFn tag (instLevel uArgs ml) (lvls.map (instLevel uArgs))
        (instUnivTm uArgs motive) (instUnivList uArgs minors) f (instUnivTm uArgs x) with
      | some t => t | none => .sort .zero) := by
  cases f with
  | nonRec _ _ => rfl
  | directRec => rfl
  | posArrow doms _ =>
    let k := doms.length
    show instUnivTm uArgs (mkLams (instUnivList lvls doms)
        (.recTm tag ml lvls (shift k 0 motive) (shiftList k 0 minors)
          (mkApps (shift k 0 x) (revVars k)))) =
      mkLams (instUnivList (lvls.map (instLevel uArgs)) doms)
        (.recTm tag (instLevel uArgs ml) (lvls.map (instLevel uArgs))
          (shift k 0 (instUnivTm uArgs motive)) (shiftList k 0 (instUnivList uArgs minors))
          (mkApps (shift k 0 (instUnivTm uArgs x)) (revVars k)))
    rw [instUnivMkLams uArgs (instUnivList lvls doms) _,
        instUnivCompList uArgs lvls doms]
    apply congrArg (mkLams (instUnivList (lvls.map (instLevel uArgs)) doms))
    change Tm.recTm tag (instLevel uArgs ml) (lvls.map (instLevel uArgs))
        (instUnivTm uArgs (shift k 0 motive))
        (instUnivList uArgs (shiftList k 0 minors))
        (instUnivTm uArgs (mkApps (shift k 0 x) (revVars k))) = _
    rw [instUnivShift uArgs k 0 motive, instUnivShiftList uArgs k 0 minors,
        instUnivMkApps uArgs (shift k 0 x) (revVars k),
        instUnivShift uArgs k 0 x, instUnivRevVars uArgs k]

theorem shiftBuildIhsClosed (d c tag : Nat) (ml : XingLevel) (lvls : List XingLevel)
    (motive : Tm) (minors : List Tm) :
    ∀ (fs : List FieldSpec) (args : List Tm),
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
      have hhead := shiftIhFnClosed d c tag ml lvls motive minors (.posArrow doms _) a hf
      exact congr2 List.cons hhead ih

theorem substBuildIhsClosed (j : Nat) (s : Tm) (tag : Nat) (ml : XingLevel) (lvls : List XingLevel)
    (motive : Tm) (minors : List Tm) :
    ∀ (fs : List FieldSpec) (args : List Tm),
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
      have hhead := substIhFnClosed j s tag ml lvls motive minors (.posArrow doms _) a hf
      exact congr2 List.cons hhead ih

theorem instUnivBuildIhs (uArgs : List XingLevel) (tag : Nat) (ml : XingLevel) (lvls : List XingLevel)
    (motive : Tm) (minors : List Tm) :
    ∀ (fs : List FieldSpec) (args : List Tm),
      instUnivList uArgs (buildIhs tag ml lvls motive minors fs args) =
      buildIhs tag (instLevel uArgs ml) (lvls.map (instLevel uArgs))
        (instUnivTm uArgs motive) (instUnivList uArgs minors) fs (instUnivList uArgs args)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | f :: fs, a :: as => by
    have ih := instUnivBuildIhs uArgs tag ml lvls motive minors fs as
    cases f with
    | nonRec _ _ => exact ih
    | directRec => exact congr2 List.cons rfl ih
    | posArrow doms dlvls =>
      have hhead := instUnivIhFn uArgs tag ml lvls motive minors (.posArrow doms dlvls) a
      exact congr2 List.cons hhead ih

theorem shiftIotaRhsClosed (d c tag ci : Nat) (ml : XingLevel) (lvls : List XingLevel)
    (motive : Tm) (minors args : List Tm) (fs : List FieldSpec) (hcl : allFieldsClosed fs = true) :
    shift d c (iotaRhs tag ci ml lvls motive minors args fs) =
    iotaRhs tag ci ml lvls (shift d c motive) (shiftList d c minors) (shiftList d c args) fs := by
  unfold iotaRhs
  rw [shiftMkApps, shiftMkApps, shiftGetTm, shiftBuildIhsClosed d c tag ml lvls motive minors fs args hcl]

theorem substIotaRhsClosed (j : Nat) (s : Tm) (tag ci : Nat) (ml : XingLevel) (lvls : List XingLevel)
    (motive : Tm) (minors args : List Tm) (fs : List FieldSpec) (hcl : allFieldsClosed fs = true) :
    substAt j s (iotaRhs tag ci ml lvls motive minors args fs) =
    iotaRhs tag ci ml lvls (substAt j s motive) (substAtList j s minors) (substAtList j s args) fs := by
  unfold iotaRhs
  rw [substMkApps, substMkApps, substAtGetTm, substBuildIhsClosed j s tag ml lvls motive minors fs args hcl]

theorem instUnivIotaRhs (uArgs : List XingLevel) (tag ci : Nat) (ml : XingLevel) (lvls : List XingLevel)
    (motive : Tm) (minors args : List Tm) (fs : List FieldSpec) :
    instUnivTm uArgs (iotaRhs tag ci ml lvls motive minors args fs) =
    iotaRhs tag ci (instLevel uArgs ml) (lvls.map (instLevel uArgs))
      (instUnivTm uArgs motive) (instUnivList uArgs minors) (instUnivList uArgs args) fs := by
  unfold iotaRhs
  rw [instUnivMkApps, instUnivMkApps, instUnivGetTm, instUnivBuildIhs]

/-- Well-formedness of an inductive signature environment: all registered constructor
    `FieldSpec`s are closed at depth 0 and strictly tag-stratified (`allFieldsIndsLt`). -/
def EnvWf (env : IndEnv) : Prop :=
  ∀ tag entry, env tag = some entry →
    ∀ spec, (∃ ci, getCtorSpec entry.ctors ci = some spec) →
      allFieldsClosed spec.fields = true ∧ allFieldsIndsLt tag spec.fields = true

mutual
  /-- Single-step β + ζ + ι reduction with full congruences. -/
  inductive Step (env : IndEnv) : Tm → Tm → Prop where
    | beta (dom body arg : Tm) :
        Step env (.app (.lam dom body) arg) (substAt 0 arg body)
    | zeta (ty val body : Tm) :
        Step env (.letBind ty val body) (substAt 0 val body)
    | iota (tag ci : Nat) (ml : XingLevel) (lvls clvls : List XingLevel)
           (motive : Tm) (minors args : List Tm) (spec : CtorSpec)
           (hspec : lookupCtorSpec env tag ci = some spec)
           (hlen : args.length = spec.fields.length)
           (hci : ci < minors.length) :
        Step env (.recTm tag ml lvls motive minors (.ctor tag ci clvls args))
                 (iotaRhs tag ci ml lvls motive minors args spec.fields)
    | piDom {d d' c : Tm} : Step env d d' → Step env (.pi d c) (.pi d' c)
    | piCod {d c c' : Tm} : Step env c c' → Step env (.pi d c) (.pi d c')
    | lamDom {d d' b : Tm} : Step env d d' → Step env (.lam d b) (.lam d' b)
    | lamBody {d b b' : Tm} : Step env b b' → Step env (.lam d b) (.lam d b')
    | appFun {f f' a : Tm} : Step env f f' → Step env (.app f a) (.app f' a)
    | appArg {f a a' : Tm} : Step env a a' → Step env (.app f a) (.app f a')
    | letTy {ty ty' v b : Tm} : Step env ty ty' → Step env (.letBind ty v b) (.letBind ty' v b)
    | letVal {ty v v' b : Tm} : Step env v v' → Step env (.letBind ty v b) (.letBind ty v' b)
    | letBody {ty v b b' : Tm} : Step env b b' → Step env (.letBind ty v b) (.letBind ty v b')
    | ctorArgs {tag ci : Nat} {lvls : List XingLevel} {as as' : List Tm} :
        StepList env as as' → Step env (.ctor tag ci lvls as) (.ctor tag ci lvls as')
    | recMotive {tag : Nat} {ml : XingLevel} {lvls : List XingLevel} {m m' maj : Tm} {mins : List Tm} :
        Step env m m' → Step env (.recTm tag ml lvls m mins maj) (.recTm tag ml lvls m' mins maj)
    | recMinors {tag : Nat} {ml : XingLevel} {lvls : List XingLevel} {m maj : Tm} {mins mins' : List Tm} :
        StepList env mins mins' → Step env (.recTm tag ml lvls m mins maj) (.recTm tag ml lvls m mins' maj)
    | recMajor {tag : Nat} {ml : XingLevel} {lvls : List XingLevel} {m maj maj' : Tm} {mins : List Tm} :
        Step env maj maj' → Step env (.recTm tag ml lvls m mins maj) (.recTm tag ml lvls m mins maj')

  inductive StepList (env : IndEnv) : List Tm → List Tm → Prop where
    | head {x x' : Tm} {xs : List Tm} : Step env x x' → StepList env (x :: xs) (x' :: xs)
    | tail {x : Tm} {xs xs' : List Tm} : StepList env xs xs' → StepList env (x :: xs) (x :: xs')
end

/-- Reflexive-transitive closure of `Step`. -/
inductive Steps (env : IndEnv) : Tm → Tm → Prop where
  | refl (t : Tm) : Steps env t t
  | step {a b c : Tm} : Step env a b → Steps env b c → Steps env a c

theorem stepsTrans {env : IndEnv} {a b c : Tm}
    (h1 : Steps env a b) (h2 : Steps env b c) : Steps env a c := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact Steps.step hs (ih h2)

mutual
  /-- Parallel β + ζ + ι reduction (simultaneously reduces all chosen redexes). -/
  inductive ParStep (env : IndEnv) : Tm → Tm → Prop where
    | var (k : Nat) : ParStep env (.var k) (.var k)
    | sort (l : XingLevel) : ParStep env (.sort l) (.sort l)
    | ind (tag : Nat) (lvls : List XingLevel) : ParStep env (.ind tag lvls) (.ind tag lvls)
    | selfInd : ParStep env .selfInd .selfInd
    | pi {d d' c c' : Tm} :
        ParStep env d d' → ParStep env c c' → ParStep env (.pi d c) (.pi d' c')
    | lam {d d' b b' : Tm} :
        ParStep env d d' → ParStep env b b' → ParStep env (.lam d b) (.lam d' b')
    | app {f f' a a' : Tm} :
        ParStep env f f' → ParStep env a a' → ParStep env (.app f a) (.app f' a')
    | letBind {ty ty' v v' b b' : Tm} :
        ParStep env ty ty' → ParStep env v v' → ParStep env b b' →
        ParStep env (.letBind ty v b) (.letBind ty' v' b')
    | ctor (tag ci : Nat) (lvls : List XingLevel) {as as' : List Tm} :
        ParStepList env as as' → ParStep env (.ctor tag ci lvls as) (.ctor tag ci lvls as')
    | recTm (tag : Nat) (ml : XingLevel) (lvls : List XingLevel)
            {m m' maj maj' : Tm} {mins mins' : List Tm} :
        ParStep env m m' → ParStepList env mins mins' → ParStep env maj maj' →
        ParStep env (.recTm tag ml lvls m mins maj) (.recTm tag ml lvls m' mins' maj')
    | beta (dom : Tm) {b b' a a' : Tm} :
        ParStep env b b' → ParStep env a a' →
        ParStep env (.app (.lam dom b) a) (substAt 0 a' b')
    | zeta (ty : Tm) {v v' b b' : Tm} :
        ParStep env v v' → ParStep env b b' →
        ParStep env (.letBind ty v b) (substAt 0 v' b')
    | iota (tag ci : Nat) (ml : XingLevel) (lvls clvls : List XingLevel)
           {m m' : Tm} {mins mins' args args' : List Tm} (spec : CtorSpec)
           (hspec : lookupCtorSpec env tag ci = some spec)
           (hlen : args.length = spec.fields.length)
           (hci : ci < mins.length) :
        ParStep env m m' → ParStepList env mins mins' → ParStepList env args args' →
        ParStep env (.recTm tag ml lvls m mins (.ctor tag ci clvls args))
                    (iotaRhs tag ci ml lvls m' mins' args' spec.fields)

  inductive ParStepList (env : IndEnv) : List Tm → List Tm → Prop where
    | nil : ParStepList env [] []
    | cons {x x' : Tm} {xs xs' : List Tm} :
        ParStep env x x' → ParStepList env xs xs' → ParStepList env (x :: xs) (x' :: xs')
end

mutual
  /-- Reflexivity of `ParStep` and `ParStepList`. -/
  theorem parStepRefl (env : IndEnv) : ∀ t : Tm, ParStep env t t
    | .var k => ParStep.var k
    | .sort l => ParStep.sort l
    | .ind tag lvls => ParStep.ind tag lvls
    | .selfInd => ParStep.selfInd
    | .pi d c => ParStep.pi (parStepRefl env d) (parStepRefl env c)
    | .lam d b => ParStep.lam (parStepRefl env d) (parStepRefl env b)
    | .app f a => ParStep.app (parStepRefl env f) (parStepRefl env a)
    | .letBind ty v b => ParStep.letBind (parStepRefl env ty) (parStepRefl env v) (parStepRefl env b)
    | .ctor tag ci lvls args => ParStep.ctor tag ci lvls (parStepListRefl env args)
    | .recTm tag ml lvls m mins maj =>
        ParStep.recTm tag ml lvls (parStepRefl env m) (parStepListRefl env mins) (parStepRefl env maj)

  theorem parStepListRefl (env : IndEnv) : ∀ xs : List Tm, ParStepList env xs xs
    | [] => ParStepList.nil
    | x :: xs => ParStepList.cons (parStepRefl env x) (parStepListRefl env xs)
end

theorem parStepListLen {env : IndEnv} :
    ∀ {xs ys : List Tm}, ParStepList env xs ys → xs.length = ys.length
  | _, _, .nil => rfl
  | _, _, .cons _ hxs => congrArg Nat.succ (parStepListLen hxs)

theorem parStepListGet {env : IndEnv} :
    ∀ {xs ys : List Tm}, ParStepList env xs ys →
      ∀ i : Nat, ParStep env (getTmOrSort0 xs i) (getTmOrSort0 ys i)
  | _, _, .nil, _ => parStepRefl env (.sort .zero)
  | _, _, .cons hx _, 0 => hx
  | _, _, .cons _ hxs, k + 1 => parStepListGet hxs k

theorem parStepMkApps {env : IndEnv} :
    ∀ {f f' : Tm} {args args' : List Tm},
      ParStep env f f' → ParStepList env args args' →
      ParStep env (mkApps f args) (mkApps f' args')
  | _, _, _, _, hf, .nil => hf
  | f, f', a :: _, a' :: _, hf, .cons ha has =>
    parStepMkApps (f := .app f a) (f' := .app f' a') (ParStep.app hf ha) has

theorem parStepMkLams {env : IndEnv} :
    ∀ (doms : List Tm) {b b' : Tm},
      ParStep env b b' → ParStep env (mkLams doms b) (mkLams doms b')
  | [], _, _, hb => hb
  | d :: ds, _, _, hb => ParStep.lam (parStepRefl env d) (parStepMkLams ds hb)

mutual
  /-- `ParStep` is preserved by `shift`. -/
  theorem parStepShift {env : IndEnv} (henv : EnvWf env) (d c : Nat) :
      ∀ {t t' : Tm}, ParStep env t t' → ParStep env (shift d c t) (shift d c t')
    | _, _, .var _ => parStepRefl env _
    | _, _, .sort l => ParStep.sort l
    | _, _, .ind tag lvls => ParStep.ind tag lvls
    | _, _, .selfInd => ParStep.selfInd
    | _, _, .pi hd hc => ParStep.pi (parStepShift henv d c hd) (parStepShift henv d (c + 1) hc)
    | _, _, .lam hd hb => ParStep.lam (parStepShift henv d c hd) (parStepShift henv d (c + 1) hb)
    | _, _, .app hf ha => ParStep.app (parStepShift henv d c hf) (parStepShift henv d c ha)
    | _, _, .letBind ht hv hb =>
        ParStep.letBind (parStepShift henv d c ht) (parStepShift henv d c hv)
          (parStepShift henv d (c + 1) hb)
    | _, _, .ctor tag ci lvls has => ParStep.ctor tag ci lvls (parStepListShift henv d c has)
    | _, _, .recTm tag ml lvls hm hmins hmaj =>
        ParStep.recTm tag ml lvls (parStepShift henv d c hm)
          (parStepListShift henv d c hmins) (parStepShift henv d c hmaj)
    | _, _, .beta dom (a' := a') (b' := b') hb ha => by
      have heq := shiftSubstGe d 0 c (Nat.zero_le c) a' b'
      rw [heq]
      exact ParStep.beta (shift d c dom) (parStepShift henv d (c + 1) hb) (parStepShift henv d c ha)
    | _, _, .zeta ty (v' := v') (b' := b') hv hb => by
      have heq := shiftSubstGe d 0 c (Nat.zero_le c) v' b'
      rw [heq]
      exact ParStep.zeta (shift d c ty) (parStepShift henv d c hv) (parStepShift henv d (c + 1) hb)
    | _, _, .iota tag ci ml lvls clvls spec hspec hlen hci hm hmins hargs => by
      have hcl : allFieldsClosed spec.fields = true := by
        cases he : env tag with
        | none =>
          have hnone : (none : Option CtorSpec) = some spec := by
            unfold lookupCtorSpec at hspec; rw [he] at hspec; exact hspec
          cases hnone
        | some entry =>
          unfold lookupCtorSpec at hspec; rw [he] at hspec
          exact (henv tag entry he spec ⟨ci, hspec⟩).1
      rw [shiftIotaRhsClosed d c tag ci ml lvls _ _ _ spec.fields hcl]
      exact ParStep.iota tag ci ml lvls clvls spec hspec
        ((shiftListLen d c _).trans hlen)
        (by rw [shiftListLen]; exact hci)
        (parStepShift henv d c hm)
        (parStepListShift henv d c hmins)
        (parStepListShift henv d c hargs)

  theorem parStepListShift {env : IndEnv} (henv : EnvWf env) (d c : Nat) :
      ∀ {xs xs' : List Tm}, ParStepList env xs xs' → ParStepList env (shiftList d c xs) (shiftList d c xs')
    | _, _, .nil => ParStepList.nil
    | _, _, .cons hx hxs =>
        ParStepList.cons (parStepShift henv d c hx) (parStepListShift henv d c hxs)
end

/-- `ParStep` is preserved by `buildIhs` and `iotaRhs`. -/
theorem parStepBuildIhs {env : IndEnv} (henv : EnvWf env) (tag : Nat) (ml : XingLevel)
    (lvls : List XingLevel) {m m' : Tm} {mins mins' : List Tm}
    (hm : ParStep env m m') (hmins : ParStepList env mins mins') :
    ∀ (fs : List FieldSpec) {args args' : List Tm},
      ParStepList env args args' →
      ParStepList env (buildIhs tag ml lvls m mins fs args) (buildIhs tag ml lvls m' mins' fs args')
  | [], _, _, .nil => ParStepList.nil
  | [], _, _, .cons _ _ => ParStepList.nil
  | _ :: _, _, _, .nil => ParStepList.nil
  | f :: fs, _, _, .cons ha has => by
    have ih := parStepBuildIhs henv tag ml lvls hm hmins fs has
    cases f with
    | nonRec _ _ => exact ih
    | directRec => exact ParStepList.cons (ParStep.recTm tag ml lvls hm hmins ha) ih
    | posArrow doms _ =>
      let k := doms.length
      have hrec : ParStep env
          (.recTm tag ml lvls (shift k 0 m) (shiftList k 0 mins) (mkApps (shift k 0 _) (revVars k)))
          (.recTm tag ml lvls (shift k 0 m') (shiftList k 0 mins') (mkApps (shift k 0 _) (revVars k))) :=
        ParStep.recTm tag ml lvls (parStepShift henv k 0 hm) (parStepListShift henv k 0 hmins)
          (parStepMkApps (parStepShift henv k 0 ha) (parStepListRefl env (revVars k)))
      exact ParStepList.cons (parStepMkLams (instUnivList lvls doms) hrec) ih

theorem parStepIotaRhs {env : IndEnv} (henv : EnvWf env) (tag ci : Nat) (ml : XingLevel)
    (lvls : List XingLevel) {m m' : Tm} {mins mins' args args' : List Tm} (fs : List FieldSpec)
    (hm : ParStep env m m') (hmins : ParStepList env mins mins') (hargs : ParStepList env args args') :
    ParStep env (iotaRhs tag ci ml lvls m mins args fs) (iotaRhs tag ci ml lvls m' mins' args' fs) :=
  parStepMkApps
    (parStepMkApps (parStepListGet hmins ci) hargs)
    (parStepBuildIhs henv tag ml lvls hm hmins fs hargs)

mutual
  /-- `ParStep` is preserved by simultaneous substitution (`t ⇉ t' → s ⇉ s' → t[j:=s] ⇉ t'[j:=s']`). -/
  theorem parStepSubst {env : IndEnv} (henv : EnvWf env) (j : Nat) {s s' : Tm} (hs : ParStep env s s') :
      ∀ {t t' : Tm}, ParStep env t t' → ParStep env (substAt j s t) (substAt j s' t')
    | _, _, .var k => by
      change ParStep env (match natCmp k j with | .lt => .var k | .eq => s | .gt => .var (k - 1))
                         (match natCmp k j with | .lt => .var k | .eq => s' | .gt => .var (k - 1))
      cases natCmp k j
      · exact ParStep.var k
      · exact hs
      · exact ParStep.var (k - 1)
    | _, _, .sort l => ParStep.sort l
    | _, _, .ind tag lvls => ParStep.ind tag lvls
    | _, _, .selfInd => ParStep.selfInd
    | _, _, .pi hd hc =>
        ParStep.pi (parStepSubst henv j hs hd)
          (parStepSubst henv (j + 1) (parStepShift henv 1 0 hs) hc)
    | _, _, .lam hd hb =>
        ParStep.lam (parStepSubst henv j hs hd)
          (parStepSubst henv (j + 1) (parStepShift henv 1 0 hs) hb)
    | _, _, .app hf ha =>
        ParStep.app (parStepSubst henv j hs hf) (parStepSubst henv j hs ha)
    | _, _, .letBind ht hv hb =>
        ParStep.letBind (parStepSubst henv j hs ht) (parStepSubst henv j hs hv)
          (parStepSubst henv (j + 1) (parStepShift henv 1 0 hs) hb)
    | _, _, .ctor tag ci lvls has =>
        ParStep.ctor tag ci lvls (parStepListSubst henv j hs has)
    | _, _, .recTm tag ml lvls hm hmins hmaj =>
        ParStep.recTm tag ml lvls (parStepSubst henv j hs hm)
          (parStepListSubst henv j hs hmins) (parStepSubst henv j hs hmaj)
    | _, _, .beta dom (a' := a') (b' := b') hb ha => by
      rw [substCommTop j s' a' b']
      exact ParStep.beta (substAt j s dom)
        (parStepSubst henv (j + 1) (parStepShift henv 1 0 hs) hb)
        (parStepSubst henv j hs ha)
    | _, _, .zeta ty (v' := v') (b' := b') hv hb => by
      rw [substCommTop j s' v' b']
      exact ParStep.zeta (substAt j s ty)
        (parStepSubst henv j hs hv)
        (parStepSubst henv (j + 1) (parStepShift henv 1 0 hs) hb)
    | _, _, .iota tag ci ml lvls clvls spec hspec hlen hci hm hmins hargs => by
      have hcl : allFieldsClosed spec.fields = true := by
        cases he : env tag with
        | none =>
          have hnone : (none : Option CtorSpec) = some spec := by
            unfold lookupCtorSpec at hspec; rw [he] at hspec; exact hspec
          cases hnone
        | some entry =>
          unfold lookupCtorSpec at hspec; rw [he] at hspec
          exact (henv tag entry he spec ⟨ci, hspec⟩).1
      rw [substIotaRhsClosed j s' tag ci ml lvls _ _ _ spec.fields hcl]
      exact ParStep.iota tag ci ml lvls clvls spec hspec
        ((substAtListLen j s _).trans hlen)
        (by rw [substAtListLen]; exact hci)
        (parStepSubst henv j hs hm)
        (parStepListSubst henv j hs hmins)
        (parStepListSubst henv j hs hargs)

  theorem parStepListSubst {env : IndEnv} (henv : EnvWf env) (j : Nat) {s s' : Tm} (hs : ParStep env s s') :
      ∀ {xs xs' : List Tm}, ParStepList env xs xs' →
        ParStepList env (substAtList j s xs) (substAtList j s' xs')
    | _, _, .nil => ParStepList.nil
    | _, _, .cons hx hxs =>
        ParStepList.cons (parStepSubst henv j hs hx) (parStepListSubst henv j hs hxs)
end

mutual
  /-- `ParStep` is preserved by universe level substitution. -/
  theorem parStepInstUniv {env : IndEnv} (uArgs : List XingLevel) :
      ∀ {t t' : Tm}, ParStep env t t' → ParStep env (instUnivTm uArgs t) (instUnivTm uArgs t')
    | _, _, .var k => ParStep.var k
    | _, _, .sort l => ParStep.sort (instLevel uArgs l)
    | _, _, .ind tag lvls => ParStep.ind tag (lvls.map (instLevel uArgs))
    | _, _, .selfInd => ParStep.selfInd
    | _, _, .pi hd hc => ParStep.pi (parStepInstUniv uArgs hd) (parStepInstUniv uArgs hc)
    | _, _, .lam hd hb => ParStep.lam (parStepInstUniv uArgs hd) (parStepInstUniv uArgs hb)
    | _, _, .app hf ha => ParStep.app (parStepInstUniv uArgs hf) (parStepInstUniv uArgs ha)
    | _, _, .letBind ht hv hb =>
        ParStep.letBind (parStepInstUniv uArgs ht) (parStepInstUniv uArgs hv)
          (parStepInstUniv uArgs hb)
    | _, _, .ctor tag ci lvls has =>
        ParStep.ctor tag ci (lvls.map (instLevel uArgs)) (parStepListInstUniv uArgs has)
    | _, _, .recTm tag ml lvls hm hmins hmaj =>
        ParStep.recTm tag (instLevel uArgs ml) (lvls.map (instLevel uArgs))
          (parStepInstUniv uArgs hm) (parStepListInstUniv uArgs hmins) (parStepInstUniv uArgs hmaj)
    | _, _, .beta dom hb ha => by
      rw [instUnivSubst uArgs 0 _ _]
      exact ParStep.beta (instUnivTm uArgs dom) (parStepInstUniv uArgs hb) (parStepInstUniv uArgs ha)
    | _, _, .zeta ty hv hb => by
      rw [instUnivSubst uArgs 0 _ _]
      exact ParStep.zeta (instUnivTm uArgs ty) (parStepInstUniv uArgs hv) (parStepInstUniv uArgs hb)
    | _, _, .iota tag ci ml lvls clvls spec hspec hlen hci hm hmins hargs => by
      rw [instUnivIotaRhs]
      exact ParStep.iota tag ci (instLevel uArgs ml) (lvls.map (instLevel uArgs))
        (clvls.map (instLevel uArgs)) spec hspec
        ((instUnivListLen uArgs _).trans hlen)
        (by rw [instUnivListLen]; exact hci)
        (parStepInstUniv uArgs hm) (parStepListInstUniv uArgs hmins) (parStepListInstUniv uArgs hargs)

  theorem parStepListInstUniv {env : IndEnv} (uArgs : List XingLevel) :
      ∀ {xs xs' : List Tm}, ParStepList env xs xs' →
        ParStepList env (instUnivList uArgs xs) (instUnivList uArgs xs')
    | _, _, .nil => ParStepList.nil
    | _, _, .cons hx hxs =>
        ParStepList.cons (parStepInstUniv uArgs hx) (parStepListInstUniv uArgs hxs)
end

mutual
  /-- Takahashi complete development function for the β + ζ + ι calculus. -/
  def dev (env : IndEnv) : Tm → Tm
    | .var k => .var k
    | .sort l => .sort l
    | .ind tag lvls => .ind tag lvls
    | .selfInd => .selfInd
    | .pi d c => .pi (dev env d) (dev env c)
    | .lam d b => .lam (dev env d) (dev env b)
    | .app (.lam _ b) a => substAt 0 (dev env a) (dev env b)
    | .app f a => .app (dev env f) (dev env a)
    | .letBind _ v b => substAt 0 (dev env v) (dev env b)
    | .ctor tag ci lvls args => .ctor tag ci lvls (devList env args)
    | .recTm tag ml lvls m mins (.ctor ctag ci clvls args) =>
        match lookupCtorSpec env tag ci with
        | some spec =>
          match natBeq tag ctag && natBeq args.length spec.fields.length && natBlt ci mins.length with
          | true => iotaRhs tag ci ml lvls (dev env m) (devList env mins) (devList env args) spec.fields
          | false => .recTm tag ml lvls (dev env m) (devList env mins) (.ctor ctag ci clvls (devList env args))
        | none => .recTm tag ml lvls (dev env m) (devList env mins) (.ctor ctag ci clvls (devList env args))
    | .recTm tag ml lvls m mins maj =>
        .recTm tag ml lvls (dev env m) (devList env mins) (dev env maj)

  def devList (env : IndEnv) : List Tm → List Tm
    | [] => []
    | x :: xs => dev env x :: devList env xs
end

/-- Triangle lemma: every parallel step `t ⇉ u` extends to `u ⇉ dev t`. -/
private theorem parStepLamInv {env : IndEnv} {d b u : Tm}
    (h : ParStep env (.lam d b) u) :
    ∃ d' b', u = .lam d' b' ∧ ParStep env d d' ∧ ParStep env b b' := by
  cases h with
  | lam hd hb => exact ⟨_, _, rfl, hd, hb⟩

private theorem parStepCtorInv {env : IndEnv} {tag ci : Nat} {lvls : List XingLevel}
    {args : List Tm} {u : Tm} (h : ParStep env (.ctor tag ci lvls args) u) :
    ∃ args', u = .ctor tag ci lvls args' ∧ ParStepList env args args' := by
  cases h with
  | ctor _ _ _ has => exact ⟨_, rfl, has⟩

mutual
  theorem parStepDev {env : IndEnv} (henv : EnvWf env) :
      ∀ {t u : Tm}, ParStep env t u → ParStep env u (dev env t)
    | _, _, .var k => ParStep.var k
    | _, _, .sort l => ParStep.sort l
    | _, _, .ind tag lvls => ParStep.ind tag lvls
    | _, _, .selfInd => ParStep.selfInd
    | _, _, .pi hd hc => ParStep.pi (parStepDev henv hd) (parStepDev henv hc)
    | _, _, .lam hd hb => ParStep.lam (parStepDev henv hd) (parStepDev henv hb)
    | _, _, .app (f := f) (a := a) hf ha => by
      cases f with
      | lam dom body =>
        have ⟨d', b', heq, _, hb⟩ := parStepLamInv hf
        rw [heq]
        exact ParStep.beta d' (parStepDev henv hb) (parStepDev henv ha)
      | var _ => exact ParStep.app (parStepDev henv hf) (parStepDev henv ha)
      | sort _ => exact ParStep.app (parStepDev henv hf) (parStepDev henv ha)
      | ind _ _ => exact ParStep.app (parStepDev henv hf) (parStepDev henv ha)
      | selfInd => exact ParStep.app (parStepDev henv hf) (parStepDev henv ha)
      | pi _ _ => exact ParStep.app (parStepDev henv hf) (parStepDev henv ha)
      | app _ _ => exact ParStep.app (parStepDev henv hf) (parStepDev henv ha)
      | letBind _ _ _ => exact ParStep.app (parStepDev henv hf) (parStepDev henv ha)
      | ctor _ _ _ _ => exact ParStep.app (parStepDev henv hf) (parStepDev henv ha)
      | recTm _ _ _ _ _ _ => exact ParStep.app (parStepDev henv hf) (parStepDev henv ha)
    | _, _, .letBind ty _ _ => by
      rename_i v v' b b' ht hv hb
      exact ParStep.zeta _ (parStepDev henv hv) (parStepDev henv hb)
    | _, _, .ctor tag ci lvls has => ParStep.ctor tag ci lvls (parStepListDev henv has)
    | _, _, .recTm tag ml lvls (m := m) (mins := mins) (maj := maj) hm hmins hmaj => by
      cases maj with
      | ctor ctag ci clvls args =>
        have ⟨args', heq, has⟩ := parStepCtorInv hmaj
        rw [heq]
        change ParStep env (.recTm tag ml lvls _ _ (.ctor ctag ci clvls args'))
          (match lookupCtorSpec env tag ci with
            | some spec =>
              match natBeq tag ctag && natBeq args.length spec.fields.length && natBlt ci mins.length with
              | true => iotaRhs tag ci ml lvls (dev env m) (devList env mins) (devList env args) spec.fields
              | false => .recTm tag ml lvls (dev env m) (devList env mins) (.ctor ctag ci clvls (devList env args))
            | none => .recTm tag ml lvls (dev env m) (devList env mins) (.ctor ctag ci clvls (devList env args)))
        cases hs : lookupCtorSpec env tag ci with
        | none =>
          exact ParStep.recTm tag ml lvls (parStepDev henv hm) (parStepListDev henv hmins)
            (ParStep.ctor ctag ci clvls (parStepListDev henv has))
        | some spec =>
          have hfalse : ∀ (b : Bool), b = false →
              ∀ (m0 : Tm) (mins0 : List Tm),
                ParStep env m0 (dev env m) → ParStepList env mins0 (devList env mins) →
              ParStep env (.recTm tag ml lvls m0 mins0 (.ctor ctag ci clvls args'))
                (match b with
                  | true => iotaRhs tag ci ml lvls (dev env m) (devList env mins) (devList env args) spec.fields
                  | false => .recTm tag ml lvls (dev env m) (devList env mins) (.ctor ctag ci clvls (devList env args))) := by
            intro b hb0 m0 mins0 hm0 hmins0; rw [hb0]
            exact ParStep.recTm tag ml lvls hm0 hmins0
              (ParStep.ctor ctag ci clvls (parStepListDev henv has))
          cases hb : (natBeq tag ctag && natBeq args.length spec.fields.length && natBlt ci mins.length) with
          | false =>
            exact hfalse _ hb _ _ (parStepDev henv hm) (parStepListDev henv hmins)
          | true =>
            have ⟨h1, hciB⟩ := boolAndTrue hb
            have ⟨htagB, hlenB⟩ := boolAndTrue h1
            have htag : tag = ctag := natBeqTrueEq htagB
            have hlen : args.length = spec.fields.length := natBeqTrueEq hlenB
            have hci : ci < mins.length := natBltTrueLt hciB
            subst htag
            have hlen' : args'.length = spec.fields.length := (parStepListLen has).symm.trans hlen
            have hs' : lookupCtorSpec env tag ci = some spec := hs
            dsimp only
            rw [hb]
            dsimp only
            exact ParStep.iota tag ci ml lvls clvls spec hs' hlen' (parStepListLen hmins ▸ hci)
              (parStepDev henv hm) (parStepListDev henv hmins) (parStepListDev henv has)
      | var _ =>
        exact ParStep.recTm tag ml lvls (parStepDev henv hm) (parStepListDev henv hmins) (parStepDev henv hmaj)
      | sort _ =>
        exact ParStep.recTm tag ml lvls (parStepDev henv hm) (parStepListDev henv hmins) (parStepDev henv hmaj)
      | ind _ _ =>
        exact ParStep.recTm tag ml lvls (parStepDev henv hm) (parStepListDev henv hmins) (parStepDev henv hmaj)
      | selfInd =>
        exact ParStep.recTm tag ml lvls (parStepDev henv hm) (parStepListDev henv hmins) (parStepDev henv hmaj)
      | pi _ _ =>
        exact ParStep.recTm tag ml lvls (parStepDev henv hm) (parStepListDev henv hmins) (parStepDev henv hmaj)
      | lam _ _ =>
        exact ParStep.recTm tag ml lvls (parStepDev henv hm) (parStepListDev henv hmins) (parStepDev henv hmaj)
      | app _ _ =>
        exact ParStep.recTm tag ml lvls (parStepDev henv hm) (parStepListDev henv hmins) (parStepDev henv hmaj)
      | letBind _ _ _ =>
        exact ParStep.recTm tag ml lvls (parStepDev henv hm) (parStepListDev henv hmins) (parStepDev henv hmaj)
      | recTm _ _ _ _ _ _ =>
        exact ParStep.recTm tag ml lvls (parStepDev henv hm) (parStepListDev henv hmins) (parStepDev henv hmaj)
    | _, _, .beta _ hb ha =>
      parStepSubst henv 0 (parStepDev henv ha) (parStepDev henv hb)
    | _, _, .zeta _ hv hb =>
      parStepSubst henv 0 (parStepDev henv hv) (parStepDev henv hb)
    | _, _, .iota tag ci ml lvls clvls spec hspec hlen hci hm hmins hargs => by
      have hcond : (natBeq tag tag && natBeq _ spec.fields.length && natBlt ci _) = true :=
        boolAndIntro (boolAndIntro (natBeqRefl tag) (natBeqOfEq hlen)) (natBltOfLt hci)
      change ParStep env _
        (match lookupCtorSpec env tag ci with
          | some spec' =>
            match natBeq tag tag && natBeq _ spec'.fields.length && natBlt ci _ with
            | true => iotaRhs tag ci ml lvls (dev env _) (devList env _) (devList env _) spec'.fields
            | false => _
          | none => _)
      rw [hspec]
      dsimp only
      rw [hcond]
      exact parStepIotaRhs henv tag ci ml lvls spec.fields
        (parStepDev henv hm) (parStepListDev henv hmins) (parStepListDev henv hargs)

  theorem parStepListDev {env : IndEnv} (henv : EnvWf env) :
      ∀ {xs ys : List Tm}, ParStepList env xs ys → ParStepList env ys (devList env xs)
    | _, _, .nil => ParStepList.nil
    | _, _, .cons hx hxs => ParStepList.cons (parStepDev henv hx) (parStepListDev henv hxs)
end

/-- **Diamond Property for Parallel β + ζ + ι Reduction.** -/
theorem betaZetaIotaDiamond {env : IndEnv} (henv : EnvWf env) {t u v : Tm}
    (hu : ParStep env t u) (hv : ParStep env t v) :
    ∃ w : Tm, ParStep env u w ∧ ParStep env v w :=
  ⟨dev env t, parStepDev henv hu, parStepDev henv hv⟩

/-- Reflexive-transitive closure of `ParStep`. -/
inductive ParSteps (env : IndEnv) : Tm → Tm → Prop where
  | refl (t : Tm) : ParSteps env t t
  | step {a b c : Tm} : ParStep env a b → ParSteps env b c → ParSteps env a c

theorem parStepsTrans {env : IndEnv} {a b c : Tm}
    (h1 : ParSteps env a b) (h2 : ParSteps env b c) : ParSteps env a c := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact ParSteps.step hs (ih h2)

theorem parStepsStrip {env : IndEnv} (henv : EnvWf env) {a b c : Tm}
    (h1 : ParStep env a b) (h2 : ParSteps env a c) :
    ∃ d : Tm, ParSteps env b d ∧ ParStep env c d := by
  induction h2 generalizing b with
  | refl _ => exact ⟨b, ParSteps.refl b, h1⟩
  | step hstep _ ih =>
    have ⟨w, hbw, hmw⟩ := betaZetaIotaDiamond henv h1 hstep
    have ⟨d, hwd, hcd⟩ := ih hmw
    exact ⟨d, ParSteps.step hbw hwd, hcd⟩

/-- **Church–Rosser / Confluence** of the β + ζ + ι calculus. -/
theorem betaZetaIotaConfluent {env : IndEnv} (henv : EnvWf env) {a b c : Tm}
    (h1 : ParSteps env a b) (h2 : ParSteps env a c) :
    ∃ d : Tm, ParSteps env b d ∧ ParSteps env c d := by
  induction h1 generalizing c with
  | refl _ => exact ⟨c, h2, ParSteps.refl c⟩
  | step hstep _ ih =>
    have ⟨w, hmw, hcw⟩ := parStepsStrip henv hstep h2
    have ⟨d, hbd, hwd⟩ := ih hmw
    exact ⟨d, hbd, parStepsTrans (ParSteps.step hcw (ParSteps.refl w)) hwd⟩

mutual
  /-- Single-step `Step` embeds into `ParStep`. -/
  theorem stepToParStep {env : IndEnv} : ∀ {t t' : Tm}, Step env t t' → ParStep env t t'
    | _, _, .beta dom body arg => ParStep.beta dom (parStepRefl env body) (parStepRefl env arg)
    | _, _, .zeta ty val body => ParStep.zeta ty (parStepRefl env val) (parStepRefl env body)
    | _, _, .iota tag ci ml lvls clvls _ _ _ spec hspec hlen hci =>
      ParStep.iota tag ci ml lvls clvls spec hspec hlen hci
        (parStepRefl env _) (parStepListRefl env _) (parStepListRefl env _)
    | _, _, .piDom h => ParStep.pi (stepToParStep h) (parStepRefl env _)
    | _, _, .piCod h => ParStep.pi (parStepRefl env _) (stepToParStep h)
    | _, _, .lamDom h => ParStep.lam (stepToParStep h) (parStepRefl env _)
    | _, _, .lamBody h => ParStep.lam (parStepRefl env _) (stepToParStep h)
    | _, _, .appFun h => ParStep.app (stepToParStep h) (parStepRefl env _)
    | _, _, .appArg h => ParStep.app (parStepRefl env _) (stepToParStep h)
    | _, _, .letTy h => ParStep.letBind (stepToParStep h) (parStepRefl env _) (parStepRefl env _)
    | _, _, .letVal h => ParStep.letBind (parStepRefl env _) (stepToParStep h) (parStepRefl env _)
    | _, _, .letBody h => ParStep.letBind (parStepRefl env _) (parStepRefl env _) (stepToParStep h)
    | _, _, .ctorArgs h => ParStep.ctor _ _ _ (stepListToParStepList h)
    | _, _, .recMotive h => ParStep.recTm _ _ _ (stepToParStep h) (parStepListRefl env _) (parStepRefl env _)
    | _, _, .recMinors h => ParStep.recTm _ _ _ (parStepRefl env _) (stepListToParStepList h) (parStepRefl env _)
    | _, _, .recMajor h => ParStep.recTm _ _ _ (parStepRefl env _) (parStepListRefl env _) (stepToParStep h)

  theorem stepListToParStepList {env : IndEnv} :
      ∀ {xs xs' : List Tm}, StepList env xs xs' → ParStepList env xs xs'
    | _, _, .head h => ParStepList.cons (stepToParStep h) (parStepListRefl env _)
    | _, _, .tail h => ParStepList.cons (parStepRefl env _) (stepListToParStepList h)
end

/-- Definitional conversion: joinability under `ParSteps`. -/
def Conv (env : IndEnv) (a b : Tm) : Prop :=
  ∃ c : Tm, ParSteps env a c ∧ ParSteps env b c

theorem convRefl (env : IndEnv) (a : Tm) : Conv env a a :=
  ⟨a, ParSteps.refl a, ParSteps.refl a⟩

theorem convSymm {env : IndEnv} {a b : Tm} (h : Conv env a b) : Conv env b a :=
  let ⟨c, ha, hb⟩ := h
  ⟨c, hb, ha⟩

theorem convTrans {env : IndEnv} (henv : EnvWf env) {a b c : Tm}
    (h1 : Conv env a b) (h2 : Conv env b c) : Conv env a c :=
  let ⟨_, ha, hb1⟩ := h1
  let ⟨_, hb2, hc⟩ := h2
  let ⟨d, hm1, hm2⟩ := betaZetaIotaConfluent henv hb1 hb2
  ⟨d, parStepsTrans ha hm1, parStepsTrans hc hm2⟩

theorem convOfStep {env : IndEnv} {a b : Tm} (h : Step env a b) : Conv env a b :=
  ⟨b, ParSteps.step (stepToParStep h) (ParSteps.refl b), ParSteps.refl b⟩

/-- Shape preservation under `ParSteps` for head-normal constructors. -/
theorem parStepsSortInv {env : IndEnv} {l : XingLevel} {u : Tm}
    (h : ParSteps env (.sort l) u) : u = .sort l := by
  have aux : ∀ {a b : Tm}, ParSteps env a b → a = .sort l → b = .sort l := by
    intro a b hab
    induction hab with
    | refl _ => intro ha; exact ha
    | step hs _ ih =>
      intro ha; rw [ha] at hs
      cases hs with | sort _ => exact ih rfl
  exact aux h rfl

theorem parStepsIndInv {env : IndEnv} {tag : Nat} {lvls : List XingLevel} {u : Tm}
    (h : ParSteps env (.ind tag lvls) u) : u = .ind tag lvls := by
  have aux : ∀ {a b : Tm}, ParSteps env a b → a = .ind tag lvls → b = .ind tag lvls := by
    intro a b hab
    induction hab with
    | refl _ => intro ha; exact ha
    | step hs _ ih =>
      intro ha; rw [ha] at hs
      cases hs with | ind _ _ => exact ih rfl
  exact aux h rfl

theorem parStepsPiInv {env : IndEnv} {A B u : Tm}
    (h : ParSteps env (.pi A B) u) : ∃ A' B', u = .pi A' B' ∧ ParSteps env A A' ∧ ParSteps env B B' := by
  have aux : ∀ {a b : Tm}, ParSteps env a b →
      ∀ X Y, a = .pi X Y → ∃ X' Y', b = .pi X' Y' ∧ ParSteps env X X' ∧ ParSteps env Y Y' := by
    intro a b hab
    induction hab with
    | refl _ => intro X Y ha; exact ⟨X, Y, ha, ParSteps.refl X, ParSteps.refl Y⟩
    | step hs _ ih =>
      intro X Y ha; rw [ha] at hs
      cases hs with
      | pi hX hY =>
        have ⟨X', Y', heq, hX', hY'⟩ := ih _ _ rfl
        exact ⟨X', Y', heq, ParSteps.step hX hX', ParSteps.step hY hY'⟩
  exact aux h A B rfl

theorem parStepsCtorInv {env : IndEnv} {tag ci : Nat} {lvls : List XingLevel}
    {args : List Tm} {u : Tm} (h : ParSteps env (.ctor tag ci lvls args) u) :
    ∃ args', u = .ctor tag ci lvls args' := by
  have aux : ∀ {a b : Tm}, ParSteps env a b →
      ∀ xs, a = .ctor tag ci lvls xs → ∃ ys, b = .ctor tag ci lvls ys := by
    intro a b hab
    induction hab with
    | refl _ => intro xs ha; exact ⟨xs, ha⟩
    | step hs _ ih =>
      intro xs ha; rw [ha] at hs
      cases hs with | ctor _ _ _ _ => exact ih _ rfl
  exact aux h args rfl

/-- Conversion injectivity corollaries (from `betaZetaIotaDiamond`). -/
theorem convSortInj {env : IndEnv} {l₁ l₂ : XingLevel}
    (h : Conv env (.sort l₁) (.sort l₂)) : l₁ = l₂ := by
  have ⟨c, h1, h2⟩ := h
  exact sortLvlInj ((parStepsSortInv h1).symm.trans (parStepsSortInv h2))

theorem convPiInj {env : IndEnv} {A₁ A₂ B₁ B₂ : Tm}
    (h : Conv env (.pi A₁ B₁) (.pi A₂ B₂)) : Conv env A₁ A₂ ∧ Conv env B₁ B₂ := by
  have ⟨c, h1, h2⟩ := h
  have ⟨A₁', B₁', he1, hA1, hB1⟩ := parStepsPiInv h1
  have ⟨A₂', B₂', he2, hA2, hB2⟩ := parStepsPiInv h2
  have hp : Tm.pi A₁' B₁' = Tm.pi A₂' B₂' := he1.symm.trans he2
  rw [piDomInj hp] at hA1
  rw [piCodInj hp] at hB1
  exact ⟨⟨A₂', hA1, hA2⟩, ⟨B₂', hB1, hB2⟩⟩

theorem convIndInj {env : IndEnv} {t₁ t₂ : Nat} {l₁ l₂ : List XingLevel}
    (h : Conv env (.ind t₁ l₁) (.ind t₂ l₂)) : t₁ = t₂ ∧ l₁ = l₂ := by
  have ⟨c, h1, h2⟩ := h
  have heq : Tm.ind t₁ l₁ = Tm.ind t₂ l₂ := (parStepsIndInv h1).symm.trans (parStepsIndInv h2)
  exact ⟨indTagInj heq, indLvlsInj heq⟩

theorem convCtorInj {env : IndEnv} {t₁ t₂ c₁ c₂ : Nat} {l₁ l₂ : List XingLevel}
    {a₁ a₂ : List Tm} (h : Conv env (.ctor t₁ c₁ l₁ a₁) (.ctor t₂ c₂ l₂ a₂)) :
    t₁ = t₂ ∧ c₁ = c₂ ∧ l₁ = l₂ := by
  have ⟨c, h1, h2⟩ := h
  have ⟨_, he1⟩ := parStepsCtorInv h1
  have ⟨_, he2⟩ := parStepsCtorInv h2
  have heq := he1.symm.trans he2
  exact ⟨ctorTagInj heq, ctorIdxInj heq, ctorLvlsInj heq⟩

theorem convAppCong {env : IndEnv} {f f' a a' : Tm}
    (hf : Conv env f f') (ha : Conv env a a') : Conv env (.app f a) (.app f' a') := by
  have ⟨fc, hf1, hf2⟩ := hf
  have ⟨ac, ha1, ha2⟩ := ha
  have liftFun : ∀ {x y : Tm}, ParSteps env x y → ∀ z, ParSteps env (.app x z) (.app y z) := by
    intro x y hxy z
    induction hxy with
    | refl _ => exact ParSteps.refl _
    | step hs _ ih => exact ParSteps.step (ParStep.app hs (parStepRefl env z)) ih
  have liftArg : ∀ {x y : Tm}, ParSteps env x y → ∀ f0, ParSteps env (.app f0 x) (.app f0 y) := by
    intro x y hxy f0
    induction hxy with
    | refl _ => exact ParSteps.refl _
    | step hs _ ih => exact ParSteps.step (ParStep.app (parStepRefl env f0) hs) ih
  exact ⟨.app fc ac, parStepsTrans (liftFun hf1 a) (liftArg ha1 fc),
                     parStepsTrans (liftFun hf2 a') (liftArg ha2 fc)⟩

theorem convShift {env : IndEnv} (henv : EnvWf env) (d c : Nat) {a b : Tm}
    (h : Conv env a b) : Conv env (shift d c a) (shift d c b) := by
  have lift : ∀ {x y : Tm}, ParSteps env x y → ParSteps env (shift d c x) (shift d c y) := by
    intro x y hxy
    induction hxy with
    | refl _ => exact ParSteps.refl _
    | step hs _ ih => exact ParSteps.step (parStepShift henv d c hs) ih
  have ⟨m, h1, h2⟩ := h
  exact ⟨shift d c m, lift h1, lift h2⟩

theorem convSubst {env : IndEnv} (henv : EnvWf env) (j : Nat) {s s' a b : Tm}
    (hs : Conv env s s') (hab : Conv env a b) :
    Conv env (substAt j s a) (substAt j s' b) := by
  have liftS : ∀ {x y : Tm}, ParSteps env x y → ∀ t, ParSteps env (substAt j x t) (substAt j y t) := by
    intro x y hxy t
    induction hxy with
    | refl _ => exact ParSteps.refl _
    | step hstep _ ih => exact ParSteps.step (parStepSubst henv j hstep (parStepRefl env t)) ih
  have liftT : ∀ {x y : Tm}, ParSteps env x y → ∀ u, ParSteps env (substAt j u x) (substAt j u y) := by
    intro x y hxy u
    induction hxy with
    | refl _ => exact ParSteps.refl _
    | step hstep _ ih => exact ParSteps.step (parStepSubst henv j (parStepRefl env u) hstep) ih
  have ⟨sc, hs1, hs2⟩ := hs
  have ⟨ac, ha1, ha2⟩ := hab
  exact ⟨substAt j sc ac, parStepsTrans (liftS hs1 a) (liftT ha1 sc),
                         parStepsTrans (liftS hs2 b) (liftT ha2 sc)⟩

theorem convInstUniv {env : IndEnv} (uArgs : List XingLevel) {a b : Tm}
    (h : Conv env a b) : Conv env (instUnivTm uArgs a) (instUnivTm uArgs b) := by
  have lift : ∀ {x y : Tm}, ParSteps env x y → ParSteps env (instUnivTm uArgs x) (instUnivTm uArgs y) := by
    intro x y hxy
    induction hxy with
    | refl _ => exact ParSteps.refl _
    | step hs _ ih => exact ParSteps.step (parStepInstUniv uArgs hs) ih
  have ⟨m, h1, h2⟩ := h
  exact ⟨instUnivTm uArgs m, lift h1, lift h2⟩

/-! ## 5. Dependent Typing, Large-Elim Gating, Subject Reduction & Universe Instantiation -/

/-- Type of a single constructor field instantiated at universe levels `lvls`. -/
def fieldTm (tag : Nat) (lvls : List XingLevel) : FieldSpec → Tm
  | .nonRec ty _ => instUnivTm lvls ty
  | .directRec => .ind tag lvls
  | .posArrow doms _ => mkPis (instUnivList lvls doms) (.ind tag lvls)

/-- Universe level of a single constructor field instantiated at `lvls`. -/
def fieldLvl (entryLvl : XingLevel) (lvls : List XingLevel) : FieldSpec → XingLevel
  | .nonRec _ l => instLevel lvls l
  | .directRec => instLevel lvls entryLvl
  | .posArrow _ dlvls =>
    dlvls.foldr (fun d acc => .imax (instLevel lvls d) acc) (instLevel lvls entryLvl)

/-- Recursive IH domain for field argument `x` under motive `motive`. -/
def ihDomain (motive : Tm) (tag : Nat) (lvls : List XingLevel) (f : FieldSpec) (x : Tm) : Option Tm :=
  match f with
  | .nonRec _ _ => none
  | .directRec => some (.app motive x)
  | .posArrow doms _ =>
    let k := doms.length
    some (mkPis (instUnivList lvls doms)
      (.app (shift k 0 motive) (mkApps (shift k 0 x) (revVars k))))

/-- Shift the term component of a list of `(FieldSpec, Tm)` pairs. -/
def shiftPairs (d c : Nat) : List (FieldSpec × Tm) → List (FieldSpec × Tm)
  | [] => []
  | (f, x) :: rest => (f, shift d c x) :: shiftPairs d c rest

/-- Substitute into the term component of a list of `(FieldSpec, Tm)` pairs. -/
def substPairs (j : Nat) (s : Tm) : List (FieldSpec × Tm) → List (FieldSpec × Tm)
  | [] => []
  | (f, x) :: rest => (f, substAt j s x) :: substPairs j s rest

/-- Universe-instantiate the term component of a list of `(FieldSpec, Tm)` pairs. -/
def instUnivPairs (uArgs : List XingLevel) : List (FieldSpec × Tm) → List (FieldSpec × Tm)
  | [] => []
  | (f, x) :: rest => (f, instUnivTm uArgs x) :: instUnivPairs uArgs rest

theorem shiftPairsLen (d c : Nat) :
    ∀ ps : List (FieldSpec × Tm), (shiftPairs d c ps).length = ps.length
  | [] => rfl
  | (_, _) :: ps => congrArg Nat.succ (shiftPairsLen d c ps)

/-- Purely structural helper for `mkIhPis` (zero `WellFounded.fix`, zero `Quot.sound`). -/
private def mkIhPisGo (tag : Nat) (lvls : List XingLevel) :
    Nat → Tm → List (FieldSpec × Tm) → Tm → Tm
  | 0, _, _, ret => ret
  | _ + 1, _, [], ret => ret
  | n + 1, motive, (f, x) :: rest, ret =>
    match ihDomain motive tag lvls f x with
    | none => mkIhPisGo tag lvls n motive rest ret
    | some dom => .pi dom (mkIhPisGo tag lvls n (shift 1 0 motive) (shiftPairs 1 0 rest) (shift 1 0 ret))

/-- Build nested Π-binders for all recursive inductive hypotheses. -/
def mkIhPis (tag : Nat) (lvls : List XingLevel) (motive : Tm)
    (ps : List (FieldSpec × Tm)) (ret : Tm) : Tm :=
  mkIhPisGo tag lvls ps.length motive ps ret

theorem mkIhPisNil (tag : Nat) (lvls : List XingLevel) (motive ret : Tm) :
    mkIhPis tag lvls motive [] ret = ret := rfl

theorem mkIhPisCons (tag : Nat) (lvls : List XingLevel) (motive : Tm)
    (f : FieldSpec) (x : Tm) (rest : List (FieldSpec × Tm)) (ret : Tm) :
    mkIhPis tag lvls motive ((f, x) :: rest) ret =
    (match ihDomain motive tag lvls f x with
      | none => mkIhPis tag lvls motive rest ret
      | some dom => .pi dom (mkIhPis tag lvls (shift 1 0 motive) (shiftPairs 1 0 rest) (shift 1 0 ret))) := by
  unfold mkIhPis
  dsimp only [List.length, mkIhPisGo]
  cases ihDomain motive tag lvls f x with
  | none => rfl
  | some dom =>
    rw [shiftPairsLen]

/-- Auxiliary telescope builder for dependent minor premise types. -/
def mkMinorTypeAux (tag ci : Nat) (lvls : List XingLevel) (motive : Tm)
    (acc : List (FieldSpec × Tm)) : List FieldSpec → Tm
  | [] =>
    let pairs := acc.reverse
    mkIhPis tag lvls motive pairs (.app motive (.ctor tag ci lvls (pairs.map Prod.snd)))
  | f :: fs =>
    .pi (fieldTm tag lvls f)
      (mkMinorTypeAux tag ci lvls (shift 1 0 motive) ((f, .var 0) :: shiftPairs 1 0 acc) fs)

/-- Dependent minor premise type for constructor `ci` of inductive `tag`:
    `Π (fields), Π (ihs for recursive fields), motive (ctor tag ci lvls fields)`. -/
def minorType (tag ci : Nat) (lvls : List XingLevel) (motive : Tm) (fields : List FieldSpec) : Tm :=
  mkMinorTypeAux tag ci lvls motive [] fields

/-- Gate on the motive level, given the entry's `largeElim` flag. Rust computes that flag from
    the declaration; here it is supplied with the entry, and `EnvUnivWf` states when it may be set. -/
def allowsMotive (entry : IndEntry) (motiveLvl : XingLevel) : Prop :=
  entry.largeElim = true ∨ levelIsAlwaysZero motiveLvl

theorem allowsMotiveInstUniv (entry : IndEntry) (uArgs : List XingLevel) {ml : XingLevel}
    (h : allowsMotive entry ml) : allowsMotive entry (instLevel uArgs ml) :=
  match h with
  | Or.inl hTrue => Or.inl hTrue
  | Or.inr hZero => Or.inr (instLevelZeroPreserved uArgs hZero)

/-- Exact helper equations for `shiftPairs`, `substPairs`, `ihDomain`, `mkIhPis`, `mkMinorTypeAux`. -/
theorem shiftPairsAdd (d₁ d₂ c : Nat) :
    ∀ ps : List (FieldSpec × Tm),
      shiftPairs d₂ c (shiftPairs d₁ c ps) = shiftPairs (d₁ + d₂) c ps
  | [] => rfl
  | (f, x) :: ps => congr2 List.cons (congrArg (Prod.mk f) (shiftAdd d₁ d₂ c x)) (shiftPairsAdd d₁ d₂ c ps)

theorem shiftPairsShift (d₁ d₂ c₁ c₂ : Nat) (hle : c₁ ≤ c₂) :
    ∀ ps : List (FieldSpec × Tm),
      shiftPairs d₂ (c₂ + d₁) (shiftPairs d₁ c₁ ps) = shiftPairs d₁ c₁ (shiftPairs d₂ c₂ ps)
  | [] => rfl
  | (f, x) :: ps =>
    congr2 List.cons (congrArg (Prod.mk f) (shiftShift d₁ d₂ c₁ c₂ hle x))
      (shiftPairsShift d₁ d₂ c₁ c₂ hle ps)

theorem substPairsShiftCancel (j : Nat) (s : Tm) :
    ∀ ps : List (FieldSpec × Tm), substPairs j s (shiftPairs 1 j ps) = ps
  | [] => rfl
  | (f, x) :: ps =>
    congr2 List.cons (congrArg (Prod.mk f) (substShiftCancel j s x)) (substPairsShiftCancel j s ps)

theorem shiftPairsSubstGe (d j c : Nat) (hle : j ≤ c) (s : Tm) :
    ∀ ps : List (FieldSpec × Tm),
      shiftPairs d c (substPairs j s ps) = substPairs j (shift d c s) (shiftPairs d (c + 1) ps)
  | [] => rfl
  | (f, x) :: ps =>
    congr2 List.cons (congrArg (Prod.mk f) (shiftSubstGe d j c hle s x))
      (shiftPairsSubstGe d j c hle s ps)

theorem shiftPairsSubstLe (d c j : Nat) (hle : c ≤ j) (s : Tm) :
    ∀ ps : List (FieldSpec × Tm),
      shiftPairs d c (substPairs j s ps) = substPairs (j + d) (shift d c s) (shiftPairs d c ps)
  | [] => rfl
  | (f, x) :: ps =>
    congr2 List.cons (congrArg (Prod.mk f) (shiftSubstLe d c j hle s x))
      (shiftPairsSubstLe d c j hle s ps)

theorem instUnivShiftPairs (uArgs : List XingLevel) (d c : Nat) :
    ∀ ps : List (FieldSpec × Tm),
      instUnivPairs uArgs (shiftPairs d c ps) = shiftPairs d c (instUnivPairs uArgs ps)
  | [] => rfl
  | (f, x) :: ps =>
    congr2 List.cons (congrArg (Prod.mk f) (instUnivShift uArgs d c x))
      (instUnivShiftPairs uArgs d c ps)

theorem shiftPairsMapSnd (d c : Nat) :
    ∀ ps : List (FieldSpec × Tm),
      (shiftPairs d c ps).map Prod.snd = shiftList d c (ps.map Prod.snd)
  | [] => rfl
  | (_, _) :: ps => congrArg (List.cons _) (shiftPairsMapSnd d c ps)

theorem substPairsMapSnd (j : Nat) (s : Tm) :
    ∀ ps : List (FieldSpec × Tm),
      (substPairs j s ps).map Prod.snd = substAtList j s (ps.map Prod.snd)
  | [] => rfl
  | (_, _) :: ps => congrArg (List.cons _) (substPairsMapSnd j s ps)

theorem instUnivPairsMapSnd (uArgs : List XingLevel) :
    ∀ ps : List (FieldSpec × Tm),
      (instUnivPairs uArgs ps).map Prod.snd = instUnivList uArgs (ps.map Prod.snd)
  | [] => rfl
  | (_, _) :: ps => congrArg (List.cons _) (instUnivPairsMapSnd uArgs ps)

theorem shiftPairsAppend (d c : Nat) :
    ∀ ps qs : List (FieldSpec × Tm),
      shiftPairs d c (ps ++ qs) = shiftPairs d c ps ++ shiftPairs d c qs
  | [], _ => rfl
  | _ :: ps, qs => congrArg (List.cons _) (shiftPairsAppend d c ps qs)

theorem substPairsAppend (j : Nat) (s : Tm) :
    ∀ ps qs : List (FieldSpec × Tm),
      substPairs j s (ps ++ qs) = substPairs j s ps ++ substPairs j s qs
  | [], _ => rfl
  | _ :: ps, qs => congrArg (List.cons _) (substPairsAppend j s ps qs)

theorem instUnivPairsAppend (uArgs : List XingLevel) :
    ∀ ps qs : List (FieldSpec × Tm),
      instUnivPairs uArgs (ps ++ qs) = instUnivPairs uArgs ps ++ instUnivPairs uArgs qs
  | [], _ => rfl
  | _ :: ps, qs => congrArg (List.cons _) (instUnivPairsAppend uArgs ps qs)

theorem shiftPairsReverse (d c : Nat) :
    ∀ ps : List (FieldSpec × Tm),
      shiftPairs d c ps.reverse = (shiftPairs d c ps).reverse
  | [] => rfl
  | (f, x) :: ps => by
    change shiftPairs d c ((f, x) :: ps).reverse = ((f, shift d c x) :: shiftPairs d c ps).reverse
    rw [listReverseConsClean, listReverseConsClean, shiftPairsAppend, shiftPairsReverse d c ps]
    rfl

theorem substPairsReverse (j : Nat) (s : Tm) :
    ∀ ps : List (FieldSpec × Tm),
      substPairs j s ps.reverse = (substPairs j s ps).reverse
  | [] => rfl
  | (f, x) :: ps => by
    change substPairs j s ((f, x) :: ps).reverse = ((f, substAt j s x) :: substPairs j s ps).reverse
    rw [listReverseConsClean, listReverseConsClean, substPairsAppend, substPairsReverse j s ps]
    rfl

theorem instUnivPairsReverse (uArgs : List XingLevel) :
    ∀ ps : List (FieldSpec × Tm),
      instUnivPairs uArgs ps.reverse = (instUnivPairs uArgs ps).reverse
  | [] => rfl
  | (f, x) :: ps => by
    change instUnivPairs uArgs ((f, x) :: ps).reverse =
      ((f, instUnivTm uArgs x) :: instUnivPairs uArgs ps).reverse
    rw [listReverseConsClean, listReverseConsClean, instUnivPairsAppend, instUnivPairsReverse uArgs ps]
    rfl

theorem shiftFieldTmClosed (d c tag : Nat) (lvls : List XingLevel) (f : FieldSpec)
    (hcl : fieldSpecClosed f = true) :
    shift d c (fieldTm tag lvls f) = fieldTm tag lvls f := by
  cases f with
  | nonRec ty _ =>
    exact shiftClosedEq d c (instUnivTm lvls ty)
      (isClosedAtMono (Nat.zero_le c) _ (instUnivClosed lvls 0 ty hcl))
  | directRec => rfl
  | posArrow doms _ =>
    rw [fieldTm, shiftMkPisClosed d (instUnivList lvls doms) c _
        (isClosedAtMonoList (Nat.zero_le c) _ (instUnivClosedList lvls 0 doms hcl))]
    rfl

theorem substFieldTmClosed (j : Nat) (s : Tm) (tag : Nat) (lvls : List XingLevel) (f : FieldSpec)
    (hcl : fieldSpecClosed f = true) :
    substAt j s (fieldTm tag lvls f) = fieldTm tag lvls f := by
  cases f with
  | nonRec ty _ =>
    exact substClosedEq s j (instUnivTm lvls ty)
      (isClosedAtMono (Nat.zero_le j) _ (instUnivClosed lvls 0 ty hcl))
  | directRec => rfl
  | posArrow doms _ =>
    rw [fieldTm, substMkPisClosed s (instUnivList lvls doms) j _
        (isClosedAtMonoList (Nat.zero_le j) _ (instUnivClosedList lvls 0 doms hcl))]
    rfl

theorem instUnivFieldTm (uArgs : List XingLevel) (tag : Nat) (lvls : List XingLevel) (f : FieldSpec) :
    instUnivTm uArgs (fieldTm tag lvls f) = fieldTm tag (lvls.map (instLevel uArgs)) f := by
  cases f with
  | nonRec ty _ => exact instUnivComp uArgs lvls ty
  | directRec => rfl
  | posArrow doms _ =>
    show instUnivTm uArgs (mkPis (instUnivList lvls doms) (.ind tag lvls)) =
      mkPis (instUnivList (lvls.map (instLevel uArgs)) doms) (.ind tag (lvls.map (instLevel uArgs)))
    rw [instUnivMkPis, instUnivCompList]
    rfl

theorem shiftIhDomainClosed (d c : Nat) (motive : Tm) (tag : Nat) (lvls : List XingLevel)
    (f : FieldSpec) (x : Tm) (hcl : fieldSpecClosed f = true) :
    (match ihDomain motive tag lvls f x with
      | none => none
      | some dom => some (shift d c dom)) =
    ihDomain (shift d c motive) tag lvls f (shift d c x) := by
  cases f with
  | nonRec _ _ => rfl
  | directRec => rfl
  | posArrow doms _ =>
    let k := doms.length
    have hdoms : isClosedAtList c (instUnivList lvls doms) = true :=
      isClosedAtMonoList (Nat.zero_le c) _ (instUnivClosedList lvls 0 doms hcl)
    have hlen : (instUnivList lvls doms).length = k := instUnivListLen lvls doms
    have hm : shift d (c + k) (shift k 0 motive) = shift k 0 (shift d c motive) :=
      shiftShift k d 0 c (Nat.zero_le c) motive
    have hx : shift d (c + k) (shift k 0 x) = shift k 0 (shift d c x) :=
      shiftShift k d 0 c (Nat.zero_le c) x
    have hv : shiftList d (c + k) (revVars k) = revVars k := by
      have heq : c + k = k + c := Nat.add_comm c k
      rw [heq]; exact shiftRevVars d k c
    show some (shift d c (mkPis (instUnivList lvls doms)
        (.app (shift k 0 motive) (mkApps (shift k 0 x) (revVars k))))) =
      some (mkPis (instUnivList lvls doms)
        (.app (shift k 0 (shift d c motive)) (mkApps (shift k 0 (shift d c x)) (revVars k))))
    apply congrArg some
    rw [shiftMkPisClosed d (instUnivList lvls doms) c _ hdoms, hlen]
    apply congrArg (mkPis (instUnivList lvls doms))
    change Tm.app (shift d (c + k) (shift k 0 motive))
        (shift d (c + k) (mkApps (shift k 0 x) (revVars k))) = _
    rw [hm, shiftMkApps d (c + k) (shift k 0 x) (revVars k), hx, hv]

theorem substIhDomainClosed (j : Nat) (s motive : Tm) (tag : Nat) (lvls : List XingLevel)
    (f : FieldSpec) (x : Tm) (hcl : fieldSpecClosed f = true) :
    (match ihDomain motive tag lvls f x with
      | none => none
      | some dom => some (substAt j s dom)) =
    ihDomain (substAt j s motive) tag lvls f (substAt j s x) := by
  cases f with
  | nonRec _ _ => rfl
  | directRec => rfl
  | posArrow doms _ =>
    let k := doms.length
    have hdoms : isClosedAtList j (instUnivList lvls doms) = true :=
      isClosedAtMonoList (Nat.zero_le j) _ (instUnivClosedList lvls 0 doms hcl)
    have hlen : (instUnivList lvls doms).length = k := instUnivListLen lvls doms
    have hm : substAt (j + k) (shift k 0 s) (shift k 0 motive) = shift k 0 (substAt j s motive) :=
      (shiftSubstLe k 0 j (Nat.zero_le j) s motive).symm
    have hx : substAt (j + k) (shift k 0 s) (shift k 0 x) = shift k 0 (substAt j s x) :=
      (shiftSubstLe k 0 j (Nat.zero_le j) s x).symm
    have hv : substAtList (j + k) (shift k 0 s) (revVars k) = revVars k := by
      have heq : j + k = k + j := Nat.add_comm j k
      rw [heq]; exact substRevVars (shift k 0 s) k j
    show some (substAt j s (mkPis (instUnivList lvls doms)
        (.app (shift k 0 motive) (mkApps (shift k 0 x) (revVars k))))) =
      some (mkPis (instUnivList lvls doms)
        (.app (shift k 0 (substAt j s motive)) (mkApps (shift k 0 (substAt j s x)) (revVars k))))
    apply congrArg some
    rw [substMkPisClosed s (instUnivList lvls doms) j _ hdoms, hlen]
    apply congrArg (mkPis (instUnivList lvls doms))
    change Tm.app (substAt (j + k) (shift k 0 s) (shift k 0 motive))
        (substAt (j + k) (shift k 0 s) (mkApps (shift k 0 x) (revVars k))) = _
    rw [hm, substMkApps (j + k) (shift k 0 s) (shift k 0 x) (revVars k), hx, hv]

theorem instUnivIhDomain (uArgs : List XingLevel) (motive : Tm) (tag : Nat)
    (lvls : List XingLevel) (f : FieldSpec) (x : Tm) :
    (match ihDomain motive tag lvls f x with
      | none => none
      | some dom => some (instUnivTm uArgs dom)) =
    ihDomain (instUnivTm uArgs motive) tag (lvls.map (instLevel uArgs)) f (instUnivTm uArgs x) := by
  cases f with
  | nonRec _ _ => rfl
  | directRec => rfl
  | posArrow doms _ =>
    let k := doms.length
    show some (instUnivTm uArgs (mkPis (instUnivList lvls doms)
        (.app (shift k 0 motive) (mkApps (shift k 0 x) (revVars k))))) =
      some (mkPis (instUnivList (lvls.map (instLevel uArgs)) doms)
        (.app (shift k 0 (instUnivTm uArgs motive))
          (mkApps (shift k 0 (instUnivTm uArgs x)) (revVars k))))
    apply congrArg some
    rw [instUnivMkPis, instUnivCompList]
    apply congrArg (mkPis (instUnivList (lvls.map (instLevel uArgs)) doms))
    change Tm.app (instUnivTm uArgs (shift k 0 motive))
        (instUnivTm uArgs (mkApps (shift k 0 x) (revVars k))) = _
    rw [instUnivShift uArgs k 0 motive, instUnivMkApps,
        instUnivShift uArgs k 0 x, instUnivRevVars]

def pairsFieldsClosed : List (FieldSpec × Tm) → Bool
  | [] => true
  | (f, _) :: rest => fieldSpecClosed f && pairsFieldsClosed rest

theorem pairsFieldsClosedShift (d c : Nat) :
    ∀ ps : List (FieldSpec × Tm), pairsFieldsClosed (shiftPairs d c ps) = pairsFieldsClosed ps
  | [] => rfl
  | (f, _) :: ps => congrArg (Bool.and (fieldSpecClosed f)) (pairsFieldsClosedShift d c ps)

theorem pairsFieldsClosedAppend :
    ∀ ps qs : List (FieldSpec × Tm),
      pairsFieldsClosed (ps ++ qs) = (pairsFieldsClosed ps && pairsFieldsClosed qs)
  | [], _ => rfl
  | (f, _) :: ps, qs => by
    show (fieldSpecClosed f && pairsFieldsClosed (ps ++ qs)) =
      ((fieldSpecClosed f && pairsFieldsClosed ps) && pairsFieldsClosed qs)
    rw [pairsFieldsClosedAppend ps qs]
    cases fieldSpecClosed f <;> cases pairsFieldsClosed ps <;> cases pairsFieldsClosed qs <;> rfl

theorem pairsFieldsClosedReverse :
    ∀ ps : List (FieldSpec × Tm), pairsFieldsClosed ps.reverse = pairsFieldsClosed ps
  | [] => rfl
  | (f, x) :: ps => by
    rw [listReverseConsClean, pairsFieldsClosedAppend, pairsFieldsClosedReverse ps]
    show (pairsFieldsClosed ps && (fieldSpecClosed f && true)) = (fieldSpecClosed f && pairsFieldsClosed ps)
    cases fieldSpecClosed f <;> cases pairsFieldsClosed ps <;> rfl

theorem substPairsLen (j : Nat) (s : Tm) :
    ∀ ps : List (FieldSpec × Tm), (substPairs j s ps).length = ps.length
  | [] => rfl
  | (_, _) :: ps => congrArg Nat.succ (substPairsLen j s ps)

theorem instUnivPairsLen (uArgs : List XingLevel) :
    ∀ ps : List (FieldSpec × Tm), (instUnivPairs uArgs ps).length = ps.length
  | [] => rfl
  | (_, _) :: ps => congrArg Nat.succ (instUnivPairsLen uArgs ps)

private theorem shiftMkIhPisGo (d c tag : Nat) (lvls : List XingLevel) :
    ∀ (n : Nat) (motive : Tm) (ps : List (FieldSpec × Tm)) (ret : Tm),
      pairsFieldsClosed ps = true →
      shift d c (mkIhPisGo tag lvls n motive ps ret) =
      mkIhPisGo tag lvls n (shift d c motive) (shiftPairs d c ps) (shift d c ret)
  | 0, _, _, _, _ => rfl
  | _ + 1, _, [], _, _ => rfl
  | n + 1, motive, (f, x) :: rest, ret, h => by
    have ⟨hf, hrest⟩ := boolAndTrue h
    have hdom := shiftIhDomainClosed d c motive tag lvls f x hf
    dsimp only [mkIhPisGo, shiftPairs]
    cases hd1 : ihDomain motive tag lvls f x with
    | none =>
      rw [hd1] at hdom
      rw [← hdom]
      exact shiftMkIhPisGo d c tag lvls n motive rest ret hrest
    | some dom =>
      rw [hd1] at hdom
      have hm : shift d (c + 1) (shift 1 0 motive) = shift 1 0 (shift d c motive) :=
        shiftShift 1 d 0 c (Nat.zero_le c) motive
      have hps : shiftPairs d (c + 1) (shiftPairs 1 0 rest) =
          shiftPairs 1 0 (shiftPairs d c rest) :=
        shiftPairsShift 1 d 0 c (Nat.zero_le c) rest
      have hr : shift d (c + 1) (shift 1 0 ret) = shift 1 0 (shift d c ret) :=
        shiftShift 1 d 0 c (Nat.zero_le c) ret
      have hrest' : pairsFieldsClosed (shiftPairs 1 0 rest) = true := by
        rw [pairsFieldsClosedShift]; exact hrest
      rw [← hdom]
      show Tm.pi (shift d c dom)
          (shift d (c + 1) (mkIhPisGo tag lvls n (shift 1 0 motive) (shiftPairs 1 0 rest) (shift 1 0 ret))) =
        Tm.pi (shift d c dom)
          (mkIhPisGo tag lvls n (shift 1 0 (shift d c motive))
            (shiftPairs 1 0 (shiftPairs d c rest)) (shift 1 0 (shift d c ret)))
      rw [shiftMkIhPisGo d (c + 1) tag lvls n (shift 1 0 motive) (shiftPairs 1 0 rest) (shift 1 0 ret) hrest',
          hm, hps, hr]

theorem shiftMkIhPisClosed (d c tag : Nat) (lvls : List XingLevel) (motive : Tm)
    (ps : List (FieldSpec × Tm)) (ret : Tm) (h : pairsFieldsClosed ps = true) :
    shift d c (mkIhPis tag lvls motive ps ret) =
    mkIhPis tag lvls (shift d c motive) (shiftPairs d c ps) (shift d c ret) := by
  unfold mkIhPis
  rw [shiftPairsLen]
  exact shiftMkIhPisGo d c tag lvls ps.length motive ps ret h

private theorem substMkIhPisGo (j : Nat) (s : Tm) (tag : Nat) (lvls : List XingLevel) :
    ∀ (n : Nat) (motive : Tm) (ps : List (FieldSpec × Tm)) (ret : Tm),
      pairsFieldsClosed ps = true →
      substAt j s (mkIhPisGo tag lvls n motive ps ret) =
      mkIhPisGo tag lvls n (substAt j s motive) (substPairs j s ps) (substAt j s ret)
  | 0, _, _, _, _ => rfl
  | _ + 1, _, [], _, _ => rfl
  | n + 1, motive, (f, x) :: rest, ret, h => by
    have ⟨hf, hrest⟩ := boolAndTrue h
    have hdom := substIhDomainClosed j s motive tag lvls f x hf
    dsimp only [mkIhPisGo, substPairs]
    cases hd1 : ihDomain motive tag lvls f x with
    | none =>
      rw [hd1] at hdom
      rw [← hdom]
      exact substMkIhPisGo j s tag lvls n motive rest ret hrest
    | some dom =>
      rw [hd1] at hdom
      have hm : substAt (j + 1) (shift 1 0 s) (shift 1 0 motive) = shift 1 0 (substAt j s motive) :=
        (shiftSubstLe 1 0 j (Nat.zero_le j) s motive).symm
      have hps : substPairs (j + 1) (shift 1 0 s) (shiftPairs 1 0 rest) =
          shiftPairs 1 0 (substPairs j s rest) :=
        (shiftPairsSubstLe 1 0 j (Nat.zero_le j) s rest).symm
      have hr : substAt (j + 1) (shift 1 0 s) (shift 1 0 ret) = shift 1 0 (substAt j s ret) :=
        (shiftSubstLe 1 0 j (Nat.zero_le j) s ret).symm
      have hrest' : pairsFieldsClosed (shiftPairs 1 0 rest) = true := by
        rw [pairsFieldsClosedShift]; exact hrest
      rw [← hdom]
      show Tm.pi (substAt j s dom)
          (substAt (j + 1) (shift 1 0 s)
            (mkIhPisGo tag lvls n (shift 1 0 motive) (shiftPairs 1 0 rest) (shift 1 0 ret))) =
        Tm.pi (substAt j s dom)
          (mkIhPisGo tag lvls n (shift 1 0 (substAt j s motive))
            (shiftPairs 1 0 (substPairs j s rest)) (shift 1 0 (substAt j s ret)))
      rw [substMkIhPisGo (j + 1) (shift 1 0 s) tag lvls n (shift 1 0 motive) (shiftPairs 1 0 rest) (shift 1 0 ret) hrest',
          hm, hps, hr]

theorem substMkIhPisClosed (j : Nat) (s : Tm) (tag : Nat) (lvls : List XingLevel) (motive : Tm)
    (ps : List (FieldSpec × Tm)) (ret : Tm) (h : pairsFieldsClosed ps = true) :
    substAt j s (mkIhPis tag lvls motive ps ret) =
    mkIhPis tag lvls (substAt j s motive) (substPairs j s ps) (substAt j s ret) := by
  unfold mkIhPis
  rw [substPairsLen]
  exact substMkIhPisGo j s tag lvls ps.length motive ps ret h

private theorem instUnivMkIhPisGo (uArgs : List XingLevel) (tag : Nat) (lvls : List XingLevel) :
    ∀ (n : Nat) (motive : Tm) (ps : List (FieldSpec × Tm)) (ret : Tm),
      instUnivTm uArgs (mkIhPisGo tag lvls n motive ps ret) =
      mkIhPisGo tag (lvls.map (instLevel uArgs)) n (instUnivTm uArgs motive)
        (instUnivPairs uArgs ps) (instUnivTm uArgs ret)
  | 0, _, _, _ => rfl
  | _ + 1, _, [], _ => rfl
  | n + 1, motive, (f, x) :: rest, ret => by
    have hdom := instUnivIhDomain uArgs motive tag lvls f x
    dsimp only [mkIhPisGo, instUnivPairs]
    cases hd1 : ihDomain motive tag lvls f x with
    | none =>
      rw [hd1] at hdom
      rw [← hdom]
      exact instUnivMkIhPisGo uArgs tag lvls n motive rest ret
    | some dom =>
      rw [hd1] at hdom
      rw [← hdom]
      show Tm.pi (instUnivTm uArgs dom)
          (instUnivTm uArgs (mkIhPisGo tag lvls n (shift 1 0 motive) (shiftPairs 1 0 rest) (shift 1 0 ret))) =
        Tm.pi (instUnivTm uArgs dom)
          (mkIhPisGo tag (lvls.map (instLevel uArgs)) n (shift 1 0 (instUnivTm uArgs motive))
            (shiftPairs 1 0 (instUnivPairs uArgs rest)) (shift 1 0 (instUnivTm uArgs ret)))
      rw [instUnivMkIhPisGo uArgs tag lvls n (shift 1 0 motive) (shiftPairs 1 0 rest) (shift 1 0 ret),
          instUnivShift uArgs 1 0 motive, instUnivShiftPairs uArgs 1 0 rest,
          instUnivShift uArgs 1 0 ret]

theorem instUnivMkIhPis (uArgs : List XingLevel) (tag : Nat) (lvls : List XingLevel) (motive : Tm)
    (ps : List (FieldSpec × Tm)) (ret : Tm) :
    instUnivTm uArgs (mkIhPis tag lvls motive ps ret) =
    mkIhPis tag (lvls.map (instLevel uArgs)) (instUnivTm uArgs motive)
      (instUnivPairs uArgs ps) (instUnivTm uArgs ret) := by
  unfold mkIhPis
  rw [instUnivPairsLen]
  exact instUnivMkIhPisGo uArgs tag lvls ps.length motive ps ret

theorem shiftMkMinorTypeAux (d c tag ci : Nat) (lvls : List XingLevel) (motive : Tm) :
    ∀ (fs : List FieldSpec) (acc : List (FieldSpec × Tm)),
      allFieldsClosed fs = true → pairsFieldsClosed acc = true →
      shift d c (mkMinorTypeAux tag ci lvls motive acc fs) =
      mkMinorTypeAux tag ci lvls (shift d c motive) (shiftPairs d c acc) fs
  | [], acc, _, hacc => by
    show shift d c (mkIhPis tag lvls motive acc.reverse
        (.app motive (.ctor tag ci lvls (acc.reverse.map Prod.snd)))) =
      mkIhPis tag lvls (shift d c motive) (shiftPairs d c acc).reverse
        (.app (shift d c motive) (.ctor tag ci lvls ((shiftPairs d c acc).reverse.map Prod.snd)))
    rw [shiftMkIhPisClosed d c tag lvls motive acc.reverse _
        (by rw [pairsFieldsClosedReverse]; exact hacc)]
    dsimp only [shift]
    rw [shiftPairsReverse, ← shiftPairsMapSnd, ← shiftPairsReverse]
  | f :: fs, acc, hfs, hacc => by
    have ⟨hf, hfs'⟩ := boolAndTrue hfs
    have hvar : shift d (c + 1) (.var 0) = .var 0 := by
      change (match natBle (c + 1) 0 with | true => Tm.var (0 + d) | false => Tm.var 0) = Tm.var 0
      rfl
    have hdom := shiftFieldTmClosed d c tag lvls f hf
    have hacc' : pairsFieldsClosed ((f, .var 0) :: shiftPairs 1 0 acc) = true :=
      boolAndIntro hf (by rw [pairsFieldsClosedShift]; exact hacc)
    have hm : shift d (c + 1) (shift 1 0 motive) = shift 1 0 (shift d c motive) :=
      shiftShift 1 d 0 c (Nat.zero_le c) motive
    have hps : shiftPairs d (c + 1) (shiftPairs 1 0 acc) = shiftPairs 1 0 (shiftPairs d c acc) :=
      shiftPairsShift 1 d 0 c (Nat.zero_le c) acc
    show Tm.pi (shift d c (fieldTm tag lvls f))
        (shift d (c + 1) (mkMinorTypeAux tag ci lvls (shift 1 0 motive)
          ((f, .var 0) :: shiftPairs 1 0 acc) fs)) =
      Tm.pi (fieldTm tag lvls f)
        (mkMinorTypeAux tag ci lvls (shift 1 0 (shift d c motive))
          ((f, .var 0) :: shiftPairs 1 0 (shiftPairs d c acc)) fs)
    rw [hdom, shiftMkMinorTypeAux d (c + 1) tag ci lvls (shift 1 0 motive) fs
        ((f, .var 0) :: shiftPairs 1 0 acc) hfs' hacc', hm]
    show Tm.pi _ (mkMinorTypeAux tag ci lvls (shift 1 0 (shift d c motive))
        ((f, shift d (c + 1) (.var 0)) :: shiftPairs d (c + 1) (shiftPairs 1 0 acc)) fs) = _
    rw [hvar, hps]

theorem substMkMinorTypeAux (j : Nat) (s : Tm) (tag ci : Nat) (lvls : List XingLevel) (motive : Tm) :
    ∀ (fs : List FieldSpec) (acc : List (FieldSpec × Tm)),
      allFieldsClosed fs = true → pairsFieldsClosed acc = true →
      substAt j s (mkMinorTypeAux tag ci lvls motive acc fs) =
      mkMinorTypeAux tag ci lvls (substAt j s motive) (substPairs j s acc) fs
  | [], acc, _, hacc => by
    show substAt j s (mkIhPis tag lvls motive acc.reverse
        (.app motive (.ctor tag ci lvls (acc.reverse.map Prod.snd)))) =
      mkIhPis tag lvls (substAt j s motive) (substPairs j s acc).reverse
        (.app (substAt j s motive) (.ctor tag ci lvls ((substPairs j s acc).reverse.map Prod.snd)))
    rw [substMkIhPisClosed j s tag lvls motive acc.reverse _
        (by rw [pairsFieldsClosedReverse]; exact hacc)]
    dsimp only [substAt]
    rw [substPairsReverse, ← substPairsMapSnd, ← substPairsReverse]
  | f :: fs, acc, hfs, hacc => by
    have ⟨hf, hfs'⟩ := boolAndTrue hfs
    have hvar : substAt (j + 1) (shift 1 0 s) (.var 0) = .var 0 := rfl
    have hdom := substFieldTmClosed j s tag lvls f hf
    have hacc' : pairsFieldsClosed ((f, .var 0) :: shiftPairs 1 0 acc) = true :=
      boolAndIntro hf (by rw [pairsFieldsClosedShift]; exact hacc)
    have hm : substAt (j + 1) (shift 1 0 s) (shift 1 0 motive) = shift 1 0 (substAt j s motive) :=
      (shiftSubstLe 1 0 j (Nat.zero_le j) s motive).symm
    have hps : substPairs (j + 1) (shift 1 0 s) (shiftPairs 1 0 acc) =
        shiftPairs 1 0 (substPairs j s acc) :=
      (shiftPairsSubstLe 1 0 j (Nat.zero_le j) s acc).symm
    show Tm.pi (substAt j s (fieldTm tag lvls f))
        (substAt (j + 1) (shift 1 0 s) (mkMinorTypeAux tag ci lvls (shift 1 0 motive)
          ((f, .var 0) :: shiftPairs 1 0 acc) fs)) =
      Tm.pi (fieldTm tag lvls f)
        (mkMinorTypeAux tag ci lvls (shift 1 0 (substAt j s motive))
          ((f, .var 0) :: shiftPairs 1 0 (substPairs j s acc)) fs)
    rw [hdom, substMkMinorTypeAux (j + 1) (shift 1 0 s) tag ci lvls (shift 1 0 motive) fs
        ((f, .var 0) :: shiftPairs 1 0 acc) hfs' hacc', hm]
    show Tm.pi _ (mkMinorTypeAux tag ci lvls (shift 1 0 (substAt j s motive))
        ((f, substAt (j + 1) (shift 1 0 s) (.var 0)) ::
          substPairs (j + 1) (shift 1 0 s) (shiftPairs 1 0 acc)) fs) = _
    rw [hvar, hps]

theorem instUnivMkMinorTypeAux (uArgs : List XingLevel) (tag ci : Nat) (lvls : List XingLevel)
    (motive : Tm) :
    ∀ (fs : List FieldSpec) (acc : List (FieldSpec × Tm)),
      instUnivTm uArgs (mkMinorTypeAux tag ci lvls motive acc fs) =
      mkMinorTypeAux tag ci (lvls.map (instLevel uArgs)) (instUnivTm uArgs motive)
        (instUnivPairs uArgs acc) fs
  | [], acc => by
    show instUnivTm uArgs (mkIhPis tag lvls motive acc.reverse
        (.app motive (.ctor tag ci lvls (acc.reverse.map Prod.snd)))) =
      mkIhPis tag (lvls.map (instLevel uArgs)) (instUnivTm uArgs motive) (instUnivPairs uArgs acc).reverse
        (.app (instUnivTm uArgs motive)
          (.ctor tag ci (lvls.map (instLevel uArgs)) ((instUnivPairs uArgs acc).reverse.map Prod.snd)))
    rw [instUnivMkIhPis]
    dsimp only [instUnivTm]
    rw [← instUnivPairsMapSnd, instUnivPairsReverse]
  | f :: fs, acc => by
    show Tm.pi (instUnivTm uArgs (fieldTm tag lvls f))
        (instUnivTm uArgs (mkMinorTypeAux tag ci lvls (shift 1 0 motive)
          ((f, .var 0) :: shiftPairs 1 0 acc) fs)) =
      Tm.pi (fieldTm tag (lvls.map (instLevel uArgs)) f)
        (mkMinorTypeAux tag ci (lvls.map (instLevel uArgs)) (shift 1 0 (instUnivTm uArgs motive))
          ((f, .var 0) :: shiftPairs 1 0 (instUnivPairs uArgs acc)) fs)
    rw [instUnivFieldTm,
        instUnivMkMinorTypeAux uArgs tag ci lvls (shift 1 0 motive) fs
          ((f, .var 0) :: shiftPairs 1 0 acc),
        instUnivShift uArgs 1 0 motive]
    show Tm.pi _ (mkMinorTypeAux tag ci (lvls.map (instLevel uArgs))
        (shift 1 0 (instUnivTm uArgs motive))
        ((f, .var 0) :: instUnivPairs uArgs (shiftPairs 1 0 acc)) fs) = _
    rw [instUnivShiftPairs]

/-- Key peeling lemma for ι-reduction: substituting field argument `a` peels one field binder. -/
theorem substMinorPeel (tag ci : Nat) (lvls : List XingLevel) (motive a : Tm)
    (f : FieldSpec) (fs : List FieldSpec) (acc : List (FieldSpec × Tm))
    (hf : fieldSpecClosed f = true) (hfs : allFieldsClosed fs = true)
    (hacc : pairsFieldsClosed acc = true) :
    substAt 0 a (mkMinorTypeAux tag ci lvls (shift 1 0 motive)
      ((f, .var 0) :: shiftPairs 1 0 acc) fs) =
    mkMinorTypeAux tag ci lvls motive ((f, a) :: acc) fs := by
  have hacc' : pairsFieldsClosed ((f, .var 0) :: shiftPairs 1 0 acc) = true :=
    boolAndIntro hf (by rw [pairsFieldsClosedShift]; exact hacc)
  rw [substMkMinorTypeAux 0 a tag ci lvls (shift 1 0 motive) fs
      ((f, .var 0) :: shiftPairs 1 0 acc) hfs hacc',
      substShiftCancel 0 a motive]
  show mkMinorTypeAux tag ci lvls motive ((f, a) :: substPairs 0 a (shiftPairs 1 0 acc)) fs = _
  rw [substPairsShiftCancel 0 a acc]

/-- Key peeling lemma for IH binders: substituting `ih` peels one IH binder. -/
theorem substIhPisPeel (tag : Nat) (lvls : List XingLevel) (motive ih : Tm)
    (rest : List (FieldSpec × Tm)) (ret : Tm) (hrest : pairsFieldsClosed rest = true) :
    substAt 0 ih (mkIhPis tag lvls (shift 1 0 motive) (shiftPairs 1 0 rest) (shift 1 0 ret)) =
    mkIhPis tag lvls motive rest ret := by
  rw [substMkIhPisClosed 0 ih tag lvls (shift 1 0 motive) (shiftPairs 1 0 rest) (shift 1 0 ret)
      (by rw [pairsFieldsClosedShift]; exact hrest),
      substShiftCancel 0 ih motive,
      substPairsShiftCancel 0 ih rest,
      substShiftCancel 0 ih ret]

/-- Context lookup for dependent de Bruijn contexts (shifting bound types on lookup). -/
inductive Lookup : List Tm → Nat → Tm → Prop where
  | here (Γ : List Tm) (A : Tm) : Lookup (A :: Γ) 0 (shift 1 0 A)
  | there (Γ : List Tm) (A B : Tm) (k : Nat) :
      Lookup Γ k A → Lookup (B :: Γ) (k + 1) (shift 1 0 A)

mutual
  /-- Dependent typing judgment for the inductive + λ + Π + let + `Rec` calculus. -/
  inductive HasType (env : IndEnv) : List Tm → Tm → Tm → Prop where
    | var {Γ : List Tm} {k : Nat} {A : Tm} :
        Lookup Γ k A → HasType env Γ (.var k) A
    | sort {Γ : List Tm} (l : XingLevel) :
        HasType env Γ (.sort l) (.sort (.succ l))
    | pi {Γ : List Tm} {A B : Tm} {l₁ l₂ : XingLevel} :
        HasType env Γ A (.sort l₁) →
        HasType env (A :: Γ) B (.sort l₂) →
        HasType env Γ (.pi A B) (.sort (.imax l₁ l₂))
    | lam {Γ : List Tm} {A B body : Tm} {l : XingLevel} :
        HasType env Γ A (.sort l) →
        HasType env (A :: Γ) body B →
        HasType env Γ (.lam A body) (.pi A B)
    | app {Γ : List Tm} {fn arg A B : Tm} :
        HasType env Γ fn (.pi A B) →
        HasType env Γ arg A →
        HasType env Γ (.app fn arg) (substAt 0 arg B)
    | letBind {Γ : List Tm} {ty val body B : Tm} {l : XingLevel} :
        HasType env Γ ty (.sort l) →
        HasType env Γ val ty →
        HasType env (ty :: Γ) body B →
        HasType env Γ (.letBind ty val body) (substAt 0 val B)
    | ind {Γ : List Tm} (tag : Nat) (lvls : List XingLevel) (entry : IndEntry)
          (hentry : env tag = some entry) :
        HasType env Γ (.ind tag lvls) (.sort (instLevel lvls entry.arityLvl))
    | ctor {Γ : List Tm} (tag ci : Nat) (lvls : List XingLevel) (args : List Tm)
           (entry : IndEntry) (spec : CtorSpec)
           (hentry : env tag = some entry)
           (hspec : getCtorSpec entry.ctors ci = some spec)
           (hargs : ArgsHaveType env Γ tag lvls spec.fields args) :
        HasType env Γ (.ctor tag ci lvls args) (.ind tag lvls)
    | recTm {Γ : List Tm} (tag : Nat) (ml : XingLevel) (lvls : List XingLevel)
            (motive : Tm) (minors : List Tm) (major : Tm) (entry : IndEntry)
            (hentry : env tag = some entry)
            (hgate : allowsMotive entry ml)
            (hmotive : HasType env Γ motive (.pi (.ind tag lvls) (.sort ml)))
            (hminors : MinorsHaveType env Γ tag lvls motive 0 entry.ctors minors)
            (hmajor : HasType env Γ major (.ind tag lvls)) :
        HasType env Γ (.recTm tag ml lvls motive minors major) (.app motive major)
    | conv {Γ : List Tm} {t A B : Tm} {l : XingLevel} :
        HasType env Γ t A →
        HasType env Γ B (.sort l) →
        Conv env A B →
        HasType env Γ t B

  /-- Arguments of a constructor match its `FieldSpec` list in order. -/
  inductive ArgsHaveType (env : IndEnv) :
      List Tm → Nat → List XingLevel → List FieldSpec → List Tm → Prop where
    | nil {Γ : List Tm} {tag : Nat} {lvls : List XingLevel} :
        ArgsHaveType env Γ tag lvls [] []
    | cons {Γ : List Tm} {tag : Nat} {lvls : List XingLevel}
           {f : FieldSpec} {fs : List FieldSpec} {a : Tm} {as : List Tm} :
        HasType env Γ a (fieldTm tag lvls f) →
        ArgsHaveType env Γ tag lvls fs as →
        ArgsHaveType env Γ tag lvls (f :: fs) (a :: as)

  /-- Minor premises match the inductive's constructor list starting at index `ci`. -/
  inductive MinorsHaveType (env : IndEnv) :
      List Tm → Nat → List XingLevel → Tm → Nat → List CtorSpec → List Tm → Prop where
    | nil {Γ : List Tm} {tag : Nat} {lvls : List XingLevel} {motive : Tm} (ci : Nat) :
        MinorsHaveType env Γ tag lvls motive ci [] []
    | cons {Γ : List Tm} {tag : Nat} {lvls : List XingLevel} {motive : Tm}
           {ci : Nat} {c : CtorSpec} {cs : List CtorSpec} {m : Tm} {ms : List Tm} :
        HasType env Γ m (minorType tag ci lvls motive c.fields) →
        MinorsHaveType env Γ tag lvls motive (ci + 1) cs ms →
        MinorsHaveType env Γ tag lvls motive ci (c :: cs) (m :: ms)
end

/-- Helper projections on `ArgsHaveType` and `MinorsHaveType`. -/
theorem argsHaveTypeLen {env : IndEnv} :
    ∀ {Γ : List Tm} {tag : Nat} {lvls : List XingLevel} {fs : List FieldSpec} {as : List Tm},
      ArgsHaveType env Γ tag lvls fs as → as.length = fs.length
  | _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, .cons _ has => congrArg Nat.succ (argsHaveTypeLen has)

theorem minorsHaveTypeLen {env : IndEnv} :
    ∀ {Γ : List Tm} {tag : Nat} {lvls : List XingLevel}
      {motive : Tm} {ci : Nat} {cs : List CtorSpec} {ms : List Tm},
      MinorsHaveType env Γ tag lvls motive ci cs ms → ms.length = cs.length
  | _, _, _, _, _, _, _, .nil _ => rfl
  | _, _, _, _, _, _, _, .cons _ hms => congrArg Nat.succ (minorsHaveTypeLen hms)

theorem minorsHaveTypeLookup {env : IndEnv} :
    ∀ {Γ : List Tm} {tag : Nat} {lvls : List XingLevel}
      {motive : Tm} {ci0 : Nat} {cs : List CtorSpec} {ms : List Tm},
      MinorsHaveType env Γ tag lvls motive ci0 cs ms →
      ∀ {offset : Nat} {spec : CtorSpec},
        getCtorSpec cs offset = some spec →
        offset < ms.length ∧
        HasType env Γ (getTmOrSort0 ms offset) (minorType tag (ci0 + offset) lvls motive spec.fields)
  | _, _, _, _, _, _, _, .nil _, _, _, hs => nomatch hs
  | _, _, _, _, _, _, _, .cons (c := c) hm _, 0, spec, hs => by
    have hce : c = spec := Option.some.inj hs
    rw [← hce]
    exact ⟨Nat.succ_pos _, hm⟩
  | _, _, _, _, _, _, _, .cons (ci := ci) _ hms, k + 1, spec, hs => by
    have ⟨hlt, ht⟩ := minorsHaveTypeLookup hms hs
    have hadd : (ci + 1) + k = ci + (k + 1) := by
      calc (ci + 1) + k = ci + (1 + k) := Nat.add_assoc ci 1 k
        _ = ci + (k + 1) := congrArg (Nat.add ci) (Nat.add_comm 1 k)
    rw [hadd] at ht
    exact ⟨Nat.succ_lt_succ hlt, ht⟩

/-! ### Weakening, Substitution, Context Conversion, and Universe Instantiation -/

private def shiftIdx (c k : Nat) : Nat :=
  match natBle c k with
  | true => k + 1
  | false => k

private theorem shiftVarEq (c k : Nat) : shift 1 c (.var k) = .var (shiftIdx c k) := by
  unfold shift shiftIdx
  cases natBle c k <;> rfl

private theorem lookupZeroInv {B T : Tm} {rest : List Tm}
    (h : Lookup (B :: rest) 0 T) : T = shift 1 0 B := by
  cases h; rfl

private theorem lookupSuccInv {B T : Tm} {rest : List Tm} {k : Nat}
    (h : Lookup (B :: rest) (k + 1) T) : ∃ T₀, T = shift 1 0 T₀ ∧ Lookup rest k T₀ :=
  let aux : ∀ {Γ : List Tm} {n : Nat} {U : Tm},
      Lookup Γ n U → Γ = B :: rest → n = k + 1 →
      ∃ T₀, U = shift 1 0 T₀ ∧ Lookup rest k T₀ := fun hL hΓ hn =>
    match hL with
    | .here _ _ => Nat.noConfusion hn
    | .there _ _ _ _ hk =>
      have hrest : _ = rest := List.cons.inj hΓ |>.2
      have hkeq : _ = k := Nat.succ.inj hn
      ⟨_, rfl, hrest ▸ hkeq ▸ hk⟩
  aux h rfl rfl

private def shiftCtx (d c : Nat) : List Tm → List Tm
  | [] => []
  | A :: Γ => shift d (c + Γ.length) A :: shiftCtx d c Γ

/-- Shift prefix `Γ₁` by `1` at cutoff `0..Γ₁.length-1` when inserting `A` after `Γ₁`. -/
private def insertShiftCtx : List Tm → Tm → List Tm → List Tm
  | [], A, Γ₂ => A :: Γ₂
  | B :: Γ₁, A, Γ₂ => shift 1 Γ₁.length B :: insertShiftCtx Γ₁ A Γ₂

private theorem lookupInsertShift :
    ∀ (Γ₁ Γ₂ : List Tm) (A T : Tm) (k : Nat),
      Lookup (Γ₁ ++ Γ₂) k T →
      Lookup (insertShiftCtx Γ₁ A Γ₂) (shiftIdx Γ₁.length k) (shift 1 Γ₁.length T)
  | [], Γ₂, A, T, k, h => by
    change Lookup (A :: Γ₂) (k + 1) (shift 1 0 T)
    exact Lookup.there Γ₂ T A k h
  | B :: Γ₁, Γ₂, A, T, 0, h => by
    have hTB : T = shift 1 0 B := lookupZeroInv h
    rw [hTB]
    have hcomm : shift 1 (Γ₁.length + 1) (shift 1 0 B) = shift 1 0 (shift 1 Γ₁.length B) :=
      shiftShift 1 1 0 Γ₁.length (Nat.zero_le _) B
    dsimp only [List.length]
    rw [hcomm]
    exact Lookup.here (insertShiftCtx Γ₁ A Γ₂) (shift 1 Γ₁.length B)
  | B :: Γ₁, Γ₂, A, T, k + 1, h => by
    have ⟨T₀, hT, hk⟩ := lookupSuccInv h
    rw [hT]
    have ih := lookupInsertShift Γ₁ Γ₂ A T₀ k hk
    have hcomm : shift 1 (Γ₁.length + 1) (shift 1 0 T₀) = shift 1 0 (shift 1 Γ₁.length T₀) :=
      shiftShift 1 1 0 Γ₁.length (Nat.zero_le _) T₀
    have hs : shiftIdx (Γ₁.length + 1) (k + 1) = shiftIdx Γ₁.length k + 1 := by
      unfold shiftIdx
      change (match natBle Γ₁.length k with | true => k + 1 + 1 | false => k + 1) =
        (match natBle Γ₁.length k with | true => k + 1 | false => k) + 1
      cases natBle Γ₁.length k <;> rfl
    dsimp only [List.length]
    rw [hcomm, hs]
    exact Lookup.there (insertShiftCtx Γ₁ A Γ₂) (shift 1 Γ₁.length T₀)
      (shift 1 Γ₁.length B) (shiftIdx Γ₁.length k) ih

private theorem envLookupClosed {env : IndEnv} (henv : EnvWf env) {tag ci : Nat}
    {entry : IndEntry} {spec : CtorSpec}
    (he : env tag = some entry) (hs : getCtorSpec entry.ctors ci = some spec) :
    allFieldsClosed spec.fields = true :=
  (henv tag entry he spec ⟨ci, hs⟩).1

private theorem envAllCtorsClosed {env : IndEnv} (henv : EnvWf env) {tag : Nat}
    {entry : IndEntry} (he : env tag = some entry) :
    ∀ (cs : List CtorSpec) (offset : Nat),
      (∀ i spec, getCtorSpec cs i = some spec → getCtorSpec entry.ctors (offset + i) = some spec) →
      ∀ spec, (∃ i, getCtorSpec cs i = some spec) → allFieldsClosed spec.fields = true
  | [], _, _, _, ⟨_, h⟩ => nomatch h
  | c :: cs, offset, hsub, spec, ⟨0, hi⟩ => by
    have heq : c = spec := Option.some.inj hi
    rw [← heq]
    exact envLookupClosed henv he (hsub 0 c rfl)
  | _ :: cs, offset, hsub, spec, ⟨k + 1, hi⟩ =>
    envAllCtorsClosed henv he cs (offset + 1)
      (fun j s hj =>
        have hadd : (offset + 1) + j = offset + (j + 1) := by
          calc (offset + 1) + j = offset + (1 + j) := Nat.add_assoc offset 1 j
            _ = offset + (j + 1) := congrArg (Nat.add offset) (Nat.add_comm 1 j)
        hadd ▸ hsub (j + 1) s hj)
      spec ⟨k, hi⟩

mutual
  private theorem weakeningInsertAux {env : IndEnv} (henv : EnvWf env) (A : Tm) :
      ∀ {Δ : List Tm} {t T : Tm}, HasType env Δ t T →
        ∀ (Γ₁ Γ₂ : List Tm), Δ = Γ₁ ++ Γ₂ →
          HasType env (insertShiftCtx Γ₁ A Γ₂) (shift 1 Γ₁.length t) (shift 1 Γ₁.length T)
    | _, _, _, .var hk, Γ₁, Γ₂, hΔ => by
      subst hΔ
      rw [shiftVarEq]
      exact HasType.var (lookupInsertShift Γ₁ Γ₂ A _ _ hk)
    | _, _, _, .sort l, _, _, _ => HasType.sort l
    | _, _, _, .pi (A := dom) hA hB, Γ₁, Γ₂, hΔ =>
      HasType.pi (weakeningInsertAux henv A hA Γ₁ Γ₂ hΔ)
        (weakeningInsertAux henv A hB (dom :: Γ₁) Γ₂ (congrArg (List.cons dom) hΔ))
    | _, _, _, .lam (A := dom) hA hb, Γ₁, Γ₂, hΔ =>
      HasType.lam (weakeningInsertAux henv A hA Γ₁ Γ₂ hΔ)
        (weakeningInsertAux henv A hb (dom :: Γ₁) Γ₂ (congrArg (List.cons dom) hΔ))
    | _, _, _, .app (arg := arg) (B := B) hf ha, Γ₁, Γ₂, hΔ => by
      have hcomm : shift 1 Γ₁.length (substAt 0 arg B) =
          substAt 0 (shift 1 Γ₁.length arg) (shift 1 (Γ₁.length + 1) B) :=
        shiftSubstGe 1 0 Γ₁.length (Nat.zero_le _) arg B
      rw [hcomm]
      exact HasType.app (weakeningInsertAux henv A hf Γ₁ Γ₂ hΔ)
        (weakeningInsertAux henv A ha Γ₁ Γ₂ hΔ)
    | _, _, _, .letBind (ty := ty) (val := val) (B := B) hty hv hb, Γ₁, Γ₂, hΔ => by
      have hcomm : shift 1 Γ₁.length (substAt 0 val B) =
          substAt 0 (shift 1 Γ₁.length val) (shift 1 (Γ₁.length + 1) B) :=
        shiftSubstGe 1 0 Γ₁.length (Nat.zero_le _) val B
      rw [hcomm]
      exact HasType.letBind (weakeningInsertAux henv A hty Γ₁ Γ₂ hΔ)
        (weakeningInsertAux henv A hv Γ₁ Γ₂ hΔ)
        (weakeningInsertAux henv A hb (ty :: Γ₁) Γ₂ (congrArg (List.cons ty) hΔ))
    | _, _, _, .ind tag lvls entry he, _, _, _ => HasType.ind tag lvls entry he
    | _, _, _, .ctor tag ci lvls args entry spec he hs hargs, Γ₁, Γ₂, hΔ =>
      HasType.ctor tag ci lvls (shiftList 1 Γ₁.length args) entry spec he hs
        (weakeningInsertArgsAux henv A hargs Γ₁ Γ₂ hΔ (envLookupClosed henv he hs))
    | _, _, _, .recTm tag ml lvls motive mins maj entry he hgate hm hmins hmaj, Γ₁, Γ₂, hΔ =>
      HasType.recTm tag ml lvls (shift 1 Γ₁.length motive) (shiftList 1 Γ₁.length mins)
        (shift 1 Γ₁.length maj) entry he hgate
        (weakeningInsertAux henv A hm Γ₁ Γ₂ hΔ)
        (weakeningInsertMinorsAux henv A hmins Γ₁ Γ₂ hΔ he
          (fun i s hi => by rw [Nat.zero_add]; exact hi))
        (weakeningInsertAux henv A hmaj Γ₁ Γ₂ hΔ)
    | _, _, _, .conv ht hB hconv, Γ₁, Γ₂, hΔ =>
      HasType.conv (weakeningInsertAux henv A ht Γ₁ Γ₂ hΔ)
        (weakeningInsertAux henv A hB Γ₁ Γ₂ hΔ)
        (convShift henv 1 Γ₁.length hconv)

  private theorem weakeningInsertArgsAux {env : IndEnv} (henv : EnvWf env) (A : Tm) :
      ∀ {Δ : List Tm} {tag : Nat} {lvls : List XingLevel} {fs : List FieldSpec} {as : List Tm},
        ArgsHaveType env Δ tag lvls fs as →
        ∀ (Γ₁ Γ₂ : List Tm), Δ = Γ₁ ++ Γ₂ → allFieldsClosed fs = true →
          ArgsHaveType env (insertShiftCtx Γ₁ A Γ₂) tag lvls fs (shiftList 1 Γ₁.length as)
    | _, _, _, _, _, .nil, _, _, _, _ => ArgsHaveType.nil
    | _, _, _, _, _, .cons (f := f) ha has, Γ₁, Γ₂, hΔ, hcl => by
      have ⟨hf, hfs⟩ := boolAndTrue hcl
      have ha' := weakeningInsertAux henv A ha Γ₁ Γ₂ hΔ
      rw [shiftFieldTmClosed 1 Γ₁.length _ _ f hf] at ha'
      exact ArgsHaveType.cons ha' (weakeningInsertArgsAux henv A has Γ₁ Γ₂ hΔ hfs)

  private theorem weakeningInsertMinorsAux {env : IndEnv} (henv : EnvWf env) (A : Tm) :
      ∀ {Δ : List Tm} {tag : Nat} {lvls : List XingLevel} {motive : Tm}
        {ci : Nat} {cs : List CtorSpec} {ms : List Tm},
        MinorsHaveType env Δ tag lvls motive ci cs ms →
        ∀ (Γ₁ Γ₂ : List Tm), Δ = Γ₁ ++ Γ₂ →
          ∀ {entry : IndEntry}, env tag = some entry →
          (∀ i s, getCtorSpec cs i = some s → getCtorSpec entry.ctors (ci + i) = some s) →
          MinorsHaveType env (insertShiftCtx Γ₁ A Γ₂) tag lvls
            (shift 1 Γ₁.length motive) ci cs (shiftList 1 Γ₁.length ms)
  | _, _, _, _, _, _, _, .nil ci, _, _, _, _, _, _ => MinorsHaveType.nil ci
  | _, _, _, _, _, _, _, .cons (ci := ci) (c := c) hm hms, Γ₁, Γ₂, hΔ, entry, he, hsub => by
    have h0 : getCtorSpec entry.ctors ci = some c := by
      have h := hsub 0 c rfl; rw [Nat.add_zero] at h; exact h
    have hcl : allFieldsClosed c.fields = true := envLookupClosed henv he h0
    have hm' := weakeningInsertAux henv A hm Γ₁ Γ₂ hΔ
    unfold minorType at hm'
    rw [shiftMkMinorTypeAux 1 Γ₁.length _ ci _ _ c.fields [] hcl rfl] at hm'
    exact MinorsHaveType.cons hm'
      (weakeningInsertMinorsAux henv A hms Γ₁ Γ₂ hΔ he
        (fun j s hj =>
          have hadd : (ci + 1) + j = ci + (j + 1) := by
            calc (ci + 1) + j = ci + (1 + j) := Nat.add_assoc ci 1 j
              _ = ci + (j + 1) := congrArg (Nat.add ci) (Nat.add_comm 1 j)
          hadd ▸ hsub (j + 1) s hj))
end

/-- **Weakening (general insertion):** inserting `A` after prefix `Γ₁` preserves typing
    under `shift 1 Γ₁.length`. -/
theorem weakeningInsert {env : IndEnv} (henv : EnvWf env) (Γ₁ Γ₂ : List Tm) (A : Tm) {t T : Tm}
    (ht : HasType env (Γ₁ ++ Γ₂) t T) :
    HasType env (insertShiftCtx Γ₁ A Γ₂) (shift 1 Γ₁.length t) (shift 1 Γ₁.length T) :=
  weakeningInsertAux henv A ht Γ₁ Γ₂ rfl

theorem weakeningInsertArgs {env : IndEnv} (henv : EnvWf env) (Γ₁ Γ₂ : List Tm) (A : Tm)
    {tag : Nat} {lvls : List XingLevel} {fs : List FieldSpec} {as : List Tm}
    (hcl : allFieldsClosed fs = true) (hargs : ArgsHaveType env (Γ₁ ++ Γ₂) tag lvls fs as) :
    ArgsHaveType env (insertShiftCtx Γ₁ A Γ₂) tag lvls fs (shiftList 1 Γ₁.length as) :=
  weakeningInsertArgsAux henv A hargs Γ₁ Γ₂ rfl hcl

theorem weakeningInsertMinors {env : IndEnv} (henv : EnvWf env) (Γ₁ Γ₂ : List Tm) (A : Tm)
    {tag : Nat} {lvls : List XingLevel} {motive : Tm} {entry : IndEntry}
    (he : env tag = some entry) {ci : Nat} {cs : List CtorSpec} {ms : List Tm}
    (hsub : ∀ i s, getCtorSpec cs i = some s → getCtorSpec entry.ctors (ci + i) = some s)
    (hmins : MinorsHaveType env (Γ₁ ++ Γ₂) tag lvls motive ci cs ms) :
    MinorsHaveType env (insertShiftCtx Γ₁ A Γ₂) tag lvls
      (shift 1 Γ₁.length motive) ci cs (shiftList 1 Γ₁.length ms) :=
  weakeningInsertMinorsAux henv A hmins Γ₁ Γ₂ rfl he hsub

/-- **Weakening (head extension):** extending `Γ` with `A` preserves typing under `shift 1 0`. -/
theorem weakening {env : IndEnv} (henv : EnvWf env) (Γ : List Tm) (A : Tm) {t T : Tm}
    (ht : HasType env Γ t T) : HasType env (A :: Γ) (shift 1 0 t) (shift 1 0 T) :=
  weakeningInsert henv [] Γ A ht

/-- Weakening by `k` binders at the front of the context (outermost-first order). -/
def prependCtx : List Tm → List Tm → List Tm
  | [], Γ => Γ
  | d :: ds, Γ => prependCtx ds (d :: Γ)

theorem weakeningMany {env : IndEnv} (henv : EnvWf env) :
    ∀ (ds : List Tm) (Γ : List Tm) {t T : Tm},
      HasType env Γ t T →
      HasType env (prependCtx ds Γ) (shift ds.length 0 t) (shift ds.length 0 T)
  | [], _, _, _, ht => by
    dsimp only [prependCtx, List.length]
    rw [shiftZero 0 _, shiftZero 0 _]
    exact ht
  | d :: ds, Γ, t, T, ht => by
    have h1 := weakening henv Γ d ht
    have ih := weakeningMany henv ds (d :: Γ) h1
    have ht' : shift ds.length 0 (shift 1 0 t) = shift (ds.length + 1) 0 t := by
      rw [shiftAdd 1 ds.length 0 t, Nat.add_comm 1 ds.length]
    have hT' : shift ds.length 0 (shift 1 0 T) = shift (ds.length + 1) 0 T := by
      rw [shiftAdd 1 ds.length 0 T, Nat.add_comm 1 ds.length]
    rw [ht', hT'] at ih
    exact ih

/-- Context substitution helper: substitute `shift Γ₁.length 0 s` at `Γ₁.length` across prefix `Γ₁`. -/
def substCtx : List Tm → Tm → List Tm → List Tm
  | [], _, Γ₂ => Γ₂
  | B :: Γ₁, s, Γ₂ => substAt Γ₁.length (shift Γ₁.length 0 s) B :: substCtx Γ₁ s Γ₂

/-- Lookup under context substitution. -/
private theorem lookupSubstHasType {env : IndEnv} (henv : EnvWf env) :
    ∀ (Γ₁ Γ₂ : List Tm) {A T s : Tm} (k : Nat),
      Lookup (Γ₁ ++ A :: Γ₂) k T →
      HasType env Γ₂ s A →
      HasType env (substCtx Γ₁ s Γ₂)
        (substAt Γ₁.length (shift Γ₁.length 0 s) (.var k))
        (substAt Γ₁.length (shift Γ₁.length 0 s) T)
  | [], Γ₂, A, T, s, 0, hk, hs => by
    have hTA : T = shift 1 0 A := lookupZeroInv hk
    dsimp only [substCtx, List.length]
    rw [hTA, shiftZero 0 s, substShiftCancel 0 s A]
    exact hs
  | [], Γ₂, A, T, s, k + 1, hk, _ => by
    have ⟨T₀, hT, hk'⟩ := lookupSuccInv hk
    dsimp only [substCtx, List.length]
    rw [hT, shiftZero 0 s, substShiftCancel 0 s T₀]
    exact HasType.var hk'
  | B :: Γ₁, Γ₂, A, T, s, 0, hk, _ => by
    have hTB : T = shift 1 0 B := lookupZeroInv hk
    rw [hTB]
    have hcomm : substAt (Γ₁.length + 1) (shift (Γ₁.length + 1) 0 s) (shift 1 0 B) =
        shift 1 0 (substAt Γ₁.length (shift Γ₁.length 0 s) B) := by
      have hs : shift (Γ₁.length + 1) 0 s = shift 1 0 (shift Γ₁.length 0 s) :=
        (shiftAdd Γ₁.length 1 0 s).symm
      rw [hs]
      exact (shiftSubstLe 1 0 Γ₁.length (Nat.zero_le _) (shift Γ₁.length 0 s) B).symm
    have hvar : substAt (Γ₁.length + 1) (shift (Γ₁.length + 1) 0 s) (.var 0) = .var 0 := rfl
    change HasType env (substAt Γ₁.length (shift Γ₁.length 0 s) B :: substCtx Γ₁ s Γ₂)
      (substAt (Γ₁.length + 1) (shift (Γ₁.length + 1) 0 s) (.var 0))
      (substAt (Γ₁.length + 1) (shift (Γ₁.length + 1) 0 s) (shift 1 0 B))
    rw [hvar, hcomm]
    exact HasType.var (Lookup.here (substCtx Γ₁ s Γ₂) (substAt Γ₁.length (shift Γ₁.length 0 s) B))
  | B :: Γ₁, Γ₂, A, T, s, k + 1, hk, hs => by
    have ⟨T₀, hT, hk'⟩ := lookupSuccInv hk
    rw [hT]
    have ih := lookupSubstHasType henv Γ₁ Γ₂ k hk' hs
    have hw := weakening henv (substCtx Γ₁ s Γ₂) (substAt Γ₁.length (shift Γ₁.length 0 s) B) ih
    have hcommT : substAt (Γ₁.length + 1) (shift (Γ₁.length + 1) 0 s) (shift 1 0 T₀) =
        shift 1 0 (substAt Γ₁.length (shift Γ₁.length 0 s) T₀) := by
      have hs' : shift (Γ₁.length + 1) 0 s = shift 1 0 (shift Γ₁.length 0 s) :=
        (shiftAdd Γ₁.length 1 0 s).symm
      rw [hs']
      exact (shiftSubstLe 1 0 Γ₁.length (Nat.zero_le _) (shift Γ₁.length 0 s) T₀).symm
    have hcommV : substAt (Γ₁.length + 1) (shift (Γ₁.length + 1) 0 s) (.var (k + 1)) =
        shift 1 0 (substAt Γ₁.length (shift Γ₁.length 0 s) (.var k)) := by
      have hs' : shift (Γ₁.length + 1) 0 s = shift 1 0 (shift Γ₁.length 0 s) :=
        (shiftAdd Γ₁.length 1 0 s).symm
      rw [hs']
      exact (shiftSubstLe 1 0 Γ₁.length (Nat.zero_le _) (shift Γ₁.length 0 s) (.var k)).symm
    change HasType env (substAt Γ₁.length (shift Γ₁.length 0 s) B :: substCtx Γ₁ s Γ₂)
      (substAt (Γ₁.length + 1) (shift (Γ₁.length + 1) 0 s) (.var (k + 1)))
      (substAt (Γ₁.length + 1) (shift (Γ₁.length + 1) 0 s) (shift 1 0 T₀))
    rw [hcommV, hcommT]
    exact hw

mutual
  private theorem substPreservesTypingAux {env : IndEnv} (henv : EnvWf env) {A s : Tm} {Γ₂ : List Tm}
      (hs : HasType env Γ₂ s A) :
      ∀ {Δ : List Tm} {t T : Tm}, HasType env Δ t T →
        ∀ (Γ₁ : List Tm), Δ = Γ₁ ++ A :: Γ₂ →
          HasType env (substCtx Γ₁ s Γ₂)
            (substAt Γ₁.length (shift Γ₁.length 0 s) t)
            (substAt Γ₁.length (shift Γ₁.length 0 s) T)
    | _, _, _, .var hk, Γ₁, hΔ => by
      subst hΔ
      exact lookupSubstHasType henv Γ₁ Γ₂ _ hk hs
    | _, _, _, .sort l, _, _ => HasType.sort l
    | _, _, _, .pi (A := dom) hA hB, Γ₁, hΔ => by
      have hA' := substPreservesTypingAux henv hs hA Γ₁ hΔ
      have hB' := substPreservesTypingAux henv hs hB (dom :: Γ₁) (congrArg (List.cons dom) hΔ)
      have hshift : shift (Γ₁.length + 1) 0 s = shift 1 0 (shift Γ₁.length 0 s) :=
        (shiftAdd Γ₁.length 1 0 s).symm
      rw [show (dom :: Γ₁).length = Γ₁.length + 1 from rfl, hshift] at hB'
      exact HasType.pi hA' hB'
    | _, _, _, .lam (A := dom) hA hb, Γ₁, hΔ => by
      have hA' := substPreservesTypingAux henv hs hA Γ₁ hΔ
      have hb' := substPreservesTypingAux henv hs hb (dom :: Γ₁) (congrArg (List.cons dom) hΔ)
      have hshift : shift (Γ₁.length + 1) 0 s = shift 1 0 (shift Γ₁.length 0 s) :=
        (shiftAdd Γ₁.length 1 0 s).symm
      rw [show (dom :: Γ₁).length = Γ₁.length + 1 from rfl, hshift] at hb'
      exact HasType.lam hA' hb'
    | _, _, _, .app (arg := arg) (B := B) hf ha, Γ₁, hΔ => by
      have hf' := substPreservesTypingAux henv hs hf Γ₁ hΔ
      have ha' := substPreservesTypingAux henv hs ha Γ₁ hΔ
      change HasType env (substCtx Γ₁ s Γ₂)
        (.app (substAt Γ₁.length (shift Γ₁.length 0 s) _)
              (substAt Γ₁.length (shift Γ₁.length 0 s) arg))
        (substAt Γ₁.length (shift Γ₁.length 0 s) (substAt 0 arg B))
      rw [substCommTop Γ₁.length (shift Γ₁.length 0 s) arg B]
      exact HasType.app hf' ha'
    | _, _, _, .letBind (ty := ty) (val := val) (B := B) hty hv hb, Γ₁, hΔ => by
      have hty' := substPreservesTypingAux henv hs hty Γ₁ hΔ
      have hv' := substPreservesTypingAux henv hs hv Γ₁ hΔ
      have hb' := substPreservesTypingAux henv hs hb (ty :: Γ₁) (congrArg (List.cons ty) hΔ)
      have hshift : shift (Γ₁.length + 1) 0 s = shift 1 0 (shift Γ₁.length 0 s) :=
        (shiftAdd Γ₁.length 1 0 s).symm
      rw [show (ty :: Γ₁).length = Γ₁.length + 1 from rfl, hshift] at hb'
      change HasType env (substCtx Γ₁ s Γ₂)
        (.letBind (substAt Γ₁.length (shift Γ₁.length 0 s) ty)
                  (substAt Γ₁.length (shift Γ₁.length 0 s) val)
                  (substAt (Γ₁.length + 1) (shift 1 0 (shift Γ₁.length 0 s)) _))
        (substAt Γ₁.length (shift Γ₁.length 0 s) (substAt 0 val B))
      rw [substCommTop Γ₁.length (shift Γ₁.length 0 s) val B]
      exact HasType.letBind hty' hv' hb'
    | _, _, _, .ind tag lvls entry he, _, _ => HasType.ind tag lvls entry he
    | _, _, _, .ctor tag ci lvls args entry spec he hsp hargs, Γ₁, hΔ =>
      HasType.ctor tag ci lvls (substAtList Γ₁.length (shift Γ₁.length 0 s) args) entry spec he hsp
        (substPreservesArgsAux henv hs hargs Γ₁ hΔ (envLookupClosed henv he hsp))
    | _, _, _, .recTm tag ml lvls motive mins maj entry he hgate hm hmins hmaj, Γ₁, hΔ =>
      HasType.recTm tag ml lvls
        (substAt Γ₁.length (shift Γ₁.length 0 s) motive)
        (substAtList Γ₁.length (shift Γ₁.length 0 s) mins)
        (substAt Γ₁.length (shift Γ₁.length 0 s) maj)
        entry he hgate
        (substPreservesTypingAux henv hs hm Γ₁ hΔ)
        (substPreservesMinorsAux henv hs hmins Γ₁ hΔ he
          (fun i s0 hi => by rw [Nat.zero_add]; exact hi))
        (substPreservesTypingAux henv hs hmaj Γ₁ hΔ)
    | _, _, _, .conv ht hB hconv, Γ₁, hΔ =>
      HasType.conv
        (substPreservesTypingAux henv hs ht Γ₁ hΔ)
        (substPreservesTypingAux henv hs hB Γ₁ hΔ)
        (convSubst henv Γ₁.length (convRefl env _) hconv)

  private theorem substPreservesArgsAux {env : IndEnv} (henv : EnvWf env) {A s : Tm} {Γ₂ : List Tm}
      (hs : HasType env Γ₂ s A) :
      ∀ {Δ : List Tm} {tag : Nat} {lvls : List XingLevel} {fs : List FieldSpec} {as : List Tm},
        ArgsHaveType env Δ tag lvls fs as →
        ∀ (Γ₁ : List Tm), Δ = Γ₁ ++ A :: Γ₂ → allFieldsClosed fs = true →
          ArgsHaveType env (substCtx Γ₁ s Γ₂) tag lvls fs
            (substAtList Γ₁.length (shift Γ₁.length 0 s) as)
    | _, _, _, _, _, .nil, _, _, _ => ArgsHaveType.nil
    | _, _, _, _, _, .cons (f := f) ha has, Γ₁, hΔ, hcl => by
      have ⟨hf, hfs⟩ := boolAndTrue hcl
      have ha' := substPreservesTypingAux henv hs ha Γ₁ hΔ
      rw [substFieldTmClosed Γ₁.length (shift Γ₁.length 0 s) _ _ f hf] at ha'
      exact ArgsHaveType.cons ha' (substPreservesArgsAux henv hs has Γ₁ hΔ hfs)

  private theorem substPreservesMinorsAux {env : IndEnv} (henv : EnvWf env) {A s : Tm} {Γ₂ : List Tm}
      (hs : HasType env Γ₂ s A) :
      ∀ {Δ : List Tm} {tag : Nat} {lvls : List XingLevel} {motive : Tm}
        {ci : Nat} {cs : List CtorSpec} {ms : List Tm},
        MinorsHaveType env Δ tag lvls motive ci cs ms →
        ∀ (Γ₁ : List Tm), Δ = Γ₁ ++ A :: Γ₂ →
          ∀ {entry : IndEntry}, env tag = some entry →
          (∀ i s0, getCtorSpec cs i = some s0 → getCtorSpec entry.ctors (ci + i) = some s0) →
          MinorsHaveType env (substCtx Γ₁ s Γ₂) tag lvls
            (substAt Γ₁.length (shift Γ₁.length 0 s) motive) ci cs
            (substAtList Γ₁.length (shift Γ₁.length 0 s) ms)
  | _, _, _, _, _, _, _, .nil ci, _, _, _, _, _ => MinorsHaveType.nil ci
  | _, _, _, _, _, _, _, .cons (ci := ci) (c := c) hm hms, Γ₁, hΔ, entry, he, hsub => by
    have h0 : getCtorSpec entry.ctors ci = some c := by
      have h := hsub 0 c rfl; rw [Nat.add_zero] at h; exact h
    have hcl : allFieldsClosed c.fields = true := envLookupClosed henv he h0
    have hm' := substPreservesTypingAux henv hs hm Γ₁ hΔ
    unfold minorType at hm'
    rw [substMkMinorTypeAux Γ₁.length (shift Γ₁.length 0 s) _ ci _ _ c.fields [] hcl rfl] at hm'
    exact MinorsHaveType.cons hm'
      (substPreservesMinorsAux henv hs hms Γ₁ hΔ he
        (fun j s0 hj =>
          have hadd : (ci + 1) + j = ci + (j + 1) := by
            calc (ci + 1) + j = ci + (1 + j) := Nat.add_assoc ci 1 j
              _ = ci + (j + 1) := congrArg (Nat.add ci) (Nat.add_comm 1 j)
          hadd ▸ hsub (j + 1) s0 hj))
end

/-- **Substitution Lemma (general position):** substituting `s : A` for variable `Γ₁.length`. -/
theorem substPreservesTyping {env : IndEnv} (henv : EnvWf env) (Γ₁ Γ₂ : List Tm) {A s t T : Tm}
    (hs : HasType env Γ₂ s A) (ht : HasType env (Γ₁ ++ A :: Γ₂) t T) :
    HasType env (substCtx Γ₁ s Γ₂)
      (substAt Γ₁.length (shift Γ₁.length 0 s) t)
      (substAt Γ₁.length (shift Γ₁.length 0 s) T) :=
  substPreservesTypingAux henv hs ht Γ₁ rfl

/-- Top-level substitution lemma (`Γ₁ = []`). -/
theorem substPreservesTypingTop {env : IndEnv} (henv : EnvWf env) {Γ : List Tm} {A B s body : Tm}
    (hbody : HasType env (A :: Γ) body B) (hs : HasType env Γ s A) :
    HasType env Γ (substAt 0 s body) (substAt 0 s B) := by
  have h := substPreservesTyping henv [] Γ hs hbody
  dsimp only [substCtx, List.length] at h
  rw [shiftZero 0 s] at h
  exact h

mutual
  private theorem contextConvInsertAux {env : IndEnv} (henv : EnvWf env) {Γ₂ : List Tm}
      {A A' : Tm} {l : XingLevel}
      (hA : HasType env Γ₂ A (.sort l)) (hconv : Conv env A A') :
      ∀ {Δ : List Tm} {t T : Tm}, HasType env Δ t T →
        ∀ (Γ₁ : List Tm), Δ = Γ₁ ++ A :: Γ₂ → HasType env (Γ₁ ++ A' :: Γ₂) t T
    | _, _, _, .var hk, Γ₁, hΔ => by
      subst hΔ
      have aux : ∀ (P : List Tm) (k : Nat) (T : Tm),
          Lookup (P ++ A :: Γ₂) k T → HasType env (P ++ A' :: Γ₂) (.var k) T := by
        intro P
        induction P with
        | nil =>
          intro k T hk0
          cases k with
          | zero =>
            have hT : T = shift 1 0 A := lookupZeroInv hk0
            rw [hT]
            have hw : HasType env (A' :: Γ₂) (shift 1 0 A) (.sort l) :=
              weakening henv Γ₂ A' hA
            exact HasType.conv (HasType.var (Lookup.here Γ₂ A')) hw (convShift henv 1 0 (convSymm hconv))
          | succ k' =>
            have ⟨T₀, hT, hk'⟩ := lookupSuccInv hk0
            rw [hT]
            exact HasType.var (Lookup.there Γ₂ T₀ A' k' hk')
        | cons B P ih =>
          intro k T hk0
          cases k with
          | zero =>
            have hT : T = shift 1 0 B := lookupZeroInv hk0
            rw [hT]
            exact HasType.var (Lookup.here (P ++ A' :: Γ₂) B)
          | succ k' =>
            have ⟨T₀, hT, hk'⟩ := lookupSuccInv hk0
            rw [hT]
            exact weakening henv (P ++ A' :: Γ₂) B (ih k' T₀ hk')
      exact aux Γ₁ _ _ hk
    | _, _, _, .sort l0, _, _ => HasType.sort l0
    | _, _, _, .pi (A := dom) hd hc, Γ₁, hΔ =>
      HasType.pi (contextConvInsertAux henv hA hconv hd Γ₁ hΔ)
        (contextConvInsertAux henv hA hconv hc (dom :: Γ₁) (congrArg (List.cons dom) hΔ))
    | _, _, _, .lam (A := dom) hd hb, Γ₁, hΔ =>
      HasType.lam (contextConvInsertAux henv hA hconv hd Γ₁ hΔ)
        (contextConvInsertAux henv hA hconv hb (dom :: Γ₁) (congrArg (List.cons dom) hΔ))
    | _, _, _, .app hf ha, Γ₁, hΔ =>
      HasType.app (contextConvInsertAux henv hA hconv hf Γ₁ hΔ)
        (contextConvInsertAux henv hA hconv ha Γ₁ hΔ)
    | _, _, _, .letBind (ty := ty) hty hv hb, Γ₁, hΔ =>
      HasType.letBind (contextConvInsertAux henv hA hconv hty Γ₁ hΔ)
        (contextConvInsertAux henv hA hconv hv Γ₁ hΔ)
        (contextConvInsertAux henv hA hconv hb (ty :: Γ₁) (congrArg (List.cons ty) hΔ))
    | _, _, _, .ind tag lvls entry he, _, _ => HasType.ind tag lvls entry he
    | _, _, _, .ctor tag ci lvls args entry spec he hsp hargs, Γ₁, hΔ =>
      HasType.ctor tag ci lvls args entry spec he hsp
        (contextConvArgsAux henv hA hconv hargs Γ₁ hΔ)
    | _, _, _, .recTm tag ml lvls motive mins maj entry he hgate hm hmins hmaj, Γ₁, hΔ =>
      HasType.recTm tag ml lvls motive mins maj entry he hgate
        (contextConvInsertAux henv hA hconv hm Γ₁ hΔ)
        (contextConvMinorsAux henv hA hconv hmins Γ₁ hΔ)
        (contextConvInsertAux henv hA hconv hmaj Γ₁ hΔ)
    | _, _, _, .conv ht hB hc, Γ₁, hΔ =>
      HasType.conv (contextConvInsertAux henv hA hconv ht Γ₁ hΔ)
        (contextConvInsertAux henv hA hconv hB Γ₁ hΔ) hc

  private theorem contextConvArgsAux {env : IndEnv} (henv : EnvWf env) {Γ₂ : List Tm}
      {A A' : Tm} {l : XingLevel}
      (hA : HasType env Γ₂ A (.sort l)) (hconv : Conv env A A') :
      ∀ {Δ : List Tm} {tag : Nat} {lvls : List XingLevel} {fs : List FieldSpec} {as : List Tm},
        ArgsHaveType env Δ tag lvls fs as →
        ∀ (Γ₁ : List Tm), Δ = Γ₁ ++ A :: Γ₂ → ArgsHaveType env (Γ₁ ++ A' :: Γ₂) tag lvls fs as
    | _, _, _, _, _, .nil, _, _ => ArgsHaveType.nil
    | _, _, _, _, _, .cons ha has, Γ₁, hΔ =>
      ArgsHaveType.cons (contextConvInsertAux henv hA hconv ha Γ₁ hΔ)
        (contextConvArgsAux henv hA hconv has Γ₁ hΔ)

  private theorem contextConvMinorsAux {env : IndEnv} (henv : EnvWf env) {Γ₂ : List Tm}
      {A A' : Tm} {l : XingLevel}
      (hA : HasType env Γ₂ A (.sort l)) (hconv : Conv env A A') :
      ∀ {Δ : List Tm} {tag : Nat} {lvls : List XingLevel} {motive : Tm}
        {ci : Nat} {cs : List CtorSpec} {ms : List Tm},
        MinorsHaveType env Δ tag lvls motive ci cs ms →
        ∀ (Γ₁ : List Tm), Δ = Γ₁ ++ A :: Γ₂ → MinorsHaveType env (Γ₁ ++ A' :: Γ₂) tag lvls motive ci cs ms
    | _, _, _, _, _, _, _, .nil ci, _, _ => MinorsHaveType.nil ci
    | _, _, _, _, _, _, _, .cons hm hms, Γ₁, hΔ =>
      MinorsHaveType.cons (contextConvInsertAux henv hA hconv hm Γ₁ hΔ)
        (contextConvMinorsAux henv hA hconv hms Γ₁ hΔ)
end

theorem contextConvInsert {env : IndEnv} (henv : EnvWf env) (Γ₁ Γ₂ : List Tm)
    {A A' t T : Tm} {l : XingLevel}
    (hA : HasType env Γ₂ A (.sort l)) (hconv : Conv env A A')
    (ht : HasType env (Γ₁ ++ A :: Γ₂) t T) : HasType env (Γ₁ ++ A' :: Γ₂) t T :=
  contextConvInsertAux henv hA hconv ht Γ₁ rfl

theorem contextConv {env : IndEnv} (henv : EnvWf env) {Γ : List Tm} {A A' t T : Tm} {l : XingLevel}
    (ht : HasType env (A :: Γ) t T) (hA : HasType env Γ A (.sort l)) (hconv : Conv env A A') :
    HasType env (A' :: Γ) t T :=
  contextConvInsert henv [] Γ hA hconv ht

/-- Context well-formedness: every bound variable type is inhabited by a sort. -/
inductive CtxWf (env : IndEnv) : List Tm → Prop where
  | nil : CtxWf env []
  | cons {Γ : List Tm} {A : Tm} {l : XingLevel} :
      CtxWf env Γ → HasType env Γ A (.sort l) → CtxWf env (A :: Γ)

theorem lookupValid {env : IndEnv} (henv : EnvWf env) {Γ : List Tm} (hwf : CtxWf env Γ) :
    ∀ {k : Nat} {T : Tm}, Lookup Γ k T → ∃ l : XingLevel, HasType env Γ T (.sort l) := by
  induction hwf with
  | nil =>
    intro _ _ hk
    cases hk
  | cons _ hA ih =>
    intro k T hk
    cases k with
    | zero =>
      have hT : T = shift 1 0 _ := lookupZeroInv hk
      rw [hT]
      exact ⟨_, weakening henv _ _ hA⟩
    | succ k' =>
      have ⟨T₀, hT, hk'⟩ := lookupSuccInv hk
      have ⟨l, hT₀⟩ := ih hk'
      rw [hT]
      exact ⟨l, weakening henv _ _ hT₀⟩

/-- Inversion lemmas under conversion. -/
private theorem hasTypePiInvAux {env : IndEnv} (henv : EnvWf env) {Γ : List Tm} {A B : Tm} :
    ∀ {t U : Tm}, HasType env Γ t U → t = .pi A B →
      ∃ l₁ l₂, Conv env (.sort (.imax l₁ l₂)) U ∧
               HasType env Γ A (.sort l₁) ∧
               HasType env (A :: Γ) B (.sort l₂)
  | _, _, .pi hA hB, heq => by
    rw [piDomInj heq] at hA hB
    rw [piCodInj heq] at hB
    exact ⟨_, _, convRefl env _, hA, hB⟩
  | _, _, .conv ht _ hc, heq =>
    have ⟨l₁, l₂, h1, hA, hB⟩ := hasTypePiInvAux henv ht heq
    ⟨l₁, l₂, convTrans henv h1 hc, hA, hB⟩
  | _, _, .var _, heq => Tm.noConfusion heq
  | _, _, .sort _, heq => Tm.noConfusion heq
  | _, _, .lam _ _, heq => Tm.noConfusion heq
  | _, _, .app _ _, heq => Tm.noConfusion heq
  | _, _, .letBind _ _ _, heq => Tm.noConfusion heq
  | _, _, .ind _ _ _ _, heq => Tm.noConfusion heq
  | _, _, .ctor _ _ _ _ _ _ _ _ _, heq => Tm.noConfusion heq
  | _, _, .recTm _ _ _ _ _ _ _ _ _ _ _ _, heq => Tm.noConfusion heq

theorem hasTypePiInv {env : IndEnv} (henv : EnvWf env) {Γ : List Tm} {A B T : Tm}
    (h : HasType env Γ (.pi A B) T) :
    ∃ l₁ l₂, Conv env (.sort (.imax l₁ l₂)) T ∧
             HasType env Γ A (.sort l₁) ∧
             HasType env (A :: Γ) B (.sort l₂) :=
  hasTypePiInvAux henv h rfl

private theorem hasTypeLamInvAux {env : IndEnv} (henv : EnvWf env) {Γ : List Tm} {A body : Tm} :
    ∀ {t U : Tm}, HasType env Γ t U → t = .lam A body →
      ∃ B l, Conv env (.pi A B) U ∧
             HasType env Γ A (.sort l) ∧
             HasType env (A :: Γ) body B
  | _, _, .lam hA hb, heq => by
    cases heq
    exact ⟨_, _, convRefl env _, hA, hb⟩
  | _, _, .conv ht _ hc, heq =>
    have ⟨B, l, h1, hA, hb⟩ := hasTypeLamInvAux henv ht heq
    ⟨B, l, convTrans henv h1 hc, hA, hb⟩
  | _, _, .var _, heq => Tm.noConfusion heq
  | _, _, .sort _, heq => Tm.noConfusion heq
  | _, _, .pi _ _, heq => Tm.noConfusion heq
  | _, _, .app _ _, heq => Tm.noConfusion heq
  | _, _, .letBind _ _ _, heq => Tm.noConfusion heq
  | _, _, .ind _ _ _ _, heq => Tm.noConfusion heq
  | _, _, .ctor _ _ _ _ _ _ _ _ _, heq => Tm.noConfusion heq
  | _, _, .recTm _ _ _ _ _ _ _ _ _ _ _ _, heq => Tm.noConfusion heq

theorem hasTypeLamInv {env : IndEnv} (henv : EnvWf env) {Γ : List Tm} {A body T : Tm}
    (h : HasType env Γ (.lam A body) T) :
    ∃ B l, Conv env (.pi A B) T ∧
           HasType env Γ A (.sort l) ∧
           HasType env (A :: Γ) body B :=
  hasTypeLamInvAux henv h rfl

private theorem hasTypeCtorInvAux {env : IndEnv} (henv : EnvWf env) {Γ : List Tm}
    {tag ci : Nat} {lvls : List XingLevel} {args : List Tm} :
    ∀ {t U : Tm}, HasType env Γ t U → t = .ctor tag ci lvls args →
      ∃ entry spec, env tag = some entry ∧
                    getCtorSpec entry.ctors ci = some spec ∧
                    ArgsHaveType env Γ tag lvls spec.fields args ∧
                    Conv env (.ind tag lvls) U
  | _, _, .ctor _ _ _ _ entry spec he hsp hargs, heq => by
    have ht' := ctorTagInj heq
    have hc' := ctorIdxInj heq
    have hl' := ctorLvlsInj heq
    have ha' := ctorArgsInj heq
    rw [ht'] at he hargs
    rw [hc'] at hsp
    rw [hl'] at hargs
    rw [ha'] at hargs
    exact ⟨entry, spec, he, hsp, hargs, ht' ▸ hl' ▸ convRefl env _⟩
  | _, _, .conv ht _ hc, heq =>
    have ⟨entry, spec, he, hsp, hargs, h1⟩ := hasTypeCtorInvAux henv ht heq
    ⟨entry, spec, he, hsp, hargs, convTrans henv h1 hc⟩
  | _, _, .var _, heq => Tm.noConfusion heq
  | _, _, .sort _, heq => Tm.noConfusion heq
  | _, _, .pi _ _, heq => Tm.noConfusion heq
  | _, _, .lam _ _, heq => Tm.noConfusion heq
  | _, _, .app _ _, heq => Tm.noConfusion heq
  | _, _, .letBind _ _ _, heq => Tm.noConfusion heq
  | _, _, .ind _ _ _ _, heq => Tm.noConfusion heq
  | _, _, .recTm _ _ _ _ _ _ _ _ _ _ _ _, heq => Tm.noConfusion heq

theorem hasTypeCtorInv {env : IndEnv} (henv : EnvWf env) {Γ : List Tm}
    {tag ci : Nat} {lvls : List XingLevel} {args : List Tm} {T : Tm}
    (h : HasType env Γ (.ctor tag ci lvls args) T) :
    ∃ entry spec, env tag = some entry ∧
                  getCtorSpec entry.ctors ci = some spec ∧
                  ArgsHaveType env Γ tag lvls spec.fields args ∧
                  Conv env (.ind tag lvls) T :=
  hasTypeCtorInvAux henv h rfl

/-- Regularity / validity: every well-typed term's type is either a `sort` or typed by a `sort`. -/
theorem hasTypeValid {env : IndEnv} (henv : EnvWf env) :
    ∀ {Γ : List Tm} {t T : Tm}, CtxWf env Γ → HasType env Γ t T →
      (∃ l, T = .sort l) ∨ (∃ l, HasType env Γ T (.sort l))
  | _, _, _, hwf, .var hk => Or.inr (lookupValid henv hwf hk)
  | _, _, _, _, .sort l => Or.inl ⟨.succ l, rfl⟩
  | _, _, _, _, .pi _ _ => Or.inl ⟨_, rfl⟩
  | _, _, _, hwf, .lam hA hb =>
    match hasTypeValid henv (CtxWf.cons hwf hA) hb with
    | Or.inl ⟨lB, hBeq⟩ => by rw [hBeq]; exact Or.inr ⟨_, HasType.pi hA (HasType.sort lB)⟩
    | Or.inr ⟨lB, hBS⟩ => Or.inr ⟨_, HasType.pi hA hBS⟩
  | _, _, _, hwf, .app hf ha =>
    match hasTypeValid henv hwf hf with
    | Or.inl ⟨_, heq⟩ => Tm.noConfusion heq
    | Or.inr ⟨_, hpiS⟩ =>
      have ⟨_, l₂, _, _, hBS⟩ := hasTypePiInv henv hpiS
      Or.inr ⟨l₂, substPreservesTypingTop henv hBS ha⟩
  | _, _, _, hwf, .letBind hty hv hb =>
    match hasTypeValid henv (CtxWf.cons hwf hty) hb with
    | Or.inl ⟨lB, hBeq⟩ => by rw [hBeq]; exact Or.inl ⟨lB, rfl⟩
    | Or.inr ⟨lB, hBS⟩ => Or.inr ⟨lB, substPreservesTypingTop henv hBS hv⟩
  | _, _, _, _, .ind _ _ _ _ => Or.inl ⟨_, rfl⟩
  | _, _, _, _, .ctor tag _ lvls _ entry _ he _ _ =>
    Or.inr ⟨_, HasType.ind tag lvls entry he⟩
  | _, _, _, _, .recTm _ ml _ _ _ _ _ _ _ hm _ hmaj =>
    Or.inr ⟨ml, HasType.app hm hmaj⟩
  | _, _, _, _, .conv _ hB _ => Or.inr ⟨_, hB⟩

/-- Zip field specs with term arguments. -/
def zipSpecsArgs : List FieldSpec → List Tm → List (FieldSpec × Tm)
  | f :: fs, a :: as => (f, a) :: zipSpecsArgs fs as
  | _, _ => []

/-- Peeling all constructor field arguments from a `minorType`. -/
theorem applyFieldArgsTyping {env : IndEnv} (henv : EnvWf env) {Γ : List Tm}
    {tag ci : Nat} {lvls : List XingLevel} {motive : Tm} :
    ∀ {fs : List FieldSpec} {args : List Tm} {fn : Tm} {acc : List (FieldSpec × Tm)},
      allFieldsClosed fs = true →
      pairsFieldsClosed acc = true →
      ArgsHaveType env Γ tag lvls fs args →
      HasType env Γ fn (mkMinorTypeAux tag ci lvls motive acc fs) →
      HasType env Γ (mkApps fn args)
        (mkIhPis tag lvls motive (acc.reverse ++ zipSpecsArgs fs args)
          (.app motive (.ctor tag ci lvls ((acc.reverse ++ zipSpecsArgs fs args).map Prod.snd))))
  | [], [], fn, acc, _, _, .nil, hfn => by
    show HasType env Γ fn
      (mkIhPis tag lvls motive (acc.reverse ++ []) (.app motive (.ctor tag ci lvls ((acc.reverse ++ []).map Prod.snd))))
    rw [listAppendNil]
    exact hfn
  | f :: fs, a :: as, fn, acc, hcl, hacc, .cons ha has, hfn => by
    have ⟨hf, hfs⟩ := boolAndTrue hcl
    have hstep := HasType.app hfn ha
    rw [substMinorPeel tag ci lvls motive a f fs acc hf hfs hacc] at hstep
    have hacc' : pairsFieldsClosed ((f, a) :: acc) = true := boolAndIntro hf hacc
    have ih := applyFieldArgsTyping henv hfs hacc' has hstep
    have hrev : ((f, a) :: acc).reverse ++ zipSpecsArgs fs as =
        acc.reverse ++ ((f, a) :: zipSpecsArgs fs as) := by
      rw [listReverseConsClean]
      exact listAppendAssoc acc.reverse [(f, a)] (zipSpecsArgs fs as)
    rw [hrev] at ih
    exact ih

private theorem mkAppsAppend (fn : Tm) :
    ∀ as bs : List Tm, mkApps (mkApps fn as) bs = mkApps fn (as ++ bs)
  | [], _ => rfl
  | a :: as, bs => mkAppsAppend (.app fn a) as bs

private theorem shiftRevVarsAppend0 :
    ∀ i : Nat, shiftList 1 0 (revVars i) ++ [.var 0] = revVars (i + 1)
  | 0 => rfl
  | i + 1 => congrArg (List.cons (Tm.var (i + 1))) (shiftRevVarsAppend0 i)

private theorem mkAppsShiftStep (i : Nat) (x : Tm) :
    Tm.app (shift 1 0 (mkApps (shift i 0 x) (revVars i))) (.var 0) =
    mkApps (shift (i + 1) 0 x) (revVars (i + 1)) := by
  rw [shiftMkApps, shiftAdd i 1 0 x]
  change mkApps (mkApps (shift (i + 1) 0 x) (shiftList 1 0 (revVars i))) [.var 0] = _
  rw [mkAppsAppend, shiftRevVarsAppend0]

private theorem shiftClosed0Eq {d c : Nat} {t : Tm} (h : isClosedAt 0 t = true) :
    shift d c t = t :=
  shiftClosedEq d c t (isClosedAtMono (Nat.zero_le c) t h)

private theorem shiftClosed0ListEq {d c : Nat} {xs : List Tm} (h : isClosedAtList 0 xs = true) :
    shiftList d c xs = xs :=
  shiftClosedEqList d c xs (isClosedAtMonoList (Nat.zero_le c) xs h)

private theorem substClosed0Eq {j : Nat} {s t : Tm} (h : isClosedAt 0 t = true) :
    substAt j s t = t :=
  substClosedEq s j t (isClosedAtMono (Nat.zero_le j) t h)

private theorem shiftMkPisClosed0 {d c : Nat} {ds : List Tm} {body : Tm}
    (h : isClosedAtList 0 ds = true) :
    shift d c (mkPis ds body) = mkPis ds (shift d (c + ds.length) body) :=
  shiftMkPisClosed d ds c body (isClosedAtMonoList (Nat.zero_le c) ds h)

private theorem substMkPisClosed0 {j : Nat} {s : Tm} {ds : List Tm} {body : Tm}
    (h : isClosedAtList 0 ds = true) :
    substAt j s (mkPis ds body) = mkPis ds (substAt (j + ds.length) (shift ds.length 0 s) body) :=
  substMkPisClosed s ds j body (isClosedAtMonoList (Nat.zero_le j) ds h)

/-- Helper: typing a `posArrow` IH term via induction on the remaining domains `ds`. -/
private theorem mkPosArrowIhAux {env : IndEnv} (henv : EnvWf env)
    {tag : Nat} {ml : XingLevel} {lvls : List XingLevel} {entry : IndEntry}
    (hentry : env tag = some entry) (hgate : allowsMotive entry ml) :
    ∀ (ds : List Tm) {Γ : List Tm} {motive : Tm} {mins : List Tm} {x : Tm} (i : Nat),
      isClosedAtList 0 ds = true →
      (∀ d, d ∈ ds → ∃ ld, HasType env Γ d (.sort ld)) →
      HasType env Γ motive (.pi (.ind tag lvls) (.sort ml)) →
      MinorsHaveType env Γ tag lvls motive 0 entry.ctors mins →
      HasType env Γ (mkApps (shift i 0 x) (revVars i)) (mkPis ds (.ind tag lvls)) →
      HasType env Γ
        (mkLams ds (.recTm tag ml lvls (shift ds.length 0 motive) (shiftList ds.length 0 mins)
          (mkApps (shift (i + ds.length) 0 x) (revVars (i + ds.length)))))
        (mkPis ds (.app (shift ds.length 0 motive)
          (mkApps (shift (i + ds.length) 0 x) (revVars (i + ds.length)))))
  | [], Γ, motive, mins, x, i, _, _, hm, hmins, happ => by
    dsimp only [mkLams, mkPis, List.length]
    rw [shiftZero 0 motive, shiftZeroList 0 mins]
    exact HasType.recTm tag ml lvls motive mins _ entry hentry hgate hm hmins happ
  | d :: ds, Γ, motive, mins, x, i, hcl, hdsS, hm, hmins, happ => by
    have ⟨hdCl, hdsCl⟩ := boolAndTrue hcl
    have ⟨ld, hdS⟩ := hdsS d (List.Mem.head _)
    have hdsS' : ∀ d', d' ∈ ds → ∃ l', HasType env (d :: Γ) d' (.sort l') := by
      intro d' hmem
      have ⟨l', hl'⟩ := hdsS d' (List.Mem.tail _ hmem)
      have hcl' : isClosedAt 0 d' = true :=
        (by
          have aux : ∀ xs : List Tm, isClosedAtList 0 xs = true → ∀ y, y ∈ xs → isClosedAt 0 y = true := by
            intro xs hxs y hy
            induction hy with
            | head => exact (boolAndTrue hxs).1
            | tail _ _ ihy => exact ihy (boolAndTrue hxs).2
          exact aux ds hdsCl d' hmem)
      have hw := weakening henv Γ d hl'
      rw [shiftClosed0Eq hcl'] at hw
      exact ⟨l', hw⟩
    have hm1 : HasType env (d :: Γ) (shift 1 0 motive) (.pi (.ind tag lvls) (.sort ml)) :=
      weakening henv Γ d hm
    have hmins1 : MinorsHaveType env (d :: Γ) tag lvls (shift 1 0 motive) 0 entry.ctors
        (shiftList 1 0 mins) :=
      weakeningInsertMinors henv [] Γ d hentry (fun j s hj => by rw [Nat.zero_add]; exact hj) hmins
    have happ1 : HasType env (d :: Γ) (shift 1 0 (mkApps (shift i 0 x) (revVars i)))
        (.pi d (mkPis ds (.ind tag lvls))) := by
      have hw := weakening henv Γ d happ
      have hpi : shift 1 0 (mkPis (d :: ds) (.ind tag lvls)) = mkPis (d :: ds) (.ind tag lvls) := by
        rw [shiftMkPisClosed0 hcl]; rfl
      rw [hpi] at hw
      exact hw
    have hvar0 : HasType env (d :: Γ) (.var 0) d := by
      have h : HasType env (d :: Γ) (.var 0) (shift 1 0 d) := HasType.var (Lookup.here Γ d)
      rw [shiftClosed0Eq hdCl] at h
      exact h
    have happ2 := HasType.app happ1 hvar0
    rw [substMkPisClosed0 hdsCl] at happ2
    change HasType env (d :: Γ)
      (.app (shift 1 0 (mkApps (shift i 0 x) (revVars i))) (.var 0))
      (mkPis ds (.ind tag lvls)) at happ2
    rw [mkAppsShiftStep i x] at happ2
    have ih := mkPosArrowIhAux henv hentry hgate ds (i + 1) hdsCl hdsS' hm1 hmins1 happ2
    have hlenAdd : (i + 1) + ds.length = i + (ds.length + 1) := by
      calc (i + 1) + ds.length = i + (1 + ds.length) := Nat.add_assoc i 1 ds.length
        _ = i + (ds.length + 1) := congrArg (Nat.add i) (Nat.add_comm 1 ds.length)
    have hsm : shift ds.length 0 (shift 1 0 motive) = shift (ds.length + 1) 0 motive := by
      rw [shiftAdd 1 ds.length 0 motive, Nat.add_comm 1 ds.length]
    have hsmins : shiftList ds.length 0 (shiftList 1 0 mins) = shiftList (ds.length + 1) 0 mins := by
      rw [shiftAddList 1 ds.length 0 mins, Nat.add_comm 1 ds.length]
    rw [hsm, hsmins, hlenAdd] at ih
    exact HasType.lam hdS ih

/-- **Apply a list of typed recursive IH arguments to a peeled minor premise.** -/
theorem applyIhsTyping {env : IndEnv} (henv : EnvWf env) {Γ : List Tm}
    {tag : Nat} {ml : XingLevel} {lvls : List XingLevel} {entry : IndEntry}
    (hentry : env tag = some entry) (hgate : allowsMotive entry ml)
    {motive : Tm} {mins : List Tm}
    (hm : HasType env Γ motive (.pi (.ind tag lvls) (.sort ml)))
    (hmins : MinorsHaveType env Γ tag lvls motive 0 entry.ctors mins) :
    ∀ (ps : List (FieldSpec × Tm)) {fn ret : Tm},
      pairsFieldsClosed ps = true →
      (∀ f x, (f, x) ∈ ps → HasType env Γ x (fieldTm tag lvls f)) →
      (∀ f x, (f, x) ∈ ps →
        match ihFn tag ml lvls motive mins f x, ihDomain motive tag lvls f x with
        | some ih, some dom => HasType env Γ ih dom
        | none, none => True
        | _, _ => False) →
      HasType env Γ fn (mkIhPis tag lvls motive ps ret) →
      HasType env Γ
        (mkApps fn (ps.foldr (fun p acc =>
          match ihFn tag ml lvls motive mins p.1 p.2 with
          | none => acc
          | some ih => ih :: acc) []))
        ret
  | [], _, _, _, _, _, hfn => by
    rw [mkIhPisNil] at hfn
    exact hfn
  | (f, x) :: rest, fn, ret, hcl, hxs, hihs, hfn => by
    have ⟨_, hrest⟩ := boolAndTrue hcl
    have hrestXs : ∀ f' x', (f', x') ∈ rest → HasType env Γ x' (fieldTm tag lvls f') :=
      fun f' x' h => hxs f' x' (List.Mem.tail _ h)
    have hrestIhs : ∀ f' x', (f', x') ∈ rest →
        match ihFn tag ml lvls motive mins f' x', ihDomain motive tag lvls f' x' with
        | some ih, some dom => HasType env Γ ih dom
        | none, none => True
        | _, _ => False :=
      fun f' x' h => hihs f' x' (List.Mem.tail _ h)
    have hfx := hihs f x (List.Mem.head _)
    cases f with
    | nonRec _ _ =>
      rw [mkIhPisCons] at hfn
      exact applyIhsTyping henv hentry hgate hm hmins rest hrest hrestXs hrestIhs hfn
    | directRec =>
      rw [mkIhPisCons] at hfn
      have hih : HasType env Γ (.recTm tag ml lvls motive mins x) (.app motive x) := hfx
      have hstep := HasType.app hfn hih
      rw [substIhPisPeel tag lvls motive _ rest ret hrest] at hstep
      exact applyIhsTyping henv hentry hgate hm hmins rest hrest hrestXs hrestIhs hstep
    | posArrow doms _ =>
      rw [mkIhPisCons] at hfn
      have hstep := HasType.app hfn hfx
      rw [substIhPisPeel tag lvls motive _ rest ret hrest] at hstep
      exact applyIhsTyping henv hentry hgate hm hmins rest hrest hrestXs hrestIhs hstep

/-- Notice `buildIhs` equals the `foldr` in `applyIhsTyping`. -/
theorem buildIhsEqFoldr (tag : Nat) (ml : XingLevel) (lvls : List XingLevel)
    (motive : Tm) (mins : List Tm) :
    ∀ (fs : List FieldSpec) (args : List Tm),
      buildIhs tag ml lvls motive mins fs args =
      (zipSpecsArgs fs args).foldr (fun p acc =>
        match ihFn tag ml lvls motive mins p.1 p.2 with
        | none => acc
        | some ih => ih :: acc) []
  | [], _ => rfl
  | _ :: _, [] => rfl
  | f :: fs, a :: as => by
    have ih := buildIhsEqFoldr tag ml lvls motive mins fs as
    show (match ihFn tag ml lvls motive mins f a with
        | none => buildIhs tag ml lvls motive mins fs as
        | some t => t :: buildIhs tag ml lvls motive mins fs as) =
      (match ihFn tag ml lvls motive mins f a with
        | none => (zipSpecsArgs fs as).foldr _ []
        | some t => t :: (zipSpecsArgs fs as).foldr _ [])
    rw [ih]

/-- The binder domains of a `posArrow` field, each typed at the level declared for it. -/
def DomsHaveSorts (env : IndEnv) (Γ : List Tm) (lvls : List XingLevel) : List Tm → List XingLevel → Prop
  | [], [] => True
  | d :: ds, l :: ls =>
    HasType env Γ (instUnivTm lvls d) (.sort (instLevel lvls l)) ∧ DomsHaveSorts env Γ lvls ds ls
  | _, _ => False

/-- The two universe conditions of `daoli-wen-li/src/inductive.rs` that `EnvWf` does not state:
    no field lives in a larger universe than its inductive, unless that is always a proposition
    (`LiError::CtorUniverse`), and `largeElim` is set only if the inductive is never a proposition
    or has one constructor whose fields are all propositions. The third clause
    makes the levels declared for `posArrow` domains the real ones; `EnvTypesWf` below does so for
    non-recursive fields, so the two are meant to be used together.

    Subject reduction does not need them, so it is proved without them, and `unsafePropEnv` below
    satisfies `EnvWf` while breaking the second. For the larger calculus of `XingUnifiedMeta`,
    `XingEnvBoundary` proves that dropping either one lets a closed term inhabit the empty type. -/
def EnvUnivWf (env : IndEnv) : Prop :=
  ∀ tag entry, env tag = some entry →
    ∀ spec, (∃ ci, getCtorSpec entry.ctors ci = some spec) →
      (levelIsAlwaysZero entry.arityLvl ∨
        ∀ f, f ∈ spec.fields →
          ∀ lvls, levelLeq (fieldLvl entry.arityLvl lvls f) (instLevel lvls entry.arityLvl)) ∧
      (entry.largeElim = true →
        levelNeverZero entry.arityLvl ∨
          (entry.ctors.length = 1 ∧
            ∀ f, f ∈ spec.fields → ∀ lvls, levelIsAlwaysZero (fieldLvl entry.arityLvl lvls f))) ∧
      (∀ doms dlvls, .posArrow doms dlvls ∈ spec.fields → ∀ Γ lvls, DomsHaveSorts env Γ lvls doms dlvls)

/-- Closedness of all `posArrow` domains (plus sort-typing in every context) in `env`. -/
def EnvTypesWf (env : IndEnv) : Prop :=
  ∀ tag entry, env tag = some entry →
    ∀ spec, (∃ ci, getCtorSpec entry.ctors ci = some spec) →
      (∀ ty l, .nonRec ty l ∈ spec.fields →
        ∀ Γ lvls, HasType env Γ (instUnivTm lvls ty) (.sort (instLevel lvls l))) ∧
      (∀ doms dlvls, .posArrow doms dlvls ∈ spec.fields →
        ∀ Γ lvls d, d ∈ doms → ∃ ld, HasType env Γ (instUnivTm lvls d) (.sort ld))

/-- Exact IH typing lemma for any single field spec (`nonRec`, `directRec`, `posArrow`). -/
theorem ihFnHasType {env : IndEnv} (henv : EnvWf env) (htwf : EnvTypesWf env)
    {Γ : List Tm} {tag ci : Nat} {ml : XingLevel} {lvls : List XingLevel}
    {entry : IndEntry} {spec : CtorSpec}
    (hentry : env tag = some entry) (hspec : getCtorSpec entry.ctors ci = some spec)
    (hgate : allowsMotive entry ml)
    {motive : Tm} {mins : List Tm}
    (hm : HasType env Γ motive (.pi (.ind tag lvls) (.sort ml)))
    (hmins : MinorsHaveType env Γ tag lvls motive 0 entry.ctors mins)
    {f : FieldSpec} {x : Tm} (hfmem : f ∈ spec.fields)
    (hcl : fieldSpecClosed f = true)
    (hx : HasType env Γ x (fieldTm tag lvls f)) :
    match ihFn tag ml lvls motive mins f x, ihDomain motive tag lvls f x with
    | some ih, some dom => HasType env Γ ih dom
    | none, none => True
    | _, _ => False := by
  cases f with
  | nonRec _ _ => trivial
  | directRec =>
    exact HasType.recTm tag ml lvls motive mins x entry hentry hgate hm hmins hx
  | posArrow doms dlvls =>
    have hdomsCl : isClosedAtList 0 (instUnivList lvls doms) = true :=
      instUnivClosedList lvls 0 doms hcl
    have hdsS : ∀ d, d ∈ instUnivList lvls doms → ∃ ld, HasType env Γ d (.sort ld) := by
      intro d hd
      have aux : ∀ xs : List Tm, ∀ y, y ∈ instUnivList lvls xs → ∃ y0, y0 ∈ xs ∧ y = instUnivTm lvls y0 := by
        intro xs y hy
        induction xs with
        | nil => cases hy
        | cons a as iha =>
          cases hy with
          | head => exact ⟨a, List.Mem.head _, rfl⟩
          | tail _ ht =>
            have ⟨y0, hmem0, heq⟩ := iha ht
            exact ⟨y0, List.Mem.tail _ hmem0, heq⟩
      have ⟨d0, hd0, heq⟩ := aux doms d hd
      rw [heq]
      exact (htwf tag entry hentry spec ⟨ci, hspec⟩).2 doms dlvls hfmem Γ lvls d0 hd0
    have hx0 : HasType env Γ (mkApps (shift 0 0 x) (revVars 0))
        (mkPis (instUnivList lvls doms) (.ind tag lvls)) := by
      rw [shiftZero 0 x]; exact hx
    have hres := mkPosArrowIhAux henv hentry hgate (instUnivList lvls doms) 0 hdomsCl hdsS hm hmins hx0
    rw [instUnivListLen lvls doms, Nat.zero_add] at hres
    exact hres

private theorem memZipSpecsArgs {fs : List FieldSpec} {as : List Tm} {f : FieldSpec} {x : Tm}
    (h : (f, x) ∈ zipSpecsArgs fs as) : f ∈ fs := by
  induction fs generalizing as with
  | nil => cases h
  | cons f0 fs ih =>
    cases as with
    | nil => cases h
    | cons a0 as =>
      cases h with
      | head => exact List.Mem.head _
      | tail _ ht => exact List.Mem.tail _ (ih ht)

private theorem argsHaveTypeLookup {env : IndEnv} :
    ∀ {Γ : List Tm} {tag : Nat} {lvls : List XingLevel} {fs : List FieldSpec} {as : List Tm},
      ArgsHaveType env Γ tag lvls fs as →
      ∀ {f : FieldSpec} {x : Tm}, (f, x) ∈ zipSpecsArgs fs as →
        HasType env Γ x (fieldTm tag lvls f)
  | _, _, _, _, _, .nil, _, _, hm => nomatch hm
  | _, _, _, _, _, .cons ha _, _, _, .head _ => ha
  | _, _, _, _, _, .cons _ has, _, _, .tail _ ht => argsHaveTypeLookup has ht

theorem zipSpecsArgsMapSnd :
    ∀ (fs : List FieldSpec) (as : List Tm),
      as.length = fs.length → (zipSpecsArgs fs as).map Prod.snd = as
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | _ :: fs, a :: as, h =>
    congrArg (List.cons a) (zipSpecsArgsMapSnd fs as (congrArg (fun n => n - 1) h))

private theorem iotaSubjectReductionAux {env : IndEnv} (henv : EnvWf env) (htwf : EnvTypesWf env)
    {Γ : List Tm} {tag ci : Nat} {ml : XingLevel} {lvls clvls : List XingLevel}
    {motive : Tm} {minors args : List Tm} {spec : CtorSpec}
    (hspec : lookupCtorSpec env tag ci = some spec) :
    ∀ {t U : Tm}, HasType env Γ t U →
      t = .recTm tag ml lvls motive minors (.ctor tag ci clvls args) →
      HasType env Γ (iotaRhs tag ci ml lvls motive minors args spec.fields) U
  | _, _, .recTm _ _ _ _ _ _ entry hentry hgate hm hmins hmaj, heq => by
    cases heq
    have hspec' : getCtorSpec entry.ctors ci = some spec := by
      unfold lookupCtorSpec at hspec
      rw [hentry] at hspec
      exact hspec
    have hcl : allFieldsClosed spec.fields = true := envLookupClosed henv hentry hspec'
    have ⟨entry2, spec2, he2, hsp2, hargs2, hconvInd⟩ := hasTypeCtorInv henv hmaj
    have ⟨_, hclvls⟩ := convIndInj hconvInd
    subst hclvls
    have hentryEq : entry2 = entry := Option.some.inj (he2.symm.trans hentry)
    subst hentryEq
    have hspEq : spec2 = spec := Option.some.inj (hsp2.symm.trans hspec')
    rw [hspEq] at hargs2
    have ⟨_, hminorTy⟩ := minorsHaveTypeLookup hmins hspec'
    rw [Nat.zero_add] at hminorTy
    have hpeeled := applyFieldArgsTyping henv hcl rfl hargs2 hminorTy
    have hpsCl : pairsFieldsClosed (zipSpecsArgs spec.fields args) = true := by
      have go : ∀ fs as, allFieldsClosed fs = true → pairsFieldsClosed (zipSpecsArgs fs as) = true := by
        intro fs as hfs
        induction fs generalizing as with
        | nil => rfl
        | cons f fs ih =>
          cases as with
          | nil => rfl
          | cons a as =>
            have ⟨hf, hfs'⟩ := boolAndTrue hfs
            exact boolAndIntro hf (ih as hfs')
      exact go spec.fields args hcl
    have hxs : ∀ f x, (f, x) ∈ zipSpecsArgs spec.fields args →
        HasType env Γ x (fieldTm tag clvls f) :=
      fun _ _ hmem => argsHaveTypeLookup hargs2 hmem
    have hihs : ∀ f x, (f, x) ∈ zipSpecsArgs spec.fields args →
        match ihFn tag ml clvls motive minors f x, ihDomain motive tag clvls f x with
        | some ih, some dom => HasType env Γ ih dom
        | none, none => True
        | _, _ => False := by
      intro f x hmem
      have hfmem := memZipSpecsArgs hmem
      have hfcl : fieldSpecClosed f = true := by
        have go : ∀ fs, allFieldsClosed fs = true → ∀ g, g ∈ fs → fieldSpecClosed g = true := by
          intro fs hfs g hg
          induction hg with
          | head => exact (boolAndTrue hfs).1
          | tail _ _ ihg => exact ihg (boolAndTrue hfs).2
        exact go spec.fields hcl f hfmem
      exact ihFnHasType henv htwf hentry hspec' hgate hm hmins hfmem hfcl (hxs f x hmem)
    have happ := applyIhsTyping henv hentry hgate hm hmins (zipSpecsArgs spec.fields args)
      hpsCl hxs hihs hpeeled
    rw [← buildIhsEqFoldr] at happ
    dsimp only [List.reverse_nil, List.nil_append] at happ
    rw [zipSpecsArgsMapSnd spec.fields args (argsHaveTypeLen hargs2)] at happ
    unfold iotaRhs
    dsimp only
    exact happ
  | _, _, .conv ht hB hc, heq =>
    HasType.conv (iotaSubjectReductionAux henv htwf hspec ht heq) hB hc
  | _, _, .var _, heq => Tm.noConfusion heq
  | _, _, .sort _, heq => Tm.noConfusion heq
  | _, _, .pi _ _, heq => Tm.noConfusion heq
  | _, _, .lam _ _, heq => Tm.noConfusion heq
  | _, _, .app _ _, heq => Tm.noConfusion heq
  | _, _, .letBind _ _ _, heq => Tm.noConfusion heq
  | _, _, .ind _ _ _ _, heq => Tm.noConfusion heq
  | _, _, .ctor _ _ _ _ _ _ _ _ _, heq => Tm.noConfusion heq

/-- **ι-Reduction Subject Reduction:** reducing `recTm` on a constructor application
    strictly preserves typing for non-recursive, direct-recursive, and positive-arrow
    inductives under dependent motives and `largeElim` gating. -/
theorem iotaSubjectReduction {env : IndEnv} (henv : EnvWf env) (htwf : EnvTypesWf env)
    {Γ : List Tm} {tag ci : Nat} {ml : XingLevel} {lvls clvls : List XingLevel}
    {motive : Tm} {minors args : List Tm} {spec : CtorSpec} {T : Tm}
    (hspec : lookupCtorSpec env tag ci = some spec)
    (ht : HasType env Γ (.recTm tag ml lvls motive minors (.ctor tag ci clvls args)) T) :
    HasType env Γ (iotaRhs tag ci ml lvls motive minors args spec.fields) T :=
  iotaSubjectReductionAux henv htwf hspec ht rfl

/-- Conversion congruence helpers for `pi`, `mkPis`, `ihDomain`, `mkIhPis`, `mkMinorTypeAux`. -/
theorem convPiCong {env : IndEnv} {A A' B B' : Tm}
    (hA : Conv env A A') (hB : Conv env B B') : Conv env (.pi A B) (.pi A' B') := by
  have ⟨Ac, hA1, hA2⟩ := hA
  have ⟨Bc, hB1, hB2⟩ := hB
  have liftD : ∀ {x y : Tm}, ParSteps env x y → ∀ z, ParSteps env (.pi x z) (.pi y z) := by
    intro x y hxy z
    induction hxy with
    | refl _ => exact ParSteps.refl _
    | step hs _ ih => exact ParSteps.step (ParStep.pi hs (parStepRefl env z)) ih
  have liftC : ∀ {x y : Tm}, ParSteps env x y → ∀ d, ParSteps env (.pi d x) (.pi d y) := by
    intro x y hxy d
    induction hxy with
    | refl _ => exact ParSteps.refl _
    | step hs _ ih => exact ParSteps.step (ParStep.pi (parStepRefl env d) hs) ih
  exact ⟨.pi Ac Bc, parStepsTrans (liftD hA1 B) (liftC hB1 Ac),
                    parStepsTrans (liftD hA2 B') (liftC hB2 Ac)⟩

theorem convMkPisCong {env : IndEnv} :
    ∀ (ds : List Tm) {B B' : Tm}, Conv env B B' → Conv env (mkPis ds B) (mkPis ds B')
  | [], _, _, hB => hB
  | d :: ds, _, _, hB => convPiCong (convRefl env d) (convMkPisCong ds hB)

theorem convIhDomainMotive {env : IndEnv} (henv : EnvWf env) {m m' : Tm}
    (hm : Conv env m m') (tag : Nat) (lvls : List XingLevel) (f : FieldSpec) (x : Tm) :
    match ihDomain m tag lvls f x, ihDomain m' tag lvls f x with
    | none, none => True
    | some d1, some d2 => Conv env d1 d2
    | _, _ => False := by
  cases f with
  | nonRec _ _ => trivial
  | directRec => exact convAppCong hm (convRefl env x)
  | posArrow doms _ =>
    let k := doms.length
    exact convMkPisCong (instUnivList lvls doms)
      (convAppCong (convShift henv k 0 hm) (convRefl env _))

private theorem convMkIhPisGo {env : IndEnv} (henv : EnvWf env) (tag : Nat) (lvls : List XingLevel) :
    ∀ (n : Nat) (ps : List (FieldSpec × Tm)) {m m' ret ret' : Tm},
      Conv env m m' → Conv env ret ret' →
      Conv env (mkIhPisGo tag lvls n m ps ret) (mkIhPisGo tag lvls n m' ps ret')
  | 0, _, _, _, _, _, _, hret => hret
  | _ + 1, [], _, _, _, _, _, hret => hret
  | n + 1, (f, x) :: rest, m, m', ret, ret', hm, hret => by
    have hdom := convIhDomainMotive henv hm tag lvls f x
    dsimp only [mkIhPisGo]
    cases hd1 : ihDomain m tag lvls f x with
    | none =>
      cases hd2 : ihDomain m' tag lvls f x with
      | none => exact convMkIhPisGo henv tag lvls n rest hm hret
      | some _ => rw [hd1, hd2] at hdom; exact False.elim hdom
    | some d1 =>
      cases hd2 : ihDomain m' tag lvls f x with
      | none => rw [hd1, hd2] at hdom; exact False.elim hdom
      | some d2 =>
        rw [hd1, hd2] at hdom
        exact convPiCong hdom
          (convMkIhPisGo henv tag lvls n (shiftPairs 1 0 rest)
            (convShift henv 1 0 hm) (convShift henv 1 0 hret))

theorem convMkIhPisMotive {env : IndEnv} (henv : EnvWf env) (tag : Nat) (lvls : List XingLevel)
    (ps : List (FieldSpec × Tm)) {m m' ret ret' : Tm}
    (hm : Conv env m m') (hret : Conv env ret ret') :
    Conv env (mkIhPis tag lvls m ps ret) (mkIhPis tag lvls m' ps ret') :=
  convMkIhPisGo henv tag lvls ps.length ps hm hret

theorem convMkMinorTypeAuxMotive {env : IndEnv} (henv : EnvWf env) (tag ci : Nat)
    (lvls : List XingLevel) :
    ∀ (fs : List FieldSpec) (acc : List (FieldSpec × Tm)) {m m' : Tm},
      Conv env m m' →
      Conv env (mkMinorTypeAux tag ci lvls m acc fs) (mkMinorTypeAux tag ci lvls m' acc fs)
  | [], acc, _, _, hm =>
    convMkIhPisMotive henv tag lvls acc.reverse hm (convAppCong hm (convRefl env _))
  | f :: fs, acc, _, _, hm =>
    convPiCong (convRefl env (fieldTm tag lvls f))
      (convMkMinorTypeAuxMotive henv tag ci lvls fs ((f, .var 0) :: shiftPairs 1 0 acc)
        (convShift henv 1 0 hm))

/-- Sort-typing of `fieldTm`, `mkPis`, `ihDomain`, `mkIhPis`, and `mkMinorTypeAux`. -/
private theorem mkPisHasSort {env : IndEnv} (henv : EnvWf env) {R : Tm} {lR : XingLevel} :
    ∀ (ds : List Tm) {Γ : List Tm},
      isClosedAtList 0 ds = true →
      (∀ d, d ∈ ds → ∀ Δ, ∃ ld, HasType env Δ d (.sort ld)) →
      HasType env (prependCtx ds Γ) R (.sort lR) →
      ∃ l, HasType env Γ (mkPis ds R) (.sort l)
  | [], _, _, _, hR => ⟨lR, hR⟩
  | d :: ds, Γ, hcl, hdsS, hR => by
    have ⟨hdCl, hdsCl⟩ := boolAndTrue hcl
    have ⟨ld, hdS⟩ := hdsS d (List.Mem.head _) Γ
    have hdsS' : ∀ d', d' ∈ ds → ∀ Δ, ∃ l', HasType env Δ d' (.sort l') :=
      fun d' hmem Δ => hdsS d' (List.Mem.tail _ hmem) Δ
    have ⟨lRest, hRest⟩ := mkPisHasSort henv ds (Γ := d :: Γ) hdsCl hdsS' hR
    exact ⟨.imax ld lRest, HasType.pi hdS hRest⟩

private theorem fieldTmHasSort {env : IndEnv} (henv : EnvWf env) (htwf : EnvTypesWf env)
    {tag ci : Nat} {entry : IndEntry} {spec : CtorSpec}
    (he : env tag = some entry) (hsp : getCtorSpec entry.ctors ci = some spec)
    {f : FieldSpec} (hfmem : f ∈ spec.fields) (hcl : fieldSpecClosed f = true)
    (Γ : List Tm) (lvls : List XingLevel) :
    ∃ lf, HasType env Γ (fieldTm tag lvls f) (.sort lf) := by
  cases f with
  | nonRec ty l =>
    exact ⟨instLevel lvls l, (htwf tag entry he spec ⟨ci, hsp⟩).1 ty l hfmem Γ lvls⟩
  | directRec =>
    exact ⟨instLevel lvls entry.arityLvl, HasType.ind tag lvls entry he⟩
  | posArrow doms dlvls =>
    have hdomsCl : isClosedAtList 0 (instUnivList lvls doms) = true :=
      instUnivClosedList lvls 0 doms hcl
    have hdsS : ∀ d, d ∈ instUnivList lvls doms → ∀ Δ, ∃ ld, HasType env Δ d (.sort ld) := by
      intro d hd Δ
      have aux : ∀ xs : List Tm, ∀ y, y ∈ instUnivList lvls xs → ∃ y0, y0 ∈ xs ∧ y = instUnivTm lvls y0 := by
        intro xs y hy
        induction xs with
        | nil => cases hy
        | cons a as iha =>
          cases hy with
          | head => exact ⟨a, List.Mem.head _, rfl⟩
          | tail _ ht =>
            have ⟨y0, h0, heq⟩ := iha ht
            exact ⟨y0, List.Mem.tail _ h0, heq⟩
      have ⟨d0, hd0, heq⟩ := aux doms d hd
      rw [heq]
      exact (htwf tag entry he spec ⟨ci, hsp⟩).2 doms dlvls hfmem Δ lvls d0 hd0
    exact mkPisHasSort henv (instUnivList lvls doms) hdomsCl hdsS (HasType.ind tag lvls entry he)

private theorem prependCtxIndApp {env : IndEnv} (henv : EnvWf env) {tag : Nat}
    {lvls : List XingLevel} :
    ∀ (ds : List Tm) {Γ : List Tm} {x : Tm} (i : Nat),
      isClosedAtList 0 ds = true →
      HasType env Γ (mkApps (shift i 0 x) (revVars i)) (mkPis ds (.ind tag lvls)) →
      HasType env (prependCtx ds Γ)
        (mkApps (shift (i + ds.length) 0 x) (revVars (i + ds.length))) (.ind tag lvls)
  | [], _, _, _, _, happ => happ
  | d :: ds, Γ, x, i, hcl, happ => by
    have ⟨hdCl, hdsCl⟩ := boolAndTrue hcl
    have happ1 : HasType env (d :: Γ) (shift 1 0 (mkApps (shift i 0 x) (revVars i)))
        (.pi d (mkPis ds (.ind tag lvls))) := by
      have hw := weakening henv Γ d happ
      have hpi : shift 1 0 (mkPis (d :: ds) (.ind tag lvls)) = mkPis (d :: ds) (.ind tag lvls) := by
        rw [shiftMkPisClosed0 hcl]; rfl
      rw [hpi] at hw
      exact hw
    have hvar0 : HasType env (d :: Γ) (.var 0) d := by
      have h : HasType env (d :: Γ) (.var 0) (shift 1 0 d) := HasType.var (Lookup.here Γ d)
      rw [shiftClosed0Eq hdCl] at h
      exact h
    have happ2 := HasType.app happ1 hvar0
    rw [substMkPisClosed0 hdsCl] at happ2
    change HasType env (d :: Γ)
      (.app (shift 1 0 (mkApps (shift i 0 x) (revVars i))) (.var 0))
      (mkPis ds (.ind tag lvls)) at happ2
    rw [mkAppsShiftStep i x] at happ2
    have ih := prependCtxIndApp henv ds (i + 1) hdsCl happ2
    have hlenAdd : (i + 1) + ds.length = i + (ds.length + 1) := by
      calc (i + 1) + ds.length = i + (1 + ds.length) := Nat.add_assoc i 1 ds.length
        _ = i + (ds.length + 1) := congrArg (Nat.add i) (Nat.add_comm 1 ds.length)
    rw [hlenAdd] at ih
    exact ih

private theorem ihDomainHasSort {env : IndEnv} (henv : EnvWf env) (htwf : EnvTypesWf env)
    {tag ci : Nat} {ml : XingLevel} {lvls : List XingLevel} {entry : IndEntry} {spec : CtorSpec}
    (he : env tag = some entry) (hsp : getCtorSpec entry.ctors ci = some spec)
    {Γ : List Tm} {motive : Tm} (hm : HasType env Γ motive (.pi (.ind tag lvls) (.sort ml)))
    {f : FieldSpec} {x : Tm} (hfmem : f ∈ spec.fields) (hcl : fieldSpecClosed f = true)
    (hx : HasType env Γ x (fieldTm tag lvls f)) :
    match ihDomain motive tag lvls f x with
    | none => True
    | some dom => ∃ l, HasType env Γ dom (.sort l) := by
  cases f with
  | nonRec _ _ => trivial
  | directRec => exact ⟨ml, HasType.app hm hx⟩
  | posArrow doms dlvls =>
    have hdomsCl : isClosedAtList 0 (instUnivList lvls doms) = true :=
      instUnivClosedList lvls 0 doms hcl
    have hdsS : ∀ d, d ∈ instUnivList lvls doms → ∀ Δ, ∃ ld, HasType env Δ d (.sort ld) := by
      intro d hd Δ
      have aux : ∀ xs : List Tm, ∀ y, y ∈ instUnivList lvls xs → ∃ y0, y0 ∈ xs ∧ y = instUnivTm lvls y0 := by
        intro xs y hy
        induction xs with
        | nil => cases hy
        | cons a as iha =>
          cases hy with
          | head => exact ⟨a, List.Mem.head _, rfl⟩
          | tail _ ht =>
            have ⟨y0, h0, heq⟩ := iha ht
            exact ⟨y0, List.Mem.tail _ h0, heq⟩
      have ⟨d0, hd0, heq⟩ := aux doms d hd
      rw [heq]
      exact (htwf tag entry he spec ⟨ci, hsp⟩).2 doms dlvls hfmem Δ lvls d0 hd0
    have hmMany : HasType env (prependCtx (instUnivList lvls doms) Γ)
        (shift (instUnivList lvls doms).length 0 motive) (.pi (.ind tag lvls) (.sort ml)) :=
      weakeningMany henv (instUnivList lvls doms) Γ hm
    have hx0 : HasType env Γ (mkApps (shift 0 0 x) (revVars 0))
        (mkPis (instUnivList lvls doms) (.ind tag lvls)) := by
      rw [shiftZero 0 x]; exact hx
    have hxMany := prependCtxIndApp henv (instUnivList lvls doms) 0 hdomsCl hx0
    rw [Nat.zero_add] at hxMany
    have hbody := HasType.app hmMany hxMany
    rw [instUnivListLen lvls doms] at hbody
    exact mkPisHasSort henv (instUnivList lvls doms) hdomsCl hdsS hbody

private theorem mkIhPisGoHasSort {env : IndEnv} (henv : EnvWf env) (htwf : EnvTypesWf env)
    {tag ci : Nat} {ml : XingLevel} {lvls : List XingLevel} {entry : IndEntry} {spec : CtorSpec}
    (he : env tag = some entry) (hsp : getCtorSpec entry.ctors ci = some spec) :
    ∀ (n : Nat) (ps : List (FieldSpec × Tm)) {Γ : List Tm} {motive ret : Tm},
      (∀ f x, (f, x) ∈ ps → f ∈ spec.fields ∧ fieldSpecClosed f = true ∧ HasType env Γ x (fieldTm tag lvls f)) →
      HasType env Γ motive (.pi (.ind tag lvls) (.sort ml)) →
      HasType env Γ ret (.sort ml) →
      ∃ l, HasType env Γ (mkIhPisGo tag lvls n motive ps ret) (.sort l)
  | 0, _, _, _, _, _, _, hret => ⟨ml, hret⟩
  | _ + 1, [], _, _, _, _, _, hret => ⟨ml, hret⟩
  | n + 1, (f, x) :: rest, Γ, motive, ret, hps, hm, hret => by
    have ⟨hfmem, hfcl, hx⟩ := hps f x (List.Mem.head _)
    have hdomS := ihDomainHasSort henv htwf he hsp hm hfmem hfcl hx
    have hrest : ∀ g y, (g, y) ∈ rest → g ∈ spec.fields ∧ fieldSpecClosed g = true ∧ HasType env Γ y (fieldTm tag lvls g) :=
      fun g y h => hps g y (List.Mem.tail _ h)
    dsimp only [mkIhPisGo]
    cases hd : ihDomain motive tag lvls f x with
    | none => exact mkIhPisGoHasSort henv htwf he hsp n rest hrest hm hret
    | some dom =>
      rw [hd] at hdomS
      have ⟨ld, hdomSort⟩ := hdomS
      have hrestShift : ∀ g y, (g, y) ∈ shiftPairs 1 0 rest →
          g ∈ spec.fields ∧ fieldSpecClosed g = true ∧ HasType env (dom :: Γ) y (fieldTm tag lvls g) := by
        intro g y hmem
        have aux : ∀ qs : List (FieldSpec × Tm), (g, y) ∈ shiftPairs 1 0 qs →
            ∃ y0, (g, y0) ∈ qs ∧ y = shift 1 0 y0 := by
          intro qs hq
          induction qs with
          | nil => cases hq
          | cons q qs ihq =>
            cases q with
            | mk g0 y0 =>
              cases hq with
              | head => exact ⟨y0, List.Mem.head _, rfl⟩
              | tail _ ht =>
                have ⟨y1, h1, heq⟩ := ihq ht
                exact ⟨y1, List.Mem.tail _ h1, heq⟩
        have ⟨y0, hy0, heq⟩ := aux rest hmem
        rw [heq]
        have ⟨hgmem, hgcl, hy⟩ := hrest g y0 hy0
        have hw := weakening henv Γ dom hy
        rw [shiftFieldTmClosed 1 0 tag lvls g hgcl] at hw
        exact ⟨hgmem, hgcl, hw⟩
      have hm1 := weakening henv Γ dom hm
      have hret1 := weakening henv Γ dom hret
      have ⟨lRest, hRest⟩ := mkIhPisGoHasSort henv htwf he hsp n (shiftPairs 1 0 rest) hrestShift hm1 hret1
      exact ⟨.imax ld lRest, HasType.pi hdomSort hRest⟩

private theorem mkIhPisHasSort {env : IndEnv} (henv : EnvWf env) (htwf : EnvTypesWf env)
    {tag ci : Nat} {ml : XingLevel} {lvls : List XingLevel} {entry : IndEntry} {spec : CtorSpec}
    (he : env tag = some entry) (hsp : getCtorSpec entry.ctors ci = some spec)
    (ps : List (FieldSpec × Tm)) {Γ : List Tm} {motive ret : Tm}
    (hps : ∀ f x, (f, x) ∈ ps → f ∈ spec.fields ∧ fieldSpecClosed f = true ∧ HasType env Γ x (fieldTm tag lvls f))
    (hm : HasType env Γ motive (.pi (.ind tag lvls) (.sort ml)))
    (hret : HasType env Γ ret (.sort ml)) :
    ∃ l, HasType env Γ (mkIhPis tag lvls motive ps ret) (.sort l) :=
  mkIhPisGoHasSort henv htwf he hsp ps.length ps hps hm hret

/-- Shifting the arguments under one new binder keeps `ArgsHaveType` when the fields are closed. -/
private theorem argsHaveTypeShift {env : IndEnv} (henv : EnvWf env) {Γ : List Tm} (A : Tm)
    {tag : Nat} {lvls : List XingLevel} {fs : List FieldSpec} {as : List Tm}
    (hcl : allFieldsClosed fs = true) (hargs : ArgsHaveType env Γ tag lvls fs as) :
    ArgsHaveType env (A :: Γ) tag lvls fs (shiftList 1 0 as) :=
  weakeningInsertArgs henv [] Γ A hcl hargs

private theorem minorTypeHasSort {env : IndEnv} (henv : EnvWf env) (htwf : EnvTypesWf env)
    {tag ci : Nat} {ml : XingLevel} {lvls : List XingLevel} {entry : IndEntry} {spec : CtorSpec}
    (he : env tag = some entry) (hsp : getCtorSpec entry.ctors ci = some spec)
    {Γ : List Tm} {motive : Tm} (hm : HasType env Γ motive (.pi (.ind tag lvls) (.sort ml))) :
    ∃ l, HasType env Γ (minorType tag ci lvls motive spec.fields) (.sort l) := by
  have hclAll : allFieldsClosed spec.fields = true := envLookupClosed henv he hsp
  have go : ∀ (rem : List FieldSpec) (acc : List (FieldSpec × Tm)) (Δ : List Tm) (m : Tm),
      acc.reverse.map Prod.fst ++ rem = spec.fields →
      (∀ f x, (f, x) ∈ acc → f ∈ spec.fields ∧ fieldSpecClosed f = true ∧ HasType env Δ x (fieldTm tag lvls f)) →
      ArgsHaveType env Δ tag lvls (acc.reverse.map Prod.fst) (acc.reverse.map Prod.snd) →
      HasType env Δ m (.pi (.ind tag lvls) (.sort ml)) →
      ∃ l, HasType env Δ (mkMinorTypeAux tag ci lvls m acc rem) (.sort l) := by
    intro rem
    induction rem with
    | nil =>
      intro acc Δ m hsplit hacc hargs hm0
      have hfst : acc.reverse.map Prod.fst = spec.fields := by
        rw [← listAppendNil (acc.reverse.map Prod.fst)]; exact hsplit
      rw [hfst] at hargs
      have hctor := HasType.ctor tag ci lvls (acc.reverse.map Prod.snd) entry spec he hsp hargs
      have hret := HasType.app hm0 hctor
      have hrev : ∀ f x, (f, x) ∈ acc.reverse →
          f ∈ spec.fields ∧ fieldSpecClosed f = true ∧ HasType env Δ x (fieldTm tag lvls f) := by
        intro f x hmem
        have aux : ∀ xs : List (FieldSpec × Tm), (f, x) ∈ xs.reverse → (f, x) ∈ xs := by
          intro xs hxs
          induction xs with
          | nil => cases hxs
          | cons q qs ih =>
            have hmemApp : ∀ {α : Type} {a : α} {xs ys : List α}, a ∈ xs ++ ys → a ∈ xs ∨ a ∈ ys := by
              intro α a xs ys h
              induction xs with
              | nil => exact Or.inr h
              | cons z zs ihz =>
                cases h with
                | head => exact Or.inl (List.Mem.head _)
                | tail _ ht =>
                  match ihz ht with
                  | Or.inl h1 => exact Or.inl (List.Mem.tail _ h1)
                  | Or.inr h2 => exact Or.inr h2
            rw [listReverseConsClean] at hxs
            match hmemApp hxs with
            | Or.inl h1 => exact List.Mem.tail _ (ih h1)
            | Or.inr h2 =>
              cases h2 with
              | head => exact List.Mem.head _
              | tail _ ht => cases ht
        exact hacc f x (aux acc hmem)
      exact mkIhPisHasSort henv htwf he hsp acc.reverse hrev hm0 hret
    | cons f fs ih =>
      intro acc Δ m hsplit hacc hargs hm0
      have hmemApp : ∀ {α : Type} {a : α} {xs ys : List α}, a ∈ xs ++ ys → a ∈ xs ∨ a ∈ ys := by
        intro α a xs ys h
        induction xs with
        | nil => exact Or.inr h
        | cons z zs ihz =>
          cases h with
          | head => exact Or.inl (List.Mem.head _)
          | tail _ ht =>
            match ihz ht with
            | Or.inl h1 => exact Or.inl (List.Mem.tail _ h1)
            | Or.inr h2 => exact Or.inr h2
      have hfmem : f ∈ spec.fields := by
        rw [← hsplit]
        have : f ∈ f :: fs := List.Mem.head _
        have lift : ∀ {α : Type} {a : α} (xs : List α) {ys : List α}, a ∈ ys → a ∈ xs ++ ys := by
          intro α a xs ys h
          induction xs with
          | nil => exact h
          | cons _ _ ihx => exact List.Mem.tail _ ihx
        exact lift (acc.reverse.map Prod.fst) this
      have hfcl : fieldSpecClosed f = true := by
        have aux : ∀ gs, allFieldsClosed gs = true → ∀ g, g ∈ gs → fieldSpecClosed g = true := by
          intro gs hgs g hg
          induction hg with
          | head => exact (boolAndTrue hgs).1
          | tail _ _ ihg => exact ihg (boolAndTrue hgs).2
        exact aux spec.fields hclAll f hfmem
      have ⟨lf, hdomS⟩ := fieldTmHasSort henv htwf he hsp hfmem hfcl Δ lvls
      have hsplit' : ((f, .var 0) :: shiftPairs 1 0 acc).reverse.map Prod.fst ++ fs = spec.fields := by
        have hp : ∀ ps : List (FieldSpec × Tm), (shiftPairs 1 0 ps).map Prod.fst = ps.map Prod.fst := by
          intro ps; induction ps with
          | nil => rfl
          | cons p ps ihp => exact congrArg (List.cons p.1) ihp
        have hm1 : (((f, Tm.var 0) :: shiftPairs 1 0 acc).reverse).map Prod.fst =
            (acc.reverse.map Prod.fst) ++ [f] := by
          rw [listReverseConsClean, listMapAppend, listMapReverse, hp, listMapReverse]
          rfl
        rw [hm1, listAppendAssoc]
        exact hsplit
      have hacc' : ∀ g y, (g, y) ∈ (f, .var 0) :: shiftPairs 1 0 acc →
          g ∈ spec.fields ∧ fieldSpecClosed g = true ∧
          HasType env (fieldTm tag lvls f :: Δ) y (fieldTm tag lvls g) := by
        intro g y hmem
        cases hmem with
        | head =>
          have hv : HasType env (fieldTm tag lvls f :: Δ) (.var 0) (shift 1 0 (fieldTm tag lvls f)) :=
            HasType.var (Lookup.here Δ (fieldTm tag lvls f))
          rw [shiftFieldTmClosed 1 0 tag lvls f hfcl] at hv
          exact ⟨hfmem, hfcl, hv⟩
        | tail _ ht =>
          have aux : ∀ qs : List (FieldSpec × Tm), (g, y) ∈ shiftPairs 1 0 qs →
              ∃ y0, (g, y0) ∈ qs ∧ y = shift 1 0 y0 := by
            intro qs hq
            induction qs with
            | nil => cases hq
            | cons q qs ihq =>
              cases q with
              | mk g0 y0 =>
                cases hq with
                | head => exact ⟨y0, List.Mem.head _, rfl⟩
                | tail _ htl =>
                  have ⟨y1, h1, heq⟩ := ihq htl
                  exact ⟨y1, List.Mem.tail _ h1, heq⟩
          have ⟨y0, hy0, heq⟩ := aux acc ht
          rw [heq]
          have ⟨hgmem, hgcl, hy⟩ := hacc g y0 hy0
          have hw := weakening henv Δ (fieldTm tag lvls f) hy
          rw [shiftFieldTmClosed 1 0 tag lvls g hgcl] at hw
          exact ⟨hgmem, hgcl, hw⟩
      have haccCl : allFieldsClosed (acc.reverse.map Prod.fst) = true := by
        have aux : ∀ ps : List (FieldSpec × Tm),
            (∀ g y, (g, y) ∈ ps → fieldSpecClosed g = true) →
            allFieldsClosed (ps.reverse.map Prod.fst) = true := by
          intro ps hps
          have hrev : ∀ g y, (g, y) ∈ ps.reverse → fieldSpecClosed g = true := by
            intro g y hmem
            induction ps with
            | nil => cases hmem
            | cons q qs ihq =>
              rw [listReverseConsClean] at hmem
              match hmemApp hmem with
              | Or.inl h1 => exact ihq (fun a b hab => hps a b (List.Mem.tail _ hab)) h1
              | Or.inr h2 =>
                cases h2 with
                | head => exact hps g y (List.Mem.head _)
                | tail _ htl => cases htl
          have go2 : ∀ qs : List (FieldSpec × Tm),
              (∀ g y, (g, y) ∈ qs → fieldSpecClosed g = true) →
              allFieldsClosed (qs.map Prod.fst) = true := by
            intro qs hqs
            induction qs with
            | nil => rfl
            | cons q qs ih2 =>
              exact boolAndIntro (hqs q.1 q.2 (List.Mem.head _))
                (ih2 (fun a b hab => hqs a b (List.Mem.tail _ hab)))
          exact go2 ps.reverse hrev
        exact aux acc (fun g y hy => (hacc g y hy).2.1)
      have hargsShift : ArgsHaveType env (fieldTm tag lvls f :: Δ) tag lvls
          (acc.reverse.map Prod.fst) (shiftList 1 0 (acc.reverse.map Prod.snd)) :=
        argsHaveTypeShift henv (fieldTm tag lvls f) haccCl hargs
      have hargsAppend : ∀ {fs1 fs2 : List FieldSpec} {as1 as2 : List Tm},
          ArgsHaveType env (fieldTm tag lvls f :: Δ) tag lvls fs1 as1 →
          ArgsHaveType env (fieldTm tag lvls f :: Δ) tag lvls fs2 as2 →
          ArgsHaveType env (fieldTm tag lvls f :: Δ) tag lvls (fs1 ++ fs2) (as1 ++ as2) := by
        intro fs1 fs2 as1 as2 h1 h2
        let rec goA : ∀ {gs1 : List FieldSpec} {bs1 : List Tm},
            ArgsHaveType env (fieldTm tag lvls f :: Δ) tag lvls gs1 bs1 →
            ArgsHaveType env (fieldTm tag lvls f :: Δ) tag lvls (gs1 ++ fs2) (bs1 ++ as2)
          | _, _, .nil => h2
          | _, _, .cons hh ht => ArgsHaveType.cons hh (goA ht)
        exact goA h1
      have hargs' : ArgsHaveType env (fieldTm tag lvls f :: Δ) tag lvls
          (((f, Tm.var 0) :: shiftPairs 1 0 acc).reverse.map Prod.fst)
          (((f, Tm.var 0) :: shiftPairs 1 0 acc).reverse.map Prod.snd) := by
        have hp : ∀ ps : List (FieldSpec × Tm), (shiftPairs 1 0 ps).map Prod.fst = ps.map Prod.fst := by
          intro ps; induction ps with
          | nil => rfl
          | cons p ps ihp => exact congrArg (List.cons p.1) ihp
        have hf1 : (((f, Tm.var 0) :: shiftPairs 1 0 acc).reverse).map Prod.fst =
            (acc.reverse.map Prod.fst) ++ [f] := by
          rw [listReverseConsClean, listMapAppend, listMapReverse, hp, listMapReverse]
          rfl
        have hs1 : (((f, Tm.var 0) :: shiftPairs 1 0 acc).reverse).map Prod.snd =
            shiftList 1 0 (acc.reverse.map Prod.snd) ++ [Tm.var 0] := by
          rw [listReverseConsClean, listMapAppend, ← shiftPairsReverse, shiftPairsMapSnd]
          rfl
        rw [hf1, hs1]
        have hv : HasType env (fieldTm tag lvls f :: Δ) (.var 0) (shift 1 0 (fieldTm tag lvls f)) :=
          HasType.var (Lookup.here Δ (fieldTm tag lvls f))
        rw [shiftFieldTmClosed 1 0 tag lvls f hfcl] at hv
        exact hargsAppend hargsShift (ArgsHaveType.cons hv ArgsHaveType.nil)
      have hm1 := weakening henv Δ (fieldTm tag lvls f) hm0
      have ⟨lRest, hRest⟩ := ih ((f, .var 0) :: shiftPairs 1 0 acc) (fieldTm tag lvls f :: Δ)
        (shift 1 0 m) hsplit' hacc' hargs' hm1
      exact ⟨.imax lf lRest, HasType.pi hdomS hRest⟩
  exact go spec.fields [] Γ motive rfl (fun _ _ h => by cases h) ArgsHaveType.nil hm

/-- Minor premise typing is preserved when the motive converts to a well-typed `m'`. -/
private theorem minorsMotiveConv {env : IndEnv} (henv : EnvWf env) (htwf : EnvTypesWf env)
    {Γ : List Tm} {tag : Nat} {lvls : List XingLevel} {m m' : Tm} {ml : XingLevel}
    (hconv : Conv env m m') (hm' : HasType env Γ m' (.pi (.ind tag lvls) (.sort ml)))
    {entry : IndEntry} (he : env tag = some entry) :
    ∀ {ci : Nat} {cs : List CtorSpec} {ms : List Tm},
      (∀ i s, getCtorSpec cs i = some s → getCtorSpec entry.ctors (ci + i) = some s) →
      MinorsHaveType env Γ tag lvls m ci cs ms →
      MinorsHaveType env Γ tag lvls m' ci cs ms
  | _, [], [], _, .nil ci => MinorsHaveType.nil ci
  | ci, c :: cs, m0 :: ms, hsub, .cons hm hms => by
    have hsp : getCtorSpec entry.ctors ci = some c := by
      have h := hsub 0 c rfl; rw [Nat.add_zero] at h; exact h
    have ⟨_, hsort⟩ := minorTypeHasSort henv htwf he hsp hm'
    have hmNew := HasType.conv hm hsort (convMkMinorTypeAuxMotive henv tag ci lvls c.fields [] hconv)
    exact MinorsHaveType.cons hmNew
      (minorsMotiveConv henv htwf hconv hm' he
        (fun j s hj =>
          have hadd : (ci + 1) + j = ci + (j + 1) := by
            calc (ci + 1) + j = ci + (1 + j) := Nat.add_assoc ci 1 j
              _ = ci + (j + 1) := congrArg (Nat.add ci) (Nat.add_comm 1 j)
          hadd ▸ hsub (j + 1) s hj)
        hms)

mutual
  /-- **Full β + ζ + ι Subject Reduction:** single-step reduction (β, ζ, ι, and congruences)
      preserves dependent typing in every well-formed context `Γ`. -/
  theorem betaZetaIotaSubjectReduction {env : IndEnv} (henv : EnvWf env) (htwf : EnvTypesWf env) :
      ∀ {Γ : List Tm} {t t' T : Tm},
        CtxWf env Γ → HasType env Γ t T → Step env t t' → HasType env Γ t' T
    | _, _, _, _, _, .var _, hs => nomatch hs
    | _, _, _, _, _, .sort _, hs => nomatch hs
    | _, _, _, _, _, .ind _ _ _ _, hs => nomatch hs
    | _, _, _, _, hwf, .conv ht hB hc, hs =>
      HasType.conv (betaZetaIotaSubjectReduction henv htwf hwf ht hs) hB hc
    | _, _, _, _, hwf, .pi hA hB, .piDom hd =>
      HasType.pi (betaZetaIotaSubjectReduction henv htwf hwf hA hd)
        (contextConv henv hB hA (convOfStep hd))
    | _, _, _, _, hwf, .pi hA hB, .piCod hc =>
      HasType.pi hA (betaZetaIotaSubjectReduction henv htwf (CtxWf.cons hwf hA) hB hc)
    | _, _, _, _, hwf, .lam hA hb, .lamDom hd => by
      have hA' := betaZetaIotaSubjectReduction henv htwf hwf hA hd
      have hb' := contextConv henv hb hA (convOfStep hd)
      have hpiS : ∃ lB, HasType env _ (.pi _ _) (.sort lB) :=
        match hasTypeValid henv (CtxWf.cons hwf hA) hb with
        | Or.inl ⟨lB, heq⟩ => by rw [heq]; exact ⟨_, HasType.pi hA (HasType.sort lB)⟩
        | Or.inr ⟨lB, hBS⟩ => ⟨_, HasType.pi hA hBS⟩
      have ⟨_, hpi⟩ := hpiS
      exact HasType.conv (HasType.lam hA' hb') hpi
        (convPiCong (convSymm (convOfStep hd)) (convRefl env _))
    | _, _, _, _, hwf, .lam hA hb, .lamBody hb' =>
      HasType.lam hA (betaZetaIotaSubjectReduction henv htwf (CtxWf.cons hwf hA) hb hb')
    | _, _, _, _, hwf, .app (arg := arg) (B := B) hf ha, hs => by
      cases hs with
      | beta dom body _ =>
        have ⟨B0, _, hconvPi, hdomS, hbody⟩ := hasTypeLamInv henv hf
        have ⟨hdomA, hB0B⟩ := convPiInj hconvPi
        have hargDom : HasType env _ arg dom := HasType.conv ha hdomS (convSymm hdomA)
        have hres := substPreservesTypingTop henv hbody hargDom
        have hBSort : ∃ lB, HasType env _ (substAt 0 arg B) (.sort lB) :=
          match hasTypeValid henv hwf hf with
          | Or.inl ⟨_, heq⟩ => Tm.noConfusion heq
          | Or.inr ⟨_, hpiS⟩ =>
            have ⟨_, lB, _, _, hBS⟩ := hasTypePiInv henv hpiS
            ⟨lB, substPreservesTypingTop henv hBS ha⟩
        have ⟨_, hBS⟩ := hBSort
        exact HasType.conv hres hBS (convSubst henv 0 (convRefl env arg) hB0B)
      | appFun hf' =>
        exact HasType.app (betaZetaIotaSubjectReduction henv htwf hwf hf hf') ha
      | appArg ha' =>
        have haNew := betaZetaIotaSubjectReduction henv htwf hwf ha ha'
        have hBSort : ∃ lB, HasType env _ (substAt 0 arg B) (.sort lB) :=
          match hasTypeValid henv hwf hf with
          | Or.inl ⟨_, heq⟩ => Tm.noConfusion heq
          | Or.inr ⟨_, hpiS⟩ =>
            have ⟨_, lB, _, _, hBS⟩ := hasTypePiInv henv hpiS
            ⟨lB, substPreservesTypingTop henv hBS ha⟩
        have ⟨_, hBS⟩ := hBSort
        exact HasType.conv (HasType.app hf haNew) hBS
          (convSubst henv 0 (convSymm (convOfStep ha')) (convRefl env B))
    | _, _, _, _, _, .letBind _ hv hb, .zeta _ _ _ =>
      substPreservesTypingTop henv hb hv
    | _, _, _, _, hwf, .letBind hty hv hb, .letTy hty' => by
      have htyNew := betaZetaIotaSubjectReduction henv htwf hwf hty hty'
      have hvNew := HasType.conv hv htyNew (convOfStep hty')
      have hbNew := contextConv henv hb hty (convOfStep hty')
      exact HasType.letBind htyNew hvNew hbNew
    | _, _, _, _, hwf, .letBind (val := val) (B := B) hty hv hb, .letVal hv' => by
      have hvNew := betaZetaIotaSubjectReduction henv htwf hwf hv hv'
      match hasTypeValid henv (CtxWf.cons hwf hty) hb with
      | Or.inl ⟨_, heq⟩ =>
        rw [heq] at hb ⊢
        exact HasType.letBind hty hvNew hb
      | Or.inr ⟨_, hBS⟩ =>
        exact HasType.conv (HasType.letBind hty hvNew hb)
          (substPreservesTypingTop henv hBS hv)
          (convSubst henv 0 (convSymm (convOfStep hv')) (convRefl env B))
    | _, _, _, _, hwf, .letBind hty hv hb, .letBody hb' =>
      HasType.letBind hty hv (betaZetaIotaSubjectReduction henv htwf (CtxWf.cons hwf hty) hb hb')
    | _, _, _, _, hwf, .ctor tag ci lvls _ entry spec he hsp hargs, .ctorArgs hstepList =>
      HasType.ctor tag ci lvls _ entry spec he hsp
        (argsStepSubjectReduction henv htwf hwf hargs hstepList)
    | _, _, _, _, hwf, .recTm tag ml lvls motive mins maj entry he hgate hm hmins hmaj, hs => by
      cases hs with
      | iota _ _ _ _ _ _ _ _ _ hspec _ _ =>
        exact iotaSubjectReduction henv htwf hspec
          (HasType.recTm tag ml lvls motive mins _ entry he hgate hm hmins hmaj)
      | recMajor hmaj' =>
        rename_i maj'
        exact HasType.conv
          (HasType.recTm tag ml lvls motive mins maj' entry he hgate hm hmins
            (betaZetaIotaSubjectReduction henv htwf hwf hmaj hmaj'))
          (HasType.app hm hmaj)
          (convAppCong (convRefl env motive) (convSymm (convOfStep hmaj')))
      | recMinors hmins' =>
        exact HasType.recTm tag ml lvls motive _ maj entry he hgate hm
          (minorsStepSubjectReduction henv htwf hwf hmins hmins') hmaj
      | recMotive hm' =>
        have hmNew := betaZetaIotaSubjectReduction henv htwf hwf hm hm'
        have hminsNew := minorsMotiveConv henv htwf (convOfStep hm') hmNew he
          (fun i s hi => by rw [Nat.zero_add]; exact hi) hmins
        exact HasType.conv
          (HasType.recTm tag ml lvls _ mins maj entry he hgate hmNew hminsNew hmaj)
          (HasType.app hm hmaj)
          (convAppCong (convSymm (convOfStep hm')) (convRefl env maj))

  private theorem argsStepSubjectReduction {env : IndEnv} (henv : EnvWf env) (htwf : EnvTypesWf env) :
      ∀ {Γ : List Tm} {tag : Nat} {lvls : List XingLevel} {fs : List FieldSpec} {as as' : List Tm},
        CtxWf env Γ → ArgsHaveType env Γ tag lvls fs as → StepList env as as' →
        ArgsHaveType env Γ tag lvls fs as'
    | _, _, _, _, _, _, _, .nil, hst => nomatch hst
    | _, _, _, _, _, _, hwf, .cons hhead htail, .head hs0 =>
      ArgsHaveType.cons (betaZetaIotaSubjectReduction henv htwf hwf hhead hs0) htail
    | _, _, _, _, _, _, hwf, .cons hhead htail, .tail hst0 =>
      ArgsHaveType.cons hhead (argsStepSubjectReduction henv htwf hwf htail hst0)

  private theorem minorsStepSubjectReduction {env : IndEnv} (henv : EnvWf env) (htwf : EnvTypesWf env) :
      ∀ {Γ : List Tm} {tag : Nat} {lvls : List XingLevel} {motive : Tm}
        {ci0 : Nat} {cs : List CtorSpec} {ms ms' : List Tm},
        CtxWf env Γ → MinorsHaveType env Γ tag lvls motive ci0 cs ms → StepList env ms ms' →
        MinorsHaveType env Γ tag lvls motive ci0 cs ms'
    | _, _, _, _, _, _, _, _, _, .nil _, hst => nomatch hst
    | _, _, _, _, _, _, _, _, hwf, .cons hhead htail, .head hs0 =>
      MinorsHaveType.cons (betaZetaIotaSubjectReduction henv htwf hwf hhead hs0) htail
    | _, _, _, _, _, _, _, _, hwf, .cons hhead htail, .tail hst0 =>
      MinorsHaveType.cons hhead (minorsStepSubjectReduction henv htwf hwf htail hst0)
end

/-! ## 6. Universe Level Instantiation Preservation (`indInstUnivPreserves`) -/

/-- Universe instantiation of a context. -/
def instUnivCtx (uArgs : List XingLevel) : List Tm → List Tm
  | [] => []
  | A :: Γ => instUnivTm uArgs A :: instUnivCtx uArgs Γ

theorem lookupInstUniv (uArgs : List XingLevel) :
    ∀ {Γ : List Tm} {k : Nat} {T : Tm},
      Lookup Γ k T → Lookup (instUnivCtx uArgs Γ) k (instUnivTm uArgs T)
  | _, _, _, .here Γ A => by
    rw [instUnivShift uArgs 1 0 A]
    exact Lookup.here (instUnivCtx uArgs Γ) (instUnivTm uArgs A)
  | _, _, _, .there Γ A B k hk => by
    rw [instUnivShift uArgs 1 0 A]
    exact Lookup.there (instUnivCtx uArgs Γ) (instUnivTm uArgs A) (instUnivTm uArgs B) k
      (lookupInstUniv uArgs hk)

mutual
  /-- Universe level substitution preserves typing across all rules (`Ind`, `Ctor`, `Rec`, `Pi`, `Lam`, `App`, `Let`, `Conv`). -/
  theorem instUnivHasType {env : IndEnv} (uArgs : List XingLevel) :
      ∀ {Γ : List Tm} {t T : Tm},
        HasType env Γ t T →
        HasType env (instUnivCtx uArgs Γ) (instUnivTm uArgs t) (instUnivTm uArgs T)
    | _, _, _, .var hk => HasType.var (lookupInstUniv uArgs hk)
    | _, _, _, .sort l => HasType.sort (instLevel uArgs l)
    | _, _, _, .pi hA hB => HasType.pi (instUnivHasType uArgs hA) (instUnivHasType uArgs hB)
    | _, _, _, .lam hA hb => HasType.lam (instUnivHasType uArgs hA) (instUnivHasType uArgs hb)
    | _, _, _, .app hf ha => by
      rw [instUnivSubst uArgs 0 _ _]
      exact HasType.app (instUnivHasType uArgs hf) (instUnivHasType uArgs ha)
    | _, _, _, .letBind hty hv hb => by
      rw [instUnivSubst uArgs 0 _ _]
      exact HasType.letBind (instUnivHasType uArgs hty) (instUnivHasType uArgs hv)
        (instUnivHasType uArgs hb)
    | _, _, _, .ind tag lvls entry he => by
      have hl : (lvls.map (instLevel uArgs)) = lvls.map (instLevel uArgs) := rfl
      show HasType env _ (.ind tag (lvls.map (instLevel uArgs)))
        (.sort (instLevel uArgs (instLevel lvls entry.arityLvl)))
      rw [instLevelComp uArgs lvls entry.arityLvl]
      exact HasType.ind tag (lvls.map (instLevel uArgs)) entry he
    | _, _, _, .ctor tag ci lvls args entry spec he hsp hargs =>
      HasType.ctor tag ci (lvls.map (instLevel uArgs)) (instUnivList uArgs args) entry spec he hsp
        (instUnivArgsHaveType uArgs hargs)
    | _, _, _, .recTm tag ml lvls motive mins maj entry he hgate hm hmins hmaj =>
      HasType.recTm tag (instLevel uArgs ml) (lvls.map (instLevel uArgs))
        (instUnivTm uArgs motive) (instUnivList uArgs mins) (instUnivTm uArgs maj)
        entry he (allowsMotiveInstUniv entry uArgs hgate)
        (instUnivHasType uArgs hm)
        (instUnivMinorsHaveType uArgs hmins)
        (instUnivHasType uArgs hmaj)
    | _, _, _, .conv ht hB hc =>
      HasType.conv (instUnivHasType uArgs ht) (instUnivHasType uArgs hB) (convInstUniv uArgs hc)

  theorem instUnivArgsHaveType {env : IndEnv} (uArgs : List XingLevel)
      {Γ : List Tm} {tag : Nat} {lvls : List XingLevel} :
      ∀ {fs : List FieldSpec} {as : List Tm},
        ArgsHaveType env Γ tag lvls fs as →
        ArgsHaveType env (instUnivCtx uArgs Γ) tag (lvls.map (instLevel uArgs)) fs
          (instUnivList uArgs as)
    | _, _, .nil => ArgsHaveType.nil
    | _, _, .cons (f := f) ha has => by
      have ha' := instUnivHasType uArgs ha
      rw [instUnivFieldTm] at ha'
      exact ArgsHaveType.cons ha' (instUnivArgsHaveType uArgs has)

  theorem instUnivMinorsHaveType {env : IndEnv} (uArgs : List XingLevel)
      {Γ : List Tm} {tag : Nat} {lvls : List XingLevel} {motive : Tm} :
      ∀ {ci : Nat} {cs : List CtorSpec} {ms : List Tm},
        MinorsHaveType env Γ tag lvls motive ci cs ms →
        MinorsHaveType env (instUnivCtx uArgs Γ) tag (lvls.map (instLevel uArgs))
          (instUnivTm uArgs motive) ci cs (instUnivList uArgs ms)
    | _, _, _, .nil ci => MinorsHaveType.nil ci
    | _, _, _, .cons (ci := ci) (c := c) hm hms => by
      have hm' := instUnivHasType uArgs hm
      unfold minorType at hm'
      rw [instUnivMkMinorTypeAux uArgs _ ci _ _ c.fields []] at hm'
      exact MinorsHaveType.cons hm' (instUnivMinorsHaveType uArgs hms)
end

/-- **Combined Universe Instantiation Preservation Theorem:**
    substituting universe levels preserves `IndDecl` identity (`tag`, `numParams`, `largeElim`),
    `StrictPos` for every constructor type, `allowsMotive` gating, and constructor/`Rec` typing. -/
theorem indInstUnivPreserves (uArgs : List XingLevel) (d : IndDecl)
    (hpos : ∀ c, c ∈ d.ctorTys → StrictPos d.numParams c) :
    (d.instSelfInd uArgs).tag = d.tag ∧
    (d.instSelfInd uArgs).numParams = d.numParams ∧
    (d.instSelfInd uArgs).largeElim = d.largeElim ∧
    (∀ c, c ∈ (d.instSelfInd uArgs).ctorTys → StrictPos d.numParams c) ∧
    (∀ {env : IndEnv} {Γ : List Tm} {t T : Tm},
      HasType env Γ t T →
      HasType env (instUnivCtx uArgs Γ) (instUnivTm uArgs t) (instUnivTm uArgs T)) := by
  refine ⟨rfl, rfl, rfl, ?_, fun ht => instUnivHasType uArgs ht⟩
  intro c hc
  have aux : ∀ xs : List IndTy, c ∈ xs.map (instUnivIndTy uArgs) →
      ∃ c0, c0 ∈ xs ∧ c = instUnivIndTy uArgs c0 := by
    intro xs hmem
    induction xs with
    | nil => cases hmem
    | cons a as ih =>
      cases hmem with
      | head => exact ⟨a, List.Mem.head _, rfl⟩
      | tail _ ht =>
        have ⟨c0, h0, heq⟩ := ih ht
        exact ⟨c0, List.Mem.tail _ h0, heq⟩
  have ⟨c0, hc0, heq⟩ := aux d.ctorTys hc
  rw [heq]
  exact instUnivPreservesStrictPos uArgs (hpos c0 hc0)

/-! ## 7. Concrete Non-Recursive, Direct-Recursive & Positive-Arrow Examples -/

/-- Tag assignments for canonical examples (topologically ordered so `tagNat < tagPair, tagList, tagOrd`). -/
def tagBool : Nat := 1
def tagNat  : Nat := 2
def tagPair : Nat := 3
def tagList : Nat := 4
def tagOrd  : Nat := 5
def tagTwoProp : Nat := 6

/-- `Bool : Sort 1` (non-recursive, 2 nullary constructors, large elim allowed). -/
def boolEntry : IndEntry :=
  { tag := tagBool
    arityLvl := .succ .zero
    ctors := [⟨[]⟩, ⟨[]⟩]
    largeElim := true }

/-- `Nat : Sort 1` (direct recursive: `zero`, `succ : Nat → Nat`). -/
def natEntry : IndEntry :=
  { tag := tagNat
    arityLvl := .succ .zero
    ctors := [⟨[]⟩, ⟨[.directRec]⟩]
    largeElim := true }

/-- `PairNat : Sort 1` (non-recursive product of two `Nat`s). -/
def pairEntry : IndEntry :=
  { tag := tagPair
    arityLvl := .succ .zero
    ctors := [⟨[.nonRec (.ind tagNat []) (.succ .zero), .nonRec (.ind tagNat []) (.succ .zero)]⟩]
    largeElim := true }

/-- `ListNat : Sort 1` (recursive container: `nil`, `cons : Nat → ListNat → ListNat`). -/
def listEntry : IndEntry :=
  { tag := tagList
    arityLvl := .succ .zero
    ctors := [⟨[]⟩, ⟨[.nonRec (.ind tagNat []) (.succ .zero), .directRec]⟩]
    largeElim := true }

/-- `Ord : Sort 1` (positive-arrow recursive: `zero`, `succ`, `lim : (Nat → Ord) → Ord`). -/
def ordEntry : IndEntry :=
  { tag := tagOrd
    arityLvl := .succ .zero
    ctors := [⟨[]⟩, ⟨[.directRec]⟩, ⟨[.posArrow [.ind tagNat []] [.succ .zero]]⟩]
    largeElim := true }

/-- `TwoProp : Sort 0` (`Prop` inductive with 2 distinct constructors, large elim REFUSED). -/
def twoPropEntry : IndEntry :=
  { tag := tagTwoProp
    arityLvl := .zero
    ctors := [⟨[]⟩, ⟨[]⟩]
    largeElim := false }

def stdEnv : IndEnv
  | 1 => some boolEntry
  | 2 => some natEntry
  | 3 => some pairEntry
  | 4 => some listEntry
  | 5 => some ordEntry
  | 6 => some twoPropEntry
  | _ => none

theorem stdEnvWf : EnvWf stdEnv := by
  intro tag entry he spec ⟨ci, hsp⟩
  cases tag with
  | zero => nomatch he
  | succ t1 =>
    cases t1 with
    | zero =>
      cases Option.some.inj he
      cases ci with
      | zero => cases Option.some.inj hsp; exact ⟨rfl, rfl⟩
      | succ k => cases k with | zero => cases Option.some.inj hsp; exact ⟨rfl, rfl⟩ | succ _ => nomatch hsp
    | succ t2 =>
      cases t2 with
      | zero =>
        cases Option.some.inj he
        cases ci with
        | zero => cases Option.some.inj hsp; exact ⟨rfl, rfl⟩
        | succ k => cases k with | zero => cases Option.some.inj hsp; exact ⟨rfl, rfl⟩ | succ _ => nomatch hsp
      | succ t3 =>
        cases t3 with
        | zero =>
          cases Option.some.inj he
          cases ci with
          | zero => cases Option.some.inj hsp; exact ⟨rfl, rfl⟩
          | succ _ => nomatch hsp
        | succ t4 =>
          cases t4 with
          | zero =>
            cases Option.some.inj he
            cases ci with
            | zero => cases Option.some.inj hsp; exact ⟨rfl, rfl⟩
            | succ k => cases k with | zero => cases Option.some.inj hsp; exact ⟨rfl, rfl⟩ | succ _ => nomatch hsp
          | succ t5 =>
            cases t5 with
            | zero =>
              cases Option.some.inj he
              cases ci with
              | zero => cases Option.some.inj hsp; exact ⟨rfl, rfl⟩
              | succ k =>
                cases k with
                | zero => cases Option.some.inj hsp; exact ⟨rfl, rfl⟩
                | succ k2 =>
                  cases k2 with
                  | zero => cases Option.some.inj hsp; exact ⟨rfl, rfl⟩
                  | succ _ => nomatch hsp
            | succ t6 =>
              cases t6 with
              | zero =>
                cases Option.some.inj he
                cases ci with
                | zero => cases Option.some.inj hsp; exact ⟨rfl, rfl⟩
                | succ k => cases k with | zero => cases Option.some.inj hsp; exact ⟨rfl, rfl⟩ | succ _ => nomatch hsp
              | succ _ => nomatch he

theorem stdEnvTypesWf : EnvTypesWf stdEnv := by
  intro tag entry he spec ⟨ci, hsp⟩
  constructor
  · intro ty l hmem Γ lvls
    cases tag with
    | zero => nomatch he
    | succ t1 =>
      cases t1 with
      | zero =>
        cases Option.some.inj he
        cases ci with
        | zero => cases Option.some.inj hsp; cases hmem
        | succ k => cases k with | zero => cases Option.some.inj hsp; cases hmem | succ _ => nomatch hsp
      | succ t2 =>
        cases t2 with
        | zero =>
          cases Option.some.inj he
          cases ci with
          | zero => cases Option.some.inj hsp; cases hmem
          | succ k => cases k with | zero => (cases Option.some.inj hsp; cases hmem with | tail _ ht => cases ht) | succ _ => nomatch hsp
        | succ t3 =>
          cases t3 with
          | zero =>
            cases Option.some.inj he
            cases ci with
            | zero =>
              cases Option.some.inj hsp
              cases hmem with
              | head => exact HasType.ind tagNat [] natEntry rfl
              | tail _ ht =>
                cases ht with
                | head => exact HasType.ind tagNat [] natEntry rfl
                | tail _ h2 => cases h2
            | succ _ => nomatch hsp
          | succ t4 =>
            cases t4 with
            | zero =>
              cases Option.some.inj he
              cases ci with
              | zero => cases Option.some.inj hsp; cases hmem
              | succ k =>
                cases k with
                | zero =>
                  cases Option.some.inj hsp
                  cases hmem with
                  | head => exact HasType.ind tagNat [] natEntry rfl
                  | tail _ ht =>
                    cases ht with
                    | tail _ h2 => cases h2
                | succ _ => nomatch hsp
            | succ t5 =>
              cases t5 with
              | zero =>
                cases Option.some.inj he
                cases ci with
                | zero => cases Option.some.inj hsp; cases hmem
                | succ k =>
                  cases k with
                  | zero => cases Option.some.inj hsp; cases hmem with | tail _ ht => cases ht
                  | succ k2 =>
                    cases k2 with
                    | zero => cases Option.some.inj hsp; cases hmem with | tail _ ht => cases ht
                    | succ _ => nomatch hsp
              | succ t6 =>
                cases t6 with
                | zero =>
                  cases Option.some.inj he
                  cases ci with
                  | zero => cases Option.some.inj hsp; cases hmem
                  | succ k => cases k with | zero => cases Option.some.inj hsp; cases hmem | succ _ => nomatch hsp
                | succ _ => nomatch he
  · intro doms dlvls hmem Γ lvls d hd
    cases tag with
    | zero => nomatch he
    | succ t1 =>
      cases t1 with
      | zero =>
        cases Option.some.inj he
        cases ci with
        | zero => cases Option.some.inj hsp; cases hmem
        | succ k => cases k with | zero => cases Option.some.inj hsp; cases hmem | succ _ => nomatch hsp
      | succ t2 =>
        cases t2 with
        | zero =>
          cases Option.some.inj he
          cases ci with
          | zero => cases Option.some.inj hsp; cases hmem
          | succ k => cases k with | zero => (cases Option.some.inj hsp; cases hmem with | tail _ ht => cases ht) | succ _ => nomatch hsp
        | succ t3 =>
          cases t3 with
          | zero =>
            cases Option.some.inj he
            cases ci with
            | zero => cases Option.some.inj hsp; cases hmem with | tail _ ht => cases ht with | tail _ h2 => cases h2
            | succ _ => nomatch hsp
          | succ t4 =>
            cases t4 with
            | zero =>
              cases Option.some.inj he
              cases ci with
              | zero => cases Option.some.inj hsp; cases hmem
              | succ k => cases k with | zero => (cases Option.some.inj hsp; cases hmem with | tail _ ht => cases ht with | tail _ h2 => cases h2) | succ _ => nomatch hsp
            | succ t5 =>
              cases t5 with
              | zero =>
                cases Option.some.inj he
                cases ci with
                | zero => cases Option.some.inj hsp; cases hmem
                | succ k =>
                  cases k with
                  | zero => cases Option.some.inj hsp; cases hmem with | tail _ ht => cases ht
                  | succ k2 =>
                    cases k2 with
                    | zero =>
                      cases Option.some.inj hsp
                      cases hmem with
                      | head =>
                        cases hd with
                        | head => exact ⟨.succ .zero, HasType.ind tagNat [] natEntry rfl⟩
                        | tail _ ht => cases ht
                      | tail _ ht => cases ht
                    | succ _ => nomatch hsp
              | succ t6 =>
                cases t6 with
                | zero =>
                  cases Option.some.inj he
                  cases ci with
                  | zero => cases Option.some.inj hsp; cases hmem
                  | succ k => cases k with | zero => cases Option.some.inj hsp; cases hmem | succ _ => nomatch hsp
                | succ _ => nomatch he

/-! ## 8. Two Sharp Boundary / Counterexample Witnesses (Strictly `#[]`) -/

/-! ### 8.1 Non-Positive Inductive Refutes Consistency (Curry / Mendler Paradox) -/

/-- Simple types for the unrestricted negative-inductive calculus. -/
inductive NegTy where
  | empty
  | bad
  | arr (dom cod : NegTy)

/-- Terms of the unrestricted calculus adding `mk : (Bad → Empty) → Bad` and
    `out : Bad → (Bad → Empty)` with `out (mk f) ↦ f`. -/
inductive NegTm where
  | var (k : Nat)
  | lam (dom : NegTy) (body : NegTm)
  | app (fn arg : NegTm)
  | mk (fn : NegTm)
  | out (x : NegTm)

inductive NegLookup : List NegTy → Nat → NegTy → Prop where
  | here (Γ : List NegTy) (A : NegTy) : NegLookup (A :: Γ) 0 A
  | there (Γ : List NegTy) (A B : NegTy) (k : Nat) :
      NegLookup Γ k A → NegLookup (B :: Γ) (k + 1) A

/-- Typing judgment permitting the non-strictly-positive inductive `(Bad → Empty) → Bad`. -/
inductive NegHasType : List NegTy → NegTm → NegTy → Prop where
  | var {Γ : List NegTy} {k : Nat} {A : NegTy} :
      NegLookup Γ k A → NegHasType Γ (.var k) A
  | lam {Γ : List NegTy} {A B : NegTy} {body : NegTm} :
      NegHasType (A :: Γ) body B → NegHasType Γ (.lam A body) (.arr A B)
  | app {Γ : List NegTy} {fn arg : NegTm} {A B : NegTy} :
      NegHasType Γ fn (.arr A B) → NegHasType Γ arg A → NegHasType Γ (.app fn arg) B
  | mk {Γ : List NegTy} {fn : NegTm} :
      NegHasType Γ fn (.arr .bad .empty) → NegHasType Γ (.mk fn) .bad
  | out {Γ : List NegTy} {x : NegTm} :
      NegHasType Γ x .bad → NegHasType Γ (.out x) (.arr .bad .empty)

/-- The non-strictly-positive constructor field `(SelfInd → False) → SelfInd` is
    rejected by `StrictPos`, yet admitting it produces BOTH:
    1. A closed, well-typed term `app delta (mk delta) : Empty` in `NegHasType []`, AND
    2. A direct semantic refutation of `False` from any type `D` equipped with
       `mk : (D → False) → D` and `out : D → (D → False)` satisfying `∀ f, out (mk f) = f`. -/
theorem nonPositiveInductiveRefutesConsistency :
    ¬ StrictPos 0 (.pi (.pi .selfInd (.base 0)) .selfInd) ∧
    (∃ t : NegTm, NegHasType [] t .empty) ∧
    (∀ (D : Type) (mk : (D → False) → D) (out : D → (D → False)),
      (∀ f : D → False, out (mk f) = f) → False) := by
  have hReject : ¬ StrictPos 0 (.pi (.pi .selfInd (.base 0)) .selfInd) :=
    strictPosRejectsNegArrow
  let delta : NegTm := .lam .bad (.app (.out (.var 0)) (.var 0))
  have hDelta : NegHasType [] delta (.arr .bad .empty) :=
    NegHasType.lam
      (NegHasType.app
        (NegHasType.out (NegHasType.var (NegLookup.here [] .bad)))
        (NegHasType.var (NegLookup.here [] .bad)))
  let omega : NegTm := .mk delta
  have hOmega : NegHasType [] omega .bad := NegHasType.mk hDelta
  have hEmpty : ∃ t : NegTm, NegHasType [] t .empty :=
    ⟨.app delta omega, NegHasType.app hDelta hOmega⟩
  have hFalse : ∀ (D : Type) (mk : (D → False) → D) (out : D → (D → False)),
      (∀ f : D → False, out (mk f) = f) → False := by
    intro D mk out hbeta
    let selfNeg : D → False := fun x => out x x
    let w : D := mk selfNeg
    have hSelf : out w w = selfNeg w := by
      have hw : out (mk selfNeg) = selfNeg := hbeta selfNeg
      exact congrArg (fun g => g w) hw
    exact selfNeg w
  exact ⟨hReject, hEmpty, hFalse⟩

/-! ### 8.2 Large Elimination from `Prop` Breaks Proof Irrelevance -/

/-- Exact gate check: `canLargeElim` refuses `Type` elimination on a 2-constructor `Prop`
    inductive (`TwoProp : Sort 0` with `left`, `right`). -/
theorem propLargeElimGateRefused : canLargeElim .zero 2 false = false := rfl

/-- The standard environment also meets the universe conditions. -/
theorem stdEnvUnivWf : EnvUnivWf stdEnv := by
  have never : levelNeverZero (.succ .zero) := fun _ h => Nat.noConfusion h
  have one : ∀ {g : FieldSpec}, (∀ lvls, levelLeq (fieldLvl (.succ .zero) lvls g) (.succ .zero)) →
      ∀ f, f ∈ [g] → ∀ lvls, levelLeq (fieldLvl (.succ .zero) lvls f) (.succ .zero) := by
    intro g hg f hf
    cases hf with
    | head => exact hg
    | tail _ h => cases h
  have two : ∀ {g h : FieldSpec}, (∀ lvls, levelLeq (fieldLvl (.succ .zero) lvls g) (.succ .zero)) →
      (∀ lvls, levelLeq (fieldLvl (.succ .zero) lvls h) (.succ .zero)) →
      ∀ f, f ∈ [g, h] → ∀ lvls, levelLeq (fieldLvl (.succ .zero) lvls f) (.succ .zero) := by
    intro g h hg hh f hf
    cases hf with
    | head => exact hg
    | tail _ hf => exact one hh f hf
  have refl1 : ∀ _ : List XingLevel, levelLeq (.succ .zero) (.succ .zero) := fun _ _ => Nat.le.refl
  intro tag entry he spec hsp
  match tag, he with
  | 1, he =>
    cases Option.some.inj he
    match hsp with
    | ⟨0, h⟩ | ⟨1, h⟩ =>
      cases Option.some.inj h
      exact ⟨.inr (fun _ hf => nomatch hf), fun _ => .inl never, fun _ _ hf => nomatch hf⟩
  | 2, he =>
    cases Option.some.inj he
    match hsp with
    | ⟨0, h⟩ =>
      cases Option.some.inj h
      exact ⟨.inr (fun _ hf => nomatch hf), fun _ => .inl never, fun _ _ hf => nomatch hf⟩
    | ⟨1, h⟩ =>
      cases Option.some.inj h
      exact ⟨.inr (one refl1), fun _ => .inl never,
        fun _ _ hf => nomatch hf⟩
  | 3, he =>
    cases Option.some.inj he
    match hsp with
    | ⟨0, h⟩ =>
      cases Option.some.inj h
      exact ⟨.inr (two refl1 refl1),
        fun _ => .inl never, fun _ _ hf => nomatch hf⟩
  | 4, he =>
    cases Option.some.inj he
    match hsp with
    | ⟨0, h⟩ =>
      cases Option.some.inj h
      exact ⟨.inr (fun _ hf => nomatch hf), fun _ => .inl never, fun _ _ hf => nomatch hf⟩
    | ⟨1, h⟩ =>
      cases Option.some.inj h
      exact ⟨.inr (two refl1 refl1),
        fun _ => .inl never, fun _ _ hf => nomatch hf⟩
  | 5, he =>
    cases Option.some.inj he
    match hsp with
    | ⟨0, h⟩ =>
      cases Option.some.inj h
      exact ⟨.inr (fun _ hf => nomatch hf), fun _ => .inl never, fun _ _ hf => nomatch hf⟩
    | ⟨1, h⟩ =>
      cases Option.some.inj h
      exact ⟨.inr (one refl1), fun _ => .inl never,
        fun _ _ hf => nomatch hf⟩
    | ⟨2, h⟩ =>
      cases Option.some.inj h
      exact ⟨.inr (one refl1), fun _ => .inl never,
        fun _ _ hf => by
          cases hf with
          | head => exact fun _ _ => ⟨.ind tagNat _ natEntry rfl, trivial⟩
          | tail _ h => cases h⟩
  | 6, he =>
    cases Option.some.inj he
    match hsp with
    | ⟨0, h⟩ | ⟨1, h⟩ =>
      cases Option.some.inj h
      exact ⟨.inl (fun _ => rfl), fun h => Bool.noConfusion h, fun _ _ hf => nomatch hf⟩

/-- Unrestricted variant of `stdEnv` that flips `largeElim := true` on `twoPropEntry`. -/
def twoPropUnsafeEntry : IndEntry :=
  { tag := tagTwoProp
    arityLvl := .zero
    ctors := [⟨[]⟩, ⟨[]⟩]
    largeElim := true }

def unsafePropEnv : IndEnv
  | 1 => some boolEntry
  | 6 => some twoPropUnsafeEntry
  | _ => none

theorem unsafePropEnvWf : EnvWf unsafePropEnv := by
  intro tag entry he spec ⟨ci, hsp⟩
  cases tag with
  | zero => nomatch he
  | succ t1 =>
    cases t1 with
    | zero =>
      cases Option.some.inj he
      cases ci with
      | zero => cases Option.some.inj hsp; exact ⟨rfl, rfl⟩
      | succ k => cases k with | zero => cases Option.some.inj hsp; exact ⟨rfl, rfl⟩ | succ _ => nomatch hsp
    | succ t2 =>
      cases t2 with
      | zero => nomatch he
      | succ t3 =>
        cases t3 with
        | zero => nomatch he
        | succ t4 =>
          cases t4 with
          | zero => nomatch he
          | succ t5 =>
            cases t5 with
            | zero => nomatch he
            | succ t6 =>
              cases t6 with
              | zero =>
                cases Option.some.inj he
                cases ci with
                | zero => cases Option.some.inj hsp; exact ⟨rfl, rfl⟩
                | succ k => cases k with | zero => cases Option.some.inj hsp; exact ⟨rfl, rfl⟩ | succ _ => nomatch hsp
              | succ _ => nomatch he

/-- The gate that `EnvWf` leaves out is exactly what `unsafePropEnv` breaks. -/
theorem unsafePropEnvNotUnivWf : ¬ EnvUnivWf unsafePropEnv := fun h =>
  match (h 6 twoPropUnsafeEntry rfl ⟨[]⟩ ⟨0, rfl⟩).2.1 rfl with
  | .inl never => never (fun _ => 0) rfl
  | .inr one => Nat.noConfusion (Nat.succ.inj one.1)

/-- **Large Elimination from `Prop` Breaks Proof Irrelevance:**
    1. Our safe gate refuses large elimination on `TwoProp` (`canLargeElim .zero 2 false = false`)
       and `¬ allowsMotive twoPropEntry (.succ .zero)`.
    2. Bypassing the gate (`unsafePropEnv`) yields a well-typed discriminator
       `disc : TwoProp → Bool` that maps `left` to `Bool.true` and `right` to `Bool.false`
       via ι-reduction, making the two results **provably non-convertible** (`¬ Conv`).
    3. Semantically, for ANY proposition `P : Prop` with two constructors `p₀ p₁ : P`,
       an eliminator `elim : P → Bool` with `elim p₀ = true` and `elim p₁ = false`
       refutes proof irrelevance (`¬ ∀ a b : P, a = b`). -/
theorem propLargeElimBreaksProofIrrelevance :
    (canLargeElim .zero 2 false = false) ∧
    (¬ allowsMotive twoPropEntry (.succ .zero)) ∧
    (let boolTy := Tm.ind tagBool []
     let twoTy  := Tm.ind tagTwoProp []
     let motive := Tm.lam twoTy boolTy
     let bTrue  := Tm.ctor tagBool 0 [] []
     let bFalse := Tm.ctor tagBool 1 [] []
     let pLeft  := Tm.ctor tagTwoProp 0 [] []
     let pRight := Tm.ctor tagTwoProp 1 [] []
     let dLeft  := Tm.recTm tagTwoProp (.succ .zero) [] motive [bTrue, bFalse] pLeft
     let dRight := Tm.recTm tagTwoProp (.succ .zero) [] motive [bTrue, bFalse] pRight
     HasType unsafePropEnv [] dLeft (.app motive pLeft) ∧
     HasType unsafePropEnv [] dRight (.app motive pRight) ∧
     Step unsafePropEnv dLeft bTrue ∧
     Step unsafePropEnv dRight bFalse ∧
     ¬ Conv unsafePropEnv dLeft dRight) ∧
    (∀ (P : Prop) (p₀ p₁ : P) (elim : P → Bool),
      elim p₀ = true → elim p₁ = false → ¬ (∀ a b : P, a = b)) := by
  have hGate : canLargeElim .zero 2 false = false := rfl
  have hNotAllow : ¬ allowsMotive twoPropEntry (.succ .zero) := by
    intro h
    cases h with
    | inl hFalse => exact Bool.noConfusion hFalse
    | inr hZero =>
      have h10 : (1 : Nat) = 0 := hZero (fun _ => 0)
      exact Nat.noConfusion h10
  let boolTy := Tm.ind tagBool []
  let twoTy  := Tm.ind tagTwoProp []
  let motive := Tm.lam twoTy boolTy
  let bTrue  := Tm.ctor tagBool 0 [] []
  let bFalse := Tm.ctor tagBool 1 [] []
  let pLeft  := Tm.ctor tagTwoProp 0 [] []
  let pRight := Tm.ctor tagTwoProp 1 [] []
  let dLeft  := Tm.recTm tagTwoProp (.succ .zero) [] motive [bTrue, bFalse] pLeft
  let dRight := Tm.recTm tagTwoProp (.succ .zero) [] motive [bTrue, bFalse] pRight
  have hMotive : HasType unsafePropEnv [] motive (.pi twoTy (.sort (.succ .zero))) :=
    HasType.lam (HasType.ind tagTwoProp [] twoPropUnsafeEntry rfl)
      (HasType.ind tagBool [] boolEntry rfl)
  have hBoolTrue : HasType unsafePropEnv [] bTrue boolTy :=
    HasType.ctor tagBool 0 [] [] boolEntry ⟨[]⟩ rfl rfl ArgsHaveType.nil
  have hBoolFalse : HasType unsafePropEnv [] bFalse boolTy :=
    HasType.ctor tagBool 1 [] [] boolEntry ⟨[]⟩ rfl rfl ArgsHaveType.nil
  have hLeft : HasType unsafePropEnv [] pLeft twoTy :=
    HasType.ctor tagTwoProp 0 [] [] twoPropUnsafeEntry ⟨[]⟩ rfl rfl ArgsHaveType.nil
  have hRight : HasType unsafePropEnv [] pRight twoTy :=
    HasType.ctor tagTwoProp 1 [] [] twoPropUnsafeEntry ⟨[]⟩ rfl rfl ArgsHaveType.nil
  have hMinor0 : HasType unsafePropEnv [] bTrue (minorType tagTwoProp 0 [] motive []) := by
    unfold minorType mkMinorTypeAux mkIhPis
    exact HasType.conv hBoolTrue (HasType.app hMotive hLeft) (convSymm (convOfStep (Step.beta _ _ _)))
  have hMinor1 : HasType unsafePropEnv [] bFalse (minorType tagTwoProp 1 [] motive []) := by
    unfold minorType mkMinorTypeAux mkIhPis
    exact HasType.conv hBoolFalse (HasType.app hMotive hRight) (convSymm (convOfStep (Step.beta _ _ _)))
  have hMinors : MinorsHaveType unsafePropEnv [] tagTwoProp [] motive 0 twoPropUnsafeEntry.ctors [bTrue, bFalse] :=
    MinorsHaveType.cons hMinor0 (MinorsHaveType.cons hMinor1 (MinorsHaveType.nil 2))
  have hDL : HasType unsafePropEnv [] dLeft (.app motive pLeft) :=
    HasType.recTm tagTwoProp (.succ .zero) [] motive [bTrue, bFalse] pLeft
      twoPropUnsafeEntry rfl (Or.inl rfl) hMotive hMinors hLeft
  have hDR : HasType unsafePropEnv [] dRight (.app motive pRight) :=
    HasType.recTm tagTwoProp (.succ .zero) [] motive [bTrue, bFalse] pRight
      twoPropUnsafeEntry rfl (Or.inl rfl) hMotive hMinors hRight
  have hStepL : Step unsafePropEnv dLeft bTrue :=
    Step.iota tagTwoProp 0 (.succ .zero) [] [] motive [bTrue, bFalse] [] ⟨[]⟩ rfl rfl (Nat.succ_pos _)
  have hStepR : Step unsafePropEnv dRight bFalse :=
    Step.iota tagTwoProp 1 (.succ .zero) [] [] motive [bTrue, bFalse] [] ⟨[]⟩ rfl rfl (Nat.succ_lt_succ (Nat.succ_pos _))
  have hNotConv : ¬ Conv unsafePropEnv dLeft dRight := by
    intro hConv
    have h1 : Conv unsafePropEnv bTrue dLeft := convSymm (convOfStep hStepL)
    have h2 : Conv unsafePropEnv bTrue dRight := convTrans unsafePropEnvWf h1 hConv
    have h3 : Conv unsafePropEnv bTrue bFalse := convTrans unsafePropEnvWf h2 (convOfStep hStepR)
    have ⟨_, hci, _⟩ := convCtorInj h3
    exact Nat.noConfusion hci
  have hSem : ∀ (P : Prop) (p₀ p₁ : P) (elim : P → Bool),
      elim p₀ = true → elim p₁ = false → ¬ (∀ a b : P, a = b) := by
    intro P p₀ p₁ elim h0 h1 hIrrel
    have htf : true = false := by
      rw [← h0, ← h1, hIrrel p₀ p₁]
    exact Bool.noConfusion htf
  exact ⟨hGate, hNotAllow, ⟨hDL, hDR, hStepL, hStepR, hNotConv⟩, hSem⟩

/-! ### 8.3 Strict-Positivity Counterexample Regression Witnesses -/

/-- Exact `eF`/`eB`/`spec` environment from the non-positive `Empty`-inhabitation counterexample
    (`F = .ind 0 []`, `B = .ind 1 []`, `B.mk : (B → F) → B` as `.nonRec`). -/
def posCounterexampleSpec : CtorSpec :=
  ⟨[.nonRec (.pi (.ind 1 []) (.ind 0 [])) (.imax (.succ .zero) .zero)]⟩

def posCounterexampleEF : IndEntry := ⟨0, .zero, [], true⟩
def posCounterexampleEB : IndEntry := ⟨1, .succ .zero, [posCounterexampleSpec], true⟩

def posCounterexampleEnv : IndEnv
  | 0 => some posCounterexampleEF
  | 1 => some posCounterexampleEB
  | _ => none

/-- Direct negative occurrence of `tag = 1` in `.nonRec` is rejected by `EnvWf`. -/
theorem posCounterexampleRejected : ¬ EnvWf posCounterexampleEnv := by
  intro h
  have hpos := (h 1 posCounterexampleEB rfl posCounterexampleSpec ⟨0, rfl⟩).2
  exact Bool.noConfusion hpos

/-- Direct negative occurrence of `tag = 1` in `.posArrow` domain is rejected by `EnvWf`. -/
def posArrowCounterexampleSpec : CtorSpec :=
  ⟨[.posArrow [.pi (.ind 1 []) (.ind 0 [])] [.imax (.succ .zero) .zero]]⟩

def posArrowCounterexampleEB : IndEntry := ⟨1, .succ .zero, [posArrowCounterexampleSpec], true⟩

def posArrowCounterexampleEnv : IndEnv
  | 0 => some posCounterexampleEF
  | 1 => some posArrowCounterexampleEB
  | _ => none

theorem posCounterexamplePosArrowRejected : ¬ EnvWf posArrowCounterexampleEnv := by
  intro h
  have hpos := (h 1 posArrowCounterexampleEB rfl posArrowCounterexampleSpec ⟨0, rfl⟩).2
  exact Bool.noConfusion hpos

/-- Mutual inductive cycle (`tag = 0` mentions `tag = 1`, `tag = 1` mentions `tag = 0`)
    is rejected by `EnvWf` tag stratification. -/
def posMutualSpecA : CtorSpec :=
  ⟨[.nonRec (.pi (.ind 1 []) (.sort .zero)) (.imax (.succ .zero) .zero)]⟩

def posMutualSpecB : CtorSpec :=
  ⟨[.nonRec (.ind 0 []) (.succ .zero)]⟩

def posMutualEA : IndEntry := ⟨0, .succ .zero, [posMutualSpecA], true⟩
def posMutualEB : IndEntry := ⟨1, .succ .zero, [posMutualSpecB], true⟩

def posMutualEnv : IndEnv
  | 0 => some posMutualEA
  | 1 => some posMutualEB
  | _ => none

theorem posCounterexampleMutualRejected : ¬ EnvWf posMutualEnv := by
  intro h
  have hpos := (h 0 posMutualEA rfl posMutualSpecA ⟨0, rfl⟩).2
  exact Bool.noConfusion hpos

end Dao.Core.WenSemantics.XingInductiveMeta

