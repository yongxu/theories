import Dao.Core.WenSemantics.XingDesc

/-!
# Declarative Typing, Typed Conversion with Function Eta, and Domain-Erased Confluence

Declarative typing (`DHasType`), mutually inductive typed conversion (`DEqTm`) with typed function
η and indexed ι-reduction, bidirectional typing (`DInfer` and `DCheck`), domain-erased parallel
confluence (`ErTm` / `ErParStep` / `ErConv`), structural metatheory, and concrete `wen-native`
derivations and boundary witnesses over `XingDesc`.

**Main theorems.** `erConvChurchRosser`, `deqTm_to_erConv`, `dInfer_to_dHasType`,
`dCheck_to_dHasType`, `dWeakening`, `dSubstPreservesTyping`, `dSubstPreservesTypingDefn`,
`dInstUnivPreservesTyping`, `dCtxWf`, `dHasTypeValidType`, `dWallTaintMonotonic`,
`dXingSubjectReduction`, `eqSymmTyped`, `eqTransTyped`, `eqSubstTyped`, `existsElimTyped`,
`hiddenConstNotDefEqBody`, `fixInLiWallRefused`, `declOrderNeededDesc`,
`emptyDescEnvTypesWf`, `falseDescEnvTypesWf`, `badDeclaredFieldLvlRejected`: every typed
conversion erases to a confluent domain-erased conversion (`β + ζ + ι + δ_local + δ_const + η`),
establishing syntactic `Sort` injectivity and `Sort`/`Pi`/`Ind`/`Ctor` disjointness even in the
presence of typed function η; bidirectional rules embed faithfully into declarative typing;
weakening, substitution, universe instantiation, and wall taint monotonicity hold under the stated
well-formedness premises (`DescEnvWf`, `DescSigWf`, `DescSigDefsWf`, `DCtxWf`); type validity
(`dHasTypeValidType`) holds under `DescEnvWf`, `DescEnvTypesWf` (including exact constructor-field
declared-level typing `fieldsTyped`), `DescSigWf`, `DescSigDefsWf`, and `DCtxWf`; subject reduction
holds for `ζ`/`δ_local`/`δ_const`/typed-`β` under those premises, `dSubjectReductionTypedIota`
packages typed `ι`-conversion given an already-typed RHS (`hR`), and full untyped `DStep` subject
reduction (`dXingSubjectReduction`) holds under explicit `DTypeInj` (which assumes both typed `Pi`
injectivity and the untyped `ι`-preservation case `iotaStep`); and the concrete witnesses inhabit
`Eq.symm`, `Eq.trans`, `Eq.subst`, `Exists.elim`, function η, opaque `Hidden` constants, and
`DescEnvTypesWf` (`emptyDescEnvTypesWf`, `falseDescEnvTypesWf`) while refusing `fix` and exposing
`DescSigDeclOrdered`, `LargeElimOk`, and misdeclared field-universe (`badDeclaredFieldLvlRejected`)
boundaries.

## Scope & Honest Boundaries

- `DHasType` and `DEqTm` contain only semantically sound rules (`β`, `ζ`, canonical indexed `ι`,
  `δ_local`, transparent `δ_const` via `DSig.unfoldOf`, typed function `η`, semantic `LevelEq`,
  equivalence, type conversion, and congruences); no `Pi`/`Ind` injectivity rule is postulated in
  `DEqTm`, keeping `DEqTm` directly sound for set-theoretic / proof-irrelevant models.
- Syntactic `Sort` injectivity, head disjointness, and erased `Pi`/`Ind`/`Ctor` injectivity follow
  from `erConvChurchRosser` + `deqTm_to_erConv` under `DescSigUnfoldClosed` and `DescEnvWf`.
- Type validity (`dHasTypeValidType`) requires `DescEnvWf`, `DescEnvTypesWf` (which enforces both
  synthesized arity/ctor/recursor validity and exact constructor-field declared sort typing via
  `FieldsDeclaredLevelsWf`), `DescSigWf`, `DescSigDefsWf`, and `DCtxWf`.
- Subject reduction is proved for `ζ`, `δ_local`, `δ_const`, and typed-redex `β` under the
  well-formedness premises; `dSubjectReductionTypedIota` is a typed `ι`-conversion witness taking
  RHS typing `hR` as a hypothesis (it does not independently derive preservation of `ι`); and full
  subject reduction for arbitrary untyped `DStep` (`β + ζ + ι + δ_local + δ_const` + congruences)
  holds under explicit `DTypeInj` (whose `iotaStep` field assumes the untyped `ι`-preservation case).
-/

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

namespace Dao.Core.WenSemantics.XingDescTyping

open Dao.Core.WenSemantics.XingUnifiedMeta (
  XingLevel evalLevel instLevel levelAt LevelEq LevelListEq
  levelLeq levelIsAlwaysZero levelNeverZero
  instLevelId instLevelComp instLevelEval instLevelZeroPreserved instLevelCongr levelAtMap
  levelEqRefl levelEqSymm levelEqTrans levelEqSucc levelEqMax levelEqImax
  levelListEqRefl levelListEqSymm levelListEqTrans levelListEqLen levelListEqAt levelListEqMap
  WallMask wallJoin wallLe
  wallLeRefl wallLeTrans wallLeAntisymm wallLeLi wallLeJoinLeft wallLeJoinRight
  wallJoinLub wallJoinMono wallJoinComm wallJoinAssoc wallJoinLiLeft wallJoinLiRight
  natBle natBlt natEqBool natCmp NatCmp natMax imaxNat
)
open Dao.Core.WenSemantics.XingDesc

/-! ## 1. Arithmetic, List, Context, and Telescope Helpers -/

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

theorem boolAndTrue {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · exact ⟨rfl, rfl⟩

theorem boolAndIntro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

theorem boolOrFalse {a b : Bool} (h : (a || b) = false) : a = false ∧ b = false := by
  cases a <;> cases b
  · exact ⟨rfl, rfl⟩
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h

theorem boolOrFalseIntro {a b : Bool} (ha : a = false) (hb : b = false) :
    (a || b) = false := by
  rw [ha, hb]; rfl

theorem natBleTrueLe : ∀ {m n : Nat}, natBle m n = true → m ≤ n
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => Nat.succ_le_succ (natBleTrueLe h)

theorem natBleOfLe : ∀ {m n : Nat}, m ≤ n → natBle m n = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | m + 1, n + 1, h => by
    change natBle m n = true
    exact natBleOfLe (Nat.le_of_succ_le_succ h)

theorem natBleFalseLt : ∀ {m n : Nat}, natBle m n = false → n < m
  | 0, _, h => Bool.noConfusion h
  | _ + 1, 0, _ => Nat.succ_pos _
  | _ + 1, _ + 1, h => Nat.succ_lt_succ (natBleFalseLt h)

theorem natBleOfLt : ∀ {m n : Nat}, n < m → natBle m n = false
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | m + 1, n + 1, h => by
    change natBle m n = false
    exact natBleOfLt (Nat.lt_of_succ_lt_succ h)

theorem natBltTrueLt {m n : Nat} (h : natBlt m n = true) : m < n :=
  natBleTrueLe h

theorem natBltOfLt {m n : Nat} (h : m < n) : natBlt m n = true :=
  natBleOfLe h

theorem natEqBoolTrue : ∀ {m n : Nat}, natEqBool m n = true → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (natEqBoolTrue h)

theorem natEqBoolRefl : ∀ (n : Nat), natEqBool n n = true
  | 0 => rfl
  | n + 1 => natEqBoolRefl n

theorem natCmpLtSpec : ∀ {k j : Nat}, natCmp k j = .lt → k < j
  | 0, 0, h => NatCmp.noConfusion h
  | 0, _ + 1, _ => Nat.succ_pos _
  | _ + 1, 0, h => NatCmp.noConfusion h
  | _ + 1, _ + 1, h => Nat.succ_lt_succ (natCmpLtSpec h)

theorem natCmpEqSpec : ∀ {k j : Nat}, natCmp k j = .eq → k = j
  | 0, 0, _ => rfl
  | 0, _ + 1, h => NatCmp.noConfusion h
  | _ + 1, 0, h => NatCmp.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (natCmpEqSpec h)

theorem natCmpGtSpec : ∀ {k j : Nat}, natCmp k j = .gt → j < k
  | 0, 0, h => NatCmp.noConfusion h
  | 0, _ + 1, h => NatCmp.noConfusion h
  | _ + 1, 0, _ => Nat.succ_pos _
  | _ + 1, _ + 1, h => Nat.succ_lt_succ (natCmpGtSpec h)

theorem natCmpOfLt : ∀ {k j : Nat}, k < j → natCmp k j = .lt
  | 0, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, n + 1, h => by
    change natCmp m n = .lt
    exact natCmpOfLt (Nat.lt_of_succ_lt_succ h)

theorem natCmpOfEq : ∀ {k j : Nat}, k = j → natCmp k j = .eq
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Nat.noConfusion h
  | _ + 1, 0, h => Nat.noConfusion h
  | m + 1, n + 1, h => by
    change natCmp m n = .eq
    exact natCmpOfEq (Nat.succ.inj h)

theorem natCmpOfGt : ∀ {k j : Nat}, j < k → natCmp k j = .gt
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

private theorem natLePredOfLt : ∀ {j k : Nat}, j < k → j ≤ k - 1
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | _, _ + 1, h => Nat.le_of_succ_le_succ h

private theorem natLtAddRight {k m : Nat} (d : Nat) (h : k < m) : k < m + d :=
  Nat.lt_of_lt_of_le h (Nat.le_add_right _ d)

theorem natAddSubCancelLeft : ∀ (a b : Nat), (a + b) - a = b
  | 0, b => by rw [Nat.zero_add, Nat.sub_zero]
  | a + 1, b => by rw [Nat.succ_add, Nat.succ_sub_succ]; exact natAddSubCancelLeft a b

theorem natAddSubOfLe : ∀ {a b : Nat}, a ≤ b → a + (b - a) = b
  | 0, b, _ => by rw [Nat.zero_add, Nat.sub_zero]
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ, Nat.succ_add]
    exact congrArg Nat.succ (natAddSubOfLe (Nat.le_of_succ_le_succ h))

theorem listAppendNil {α : Type} : ∀ (xs : List α), xs ++ [] = xs
  | [] => rfl
  | x :: xs => congrArg (List.cons x) (listAppendNil xs)

theorem listAppendAssoc {α : Type} :
    ∀ (xs ys zs : List α), (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
  | [], _, _ => rfl
  | x :: xs, ys, zs => congrArg (List.cons x) (listAppendAssoc xs ys zs)

theorem listLengthReplicate {α : Type} :
    ∀ (n : Nat) (x : α), (List.replicate n x).length = n
  | 0, _ => rfl
  | n + 1, x => congrArg Nat.succ (listLengthReplicate n x)

theorem listLengthAppend {α : Type} :
    ∀ (xs ys : List α), (xs ++ ys).length = xs.length + ys.length
  | [], ys => (Nat.zero_add ys.length).symm
  | _ :: xs, ys =>
    (congrArg Nat.succ (listLengthAppend xs ys)).trans (Nat.succ_add xs.length ys.length).symm

theorem listMapLen {α β : Type} (f : α → β) :
    ∀ (xs : List α), (xs.map f).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (listMapLen f xs)

theorem listMapAppend {α β : Type} (f : α → β) :
    ∀ (xs ys : List α), (xs ++ ys).map f = xs.map f ++ ys.map f
  | [], _ => rfl
  | _ :: xs, ys => congrArg (List.cons _) (listMapAppend f xs ys)

theorem listMapComp {α β γ : Type} (f : β → γ) (g : α → β) :
    ∀ (xs : List α), (xs.map g).map f = xs.map (fun x => f (g x))
  | [] => rfl
  | _ :: xs => congrArg (List.cons _) (listMapComp f g xs)

theorem listTakeMap {α β : Type} (f : α → β) :
    ∀ (n : Nat) (xs : List α), listTake n (xs.map f) = (listTake n xs).map f
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: xs => congrArg (List.cons (f x)) (listTakeMap f n xs)

theorem listTakeLenLe {α : Type} :
    ∀ (n : Nat) (xs : List α), n ≤ xs.length → (listTake n xs).length = n
  | 0, _, _ => rfl
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, _ :: xs, h => congrArg Nat.succ (listTakeLenLe n xs (Nat.le_of_succ_le_succ h))

theorem listTakeShiftList (d c : Nat) :
    ∀ (n : Nat) (xs : List DTm), listTake n (shiftList d c xs) = shiftList d c (listTake n xs)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: xs => congrArg (List.cons (shift d c x)) (listTakeShiftList d c n xs)

theorem listTakeSubstAtList (j : Nat) (s : DTm) :
    ∀ (n : Nat) (xs : List DTm), listTake n (substAtList j s xs) = substAtList j s (listTake n xs)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: xs => congrArg (List.cons (substAt j s x)) (listTakeSubstAtList j s n xs)

theorem listTakeInstUnivList (sub : Nat → XingLevel) :
    ∀ (n : Nat) (xs : List DTm),
      listTake n (instUnivList sub xs) = instUnivList sub (listTake n xs)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: xs => congrArg (List.cons (instUnivTm sub x)) (listTakeInstUnivList sub n xs)

theorem shiftGetTmOrSort0 (d c : Nat) :
    ∀ (xs : List DTm) (n : Nat),
      shift d c (getTmOrSort0 xs n) = getTmOrSort0 (shiftList d c xs) n
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => shiftGetTmOrSort0 d c xs n

theorem substGetTmOrSort0 (j : Nat) (s : DTm) :
    ∀ (xs : List DTm) (n : Nat),
      substAt j s (getTmOrSort0 xs n) = getTmOrSort0 (substAtList j s xs) n
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => substGetTmOrSort0 j s xs n

theorem instUnivGetTmOrSort0 (sub : Nat → XingLevel) :
    ∀ (xs : List DTm) (n : Nat),
      instUnivTm sub (getTmOrSort0 xs n) = getTmOrSort0 (instUnivList sub xs) n
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => instUnivGetTmOrSort0 sub xs n

theorem appListAppend (fn : DTm) :
    ∀ (xs ys : List DTm), appList fn (xs ++ ys) = appList (appList fn xs) ys
  | [], _ => rfl
  | x :: xs, ys => appListAppend (.app fn x) xs ys

theorem substTopShift11 (t : DTm) : substTop (.var 0) (shift 1 1 t) = t := by
  have aux : ∀ (c : Nat) (u : DTm), substAt c (.var c) (shift 1 (c + 1) u) = u := by
    intro c u
    induction u generalizing c with
    | var k =>
      cases hb : natBle (c + 1) k
      · have hk_le : k ≤ c := Nat.le_of_lt_succ (natBleFalseLt hb)
        show substAt c (.var c)
          (match natBle (c + 1) k with | true => DTm.var (k + 1) | false => DTm.var k) = .var k
        rw [hb]
        cases hc : natCmp k c
        · show (match natCmp k c with | .lt => DTm.var k | .eq => DTm.var c | .gt => DTm.var (k - 1)) = .var k
          rw [hc]
        · have heq := natCmpEqSpec hc
          show (match natCmp k c with | .lt => DTm.var k | .eq => DTm.var c | .gt => DTm.var (k - 1)) = .var k
          rw [hc, heq]
        · exact absurd (natCmpGtSpec hc) (Nat.not_lt_of_ge hk_le)
      · have hlt : c < k + 1 := Nat.lt_trans (Nat.lt_succ_self c) (Nat.lt_succ_of_le (natBleTrueLe hb))
        show substAt c (.var c)
          (match natBle (c + 1) k with | true => DTm.var (k + 1) | false => DTm.var k) = .var k
        rw [hb]
        show (match natCmp (k + 1) c with | .lt => DTm.var (k + 1) | .eq => DTm.var c | .gt => DTm.var ((k + 1) - 1)) = .var k
        rw [natCmpOfGt hlt]; rfl
    | sort _ => rfl
    | const _ _ => rfl
    | ind _ _ => rfl
    | pi d b ihd ihb => exact congr2 DTm.pi (ihd c) (ihb (c + 1))
    | lam d b ihd ihb => exact congr2 DTm.lam (ihd c) (ihb (c + 1))
    | app f a ihf iha => exact congr2 DTm.app (ihf c) (iha c)
    | letBind ty v b iht ihv ihb => exact congr3 DTm.letBind (iht c) (ihv c) (ihb (c + 1))
    | fix ty b iht ihb => exact congr2 DTm.fix (iht c) (ihb (c + 1))
    | ctor _ _ _ => rfl
    | recTm _ _ => rfl
  exact aux 0 t

/-! ### `substArgs` Commutation & Telescope Closedness -/

theorem shiftSubstArgs (d : Nat) :
    ∀ (off c : Nat) (args : List DTm) (t : DTm),
      shift d (c + off) (substArgs c args t) =
        substArgs c (shiftList d off args) (shift d (c + off + args.length) t)
  | _, _, [], _ => rfl
  | off, c, a :: as, t => by
    change shift d (c + off) (substArgs c as (substAt (c + as.length) (shift (c + as.length) 0 a) t)) =
      substArgs c (shiftList d off as)
        (substAt (c + (shiftList d off as).length) (shift (c + (shiftList d off as).length) 0 (shift d off a))
          (shift d (c + off + (as.length + 1)) t))
    rw [shiftSubstArgs d off c as, shiftListLen]
    have hle : c + as.length ≤ c + off + as.length :=
      Nat.add_le_add_right (Nat.le_add_right c off) as.length
    rw [shiftSubstGe d (c + off + as.length) (c + as.length) hle (shift (c + as.length) 0 a) t]
    have hidx1 : c + off + as.length = off + (c + as.length) := by
      rw [Nat.add_assoc, Nat.add_comm off as.length, ← Nat.add_assoc, Nat.add_comm c as.length,
          Nat.add_comm (as.length + c) off, Nat.add_comm as.length c]
    have hsh : shift d (c + off + as.length) (shift (c + as.length) 0 a) =
        shift (c + as.length) 0 (shift d off a) := by
      rw [hidx1]
      exact shiftShift (c + as.length) d 0 off (Nat.zero_le off) a
    rw [hsh]; rfl

theorem shiftSubstArgsClosed (d off c : Nat) (args : List DTm) (t : DTm)
    (hcl : isClosedAt (c + args.length) t = true) :
    shift d (c + off) (substArgs c args t) = substArgs c (shiftList d off args) t := by
  rw [shiftSubstArgs d off c args t]
  have hle : c + args.length ≤ c + off + args.length :=
    Nat.add_le_add_right (Nat.le_add_right c off) args.length
  rw [shiftClosedEq d (c + off + args.length) t (isClosedAtMono hle t hcl)]

theorem shiftTelSubstArgsClosed (d : Nat) :
    ∀ (off c : Nat) (args ts : List DTm),
      (∀ (i : Nat) (ti : DTm), listGetOpt ts i = some ti →
        isClosedAt (c + i + args.length) ti = true) →
      shiftTel d (c + off) (substArgsTel c args ts) =
        substArgsTel c (shiftList d off args) ts
  | _, _, _, [], _ => rfl
  | off, c, args, t :: ts, hcl => by
    unfold substArgsTel shiftTel
    have ht : isClosedAt (c + args.length) t = true := by
      have h0 := hcl 0 t rfl
      rw [Nat.add_zero] at h0; exact h0
    have h1 := shiftSubstArgsClosed d off c args t ht
    have h2 := shiftTelSubstArgsClosed d off (c + 1) args ts (fun i ti hi => by
      have h := hcl (i + 1) ti hi
      have hidx : (c + 1) + i = c + (i + 1) :=
        (Nat.add_assoc c 1 i).trans (congrArg (Nat.add c) (Nat.add_comm 1 i))
      rw [hidx]; exact h)
    have hidx : (c + off) + 1 = (c + 1) + off :=
      (Nat.add_assoc c off 1).trans ((congrArg (Nat.add c) (Nat.add_comm off 1)).trans (Nat.add_assoc c 1 off).symm)
    rw [hidx]
    exact congr2 List.cons h1 h2

theorem substAtSubstArgs (s : DTm) :
    ∀ (off c : Nat) (args : List DTm) (t : DTm),
      substAt (c + off) (shift c 0 s) (substArgs c args t) =
        substArgs c (substAtList off s args)
          (substAt (c + off + args.length) (shift (c + args.length) 0 s) t)
  | _, _, [], _ => rfl
  | off, c, a :: as, t => by
    change substAt (c + off) (shift c 0 s)
        (substArgs c as (substAt (c + as.length) (shift (c + as.length) 0 a) t)) =
      substArgs c (substAtList off s as)
        (substAt (c + (substAtList off s as).length)
          (shift (c + (substAtList off s as).length) 0 (substAt off s a))
          (substAt (c + off + (as.length + 1)) (shift (c + (as.length + 1)) 0 s) t))
    rw [substAtSubstArgs s off c as, substAtListLen]
    have hle : c + as.length ≤ c + off + as.length :=
      Nat.add_le_add_right (Nat.le_add_right c off) as.length
    rw [substComp (c + as.length) (c + off + as.length) hle
        (shift (c + as.length) 0 s) (shift (c + as.length) 0 a) t]
    have hidx1 : c + off + as.length = off + (c + as.length) := by
      rw [Nat.add_assoc, Nat.add_comm off as.length, ← Nat.add_assoc, Nat.add_comm c as.length,
          Nat.add_comm (as.length + c) off, Nat.add_comm as.length c]
    have ha' : substAt (c + off + as.length) (shift (c + as.length) 0 s) (shift (c + as.length) 0 a) =
        shift (c + as.length) 0 (substAt off s a) := by
      rw [hidx1]
      exact (shiftSubstLe (c + as.length) 0 off (Nat.zero_le off) s a).symm
    have hs' : shift 1 (c + as.length) (shift (c + as.length) 0 s) =
        shift (c + (as.length + 1)) 0 s := by
      have h0 : 0 + (c + as.length) = c + as.length := Nat.zero_add _
      have h1 := shiftShift (c + as.length) 1 0 0 (Nat.zero_le 0) s
      rw [h0] at h1
      rw [h1, shiftAdd 1 (c + as.length) 0 s]
      have h2 : 1 + (c + as.length) = c + (as.length + 1) := by
        rw [Nat.add_comm 1 (c + as.length), Nat.add_assoc]
      rw [h2]
    rw [ha', hs']; rfl

theorem substAtSubstArgsClosed (s : DTm) (off c : Nat) (args : List DTm) (t : DTm)
    (hcl : isClosedAt (c + args.length) t = true) :
    substAt (c + off) (shift c 0 s) (substArgs c args t) =
      substArgs c (substAtList off s args) t := by
  rw [substAtSubstArgs s off c args t]
  have hle : c + args.length ≤ c + off + args.length :=
    Nat.add_le_add_right (Nat.le_add_right c off) args.length
  rw [substClosedEq (shift (c + args.length) 0 s) (c + off + args.length) t
      (isClosedAtMono hle t hcl)]

theorem instUnivSubstArgs (sub : Nat → XingLevel) :
    ∀ (c : Nat) (args : List DTm) (t : DTm),
      instUnivTm sub (substArgs c args t) = substArgs c (instUnivList sub args) (instUnivTm sub t)
  | _, [], _ => rfl
  | c, a :: as, t => by
    change instUnivTm sub (substArgs c as (substAt (c + as.length) (shift (c + as.length) 0 a) t)) =
      substArgs c (instUnivList sub as)
        (substAt (c + (instUnivList sub as).length)
          (shift (c + (instUnivList sub as).length) 0 (instUnivTm sub a)) (instUnivTm sub t))
    rw [instUnivSubstArgs sub c as, instUnivSubst, instUnivShift, instUnivListLen]

theorem instUnivSubstArgsTel (sub : Nat → XingLevel) (args : List DTm) :
    ∀ (c : Nat) (ts : List DTm),
      instUnivList sub (substArgsTel c args ts) =
        substArgsTel c (instUnivList sub args) (instUnivList sub ts)
  | _, [] => rfl
  | c, t :: ts =>
    congr2 List.cons (instUnivSubstArgs sub c args t) (instUnivSubstArgsTel sub args (c + 1) ts)

def substAtTel (j : Nat) (s : DTm) : List DTm → List DTm
  | [] => []
  | d :: ds => substAt j s d :: substAtTel (j + 1) (shift 1 0 s) ds

theorem substAtMkLams (s : DTm) :
    ∀ (j : Nat) (ds : List DTm) (body : DTm),
      substAt j s (mkLams ds body) =
        mkLams (substAtTel j s ds) (substAt (j + ds.length) (shift ds.length 0 s) body) := by
  intro j ds
  induction ds generalizing j s with
  | nil => intro body; change substAt j s body = substAt (j + 0) (shift 0 0 s) body; rw [Nat.add_zero, shiftZero]
  | cons d ds ih =>
    intro body
    change DTm.lam (substAt j s d) (substAt (j + 1) (shift 1 0 s) (mkLams ds body)) = _
    rw [ih (shift 1 0 s) (j + 1) body, shiftAdd 1 ds.length 0 s]
    have h1 : (j + 1) + ds.length = j + (ds.length + 1) :=
      (Nat.add_assoc j 1 ds.length).trans (congrArg (Nat.add j) (Nat.add_comm 1 ds.length))
    have h2 : 1 + ds.length = ds.length + 1 := Nat.add_comm 1 ds.length
    rw [h1, h2]; rfl

theorem substAtTelSubstArgsClosed (s : DTm) :
    ∀ (off c : Nat) (args ts : List DTm),
      (∀ (i : Nat) (ti : DTm), listGetOpt ts i = some ti →
        isClosedAt (c + i + args.length) ti = true) →
      substAtTel (c + off) (shift c 0 s) (substArgsTel c args ts) =
        substArgsTel c (substAtList off s args) ts
  | _, _, _, [], _ => rfl
  | off, c, args, t :: ts, hcl => by
    unfold substArgsTel substAtTel
    have ht : isClosedAt (c + args.length) t = true := by
      have h0 := hcl 0 t rfl; rw [Nat.add_zero] at h0; exact h0
    have h1 := substAtSubstArgsClosed s off c args t ht
    have h2 := substAtTelSubstArgsClosed s off (c + 1) args ts (fun i ti hi => by
      have h := hcl (i + 1) ti hi
      have hidx : (c + 1) + i = c + (i + 1) :=
        (Nat.add_assoc c 1 i).trans (congrArg (Nat.add c) (Nat.add_comm 1 i))
      rw [hidx]; exact h)
    have hidx : (c + off) + 1 = (c + 1) + off :=
      (Nat.add_assoc c off 1).trans ((congrArg (Nat.add c) (Nat.add_comm off 1)).trans (Nat.add_assoc c 1 off).symm)
    change substAt (c + off) (shift c 0 s) (substArgs c args t) ::
      substAtTel ((c + off) + 1) (shift 1 0 (shift c 0 s)) (substArgsTel (c + 1) args ts) = _
    rw [hidx, shiftAdd c 1 0 s]
    exact congr2 List.cons h1 h2

/-! ### Closedness of Synthesized Telescopes from `IndDescWf` -/

private theorem isClosedAtAppList (bound : Nat) (fn : DTm) (hfn : isClosedAt bound fn = true) :
    ∀ (xs : List DTm), isClosedAtList bound xs = true → isClosedAt bound (appList fn xs) = true
  | [], _ => hfn
  | x :: xs, hxs =>
    have ⟨hx, hrest⟩ := boolAndTrue hxs
    isClosedAtAppList bound (.app fn x) (boolAndIntro hfn hx) xs hrest

private theorem isClosedAtListAppend (bound : Nat) :
    ∀ {xs ys : List DTm},
      isClosedAtList bound xs = true → isClosedAtList bound ys = true →
      isClosedAtList bound (xs ++ ys) = true
  | [], _, _, hy => hy
  | _ :: _, _, hx, hy =>
    have ⟨hx0, hxs⟩ := boolAndTrue hx
    boolAndIntro hx0 (isClosedAtListAppend bound hxs hy)

private theorem isClosedAtParamVars :
    ∀ (n offset bound : Nat), offset + n ≤ bound → isClosedAtList bound (paramVars n offset) = true
  | 0, _, _, _ => rfl
  | n + 1, offset, bound, hle =>
    boolAndIntro (natBltOfLt hle)
      (isClosedAtParamVars n offset bound (Nat.le_trans (Nat.le_succ _) hle))

private theorem isClosedAtShift (d : Nat) :
    ∀ (c bound : Nat) (t : DTm), c ≤ bound → isClosedAt bound t = true →
      isClosedAt (bound + d) (shift d c t) = true
  | c, bound, .var k, _, hk => by
    have hklt := natBltTrueLt hk
    show isClosedAt (bound + d) (match natBle c k with | true => DTm.var (k + d) | false => DTm.var k) = true
    cases natBle c k
    · exact natBltOfLt (natLtAddRight d hklt)
    · exact natBltOfLt (Nat.add_lt_add_right hklt d)
  | _, _, .sort _, _, _ => rfl
  | _, _, .const _ _, _, _ => rfl
  | _, _, .ind _ _, _, _ => rfl
  | c, bound, .pi a b, hle, h => by
    have ⟨ha, hb⟩ := boolAndTrue h
    have ihb := isClosedAtShift d (c + 1) (bound + 1) b (Nat.succ_le_succ hle) hb
    rw [Nat.succ_add bound d] at ihb
    exact boolAndIntro (isClosedAtShift d c bound a hle ha) ihb
  | c, bound, .lam a b, hle, h => by
    have ⟨ha, hb⟩ := boolAndTrue h
    have ihb := isClosedAtShift d (c + 1) (bound + 1) b (Nat.succ_le_succ hle) hb
    rw [Nat.succ_add bound d] at ihb
    exact boolAndIntro (isClosedAtShift d c bound a hle ha) ihb
  | c, bound, .app f a, hle, h =>
    have ⟨hf, ha⟩ := boolAndTrue h
    boolAndIntro (isClosedAtShift d c bound f hle hf) (isClosedAtShift d c bound a hle ha)
  | c, bound, .letBind ty v b, hle, h => by
    have ⟨h1, hb⟩ := boolAndTrue h
    have ⟨ht, hv⟩ := boolAndTrue h1
    have ihb := isClosedAtShift d (c + 1) (bound + 1) b (Nat.succ_le_succ hle) hb
    rw [Nat.succ_add bound d] at ihb
    exact boolAndIntro (boolAndIntro (isClosedAtShift d c bound ty hle ht)
      (isClosedAtShift d c bound v hle hv)) ihb
  | c, bound, .fix ty b, hle, h => by
    have ⟨ht, hb⟩ := boolAndTrue h
    have ihb := isClosedAtShift d (c + 1) (bound + 1) b (Nat.succ_le_succ hle) hb
    rw [Nat.succ_add bound d] at ihb
    exact boolAndIntro (isClosedAtShift d c bound ty hle ht) ihb
  | _, _, .ctor _ _ _, _, _ => rfl
  | _, _, .recTm _ _, _, _ => rfl

private theorem isClosedAtShiftList (d c bound : Nat) (hle : c ≤ bound) :
    ∀ (xs : List DTm), isClosedAtList bound xs = true →
      isClosedAtList (bound + d) (shiftList d c xs) = true
  | [], _ => rfl
  | x :: xs, h =>
    have ⟨hx, hxs⟩ := boolAndTrue h
    boolAndIntro (isClosedAtShift d c bound x hle hx) (isClosedAtShiftList d c bound hle xs hxs)

private theorem isClosedAtMkPis :
    ∀ (bound : Nat) (ds : List DTm) (ret : DTm),
      (∀ (i : Nat) (ti : DTm), listGetOpt ds i = some ti → isClosedAt (bound + i) ti = true) →
      isClosedAt (bound + ds.length) ret = true →
      isClosedAt bound (mkPis ds ret) = true
  | bound, [], ret, _, hret => by
    change isClosedAt (bound + 0) ret = true at hret
    rw [Nat.add_zero] at hret; exact hret
  | bound, d :: ds, ret, hds, hret => by
    have hd : isClosedAt bound d = true := by
      have h0 := hds 0 d rfl; rw [Nat.add_zero] at h0; exact h0
    have hrest := isClosedAtMkPis (bound + 1) ds ret
      (fun i ti hi => by
        have h := hds (i + 1) ti hi
        have hidx : (bound + 1) + i = bound + (i + 1) :=
          (Nat.add_assoc bound 1 i).trans (congrArg (Nat.add bound) (Nat.add_comm 1 i))
        rw [hidx]; exact h)
      (by
        have hidx : (bound + 1) + ds.length = bound + (ds.length + 1) :=
          (Nat.add_assoc bound 1 ds.length).trans (congrArg (Nat.add bound) (Nat.add_comm 1 ds.length))
        rw [hidx]; exact hret)
    exact boolAndIntro hd hrest

private theorem telWfBoolGetClosed (tag ub : Nat) :
    ∀ (depth : Nat) (tel : List (DTm × XingLevel)),
      telWfBool tag ub depth tel = true →
      ∀ (i : Nat) (ti : DTm), listGetOpt (tel.map Prod.fst) i = some ti →
        isClosedAt (depth + i) ti = true
  | _, [], _, _, _, h => by cases h
  | depth, (ty, lvl) :: rest, hwf, i, ti, hi => by
    have ⟨h1, hrest⟩ := boolAndTrue hwf
    have ⟨h2, _⟩ := boolAndTrue h1
    have ⟨h3, _⟩ := boolAndTrue h2
    have ⟨hcl, _⟩ := boolAndTrue h3
    cases i with
    | zero =>
      cases Option.some.inj hi; rw [Nat.add_zero]; exact hcl
    | succ i' =>
      have h := telWfBoolGetClosed tag ub (depth + 1) rest hrest i' ti hi
      have hidx : (depth + 1) + i' = depth + (i' + 1) :=
        (Nat.add_assoc depth 1 i').trans (congrArg (Nat.add depth) (Nat.add_comm 1 i'))
      rw [hidx] at h; exact h

private theorem instUnivListGetOpt (sub : Nat → XingLevel) :
    ∀ (xs : List DTm) (i : Nat) (ti : DTm),
      listGetOpt (instUnivList sub xs) i = some ti →
      ∃ t₀, listGetOpt xs i = some t₀ ∧ ti = instUnivTm sub t₀
  | [], _, _, h => by cases h
  | x :: _, 0, ti, h => ⟨x, rfl, (Option.some.inj h).symm⟩
  | _ :: xs, i + 1, ti, h => instUnivListGetOpt sub xs i ti h

private theorem shiftTelGetOpt (d : Nat) :
    ∀ (c : Nat) (xs : List DTm) (i : Nat) (ti : DTm),
      listGetOpt (shiftTel d c xs) i = some ti →
      ∃ t₀, listGetOpt xs i = some t₀ ∧ ti = shift d (c + i) t₀
  | _, [], _, _, h => by cases h
  | c, x :: _, 0, ti, h => ⟨x, rfl, by rw [Nat.add_zero]; exact (Option.some.inj h).symm⟩
  | c, _ :: xs, i + 1, ti, h => by
    have ⟨t₀, ht₀, heq⟩ := shiftTelGetOpt d (c + 1) xs i ti h
    have hidx : (c + 1) + i = c + (i + 1) :=
      (Nat.add_assoc c 1 i).trans (congrArg (Nat.add c) (Nat.add_comm 1 i))
    rw [hidx] at heq
    exact ⟨t₀, ht₀, heq⟩

private theorem listGetOptAppend {α : Type} :
    ∀ (xs ys : List α) (i : Nat) (v : α),
      listGetOpt (xs ++ ys) i = some v →
      (i < xs.length ∧ listGetOpt xs i = some v) ∨
      (xs.length ≤ i ∧ listGetOpt ys (i - xs.length) = some v)
  | [], ys, i, v, h => .inr ⟨Nat.zero_le i, by change listGetOpt ys (i - 0) = some v; rw [Nat.sub_zero]; exact h⟩
  | x :: xs, ys, 0, v, h => .inl ⟨Nat.succ_pos _, h⟩
  | _ :: xs, ys, i + 1, v, h =>
    match listGetOptAppend xs ys i v h with
    | .inl ⟨hlt, hget⟩ => .inl ⟨Nat.succ_lt_succ hlt, hget⟩
    | .inr ⟨hle, hget⟩ => .inr ⟨Nat.succ_le_succ hle, by
        change listGetOpt ys (i + 1 - (xs.length + 1)) = some v
        rw [Nat.succ_sub_succ]; exact hget⟩

theorem indArityClosed {tag : Nat} {d : IndDesc} (hwf : IndDescWf tag d) (lvls : List XingLevel) :
    isClosedAt 0 (indArity d lvls) = true := by
  unfold indArity
  refine isClosedAtMkPis 0 _ _ ?_ rfl
  intro i ti hi
  rw [Nat.zero_add]
  cases listGetOptAppend _ _ i ti hi with
  | inl h =>
    have ⟨t₀, ht₀, heq⟩ := instUnivListGetOpt (levelAt lvls) _ i ti h.2
    rw [heq]
    have hcl := telWfBoolGetClosed tag d.univParams 0 d.params hwf.paramsWf i t₀ ht₀
    rw [Nat.zero_add] at hcl
    exact instUnivClosed (levelAt lvls) i t₀ hcl
  | inr h =>
    have ⟨t₀, ht₀, heq⟩ := instUnivListGetOpt (levelAt lvls) _ _ ti h.2
    rw [heq]
    have hcl := telWfBoolGetClosed tag d.univParams d.params.length d.indices hwf.indicesWf
      (i - (instUnivList (levelAt lvls) (d.params.map Prod.fst)).length) t₀ ht₀
    rw [instUnivListLen, listMapLen] at hcl
    have hlen : d.params.length ≤ i := by
      have h1 := h.1; rw [instUnivListLen, listMapLen] at h1; exact h1
    have heq' : d.params.length + (i - d.params.length) = i := natAddSubOfLe hlen
    rw [heq'] at hcl
    exact instUnivClosed (levelAt lvls) i t₀ hcl

private theorem ctorsDescWfGet {tag ub P M : Nat} :
    ∀ {cs : List CtorDesc} {ci : Nat} {c : CtorDesc},
      ctorsDescWfBool tag ub P M cs = true →
      getCtorDesc cs ci = some c →
      ctorDescWfBool tag ub P M c = true
  | [], _, _, _, h => by cases h
  | c :: _, 0, _, hwf, hget => by
    cases Option.some.inj hget
    exact (boolAndTrue hwf).1
  | _ :: cs, ci + 1, _, hwf, hget =>
    ctorsDescWfGet (boolAndTrue hwf).2 hget

private theorem descFieldsWfGet {tag ub M : Nat} :
    ∀ {fs : List DescField} {depth i : Nat} {f : DescField},
      descFieldsWfBool tag ub M depth fs = true →
      listGetOpt fs i = some f →
      descFieldWfBool tag ub M (depth + i) f = true
  | [], _, _, _, _, h => by cases h
  | f :: _, depth, 0, _, hwf, hget => by
    cases Option.some.inj hget
    rw [Nat.add_zero]
    exact (boolAndTrue hwf).1
  | _ :: fs, depth, i + 1, _, hwf, hget => by
    have h := descFieldsWfGet (boolAndTrue hwf).2 hget
    have hidx : (depth + 1) + i = depth + (i + 1) :=
      (Nat.add_assoc depth 1 i).trans (congrArg (Nat.add depth) (Nat.add_comm 1 i))
    rw [hidx] at h; exact h

private theorem ctorFieldTypesGetOpt (tag : Nat) (lvls : List XingLevel) (P : Nat) :
    ∀ (j : Nat) (fs : List DescField) (i : Nat) (ti : DTm),
      listGetOpt (ctorFieldTypes tag lvls P j fs) i = some ti →
      ∃ f, listGetOpt fs i = some f ∧ ti = ctorFieldType tag lvls P (j + i) f
  | _, [], _, _, h => by cases h
  | j, f :: _, 0, ti, h => ⟨f, rfl, by rw [Nat.add_zero]; exact (Option.some.inj h).symm⟩
  | j, _ :: fs, i + 1, ti, h => by
    have ⟨f, hf, heq⟩ := ctorFieldTypesGetOpt tag lvls P (j + 1) fs i ti h
    have hidx : (j + 1) + i = j + (i + 1) :=
      (Nat.add_assoc j 1 i).trans (congrArg (Nat.add j) (Nat.add_comm 1 i))
    rw [hidx] at heq
    exact ⟨f, hf, heq⟩

private theorem ctorFieldTypesLen (tag : Nat) (lvls : List XingLevel) (P : Nat) :
    ∀ (j : Nat) (fs : List DescField), (ctorFieldTypes tag lvls P j fs).length = fs.length
  | _, [] => rfl
  | j, _ :: fs => congrArg Nat.succ (ctorFieldTypesLen tag lvls P (j + 1) fs)

private theorem ctorFieldTypeClosed {tag ub M P j : Nat} {f : DescField}
    (hwf : descFieldWfBool tag ub M (P + j) f = true) (lvls : List XingLevel) :
    isClosedAt (P + j) (ctorFieldType tag lvls P j f) = true := by
  cases f with
  | plain ty lvl =>
    unfold descFieldWfBool at hwf
    have ⟨h1, _⟩ := boolAndTrue hwf
    have ⟨h2, _⟩ := boolAndTrue h1
    have ⟨hcl, _⟩ := boolAndTrue h2
    exact instUnivClosed (levelAt lvls) (P + j) ty hcl
  | recField binders retIndices =>
    unfold descFieldWfBool at hwf
    have ⟨h1, _⟩ := boolAndTrue hwf
    have ⟨h2, _⟩ := boolAndTrue h1
    have ⟨h3, hretCl⟩ := boolAndTrue h2
    have ⟨hbWf, _⟩ := boolAndTrue h3
    unfold ctorFieldType
    refine isClosedAtMkPis (P + j) _ _ ?_ ?_
    · intro i ti hi
      have ⟨t₀, ht₀, heq⟩ := instUnivListGetOpt (levelAt lvls) _ i ti hi
      rw [heq]
      exact instUnivClosed (levelAt lvls) _ t₀ (telWfBoolGetClosed tag ub (P + j) binders hbWf i t₀ ht₀)
    · rw [instUnivListLen, listMapLen]
      refine isClosedAtAppList _ _ rfl _ (isClosedAtListAppend _ ?_ ?_)
      · refine isClosedAtParamVars P (j + binders.length) (P + j + binders.length) ?_
        have hidx : j + binders.length + P = P + j + binders.length := by
          rw [Nat.add_comm (j + binders.length) P, Nat.add_assoc]
        rw [hidx]; exact Nat.le_refl _
      · exact instUnivClosedList (levelAt lvls) _ retIndices hretCl

theorem ctorTypeClosed {tag ci : Nat} {d : IndDesc} {c : CtorDesc}
    (hwf : IndDescWf tag d) (hc : getCtorDesc d.ctors ci = some c) (lvls : List XingLevel) :
    isClosedAt 0 (ctorType tag d c lvls) = true := by
  have hcWf := ctorsDescWfGet hwf.ctorsWf hc
  unfold ctorDescWfBool at hcWf
  have ⟨h1, _⟩ := boolAndTrue hcWf
  have ⟨h2, _⟩ := boolAndTrue h1
  have ⟨h3, hretCl⟩ := boolAndTrue h2
  have ⟨hfWf, _⟩ := boolAndTrue h3
  unfold ctorType
  refine isClosedAtMkPis 0 _ _ ?_ ?_
  · intro i ti hi
    rw [Nat.zero_add]
    have ⟨t₀, ht₀, heq⟩ := instUnivListGetOpt (levelAt lvls) _ i ti hi
    rw [heq]
    have hcl := telWfBoolGetClosed tag d.univParams 0 d.params hwf.paramsWf i t₀ ht₀
    rw [Nat.zero_add] at hcl
    exact instUnivClosed (levelAt lvls) i t₀ hcl
  · rw [Nat.zero_add, instUnivListLen, listMapLen]
    refine isClosedAtMkPis d.params.length _ _ ?_ ?_
    · intro i ti hi
      have ⟨f, hf, heq⟩ := ctorFieldTypesGetOpt tag lvls d.params.length 0 c.fields i ti hi
      rw [Nat.zero_add] at heq
      rw [heq]
      exact ctorFieldTypeClosed (descFieldsWfGet hfWf hf) lvls
    · rw [ctorFieldTypesLen]
      refine isClosedAtAppList _ _ rfl _ (isClosedAtListAppend _ ?_ ?_)
      · refine isClosedAtParamVars d.params.length c.fields.length (d.params.length + c.fields.length) ?_
        rw [Nat.add_comm]; exact Nat.le_refl _
      · exact instUnivClosedList (levelAt lvls) _ c.retIndices hretCl

private theorem minorFieldTypesGetOpt (tag : Nat) (lvls : List XingLevel) (P : Nat) :
    ∀ (j : Nat) (fs : List DescField) (i : Nat) (ti : DTm),
      listGetOpt (minorFieldTypes tag lvls P j fs) i = some ti →
      ∃ f, listGetOpt fs i = some f ∧ ti = shift 1 (j + i) (ctorFieldType tag lvls P (j + i) f)
  | _, [], _, _, h => by cases h
  | j, f :: _, 0, ti, h => ⟨f, rfl, by rw [Nat.add_zero]; exact (Option.some.inj h).symm⟩
  | j, _ :: fs, i + 1, ti, h => by
    have ⟨f, hf, heq⟩ := minorFieldTypesGetOpt tag lvls P (j + 1) fs i ti h
    have hidx : (j + 1) + i = j + (i + 1) :=
      (Nat.add_assoc j 1 i).trans (congrArg (Nat.add j) (Nat.add_comm 1 i))
    rw [hidx] at heq
    exact ⟨f, hf, heq⟩

private theorem minorFieldTypesLen (tag : Nat) (lvls : List XingLevel) (P : Nat) :
    ∀ (j : Nat) (fs : List DescField), (minorFieldTypes tag lvls P j fs).length = fs.length
  | _, [] => rfl
  | j, _ :: fs => congrArg Nat.succ (minorFieldTypesLen tag lvls P (j + 1) fs)

private theorem minorIhTypesLen (lvls : List XingLevel) (F : Nat) :
    ∀ (j r : Nat) (fs : List DescField), (minorIhTypes lvls F j r fs).length = countRecFields fs
  | _, _, [] => rfl
  | j, r, .plain _ _ :: fs => minorIhTypesLen lvls F (j + 1) r fs
  | j, r, .recField _ _ :: fs => congrArg Nat.succ (minorIhTypesLen lvls F (j + 1) (r + 1) fs)

private theorem shiftTelLen (d : Nat) : ∀ (c : Nat) (ts : List DTm), (shiftTel d c ts).length = ts.length
  | _, [] => rfl
  | c, _ :: ts => congrArg Nat.succ (shiftTelLen d (c + 1) ts)

private theorem minorIhTypesClosed {tag ub M P F : Nat} (lvls : List XingLevel) :
    ∀ (j r : Nat) (fs : List DescField),
      j + fs.length = F →
      descFieldsWfBool tag ub M (P + j) fs = true →
      ∀ (i : Nat) (ti : DTm), listGetOpt (minorIhTypes lvls F j r fs) i = some ti →
        isClosedAt (P + 1 + F + (r + i)) ti = true
  | _, _, [], _, _, _, _, h => by cases h
  | j, r, .plain _ _ :: fs, hlen, hwf, i, ti, hi => by
    have hlen' : (j + 1) + fs.length = F := by
      have h1 : (j + 1) + fs.length = j + (fs.length + 1) :=
        (Nat.add_assoc j 1 fs.length).trans (congrArg (Nat.add j) (Nat.add_comm 1 fs.length))
      rw [h1]; exact hlen
    have hwf' := (boolAndTrue hwf).2
    rw [Nat.add_assoc P j 1] at hwf'
    exact minorIhTypesClosed lvls (j + 1) r fs hlen' hwf' i ti hi
  | j, r, .recField binders retIndices :: fs, hlen, hwf, i, ti, hi => by
    have ⟨hfWf, hrestWf⟩ := boolAndTrue hwf
    cases i with
    | zero =>
      cases Option.some.inj hi
      rw [Nat.add_zero]
      unfold descFieldWfBool at hfWf
      have ⟨h1, _⟩ := boolAndTrue hfWf
      have ⟨h2, _⟩ := boolAndTrue h1
      have ⟨h3, hretCl⟩ := boolAndTrue h2
      have ⟨hbWf, _⟩ := boolAndTrue h3
      unfold mkIhTerm
      have hbLen : (shiftTel (r + (F - j)) 0 (shiftTel 1 j (instUnivList (levelAt lvls) (binders.map Prod.fst)))).length =
          binders.length := by
        rw [shiftTelLen, shiftTelLen, instUnivListLen, listMapLen]
      have hFj : j < F := by
        rw [← hlen]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self j)
          (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le fs.length)) j)
      have hAdd : P + j + 1 + (r + (F - j)) = P + 1 + F + r := by
        have hsub : j + (F - j) = F := natAddSubOfLe (Nat.le_of_lt hFj)
        calc P + j + 1 + (r + (F - j))
            = P + (j + 1 + (r + (F - j))) := by rw [Nat.add_assoc P j 1, Nat.add_assoc P (j + 1) _]
          _ = P + (1 + ((j + (F - j)) + r)) := by
                congr 1
                rw [Nat.add_comm r (F - j), Nat.add_comm j 1, Nat.add_assoc 1 j _,
                    ← Nat.add_assoc j (F - j) r]
          _ = P + (1 + (F + r)) := by rw [hsub]
          _ = P + 1 + F + r := by rw [← Nat.add_assoc P 1 _, ← Nat.add_assoc (P + 1) F r]
      refine isClosedAtMkPis (P + 1 + F + r) _ _ ?_ ?_
      · intro k tk hk
        have ⟨t1, ht1, heq1⟩ := shiftTelGetOpt (r + (F - j)) 0 _ k tk hk
        have ⟨t2, ht2, heq2⟩ := shiftTelGetOpt 1 j _ k t1 ht1
        have ⟨t0, ht0, heq3⟩ := instUnivListGetOpt (levelAt lvls) _ k t2 ht2
        rw [heq1, heq2, heq3, Nat.zero_add]
        have hcl0 := instUnivClosed (levelAt lvls) (P + j + k) t0
          (telWfBoolGetClosed tag ub (P + j) binders hbWf k t0 ht0)
        have hle1 : j + k ≤ P + j + k := Nat.add_le_add_right (Nat.le_add_left j P) k
        have hcl1 := isClosedAtShift 1 (j + k) (P + j + k) _ hle1 hcl0
        have hcl2 := isClosedAtShift (r + (F - j)) k (P + j + k + 1) _
          (Nat.le_trans (Nat.le_add_left k (P + j)) (Nat.le_succ _)) hcl1
        have hidx : P + j + k + 1 + (r + (F - j)) = P + 1 + F + r + k := by
          calc P + j + k + 1 + (r + (F - j))
              = (P + j + 1 + (r + (F - j))) + k := by
                rw [Nat.add_assoc (P + j) k 1, Nat.add_comm k 1, ← Nat.add_assoc (P + j) 1 k,
                    Nat.add_assoc (P + j + 1) k (r + (F - j)), Nat.add_comm k (r + (F - j)),
                    ← Nat.add_assoc (P + j + 1) (r + (F - j)) k]
            _ = P + 1 + F + r + k := by rw [hAdd]
        rw [hidx] at hcl2; exact hcl2
      · rw [hbLen]
        have hmCl : isClosedAt (P + 1 + F + r + binders.length)
            (shift binders.length 0 (.var (r + F))) = true := by
          have hlt : r + F < P + 1 + F + r := by
            have h1 : r + F < (r + F) + (P + 1) := Nat.lt_add_of_pos_right (Nat.succ_pos P)
            have h2 : (r + F) + (P + 1) = P + 1 + F + r := by
              rw [Nat.add_comm (r + F) (P + 1), Nat.add_comm r F, ← Nat.add_assoc]
            rw [h2] at h1; exact h1
          exact isClosedAtShift binders.length 0 (P + 1 + F + r) (.var (r + F)) (Nat.zero_le _) (natBltOfLt hlt)
        refine isClosedAtAppList _ _ hmCl _ (isClosedAtListAppend _ ?_ ?_)
        · have hretCl' := instUnivClosedList (levelAt lvls) _ retIndices hretCl
          have hle1 : j + binders.length ≤ P + j + binders.length :=
            Nat.add_le_add_right (Nat.le_add_left j P) binders.length
          have hcl1 := isClosedAtShiftList 1 (j + binders.length) (P + j + binders.length) hle1 _ hretCl'
          have hcl2 := isClosedAtShiftList (r + (F - j)) binders.length (P + j + binders.length + 1)
            (Nat.le_trans (Nat.le_add_left binders.length (P + j)) (Nat.le_succ _)) _ hcl1
          have hidx : P + j + binders.length + 1 + (r + (F - j)) = P + 1 + F + r + binders.length := by
            calc P + j + binders.length + 1 + (r + (F - j))
                = (P + j + 1 + (r + (F - j))) + binders.length := by
                  rw [Nat.add_assoc (P + j) binders.length 1, Nat.add_comm binders.length 1,
                      ← Nat.add_assoc (P + j) 1 binders.length,
                      Nat.add_assoc (P + j + 1) binders.length (r + (F - j)),
                      Nat.add_comm binders.length (r + (F - j)),
                      ← Nat.add_assoc (P + j + 1) (r + (F - j)) binders.length]
              _ = P + 1 + F + r + binders.length := by rw [hAdd]
          rw [hidx] at hcl2; exact hcl2
        · refine boolAndIntro ?_ rfl
          have hfLt : r + (F - 1 - j) < P + 1 + F + r := by
            have h1 : F - 1 - j < F :=
              Nat.lt_of_le_of_lt (Nat.sub_le (F - 1) j) (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le j) hFj) (Nat.succ_pos 0))
            have h2 : r + (F - 1 - j) < r + F := Nat.add_lt_add_left h1 r
            have h3 : r + F < P + 1 + F + r := by
              have h4 : r + F < (r + F) + (P + 1) := Nat.lt_add_of_pos_right (Nat.succ_pos P)
              have h5 : (r + F) + (P + 1) = P + 1 + F + r := by
                rw [Nat.add_comm (r + F) (P + 1), Nat.add_comm r F, ← Nat.add_assoc]
              rw [h5] at h4; exact h4
            exact Nat.lt_trans h2 h3
          have hfCl := isClosedAtShift binders.length 0 (P + 1 + F + r)
            (.var (r + (F - 1 - j))) (Nat.zero_le _) (natBltOfLt hfLt)
          refine isClosedAtAppList _ _ hfCl _ (isClosedAtParamVars binders.length 0 _ ?_)
          rw [Nat.zero_add]; exact Nat.le_add_left _ _
    | succ i' =>
      have hlen' : (j + 1) + fs.length = F := by
        have h1 : (j + 1) + fs.length = j + (fs.length + 1) :=
          (Nat.add_assoc j 1 fs.length).trans (congrArg (Nat.add j) (Nat.add_comm 1 fs.length))
        rw [h1]; exact hlen
      rw [Nat.add_assoc P j 1] at hrestWf
      have h := minorIhTypesClosed lvls (j + 1) (r + 1) fs hlen' hrestWf i' ti hi
      have hidx : (r + 1) + i' = r + (i' + 1) :=
        (Nat.add_assoc r 1 i').trans (congrArg (Nat.add r) (Nat.add_comm 1 i'))
      rw [hidx] at h; exact h

private theorem minorTypeClosed {tag ci : Nat} {d : IndDesc} {c : CtorDesc}
    (hwf : IndDescWf tag d) (hc : getCtorDesc d.ctors ci = some c) (lvls : List XingLevel) :
    isClosedAt (d.params.length + 1) (minorType tag ci d c lvls) = true := by
  have hcWf := ctorsDescWfGet hwf.ctorsWf hc
  unfold ctorDescWfBool at hcWf
  have ⟨h1, _⟩ := boolAndTrue hcWf
  have ⟨h2, _⟩ := boolAndTrue h1
  have ⟨h3, hretCl⟩ := boolAndTrue h2
  have ⟨hfWf, _⟩ := boolAndTrue h3
  unfold minorType
  refine isClosedAtMkPis (d.params.length + 1) _ _ ?_ ?_
  · intro i ti hi
    have ⟨f, hf, heq⟩ := minorFieldTypesGetOpt tag lvls d.params.length 0 c.fields i ti hi
    rw [Nat.zero_add] at heq
    rw [heq]
    have hcl := ctorFieldTypeClosed (descFieldsWfGet hfWf hf) lvls
    have hcl' := isClosedAtShift 1 i (d.params.length + i) _ (Nat.le_add_left i d.params.length) hcl
    have hidx : d.params.length + i + 1 = d.params.length + 1 + i := by
      rw [Nat.add_assoc, Nat.add_comm i 1, ← Nat.add_assoc]
    rw [hidx] at hcl'; exact hcl'
  · rw [minorFieldTypesLen]
    refine isClosedAtMkPis (d.params.length + 1 + c.fields.length) _ _ ?_ ?_
    · intro i ti hi
      have h := minorIhTypesClosed (tag := tag) (ub := d.univParams) (M := d.indices.length)
        (P := d.params.length) (F := c.fields.length) lvls 0 0 c.fields (Nat.zero_add _)
        (by rw [Nat.add_zero]; exact hfWf) i ti hi
      rw [Nat.zero_add] at h; exact h
    · rw [minorIhTypesLen]
      have hmLt : countRecFields c.fields + c.fields.length <
          d.params.length + 1 + c.fields.length + countRecFields c.fields := by
        have h1 : countRecFields c.fields + c.fields.length <
            (countRecFields c.fields + c.fields.length) + (d.params.length + 1) :=
          Nat.lt_add_of_pos_right (Nat.succ_pos _)
        have h2 : (countRecFields c.fields + c.fields.length) + (d.params.length + 1) =
            d.params.length + 1 + c.fields.length + countRecFields c.fields := by
          rw [Nat.add_comm (countRecFields c.fields + c.fields.length) (d.params.length + 1),
              Nat.add_comm (countRecFields c.fields) c.fields.length, ← Nat.add_assoc]
        rw [h2] at h1; exact h1
      refine isClosedAtAppList _ _ (show isClosedAt _ (.var _) = true from natBltOfLt hmLt) _ (isClosedAtListAppend _ ?_ ?_)
      · have hcl0 := instUnivClosedList (levelAt lvls) _ c.retIndices hretCl
        have hcl1 := isClosedAtShiftList 1 c.fields.length (d.params.length + c.fields.length)
          (Nat.le_add_left _ _) _ hcl0
        have hcl2 := isClosedAtShiftList (countRecFields c.fields) 0
          (d.params.length + c.fields.length + 1) (Nat.zero_le _) _ hcl1
        have hidx : d.params.length + c.fields.length + 1 + countRecFields c.fields =
            d.params.length + 1 + c.fields.length + countRecFields c.fields := by
          rw [Nat.add_assoc d.params.length c.fields.length 1, Nat.add_comm c.fields.length 1,
              ← Nat.add_assoc d.params.length 1 c.fields.length]
        rw [hidx] at hcl2; exact hcl2
      · refine boolAndIntro (isClosedAtAppList _ _ rfl _ (isClosedAtListAppend _ ?_ ?_)) rfl
        · refine isClosedAtParamVars d.params.length (countRecFields c.fields + c.fields.length + 1) _ ?_
          have hidx : countRecFields c.fields + c.fields.length + 1 + d.params.length =
              d.params.length + 1 + c.fields.length + countRecFields c.fields := by
            rw [Nat.add_comm (countRecFields c.fields + c.fields.length + 1) d.params.length,
                Nat.add_assoc (countRecFields c.fields) c.fields.length 1,
                Nat.add_comm (countRecFields c.fields) (c.fields.length + 1),
                Nat.add_comm c.fields.length 1, ← Nat.add_assoc, ← Nat.add_assoc]
          rw [hidx]; exact Nat.le_refl _
        · refine isClosedAtParamVars c.fields.length (countRecFields c.fields) _ ?_
          have hidx : countRecFields c.fields + c.fields.length ≤
              d.params.length + 1 + c.fields.length + countRecFields c.fields := by
            rw [Nat.add_comm (countRecFields c.fields) c.fields.length]
            have h1 := Nat.le_add_left (c.fields.length + countRecFields c.fields) (d.params.length + 1)
            rw [← Nat.add_assoc] at h1; exact h1
          exact hidx

private theorem minorTypesLen (tag : Nat) (d : IndDesc) (lvls : List XingLevel) :
    ∀ (ci : Nat) (cs : List CtorDesc), (minorTypes tag d lvls ci cs).length = cs.length
  | _, [] => rfl
  | ci, _ :: cs => congrArg Nat.succ (minorTypesLen tag d lvls (ci + 1) cs)

private theorem minorTypesGetOpt (tag : Nat) (d : IndDesc) (lvls : List XingLevel) :
    ∀ (ci : Nat) (cs : List CtorDesc) (i : Nat) (ti : DTm),
      listGetOpt (minorTypes tag d lvls ci cs) i = some ti →
      ∃ c, getCtorDesc cs i = some c ∧ ti = shift (ci + i) 0 (minorType tag (ci + i) d c lvls)
  | _, [], _, _, h => by cases h
  | ci, c :: _, 0, ti, h => ⟨c, rfl, by rw [Nat.add_zero]; exact (Option.some.inj h).symm⟩
  | ci, _ :: cs, i + 1, ti, h => by
    have ⟨c, hc, heq⟩ := minorTypesGetOpt tag d lvls (ci + 1) cs i ti h
    have hidx : (ci + 1) + i = ci + (i + 1) :=
      (Nat.add_assoc ci 1 i).trans (congrArg (Nat.add ci) (Nat.add_comm 1 i))
    rw [hidx] at heq
    exact ⟨c, hc, heq⟩

theorem recTypeClosed {tag : Nat} {d : IndDesc} (hwf : IndDescWf tag d) (recLvls : List XingLevel) :
    isClosedAt 0 (recType tag d recLvls) = true := by
  unfold recType
  let lvls := recIndLvls d recLvls
  let ml := recMotiveLvl d recLvls
  refine isClosedAtMkPis 0 _ _ ?_ ?_
  · intro i ti hi
    rw [Nat.zero_add]
    have ⟨t₀, ht₀, heq⟩ := instUnivListGetOpt (levelAt lvls) _ i ti hi
    rw [heq]
    have hcl := telWfBoolGetClosed tag d.univParams 0 d.params hwf.paramsWf i t₀ ht₀
    rw [Nat.zero_add] at hcl
    exact instUnivClosed (levelAt lvls) i t₀ hcl
  · rw [Nat.zero_add, instUnivListLen, listMapLen]
    refine boolAndIntro ?_ ?_
    · -- motiveType closed at P
      unfold motiveType
      refine isClosedAtMkPis d.params.length _ _ ?_ ?_
      · intro i ti hi
        have ⟨t₀, ht₀, heq⟩ := instUnivListGetOpt (levelAt lvls) _ i ti hi
        rw [heq]
        exact instUnivClosed (levelAt lvls) _ t₀
          (telWfBoolGetClosed tag d.univParams d.params.length d.indices hwf.indicesWf i t₀ ht₀)
      · rw [instUnivListLen, listMapLen]
        refine boolAndIntro (isClosedAtAppList _ _ rfl _ (isClosedAtListAppend _ ?_ ?_)) rfl
        · refine isClosedAtParamVars d.params.length d.indices.length _ ?_
          rw [Nat.add_comm]; exact Nat.le_refl _
        · refine isClosedAtParamVars d.indices.length 0 _ ?_
          rw [Nat.zero_add]; exact Nat.le_add_left _ _
    · -- minorTypes, indices, major, ret closed at P + 1
      refine isClosedAtMkPis (d.params.length + 1) _ _ ?_ ?_
      · intro i ti hi
        have ⟨c, hc, heq⟩ := minorTypesGetOpt tag d lvls 0 d.ctors i ti hi
        rw [Nat.zero_add] at heq
        rw [heq]
        exact isClosedAtShift i 0 (d.params.length + 1) _ (Nat.zero_le _) (minorTypeClosed hwf hc lvls)
      · rw [minorTypesLen]
        refine isClosedAtMkPis (d.params.length + 1 + d.ctors.length) _ _ ?_ ?_
        · intro i ti hi
          have ⟨t1, ht1, heq1⟩ := shiftTelGetOpt (1 + d.ctors.length) 0 _ i ti hi
          have ⟨t0, ht0, heq2⟩ := instUnivListGetOpt (levelAt lvls) _ i t1 ht1
          rw [heq1, heq2, Nat.zero_add]
          have hcl0 := instUnivClosed (levelAt lvls) _ t0
            (telWfBoolGetClosed tag d.univParams d.params.length d.indices hwf.indicesWf i t0 ht0)
          have hcl1 := isClosedAtShift (1 + d.ctors.length) i (d.params.length + i) _
            (Nat.le_add_left _ _) hcl0
          have hidx : d.params.length + i + (1 + d.ctors.length) =
              d.params.length + 1 + d.ctors.length + i := by
            rw [Nat.add_assoc d.params.length i (1 + d.ctors.length),
                Nat.add_comm i (1 + d.ctors.length), ← Nat.add_assoc, ← Nat.add_assoc]
          rw [hidx] at hcl1; exact hcl1
        · rw [shiftTelLen, instUnivListLen, listMapLen]
          refine boolAndIntro ?_ ?_
          · refine isClosedAtAppList _ _ rfl _ (isClosedAtListAppend _ ?_ ?_)
            · refine isClosedAtParamVars d.params.length (d.indices.length + d.ctors.length + 1) _ ?_
              have hidx : d.indices.length + d.ctors.length + 1 + d.params.length =
                  d.params.length + 1 + d.ctors.length + d.indices.length := by
                rw [Nat.add_comm (d.indices.length + d.ctors.length + 1) d.params.length,
                    Nat.add_assoc d.indices.length d.ctors.length 1,
                    Nat.add_comm d.indices.length (d.ctors.length + 1),
                    Nat.add_comm d.ctors.length 1, ← Nat.add_assoc, ← Nat.add_assoc]
              rw [hidx]; exact Nat.le_refl _
            · refine isClosedAtParamVars d.indices.length 0 _ ?_
              rw [Nat.zero_add]; exact Nat.le_add_left _ _
          · have hmLt : 1 + d.indices.length + d.ctors.length <
                d.params.length + 1 + d.ctors.length + d.indices.length + 1 := by
              have h1 : 1 + d.indices.length + d.ctors.length =
                  1 + d.ctors.length + d.indices.length := by
                rw [Nat.add_assoc, Nat.add_comm d.indices.length d.ctors.length, ← Nat.add_assoc]
              rw [h1]
              have h2 : 1 + d.ctors.length + d.indices.length ≤
                  d.params.length + 1 + d.ctors.length + d.indices.length := by
                have h3 := Nat.le_add_left (1 + d.ctors.length + d.indices.length) d.params.length
                rw [← Nat.add_assoc, ← Nat.add_assoc] at h3; exact h3
              exact Nat.lt_succ_of_le h2
            refine isClosedAtAppList _ _ (show isClosedAt _ (.var _) = true from natBltOfLt hmLt) _ (isClosedAtListAppend _ ?_ ?_)
            · refine isClosedAtParamVars d.indices.length 1 _ ?_
              have h1 : 1 + d.indices.length = d.indices.length + 1 := Nat.add_comm 1 _
              rw [h1]
              exact Nat.add_le_add_right (Nat.le_add_left _ _) 1
            · exact boolAndIntro (natBltOfLt (Nat.succ_pos _)) rfl

/-! ### `iotaRhs` Commutation with `shift`, `substAt`, and `instUnivTm` -/

private theorem substArgsTelLen (args : List DTm) :
    ∀ (k : Nat) (xs : List DTm), (substArgsTel k args xs).length = xs.length
  | _, [] => rfl
  | k, _ :: xs => congrArg Nat.succ (substArgsTelLen args (k + 1) xs)

private theorem shiftParamVarsGe (d c : Nat) :
    ∀ (m off : Nat), off + m ≤ c → shiftList d c (paramVars m off) = paramVars m off
  | 0, _, _ => rfl
  | m + 1, off, hm => by
    change (match natBle c (off + m) with
      | true => DTm.var (off + m + d) | false => DTm.var (off + m)) ::
      shiftList d c (paramVars m off) = DTm.var (off + m) :: paramVars m off
    have hlt : off + m < c := hm
    rw [natBleOfLt hlt]
    exact congrArg (List.cons _) (shiftParamVarsGe d c m off (Nat.le_trans (Nat.le_succ _) hm))

private theorem substParamVarsLt (j : Nat) (s : DTm) :
    ∀ (m : Nat), m ≤ j → substAtList j s (paramVars m 0) = paramVars m 0
  | 0, _ => rfl
  | m + 1, hm => by
    change (match natCmp (0 + m) j with
      | .lt => DTm.var (0 + m) | .eq => s | .gt => DTm.var (0 + m - 1)) ::
      substAtList j s (paramVars m 0) = DTm.var (0 + m) :: paramVars m 0
    rw [Nat.zero_add]
    rw [natCmpOfLt hm]
    exact congrArg (List.cons _) (substParamVarsLt j s m (Nat.le_trans (Nat.le_succ m) hm))

private theorem shiftMapSubstArgsClosed (d c k : Nat) (args : List DTm) :
    ∀ (rs : List DTm), isClosedAtList (k + args.length) rs = true →
      shiftList d (c + k) (rs.map (substArgs k args)) =
        rs.map (substArgs k (shiftList d c args))
  | [], _ => rfl
  | r :: rs, hr => by
    have ⟨hr0, hrs⟩ := boolAndTrue hr
    change shift d (c + k) (substArgs k args r) :: _ = _
    have h0 := shiftSubstArgsClosed d c k args r hr0
    rw [Nat.add_comm k c] at h0
    exact congr2 List.cons h0 (shiftMapSubstArgsClosed d c k args rs hrs)

private theorem substMapSubstArgsClosed (s : DTm) (idx k : Nat) (args : List DTm) :
    ∀ (rs : List DTm), isClosedAtList (k + args.length) rs = true →
      substAtList (idx + k) (shift k 0 s) (rs.map (substArgs k args)) =
        rs.map (substArgs k (substAtList idx s args))
  | [], _ => rfl
  | r :: rs, hr => by
    have ⟨hr0, hrs⟩ := boolAndTrue hr
    change substAt (idx + k) (shift k 0 s) (substArgs k args r) :: _ = _
    have h0 := substAtSubstArgsClosed s idx k args r hr0
    rw [Nat.add_comm k idx] at h0
    exact congr2 List.cons h0 (substMapSubstArgsClosed s idx k args rs hrs)

private theorem instUnivTmLevelAt' (sub : Nat → XingLevel) (lvls : List XingLevel) (t : DTm) :
    instUnivTm sub (instUnivTm (levelAt lvls) t) =
      instUnivTm (levelAt (lvls.map (instLevel sub))) t := by
  have hLvl : ∀ l : XingLevel, instLevel sub (instLevel (levelAt lvls) l) =
      instLevel (levelAt (lvls.map (instLevel sub))) l := by
    intro l
    rw [instLevelComp]
    induction l with
    | zero => rfl
    | param p => exact (levelAtMap sub lvls p).symm
    | succ a ih => exact congrArg XingLevel.succ ih
    | max a b iha ihb => exact congr2 XingLevel.max iha ihb
    | imax a b iha ihb => exact congr2 XingLevel.imax iha ihb
  have hLs : ∀ ls : List XingLevel,
      (ls.map (instLevel (levelAt lvls))).map (instLevel sub) =
        ls.map (instLevel (levelAt (lvls.map (instLevel sub)))) := by
    intro ls; induction ls with
    | nil => rfl
    | cons l ls ih => exact congr2 List.cons (hLvl l) ih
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

private theorem instUnivListLevelAt' (sub : Nat → XingLevel) (lvls : List XingLevel) :
    ∀ xs : List DTm,
      instUnivList sub (instUnivList (levelAt lvls) xs) =
        instUnivList (levelAt (lvls.map (instLevel sub))) xs
  | [] => rfl
  | x :: xs => congr2 List.cons (instUnivTmLevelAt' sub lvls x) (instUnivListLevelAt' sub lvls xs)

private theorem instUnivMapSubstArgs (sub : Nat → XingLevel) (lvls : List XingLevel)
    (k : Nat) (args : List DTm) :
    ∀ (rs : List DTm),
      instUnivList sub ((instUnivList (levelAt lvls) rs).map (substArgs k args)) =
        (instUnivList (levelAt (lvls.map (instLevel sub))) rs).map
          (substArgs k (instUnivList sub args))
  | [] => rfl
  | r :: rs => by
    change instUnivTm sub (substArgs k args (instUnivTm (levelAt lvls) r)) :: _ = _
    rw [instUnivSubstArgs, instUnivTmLevelAt']
    exact congrArg (List.cons _) (instUnivMapSubstArgs sub lvls k args rs)

private theorem shiftBuildIhs {tag ub M P : Nat} (lvls : List XingLevel)
    (d c : Nat) (recPrefix : DTm) (params fields : List DTm)
    (hplen : params.length = P) :
    ∀ (j : Nat) (fs : List DescField),
      j + fs.length ≤ fields.length →
      descFieldsWfBool tag ub M (P + j) fs = true →
      shiftList d c (buildIhs lvls recPrefix params fields j fs) =
        buildIhs lvls (shift d c recPrefix) (shiftList d c params) (shiftList d c fields) j fs
  | _, [], _, _ => rfl
  | j, .plain _ _ :: fs, hflen, hwf => by
    have hwf' := (boolAndTrue hwf).2
    rw [Nat.add_assoc P j 1] at hwf'
    have hflen' : (j + 1) + fs.length ≤ fields.length := by
      have h1 : (j + 1) + fs.length = j + (fs.length + 1) :=
        (Nat.add_assoc j 1 fs.length).trans (congrArg (Nat.add j) (Nat.add_comm 1 fs.length))
      rw [h1]; exact hflen
    exact shiftBuildIhs lvls d c recPrefix params fields hplen (j + 1) fs hflen' hwf'
  | j, .recField binders retIndices :: fs, hflen, hwf => by
    have ⟨hfWf, hrestWf⟩ := boolAndTrue hwf
    unfold descFieldWfBool at hfWf
    have ⟨h1, _⟩ := boolAndTrue hfWf
    have ⟨h2, _⟩ := boolAndTrue h1
    have ⟨h3, hretCl⟩ := boolAndTrue h2
    have ⟨hbWf, _⟩ := boolAndTrue h3
    have hjle : j ≤ fields.length := Nat.le_trans (Nat.le_add_right j (fs.length + 1)) hflen
    have hprefLen : (params ++ listTake j fields).length = P + j := by
      rw [listLengthAppend, hplen, listTakeLenLe j fields hjle]
    have hbTysEq : shiftTel d c
        (substArgsTel 0 (params ++ listTake j fields) (instUnivList (levelAt lvls) (binders.map Prod.fst))) =
        substArgsTel 0 (shiftList d c params ++ listTake j (shiftList d c fields))
          (instUnivList (levelAt lvls) (binders.map Prod.fst)) := by
      rw [listTakeShiftList, ← shiftListAppend]
      have h := shiftTelSubstArgsClosed d c 0 (params ++ listTake j fields)
        (instUnivList (levelAt lvls) (binders.map Prod.fst)) (fun i ti hi => by
          have ⟨t0, ht0, heq⟩ := instUnivListGetOpt (levelAt lvls) _ i ti hi
          rw [heq, Nat.zero_add, hprefLen]
          have hcl := instUnivClosed (levelAt lvls) (P + j + i) t0
            (telWfBoolGetClosed tag ub (P + j) binders hbWf i t0 ht0)
          rw [Nat.add_comm (P + j) i] at hcl; exact hcl)
      rw [Nat.zero_add] at h; exact h
    have hbLen : (substArgsTel 0 (params ++ listTake j fields)
        (instUnivList (levelAt lvls) (binders.map Prod.fst))).length = binders.length := by
      rw [substArgsTelLen, instUnivListLen, listMapLen]
    have hrIdxsEq : shiftList d (c + binders.length)
        ((instUnivList (levelAt lvls) retIndices).map (substArgs binders.length (params ++ listTake j fields))) =
        (instUnivList (levelAt lvls) retIndices).map
          (substArgs binders.length (shiftList d c params ++ listTake j (shiftList d c fields))) := by
      rw [listTakeShiftList, ← shiftListAppend]
      exact shiftMapSubstArgsClosed d c binders.length (params ++ listTake j fields) _
        (by
          rw [hprefLen, Nat.add_comm binders.length (P + j)]
          exact instUnivClosedList (levelAt lvls) _ retIndices hretCl)
    have hIh : shift d c (mkIhValue recPrefix (getTmOrSort0 fields j)
        (substArgsTel 0 (params ++ listTake j fields) (instUnivList (levelAt lvls) (binders.map Prod.fst)))
        ((instUnivList (levelAt lvls) retIndices).map (substArgs binders.length (params ++ listTake j fields)))) =
        mkIhValue (shift d c recPrefix) (getTmOrSort0 (shiftList d c fields) j)
        (substArgsTel 0 (shiftList d c params ++ listTake j (shiftList d c fields))
          (instUnivList (levelAt lvls) (binders.map Prod.fst)))
        ((instUnivList (levelAt lvls) retIndices).map
          (substArgs binders.length (shiftList d c params ++ listTake j (shiftList d c fields)))) := by
      unfold mkIhValue
      rw [shiftMkLams, hbLen, hbTysEq, shiftAppList, shiftListAppend, hrIdxsEq]
      have hp' : shift d (c + binders.length) (shift binders.length 0 recPrefix) =
          shift binders.length 0 (shift d c recPrefix) :=
        shiftShift binders.length d 0 c (Nat.zero_le c) recPrefix
      have hf' : shift d (c + binders.length) (shift binders.length 0 (getTmOrSort0 fields j)) =
          shift binders.length 0 (getTmOrSort0 (shiftList d c fields) j) := by
        rw [← shiftGetTmOrSort0 d c fields j]
        exact shiftShift binders.length d 0 c (Nat.zero_le c) (getTmOrSort0 fields j)
      have hpv0 : shiftList d (c + binders.length) (paramVars binders.length 0) = paramVars binders.length 0 :=
        shiftParamVarsGe d (c + binders.length) binders.length 0
          (by rw [Nat.zero_add]; exact Nat.le_add_left _ _)
      change mkLams _ (appList (shift d (c + binders.length) (shift binders.length 0 recPrefix))
        (_ ++ [shift d (c + binders.length) (appList (shift binders.length 0 (getTmOrSort0 fields j)) (paramVars binders.length 0))])) = _
      rw [hp', shiftAppList, hf', hpv0]
      have hbLen2 : (substArgsTel 0 (shiftList d c params ++ listTake j (shiftList d c fields))
          (instUnivList (levelAt lvls) (binders.map Prod.fst))).length = binders.length := by
        rw [substArgsTelLen, instUnivListLen, listMapLen]
      rw [hbLen2]
    have hrest := shiftBuildIhs lvls d c recPrefix params fields hplen (j + 1) fs
      (by
        have h1 : (j + 1) + fs.length = j + (fs.length + 1) :=
          (Nat.add_assoc j 1 fs.length).trans (congrArg (Nat.add j) (Nat.add_comm 1 fs.length))
        rw [h1]; exact hflen)
      (by rw [Nat.add_assoc P j 1] at hrestWf; exact hrestWf)
    exact congr2 List.cons hIh hrest

theorem shiftIotaRhs {tag ci : Nat} {d : IndDesc} {c : CtorDesc}
    (hwf : IndDescWf tag d) (hc : getCtorDesc d.ctors ci = some c)
    (recLvls : List XingLevel) (params : List DTm) (motive : DTm) (minors fields : List DTm)
    (hplen : params.length = d.params.length) (hflen : fields.length = c.fields.length)
    (sh cutoff : Nat) :
    shift sh cutoff (iotaRhs tag ci d c recLvls params motive minors fields) =
      iotaRhs tag ci d c recLvls (shiftList sh cutoff params) (shift sh cutoff motive)
        (shiftList sh cutoff minors) (shiftList sh cutoff fields) := by
  have hcWf := ctorsDescWfGet hwf.ctorsWf hc
  unfold ctorDescWfBool at hcWf
  have ⟨h1, _⟩ := boolAndTrue hcWf
  have ⟨h2, _⟩ := boolAndTrue h1
  have ⟨h3, _⟩ := boolAndTrue h2
  have ⟨hfWf, _⟩ := boolAndTrue h3
  unfold iotaRhs
  rw [shiftAppList, shiftGetTmOrSort0, shiftListAppend]
  have hihs := shiftBuildIhs (tag := tag) (ub := d.univParams) (M := d.indices.length)
    (P := d.params.length) (recIndLvls d recLvls) sh cutoff
    (appList (.recTm tag recLvls) (params ++ [motive] ++ minors)) params fields hplen 0 c.fields
    (by rw [Nat.zero_add, hflen]; exact Nat.le_refl _)
    (by rw [Nat.add_zero]; exact hfWf)
  rw [hihs, shiftAppList, shiftListAppend, shiftListAppend]
  rfl

private theorem substBuildIhs {tag ub M P : Nat} (lvls : List XingLevel)
    (idx : Nat) (s recPrefix : DTm) (params fields : List DTm)
    (hplen : params.length = P) :
    ∀ (j : Nat) (fs : List DescField),
      j + fs.length ≤ fields.length →
      descFieldsWfBool tag ub M (P + j) fs = true →
      substAtList idx s (buildIhs lvls recPrefix params fields j fs) =
        buildIhs lvls (substAt idx s recPrefix) (substAtList idx s params) (substAtList idx s fields) j fs
  | _, [], _, _ => rfl
  | j, .plain _ _ :: fs, hflen, hwf => by
    have hwf' := (boolAndTrue hwf).2
    rw [Nat.add_assoc P j 1] at hwf'
    have hflen' : (j + 1) + fs.length ≤ fields.length := by
      have h1 : (j + 1) + fs.length = j + (fs.length + 1) :=
        (Nat.add_assoc j 1 fs.length).trans (congrArg (Nat.add j) (Nat.add_comm 1 fs.length))
      rw [h1]; exact hflen
    exact substBuildIhs lvls idx s recPrefix params fields hplen (j + 1) fs hflen' hwf'
  | j, .recField binders retIndices :: fs, hflen, hwf => by
    have ⟨hfWf, hrestWf⟩ := boolAndTrue hwf
    unfold descFieldWfBool at hfWf
    have ⟨h1, _⟩ := boolAndTrue hfWf
    have ⟨h2, _⟩ := boolAndTrue h1
    have ⟨h3, hretCl⟩ := boolAndTrue h2
    have ⟨hbWf, _⟩ := boolAndTrue h3
    have hjle : j ≤ fields.length := Nat.le_trans (Nat.le_add_right j (fs.length + 1)) hflen
    have hprefLen : (params ++ listTake j fields).length = P + j := by
      rw [listLengthAppend, hplen, listTakeLenLe j fields hjle]
    have hbTysEq : substAtTel idx s
        (substArgsTel 0 (params ++ listTake j fields) (instUnivList (levelAt lvls) (binders.map Prod.fst))) =
        substArgsTel 0 (substAtList idx s params ++ listTake j (substAtList idx s fields))
          (instUnivList (levelAt lvls) (binders.map Prod.fst)) := by
      rw [listTakeSubstAtList, ← substAtListAppend]
      have h := substAtTelSubstArgsClosed s idx 0 (params ++ listTake j fields)
        (instUnivList (levelAt lvls) (binders.map Prod.fst)) (fun i ti hi => by
          have ⟨t0, ht0, heq⟩ := instUnivListGetOpt (levelAt lvls) _ i ti hi
          rw [heq, Nat.zero_add, hprefLen]
          have hcl := instUnivClosed (levelAt lvls) (P + j + i) t0
            (telWfBoolGetClosed tag ub (P + j) binders hbWf i t0 ht0)
          rw [Nat.add_comm (P + j) i] at hcl; exact hcl)
      rw [Nat.zero_add, shiftZero] at h; exact h
    have hbLen : (substArgsTel 0 (params ++ listTake j fields)
        (instUnivList (levelAt lvls) (binders.map Prod.fst))).length = binders.length := by
      rw [substArgsTelLen, instUnivListLen, listMapLen]
    have hrIdxsEq : substAtList (idx + binders.length) (shift binders.length 0 s)
        ((instUnivList (levelAt lvls) retIndices).map (substArgs binders.length (params ++ listTake j fields))) =
        (instUnivList (levelAt lvls) retIndices).map
          (substArgs binders.length (substAtList idx s params ++ listTake j (substAtList idx s fields))) := by
      rw [listTakeSubstAtList, ← substAtListAppend]
      exact substMapSubstArgsClosed s idx binders.length (params ++ listTake j fields) _
        (by
          rw [hprefLen, Nat.add_comm binders.length (P + j)]
          exact instUnivClosedList (levelAt lvls) _ retIndices hretCl)
    have hIh : substAt idx s (mkIhValue recPrefix (getTmOrSort0 fields j)
        (substArgsTel 0 (params ++ listTake j fields) (instUnivList (levelAt lvls) (binders.map Prod.fst)))
        ((instUnivList (levelAt lvls) retIndices).map (substArgs binders.length (params ++ listTake j fields)))) =
        mkIhValue (substAt idx s recPrefix) (getTmOrSort0 (substAtList idx s fields) j)
        (substArgsTel 0 (substAtList idx s params ++ listTake j (substAtList idx s fields))
          (instUnivList (levelAt lvls) (binders.map Prod.fst)))
        ((instUnivList (levelAt lvls) retIndices).map
          (substArgs binders.length (substAtList idx s params ++ listTake j (substAtList idx s fields)))) := by
      unfold mkIhValue
      rw [substAtMkLams, hbLen, hbTysEq, substAppList, substAtListAppend, hrIdxsEq]
      have hp' : substAt (idx + binders.length) (shift binders.length 0 s) (shift binders.length 0 recPrefix) =
          shift binders.length 0 (substAt idx s recPrefix) :=
        (shiftSubstLe binders.length 0 idx (Nat.zero_le idx) s recPrefix).symm
      have hf' : substAt (idx + binders.length) (shift binders.length 0 s) (shift binders.length 0 (getTmOrSort0 fields j)) =
          shift binders.length 0 (getTmOrSort0 (substAtList idx s fields) j) := by
        rw [← substGetTmOrSort0 idx s fields j]
        exact (shiftSubstLe binders.length 0 idx (Nat.zero_le idx) s (getTmOrSort0 fields j)).symm
      have hpv0 := substParamVarsLt (idx + binders.length) (shift binders.length 0 s)
        binders.length (Nat.le_add_left _ _)
      change mkLams _ (appList (substAt (idx + binders.length) (shift binders.length 0 s) (shift binders.length 0 recPrefix))
        (_ ++ [substAt (idx + binders.length) (shift binders.length 0 s)
          (appList (shift binders.length 0 (getTmOrSort0 fields j)) (paramVars binders.length 0))])) = _
      rw [hp', substAppList, hf', hpv0]
      have hbLen2 : (substArgsTel 0 (substAtList idx s params ++ listTake j (substAtList idx s fields))
          (instUnivList (levelAt lvls) (binders.map Prod.fst))).length = binders.length := by
        rw [substArgsTelLen, instUnivListLen, listMapLen]
      rw [hbLen2]
    have hrest := substBuildIhs lvls idx s recPrefix params fields hplen (j + 1) fs
      (by
        have h1 : (j + 1) + fs.length = j + (fs.length + 1) :=
          (Nat.add_assoc j 1 fs.length).trans (congrArg (Nat.add j) (Nat.add_comm 1 fs.length))
        rw [h1]; exact hflen)
      (by rw [Nat.add_assoc P j 1] at hrestWf; exact hrestWf)
    exact congr2 List.cons hIh hrest

theorem substIotaRhs {tag ci : Nat} {d : IndDesc} {c : CtorDesc}
    (hwf : IndDescWf tag d) (hc : getCtorDesc d.ctors ci = some c)
    (recLvls : List XingLevel) (params : List DTm) (motive : DTm) (minors fields : List DTm)
    (hplen : params.length = d.params.length) (hflen : fields.length = c.fields.length)
    (idx : Nat) (s : DTm) :
    substAt idx s (iotaRhs tag ci d c recLvls params motive minors fields) =
      iotaRhs tag ci d c recLvls (substAtList idx s params) (substAt idx s motive)
        (substAtList idx s minors) (substAtList idx s fields) := by
  have hcWf := ctorsDescWfGet hwf.ctorsWf hc
  unfold ctorDescWfBool at hcWf
  have ⟨h1, _⟩ := boolAndTrue hcWf
  have ⟨h2, _⟩ := boolAndTrue h1
  have ⟨h3, _⟩ := boolAndTrue h2
  have ⟨hfWf, _⟩ := boolAndTrue h3
  unfold iotaRhs
  rw [substAppList, substGetTmOrSort0, substAtListAppend]
  have hihs := substBuildIhs (tag := tag) (ub := d.univParams) (M := d.indices.length)
    (P := d.params.length) (recIndLvls d recLvls) idx s
    (appList (.recTm tag recLvls) (params ++ [motive] ++ minors)) params fields hplen 0 c.fields
    (by rw [Nat.zero_add, hflen]; exact Nat.le_refl _)
    (by rw [Nat.add_zero]; exact hfWf)
  rw [hihs, substAppList, substAtListAppend, substAtListAppend]
  rfl

private theorem instUnivBuildIhs (sub : Nat → XingLevel) (lvls : List XingLevel)
    (recPrefix : DTm) (params fields : List DTm) :
    ∀ (j : Nat) (fs : List DescField),
      instUnivList sub (buildIhs lvls recPrefix params fields j fs) =
        buildIhs (lvls.map (instLevel sub)) (instUnivTm sub recPrefix)
          (instUnivList sub params) (instUnivList sub fields) j fs
  | _, [] => rfl
  | j, .plain _ _ :: fs => instUnivBuildIhs sub lvls recPrefix params fields (j + 1) fs
  | j, .recField binders retIndices :: fs => by
    unfold buildIhs
    change instUnivTm sub (mkIhValue _ _ _ _) :: _ = _
    rw [instUnivMkIhValue, instUnivGetTmOrSort0, instUnivSubstArgsTel, instUnivListAppend,
        listTakeInstUnivList, instUnivListLevelAt']
    have hr := instUnivMapSubstArgs sub lvls binders.length (params ++ listTake j fields) retIndices
    rw [instUnivListAppend] at hr
    rw [hr, instUnivBuildIhs sub lvls recPrefix params fields (j + 1) fs]

theorem instUnivIotaRhs (sub : Nat → XingLevel) (tag ci : Nat) (d : IndDesc) (c : CtorDesc)
    (recLvls : List XingLevel) (params : List DTm) (motive : DTm) (minors fields : List DTm) :
    instUnivTm sub (iotaRhs tag ci d c recLvls params motive minors fields) =
      iotaRhs tag ci d c (recLvls.map (instLevel sub)) (instUnivList sub params)
        (instUnivTm sub motive) (instUnivList sub minors) (instUnivList sub fields) := by
  unfold iotaRhs
  rw [instUnivAppList, instUnivGetTmOrSort0, instUnivListAppend, recIndLvlsMap,
      instUnivBuildIhs, instUnivAppList, instUnivListAppend, instUnivListAppend]
  rfl

/-- Canonical instantiated return indices for constructor `c` of inductive `d` at parameters
    `params` and field values `fields`. -/
def instRetIndices (lvls : List XingLevel) (c : CtorDesc) (params fields : List DTm) : List DTm :=
  (instUnivList (levelAt lvls) c.retIndices).map (substArgs 0 (params ++ fields))

theorem instRetIndicesLen (lvls : List XingLevel) (c : CtorDesc) (params fields : List DTm) :
    (instRetIndices lvls c params fields).length = c.retIndices.length := by
  unfold instRetIndices
  rw [listMapLen, instUnivListLen]

theorem shiftInstRetIndices {tag ci : Nat} {d : IndDesc} {c : CtorDesc}
    (hwf : IndDescWf tag d) (hc : getCtorDesc d.ctors ci = some c)
    (lvls : List XingLevel) (params fields : List DTm)
    (hplen : params.length = d.params.length) (hflen : fields.length = c.fields.length)
    (sh cutoff : Nat) :
    shiftList sh cutoff (instRetIndices lvls c params fields) =
      instRetIndices lvls c (shiftList sh cutoff params) (shiftList sh cutoff fields) := by
  have hcWf := ctorsDescWfGet hwf.ctorsWf hc
  unfold ctorDescWfBool at hcWf
  have ⟨h1, _⟩ := boolAndTrue hcWf
  have ⟨h2, _⟩ := boolAndTrue h1
  have ⟨_, hretCl⟩ := boolAndTrue h2
  have hcl := instUnivClosedList (levelAt lvls) _ c.retIndices hretCl
  unfold instRetIndices
  have h := shiftMapSubstArgsClosed sh cutoff 0 (params ++ fields)
    (instUnivList (levelAt lvls) c.retIndices)
    (by rw [Nat.zero_add, listLengthAppend, hplen, hflen]; exact hcl)
  rw [Nat.add_zero, shiftListAppend] at h; exact h

theorem substInstRetIndices {tag ci : Nat} {d : IndDesc} {c : CtorDesc}
    (hwf : IndDescWf tag d) (hc : getCtorDesc d.ctors ci = some c)
    (lvls : List XingLevel) (params fields : List DTm)
    (hplen : params.length = d.params.length) (hflen : fields.length = c.fields.length)
    (idx : Nat) (s : DTm) :
    substAtList idx s (instRetIndices lvls c params fields) =
      instRetIndices lvls c (substAtList idx s params) (substAtList idx s fields) := by
  have hcWf := ctorsDescWfGet hwf.ctorsWf hc
  unfold ctorDescWfBool at hcWf
  have ⟨h1, _⟩ := boolAndTrue hcWf
  have ⟨h2, _⟩ := boolAndTrue h1
  have ⟨_, hretCl⟩ := boolAndTrue h2
  have hcl := instUnivClosedList (levelAt lvls) _ c.retIndices hretCl
  unfold instRetIndices
  have h := substMapSubstArgsClosed s idx 0 (params ++ fields)
    (instUnivList (levelAt lvls) c.retIndices)
    (by rw [Nat.zero_add, listLengthAppend, hplen, hflen]; exact hcl)
  rw [Nat.add_zero, shiftZero, substAtListAppend] at h; exact h

theorem instUnivInstRetIndices (sub : Nat → XingLevel) (lvls : List XingLevel) (c : CtorDesc)
    (params fields : List DTm) :
    instUnivList sub (instRetIndices lvls c params fields) =
      instRetIndices (lvls.map (instLevel sub)) c (instUnivList sub params) (instUnivList sub fields) := by
  unfold instRetIndices
  have h := instUnivMapSubstArgs sub lvls 0 (params ++ fields) c.retIndices
  rw [instUnivListAppend] at h; exact h

/-! ### Context Transformations (`shiftCtx`, `substCtx`, `instUnivCtx`) -/

private theorem lookupTySucc (e : DCtxEntry) (Γ : List DCtxEntry) (k : Nat) :
    lookupTy (e :: Γ) (k + 1) = (lookupTy Γ k).map (shift 1 0) := by
  cases e <;> rfl

private theorem lookupValSucc (e : DCtxEntry) (Γ : List DCtxEntry) (k : Nat) :
    lookupVal (e :: Γ) (k + 1) = (lookupVal Γ k).map (shift 1 0) := by
  cases e <;> rfl

def shiftEntry (d c : Nat) : DCtxEntry → DCtxEntry
  | .bind A => .bind (shift d c A)
  | .defn A v => .defn (shift d c A) (shift d c v)

def shiftCtx (d : Nat) : List DCtxEntry → List DCtxEntry
  | [] => []
  | e :: Δ => shiftEntry d Δ.length e :: shiftCtx d Δ

def substEntry (j : Nat) (s : DTm) : DCtxEntry → DCtxEntry
  | .bind A => .bind (substAt j s A)
  | .defn A v => .defn (substAt j s A) (substAt j s v)

def substCtx (s : DTm) : List DCtxEntry → List DCtxEntry
  | [] => []
  | e :: Δ => substEntry Δ.length (shift Δ.length 0 s) e :: substCtx s Δ

def instUnivEntry (sub : Nat → XingLevel) : DCtxEntry → DCtxEntry
  | .bind A => .bind (instUnivTm sub A)
  | .defn A v => .defn (instUnivTm sub A) (instUnivTm sub v)

def instUnivCtx (sub : Nat → XingLevel) : List DCtxEntry → List DCtxEntry
  | [] => []
  | e :: Γ => instUnivEntry sub e :: instUnivCtx sub Γ

theorem shiftCtxLen (d : Nat) : ∀ Δ : List DCtxEntry, (shiftCtx d Δ).length = Δ.length
  | [] => rfl
  | _ :: Δ => congrArg Nat.succ (shiftCtxLen d Δ)

theorem substCtxLen (s : DTm) : ∀ Δ : List DCtxEntry, (substCtx s Δ).length = Δ.length
  | [] => rfl
  | _ :: Δ => congrArg Nat.succ (substCtxLen s Δ)

theorem instUnivCtxLen (sub : Nat → XingLevel) :
    ∀ Γ : List DCtxEntry, (instUnivCtx sub Γ).length = Γ.length
  | [] => rfl
  | _ :: Γ => congrArg Nat.succ (instUnivCtxLen sub Γ)

theorem lookupTyShiftInsert (Γ : List DCtxEntry) (e : DCtxEntry) :
    ∀ (Δ : List DCtxEntry) (k : Nat) (T : DTm),
      lookupTy (Δ ++ Γ) k = some T →
      lookupTy (shiftCtx 1 Δ ++ e :: Γ) (match natBle Δ.length k with | true => k + 1 | false => k) =
        some (shift 1 Δ.length T)
  | [], k, T, h => by
    change lookupTy (e :: Γ) (k + 1) = some (shift 1 0 T)
    change lookupTy Γ k = some T at h
    rw [lookupTySucc, h]; rfl
  | .bind A :: Δ, 0, T, h => by
    cases Option.some.inj h
    change some (shift 1 0 (shift 1 Δ.length A)) = some (shift 1 (Δ.length + 1) (shift 1 0 A))
    rw [shiftShift 1 1 0 Δ.length (Nat.zero_le _) A]
  | .defn A v :: Δ, 0, T, h => by
    cases Option.some.inj h
    change some (shift 1 0 (shift 1 Δ.length A)) = some (shift 1 (Δ.length + 1) (shift 1 0 A))
    rw [shiftShift 1 1 0 Δ.length (Nat.zero_le _) A]
  | e0 :: Δ, k + 1, T, h => by
    change lookupTy (e0 :: (Δ ++ Γ)) (k + 1) = some T at h
    rw [lookupTySucc] at h
    cases hl : lookupTy (Δ ++ Γ) k with
    | none => rw [hl] at h; cases h
    | some T0 =>
      rw [hl] at h
      cases Option.some.inj h
      have ih := lookupTyShiftInsert Γ e Δ k T0 hl
      cases hb : natBle Δ.length k with
      | false =>
        have hb' : natBle (e0 :: Δ).length (k + 1) = false := hb
        rw [hb']
        change lookupTy (shiftEntry 1 Δ.length e0 :: (shiftCtx 1 Δ ++ e :: Γ)) (k + 1) =
          some (shift 1 (Δ.length + 1) (shift 1 0 T0))
        rw [lookupTySucc]
        rw [hb] at ih; rw [ih]
        exact congrArg some (shiftShift 1 1 0 Δ.length (Nat.zero_le _) T0).symm
      | true =>
        have hb' : natBle (e0 :: Δ).length (k + 1) = true := hb
        rw [hb']
        change lookupTy (shiftEntry 1 Δ.length e0 :: (shiftCtx 1 Δ ++ e :: Γ)) ((k + 1) + 1) =
          some (shift 1 (Δ.length + 1) (shift 1 0 T0))
        rw [lookupTySucc]
        rw [hb] at ih; rw [ih]
        exact congrArg some (shiftShift 1 1 0 Δ.length (Nat.zero_le _) T0).symm

theorem lookupValShiftInsert (Γ : List DCtxEntry) (e : DCtxEntry) :
    ∀ (Δ : List DCtxEntry) (k : Nat) (v : DTm),
      lookupVal (Δ ++ Γ) k = some v →
      lookupVal (shiftCtx 1 Δ ++ e :: Γ) (match natBle Δ.length k with | true => k + 1 | false => k) =
        some (shift 1 Δ.length v)
  | [], k, v, h => by
    change lookupVal (e :: Γ) (k + 1) = some (shift 1 0 v)
    change lookupVal Γ k = some v at h
    rw [lookupValSucc, h]; rfl
  | .bind _ :: _, 0, _, h => by cases h
  | .defn _ v0 :: Δ, 0, v, h => by
    cases Option.some.inj h
    change some (shift 1 0 (shift 1 Δ.length v0)) = some (shift 1 (Δ.length + 1) (shift 1 0 v0))
    rw [shiftShift 1 1 0 Δ.length (Nat.zero_le _) v0]
  | e0 :: Δ, k + 1, v, h => by
    change lookupVal (e0 :: (Δ ++ Γ)) (k + 1) = some v at h
    rw [lookupValSucc] at h
    cases hl : lookupVal (Δ ++ Γ) k with
    | none => rw [hl] at h; cases h
    | some v0 =>
      rw [hl] at h
      cases Option.some.inj h
      have ih := lookupValShiftInsert Γ e Δ k v0 hl
      cases hb : natBle Δ.length k with
      | false =>
        have hb' : natBle (e0 :: Δ).length (k + 1) = false := hb
        rw [hb']
        change lookupVal (shiftEntry 1 Δ.length e0 :: (shiftCtx 1 Δ ++ e :: Γ)) (k + 1) =
          some (shift 1 (Δ.length + 1) (shift 1 0 v0))
        rw [lookupValSucc]
        rw [hb] at ih; rw [ih]
        exact congrArg some (shiftShift 1 1 0 Δ.length (Nat.zero_le _) v0).symm
      | true =>
        have hb' : natBle (e0 :: Δ).length (k + 1) = true := hb
        rw [hb']
        change lookupVal (shiftEntry 1 Δ.length e0 :: (shiftCtx 1 Δ ++ e :: Γ)) ((k + 1) + 1) =
          some (shift 1 (Δ.length + 1) (shift 1 0 v0))
        rw [lookupValSucc]
        rw [hb] at ih; rw [ih]
        exact congrArg some (shiftShift 1 1 0 Δ.length (Nat.zero_le _) v0).symm

theorem lookupTySubstLt (Γ : List DCtxEntry) (e : DCtxEntry) (s : DTm) :
    ∀ (Δ : List DCtxEntry) (k : Nat) (T : DTm),
      k < Δ.length →
      lookupTy (Δ ++ e :: Γ) k = some T →
      lookupTy (substCtx s Δ ++ Γ) k = some (substAt Δ.length (shift Δ.length 0 s) T)
  | [], _, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | .bind A :: Δ, 0, T, _, h => by
    cases Option.some.inj h
    change some (shift 1 0 (substAt Δ.length (shift Δ.length 0 s) A)) =
      some (substAt (Δ.length + 1) (shift (Δ.length + 1) 0 s) (shift 1 0 A))
    rw [shiftSubstLe 1 0 Δ.length (Nat.zero_le _) (shift Δ.length 0 s) A, shiftAdd Δ.length 1 0 s]
  | .defn A v :: Δ, 0, T, _, h => by
    cases Option.some.inj h
    change some (shift 1 0 (substAt Δ.length (shift Δ.length 0 s) A)) =
      some (substAt (Δ.length + 1) (shift (Δ.length + 1) 0 s) (shift 1 0 A))
    rw [shiftSubstLe 1 0 Δ.length (Nat.zero_le _) (shift Δ.length 0 s) A, shiftAdd Δ.length 1 0 s]
  | e0 :: Δ, k + 1, T, hlt, h => by
    change lookupTy (e0 :: (Δ ++ e :: Γ)) (k + 1) = some T at h
    rw [lookupTySucc] at h
    cases hl : lookupTy (Δ ++ e :: Γ) k with
    | none => rw [hl] at h; cases h
    | some T0 =>
      rw [hl] at h
      cases Option.some.inj h
      have ih := lookupTySubstLt Γ e s Δ k T0 (Nat.lt_of_succ_lt_succ hlt) hl
      change lookupTy (substEntry Δ.length (shift Δ.length 0 s) e0 :: (substCtx s Δ ++ Γ)) (k + 1) =
        some (substAt (Δ.length + 1) (shift (Δ.length + 1) 0 s) (shift 1 0 T0))
      rw [lookupTySucc, ih]
      change some (shift 1 0 (substAt Δ.length (shift Δ.length 0 s) T0)) = _
      rw [shiftSubstLe 1 0 Δ.length (Nat.zero_le _) (shift Δ.length 0 s) T0, shiftAdd Δ.length 1 0 s]

theorem lookupTySubstEq (Γ : List DCtxEntry) (e : DCtxEntry) (A : DTm)
    (he : match e with | .bind A' => A' = A | .defn A' _ => A' = A) :
    ∀ (Δ : List DCtxEntry) (T : DTm),
      lookupTy (Δ ++ e :: Γ) Δ.length = some T →
      T = shift (Δ.length + 1) 0 A
  | [], T, h => by
    cases e with
    | bind A' =>
      cases he; cases Option.some.inj h; rfl
    | defn A' _ =>
      cases he; cases Option.some.inj h; rfl
  | e0 :: Δ, T, h => by
    change lookupTy (e0 :: (Δ ++ e :: Γ)) (Δ.length + 1) = some T at h
    rw [lookupTySucc] at h
    cases hl : lookupTy (Δ ++ e :: Γ) Δ.length with
    | none => rw [hl] at h; cases h
    | some T0 =>
      rw [hl] at h
      cases Option.some.inj h
      exact (congrArg (shift 1 0) (lookupTySubstEq Γ e A he Δ T0 hl)).trans (shiftAdd (Δ.length + 1) 1 0 A)

theorem lookupTySubstGt (Γ : List DCtxEntry) (e : DCtxEntry) (s : DTm) :
    ∀ (Δ : List DCtxEntry) (k : Nat) (T : DTm),
      Δ.length < k →
      lookupTy (Δ ++ e :: Γ) k = some T →
      lookupTy (substCtx s Δ ++ Γ) (k - 1) = some (substAt Δ.length (shift Δ.length 0 s) T)
  | [], 0, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | [], k + 1, T, _, h => by
    change lookupTy (e :: Γ) (k + 1) = some T at h
    rw [lookupTySucc] at h
    cases hl : lookupTy Γ k with
    | none => rw [hl] at h; cases h
    | some T0 =>
      rw [hl] at h
      cases Option.some.inj h
      change lookupTy Γ k = some (substAt 0 (shift 0 0 s) (shift 1 0 T0))
      rw [substShift 0 _ T0, hl]
  | _ :: _, 0, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | e0 :: Δ, k + 1, T, hlt, h => by
    have hk : Δ.length < k := Nat.lt_of_succ_lt_succ hlt
    have hkPos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) hk
    change lookupTy (e0 :: (Δ ++ e :: Γ)) (k + 1) = some T at h
    rw [lookupTySucc] at h
    cases hl : lookupTy (Δ ++ e :: Γ) k with
    | none => rw [hl] at h; cases h
    | some T0 =>
      rw [hl] at h
      cases Option.some.inj h
      have ih := lookupTySubstGt Γ e s Δ k T0 hk hl
      cases k with
      | zero => exact absurd hkPos (Nat.lt_irrefl 0)
      | succ k' =>
        change lookupTy (substEntry Δ.length (shift Δ.length 0 s) e0 :: (substCtx s Δ ++ Γ)) (k' + 1) =
          some (substAt (Δ.length + 1) (shift (Δ.length + 1) 0 s) (shift 1 0 T0))
        rw [lookupTySucc]
        change lookupTy (substCtx s Δ ++ Γ) k' = some (substAt Δ.length (shift Δ.length 0 s) T0) at ih
        rw [ih]
        change some (shift 1 0 (substAt Δ.length (shift Δ.length 0 s) T0)) = _
        rw [shiftSubstLe 1 0 Δ.length (Nat.zero_le _) (shift Δ.length 0 s) T0, shiftAdd Δ.length 1 0 s]

theorem lookupValSubstLt (Γ : List DCtxEntry) (e : DCtxEntry) (s : DTm) :
    ∀ (Δ : List DCtxEntry) (k : Nat) (v : DTm),
      k < Δ.length →
      lookupVal (Δ ++ e :: Γ) k = some v →
      lookupVal (substCtx s Δ ++ Γ) k = some (substAt Δ.length (shift Δ.length 0 s) v)
  | [], _, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | .bind _ :: _, 0, _, _, h => by cases h
  | .defn _ v0 :: Δ, 0, v, _, h => by
    cases Option.some.inj h
    change some (shift 1 0 (substAt Δ.length (shift Δ.length 0 s) v0)) =
      some (substAt (Δ.length + 1) (shift (Δ.length + 1) 0 s) (shift 1 0 v0))
    rw [shiftSubstLe 1 0 Δ.length (Nat.zero_le _) (shift Δ.length 0 s) v0, shiftAdd Δ.length 1 0 s]
  | e0 :: Δ, k + 1, v, hlt, h => by
    change lookupVal (e0 :: (Δ ++ e :: Γ)) (k + 1) = some v at h
    rw [lookupValSucc] at h
    cases hl : lookupVal (Δ ++ e :: Γ) k with
    | none => rw [hl] at h; cases h
    | some v0 =>
      rw [hl] at h
      cases Option.some.inj h
      have ih := lookupValSubstLt Γ e s Δ k v0 (Nat.lt_of_succ_lt_succ hlt) hl
      change lookupVal (substEntry Δ.length (shift Δ.length 0 s) e0 :: (substCtx s Δ ++ Γ)) (k + 1) =
        some (substAt (Δ.length + 1) (shift (Δ.length + 1) 0 s) (shift 1 0 v0))
      rw [lookupValSucc, ih]
      change some (shift 1 0 (substAt Δ.length (shift Δ.length 0 s) v0)) = _
      rw [shiftSubstLe 1 0 Δ.length (Nat.zero_le _) (shift Δ.length 0 s) v0, shiftAdd Δ.length 1 0 s]

theorem lookupValSubstEqBind (Γ : List DCtxEntry) (A : DTm) :
    ∀ (Δ : List DCtxEntry), lookupVal (Δ ++ .bind A :: Γ) Δ.length = none
  | [] => rfl
  | e0 :: Δ => by
    change lookupVal (e0 :: (Δ ++ .bind A :: Γ)) (Δ.length + 1) = none
    rw [lookupValSucc, lookupValSubstEqBind Γ A Δ]; rfl

theorem lookupValSubstEqDefn (Γ : List DCtxEntry) (A v0 : DTm) :
    ∀ (Δ : List DCtxEntry) (v : DTm),
      lookupVal (Δ ++ .defn A v0 :: Γ) Δ.length = some v →
      v = shift (Δ.length + 1) 0 v0
  | [], v, h => by cases Option.some.inj h; rfl
  | e0 :: Δ, v, h => by
    change lookupVal (e0 :: (Δ ++ .defn A v0 :: Γ)) (Δ.length + 1) = some v at h
    rw [lookupValSucc] at h
    cases hl : lookupVal (Δ ++ .defn A v0 :: Γ) Δ.length with
    | none => rw [hl] at h; cases h
    | some v1 =>
      rw [hl] at h
      cases Option.some.inj h
      exact (congrArg (shift 1 0) (lookupValSubstEqDefn Γ A v0 Δ v1 hl)).trans (shiftAdd (Δ.length + 1) 1 0 v0)

theorem lookupValSubstGt (Γ : List DCtxEntry) (e : DCtxEntry) (s : DTm) :
    ∀ (Δ : List DCtxEntry) (k : Nat) (v : DTm),
      Δ.length < k →
      lookupVal (Δ ++ e :: Γ) k = some v →
      lookupVal (substCtx s Δ ++ Γ) (k - 1) = some (substAt Δ.length (shift Δ.length 0 s) v)
  | [], 0, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | [], k + 1, v, _, h => by
    change lookupVal (e :: Γ) (k + 1) = some v at h
    rw [lookupValSucc] at h
    cases hl : lookupVal Γ k with
    | none => rw [hl] at h; cases h
    | some v0 =>
      rw [hl] at h
      cases Option.some.inj h
      change lookupVal Γ k = some (substAt 0 (shift 0 0 s) (shift 1 0 v0))
      rw [substShift 0 _ v0, hl]
  | _ :: _, 0, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | e0 :: Δ, k + 1, v, hlt, h => by
    have hk : Δ.length < k := Nat.lt_of_succ_lt_succ hlt
    have hkPos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) hk
    change lookupVal (e0 :: (Δ ++ e :: Γ)) (k + 1) = some v at h
    rw [lookupValSucc] at h
    cases hl : lookupVal (Δ ++ e :: Γ) k with
    | none => rw [hl] at h; cases h
    | some v0 =>
      rw [hl] at h
      cases Option.some.inj h
      have ih := lookupValSubstGt Γ e s Δ k v0 hk hl
      cases k with
      | zero => exact absurd hkPos (Nat.lt_irrefl 0)
      | succ k' =>
        change lookupVal (substEntry Δ.length (shift Δ.length 0 s) e0 :: (substCtx s Δ ++ Γ)) (k' + 1) =
          some (substAt (Δ.length + 1) (shift (Δ.length + 1) 0 s) (shift 1 0 v0))
        rw [lookupValSucc]
        change lookupVal (substCtx s Δ ++ Γ) k' = some (substAt Δ.length (shift Δ.length 0 s) v0) at ih
        rw [ih]
        change some (shift 1 0 (substAt Δ.length (shift Δ.length 0 s) v0)) = _
        rw [shiftSubstLe 1 0 Δ.length (Nat.zero_le _) (shift Δ.length 0 s) v0, shiftAdd Δ.length 1 0 s]

theorem lookupTyInstUniv (sub : Nat → XingLevel) :
    ∀ (Γ : List DCtxEntry) (k : Nat) (T : DTm),
      lookupTy Γ k = some T →
      lookupTy (instUnivCtx sub Γ) k = some (instUnivTm sub T)
  | [], _, _, h => by cases h
  | .bind A :: _, 0, T, h => by
    cases Option.some.inj h
    exact congrArg some (instUnivShift sub 1 0 A).symm
  | .defn A _ :: _, 0, T, h => by
    cases Option.some.inj h
    exact congrArg some (instUnivShift sub 1 0 A).symm
  | e0 :: Γ, k + 1, T, h => by
    rw [lookupTySucc] at h
    cases hl : lookupTy Γ k with
    | none => rw [hl] at h; cases h
    | some T0 =>
      rw [hl] at h
      cases Option.some.inj h
      change lookupTy (instUnivEntry sub e0 :: instUnivCtx sub Γ) (k + 1) = some (instUnivTm sub (shift 1 0 T0))
      rw [lookupTySucc, lookupTyInstUniv sub Γ k T0 hl]
      exact congrArg some (instUnivShift sub 1 0 T0).symm

theorem lookupValInstUniv (sub : Nat → XingLevel) :
    ∀ (Γ : List DCtxEntry) (k : Nat) (v : DTm),
      lookupVal Γ k = some v →
      lookupVal (instUnivCtx sub Γ) k = some (instUnivTm sub v)
  | [], _, _, h => by cases h
  | .bind _ :: _, 0, _, h => by cases h
  | .defn _ v0 :: _, 0, v, h => by
    cases Option.some.inj h
    exact congrArg some (instUnivShift sub 1 0 v0).symm
  | e0 :: Γ, k + 1, v, h => by
    rw [lookupValSucc] at h
    cases hl : lookupVal Γ k with
    | none => rw [hl] at h; cases h
    | some v0 =>
      rw [hl] at h
      cases Option.some.inj h
      change lookupVal (instUnivEntry sub e0 :: instUnivCtx sub Γ) (k + 1) = some (instUnivTm sub (shift 1 0 v0))
      rw [lookupValSucc, lookupValInstUniv sub Γ k v0 hl]
      exact congrArg some (instUnivShift sub 1 0 v0).symm

/-! ## 2. Declarative Typing (`DHasType`) and Mutually Inductive Typed Conversion (`DEqTm`) -/

mutual
  /-- Declarative typing judgment `Γ ⊢ t : T` over curried descriptive terms `DTm`,
      strictly gating `fix` to `WallMask.yun` (`w.yun = true`) and using typed conversion `DEqTm`. -/
  inductive DHasType (env : DescIndEnv) (sig : DSig) (w : WallMask) :
      List DCtxEntry → DTm → DTm → Prop where
    | var {Γ : List DCtxEntry} {k : Nat} {T : DTm} :
        lookupTy Γ k = some T →
        DHasType env sig w Γ (.var k) T
    | sort {Γ : List DCtxEntry} (l : XingLevel) :
        DHasType env sig w Γ (.sort l) (.sort (.succ l))
    | const {Γ : List DCtxEntry} (id : Nat) (ls : List XingLevel) (ty : DTm) :
        sig.tyOf id = some ty →
        ls.length = sig.arity id →
        wallLe (sig.wallOf id) w →
        DHasType env sig w Γ (.const id ls) (instUnivTm (levelAt ls) ty)
    | ind {Γ : List DCtxEntry} (tag : Nat) (lvls : List XingLevel) (d : IndDesc) :
        env tag = some d →
        lvls.length = d.univParams →
        DHasType env sig w Γ (.ind tag lvls) (indArity d lvls)
    | pi {Γ : List DCtxEntry} {A B : DTm} {l₁ l₂ : XingLevel} :
        DHasType env sig w Γ A (.sort l₁) →
        DHasType env sig w (.bind A :: Γ) B (.sort l₂) →
        DHasType env sig w Γ (.pi A B) (.sort (.imax l₁ l₂))
    | lam {Γ : List DCtxEntry} {A body B : DTm} {l : XingLevel} :
        DHasType env sig w Γ A (.sort l) →
        DHasType env sig w (.bind A :: Γ) body B →
        DHasType env sig w Γ (.lam A body) (.pi A B)
    | app {Γ : List DCtxEntry} {fn arg A B : DTm} :
        DHasType env sig w Γ fn (.pi A B) →
        DHasType env sig w Γ arg A →
        DHasType env sig w Γ (.app fn arg) (substTop arg B)
    | letBind {Γ : List DCtxEntry} {ty val body B : DTm} {l : XingLevel} :
        DHasType env sig w Γ ty (.sort l) →
        DHasType env sig w Γ val ty →
        DHasType env sig w (.defn ty val :: Γ) body B →
        DHasType env sig w Γ (.letBind ty val body) (substTop val B)
    | fix {Γ : List DCtxEntry} {ty body : DTm} {l : XingLevel} :
        w.yun = true →
        DHasType env sig w Γ ty (.sort l) →
        DHasType env sig w (.bind ty :: Γ) body (shift 1 0 ty) →
        DHasType env sig w Γ (.fix ty body) ty
    | ctor {Γ : List DCtxEntry} (tag ci : Nat) (lvls : List XingLevel)
        (d : IndDesc) (c : CtorDesc) :
        env tag = some d →
        getCtorDesc d.ctors ci = some c →
        lvls.length = d.univParams →
        DHasType env sig w Γ (.ctor tag ci lvls) (ctorType tag d c lvls)
    | recTm {Γ : List DCtxEntry} (tag : Nat) (recLvls : List XingLevel) (d : IndDesc) :
        env tag = some d →
        recLvls.length = recLevelArity d →
        DHasType env sig w Γ (.recTm tag recLvls) (recType tag d recLvls)
    | conv {Γ : List DCtxEntry} {t A B : DTm} {l : XingLevel} :
        DHasType env sig w Γ t A →
        DHasType env sig w Γ B (.sort l) →
        DEqTm env sig w Γ A B (.sort l) →
        DHasType env sig w Γ t B

  /-- Mutually inductive typed conversion `Γ ⊢ t ≡ u : T` covering `β`, `ζ`, canonical typed
      indexed `ι`, `δ_local`, transparent `δ_const` (via `DSig.unfoldOf`, keeping `isHidden`
      constants opaque), typed function `η`, semantic `LevelEq`, equivalence, type conversion,
      and congruences for all term formers. -/
  inductive DEqTm (env : DescIndEnv) (sig : DSig) (w : WallMask) :
      List DCtxEntry → DTm → DTm → DTm → Prop where
    | refl {Γ : List DCtxEntry} {t T : DTm} :
        DHasType env sig w Γ t T →
        DEqTm env sig w Γ t t T
    | symm {Γ : List DCtxEntry} {t u T : DTm} :
        DEqTm env sig w Γ t u T →
        DEqTm env sig w Γ u t T
    | trans {Γ : List DCtxEntry} {t u v T : DTm} :
        DEqTm env sig w Γ t u T →
        DEqTm env sig w Γ u v T →
        DEqTm env sig w Γ t v T
    | conv {Γ : List DCtxEntry} {t u A B : DTm} {l : XingLevel} :
        DEqTm env sig w Γ t u A →
        DHasType env sig w Γ B (.sort l) →
        DEqTm env sig w Γ A B (.sort l) →
        DEqTm env sig w Γ t u B
    | beta {Γ : List DCtxEntry} {A body arg B : DTm} {l : XingLevel} :
        DHasType env sig w Γ A (.sort l) →
        DHasType env sig w (.bind A :: Γ) body B →
        DHasType env sig w Γ arg A →
        DEqTm env sig w Γ (.app (.lam A body) arg) (substTop arg body) (substTop arg B)
    | zeta {Γ : List DCtxEntry} {ty val body B : DTm} {l : XingLevel} :
        DHasType env sig w Γ ty (.sort l) →
        DHasType env sig w Γ val ty →
        DHasType env sig w (.defn ty val :: Γ) body B →
        DEqTm env sig w Γ (.letBind ty val body) (substTop val body) (substTop val B)
    | deltaLocal {Γ : List DCtxEntry} {k : Nat} {T v : DTm} :
        lookupTy Γ k = some T →
        lookupVal Γ k = some v →
        DEqTm env sig w Γ (.var k) v T
    | deltaConst {Γ : List DCtxEntry} (id : Nat) (ls : List XingLevel) (ty body : DTm) :
        sig.tyOf id = some ty →
        sig.unfoldOf id = some body →
        ls.length = sig.arity id →
        wallLe (sig.wallOf id) w →
        DEqTm env sig w Γ (.const id ls) (instUnivTm (levelAt ls) body)
          (instUnivTm (levelAt ls) ty)
    | iota {Γ : List DCtxEntry} (tag ci : Nat) (d : IndDesc) (c : CtorDesc)
        (recLvls : List XingLevel) (params : List DTm) (motive : DTm) (minors fields : List DTm) :
        env tag = some d →
        getCtorDesc d.ctors ci = some c →
        recLvls.length = recLevelArity d →
        params.length = d.params.length →
        minors.length = d.ctors.length →
        fields.length = c.fields.length →
        DHasType env sig w Γ
          (appList (.recTm tag recLvls)
            (params ++ [motive] ++ minors ++
              instRetIndices (recIndLvls d recLvls) c params fields ++
              [appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields)]))
          (appList motive
            (instRetIndices (recIndLvls d recLvls) c params fields ++
              [appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields)])) →
        DHasType env sig w Γ
          (iotaRhs tag ci d c recLvls params motive minors fields)
          (appList motive
            (instRetIndices (recIndLvls d recLvls) c params fields ++
              [appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields)])) →
        DEqTm env sig w Γ
          (appList (.recTm tag recLvls)
            (params ++ [motive] ++ minors ++
              instRetIndices (recIndLvls d recLvls) c params fields ++
              [appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields)]))
          (iotaRhs tag ci d c recLvls params motive minors fields)
          (appList motive
            (instRetIndices (recIndLvls d recLvls) c params fields ++
              [appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields)]))
    | eta {Γ : List DCtxEntry} {f A B : DTm} {l : XingLevel} :
        DHasType env sig w Γ A (.sort l) →
        DHasType env sig w Γ f (.pi A B) →
        DEqTm env sig w Γ (.lam A (.app (shift 1 0 f) (.var 0))) f (.pi A B)
    | sortLvl {Γ : List DCtxEntry} {l₁ l₂ : XingLevel} :
        LevelEq l₁ l₂ →
        DEqTm env sig w Γ (.sort l₁) (.sort l₂) (.sort (.succ l₁))
    | constLvl {Γ : List DCtxEntry} (id : Nat) {ls₁ ls₂ : List XingLevel} (ty : DTm) :
        sig.tyOf id = some ty →
        ls₁.length = sig.arity id →
        LevelListEq ls₁ ls₂ →
        wallLe (sig.wallOf id) w →
        DEqTm env sig w Γ (.const id ls₁) (.const id ls₂) (instUnivTm (levelAt ls₁) ty)
    | indLvl {Γ : List DCtxEntry} (tag : Nat) {lvls₁ lvls₂ : List XingLevel} (d : IndDesc) :
        env tag = some d →
        lvls₁.length = d.univParams →
        LevelListEq lvls₁ lvls₂ →
        DEqTm env sig w Γ (.ind tag lvls₁) (.ind tag lvls₂) (indArity d lvls₁)
    | ctorLvl {Γ : List DCtxEntry} (tag ci : Nat) {lvls₁ lvls₂ : List XingLevel}
        (d : IndDesc) (c : CtorDesc) :
        env tag = some d →
        getCtorDesc d.ctors ci = some c →
        lvls₁.length = d.univParams →
        LevelListEq lvls₁ lvls₂ →
        DEqTm env sig w Γ (.ctor tag ci lvls₁) (.ctor tag ci lvls₂) (ctorType tag d c lvls₁)
    | recLvl {Γ : List DCtxEntry} (tag : Nat) {recLvls₁ recLvls₂ : List XingLevel} (d : IndDesc) :
        env tag = some d →
        recLvls₁.length = recLevelArity d →
        LevelListEq recLvls₁ recLvls₂ →
        DEqTm env sig w Γ (.recTm tag recLvls₁) (.recTm tag recLvls₂) (recType tag d recLvls₁)
    | piCong {Γ : List DCtxEntry} {A₁ A₂ B₁ B₂ : DTm} {l₁ l₂ : XingLevel} :
        DEqTm env sig w Γ A₁ A₂ (.sort l₁) →
        DEqTm env sig w (.bind A₁ :: Γ) B₁ B₂ (.sort l₂) →
        DEqTm env sig w Γ (.pi A₁ B₁) (.pi A₂ B₂) (.sort (.imax l₁ l₂))
    | lamCong {Γ : List DCtxEntry} {A₁ A₂ b₁ b₂ B : DTm} {l : XingLevel} :
        DHasType env sig w Γ A₁ (.sort l) →
        DEqTm env sig w Γ A₁ A₂ (.sort l) →
        DEqTm env sig w (.bind A₁ :: Γ) b₁ b₂ B →
        DEqTm env sig w Γ (.lam A₁ b₁) (.lam A₂ b₂) (.pi A₁ B)
    | appCong {Γ : List DCtxEntry} {f₁ f₂ a₁ a₂ A B : DTm} :
        DEqTm env sig w Γ f₁ f₂ (.pi A B) →
        DEqTm env sig w Γ a₁ a₂ A →
        DEqTm env sig w Γ (.app f₁ a₁) (.app f₂ a₂) (substTop a₁ B)
    | letCong {Γ : List DCtxEntry} {ty₁ ty₂ v₁ v₂ b₁ b₂ B : DTm} {l : XingLevel} :
        DHasType env sig w Γ ty₁ (.sort l) →
        DEqTm env sig w Γ ty₁ ty₂ (.sort l) →
        DEqTm env sig w Γ v₁ v₂ ty₁ →
        DEqTm env sig w (.defn ty₁ v₁ :: Γ) b₁ b₂ B →
        DEqTm env sig w Γ (.letBind ty₁ v₁ b₁) (.letBind ty₂ v₂ b₂) (substTop v₁ B)
    | fixCong {Γ : List DCtxEntry} {ty₁ ty₂ b₁ b₂ : DTm} {l : XingLevel} :
        w.yun = true →
        DHasType env sig w Γ ty₁ (.sort l) →
        DEqTm env sig w Γ ty₁ ty₂ (.sort l) →
        DEqTm env sig w (.bind ty₁ :: Γ) b₁ b₂ (shift 1 0 ty₁) →
        DEqTm env sig w Γ (.fix ty₁ b₁) (.fix ty₂ b₂) ty₁
end

/-- Derived function extensionality form of typed `η`: if `f, g : Π A B` agree when applied to
    variable `0` in `A :: Γ`, then `DEqTm Γ f g (Π A B)`. -/
theorem dEqTmFunEta {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {f g A B : DTm} {l : XingLevel}
    (hA : DHasType env sig w Γ A (.sort l))
    (hf : DHasType env sig w Γ f (.pi A B))
    (hg : DHasType env sig w Γ g (.pi A B))
    (hbody : DEqTm env sig w (.bind A :: Γ) (.app (shift 1 0 f) (.var 0)) (.app (shift 1 0 g) (.var 0)) B) :
    DEqTm env sig w Γ f g (.pi A B) :=
  .trans (.symm (.eta hA hf)) (.trans (.lamCong hA (.refl hA) hbody) (.eta hA hg))

/-- Direct 3-line substitution functionality on type families via `β` + `appCong`. -/
theorem dSubstEqTm {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {A B a₁ a₂ : DTm} {lA lB : XingLevel}
    (hA : DHasType env sig w Γ A (.sort lA))
    (hB : DHasType env sig w (.bind A :: Γ) B (.sort lB))
    (ha₁ : DHasType env sig w Γ a₁ A)
    (ha₂ : DHasType env sig w Γ a₂ A)
    (heq : DEqTm env sig w Γ a₁ a₂ A) :
    DEqTm env sig w Γ (substTop a₁ B) (substTop a₂ B) (.sort lB) := by
  have h1 : DEqTm env sig w Γ (.app (.lam A B) a₁) (substTop a₁ B) (.sort lB) :=
    .beta hA hB ha₁
  have h2 : DEqTm env sig w Γ (.app (.lam A B) a₁) (.app (.lam A B) a₂) (.sort lB) :=
    .appCong (.refl (.lam hA hB)) heq
  have h3 : DEqTm env sig w Γ (.app (.lam A B) a₂) (substTop a₂ B) (.sort lB) :=
    .beta hA hB ha₂
  exact .trans (.symm h1) (.trans h2 h3)

/-- Well-formed local context `Γ` under `(env, sig, w)`. -/
inductive DCtxWf (env : DescIndEnv) (sig : DSig) (w : WallMask) : List DCtxEntry → Prop where
  | nil : DCtxWf env sig w []
  | bind {Γ : List DCtxEntry} {A : DTm} {l : XingLevel} :
      DCtxWf env sig w Γ →
      DHasType env sig w Γ A (.sort l) →
      DCtxWf env sig w (.bind A :: Γ)
  | defn {Γ : List DCtxEntry} {A v : DTm} {l : XingLevel} :
      DCtxWf env sig w Γ →
      DHasType env sig w Γ A (.sort l) →
      DHasType env sig w Γ v A →
      wallLe (wallOfTm sig v) w →
      DCtxWf env sig w (.defn A v :: Γ)

/-- All declared constant types and bodies (including `isHidden = true` bodies) are well-typed
    in the empty context under their declared wall masks. -/
structure DescSigDefsWf (env : DescIndEnv) (sig : DSig) : Prop where
  tyTyped : ∀ id ty, sig.tyOf id = some ty →
    ∃ l, DHasType env sig (sig.wallOf id) [] ty (.sort l)
  defTyped : ∀ id ty body, sig.tyOf id = some ty → sig.defOf id = some body →
    DHasType env sig (sig.wallOf id) [] body ty

/-- Extend a local context `Γ` with a telescope of binder types `[A₀, …, A_{k-1}]` in left-to-right
    binding order (matching `mkPis`, so `A_{k-1}` becomes de Bruijn index `0`). -/
def pushBindTel : List DCtxEntry → List DTm → List DCtxEntry
  | Γ, [] => Γ
  | Γ, A :: As => pushBindTel (.bind A :: Γ) As

/-- Every binder `(dom, lvl)` in telescope `bs`, instantiated at `lvls`, has its exact declared sort
    `instLevel (levelAt lvls) lvl` under `WallMask.li` in its running binder context. -/
def TelDeclaredLevelsWf (env : DescIndEnv) (sig : DSig) (lvls : List XingLevel) :
    List DCtxEntry → List (DTm × XingLevel) → Prop
  | _, [] => True
  | Γ, (dom, lvl) :: rest =>
      let dom' := instUnivTm (levelAt lvls) dom
      DHasType env sig WallMask.li Γ dom' (.sort (instLevel (levelAt lvls) lvl)) ∧
      TelDeclaredLevelsWf env sig lvls (.bind dom' :: Γ) rest

/-- Every constructor field has its declared universe level(s) verified by `DHasType` under
    `WallMask.li` in the exact instantiated parameter and prior-field context matching `ctorType`:
    - `.plain ty lvl`: `instUnivTm (levelAt lvls) ty : .sort (instLevel (levelAt lvls) lvl)`
    - `.recField binders _`: each binder `(dom, w)` in `binders` has type
      `.sort (instLevel (levelAt lvls) w)` in its extended binder context. -/
def FieldsDeclaredLevelsWf (env : DescIndEnv) (sig : DSig)
    (tag : Nat) (lvls : List XingLevel) (numParams : Nat) :
    Nat → List DCtxEntry → List DescField → Prop
  | _, _, [] => True
  | j, Γ, f :: rest =>
      let fieldTy := ctorFieldType tag lvls numParams j f
      (match f with
       | .plain ty lvl =>
           DHasType env sig WallMask.li Γ
             (instUnivTm (levelAt lvls) ty) (.sort (instLevel (levelAt lvls) lvl))
       | .recField binders _ =>
           TelDeclaredLevelsWf env sig lvls Γ binders) ∧
      FieldsDeclaredLevelsWf env sig tag lvls numParams (j + 1) (.bind fieldTy :: Γ) rest

/-- Synthesized arity, constructor, and recursor types of every inductive in `env` are valid types,
    and every constructor field actually has its declared universe sort (`fieldsTyped`). -/
structure DescEnvTypesWf (env : DescIndEnv) (sig : DSig) : Prop where
  arityTyped : ∀ tag d lvls, env tag = some d → lvls.length = d.univParams →
    ∃ l, DHasType env sig WallMask.li [] (indArity d lvls) (.sort l)
  ctorTyped : ∀ tag ci d c lvls, env tag = some d → getCtorDesc d.ctors ci = some c →
    lvls.length = d.univParams →
    ∃ l, DHasType env sig WallMask.li [] (ctorType tag d c lvls) (.sort l)
  recTyped : ∀ tag d recLvls, env tag = some d → recLvls.length = recLevelArity d →
    ∃ l, DHasType env sig WallMask.li [] (recType tag d recLvls) (.sort l)
  fieldsTyped : ∀ tag ci d c lvls, env tag = some d → getCtorDesc d.ctors ci = some c →
    lvls.length = d.univParams →
    FieldsDeclaredLevelsWf env sig tag lvls d.params.length 0
      (pushBindTel [] (instUnivList (levelAt lvls) (d.params.map Prod.fst))) c.fields

/-! ## 3. Bidirectional Typing (`DInfer` and `DCheck`) Matching `daoli-wen-li/src/check.rs` -/

/-- Whether a term is handled structurally by `DCheck` (`lam` and `letBind`). -/
def isLamOrLet : DTm → Bool
  | .lam _ _ => true
  | .letBind _ _ _ => true
  | _ => false

mutual
  /-- Bidirectional type inference `Γ ⊢ t ⇒ T` matching `daoli-wen-li/src/check.rs::infer_`. -/
  inductive DInfer (env : DescIndEnv) (sig : DSig) (w : WallMask) :
      List DCtxEntry → DTm → DTm → Prop where
    | var {Γ : List DCtxEntry} {k : Nat} {T : DTm} :
        lookupTy Γ k = some T →
        DInfer env sig w Γ (.var k) T
    | sort {Γ : List DCtxEntry} (l : XingLevel) :
        DInfer env sig w Γ (.sort l) (.sort (.succ l))
    | const {Γ : List DCtxEntry} (id : Nat) (ls : List XingLevel) (ty : DTm) :
        sig.tyOf id = some ty →
        ls.length = sig.arity id →
        wallLe (sig.wallOf id) w →
        DInfer env sig w Γ (.const id ls) (instUnivTm (levelAt ls) ty)
    | ind {Γ : List DCtxEntry} (tag : Nat) (lvls : List XingLevel) (d : IndDesc) :
        env tag = some d →
        lvls.length = d.univParams →
        DInfer env sig w Γ (.ind tag lvls) (indArity d lvls)
    | pi {Γ : List DCtxEntry} {A B tyA tyB : DTm} {l₁ l₂ : XingLevel} :
        DInfer env sig w Γ A tyA →
        DEqTm env sig w Γ tyA (.sort l₁) (.sort (.succ l₁)) →
        DInfer env sig w (.bind A :: Γ) B tyB →
        DEqTm env sig w (.bind A :: Γ) tyB (.sort l₂) (.sort (.succ l₂)) →
        DInfer env sig w Γ (.pi A B) (.sort (.imax l₁ l₂))
    | lam {Γ : List DCtxEntry} {A body B tyA : DTm} {l : XingLevel} :
        DInfer env sig w Γ A tyA →
        DEqTm env sig w Γ tyA (.sort l) (.sort (.succ l)) →
        DInfer env sig w (.bind A :: Γ) body B →
        DInfer env sig w Γ (.lam A body) (.pi A B)
    | app {Γ : List DCtxEntry} {fn arg fty A B : DTm} {lPi : XingLevel} :
        DInfer env sig w Γ fn fty →
        DHasType env sig w Γ (.pi A B) (.sort lPi) →
        DEqTm env sig w Γ fty (.pi A B) (.sort lPi) →
        DCheck env sig w Γ arg A →
        DInfer env sig w Γ (.app fn arg) (substTop arg B)
    | letBind {Γ : List DCtxEntry} {ty val body B tyTy : DTm} {l : XingLevel} :
        DInfer env sig w Γ ty tyTy →
        DEqTm env sig w Γ tyTy (.sort l) (.sort (.succ l)) →
        DCheck env sig w Γ val ty →
        DInfer env sig w (.defn ty val :: Γ) body B →
        DInfer env sig w Γ (.letBind ty val body) (substTop val B)
    | fix {Γ : List DCtxEntry} {ty body tyTy : DTm} {l : XingLevel} :
        w.yun = true →
        DInfer env sig w Γ ty tyTy →
        DEqTm env sig w Γ tyTy (.sort l) (.sort (.succ l)) →
        DCheck env sig w (.bind ty :: Γ) body (shift 1 0 ty) →
        DInfer env sig w Γ (.fix ty body) ty
    | ctor {Γ : List DCtxEntry} (tag ci : Nat) (lvls : List XingLevel)
        (d : IndDesc) (c : CtorDesc) :
        env tag = some d →
        getCtorDesc d.ctors ci = some c →
        lvls.length = d.univParams →
        DInfer env sig w Γ (.ctor tag ci lvls) (ctorType tag d c lvls)
    | recTm {Γ : List DCtxEntry} (tag : Nat) (recLvls : List XingLevel) (d : IndDesc) :
        env tag = some d →
        recLvls.length = recLevelArity d →
        DInfer env sig w Γ (.recTm tag recLvls) (recType tag d recLvls)

  /-- Bidirectional type checking `Γ ⊢ t ⇐ T` matching `daoli-wen-li/src/check.rs::check_`:
      `lam` and `letBind` are checked structurally against expected type `T`; all other terms
      switch to `DInfer` + `DEqTm`. -/
  inductive DCheck (env : DescIndEnv) (sig : DSig) (w : WallMask) :
      List DCtxEntry → DTm → DTm → Prop where
    | lam {Γ : List DCtxEntry} {A body T dom cod tyA : DTm} {l lT lCod : XingLevel} :
        DInfer env sig w Γ A tyA →
        DEqTm env sig w Γ tyA (.sort l) (.sort (.succ l)) →
        DHasType env sig w Γ T (.sort lT) →
        DHasType env sig w Γ (.pi dom cod) (.sort lT) →
        DEqTm env sig w Γ T (.pi dom cod) (.sort lT) →
        DEqTm env sig w Γ A dom (.sort l) →
        DHasType env sig w (.bind A :: Γ) cod (.sort lCod) →
        LevelEq (.imax l lCod) lT →
        DCheck env sig w (.bind A :: Γ) body cod →
        DCheck env sig w Γ (.lam A body) T
    | letBind {Γ : List DCtxEntry} {ty val body T tyTy : DTm} {l : XingLevel} :
        DInfer env sig w Γ ty tyTy →
        DEqTm env sig w Γ tyTy (.sort l) (.sort (.succ l)) →
        DCheck env sig w Γ val ty →
        DCheck env sig w (.defn ty val :: Γ) body (shift 1 0 T) →
        DCheck env sig w Γ (.letBind ty val body) T
    | sub {Γ : List DCtxEntry} {t A T : DTm} {l : XingLevel} :
        isLamOrLet t = false →
        DInfer env sig w Γ t A →
        DHasType env sig w Γ T (.sort l) →
        DEqTm env sig w Γ A T (.sort l) →
        DCheck env sig w Γ t T
end

mutual
  /-- Bidirectional inference embeds soundly into declarative typing `DHasType`. -/
  theorem dInfer_to_dHasType {env : DescIndEnv} {sig : DSig} {w : WallMask}
      {Γ : List DCtxEntry} {t T : DTm} (h : DInfer env sig w Γ t T) :
      DHasType env sig w Γ t T := by
    match h with
    | .var hk => exact .var hk
    | .sort l => exact .sort l
    | .const id ls ty hty hlen hw => exact .const id ls ty hty hlen hw
    | .ind tag lvls d hd hlen => exact .ind tag lvls d hd hlen
    | .pi hA hEqA hB hEqB =>
      exact .pi (.conv (dInfer_to_dHasType hA) (.sort _) hEqA)
        (.conv (dInfer_to_dHasType hB) (.sort _) hEqB)
    | .lam hA hEqA hb =>
      exact .lam (.conv (dInfer_to_dHasType hA) (.sort _) hEqA) (dInfer_to_dHasType hb)
    | .app hf hPi hEqF ha =>
      exact .app (.conv (dInfer_to_dHasType hf) hPi hEqF) (dCheck_to_dHasType ha)
    | .letBind hTy hEqTy hv hb =>
      exact .letBind (.conv (dInfer_to_dHasType hTy) (.sort _) hEqTy)
        (dCheck_to_dHasType hv) (dInfer_to_dHasType hb)
    | .fix hyun hTy hEqTy hb =>
      exact .fix hyun (.conv (dInfer_to_dHasType hTy) (.sort _) hEqTy) (dCheck_to_dHasType hb)
    | .ctor tag ci lvls d c hd hc hlen => exact .ctor tag ci lvls d c hd hc hlen
    | .recTm tag recLvls d hd hlen => exact .recTm tag recLvls d hd hlen

  /-- Bidirectional checking embeds soundly into declarative typing `DHasType`. -/
  theorem dCheck_to_dHasType {env : DescIndEnv} {sig : DSig} {w : WallMask}
      {Γ : List DCtxEntry} {t T : DTm} (h : DCheck env sig w Γ t T) :
      DHasType env sig w Γ t T := by
    match h with
    | @DCheck.lam _ _ _ _ A body T dom cod tyA l lT lCod hA hEqA hT _ hEqT hDomEq hCod hLvl hb =>
      have hAT : DHasType env sig w Γ A (.sort l) := .conv (dInfer_to_dHasType hA) (.sort l) hEqA
      have hLam : DHasType env sig w Γ (.lam A body) (.pi A cod) := .lam hAT (dCheck_to_dHasType hb)
      have hPiEq : DEqTm env sig w Γ (.pi A cod) (.pi dom cod) (.sort (.imax l lCod)) :=
        .piCong hDomEq (.refl hCod)
      have hPiEq' : DEqTm env sig w Γ (.pi A cod) (.pi dom cod) (.sort lT) :=
        .conv hPiEq (.sort lT) (.symm (.sortLvl (levelEqSymm hLvl)))
      exact .conv hLam hT (.trans hPiEq' (.symm hEqT))
    | .letBind hTy hEqTy hv hb =>
      have h1 : DHasType env sig w Γ (.letBind _ _ _) (substTop _ (shift 1 0 T)) :=
        .letBind (.conv (dInfer_to_dHasType hTy) (.sort _) hEqTy)
          (dCheck_to_dHasType hv) (dCheck_to_dHasType hb)
      unfold substTop at h1
      rw [substShift 0 _ T] at h1
      exact h1
    | .sub _ hi hT hEq => exact .conv (dInfer_to_dHasType hi) hT hEq
end

/-! ## 4. Domain-Erased Confluence (`ErTm`) and Injectivity Even Under Function η -/

/-- Domain-erased term syntax: identical to `DTm` except `lam` erases its domain annotation so
    that `β` and `η` commute directly without domain-annotation mismatches. -/
inductive ErTm where
  | var (idx : Nat)
  | sort (lvl : XingLevel)
  | const (id : Nat) (lvls : List XingLevel)
  | ind (tag : Nat) (lvls : List XingLevel)
  | pi (dom cod : ErTm)
  | lam (body : ErTm)
  | app (fn arg : ErTm)
  | letBind (ty val body : ErTm)
  | fix (ty body : ErTm)
  | ctor (tag ctorIdx : Nat) (lvls : List XingLevel)
  | recTm (tag : Nat) (lvls : List XingLevel)

/-- Structural injectivity helpers for `ErTm` (no generated `.inj` under `genInjectivity false`). -/
private def erGetVar : ErTm → Nat → Nat | .var k, _ => k | _, d => d
private def erGetConstId : ErTm → Nat → Nat | .const id _, _ => id | _, d => d
private def erGetConstLvls : ErTm → List XingLevel → List XingLevel | .const _ ls, _ => ls | _, d => d
private def erGetIndTag : ErTm → Nat → Nat | .ind t _, _ => t | _, d => d
private def erGetIndLvls : ErTm → List XingLevel → List XingLevel | .ind _ ls, _ => ls | _, d => d
private def erGetCtorTag : ErTm → Nat → Nat | .ctor t _ _, _ => t | _, d => d
private def erGetCtorIdx : ErTm → Nat → Nat | .ctor _ ci _, _ => ci | _, d => d
private def erGetCtorLvls : ErTm → List XingLevel → List XingLevel | .ctor _ _ ls, _ => ls | _, d => d
private def erGetRecTag : ErTm → Nat → Nat | .recTm t _, _ => t | _, d => d
private def erGetRecLvls : ErTm → List XingLevel → List XingLevel | .recTm _ ls, _ => ls | _, d => d
private def erGetPiDom : ErTm → ErTm → ErTm | .pi a _, _ => a | _, d => d
private def erGetPiCod : ErTm → ErTm → ErTm | .pi _ b, _ => b | _, d => d
private def erGetLamBody : ErTm → ErTm → ErTm | .lam b, _ => b | _, d => d
private def erGetAppFn : ErTm → ErTm → ErTm | .app f _, _ => f | _, d => d
private def erGetAppArg : ErTm → ErTm → ErTm | .app _ a, _ => a | _, d => d
private def erGetLetTy : ErTm → ErTm → ErTm | .letBind t _ _, _ => t | _, d => d
private def erGetLetVal : ErTm → ErTm → ErTm | .letBind _ v _, _ => v | _, d => d
private def erGetLetBody : ErTm → ErTm → ErTm | .letBind _ _ b, _ => b | _, d => d
private def erGetFixTy : ErTm → ErTm → ErTm | .fix t _, _ => t | _, d => d
private def erGetFixBody : ErTm → ErTm → ErTm | .fix _ b, _ => b | _, d => d

private theorem erVarInj {k₁ k₂ : Nat} (h : ErTm.var k₁ = .var k₂) : k₁ = k₂ :=
  congrArg (fun t => erGetVar t k₁) h
private theorem erConstInj {id₁ id₂ : Nat} {ls₁ ls₂ : List XingLevel}
    (h : ErTm.const id₁ ls₁ = .const id₂ ls₂) : id₁ = id₂ ∧ ls₁ = ls₂ :=
  ⟨congrArg (fun t => erGetConstId t id₁) h, congrArg (fun t => erGetConstLvls t ls₁) h⟩
private theorem erIndInj {t₁ t₂ : Nat} {ls₁ ls₂ : List XingLevel}
    (h : ErTm.ind t₁ ls₁ = .ind t₂ ls₂) : t₁ = t₂ ∧ ls₁ = ls₂ :=
  ⟨congrArg (fun t => erGetIndTag t t₁) h, congrArg (fun t => erGetIndLvls t ls₁) h⟩
private theorem erCtorInj {t₁ t₂ ci₁ ci₂ : Nat} {ls₁ ls₂ : List XingLevel}
    (h : ErTm.ctor t₁ ci₁ ls₁ = .ctor t₂ ci₂ ls₂) : t₁ = t₂ ∧ ci₁ = ci₂ ∧ ls₁ = ls₂ :=
  ⟨congrArg (fun t => erGetCtorTag t t₁) h, congrArg (fun t => erGetCtorIdx t ci₁) h,
   congrArg (fun t => erGetCtorLvls t ls₁) h⟩
private theorem erRecTmInj {t₁ t₂ : Nat} {ls₁ ls₂ : List XingLevel}
    (h : ErTm.recTm t₁ ls₁ = .recTm t₂ ls₂) : t₁ = t₂ ∧ ls₁ = ls₂ :=
  ⟨congrArg (fun t => erGetRecTag t t₁) h, congrArg (fun t => erGetRecLvls t ls₁) h⟩
private theorem erPiInj {a₁ a₂ b₁ b₂ : ErTm}
    (h : ErTm.pi a₁ b₁ = .pi a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨congrArg (fun t => erGetPiDom t a₁) h, congrArg (fun t => erGetPiCod t b₁) h⟩
private theorem erLamInj {b₁ b₂ : ErTm} (h : ErTm.lam b₁ = .lam b₂) : b₁ = b₂ :=
  congrArg (fun t => erGetLamBody t b₁) h
private theorem erAppInj {f₁ f₂ a₁ a₂ : ErTm}
    (h : ErTm.app f₁ a₁ = .app f₂ a₂) : f₁ = f₂ ∧ a₁ = a₂ :=
  ⟨congrArg (fun t => erGetAppFn t f₁) h, congrArg (fun t => erGetAppArg t a₁) h⟩
private theorem erLetBindInj {t₁ t₂ v₁ v₂ b₁ b₂ : ErTm}
    (h : ErTm.letBind t₁ v₁ b₁ = .letBind t₂ v₂ b₂) : t₁ = t₂ ∧ v₁ = v₂ ∧ b₁ = b₂ :=
  ⟨congrArg (fun t => erGetLetTy t t₁) h, congrArg (fun t => erGetLetVal t v₁) h,
   congrArg (fun t => erGetLetBody t b₁) h⟩
private theorem erFixInj {t₁ t₂ b₁ b₂ : ErTm}
    (h : ErTm.fix t₁ b₁ = .fix t₂ b₂) : t₁ = t₂ ∧ b₁ = b₂ :=
  ⟨congrArg (fun t => erGetFixTy t t₁) h, congrArg (fun t => erGetFixBody t b₁) h⟩

/-- Domain-erased local context entry (`bind` or transparent local `defn`). -/
inductive ErCtxEntry where
  | bind
  | defn (val : ErTm)

/-- Erase `lam` domain annotations from `DTm`. -/
def erase : DTm → ErTm
  | .var k => .var k
  | .sort l => .sort l
  | .const id ls => .const id ls
  | .ind tag ls => .ind tag ls
  | .pi d c => .pi (erase d) (erase c)
  | .lam _ b => .lam (erase b)
  | .app f a => .app (erase f) (erase a)
  | .letBind t v b => .letBind (erase t) (erase v) (erase b)
  | .fix t b => .fix (erase t) (erase b)
  | .ctor tag ci ls => .ctor tag ci ls
  | .recTm tag ls => .recTm tag ls

def eraseList : List DTm → List ErTm
  | [] => []
  | t :: ts => erase t :: eraseList ts

def eraseEntry : DCtxEntry → ErCtxEntry
  | .bind _ => .bind
  | .defn _ v => .defn (erase v)

def eraseCtx : List DCtxEntry → List ErCtxEntry
  | [] => []
  | e :: Γ => eraseEntry e :: eraseCtx Γ

/-! ### De Bruijn & Telescope Operations on `ErTm` -/

def erShift (d c : Nat) : ErTm → ErTm
  | .var k =>
    match natBle c k with
    | true => .var (k + d)
    | false => .var k
  | .sort l => .sort l
  | .const id ls => .const id ls
  | .ind tag ls => .ind tag ls
  | .pi dom cod => .pi (erShift d c dom) (erShift d (c + 1) cod)
  | .lam body => .lam (erShift d (c + 1) body)
  | .app fn arg => .app (erShift d c fn) (erShift d c arg)
  | .letBind ty val body => .letBind (erShift d c ty) (erShift d c val) (erShift d (c + 1) body)
  | .fix ty body => .fix (erShift d c ty) (erShift d (c + 1) body)
  | .ctor tag ci ls => .ctor tag ci ls
  | .recTm tag ls => .recTm tag ls

def erShiftList (d c : Nat) : List ErTm → List ErTm
  | [] => []
  | t :: ts => erShift d c t :: erShiftList d c ts

def erSubstAt (j : Nat) (s : ErTm) : ErTm → ErTm
  | .var k =>
    match natCmp k j with
    | .lt => .var k
    | .eq => s
    | .gt => .var (k - 1)
  | .sort l => .sort l
  | .const id ls => .const id ls
  | .ind tag ls => .ind tag ls
  | .pi dom cod => .pi (erSubstAt j s dom) (erSubstAt (j + 1) (erShift 1 0 s) cod)
  | .lam body => .lam (erSubstAt (j + 1) (erShift 1 0 s) body)
  | .app fn arg => .app (erSubstAt j s fn) (erSubstAt j s arg)
  | .letBind ty val body =>
    .letBind (erSubstAt j s ty) (erSubstAt j s val) (erSubstAt (j + 1) (erShift 1 0 s) body)
  | .fix ty body => .fix (erSubstAt j s ty) (erSubstAt (j + 1) (erShift 1 0 s) body)
  | .ctor tag ci ls => .ctor tag ci ls
  | .recTm tag ls => .recTm tag ls

def erSubstAtList (j : Nat) (s : ErTm) : List ErTm → List ErTm
  | [] => []
  | t :: ts => erSubstAt j s t :: erSubstAtList j s ts

def erSubstTop (s t : ErTm) : ErTm := erSubstAt 0 s t

def erInstUniv (sub : Nat → XingLevel) : ErTm → ErTm
  | .var k => .var k
  | .sort l => .sort (instLevel sub l)
  | .const id ls => .const id (ls.map (instLevel sub))
  | .ind tag ls => .ind tag (ls.map (instLevel sub))
  | .pi dom cod => .pi (erInstUniv sub dom) (erInstUniv sub cod)
  | .lam body => .lam (erInstUniv sub body)
  | .app fn arg => .app (erInstUniv sub fn) (erInstUniv sub arg)
  | .letBind ty val body =>
    .letBind (erInstUniv sub ty) (erInstUniv sub val) (erInstUniv sub body)
  | .fix ty body => .fix (erInstUniv sub ty) (erInstUniv sub body)
  | .ctor tag ci ls => .ctor tag ci (ls.map (instLevel sub))
  | .recTm tag ls => .recTm tag (ls.map (instLevel sub))

def erInstUnivList (sub : Nat → XingLevel) : List ErTm → List ErTm
  | [] => []
  | t :: ts => erInstUniv sub t :: erInstUnivList sub ts

def erIsClosedAt (bound : Nat) : ErTm → Bool
  | .var k => natBlt k bound
  | .sort _ => true
  | .const _ _ => true
  | .ind _ _ => true
  | .pi d c => erIsClosedAt bound d && erIsClosedAt (bound + 1) c
  | .lam b => erIsClosedAt (bound + 1) b
  | .app f a => erIsClosedAt bound f && erIsClosedAt bound a
  | .letBind t v b => erIsClosedAt bound t && erIsClosedAt bound v && erIsClosedAt (bound + 1) b
  | .fix t b => erIsClosedAt bound t && erIsClosedAt (bound + 1) b
  | .ctor _ _ _ => true
  | .recTm _ _ => true

/-- Does de Bruijn index `c` occur free in `e`? -/
def erFreeAt (c : Nat) : ErTm → Bool
  | .var k => natEqBool k c
  | .sort _ => false
  | .const _ _ => false
  | .ind _ _ => false
  | .pi d b => erFreeAt c d || erFreeAt (c + 1) b
  | .lam b => erFreeAt (c + 1) b
  | .app f a => erFreeAt c f || erFreeAt c a
  | .letBind t v b => erFreeAt c t || erFreeAt c v || erFreeAt (c + 1) b
  | .fix t b => erFreeAt c t || erFreeAt (c + 1) b
  | .ctor _ _ _ => false
  | .recTm _ _ => false

/-- Decrement every variable `> c` by 1 (exact inverse of `erShift 1 c` when `erFreeAt c e = false`). -/
def erUnshift (c : Nat) : ErTm → ErTm
  | .var k =>
    match natBlt c k with
    | true => .var (k - 1)
    | false => .var k
  | .sort l => .sort l
  | .const id ls => .const id ls
  | .ind tag ls => .ind tag ls
  | .pi d b => .pi (erUnshift c d) (erUnshift (c + 1) b)
  | .lam b => .lam (erUnshift (c + 1) b)
  | .app f a => .app (erUnshift c f) (erUnshift c a)
  | .letBind t v b => .letBind (erUnshift c t) (erUnshift c v) (erUnshift (c + 1) b)
  | .fix t b => .fix (erUnshift c t) (erUnshift (c + 1) b)
  | .ctor tag ci ls => .ctor tag ci ls
  | .recTm tag ls => .recTm tag ls

def erLookupVal : List ErCtxEntry → Nat → Option ErTm
  | [], _ => none
  | .bind :: _, 0 => none
  | .defn v :: _, 0 => some (erShift 1 0 v)
  | _ :: Γ, k + 1 => (erLookupVal Γ k).map (erShift 1 0)

def erAppList : ErTm → List ErTm → ErTm
  | fn, [] => fn
  | fn, a :: as => erAppList (.app fn a) as

def erUnappAux : ErTm → List ErTm → ErTm × List ErTm
  | .app f a, acc => erUnappAux f (a :: acc)
  | h, acc => (h, acc)

def erUnapp (t : ErTm) : ErTm × List ErTm := erUnappAux t []

def erMkLams : Nat → ErTm → ErTm
  | 0, body => body
  | k + 1, body => .lam (erMkLams k body)

def erParamVars : Nat → Nat → List ErTm
  | 0, _ => []
  | n + 1, offset => .var (offset + n) :: erParamVars n offset

def erGetTmOrSort0 : List ErTm → Nat → ErTm
  | [], _ => .sort .zero
  | t :: _, 0 => t
  | _ :: ts, n + 1 => erGetTmOrSort0 ts n

def erSubstArgs (c : Nat) : List ErTm → ErTm → ErTm
  | [], t => t
  | a :: as, t => erSubstArgs c as (erSubstAt (c + as.length) (erShift (c + as.length) 0 a) t)

def erMkIhValue (recPrefix fieldVal : ErTm) (k : Nat) (retIndices : List ErTm) : ErTm :=
  let p' := erShift k 0 recPrefix
  let fApp := erAppList (erShift k 0 fieldVal) (erParamVars k 0)
  erMkLams k (erAppList p' (retIndices ++ [fApp]))

def erBuildIhs (lvls : List XingLevel) (recPrefix : ErTm) (params fields : List ErTm) :
    Nat → List DescField → List ErTm
  | _, [] => []
  | j, .plain _ _ :: fs => erBuildIhs lvls recPrefix params fields (j + 1) fs
  | j, .recField binders retIndices :: fs =>
    let sub := levelAt lvls
    let prefixArgs := params ++ listTake j fields
    let rIdxs := (eraseList (instUnivList sub retIndices)).map (erSubstArgs binders.length prefixArgs)
    let ihVal := erMkIhValue recPrefix (erGetTmOrSort0 fields j) binders.length rIdxs
    ihVal :: erBuildIhs lvls recPrefix params fields (j + 1) fs

def erIotaRhs (tag ci : Nat) (d : IndDesc) (c : CtorDesc) (recLvls : List XingLevel)
    (params : List ErTm) (motive : ErTm) (minors fields : List ErTm) : ErTm :=
  let lvls := recIndLvls d recLvls
  let recPrefix := erAppList (.recTm tag recLvls) (params ++ [motive] ++ minors)
  let ihs := erBuildIhs lvls recPrefix params fields 0 c.fields
  erAppList (erGetTmOrSort0 minors ci) (fields ++ ihs)

/-! ### Algebraic Laws on `ErTm` and Commutation with `erase` -/

private theorem erLookupValSucc (e : ErCtxEntry) (Γ : List ErCtxEntry) (k : Nat) :
    erLookupVal (e :: Γ) (k + 1) = (erLookupVal Γ k).map (erShift 1 0) := by
  cases e <;> rfl

theorem erShiftListLen (d c : Nat) : ∀ xs : List ErTm, (erShiftList d c xs).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (erShiftListLen d c xs)

theorem erSubstAtListLen (j : Nat) (s : ErTm) :
    ∀ xs : List ErTm, (erSubstAtList j s xs).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (erSubstAtListLen j s xs)

theorem erShiftListAppend (d c : Nat) :
    ∀ xs ys : List ErTm, erShiftList d c (xs ++ ys) = erShiftList d c xs ++ erShiftList d c ys
  | [], _ => rfl
  | _ :: xs, ys => congrArg (List.cons _) (erShiftListAppend d c xs ys)

theorem erSubstAtListAppend (j : Nat) (s : ErTm) :
    ∀ xs ys : List ErTm, erSubstAtList j s (xs ++ ys) = erSubstAtList j s xs ++ erSubstAtList j s ys
  | [], _ => rfl
  | _ :: xs, ys => congrArg (List.cons _) (erSubstAtListAppend j s xs ys)

theorem listTakeErShiftList (d c : Nat) :
    ∀ (n : Nat) (xs : List ErTm), listTake n (erShiftList d c xs) = erShiftList d c (listTake n xs)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: xs => congrArg (List.cons (erShift d c x)) (listTakeErShiftList d c n xs)

theorem listTakeErSubstAtList (j : Nat) (s : ErTm) :
    ∀ (n : Nat) (xs : List ErTm), listTake n (erSubstAtList j s xs) = erSubstAtList j s (listTake n xs)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: xs => congrArg (List.cons (erSubstAt j s x)) (listTakeErSubstAtList j s n xs)

theorem erShiftGetTm (d c : Nat) :
    ∀ (xs : List ErTm) (n : Nat), erShift d c (erGetTmOrSort0 xs n) = erGetTmOrSort0 (erShiftList d c xs) n
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => erShiftGetTm d c xs n

theorem erSubstGetTm (j : Nat) (s : ErTm) :
    ∀ (xs : List ErTm) (n : Nat), erSubstAt j s (erGetTmOrSort0 xs n) = erGetTmOrSort0 (erSubstAtList j s xs) n
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => erSubstGetTm j s xs n

theorem erShiftZero : ∀ (c : Nat) (t : ErTm), erShift 0 c t = t
  | c, .var k => by
    show (match natBle c k with | true => ErTm.var (k + 0) | false => ErTm.var k) = ErTm.var k
    cases natBle c k <;> rfl
  | _, .sort _ => rfl
  | _, .const _ _ => rfl
  | _, .ind _ _ => rfl
  | c, .pi d b => congr2 ErTm.pi (erShiftZero c d) (erShiftZero (c + 1) b)
  | c, .lam b => congrArg ErTm.lam (erShiftZero (c + 1) b)
  | c, .app f a => congr2 ErTm.app (erShiftZero c f) (erShiftZero c a)
  | c, .letBind t v b => congr3 ErTm.letBind (erShiftZero c t) (erShiftZero c v) (erShiftZero (c + 1) b)
  | c, .fix t b => congr2 ErTm.fix (erShiftZero c t) (erShiftZero (c + 1) b)
  | _, .ctor _ _ _ => rfl
  | _, .recTm _ _ => rfl

theorem erShiftListZero : ∀ (c : Nat) (xs : List ErTm), erShiftList 0 c xs = xs
  | _, [] => rfl
  | c, x :: xs => congr2 List.cons (erShiftZero c x) (erShiftListZero c xs)

theorem erShiftAdd (d₁ d₂ : Nat) :
    ∀ (c : Nat) (t : ErTm), erShift d₂ c (erShift d₁ c t) = erShift (d₁ + d₂) c t
  | c, .var k => by
    cases h : natBle c k
    · show erShift d₂ c (match natBle c k with | true => ErTm.var (k + d₁) | false => ErTm.var k) =
        (match natBle c k with | true => ErTm.var (k + (d₁ + d₂)) | false => ErTm.var k)
      rw [h]
      show (match natBle c k with | true => ErTm.var (k + d₂) | false => ErTm.var k) = ErTm.var k
      rw [h]
    · have hle' : c ≤ k + d₁ := Nat.le_trans (natBleTrueLe h) (Nat.le_add_right k d₁)
      show erShift d₂ c (match natBle c k with | true => ErTm.var (k + d₁) | false => ErTm.var k) =
        (match natBle c k with | true => ErTm.var (k + (d₁ + d₂)) | false => ErTm.var k)
      rw [h]
      show (match natBle c (k + d₁) with | true => ErTm.var (k + d₁ + d₂) | false => ErTm.var (k + d₁)) =
        ErTm.var (k + (d₁ + d₂))
      rw [natBleOfLe hle']
      exact congrArg ErTm.var (Nat.add_assoc k d₁ d₂)
  | _, .sort _ => rfl
  | _, .const _ _ => rfl
  | _, .ind _ _ => rfl
  | c, .pi d b => congr2 ErTm.pi (erShiftAdd d₁ d₂ c d) (erShiftAdd d₁ d₂ (c + 1) b)
  | c, .lam b => congrArg ErTm.lam (erShiftAdd d₁ d₂ (c + 1) b)
  | c, .app f a => congr2 ErTm.app (erShiftAdd d₁ d₂ c f) (erShiftAdd d₁ d₂ c a)
  | c, .letBind t v b =>
    congr3 ErTm.letBind (erShiftAdd d₁ d₂ c t) (erShiftAdd d₁ d₂ c v) (erShiftAdd d₁ d₂ (c + 1) b)
  | c, .fix t b => congr2 ErTm.fix (erShiftAdd d₁ d₂ c t) (erShiftAdd d₁ d₂ (c + 1) b)
  | _, .ctor _ _ _ => rfl
  | _, .recTm _ _ => rfl

theorem erShiftShift (d₁ d₂ : Nat) :
    ∀ (c₁ c₂ : Nat), c₁ ≤ c₂ → ∀ (t : ErTm),
      erShift d₂ (c₂ + d₁) (erShift d₁ c₁ t) = erShift d₁ c₁ (erShift d₂ c₂ t)
  | c₁, c₂, hle, .var k => by
    cases h1 : natBle c₁ k
    · have hk_lt_c2 : k < c₂ := Nat.lt_of_lt_of_le (natBleFalseLt h1) hle
      have h2 : natBle c₂ k = false := natBleOfLt hk_lt_c2
      have h3 : natBle (c₂ + d₁) k = false := natBleOfLt (natLtAddRight d₁ hk_lt_c2)
      show erShift d₂ (c₂ + d₁) (match natBle c₁ k with | true => ErTm.var (k + d₁) | false => ErTm.var k) =
        erShift d₁ c₁ (match natBle c₂ k with | true => ErTm.var (k + d₂) | false => ErTm.var k)
      rw [h1, h2]
      show (match natBle (c₂ + d₁) k with | true => ErTm.var (k + d₂) | false => ErTm.var k) =
        (match natBle c₁ k with | true => ErTm.var (k + d₁) | false => ErTm.var k)
      rw [h3, h1]
    · cases h2 : natBle c₂ k
      · have h3 : natBle (c₂ + d₁) (k + d₁) = false :=
          natBleOfLt (Nat.add_lt_add_right (natBleFalseLt h2) d₁)
        show erShift d₂ (c₂ + d₁) (match natBle c₁ k with | true => ErTm.var (k + d₁) | false => ErTm.var k) =
          erShift d₁ c₁ (match natBle c₂ k with | true => ErTm.var (k + d₂) | false => ErTm.var k)
        rw [h1, h2]
        show (match natBle (c₂ + d₁) (k + d₁) with | true => ErTm.var (k + d₁ + d₂) | false => ErTm.var (k + d₁)) =
          (match natBle c₁ k with | true => ErTm.var (k + d₁) | false => ErTm.var k)
        rw [h3, h1]
      · have hc2_le_k : c₂ ≤ k := natBleTrueLe h2
        have h3 : natBle (c₂ + d₁) (k + d₁) = true := natBleOfLe (Nat.add_le_add_right hc2_le_k d₁)
        have h4 : natBle c₁ (k + d₂) = true :=
          natBleOfLe (Nat.le_trans hle (Nat.le_trans hc2_le_k (Nat.le_add_right k d₂)))
        show erShift d₂ (c₂ + d₁) (match natBle c₁ k with | true => ErTm.var (k + d₁) | false => ErTm.var k) =
          erShift d₁ c₁ (match natBle c₂ k with | true => ErTm.var (k + d₂) | false => ErTm.var k)
        rw [h1, h2]
        show (match natBle (c₂ + d₁) (k + d₁) with | true => ErTm.var (k + d₁ + d₂) | false => ErTm.var (k + d₁)) =
          (match natBle c₁ (k + d₂) with | true => ErTm.var (k + d₂ + d₁) | false => ErTm.var (k + d₂))
        rw [h3, h4]
        exact congrArg ErTm.var
          ((Nat.add_assoc k d₁ d₂).trans
            ((congrArg (Nat.add k) (Nat.add_comm d₁ d₂)).trans (Nat.add_assoc k d₂ d₁).symm))
  | _, _, _, .sort _ => rfl
  | _, _, _, .const _ _ => rfl
  | _, _, _, .ind _ _ => rfl
  | c₁, c₂, hle, .pi d b => by
    have ih := erShiftShift d₁ d₂ (c₁ + 1) (c₂ + 1) (Nat.succ_le_succ hle) b
    rw [Nat.succ_add c₂ d₁] at ih
    exact congr2 ErTm.pi (erShiftShift d₁ d₂ c₁ c₂ hle d) ih
  | c₁, c₂, hle, .lam b => by
    have ih := erShiftShift d₁ d₂ (c₁ + 1) (c₂ + 1) (Nat.succ_le_succ hle) b
    rw [Nat.succ_add c₂ d₁] at ih
    exact congrArg ErTm.lam ih
  | c₁, c₂, hle, .app f a =>
    congr2 ErTm.app (erShiftShift d₁ d₂ c₁ c₂ hle f) (erShiftShift d₁ d₂ c₁ c₂ hle a)
  | c₁, c₂, hle, .letBind t v b => by
    have ih := erShiftShift d₁ d₂ (c₁ + 1) (c₂ + 1) (Nat.succ_le_succ hle) b
    rw [Nat.succ_add c₂ d₁] at ih
    exact congr3 ErTm.letBind (erShiftShift d₁ d₂ c₁ c₂ hle t) (erShiftShift d₁ d₂ c₁ c₂ hle v) ih
  | c₁, c₂, hle, .fix t b => by
    have ih := erShiftShift d₁ d₂ (c₁ + 1) (c₂ + 1) (Nat.succ_le_succ hle) b
    rw [Nat.succ_add c₂ d₁] at ih
    exact congr2 ErTm.fix (erShiftShift d₁ d₂ c₁ c₂ hle t) ih
  | _, _, _, .ctor _ _ _ => rfl
  | _, _, _, .recTm _ _ => rfl

theorem erSubstShift (j : Nat) (s : ErTm) :
    ∀ (t : ErTm), erSubstAt j s (erShift 1 j t) = t
  | .var k => by
    cases hb : natBle j k
    · show erSubstAt j s (match natBle j k with | true => ErTm.var (k + 1) | false => ErTm.var k) = ErTm.var k
      rw [hb]
      show (match natCmp k j with | .lt => ErTm.var k | .eq => s | .gt => ErTm.var (k - 1)) = ErTm.var k
      rw [natCmpOfLt (natBleFalseLt hb)]
    · show erSubstAt j s (match natBle j k with | true => ErTm.var (k + 1) | false => ErTm.var k) = ErTm.var k
      rw [hb]
      show (match natCmp (k + 1) j with | .lt => ErTm.var (k + 1) | .eq => s | .gt => ErTm.var ((k + 1) - 1)) = ErTm.var k
      rw [natCmpOfGt (Nat.lt_succ_of_le (natBleTrueLe hb))]; rfl
  | .sort _ => rfl
  | .const _ _ => rfl
  | .ind _ _ => rfl
  | .pi d b => congr2 ErTm.pi (erSubstShift j s d) (erSubstShift (j + 1) (erShift 1 0 s) b)
  | .lam b => congrArg ErTm.lam (erSubstShift (j + 1) (erShift 1 0 s) b)
  | .app f a => congr2 ErTm.app (erSubstShift j s f) (erSubstShift j s a)
  | .letBind t v b =>
    congr3 ErTm.letBind (erSubstShift j s t) (erSubstShift j s v) (erSubstShift (j + 1) (erShift 1 0 s) b)
  | .fix t b => congr2 ErTm.fix (erSubstShift j s t) (erSubstShift (j + 1) (erShift 1 0 s) b)
  | .ctor _ _ _ => rfl
  | .recTm _ _ => rfl

theorem erShiftSubstLe (d c j : Nat) (hle : c ≤ j) (s : ErTm) :
    ∀ (t : ErTm), erShift d c (erSubstAt j s t) = erSubstAt (j + d) (erShift d c s) (erShift d c t)
  | .var k => by
    cases hc : natCmp k j
    · have hk_lt_j : k < j := natCmpLtSpec hc
      cases hb : natBle c k
      · show erShift d c (match natCmp k j with | .lt => ErTm.var k | .eq => s | .gt => ErTm.var (k - 1)) =
          erSubstAt (j + d) (erShift d c s) (match natBle c k with | true => ErTm.var (k + d) | false => ErTm.var k)
        rw [hc, hb]
        show (match natBle c k with | true => ErTm.var (k + d) | false => ErTm.var k) =
          (match natCmp k (j + d) with | .lt => ErTm.var k | .eq => erShift d c s | .gt => ErTm.var (k - 1))
        rw [hb, natCmpOfLt (natLtAddRight d hk_lt_j)]
      · show erShift d c (match natCmp k j with | .lt => ErTm.var k | .eq => s | .gt => ErTm.var (k - 1)) =
          erSubstAt (j + d) (erShift d c s) (match natBle c k with | true => ErTm.var (k + d) | false => ErTm.var k)
        rw [hc, hb]
        show (match natBle c k with | true => ErTm.var (k + d) | false => ErTm.var k) =
          (match natCmp (k + d) (j + d) with | .lt => ErTm.var (k + d) | .eq => erShift d c s | .gt => ErTm.var (k + d - 1))
        rw [hb, natCmpOfLt (Nat.add_lt_add_right hk_lt_j d)]
    · have hk_eq : k = j := natCmpEqSpec hc
      rw [hk_eq]
      show erShift d c (match natCmp j j with | .lt => ErTm.var j | .eq => s | .gt => ErTm.var (j - 1)) =
        erSubstAt (j + d) (erShift d c s) (match natBle c j with | true => ErTm.var (j + d) | false => ErTm.var j)
      rw [natCmpOfEq rfl, natBleOfLe hle]
      show erShift d c s =
        (match natCmp (j + d) (j + d) with | .lt => ErTm.var (j + d) | .eq => erShift d c s | .gt => ErTm.var (j + d - 1))
      rw [natCmpOfEq rfl]
    · have hj_lt_k : j < k := natCmpGtSpec hc
      have hc_le_k1 : c ≤ k - 1 := Nat.le_trans hle (natLePredOfLt hj_lt_k)
      have hc_le_k : c ≤ k := Nat.le_of_lt (Nat.lt_of_le_of_lt hle hj_lt_k)
      show erShift d c (match natCmp k j with | .lt => ErTm.var k | .eq => s | .gt => ErTm.var (k - 1)) =
        erSubstAt (j + d) (erShift d c s) (match natBle c k with | true => ErTm.var (k + d) | false => ErTm.var k)
      rw [hc, natBleOfLe hc_le_k]
      show (match natBle c (k - 1) with | true => ErTm.var (k - 1 + d) | false => ErTm.var (k - 1)) =
        (match natCmp (k + d) (j + d) with | .lt => ErTm.var (k + d) | .eq => erShift d c s | .gt => ErTm.var (k + d - 1))
      rw [natBleOfLe hc_le_k1, natCmpOfGt (Nat.add_lt_add_right hj_lt_k d)]
      exact congrArg ErTm.var (natPredAdd (Nat.lt_of_le_of_lt (Nat.zero_le j) hj_lt_k))
  | .sort _ => rfl
  | .const _ _ => rfl
  | .ind _ _ => rfl
  | .pi dom cod => by
    have ih := erShiftSubstLe d (c + 1) (j + 1) (Nat.succ_le_succ hle) (erShift 1 0 s) cod
    rw [Nat.succ_add j d, erShiftShift 1 d 0 c (Nat.zero_le c) s] at ih
    exact congr2 ErTm.pi (erShiftSubstLe d c j hle s dom) ih
  | .lam body => by
    have ih := erShiftSubstLe d (c + 1) (j + 1) (Nat.succ_le_succ hle) (erShift 1 0 s) body
    rw [Nat.succ_add j d, erShiftShift 1 d 0 c (Nat.zero_le c) s] at ih
    exact congrArg ErTm.lam ih
  | .app f a => congr2 ErTm.app (erShiftSubstLe d c j hle s f) (erShiftSubstLe d c j hle s a)
  | .letBind ty v b => by
    have ih := erShiftSubstLe d (c + 1) (j + 1) (Nat.succ_le_succ hle) (erShift 1 0 s) b
    rw [Nat.succ_add j d, erShiftShift 1 d 0 c (Nat.zero_le c) s] at ih
    exact congr3 ErTm.letBind (erShiftSubstLe d c j hle s ty) (erShiftSubstLe d c j hle s v) ih
  | .fix ty b => by
    have ih := erShiftSubstLe d (c + 1) (j + 1) (Nat.succ_le_succ hle) (erShift 1 0 s) b
    rw [Nat.succ_add j d, erShiftShift 1 d 0 c (Nat.zero_le c) s] at ih
    exact congr2 ErTm.fix (erShiftSubstLe d c j hle s ty) ih
  | .ctor _ _ _ => rfl
  | .recTm _ _ => rfl

theorem erShiftSubstGe (d c j : Nat) (hle : j ≤ c) (s : ErTm) :
    ∀ (t : ErTm), erShift d c (erSubstAt j s t) = erSubstAt j (erShift d c s) (erShift d (c + 1) t)
  | .var k => by
    cases hc : natCmp k j
    · have hk_lt_c : k < c := Nat.lt_of_lt_of_le (natCmpLtSpec hc) hle
      show erShift d c (match natCmp k j with | .lt => ErTm.var k | .eq => s | .gt => ErTm.var (k - 1)) =
        erSubstAt j (erShift d c s) (match natBle (c + 1) k with | true => ErTm.var (k + d) | false => ErTm.var k)
      rw [hc, natBleOfLt (Nat.lt_succ_of_lt hk_lt_c)]
      show (match natBle c k with | true => ErTm.var (k + d) | false => ErTm.var k) =
        (match natCmp k j with | .lt => ErTm.var k | .eq => erShift d c s | .gt => ErTm.var (k - 1))
      rw [natBleOfLt hk_lt_c, hc]
    · rw [natCmpEqSpec hc]
      show erShift d c (match natCmp j j with | .lt => ErTm.var j | .eq => s | .gt => ErTm.var (j - 1)) =
        erSubstAt j (erShift d c s) (match natBle (c + 1) j with | true => ErTm.var (j + d) | false => ErTm.var j)
      rw [natCmpOfEq rfl, natBleOfLt (Nat.lt_succ_of_le hle)]
      show erShift d c s =
        (match natCmp j j with | .lt => ErTm.var j | .eq => erShift d c s | .gt => ErTm.var (j - 1))
      rw [natCmpOfEq rfl]
    · have hj_lt_k : j < k := natCmpGtSpec hc
      have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le j) hj_lt_k
      cases hb : natBle c (k - 1)
      · have hk_lt_c1 : k < c + 1 := by
          have h1 : k - 1 + 1 < c + 1 := Nat.succ_lt_succ (natBleFalseLt hb)
          rw [natPredAddOne hk_pos] at h1; exact h1
        show erShift d c (match natCmp k j with | .lt => ErTm.var k | .eq => s | .gt => ErTm.var (k - 1)) =
          erSubstAt j (erShift d c s) (match natBle (c + 1) k with | true => ErTm.var (k + d) | false => ErTm.var k)
        rw [hc, natBleOfLt hk_lt_c1]
        show (match natBle c (k - 1) with | true => ErTm.var (k - 1 + d) | false => ErTm.var (k - 1)) =
          (match natCmp k j with | .lt => ErTm.var k | .eq => erShift d c s | .gt => ErTm.var (k - 1))
        rw [hb, hc]
      · have hc1_le_k : c + 1 ≤ k := by
          have h1 : c + 1 ≤ k - 1 + 1 := Nat.succ_le_succ (natBleTrueLe hb)
          rw [natPredAddOne hk_pos] at h1; exact h1
        show erShift d c (match natCmp k j with | .lt => ErTm.var k | .eq => s | .gt => ErTm.var (k - 1)) =
          erSubstAt j (erShift d c s) (match natBle (c + 1) k with | true => ErTm.var (k + d) | false => ErTm.var k)
        rw [hc, natBleOfLe hc1_le_k]
        show (match natBle c (k - 1) with | true => ErTm.var (k - 1 + d) | false => ErTm.var (k - 1)) =
          (match natCmp (k + d) j with | .lt => ErTm.var (k + d) | .eq => erShift d c s | .gt => ErTm.var (k + d - 1))
        rw [hb, natCmpOfGt (natLtAddRight d hj_lt_k)]
        exact congrArg ErTm.var (natPredAdd hk_pos)
  | .sort _ => rfl
  | .const _ _ => rfl
  | .ind _ _ => rfl
  | .pi dom cod => by
    have ih := erShiftSubstGe d (c + 1) (j + 1) (Nat.succ_le_succ hle) (erShift 1 0 s) cod
    rw [erShiftShift 1 d 0 c (Nat.zero_le c) s] at ih
    exact congr2 ErTm.pi (erShiftSubstGe d c j hle s dom) ih
  | .lam body => by
    have ih := erShiftSubstGe d (c + 1) (j + 1) (Nat.succ_le_succ hle) (erShift 1 0 s) body
    rw [erShiftShift 1 d 0 c (Nat.zero_le c) s] at ih
    exact congrArg ErTm.lam ih
  | .app f a => congr2 ErTm.app (erShiftSubstGe d c j hle s f) (erShiftSubstGe d c j hle s a)
  | .letBind ty v b => by
    have ih := erShiftSubstGe d (c + 1) (j + 1) (Nat.succ_le_succ hle) (erShift 1 0 s) b
    rw [erShiftShift 1 d 0 c (Nat.zero_le c) s] at ih
    exact congr3 ErTm.letBind (erShiftSubstGe d c j hle s ty) (erShiftSubstGe d c j hle s v) ih
  | .fix ty b => by
    have ih := erShiftSubstGe d (c + 1) (j + 1) (Nat.succ_le_succ hle) (erShift 1 0 s) b
    rw [erShiftShift 1 d 0 c (Nat.zero_le c) s] at ih
    exact congr2 ErTm.fix (erShiftSubstGe d c j hle s ty) ih
  | .ctor _ _ _ => rfl
  | .recTm _ _ => rfl

theorem erSubstComp (j i : Nat) (hle : j ≤ i) (s u : ErTm) :
    ∀ (t : ErTm),
      erSubstAt i s (erSubstAt j u t) =
      erSubstAt j (erSubstAt i s u) (erSubstAt (i + 1) (erShift 1 j s) t)
  | .var k => by
    cases hcmp : natCmp k j
    · have hk_lt_i : k < i := Nat.lt_of_lt_of_le (natCmpLtSpec hcmp) hle
      show erSubstAt i s (match natCmp k j with | .lt => ErTm.var k | .eq => u | .gt => ErTm.var (k - 1)) =
        erSubstAt j (erSubstAt i s u) (match natCmp k (i + 1) with | .lt => ErTm.var k | .eq => erShift 1 j s | .gt => ErTm.var (k - 1))
      rw [hcmp, natCmpOfLt (Nat.lt_succ_of_lt hk_lt_i)]
      show (match natCmp k i with | .lt => ErTm.var k | .eq => s | .gt => ErTm.var (k - 1)) =
        (match natCmp k j with | .lt => ErTm.var k | .eq => erSubstAt i s u | .gt => ErTm.var (k - 1))
      rw [natCmpOfLt hk_lt_i, hcmp]
    · rw [natCmpEqSpec hcmp]
      show erSubstAt i s (match natCmp j j with | .lt => ErTm.var j | .eq => u | .gt => ErTm.var (j - 1)) =
        erSubstAt j (erSubstAt i s u) (match natCmp j (i + 1) with | .lt => ErTm.var j | .eq => erShift 1 j s | .gt => ErTm.var (j - 1))
      rw [natCmpOfEq rfl, natCmpOfLt (Nat.lt_succ_of_le hle)]
      show erSubstAt i s u =
        (match natCmp j j with | .lt => ErTm.var j | .eq => erSubstAt i s u | .gt => ErTm.var (j - 1))
      rw [natCmpOfEq rfl]
    · have hj_lt_k : j < k := natCmpGtSpec hcmp
      cases hc2 : natCmp k (i + 1)
      · have hk1_lt_i : k - 1 < i :=
          natPredLt (natCmpLtSpec hc2) (Nat.lt_of_le_of_lt (Nat.zero_le j) hj_lt_k)
        show erSubstAt i s (match natCmp k j with | .lt => ErTm.var k | .eq => u | .gt => ErTm.var (k - 1)) =
          erSubstAt j (erSubstAt i s u) (match natCmp k (i + 1) with | .lt => ErTm.var k | .eq => erShift 1 j s | .gt => ErTm.var (k - 1))
        rw [hcmp, hc2]
        show (match natCmp (k - 1) i with | .lt => ErTm.var (k - 1) | .eq => s | .gt => ErTm.var (k - 1 - 1)) =
          (match natCmp k j with | .lt => ErTm.var k | .eq => erSubstAt i s u | .gt => ErTm.var (k - 1))
        rw [natCmpOfLt hk1_lt_i, hcmp]
      · rw [natCmpEqSpec hc2]
        show erSubstAt i s (match natCmp (i + 1) j with | .lt => ErTm.var (i + 1) | .eq => u | .gt => ErTm.var (i + 1 - 1)) =
          erSubstAt j (erSubstAt i s u) (match natCmp (i + 1) (i + 1) with | .lt => ErTm.var (i + 1) | .eq => erShift 1 j s | .gt => ErTm.var (i + 1 - 1))
        rw [natCmpOfGt (Nat.lt_succ_of_le hle), natCmpOfEq rfl]
        show (match natCmp i i with | .lt => ErTm.var i | .eq => s | .gt => ErTm.var (i - 1)) =
          erSubstAt j (erSubstAt i s u) (erShift 1 j s)
        rw [natCmpOfEq rfl]
        exact (erSubstShift j (erSubstAt i s u) s).symm
      · have hi_lt_k1 : i < k - 1 := natPredGt (natCmpGtSpec hc2)
        have hj_lt_k1 : j < k - 1 := Nat.lt_of_le_of_lt hle hi_lt_k1
        show erSubstAt i s (match natCmp k j with | .lt => ErTm.var k | .eq => u | .gt => ErTm.var (k - 1)) =
          erSubstAt j (erSubstAt i s u) (match natCmp k (i + 1) with | .lt => ErTm.var k | .eq => erShift 1 j s | .gt => ErTm.var (k - 1))
        rw [hcmp, hc2]
        show (match natCmp (k - 1) i with | .lt => ErTm.var (k - 1) | .eq => s | .gt => ErTm.var (k - 1 - 1)) =
          (match natCmp (k - 1) j with | .lt => ErTm.var (k - 1) | .eq => erSubstAt i s u | .gt => ErTm.var (k - 1 - 1))
        rw [natCmpOfGt hi_lt_k1, natCmpOfGt hj_lt_k1]
  | .sort _ => rfl
  | .const _ _ => rfl
  | .ind _ _ => rfl
  | .pi d b => by
    have hs := erShiftSubstLe 1 0 i (Nat.zero_le i) s u
    have hc := erShiftShift 1 1 0 j (Nat.zero_le j) s
    have ih := erSubstComp (j + 1) (i + 1) (Nat.succ_le_succ hle) (erShift 1 0 s) (erShift 1 0 u) b
    rw [← hs, hc] at ih
    exact congr2 ErTm.pi (erSubstComp j i hle s u d) ih
  | .lam b => by
    have hs := erShiftSubstLe 1 0 i (Nat.zero_le i) s u
    have hc := erShiftShift 1 1 0 j (Nat.zero_le j) s
    have ih := erSubstComp (j + 1) (i + 1) (Nat.succ_le_succ hle) (erShift 1 0 s) (erShift 1 0 u) b
    rw [← hs, hc] at ih
    exact congrArg ErTm.lam ih
  | .app f a => congr2 ErTm.app (erSubstComp j i hle s u f) (erSubstComp j i hle s u a)
  | .letBind t v b => by
    have hs := erShiftSubstLe 1 0 i (Nat.zero_le i) s u
    have hc := erShiftShift 1 1 0 j (Nat.zero_le j) s
    have ih := erSubstComp (j + 1) (i + 1) (Nat.succ_le_succ hle) (erShift 1 0 s) (erShift 1 0 u) b
    rw [← hs, hc] at ih
    exact congr3 ErTm.letBind (erSubstComp j i hle s u t) (erSubstComp j i hle s u v) ih
  | .fix t b => by
    have hs := erShiftSubstLe 1 0 i (Nat.zero_le i) s u
    have hc := erShiftShift 1 1 0 j (Nat.zero_le j) s
    have ih := erSubstComp (j + 1) (i + 1) (Nat.succ_le_succ hle) (erShift 1 0 s) (erShift 1 0 u) b
    rw [← hs, hc] at ih
    exact congr2 ErTm.fix (erSubstComp j i hle s u t) ih
  | .ctor _ _ _ => rfl
  | .recTm _ _ => rfl

theorem erSubstTopShift11 (t : ErTm) : erSubstTop (.var 0) (erShift 1 1 t) = t := by
  have aux : ∀ (c : Nat) (u : ErTm), erSubstAt c (.var c) (erShift 1 (c + 1) u) = u := by
    intro c u
    induction u generalizing c with
    | var k =>
      cases hb : natBle (c + 1) k
      · have hk_le : k ≤ c := Nat.le_of_lt_succ (natBleFalseLt hb)
        show erSubstAt c (.var c)
          (match natBle (c + 1) k with | true => ErTm.var (k + 1) | false => ErTm.var k) = .var k
        rw [hb]
        cases hc : natCmp k c
        · show (match natCmp k c with | .lt => ErTm.var k | .eq => ErTm.var c | .gt => ErTm.var (k - 1)) = .var k
          rw [hc]
        · have heq := natCmpEqSpec hc
          show (match natCmp k c with | .lt => ErTm.var k | .eq => ErTm.var c | .gt => ErTm.var (k - 1)) = .var k
          rw [hc, heq]
        · exact absurd (natCmpGtSpec hc) (Nat.not_lt_of_ge hk_le)
      · have hlt : c < k + 1 := Nat.lt_trans (Nat.lt_succ_self c) (Nat.lt_succ_of_le (natBleTrueLe hb))
        show erSubstAt c (.var c)
          (match natBle (c + 1) k with | true => ErTm.var (k + 1) | false => ErTm.var k) = .var k
        rw [hb]
        show (match natCmp (k + 1) c with | .lt => ErTm.var (k + 1) | .eq => ErTm.var c | .gt => ErTm.var ((k + 1) - 1)) = .var k
        rw [natCmpOfGt hlt]; rfl
    | sort _ => rfl
    | const _ _ => rfl
    | ind _ _ => rfl
    | pi d b ihd ihb => exact congr2 ErTm.pi (ihd c) (ihb (c + 1))
    | lam b ihb => exact congrArg ErTm.lam (ihb (c + 1))
    | app f a ihf iha => exact congr2 ErTm.app (ihf c) (iha c)
    | letBind ty v b iht ihv ihb => exact congr3 ErTm.letBind (iht c) (ihv c) (ihb (c + 1))
    | fix ty b iht ihb => exact congr2 ErTm.fix (iht c) (ihb (c + 1))
    | ctor _ _ _ => rfl
    | recTm _ _ => rfl
  exact aux 0 t

theorem erFreeAtShift : ∀ (c : Nat) (e : ErTm), erFreeAt c (erShift 1 c e) = false
  | c, .var k => by
    cases hb : natBle c k
    · have hklt := natBleFalseLt hb
      show erFreeAt c (match natBle c k with | true => ErTm.var (k + 1) | false => ErTm.var k) = false
      rw [hb]
      cases he : natEqBool k c with
      | false => exact he
      | true => exact absurd (natEqBoolTrue he ▸ hklt) (Nat.lt_irrefl c)
    · have hle := natBleTrueLe hb
      show erFreeAt c (match natBle c k with | true => ErTm.var (k + 1) | false => ErTm.var k) = false
      rw [hb]
      cases he : natEqBool (k + 1) c with
      | false => exact he
      | true =>
        have hlt : c < k + 1 := Nat.lt_succ_of_le hle
        rw [natEqBoolTrue he] at hlt
        exact absurd hlt (Nat.lt_irrefl c)
  | _, .sort _ => rfl
  | _, .const _ _ => rfl
  | _, .ind _ _ => rfl
  | c, .pi d b => boolOrFalseIntro (erFreeAtShift c d) (erFreeAtShift (c + 1) b)
  | c, .lam b => erFreeAtShift (c + 1) b
  | c, .app f a => boolOrFalseIntro (erFreeAtShift c f) (erFreeAtShift c a)
  | c, .letBind t v b =>
    boolOrFalseIntro (boolOrFalseIntro (erFreeAtShift c t) (erFreeAtShift c v)) (erFreeAtShift (c + 1) b)
  | c, .fix t b => boolOrFalseIntro (erFreeAtShift c t) (erFreeAtShift (c + 1) b)
  | _, .ctor _ _ _ => rfl
  | _, .recTm _ _ => rfl

theorem erUnshiftShift : ∀ (c : Nat) (e : ErTm), erUnshift c (erShift 1 c e) = e
  | c, .var k => by
    cases hb : natBle c k
    · show erUnshift c (match natBle c k with | true => ErTm.var (k + 1) | false => ErTm.var k) = .var k
      rw [hb]
      show (match natBlt c k with | true => ErTm.var (k - 1) | false => ErTm.var k) = .var k
      have hlt : k < c := natBleFalseLt hb
      cases hblt : natBlt c k with
      | false => rfl
      | true => exact absurd (Nat.lt_trans hlt (natBltTrueLt hblt)) (Nat.lt_irrefl k)
    · show erUnshift c (match natBle c k with | true => ErTm.var (k + 1) | false => ErTm.var k) = .var k
      rw [hb]
      show (match natBlt c (k + 1) with | true => ErTm.var (k + 1 - 1) | false => ErTm.var (k + 1)) = .var k
      rw [natBltOfLt (Nat.lt_succ_of_le (natBleTrueLe hb))]; rfl
  | _, .sort _ => rfl
  | _, .const _ _ => rfl
  | _, .ind _ _ => rfl
  | c, .pi d b => congr2 ErTm.pi (erUnshiftShift c d) (erUnshiftShift (c + 1) b)
  | c, .lam b => congrArg ErTm.lam (erUnshiftShift (c + 1) b)
  | c, .app f a => congr2 ErTm.app (erUnshiftShift c f) (erUnshiftShift c a)
  | c, .letBind t v b =>
    congr3 ErTm.letBind (erUnshiftShift c t) (erUnshiftShift c v) (erUnshiftShift (c + 1) b)
  | c, .fix t b => congr2 ErTm.fix (erUnshiftShift c t) (erUnshiftShift (c + 1) b)
  | _, .ctor _ _ _ => rfl
  | _, .recTm _ _ => rfl

theorem erShiftUnshiftOfFreeFalse :
    ∀ (c : Nat) (t : ErTm), erFreeAt c t = false → erShift 1 c (erUnshift c t) = t
  | c, .var k, h => by
    cases hblt : natBlt c k
    · have hk_le : k ≤ c := Nat.le_of_lt_succ (natBleFalseLt hblt)
      have hk_ne : k ≠ c := fun heq => by
        rw [heq] at h
        exact Bool.noConfusion ((natEqBoolRefl c).symm.trans h)
      have hk_lt : k < c := Nat.lt_of_le_of_ne hk_le hk_ne
      show erShift 1 c (match natBlt c k with | true => ErTm.var (k - 1) | false => ErTm.var k) = .var k
      rw [hblt]
      show (match natBle c k with | true => ErTm.var (k + 1) | false => ErTm.var k) = .var k
      rw [natBleOfLt hk_lt]
    · have hc_lt : c < k := natBltTrueLt hblt
      have hc_le : c ≤ k - 1 := natLePredOfLt hc_lt
      have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le c) hc_lt
      show erShift 1 c (match natBlt c k with | true => ErTm.var (k - 1) | false => ErTm.var k) = .var k
      rw [hblt]
      show (match natBle c (k - 1) with | true => ErTm.var (k - 1 + 1) | false => ErTm.var (k - 1)) = .var k
      rw [natBleOfLe hc_le, natPredAddOne hk_pos]
  | _, .sort _, _ => rfl
  | _, .const _ _, _ => rfl
  | _, .ind _ _, _ => rfl
  | c, .pi d b, h =>
    have ⟨hd, hb⟩ := boolOrFalse h
    congr2 ErTm.pi (erShiftUnshiftOfFreeFalse c d hd) (erShiftUnshiftOfFreeFalse (c + 1) b hb)
  | c, .lam b, h => congrArg ErTm.lam (erShiftUnshiftOfFreeFalse (c + 1) b h)
  | c, .app f a, h =>
    have ⟨hf, ha⟩ := boolOrFalse h
    congr2 ErTm.app (erShiftUnshiftOfFreeFalse c f hf) (erShiftUnshiftOfFreeFalse c a ha)
  | c, .letBind t v b, h =>
    have ⟨h1, hb⟩ := boolOrFalse h
    have ⟨ht, hv⟩ := boolOrFalse h1
    congr3 ErTm.letBind (erShiftUnshiftOfFreeFalse c t ht) (erShiftUnshiftOfFreeFalse c v hv)
      (erShiftUnshiftOfFreeFalse (c + 1) b hb)
  | c, .fix t b, h =>
    have ⟨ht, hb⟩ := boolOrFalse h
    congr2 ErTm.fix (erShiftUnshiftOfFreeFalse c t ht) (erShiftUnshiftOfFreeFalse (c + 1) b hb)
  | _, .ctor _ _ _, _ => rfl
  | _, .recTm _ _, _ => rfl

theorem erIsClosedAtMono :
    ∀ {b₁ b₂ : Nat}, b₁ ≤ b₂ → ∀ t : ErTm, erIsClosedAt b₁ t = true → erIsClosedAt b₂ t = true
  | _, _, hle, .var _, h => natBltOfLt (Nat.lt_of_lt_of_le (natBltTrueLt h) hle)
  | _, _, _, .sort _, _ => rfl
  | _, _, _, .const _ _, _ => rfl
  | _, _, _, .ind _ _, _ => rfl
  | _, _, hle, .pi d c, h =>
    have ⟨hd, hc⟩ := boolAndTrue h
    boolAndIntro (erIsClosedAtMono hle d hd) (erIsClosedAtMono (Nat.succ_le_succ hle) c hc)
  | _, _, hle, .lam b, h => erIsClosedAtMono (Nat.succ_le_succ hle) b h
  | _, _, hle, .app f a, h =>
    have ⟨hf, ha⟩ := boolAndTrue h
    boolAndIntro (erIsClosedAtMono hle f hf) (erIsClosedAtMono hle a ha)
  | _, _, hle, .letBind t v b, h =>
    have ⟨h1, hb⟩ := boolAndTrue h
    have ⟨ht, hv⟩ := boolAndTrue h1
    boolAndIntro (boolAndIntro (erIsClosedAtMono hle t ht) (erIsClosedAtMono hle v hv))
      (erIsClosedAtMono (Nat.succ_le_succ hle) b hb)
  | _, _, hle, .fix t b, h =>
    have ⟨ht, hb⟩ := boolAndTrue h
    boolAndIntro (erIsClosedAtMono hle t ht) (erIsClosedAtMono (Nat.succ_le_succ hle) b hb)
  | _, _, _, .ctor _ _ _, _ => rfl
  | _, _, _, .recTm _ _, _ => rfl

theorem erShiftClosedEq (d : Nat) :
    ∀ (bound : Nat) (t : ErTm), erIsClosedAt bound t = true → erShift d bound t = t
  | bound, .var k, h => by
    show (match natBle bound k with | true => ErTm.var (k + d) | false => ErTm.var k) = ErTm.var k
    rw [natBleOfLt (natBltTrueLt h)]
  | _, .sort _, _ => rfl
  | _, .const _ _, _ => rfl
  | _, .ind _ _, _ => rfl
  | bound, .pi d' c, h =>
    have ⟨hd, hc⟩ := boolAndTrue h
    congr2 ErTm.pi (erShiftClosedEq d bound d' hd) (erShiftClosedEq d (bound + 1) c hc)
  | bound, .lam b, h => congrArg ErTm.lam (erShiftClosedEq d (bound + 1) b h)
  | bound, .app f a, h =>
    have ⟨hf, ha⟩ := boolAndTrue h
    congr2 ErTm.app (erShiftClosedEq d bound f hf) (erShiftClosedEq d bound a ha)
  | bound, .letBind t v b, h =>
    have ⟨h1, hb⟩ := boolAndTrue h
    have ⟨ht, hv⟩ := boolAndTrue h1
    congr3 ErTm.letBind (erShiftClosedEq d bound t ht) (erShiftClosedEq d bound v hv)
      (erShiftClosedEq d (bound + 1) b hb)
  | bound, .fix t b, h =>
    have ⟨ht, hb⟩ := boolAndTrue h
    congr2 ErTm.fix (erShiftClosedEq d bound t ht) (erShiftClosedEq d (bound + 1) b hb)
  | _, .ctor _ _ _, _ => rfl
  | _, .recTm _ _, _ => rfl

theorem erSubstClosedEq (s : ErTm) :
    ∀ (bound : Nat) (t : ErTm), erIsClosedAt bound t = true → erSubstAt bound s t = t
  | bound, .var k, h => by
    show (match natCmp k bound with | .lt => ErTm.var k | .eq => s | .gt => ErTm.var (k - 1)) = ErTm.var k
    rw [natCmpOfLt (natBltTrueLt h)]
  | _, .sort _, _ => rfl
  | _, .const _ _, _ => rfl
  | _, .ind _ _, _ => rfl
  | bound, .pi d c, h =>
    have ⟨hd, hc⟩ := boolAndTrue h
    congr2 ErTm.pi (erSubstClosedEq s bound d hd) (erSubstClosedEq (erShift 1 0 s) (bound + 1) c hc)
  | bound, .lam b, h => congrArg ErTm.lam (erSubstClosedEq (erShift 1 0 s) (bound + 1) b h)
  | bound, .app f a, h =>
    have ⟨hf, ha⟩ := boolAndTrue h
    congr2 ErTm.app (erSubstClosedEq s bound f hf) (erSubstClosedEq s bound a ha)
  | bound, .letBind t v b, h =>
    have ⟨h1, hb⟩ := boolAndTrue h
    have ⟨ht, hv⟩ := boolAndTrue h1
    congr3 ErTm.letBind (erSubstClosedEq s bound t ht) (erSubstClosedEq s bound v hv)
      (erSubstClosedEq (erShift 1 0 s) (bound + 1) b hb)
  | bound, .fix t b, h =>
    have ⟨ht, hb⟩ := boolAndTrue h
    congr2 ErTm.fix (erSubstClosedEq s bound t ht) (erSubstClosedEq (erShift 1 0 s) (bound + 1) b hb)
  | _, .ctor _ _ _, _ => rfl
  | _, .recTm _ _, _ => rfl

theorem eraseIsClosedAt :
    ∀ (bound : Nat) (t : DTm), isClosedAt bound t = true → erIsClosedAt bound (erase t) = true
  | _, .var _, h => h
  | _, .sort _, _ => rfl
  | _, .const _ _, _ => rfl
  | _, .ind _ _, _ => rfl
  | bound, .pi d c, h =>
    have ⟨hd, hc⟩ := boolAndTrue h
    boolAndIntro (eraseIsClosedAt bound d hd) (eraseIsClosedAt (bound + 1) c hc)
  | bound, .lam _ b, h => eraseIsClosedAt (bound + 1) b (boolAndTrue h).2
  | bound, .app f a, h =>
    have ⟨hf, ha⟩ := boolAndTrue h
    boolAndIntro (eraseIsClosedAt bound f hf) (eraseIsClosedAt bound a ha)
  | bound, .letBind t v b, h =>
    have ⟨h1, hb⟩ := boolAndTrue h
    have ⟨ht, hv⟩ := boolAndTrue h1
    boolAndIntro (boolAndIntro (eraseIsClosedAt bound t ht) (eraseIsClosedAt bound v hv))
      (eraseIsClosedAt (bound + 1) b hb)
  | bound, .fix t b, h =>
    have ⟨ht, hb⟩ := boolAndTrue h
    boolAndIntro (eraseIsClosedAt bound t ht) (eraseIsClosedAt (bound + 1) b hb)
  | _, .ctor _ _ _, _ => rfl
  | _, .recTm _ _, _ => rfl

theorem eraseShift (d : Nat) :
    ∀ (c : Nat) (t : DTm), erase (shift d c t) = erShift d c (erase t)
  | c, .var k => by
    show erase (match natBle c k with | true => DTm.var (k + d) | false => DTm.var k) =
      (match natBle c k with | true => ErTm.var (k + d) | false => ErTm.var k)
    cases natBle c k <;> rfl
  | _, .sort _ => rfl
  | _, .const _ _ => rfl
  | _, .ind _ _ => rfl
  | c, .pi dom cod => congr2 ErTm.pi (eraseShift d c dom) (eraseShift d (c + 1) cod)
  | c, .lam _ body => congrArg ErTm.lam (eraseShift d (c + 1) body)
  | c, .app f a => congr2 ErTm.app (eraseShift d c f) (eraseShift d c a)
  | c, .letBind t v b =>
    congr3 ErTm.letBind (eraseShift d c t) (eraseShift d c v) (eraseShift d (c + 1) b)
  | c, .fix t b => congr2 ErTm.fix (eraseShift d c t) (eraseShift d (c + 1) b)
  | _, .ctor _ _ _ => rfl
  | _, .recTm _ _ => rfl

theorem eraseSubstAt (s : DTm) :
    ∀ (j : Nat) (t : DTm), erase (substAt j s t) = erSubstAt j (erase s) (erase t)
  | j, .var k => by
    show erase (match natCmp k j with | .lt => DTm.var k | .eq => s | .gt => DTm.var (k - 1)) =
      (match natCmp k j with | .lt => ErTm.var k | .eq => erase s | .gt => ErTm.var (k - 1))
    cases natCmp k j <;> rfl
  | _, .sort _ => rfl
  | _, .const _ _ => rfl
  | _, .ind _ _ => rfl
  | j, .pi d c => by
    have ih := eraseSubstAt (shift 1 0 s) (j + 1) c
    rw [eraseShift 1 0 s] at ih
    exact congr2 ErTm.pi (eraseSubstAt s j d) ih
  | j, .lam _ b => by
    have ih := eraseSubstAt (shift 1 0 s) (j + 1) b
    rw [eraseShift 1 0 s] at ih
    exact congrArg ErTm.lam ih
  | j, .app f a => congr2 ErTm.app (eraseSubstAt s j f) (eraseSubstAt s j a)
  | j, .letBind t v b => by
    have ih := eraseSubstAt (shift 1 0 s) (j + 1) b
    rw [eraseShift 1 0 s] at ih
    exact congr3 ErTm.letBind (eraseSubstAt s j t) (eraseSubstAt s j v) ih
  | j, .fix t b => by
    have ih := eraseSubstAt (shift 1 0 s) (j + 1) b
    rw [eraseShift 1 0 s] at ih
    exact congr2 ErTm.fix (eraseSubstAt s j t) ih
  | _, .ctor _ _ _ => rfl
  | _, .recTm _ _ => rfl

theorem eraseInstUniv (sub : Nat → XingLevel) :
    ∀ t : DTm, erase (instUnivTm sub t) = erInstUniv sub (erase t)
  | .var _ => rfl
  | .sort _ => rfl
  | .const _ _ => rfl
  | .ind _ _ => rfl
  | .pi d c => congr2 ErTm.pi (eraseInstUniv sub d) (eraseInstUniv sub c)
  | .lam _ b => congrArg ErTm.lam (eraseInstUniv sub b)
  | .app f a => congr2 ErTm.app (eraseInstUniv sub f) (eraseInstUniv sub a)
  | .letBind t v b =>
    congr3 ErTm.letBind (eraseInstUniv sub t) (eraseInstUniv sub v) (eraseInstUniv sub b)
  | .fix t b => congr2 ErTm.fix (eraseInstUniv sub t) (eraseInstUniv sub b)
  | .ctor _ _ _ => rfl
  | .recTm _ _ => rfl

theorem eraseListLen : ∀ xs : List DTm, (eraseList xs).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (eraseListLen xs)

theorem eraseListAppend : ∀ xs ys : List DTm, eraseList (xs ++ ys) = eraseList xs ++ eraseList ys
  | [], _ => rfl
  | _ :: xs, ys => congrArg (List.cons _) (eraseListAppend xs ys)

theorem eraseAppList (fn : DTm) :
    ∀ xs : List DTm, erase (appList fn xs) = erAppList (erase fn) (eraseList xs)
  | [] => rfl
  | x :: xs => eraseAppList (.app fn x) xs

theorem eraseMkLams : ∀ (ds : List DTm) (body : DTm), erase (mkLams ds body) = erMkLams ds.length (erase body)
  | [], _ => rfl
  | _ :: ds, body => congrArg ErTm.lam (eraseMkLams ds body)

theorem eraseParamVars : ∀ (n offset : Nat), eraseList (paramVars n offset) = erParamVars n offset
  | 0, _ => rfl
  | n + 1, offset => congrArg (List.cons _) (eraseParamVars n offset)

theorem eraseGetTmOrSort0 :
    ∀ (xs : List DTm) (n : Nat), erase (getTmOrSort0 xs n) = erGetTmOrSort0 (eraseList xs) n
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => eraseGetTmOrSort0 xs n

theorem listTakeEraseList :
    ∀ (n : Nat) (xs : List DTm), listTake n (eraseList xs) = eraseList (listTake n xs)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: xs => congrArg (List.cons (erase x)) (listTakeEraseList n xs)

theorem eraseSubstArgs :
    ∀ (c : Nat) (args : List DTm) (t : DTm),
      erase (substArgs c args t) = erSubstArgs c (eraseList args) (erase t)
  | _, [], _ => rfl
  | c, a :: as, t => by
    change erase (substArgs c as (substAt (c + as.length) (shift (c + as.length) 0 a) t)) =
      erSubstArgs c (eraseList as)
        (erSubstAt (c + (eraseList as).length) (erShift (c + (eraseList as).length) 0 (erase a)) (erase t))
    rw [eraseSubstArgs c as, eraseSubstAt, eraseShift, eraseListLen]

theorem eraseLookupVal :
    ∀ (Γ : List DCtxEntry) (k : Nat) (v : DTm),
      lookupVal Γ k = some v → erLookupVal (eraseCtx Γ) k = some (erase v)
  | [], _, _, h => by cases h
  | .bind _ :: _, 0, _, h => by cases h
  | .defn _ v0 :: _, 0, v, h => by
    cases Option.some.inj h
    exact congrArg some (eraseShift 1 0 v0).symm
  | e0 :: Γ, k + 1, v, h => by
    rw [lookupValSucc] at h
    cases hl : lookupVal Γ k with
    | none => rw [hl] at h; cases h
    | some v0 =>
      rw [hl] at h
      cases Option.some.inj h
      change erLookupVal (eraseEntry e0 :: eraseCtx Γ) (k + 1) = some (erase (shift 1 0 v0))
      rw [erLookupValSucc, eraseLookupVal Γ k v0 hl]
      exact congrArg some (eraseShift 1 0 v0).symm

private theorem eraseBuildIhs (lvls : List XingLevel) (recPrefix : DTm) (params fields : List DTm) :
    ∀ (j : Nat) (fs : List DescField),
      eraseList (buildIhs lvls recPrefix params fields j fs) =
        erBuildIhs lvls (erase recPrefix) (eraseList params) (eraseList fields) j fs
  | _, [] => rfl
  | j, .plain _ _ :: fs => eraseBuildIhs lvls recPrefix params fields (j + 1) fs
  | j, .recField binders retIndices :: fs => by
    unfold buildIhs erBuildIhs
    change erase (mkIhValue _ _ _ _) :: _ = _
    have hbLen : (substArgsTel 0 (params ++ listTake j fields)
        (instUnivList (levelAt lvls) (binders.map Prod.fst))).length = binders.length := by
      rw [substArgsTelLen, instUnivListLen, listMapLen]
    have hIh : erase (mkIhValue recPrefix (getTmOrSort0 fields j)
        (substArgsTel 0 (params ++ listTake j fields) (instUnivList (levelAt lvls) (binders.map Prod.fst)))
        ((instUnivList (levelAt lvls) retIndices).map (substArgs binders.length (params ++ listTake j fields)))) =
        erMkIhValue (erase recPrefix) (erGetTmOrSort0 (eraseList fields) j) binders.length
          ((eraseList (instUnivList (levelAt lvls) retIndices)).map
            (erSubstArgs binders.length (eraseList params ++ listTake j (eraseList fields)))) := by
      unfold mkIhValue erMkIhValue
      rw [eraseMkLams, hbLen, eraseAppList, eraseShift, eraseListAppend]
      have hret : eraseList ((instUnivList (levelAt lvls) retIndices).map
          (substArgs binders.length (params ++ listTake j fields))) =
          (eraseList (instUnivList (levelAt lvls) retIndices)).map
            (erSubstArgs binders.length (eraseList params ++ listTake j (eraseList fields))) := by
        have aux : ∀ rs : List DTm,
            eraseList (rs.map (substArgs binders.length (params ++ listTake j fields))) =
              (eraseList rs).map
                (erSubstArgs binders.length (eraseList params ++ listTake j (eraseList fields))) := by
          intro rs
          induction rs with
          | nil => rfl
          | cons r rs ih =>
            change erase (substArgs binders.length (params ++ listTake j fields) r) :: _ = _
            rw [eraseSubstArgs, eraseListAppend, ← listTakeEraseList, ih]; rfl
        exact aux _
      rw [hret]
      change erMkLams binders.length (erAppList (erShift binders.length 0 (erase recPrefix))
        (_ ++ [erase (appList (shift binders.length 0 (getTmOrSort0 fields j)) (paramVars binders.length 0))])) = _
      rw [eraseAppList, eraseShift, eraseGetTmOrSort0, eraseParamVars]
    exact congr2 List.cons hIh (eraseBuildIhs lvls recPrefix params fields (j + 1) fs)

theorem eraseIotaRhs (tag ci : Nat) (d : IndDesc) (c : CtorDesc) (recLvls : List XingLevel)
    (params : List DTm) (motive : DTm) (minors fields : List DTm) :
    erase (iotaRhs tag ci d c recLvls params motive minors fields) =
      erIotaRhs tag ci d c recLvls (eraseList params) (erase motive) (eraseList minors) (eraseList fields) := by
  unfold iotaRhs erIotaRhs
  rw [eraseAppList, eraseGetTmOrSort0, eraseListAppend, eraseBuildIhs, eraseAppList,
      eraseListAppend, eraseListAppend]
  rfl

/-! ### `erShift`, `erSubstAt`, `erSubstArgs`, `erIotaRhs` Commutation & `erUnapp` Properties -/

theorem erAppListAppend (fn : ErTm) :
    ∀ xs ys : List ErTm, erAppList fn (xs ++ ys) = erAppList (erAppList fn xs) ys
  | [], _ => rfl
  | x :: xs, ys => erAppListAppend (.app fn x) xs ys

theorem erShiftAppList (d c : Nat) (fn : ErTm) :
    ∀ xs : List ErTm, erShift d c (erAppList fn xs) = erAppList (erShift d c fn) (erShiftList d c xs)
  | [] => rfl
  | x :: xs => erShiftAppList d c (.app fn x) xs

theorem erSubstAppList (j : Nat) (s fn : ErTm) :
    ∀ xs : List ErTm, erSubstAt j s (erAppList fn xs) = erAppList (erSubstAt j s fn) (erSubstAtList j s xs)
  | [] => rfl
  | x :: xs => erSubstAppList j s (.app fn x) xs

theorem erShiftMkLams (d : Nat) :
    ∀ (c k : Nat) (body : ErTm), erShift d c (erMkLams k body) = erMkLams k (erShift d (c + k) body)
  | _, 0, _ => rfl
  | c, k + 1, body => by
    change ErTm.lam (erShift d (c + 1) (erMkLams k body)) = ErTm.lam (erMkLams k (erShift d (c + (k + 1)) body))
    rw [erShiftMkLams d (c + 1) k body]
    have hidx : (c + 1) + k = c + (k + 1) :=
      (Nat.add_assoc c 1 k).trans (congrArg (Nat.add c) (Nat.add_comm 1 k))
    rw [hidx]

theorem erSubstMkLams (s : ErTm) :
    ∀ (j k : Nat) (body : ErTm),
      erSubstAt j s (erMkLams k body) = erMkLams k (erSubstAt (j + k) (erShift k 0 s) body)
  | j, 0, body => by change erSubstAt j s body = erSubstAt (j + 0) (erShift 0 0 s) body; rw [Nat.add_zero, erShiftZero]
  | j, k + 1, body => by
    change ErTm.lam (erSubstAt (j + 1) (erShift 1 0 s) (erMkLams k body)) = _
    rw [erSubstMkLams (erShift 1 0 s) (j + 1) k body, erShiftAdd 1 k 0 s]
    have h1 : (j + 1) + k = j + (k + 1) :=
      (Nat.add_assoc j 1 k).trans (congrArg (Nat.add j) (Nat.add_comm 1 k))
    have h2 : 1 + k = k + 1 := Nat.add_comm 1 k
    rw [h1, h2]; rfl

theorem erShiftSubstArgs (d : Nat) :
    ∀ (off c : Nat) (args : List ErTm) (t : ErTm),
      erShift d (c + off) (erSubstArgs c args t) =
        erSubstArgs c (erShiftList d off args) (erShift d (c + off + args.length) t)
  | _, _, [], _ => rfl
  | off, c, a :: as, t => by
    change erShift d (c + off) (erSubstArgs c as (erSubstAt (c + as.length) (erShift (c + as.length) 0 a) t)) =
      erSubstArgs c (erShiftList d off as)
        (erSubstAt (c + (erShiftList d off as).length)
          (erShift (c + (erShiftList d off as).length) 0 (erShift d off a))
          (erShift d (c + off + (as.length + 1)) t))
    rw [erShiftSubstArgs d off c as, erShiftListLen]
    have hle : c + as.length ≤ c + off + as.length :=
      Nat.add_le_add_right (Nat.le_add_right c off) as.length
    rw [erShiftSubstGe d (c + off + as.length) (c + as.length) hle (erShift (c + as.length) 0 a) t]
    have hidx1 : c + off + as.length = off + (c + as.length) := by
      rw [Nat.add_assoc, Nat.add_comm off as.length, ← Nat.add_assoc, Nat.add_comm c as.length,
          Nat.add_comm (as.length + c) off, Nat.add_comm as.length c]
    have hsh : erShift d (c + off + as.length) (erShift (c + as.length) 0 a) =
        erShift (c + as.length) 0 (erShift d off a) := by
      rw [hidx1]
      exact erShiftShift (c + as.length) d 0 off (Nat.zero_le off) a
    rw [hsh]; rfl

theorem erSubstAtSubstArgs (s : ErTm) :
    ∀ (off c : Nat) (args : List ErTm) (t : ErTm),
      erSubstAt (c + off) (erShift c 0 s) (erSubstArgs c args t) =
        erSubstArgs c (erSubstAtList off s args)
          (erSubstAt (c + off + args.length) (erShift (c + args.length) 0 s) t)
  | _, _, [], _ => rfl
  | off, c, a :: as, t => by
    change erSubstAt (c + off) (erShift c 0 s)
        (erSubstArgs c as (erSubstAt (c + as.length) (erShift (c + as.length) 0 a) t)) =
      erSubstArgs c (erSubstAtList off s as)
        (erSubstAt (c + (erSubstAtList off s as).length)
          (erShift (c + (erSubstAtList off s as).length) 0 (erSubstAt off s a))
          (erSubstAt (c + off + (as.length + 1)) (erShift (c + (as.length + 1)) 0 s) t))
    rw [erSubstAtSubstArgs s off c as, erSubstAtListLen]
    have hle : c + as.length ≤ c + off + as.length :=
      Nat.add_le_add_right (Nat.le_add_right c off) as.length
    rw [erSubstComp (c + as.length) (c + off + as.length) hle
        (erShift (c + as.length) 0 s) (erShift (c + as.length) 0 a) t]
    have hidx1 : c + off + as.length = off + (c + as.length) := by
      rw [Nat.add_assoc, Nat.add_comm off as.length, ← Nat.add_assoc, Nat.add_comm c as.length,
          Nat.add_comm (as.length + c) off, Nat.add_comm as.length c]
    have ha' : erSubstAt (c + off + as.length) (erShift (c + as.length) 0 s) (erShift (c + as.length) 0 a) =
        erShift (c + as.length) 0 (erSubstAt off s a) := by
      rw [hidx1]
      exact (erShiftSubstLe (c + as.length) 0 off (Nat.zero_le off) s a).symm
    have hs' : erShift 1 (c + as.length) (erShift (c + as.length) 0 s) =
        erShift (c + (as.length + 1)) 0 s := by
      have h0 : 0 + (c + as.length) = c + as.length := Nat.zero_add _
      have h1 := erShiftShift (c + as.length) 1 0 0 (Nat.zero_le 0) s
      rw [h0] at h1
      rw [h1, erShiftAdd 1 (c + as.length) 0 s]
      have h2 : 1 + (c + as.length) = c + (as.length + 1) := by
        rw [Nat.add_comm 1 (c + as.length), Nat.add_assoc]
      rw [h2]
    rw [ha', hs']; rfl

private theorem erShiftParamVarsGe (d c : Nat) :
    ∀ (m off : Nat), off + m ≤ c → erShiftList d c (erParamVars m off) = erParamVars m off
  | 0, _, _ => rfl
  | m + 1, off, hm => by
    change (match natBle c (off + m) with
      | true => ErTm.var (off + m + d) | false => ErTm.var (off + m)) ::
      erShiftList d c (erParamVars m off) = ErTm.var (off + m) :: erParamVars m off
    have hlt : off + m < c := hm
    rw [natBleOfLt hlt]
    exact congrArg (List.cons _) (erShiftParamVarsGe d c m off (Nat.le_trans (Nat.le_succ _) hm))

private theorem erSubstParamVarsLt (j : Nat) (s : ErTm) :
    ∀ (m : Nat), m ≤ j → erSubstAtList j s (erParamVars m 0) = erParamVars m 0
  | 0, _ => rfl
  | m + 1, hm => by
    change (match natCmp (0 + m) j with
      | .lt => ErTm.var (0 + m) | .eq => s | .gt => ErTm.var (0 + m - 1)) ::
      erSubstAtList j s (erParamVars m 0) = ErTm.var (0 + m) :: erParamVars m 0
    rw [Nat.zero_add, natCmpOfLt hm]
    exact congrArg (List.cons _) (erSubstParamVarsLt j s m (Nat.le_trans (Nat.le_succ m) hm))

private theorem erShiftMapSubstArgsClosed (d c k : Nat) (args : List ErTm) :
    ∀ (rs : List DTm), isClosedAtList (k + args.length) rs = true →
      erShiftList d (c + k) ((eraseList rs).map (erSubstArgs k args)) =
        (eraseList rs).map (erSubstArgs k (erShiftList d c args))
  | [], _ => rfl
  | r :: rs, hr => by
    have ⟨hr0, hrs⟩ := boolAndTrue hr
    change erShift d (c + k) (erSubstArgs k args (erase r)) :: _ = _
    have h0 := erShiftSubstArgs d c k args (erase r)
    have hcl := erShiftClosedEq d (k + c + args.length) (erase r)
      (erIsClosedAtMono (Nat.add_le_add_right (Nat.le_add_right k c) args.length) _ (eraseIsClosedAt _ r hr0))
    rw [hcl, Nat.add_comm k c] at h0
    exact congr2 List.cons h0 (erShiftMapSubstArgsClosed d c k args rs hrs)

private theorem erSubstMapSubstArgsClosed (s : ErTm) (idx k : Nat) (args : List ErTm) :
    ∀ (rs : List DTm), isClosedAtList (k + args.length) rs = true →
      erSubstAtList (idx + k) (erShift k 0 s) ((eraseList rs).map (erSubstArgs k args)) =
        (eraseList rs).map (erSubstArgs k (erSubstAtList idx s args))
  | [], _ => rfl
  | r :: rs, hr => by
    have ⟨hr0, hrs⟩ := boolAndTrue hr
    change erSubstAt (idx + k) (erShift k 0 s) (erSubstArgs k args (erase r)) :: _ = _
    have h0 := erSubstAtSubstArgs s idx k args (erase r)
    have hcl := erSubstClosedEq (erShift (k + args.length) 0 s) (k + idx + args.length) (erase r)
      (erIsClosedAtMono (Nat.add_le_add_right (Nat.le_add_right k idx) args.length) _ (eraseIsClosedAt _ r hr0))
    rw [hcl, Nat.add_comm k idx] at h0
    exact congr2 List.cons h0 (erSubstMapSubstArgsClosed s idx k args rs hrs)

private theorem erShiftBuildIhs {tag ub M P : Nat} (lvls : List XingLevel)
    (d c : Nat) (recPrefix : ErTm) (params fields : List ErTm) (hplen : params.length = P) :
    ∀ (j : Nat) (fs : List DescField),
      j + fs.length ≤ fields.length →
      descFieldsWfBool tag ub M (P + j) fs = true →
      erShiftList d c (erBuildIhs lvls recPrefix params fields j fs) =
        erBuildIhs lvls (erShift d c recPrefix) (erShiftList d c params) (erShiftList d c fields) j fs
  | _, [], _, _ => rfl
  | j, .plain _ _ :: fs, hflen, hwf => by
    have hwf' := (boolAndTrue hwf).2; rw [Nat.add_assoc P j 1] at hwf'
    have hflen' : (j + 1) + fs.length ≤ fields.length := by
      have h1 : (j + 1) + fs.length = j + (fs.length + 1) :=
        (Nat.add_assoc j 1 fs.length).trans (congrArg (Nat.add j) (Nat.add_comm 1 fs.length))
      rw [h1]; exact hflen
    exact erShiftBuildIhs lvls d c recPrefix params fields hplen (j + 1) fs hflen' hwf'
  | j, .recField binders retIndices :: fs, hflen, hwf => by
    have ⟨hfWf, hrestWf⟩ := boolAndTrue hwf
    unfold descFieldWfBool at hfWf
    have ⟨h1, _⟩ := boolAndTrue hfWf
    have ⟨h2, _⟩ := boolAndTrue h1
    have ⟨_, hretCl⟩ := boolAndTrue h2
    have hjle : j ≤ fields.length := Nat.le_trans (Nat.le_add_right j (fs.length + 1)) hflen
    have hprefLen : (params ++ listTake j fields).length = P + j := by
      rw [listLengthAppend, hplen, listTakeLenLe j fields hjle]
    have hrEq : erShiftList d (c + binders.length)
        ((eraseList (instUnivList (levelAt lvls) retIndices)).map
          (erSubstArgs binders.length (params ++ listTake j fields))) =
        (eraseList (instUnivList (levelAt lvls) retIndices)).map
          (erSubstArgs binders.length (erShiftList d c params ++ listTake j (erShiftList d c fields))) := by
      rw [listTakeErShiftList, ← erShiftListAppend]
      exact erShiftMapSubstArgsClosed d c binders.length (params ++ listTake j fields) _
        (by
          rw [hprefLen, Nat.add_comm binders.length (P + j)]
          exact instUnivClosedList (levelAt lvls) _ retIndices hretCl)
    have hIh : erShift d c (erMkIhValue recPrefix (erGetTmOrSort0 fields j) binders.length
        ((eraseList (instUnivList (levelAt lvls) retIndices)).map
          (erSubstArgs binders.length (params ++ listTake j fields)))) =
        erMkIhValue (erShift d c recPrefix) (erGetTmOrSort0 (erShiftList d c fields) j) binders.length
          ((eraseList (instUnivList (levelAt lvls) retIndices)).map
            (erSubstArgs binders.length (erShiftList d c params ++ listTake j (erShiftList d c fields)))) := by
      unfold erMkIhValue
      rw [erShiftMkLams, erShiftAppList, erShiftListAppend, hrEq]
      have hp' := erShiftShift binders.length d 0 c (Nat.zero_le c) recPrefix
      have hf' : erShift d (c + binders.length) (erShift binders.length 0 (erGetTmOrSort0 fields j)) =
          erShift binders.length 0 (erGetTmOrSort0 (erShiftList d c fields) j) := by
        rw [← erShiftGetTm d c fields j]
        exact erShiftShift binders.length d 0 c (Nat.zero_le c) (erGetTmOrSort0 fields j)
      have hpv := erShiftParamVarsGe d (c + binders.length) binders.length 0
        (by rw [Nat.zero_add]; exact Nat.le_add_left _ _)
      change erMkLams binders.length (erAppList (erShift d (c + binders.length) (erShift binders.length 0 recPrefix))
        (_ ++ [erShift d (c + binders.length) (erAppList (erShift binders.length 0 (erGetTmOrSort0 fields j)) (erParamVars binders.length 0))])) = _
      rw [hp', erShiftAppList, hf', hpv]
    have hrest := erShiftBuildIhs lvls d c recPrefix params fields hplen (j + 1) fs
      (by
        have h1 : (j + 1) + fs.length = j + (fs.length + 1) :=
          (Nat.add_assoc j 1 fs.length).trans (congrArg (Nat.add j) (Nat.add_comm 1 fs.length))
        rw [h1]; exact hflen)
      (by rw [Nat.add_assoc P j 1] at hrestWf; exact hrestWf)
    exact congr2 List.cons hIh hrest

theorem erShiftIotaRhs {tag ci : Nat} {d : IndDesc} {c : CtorDesc}
    (hwf : IndDescWf tag d) (hc : getCtorDesc d.ctors ci = some c)
    (recLvls : List XingLevel) (params : List ErTm) (motive : ErTm) (minors fields : List ErTm)
    (hplen : params.length = d.params.length) (hflen : fields.length = c.fields.length)
    (sh cutoff : Nat) :
    erShift sh cutoff (erIotaRhs tag ci d c recLvls params motive minors fields) =
      erIotaRhs tag ci d c recLvls (erShiftList sh cutoff params) (erShift sh cutoff motive)
        (erShiftList sh cutoff minors) (erShiftList sh cutoff fields) := by
  have hcWf := ctorsDescWfGet hwf.ctorsWf hc
  unfold ctorDescWfBool at hcWf
  have ⟨h1, _⟩ := boolAndTrue hcWf
  have ⟨h2, _⟩ := boolAndTrue h1
  have ⟨h3, _⟩ := boolAndTrue h2
  have ⟨hfWf, _⟩ := boolAndTrue h3
  unfold erIotaRhs
  rw [erShiftAppList, erShiftGetTm, erShiftListAppend]
  have hihs := erShiftBuildIhs (tag := tag) (ub := d.univParams) (M := d.indices.length)
    (P := d.params.length) (recIndLvls d recLvls) sh cutoff
    (erAppList (.recTm tag recLvls) (params ++ [motive] ++ minors)) params fields hplen 0 c.fields
    (by rw [Nat.zero_add, hflen]; exact Nat.le_refl _)
    (by rw [Nat.add_zero]; exact hfWf)
  rw [hihs, erShiftAppList, erShiftListAppend, erShiftListAppend]; rfl

private theorem erSubstBuildIhs {tag ub M P : Nat} (lvls : List XingLevel)
    (idx : Nat) (s recPrefix : ErTm) (params fields : List ErTm) (hplen : params.length = P) :
    ∀ (j : Nat) (fs : List DescField),
      j + fs.length ≤ fields.length →
      descFieldsWfBool tag ub M (P + j) fs = true →
      erSubstAtList idx s (erBuildIhs lvls recPrefix params fields j fs) =
        erBuildIhs lvls (erSubstAt idx s recPrefix) (erSubstAtList idx s params) (erSubstAtList idx s fields) j fs
  | _, [], _, _ => rfl
  | j, .plain _ _ :: fs, hflen, hwf => by
    have hwf' := (boolAndTrue hwf).2; rw [Nat.add_assoc P j 1] at hwf'
    have hflen' : (j + 1) + fs.length ≤ fields.length := by
      have h1 : (j + 1) + fs.length = j + (fs.length + 1) :=
        (Nat.add_assoc j 1 fs.length).trans (congrArg (Nat.add j) (Nat.add_comm 1 fs.length))
      rw [h1]; exact hflen
    exact erSubstBuildIhs lvls idx s recPrefix params fields hplen (j + 1) fs hflen' hwf'
  | j, .recField binders retIndices :: fs, hflen, hwf => by
    have ⟨hfWf, hrestWf⟩ := boolAndTrue hwf
    unfold descFieldWfBool at hfWf
    have ⟨h1, _⟩ := boolAndTrue hfWf
    have ⟨h2, _⟩ := boolAndTrue h1
    have ⟨_, hretCl⟩ := boolAndTrue h2
    have hjle : j ≤ fields.length := Nat.le_trans (Nat.le_add_right j (fs.length + 1)) hflen
    have hprefLen : (params ++ listTake j fields).length = P + j := by
      rw [listLengthAppend, hplen, listTakeLenLe j fields hjle]
    have hrEq : erSubstAtList (idx + binders.length) (erShift binders.length 0 s)
        ((eraseList (instUnivList (levelAt lvls) retIndices)).map
          (erSubstArgs binders.length (params ++ listTake j fields))) =
        (eraseList (instUnivList (levelAt lvls) retIndices)).map
          (erSubstArgs binders.length (erSubstAtList idx s params ++ listTake j (erSubstAtList idx s fields))) := by
      rw [listTakeErSubstAtList, ← erSubstAtListAppend]
      exact erSubstMapSubstArgsClosed s idx binders.length (params ++ listTake j fields) _
        (by
          rw [hprefLen, Nat.add_comm binders.length (P + j)]
          exact instUnivClosedList (levelAt lvls) _ retIndices hretCl)
    have hIh : erSubstAt idx s (erMkIhValue recPrefix (erGetTmOrSort0 fields j) binders.length
        ((eraseList (instUnivList (levelAt lvls) retIndices)).map
          (erSubstArgs binders.length (params ++ listTake j fields)))) =
        erMkIhValue (erSubstAt idx s recPrefix) (erGetTmOrSort0 (erSubstAtList idx s fields) j) binders.length
          ((eraseList (instUnivList (levelAt lvls) retIndices)).map
            (erSubstArgs binders.length (erSubstAtList idx s params ++ listTake j (erSubstAtList idx s fields)))) := by
      unfold erMkIhValue
      rw [erSubstMkLams, erSubstAppList, erSubstAtListAppend, hrEq]
      have hp' := (erShiftSubstLe binders.length 0 idx (Nat.zero_le idx) s recPrefix).symm
      have hf' : erSubstAt (idx + binders.length) (erShift binders.length 0 s)
          (erShift binders.length 0 (erGetTmOrSort0 fields j)) =
          erShift binders.length 0 (erGetTmOrSort0 (erSubstAtList idx s fields) j) := by
        rw [← erSubstGetTm idx s fields j]
        exact (erShiftSubstLe binders.length 0 idx (Nat.zero_le idx) s (erGetTmOrSort0 fields j)).symm
      have hpv := erSubstParamVarsLt (idx + binders.length) (erShift binders.length 0 s)
        binders.length (Nat.le_add_left _ _)
      change erMkLams binders.length (erAppList (erSubstAt (idx + binders.length) (erShift binders.length 0 s) (erShift binders.length 0 recPrefix))
        (_ ++ [erSubstAt (idx + binders.length) (erShift binders.length 0 s)
          (erAppList (erShift binders.length 0 (erGetTmOrSort0 fields j)) (erParamVars binders.length 0))])) = _
      rw [hp', erSubstAppList, hf', hpv]
    have hrest := erSubstBuildIhs lvls idx s recPrefix params fields hplen (j + 1) fs
      (by
        have h1 : (j + 1) + fs.length = j + (fs.length + 1) :=
          (Nat.add_assoc j 1 fs.length).trans (congrArg (Nat.add j) (Nat.add_comm 1 fs.length))
        rw [h1]; exact hflen)
      (by rw [Nat.add_assoc P j 1] at hrestWf; exact hrestWf)
    exact congr2 List.cons hIh hrest

theorem erSubstIotaRhs {tag ci : Nat} {d : IndDesc} {c : CtorDesc}
    (hwf : IndDescWf tag d) (hc : getCtorDesc d.ctors ci = some c)
    (recLvls : List XingLevel) (params : List ErTm) (motive : ErTm) (minors fields : List ErTm)
    (hplen : params.length = d.params.length) (hflen : fields.length = c.fields.length)
    (idx : Nat) (s : ErTm) :
    erSubstAt idx s (erIotaRhs tag ci d c recLvls params motive minors fields) =
      erIotaRhs tag ci d c recLvls (erSubstAtList idx s params) (erSubstAt idx s motive)
        (erSubstAtList idx s minors) (erSubstAtList idx s fields) := by
  have hcWf := ctorsDescWfGet hwf.ctorsWf hc
  unfold ctorDescWfBool at hcWf
  have ⟨h1, _⟩ := boolAndTrue hcWf
  have ⟨h2, _⟩ := boolAndTrue h1
  have ⟨h3, _⟩ := boolAndTrue h2
  have ⟨hfWf, _⟩ := boolAndTrue h3
  unfold erIotaRhs
  rw [erSubstAppList, erSubstGetTm, erSubstAtListAppend]
  have hihs := erSubstBuildIhs (tag := tag) (ub := d.univParams) (M := d.indices.length)
    (P := d.params.length) (recIndLvls d recLvls) idx s
    (erAppList (.recTm tag recLvls) (params ++ [motive] ++ minors)) params fields hplen 0 c.fields
    (by rw [Nat.zero_add, hflen]; exact Nat.le_refl _)
    (by rw [Nat.add_zero]; exact hfWf)
  rw [hihs, erSubstAppList, erSubstAtListAppend, erSubstAtListAppend]; rfl

/-! ### Parallel `β + ζ + ι + δ_local + δ_const + η` Reduction on `ErTm` -/

mutual
  /-- Parallel reduction on domain-erased terms `ErTm` covering `β + ζ + ι + δ_local + δ_const + η`
      (transparent `DSig.unfoldOf`, never unfolding `Hidden` constants or `fix`). -/
  inductive ErParStep (env : DescIndEnv) (sig : DSig) :
      List ErCtxEntry → ErTm → ErTm → Prop where
    | var (Γ : List ErCtxEntry) (k : Nat) :
        ErParStep env sig Γ (.var k) (.var k)
    | deltaLocal (Γ : List ErCtxEntry) (k : Nat) (v v' : ErTm) :
        erLookupVal Γ k = some v →
        ErParStep env sig Γ v v' →
        ErParStep env sig Γ (.var k) v'
    | sort (Γ : List ErCtxEntry) (l : XingLevel) :
        ErParStep env sig Γ (.sort l) (.sort l)
    | const (Γ : List ErCtxEntry) (id : Nat) (ls : List XingLevel) :
        ErParStep env sig Γ (.const id ls) (.const id ls)
    | deltaConst (Γ : List ErCtxEntry) (id : Nat) (ls : List XingLevel) (body : DTm) :
        sig.unfoldOf id = some body →
        ls.length = sig.arity id →
        ErParStep env sig Γ (.const id ls) (erInstUniv (levelAt ls) (erase body))
    | ind (Γ : List ErCtxEntry) (tag : Nat) (ls : List XingLevel) :
        ErParStep env sig Γ (.ind tag ls) (.ind tag ls)
    | ctor (Γ : List ErCtxEntry) (tag ci : Nat) (ls : List XingLevel) :
        ErParStep env sig Γ (.ctor tag ci ls) (.ctor tag ci ls)
    | recTm (Γ : List ErCtxEntry) (tag : Nat) (ls : List XingLevel) :
        ErParStep env sig Γ (.recTm tag ls) (.recTm tag ls)
    | pi {Γ : List ErCtxEntry} {a a' b b' : ErTm} :
        ErParStep env sig Γ a a' →
        ErParStep env sig (.bind :: Γ) b b' →
        ErParStep env sig Γ (.pi a b) (.pi a' b')
    | lam {Γ : List ErCtxEntry} {b b' : ErTm} :
        ErParStep env sig (.bind :: Γ) b b' →
        ErParStep env sig Γ (.lam b) (.lam b')
    | app {Γ : List ErCtxEntry} {f f' a a' : ErTm} :
        ErParStep env sig Γ f f' →
        ErParStep env sig Γ a a' →
        ErParStep env sig Γ (.app f a) (.app f' a')
    | letBind {Γ : List ErCtxEntry} {t t' v v' b b' : ErTm} :
        ErParStep env sig Γ t t' →
        ErParStep env sig Γ v v' →
        ErParStep env sig (.defn v :: Γ) b b' →
        ErParStep env sig Γ (.letBind t v b) (.letBind t' v' b')
    | fix {Γ : List ErCtxEntry} {t t' b b' : ErTm} :
        ErParStep env sig Γ t t' →
        ErParStep env sig (.bind :: Γ) b b' →
        ErParStep env sig Γ (.fix t b) (.fix t' b')
    | beta {Γ : List ErCtxEntry} {b b' a a' : ErTm} :
        ErParStep env sig (.bind :: Γ) b b' →
        ErParStep env sig Γ a a' →
        ErParStep env sig Γ (.app (.lam b) a) (erSubstTop a' b')
    | zeta {Γ : List ErCtxEntry} {ty v v' b b' : ErTm} :
        ErParStep env sig Γ v v' →
        ErParStep env sig (.defn v :: Γ) b b' →
        ErParStep env sig Γ (.letBind ty v b) (erSubstTop v' b')
    | eta {Γ : List ErCtxEntry} {e e' : ErTm} :
        ErParStep env sig Γ e e' →
        ErParStep env sig Γ (.lam (.app (erShift 1 0 e) (.var 0))) e'
    | iota {Γ : List ErCtxEntry} (tag ci : Nat) (d : IndDesc) (c : CtorDesc)
        (recLvls clvls : List XingLevel)
        {params params' minors minors' indices cparams fields fields' : List ErTm}
        {motive motive' : ErTm} :
        env tag = some d →
        getCtorDesc d.ctors ci = some c →
        params.length = d.params.length →
        minors.length = d.ctors.length →
        indices.length = d.indices.length →
        cparams.length = d.params.length →
        fields.length = c.fields.length →
        ErParStepList env sig Γ params params' →
        ErParStep env sig Γ motive motive' →
        ErParStepList env sig Γ minors minors' →
        ErParStepList env sig Γ fields fields' →
        ErParStep env sig Γ
          (erAppList (.recTm tag recLvls)
            (params ++ [motive] ++ minors ++ indices ++
              [erAppList (.ctor tag ci clvls) (cparams ++ fields)]))
          (erIotaRhs tag ci d c recLvls params' motive' minors' fields')

  inductive ErParStepList (env : DescIndEnv) (sig : DSig) :
      List ErCtxEntry → List ErTm → List ErTm → Prop where
    | nil (Γ : List ErCtxEntry) : ErParStepList env sig Γ [] []
    | cons {Γ : List ErCtxEntry} {x x' : ErTm} {xs xs' : List ErTm} :
        ErParStep env sig Γ x x' → ErParStepList env sig Γ xs xs' →
        ErParStepList env sig Γ (x :: xs) (x' :: xs')
end

inductive ErParSteps (env : DescIndEnv) (sig : DSig) (Γ : List ErCtxEntry) :
    ErTm → ErTm → Prop where
  | refl (t : ErTm) : ErParSteps env sig Γ t t
  | step {a b c : ErTm} :
      ErParStep env sig Γ a b → ErParSteps env sig Γ b c → ErParSteps env sig Γ a c

/-- Syntactic equality of `ErTm` terms up to semantic `LevelEq` on all universe annotations. -/
inductive ErLevelEq : ErTm → ErTm → Prop where
  | var (k : Nat) : ErLevelEq (.var k) (.var k)
  | sort {l₁ l₂ : XingLevel} : LevelEq l₁ l₂ → ErLevelEq (.sort l₁) (.sort l₂)
  | const (id : Nat) {ls₁ ls₂ : List XingLevel} :
      LevelListEq ls₁ ls₂ → ErLevelEq (.const id ls₁) (.const id ls₂)
  | ind (tag : Nat) {ls₁ ls₂ : List XingLevel} :
      LevelListEq ls₁ ls₂ → ErLevelEq (.ind tag ls₁) (.ind tag ls₂)
  | ctor (tag ci : Nat) {ls₁ ls₂ : List XingLevel} :
      LevelListEq ls₁ ls₂ → ErLevelEq (.ctor tag ci ls₁) (.ctor tag ci ls₂)
  | recTm (tag : Nat) {ls₁ ls₂ : List XingLevel} :
      LevelListEq ls₁ ls₂ → ErLevelEq (.recTm tag ls₁) (.recTm tag ls₂)
  | pi {a₁ a₂ b₁ b₂ : ErTm} :
      ErLevelEq a₁ a₂ → ErLevelEq b₁ b₂ → ErLevelEq (.pi a₁ b₁) (.pi a₂ b₂)
  | lam {b₁ b₂ : ErTm} : ErLevelEq b₁ b₂ → ErLevelEq (.lam b₁) (.lam b₂)
  | app {f₁ f₂ a₁ a₂ : ErTm} :
      ErLevelEq f₁ f₂ → ErLevelEq a₁ a₂ → ErLevelEq (.app f₁ a₁) (.app f₂ a₂)
  | letBind {t₁ t₂ v₁ v₂ b₁ b₂ : ErTm} :
      ErLevelEq t₁ t₂ → ErLevelEq v₁ v₂ → ErLevelEq b₁ b₂ →
      ErLevelEq (.letBind t₁ v₁ b₁) (.letBind t₂ v₂ b₂)
  | fix {t₁ t₂ b₁ b₂ : ErTm} :
      ErLevelEq t₁ t₂ → ErLevelEq b₁ b₂ → ErLevelEq (.fix t₁ b₁) (.fix t₂ b₂)

/-- Domain-erased conversion (`β + ζ + ι + δ_local + δ_const + η + LevelEq`). -/
inductive ErConv (env : DescIndEnv) (sig : DSig) (Γ : List ErCtxEntry) :
    ErTm → ErTm → Prop where
  | refl (t : ErTm) : ErConv env sig Γ t t
  | step {a b : ErTm} : ErParStep env sig Γ a b → ErConv env sig Γ a b
  | level {a b : ErTm} : ErLevelEq a b → ErConv env sig Γ a b
  | symm {a b : ErTm} : ErConv env sig Γ a b → ErConv env sig Γ b a
  | trans {a b c : ErTm} : ErConv env sig Γ a b → ErConv env sig Γ b c → ErConv env sig Γ a c

inductive ErConvList (env : DescIndEnv) (sig : DSig) (Γ : List ErCtxEntry) :
    List ErTm → List ErTm → Prop where
  | nil : ErConvList env sig Γ [] []
  | cons {x y : ErTm} {xs ys : List ErTm} :
      ErConv env sig Γ x y → ErConvList env sig Γ xs ys → ErConvList env sig Γ (x :: xs) (y :: ys)

/-! ### Basic Closure Properties of `ErParStep` & `ErLevelEq` -/

mutual
  theorem erParStepRefl {env : DescIndEnv} {sig : DSig} :
      ∀ (Γ : List ErCtxEntry) (t : ErTm), ErParStep env sig Γ t t
    | Γ, .var k => .var Γ k
    | Γ, .sort l => .sort Γ l
    | Γ, .const id ls => .const Γ id ls
    | Γ, .ind tag ls => .ind Γ tag ls
    | Γ, .ctor tag ci ls => .ctor Γ tag ci ls
    | Γ, .recTm tag ls => .recTm Γ tag ls
    | Γ, .pi a b => .pi (erParStepRefl Γ a) (erParStepRefl (.bind :: Γ) b)
    | Γ, .lam b => .lam (erParStepRefl (.bind :: Γ) b)
    | Γ, .app f a => .app (erParStepRefl Γ f) (erParStepRefl Γ a)
    | Γ, .letBind t v b => .letBind (erParStepRefl Γ t) (erParStepRefl Γ v) (erParStepRefl (.defn v :: Γ) b)
    | Γ, .fix t b => .fix (erParStepRefl Γ t) (erParStepRefl (.bind :: Γ) b)

  theorem erParStepListRefl {env : DescIndEnv} {sig : DSig} :
      ∀ (Γ : List ErCtxEntry) (xs : List ErTm), ErParStepList env sig Γ xs xs
    | Γ, [] => .nil Γ
    | Γ, x :: xs => .cons (erParStepRefl Γ x) (erParStepListRefl Γ xs)
end

theorem erParStepListLen {env : DescIndEnv} {sig : DSig} {Γ : List ErCtxEntry} :
    ∀ {xs ys : List ErTm}, ErParStepList env sig Γ xs ys → xs.length = ys.length
  | _, _, .nil _ => rfl
  | _, _, .cons _ hs => congrArg Nat.succ (erParStepListLen hs)

theorem erParStepListAppend {env : DescIndEnv} {sig : DSig} {Γ : List ErCtxEntry} :
    ∀ {xs₁ ys₁ xs₂ ys₂ : List ErTm},
      ErParStepList env sig Γ xs₁ ys₁ → ErParStepList env sig Γ xs₂ ys₂ →
      ErParStepList env sig Γ (xs₁ ++ xs₂) (ys₁ ++ ys₂)
  | _, _, _, _, .nil _, h2 => h2
  | _, _, _, _, .cons hx hxs, h2 => .cons hx (erParStepListAppend hxs h2)

theorem erParStepListTake {env : DescIndEnv} {sig : DSig} {Γ : List ErCtxEntry} :
    ∀ (n : Nat) {xs ys : List ErTm},
      ErParStepList env sig Γ xs ys → ErParStepList env sig Γ (listTake n xs) (listTake n ys)
  | 0, _, _, _ => .nil Γ
  | _ + 1, _, _, .nil _ => .nil Γ
  | n + 1, _, _, .cons hx hxs => .cons hx (erParStepListTake n hxs)

theorem erParStepListGetTm {env : DescIndEnv} {sig : DSig} {Γ : List ErCtxEntry} :
    ∀ {xs ys : List ErTm}, ErParStepList env sig Γ xs ys → ∀ n,
      ErParStep env sig Γ (erGetTmOrSort0 xs n) (erGetTmOrSort0 ys n)
  | _, _, .nil _, _ => .sort Γ .zero
  | _, _, .cons hx _, 0 => hx
  | _, _, .cons _ hxs, n + 1 => erParStepListGetTm hxs n

theorem erParStepAppList {env : DescIndEnv} {sig : DSig} {Γ : List ErCtxEntry}
    {f f' : ErTm} (hf : ErParStep env sig Γ f f') :
    ∀ {xs xs' : List ErTm}, ErParStepList env sig Γ xs xs' →
      ErParStep env sig Γ (erAppList f xs) (erAppList f' xs')
  | _, _, .nil _ => hf
  | _, _, .cons hx hxs => erParStepAppList (.app hf hx) hxs

theorem erParStepsTrans {env : DescIndEnv} {sig : DSig} {Γ : List ErCtxEntry} {a b c : ErTm}
    (h1 : ErParSteps env sig Γ a b) (h2 : ErParSteps env sig Γ b c) :
    ErParSteps env sig Γ a c := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact .step hs (ih h2)

theorem erParStepsOne {env : DescIndEnv} {sig : DSig} {Γ : List ErCtxEntry} {a b : ErTm}
    (h : ErParStep env sig Γ a b) : ErParSteps env sig Γ a b :=
  .step h (.refl b)

theorem erLevelEqRefl : ∀ t : ErTm, ErLevelEq t t
  | .var k => .var k
  | .sort l => .sort (levelEqRefl l)
  | .const id ls => .const id (levelListEqRefl ls)
  | .ind tag ls => .ind tag (levelListEqRefl ls)
  | .ctor tag ci ls => .ctor tag ci (levelListEqRefl ls)
  | .recTm tag ls => .recTm tag (levelListEqRefl ls)
  | .pi a b => .pi (erLevelEqRefl a) (erLevelEqRefl b)
  | .lam b => .lam (erLevelEqRefl b)
  | .app f a => .app (erLevelEqRefl f) (erLevelEqRefl a)
  | .letBind t v b => .letBind (erLevelEqRefl t) (erLevelEqRefl v) (erLevelEqRefl b)
  | .fix t b => .fix (erLevelEqRefl t) (erLevelEqRefl b)

theorem erLevelEqSymm : ∀ {a b : ErTm}, ErLevelEq a b → ErLevelEq b a
  | _, _, .var k => .var k
  | _, _, .sort h => .sort (levelEqSymm h)
  | _, _, .const id h => .const id (levelListEqSymm h)
  | _, _, .ind tag h => .ind tag (levelListEqSymm h)
  | _, _, .ctor tag ci h => .ctor tag ci (levelListEqSymm h)
  | _, _, .recTm tag h => .recTm tag (levelListEqSymm h)
  | _, _, .pi ha hb => .pi (erLevelEqSymm ha) (erLevelEqSymm hb)
  | _, _, .lam hb => .lam (erLevelEqSymm hb)
  | _, _, .app hf ha => .app (erLevelEqSymm hf) (erLevelEqSymm ha)
  | _, _, .letBind ht hv hb => .letBind (erLevelEqSymm ht) (erLevelEqSymm hv) (erLevelEqSymm hb)
  | _, _, .fix ht hb => .fix (erLevelEqSymm ht) (erLevelEqSymm hb)

theorem erLevelEqTrans : ∀ {a b c : ErTm}, ErLevelEq a b → ErLevelEq b c → ErLevelEq a c
  | _, _, _, .var _, .var k => .var k
  | _, _, _, .sort h1, .sort h2 => .sort (levelEqTrans h1 h2)
  | _, _, _, .const _ h1, .const id h2 => .const id (levelListEqTrans h1 h2)
  | _, _, _, .ind _ h1, .ind tag h2 => .ind tag (levelListEqTrans h1 h2)
  | _, _, _, .ctor _ _ h1, .ctor tag ci h2 => .ctor tag ci (levelListEqTrans h1 h2)
  | _, _, _, .recTm _ h1, .recTm tag h2 => .recTm tag (levelListEqTrans h1 h2)
  | _, _, _, .pi ha1 hb1, .pi ha2 hb2 => .pi (erLevelEqTrans ha1 ha2) (erLevelEqTrans hb1 hb2)
  | _, _, _, .lam hb1, .lam hb2 => .lam (erLevelEqTrans hb1 hb2)
  | _, _, _, .app hf1 ha1, .app hf2 ha2 => .app (erLevelEqTrans hf1 hf2) (erLevelEqTrans ha1 ha2)
  | _, _, _, .letBind ht1 hv1 hb1, .letBind ht2 hv2 hb2 =>
    .letBind (erLevelEqTrans ht1 ht2) (erLevelEqTrans hv1 hv2) (erLevelEqTrans hb1 hb2)
  | _, _, _, .fix ht1 hb1, .fix ht2 hb2 => .fix (erLevelEqTrans ht1 ht2) (erLevelEqTrans hb1 hb2)

/-! ### Context Shifting, Substitution, and Shift-Inversion for `ErParStep` -/

def erShiftEntry (d c : Nat) : ErCtxEntry → ErCtxEntry
  | .bind => .bind
  | .defn v => .defn (erShift d c v)

def erShiftCtx (d : Nat) : List ErCtxEntry → List ErCtxEntry
  | [] => []
  | e :: Δ => erShiftEntry d Δ.length e :: erShiftCtx d Δ

def erSubstEntry (j : Nat) (s : ErTm) : ErCtxEntry → ErCtxEntry
  | .bind => .bind
  | .defn v => .defn (erSubstAt j s v)

def erSubstCtx (s : ErTm) : List ErCtxEntry → List ErCtxEntry
  | [] => []
  | e :: Δ => erSubstEntry Δ.length (erShift Δ.length 0 s) e :: erSubstCtx s Δ

theorem erShiftCtxLen (d : Nat) : ∀ Δ : List ErCtxEntry, (erShiftCtx d Δ).length = Δ.length
  | [] => rfl
  | _ :: Δ => congrArg Nat.succ (erShiftCtxLen d Δ)

theorem erSubstCtxLen (s : ErTm) : ∀ Δ : List ErCtxEntry, (erSubstCtx s Δ).length = Δ.length
  | [] => rfl
  | _ :: Δ => congrArg Nat.succ (erSubstCtxLen s Δ)

private theorem erLookupValShiftInsert (Γ : List ErCtxEntry) (e : ErCtxEntry) :
    ∀ (Δ : List ErCtxEntry) (k : Nat) (v : ErTm),
      erLookupVal (Δ ++ Γ) k = some v →
      erLookupVal (erShiftCtx 1 Δ ++ e :: Γ) (match natBle Δ.length k with | true => k + 1 | false => k) =
        some (erShift 1 Δ.length v)
  | [], k, v, h => by
    change erLookupVal (e :: Γ) (k + 1) = some (erShift 1 0 v)
    change erLookupVal Γ k = some v at h
    rw [erLookupValSucc, h]; rfl
  | .bind :: _, 0, _, h => by cases h
  | .defn v0 :: Δ, 0, v, h => by
    cases Option.some.inj h
    change some (erShift 1 0 (erShift 1 Δ.length v0)) = some (erShift 1 (Δ.length + 1) (erShift 1 0 v0))
    rw [erShiftShift 1 1 0 Δ.length (Nat.zero_le _) v0]
  | e0 :: Δ, k + 1, v, h => by
    change erLookupVal (e0 :: (Δ ++ Γ)) (k + 1) = some v at h
    rw [erLookupValSucc] at h
    cases hl : erLookupVal (Δ ++ Γ) k with
    | none => rw [hl] at h; cases h
    | some v0 =>
      rw [hl] at h
      cases Option.some.inj h
      have ih := erLookupValShiftInsert Γ e Δ k v0 hl
      cases hb : natBle Δ.length k with
      | false =>
        have hb' : natBle (e0 :: Δ).length (k + 1) = false := hb
        rw [hb']
        change erLookupVal (erShiftEntry 1 Δ.length e0 :: (erShiftCtx 1 Δ ++ e :: Γ)) (k + 1) =
          some (erShift 1 (Δ.length + 1) (erShift 1 0 v0))
        rw [erLookupValSucc]; rw [hb] at ih; rw [ih]
        exact congrArg some (erShiftShift 1 1 0 Δ.length (Nat.zero_le _) v0).symm
      | true =>
        have hb' : natBle (e0 :: Δ).length (k + 1) = true := hb
        rw [hb']
        change erLookupVal (erShiftEntry 1 Δ.length e0 :: (erShiftCtx 1 Δ ++ e :: Γ)) ((k + 1) + 1) =
          some (erShift 1 (Δ.length + 1) (erShift 1 0 v0))
        rw [erLookupValSucc]; rw [hb] at ih; rw [ih]
        exact congrArg some (erShiftShift 1 1 0 Δ.length (Nat.zero_le _) v0).symm

private theorem erLookupValShiftInsertInv (Γ : List ErCtxEntry) (e : ErCtxEntry) :
    ∀ (Δ : List ErCtxEntry) (k : Nat) (v : ErTm),
      erLookupVal (erShiftCtx 1 Δ ++ e :: Γ)
        (match natBle Δ.length k with | true => k + 1 | false => k) = some v →
      ∃ v₀, erLookupVal (Δ ++ Γ) k = some v₀ ∧ v = erShift 1 Δ.length v₀
  | [], k, v, h => by
    change erLookupVal (e :: Γ) (k + 1) = some v at h
    rw [erLookupValSucc] at h
    cases hl : erLookupVal Γ k with
    | none => rw [hl] at h; cases h
    | some v0 =>
      rw [hl] at h
      exact ⟨v0, hl, (Option.some.inj h).symm⟩
  | .bind :: _, 0, _, h => by cases h
  | .defn v0 :: Δ, 0, v, h => by
    cases Option.some.inj h
    exact ⟨erShift 1 0 v0, rfl, (erShiftShift 1 1 0 Δ.length (Nat.zero_le _) v0).symm⟩
  | e0 :: Δ, k + 1, v, h => by
    cases hb : natBle Δ.length k with
    | false =>
      have hb' : natBle (e0 :: Δ).length (k + 1) = false := hb
      rw [hb'] at h
      change erLookupVal (erShiftEntry 1 Δ.length e0 :: (erShiftCtx 1 Δ ++ e :: Γ)) (k + 1) = some v at h
      rw [erLookupValSucc] at h
      cases hl : erLookupVal (erShiftCtx 1 Δ ++ e :: Γ) k with
      | none => rw [hl] at h; cases h
      | some v1 =>
        rw [hl] at h
        have hv1 : erShift 1 0 v1 = v := Option.some.inj h
        have ⟨v0, hv0, heq⟩ := erLookupValShiftInsertInv Γ e Δ k v1 (by rw [hb]; exact hl)
        refine ⟨erShift 1 0 v0, ?_, ?_⟩
        · change erLookupVal (e0 :: (Δ ++ Γ)) (k + 1) = some (erShift 1 0 v0)
          rw [erLookupValSucc, hv0]; rfl
        · exact (hv1.symm.trans (congrArg (erShift 1 0) heq)).trans
            (erShiftShift 1 1 0 Δ.length (Nat.zero_le _) v0).symm
    | true =>
      have hb' : natBle (e0 :: Δ).length (k + 1) = true := hb
      rw [hb'] at h
      change erLookupVal (erShiftEntry 1 Δ.length e0 :: (erShiftCtx 1 Δ ++ e :: Γ)) ((k + 1) + 1) = some v at h
      rw [erLookupValSucc] at h
      cases hl : erLookupVal (erShiftCtx 1 Δ ++ e :: Γ) (k + 1) with
      | none => rw [hl] at h; cases h
      | some v1 =>
        rw [hl] at h
        have hv1 : erShift 1 0 v1 = v := Option.some.inj h
        have ⟨v0, hv0, heq⟩ := erLookupValShiftInsertInv Γ e Δ k v1 (by rw [hb]; exact hl)
        refine ⟨erShift 1 0 v0, ?_, ?_⟩
        · change erLookupVal (e0 :: (Δ ++ Γ)) (k + 1) = some (erShift 1 0 v0)
          rw [erLookupValSucc, hv0]; rfl
        · exact (hv1.symm.trans (congrArg (erShift 1 0) heq)).trans
            (erShiftShift 1 1 0 Δ.length (Nat.zero_le _) v0).symm

private theorem erInstUnivClosed (sub : Nat → XingLevel) :
    ∀ (bound : Nat) (t : ErTm), erIsClosedAt bound t = true → erIsClosedAt bound (erInstUniv sub t) = true
  | _, .var _, h => h
  | _, .sort _, _ => rfl
  | _, .const _ _, _ => rfl
  | _, .ind _ _, _ => rfl
  | _, .ctor _ _ _, _ => rfl
  | _, .recTm _ _, _ => rfl
  | bound, .pi d c, h =>
    have ⟨hd, hc⟩ := boolAndTrue h
    boolAndIntro (erInstUnivClosed sub bound d hd) (erInstUnivClosed sub (bound + 1) c hc)
  | bound, .lam b, h => erInstUnivClosed sub (bound + 1) b h
  | bound, .app f a, h =>
    have ⟨hf, ha⟩ := boolAndTrue h
    boolAndIntro (erInstUnivClosed sub bound f hf) (erInstUnivClosed sub bound a ha)
  | bound, .letBind t v b, h =>
    have ⟨h1, hb⟩ := boolAndTrue h
    have ⟨ht, hv⟩ := boolAndTrue h1
    boolAndIntro (boolAndIntro (erInstUnivClosed sub bound t ht) (erInstUnivClosed sub bound v hv))
      (erInstUnivClosed sub (bound + 1) b hb)
  | bound, .fix t b, h =>
    have ⟨ht, hb⟩ := boolAndTrue h
    boolAndIntro (erInstUnivClosed sub bound t ht) (erInstUnivClosed sub (bound + 1) b hb)

/-- Closedness of transparent constant bodies (`DSig.unfoldOf`). -/
def DescSigUnfoldClosed (sig : DSig) : Prop :=
  ∀ id body, sig.unfoldOf id = some body → isClosedAt 0 body = true

theorem descSigWfUnfoldClosed {env : DescIndEnv} {sig : DSig} (hsig : DescSigWf env sig) :
    DescSigUnfoldClosed sig := by
  intro id body hu
  unfold DSig.unfoldOf at hu
  cases hh : sig.isHidden id with
  | true => rw [hh] at hu; cases hu
  | false => rw [hh] at hu; exact hsig.closedDef id body hu

mutual
  theorem erParStepShiftAux {env : DescIndEnv} {sig : DSig}
      (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env) :
      ∀ {Γ₁ : List ErCtxEntry} {t u : ErTm}, ErParStep env sig Γ₁ t u →
        ∀ (Δ Γ : List ErCtxEntry) (e : ErCtxEntry), Γ₁ = Δ ++ Γ →
        ErParStep env sig (erShiftCtx 1 Δ ++ e :: Γ) (erShift 1 Δ.length t) (erShift 1 Δ.length u)
    | _, _, _, .var _ k, Δ, Γ, e, _ => by
      show ErParStep env sig (erShiftCtx 1 Δ ++ e :: Γ)
        (match natBle Δ.length k with | true => ErTm.var (k + 1) | false => ErTm.var k)
        (match natBle Δ.length k with | true => ErTm.var (k + 1) | false => ErTm.var k)
      cases natBle Δ.length k <;> exact .var _ _
    | _, _, _, .deltaLocal _ k v v' hl hv, Δ, Γ, e, hctx => by
      have hv' := erParStepShiftAux hc he hv Δ Γ e hctx
      rw [hctx] at hl
      have hl' := erLookupValShiftInsert Γ e Δ k v hl
      show ErParStep env sig (erShiftCtx 1 Δ ++ e :: Γ)
        (match natBle Δ.length k with | true => ErTm.var (k + 1) | false => ErTm.var k)
        (erShift 1 Δ.length v')
      cases hb : natBle Δ.length k with
      | false =>
        rw [hb] at hl'
        exact .deltaLocal _ k _ _ hl' hv'
      | true =>
        rw [hb] at hl'
        exact .deltaLocal _ (k + 1) _ _ hl' hv'
    | _, _, _, .sort _ l, Δ, Γ, e, _ => .sort _ l
    | _, _, _, .const _ id ls, Δ, Γ, e, _ => .const _ id ls
    | _, _, _, .deltaConst _ id ls body hu hlen, Δ, Γ, e, _ => by
      have hcl := erInstUnivClosed (levelAt ls) 0 (erase body) (eraseIsClosedAt 0 body (hc id body hu))
      have hsh := erShiftClosedEq 1 Δ.length _ (erIsClosedAtMono (Nat.zero_le _) _ hcl)
      rw [hsh]
      exact .deltaConst _ id ls body hu hlen
    | _, _, _, .ind _ tag ls, _, _, _, _ => .ind _ tag ls
    | _, _, _, .ctor _ tag ci ls, _, _, _, _ => .ctor _ tag ci ls
    | _, _, _, .recTm _ tag ls, _, _, _, _ => .recTm _ tag ls
    | _, _, _, .pi ha hb, Δ, Γ, e, hctx =>
      .pi (erParStepShiftAux hc he ha Δ Γ e hctx)
        (erParStepShiftAux hc he hb (.bind :: Δ) Γ e (congrArg (List.cons .bind) hctx))
    | _, _, _, .lam hb, Δ, Γ, e, hctx =>
      .lam (erParStepShiftAux hc he hb (.bind :: Δ) Γ e (congrArg (List.cons .bind) hctx))
    | _, _, _, .app hf ha, Δ, Γ, e, hctx =>
      .app (erParStepShiftAux hc he hf Δ Γ e hctx) (erParStepShiftAux hc he ha Δ Γ e hctx)
    | _, _, _, .letBind ht hv hb, Δ, Γ, e, hctx =>
      .letBind (erParStepShiftAux hc he ht Δ Γ e hctx)
        (erParStepShiftAux hc he hv Δ Γ e hctx)
        (erParStepShiftAux hc he hb (.defn _ :: Δ) Γ e (congrArg (List.cons _) hctx))
    | _, _, _, .fix ht hb, Δ, Γ, e, hctx =>
      .fix (erParStepShiftAux hc he ht Δ Γ e hctx)
        (erParStepShiftAux hc he hb (.bind :: Δ) Γ e (congrArg (List.cons .bind) hctx))
    | _, _, _, .beta hb ha, Δ, Γ, e, hctx => by
      unfold erSubstTop
      rw [erShiftSubstGe 1 Δ.length 0 (Nat.zero_le _) _ _]
      exact .beta (erParStepShiftAux hc he hb (.bind :: Δ) Γ e (congrArg (List.cons .bind) hctx))
        (erParStepShiftAux hc he ha Δ Γ e hctx)
    | _, _, _, .zeta hv hb, Δ, Γ, e, hctx => by
      unfold erSubstTop
      rw [erShiftSubstGe 1 Δ.length 0 (Nat.zero_le _) _ _]
      exact .zeta (erParStepShiftAux hc he hv Δ Γ e hctx)
        (erParStepShiftAux hc he hb (.defn _ :: Δ) Γ e (congrArg (List.cons _) hctx))
    | _, _, _, .eta (e := e0) he0, Δ, Γ, e, hctx => by
      change ErParStep env sig (erShiftCtx 1 Δ ++ e :: Γ)
        (.lam (.app (erShift 1 (Δ.length + 1) (erShift 1 0 e0)) (erShift 1 (Δ.length + 1) (.var 0))))
        (erShift 1 Δ.length _)
      rw [erShiftShift 1 1 0 Δ.length (Nat.zero_le _) e0]
      exact .eta (erParStepShiftAux hc he he0 Δ Γ e hctx)
    | _, _, _, .iota tag ci d c recLvls clvls hd hget hplen hmlen hilen hcplen hflen hp hm hmins hfs,
      Δ, Γ, e, hctx => by
      have hwf := he tag d hd
      rw [erShiftAppList, erShiftListAppend, erShiftListAppend, erShiftListAppend, erShiftListAppend]
      change ErParStep env sig (erShiftCtx 1 Δ ++ e :: Γ)
        (erAppList (.recTm tag recLvls)
          (erShiftList 1 Δ.length _ ++ [erShift 1 Δ.length _] ++ erShiftList 1 Δ.length _ ++
            erShiftList 1 Δ.length _ ++
            [erShift 1 Δ.length (erAppList (.ctor tag ci clvls) (_ ++ _))]))
        (erShift 1 Δ.length (erIotaRhs tag ci d c recLvls _ _ _ _))
      rw [erShiftAppList, erShiftListAppend,
          erShiftIotaRhs hwf hget recLvls _ _ _ _
            ((erParStepListLen hp).symm.trans hplen)
            ((erParStepListLen hfs).symm.trans hflen) 1 Δ.length]
      exact .iota tag ci d c recLvls clvls hd hget
        ((erShiftListLen 1 Δ.length _).trans hplen)
        ((erShiftListLen 1 Δ.length _).trans hmlen)
        ((erShiftListLen 1 Δ.length _).trans hilen)
        ((erShiftListLen 1 Δ.length _).trans hcplen)
        ((erShiftListLen 1 Δ.length _).trans hflen)
        (erParStepListShiftAux hc he hp Δ Γ e hctx)
        (erParStepShiftAux hc he hm Δ Γ e hctx)
        (erParStepListShiftAux hc he hmins Δ Γ e hctx)
        (erParStepListShiftAux hc he hfs Δ Γ e hctx)

  theorem erParStepListShiftAux {env : DescIndEnv} {sig : DSig}
      (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env) :
      ∀ {Γ₁ : List ErCtxEntry} {xs ys : List ErTm}, ErParStepList env sig Γ₁ xs ys →
        ∀ (Δ Γ : List ErCtxEntry) (e : ErCtxEntry), Γ₁ = Δ ++ Γ →
        ErParStepList env sig (erShiftCtx 1 Δ ++ e :: Γ) (erShiftList 1 Δ.length xs) (erShiftList 1 Δ.length ys)
    | _, _, _, .nil _, _, _, _, _ => .nil _
    | _, _, _, .cons hx hxs, Δ, Γ, e, hctx =>
      .cons (erParStepShiftAux hc he hx Δ Γ e hctx) (erParStepListShiftAux hc he hxs Δ Γ e hctx)
end

theorem erParStepShiftHead {env : DescIndEnv} {sig : DSig}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    (Γ : List ErCtxEntry) (e : ErCtxEntry) {t u : ErTm} (h : ErParStep env sig Γ t u) :
    ErParStep env sig (e :: Γ) (erShift 1 0 t) (erShift 1 0 u) :=
  erParStepShiftAux hc he h [] Γ e rfl

private theorem erParStepShiftMany {env : DescIndEnv} {sig : DSig}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env) :
    ∀ (k : Nat) {Γ : List ErCtxEntry} {t u : ErTm},
      ErParStep env sig Γ t u →
      ErParStep env sig (List.replicate k .bind ++ Γ) (erShift k 0 t) (erShift k 0 u)
  | 0, _, _, _, h => by
    change ErParStep env sig _ (erShift 0 0 _) (erShift 0 0 _)
    rw [erShiftZero, erShiftZero]; exact h
  | k + 1, Γ, t, u, h => by
    have ih := erParStepShiftMany hc he k h
    have hs := erParStepShiftHead hc he (List.replicate k .bind ++ Γ) .bind ih
    rw [erShiftAdd k 1 0 t, erShiftAdd k 1 0 u] at hs
    exact hs

private theorem erParStepMkLams {env : DescIndEnv} {sig : DSig} :
    ∀ (k : Nat) {Γ : List ErCtxEntry} {b b' : ErTm},
      ErParStep env sig (List.replicate k .bind ++ Γ) b b' →
      ErParStep env sig Γ (erMkLams k b) (erMkLams k b')
  | 0, _, _, _, h => h
  | k + 1, Γ, b, b', h => by
    have hrep : List.replicate (k + 1) ErCtxEntry.bind ++ Γ =
        List.replicate k ErCtxEntry.bind ++ (.bind :: Γ) := by
      have aux : ∀ n : Nat, List.replicate (n + 1) ErCtxEntry.bind ++ Γ =
          List.replicate n ErCtxEntry.bind ++ (.bind :: Γ) := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => exact congrArg (List.cons .bind) ih
      exact aux k
    rw [hrep] at h
    exact .lam (erParStepMkLams k h)

/-! ### `erShift 1 c` Injectivity and Shift-Inversion for `ErParStep` -/

theorem erShift1Inj {c : Nat} {a b : ErTm} (h : erShift 1 c a = erShift 1 c b) : a = b := by
  have h1 := congrArg (erUnshift c) h
  rw [erUnshiftShift, erUnshiftShift] at h1
  exact h1

private theorem erFreeAtShiftGt : ∀ (c : Nat) (e : ErTm), erFreeAt 0 (erShift 1 (c + 1) e) = erFreeAt 0 e
  | c, .var k => by
    cases hb : natBle (c + 1) k
    · show erFreeAt 0 (match natBle (c + 1) k with | true => ErTm.var (k + 1) | false => ErTm.var k) = natEqBool k 0
      rw [hb]; rfl
    · have hle : c + 1 ≤ k := natBleTrueLe hb
      have hk0 : natEqBool k 0 = false := by cases k with | zero => exact absurd hle (Nat.not_succ_le_zero c) | succ _ => rfl
      show erFreeAt 0 (match natBle (c + 1) k with | true => ErTm.var (k + 1) | false => ErTm.var k) = natEqBool k 0
      rw [hb, hk0]; rfl
  | _, .sort _ => rfl
  | _, .const _ _ => rfl
  | _, .ind _ _ => rfl
  | c, .pi d b => by
    change (erFreeAt 0 (erShift 1 (c + 1) d) || erFreeAt 1 (erShift 1 (c + 2) b)) = (erFreeAt 0 d || erFreeAt 1 b)
    have aux : ∀ (j c' : Nat) (u : ErTm), j < c' → erFreeAt j (erShift 1 c' u) = erFreeAt j u := by
      intro j c' u
      induction u generalizing j c' with
      | var k =>
        intro hlt
        cases hb : natBle c' k
        · show erFreeAt j (match natBle c' k with | true => ErTm.var (k + 1) | false => ErTm.var k) = natEqBool k j
          rw [hb]; rfl
        · have hle := natBleTrueLe hb
          have hne1 : natEqBool (k + 1) j = false := by
            cases he : natEqBool (k + 1) j with
            | false => rfl
            | true =>
              have hj := natEqBoolTrue he
              exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt hlt) hle)) (hj ▸ Nat.le_refl _)) (Nat.lt_irrefl _)
          have hne2 : natEqBool k j = false := by
            cases he : natEqBool k j with
            | false => rfl
            | true =>
              have hj := natEqBoolTrue he
              exact absurd (Nat.lt_of_lt_of_le hlt (hj ▸ hle)) (Nat.lt_irrefl _)
          show erFreeAt j (match natBle c' k with | true => ErTm.var (k + 1) | false => ErTm.var k) = natEqBool k j
          rw [hb]; exact hne1.trans hne2.symm
      | sort _ | const _ _ | ind _ _ | ctor _ _ _ | recTm _ _ => intro _; rfl
      | pi d' b' ihd ihb =>
        intro hlt
        exact congr2 (· || ·) (ihd j c' hlt) (ihb (j + 1) (c' + 1) (Nat.succ_lt_succ hlt))
      | lam b' ihb => intro hlt; exact ihb (j + 1) (c' + 1) (Nat.succ_lt_succ hlt)
      | app f' a' ihf iha => intro hlt; exact congr2 (· || ·) (ihf j c' hlt) (iha j c' hlt)
      | letBind t' v' b' iht ihv ihb =>
        intro hlt
        exact congr2 (· || ·) (congr2 (· || ·) (iht j c' hlt) (ihv j c' hlt))
          (ihb (j + 1) (c' + 1) (Nat.succ_lt_succ hlt))
      | fix t' b' iht ihb =>
        intro hlt
        exact congr2 (· || ·) (iht j c' hlt) (ihb (j + 1) (c' + 1) (Nat.succ_lt_succ hlt))
    exact congr2 (· || ·) (erFreeAtShiftGt c d) (aux 1 (c + 2) b (Nat.succ_lt_succ (Nat.succ_pos c)))
  | c, .lam b => by
    have aux : ∀ (j c' : Nat) (u : ErTm), j < c' → erFreeAt j (erShift 1 c' u) = erFreeAt j u := by
      intro j c' u
      induction u generalizing j c' with
      | var k =>
        intro hlt
        cases hb : natBle c' k
        · show erFreeAt j (match natBle c' k with | true => ErTm.var (k + 1) | false => ErTm.var k) = natEqBool k j
          rw [hb]; rfl
        · have hle := natBleTrueLe hb
          have hne1 : natEqBool (k + 1) j = false := by
            cases he : natEqBool (k + 1) j with
            | false => rfl
            | true =>
              have hj := natEqBoolTrue he
              exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt hlt) hle)) (hj ▸ Nat.le_refl _)) (Nat.lt_irrefl _)
          have hne2 : natEqBool k j = false := by
            cases he : natEqBool k j with
            | false => rfl
            | true =>
              have hj := natEqBoolTrue he
              exact absurd (Nat.lt_of_lt_of_le hlt (hj ▸ hle)) (Nat.lt_irrefl _)
          show erFreeAt j (match natBle c' k with | true => ErTm.var (k + 1) | false => ErTm.var k) = natEqBool k j
          rw [hb]; exact hne1.trans hne2.symm
      | sort _ | const _ _ | ind _ _ | ctor _ _ _ | recTm _ _ => intro _; rfl
      | pi d' b' ihd ihb => intro hlt; exact congr2 (· || ·) (ihd j c' hlt) (ihb (j + 1) (c' + 1) (Nat.succ_lt_succ hlt))
      | lam b' ihb => intro hlt; exact ihb (j + 1) (c' + 1) (Nat.succ_lt_succ hlt)
      | app f' a' ihf iha => intro hlt; exact congr2 (· || ·) (ihf j c' hlt) (iha j c' hlt)
      | letBind t' v' b' iht ihv ihb =>
        intro hlt
        exact congr2 (· || ·) (congr2 (· || ·) (iht j c' hlt) (ihv j c' hlt))
          (ihb (j + 1) (c' + 1) (Nat.succ_lt_succ hlt))
      | fix t' b' iht ihb => intro hlt; exact congr2 (· || ·) (iht j c' hlt) (ihb (j + 1) (c' + 1) (Nat.succ_lt_succ hlt))
    exact aux 1 (c + 2) b (Nat.succ_lt_succ (Nat.succ_pos c))
  | c, .app f a => congr2 (· || ·) (erFreeAtShiftGt c f) (erFreeAtShiftGt c a)
  | c, .letBind t v b => by
    have aux : ∀ (j c' : Nat) (u : ErTm), j < c' → erFreeAt j (erShift 1 c' u) = erFreeAt j u := by
      intro j c' u
      induction u generalizing j c' with
      | var k =>
        intro hlt
        cases hb : natBle c' k
        · show erFreeAt j (match natBle c' k with | true => ErTm.var (k + 1) | false => ErTm.var k) = natEqBool k j
          rw [hb]; rfl
        · have hle := natBleTrueLe hb
          have hne1 : natEqBool (k + 1) j = false := by
            cases he : natEqBool (k + 1) j with
            | false => rfl
            | true =>
              have hj := natEqBoolTrue he
              exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt hlt) hle)) (hj ▸ Nat.le_refl _)) (Nat.lt_irrefl _)
          have hne2 : natEqBool k j = false := by
            cases he : natEqBool k j with
            | false => rfl
            | true =>
              have hj := natEqBoolTrue he
              exact absurd (Nat.lt_of_lt_of_le hlt (hj ▸ hle)) (Nat.lt_irrefl _)
          show erFreeAt j (match natBle c' k with | true => ErTm.var (k + 1) | false => ErTm.var k) = natEqBool k j
          rw [hb]; exact hne1.trans hne2.symm
      | sort _ | const _ _ | ind _ _ | ctor _ _ _ | recTm _ _ => intro _; rfl
      | pi d' b' ihd ihb => intro hlt; exact congr2 (· || ·) (ihd j c' hlt) (ihb (j + 1) (c' + 1) (Nat.succ_lt_succ hlt))
      | lam b' ihb => intro hlt; exact ihb (j + 1) (c' + 1) (Nat.succ_lt_succ hlt)
      | app f' a' ihf iha => intro hlt; exact congr2 (· || ·) (ihf j c' hlt) (iha j c' hlt)
      | letBind t' v' b' iht ihv ihb =>
        intro hlt
        exact congr2 (· || ·) (congr2 (· || ·) (iht j c' hlt) (ihv j c' hlt))
          (ihb (j + 1) (c' + 1) (Nat.succ_lt_succ hlt))
      | fix t' b' iht ihb => intro hlt; exact congr2 (· || ·) (iht j c' hlt) (ihb (j + 1) (c' + 1) (Nat.succ_lt_succ hlt))
    exact congr2 (· || ·) (congr2 (· || ·) (erFreeAtShiftGt c t) (erFreeAtShiftGt c v))
      (aux 1 (c + 2) b (Nat.succ_lt_succ (Nat.succ_pos c)))
  | c, .fix t b => by
    have aux : ∀ (j c' : Nat) (u : ErTm), j < c' → erFreeAt j (erShift 1 c' u) = erFreeAt j u := by
      intro j c' u
      induction u generalizing j c' with
      | var k =>
        intro hlt
        cases hb : natBle c' k
        · show erFreeAt j (match natBle c' k with | true => ErTm.var (k + 1) | false => ErTm.var k) = natEqBool k j
          rw [hb]; rfl
        · have hle := natBleTrueLe hb
          have hne1 : natEqBool (k + 1) j = false := by
            cases he : natEqBool (k + 1) j with
            | false => rfl
            | true =>
              have hj := natEqBoolTrue he
              exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt hlt) hle)) (hj ▸ Nat.le_refl _)) (Nat.lt_irrefl _)
          have hne2 : natEqBool k j = false := by
            cases he : natEqBool k j with
            | false => rfl
            | true =>
              have hj := natEqBoolTrue he
              exact absurd (Nat.lt_of_lt_of_le hlt (hj ▸ hle)) (Nat.lt_irrefl _)
          show erFreeAt j (match natBle c' k with | true => ErTm.var (k + 1) | false => ErTm.var k) = natEqBool k j
          rw [hb]; exact hne1.trans hne2.symm
      | sort _ | const _ _ | ind _ _ | ctor _ _ _ | recTm _ _ => intro _; rfl
      | pi d' b' ihd ihb => intro hlt; exact congr2 (· || ·) (ihd j c' hlt) (ihb (j + 1) (c' + 1) (Nat.succ_lt_succ hlt))
      | lam b' ihb => intro hlt; exact ihb (j + 1) (c' + 1) (Nat.succ_lt_succ hlt)
      | app f' a' ihf iha => intro hlt; exact congr2 (· || ·) (ihf j c' hlt) (iha j c' hlt)
      | letBind t' v' b' iht ihv ihb =>
        intro hlt
        exact congr2 (· || ·) (congr2 (· || ·) (iht j c' hlt) (ihv j c' hlt))
          (ihb (j + 1) (c' + 1) (Nat.succ_lt_succ hlt))
      | fix t' b' iht ihb => intro hlt; exact congr2 (· || ·) (iht j c' hlt) (ihb (j + 1) (c' + 1) (Nat.succ_lt_succ hlt))
    exact congr2 (· || ·) (erFreeAtShiftGt c t) (aux 1 (c + 2) b (Nat.succ_lt_succ (Nat.succ_pos c)))
  | _, .ctor _ _ _ => rfl
  | _, .recTm _ _ => rfl

private theorem erShift1EqLam {c : Nat} {t b : ErTm} (h : erShift 1 c t = .lam b) :
    ∃ b₀, t = .lam b₀ ∧ b = erShift 1 (c + 1) b₀ := by
  cases t with
  | lam b₀ => exact ⟨b₀, rfl, (erLamInj h).symm⟩
  | var k =>
    cases hb : natBle c k <;> (change (match natBle c k with | true => ErTm.var (k + 1) | false => ErTm.var k) = .lam b at h; rw [hb] at h; cases h)
  | sort _ | const _ _ | ind _ _ | pi _ _ | app _ _ | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ =>
    cases h

private theorem erShift1EqApp {c : Nat} {t f a : ErTm} (h : erShift 1 c t = .app f a) :
    ∃ f₀ a₀, t = .app f₀ a₀ ∧ f = erShift 1 c f₀ ∧ a = erShift 1 c a₀ := by
  cases t with
  | app f₀ a₀ =>
    have ⟨hf, ha⟩ := erAppInj h
    exact ⟨f₀, a₀, rfl, hf.symm, ha.symm⟩
  | var k =>
    cases hb : natBle c k <;> (change (match natBle c k with | true => ErTm.var (k + 1) | false => ErTm.var k) = .app f a at h; rw [hb] at h; cases h)
  | sort _ | const _ _ | ind _ _ | pi _ _ | lam _ | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ =>
    cases h

private theorem erShift1EqVar0 {c : Nat} {t : ErTm} (h : erShift 1 (c + 1) t = .var 0) :
    t = .var 0 := by
  cases t with
  | var k =>
    cases hb : natBle (c + 1) k
    · change (match natBle (c + 1) k with | true => ErTm.var (k + 1) | false => ErTm.var k) = .var 0 at h
      rw [hb] at h; exact h
    · change (match natBle (c + 1) k with | true => ErTm.var (k + 1) | false => ErTm.var k) = .var 0 at h
      rw [hb] at h; cases erVarInj h
  | sort _ | const _ _ | ind _ _ | pi _ _ | lam _ | app _ _ | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ =>
    cases h

private theorem erShift1EqAppList {c : Nat} :
    ∀ {xs : List ErTm} {h t : ErTm}, erShift 1 c t = erAppList h xs →
      ∃ h₀ xs₀, t = erAppList h₀ xs₀ ∧ h = erShift 1 c h₀ ∧ xs = erShiftList 1 c xs₀
  | [], h, t, heq => ⟨t, [], rfl, heq.symm, rfl⟩
  | x :: xs, h, t, heq => by
    have ⟨h1, xs1, ht, hh1, hxs1⟩ := erShift1EqAppList (xs := xs) (h := .app h x) (t := t) heq
    have ⟨h₀, x₀, hh1eq, hh, hx⟩ := erShift1EqApp hh1.symm
    subst hh1eq
    exact ⟨h₀, x₀ :: xs1, ht, hh, congr2 List.cons hx hxs1⟩

private theorem erShift1EqRecTm {c tag : Nat} {ls : List XingLevel} {t : ErTm}
    (h : erShift 1 c t = .recTm tag ls) : t = .recTm tag ls := by
  cases t with
  | recTm _ _ => exact h
  | var k =>
    cases hb : natBle c k <;> (change (match natBle c k with | true => ErTm.var (k + 1) | false => ErTm.var k) = .recTm tag ls at h; rw [hb] at h; cases h)
  | sort _ | const _ _ | ind _ _ | pi _ _ | lam _ | app _ _ | letBind _ _ _ | fix _ _ | ctor _ _ _ => cases h

private theorem erShift1EqCtor {c tag ci : Nat} {ls : List XingLevel} {t : ErTm}
    (h : erShift 1 c t = .ctor tag ci ls) : t = .ctor tag ci ls := by
  cases t with
  | ctor _ _ _ => exact h
  | var k =>
    cases hb : natBle c k <;> (change (match natBle c k with | true => ErTm.var (k + 1) | false => ErTm.var k) = .ctor tag ci ls at h; rw [hb] at h; cases h)
  | sort _ | const _ _ | ind _ _ | pi _ _ | lam _ | app _ _ | letBind _ _ _ | fix _ _ | recTm _ _ => cases h

private theorem erShiftListEqAppend {c : Nat} :
    ∀ {xs ys zs : List ErTm}, erShiftList 1 c zs = xs ++ ys →
      ∃ zs₁ zs₂, zs = zs₁ ++ zs₂ ∧ xs = erShiftList 1 c zs₁ ∧ ys = erShiftList 1 c zs₂
  | [], ys, zs, h => ⟨[], zs, rfl, rfl, h.symm⟩
  | x :: xs, ys, [], h => by cases h
  | x :: xs, ys, z :: zs, h => by
    have ⟨hx, hrest⟩ := List.cons.inj h
    have ⟨zs₁, zs₂, hzs, hxs, hys⟩ := erShiftListEqAppend hrest
    exact ⟨z :: zs₁, zs₂, congrArg (List.cons z) hzs, congr2 List.cons hx.symm hxs, hys⟩

private theorem erShiftListEqSingleton {c : Nat} {x : ErTm} :
    ∀ {zs : List ErTm}, erShiftList 1 c zs = [x] → ∃ z, zs = [z] ∧ x = erShift 1 c z
  | [], h => by cases h
  | [z], h => ⟨z, rfl, (List.cons.inj h).1.symm⟩
  | _ :: _ :: _, h => by cases (List.cons.inj h).2

/-! ### Substitution Lemma for `ErParStep` -/

def ErEntrySubstMatch (e : ErCtxEntry) (s : ErTm) : Prop :=
  match e with
  | .bind => True
  | .defn v => v = s

private theorem erLookupValSubstLt (Γ : List ErCtxEntry) (e : ErCtxEntry) (s : ErTm) :
    ∀ (Δ : List ErCtxEntry) (k : Nat) (v : ErTm),
      k < Δ.length →
      erLookupVal (Δ ++ e :: Γ) k = some v →
      erLookupVal (erSubstCtx s Δ ++ Γ) k = some (erSubstAt Δ.length (erShift Δ.length 0 s) v)
  | [], _, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | .bind :: _, 0, _, _, h => by cases h
  | .defn v0 :: Δ, 0, v, _, h => by
    cases Option.some.inj h
    change some (erShift 1 0 (erSubstAt Δ.length (erShift Δ.length 0 s) v0)) =
      some (erSubstAt (Δ.length + 1) (erShift (Δ.length + 1) 0 s) (erShift 1 0 v0))
    rw [erShiftSubstLe 1 0 Δ.length (Nat.zero_le _) (erShift Δ.length 0 s) v0, erShiftAdd Δ.length 1 0 s]
  | e0 :: Δ, k + 1, v, hlt, h => by
    change erLookupVal (e0 :: (Δ ++ e :: Γ)) (k + 1) = some v at h
    rw [erLookupValSucc] at h
    cases hl : erLookupVal (Δ ++ e :: Γ) k with
    | none => rw [hl] at h; cases h
    | some v0 =>
      rw [hl] at h
      cases Option.some.inj h
      have ih := erLookupValSubstLt Γ e s Δ k v0 (Nat.lt_of_succ_lt_succ hlt) hl
      change erLookupVal (erSubstEntry Δ.length (erShift Δ.length 0 s) e0 :: (erSubstCtx s Δ ++ Γ)) (k + 1) =
        some (erSubstAt (Δ.length + 1) (erShift (Δ.length + 1) 0 s) (erShift 1 0 v0))
      rw [erLookupValSucc, ih]
      change some (erShift 1 0 (erSubstAt Δ.length (erShift Δ.length 0 s) v0)) = _
      rw [erShiftSubstLe 1 0 Δ.length (Nat.zero_le _) (erShift Δ.length 0 s) v0, erShiftAdd Δ.length 1 0 s]

private theorem erLookupValSubstEq (Γ : List ErCtxEntry) (e : ErCtxEntry) (s : ErTm)
    (hm : ErEntrySubstMatch e s) :
    ∀ (Δ : List ErCtxEntry) (v : ErTm),
      erLookupVal (Δ ++ e :: Γ) Δ.length = some v →
      v = erShift (Δ.length + 1) 0 s
  | [], v, h => by
    cases e with
    | bind => cases h
    | defn v0 => cases hm; cases Option.some.inj h; rfl
  | e0 :: Δ, v, h => by
    change erLookupVal (e0 :: (Δ ++ e :: Γ)) (Δ.length + 1) = some v at h
    rw [erLookupValSucc] at h
    cases hl : erLookupVal (Δ ++ e :: Γ) Δ.length with
    | none => rw [hl] at h; cases h
    | some v1 =>
      rw [hl] at h
      cases Option.some.inj h
      exact (congrArg (erShift 1 0) (erLookupValSubstEq Γ e s hm Δ v1 hl)).trans (erShiftAdd (Δ.length + 1) 1 0 s)

private theorem erLookupValSubstGt (Γ : List ErCtxEntry) (e : ErCtxEntry) (s : ErTm) :
    ∀ (Δ : List ErCtxEntry) (k : Nat) (v : ErTm),
      Δ.length < k →
      erLookupVal (Δ ++ e :: Γ) k = some v →
      erLookupVal (erSubstCtx s Δ ++ Γ) (k - 1) = some (erSubstAt Δ.length (erShift Δ.length 0 s) v)
  | [], 0, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | [], k + 1, v, _, h => by
    change erLookupVal (e :: Γ) (k + 1) = some v at h
    rw [erLookupValSucc] at h
    cases hl : erLookupVal Γ k with
    | none => rw [hl] at h; cases h
    | some v0 =>
      rw [hl] at h
      cases Option.some.inj h
      change erLookupVal Γ k = some (erSubstAt 0 (erShift 0 0 s) (erShift 1 0 v0))
      rw [erSubstShift 0 _ v0, hl]
  | _ :: _, 0, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | e0 :: Δ, k + 1, v, hlt, h => by
    have hk := Nat.lt_of_succ_lt_succ hlt
    have hkPos := Nat.lt_of_le_of_lt (Nat.zero_le _) hk
    change erLookupVal (e0 :: (Δ ++ e :: Γ)) (k + 1) = some v at h
    rw [erLookupValSucc] at h
    cases hl : erLookupVal (Δ ++ e :: Γ) k with
    | none => rw [hl] at h; cases h
    | some v0 =>
      rw [hl] at h
      cases Option.some.inj h
      have ih := erLookupValSubstGt Γ e s Δ k v0 hk hl
      cases k with
      | zero => exact absurd hkPos (Nat.lt_irrefl 0)
      | succ k' =>
        change erLookupVal (erSubstEntry Δ.length (erShift Δ.length 0 s) e0 :: (erSubstCtx s Δ ++ Γ)) (k' + 1) =
          some (erSubstAt (Δ.length + 1) (erShift (Δ.length + 1) 0 s) (erShift 1 0 v0))
        rw [erLookupValSucc]
        change erLookupVal (erSubstCtx s Δ ++ Γ) k' = some (erSubstAt Δ.length (erShift Δ.length 0 s) v0) at ih
        rw [ih]
        change some (erShift 1 0 (erSubstAt Δ.length (erShift Δ.length 0 s) v0)) = _
        rw [erShiftSubstLe 1 0 Δ.length (Nat.zero_le _) (erShift Δ.length 0 s) v0, erShiftAdd Δ.length 1 0 s]

private theorem erParStepShiftPrefix {env : DescIndEnv} {sig : DSig}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env) :
    ∀ (Δ : List ErCtxEntry) {Γ : List ErCtxEntry} {t u : ErTm},
      ErParStep env sig Γ t u →
      ErParStep env sig (Δ ++ Γ) (erShift Δ.length 0 t) (erShift Δ.length 0 u)
  | [], _, _, _, h => by
    change ErParStep env sig _ (erShift 0 0 _) (erShift 0 0 _)
    rw [erShiftZero, erShiftZero]; exact h
  | e :: Δ, Γ, t, u, h => by
    have ih := erParStepShiftPrefix hc he Δ h
    have hs := erParStepShiftHead hc he (Δ ++ Γ) e ih
    rw [erShiftAdd Δ.length 1 0 t, erShiftAdd Δ.length 1 0 u] at hs
    exact hs

private theorem erShift1AtLen (n : Nat) (s : ErTm) :
    erShift 1 n (erShift n 0 s) = erShift (n + 1) 0 s := by
  have h := erShiftShift n 1 0 0 (Nat.zero_le 0) s
  rw [Nat.zero_add] at h
  rw [h, erShiftAdd 1 n 0 s, Nat.add_comm 1 n]

private theorem erSubstShiftLen (n : Nat) (u s : ErTm) :
    erSubstAt n u (erShift (n + 1) 0 s) = erShift n 0 s := by
  rw [← erShift1AtLen n s]
  exact erSubstShift n u (erShift n 0 s)

mutual
  theorem erParStepSubstAux {env : DescIndEnv} {sig : DSig}
      (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
      {Γ : List ErCtxEntry} {s s' : ErTm} (hs : ErParStep env sig Γ s s') :
      ∀ {Γ₁ : List ErCtxEntry} {t u : ErTm}, ErParStep env sig Γ₁ t u →
        ∀ (Δ : List ErCtxEntry) (e : ErCtxEntry),
          Γ₁ = Δ ++ e :: Γ → ErEntrySubstMatch e s →
          ErParStep env sig (erSubstCtx s Δ ++ Γ)
            (erSubstAt Δ.length (erShift Δ.length 0 s) t)
            (erSubstAt Δ.length (erShift Δ.length 0 s') u)
    | _, _, _, .var _ k, Δ, _, _, _ => by
      change ErParStep env sig (erSubstCtx s Δ ++ Γ)
        (match natCmp k Δ.length with | .lt => .var k | .eq => erShift Δ.length 0 s | .gt => .var (k - 1))
        (match natCmp k Δ.length with | .lt => .var k | .eq => erShift Δ.length 0 s' | .gt => .var (k - 1))
      cases natCmp k Δ.length with
      | lt => exact .var _ k
      | eq =>
        have hp := erParStepShiftPrefix hc he (erSubstCtx s Δ) hs
        rw [erSubstCtxLen] at hp; exact hp
      | gt => exact .var _ (k - 1)
    | _, _, _, .deltaLocal _ k v v' hl hv, Δ, e, hctx, hm => by
      have ihv := erParStepSubstAux hc he hs hv Δ e hctx hm
      rw [hctx] at hl
      change ErParStep env sig (erSubstCtx s Δ ++ Γ)
        (match natCmp k Δ.length with | .lt => .var k | .eq => erShift Δ.length 0 s | .gt => .var (k - 1))
        (erSubstAt Δ.length (erShift Δ.length 0 s') v')
      cases hcmp : natCmp k Δ.length with
      | lt =>
        exact .deltaLocal _ k _ _ (erLookupValSubstLt Γ e s Δ k v (natCmpLtSpec hcmp) hl) ihv
      | eq =>
        have hk := natCmpEqSpec hcmp; subst hk
        have hveq := erLookupValSubstEq Γ e s hm Δ v hl
        rw [hveq, erSubstShiftLen] at ihv
        exact ihv
      | gt =>
        exact .deltaLocal _ (k - 1) _ _ (erLookupValSubstGt Γ e s Δ k v (natCmpGtSpec hcmp) hl) ihv
    | _, _, _, .sort _ l, _, _, _, _ => .sort _ l
    | _, _, _, .const _ id ls, _, _, _, _ => .const _ id ls
    | _, _, _, .deltaConst _ id ls body hu hlen, Δ, _, _, _ => by
      have hcl := erInstUnivClosed (levelAt ls) 0 (erase body) (eraseIsClosedAt 0 body (hc id body hu))
      have hsub := erSubstClosedEq (erShift Δ.length 0 s') Δ.length _ (erIsClosedAtMono (Nat.zero_le _) _ hcl)
      rw [hsub]
      exact .deltaConst _ id ls body hu hlen
    | _, _, _, .ind _ tag ls, _, _, _, _ => .ind _ tag ls
    | _, _, _, .ctor _ tag ci ls, _, _, _, _ => .ctor _ tag ci ls
    | _, _, _, .recTm _ tag ls, _, _, _, _ => .recTm _ tag ls
    | _, _, _, .pi ha hb, Δ, e, hctx, hm => by
      have iha := erParStepSubstAux hc he hs ha Δ e hctx hm
      have ihb := erParStepSubstAux hc he hs hb (.bind :: Δ) e (congrArg (List.cons .bind) hctx) hm
      change ErParStep env sig (erSubstCtx s Δ ++ Γ)
        (.pi _ (erSubstAt (Δ.length + 1) (erShift 1 0 (erShift Δ.length 0 s)) _))
        (.pi _ (erSubstAt (Δ.length + 1) (erShift 1 0 (erShift Δ.length 0 s')) _))
      rw [erShiftAdd Δ.length 1 0 s, erShiftAdd Δ.length 1 0 s']
      exact .pi iha ihb
    | _, _, _, .lam hb, Δ, e, hctx, hm => by
      have ihb := erParStepSubstAux hc he hs hb (.bind :: Δ) e (congrArg (List.cons .bind) hctx) hm
      change ErParStep env sig (erSubstCtx s Δ ++ Γ)
        (.lam (erSubstAt (Δ.length + 1) (erShift 1 0 (erShift Δ.length 0 s)) _))
        (.lam (erSubstAt (Δ.length + 1) (erShift 1 0 (erShift Δ.length 0 s')) _))
      rw [erShiftAdd Δ.length 1 0 s, erShiftAdd Δ.length 1 0 s']
      exact .lam ihb
    | _, _, _, .app hf ha, Δ, e, hctx, hm =>
      .app (erParStepSubstAux hc he hs hf Δ e hctx hm) (erParStepSubstAux hc he hs ha Δ e hctx hm)
    | _, _, _, .letBind ht hv hb, Δ, e, hctx, hm => by
      have iht := erParStepSubstAux hc he hs ht Δ e hctx hm
      have ihv := erParStepSubstAux hc he hs hv Δ e hctx hm
      have ihb := erParStepSubstAux hc he hs hb (.defn _ :: Δ) e (congrArg (List.cons _) hctx) hm
      change ErParStep env sig (erSubstCtx s Δ ++ Γ)
        (.letBind _ _ (erSubstAt (Δ.length + 1) (erShift 1 0 (erShift Δ.length 0 s)) _))
        (.letBind _ _ (erSubstAt (Δ.length + 1) (erShift 1 0 (erShift Δ.length 0 s')) _))
      rw [erShiftAdd Δ.length 1 0 s, erShiftAdd Δ.length 1 0 s']
      exact .letBind iht ihv ihb
    | _, _, _, .fix ht hb, Δ, e, hctx, hm => by
      have iht := erParStepSubstAux hc he hs ht Δ e hctx hm
      have ihb := erParStepSubstAux hc he hs hb (.bind :: Δ) e (congrArg (List.cons .bind) hctx) hm
      change ErParStep env sig (erSubstCtx s Δ ++ Γ)
        (.fix _ (erSubstAt (Δ.length + 1) (erShift 1 0 (erShift Δ.length 0 s)) _))
        (.fix _ (erSubstAt (Δ.length + 1) (erShift 1 0 (erShift Δ.length 0 s')) _))
      rw [erShiftAdd Δ.length 1 0 s, erShiftAdd Δ.length 1 0 s']
      exact .fix iht ihb
    | _, _, _, .beta hb ha, Δ, e, hctx, hm => by
      have ihb := erParStepSubstAux hc he hs hb (.bind :: Δ) e (congrArg (List.cons .bind) hctx) hm
      have iha := erParStepSubstAux hc he hs ha Δ e hctx hm
      unfold erSubstTop
      rw [erSubstComp 0 Δ.length (Nat.zero_le _) (erShift Δ.length 0 s') _ _]
      change ErParStep env sig (erSubstCtx s Δ ++ Γ)
        (.app (.lam (erSubstAt (Δ.length + 1) (erShift 1 0 (erShift Δ.length 0 s)) _)) _)
        (erSubstAt 0 _ (erSubstAt (Δ.length + 1) (erShift 1 0 (erShift Δ.length 0 s')) _))
      rw [erShiftAdd Δ.length 1 0 s, erShiftAdd Δ.length 1 0 s']
      exact .beta ihb iha
    | _, _, _, .zeta hv hb, Δ, e, hctx, hm => by
      have ihv := erParStepSubstAux hc he hs hv Δ e hctx hm
      have ihb := erParStepSubstAux hc he hs hb (.defn _ :: Δ) e (congrArg (List.cons _) hctx) hm
      unfold erSubstTop
      rw [erSubstComp 0 Δ.length (Nat.zero_le _) (erShift Δ.length 0 s') _ _]
      change ErParStep env sig (erSubstCtx s Δ ++ Γ)
        (.letBind _ _ (erSubstAt (Δ.length + 1) (erShift 1 0 (erShift Δ.length 0 s)) _))
        (erSubstAt 0 _ (erSubstAt (Δ.length + 1) (erShift 1 0 (erShift Δ.length 0 s')) _))
      rw [erShiftAdd Δ.length 1 0 s, erShiftAdd Δ.length 1 0 s']
      exact .zeta ihv ihb
    | _, _, _, .eta (e := e0) he0, Δ, e, hctx, hm => by
      have ihe0 := erParStepSubstAux hc he hs he0 Δ e hctx hm
      change ErParStep env sig (erSubstCtx s Δ ++ Γ)
        (.lam (.app (erSubstAt (Δ.length + 1) (erShift 1 0 (erShift Δ.length 0 s)) (erShift 1 0 e0)) (.var 0)))
        _
      rw [← erShiftSubstLe 1 0 Δ.length (Nat.zero_le _) (erShift Δ.length 0 s) e0]
      exact .eta ihe0
    | _, _, _, .iota tag ci d c recLvls clvls hd hget hplen hmlen hilen hcplen hflen hp hm0 hmins hfs,
      Δ, e, hctx, hm => by
      have hwf := he tag d hd
      rw [erSubstAppList, erSubstAtListAppend, erSubstAtListAppend, erSubstAtListAppend, erSubstAtListAppend]
      change ErParStep env sig (erSubstCtx s Δ ++ Γ)
        (erAppList (.recTm tag recLvls)
          (erSubstAtList Δ.length (erShift Δ.length 0 s) _ ++
           [erSubstAt Δ.length (erShift Δ.length 0 s) _] ++
           erSubstAtList Δ.length (erShift Δ.length 0 s) _ ++
           erSubstAtList Δ.length (erShift Δ.length 0 s) _ ++
           [erSubstAt Δ.length (erShift Δ.length 0 s) (erAppList (.ctor tag ci clvls) (_ ++ _))]))
        (erSubstAt Δ.length (erShift Δ.length 0 s') (erIotaRhs tag ci d c recLvls _ _ _ _))
      rw [erSubstAppList, erSubstAtListAppend,
          erSubstIotaRhs hwf hget recLvls _ _ _ _
            ((erParStepListLen hp).symm.trans hplen)
            ((erParStepListLen hfs).symm.trans hflen)
            Δ.length (erShift Δ.length 0 s')]
      exact .iota tag ci d c recLvls clvls hd hget
        ((erSubstAtListLen _ _ _).trans hplen)
        ((erSubstAtListLen _ _ _).trans hmlen)
        ((erSubstAtListLen _ _ _).trans hilen)
        ((erSubstAtListLen _ _ _).trans hcplen)
        ((erSubstAtListLen _ _ _).trans hflen)
        (erParStepListSubstAux hc he hs hp Δ e hctx hm)
        (erParStepSubstAux hc he hs hm0 Δ e hctx hm)
        (erParStepListSubstAux hc he hs hmins Δ e hctx hm)
        (erParStepListSubstAux hc he hs hfs Δ e hctx hm)

  theorem erParStepListSubstAux {env : DescIndEnv} {sig : DSig}
      (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
      {Γ : List ErCtxEntry} {s s' : ErTm} (hs : ErParStep env sig Γ s s') :
      ∀ {Γ₁ : List ErCtxEntry} {xs ys : List ErTm}, ErParStepList env sig Γ₁ xs ys →
        ∀ (Δ : List ErCtxEntry) (e : ErCtxEntry),
          Γ₁ = Δ ++ e :: Γ → ErEntrySubstMatch e s →
          ErParStepList env sig (erSubstCtx s Δ ++ Γ)
            (erSubstAtList Δ.length (erShift Δ.length 0 s) xs)
            (erSubstAtList Δ.length (erShift Δ.length 0 s') ys)
    | _, _, _, .nil _, _, _, _, _ => .nil _
    | _, _, _, .cons hx hxs, Δ, e, hctx, hm =>
      .cons (erParStepSubstAux hc he hs hx Δ e hctx hm)
        (erParStepListSubstAux hc he hs hxs Δ e hctx hm)
end

theorem erParStepSubstTopBind {env : DescIndEnv} {sig : DSig}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    {Γ : List ErCtxEntry} {b b' s s' : ErTm}
    (hb : ErParStep env sig (.bind :: Γ) b b') (hs : ErParStep env sig Γ s s') :
    ErParStep env sig Γ (erSubstTop s b) (erSubstTop s' b') := by
  have h := erParStepSubstAux hc he hs hb [] .bind rfl trivial
  change ErParStep env sig Γ (erSubstAt 0 (erShift 0 0 s) b) (erSubstAt 0 (erShift 0 0 s') b') at h
  rw [erShiftZero, erShiftZero] at h; exact h

theorem erParStepSubstTopDefn {env : DescIndEnv} {sig : DSig}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    {Γ : List ErCtxEntry} {b b' v v' : ErTm}
    (hb : ErParStep env sig (.defn v :: Γ) b b') (hv : ErParStep env sig Γ v v') :
    ErParStep env sig Γ (erSubstTop v b) (erSubstTop v' b') := by
  have h := erParStepSubstAux hc he hv hb [] (.defn v) rfl rfl
  change ErParStep env sig Γ (erSubstAt 0 (erShift 0 0 v) b) (erSubstAt 0 (erShift 0 0 v') b') at h
  rw [erShiftZero, erShiftZero] at h; exact h

private theorem erParStepSubstArgs {env : DescIndEnv} {sig : DSig}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    {Γ : List ErCtxEntry} :
    ∀ (k : Nat) {args args' : List ErTm},
      ErParStepList env sig Γ args args' →
      ∀ {t t' : ErTm},
        ErParStep env sig (List.replicate (k + args.length) .bind ++ Γ) t t' →
        ErParStep env sig (List.replicate k .bind ++ Γ)
          (erSubstArgs k args t) (erSubstArgs k args' t')
  | k, _, _, .nil _, _, _, ht => by
    change ErParStep env sig (List.replicate (k + 0) .bind ++ Γ) _ _ at ht
    rw [Nat.add_zero] at ht; exact ht
  | k, a :: as, a' :: as', .cons ha has, t, t', ht => by
    have hlen := erParStepListLen has
    have hrep : List.replicate (k + (as.length + 1)) ErCtxEntry.bind ++ Γ =
        List.replicate (k + as.length) ErCtxEntry.bind ++ (.bind :: Γ) := by
      have aux : ∀ n : Nat, List.replicate (n + 1) ErCtxEntry.bind ++ Γ =
          List.replicate n ErCtxEntry.bind ++ (.bind :: Γ) := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => exact congrArg (List.cons .bind) ih
      have h1 : k + (as.length + 1) = (k + as.length) + 1 := (Nat.add_assoc k as.length 1).symm
      rw [h1]; exact aux (k + as.length)
    change ErParStep env sig (List.replicate (k + (as.length + 1)) .bind ++ Γ) t t' at ht
    rw [hrep] at ht
    have hsub := erParStepSubstAux hc he ha ht (List.replicate (k + as.length) .bind) .bind rfl trivial
    have hctx : erSubstCtx a (List.replicate (k + as.length) .bind) = List.replicate (k + as.length) .bind := by
      have aux : ∀ n : Nat, erSubstCtx a (List.replicate n .bind) = List.replicate n .bind := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => exact congrArg (List.cons .bind) ih
      exact aux (k + as.length)
    have hrl : (List.replicate (k + as.length) ErCtxEntry.bind).length = k + as.length :=
      listLengthReplicate _ _
    rw [hctx, hrl] at hsub
    have hsub' := erParStepSubstArgs hc he k has hsub
    change ErParStep env sig (List.replicate k .bind ++ Γ)
      (erSubstArgs k as (erSubstAt (k + as.length) (erShift (k + as.length) 0 a) t))
      (erSubstArgs k as' (erSubstAt (k + as'.length) (erShift (k + as'.length) 0 a') t'))
    rw [← hlen]; exact hsub'

private theorem erParStepBuildIhs {env : DescIndEnv} {sig : DSig}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    {Γ : List ErCtxEntry} (lvls : List XingLevel)
    {recPrefix recPrefix' : ErTm} {params params' fields fields' : List ErTm}
    (hrp : ErParStep env sig Γ recPrefix recPrefix')
    (hp : ErParStepList env sig Γ params params')
    (hf : ErParStepList env sig Γ fields fields') :
    ∀ (j : Nat) (fs : List DescField),
      ErParStepList env sig Γ
        (erBuildIhs lvls recPrefix params fields j fs)
        (erBuildIhs lvls recPrefix' params' fields' j fs)
  | _, [] => .nil Γ
  | j, .plain _ _ :: fs => erParStepBuildIhs hc he lvls hrp hp hf (j + 1) fs
  | j, .recField binders retIndices :: fs => by
    unfold erBuildIhs erMkIhValue
    have hpref : ErParStepList env sig Γ (params ++ listTake j fields) (params' ++ listTake j fields') :=
      erParStepListAppend hp (erParStepListTake j hf)
    have hrIdxs : ErParStepList env sig (List.replicate binders.length .bind ++ Γ)
        ((eraseList (instUnivList (levelAt lvls) retIndices)).map
          (erSubstArgs binders.length (params ++ listTake j fields)))
        ((eraseList (instUnivList (levelAt lvls) retIndices)).map
          (erSubstArgs binders.length (params' ++ listTake j fields'))) := by
      have aux : ∀ rs : List ErTm,
          ErParStepList env sig (List.replicate binders.length .bind ++ Γ)
            (rs.map (erSubstArgs binders.length (params ++ listTake j fields)))
            (rs.map (erSubstArgs binders.length (params' ++ listTake j fields'))) := by
        intro rs; induction rs with
        | nil => exact .nil _
        | cons r rs ih =>
          exact .cons (erParStepSubstArgs hc he binders.length hpref (erParStepRefl _ r)) ih
      exact aux _
    have hrecS := erParStepShiftMany hc he binders.length hrp
    have hfS := erParStepShiftMany hc he binders.length (erParStepListGetTm hf j)
    have hbody := erParStepAppList hrecS
      (erParStepListAppend hrIdxs
        (.cons (erParStepAppList hfS (erParStepListRefl _ (erParamVars binders.length 0))) (.nil _)))
    exact .cons (erParStepMkLams binders.length hbody) (erParStepBuildIhs hc he lvls hrp hp hf (j + 1) fs)

private theorem erParStepIotaRhs {env : DescIndEnv} {sig : DSig}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    {Γ : List ErCtxEntry} (tag ci : Nat) (d : IndDesc) (c : CtorDesc) (recLvls : List XingLevel)
    {params params' minors minors' fields fields' : List ErTm} {motive motive' : ErTm}
    (hp : ErParStepList env sig Γ params params')
    (hm : ErParStep env sig Γ motive motive')
    (hmins : ErParStepList env sig Γ minors minors')
    (hf : ErParStepList env sig Γ fields fields') :
    ErParStep env sig Γ
      (erIotaRhs tag ci d c recLvls params motive minors fields)
      (erIotaRhs tag ci d c recLvls params' motive' minors' fields') := by
  unfold erIotaRhs
  have hrp := erParStepAppList (.recTm Γ tag recLvls)
    (erParStepListAppend (erParStepListAppend hp (.cons hm (.nil Γ))) hmins)
  exact erParStepAppList (erParStepListGetTm hmins ci)
    (erParStepListAppend hf (erParStepBuildIhs hc he (recIndLvls d recLvls) hrp hp hf 0 c.fields))

/-! ### Takahashi Complete Development `erDevCtx` for `β + ζ + ι + δ_local + δ_const + η` -/

def erLiftVar (f : Nat → ErTm) : Nat → ErTm
  | 0 => .var 0
  | k + 1 => erShift 1 0 (f k)

def erDefnVar (v : ErTm) (f : Nat → ErTm) : Nat → ErTm
  | 0 => erShift 1 0 v
  | k + 1 => erShift 1 0 (f k)

def listDrop {α : Type} : Nat → List α → List α
  | 0, xs => xs
  | _ + 1, [] => []
  | n + 1, _ :: xs => listDrop n xs

private theorem listTakeDrop {α : Type} :
    ∀ (n : Nat) (xs : List α), listTake n xs ++ listDrop n xs = xs
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: xs => congrArg (List.cons x) (listTakeDrop n xs)

private theorem listTakeAppendExact {α : Type} :
    ∀ (xs ys : List α), listTake xs.length (xs ++ ys) = xs
  | [], _ => rfl
  | x :: xs, ys => congrArg (List.cons x) (listTakeAppendExact xs ys)

private theorem listDropAppendExact {α : Type} :
    ∀ (xs ys : List α), listDrop xs.length (xs ++ ys) = ys
  | [], _ => rfl
  | _ :: xs, ys => listDropAppendExact xs ys

private theorem erUnappAuxAppList (h : ErTm)
    (hNotApp : (match h with | .app _ _ => false | _ => true) = true) :
    ∀ (xs acc : List ErTm), erUnappAux (erAppList h xs) acc = (h, xs ++ acc)
  | [], acc => by cases h <;> first | rfl | exact Bool.noConfusion hNotApp
  | x :: xs, acc => by
    change erUnappAux (erAppList (.app h x) xs) acc = (h, (x :: xs) ++ acc)
    have aux : ∀ (ys : List ErTm) (fn : ErTm) (acc' : List ErTm),
        erUnappAux (erAppList fn ys) acc' = erUnappAux fn (ys ++ acc') := by
      intro ys; induction ys with
      | nil => intro _ _; rfl
      | cons y ys ih => intro fn acc'; exact ih (.app fn y) acc'
    rw [aux xs (.app h x) acc]
    change erUnappAux h (x :: (xs ++ acc)) = (h, x :: (xs ++ acc))
    cases h <;> first | rfl | exact Bool.noConfusion hNotApp

theorem erUnappAppList (h : ErTm)
    (hNotApp : (match h with | .app _ _ => false | _ => true) = true) (xs : List ErTm) :
    erUnapp (erAppList h xs) = (h, xs) := by
  unfold erUnapp
  rw [erUnappAuxAppList h hNotApp xs [], listAppendNil]

theorem erAppListUnappAux :
    ∀ (t : ErTm) (acc : List ErTm),
      erAppList (erUnappAux t acc).1 (erUnappAux t acc).2 = erAppList t acc
  | .app f a, acc => erAppListUnappAux f (a :: acc)
  | .var _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .ind _ _, _ => rfl
  | .ctor _ _ _, _ => rfl
  | .recTm _ _, _ => rfl
  | .pi _ _, _ => rfl
  | .lam _, _ => rfl
  | .letBind _ _ _, _ => rfl
  | .fix _ _, _ => rfl

theorem erAppListUnapp (t : ErTm) : erAppList (erUnapp t).1 (erUnapp t).2 = t :=
  erAppListUnappAux t []

/-- Check whether `(.app fn arg)` is a curried exact-arity `ι`-redex, and if so assemble
    `erIotaRhs` from the already-developed `dfn` and `darg`. -/
def erMatchIota (env : DescIndEnv) (fn arg dfn darg : ErTm) : Option ErTm :=
  match erUnapp fn, erUnapp arg with
  | (.recTm tag recLvls, pre), (.ctor tag' ci _, cargs) =>
    match natEqBool tag tag' with
    | false => none
    | true =>
      match env tag with
      | none => none
      | some d =>
        match getCtorDesc d.ctors ci with
        | none => none
        | some c =>
          let P := d.params.length
          let C := d.ctors.length
          let M := d.indices.length
          let F := c.fields.length
          match natEqBool pre.length (P + 1 + C + M) && natEqBool cargs.length (P + F) with
          | false => none
          | true =>
            match erUnapp dfn, erUnapp darg with
            | (_, dpre), (_, dcargs) =>
              match natEqBool dpre.length (P + 1 + C + M) && natEqBool dcargs.length (P + F) with
              | false => none
              | true =>
                let dparams := listTake P dpre
                let dmotive := erGetTmOrSort0 dpre P
                let dminors := listTake C (listDrop (P + 1) dpre)
                let dfields := listDrop P dcargs
                some (erIotaRhs tag ci d c recLvls dparams dmotive dminors dfields)
  | _, _ => none

/-- Structural Takahashi complete development `erDevWith` for `β + ζ + ι + δ_local + δ_const + η`.
    Strictly structural on `ErTm` (no `WellFounded.fix`). -/
def erDevWith (env : DescIndEnv) (sig : DSig) (f : Nat → ErTm) : ErTm → ErTm
  | .var k => f k
  | .sort l => .sort l
  | .const id ls =>
    match sig.unfoldOf id with
    | some body =>
      match natEqBool ls.length (sig.arity id) with
      | true => erInstUniv (levelAt ls) (erase body)
      | false => .const id ls
    | none => .const id ls
  | .ind tag ls => .ind tag ls
  | .ctor tag ci ls => .ctor tag ci ls
  | .recTm tag ls => .recTm tag ls
  | .pi a b => .pi (erDevWith env sig f a) (erDevWith env sig (erLiftVar f) b)
  | .lam body =>
    let dbody := erDevWith env sig (erLiftVar f) body
    match body with
    | .app g (.var 0) =>
      match erFreeAt 0 g with
      | false => erUnshift 0 (erDevWith env sig (erLiftVar f) g)
      | true => .lam dbody
    | _ => .lam dbody
  | .app fn arg =>
    let dfn := erDevWith env sig f fn
    let darg := erDevWith env sig f arg
    match fn with
    | .lam b => erSubstTop darg (erDevWith env sig (erLiftVar f) b)
    | _ =>
      match erMatchIota env fn arg dfn darg with
      | some rhs => rhs
      | none => .app dfn darg
  | .letBind _ v b =>
    let dv := erDevWith env sig f v
    erSubstTop dv (erDevWith env sig (erDefnVar dv f) b)
  | .fix t b => .fix (erDevWith env sig f t) (erDevWith env sig (erLiftVar f) b)

def erDevVar (env : DescIndEnv) (sig : DSig) : List ErCtxEntry → Nat → ErTm
  | [], k => .var k
  | .bind :: Γ, k => erLiftVar (erDevVar env sig Γ) k
  | .defn v :: Γ, k =>
    let f := erDevVar env sig Γ
    erDefnVar (erDevWith env sig f v) f k

def erDevCtx (env : DescIndEnv) (sig : DSig) (Γ : List ErCtxEntry) (t : ErTm) : ErTm :=
  erDevWith env sig (erDevVar env sig Γ) t

def erDevCtxList (env : DescIndEnv) (sig : DSig) (Γ : List ErCtxEntry) : List ErTm → List ErTm
  | [] => []
  | t :: ts => erDevCtx env sig Γ t :: erDevCtxList env sig Γ ts

/-! ### `erDevWith` Algebraic Properties (`erDevWithShift`, `erDevAppList`) -/

private theorem erDevWithAppNotLam (env : DescIndEnv) (sig : DSig) (f : Nat → ErTm)
    {fn : ErTm} (hNotLam : (match fn with | .lam _ => false | _ => true) = true) (arg : ErTm) :
    erDevWith env sig f (.app fn arg) =
      match erMatchIota env fn arg (erDevWith env sig f fn) (erDevWith env sig f arg) with
      | some rhs => rhs
      | none => .app (erDevWith env sig f fn) (erDevWith env sig f arg) := by
  cases fn <;> first | rfl | exact Bool.noConfusion hNotLam

private theorem erDevWithLamNotEta (env : DescIndEnv) (sig : DSig) (f : Nat → ErTm)
    {body : ErTm}
    (hNotEta : (match body with | .app g (.var 0) => erFreeAt 0 g | _ => true) = true) :
    erDevWith env sig f (.lam body) = .lam (erDevWith env sig (erLiftVar f) body) := by
  cases body with
  | app g a =>
    cases a with
    | var k =>
      cases k with
      | zero =>
        change (match erFreeAt 0 g with
          | false => erUnshift 0 (erDevWith env sig (erLiftVar f) g)
          | true => .lam (erDevWith env sig (erLiftVar f) (.app g (.var 0)))) = _
        change erFreeAt 0 g = true at hNotEta
        rw [hNotEta]
      | succ _ => rfl
    | sort _ | const _ _ | ind _ _ | ctor _ _ _ | recTm _ _ | pi _ _ | lam _ | app _ _ | letBind _ _ _ | fix _ _ => rfl
  | var _ | sort _ | const _ _ | ind _ _ | ctor _ _ _ | recTm _ _ | pi _ _ | lam _ | letBind _ _ _ | fix _ _ => rfl

private theorem erTmLamOrNot (t : ErTm) :
    (∃ b, t = .lam b) ∨ (match t with | .lam _ => false | _ => true) = true := by
  cases t with
  | lam b => exact .inl ⟨b, rfl⟩
  | var _ | sort _ | const _ _ | ind _ _ | ctor _ _ _ | recTm _ _ | pi _ _ | app _ _ | letBind _ _ _ | fix _ _ =>
    exact .inr rfl

private theorem erShift1NotLam (c : Nat) {t : ErTm}
    (h : (match t with | .lam _ => false | _ => true) = true) :
    (match erShift 1 c t with | .lam _ => false | _ => true) = true := by
  cases t with
  | var k =>
    change (match (match natBle c k with | true => ErTm.var (k + 1) | false => ErTm.var k) with | .lam _ => false | _ => true) = true
    cases natBle c k <;> rfl
  | lam _ => exact Bool.noConfusion h
  | sort _ | const _ _ | ind _ _ | ctor _ _ _ | recTm _ _ | pi _ _ | app _ _ | letBind _ _ _ | fix _ _ => rfl

private theorem erTmEtaOrNot (body : ErTm) :
    (∃ e, body = .app (erShift 1 0 e) (.var 0)) ∨
    (match body with | .app g (.var 0) => erFreeAt 0 g | _ => true) = true := by
  cases body with
  | app g a =>
    cases a with
    | var k =>
      cases k with
      | zero =>
        cases hfr : erFreeAt 0 g with
        | false =>
          exact .inl ⟨erUnshift 0 g, congrArg (fun x => ErTm.app x (.var 0)) (erShiftUnshiftOfFreeFalse 0 g hfr).symm⟩
        | true => exact .inr hfr
      | succ _ => exact .inr rfl
    | sort _ | const _ _ | ind _ _ | ctor _ _ _ | recTm _ _ | pi _ _ | lam _ | app _ _ | letBind _ _ _ | fix _ _ =>
      exact .inr rfl
  | var _ | sort _ | const _ _ | ind _ _ | ctor _ _ _ | recTm _ _ | pi _ _ | lam _ | letBind _ _ _ | fix _ _ =>
    exact .inr rfl

private theorem erShift1NotEta (c : Nat) {body : ErTm}
    (h : (match body with | .app g (.var 0) => erFreeAt 0 g | _ => true) = true) :
    (match erShift 1 (c + 1) body with | .app g (.var 0) => erFreeAt 0 g | _ => true) = true := by
  cases body with
  | app g a =>
    cases a with
    | var k =>
      cases k with
      | zero =>
        change erFreeAt 0 (erShift 1 (c + 1) g) = true
        rw [erFreeAtShiftGt c g]; exact h
      | succ m =>
        change (match ErTm.app (erShift 1 (c + 1) g)
          (match natBle c m with | true => ErTm.var (m + 1 + 1) | false => ErTm.var (m + 1)) with
          | .app g' (.var 0) => erFreeAt 0 g' | _ => true) = true
        cases natBle c m <;> rfl
    | sort _ | const _ _ | ind _ _ | ctor _ _ _ | recTm _ _ | pi _ _ | lam _ | app _ _ | letBind _ _ _ | fix _ _ => rfl
  | var k =>
    change (match (match natBle (c + 1) k with | true => ErTm.var (k + 1) | false => ErTm.var k) with
      | .app g (.var 0) => erFreeAt 0 g | _ => true) = true
    cases natBle (c + 1) k <;> rfl
  | sort _ | const _ _ | ind _ _ | ctor _ _ _ | recTm _ _ | pi _ _ | lam _ | letBind _ _ _ | fix _ _ => rfl

private theorem erShiftLiftVar (c : Nat) {f₁ f₂ : Nat → ErTm}
    (h : ∀ k, erShift 1 c (f₁ k) = f₂ (match natBle c k with | true => k + 1 | false => k)) :
    ∀ k, erShift 1 (c + 1) (erLiftVar f₁ k) =
      erLiftVar f₂ (match natBle (c + 1) k with | true => k + 1 | false => k)
  | 0 => rfl
  | k + 1 => by
    change erShift 1 (c + 1) (erShift 1 0 (f₁ k)) =
      erLiftVar f₂ (match natBle c k with | true => (k + 1) + 1 | false => k + 1)
    rw [erShiftShift 1 1 0 c (Nat.zero_le c) (f₁ k)]
    cases hb : natBle c k with
    | false =>
      have hk := h k; rw [hb] at hk
      change erShift 1 0 (erShift 1 c (f₁ k)) = erShift 1 0 (f₂ k)
      rw [hk]
    | true =>
      have hk := h k; rw [hb] at hk
      change erShift 1 0 (erShift 1 c (f₁ k)) = erShift 1 0 (f₂ (k + 1))
      rw [hk]

private theorem erShiftDefnVar (c : Nat) {v₁ v₂ : ErTm} {f₁ f₂ : Nat → ErTm}
    (hv : erShift 1 c v₁ = v₂)
    (h : ∀ k, erShift 1 c (f₁ k) = f₂ (match natBle c k with | true => k + 1 | false => k)) :
    ∀ k, erShift 1 (c + 1) (erDefnVar v₁ f₁ k) =
      erDefnVar v₂ f₂ (match natBle (c + 1) k with | true => k + 1 | false => k)
  | 0 => by
    change erShift 1 (c + 1) (erShift 1 0 v₁) = erShift 1 0 v₂
    rw [erShiftShift 1 1 0 c (Nat.zero_le c) v₁, hv]
  | k + 1 => by
    change erShift 1 (c + 1) (erShift 1 0 (f₁ k)) =
      erDefnVar v₂ f₂ (match natBle c k with | true => (k + 1) + 1 | false => k + 1)
    rw [erShiftShift 1 1 0 c (Nat.zero_le c) (f₁ k)]
    cases hb : natBle c k with
    | false =>
      have hk := h k; rw [hb] at hk
      change erShift 1 0 (erShift 1 c (f₁ k)) = erShift 1 0 (f₂ k)
      rw [hk]
    | true =>
      have hk := h k; rw [hb] at hk
      change erShift 1 0 (erShift 1 c (f₁ k)) = erShift 1 0 (f₂ (k + 1))
      rw [hk]

private theorem erUnappShift (d c : Nat) :
    ∀ (t : ErTm) (acc : List ErTm),
      erUnappAux (erShift d c t) (erShiftList d c acc) =
        (erShift d c (erUnappAux t acc).1, erShiftList d c (erUnappAux t acc).2)
  | .app f a, acc => erUnappShift d c f (a :: acc)
  | .var k, acc => by
    change erUnappAux (match natBle c k with | true => ErTm.var (k + d) | false => ErTm.var k) (erShiftList d c acc) =
      (match natBle c k with | true => ErTm.var (k + d) | false => ErTm.var k, erShiftList d c acc)
    cases natBle c k <;> rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .ind _ _, _ => rfl
  | .ctor _ _ _, _ => rfl
  | .recTm _ _, _ => rfl
  | .pi _ _, _ => rfl
  | .lam _, _ => rfl
  | .letBind _ _ _, _ => rfl
  | .fix _ _, _ => rfl

private theorem listDropLen {α : Type} :
    ∀ (n : Nat) (xs : List α), (listDrop n xs).length = xs.length - n
  | 0, _ => rfl
  | n + 1, [] => (Nat.zero_sub (n + 1)).symm
  | n + 1, _ :: xs => by
    change (listDrop n xs).length = (xs.length + 1) - (n + 1)
    rw [listDropLen n xs, Nat.succ_sub_succ]

private theorem listDropErShiftList (d c : Nat) :
    ∀ (n : Nat) (xs : List ErTm), listDrop n (erShiftList d c xs) = erShiftList d c (listDrop n xs)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: xs => listDropErShiftList d c n xs

private theorem erMatchIotaShift {env : DescIndEnv} (he : DescEnvWf env)
    (d c : Nat) (fn arg dfn darg : ErTm) :
    (erMatchIota env fn arg dfn darg).map (erShift d c) =
      erMatchIota env (erShift d c fn) (erShift d c arg) (erShift d c dfn) (erShift d c darg) := by
  unfold erMatchIota
  have hfn := erUnappShift d c fn []
  have harg := erUnappShift d c arg []
  have hdfn := erUnappShift d c dfn []
  have hdarg := erUnappShift d c darg []
  change erUnapp (erShift d c fn) = (erShift d c (erUnapp fn).1, erShiftList d c (erUnapp fn).2) at hfn
  change erUnapp (erShift d c arg) = (erShift d c (erUnapp arg).1, erShiftList d c (erUnapp arg).2) at harg
  change erUnapp (erShift d c dfn) = (erShift d c (erUnapp dfn).1, erShiftList d c (erUnapp dfn).2) at hdfn
  change erUnapp (erShift d c darg) = (erShift d c (erUnapp darg).1, erShiftList d c (erUnapp darg).2) at hdarg
  rw [hfn, harg, hdfn, hdarg]
  cases hu1 : erUnapp fn with
  | mk h1 pre =>
    cases hu2 : erUnapp arg with
    | mk h2 cargs =>
      dsimp only
      cases h1 with
      | recTm tag recLvls =>
        cases h2 with
        | ctor tag' ci clvls =>
          dsimp only [erShift]
          cases ht : natEqBool tag tag' with
          | false => rfl
          | true =>
            dsimp only
            have hteq := natEqBoolTrue ht; subst hteq
            cases henv : env tag with
            | none => rfl
            | some desc =>
              dsimp only
              cases hget : getCtorDesc desc.ctors ci with
              | none => rfl
              | some ctorD =>
                dsimp only
                rw [erShiftListLen, erShiftListLen]
                cases hchk : natEqBool pre.length (desc.params.length + 1 + desc.ctors.length + desc.indices.length) &&
                    natEqBool cargs.length (desc.params.length + ctorD.fields.length) with
                | false => rfl
                | true =>
                  dsimp only
                  cases hu3 : erUnapp dfn with
                  | mk dh1 dpre =>
                    cases hu4 : erUnapp darg with
                    | mk dh2 dcargs =>
                      dsimp only
                      rw [erShiftListLen, erShiftListLen]
                      cases hchk2 : natEqBool dpre.length (desc.params.length + 1 + desc.ctors.length + desc.indices.length) &&
                          natEqBool dcargs.length (desc.params.length + ctorD.fields.length) with
                      | false => rfl
                      | true =>
                        dsimp only
                        have ⟨hdpreB, hdcargsB⟩ := boolAndTrue hchk2
                        have hdpreL := natEqBoolTrue hdpreB
                        have hdcargsL := natEqBoolTrue hdcargsB
                        have hple : desc.params.length ≤ dpre.length := by
                          rw [hdpreL]
                          exact Nat.le_trans (Nat.le_add_right _ _)
                            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
                        have htakeL : (listTake desc.params.length dpre).length = desc.params.length :=
                          listTakeLenLe _ _ hple
                        have hdropL : (listDrop desc.params.length dcargs).length = ctorD.fields.length := by
                          rw [listDropLen, hdcargsL, natAddSubCancelLeft]
                        change some (erShift d c (erIotaRhs tag ci desc ctorD recLvls _ _ _ _)) = some _
                        rw [erShiftIotaRhs (he tag desc henv) hget recLvls _ _ _ _ htakeL hdropL d c,
                            listTakeErShiftList, erShiftGetTm, listDropErShiftList,
                            listTakeErShiftList, listDropErShiftList]
        | var k =>
          dsimp only [erShift]
          cases natBle c k <;> rfl
        | sort _ | const _ _ | ind _ _ | recTm _ _ | pi _ _ | lam _ | app _ _ | letBind _ _ _ | fix _ _ => rfl
      | var k =>
        dsimp only [erShift]
        cases natBle c k <;> rfl
      | sort _ | const _ _ | ind _ _ | ctor _ _ _ | pi _ _ | lam _ | app _ _ | letBind _ _ _ | fix _ _ => rfl

def erTmSize : ErTm → Nat
  | .var _ => 1
  | .sort _ => 1
  | .const _ _ => 1
  | .ind _ _ => 1
  | .ctor _ _ _ => 1
  | .recTm _ _ => 1
  | .pi a b => erTmSize a + erTmSize b + 1
  | .lam b => erTmSize b + 1
  | .app f a => erTmSize f + erTmSize a + 1
  | .letBind t v b => erTmSize t + erTmSize v + erTmSize b + 1
  | .fix t b => erTmSize t + erTmSize b + 1

private theorem erTmSizeShift (d c : Nat) : ∀ t : ErTm, erTmSize (erShift d c t) = erTmSize t
  | .var k => by
    change erTmSize (match natBle c k with | true => ErTm.var (k + d) | false => ErTm.var k) = 1
    cases natBle c k <;> rfl
  | .sort _ | .const _ _ | .ind _ _ | .ctor _ _ _ | .recTm _ _ => rfl
  | .pi a b => by
    change erTmSize (erShift d c a) + erTmSize (erShift d (c + 1) b) + 1 = erTmSize a + erTmSize b + 1
    rw [erTmSizeShift d c a, erTmSizeShift d (c + 1) b]
  | .lam b => congrArg Nat.succ (erTmSizeShift d (c + 1) b)
  | .app f a => by
    change erTmSize (erShift d c f) + erTmSize (erShift d c a) + 1 = erTmSize f + erTmSize a + 1
    rw [erTmSizeShift d c f, erTmSizeShift d c a]
  | .letBind t v b => by
    change erTmSize (erShift d c t) + erTmSize (erShift d c v) + erTmSize (erShift d (c + 1) b) + 1 =
      erTmSize t + erTmSize v + erTmSize b + 1
    rw [erTmSizeShift d c t, erTmSizeShift d c v, erTmSizeShift d (c + 1) b]
  | .fix t b => by
    change erTmSize (erShift d c t) + erTmSize (erShift d (c + 1) b) + 1 = erTmSize t + erTmSize b + 1
    rw [erTmSizeShift d c t, erTmSizeShift d (c + 1) b]

private theorem erTmSizeUnshift (c : Nat) : ∀ t : ErTm, erTmSize (erUnshift c t) = erTmSize t
  | .var k => by
    unfold erUnshift
    cases natBlt c k <;> rfl
  | .sort _ | .const _ _ | .ind _ _ | .ctor _ _ _ | .recTm _ _ => rfl
  | .pi a b => by
    change erTmSize (erUnshift c a) + erTmSize (erUnshift (c + 1) b) + 1 = erTmSize a + erTmSize b + 1
    rw [erTmSizeUnshift c a, erTmSizeUnshift (c + 1) b]
  | .lam b => congrArg Nat.succ (erTmSizeUnshift (c + 1) b)
  | .app f a => by
    change erTmSize (erUnshift c f) + erTmSize (erUnshift c a) + 1 = erTmSize f + erTmSize a + 1
    rw [erTmSizeUnshift c f, erTmSizeUnshift c a]
  | .letBind t v b => by
    change erTmSize (erUnshift c t) + erTmSize (erUnshift c v) + erTmSize (erUnshift (c + 1) b) + 1 =
      erTmSize t + erTmSize v + erTmSize b + 1
    rw [erTmSizeUnshift c t, erTmSizeUnshift c v, erTmSizeUnshift (c + 1) b]
  | .fix t b => by
    change erTmSize (erUnshift c t) + erTmSize (erUnshift (c + 1) b) + 1 = erTmSize t + erTmSize b + 1
    rw [erTmSizeUnshift c t, erTmSizeUnshift (c + 1) b]

private theorem erDevWithShiftAux {env : DescIndEnv} {sig : DSig}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env) :
    ∀ (n : Nat) (c : Nat) {f₁ f₂ : Nat → ErTm}
      (_hf : ∀ k, erShift 1 c (f₁ k) = f₂ (match natBle c k with | true => k + 1 | false => k))
      (t : ErTm), erTmSize t ≤ n →
      erShift 1 c (erDevWith env sig f₁ t) = erDevWith env sig f₂ (erShift 1 c t)
  | 0, _, _, _, _, t, hsz => by
    cases t <;> exact absurd hsz (Nat.not_succ_le_zero _)
  | n + 1, c, f₁, f₂, hf, t, hsz => by
    cases t with
    | var k =>
      have hk := hf k
      change erShift 1 c (f₁ k) = erDevWith env sig f₂ (match natBle c k with | true => .var (k + 1) | false => .var k)
      cases hb : natBle c k with
      | false => rw [hb] at hk; exact hk
      | true => rw [hb] at hk; exact hk
    | sort _ => rfl
    | const id ls =>
      change erShift 1 c (match sig.unfoldOf id with
        | some body => match natEqBool ls.length (sig.arity id) with
          | true => erInstUniv (levelAt ls) (erase body) | false => .const id ls
        | none => .const id ls) =
        (match sig.unfoldOf id with
        | some body => match natEqBool ls.length (sig.arity id) with
          | true => erInstUniv (levelAt ls) (erase body) | false => .const id ls
        | none => .const id ls)
      cases hu : sig.unfoldOf id with
      | none => rfl
      | some body =>
        cases hlen : natEqBool ls.length (sig.arity id) with
        | false => rfl
        | true =>
          exact erShiftClosedEq 1 c _
            (erIsClosedAtMono (Nat.zero_le c) _ (erInstUnivClosed (levelAt ls) 0 _ (eraseIsClosedAt 0 body (hc id body hu))))
    | ind _ _ => rfl
    | ctor _ _ _ => rfl
    | recTm _ _ => rfl
    | pi a b =>
      have hsz1 : erTmSize a + erTmSize b ≤ n := Nat.le_of_succ_le_succ hsz
      exact congr2 ErTm.pi
        (erDevWithShiftAux hc he n c hf a (Nat.le_trans (Nat.le_add_right _ _) hsz1))
        (erDevWithShiftAux hc he n (c + 1) (erShiftLiftVar c hf) b (Nat.le_trans (Nat.le_add_left _ _) hsz1))
    | fix ty b =>
      have hsz1 : erTmSize ty + erTmSize b ≤ n := Nat.le_of_succ_le_succ hsz
      exact congr2 ErTm.fix
        (erDevWithShiftAux hc he n c hf ty (Nat.le_trans (Nat.le_add_right _ _) hsz1))
        (erDevWithShiftAux hc he n (c + 1) (erShiftLiftVar c hf) b (Nat.le_trans (Nat.le_add_left _ _) hsz1))
    | letBind ty v b =>
      have hsz1 : erTmSize ty + erTmSize v + erTmSize b ≤ n := Nat.le_of_succ_le_succ hsz
      have hszV : erTmSize v ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) hsz1
      have hszB : erTmSize b ≤ n := Nat.le_trans (Nat.le_add_left _ _) hsz1
      have hv := erDevWithShiftAux hc he n c hf v hszV
      have hb := erDevWithShiftAux hc he n (c + 1) (erShiftDefnVar c hv hf) b hszB
      change erShift 1 c (erSubstTop (erDevWith env sig f₁ v) (erDevWith env sig (erDefnVar (erDevWith env sig f₁ v) f₁) b)) =
        erSubstTop (erDevWith env sig f₂ (erShift 1 c v))
          (erDevWith env sig (erDefnVar (erDevWith env sig f₂ (erShift 1 c v)) f₂) (erShift 1 (c + 1) b))
      unfold erSubstTop
      rw [erShiftSubstGe 1 c 0 (Nat.zero_le c), hv, hb]
    | app fn arg =>
      have hsz1 : erTmSize fn + erTmSize arg ≤ n := Nat.le_of_succ_le_succ hsz
      have hszFn : erTmSize fn ≤ n := Nat.le_trans (Nat.le_add_right _ _) hsz1
      have hszArg : erTmSize arg ≤ n := Nat.le_trans (Nat.le_add_left _ _) hsz1
      cases erTmLamOrNot fn with
      | inl hlam =>
        have ⟨b, hfnEq⟩ := hlam
        subst hfnEq
        have hszB : erTmSize b ≤ n := Nat.le_trans (Nat.le_succ _) hszFn
        have hb := erDevWithShiftAux hc he n (c + 1) (erShiftLiftVar c hf) b hszB
        have ha := erDevWithShiftAux hc he n c hf arg hszArg
        change erShift 1 c (erSubstTop (erDevWith env sig f₁ arg) (erDevWith env sig (erLiftVar f₁) b)) =
          erSubstTop (erDevWith env sig f₂ (erShift 1 c arg)) (erDevWith env sig (erLiftVar f₂) (erShift 1 (c + 1) b))
        unfold erSubstTop
        rw [erShiftSubstGe 1 c 0 (Nat.zero_le c), ha, hb]
      | inr hnl =>
        have hfn := erDevWithShiftAux hc he n c hf fn hszFn
        have harg := erDevWithShiftAux hc he n c hf arg hszArg
        have hm := erMatchIotaShift he 1 c fn arg (erDevWith env sig f₁ fn) (erDevWith env sig f₁ arg)
        change erShift 1 c (erDevWith env sig f₁ (.app fn arg)) =
          erDevWith env sig f₂ (.app (erShift 1 c fn) (erShift 1 c arg))
        rw [erDevWithAppNotLam env sig f₁ hnl arg,
            erDevWithAppNotLam env sig f₂ (erShift1NotLam c hnl) (erShift 1 c arg),
            ← hfn, ← harg, ← hm]
        cases erMatchIota env fn arg (erDevWith env sig f₁ fn) (erDevWith env sig f₁ arg) <;> rfl
    | lam body =>
      have hszB : erTmSize body ≤ n := Nat.le_of_succ_le_succ hsz
      cases erTmEtaOrNot body with
      | inl heta =>
        have ⟨e, hbEq⟩ := heta
        subst hbEq
        have hszE : erTmSize e ≤ n := by
          rw [← erTmSizeShift 1 0 e]
          exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)) hszB
        have hszESh : erTmSize (erShift 1 c e) ≤ n := by rw [erTmSizeShift]; exact hszE
        have h1 : erDevWith env sig (erLiftVar f₁) (erShift 1 0 e) = erShift 1 0 (erDevWith env sig f₁ e) :=
          (erDevWithShiftAux hc he n 0 (fun _ => rfl) e hszE).symm
        have h2 : erDevWith env sig (erLiftVar f₂) (erShift 1 0 (erShift 1 c e)) =
            erShift 1 0 (erDevWith env sig f₂ (erShift 1 c e)) :=
          (erDevWithShiftAux hc he n 0 (fun _ => rfl) (erShift 1 c e) hszESh).symm
        change erShift 1 c (match erFreeAt 0 (erShift 1 0 e) with
          | false => erUnshift 0 (erDevWith env sig (erLiftVar f₁) (erShift 1 0 e))
          | true => .lam (erDevWith env sig (erLiftVar f₁) (.app (erShift 1 0 e) (.var 0)))) =
          (match erFreeAt 0 (erShift 1 (c + 1) (erShift 1 0 e)) with
          | false => erUnshift 0 (erDevWith env sig (erLiftVar f₂) (erShift 1 (c + 1) (erShift 1 0 e)))
          | true => .lam (erDevWith env sig (erLiftVar f₂) (.app (erShift 1 (c + 1) (erShift 1 0 e)) (.var 0))))
        rw [erShiftShift 1 1 0 c (Nat.zero_le c) e, erFreeAtShift 0 e, erFreeAtShift 0 (erShift 1 c e),
            h1, h2, erUnshiftShift, erUnshiftShift]
        exact erDevWithShiftAux hc he n c hf e hszE
      | inr hne =>
        change erShift 1 c (erDevWith env sig f₁ (.lam body)) =
          erDevWith env sig f₂ (.lam (erShift 1 (c + 1) body))
        rw [erDevWithLamNotEta env sig f₁ hne, erDevWithLamNotEta env sig f₂ (erShift1NotEta c hne)]
        exact congrArg ErTm.lam (erDevWithShiftAux hc he n (c + 1) (erShiftLiftVar c hf) body hszB)

private theorem erDevWithShift {env : DescIndEnv} {sig : DSig}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    (c : Nat) {f₁ f₂ : Nat → ErTm}
    (hf : ∀ k, erShift 1 c (f₁ k) = f₂ (match natBle c k with | true => k + 1 | false => k))
    (t : ErTm) :
    erShift 1 c (erDevWith env sig f₁ t) = erDevWith env sig f₂ (erShift 1 c t) :=
  erDevWithShiftAux hc he (erTmSize t) c hf t (Nat.le_refl _)

private theorem erDevWithLiftShift {env : DescIndEnv} {sig : DSig}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env) (f : Nat → ErTm) (t : ErTm) :
    erDevWith env sig (erLiftVar f) (erShift 1 0 t) = erShift 1 0 (erDevWith env sig f t) :=
  (erDevWithShift hc he 0 (fun _ => rfl) t).symm

private theorem erDevWithEta {env : DescIndEnv} {sig : DSig}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env) (f : Nat → ErTm) (e : ErTm) :
    erDevWith env sig f (.lam (.app (erShift 1 0 e) (.var 0))) = erDevWith env sig f e := by
  change (match erFreeAt 0 (erShift 1 0 e) with
    | false => erUnshift 0 (erDevWith env sig (erLiftVar f) (erShift 1 0 e))
    | true => .lam (erDevWith env sig (erLiftVar f) (.app (erShift 1 0 e) (.var 0)))) =
    erDevWith env sig f e
  rw [erFreeAtShift 0 e, erDevWithLiftShift hc he f e, erUnshiftShift]

private theorem erSubstTopVar0Shift1 :
    ∀ (c : Nat) (t : ErTm), erSubstAt c (.var c) (erShift 1 (c + 1) t) = t
  | c, .var k => by
    change erSubstAt c (.var c) (match natBle (c + 1) k with | true => ErTm.var (k + 1) | false => ErTm.var k) = .var k
    cases hb : natBle (c + 1) k with
    | true =>
      have hle := natBleTrueLe hb
      have hgt : c < k + 1 := Nat.lt_of_lt_of_le (Nat.lt_succ_self c) (Nat.le_trans hle (Nat.le_succ k))
      change (match natCmp (k + 1) c with | .lt => ErTm.var (k + 1) | .eq => ErTm.var c | .gt => ErTm.var k) = .var k
      rw [natCmpOfGt hgt]
    | false =>
      have hlt : k < c + 1 := natBleFalseLt hb
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with
      | inl heq =>
        subst heq
        change (match natCmp k k with | .lt => ErTm.var k | .eq => ErTm.var k | .gt => ErTm.var (k - 1)) = .var k
        rw [natCmpOfEq rfl]
      | inr hlt2 =>
        change (match natCmp k c with | .lt => ErTm.var k | .eq => ErTm.var c | .gt => ErTm.var (k - 1)) = .var k
        rw [natCmpOfLt hlt2]
  | _, .sort _ | _, .const _ _ | _, .ind _ _ | _, .ctor _ _ _ | _, .recTm _ _ => rfl
  | c, .pi a b => congr2 ErTm.pi (erSubstTopVar0Shift1 c a) (erSubstTopVar0Shift1 (c + 1) b)
  | c, .lam b => congrArg ErTm.lam (erSubstTopVar0Shift1 (c + 1) b)
  | c, .app f a => congr2 ErTm.app (erSubstTopVar0Shift1 c f) (erSubstTopVar0Shift1 c a)
  | c, .letBind t v b =>
    congr3 ErTm.letBind (erSubstTopVar0Shift1 c t) (erSubstTopVar0Shift1 c v) (erSubstTopVar0Shift1 (c + 1) b)
  | c, .fix t b => congr2 ErTm.fix (erSubstTopVar0Shift1 c t) (erSubstTopVar0Shift1 (c + 1) b)

/-! ### `erDevWith` on Curried `.recTm` and `.ctor` Spines -/

private theorem erAppListNotLam {h : ErTm}
    (hNotLam : (match h with | .lam _ => false | _ => true) = true) :
    ∀ (xs : List ErTm),
      (match erAppList h xs with | .lam _ => false | _ => true) = true
  | [] => hNotLam
  | x :: xs => erAppListNotLam (h := .app h x) rfl xs

private theorem listSplitLast {α : Type} :
    ∀ (n : Nat) (zs : List α), zs.length = n + 1 →
      ∃ init last, zs = init ++ [last] ∧ init.length = n
  | _, [], h => nomatch h
  | 0, [z], _ => ⟨[], z, rfl, rfl⟩
  | 0, _ :: _ :: _, h => nomatch Nat.succ.inj h
  | n + 1, z :: zs, h =>
    let ⟨init, last, hzs, hlen⟩ := listSplitLast n zs (Nat.succ.inj h)
    ⟨z :: init, last, congrArg (List.cons z) hzs, congrArg Nat.succ hlen⟩

private theorem erDevWithAppListCtor (env : DescIndEnv) (sig : DSig) (f : Nat → ErTm)
    (tag ci : Nat) (ls : List XingLevel) :
    ∀ (xs : List ErTm),
      erDevWith env sig f (erAppList (.ctor tag ci ls) xs) =
        erAppList (.ctor tag ci ls) (xs.map (erDevWith env sig f)) := by
  intro xs
  have hsnoc : ∀ (ys : List ErTm) (y : ErTm),
      erDevWith env sig f (.app (erAppList (.ctor tag ci ls) ys) y) =
        .app (erDevWith env sig f (erAppList (.ctor tag ci ls) ys)) (erDevWith env sig f y) := by
    intro ys y
    have hnl : (match erAppList (.ctor tag ci ls) ys with | .lam _ => false | _ => true) = true :=
      erAppListNotLam rfl ys
    have hun : erUnapp (erAppList (.ctor tag ci ls) ys) = (.ctor tag ci ls, ys) :=
      erUnappAppList (.ctor tag ci ls) rfl ys
    have hmi : erMatchIota env (erAppList (.ctor tag ci ls) ys) y
        (erDevWith env sig f (erAppList (.ctor tag ci ls) ys)) (erDevWith env sig f y) = none := by
      unfold erMatchIota
      rw [hun]
    rw [erDevWithAppNotLam env sig f hnl y, hmi]
  have hgen : ∀ (n : Nat) (ys : List ErTm), ys.length = n →
      erDevWith env sig f (erAppList (.ctor tag ci ls) ys) =
        erAppList (.ctor tag ci ls) (ys.map (erDevWith env sig f)) := by
    intro n
    induction n with
    | zero =>
      intro ys hlen
      cases ys with
      | nil => rfl
      | cons _ _ => cases hlen
    | succ n ih =>
      intro ys hlen
      have ⟨init, last, hys, hinit⟩ := listSplitLast n ys hlen
      subst hys
      rw [erAppListAppend]
      change erDevWith env sig f (.app (erAppList (.ctor tag ci ls) init) last) = _
      rw [hsnoc init last, ih init hinit, listMapAppend, erAppListAppend]; rfl
  exact hgen xs.length xs rfl

private theorem erDevWithAppListRec (env : DescIndEnv) (sig : DSig) (f : Nat → ErTm)
    (tag : Nat) (ls : List XingLevel) (d : IndDesc) (hd : env tag = some d) :
    ∀ (xs : List ErTm), xs.length ≤ d.params.length + 1 + d.ctors.length + d.indices.length →
      erDevWith env sig f (erAppList (.recTm tag ls) xs) =
        erAppList (.recTm tag ls) (xs.map (erDevWith env sig f)) := by
  have hsnoc : ∀ (ys : List ErTm) (y : ErTm),
      ys.length < d.params.length + 1 + d.ctors.length + d.indices.length →
      erDevWith env sig f (.app (erAppList (.recTm tag ls) ys) y) =
        .app (erDevWith env sig f (erAppList (.recTm tag ls) ys)) (erDevWith env sig f y) := by
    intro ys y hlt
    have hnl : (match erAppList (.recTm tag ls) ys with | .lam _ => false | _ => true) = true :=
      erAppListNotLam rfl ys
    have hun : erUnapp (erAppList (.recTm tag ls) ys) = (.recTm tag ls, ys) :=
      erUnappAppList (.recTm tag ls) rfl ys
    have hmi : erMatchIota env (erAppList (.recTm tag ls) ys) y
        (erDevWith env sig f (erAppList (.recTm tag ls) ys)) (erDevWith env sig f y) = none := by
      unfold erMatchIota
      rw [hun]
      cases erUnapp y with
      | mk yh yc =>
        cases yh with
        | ctor tag' ci _ =>
          dsimp only
          cases ht : natEqBool tag tag' with
          | false => rfl
          | true =>
            dsimp only
            have hteq := natEqBoolTrue ht; subst hteq
            rw [hd]; dsimp only
            cases getCtorDesc d.ctors ci with
            | none => rfl
            | some c =>
              dsimp only
              have hne : natEqBool ys.length (d.params.length + 1 + d.ctors.length + d.indices.length) = false := by
                cases he : natEqBool ys.length (d.params.length + 1 + d.ctors.length + d.indices.length) with
                | false => rfl
                | true =>
                  have heq := natEqBoolTrue he
                  rw [heq] at hlt
                  exact absurd hlt (Nat.lt_irrefl _)
              rw [hne]; rfl
        | var _ | sort _ | const _ _ | ind _ _ | recTm _ _ | pi _ _ | lam _ | app _ _ | letBind _ _ _ | fix _ _ => rfl
    rw [erDevWithAppNotLam env sig f hnl y, hmi]
  have hgen : ∀ (n : Nat) (ys : List ErTm), ys.length = n →
      n ≤ d.params.length + 1 + d.ctors.length + d.indices.length →
      erDevWith env sig f (erAppList (.recTm tag ls) ys) =
        erAppList (.recTm tag ls) (ys.map (erDevWith env sig f)) := by
    intro n
    induction n with
    | zero =>
      intro ys hlen _
      cases ys with
      | nil => rfl
      | cons _ _ => cases hlen
    | succ n ih =>
      intro ys hlen hle
      have ⟨init, last, hys, hinit⟩ := listSplitLast n ys hlen
      subst hys
      rw [erAppListAppend]
      change erDevWith env sig f (.app (erAppList (.recTm tag ls) init) last) = _
      have hlt : init.length < d.params.length + 1 + d.ctors.length + d.indices.length := by
        rw [hinit]; exact hle
      rw [hsnoc init last hlt, ih init hinit (Nat.le_of_lt hle), listMapAppend, erAppListAppend]; rfl
  intro xs hle
  exact hgen xs.length xs rfl hle

/-! ### Depth-Indexed `ErParStepN` for Pure Structural Triangle Proof (`β + ζ + ι + δ_local + δ_const + η`) -/

mutual
  /-- Depth-bounded parallel reduction on `ErTm`, equivalent to `ErParStep`, enabling pure `Nat`
      induction in `erParStepTriangle` without `WellFounded.fix`. -/
  inductive ErParStepN (env : DescIndEnv) (sig : DSig) :
      Nat → List ErCtxEntry → ErTm → ErTm → Prop where
    | var (n : Nat) (Γ : List ErCtxEntry) (k : Nat) :
        ErParStepN env sig n Γ (.var k) (.var k)
    | deltaLocal {n : Nat} (Γ : List ErCtxEntry) (k : Nat) (v v' : ErTm) :
        erLookupVal Γ k = some v →
        ErParStepN env sig n Γ v v' →
        ErParStepN env sig (n + 1) Γ (.var k) v'
    | sort (n : Nat) (Γ : List ErCtxEntry) (l : XingLevel) :
        ErParStepN env sig n Γ (.sort l) (.sort l)
    | const (n : Nat) (Γ : List ErCtxEntry) (id : Nat) (ls : List XingLevel) :
        ErParStepN env sig n Γ (.const id ls) (.const id ls)
    | deltaConst (n : Nat) (Γ : List ErCtxEntry) (id : Nat) (ls : List XingLevel) (body : DTm) :
        sig.unfoldOf id = some body →
        ls.length = sig.arity id →
        ErParStepN env sig n Γ (.const id ls) (erInstUniv (levelAt ls) (erase body))
    | ind (n : Nat) (Γ : List ErCtxEntry) (tag : Nat) (ls : List XingLevel) :
        ErParStepN env sig n Γ (.ind tag ls) (.ind tag ls)
    | ctor (n : Nat) (Γ : List ErCtxEntry) (tag ci : Nat) (ls : List XingLevel) :
        ErParStepN env sig n Γ (.ctor tag ci ls) (.ctor tag ci ls)
    | recTm (n : Nat) (Γ : List ErCtxEntry) (tag : Nat) (ls : List XingLevel) :
        ErParStepN env sig n Γ (.recTm tag ls) (.recTm tag ls)
    | pi {n : Nat} {Γ : List ErCtxEntry} {a a' b b' : ErTm} :
        ErParStepN env sig n Γ a a' →
        ErParStepN env sig n (.bind :: Γ) b b' →
        ErParStepN env sig (n + 1) Γ (.pi a b) (.pi a' b')
    | lam {n : Nat} {Γ : List ErCtxEntry} {b b' : ErTm} :
        ErParStepN env sig n (.bind :: Γ) b b' →
        ErParStepN env sig (n + 1) Γ (.lam b) (.lam b')
    | app {n : Nat} {Γ : List ErCtxEntry} {f f' a a' : ErTm} :
        ErParStepN env sig n Γ f f' →
        ErParStepN env sig n Γ a a' →
        ErParStepN env sig (n + 1) Γ (.app f a) (.app f' a')
    | letBind {n : Nat} {Γ : List ErCtxEntry} {t t' v v' b b' : ErTm} :
        ErParStepN env sig n Γ t t' →
        ErParStepN env sig n Γ v v' →
        ErParStepN env sig n (.defn v :: Γ) b b' →
        ErParStepN env sig (n + 1) Γ (.letBind t v b) (.letBind t' v' b')
    | fix {n : Nat} {Γ : List ErCtxEntry} {t t' b b' : ErTm} :
        ErParStepN env sig n Γ t t' →
        ErParStepN env sig n (.bind :: Γ) b b' →
        ErParStepN env sig (n + 1) Γ (.fix t b) (.fix t' b')
    | beta {n : Nat} {Γ : List ErCtxEntry} {b b' a a' : ErTm} :
        ErParStepN env sig n (.bind :: Γ) b b' →
        ErParStepN env sig n Γ a a' →
        ErParStepN env sig (n + 1) Γ (.app (.lam b) a) (erSubstTop a' b')
    | zeta {n : Nat} {Γ : List ErCtxEntry} {ty v v' b b' : ErTm} :
        ErParStepN env sig n Γ v v' →
        ErParStepN env sig n (.defn v :: Γ) b b' →
        ErParStepN env sig (n + 1) Γ (.letBind ty v b) (erSubstTop v' b')
    | eta {n : Nat} {Γ : List ErCtxEntry} {e e' : ErTm} :
        ErParStepN env sig n Γ e e' →
        ErParStepN env sig (n + 1) Γ (.lam (.app (erShift 1 0 e) (.var 0))) e'
    | iota {n : Nat} {Γ : List ErCtxEntry} (tag ci : Nat) (d : IndDesc) (c : CtorDesc)
        (recLvls clvls : List XingLevel)
        {params params' minors minors' indices cparams fields fields' : List ErTm}
        {motive motive' : ErTm} :
        env tag = some d →
        getCtorDesc d.ctors ci = some c →
        params.length = d.params.length →
        minors.length = d.ctors.length →
        indices.length = d.indices.length →
        cparams.length = d.params.length →
        fields.length = c.fields.length →
        ErParStepNList env sig n Γ params params' →
        ErParStepN env sig n Γ motive motive' →
        ErParStepNList env sig n Γ minors minors' →
        ErParStepNList env sig n Γ fields fields' →
        ErParStepN env sig (n + 1) Γ
          (erAppList (.recTm tag recLvls)
            (params ++ [motive] ++ minors ++ indices ++
              [erAppList (.ctor tag ci clvls) (cparams ++ fields)]))
          (erIotaRhs tag ci d c recLvls params' motive' minors' fields')

  inductive ErParStepNList (env : DescIndEnv) (sig : DSig) :
      Nat → List ErCtxEntry → List ErTm → List ErTm → Prop where
    | nil (n : Nat) (Γ : List ErCtxEntry) : ErParStepNList env sig n Γ [] []
    | cons {n : Nat} {Γ : List ErCtxEntry} {x x' : ErTm} {xs xs' : List ErTm} :
        ErParStepN env sig n Γ x x' → ErParStepNList env sig n Γ xs xs' →
        ErParStepNList env sig n Γ (x :: xs) (x' :: xs')
end

private theorem natMaxLeftLe' : ∀ (a b : Nat), a ≤ natMax a b
  | 0, _ => Nat.zero_le _
  | a + 1, 0 => Nat.le_refl (a + 1)
  | a + 1, b + 1 => Nat.succ_le_succ (natMaxLeftLe' a b)

private theorem natMaxRightLe' : ∀ (a b : Nat), b ≤ natMax a b
  | 0, b => Nat.le_refl b
  | _ + 1, 0 => Nat.zero_le _
  | a + 1, b + 1 => Nat.succ_le_succ (natMaxRightLe' a b)

mutual
  private theorem erParStepNMono {env : DescIndEnv} {sig : DSig} :
      ∀ {m n : Nat} {Γ : List ErCtxEntry} {t u : ErTm}, m ≤ n →
        ErParStepN env sig m Γ t u → ErParStepN env sig n Γ t u
    | _, n, _, _, _, _, .var _ Γ k => .var n Γ k
    | _, n, _, _, _, hle, .deltaLocal Γ k v v' hl hv => by
      cases n with
      | zero => exact absurd hle (Nat.not_succ_le_zero _)
      | succ n' => exact .deltaLocal Γ k v v' hl (erParStepNMono (Nat.le_of_succ_le_succ hle) hv)
    | _, n, _, _, _, _, .sort _ Γ l => .sort n Γ l
    | _, n, _, _, _, _, .const _ Γ id ls => .const n Γ id ls
    | _, n, _, _, _, _, .deltaConst _ Γ id ls body hu hlen => .deltaConst n Γ id ls body hu hlen
    | _, n, _, _, _, _, .ind _ Γ tag ls => .ind n Γ tag ls
    | _, n, _, _, _, _, .ctor _ Γ tag ci ls => .ctor n Γ tag ci ls
    | _, n, _, _, _, _, .recTm _ Γ tag ls => .recTm n Γ tag ls
    | _, n, _, _, _, hle, .pi ha hb => by
      cases n with
      | zero => exact absurd hle (Nat.not_succ_le_zero _)
      | succ n' =>
        have h' := Nat.le_of_succ_le_succ hle
        exact .pi (erParStepNMono h' ha) (erParStepNMono h' hb)
    | _, n, _, _, _, hle, .lam hb => by
      cases n with
      | zero => exact absurd hle (Nat.not_succ_le_zero _)
      | succ n' => exact .lam (erParStepNMono (Nat.le_of_succ_le_succ hle) hb)
    | _, n, _, _, _, hle, .app hf ha => by
      cases n with
      | zero => exact absurd hle (Nat.not_succ_le_zero _)
      | succ n' =>
        have h' := Nat.le_of_succ_le_succ hle
        exact .app (erParStepNMono h' hf) (erParStepNMono h' ha)
    | _, n, _, _, _, hle, .letBind ht hv hb => by
      cases n with
      | zero => exact absurd hle (Nat.not_succ_le_zero _)
      | succ n' =>
        have h' := Nat.le_of_succ_le_succ hle
        exact .letBind (erParStepNMono h' ht) (erParStepNMono h' hv) (erParStepNMono h' hb)
    | _, n, _, _, _, hle, .fix ht hb => by
      cases n with
      | zero => exact absurd hle (Nat.not_succ_le_zero _)
      | succ n' =>
        have h' := Nat.le_of_succ_le_succ hle
        exact .fix (erParStepNMono h' ht) (erParStepNMono h' hb)
    | _, n, _, _, _, hle, .beta hb ha => by
      cases n with
      | zero => exact absurd hle (Nat.not_succ_le_zero _)
      | succ n' =>
        have h' := Nat.le_of_succ_le_succ hle
        exact .beta (erParStepNMono h' hb) (erParStepNMono h' ha)
    | _, n, _, _, _, hle, .zeta hv hb => by
      cases n with
      | zero => exact absurd hle (Nat.not_succ_le_zero _)
      | succ n' =>
        have h' := Nat.le_of_succ_le_succ hle
        exact .zeta (erParStepNMono h' hv) (erParStepNMono h' hb)
    | _, n, _, _, _, hle, .eta he => by
      cases n with
      | zero => exact absurd hle (Nat.not_succ_le_zero _)
      | succ n' => exact .eta (erParStepNMono (Nat.le_of_succ_le_succ hle) he)
    | _, n, _, _, _, hle, .iota tag ci d c rl cl hd hg h1 h2 h3 h4 h5 hp hm hmins hfs => by
      cases n with
      | zero => exact absurd hle (Nat.not_succ_le_zero _)
      | succ n' =>
        have h' := Nat.le_of_succ_le_succ hle
        exact .iota tag ci d c rl cl hd hg h1 h2 h3 h4 h5
          (erParStepNListMono h' hp) (erParStepNMono h' hm)
          (erParStepNListMono h' hmins) (erParStepNListMono h' hfs)

  private theorem erParStepNListMono {env : DescIndEnv} {sig : DSig} :
      ∀ {m n : Nat} {Γ : List ErCtxEntry} {xs ys : List ErTm}, m ≤ n →
        ErParStepNList env sig m Γ xs ys → ErParStepNList env sig n Γ xs ys
    | _, n, _, _, _, _, .nil _ Γ => .nil n Γ
    | _, _, _, _, _, hle, .cons hx hxs =>
      .cons (erParStepNMono hle hx) (erParStepNListMono hle hxs)
end

mutual
  private theorem erParStepToN {env : DescIndEnv} {sig : DSig} :
      ∀ {Γ : List ErCtxEntry} {t u : ErTm},
        ErParStep env sig Γ t u → ∃ n, ErParStepN env sig n Γ t u
    | _, _, _, .var Γ k => ⟨0, .var 0 Γ k⟩
    | _, _, _, .deltaLocal Γ k v v' hl hv =>
      let ⟨n, hn⟩ := erParStepToN hv
      ⟨n + 1, .deltaLocal Γ k v v' hl hn⟩
    | _, _, _, .sort Γ l => ⟨0, .sort 0 Γ l⟩
    | _, _, _, .const Γ id ls => ⟨0, .const 0 Γ id ls⟩
    | _, _, _, .deltaConst Γ id ls body hu hlen => ⟨0, .deltaConst 0 Γ id ls body hu hlen⟩
    | _, _, _, .ind Γ tag ls => ⟨0, .ind 0 Γ tag ls⟩
    | _, _, _, .ctor Γ tag ci ls => ⟨0, .ctor 0 Γ tag ci ls⟩
    | _, _, _, .recTm Γ tag ls => ⟨0, .recTm 0 Γ tag ls⟩
    | _, _, _, .pi ha hb =>
      let ⟨n1, h1⟩ := erParStepToN ha
      let ⟨n2, h2⟩ := erParStepToN hb
      ⟨natMax n1 n2 + 1, .pi (erParStepNMono (natMaxLeftLe' n1 n2) h1) (erParStepNMono (natMaxRightLe' n1 n2) h2)⟩
    | _, _, _, .lam hb =>
      let ⟨n, hn⟩ := erParStepToN hb
      ⟨n + 1, .lam hn⟩
    | _, _, _, .app hf ha =>
      let ⟨n1, h1⟩ := erParStepToN hf
      let ⟨n2, h2⟩ := erParStepToN ha
      ⟨natMax n1 n2 + 1, .app (erParStepNMono (natMaxLeftLe' n1 n2) h1) (erParStepNMono (natMaxRightLe' n1 n2) h2)⟩
    | _, _, _, .letBind ht hv hb =>
      let ⟨n1, h1⟩ := erParStepToN ht
      let ⟨n2, h2⟩ := erParStepToN hv
      let ⟨n3, h3⟩ := erParStepToN hb
      let m := natMax (natMax n1 n2) n3
      ⟨m + 1, .letBind
        (erParStepNMono (Nat.le_trans (natMaxLeftLe' n1 n2) (natMaxLeftLe' _ n3)) h1)
        (erParStepNMono (Nat.le_trans (natMaxRightLe' n1 n2) (natMaxLeftLe' _ n3)) h2)
        (erParStepNMono (natMaxRightLe' _ n3) h3)⟩
    | _, _, _, .fix ht hb =>
      let ⟨n1, h1⟩ := erParStepToN ht
      let ⟨n2, h2⟩ := erParStepToN hb
      ⟨natMax n1 n2 + 1, .fix (erParStepNMono (natMaxLeftLe' n1 n2) h1) (erParStepNMono (natMaxRightLe' n1 n2) h2)⟩
    | _, _, _, .beta hb ha =>
      let ⟨n1, h1⟩ := erParStepToN hb
      let ⟨n2, h2⟩ := erParStepToN ha
      ⟨natMax n1 n2 + 1, .beta (erParStepNMono (natMaxLeftLe' n1 n2) h1) (erParStepNMono (natMaxRightLe' n1 n2) h2)⟩
    | _, _, _, .zeta hv hb =>
      let ⟨n1, h1⟩ := erParStepToN hv
      let ⟨n2, h2⟩ := erParStepToN hb
      ⟨natMax n1 n2 + 1, .zeta (erParStepNMono (natMaxLeftLe' n1 n2) h1) (erParStepNMono (natMaxRightLe' n1 n2) h2)⟩
    | _, _, _, .eta he =>
      let ⟨n, hn⟩ := erParStepToN he
      ⟨n + 1, .eta hn⟩
    | _, _, _, .iota tag ci d c rl cl hd hg h1 h2 h3 h4 h5 hp hm hmins hfs =>
      let ⟨n1, hp'⟩ := erParStepListToN hp
      let ⟨n2, hm'⟩ := erParStepToN hm
      let ⟨n3, hmins'⟩ := erParStepListToN hmins
      let ⟨n4, hfs'⟩ := erParStepListToN hfs
      let m1 := natMax n1 n2
      let m2 := natMax n3 n4
      let m := natMax m1 m2
      ⟨m + 1, .iota tag ci d c rl cl hd hg h1 h2 h3 h4 h5
        (erParStepNListMono (Nat.le_trans (natMaxLeftLe' n1 n2) (natMaxLeftLe' m1 m2)) hp')
        (erParStepNMono (Nat.le_trans (natMaxRightLe' n1 n2) (natMaxLeftLe' m1 m2)) hm')
        (erParStepNListMono (Nat.le_trans (natMaxLeftLe' n3 n4) (natMaxRightLe' m1 m2)) hmins')
        (erParStepNListMono (Nat.le_trans (natMaxRightLe' n3 n4) (natMaxRightLe' m1 m2)) hfs')⟩

  private theorem erParStepListToN {env : DescIndEnv} {sig : DSig} :
      ∀ {Γ : List ErCtxEntry} {xs ys : List ErTm},
        ErParStepList env sig Γ xs ys → ∃ n, ErParStepNList env sig n Γ xs ys
    | _, _, _, .nil Γ => ⟨0, .nil 0 Γ⟩
    | _, _, _, .cons hx hxs =>
      let ⟨n1, h1⟩ := erParStepToN hx
      let ⟨n2, h2⟩ := erParStepListToN hxs
      ⟨natMax n1 n2, .cons (erParStepNMono (natMaxLeftLe' n1 n2) h1) (erParStepNListMono (natMaxRightLe' n1 n2) h2)⟩
end

private theorem erParStepNListLen {env : DescIndEnv} {sig : DSig} {n : Nat} {Γ : List ErCtxEntry} :
    ∀ {xs ys : List ErTm}, ErParStepNList env sig n Γ xs ys → xs.length = ys.length
  | _, _, .nil _ _ => rfl
  | _, _, .cons _ hs => congrArg Nat.succ (erParStepNListLen hs)

private theorem erParStepNListAppend {env : DescIndEnv} {sig : DSig} {n : Nat} {Γ : List ErCtxEntry} :
    ∀ {xs₁ ys₁ xs₂ ys₂ : List ErTm},
      ErParStepNList env sig n Γ xs₁ ys₁ → ErParStepNList env sig n Γ xs₂ ys₂ →
      ErParStepNList env sig n Γ (xs₁ ++ xs₂) (ys₁ ++ ys₂)
  | _, _, _, _, .nil _ _, h2 => h2
  | _, _, _, _, .cons hx hxs, h2 => .cons hx (erParStepNListAppend hxs h2)

private theorem erParStepNListTake {env : DescIndEnv} {sig : DSig} {n : Nat} {Γ : List ErCtxEntry} :
    ∀ (k : Nat) {xs ys : List ErTm},
      ErParStepNList env sig n Γ xs ys → ErParStepNList env sig n Γ (listTake k xs) (listTake k ys)
  | 0, _, _, _ => .nil n Γ
  | _ + 1, _, _, .nil _ _ => .nil n Γ
  | k + 1, _, _, .cons hx hxs => .cons hx (erParStepNListTake k hxs)

private theorem erParStepNListDrop {env : DescIndEnv} {sig : DSig} {n : Nat} {Γ : List ErCtxEntry} :
    ∀ (k : Nat) {xs ys : List ErTm},
      ErParStepNList env sig n Γ xs ys → ErParStepNList env sig n Γ (listDrop k xs) (listDrop k ys)
  | 0, _, _, h => h
  | _ + 1, _, _, .nil _ _ => .nil n Γ
  | k + 1, _, _, .cons _ hxs => erParStepNListDrop k hxs

private theorem erParStepNListGetTm {env : DescIndEnv} {sig : DSig} {n : Nat} {Γ : List ErCtxEntry} :
    ∀ {xs ys : List ErTm}, ErParStepNList env sig n Γ xs ys → ∀ k,
      ErParStepN env sig n Γ (erGetTmOrSort0 xs k) (erGetTmOrSort0 ys k)
  | _, _, .nil _ _, _ => .sort n Γ .zero
  | _, _, .cons hx _, 0 => hx
  | _, _, .cons _ hxs, k + 1 => erParStepNListGetTm hxs k

private theorem erShift1VarContra {c k0 : Nat} {t : ErTm}
    (hNotVar : (match t with | .var _ => false | _ => true) = true)
    (h : t = erShift 1 c (.var k0)) : False := by
  change t = (match natBle c k0 with | true => ErTm.var (k0 + 1) | false => ErTm.var k0) at h
  cases hb : natBle c k0 <;> (rw [hb] at h; rw [h] at hNotVar; exact Bool.noConfusion hNotVar)

-- Exact depth-preserving shift inversion for `ErParStepN` under ANY inserted entry `e₀`
-- (both `.bind` and `.defn`).
mutual
  private theorem erParStepNShiftInv {env : DescIndEnv} {sig : DSig}
      (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env) :
      ∀ {n : Nat} {Γ' : List ErCtxEntry} {t' u' : ErTm},
        ErParStepN env sig n Γ' t' u' →
        ∀ (Δ Γ : List ErCtxEntry) (e₀ : ErCtxEntry) (e : ErTm),
          Γ' = erShiftCtx 1 Δ ++ e₀ :: Γ →
          t' = erShift 1 Δ.length e →
          ∃ e', u' = erShift 1 Δ.length e' ∧ ErParStepN env sig n (Δ ++ Γ) e e'
    | n, _, _, _, .var _ _ _, Δ, _, _, e, _, ht => by
      cases e with
      | var k0 => exact ⟨.var k0, ht, .var n _ k0⟩
      | sort _ | const _ _ | ind _ _ | ctor _ _ _ | recTm _ _ | pi _ _ | lam _ | app _ _ | letBind _ _ _ | fix _ _ =>
        cases ht
    | _, _, _, _, .deltaLocal _ k v v' hl hv, Δ, Γ, e₀, e, hctx, ht => by
      cases e with
      | var k0 =>
        have hk : k = match natBle Δ.length k0 with | true => k0 + 1 | false => k0 := by
          cases hb : natBle Δ.length k0 <;>
            (change ErTm.var k = (match natBle Δ.length k0 with | true => ErTm.var (k0 + 1) | false => ErTm.var k0) at ht;
             rw [hb] at ht; exact erVarInj ht)
        rw [hk, hctx] at hl
        have ⟨v0, hv0, hveq⟩ := erLookupValShiftInsertInv Γ e₀ Δ k0 v hl
        have ⟨e', hu', hst⟩ := erParStepNShiftInv hc he hv Δ Γ e₀ v0 hctx hveq
        exact ⟨e', hu', .deltaLocal _ k0 v0 e' hv0 hst⟩
      | sort _ | const _ _ | ind _ _ | ctor _ _ _ | recTm _ _ | pi _ _ | lam _ | app _ _ | letBind _ _ _ | fix _ _ =>
        cases ht
    | n, _, _, _, .sort _ _ _, Δ, _, _, e, _, ht => by
      cases e with
      | sort l0 => exact ⟨.sort l0, ht, .sort n _ l0⟩
      | var _ => exact False.elim (erShift1VarContra rfl ht)
      | const _ _ | ind _ _ | ctor _ _ _ | recTm _ _ | pi _ _ | lam _ | app _ _ | letBind _ _ _ | fix _ _ => cases ht
    | n, _, _, _, .const _ _ _ _, Δ, _, _, e, _, ht => by
      cases e with
      | const id0 ls0 => exact ⟨.const id0 ls0, ht, .const n _ id0 ls0⟩
      | var _ => exact False.elim (erShift1VarContra rfl ht)
      | sort _ | ind _ _ | ctor _ _ _ | recTm _ _ | pi _ _ | lam _ | app _ _ | letBind _ _ _ | fix _ _ => cases ht
    | n, _, _, _, .deltaConst _ _ id ls body hu hlen, Δ, _, _, e, _, ht => by
      cases e with
      | const id0 ls0 =>
        have ⟨hid, hls⟩ := erConstInj ht
        subst hid; subst hls
        have hcl := erInstUnivClosed (levelAt ls) 0 (erase body) (eraseIsClosedAt 0 body (hc id body hu))
        have hsh := erShiftClosedEq 1 Δ.length _ (erIsClosedAtMono (Nat.zero_le _) _ hcl)
        exact ⟨erInstUniv (levelAt ls) (erase body), hsh.symm, .deltaConst n _ id ls body hu hlen⟩
      | var _ => exact False.elim (erShift1VarContra rfl ht)
      | sort _ | ind _ _ | ctor _ _ _ | recTm _ _ | pi _ _ | lam _ | app _ _ | letBind _ _ _ | fix _ _ => cases ht
    | n, _, _, _, .ind _ _ _ _, Δ, _, _, e, _, ht => by
      cases e with
      | ind tag0 ls0 => exact ⟨.ind tag0 ls0, ht, .ind n _ tag0 ls0⟩
      | var _ => exact False.elim (erShift1VarContra rfl ht)
      | sort _ | const _ _ | ctor _ _ _ | recTm _ _ | pi _ _ | lam _ | app _ _ | letBind _ _ _ | fix _ _ => cases ht
    | n, _, _, _, .ctor _ _ _ _ _, Δ, _, _, e, _, ht => by
      cases e with
      | ctor tag0 ci0 ls0 => exact ⟨.ctor tag0 ci0 ls0, ht, .ctor n _ tag0 ci0 ls0⟩
      | var _ => exact False.elim (erShift1VarContra rfl ht)
      | sort _ | const _ _ | ind _ _ | recTm _ _ | pi _ _ | lam _ | app _ _ | letBind _ _ _ | fix _ _ => cases ht
    | n, _, _, _, .recTm _ _ _ _, Δ, _, _, e, _, ht => by
      cases e with
      | recTm tag0 ls0 => exact ⟨.recTm tag0 ls0, ht, .recTm n _ tag0 ls0⟩
      | var _ => exact False.elim (erShift1VarContra rfl ht)
      | sort _ | const _ _ | ind _ _ | ctor _ _ _ | pi _ _ | lam _ | app _ _ | letBind _ _ _ | fix _ _ => cases ht
    | _, _, _, _, .pi ha hb, Δ, Γ, e₀, e, hctx, ht => by
      cases e with
      | pi a0 b0 =>
        have ⟨h1, h2⟩ := erPiInj ht
        have ⟨a', ha', hsa⟩ := erParStepNShiftInv hc he ha Δ Γ e₀ a0 hctx h1
        have ⟨b', hb', hsb⟩ := erParStepNShiftInv hc he hb (.bind :: Δ) Γ e₀ b0 (congrArg (List.cons .bind) hctx) h2
        exact ⟨.pi a' b', congr2 ErTm.pi ha' hb', .pi hsa hsb⟩
      | var _ => exact False.elim (erShift1VarContra rfl ht)
      | sort _ | const _ _ | ind _ _ | ctor _ _ _ | recTm _ _ | lam _ | app _ _ | letBind _ _ _ | fix _ _ => cases ht
    | _, _, _, _, .lam hb, Δ, Γ, e₀, e, hctx, ht => by
      have ⟨b0, heq, h2⟩ := erShift1EqLam ht.symm
      subst heq
      have ⟨b', hb', hsb⟩ := erParStepNShiftInv hc he hb (.bind :: Δ) Γ e₀ b0 (congrArg (List.cons .bind) hctx) h2
      exact ⟨.lam b', congrArg ErTm.lam hb', .lam hsb⟩
    | _, _, _, _, .app hf ha, Δ, Γ, e₀, e, hctx, ht => by
      have ⟨f0, a0, heq, h1, h2⟩ := erShift1EqApp ht.symm
      subst heq
      have ⟨f', hf', hsf⟩ := erParStepNShiftInv hc he hf Δ Γ e₀ f0 hctx h1
      have ⟨a', ha', hsa⟩ := erParStepNShiftInv hc he ha Δ Γ e₀ a0 hctx h2
      exact ⟨.app f' a', congr2 ErTm.app hf' ha', .app hsf hsa⟩
    | _, _, _, _, .letBind hty hv hb, Δ, Γ, e₀, e, hctx, ht => by
      cases e with
      | letBind t0 v0 b0 =>
        have ⟨h1, h2, h3⟩ := erLetBindInj ht
        have ⟨t', ht', hst⟩ := erParStepNShiftInv hc he hty Δ Γ e₀ t0 hctx h1
        have ⟨v', hv', hsv⟩ := erParStepNShiftInv hc he hv Δ Γ e₀ v0 hctx h2
        have ⟨b', hb', hsb⟩ := erParStepNShiftInv hc he hb (.defn v0 :: Δ) Γ e₀ b0 (by rw [hctx, h2]; rfl) h3
        exact ⟨.letBind t' v' b', congr3 ErTm.letBind ht' hv' hb', .letBind hst hsv hsb⟩
      | var _ => exact False.elim (erShift1VarContra rfl ht)
      | sort _ | const _ _ | ind _ _ | ctor _ _ _ | recTm _ _ | pi _ _ | lam _ | app _ _ | fix _ _ => cases ht
    | _, _, _, _, .fix hty hb, Δ, Γ, e₀, e, hctx, ht => by
      cases e with
      | fix t0 b0 =>
        have ⟨h1, h2⟩ := erFixInj ht
        have ⟨t', ht', hst⟩ := erParStepNShiftInv hc he hty Δ Γ e₀ t0 hctx h1
        have ⟨b', hb', hsb⟩ := erParStepNShiftInv hc he hb (.bind :: Δ) Γ e₀ b0 (congrArg (List.cons .bind) hctx) h2
        exact ⟨.fix t' b', congr2 ErTm.fix ht' hb', .fix hst hsb⟩
      | var _ => exact False.elim (erShift1VarContra rfl ht)
      | sort _ | const _ _ | ind _ _ | ctor _ _ _ | recTm _ _ | pi _ _ | lam _ | app _ _ | letBind _ _ _ => cases ht
    | _, _, _, _, .beta hb ha, Δ, Γ, e₀, e, hctx, ht => by
      have ⟨f0, a0, heq, h1, h2⟩ := erShift1EqApp ht.symm
      subst heq
      have ⟨b0, hf0, hb0⟩ := erShift1EqLam h1.symm
      subst hf0
      have ⟨b', hb', hsb⟩ := erParStepNShiftInv hc he hb (.bind :: Δ) Γ e₀ b0 (congrArg (List.cons .bind) hctx) hb0
      have ⟨a', ha', hsa⟩ := erParStepNShiftInv hc he ha Δ Γ e₀ a0 hctx h2
      refine ⟨erSubstTop a' b', ?_, .beta hsb hsa⟩
      unfold erSubstTop
      rw [ha', hb']
      change erSubstAt 0 (erShift 1 Δ.length a') (erShift 1 (Δ.length + 1) b') =
        erShift 1 Δ.length (erSubstAt 0 a' b')
      exact (erShiftSubstGe 1 Δ.length 0 (Nat.zero_le _) a' b').symm
    | _, _, _, _, .zeta hv hb, Δ, Γ, e₀, e, hctx, ht => by
      cases e with
      | letBind t0 v0 b0 =>
        have ⟨_, h2, h3⟩ := erLetBindInj ht
        have ⟨v', hv', hsv⟩ := erParStepNShiftInv hc he hv Δ Γ e₀ v0 hctx h2
        have ⟨b', hb', hsb⟩ := erParStepNShiftInv hc he hb (.defn v0 :: Δ) Γ e₀ b0 (by rw [hctx, h2]; rfl) h3
        refine ⟨erSubstTop v' b', ?_, .zeta hsv hsb⟩
        unfold erSubstTop
        rw [hv', hb']
        change erSubstAt 0 (erShift 1 Δ.length v') (erShift 1 (Δ.length + 1) b') =
          erShift 1 Δ.length (erSubstAt 0 v' b')
        exact (erShiftSubstGe 1 Δ.length 0 (Nat.zero_le _) v' b').symm
      | var _ => exact False.elim (erShift1VarContra rfl ht)
      | sort _ | const _ _ | ind _ _ | ctor _ _ _ | recTm _ _ | pi _ _ | lam _ | app _ _ | fix _ _ => cases ht
    | _, _, _, _, .eta (e := u) hu, Δ, Γ, e₀, e, hctx, ht => by
      have ⟨body0, heq, hbody⟩ := erShift1EqLam ht.symm
      subst heq
      have ⟨g0, v0, hbody0, hg, hv⟩ := erShift1EqApp hbody.symm
      subst hbody0
      have hv0 := erShift1EqVar0 hv.symm
      subst hv0
      have hfree : erFreeAt 0 g0 = false := by
        rw [← erFreeAtShiftGt Δ.length g0, ← hg]
        exact erFreeAtShift 0 u
      have hg0 : g0 = erShift 1 0 (erUnshift 0 g0) := (erShiftUnshiftOfFreeFalse 0 g0 hfree).symm
      have hueq : u = erShift 1 Δ.length (erUnshift 0 g0) :=
        erShift1Inj (c := 0)
          ((hg.trans (congrArg (erShift 1 (Δ.length + 1)) hg0)).trans
            (erShiftShift 1 1 0 Δ.length (Nat.zero_le _) (erUnshift 0 g0)))
      have ⟨e', hu', hst⟩ := erParStepNShiftInv hc he hu Δ Γ e₀ (erUnshift 0 g0) hctx hueq
      refine ⟨e', hu', ?_⟩
      rw [hg0]
      exact .eta hst
    | _, _, _, _, .iota tag ci d c recLvls clvls hd hget hplen hmlen hilen hcplen hflen hp hm hmins hfs,
      Δ, Γ, e₀, e, hctx, ht => by
      have ⟨h0, sp0, heq, hh0, hsp0⟩ := erShift1EqAppList ht.symm
      subst heq
      have hrec0 := erShift1EqRecTm hh0.symm
      subst hrec0
      have ⟨sp1, majL, hsp1, hpre, hmajL⟩ := erShiftListEqAppend hsp0.symm
      have ⟨maj0, hmaj0, hmajEq⟩ := erShiftListEqSingleton hmajL.symm
      subst hsp1; subst hmaj0
      have ⟨sp2, idxs0, hsp2, hpre2, hidxs⟩ := erShiftListEqAppend hpre.symm
      have ⟨sp3, mins0, hsp3, hpre3, hmins0⟩ := erShiftListEqAppend hpre2.symm
      have ⟨ps0, motL, hsp4, hps0, hmotL⟩ := erShiftListEqAppend hpre3.symm
      have ⟨mot0, hmot0, hmotEq⟩ := erShiftListEqSingleton hmotL.symm
      subst hsp2; subst hsp3; subst hsp4; subst hmot0
      have ⟨ch0, cargs0, hmajC, hch0, hcargs0⟩ := erShift1EqAppList hmajEq.symm
      subst hmajC
      have hctor0 := erShift1EqCtor hch0.symm
      subst hctor0
      have ⟨cps0, fs0, hcargs1, hcps0, hfs0⟩ := erShiftListEqAppend hcargs0.symm
      subst hcargs1
      have ⟨ps', hps', hsp⟩ := erParStepNListShiftInv hc he hp Δ Γ e₀ ps0 hctx hps0
      have ⟨mot', hmot', hsm⟩ := erParStepNShiftInv hc he hm Δ Γ e₀ mot0 hctx hmotEq
      have ⟨mins', hmins', hsmins⟩ := erParStepNListShiftInv hc he hmins Δ Γ e₀ mins0 hctx hmins0
      have ⟨fs', hfs', hsfs⟩ := erParStepNListShiftInv hc he hfs Δ Γ e₀ fs0 hctx hfs0
      have hplen0 : ps0.length = d.params.length := by
        have h := congrArg List.length hps0; rw [erShiftListLen] at h; exact h.symm.trans hplen
      have hmlen0 : mins0.length = d.ctors.length := by
        have h := congrArg List.length hmins0; rw [erShiftListLen] at h; exact h.symm.trans hmlen
      have hilen0 : idxs0.length = d.indices.length := by
        have h := congrArg List.length hidxs; rw [erShiftListLen] at h; exact h.symm.trans hilen
      have hcplen0 : cps0.length = d.params.length := by
        have h := congrArg List.length hcps0; rw [erShiftListLen] at h; exact h.symm.trans hcplen
      have hflen0 : fs0.length = c.fields.length := by
        have h := congrArg List.length hfs0; rw [erShiftListLen] at h; exact h.symm.trans hflen
      refine ⟨erIotaRhs tag ci d c recLvls ps' mot' mins' fs', ?_,
        .iota tag ci d c recLvls clvls hd hget hplen0 hmlen0 hilen0 hcplen0 hflen0 hsp hsm hsmins hsfs⟩
      rw [hps', hmot', hmins', hfs',
          erShiftIotaRhs (he tag d hd) hget recLvls ps' mot' mins' fs'
            ((erParStepNListLen hsp).symm.trans hplen0)
            ((erParStepNListLen hsfs).symm.trans hflen0) 1 Δ.length]

  private theorem erParStepNListShiftInv {env : DescIndEnv} {sig : DSig}
      (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env) :
      ∀ {n : Nat} {Γ' : List ErCtxEntry} {xs' ys' : List ErTm},
        ErParStepNList env sig n Γ' xs' ys' →
        ∀ (Δ Γ : List ErCtxEntry) (e₀ : ErCtxEntry) (xs : List ErTm),
          Γ' = erShiftCtx 1 Δ ++ e₀ :: Γ →
          xs' = erShiftList 1 Δ.length xs →
          ∃ ys, ys' = erShiftList 1 Δ.length ys ∧ ErParStepNList env sig n (Δ ++ Γ) xs ys
    | n, _, _, _, .nil _ _, _, _, _, [], _, _ => ⟨[], rfl, .nil n _⟩
    | _, _, _, _, .nil _ _, _, _, _, _ :: _, _, h => by cases h
    | _, _, _, _, .cons _ _, _, _, _, [], _, h => by cases h
    | _, _, _, _, .cons hx hxs, Δ, Γ, e₀, x :: xs, hctx, h => by
      have ⟨h1, h2⟩ := List.cons.inj h
      have ⟨y, hy, hsy⟩ := erParStepNShiftInv hc he hx Δ Γ e₀ x hctx h1
      have ⟨ys, hys, hsys⟩ := erParStepNListShiftInv hc he hxs Δ Γ e₀ xs hctx h2
      exact ⟨y :: ys, congr2 List.cons hy hys, .cons hsy hsys⟩
end

/-! ### Head/Spine Inversion Lemmas for `ErParStepN` (`.ctor` and `.recTm`) -/

private theorem erAppListHeadInj {h₁ h₂ : ErTm}
    (hn1 : (match h₁ with | .app _ _ => false | _ => true) = true)
    (hn2 : (match h₂ with | .app _ _ => false | _ => true) = true)
    {xs₁ xs₂ : List ErTm} (h : erAppList h₁ xs₁ = erAppList h₂ xs₂) :
    h₁ = h₂ ∧ xs₁ = xs₂ := by
  have hu := congrArg erUnapp h
  rw [erUnappAppList h₁ hn1 xs₁, erUnappAppList h₂ hn2 xs₂] at hu
  exact Prod.mk.inj hu

private theorem erParStepNAppListCtorInv {env : DescIndEnv} {sig : DSig}
    (tag ci : Nat) (ls : List XingLevel) :
    ∀ {n : Nat} {Γ : List ErCtxEntry} {xs : List ErTm} {u : ErTm},
      ErParStepN env sig n Γ (erAppList (.ctor tag ci ls) xs) u →
      ∃ xs', u = erAppList (.ctor tag ci ls) xs' ∧ ErParStepNList env sig n Γ xs xs' := by
  intro n Γ xs
  have hgen : ∀ (m : Nat) (ys : List ErTm) {u : ErTm}, ys.length = m →
      ErParStepN env sig n Γ (erAppList (.ctor tag ci ls) ys) u →
      ∃ ys', u = erAppList (.ctor tag ci ls) ys' ∧ ErParStepNList env sig n Γ ys ys' := by
    intro m
    induction m generalizing n with
    | zero =>
      intro ys u hlen hstep
      cases ys with
      | nil =>
        generalize hL : ErTm.ctor tag ci ls = lhs at hstep
        cases hstep with
        | ctor =>
          have ⟨ht, hci, hls⟩ := erCtorInj hL
          subst ht; subst hci; subst hls
          exact ⟨[], rfl, .nil n Γ⟩
        | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          have ⟨hh, _⟩ := erAppListHeadInj (h₁ := .ctor tag ci ls) (h₂ := .recTm _ _) (xs₁ := []) rfl rfl hL
          cases hh
        | var _ _ _ | deltaLocal _ _ _ _ _ _ | sort _ _ _ | const _ _ _ _ | deltaConst _ _ _ _ _ _ _
        | ind _ _ _ _ | recTm _ _ _ _ | pi _ _ | lam _ | app _ _ | letBind _ _ _ | fix _ _
        | beta _ _ | zeta _ _ | eta _ => cases hL
      | cons _ _ => cases hlen
    | succ m ih =>
      intro ys u hlen hstep
      have ⟨init, last, hys, hinit⟩ := listSplitLast m ys hlen
      subst hys
      rw [erAppListAppend] at hstep
      change ErParStepN env sig n Γ (.app (erAppList (.ctor tag ci ls) init) last) u at hstep
      generalize hLHS : ErTm.app (erAppList (.ctor tag ci ls) init) last = lhs at hstep
      cases hstep with
      | app hf ha =>
        have ⟨hfeq, haeq⟩ := erAppInj hLHS
        subst hfeq; subst haeq
        have ⟨init', hu', hlist⟩ := ih init hinit hf
        subst hu'
        refine ⟨init' ++ [_], ?_, erParStepNListAppend (erParStepNListMono (Nat.le_succ _) hlist) (.cons (erParStepNMono (Nat.le_succ _) ha) (.nil _ Γ))⟩
        rw [erAppListAppend]; rfl
      | beta _ _ =>
        have ⟨hfeq, _⟩ := erAppInj hLHS
        have hnl := erAppListNotLam (h := .ctor tag ci ls) rfl init
        rw [hfeq] at hnl; exact Bool.noConfusion hnl
      | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        have h1 := (erAppListAppend (.ctor tag ci ls) init [last]).trans hLHS
        have ⟨hh, _⟩ := erAppListHeadInj rfl rfl h1
        cases hh
      | var _ _ _ | deltaLocal _ _ _ _ _ _ | sort _ _ _ | const _ _ _ _ | deltaConst _ _ _ _ _ _ _
      | ind _ _ _ _ | ctor _ _ _ _ _ | recTm _ _ _ _ | pi _ _ | lam _ | letBind _ _ _ | fix _ _
      | zeta _ _ | eta _ => cases hLHS
  intro u hstep
  exact hgen xs.length xs rfl hstep

private theorem erParStepNAppListRecInv {env : DescIndEnv} {sig : DSig}
    (tag : Nat) (ls : List XingLevel) (d : IndDesc) (hd : env tag = some d) :
    ∀ {n : Nat} {Γ : List ErCtxEntry} {xs : List ErTm} {u : ErTm},
      xs.length ≤ d.params.length + 1 + d.ctors.length + d.indices.length →
      ErParStepN env sig n Γ (erAppList (.recTm tag ls) xs) u →
      ∃ xs', u = erAppList (.recTm tag ls) xs' ∧ ErParStepNList env sig n Γ xs xs' := by
  intro n Γ xs
  have hgen : ∀ (m : Nat) (ys : List ErTm) {u : ErTm}, ys.length = m →
      m ≤ d.params.length + 1 + d.ctors.length + d.indices.length →
      ErParStepN env sig n Γ (erAppList (.recTm tag ls) ys) u →
      ∃ ys', u = erAppList (.recTm tag ls) ys' ∧ ErParStepNList env sig n Γ ys ys' := by
    intro m
    induction m generalizing n with
    | zero =>
      intro ys u hlen _ hstep
      cases ys with
      | nil =>
        generalize hLHS : ErTm.recTm tag ls = lhs at hstep
        cases hstep with
        | recTm =>
          have ⟨ht, hls⟩ := erRecTmInj hLHS
          subst ht; subst hls
          exact ⟨[], rfl, .nil n Γ⟩
        | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          have ⟨_, hxs⟩ := erAppListHeadInj (h₁ := .recTm tag ls) (h₂ := .recTm _ _) (xs₁ := []) rfl rfl hLHS
          have hlen0 := congrArg List.length hxs
          rw [listLengthAppend] at hlen0
          exact absurd hlen0 (Nat.noConfusion)
        | var _ _ _ | deltaLocal _ _ _ _ _ _ | sort _ _ _ | const _ _ _ _ | deltaConst _ _ _ _ _ _ _
        | ind _ _ _ _ | ctor _ _ _ _ _ | pi _ _ | lam _ | app _ _ | letBind _ _ _ | fix _ _
        | beta _ _ | zeta _ _ | eta _ => cases hLHS
      | cons _ _ => cases hlen
    | succ m ih =>
      intro ys u hlen hle hstep
      have ⟨init, last, hys, hinit⟩ := listSplitLast m ys hlen
      subst hys
      rw [erAppListAppend] at hstep
      change ErParStepN env sig n Γ (.app (erAppList (.recTm tag ls) init) last) u at hstep
      generalize hLHS : ErTm.app (erAppList (.recTm tag ls) init) last = lhs at hstep
      cases hstep with
      | app hf ha =>
        have ⟨hfeq, haeq⟩ := erAppInj hLHS
        subst hfeq; subst haeq
        have ⟨init', hu', hlist⟩ := ih init hinit (Nat.le_of_lt hle) hf
        subst hu'
        refine ⟨init' ++ [_], ?_, erParStepNListAppend (erParStepNListMono (Nat.le_succ _) hlist) (.cons (erParStepNMono (Nat.le_succ _) ha) (.nil _ Γ))⟩
        rw [erAppListAppend]; rfl
      | beta _ _ =>
        have ⟨hfeq, _⟩ := erAppInj hLHS
        have hnl := erAppListNotLam (h := .recTm tag ls) rfl init
        rw [hfeq] at hnl; exact Bool.noConfusion hnl
      | iota tag2 _ d2 _ _ _ hd2 _ hp2 hm2 hi2 _ _ _ _ _ _ =>
        have h1 := (erAppListAppend (.recTm tag ls) init [last]).trans hLHS
        have ⟨hh, hxs⟩ := erAppListHeadInj rfl rfl h1
        have ⟨htag, _⟩ := erRecTmInj hh
        subst htag
        have hdEq : d = d2 := Option.some.inj (hd.symm.trans hd2)
        subst hdEq
        have hlenEq := congrArg List.length hxs
        rw [listLengthAppend, hinit, listLengthAppend, listLengthAppend, listLengthAppend, listLengthAppend,
            hp2, hm2, hi2] at hlenEq
        change m + 1 = d.params.length + 1 + d.ctors.length + d.indices.length + 1 at hlenEq
        rw [hlenEq] at hle
        exact absurd hle (Nat.not_succ_le_self _)
      | var _ _ _ | deltaLocal _ _ _ _ _ _ | sort _ _ _ | const _ _ _ _ | deltaConst _ _ _ _ _ _ _
      | ind _ _ _ _ | ctor _ _ _ _ _ | recTm _ _ _ _ | pi _ _ | lam _ | letBind _ _ _ | fix _ _
      | zeta _ _ | eta _ => cases hLHS
  intro u hle hstep
  exact hgen xs.length xs rfl hle hstep

/-! ### Takahashi Triangle, Diamond, and Church–Rosser for `ErParStep` (`β + ζ + ι + δ_local + δ_const + η`) -/

/-- Two-context variable development invariant at depth `n` for `erParStepTriangleStrong`. -/
def ErVarDevOkN (n : Nat) (env : DescIndEnv) (sig : DSig)
    (Γ₁ Γ₂ : List ErCtxEntry) (f : Nat → ErTm) : Prop :=
  (∀ k, ErParStep env sig Γ₂ (.var k) (f k)) ∧
  (∀ m, m ≤ n → ∀ k v v', erLookupVal Γ₁ k = some v →
    ErParStepN env sig m Γ₁ v v' → ErParStep env sig Γ₂ v' (f k))

private theorem erVarDevOkNMono {m n : Nat} {env : DescIndEnv} {sig : DSig}
    {Γ₁ Γ₂ : List ErCtxEntry} {f : Nat → ErTm} (hle : m ≤ n) (h : ErVarDevOkN n env sig Γ₁ Γ₂ f) :
    ErVarDevOkN m env sig Γ₁ Γ₂ f :=
  ⟨h.1, fun k hkm => h.2 k (Nat.le_trans hkm hle)⟩

private theorem erVarDevOkNLift {n : Nat} {env : DescIndEnv} {sig : DSig}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    {Γ₁ Γ₂ : List ErCtxEntry} {f : Nat → ErTm} (h : ErVarDevOkN n env sig Γ₁ Γ₂ f) :
    ErVarDevOkN n env sig (.bind :: Γ₁) (.bind :: Γ₂) (erLiftVar f) := by
  refine ⟨?_, ?_⟩
  · intro k
    cases k with
    | zero => exact .var _ 0
    | succ k => exact erParStepShiftHead hc he Γ₂ .bind (h.1 k)
  · intro m hmn k v v' hl hv
    cases k with
    | zero => cases hl
    | succ k =>
      rw [erLookupValSucc] at hl
      cases hl0 : erLookupVal Γ₁ k with
      | none => rw [hl0] at hl; cases hl
      | some v0 =>
        rw [hl0] at hl
        cases Option.some.inj hl
        have ⟨v0', hv'eq, hst0⟩ := erParStepNShiftInv hc he hv [] Γ₁ .bind v0 rfl rfl
        rw [hv'eq]
        exact erParStepShiftHead hc he Γ₂ .bind (h.2 m hmn k v0 v0' hl0 hst0)

private theorem erParStepToDevWith {env : DescIndEnv} {sig : DSig}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env) :
    ∀ {Γ : List ErCtxEntry} {f : Nat → ErTm},
      (∀ k, ErParStep env sig Γ (.var k) (f k)) →
      ∀ t : ErTm, ErParStep env sig Γ t (erDevWith env sig f t) := by
  intro Γ f hf t
  have hgen : ∀ (n : Nat) {Γ : List ErCtxEntry} {f : Nat → ErTm},
      (∀ k, ErParStep env sig Γ (.var k) (f k)) →
      ∀ t : ErTm, erTmSize t ≤ n → ErParStep env sig Γ t (erDevWith env sig f t) := by
    intro n
    induction n with
    | zero => intro _ _ _ t hsz; cases t <;> exact absurd hsz (Nat.not_succ_le_zero _)
    | succ n ih =>
      intro Γ f hf t hsz
      have hLift : ∀ k, ErParStep env sig (.bind :: Γ) (.var k) (erLiftVar f k) := by
        intro k; cases k with | zero => exact .var _ 0 | succ k => exact erParStepShiftHead hc he Γ .bind (hf k)
      cases t with
      | var k => exact hf k
      | sort l => exact .sort Γ l
      | const id ls =>
        change ErParStep env sig Γ (.const id ls) (match sig.unfoldOf id with
          | some body => match natEqBool ls.length (sig.arity id) with
            | true => erInstUniv (levelAt ls) (erase body) | false => .const id ls
          | none => .const id ls)
        cases hu : sig.unfoldOf id with
        | none => exact .const Γ id ls
        | some body =>
          cases hlen : natEqBool ls.length (sig.arity id) with
          | false => exact .const Γ id ls
          | true => exact .deltaConst Γ id ls body hu (natEqBoolTrue hlen)
      | ind tag ls => exact .ind Γ tag ls
      | ctor tag ci ls => exact .ctor Γ tag ci ls
      | recTm tag ls => exact .recTm Γ tag ls
      | pi a b =>
        have h1 := Nat.le_of_succ_le_succ hsz
        exact .pi (ih hf a (Nat.le_trans (Nat.le_add_right _ _) h1))
          (ih hLift b (Nat.le_trans (Nat.le_add_left _ _) h1))
      | fix ty b =>
        have h1 := Nat.le_of_succ_le_succ hsz
        exact .fix (ih hf ty (Nat.le_trans (Nat.le_add_right _ _) h1))
          (ih hLift b (Nat.le_trans (Nat.le_add_left _ _) h1))
      | letBind ty v b =>
        have h1 := Nat.le_of_succ_le_succ hsz
        have hv := ih hf v (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) h1)
        have hDef : ∀ k, ErParStep env sig (.defn v :: Γ) (.var k) (erDefnVar (erDevWith env sig f v) f k) := by
          intro k
          cases k with
          | zero => exact .deltaLocal _ 0 (erShift 1 0 v) _ rfl (erParStepShiftHead hc he Γ (.defn v) hv)
          | succ k => exact erParStepShiftHead hc he Γ (.defn v) (hf k)
        exact .zeta hv (ih hDef b (Nat.le_trans (Nat.le_add_left _ _) h1))
      | lam body =>
        have h1 := Nat.le_of_succ_le_succ hsz
        cases erTmEtaOrNot body with
        | inl heta =>
          have ⟨e, hbEq⟩ := heta; subst hbEq
          have hszE : erTmSize e ≤ n := by
            rw [← erTmSizeShift 1 0 e]
            exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)) h1
          rw [erDevWithEta hc he f e]
          exact .eta (ih hf e hszE)
        | inr hne =>
          rw [erDevWithLamNotEta env sig f hne]
          exact .lam (ih hLift body h1)
      | app fn arg =>
        have h1 := Nat.le_of_succ_le_succ hsz
        have hszFn := Nat.le_trans (Nat.le_add_right _ _) h1
        have hszArg := Nat.le_trans (Nat.le_add_left _ _) h1
        cases erTmLamOrNot fn with
        | inl hlam =>
          have ⟨b, hfnEq⟩ := hlam; subst hfnEq
          exact .beta (ih hLift b (Nat.le_trans (Nat.le_succ _) hszFn)) (ih hf arg hszArg)
        | inr hnl =>
          rw [erDevWithAppNotLam env sig f hnl arg]
          cases hmi : erMatchIota env fn arg (erDevWith env sig f fn) (erDevWith env sig f arg) with
          | none => exact .app (ih hf fn hszFn) (ih hf arg hszArg)
          | some rhs =>
            unfold erMatchIota at hmi
            cases hu1 : erUnapp fn with
            | mk hfn pre =>
              cases hu2 : erUnapp arg with
              | mk harg cargs =>
                rw [hu1, hu2] at hmi; dsimp only at hmi
                cases hfn with
                | recTm tag recLvls =>
                  cases harg with
                  | ctor tag' ci clvls =>
                    dsimp only at hmi
                    cases ht : natEqBool tag tag' with
                    | false => rw [ht] at hmi; cases hmi
                    | true =>
                      rw [ht] at hmi; dsimp only at hmi
                      have hteq := natEqBoolTrue ht; subst hteq
                      cases hd : env tag with
                      | none => rw [hd] at hmi; cases hmi
                      | some d =>
                        rw [hd] at hmi; dsimp only at hmi
                        cases hget : getCtorDesc d.ctors ci with
                        | none => rw [hget] at hmi; cases hmi
                        | some c =>
                          rw [hget] at hmi; dsimp only at hmi
                          cases hchk : natEqBool pre.length (d.params.length + 1 + d.ctors.length + d.indices.length) &&
                              natEqBool cargs.length (d.params.length + c.fields.length) with
                          | false => rw [hchk] at hmi; cases hmi
                          | true =>
                            rw [hchk] at hmi; dsimp only at hmi
                            have ⟨hpreB, hcargsB⟩ := boolAndTrue hchk
                            have hpreL := natEqBoolTrue hpreB
                            have hcargsL := natEqBoolTrue hcargsB
                            have hfnEq : fn = erAppList (.recTm tag recLvls) pre := by
                              have h := erAppListUnapp fn; rw [hu1] at h; exact h.symm
                            have hargEq : arg = erAppList (.ctor tag ci clvls) cargs := by
                              have h := erAppListUnapp arg; rw [hu2] at h; exact h.symm
                            have hdfn : erDevWith env sig f (erAppList (.recTm tag recLvls) pre) =
                                erAppList (.recTm tag recLvls) (pre.map (erDevWith env sig f)) :=
                              erDevWithAppListRec env sig f tag recLvls d hd pre (by rw [hpreL]; exact Nat.le_refl _)
                            have hdarg : erDevWith env sig f (erAppList (.ctor tag ci clvls) cargs) =
                                erAppList (.ctor tag ci clvls) (cargs.map (erDevWith env sig f)) :=
                              erDevWithAppListCtor env sig f tag ci clvls cargs
                            rw [hfnEq, hargEq, hdfn, hdarg,
                                erUnappAppList (.recTm tag recLvls) rfl _,
                                erUnappAppList (.ctor tag ci clvls) rfl _] at hmi
                            dsimp only at hmi
                            rw [listMapLen, listMapLen, hpreL, hcargsL, natEqBoolRefl, natEqBoolRefl,
                                boolAndIntro rfl rfl] at hmi
                            dsimp only at hmi
                            cases Option.some.inj hmi
                            let P := d.params.length
                            let C := d.ctors.length
                            let M := d.indices.length
                            let F := c.fields.length
                            have hpreDecomp : pre = listTake P pre ++ [erGetTmOrSort0 pre P] ++
                                listTake C (listDrop (P + 1) pre) ++ listDrop (P + 1 + C) pre := by
                              have hle1 : P < pre.length := by
                                rw [hpreL]
                                exact Nat.lt_of_lt_of_le (Nat.lt_succ_self P)
                                  (Nat.le_trans (Nat.le_add_right _ C) (Nat.le_add_right _ M))
                              have hdrop1 : listDrop P pre = erGetTmOrSort0 pre P :: listDrop (P + 1) pre := by
                                have aux : ∀ (k : Nat) (xs : List ErTm), k < xs.length →
                                    listDrop k xs = erGetTmOrSort0 xs k :: listDrop (k + 1) xs := by
                                  intro k; induction k with
                                  | zero => intro xs h; cases xs with | nil => exact absurd h (Nat.not_lt_zero _) | cons _ _ => rfl
                                  | succ k ihk => intro xs h; cases xs with | nil => exact absurd h (Nat.not_lt_zero _) | cons _ xs => exact ihk xs (Nat.lt_of_succ_lt_succ h)
                                exact aux P pre hle1
                              have hdrop2 : listDrop C (listDrop (P + 1) pre) = listDrop (P + 1 + C) pre := by
                                have aux : ∀ (a b : Nat) (xs : List ErTm), listDrop b (listDrop a xs) = listDrop (a + b) xs := by
                                  intro a; induction a with
                                  | zero => intro b xs; rw [Nat.zero_add]; rfl
                                  | succ a iha =>
                                    intro b xs
                                    cases xs with
                                    | nil =>
                                      have hdn : ∀ m, listDrop m ([] : List ErTm) = [] := by intro m; cases m <;> rfl
                                      rw [hdn (a + 1), hdn b, hdn (a + 1 + b)]
                                    | cons _ xs =>
                                      have h1 : (a + 1) + b = (a + b) + 1 := by rw [Nat.add_assoc, Nat.add_comm 1 b, ← Nat.add_assoc]
                                      rw [h1]; exact iha b xs
                                exact aux (P + 1) C pre
                              conv => lhs; rw [← listTakeDrop P pre, hdrop1]
                              conv => lhs; rw [← listTakeDrop C (listDrop (P + 1) pre), hdrop2]
                              change listTake P pre ++ ([erGetTmOrSort0 pre P] ++ (listTake C (listDrop (P + 1) pre) ++ listDrop (P + 1 + C) pre)) = _
                              rw [← listAppendAssoc, ← listAppendAssoc]
                            have hcargsDecomp : cargs = listTake P cargs ++ listDrop P cargs :=
                              (listTakeDrop P cargs).symm
                            have hTakeLenP : (listTake P pre).length = P :=
                              listTakeLenLe P pre (by rw [hpreL]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
                            have hTakeLenC : (listTake C (listDrop (P + 1) pre)).length = C :=
                              listTakeLenLe C _ (by rw [listDropLen, hpreL, Nat.add_assoc, natAddSubCancelLeft]; exact Nat.le_add_right _ _)
                            have hDropLenM : (listDrop (P + 1 + C) pre).length = M := by
                              rw [listDropLen, hpreL, natAddSubCancelLeft]
                            have hTakeLenCP : (listTake P cargs).length = P :=
                              listTakeLenLe P cargs (by rw [hcargsL]; exact Nat.le_add_right _ _)
                            have hDropLenF : (listDrop P cargs).length = F := by
                              rw [listDropLen, hcargsL, natAddSubCancelLeft]
                            have hElemStep : ∀ (h : ErTm) (xs : List ErTm), erTmSize (erAppList h xs) ≤ n →
                                ErParStepList env sig Γ xs (xs.map (erDevWith env sig f)) := by
                              intro h xs
                              induction xs generalizing h with
                              | nil => intro _; exact .nil Γ
                              | cons x xs ihx =>
                                intro hle
                                have hle' : erTmSize (erAppList (.app h x) xs) ≤ n := hle
                                have hleHead : ∀ (h0 : ErTm) (ys : List ErTm), erTmSize h0 ≤ erTmSize (erAppList h0 ys) := by
                                  intro h0 ys; induction ys generalizing h0 with
                                  | nil => exact Nat.le_refl _
                                  | cons y ys ihy =>
                                    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)) (ihy (.app h0 y))
                                have hAppLe : erTmSize h + erTmSize x + 1 ≤ n :=
                                  Nat.le_trans (hleHead (.app h x) xs) hle'
                                have hxLe : erTmSize x ≤ n :=
                                  Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)) hAppLe
                                exact .cons (ih hf x hxLe) (ihx (.app h x) hle')
                            have hpreSteps : ErParStepList env sig Γ pre (pre.map (erDevWith env sig f)) := by
                              rw [hfnEq] at hszFn; exact hElemStep _ pre hszFn
                            have hcargsSteps : ErParStepList env sig Γ cargs (cargs.map (erDevWith env sig f)) := by
                              rw [hargEq] at hszArg; exact hElemStep _ cargs hszArg
                            have hDropStep : ∀ (k : Nat) {xs ys : List ErTm},
                                ErParStepList env sig Γ xs ys → ErParStepList env sig Γ (listDrop k xs) (listDrop k ys) := by
                              intro k; induction k with
                              | zero => intro _ _ h; exact h
                              | succ k ihk => intro _ _ h; cases h with | nil => exact .nil Γ | cons _ hs => exact ihk hs
                            have hAppEq : ErTm.app (erAppList (.recTm tag recLvls)
                                (listTake P pre ++ [erGetTmOrSort0 pre P] ++
                                  listTake C (listDrop (P + 1) pre) ++ listDrop (P + 1 + C) pre))
                                (erAppList (.ctor tag ci clvls) (listTake P cargs ++ listDrop P cargs)) =
                                erAppList (.recTm tag recLvls)
                                  (listTake P pre ++ [erGetTmOrSort0 pre P] ++
                                    listTake C (listDrop (P + 1) pre) ++ listDrop (P + 1 + C) pre ++
                                    [erAppList (.ctor tag ci clvls) (listTake P cargs ++ listDrop P cargs)]) :=
                              (erAppListAppend (.recTm tag recLvls) _ [_]).symm
                            have hStep : ErParStep env sig Γ
                                (erAppList (.recTm tag recLvls)
                                  (listTake P pre ++ [erGetTmOrSort0 pre P] ++
                                    listTake C (listDrop (P + 1) pre) ++ listDrop (P + 1 + C) pre ++
                                    [erAppList (.ctor tag ci clvls) (listTake P cargs ++ listDrop P cargs)]))
                                (erIotaRhs tag ci d c recLvls
                                  (listTake P (pre.map (erDevWith env sig f)))
                                  (erGetTmOrSort0 (pre.map (erDevWith env sig f)) P)
                                  (listTake C (listDrop (P + 1) (pre.map (erDevWith env sig f))))
                                  (listDrop P (cargs.map (erDevWith env sig f)))) :=
                              .iota tag ci d c recLvls clvls hd hget
                                hTakeLenP hTakeLenC hDropLenM hTakeLenCP hDropLenF
                                (erParStepListTake P hpreSteps)
                                (erParStepListGetTm hpreSteps P)
                                (erParStepListTake C (hDropStep (P + 1) hpreSteps))
                                (hDropStep P hcargsSteps)
                            rw [hfnEq, hargEq]
                            rw [← hAppEq] at hStep
                            rw [← hpreDecomp, ← hcargsDecomp] at hStep
                            exact hStep
                  | var _ | sort _ | const _ _ | ind _ _ | recTm _ _ | pi _ _ | lam _ | app _ _ | letBind _ _ _ | fix _ _ => cases hmi
                | var _ | sort _ | const _ _ | ind _ _ | ctor _ _ _ | pi _ _ | lam _ | app _ _ | letBind _ _ _ | fix _ _ => cases hmi
  exact hgen (erTmSize t) hf t (Nat.le_refl _)

private theorem erParStepAppEtaAux {env : DescIndEnv} {sig : DSig}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    {n : Nat}
    (ih : ∀ m, m ≤ n → ∀ {Γ₁ Γ₂ : List ErCtxEntry} {t u : ErTm} {f : Nat → ErTm},
      ErVarDevOkN m env sig Γ₁ Γ₂ f → ErParStepN env sig m Γ₁ t u →
      ErParStep env sig Γ₂ u (erDevWith env sig f t)) :
    ∀ (k : Nat), k ≤ n →
      ∀ {Γ₁ Γ₂ : List ErCtxEntry} {e e' a a' : ErTm} {f : Nat → ErTm},
        ErVarDevOkN n env sig Γ₁ Γ₂ f →
        ErParStepN env sig k Γ₁ e e' →
        ErParStepN env sig n Γ₁ a a' →
        ErParStep env sig Γ₂ (.app e' a')
          (erSubstTop (erDevWith env sig f a)
            (erDevWith env sig (erLiftVar f) (.app (erShift 1 0 e) (.var 0)))) := by
  have hNonLam : ∀ (e : ErTm) (f : Nat → ErTm) (a : ErTm),
      (match e with | .lam _ => false | _ => true) = true →
      erSubstTop (erDevWith env sig f a)
        (erDevWith env sig (erLiftVar f) (.app (erShift 1 0 e) (.var 0))) =
      .app (erDevWith env sig f e) (erDevWith env sig f a) := by
    intro e f a hnl
    rw [erDevWithAppNotLam env sig (erLiftVar f) (erShift1NotLam 0 hnl) (.var 0)]
    have hmi : erMatchIota env (erShift 1 0 e) (.var 0)
        (erDevWith env sig (erLiftVar f) (erShift 1 0 e)) (.var 0) = none := by
      unfold erMatchIota
      cases erUnapp (erShift 1 0 e) with
      | mk h _ => cases h <;> rfl
    change erSubstTop (erDevWith env sig f a)
      (match erMatchIota env (erShift 1 0 e) (.var 0)
          (erDevWith env sig (erLiftVar f) (erShift 1 0 e)) (.var 0) with
        | some rhs => rhs
        | none => .app (erDevWith env sig (erLiftVar f) (erShift 1 0 e)) (.var 0)) = _
    rw [hmi, erDevWithLiftShift hc he f e]
    unfold erSubstTop
    change ErTm.app (erSubstAt 0 (erDevWith env sig f a) (erShift 1 0 (erDevWith env sig f e)))
      (erDevWith env sig f a) = _
    rw [erSubstShift 0]
  intro k
  induction k with
  | zero =>
    intro hkn Γ₁ Γ₂ e e' a a' f hok heStep haStep
    cases erTmLamOrNot e with
    | inl hlam =>
      have ⟨b0, heEq⟩ := hlam; subst heEq
      have hImp : ∀ {m : Nat} {lhs rhs : ErTm},
          ErParStepN env sig m Γ₁ lhs rhs → m = 0 → lhs = .lam b0 → False := by
        intro m lhs rhs hstep hm hlhs
        cases hstep with
        | var _ _ _ | sort _ _ _ | const _ _ _ _ | deltaConst _ _ _ _ _ _ _
        | ind _ _ _ _ | ctor _ _ _ _ _ | recTm _ _ _ _ => cases hlhs
        | deltaLocal _ _ _ _ _ _ | pi _ _ | lam _ | app _ _ | letBind _ _ _ | fix _ _
        | beta _ _ | zeta _ _ | eta _ | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => cases hm
      exact False.elim (hImp heStep rfl rfl)
    | inr hnl =>
      rw [hNonLam e f a hnl]
      exact .app (ih 0 hkn (erVarDevOkNMono hkn hok) heStep) (ih n (Nat.le_refl n) hok haStep)
  | succ k ihk =>
    intro hkn Γ₁ Γ₂ e e' a a' f hok heStep haStep
    cases erTmLamOrNot e with
    | inl hlam =>
      have ⟨b0, heEq⟩ := hlam; subst heEq
      have hdev : erDevWith env sig (erLiftVar f) (.app (erShift 1 0 (.lam b0)) (.var 0)) =
          erDevWith env sig (erLiftVar f) b0 := by
        change erSubstTop (.var 0) (erDevWith env sig (erLiftVar (erLiftVar f)) (erShift 1 1 b0)) =
          erDevWith env sig (erLiftVar f) b0
        have hsh := erDevWithShift hc he 1 (erShiftLiftVar 0 (f₁ := f) (f₂ := erLiftVar f) (fun _ => rfl)) b0
        rw [← hsh]
        exact erSubstTopVar0Shift1 0 (erDevWith env sig (erLiftVar f) b0)
      rw [hdev]
      have hStepAux : ∀ {m : Nat} {lhs : ErTm},
          ErParStepN env sig m Γ₁ lhs e' → m = k + 1 → lhs = .lam b0 →
          ErParStep env sig Γ₂ (.app e' a')
            (erSubstTop (erDevWith env sig f a) (erDevWith env sig (erLiftVar f) b0)) := by
        intro m lhs hstep hm hlhs
        cases hstep with
        | lam hb0 =>
          have hbeq := erLamInj hlhs; subst hbeq
          rw [Nat.succ.inj hm] at hb0
          have hkn' : k ≤ n := Nat.le_of_lt hkn
          exact .beta (ih k hkn' (erVarDevOkNLift hc he (erVarDevOkNMono hkn' hok)) hb0)
            (ih n (Nat.le_refl n) hok haStep)
        | eta he2 =>
          have hbeq := erLamInj hlhs; subst hbeq
          rw [Nat.succ.inj hm] at he2
          exact ihk (Nat.le_of_lt hkn) hok he2 haStep
        | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          have ⟨hh, _⟩ := erAppListHeadInj (h₁ := .lam b0) (h₂ := .recTm _ _) (xs₁ := []) rfl rfl hlhs.symm
          cases hh
        | var _ _ _ | deltaLocal _ _ _ _ _ _ | sort _ _ _ | const _ _ _ _ | deltaConst _ _ _ _ _ _ _
        | ind _ _ _ _ | ctor _ _ _ _ _ | recTm _ _ _ _ | pi _ _ | app _ _ | letBind _ _ _ | fix _ _
        | beta _ _ | zeta _ _ => cases hlhs
      exact hStepAux heStep rfl rfl
    | inr hnl =>
      rw [hNonLam e f a hnl]
      exact .app (ih (k + 1) hkn (erVarDevOkNMono hkn hok) heStep) (ih n (Nat.le_refl n) hok haStep)

private theorem erParStepNListMap {env : DescIndEnv} {sig : DSig} {k : Nat}
    {Γ₁ Γ₂ : List ErCtxEntry} {g : ErTm → ErTm}
    (hg : ∀ {x y : ErTm}, ErParStepN env sig k Γ₁ x y → ErParStep env sig Γ₂ y (g x)) :
    ∀ {xs ys : List ErTm}, ErParStepNList env sig k Γ₁ xs ys →
      ErParStepList env sig Γ₂ ys (xs.map g)
  | _, _, .nil _ _ => .nil Γ₂
  | _, _, .cons hx hxs => .cons (hg hx) (erParStepNListMap hg hxs)

private theorem erParStepNVar0Bind {env : DescIndEnv} {sig : DSig} {n : Nat}
    {Γ : List ErCtxEntry} {u : ErTm}
    (h : ErParStepN env sig n (.bind :: Γ) (.var 0) u) : u = .var 0 := by
  have aux : ∀ {a b : ErTm}, ErParStepN env sig n (.bind :: Γ) a b → a = .var 0 → b = .var 0 := by
    intro a b hab ha
    cases hab with
    | var _ _ _ => exact ha
    | deltaLocal _ k _ _ hl _ =>
      have hk : k = 0 := erVarInj ha
      subst hk; cases hl
    | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      have ⟨hh, _⟩ := erAppListHeadInj (h₁ := .var 0) (h₂ := .recTm _ _) (xs₁ := []) rfl rfl ha.symm
      cases hh
    | sort _ _ _ | const _ _ _ _ | deltaConst _ _ _ _ _ _ _ | ind _ _ _ _ | ctor _ _ _ _ _
    | recTm _ _ _ _ | pi _ _ | lam _ | app _ _ | letBind _ _ _ | fix _ _ | beta _ _ | zeta _ _ | eta _ =>
      cases ha
  exact aux h rfl

/-- Strong `Nat`-induction Takahashi triangle lemma for `β + ζ + ι + δ_local + δ_const + η`
    (pure structural recursion on `n : Nat`, zero `WellFounded.fix`). -/
private theorem erParStepTriangleStrong {env : DescIndEnv} {sig : DSig}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env) :
    ∀ (n : Nat) (m : Nat), m ≤ n →
      ∀ {Γ₁ Γ₂ : List ErCtxEntry} {t u : ErTm} {f : Nat → ErTm},
        ErVarDevOkN m env sig Γ₁ Γ₂ f →
        ErParStepN env sig m Γ₁ t u →
        ErParStep env sig Γ₂ u (erDevWith env sig f t) := by
  intro n
  induction n with
  | zero =>
    intro m hm Γ₁ Γ₂ t u f hok hstep
    have hm0 : m = 0 := Nat.le_zero.mp hm; subst hm0
    cases hstep with
    | var _ _ k => exact hok.1 k
    | sort _ _ l => exact .sort Γ₂ l
    | const _ _ id ls =>
      change ErParStep env sig Γ₂ (.const id ls) (match sig.unfoldOf id with
        | some body => match natEqBool ls.length (sig.arity id) with
          | true => erInstUniv (levelAt ls) (erase body) | false => .const id ls
        | none => .const id ls)
      cases hu : sig.unfoldOf id with
      | none => exact .const Γ₂ id ls
      | some body =>
        cases hlen : natEqBool ls.length (sig.arity id) with
        | false => exact .const Γ₂ id ls
        | true => exact .deltaConst Γ₂ id ls body hu (natEqBoolTrue hlen)
    | deltaConst _ _ id ls body hu hlen =>
      change ErParStep env sig Γ₂ (erInstUniv (levelAt ls) (erase body)) (match sig.unfoldOf id with
        | some body' => match natEqBool ls.length (sig.arity id) with
          | true => erInstUniv (levelAt ls) (erase body') | false => .const id ls
        | none => .const id ls)
      rw [hu, hlen, natEqBoolRefl]
      exact erParStepRefl Γ₂ _
    | ind _ _ tag ls => exact .ind Γ₂ tag ls
    | ctor _ _ tag ci ls => exact .ctor Γ₂ tag ci ls
    | recTm _ _ tag ls => exact .recTm Γ₂ tag ls
  | succ n ih =>
    have ihList : ∀ {k : Nat}, k ≤ n →
        ∀ {Γ₁ Γ₂ : List ErCtxEntry} {xs ys : List ErTm} {f : Nat → ErTm},
          ErVarDevOkN k env sig Γ₁ Γ₂ f →
          ErParStepNList env sig k Γ₁ xs ys →
          ErParStepList env sig Γ₂ ys (xs.map (erDevWith env sig f)) :=
      fun {k} hkn {_ _ _ _ _} hok hs => erParStepNListMap (fun hx => ih k hkn hok hx) hs
    have mkDefnOk : ∀ {k : Nat}, k ≤ n →
        ∀ {Γ₁ Γ₂ : List ErCtxEntry} {v v' : ErTm} {f : Nat → ErTm},
          ErParStep env sig Γ₂ v' (erDevWith env sig f v) →
          ErVarDevOkN k env sig Γ₁ Γ₂ f →
          ErVarDevOkN k env sig (.defn v :: Γ₁) (.defn v' :: Γ₂) (erDefnVar (erDevWith env sig f v) f) := by
      intro k hkn Γ₁ Γ₂ v v' f hvStep hok
      refine ⟨?_, ?_⟩
      · intro j
        cases j with
        | zero =>
          exact .deltaLocal _ 0 (erShift 1 0 v') _ rfl (erParStepShiftHead hc he Γ₂ (.defn v') hvStep)
        | succ j => exact erParStepShiftHead hc he Γ₂ (.defn v') (hok.1 j)
      · intro j hjk idx w w' hl hw
        cases idx with
        | zero =>
          cases Option.some.inj hl
          have ⟨w0', hw'eq, hst0⟩ := erParStepNShiftInv hc he hw [] Γ₁ (.defn v) v rfl rfl
          rw [hw'eq]
          exact erParStepShiftHead hc he Γ₂ (.defn v')
            (ih j (Nat.le_trans hjk hkn) (erVarDevOkNMono hjk hok) hst0)
        | succ idx =>
          rw [erLookupValSucc] at hl
          cases hl0 : erLookupVal Γ₁ idx with
          | none => rw [hl0] at hl; cases hl
          | some w0 =>
            rw [hl0] at hl
            cases Option.some.inj hl
            have ⟨w0', hw'eq, hst0⟩ := erParStepNShiftInv hc he hw [] Γ₁ (.defn v) w0 rfl rfl
            rw [hw'eq]
            exact erParStepShiftHead hc he Γ₂ (.defn v') (hok.2 j hjk idx w0 w0' hl0 hst0)
    intro m hm Γ₁ Γ₂ t u f hok hstep
    cases hstep with
    | var _ _ k => exact hok.1 k
    | @deltaLocal k' _ k v _ hl hv =>
      exact hok.2 k' (Nat.le_succ k') k v u hl hv
    | sort _ _ l => exact .sort Γ₂ l
    | const _ _ id ls =>
      change ErParStep env sig Γ₂ (.const id ls) (match sig.unfoldOf id with
        | some body => match natEqBool ls.length (sig.arity id) with
          | true => erInstUniv (levelAt ls) (erase body) | false => .const id ls
        | none => .const id ls)
      cases hu : sig.unfoldOf id with
      | none => exact .const Γ₂ id ls
      | some body =>
        cases hlen : natEqBool ls.length (sig.arity id) with
        | false => exact .const Γ₂ id ls
        | true => exact .deltaConst Γ₂ id ls body hu (natEqBoolTrue hlen)
    | deltaConst _ _ id ls body hu hlen =>
      change ErParStep env sig Γ₂ (erInstUniv (levelAt ls) (erase body)) (match sig.unfoldOf id with
        | some body' => match natEqBool ls.length (sig.arity id) with
          | true => erInstUniv (levelAt ls) (erase body') | false => .const id ls
        | none => .const id ls)
      rw [hu, hlen, natEqBoolRefl]
      exact erParStepRefl Γ₂ _
    | ind _ _ tag ls => exact .ind Γ₂ tag ls
    | ctor _ _ tag ci ls => exact .ctor Γ₂ tag ci ls
    | recTm _ _ tag ls => exact .recTm Γ₂ tag ls
    | @pi k _ a a' b b' ha hb =>
      have hk : k ≤ n := Nat.le_of_succ_le_succ hm
      have hok' := erVarDevOkNMono (Nat.le_succ k) hok
      exact .pi (ih k hk hok' ha) (ih k hk (erVarDevOkNLift hc he hok') hb)
    | @fix k _ ty ty' b b' hty hb =>
      have hk : k ≤ n := Nat.le_of_succ_le_succ hm
      have hok' := erVarDevOkNMono (Nat.le_succ k) hok
      exact .fix (ih k hk hok' hty) (ih k hk (erVarDevOkNLift hc he hok') hb)
    | @letBind k _ ty ty' v v' b b' hty hv hb =>
      have hk : k ≤ n := Nat.le_of_succ_le_succ hm
      have hok' := erVarDevOkNMono (Nat.le_succ k) hok
      have hvStep := ih k hk hok' hv
      exact .zeta hvStep (ih k hk (mkDefnOk hk hvStep hok') hb)
    | @zeta k _ ty v v' b b' hv hb =>
      have hk : k ≤ n := Nat.le_of_succ_le_succ hm
      have hok' := erVarDevOkNMono (Nat.le_succ k) hok
      have hvStep := ih k hk hok' hv
      exact erParStepSubstTopDefn hc he (ih k hk (mkDefnOk hk hvStep hok') hb) hvStep
    | @beta k _ b b' a a' hb ha =>
      have hk : k ≤ n := Nat.le_of_succ_le_succ hm
      have hok' := erVarDevOkNMono (Nat.le_succ k) hok
      exact erParStepSubstTopBind hc he (ih k hk (erVarDevOkNLift hc he hok') hb) (ih k hk hok' ha)
    | @eta k _ e e' heStep =>
      have hk : k ≤ n := Nat.le_of_succ_le_succ hm
      have hok' := erVarDevOkNMono (Nat.le_succ k) hok
      rw [erDevWithEta hc he f e]
      exact ih k hk hok' heStep
    | @lam k _ body body' hbody =>
      have hk : k ≤ n := Nat.le_of_succ_le_succ hm
      have hok' := erVarDevOkNMono (Nat.le_succ k) hok
      cases erTmEtaOrNot body with
      | inl heta =>
        have ⟨e, hbEq⟩ := heta; subst hbEq
        rw [erDevWithEta hc he f e]
        generalize hB : ErTm.app (erShift 1 0 e) (.var 0) = bLhs at hbody
        cases hbody with
        | @app k' _ f1 f1' a1 a1' hf1 ha1 =>
          have ⟨hfEq, haEq⟩ := erAppInj hB
          subst hfEq; subst haEq
          have ha1Eq : a1' = .var 0 := erParStepNVar0Bind ha1
          subst ha1Eq
          have ⟨e', hf1', heStep⟩ := erParStepNShiftInv hc he hf1 [] Γ₁ .bind e rfl rfl
          subst hf1'
          have hk' : k' ≤ n := Nat.le_trans (Nat.le_of_lt (Nat.lt_succ_self k')) hk
          exact .eta (ih k' hk' (erVarDevOkNMono (Nat.le_succ k') hok') heStep)
        | @beta k' _ b1 b1' a1 a1' hb1 ha1 =>
          have ⟨hfEq, haEq⟩ := erAppInj hB
          subst haEq
          have ha1Eq : a1' = .var 0 := erParStepNVar0Bind ha1
          subst ha1Eq
          have ⟨b0, heLam, hb1Eq⟩ := erShift1EqLam hfEq
          subst heLam
          have ⟨b0', hb1', hb0Step⟩ := erParStepNShiftInv hc he hb1 [.bind] Γ₁ .bind b0 rfl hb1Eq
          subst hb1'
          unfold erSubstTop
          change ErParStep env sig Γ₂ (.lam (erSubstAt 0 (.var 0) (erShift 1 1 b0'))) _
          rw [erSubstTopVar0Shift1 0 b0']
          exact ih (k' + 1) hk hok' (.lam hb0Step)
        | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          rw [erAppListAppend] at hB
          have ⟨_, hvar⟩ := erAppInj hB
          have ⟨hh, _⟩ := erAppListHeadInj (h₁ := .var 0) (h₂ := .ctor _ _ _) (xs₁ := []) rfl rfl hvar
          cases hh
        | var _ _ _ | deltaLocal _ _ _ _ _ _ | sort _ _ _ | const _ _ _ _ | deltaConst _ _ _ _ _ _ _
        | ind _ _ _ _ | ctor _ _ _ _ _ | recTm _ _ _ _ | pi _ _ | lam _ | letBind _ _ _ | fix _ _
        | zeta _ _ | eta _ => cases hB
      | inr hne =>
        rw [erDevWithLamNotEta env sig f hne]
        exact .lam (ih k hk (erVarDevOkNLift hc he hok') hbody)
    | @app k _ fn fn' arg arg' hfn harg =>
      have hk : k ≤ n := Nat.le_of_succ_le_succ hm
      have hok' := erVarDevOkNMono (Nat.le_succ k) hok
      cases erTmLamOrNot fn with
      | inl hlam =>
        have ⟨b, hfnEq⟩ := hlam; subst hfnEq
        generalize hL : ErTm.lam b = lhs at hfn
        cases hfn with
        | @lam k' _ b0 b0' hb0 =>
          have hbeq := erLamInj hL; subst hbeq
          have hk' : k' ≤ n := Nat.le_trans (Nat.le_of_lt (Nat.lt_succ_self k')) hk
          exact .beta (ih k' hk' (erVarDevOkNLift hc he (erVarDevOkNMono (Nat.le_succ k') hok')) hb0)
            (ih (k' + 1) hk hok' harg)
        | @eta k' _ e e' heStep =>
          have hbeq := erLamInj hL; subst hbeq
          exact erParStepAppEtaAux hc he (n := k' + 1) (fun m hmk => ih m (Nat.le_trans hmk hk))
            k' (Nat.le_of_lt (Nat.lt_succ_self k')) hok' heStep harg
        | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          have ⟨hh, _⟩ := erAppListHeadInj (h₁ := .lam b) (h₂ := .recTm _ _) (xs₁ := []) rfl rfl hL
          cases hh
        | var _ _ _ | deltaLocal _ _ _ _ _ _ | sort _ _ _ | const _ _ _ _ | deltaConst _ _ _ _ _ _ _
        | ind _ _ _ _ | ctor _ _ _ _ _ | recTm _ _ _ _ | pi _ _ | app _ _ | letBind _ _ _ | fix _ _
        | beta _ _ | zeta _ _ => cases hL
      | inr hnl =>
        rw [erDevWithAppNotLam env sig f hnl arg]
        cases hmi : erMatchIota env fn arg (erDevWith env sig f fn) (erDevWith env sig f arg) with
        | none => exact .app (ih k hk hok' hfn) (ih k hk hok' harg)
        | some rhs =>
          unfold erMatchIota at hmi
          cases hu1 : erUnapp fn with
          | mk hfn0 pre =>
            cases hu2 : erUnapp arg with
            | mk harg0 cargs =>
              rw [hu1, hu2] at hmi; dsimp only at hmi
              cases hfn0 with
              | recTm tag recLvls =>
                cases harg0 with
                | ctor tag' ci clvls =>
                  dsimp only at hmi
                  cases ht : natEqBool tag tag' with
                  | false => rw [ht] at hmi; cases hmi
                  | true =>
                    rw [ht] at hmi; dsimp only at hmi
                    have hteq := natEqBoolTrue ht; subst hteq
                    cases hd : env tag with
                    | none => rw [hd] at hmi; cases hmi
                    | some d =>
                      rw [hd] at hmi; dsimp only at hmi
                      cases hget : getCtorDesc d.ctors ci with
                      | none => rw [hget] at hmi; cases hmi
                      | some c =>
                        rw [hget] at hmi; dsimp only at hmi
                        cases hchk : natEqBool pre.length (d.params.length + 1 + d.ctors.length + d.indices.length) &&
                            natEqBool cargs.length (d.params.length + c.fields.length) with
                        | false => rw [hchk] at hmi; cases hmi
                        | true =>
                          rw [hchk] at hmi; dsimp only at hmi
                          have ⟨hpreB, hcargsB⟩ := boolAndTrue hchk
                          have hpreL := natEqBoolTrue hpreB
                          have hcargsL := natEqBoolTrue hcargsB
                          have hfnEq : fn = erAppList (.recTm tag recLvls) pre := by
                            have h := erAppListUnapp fn; rw [hu1] at h; exact h.symm
                          have hargEq : arg = erAppList (.ctor tag ci clvls) cargs := by
                            have h := erAppListUnapp arg; rw [hu2] at h; exact h.symm
                          have hdfn : erDevWith env sig f (erAppList (.recTm tag recLvls) pre) =
                              erAppList (.recTm tag recLvls) (pre.map (erDevWith env sig f)) :=
                            erDevWithAppListRec env sig f tag recLvls d hd pre (by rw [hpreL]; exact Nat.le_refl _)
                          have hdarg : erDevWith env sig f (erAppList (.ctor tag ci clvls) cargs) =
                              erAppList (.ctor tag ci clvls) (cargs.map (erDevWith env sig f)) :=
                            erDevWithAppListCtor env sig f tag ci clvls cargs
                          rw [hfnEq, hargEq, hdfn, hdarg,
                              erUnappAppList (.recTm tag recLvls) rfl _,
                              erUnappAppList (.ctor tag ci clvls) rfl _] at hmi
                          dsimp only at hmi
                          rw [listMapLen, listMapLen, hpreL, hcargsL, natEqBoolRefl, natEqBoolRefl,
                              boolAndIntro rfl rfl] at hmi
                          dsimp only at hmi
                          cases Option.some.inj hmi
                          rw [hfnEq] at hfn
                          rw [hargEq] at harg
                          have ⟨pre', hfn'Eq, hpreN⟩ := erParStepNAppListRecInv tag recLvls d hd
                            (by rw [hpreL]; exact Nat.le_refl _) hfn
                          have ⟨cargs', harg'Eq, hcargsN⟩ := erParStepNAppListCtorInv tag ci clvls harg
                          subst hfn'Eq; subst harg'Eq
                          have hpre'L : pre'.length = d.params.length + 1 + d.ctors.length + d.indices.length :=
                            (erParStepNListLen hpreN).symm.trans hpreL
                          have hcargs'L : cargs'.length = d.params.length + c.fields.length :=
                            (erParStepNListLen hcargsN).symm.trans hcargsL
                          let P := d.params.length
                          let C := d.ctors.length
                          let M := d.indices.length
                          let F := c.fields.length
                          have hpre'Decomp : pre' = listTake P pre' ++ [erGetTmOrSort0 pre' P] ++
                              listTake C (listDrop (P + 1) pre') ++ listDrop (P + 1 + C) pre' := by
                            have hle1 : P < pre'.length := by
                              rw [hpre'L]
                              exact Nat.lt_of_lt_of_le (Nat.lt_succ_self P)
                                (Nat.le_trans (Nat.le_add_right _ C) (Nat.le_add_right _ M))
                            have hdrop1 : listDrop P pre' = erGetTmOrSort0 pre' P :: listDrop (P + 1) pre' := by
                              have aux : ∀ (j : Nat) (xs : List ErTm), j < xs.length →
                                  listDrop j xs = erGetTmOrSort0 xs j :: listDrop (j + 1) xs := by
                                intro j; induction j with
                                | zero => intro xs h; cases xs with | nil => exact absurd h (Nat.not_lt_zero _) | cons _ _ => rfl
                                | succ j ihj => intro xs h; cases xs with | nil => exact absurd h (Nat.not_lt_zero _) | cons _ xs => exact ihj xs (Nat.lt_of_succ_lt_succ h)
                              exact aux P pre' hle1
                            have hdrop2 : listDrop C (listDrop (P + 1) pre') = listDrop (P + 1 + C) pre' := by
                              have aux : ∀ (a b : Nat) (xs : List ErTm), listDrop b (listDrop a xs) = listDrop (a + b) xs := by
                                intro a; induction a with
                                | zero => intro b xs; rw [Nat.zero_add]; rfl
                                | succ a iha =>
                                  intro b xs; cases xs with
                                  | nil =>
                                    have hdn : ∀ m, listDrop m ([] : List ErTm) = [] := by intro m; cases m <;> rfl
                                    rw [hdn (a + 1), hdn b, hdn (a + 1 + b)]
                                  | cons _ xs =>
                                    have h1 : (a + 1) + b = (a + b) + 1 := by rw [Nat.add_assoc, Nat.add_comm 1 b, ← Nat.add_assoc]
                                    rw [h1]; exact iha b xs
                              exact aux (P + 1) C pre'
                            conv => lhs; rw [← listTakeDrop P pre', hdrop1]
                            conv => lhs; rw [← listTakeDrop C (listDrop (P + 1) pre'), hdrop2]
                            change listTake P pre' ++ ([erGetTmOrSort0 pre' P] ++ (listTake C (listDrop (P + 1) pre') ++ listDrop (P + 1 + C) pre')) = _
                            rw [← listAppendAssoc, ← listAppendAssoc]
                          have hcargs'Decomp : cargs' = listTake P cargs' ++ listDrop P cargs' :=
                            (listTakeDrop P cargs').symm
                          have hTakeMap : ∀ (j : Nat) (xs : List ErTm),
                              listTake j (xs.map (erDevWith env sig f)) = (listTake j xs).map (erDevWith env sig f) := by
                            intro j; induction j with
                            | zero => intro _; rfl
                            | succ j ihj => intro xs; cases xs with | nil => rfl | cons _ xs => exact congrArg (List.cons _) (ihj xs)
                          have hDropMap : ∀ (j : Nat) (xs : List ErTm),
                              listDrop j (xs.map (erDevWith env sig f)) = (listDrop j xs).map (erDevWith env sig f) := by
                            intro j; induction j with
                            | zero => intro _; rfl
                            | succ j ihj => intro xs; cases xs with | nil => rfl | cons _ xs => exact ihj xs
                          have hGetMap : ∀ (j : Nat) (xs : List ErTm), j < xs.length →
                              erGetTmOrSort0 (xs.map (erDevWith env sig f)) j = erDevWith env sig f (erGetTmOrSort0 xs j) := by
                            intro j; induction j with
                            | zero => intro xs h; cases xs with | nil => exact absurd h (Nat.not_lt_zero _) | cons _ _ => rfl
                            | succ j ihj => intro xs h; cases xs with | nil => exact absurd h (Nat.not_lt_zero _) | cons _ xs => exact ihj xs (Nat.lt_of_succ_lt_succ h)
                          have hPlt : P < pre.length := by
                            rw [hpreL]
                            exact Nat.lt_of_lt_of_le (Nat.lt_succ_self P)
                              (Nat.le_trans (Nat.le_add_right _ C) (Nat.le_add_right _ M))
                          rw [hTakeMap, hGetMap P pre hPlt, hDropMap, hTakeMap, hDropMap]
                          rw [hpre'Decomp, hcargs'Decomp]
                          have hAppEq : ErTm.app (erAppList (.recTm tag recLvls)
                              (listTake P pre' ++ [erGetTmOrSort0 pre' P] ++
                                listTake C (listDrop (P + 1) pre') ++ listDrop (P + 1 + C) pre'))
                              (erAppList (.ctor tag ci clvls) (listTake P cargs' ++ listDrop P cargs')) =
                              erAppList (.recTm tag recLvls)
                                (listTake P pre' ++ [erGetTmOrSort0 pre' P] ++
                                  listTake C (listDrop (P + 1) pre') ++ listDrop (P + 1 + C) pre' ++
                                  [erAppList (.ctor tag ci clvls) (listTake P cargs' ++ listDrop P cargs')]) :=
                            (erAppListAppend (.recTm tag recLvls) _ [_]).symm
                          rw [hAppEq]
                          exact .iota tag ci d c recLvls clvls hd hget
                            (listTakeLenLe P pre' (by rw [hpre'L]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
                            (listTakeLenLe C _ (by rw [listDropLen, hpre'L, Nat.add_assoc, natAddSubCancelLeft]; exact Nat.le_add_right _ _))
                            (by rw [listDropLen, hpre'L, natAddSubCancelLeft])
                            (listTakeLenLe P cargs' (by rw [hcargs'L]; exact Nat.le_add_right _ _))
                            (by rw [listDropLen, hcargs'L, natAddSubCancelLeft])
                            (ihList hk hok' (erParStepNListTake P hpreN))
                            (ih k hk hok' (erParStepNListGetTm hpreN P))
                            (ihList hk hok' (erParStepNListTake C (erParStepNListDrop (P + 1) hpreN)))
                            (ihList hk hok' (erParStepNListDrop P hcargsN))
                | var _ | sort _ | const _ _ | ind _ _ | recTm _ _ | pi _ _ | lam _ | app _ _ | letBind _ _ _ | fix _ _ => cases hmi
              | var _ | sort _ | const _ _ | ind _ _ | ctor _ _ _ | pi _ _ | lam _ | app _ _ | letBind _ _ _ | fix _ _ => cases hmi
    | @iota k _ tag ci d c recLvls clvls params params' minors minors' indices cparams fields fields'
        motive motive' hd hget hplen hmlen hilen hcplen hflen hp hm0 hmins hfs =>
      have hk : k ≤ n := Nat.le_of_succ_le_succ hm
      have hok' := erVarDevOkNMono (Nat.le_succ k) hok
      let pre := params ++ [motive] ++ minors ++ indices
      let cargs := cparams ++ fields
      have hpreLen : pre.length = d.params.length + 1 + d.ctors.length + d.indices.length := by
        show (params ++ [motive] ++ minors ++ indices).length = _
        rw [listLengthAppend, listLengthAppend, listLengthAppend, hplen, hmlen, hilen]; rfl
      have hcargsLen : cargs.length = d.params.length + c.fields.length := by
        show (cparams ++ fields).length = _
        rw [listLengthAppend, hcplen, hflen]
      have hLHS : erAppList (.recTm tag recLvls)
          (params ++ [motive] ++ minors ++ indices ++
            [erAppList (.ctor tag ci clvls) (cparams ++ fields)]) =
          .app (erAppList (.recTm tag recLvls) pre) (erAppList (.ctor tag ci clvls) cargs) := by
        rw [erAppListAppend]; rfl
      rw [hLHS]
      have hnl : (match erAppList (.recTm tag recLvls) pre with | .lam _ => false | _ => true) = true :=
        erAppListNotLam rfl pre
      have hdfn := erDevWithAppListRec env sig f tag recLvls d hd pre (by rw [hpreLen]; exact Nat.le_refl _)
      have hdarg := erDevWithAppListCtor env sig f tag ci clvls cargs
      have hdevEq : erDevWith env sig f (.app (erAppList (.recTm tag recLvls) pre) (erAppList (.ctor tag ci clvls) cargs)) =
          erIotaRhs tag ci d c recLvls
            (params.map (erDevWith env sig f)) (erDevWith env sig f motive)
            (minors.map (erDevWith env sig f)) (fields.map (erDevWith env sig f)) := by
        rw [erDevWithAppNotLam env sig f hnl _, hdfn, hdarg]
        unfold erMatchIota
        rw [erUnappAppList (.recTm tag recLvls) rfl _, erUnappAppList (.ctor tag ci clvls) rfl _,
            erUnappAppList (.recTm tag recLvls) rfl _, erUnappAppList (.ctor tag ci clvls) rfl _]
        dsimp only
        rw [natEqBoolRefl]; dsimp only
        rw [hd]; dsimp only
        rw [hget]; dsimp only
        rw [hpreLen, hcargsLen, listMapLen, listMapLen, hpreLen, hcargsLen,
            natEqBoolRefl, natEqBoolRefl, boolAndIntro rfl rfl]
        dsimp only
        have hMapApp : ∀ (xs ys : List ErTm), (xs ++ ys).map (erDevWith env sig f) =
            xs.map (erDevWith env sig f) ++ ys.map (erDevWith env sig f) := by
          intro xs; induction xs with | nil => intro _; rfl | cons _ _ ihx => intro ys; exact congrArg (List.cons _) (ihx ys)
        have hpreMap : pre.map (erDevWith env sig f) =
            params.map (erDevWith env sig f) ++ (erDevWith env sig f motive ::
              (minors.map (erDevWith env sig f) ++ indices.map (erDevWith env sig f))) := by
          show (params ++ [motive] ++ minors ++ indices).map (erDevWith env sig f) = _
          rw [hMapApp, hMapApp, hMapApp, listAppendAssoc, listAppendAssoc]; rfl
        have hcargsMap : cargs.map (erDevWith env sig f) =
            cparams.map (erDevWith env sig f) ++ fields.map (erDevWith env sig f) :=
          hMapApp cparams fields
        have hpMapL : (params.map (erDevWith env sig f)).length = d.params.length :=
          (listMapLen _ _).trans hplen
        have hmMapL : (minors.map (erDevWith env sig f)).length = d.ctors.length :=
          (listMapLen _ _).trans hmlen
        have hcpMapL : (cparams.map (erDevWith env sig f)).length = d.params.length :=
          (listMapLen _ _).trans hcplen
        have hGetAtLen : ∀ (xs ys : List ErTm) (x : ErTm), erGetTmOrSort0 (xs ++ (x :: ys)) xs.length = x := by
          intro xs; induction xs with | nil => intro _ _; rfl | cons _ xs ihx => intro ys x; exact ihx ys x
        have hDropAtSucc : ∀ (xs ys : List ErTm) (x : ErTm), listDrop (xs.length + 1) (xs ++ (x :: ys)) = ys := by
          intro xs; induction xs with | nil => intro _ _; rfl | cons _ xs ihx => intro ys x; exact ihx ys x
        rw [hpreMap, hcargsMap]
        rw [← hpMapL, listTakeAppendExact, hGetAtLen, hDropAtSucc, ← hmMapL, listTakeAppendExact]
        rw [hpMapL, ← hcpMapL, listDropAppendExact]
      rw [hdevEq]
      exact erParStepIotaRhs hc he tag ci d c recLvls
        (ihList hk hok' hp) (ih k hk hok' hm0) (ihList hk hok' hmins) (ihList hk hok' hfs)

private theorem erDevVarOkN {env : DescIndEnv} {sig : DSig}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env) :
    ∀ (Γ : List ErCtxEntry) (n : Nat), ErVarDevOkN n env sig Γ Γ (erDevVar env sig Γ)
  | [], _ => ⟨fun k => .var [] k, fun _ _ _ _ _ hl _ => nomatch hl⟩
  | .bind :: Γ, n => erVarDevOkNLift hc he (erDevVarOkN hc he Γ n)
  | .defn v :: Γ, n => by
    have hΓ := erDevVarOkN hc he Γ n
    refine ⟨?_, ?_⟩
    · intro k
      cases k with
      | zero =>
        exact .deltaLocal _ 0 (erShift 1 0 v) _ rfl
          (erParStepShiftHead hc he Γ (.defn v) (erParStepToDevWith hc he hΓ.1 v))
      | succ k => exact erParStepShiftHead hc he Γ (.defn v) (hΓ.1 k)
    · intro m hmn k w w' hl hw
      cases k with
      | zero =>
        cases Option.some.inj hl
        have ⟨w0', hw'eq, hst0⟩ := erParStepNShiftInv hc he hw [] Γ (.defn v) v rfl rfl
        rw [hw'eq]
        exact erParStepShiftHead hc he Γ (.defn v)
          (erParStepTriangleStrong hc he m m (Nat.le_refl m) (erVarDevOkNMono hmn hΓ) hst0)
      | succ k =>
        rw [erLookupValSucc] at hl
        cases hl0 : erLookupVal Γ k with
        | none => rw [hl0] at hl; cases hl
        | some w0 =>
          rw [hl0] at hl
          cases Option.some.inj hl
          have ⟨w0', hw'eq, hst0⟩ := erParStepNShiftInv hc he hw [] Γ (.defn v) w0 rfl rfl
          rw [hw'eq]
          exact erParStepShiftHead hc he Γ (.defn v) (hΓ.2 m hmn k w0 w0' hl0 hst0)

/-- Takahashi triangle property for domain-erased `β + ζ + ι + δ_local + δ_const + η` parallel reduction. -/
theorem erParStepTriangle {env : DescIndEnv} {sig : DSig}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    {Γ : List ErCtxEntry} {t u : ErTm} (h : ErParStep env sig Γ t u) :
    ErParStep env sig Γ u (erDevCtx env sig Γ t) :=
  let ⟨n, hn⟩ := erParStepToN h
  erParStepTriangleStrong hc he n n (Nat.le_refl n) (erDevVarOkN hc he Γ n) hn

/-- Diamond property for `ErParStep` (`β + ζ + ι + δ_local + δ_const + η`). -/
theorem erParStepDiamond {env : DescIndEnv} {sig : DSig}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    {Γ : List ErCtxEntry} {t u₁ u₂ : ErTm}
    (h1 : ErParStep env sig Γ t u₁) (h2 : ErParStep env sig Γ t u₂) :
    ∃ v, ErParStep env sig Γ u₁ v ∧ ErParStep env sig Γ u₂ v :=
  ⟨erDevCtx env sig Γ t, erParStepTriangle hc he h1, erParStepTriangle hc he h2⟩

private theorem erParStepsStrip {env : DescIndEnv} {sig : DSig}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    {Γ : List ErCtxEntry} {a b c : ErTm}
    (h1 : ErParStep env sig Γ a b) (h2 : ErParSteps env sig Γ a c) :
    ∃ d, ErParSteps env sig Γ b d ∧ ErParStep env sig Γ c d := by
  induction h2 generalizing b with
  | refl _ => exact ⟨b, .refl b, h1⟩
  | step hs _ ih =>
    have ⟨m, hbm, h1m⟩ := erParStepDiamond hc he h1 hs
    have ⟨d, hmd, hcd⟩ := ih h1m
    exact ⟨d, .step hbm hmd, hcd⟩

/-- Confluence of multi-step parallel reduction `ErParSteps` (`β + ζ + ι + δ_local + δ_const + η`). -/
theorem erParStepsConfluence {env : DescIndEnv} {sig : DSig}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    {Γ : List ErCtxEntry} {a b c : ErTm}
    (h1 : ErParSteps env sig Γ a b) (h2 : ErParSteps env sig Γ a c) :
    ∃ d, ErParSteps env sig Γ b d ∧ ErParSteps env sig Γ c d := by
  induction h1 generalizing c with
  | refl _ => exact ⟨c, h2, .refl c⟩
  | step hs _ ih =>
    have ⟨m, h1m, hcm⟩ := erParStepsStrip hc he hs h2
    have ⟨d, hbd, hmd⟩ := ih h1m
    exact ⟨d, hbd, erParStepsTrans (erParStepsOne hcm) hmd⟩

/-! ### `ErLevelEq` Simulation Over `ErParStep` & Church–Rosser Theorem (`erConvChurchRosser`) -/

inductive ErEntryLevelEq : ErCtxEntry → ErCtxEntry → Prop where
  | bind : ErEntryLevelEq .bind .bind
  | defn {v₁ v₂ : ErTm} : ErLevelEq v₁ v₂ → ErEntryLevelEq (.defn v₁) (.defn v₂)

inductive ErCtxLevelEq : List ErCtxEntry → List ErCtxEntry → Prop where
  | nil : ErCtxLevelEq [] []
  | cons {e₁ e₂ : ErCtxEntry} {Γ₁ Γ₂ : List ErCtxEntry} :
      ErEntryLevelEq e₁ e₂ → ErCtxLevelEq Γ₁ Γ₂ → ErCtxLevelEq (e₁ :: Γ₁) (e₂ :: Γ₂)

inductive ErLevelEqList : List ErTm → List ErTm → Prop where
  | nil : ErLevelEqList [] []
  | cons {x₁ x₂ : ErTm} {xs₁ xs₂ : List ErTm} :
      ErLevelEq x₁ x₂ → ErLevelEqList xs₁ xs₂ → ErLevelEqList (x₁ :: xs₁) (x₂ :: xs₂)

private theorem erCtxLevelEqRefl : ∀ Γ : List ErCtxEntry, ErCtxLevelEq Γ Γ
  | [] => .nil
  | .bind :: Γ => .cons .bind (erCtxLevelEqRefl Γ)
  | .defn v :: Γ => .cons (.defn (erLevelEqRefl v)) (erCtxLevelEqRefl Γ)

private theorem erLevelEqShift (d c : Nat) :
    ∀ {a b : ErTm}, ErLevelEq a b → ErLevelEq (erShift d c a) (erShift d c b)
  | _, _, .var k => by
    change ErLevelEq (match natBle c k with | true => .var (k + d) | false => .var k)
      (match natBle c k with | true => .var (k + d) | false => .var k)
    cases natBle c k <;> exact .var _
  | _, _, .sort h => .sort h
  | _, _, .const id h => .const id h
  | _, _, .ind tag h => .ind tag h
  | _, _, .ctor tag ci h => .ctor tag ci h
  | _, _, .recTm tag h => .recTm tag h
  | _, _, .pi ha hb => .pi (erLevelEqShift d c ha) (erLevelEqShift d (c + 1) hb)
  | _, _, .lam hb => .lam (erLevelEqShift d (c + 1) hb)
  | _, _, .app hf ha => .app (erLevelEqShift d c hf) (erLevelEqShift d c ha)
  | _, _, .letBind ht hv hb => .letBind (erLevelEqShift d c ht) (erLevelEqShift d c hv) (erLevelEqShift d (c + 1) hb)
  | _, _, .fix ht hb => .fix (erLevelEqShift d c ht) (erLevelEqShift d (c + 1) hb)

private theorem erLevelEqSubst :
    ∀ (j : Nat) {s₁ s₂ a b : ErTm}, ErLevelEq s₁ s₂ → ErLevelEq a b →
      ErLevelEq (erSubstAt j s₁ a) (erSubstAt j s₂ b)
  | j, _, _, _, _, hs, .var k => by
    change ErLevelEq (match natCmp k j with | .lt => .var k | .eq => _ | .gt => .var (k - 1))
      (match natCmp k j with | .lt => .var k | .eq => _ | .gt => .var (k - 1))
    cases natCmp k j with
    | lt => exact .var k
    | eq => exact hs
    | gt => exact .var (k - 1)
  | _, _, _, _, _, _, .sort h => .sort h
  | _, _, _, _, _, _, .const id h => .const id h
  | _, _, _, _, _, _, .ind tag h => .ind tag h
  | _, _, _, _, _, _, .ctor tag ci h => .ctor tag ci h
  | _, _, _, _, _, _, .recTm tag h => .recTm tag h
  | j, _, _, _, _, hs, .pi ha hb => .pi (erLevelEqSubst j hs ha) (erLevelEqSubst (j + 1) (erLevelEqShift 1 0 hs) hb)
  | j, _, _, _, _, hs, .lam hb => .lam (erLevelEqSubst (j + 1) (erLevelEqShift 1 0 hs) hb)
  | j, _, _, _, _, hs, .app hf ha => .app (erLevelEqSubst j hs hf) (erLevelEqSubst j hs ha)
  | j, _, _, _, _, hs, .letBind ht hv hb =>
    .letBind (erLevelEqSubst j hs ht) (erLevelEqSubst j hs hv) (erLevelEqSubst (j + 1) (erLevelEqShift 1 0 hs) hb)
  | j, _, _, _, _, hs, .fix ht hb =>
    .fix (erLevelEqSubst j hs ht) (erLevelEqSubst (j + 1) (erLevelEqShift 1 0 hs) hb)

private theorem instLevelEqCongr {sub₁ sub₂ : Nat → XingLevel}
    (hs : ∀ i, LevelEq (sub₁ i) (sub₂ i)) : ∀ l : XingLevel, LevelEq (instLevel sub₁ l) (instLevel sub₂ l)
  | .zero => levelEqRefl .zero
  | .param i => hs i
  | .succ a => levelEqSucc (instLevelEqCongr hs a)
  | .max a b => levelEqMax (instLevelEqCongr hs a) (instLevelEqCongr hs b)
  | .imax a b => levelEqImax (instLevelEqCongr hs a) (instLevelEqCongr hs b)

private theorem instLevelListEqCongr {sub₁ sub₂ : Nat → XingLevel}
    (hs : ∀ i, LevelEq (sub₁ i) (sub₂ i)) :
    ∀ ls : List XingLevel, LevelListEq (ls.map (instLevel sub₁)) (ls.map (instLevel sub₂))
  | [] => .nil
  | l :: ls => .cons (instLevelEqCongr hs l) (instLevelListEqCongr hs ls)

private theorem erLevelEqInstUniv {sub₁ sub₂ : Nat → XingLevel} (hsub : ∀ i, LevelEq (sub₁ i) (sub₂ i)) :
    ∀ (t : ErTm), ErLevelEq (erInstUniv sub₁ t) (erInstUniv sub₂ t)
  | .var k => .var k
  | .sort l => .sort (instLevelEqCongr hsub l)
  | .const id ls => .const id (instLevelListEqCongr hsub ls)
  | .ind tag ls => .ind tag (instLevelListEqCongr hsub ls)
  | .ctor tag ci ls => .ctor tag ci (instLevelListEqCongr hsub ls)
  | .recTm tag ls => .recTm tag (instLevelListEqCongr hsub ls)
  | .pi a b => .pi (erLevelEqInstUniv hsub a) (erLevelEqInstUniv hsub b)
  | .lam b => .lam (erLevelEqInstUniv hsub b)
  | .app f a => .app (erLevelEqInstUniv hsub f) (erLevelEqInstUniv hsub a)
  | .letBind t v b => .letBind (erLevelEqInstUniv hsub t) (erLevelEqInstUniv hsub v) (erLevelEqInstUniv hsub b)
  | .fix t b => .fix (erLevelEqInstUniv hsub t) (erLevelEqInstUniv hsub b)

private theorem erLevelEqShift1Inv {c : Nat} :
    ∀ {e₁ t₂ : ErTm}, ErLevelEq (erShift 1 c e₁) t₂ →
      ∃ e₂, t₂ = erShift 1 c e₂ ∧ ErLevelEq e₁ e₂
  | .var k, _, h => by
    cases hb : natBle c k with
    | false =>
      change ErLevelEq (match natBle c k with | true => .var (k + 1) | false => .var k) _ at h
      rw [hb] at h; cases h
      refine ⟨.var k, ?_, .var k⟩
      change ErTm.var k = (match natBle c k with | true => .var (k + 1) | false => .var k); rw [hb]
    | true =>
      change ErLevelEq (match natBle c k with | true => .var (k + 1) | false => .var k) _ at h
      rw [hb] at h; cases h
      refine ⟨.var k, ?_, .var k⟩
      change ErTm.var (k + 1) = (match natBle c k with | true => .var (k + 1) | false => .var k); rw [hb]
  | .sort _, _, .sort h => ⟨.sort _, rfl, .sort h⟩
  | .const id _, _, .const _ h => ⟨.const id _, rfl, .const id h⟩
  | .ind tag _, _, .ind _ h => ⟨.ind tag _, rfl, .ind tag h⟩
  | .ctor tag ci _, _, .ctor _ _ h => ⟨.ctor tag ci _, rfl, .ctor tag ci h⟩
  | .recTm tag _, _, .recTm _ h => ⟨.recTm tag _, rfl, .recTm tag h⟩
  | .pi _ _, _, .pi ha hb =>
    let ⟨a₂, haEq, ha'⟩ := erLevelEqShift1Inv ha
    let ⟨b₂, hbEq, hb'⟩ := erLevelEqShift1Inv hb
    ⟨.pi a₂ b₂, congr2 ErTm.pi haEq hbEq, .pi ha' hb'⟩
  | .lam _, _, .lam hb =>
    let ⟨b₂, hbEq, hb'⟩ := erLevelEqShift1Inv hb
    ⟨.lam b₂, congrArg ErTm.lam hbEq, .lam hb'⟩
  | .app _ _, _, .app hf ha =>
    let ⟨f₂, hfEq, hf'⟩ := erLevelEqShift1Inv hf
    let ⟨a₂, haEq, ha'⟩ := erLevelEqShift1Inv ha
    ⟨.app f₂ a₂, congr2 ErTm.app hfEq haEq, .app hf' ha'⟩
  | .letBind _ _ _, _, .letBind ht hv hb =>
    let ⟨t₂, htEq, ht'⟩ := erLevelEqShift1Inv ht
    let ⟨v₂, hvEq, hv'⟩ := erLevelEqShift1Inv hv
    let ⟨b₂, hbEq, hb'⟩ := erLevelEqShift1Inv hb
    ⟨.letBind t₂ v₂ b₂, congr3 ErTm.letBind htEq hvEq hbEq, .letBind ht' hv' hb'⟩
  | .fix _ _, _, .fix ht hb =>
    let ⟨t₂, htEq, ht'⟩ := erLevelEqShift1Inv ht
    let ⟨b₂, hbEq, hb'⟩ := erLevelEqShift1Inv hb
    ⟨.fix t₂ b₂, congr2 ErTm.fix htEq hbEq, .fix ht' hb'⟩

private theorem erLevelEqAppList {f₁ f₂ : ErTm} (hf : ErLevelEq f₁ f₂) :
    ∀ {xs₁ xs₂ : List ErTm}, ErLevelEqList xs₁ xs₂ → ErLevelEq (erAppList f₁ xs₁) (erAppList f₂ xs₂)
  | _, _, .nil => hf
  | _, _, .cons hx hxs => erLevelEqAppList (.app hf hx) hxs

private theorem erLevelEqAppListInv :
    ∀ {xs₁ : List ErTm} {h₁ t₂ : ErTm}, ErLevelEq (erAppList h₁ xs₁) t₂ →
      ∃ h₂ xs₂, t₂ = erAppList h₂ xs₂ ∧ ErLevelEq h₁ h₂ ∧ ErLevelEqList xs₁ xs₂
  | [], _, _, h => ⟨_, [], rfl, h, .nil⟩
  | x :: xs, h₁, _, h =>
    let ⟨_, xs₂, ht₂, hh', hxs₂⟩ := erLevelEqAppListInv (xs₁ := xs) (h₁ := .app h₁ x) h
    match hh' with
    | .app hh₂ hx₂ => ⟨_, _ :: xs₂, ht₂, hh₂, .cons hx₂ hxs₂⟩

private theorem erLevelEqListLen : ∀ {xs₁ xs₂ : List ErTm}, ErLevelEqList xs₁ xs₂ → xs₁.length = xs₂.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => congrArg Nat.succ (erLevelEqListLen h)

private theorem erLevelEqListAppend :
    ∀ {a₁ a₂ b₁ b₂ : List ErTm}, ErLevelEqList a₁ a₂ → ErLevelEqList b₁ b₂ →
      ErLevelEqList (a₁ ++ b₁) (a₂ ++ b₂)
  | _, _, _, _, .nil, h2 => h2
  | _, _, _, _, .cons hx hxs, h2 => .cons hx (erLevelEqListAppend hxs h2)

private theorem erLevelEqListAppendInv :
    ∀ {a₁ b₁ c₂ : List ErTm}, ErLevelEqList (a₁ ++ b₁) c₂ →
      ∃ a₂ b₂, c₂ = a₂ ++ b₂ ∧ ErLevelEqList a₁ a₂ ∧ ErLevelEqList b₁ b₂
  | [], _, c₂, h => ⟨[], c₂, rfl, .nil, h⟩
  | _ :: _, _, _, .cons hx hxs =>
    let ⟨a₂, b₂, hc, ha, hb⟩ := erLevelEqListAppendInv hxs
    ⟨_ :: a₂, b₂, congrArg (List.cons _) hc, .cons hx ha, hb⟩

private theorem erLevelEqListSingletonInv {x₁ : ErTm} :
    ∀ {c₂ : List ErTm}, ErLevelEqList [x₁] c₂ → ∃ x₂, c₂ = [x₂] ∧ ErLevelEq x₁ x₂
  | [_], .cons hx .nil => ⟨_, rfl, hx⟩

private theorem erLevelEqListTake :
    ∀ (k : Nat) {xs₁ xs₂ : List ErTm}, ErLevelEqList xs₁ xs₂ →
      ErLevelEqList (listTake k xs₁) (listTake k xs₂)
  | 0, _, _, _ => .nil
  | _ + 1, _, _, .nil => .nil
  | k + 1, _, _, .cons hx hxs => .cons hx (erLevelEqListTake k hxs)

private theorem erLevelEqListGetTm :
    ∀ {xs₁ xs₂ : List ErTm}, ErLevelEqList xs₁ xs₂ → ∀ k,
      ErLevelEq (erGetTmOrSort0 xs₁ k) (erGetTmOrSort0 xs₂ k)
  | _, _, .nil, _ => .sort (levelEqRefl .zero)
  | _, _, .cons hx _, 0 => hx
  | _, _, .cons _ hxs, k + 1 => erLevelEqListGetTm hxs k

private theorem erLevelEqMkLams :
    ∀ (k : Nat) {b₁ b₂ : ErTm}, ErLevelEq b₁ b₂ → ErLevelEq (erMkLams k b₁) (erMkLams k b₂)
  | 0, _, _, h => h
  | k + 1, _, _, h => .lam (erLevelEqMkLams k h)

private theorem erLevelEqSubstArgs :
    ∀ (k : Nat) {args₁ args₂ : List ErTm} {t₁ t₂ : ErTm},
      ErLevelEqList args₁ args₂ → ErLevelEq t₁ t₂ →
      ErLevelEq (erSubstArgs k args₁ t₁) (erSubstArgs k args₂ t₂)
  | _, _, _, _, _, .nil, ht => ht
  | k, _ :: as₁, _ :: as₂, _, _, .cons ha has, ht => by
    have hlen := erLevelEqListLen has
    change ErLevelEq (erSubstArgs k as₁ (erSubstAt (k + as₁.length) (erShift (k + as₁.length) 0 _) _))
      (erSubstArgs k as₂ (erSubstAt (k + as₂.length) (erShift (k + as₂.length) 0 _) _))
    rw [← hlen]
    exact erLevelEqSubstArgs k has (erLevelEqSubst (k + as₁.length) (erLevelEqShift _ 0 ha) ht)

private theorem erLevelEqListRefl : ∀ xs : List ErTm, ErLevelEqList xs xs
  | [] => .nil
  | x :: xs => .cons (erLevelEqRefl x) (erLevelEqListRefl xs)

private theorem recIndLvlsLevelEq (d : IndDesc) {ls₁ ls₂ : List XingLevel} (h : LevelListEq ls₁ ls₂) :
    LevelListEq (recIndLvls d ls₁) (recIndLvls d ls₂) := by
  unfold recIndLvls
  cases d.largeElim with
  | false => exact h
  | true =>
    cases h with
    | nil => exact .nil
    | cons _ hrest => exact hrest

private theorem erLevelEqBuildIhs {lvls₁ lvls₂ : List XingLevel} (hlvls : LevelListEq lvls₁ lvls₂)
    {rp₁ rp₂ : ErTm} {ps₁ ps₂ fs₁ fs₂ : List ErTm}
    (hrp : ErLevelEq rp₁ rp₂) (hp : ErLevelEqList ps₁ ps₂) (hf : ErLevelEqList fs₁ fs₂) :
    ∀ (j : Nat) (fs : List DescField),
      ErLevelEqList (erBuildIhs lvls₁ rp₁ ps₁ fs₁ j fs) (erBuildIhs lvls₂ rp₂ ps₂ fs₂ j fs)
  | _, [] => .nil
  | j, .plain _ _ :: fs => erLevelEqBuildIhs hlvls hrp hp hf (j + 1) fs
  | j, .recField binders retIndices :: fs => by
    unfold erBuildIhs erMkIhValue
    have hpref := erLevelEqListAppend hp (erLevelEqListTake j hf)
    have hret : ErLevelEqList
        ((eraseList (instUnivList (levelAt lvls₁) retIndices)).map (erSubstArgs binders.length (ps₁ ++ listTake j fs₁)))
        ((eraseList (instUnivList (levelAt lvls₂) retIndices)).map (erSubstArgs binders.length (ps₂ ++ listTake j fs₂))) := by
      have aux : ∀ rs : List DTm, ErLevelEqList
          ((eraseList (instUnivList (levelAt lvls₁) rs)).map (erSubstArgs binders.length (ps₁ ++ listTake j fs₁)))
          ((eraseList (instUnivList (levelAt lvls₂) rs)).map (erSubstArgs binders.length (ps₂ ++ listTake j fs₂))) := by
        intro rs; induction rs with
        | nil => exact .nil
        | cons r rs ihr =>
          change ErLevelEqList (erSubstArgs binders.length _ (erase (instUnivTm (levelAt lvls₁) r)) :: _)
            (erSubstArgs binders.length _ (erase (instUnivTm (levelAt lvls₂) r)) :: _)
          rw [eraseInstUniv, eraseInstUniv]
          exact .cons (erLevelEqSubstArgs binders.length hpref
            (erLevelEqInstUniv (fun i => levelListEqAt hlvls i) (erase r))) ihr
      exact aux retIndices
    exact .cons (erLevelEqMkLams binders.length (erLevelEqAppList (erLevelEqShift binders.length 0 hrp)
      (erLevelEqListAppend hret (.cons (erLevelEqAppList (erLevelEqShift binders.length 0 (erLevelEqListGetTm hf j)) (erLevelEqListRefl _)) .nil))))
      (erLevelEqBuildIhs hlvls hrp hp hf (j + 1) fs)

private theorem erLevelEqIotaRhs (tag ci : Nat) (d : IndDesc) (c : CtorDesc)
    {rl₁ rl₂ : List XingLevel} (hrl : LevelListEq rl₁ rl₂)
    {ps₁ ps₂ ms₁ ms₂ fs₁ fs₂ : List ErTm} {m₁ m₂ : ErTm}
    (hp : ErLevelEqList ps₁ ps₂) (hm : ErLevelEq m₁ m₂)
    (hmins : ErLevelEqList ms₁ ms₂) (hf : ErLevelEqList fs₁ fs₂) :
    ErLevelEq (erIotaRhs tag ci d c rl₁ ps₁ m₁ ms₁ fs₁) (erIotaRhs tag ci d c rl₂ ps₂ m₂ ms₂ fs₂) := by
  unfold erIotaRhs
  have hrp := erLevelEqAppList (.recTm tag hrl)
    (erLevelEqListAppend (erLevelEqListAppend hp (.cons hm .nil)) hmins)
  exact erLevelEqAppList (erLevelEqListGetTm hmins ci)
    (erLevelEqListAppend hf (erLevelEqBuildIhs (recIndLvlsLevelEq d hrl) hrp hp hf 0 c.fields))

private theorem erLookupValLevelEq :
    ∀ {Γ₁ Γ₂ : List ErCtxEntry} {k : Nat} {v₁ : ErTm},
      ErCtxLevelEq Γ₁ Γ₂ → erLookupVal Γ₁ k = some v₁ →
      ∃ v₂, erLookupVal Γ₂ k = some v₂ ∧ ErLevelEq v₁ v₂
  | _, _, _, _, .nil, h => nomatch h
  | _, _, 0, _, .cons .bind _, h => nomatch h
  | _, _, 0, _, .cons (.defn hv) _, h => by
    cases Option.some.inj h
    exact ⟨erShift 1 0 _, rfl, erLevelEqShift 1 0 hv⟩
  | _ :: _, _ :: _, k + 1, v₁, .cons _ hΓ, h => by
    rw [erLookupValSucc] at h
    cases hl : erLookupVal _ k with
    | none => rw [hl] at h; cases h
    | some v0 =>
      rw [hl] at h; cases Option.some.inj h
      have ⟨v0', hv0', heq⟩ := erLookupValLevelEq hΓ hl
      refine ⟨erShift 1 0 v0', ?_, erLevelEqShift 1 0 heq⟩
      rw [erLookupValSucc, hv0']; rfl

mutual
  private theorem erParStepLevelEqSim {env : DescIndEnv} {sig : DSig} :
      ∀ {Γ₁ : List ErCtxEntry} {t₁ u₁ : ErTm},
        ErParStep env sig Γ₁ t₁ u₁ →
        ∀ {Γ₂ : List ErCtxEntry} {t₂ : ErTm},
          ErCtxLevelEq Γ₁ Γ₂ → ErLevelEq t₁ t₂ →
          ∃ u₂, ErParStep env sig Γ₂ t₂ u₂ ∧ ErLevelEq u₁ u₂
    | _, _, _, .var _ k, Γ₂, _, _, .var _ => ⟨.var k, .var Γ₂ k, .var k⟩
    | _, _, _, .deltaLocal _ k v₁ v₁' hl hv, Γ₂, _, hΓ, .var _ =>
      let ⟨v₂, hl2, hvEq⟩ := erLookupValLevelEq hΓ hl
      let ⟨v₂', hv2, hv'Eq⟩ := erParStepLevelEqSim hv hΓ hvEq
      ⟨v₂', .deltaLocal Γ₂ k v₂ v₂' hl2 hv2, hv'Eq⟩
    | _, _, _, .sort _ _, Γ₂, _, _, .sort h => ⟨.sort _, .sort Γ₂ _, .sort h⟩
    | _, _, _, .const _ id _, Γ₂, _, _, .const _ h => ⟨.const id _, .const Γ₂ id _, .const id h⟩
    | _, _, _, .deltaConst _ id _ body hu hlen, Γ₂, _, _, .const _ hls =>
      ⟨erInstUniv (levelAt _) (erase body),
        .deltaConst Γ₂ id _ body hu ((levelListEqLen hls).symm.trans hlen),
        erLevelEqInstUniv (fun i => levelListEqAt hls i) (erase body)⟩
    | _, _, _, .ind _ tag _, Γ₂, _, _, .ind _ h => ⟨.ind tag _, .ind Γ₂ tag _, .ind tag h⟩
    | _, _, _, .ctor _ tag ci _, Γ₂, _, _, .ctor _ _ h => ⟨.ctor tag ci _, .ctor Γ₂ tag ci _, .ctor tag ci h⟩
    | _, _, _, .recTm _ tag _, Γ₂, _, _, .recTm _ h => ⟨.recTm tag _, .recTm Γ₂ tag _, .recTm tag h⟩
    | _, _, _, .pi sa sb, _, _, hΓ, .pi ha hb =>
      let ⟨a₂', ha2, haEq⟩ := erParStepLevelEqSim sa hΓ ha
      let ⟨b₂', hb2, hbEq⟩ := erParStepLevelEqSim sb (.cons .bind hΓ) hb
      ⟨.pi a₂' b₂', .pi ha2 hb2, .pi haEq hbEq⟩
    | _, _, _, .lam sb, _, _, hΓ, .lam hb =>
      let ⟨b₂', hb2, hbEq⟩ := erParStepLevelEqSim sb (.cons .bind hΓ) hb
      ⟨.lam b₂', .lam hb2, .lam hbEq⟩
    | _, _, _, .app sf sa, _, _, hΓ, .app hf ha =>
      let ⟨f₂', hf2, hfEq⟩ := erParStepLevelEqSim sf hΓ hf
      let ⟨a₂', ha2, haEq⟩ := erParStepLevelEqSim sa hΓ ha
      ⟨.app f₂' a₂', .app hf2 ha2, .app hfEq haEq⟩
    | _, _, _, .letBind st sv sb, _, _, hΓ, .letBind ht hv hb =>
      let ⟨t₂', ht2, htEq⟩ := erParStepLevelEqSim st hΓ ht
      let ⟨v₂', hv2, hvEq⟩ := erParStepLevelEqSim sv hΓ hv
      let ⟨b₂', hb2, hbEq⟩ := erParStepLevelEqSim sb (.cons (.defn hv) hΓ) hb
      ⟨.letBind t₂' v₂' b₂', .letBind ht2 hv2 hb2, .letBind htEq hvEq hbEq⟩
    | _, _, _, .fix st sb, _, _, hΓ, .fix ht hb =>
      let ⟨t₂', ht2, htEq⟩ := erParStepLevelEqSim st hΓ ht
      let ⟨b₂', hb2, hbEq⟩ := erParStepLevelEqSim sb (.cons .bind hΓ) hb
      ⟨.fix t₂' b₂', .fix ht2 hb2, .fix htEq hbEq⟩
    | _, _, _, .beta sb sa, _, _, hΓ, .app (.lam hb) ha =>
      let ⟨b₂', hb2, hbEq⟩ := erParStepLevelEqSim sb (.cons .bind hΓ) hb
      let ⟨a₂', ha2, haEq⟩ := erParStepLevelEqSim sa hΓ ha
      ⟨erSubstTop a₂' b₂', .beta hb2 ha2, erLevelEqSubst 0 haEq hbEq⟩
    | _, _, _, .zeta sv sb, _, _, hΓ, .letBind _ hv hb =>
      let ⟨v₂', hv2, hvEq⟩ := erParStepLevelEqSim sv hΓ hv
      let ⟨b₂', hb2, hbEq⟩ := erParStepLevelEqSim sb (.cons (.defn hv) hΓ) hb
      ⟨erSubstTop v₂' b₂', .zeta hv2 hb2, erLevelEqSubst 0 hvEq hbEq⟩
    | _, _, _, .eta se, _, _, hΓ, .lam (.app hg (.var 0)) =>
      let ⟨e₂, hgEq, heEq⟩ := erLevelEqShift1Inv hg
      let ⟨e₂', he2, he'Eq⟩ := erParStepLevelEqSim se hΓ heEq
      ⟨e₂', hgEq ▸ .eta he2, he'Eq⟩
    | _, _, _, .iota tag ci d c _ _ hd hget hplen hmlen hilen hcplen hflen hp hm hmins hfs,
      _, _, hΓ, hEq => by
      have ⟨h2, sp2, ht2, hh2, hsp2⟩ := erLevelEqAppListInv hEq
      subst ht2
      cases hh2 with
      | recTm _ hrl =>
        have ⟨sp1, majL, hsp1, hpre, hmajL⟩ := erLevelEqListAppendInv hsp2
        have ⟨maj2, hmaj2, hmajEq⟩ := erLevelEqListSingletonInv hmajL
        subst hsp1; subst hmaj2
        have ⟨sp3, idxs2, hsp3, hpre2, hidxs⟩ := erLevelEqListAppendInv hpre
        have ⟨sp4, mins2, hsp4, hpre3, hmins2⟩ := erLevelEqListAppendInv hpre2
        have ⟨ps2, motL, hsp5, hps2, hmotL⟩ := erLevelEqListAppendInv hpre3
        have ⟨mot2, hmot2, hmotEq⟩ := erLevelEqListSingletonInv hmotL
        subst hsp3; subst hsp4; subst hsp5; subst hmot2
        have ⟨ch2, cargs2, hmajC, hch2, hcargs2⟩ := erLevelEqAppListInv hmajEq
        subst hmajC
        cases hch2 with
        | ctor _ _ hcl =>
          have ⟨cps2, fs2, hcargs, hcps2, hfs2⟩ := erLevelEqListAppendInv hcargs2
          subst hcargs
          have ⟨ps2', hp2, hpEq⟩ := erParStepListLevelEqSim hp hΓ hps2
          have ⟨mot2', hm2, hmEq⟩ := erParStepLevelEqSim hm hΓ hmotEq
          have ⟨mins2', hmins2', hminsEq⟩ := erParStepListLevelEqSim hmins hΓ hmins2
          have ⟨fs2', hfs2', hfsEq⟩ := erParStepListLevelEqSim hfs hΓ hfs2
          exact ⟨erIotaRhs tag ci d c _ ps2' mot2' mins2' fs2',
            .iota tag ci d c _ _ hd hget
              ((erLevelEqListLen hps2).symm.trans hplen)
              ((erLevelEqListLen hmins2).symm.trans hmlen)
              ((erLevelEqListLen hidxs).symm.trans hilen)
              ((erLevelEqListLen hcps2).symm.trans hcplen)
              ((erLevelEqListLen hfs2).symm.trans hflen)
              hp2 hm2 hmins2' hfs2',
            erLevelEqIotaRhs tag ci d c hrl hpEq hmEq hminsEq hfsEq⟩

  private theorem erParStepListLevelEqSim {env : DescIndEnv} {sig : DSig} :
      ∀ {Γ₁ : List ErCtxEntry} {xs₁ ys₁ : List ErTm},
        ErParStepList env sig Γ₁ xs₁ ys₁ →
        ∀ {Γ₂ : List ErCtxEntry} {xs₂ : List ErTm},
          ErCtxLevelEq Γ₁ Γ₂ → ErLevelEqList xs₁ xs₂ →
          ∃ ys₂, ErParStepList env sig Γ₂ xs₂ ys₂ ∧ ErLevelEqList ys₁ ys₂
    | _, _, _, .nil _, Γ₂, _, _, .nil => ⟨[], .nil Γ₂, .nil⟩
    | _, _, _, .cons sx sxs, _, _, hΓ, .cons hx hxs =>
      let ⟨y₂, hy2, hyEq⟩ := erParStepLevelEqSim sx hΓ hx
      let ⟨ys₂, hys2, hysEq⟩ := erParStepListLevelEqSim sxs hΓ hxs
      ⟨y₂ :: ys₂, .cons hy2 hys2, .cons hyEq hysEq⟩
end

private theorem erParStepsLevelEqSim {env : DescIndEnv} {sig : DSig}
    {Γ₁ Γ₂ : List ErCtxEntry} (hΓ : ErCtxLevelEq Γ₁ Γ₂) :
    ∀ {t₁ t₂ u₁ : ErTm}, ErLevelEq t₁ t₂ →
      ErParSteps env sig Γ₁ t₁ u₁ →
      ∃ u₂, ErParSteps env sig Γ₂ t₂ u₂ ∧ ErLevelEq u₁ u₂
  | _, _, _, hEq, .refl _ => ⟨_, .refl _, hEq⟩
  | _, _, _, hEq, .step hs hrest =>
    let ⟨_, hm2, hmEq⟩ := erParStepLevelEqSim hs hΓ hEq
    let ⟨u₂, hu2, huEq⟩ := erParStepsLevelEqSim hΓ hmEq hrest
    ⟨u₂, .step hm2 hu2, huEq⟩

/-- Church–Rosser theorem for domain-erased conversion `ErConv` (`β + ζ + ι + δ_local + δ_const + η + LevelEq`). -/
theorem erConvChurchRosser {env : DescIndEnv} {sig : DSig}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    {Γ : List ErCtxEntry} {a b : ErTm} (h : ErConv env sig Γ a b) :
    ∃ c₁ c₂, ErParSteps env sig Γ a c₁ ∧ ErParSteps env sig Γ b c₂ ∧ ErLevelEq c₁ c₂ := by
  induction h with
  | refl t => exact ⟨t, t, .refl t, .refl t, erLevelEqRefl t⟩
  | step hs => exact ⟨_, _, erParStepsOne hs, .refl _, erLevelEqRefl _⟩
  | level hl => exact ⟨_, _, .refl _, .refl _, hl⟩
  | symm _ ih =>
    have ⟨c₁, c₂, h1, h2, hl⟩ := ih
    exact ⟨c₂, c₁, h2, h1, erLevelEqSymm hl⟩
  | trans _ _ ih1 ih2 =>
    have ⟨c₁, c₂, hac1, hbc2, hl1⟩ := ih1
    have ⟨d₁, d₂, hbd1, hed2, hl2⟩ := ih2
    have ⟨m, hc2m, hd1m⟩ := erParStepsConfluence hc he hbc2 hbd1
    have ⟨m₁, hc1m1, hlm1⟩ := erParStepsLevelEqSim (erCtxLevelEqRefl Γ) (erLevelEqSymm hl1) hc2m
    have ⟨m₂, hd2m2, hlm2⟩ := erParStepsLevelEqSim (erCtxLevelEqRefl Γ) hl2 hd1m
    exact ⟨m₁, m₂, erParStepsTrans hac1 hc1m1, erParStepsTrans hed2 hd2m2,
      erLevelEqTrans (erLevelEqSymm hlm1) hlm2⟩

/-! ### Embedding `DEqTm` into `ErConv` and Syntactic Injectivity / Disjointness Even Under Function η -/

private theorem erConvCongPi {env : DescIndEnv} {sig : DSig} {Γ : List ErCtxEntry}
    {a₁ a₂ b₁ b₂ : ErTm}
    (ha : ErConv env sig Γ a₁ a₂) (hb : ErConv env sig (.bind :: Γ) b₁ b₂) :
    ErConv env sig Γ (.pi a₁ b₁) (.pi a₂ b₂) := by
  have h1 : ∀ {x y : ErTm}, ErConv env sig Γ x y → ∀ b, ErConv env sig Γ (.pi x b) (.pi y b) := by
    intro x y hxy
    induction hxy with
    | refl _ => intro b; exact .refl _
    | step hs => intro b; exact .step (.pi hs (erParStepRefl _ b))
    | level hl => intro b; exact .level (.pi hl (erLevelEqRefl b))
    | symm _ ih => intro b; exact .symm (ih b)
    | trans _ _ ih1 ih2 => intro b; exact .trans (ih1 b) (ih2 b)
  have h2 : ∀ {x y : ErTm}, ErConv env sig (.bind :: Γ) x y → ∀ a, ErConv env sig Γ (.pi a x) (.pi a y) := by
    intro x y hxy
    induction hxy with
    | refl _ => intro a; exact .refl _
    | step hs => intro a; exact .step (.pi (erParStepRefl Γ a) hs)
    | level hl => intro a; exact .level (.pi (erLevelEqRefl a) hl)
    | symm _ ih => intro a; exact .symm (ih a)
    | trans _ _ ih1 ih2 => intro a; exact .trans (ih1 a) (ih2 a)
  exact .trans (h1 ha b₁) (h2 hb a₂)

private theorem erConvCongLam {env : DescIndEnv} {sig : DSig} {Γ : List ErCtxEntry}
    {b₁ b₂ : ErTm} (hb : ErConv env sig (.bind :: Γ) b₁ b₂) :
    ErConv env sig Γ (.lam b₁) (.lam b₂) := by
  induction hb with
  | refl _ => exact .refl _
  | step hs => exact .step (.lam hs)
  | level hl => exact .level (.lam hl)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

private theorem erConvCongApp {env : DescIndEnv} {sig : DSig} {Γ : List ErCtxEntry}
    {f₁ f₂ a₁ a₂ : ErTm}
    (hf : ErConv env sig Γ f₁ f₂) (ha : ErConv env sig Γ a₁ a₂) :
    ErConv env sig Γ (.app f₁ a₁) (.app f₂ a₂) := by
  have h1 : ∀ {x y : ErTm}, ErConv env sig Γ x y → ∀ a, ErConv env sig Γ (.app x a) (.app y a) := by
    intro x y hxy; induction hxy with
    | refl _ => intro a; exact .refl _
    | step hs => intro a; exact .step (.app hs (erParStepRefl Γ a))
    | level hl => intro a; exact .level (.app hl (erLevelEqRefl a))
    | symm _ ih => intro a; exact .symm (ih a)
    | trans _ _ ih1 ih2 => intro a; exact .trans (ih1 a) (ih2 a)
  have h2 : ∀ {x y : ErTm}, ErConv env sig Γ x y → ∀ f, ErConv env sig Γ (.app f x) (.app f y) := by
    intro x y hxy; induction hxy with
    | refl _ => intro f; exact .refl _
    | step hs => intro f; exact .step (.app (erParStepRefl Γ f) hs)
    | level hl => intro f; exact .level (.app (erLevelEqRefl f) hl)
    | symm _ ih => intro f; exact .symm (ih f)
    | trans _ _ ih1 ih2 => intro f; exact .trans (ih1 f) (ih2 f)
  exact .trans (h1 hf a₁) (h2 ha f₂)

private theorem erConvCongFix {env : DescIndEnv} {sig : DSig} {Γ : List ErCtxEntry}
    {t₁ t₂ b₁ b₂ : ErTm}
    (ht : ErConv env sig Γ t₁ t₂) (hb : ErConv env sig (.bind :: Γ) b₁ b₂) :
    ErConv env sig Γ (.fix t₁ b₁) (.fix t₂ b₂) := by
  have h1 : ∀ {x y : ErTm}, ErConv env sig Γ x y → ∀ b, ErConv env sig Γ (.fix x b) (.fix y b) := by
    intro x y hxy; induction hxy with
    | refl _ => intro b; exact .refl _
    | step hs => intro b; exact .step (.fix hs (erParStepRefl _ b))
    | level hl => intro b; exact .level (.fix hl (erLevelEqRefl b))
    | symm _ ih => intro b; exact .symm (ih b)
    | trans _ _ ih1 ih2 => intro b; exact .trans (ih1 b) (ih2 b)
  have h2 : ∀ {x y : ErTm}, ErConv env sig (.bind :: Γ) x y → ∀ t, ErConv env sig Γ (.fix t x) (.fix t y) := by
    intro x y hxy; induction hxy with
    | refl _ => intro t; exact .refl _
    | step hs => intro t; exact .step (.fix (erParStepRefl Γ t) hs)
    | level hl => intro t; exact .level (.fix (erLevelEqRefl t) hl)
    | symm _ ih => intro t; exact .symm (ih t)
    | trans _ _ ih1 ih2 => intro t; exact .trans (ih1 t) (ih2 t)
  exact .trans (h1 ht b₁) (h2 hb t₂)

private theorem erConvSubstTopDefn {env : DescIndEnv} {sig : DSig}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    {Γ : List ErCtxEntry} {v : ErTm} :
    ∀ {b₁ b₂ : ErTm}, ErConv env sig (.defn v :: Γ) b₁ b₂ →
      ErConv env sig Γ (erSubstTop v b₁) (erSubstTop v b₂)
  | _, _, .refl _ => .refl _
  | _, _, .step hs => .step (erParStepSubstTopDefn hc he hs (erParStepRefl Γ v))
  | _, _, .level hl => .level (erLevelEqSubst 0 (erLevelEqRefl v) hl)
  | _, _, .symm h => .symm (erConvSubstTopDefn hc he h)
  | _, _, .trans h1 h2 => .trans (erConvSubstTopDefn hc he h1) (erConvSubstTopDefn hc he h2)

private theorem erConvSubstTopArg {env : DescIndEnv} {sig : DSig}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    {Γ : List ErCtxEntry} {v₁ v₂ : ErTm} (hv : ErConv env sig Γ v₁ v₂) (b : ErTm) :
    ErConv env sig Γ (erSubstTop v₁ b) (erSubstTop v₂ b) := by
  induction hv with
  | refl _ => exact .refl _
  | step hs => exact .step (erParStepSubstTopBind hc he (erParStepRefl (.bind :: Γ) b) hs)
  | level hl => exact .level (erLevelEqSubst 0 hl (erLevelEqRefl b))
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- Every typed conversion `DEqTm env sig w Γ t u T` erases to `ErConv env sig (eraseCtx Γ) (erase t) (erase u)`. -/
theorem deqTm_to_erConv {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env) :
    ∀ {Γ : List DCtxEntry} {t u T : DTm},
      DEqTm env sig w Γ t u T → ErConv env sig (eraseCtx Γ) (erase t) (erase u)
  | _, _, _, _, .refl _ => .refl _
  | _, _, _, _, .symm h => .symm (deqTm_to_erConv hc he h)
  | _, _, _, _, .trans h1 h2 => .trans (deqTm_to_erConv hc he h1) (deqTm_to_erConv hc he h2)
  | _, _, _, _, .conv h _ _ => deqTm_to_erConv hc he h
  | _, _, _, _, .beta _ _ _ => by
    change ErConv env sig _ (.app (.lam (erase _)) (erase _)) (erase (substTop _ _))
    unfold substTop; rw [eraseSubstAt]
    exact .step (.beta (erParStepRefl _ _) (erParStepRefl _ _))
  | _, _, _, _, .zeta _ _ _ => by
    change ErConv env sig _ (.letBind _ _ _) (erase (substTop _ _))
    unfold substTop; rw [eraseSubstAt]
    exact .step (.zeta (erParStepRefl _ _) (erParStepRefl _ _))
  | _, _, _, _, .deltaLocal _ hval =>
    .step (.deltaLocal _ _ _ _ (eraseLookupVal _ _ _ hval) (erParStepRefl _ _))
  | _, _, _, _, .deltaConst id ls _ body _ hu hlen _ => by
    change ErConv env sig _ (.const id ls) (erase (instUnivTm (levelAt ls) body))
    rw [eraseInstUniv]
    exact .step (.deltaConst _ id ls body hu hlen)
  | _, _, _, _, .iota tag ci d c recLvls params motive minors fields hd hget _ hplen hmlen hflen _ _ => by
    rw [eraseAppList, eraseListAppend, eraseListAppend, eraseListAppend, eraseListAppend, eraseIotaRhs]
    change ErConv env sig _
      (erAppList (.recTm tag recLvls)
        (eraseList params ++ [erase motive] ++ eraseList minors ++
          eraseList (instRetIndices (recIndLvls d recLvls) c params fields) ++
          [erase (appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields))]))
      (erIotaRhs tag ci d c recLvls (eraseList params) (erase motive) (eraseList minors) (eraseList fields))
    rw [eraseAppList, eraseListAppend]
    have hwf := he tag d hd
    have hcWf := ctorsDescWfGet hwf.ctorsWf hget
    unfold ctorDescWfBool at hcWf
    have ⟨h1, _⟩ := boolAndTrue hcWf
    have ⟨h2, _⟩ := boolAndTrue h1
    have ⟨h3, _⟩ := boolAndTrue h2
    have ⟨_, hretLenB⟩ := boolAndTrue h3
    have hilen : (eraseList (instRetIndices (recIndLvls d recLvls) c params fields)).length = d.indices.length := by
      rw [eraseListLen]
      unfold instRetIndices
      rw [listMapLen, instUnivListLen]
      exact natEqBoolTrue hretLenB
    exact .step (.iota tag ci d c recLvls (recIndLvls d recLvls) hd hget
      ((eraseListLen params).trans hplen)
      ((eraseListLen minors).trans hmlen)
      hilen
      ((eraseListLen params).trans hplen)
      ((eraseListLen fields).trans hflen)
      (erParStepListRefl _ _) (erParStepRefl _ _)
      (erParStepListRefl _ _) (erParStepListRefl _ _))
  | _, _, _, _, .eta _ _ => by
    change ErConv env sig _ (.lam (.app (erase (shift 1 0 _)) (.var 0))) (erase _)
    rw [eraseShift]
    exact .step (.eta (erParStepRefl _ _))
  | _, _, _, _, .sortLvl h => .level (.sort h)
  | _, _, _, _, .constLvl id _ _ _ h _ => .level (.const id h)
  | _, _, _, _, .indLvl tag _ _ _ h => .level (.ind tag h)
  | _, _, _, _, .ctorLvl tag ci _ _ _ _ _ h => .level (.ctor tag ci h)
  | _, _, _, _, .recLvl tag _ _ _ h => .level (.recTm tag h)
  | _, _, _, _, .piCong hA hB => erConvCongPi (deqTm_to_erConv hc he hA) (deqTm_to_erConv hc he hB)
  | _, _, _, _, .lamCong _ _ hb => erConvCongLam (deqTm_to_erConv hc he hb)
  | _, _, _, _, .appCong hf ha => erConvCongApp (deqTm_to_erConv hc he hf) (deqTm_to_erConv hc he ha)
  | _, _, _, _, .letCong _ _ hv hb =>
    .trans (.step (.zeta (erParStepRefl _ _) (erParStepRefl _ _)))
      (.trans (erConvSubstTopDefn hc he (deqTm_to_erConv hc he hb))
        (.trans (erConvSubstTopArg hc he (deqTm_to_erConv hc he hv) _)
          (.symm (.step (.zeta (erParStepRefl _ _) (erParStepRefl _ _))))))
  | _, _, _, _, .fixCong _ _ hty hb => erConvCongFix (deqTm_to_erConv hc he hty) (deqTm_to_erConv hc he hb)

/-! ### Head-Preservation of `ErParSteps` and Injectivity / Disjointness Theorems -/

private theorem erParStepsSortInv {env : DescIndEnv} {sig : DSig} {Γ : List ErCtxEntry}
    {l : XingLevel} {u : ErTm} (h : ErParSteps env sig Γ (.sort l) u) : u = .sort l := by
  have aux : ∀ {a b : ErTm}, ErParSteps env sig Γ a b → a = .sort l → b = .sort l := by
    intro a b hab
    induction hab with
    | refl _ => intro ha; exact ha
    | step h1 _ ih =>
      intro ha
      cases h1 with
      | sort => exact ih ha
      | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        have ⟨hh, _⟩ := erAppListHeadInj (h₁ := .sort l) (h₂ := .recTm _ _) (xs₁ := []) rfl rfl ha.symm
        cases hh
      | var _ _ | deltaLocal _ _ _ _ _ _ | const _ _ _ | deltaConst _ _ _ _ _ _
      | ind _ _ _ | ctor _ _ _ _ | recTm _ _ _ | pi _ _ | lam _ | app _ _ | letBind _ _ _ | fix _ _
      | beta _ _ | zeta _ _ | eta _ => cases ha
  exact aux h rfl

private theorem erParStepsPiInv {env : DescIndEnv} {sig : DSig} {Γ : List ErCtxEntry}
    {a b u : ErTm} (h : ErParSteps env sig Γ (.pi a b) u) :
    ∃ a' b', u = .pi a' b' ∧ ErParSteps env sig Γ a a' ∧ ErParSteps env sig (.bind :: Γ) b b' := by
  have aux : ∀ {t u : ErTm}, ErParSteps env sig Γ t u → ∀ a b, t = .pi a b →
      ∃ a' b', u = .pi a' b' ∧ ErParSteps env sig Γ a a' ∧ ErParSteps env sig (.bind :: Γ) b b' := by
    intro t u htu
    induction htu with
    | refl _ => intro a b ht; exact ⟨a, b, ht, .refl a, .refl b⟩
    | step h1 _ ih =>
      intro a b ht
      cases h1 with
      | pi ha hb =>
        have ⟨haEq, hbEq⟩ := erPiInj ht
        subst haEq; subst hbEq
        have ⟨a', b', hu, ha', hb'⟩ := ih _ _ rfl
        exact ⟨a', b', hu, .step ha ha', .step hb hb'⟩
      | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        have ⟨hh, _⟩ := erAppListHeadInj (h₁ := .pi a b) (h₂ := .recTm _ _) (xs₁ := []) rfl rfl ht.symm
        cases hh
      | var _ _ | deltaLocal _ _ _ _ _ _ | sort _ _ | const _ _ _ | deltaConst _ _ _ _ _ _
      | ind _ _ _ | ctor _ _ _ _ | recTm _ _ _ | lam _ | app _ _ | letBind _ _ _ | fix _ _
      | beta _ _ | zeta _ _ | eta _ => cases ht
  exact aux h a b rfl

private theorem erParStepAppListIndInv {env : DescIndEnv} {sig : DSig}
    (tag : Nat) (ls : List XingLevel) :
    ∀ {Γ : List ErCtxEntry} {xs : List ErTm} {u : ErTm},
      ErParStep env sig Γ (erAppList (.ind tag ls) xs) u →
      ∃ xs', u = erAppList (.ind tag ls) xs' ∧ ErParStepList env sig Γ xs xs' := by
  intro Γ xs
  have hgen : ∀ (m : Nat) (ys : List ErTm) {u : ErTm}, ys.length = m →
      ErParStep env sig Γ (erAppList (.ind tag ls) ys) u →
      ∃ ys', u = erAppList (.ind tag ls) ys' ∧ ErParStepList env sig Γ ys ys' := by
    intro m
    induction m with
    | zero =>
      intro ys u hlen hstep
      cases ys with
      | nil =>
        generalize hL : ErTm.ind tag ls = lhs at hstep
        cases hstep with
        | ind =>
          have ⟨ht, hls⟩ := erIndInj hL; subst ht; subst hls
          exact ⟨[], rfl, .nil Γ⟩
        | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          have ⟨hh, _⟩ := erAppListHeadInj (h₁ := .ind tag ls) (h₂ := .recTm _ _) (xs₁ := []) rfl rfl hL
          cases hh
        | var _ _ | deltaLocal _ _ _ _ _ _ | sort _ _ | const _ _ _ | deltaConst _ _ _ _ _ _
        | ctor _ _ _ _ | recTm _ _ _ | pi _ _ | lam _ | app _ _ | letBind _ _ _ | fix _ _
        | beta _ _ | zeta _ _ | eta _ => cases hL
      | cons _ _ => cases hlen
    | succ m ih =>
      intro ys u hlen hstep
      have ⟨init, last, hys, hinit⟩ := listSplitLast m ys hlen
      subst hys
      rw [erAppListAppend] at hstep
      change ErParStep env sig Γ (.app (erAppList (.ind tag ls) init) last) u at hstep
      generalize hLHS : ErTm.app (erAppList (.ind tag ls) init) last = lhs at hstep
      cases hstep with
      | app hf ha =>
        have ⟨hfeq, haeq⟩ := erAppInj hLHS
        subst hfeq; subst haeq
        have ⟨init', hu', hlist⟩ := ih init hinit hf
        subst hu'
        refine ⟨init' ++ [_], ?_, erParStepListAppend hlist (.cons ha (.nil Γ))⟩
        rw [erAppListAppend]; rfl
      | beta _ _ =>
        have ⟨hfeq, _⟩ := erAppInj hLHS
        have hnl := erAppListNotLam (h := .ind tag ls) rfl init
        rw [hfeq] at hnl; exact Bool.noConfusion hnl
      | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        have h1 := (erAppListAppend (.ind tag ls) init [last]).trans hLHS
        have ⟨hh, _⟩ := erAppListHeadInj rfl rfl h1
        cases hh
      | var _ _ | deltaLocal _ _ _ _ _ _ | sort _ _ | const _ _ _ | deltaConst _ _ _ _ _ _
      | ind _ _ _ | ctor _ _ _ _ | recTm _ _ _ | pi _ _ | lam _ | letBind _ _ _ | fix _ _
      | zeta _ _ | eta _ => cases hLHS
  intro u hstep
  exact hgen xs.length xs rfl hstep

private theorem erParStepNListToStep {env : DescIndEnv} {sig : DSig} {n : Nat} {Γ : List ErCtxEntry}
    (hf : ∀ {x y : ErTm}, ErParStepN env sig n Γ x y → ErParStep env sig Γ x y) :
    ∀ {xs ys : List ErTm}, ErParStepNList env sig n Γ xs ys → ErParStepList env sig Γ xs ys
  | _, _, .nil _ _ => .nil Γ
  | _, _, .cons hx hxs => .cons (hf hx) (erParStepNListToStep hf hxs)

private theorem erParStepNToStep {env : DescIndEnv} {sig : DSig} :
    ∀ {m : Nat} {Δ : List ErCtxEntry} {a b : ErTm},
      ErParStepN env sig m Δ a b → ErParStep env sig Δ a b
  | _, Δ, _, _, .var _ _ k => .var Δ k
  | _, Δ, _, _, .deltaLocal _ k v v' hl hv => .deltaLocal Δ k v v' hl (erParStepNToStep hv)
  | _, Δ, _, _, .sort _ _ l => .sort Δ l
  | _, Δ, _, _, .const _ _ id ls => .const Δ id ls
  | _, Δ, _, _, .deltaConst _ _ id ls body hu hl => .deltaConst Δ id ls body hu hl
  | _, Δ, _, _, .ind _ _ t ls => .ind Δ t ls
  | _, Δ, _, _, .ctor _ _ t c ls => .ctor Δ t c ls
  | _, Δ, _, _, .recTm _ _ t ls => .recTm Δ t ls
  | _, _, _, _, .pi ha hb => .pi (erParStepNToStep ha) (erParStepNToStep hb)
  | _, _, _, _, .lam hb => .lam (erParStepNToStep hb)
  | _, _, _, _, .app hf ha => .app (erParStepNToStep hf) (erParStepNToStep ha)
  | _, _, _, _, .letBind ht hv hb => .letBind (erParStepNToStep ht) (erParStepNToStep hv) (erParStepNToStep hb)
  | _, _, _, _, .fix ht hb => .fix (erParStepNToStep ht) (erParStepNToStep hb)
  | _, _, _, _, .beta hb ha => .beta (erParStepNToStep hb) (erParStepNToStep ha)
  | _, _, _, _, .zeta hv hb => .zeta (erParStepNToStep hv) (erParStepNToStep hb)
  | _, _, _, _, .eta he => .eta (erParStepNToStep he)
  | _, _, _, _, .iota t c d cd rl cl hd hg h1 h2 h3 h4 h5 hp hm hmins hfs =>
    .iota t c d cd rl cl hd hg h1 h2 h3 h4 h5
      (erParStepNListToStep erParStepNToStep hp)
      (erParStepNToStep hm)
      (erParStepNListToStep erParStepNToStep hmins)
      (erParStepNListToStep erParStepNToStep hfs)

private theorem erParStepAppListCtorInv' {env : DescIndEnv} {sig : DSig}
    (tag ci : Nat) (ls : List XingLevel)
    {Γ : List ErCtxEntry} {xs : List ErTm} {u : ErTm}
    (h : ErParStep env sig Γ (erAppList (.ctor tag ci ls) xs) u) :
    ∃ xs', u = erAppList (.ctor tag ci ls) xs' ∧ ErParStepList env sig Γ xs xs' := by
  have ⟨n, hn⟩ := erParStepToN h
  have ⟨xs', hu, hlist⟩ := erParStepNAppListCtorInv tag ci ls hn
  exact ⟨xs', hu, erParStepNListToStep erParStepNToStep hlist⟩

private theorem erParStepsListStep {env : DescIndEnv} {sig : DSig} {Γ : List ErCtxEntry} :
    ∀ {xs ys zs : List ErTm},
      ErParStepList env sig Γ xs ys → ErConvList env sig Γ ys zs → ErConvList env sig Γ xs zs
  | _, _, _, .nil _, h => h
  | _, _, _, .cons hx hxs, .cons hy hys => .cons (.trans (.step hx) hy) (erParStepsListStep hxs hys)

private theorem erConvListRefl {env : DescIndEnv} {sig : DSig} {Γ : List ErCtxEntry} :
    ∀ xs : List ErTm, ErConvList env sig Γ xs xs
  | [] => .nil
  | x :: xs => .cons (.refl x) (erConvListRefl xs)

private theorem erConvListSymm {env : DescIndEnv} {sig : DSig} {Γ : List ErCtxEntry} :
    ∀ {xs ys : List ErTm}, ErConvList env sig Γ xs ys → ErConvList env sig Γ ys xs
  | _, _, .nil => .nil
  | _, _, .cons hx hxs => .cons (.symm hx) (erConvListSymm hxs)

private theorem erConvListTrans {env : DescIndEnv} {sig : DSig} {Γ : List ErCtxEntry} :
    ∀ {xs ys zs : List ErTm}, ErConvList env sig Γ xs ys → ErConvList env sig Γ ys zs → ErConvList env sig Γ xs zs
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons hx hxs, .cons hy hys => .cons (.trans hx hy) (erConvListTrans hxs hys)

private theorem erConvListOfLevelEq {env : DescIndEnv} {sig : DSig} {Γ : List ErCtxEntry} :
    ∀ {xs ys : List ErTm}, ErLevelEqList xs ys → ErConvList env sig Γ xs ys
  | _, _, .nil => .nil
  | _, _, .cons hx hxs => .cons (.level hx) (erConvListOfLevelEq hxs)

private theorem erParStepsAppListIndInv {env : DescIndEnv} {sig : DSig} {Γ : List ErCtxEntry}
    (tag : Nat) (ls : List XingLevel) {xs : List ErTm} {u : ErTm}
    (h : ErParSteps env sig Γ (erAppList (.ind tag ls) xs) u) :
    ∃ xs', u = erAppList (.ind tag ls) xs' ∧ ErConvList env sig Γ xs xs' := by
  generalize hi : erAppList (.ind tag ls) xs = t at h
  induction h generalizing xs with
  | refl _ => exact ⟨xs, hi.symm, erConvListRefl xs⟩
  | step h1 _ ih =>
    subst hi
    have ⟨xs1, hu1, hstep⟩ := erParStepAppListIndInv tag ls h1
    have ⟨xs', hu', hconv⟩ := ih hu1.symm
    exact ⟨xs', hu', erParStepsListStep hstep hconv⟩

private theorem erParStepsAppListCtorInv {env : DescIndEnv} {sig : DSig} {Γ : List ErCtxEntry}
    (tag ci : Nat) (ls : List XingLevel) {xs : List ErTm} {u : ErTm}
    (h : ErParSteps env sig Γ (erAppList (.ctor tag ci ls) xs) u) :
    ∃ xs', u = erAppList (.ctor tag ci ls) xs' ∧ ErConvList env sig Γ xs xs' := by
  generalize hc0 : erAppList (.ctor tag ci ls) xs = t at h
  induction h generalizing xs with
  | refl _ => exact ⟨xs, hc0.symm, erConvListRefl xs⟩
  | step h1 _ ih =>
    subst hc0
    have ⟨xs1, hu1, hstep⟩ := erParStepAppListCtorInv' tag ci ls h1
    have ⟨xs', hu', hconv⟩ := ih hu1.symm
    exact ⟨xs', hu', erParStepsListStep hstep hconv⟩

theorem erParStepsHiddenConstInv {env : DescIndEnv} {sig : DSig} {Γ : List ErCtxEntry}
    {id : Nat} {ls : List XingLevel} {u : ErTm}
    (hOpaque : sig.unfoldOf id = none)
    (h : ErParSteps env sig Γ (.const id ls) u) : u = .const id ls := by
  have aux : ∀ {a b : ErTm}, ErParSteps env sig Γ a b → a = .const id ls → b = .const id ls := by
    intro a b hab
    induction hab with
    | refl _ => intro ha; exact ha
    | step h1 _ ih =>
      intro ha
      cases h1 with
      | const => exact ih ha
      | deltaConst _ _ _ _ hu _ =>
        have ⟨hid, _⟩ := erConstInj ha
        subst hid; rw [hOpaque] at hu; cases hu
      | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        have ⟨hh, _⟩ := erAppListHeadInj (h₁ := .const id ls) (h₂ := .recTm _ _) (xs₁ := []) rfl rfl ha.symm
        cases hh
      | var _ _ | deltaLocal _ _ _ _ _ _ | sort _ _ | ind _ _ _ | ctor _ _ _ _ | recTm _ _ _
      | pi _ _ | lam _ | app _ _ | letBind _ _ _ | fix _ _ | beta _ _ | zeta _ _ | eta _ =>
        cases ha
  exact aux h rfl

private theorem erParStepsToConv {env : DescIndEnv} {sig : DSig} {Γ : List ErCtxEntry} :
    ∀ {a b : ErTm}, ErParSteps env sig Γ a b → ErConv env sig Γ a b
  | _, _, .refl t => .refl t
  | _, _, .step hs hrest => .trans (.step hs) (erParStepsToConv hrest)

/-- `Sort` injectivity under typed conversion `DEqTm` (even in the presence of typed function `η`). -/
theorem dEqTmSortInj {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    {Γ : List DCtxEntry} {l₁ l₂ : XingLevel} {T : DTm}
    (h : DEqTm env sig w Γ (.sort l₁) (.sort l₂) T) : LevelEq l₁ l₂ := by
  have ⟨c₁, c₂, h1, h2, hl⟩ := erConvChurchRosser hc he (deqTm_to_erConv hc he h)
  rw [erParStepsSortInv h1, erParStepsSortInv h2] at hl
  cases hl with
  | sort hle => exact hle

/-- Disjointness of `Pi` and `Sort` under `DEqTm` (even with typed function `η`). -/
theorem dEqTmPiDisjointSort {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    {Γ : List DCtxEntry} {A B T : DTm} {l : XingLevel}
    (h : DEqTm env sig w Γ (.pi A B) (.sort l) T) : False := by
  have ⟨c₁, c₂, h1, h2, hl⟩ := erConvChurchRosser hc he (deqTm_to_erConv hc he h)
  have ⟨a', b', hc1, _, _⟩ := erParStepsPiInv h1
  rw [hc1, erParStepsSortInv h2] at hl
  cases hl

/-- Disjointness of applied `Ind` and `Sort` under `DEqTm`. -/
theorem dEqTmIndDisjointSort {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    {Γ : List DCtxEntry} {tag : Nat} {ls : List XingLevel} {args : List DTm} {l : XingLevel} {T : DTm}
    (h : DEqTm env sig w Γ (appList (.ind tag ls) args) (.sort l) T) : False := by
  have hconv := deqTm_to_erConv hc he h
  rw [eraseAppList] at hconv
  have ⟨c₁, c₂, h1, h2, hl⟩ := erConvChurchRosser hc he hconv
  have ⟨xs', hc1, _⟩ := erParStepsAppListIndInv tag ls h1
  rw [hc1, erParStepsSortInv h2] at hl
  have ⟨_, _, hEq, hh, _⟩ := erLevelEqAppListInv hl
  cases hh
  have ⟨hh2, _⟩ := erAppListHeadInj (h₁ := .sort l) (h₂ := .ind tag _) (xs₁ := []) rfl rfl hEq
  cases hh2

/-- Disjointness of applied `Ind` and `Pi` under `DEqTm`. -/
theorem dEqTmIndDisjointPi {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    {Γ : List DCtxEntry} {tag : Nat} {ls : List XingLevel} {args : List DTm} {A B T : DTm}
    (h : DEqTm env sig w Γ (appList (.ind tag ls) args) (.pi A B) T) : False := by
  have hconv := deqTm_to_erConv hc he h
  rw [eraseAppList] at hconv
  have ⟨c₁, c₂, h1, h2, hl⟩ := erConvChurchRosser hc he hconv
  have ⟨xs', hc1, _⟩ := erParStepsAppListIndInv tag ls h1
  have ⟨a', b', hc2, _, _⟩ := erParStepsPiInv h2
  rw [hc1, hc2] at hl
  have ⟨_, _, hEq, hh, _⟩ := erLevelEqAppListInv hl
  cases hh
  have ⟨hh2, _⟩ := erAppListHeadInj (h₁ := .pi a' b') (h₂ := .ind tag _) (xs₁ := []) rfl rfl hEq
  cases hh2

/-- Disjointness of applied `Ctor` and `Sort` under `DEqTm`. -/
theorem dEqTmCtorDisjointSort {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    {Γ : List DCtxEntry} {tag ci : Nat} {ls : List XingLevel} {args : List DTm} {l : XingLevel} {T : DTm}
    (h : DEqTm env sig w Γ (appList (.ctor tag ci ls) args) (.sort l) T) : False := by
  have hconv := deqTm_to_erConv hc he h
  rw [eraseAppList] at hconv
  have ⟨c₁, c₂, h1, h2, hl⟩ := erConvChurchRosser hc he hconv
  have ⟨xs', hc1, _⟩ := erParStepsAppListCtorInv tag ci ls h1
  rw [hc1, erParStepsSortInv h2] at hl
  have ⟨_, _, hEq, hh, _⟩ := erLevelEqAppListInv hl
  cases hh
  have ⟨hh2, _⟩ := erAppListHeadInj (h₁ := .sort l) (h₂ := .ctor tag ci _) (xs₁ := []) rfl rfl hEq
  cases hh2

/-- Disjointness of applied `Ctor` and `Pi` under `DEqTm`. -/
theorem dEqTmCtorDisjointPi {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    {Γ : List DCtxEntry} {tag ci : Nat} {ls : List XingLevel} {args : List DTm} {A B T : DTm}
    (h : DEqTm env sig w Γ (appList (.ctor tag ci ls) args) (.pi A B) T) : False := by
  have hconv := deqTm_to_erConv hc he h
  rw [eraseAppList] at hconv
  have ⟨c₁, c₂, h1, h2, hl⟩ := erConvChurchRosser hc he hconv
  have ⟨xs', hc1, _⟩ := erParStepsAppListCtorInv tag ci ls h1
  have ⟨a', b', hc2, _, _⟩ := erParStepsPiInv h2
  rw [hc1, hc2] at hl
  have ⟨_, _, hEq, hh, _⟩ := erLevelEqAppListInv hl
  cases hh
  have ⟨hh2, _⟩ := erAppListHeadInj (h₁ := .pi a' b') (h₂ := .ctor tag ci _) (xs₁ := []) rfl rfl hEq
  cases hh2

/-- Disjointness of applied `Ctor` and applied `Ind` under `DEqTm`. -/
theorem dEqTmCtorDisjointInd {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    {Γ : List DCtxEntry} {tag₁ ci tag₂ : Nat} {ls₁ ls₂ : List XingLevel} {args₁ args₂ : List DTm} {T : DTm}
    (h : DEqTm env sig w Γ (appList (.ctor tag₁ ci ls₁) args₁) (appList (.ind tag₂ ls₂) args₂) T) : False := by
  have hconv := deqTm_to_erConv hc he h
  rw [eraseAppList, eraseAppList] at hconv
  have ⟨c₁, c₂, h1, h2, hl⟩ := erConvChurchRosser hc he hconv
  have ⟨xs₁', hc1, _⟩ := erParStepsAppListCtorInv tag₁ ci ls₁ h1
  have ⟨xs₂', hc2, _⟩ := erParStepsAppListIndInv tag₂ ls₂ h2
  rw [hc1, hc2] at hl
  have ⟨_, _, hEq, hh, _⟩ := erLevelEqAppListInv hl
  cases hh
  have ⟨hh2, _⟩ := erAppListHeadInj (h₁ := .ind tag₂ ls₂) (h₂ := .ctor tag₁ ci _) rfl rfl hEq
  cases hh2

/-- Domain-erased `Pi` injectivity from `DEqTm` (even in the presence of typed function `η`). -/
theorem dEqTmPiInjErased {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    {Γ : List DCtxEntry} {A₁ A₂ B₁ B₂ T : DTm}
    (h : DEqTm env sig w Γ (.pi A₁ B₁) (.pi A₂ B₂) T) :
    ErConv env sig (eraseCtx Γ) (erase A₁) (erase A₂) ∧
    ErConv env sig (.bind :: eraseCtx Γ) (erase B₁) (erase B₂) := by
  have ⟨c₁, c₂, h1, h2, hl⟩ := erConvChurchRosser hc he (deqTm_to_erConv hc he h)
  have ⟨a₁', b₁', hc1, ha1, hb1⟩ := erParStepsPiInv h1
  have ⟨a₂', b₂', hc2, ha2, hb2⟩ := erParStepsPiInv h2
  rw [hc1, hc2] at hl
  cases hl with
  | pi hla hlb =>
    exact ⟨.trans (erParStepsToConv ha1) (.trans (.level hla) (.symm (erParStepsToConv ha2))),
           .trans (erParStepsToConv hb1) (.trans (.level hlb) (.symm (erParStepsToConv hb2)))⟩

/-- Domain-erased `Ind` injectivity from `DEqTm` (tag, semantic universe levels, and erased arguments). -/
theorem dEqTmIndInjErased {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    {Γ : List DCtxEntry} {tag₁ tag₂ : Nat} {ls₁ ls₂ : List XingLevel} {args₁ args₂ : List DTm} {T : DTm}
    (h : DEqTm env sig w Γ (appList (.ind tag₁ ls₁) args₁) (appList (.ind tag₂ ls₂) args₂) T) :
    tag₁ = tag₂ ∧ LevelListEq ls₁ ls₂ ∧ ErConvList env sig (eraseCtx Γ) (eraseList args₁) (eraseList args₂) := by
  have hconv := deqTm_to_erConv hc he h
  rw [eraseAppList, eraseAppList] at hconv
  have ⟨c₁, c₂, h1, h2, hl⟩ := erConvChurchRosser hc he hconv
  have ⟨xs₁', hc1, hx1⟩ := erParStepsAppListIndInv tag₁ ls₁ h1
  have ⟨xs₂', hc2, hx2⟩ := erParStepsAppListIndInv tag₂ ls₂ h2
  rw [hc1, hc2] at hl
  have ⟨hhead, ys₂, hEq, hh, hys⟩ := erLevelEqAppListInv hl
  cases hh with
  | ind _ hls =>
    have ⟨hh2, hxsEq⟩ := erAppListHeadInj (h₁ := .ind tag₂ ls₂) (h₂ := .ind tag₁ _) rfl rfl hEq
    have ⟨htag, hlsEq⟩ := erIndInj hh2
    subst htag; subst hlsEq; subst hxsEq
    exact ⟨rfl, hls, erConvListTrans hx1 (erConvListTrans (erConvListOfLevelEq hys) (erConvListSymm hx2))⟩

/-- Domain-erased `Ctor` injectivity from `DEqTm` (tag, constructor index, universe levels, and erased arguments). -/
theorem dEqTmCtorInjErased {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    {Γ : List DCtxEntry} {tag₁ ci₁ tag₂ ci₂ : Nat} {ls₁ ls₂ : List XingLevel} {args₁ args₂ : List DTm} {T : DTm}
    (h : DEqTm env sig w Γ (appList (.ctor tag₁ ci₁ ls₁) args₁) (appList (.ctor tag₂ ci₂ ls₂) args₂) T) :
    tag₁ = tag₂ ∧ ci₁ = ci₂ ∧ LevelListEq ls₁ ls₂ ∧
      ErConvList env sig (eraseCtx Γ) (eraseList args₁) (eraseList args₂) := by
  have hconv := deqTm_to_erConv hc he h
  rw [eraseAppList, eraseAppList] at hconv
  have ⟨c₁, c₂, h1, h2, hl⟩ := erConvChurchRosser hc he hconv
  have ⟨xs₁', hc1, hx1⟩ := erParStepsAppListCtorInv tag₁ ci₁ ls₁ h1
  have ⟨xs₂', hc2, hx2⟩ := erParStepsAppListCtorInv tag₂ ci₂ ls₂ h2
  rw [hc1, hc2] at hl
  have ⟨hhead, ys₂, hEq, hh, hys⟩ := erLevelEqAppListInv hl
  cases hh with
  | ctor _ _ hls =>
    have ⟨hh2, hxsEq⟩ := erAppListHeadInj (h₁ := .ctor tag₂ ci₂ ls₂) (h₂ := .ctor tag₁ ci₁ _) rfl rfl hEq
    have ⟨htag, hci, hlsEq⟩ := erCtorInj hh2
    subst htag; subst hci; subst hlsEq; subst hxsEq
    exact ⟨rfl, rfl, hls, erConvListTrans hx1 (erConvListTrans (erConvListOfLevelEq hys) (erConvListSymm hx2))⟩

/-! ## 5. Core Metatheory: Wall Bounds, Weakening, Substitution, Universe Instantiation, and Subject Reduction -/

/-- Transparent unfolding implies definition existence (`DSig.unfoldOf → DSig.defOf`). -/
theorem unfoldOfSomeToDefOf {sig : DSig} {id : Nat} {body : DTm}
    (h : sig.unfoldOf id = some body) : sig.defOf id = some body := by
  unfold DSig.unfoldOf at h
  cases hh : sig.isHidden id with
  | true => rw [hh] at h; cases h
  | false => rw [hh] at h; exact h

/-- Every well-formed signature `DescSigWf` satisfies `DescSigUnfoldClosed`. -/
theorem descSigWfToUnfoldClosed {env : DescIndEnv} {sig : DSig}
    (hs : DescSigWf env sig) : DescSigUnfoldClosed sig :=
  fun id body hu => hs.closedDef id body (unfoldOfSomeToDefOf hu)

/-! ### 5.1 Wall Mask Monotonicity and Term Wall Bounds -/

private theorem wallLeYunBitOfTrue {w : WallMask} (h : w.yun = true) :
    wallLe WallMask.yunBit w :=
  ⟨fun hx => Bool.noConfusion hx, fun hx => Bool.noConfusion hx,
   fun hx => Bool.noConfusion hx, fun _ => h⟩

mutual
  /-- Typing is monotonic in the ambient epistemic wall mask `w`. -/
  theorem dWallMono {env : DescIndEnv} {sig : DSig} {w₁ w₂ : WallMask}
      (hw : wallLe w₁ w₂) {Γ : List DCtxEntry} {t T : DTm}
      (h : DHasType env sig w₁ Γ t T) : DHasType env sig w₂ Γ t T :=
    match h with
    | .var hk => .var hk
    | .sort l => .sort l
    | .const id ls ty hty hlen hwc => .const id ls ty hty hlen (wallLeTrans hwc hw)
    | .ind tag lvls d hd hlen => .ind tag lvls d hd hlen
    | .pi hA hB => .pi (dWallMono hw hA) (dWallMono hw hB)
    | .lam hA hb => .lam (dWallMono hw hA) (dWallMono hw hb)
    | .app hf ha => .app (dWallMono hw hf) (dWallMono hw ha)
    | .letBind hty hv hb => .letBind (dWallMono hw hty) (dWallMono hw hv) (dWallMono hw hb)
    | .fix hyun hty hb => .fix (hw.2.2.2 hyun) (dWallMono hw hty) (dWallMono hw hb)
    | .ctor tag ci lvls d c hd hc hlen => .ctor tag ci lvls d c hd hc hlen
    | .recTm tag recLvls d hd hlen => .recTm tag recLvls d hd hlen
    | .conv ht hB hEq => .conv (dWallMono hw ht) (dWallMono hw hB) (dWallMonoEq hw hEq)

  /-- Typed conversion is monotonic in the ambient epistemic wall mask `w`. -/
  theorem dWallMonoEq {env : DescIndEnv} {sig : DSig} {w₁ w₂ : WallMask}
      (hw : wallLe w₁ w₂) {Γ : List DCtxEntry} {t u T : DTm}
      (h : DEqTm env sig w₁ Γ t u T) : DEqTm env sig w₂ Γ t u T :=
    match h with
    | .refl ht => .refl (dWallMono hw ht)
    | .symm h1 => .symm (dWallMonoEq hw h1)
    | .trans h1 h2 => .trans (dWallMonoEq hw h1) (dWallMonoEq hw h2)
    | .conv h1 hB hEq => .conv (dWallMonoEq hw h1) (dWallMono hw hB) (dWallMonoEq hw hEq)
    | .beta hA hb ha => .beta (dWallMono hw hA) (dWallMono hw hb) (dWallMono hw ha)
    | .zeta hty hv hb => .zeta (dWallMono hw hty) (dWallMono hw hv) (dWallMono hw hb)
    | .deltaLocal hty hval => .deltaLocal hty hval
    | .deltaConst id ls ty body hty hu hlen hwc =>
      .deltaConst id ls ty body hty hu hlen (wallLeTrans hwc hw)
    | .iota tag ci d c recLvls params motive minors fields hd hc hr hp hm hf hL hR =>
      .iota tag ci d c recLvls params motive minors fields hd hc hr hp hm hf
        (dWallMono hw hL) (dWallMono hw hR)
    | .eta hA hf => .eta (dWallMono hw hA) (dWallMono hw hf)
    | .sortLvl hl => .sortLvl hl
    | .constLvl id ty hty hlen hl hwc => .constLvl id ty hty hlen hl (wallLeTrans hwc hw)
    | .indLvl tag d hd hlen hl => .indLvl tag d hd hlen hl
    | .ctorLvl tag ci d c hd hc hlen hl => .ctorLvl tag ci d c hd hc hlen hl
    | .recLvl tag d hd hlen hl => .recLvl tag d hd hlen hl
    | .piCong hA hB => .piCong (dWallMonoEq hw hA) (dWallMonoEq hw hB)
    | .lamCong hA hEqA hb => .lamCong (dWallMono hw hA) (dWallMonoEq hw hEqA) (dWallMonoEq hw hb)
    | .appCong hf ha => .appCong (dWallMonoEq hw hf) (dWallMonoEq hw ha)
    | .letCong hty hEqTy hv hb =>
      .letCong (dWallMono hw hty) (dWallMonoEq hw hEqTy) (dWallMonoEq hw hv) (dWallMonoEq hw hb)
    | .fixCong hyun hty hEqTy hb =>
      .fixCong (hw.2.2.2 hyun) (dWallMono hw hty) (dWallMonoEq hw hEqTy) (dWallMonoEq hw hb)
end

/-- Every well-typed term under wall mask `w` has syntactic wall taint bounded by `w`. -/
theorem dHasTypeWallBound {env : DescIndEnv} {sig : DSig} {w : WallMask} :
    ∀ {Γ : List DCtxEntry} {t T : DTm},
      DHasType env sig w Γ t T → wallLe (wallOfTm sig t) w
  | _, _, _, .var _ => wallLeLi w
  | _, _, _, .sort _ => wallLeLi w
  | _, _, _, .const _ _ _ _ _ hw => hw
  | _, _, _, .ind _ _ _ _ _ => wallLeLi w
  | _, _, _, .pi hA hB => wallJoinLub (dHasTypeWallBound hA) (dHasTypeWallBound hB)
  | _, _, _, .lam hA hb => wallJoinLub (dHasTypeWallBound hA) (dHasTypeWallBound hb)
  | _, _, _, .app hf ha => wallJoinLub (dHasTypeWallBound hf) (dHasTypeWallBound ha)
  | _, _, _, .letBind hty hv hb =>
    wallJoinLub (dHasTypeWallBound hty)
      (wallJoinLub (dHasTypeWallBound hv) (dHasTypeWallBound hb))
  | _, _, _, .fix hyun hty hb =>
    wallJoinLub (wallLeYunBitOfTrue hyun)
      (wallJoinLub (dHasTypeWallBound hty) (dHasTypeWallBound hb))
  | _, _, _, .ctor _ _ _ _ _ _ _ _ => wallLeLi w
  | _, _, _, .recTm _ _ _ _ _ => wallLeLi w
  | _, _, _, .conv ht _ _ => dHasTypeWallBound ht

/-! ### 5.2 Weakening (`dWeakening`, `dWeakeningHead`, `dWeakeningClosed`) -/

private theorem shiftClosedZero (d c : Nat) {t : DTm} (h : isClosedAt 0 t = true) :
    shift d c t = t :=
  shiftClosedEq d c t (isClosedAtMono (Nat.zero_le c) t h)

private theorem substClosedZero (s : DTm) (c : Nat) {t : DTm} (h : isClosedAt 0 t = true) :
    substAt c s t = t :=
  substClosedEq s c t (isClosedAtMono (Nat.zero_le c) t h)

private theorem shiftAddOne (d : Nat) (t : DTm) :
    shift 1 d (shift d 0 t) = shift (d + 1) 0 t := by
  have h := shiftShift d 1 0 0 (Nat.zero_le 0) t
  rw [Nat.zero_add] at h
  rw [h, shiftAdd 1 d 0 t, Nat.add_comm 1 d]

mutual
  /-- Arbitrary middle-context weakening for `DHasType`. -/
  theorem dWeakeningAux {env : DescIndEnv} {sig : DSig} {w : WallMask}
      (he : DescEnvWf env) (hs : DescSigWf env sig)
      {Γ : List DCtxEntry} {e : DCtxEntry}
      {Γ' : List DCtxEntry} {t T : DTm} (h : DHasType env sig w Γ' t T) :
      ∀ (Δ : List DCtxEntry), Γ' = Δ ++ Γ →
        DHasType env sig w (shiftCtx 1 Δ ++ e :: Γ) (shift 1 Δ.length t) (shift 1 Δ.length T) := by
    match h with
    | @DHasType.var _ _ _ _ k T hk =>
      intro Δ hctx
      rw [hctx] at hk
      have hlu := lookupTyShiftInsert Γ e Δ k T hk
      change DHasType env sig w (shiftCtx 1 Δ ++ e :: Γ)
        (match natBle Δ.length k with | true => .var (k + 1) | false => .var k)
        (shift 1 Δ.length T)
      cases hb : natBle Δ.length k with
      | true => rw [hb] at hlu; exact .var hlu
      | false => rw [hb] at hlu; exact .var hlu
    | .sort l => intro _ _; exact .sort l
    | .const id ls ty hty hlen hw =>
      intro Δ _
      rw [shiftClosedZero 1 Δ.length (instUnivClosed (levelAt ls) 0 ty (hs.closedTy id ty hty))]
      exact .const id ls ty hty hlen hw
    | .ind tag lvls d hd hlen =>
      intro Δ _
      rw [shiftClosedZero 1 Δ.length (indArityClosed (he tag d hd) lvls)]
      exact .ind tag lvls d hd hlen
    | .pi hA hB =>
      intro Δ hctx
      exact .pi (dWeakeningAux he hs hA Δ hctx)
        (dWeakeningAux he hs hB (.bind _ :: Δ) (congrArg (List.cons _) hctx))
    | .lam hA hb =>
      intro Δ hctx
      exact .lam (dWeakeningAux he hs hA Δ hctx)
        (dWeakeningAux he hs hb (.bind _ :: Δ) (congrArg (List.cons _) hctx))
    | .app hf ha =>
      intro Δ hctx
      change DHasType env sig w (shiftCtx 1 Δ ++ e :: Γ)
        (.app (shift 1 Δ.length _) (shift 1 Δ.length _))
        (shift 1 Δ.length (substTop _ _))
      unfold substTop
      rw [shiftSubstGe 1 Δ.length 0 (Nat.zero_le _) _ _]
      exact .app (dWeakeningAux he hs hf Δ hctx) (dWeakeningAux he hs ha Δ hctx)
    | .letBind hty hv hb =>
      intro Δ hctx
      change DHasType env sig w (shiftCtx 1 Δ ++ e :: Γ)
        (.letBind (shift 1 Δ.length _) (shift 1 Δ.length _) (shift 1 (Δ.length + 1) _))
        (shift 1 Δ.length (substTop _ _))
      unfold substTop
      rw [shiftSubstGe 1 Δ.length 0 (Nat.zero_le _) _ _]
      exact .letBind (dWeakeningAux he hs hty Δ hctx) (dWeakeningAux he hs hv Δ hctx)
        (dWeakeningAux he hs hb (.defn _ _ :: Δ) (congrArg (List.cons _) hctx))
    | .fix hyun hty hb =>
      intro Δ hctx
      have hb' := dWeakeningAux he hs (e := e) hb (.bind _ :: Δ) (congrArg (List.cons _) hctx)
      change DHasType env sig w (.bind (shift 1 Δ.length _) :: (shiftCtx 1 Δ ++ e :: Γ))
        (shift 1 (Δ.length + 1) _) (shift 1 (Δ.length + 1) (shift 1 0 _)) at hb'
      rw [shiftShift 1 1 0 Δ.length (Nat.zero_le _) _] at hb'
      exact .fix hyun (dWeakeningAux he hs (e := e) hty Δ hctx) hb'
    | .ctor tag ci lvls d c hd hc hlen =>
      intro Δ _
      rw [shiftClosedZero 1 Δ.length (ctorTypeClosed (he tag d hd) hc lvls)]
      exact .ctor tag ci lvls d c hd hc hlen
    | .recTm tag recLvls d hd hlen =>
      intro Δ _
      rw [shiftClosedZero 1 Δ.length (recTypeClosed (he tag d hd) recLvls)]
      exact .recTm tag recLvls d hd hlen
    | .conv ht hB hEq =>
      intro Δ hctx
      exact .conv (dWeakeningAux he hs ht Δ hctx) (dWeakeningAux he hs hB Δ hctx)
        (dWeakeningEqAux he hs hEq Δ hctx)

  /-- Arbitrary middle-context weakening for `DEqTm`. -/
  theorem dWeakeningEqAux {env : DescIndEnv} {sig : DSig} {w : WallMask}
      (he : DescEnvWf env) (hs : DescSigWf env sig)
      {Γ : List DCtxEntry} {e : DCtxEntry}
      {Γ' : List DCtxEntry} {t u T : DTm} (h : DEqTm env sig w Γ' t u T) :
      ∀ (Δ : List DCtxEntry), Γ' = Δ ++ Γ →
        DEqTm env sig w (shiftCtx 1 Δ ++ e :: Γ)
          (shift 1 Δ.length t) (shift 1 Δ.length u) (shift 1 Δ.length T) := by
    match h with
    | .refl ht => intro Δ hctx; exact .refl (dWeakeningAux he hs ht Δ hctx)
    | .symm h1 => intro Δ hctx; exact .symm (dWeakeningEqAux he hs h1 Δ hctx)
    | .trans h1 h2 =>
      intro Δ hctx
      exact .trans (dWeakeningEqAux he hs h1 Δ hctx) (dWeakeningEqAux he hs h2 Δ hctx)
    | .conv h1 hB hEq =>
      intro Δ hctx
      exact .conv (dWeakeningEqAux he hs h1 Δ hctx) (dWeakeningAux he hs hB Δ hctx)
        (dWeakeningEqAux he hs hEq Δ hctx)
    | .beta hA hb ha =>
      intro Δ hctx
      change DEqTm env sig w _ (.app (.lam _ _) _) (shift 1 Δ.length (substTop _ _))
        (shift 1 Δ.length (substTop _ _))
      unfold substTop
      rw [shiftSubstGe 1 Δ.length 0 (Nat.zero_le _) _ _,
          shiftSubstGe 1 Δ.length 0 (Nat.zero_le _) _ _]
      exact .beta (dWeakeningAux he hs hA Δ hctx)
        (dWeakeningAux he hs hb (.bind _ :: Δ) (congrArg (List.cons _) hctx))
        (dWeakeningAux he hs ha Δ hctx)
    | .zeta hty hv hb =>
      intro Δ hctx
      change DEqTm env sig w _ (.letBind _ _ _) (shift 1 Δ.length (substTop _ _))
        (shift 1 Δ.length (substTop _ _))
      unfold substTop
      rw [shiftSubstGe 1 Δ.length 0 (Nat.zero_le _) _ _,
          shiftSubstGe 1 Δ.length 0 (Nat.zero_le _) _ _]
      exact .zeta (dWeakeningAux he hs hty Δ hctx) (dWeakeningAux he hs hv Δ hctx)
        (dWeakeningAux he hs hb (.defn _ _ :: Δ) (congrArg (List.cons _) hctx))
    | @DEqTm.deltaLocal _ _ _ _ k T v hty hval =>
      intro Δ hctx
      rw [hctx] at hty hval
      have hluT := lookupTyShiftInsert Γ e Δ k T hty
      have hluV := lookupValShiftInsert Γ e Δ k v hval
      change DEqTm env sig w (shiftCtx 1 Δ ++ e :: Γ)
        (match natBle Δ.length k with | true => .var (k + 1) | false => .var k)
        (shift 1 Δ.length v) (shift 1 Δ.length T)
      cases hb : natBle Δ.length k with
      | true => rw [hb] at hluT hluV; exact .deltaLocal hluT hluV
      | false => rw [hb] at hluT hluV; exact .deltaLocal hluT hluV
    | .deltaConst id ls ty body hty hu hlen hw =>
      intro Δ _
      rw [shiftClosedZero 1 Δ.length (instUnivClosed (levelAt ls) 0 body
            (hs.closedDef id body (unfoldOfSomeToDefOf hu))),
          shiftClosedZero 1 Δ.length (instUnivClosed (levelAt ls) 0 ty (hs.closedTy id ty hty))]
      exact .deltaConst id ls ty body hty hu hlen hw
    | .iota tag ci d c recLvls params motive minors fields hd hc hr hp hm hf hL hR =>
      intro Δ hctx
      have hL' := dWeakeningAux he hs (e := e) hL Δ hctx
      have hR' := dWeakeningAux he hs (e := e) hR Δ hctx
      have hwf := he tag d hd
      rw [shiftAppList, shiftListAppend, shiftListAppend, shiftListAppend, shiftListAppend,
          shiftInstRetIndices hwf hc _ params fields hp hf,
          shiftAppList, shiftListAppend, shiftInstRetIndices hwf hc _ params fields hp hf] at hL'
      change DHasType env sig w (shiftCtx 1 Δ ++ e :: Γ)
        (appList (.recTm tag recLvls)
          (shiftList 1 Δ.length params ++ [shift 1 Δ.length motive] ++ shiftList 1 Δ.length minors ++
            instRetIndices (recIndLvls d recLvls) c (shiftList 1 Δ.length params) (shiftList 1 Δ.length fields) ++
            [shift 1 Δ.length (appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields))]))
        (appList (shift 1 Δ.length motive)
          (instRetIndices (recIndLvls d recLvls) c (shiftList 1 Δ.length params) (shiftList 1 Δ.length fields) ++
            [shift 1 Δ.length (appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields))])) at hL'
      rw [shiftAppList, shiftListAppend] at hL'
      rw [shiftIotaRhs hwf hc recLvls params motive minors fields hp hf,
          shiftAppList, shiftListAppend, shiftInstRetIndices hwf hc _ params fields hp hf] at hR'
      change DHasType env sig w (shiftCtx 1 Δ ++ e :: Γ)
        (iotaRhs tag ci d c recLvls (shiftList 1 Δ.length params) (shift 1 Δ.length motive)
          (shiftList 1 Δ.length minors) (shiftList 1 Δ.length fields))
        (appList (shift 1 Δ.length motive)
          (instRetIndices (recIndLvls d recLvls) c (shiftList 1 Δ.length params) (shiftList 1 Δ.length fields) ++
            [shift 1 Δ.length (appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields))])) at hR'
      rw [shiftAppList, shiftListAppend] at hR'
      rw [shiftAppList, shiftListAppend, shiftListAppend, shiftListAppend, shiftListAppend,
          shiftInstRetIndices hwf hc _ params fields hp hf,
          shiftIotaRhs hwf hc recLvls params motive minors fields hp hf,
          shiftAppList, shiftListAppend, shiftInstRetIndices hwf hc _ params fields hp hf]
      change DEqTm env sig w (shiftCtx 1 Δ ++ e :: Γ)
        (appList (.recTm tag recLvls)
          (shiftList 1 Δ.length params ++ [shift 1 Δ.length motive] ++ shiftList 1 Δ.length minors ++
            instRetIndices (recIndLvls d recLvls) c (shiftList 1 Δ.length params) (shiftList 1 Δ.length fields) ++
            [shift 1 Δ.length (appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields))]))
        (iotaRhs tag ci d c recLvls (shiftList 1 Δ.length params) (shift 1 Δ.length motive)
          (shiftList 1 Δ.length minors) (shiftList 1 Δ.length fields))
        (appList (shift 1 Δ.length motive)
          (instRetIndices (recIndLvls d recLvls) c (shiftList 1 Δ.length params) (shiftList 1 Δ.length fields) ++
            [shift 1 Δ.length (appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields))]))
      rw [shiftAppList, shiftListAppend]
      exact .iota tag ci d c recLvls (shiftList 1 Δ.length params) (shift 1 Δ.length motive)
        (shiftList 1 Δ.length minors) (shiftList 1 Δ.length fields) hd hc hr
        ((shiftListLen 1 Δ.length params).trans hp)
        ((shiftListLen 1 Δ.length minors).trans hm)
        ((shiftListLen 1 Δ.length fields).trans hf)
        hL' hR'
    | .eta hA hf =>
      intro Δ hctx
      change DEqTm env sig w (shiftCtx 1 Δ ++ e :: Γ)
        (.lam (shift 1 Δ.length _) (.app (shift 1 (Δ.length + 1) (shift 1 0 _)) (shift 1 (Δ.length + 1) (.var 0))))
        (shift 1 Δ.length _) (.pi (shift 1 Δ.length _) (shift 1 (Δ.length + 1) _))
      rw [shiftShift 1 1 0 Δ.length (Nat.zero_le _) _]
      exact .eta (dWeakeningAux he hs hA Δ hctx) (dWeakeningAux he hs hf Δ hctx)
    | .sortLvl hl => intro _ _; exact .sortLvl hl
    | .constLvl id ty hty hlen hl hw =>
      intro Δ _
      rw [shiftClosedZero 1 Δ.length (instUnivClosed (levelAt _) 0 ty (hs.closedTy id ty hty))]
      exact .constLvl id ty hty hlen hl hw
    | .indLvl tag d hd hlen hl =>
      intro Δ _
      rw [shiftClosedZero 1 Δ.length (indArityClosed (he tag d hd) _)]
      exact .indLvl tag d hd hlen hl
    | .ctorLvl tag ci d c hd hc hlen hl =>
      intro Δ _
      rw [shiftClosedZero 1 Δ.length (ctorTypeClosed (he tag d hd) hc _)]
      exact .ctorLvl tag ci d c hd hc hlen hl
    | .recLvl tag d hd hlen hl =>
      intro Δ _
      rw [shiftClosedZero 1 Δ.length (recTypeClosed (he tag d hd) _)]
      exact .recLvl tag d hd hlen hl
    | .piCong hA hB =>
      intro Δ hctx
      exact .piCong (dWeakeningEqAux he hs hA Δ hctx)
        (dWeakeningEqAux he hs hB (.bind _ :: Δ) (congrArg (List.cons _) hctx))
    | .lamCong hA hEqA hb =>
      intro Δ hctx
      exact .lamCong (dWeakeningAux he hs hA Δ hctx) (dWeakeningEqAux he hs hEqA Δ hctx)
        (dWeakeningEqAux he hs hb (.bind _ :: Δ) (congrArg (List.cons _) hctx))
    | .appCong hf ha =>
      intro Δ hctx
      change DEqTm env sig w _ (.app _ _) (.app _ _) (shift 1 Δ.length (substTop _ _))
      unfold substTop
      rw [shiftSubstGe 1 Δ.length 0 (Nat.zero_le _) _ _]
      exact .appCong (dWeakeningEqAux he hs hf Δ hctx) (dWeakeningEqAux he hs ha Δ hctx)
    | .letCong hty hEqTy hv hb =>
      intro Δ hctx
      change DEqTm env sig w _ (.letBind _ _ _) (.letBind _ _ _) (shift 1 Δ.length (substTop _ _))
      unfold substTop
      rw [shiftSubstGe 1 Δ.length 0 (Nat.zero_le _) _ _]
      exact .letCong (dWeakeningAux he hs hty Δ hctx) (dWeakeningEqAux he hs hEqTy Δ hctx)
        (dWeakeningEqAux he hs hv Δ hctx)
        (dWeakeningEqAux he hs hb (.defn _ _ :: Δ) (congrArg (List.cons _) hctx))
    | .fixCong hyun hty hEqTy hb =>
      intro Δ hctx
      have hb' := dWeakeningEqAux he hs (e := e) hb (.bind _ :: Δ) (congrArg (List.cons _) hctx)
      change DEqTm env sig w (.bind (shift 1 Δ.length _) :: (shiftCtx 1 Δ ++ e :: Γ))
        (shift 1 (Δ.length + 1) _) (shift 1 (Δ.length + 1) _) (shift 1 (Δ.length + 1) (shift 1 0 _)) at hb'
      rw [shiftShift 1 1 0 Δ.length (Nat.zero_le _) _] at hb'
      exact .fixCong hyun (dWeakeningAux he hs (e := e) hty Δ hctx) (dWeakeningEqAux he hs (e := e) hEqTy Δ hctx) hb'
end

/-- Single-entry head weakening for `DHasType`. -/
theorem dWeakeningHead {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (hs : DescSigWf env sig)
    {Γ : List DCtxEntry} {e : DCtxEntry} {t T : DTm}
    (h : DHasType env sig w Γ t T) :
    DHasType env sig w (e :: Γ) (shift 1 0 t) (shift 1 0 T) :=
  dWeakeningAux he hs (e := e) h [] rfl

/-- Single-entry head weakening for `DEqTm`. -/
theorem dWeakeningHeadEq {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (hs : DescSigWf env sig)
    {Γ : List DCtxEntry} {e : DCtxEntry} {t u T : DTm}
    (h : DEqTm env sig w Γ t u T) :
    DEqTm env sig w (e :: Γ) (shift 1 0 t) (shift 1 0 u) (shift 1 0 T) :=
  dWeakeningEqAux he hs (e := e) h [] rfl

/-- Arbitrary prefix weakening `Γ ⊢ t : T → Δ ++ Γ ⊢ shift Δ.length 0 t : shift Δ.length 0 T`. -/
theorem dWeakening {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (hs : DescSigWf env sig)
    {Γ : List DCtxEntry} {t T : DTm} (h : DHasType env sig w Γ t T) :
    ∀ (Δ : List DCtxEntry),
      DHasType env sig w (Δ ++ Γ) (shift Δ.length 0 t) (shift Δ.length 0 T)
  | [] => by
    change DHasType env sig w Γ (shift 0 0 t) (shift 0 0 T)
    rw [shiftZero, shiftZero]; exact h
  | e :: Δ => by
    have ih := dWeakening he hs h Δ
    have h1 := dWeakeningHead he hs (e := e) ih
    rw [shiftAdd Δ.length 1 0 t, shiftAdd Δ.length 1 0 T] at h1
    exact h1

/-- Arbitrary prefix weakening for `DEqTm`. -/
theorem dWeakeningEq {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (hs : DescSigWf env sig)
    {Γ : List DCtxEntry} {t u T : DTm} (h : DEqTm env sig w Γ t u T) :
    ∀ (Δ : List DCtxEntry),
      DEqTm env sig w (Δ ++ Γ) (shift Δ.length 0 t) (shift Δ.length 0 u) (shift Δ.length 0 T)
  | [] => by
    change DEqTm env sig w Γ (shift 0 0 t) (shift 0 0 u) (shift 0 0 T)
    rw [shiftZero, shiftZero, shiftZero]; exact h
  | e :: Δ => by
    have ih := dWeakeningEq he hs h Δ
    have h1 := dWeakeningHeadEq he hs (e := e) ih
    rw [shiftAdd Δ.length 1 0 t, shiftAdd Δ.length 1 0 u, shiftAdd Δ.length 1 0 T] at h1
    exact h1

/-- Weakening a closed typing derivation from `[]` into any context `Γ`. -/
theorem dWeakeningClosed {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (hs : DescSigWf env sig)
    {t T : DTm} (h : DHasType env sig w [] t T) (Γ : List DCtxEntry)
    (ht : isClosedAt 0 t = true) (hT : isClosedAt 0 T = true) :
    DHasType env sig w Γ t T := by
  have h1 := dWeakening he hs h Γ
  rw [listAppendNil, shiftClosedZero Γ.length 0 ht, shiftClosedZero Γ.length 0 hT] at h1
  exact h1

/-- Weakening a closed typed conversion derivation from `[]` into any context `Γ`. -/
theorem dWeakeningClosedEq {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (hs : DescSigWf env sig)
    {t u T : DTm} (h : DEqTm env sig w [] t u T) (Γ : List DCtxEntry)
    (ht : isClosedAt 0 t = true) (hu : isClosedAt 0 u = true) (hT : isClosedAt 0 T = true) :
    DEqTm env sig w Γ t u T := by
  have h1 := dWeakeningEq he hs h Γ
  rw [listAppendNil, shiftClosedZero Γ.length 0 ht, shiftClosedZero Γ.length 0 hu,
      shiftClosedZero Γ.length 0 hT] at h1
  exact h1

/-! ### 5.3 Substitution (`dSubstPreservesTyping`, `dSubstPreservesTypingDefn`) -/

/-- Entry-matching invariant unifying `.bind` and `.defn` substitution proofs. -/
inductive DEntrySubstMatch (env : DescIndEnv) (sig : DSig) (w : WallMask)
    (Γ : List DCtxEntry) : DCtxEntry → DTm → DTm → Prop where
  | bind {A s : DTm} :
      DHasType env sig w Γ s A →
      DEntrySubstMatch env sig w Γ (.bind A) s A
  | defn {A v : DTm} :
      DHasType env sig w Γ v A →
      DEntrySubstMatch env sig w Γ (.defn A v) v A

private theorem dEntrySubstMatchTy {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {e : DCtxEntry} {s A : DTm}
    (hm : DEntrySubstMatch env sig w Γ e s A) :
    match e with | .bind A' => A' = A | .defn A' _ => A' = A := by
  cases hm <;> rfl

private theorem dEntrySubstMatchHasType {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {e : DCtxEntry} {s A : DTm}
    (hm : DEntrySubstMatch env sig w Γ e s A) : DHasType env sig w Γ s A := by
  cases hm with
  | bind hs => exact hs
  | defn hv => exact hv

mutual
  /-- General middle-context substitution preservation for `DHasType` (`.bind` and `.defn`). -/
  theorem dSubstPreservesTypingAux {env : DescIndEnv} {sig : DSig} {w : WallMask}
      (he : DescEnvWf env) (hs : DescSigWf env sig)
      {Γ : List DCtxEntry} {e : DCtxEntry} {s A : DTm}
      (hm : DEntrySubstMatch env sig w Γ e s A)
      {Γ' : List DCtxEntry} {t T : DTm} (h : DHasType env sig w Γ' t T) :
      ∀ (Δ : List DCtxEntry), Γ' = Δ ++ e :: Γ →
        DHasType env sig w (substCtx s Δ ++ Γ)
          (substAt Δ.length (shift Δ.length 0 s) t)
          (substAt Δ.length (shift Δ.length 0 s) T) := by
    match h with
    | @DHasType.var _ _ _ _ k T hk =>
      intro Δ hctx
      rw [hctx] at hk
      change DHasType env sig w (substCtx s Δ ++ Γ)
        (match natCmp k Δ.length with
         | .lt => .var k | .eq => shift Δ.length 0 s | .gt => .var (k - 1))
        (substAt Δ.length (shift Δ.length 0 s) T)
      cases hc : natCmp k Δ.length with
      | lt => exact .var (lookupTySubstLt Γ e s Δ k T (natCmpLtSpec hc) hk)
      | eq =>
        have hkEq := natCmpEqSpec hc; subst hkEq
        cases hm with
        | bind hs0 =>
          have hTEq := lookupTySubstEq Γ (.bind A) A rfl Δ T hk
          rw [hTEq, ← shiftAddOne Δ.length A, substShift Δ.length _ (shift Δ.length 0 A)]
          have hw := dWeakening he hs hs0 (substCtx s Δ)
          rw [substCtxLen] at hw; exact hw
        | defn hv0 =>
          have hTEq := lookupTySubstEq Γ (.defn A s) A rfl Δ T hk
          rw [hTEq, ← shiftAddOne Δ.length A, substShift Δ.length _ (shift Δ.length 0 A)]
          have hw := dWeakening he hs hv0 (substCtx s Δ)
          rw [substCtxLen] at hw; exact hw
      | gt => exact .var (lookupTySubstGt Γ e s Δ k T (natCmpGtSpec hc) hk)
    | .sort l => intro _ _; exact .sort l
    | .const id ls ty hty hlen hw =>
      intro Δ _
      rw [substClosedZero _ Δ.length (instUnivClosed (levelAt ls) 0 ty (hs.closedTy id ty hty))]
      exact .const id ls ty hty hlen hw
    | .ind tag lvls d hd hlen =>
      intro Δ _
      rw [substClosedZero _ Δ.length (indArityClosed (he tag d hd) lvls)]
      exact .ind tag lvls d hd hlen
    | .pi hA hB =>
      intro Δ hctx
      have hB' := dSubstPreservesTypingAux he hs hm hB (.bind _ :: Δ) (congrArg (List.cons _) hctx)
      change DHasType env sig w (.bind (substAt Δ.length (shift Δ.length 0 s) _) :: (substCtx s Δ ++ Γ))
        (substAt (Δ.length + 1) (shift (Δ.length + 1) 0 s) _) (.sort _) at hB'
      rw [← shiftAdd Δ.length 1 0 s] at hB'
      exact .pi (dSubstPreservesTypingAux he hs hm hA Δ hctx) hB'
    | .lam hA hb =>
      intro Δ hctx
      have hb' := dSubstPreservesTypingAux he hs hm hb (.bind _ :: Δ) (congrArg (List.cons _) hctx)
      change DHasType env sig w (.bind (substAt Δ.length (shift Δ.length 0 s) _) :: (substCtx s Δ ++ Γ))
        (substAt (Δ.length + 1) (shift (Δ.length + 1) 0 s) _)
        (substAt (Δ.length + 1) (shift (Δ.length + 1) 0 s) _) at hb'
      rw [← shiftAdd Δ.length 1 0 s] at hb'
      exact .lam (dSubstPreservesTypingAux he hs hm hA Δ hctx) hb'
    | .app hf ha =>
      intro Δ hctx
      change DHasType env sig w (substCtx s Δ ++ Γ)
        (.app _ _) (substAt Δ.length (shift Δ.length 0 s) (substTop _ _))
      rw [substTopComp Δ.length (shift Δ.length 0 s)]
      exact .app (dSubstPreservesTypingAux he hs hm hf Δ hctx)
        (dSubstPreservesTypingAux he hs hm ha Δ hctx)
    | .letBind hty hv hb =>
      intro Δ hctx
      have hb' := dSubstPreservesTypingAux he hs hm hb (.defn _ _ :: Δ) (congrArg (List.cons _) hctx)
      change DHasType env sig w (.defn _ _ :: (substCtx s Δ ++ Γ))
        (substAt (Δ.length + 1) (shift (Δ.length + 1) 0 s) _)
        (substAt (Δ.length + 1) (shift (Δ.length + 1) 0 s) _) at hb'
      rw [← shiftAdd Δ.length 1 0 s] at hb'
      change DHasType env sig w (substCtx s Δ ++ Γ) (.letBind _ _ _)
        (substAt Δ.length (shift Δ.length 0 s) (substTop _ _))
      rw [substTopComp Δ.length (shift Δ.length 0 s)]
      exact .letBind (dSubstPreservesTypingAux he hs hm hty Δ hctx)
        (dSubstPreservesTypingAux he hs hm hv Δ hctx) hb'
    | .fix hyun hty hb =>
      intro Δ hctx
      have hb' := dSubstPreservesTypingAux he hs hm hb (.bind _ :: Δ) (congrArg (List.cons _) hctx)
      change DHasType env sig w (.bind _ :: (substCtx s Δ ++ Γ))
        (substAt (Δ.length + 1) (shift (Δ.length + 1) 0 s) _)
        (substAt (Δ.length + 1) (shift (Δ.length + 1) 0 s) (shift 1 0 _)) at hb'
      rw [← shiftAdd Δ.length 1 0 s,
          ← shiftSubstLe 1 0 Δ.length (Nat.zero_le _) (shift Δ.length 0 s) _] at hb'
      exact .fix hyun (dSubstPreservesTypingAux he hs hm hty Δ hctx) hb'
    | .ctor tag ci lvls d c hd hc hlen =>
      intro Δ _
      rw [substClosedZero _ Δ.length (ctorTypeClosed (he tag d hd) hc lvls)]
      exact .ctor tag ci lvls d c hd hc hlen
    | .recTm tag recLvls d hd hlen =>
      intro Δ _
      rw [substClosedZero _ Δ.length (recTypeClosed (he tag d hd) recLvls)]
      exact .recTm tag recLvls d hd hlen
    | .conv ht hB hEq =>
      intro Δ hctx
      exact .conv (dSubstPreservesTypingAux he hs hm ht Δ hctx)
        (dSubstPreservesTypingAux he hs hm hB Δ hctx)
        (dSubstPreservesTypingEqAux he hs hm hEq Δ hctx)

  /-- General middle-context substitution preservation for `DEqTm` (`.bind` and `.defn`). -/
  theorem dSubstPreservesTypingEqAux {env : DescIndEnv} {sig : DSig} {w : WallMask}
      (he : DescEnvWf env) (hs : DescSigWf env sig)
      {Γ : List DCtxEntry} {e : DCtxEntry} {s A : DTm}
      (hm : DEntrySubstMatch env sig w Γ e s A)
      {Γ' : List DCtxEntry} {t u T : DTm} (h : DEqTm env sig w Γ' t u T) :
      ∀ (Δ : List DCtxEntry), Γ' = Δ ++ e :: Γ →
        DEqTm env sig w (substCtx s Δ ++ Γ)
          (substAt Δ.length (shift Δ.length 0 s) t)
          (substAt Δ.length (shift Δ.length 0 s) u)
          (substAt Δ.length (shift Δ.length 0 s) T) := by
    match h with
    | .refl ht => intro Δ hctx; exact .refl (dSubstPreservesTypingAux he hs hm ht Δ hctx)
    | .symm h1 => intro Δ hctx; exact .symm (dSubstPreservesTypingEqAux he hs hm h1 Δ hctx)
    | .trans h1 h2 =>
      intro Δ hctx
      exact .trans (dSubstPreservesTypingEqAux he hs hm h1 Δ hctx)
        (dSubstPreservesTypingEqAux he hs hm h2 Δ hctx)
    | .conv h1 hB hEq =>
      intro Δ hctx
      exact .conv (dSubstPreservesTypingEqAux he hs hm h1 Δ hctx)
        (dSubstPreservesTypingAux he hs hm hB Δ hctx)
        (dSubstPreservesTypingEqAux he hs hm hEq Δ hctx)
    | .beta hA hb ha =>
      intro Δ hctx
      have hb' := dSubstPreservesTypingAux he hs hm hb (.bind _ :: Δ) (congrArg (List.cons _) hctx)
      change DHasType env sig w (.bind _ :: (substCtx s Δ ++ Γ))
        (substAt (Δ.length + 1) (shift (Δ.length + 1) 0 s) _)
        (substAt (Δ.length + 1) (shift (Δ.length + 1) 0 s) _) at hb'
      rw [← shiftAdd Δ.length 1 0 s] at hb'
      change DEqTm env sig w (substCtx s Δ ++ Γ) (.app (.lam _ _) _)
        (substAt Δ.length (shift Δ.length 0 s) (substTop _ _))
        (substAt Δ.length (shift Δ.length 0 s) (substTop _ _))
      rw [substTopComp Δ.length (shift Δ.length 0 s), substTopComp Δ.length (shift Δ.length 0 s)]
      exact .beta (dSubstPreservesTypingAux he hs hm hA Δ hctx) hb'
        (dSubstPreservesTypingAux he hs hm ha Δ hctx)
    | .zeta hty hv hb =>
      intro Δ hctx
      have hb' := dSubstPreservesTypingAux he hs hm hb (.defn _ _ :: Δ) (congrArg (List.cons _) hctx)
      change DHasType env sig w (.defn _ _ :: (substCtx s Δ ++ Γ))
        (substAt (Δ.length + 1) (shift (Δ.length + 1) 0 s) _)
        (substAt (Δ.length + 1) (shift (Δ.length + 1) 0 s) _) at hb'
      rw [← shiftAdd Δ.length 1 0 s] at hb'
      change DEqTm env sig w (substCtx s Δ ++ Γ) (.letBind _ _ _)
        (substAt Δ.length (shift Δ.length 0 s) (substTop _ _))
        (substAt Δ.length (shift Δ.length 0 s) (substTop _ _))
      rw [substTopComp Δ.length (shift Δ.length 0 s), substTopComp Δ.length (shift Δ.length 0 s)]
      exact .zeta (dSubstPreservesTypingAux he hs hm hty Δ hctx)
        (dSubstPreservesTypingAux he hs hm hv Δ hctx) hb'
    | @DEqTm.deltaLocal _ _ _ _ k T v hty hval =>
      intro Δ hctx
      rw [hctx] at hty hval
      change DEqTm env sig w (substCtx s Δ ++ Γ)
        (match natCmp k Δ.length with
         | .lt => .var k | .eq => shift Δ.length 0 s | .gt => .var (k - 1))
        (substAt Δ.length (shift Δ.length 0 s) v)
        (substAt Δ.length (shift Δ.length 0 s) T)
      cases hc : natCmp k Δ.length with
      | lt =>
        exact .deltaLocal (lookupTySubstLt Γ e s Δ k T (natCmpLtSpec hc) hty)
          (lookupValSubstLt Γ e s Δ k v (natCmpLtSpec hc) hval)
      | eq =>
        have hkEq := natCmpEqSpec hc; subst hkEq
        cases hm with
        | bind _ =>
          rw [lookupValSubstEqBind Γ A Δ] at hval; cases hval
        | defn hv0 =>
          have hTEq := lookupTySubstEq Γ (.defn A s) A rfl Δ T hty
          have hvEq := lookupValSubstEqDefn Γ A s Δ v hval
          rw [hTEq, hvEq, ← shiftAddOne Δ.length A, ← shiftAddOne Δ.length s,
              substShift Δ.length _ (shift Δ.length 0 A),
              substShift Δ.length _ (shift Δ.length 0 s)]
          have hw := dWeakening he hs hv0 (substCtx s Δ)
          rw [substCtxLen] at hw
          exact .refl hw
      | gt =>
        exact .deltaLocal (lookupTySubstGt Γ e s Δ k T (natCmpGtSpec hc) hty)
          (lookupValSubstGt Γ e s Δ k v (natCmpGtSpec hc) hval)
    | .deltaConst id ls ty body hty hu hlen hw =>
      intro Δ _
      rw [substClosedZero _ Δ.length (instUnivClosed (levelAt ls) 0 body
            (hs.closedDef id body (unfoldOfSomeToDefOf hu))),
          substClosedZero _ Δ.length (instUnivClosed (levelAt ls) 0 ty (hs.closedTy id ty hty))]
      exact .deltaConst id ls ty body hty hu hlen hw
    | .iota tag ci d c recLvls params motive minors fields hd hc hr hp hmLen hf hL hR =>
      intro Δ hctx
      have hL' := dSubstPreservesTypingAux he hs hm hL Δ hctx
      have hR' := dSubstPreservesTypingAux he hs hm hR Δ hctx
      have hwf := he tag d hd
      let sh := shift Δ.length 0 s
      rw [substAppList, substAtListAppend, substAtListAppend, substAtListAppend, substAtListAppend,
          substInstRetIndices hwf hc _ params fields hp hf,
          substAppList, substAtListAppend, substInstRetIndices hwf hc _ params fields hp hf] at hL'
      change DHasType env sig w (substCtx s Δ ++ Γ)
        (appList (.recTm tag recLvls)
          (substAtList Δ.length sh params ++ [substAt Δ.length sh motive] ++ substAtList Δ.length sh minors ++
            instRetIndices (recIndLvls d recLvls) c (substAtList Δ.length sh params) (substAtList Δ.length sh fields) ++
            [substAt Δ.length sh (appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields))]))
        (appList (substAt Δ.length sh motive)
          (instRetIndices (recIndLvls d recLvls) c (substAtList Δ.length sh params) (substAtList Δ.length sh fields) ++
            [substAt Δ.length sh (appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields))])) at hL'
      rw [substAppList, substAtListAppend] at hL'
      rw [substIotaRhs hwf hc recLvls params motive minors fields hp hf,
          substAppList, substAtListAppend, substInstRetIndices hwf hc _ params fields hp hf] at hR'
      change DHasType env sig w (substCtx s Δ ++ Γ)
        (iotaRhs tag ci d c recLvls (substAtList Δ.length sh params) (substAt Δ.length sh motive)
          (substAtList Δ.length sh minors) (substAtList Δ.length sh fields))
        (appList (substAt Δ.length sh motive)
          (instRetIndices (recIndLvls d recLvls) c (substAtList Δ.length sh params) (substAtList Δ.length sh fields) ++
            [substAt Δ.length sh (appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields))])) at hR'
      rw [substAppList, substAtListAppend] at hR'
      rw [substAppList, substAtListAppend, substAtListAppend, substAtListAppend, substAtListAppend,
          substInstRetIndices hwf hc _ params fields hp hf,
          substIotaRhs hwf hc recLvls params motive minors fields hp hf,
          substAppList, substAtListAppend, substInstRetIndices hwf hc _ params fields hp hf]
      change DEqTm env sig w (substCtx s Δ ++ Γ)
        (appList (.recTm tag recLvls)
          (substAtList Δ.length sh params ++ [substAt Δ.length sh motive] ++ substAtList Δ.length sh minors ++
            instRetIndices (recIndLvls d recLvls) c (substAtList Δ.length sh params) (substAtList Δ.length sh fields) ++
            [substAt Δ.length sh (appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields))]))
        (iotaRhs tag ci d c recLvls (substAtList Δ.length sh params) (substAt Δ.length sh motive)
          (substAtList Δ.length sh minors) (substAtList Δ.length sh fields))
        (appList (substAt Δ.length sh motive)
          (instRetIndices (recIndLvls d recLvls) c (substAtList Δ.length sh params) (substAtList Δ.length sh fields) ++
            [substAt Δ.length sh (appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields))]))
      rw [substAppList, substAtListAppend]
      exact .iota tag ci d c recLvls (substAtList Δ.length sh params) (substAt Δ.length sh motive)
        (substAtList Δ.length sh minors) (substAtList Δ.length sh fields) hd hc hr
        ((substAtListLen Δ.length sh params).trans hp)
        ((substAtListLen Δ.length sh minors).trans hmLen)
        ((substAtListLen Δ.length sh fields).trans hf)
        hL' hR'
    | .eta hA hf =>
      intro Δ hctx
      change DEqTm env sig w (substCtx s Δ ++ Γ)
        (.lam _ (.app (substAt (Δ.length + 1) (shift 1 0 (shift Δ.length 0 s)) (shift 1 0 _))
          (substAt (Δ.length + 1) (shift 1 0 (shift Δ.length 0 s)) (.var 0))))
        _ (.pi _ _)
      rw [← shiftSubstLe 1 0 Δ.length (Nat.zero_le _) (shift Δ.length 0 s) _]
      exact .eta (dSubstPreservesTypingAux he hs hm hA Δ hctx)
        (dSubstPreservesTypingAux he hs hm hf Δ hctx)
    | .sortLvl hl => intro _ _; exact .sortLvl hl
    | .constLvl id ty hty hlen hl hw =>
      intro Δ _
      rw [substClosedZero _ Δ.length (instUnivClosed (levelAt _) 0 ty (hs.closedTy id ty hty))]
      exact .constLvl id ty hty hlen hl hw
    | .indLvl tag d hd hlen hl =>
      intro Δ _
      rw [substClosedZero _ Δ.length (indArityClosed (he tag d hd) _)]
      exact .indLvl tag d hd hlen hl
    | .ctorLvl tag ci d c hd hc hlen hl =>
      intro Δ _
      rw [substClosedZero _ Δ.length (ctorTypeClosed (he tag d hd) hc _)]
      exact .ctorLvl tag ci d c hd hc hlen hl
    | .recLvl tag d hd hlen hl =>
      intro Δ _
      rw [substClosedZero _ Δ.length (recTypeClosed (he tag d hd) _)]
      exact .recLvl tag d hd hlen hl
    | .piCong hA hB =>
      intro Δ hctx
      have hB' := dSubstPreservesTypingEqAux he hs hm hB (.bind _ :: Δ) (congrArg (List.cons _) hctx)
      change DEqTm env sig w (.bind _ :: (substCtx s Δ ++ Γ))
        (substAt (Δ.length + 1) (shift (Δ.length + 1) 0 s) _)
        (substAt (Δ.length + 1) (shift (Δ.length + 1) 0 s) _) (.sort _) at hB'
      rw [← shiftAdd Δ.length 1 0 s] at hB'
      exact .piCong (dSubstPreservesTypingEqAux he hs hm hA Δ hctx) hB'
    | .lamCong hA hEqA hb =>
      intro Δ hctx
      have hb' := dSubstPreservesTypingEqAux he hs hm hb (.bind _ :: Δ) (congrArg (List.cons _) hctx)
      change DEqTm env sig w (.bind _ :: (substCtx s Δ ++ Γ))
        (substAt (Δ.length + 1) (shift (Δ.length + 1) 0 s) _)
        (substAt (Δ.length + 1) (shift (Δ.length + 1) 0 s) _)
        (substAt (Δ.length + 1) (shift (Δ.length + 1) 0 s) _) at hb'
      rw [← shiftAdd Δ.length 1 0 s] at hb'
      exact .lamCong (dSubstPreservesTypingAux he hs hm hA Δ hctx)
        (dSubstPreservesTypingEqAux he hs hm hEqA Δ hctx) hb'
    | .appCong hf ha =>
      intro Δ hctx
      change DEqTm env sig w (substCtx s Δ ++ Γ) (.app _ _) (.app _ _)
        (substAt Δ.length (shift Δ.length 0 s) (substTop _ _))
      rw [substTopComp Δ.length (shift Δ.length 0 s)]
      exact .appCong (dSubstPreservesTypingEqAux he hs hm hf Δ hctx)
        (dSubstPreservesTypingEqAux he hs hm ha Δ hctx)
    | .letCong hty hEqTy hv hb =>
      intro Δ hctx
      have hb' := dSubstPreservesTypingEqAux he hs hm hb (.defn _ _ :: Δ) (congrArg (List.cons _) hctx)
      change DEqTm env sig w (.defn _ _ :: (substCtx s Δ ++ Γ))
        (substAt (Δ.length + 1) (shift (Δ.length + 1) 0 s) _)
        (substAt (Δ.length + 1) (shift (Δ.length + 1) 0 s) _)
        (substAt (Δ.length + 1) (shift (Δ.length + 1) 0 s) _) at hb'
      rw [← shiftAdd Δ.length 1 0 s] at hb'
      change DEqTm env sig w (substCtx s Δ ++ Γ) (.letBind _ _ _) (.letBind _ _ _)
        (substAt Δ.length (shift Δ.length 0 s) (substTop _ _))
      rw [substTopComp Δ.length (shift Δ.length 0 s)]
      exact .letCong (dSubstPreservesTypingAux he hs hm hty Δ hctx)
        (dSubstPreservesTypingEqAux he hs hm hEqTy Δ hctx)
        (dSubstPreservesTypingEqAux he hs hm hv Δ hctx) hb'
    | .fixCong hyun hty hEqTy hb =>
      intro Δ hctx
      have hb' := dSubstPreservesTypingEqAux he hs hm hb (.bind _ :: Δ) (congrArg (List.cons _) hctx)
      change DEqTm env sig w (.bind _ :: (substCtx s Δ ++ Γ))
        (substAt (Δ.length + 1) (shift (Δ.length + 1) 0 s) _)
        (substAt (Δ.length + 1) (shift (Δ.length + 1) 0 s) _)
        (substAt (Δ.length + 1) (shift (Δ.length + 1) 0 s) (shift 1 0 _)) at hb'
      rw [← shiftAdd Δ.length 1 0 s,
          ← shiftSubstLe 1 0 Δ.length (Nat.zero_le _) (shift Δ.length 0 s) _] at hb'
      exact .fixCong hyun (dSubstPreservesTypingAux he hs hm hty Δ hctx)
        (dSubstPreservesTypingEqAux he hs hm hEqTy Δ hctx) hb'
end

/-- Substitution preserves typing for `.bind` context entries (arbitrary inner context `Δ`). -/
theorem dSubstPreservesTyping {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (hs : DescSigWf env sig)
    {Γ Δ : List DCtxEntry} {A s t T : DTm}
    (ht : DHasType env sig w (Δ ++ .bind A :: Γ) t T)
    (harg : DHasType env sig w Γ s A) :
    DHasType env sig w (substCtx s Δ ++ Γ)
      (substAt Δ.length (shift Δ.length 0 s) t)
      (substAt Δ.length (shift Δ.length 0 s) T) :=
  dSubstPreservesTypingAux he hs (.bind harg) ht Δ rfl

/-- Substitution preserves typing for `.defn` (`let`-bound) context entries. -/
theorem dSubstPreservesTypingDefn {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (hs : DescSigWf env sig)
    {Γ Δ : List DCtxEntry} {A v t T : DTm}
    (ht : DHasType env sig w (Δ ++ .defn A v :: Γ) t T)
    (hv : DHasType env sig w Γ v A) :
    DHasType env sig w (substCtx v Δ ++ Γ)
      (substAt Δ.length (shift Δ.length 0 v) t)
      (substAt Δ.length (shift Δ.length 0 v) T) :=
  dSubstPreservesTypingAux he hs (.defn hv) ht Δ rfl

/-- Top-level `.bind` substitution preservation. -/
theorem dSubstTopPreservesTyping {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (hs : DescSigWf env sig)
    {Γ : List DCtxEntry} {A s t T : DTm}
    (ht : DHasType env sig w (.bind A :: Γ) t T)
    (harg : DHasType env sig w Γ s A) :
    DHasType env sig w Γ (substTop s t) (substTop s T) := by
  have h := dSubstPreservesTyping he hs (Δ := []) ht harg
  change DHasType env sig w Γ (substAt 0 (shift 0 0 s) t) (substAt 0 (shift 0 0 s) T) at h
  rw [shiftZero] at h; exact h

/-- Top-level `.defn` substitution preservation. -/
theorem dSubstTopPreservesTypingDefn {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (hs : DescSigWf env sig)
    {Γ : List DCtxEntry} {A v t T : DTm}
    (ht : DHasType env sig w (.defn A v :: Γ) t T)
    (hv : DHasType env sig w Γ v A) :
    DHasType env sig w Γ (substTop v t) (substTop v T) := by
  have h := dSubstPreservesTypingDefn he hs (Δ := []) ht hv
  change DHasType env sig w Γ (substAt 0 (shift 0 0 v) t) (substAt 0 (shift 0 0 v) T) at h
  rw [shiftZero] at h; exact h

/-- Top-level `.bind` substitution preservation for `DEqTm`. -/
theorem dSubstTopPreservesEq {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (hs : DescSigWf env sig)
    {Γ : List DCtxEntry} {A s t u T : DTm}
    (ht : DEqTm env sig w (.bind A :: Γ) t u T)
    (harg : DHasType env sig w Γ s A) :
    DEqTm env sig w Γ (substTop s t) (substTop s u) (substTop s T) := by
  have h := dSubstPreservesTypingEqAux he hs (.bind harg) ht [] rfl
  change DEqTm env sig w Γ (substAt 0 (shift 0 0 s) t) (substAt 0 (shift 0 0 s) u) (substAt 0 (shift 0 0 s) T) at h
  rw [shiftZero] at h; exact h

/-- Top-level `.defn` substitution preservation for `DEqTm`. -/
theorem dSubstTopPreservesEqDefn {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (hs : DescSigWf env sig)
    {Γ : List DCtxEntry} {A v t u T : DTm}
    (ht : DEqTm env sig w (.defn A v :: Γ) t u T)
    (hv : DHasType env sig w Γ v A) :
    DEqTm env sig w Γ (substTop v t) (substTop v u) (substTop v T) := by
  have h := dSubstPreservesTypingEqAux he hs (.defn hv) ht [] rfl
  change DEqTm env sig w Γ (substAt 0 (shift 0 0 v) t) (substAt 0 (shift 0 0 v) u) (substAt 0 (shift 0 0 v) T) at h
  rw [shiftZero] at h; exact h

/-! ### 5.4 Universe Parameter Instantiation (`dInstUnivPreservesTyping`) -/

private theorem recLevelArityMapLen (sub : Nat → XingLevel) (ls : List XingLevel) {n : Nat}
    (h : ls.length = n) : (ls.map (instLevel sub)).length = n :=
  (listMapLen (instLevel sub) ls).trans h

mutual
  /-- Simultaneous universe instantiation preserves declarative typing `DHasType`. -/
  theorem dInstUnivPreservesTyping {env : DescIndEnv} {sig : DSig} {w : WallMask}
      (sub : Nat → XingLevel) {Γ : List DCtxEntry} {t T : DTm}
      (h : DHasType env sig w Γ t T) :
      DHasType env sig w (instUnivCtx sub Γ) (instUnivTm sub t) (instUnivTm sub T) := by
    match h with
    | .var hk => exact .var (lookupTyInstUniv sub Γ _ _ hk)
    | .sort l => exact .sort (instLevel sub l)
    | .const id ls ty hty hlen hw =>
      rw [instUnivTmLevelAt' sub ls ty]
      exact .const id (ls.map (instLevel sub)) ty hty (recLevelArityMapLen sub ls hlen) hw
    | .ind tag lvls d hd hlen =>
      rw [instUnivIndArity sub d lvls]
      exact .ind tag (lvls.map (instLevel sub)) d hd (recLevelArityMapLen sub lvls hlen)
    | .pi hA hB =>
      exact .pi (dInstUnivPreservesTyping sub hA) (dInstUnivPreservesTyping sub hB)
    | .lam hA hb =>
      exact .lam (dInstUnivPreservesTyping sub hA) (dInstUnivPreservesTyping sub hb)
    | .app hf ha =>
      change DHasType env sig w (instUnivCtx sub Γ) (.app _ _) (instUnivTm sub (substTop _ _))
      unfold substTop; rw [instUnivSubst]
      exact .app (dInstUnivPreservesTyping sub hf) (dInstUnivPreservesTyping sub ha)
    | .letBind hty hv hb =>
      change DHasType env sig w (instUnivCtx sub Γ) (.letBind _ _ _) (instUnivTm sub (substTop _ _))
      unfold substTop; rw [instUnivSubst]
      exact .letBind (dInstUnivPreservesTyping sub hty) (dInstUnivPreservesTyping sub hv)
        (dInstUnivPreservesTyping sub hb)
    | .fix hyun hty hb =>
      have hb' := dInstUnivPreservesTyping sub hb
      change DHasType env sig w (.bind _ :: instUnivCtx sub Γ) _ (instUnivTm sub (shift 1 0 _)) at hb'
      rw [instUnivShift] at hb'
      exact .fix hyun (dInstUnivPreservesTyping sub hty) hb'
    | .ctor tag ci lvls d c hd hc hlen =>
      rw [instUnivCtorType sub tag d c lvls]
      exact .ctor tag ci (lvls.map (instLevel sub)) d c hd hc (recLevelArityMapLen sub lvls hlen)
    | .recTm tag recLvls d hd hlen =>
      rw [instUnivRecType sub tag d recLvls]
      exact .recTm tag (recLvls.map (instLevel sub)) d hd (recLevelArityMapLen sub recLvls hlen)
    | .conv ht hB hEq =>
      exact .conv (dInstUnivPreservesTyping sub ht) (dInstUnivPreservesTyping sub hB)
        (dInstUnivPreservesEq sub hEq)

  /-- Simultaneous universe instantiation preserves typed conversion `DEqTm`. -/
  theorem dInstUnivPreservesEq {env : DescIndEnv} {sig : DSig} {w : WallMask}
      (sub : Nat → XingLevel) {Γ : List DCtxEntry} {t u T : DTm}
      (h : DEqTm env sig w Γ t u T) :
      DEqTm env sig w (instUnivCtx sub Γ)
        (instUnivTm sub t) (instUnivTm sub u) (instUnivTm sub T) := by
    match h with
    | .refl ht => exact .refl (dInstUnivPreservesTyping sub ht)
    | .symm h1 => exact .symm (dInstUnivPreservesEq sub h1)
    | .trans h1 h2 => exact .trans (dInstUnivPreservesEq sub h1) (dInstUnivPreservesEq sub h2)
    | .conv h1 hB hEq =>
      exact .conv (dInstUnivPreservesEq sub h1) (dInstUnivPreservesTyping sub hB)
        (dInstUnivPreservesEq sub hEq)
    | .beta hA hb ha =>
      change DEqTm env sig w _ (.app (.lam _ _) _) (instUnivTm sub (substTop _ _))
        (instUnivTm sub (substTop _ _))
      unfold substTop; rw [instUnivSubst, instUnivSubst]
      exact .beta (dInstUnivPreservesTyping sub hA) (dInstUnivPreservesTyping sub hb)
        (dInstUnivPreservesTyping sub ha)
    | .zeta hty hv hb =>
      change DEqTm env sig w _ (.letBind _ _ _) (instUnivTm sub (substTop _ _))
        (instUnivTm sub (substTop _ _))
      unfold substTop; rw [instUnivSubst, instUnivSubst]
      exact .zeta (dInstUnivPreservesTyping sub hty) (dInstUnivPreservesTyping sub hv)
        (dInstUnivPreservesTyping sub hb)
    | .deltaLocal hty hval =>
      exact .deltaLocal (lookupTyInstUniv sub Γ _ _ hty) (lookupValInstUniv sub Γ _ _ hval)
    | .deltaConst id ls ty body hty hu hlen hw =>
      rw [instUnivTmLevelAt' sub ls body, instUnivTmLevelAt' sub ls ty]
      exact .deltaConst id (ls.map (instLevel sub)) ty body hty hu
        (recLevelArityMapLen sub ls hlen) hw
    | .iota tag ci d c recLvls params motive minors fields hd hc hr hp hm hf hL hR =>
      have hL' := dInstUnivPreservesTyping sub hL
      have hR' := dInstUnivPreservesTyping sub hR
      rw [instUnivAppList, instUnivListAppend, instUnivListAppend, instUnivListAppend, instUnivListAppend,
          instUnivInstRetIndices, ← recIndLvlsMap sub d recLvls,
          instUnivAppList, instUnivListAppend, instUnivInstRetIndices, ← recIndLvlsMap sub d recLvls] at hL'
      change DHasType env sig w (instUnivCtx sub Γ)
        (appList (.recTm tag (recLvls.map (instLevel sub)))
          (instUnivList sub params ++ [instUnivTm sub motive] ++ instUnivList sub minors ++
            instRetIndices (recIndLvls d (recLvls.map (instLevel sub))) c (instUnivList sub params) (instUnivList sub fields) ++
            [instUnivTm sub (appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields))]))
        (appList (instUnivTm sub motive)
          (instRetIndices (recIndLvls d (recLvls.map (instLevel sub))) c (instUnivList sub params) (instUnivList sub fields) ++
            [instUnivTm sub (appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields))])) at hL'
      rw [instUnivAppList, instUnivListAppend] at hL'
      change DHasType env sig w (instUnivCtx sub Γ)
        (appList (.recTm tag (recLvls.map (instLevel sub)))
          (instUnivList sub params ++ [instUnivTm sub motive] ++ instUnivList sub minors ++
            instRetIndices (recIndLvls d (recLvls.map (instLevel sub))) c (instUnivList sub params) (instUnivList sub fields) ++
            [appList (.ctor tag ci ((recIndLvls d recLvls).map (instLevel sub))) (instUnivList sub params ++ instUnivList sub fields)]))
        (appList (instUnivTm sub motive)
          (instRetIndices (recIndLvls d (recLvls.map (instLevel sub))) c (instUnivList sub params) (instUnivList sub fields) ++
            [appList (.ctor tag ci ((recIndLvls d recLvls).map (instLevel sub))) (instUnivList sub params ++ instUnivList sub fields)])) at hL'
      rw [← recIndLvlsMap sub d recLvls] at hL'
      rw [instUnivIotaRhs, instUnivAppList, instUnivListAppend, instUnivInstRetIndices,
          ← recIndLvlsMap sub d recLvls] at hR'
      change DHasType env sig w (instUnivCtx sub Γ)
        (iotaRhs tag ci d c (recLvls.map (instLevel sub)) (instUnivList sub params)
          (instUnivTm sub motive) (instUnivList sub minors) (instUnivList sub fields))
        (appList (instUnivTm sub motive)
          (instRetIndices (recIndLvls d (recLvls.map (instLevel sub))) c (instUnivList sub params) (instUnivList sub fields) ++
            [instUnivTm sub (appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields))])) at hR'
      rw [instUnivAppList, instUnivListAppend] at hR'
      change DHasType env sig w (instUnivCtx sub Γ)
        (iotaRhs tag ci d c (recLvls.map (instLevel sub)) (instUnivList sub params)
          (instUnivTm sub motive) (instUnivList sub minors) (instUnivList sub fields))
        (appList (instUnivTm sub motive)
          (instRetIndices (recIndLvls d (recLvls.map (instLevel sub))) c (instUnivList sub params) (instUnivList sub fields) ++
            [appList (.ctor tag ci ((recIndLvls d recLvls).map (instLevel sub))) (instUnivList sub params ++ instUnivList sub fields)])) at hR'
      rw [← recIndLvlsMap sub d recLvls] at hR'
      rw [instUnivAppList, instUnivListAppend, instUnivListAppend, instUnivListAppend, instUnivListAppend,
          instUnivInstRetIndices, ← recIndLvlsMap sub d recLvls,
          instUnivIotaRhs, instUnivAppList, instUnivListAppend, instUnivInstRetIndices,
          ← recIndLvlsMap sub d recLvls]
      change DEqTm env sig w (instUnivCtx sub Γ)
        (appList (.recTm tag (recLvls.map (instLevel sub)))
          (instUnivList sub params ++ [instUnivTm sub motive] ++ instUnivList sub minors ++
            instRetIndices (recIndLvls d (recLvls.map (instLevel sub))) c (instUnivList sub params) (instUnivList sub fields) ++
            [instUnivTm sub (appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields))]))
        (iotaRhs tag ci d c (recLvls.map (instLevel sub)) (instUnivList sub params)
          (instUnivTm sub motive) (instUnivList sub minors) (instUnivList sub fields))
        (appList (instUnivTm sub motive)
          (instRetIndices (recIndLvls d (recLvls.map (instLevel sub))) c (instUnivList sub params) (instUnivList sub fields) ++
            [instUnivTm sub (appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields))]))
      rw [instUnivAppList, instUnivListAppend]
      change DEqTm env sig w (instUnivCtx sub Γ)
        (appList (.recTm tag (recLvls.map (instLevel sub)))
          (instUnivList sub params ++ [instUnivTm sub motive] ++ instUnivList sub minors ++
            instRetIndices (recIndLvls d (recLvls.map (instLevel sub))) c (instUnivList sub params) (instUnivList sub fields) ++
            [appList (.ctor tag ci ((recIndLvls d recLvls).map (instLevel sub))) (instUnivList sub params ++ instUnivList sub fields)]))
        (iotaRhs tag ci d c (recLvls.map (instLevel sub)) (instUnivList sub params)
          (instUnivTm sub motive) (instUnivList sub minors) (instUnivList sub fields))
        (appList (instUnivTm sub motive)
          (instRetIndices (recIndLvls d (recLvls.map (instLevel sub))) c (instUnivList sub params) (instUnivList sub fields) ++
            [appList (.ctor tag ci ((recIndLvls d recLvls).map (instLevel sub))) (instUnivList sub params ++ instUnivList sub fields)]))
      rw [← recIndLvlsMap sub d recLvls]
      exact .iota tag ci d c (recLvls.map (instLevel sub))
        (instUnivList sub params) (instUnivTm sub motive)
        (instUnivList sub minors) (instUnivList sub fields) hd hc
        (recLevelArityMapLen sub recLvls hr)
        ((instUnivListLen sub params).trans hp)
        ((instUnivListLen sub minors).trans hm)
        ((instUnivListLen sub fields).trans hf)
        hL' hR'
    | .eta hA hf =>
      change DEqTm env sig w (instUnivCtx sub Γ)
        (.lam _ (.app (instUnivTm sub (shift 1 0 _)) (.var 0))) _ (.pi _ _)
      rw [instUnivShift]
      exact .eta (dInstUnivPreservesTyping sub hA) (dInstUnivPreservesTyping sub hf)
    | .sortLvl hl =>
      exact .sortLvl (fun val => by rw [instLevelEval, instLevelEval]; exact hl (fun p => evalLevel val (sub p)))
    | .constLvl id ty hty hlen hl hw =>
      rw [instUnivTmLevelAt' sub _ ty]
      exact .constLvl id ty hty (recLevelArityMapLen sub _ hlen) (levelListEqMap sub hl) hw
    | .indLvl tag d hd hlen hl =>
      rw [instUnivIndArity sub d _]
      exact .indLvl tag d hd (recLevelArityMapLen sub _ hlen) (levelListEqMap sub hl)
    | .ctorLvl tag ci d c hd hc hlen hl =>
      rw [instUnivCtorType sub tag d c _]
      exact .ctorLvl tag ci d c hd hc (recLevelArityMapLen sub _ hlen) (levelListEqMap sub hl)
    | .recLvl tag d hd hlen hl =>
      rw [instUnivRecType sub tag d _]
      exact .recLvl tag d hd (recLevelArityMapLen sub _ hlen) (levelListEqMap sub hl)
    | .piCong hA hB => exact .piCong (dInstUnivPreservesEq sub hA) (dInstUnivPreservesEq sub hB)
    | .lamCong hA hEqA hb =>
      exact .lamCong (dInstUnivPreservesTyping sub hA) (dInstUnivPreservesEq sub hEqA)
        (dInstUnivPreservesEq sub hb)
    | .appCong hf ha =>
      change DEqTm env sig w _ (.app _ _) (.app _ _) (instUnivTm sub (substTop _ _))
      unfold substTop; rw [instUnivSubst]
      exact .appCong (dInstUnivPreservesEq sub hf) (dInstUnivPreservesEq sub ha)
    | .letCong hty hEqTy hv hb =>
      change DEqTm env sig w _ (.letBind _ _ _) (.letBind _ _ _) (instUnivTm sub (substTop _ _))
      unfold substTop; rw [instUnivSubst]
      exact .letCong (dInstUnivPreservesTyping sub hty) (dInstUnivPreservesEq sub hEqTy)
        (dInstUnivPreservesEq sub hv) (dInstUnivPreservesEq sub hb)
    | .fixCong hyun hty hEqTy hb =>
      have hb' := dInstUnivPreservesEq sub hb
      change DEqTm env sig w (.bind _ :: instUnivCtx sub Γ) _ _ (instUnivTm sub (shift 1 0 _)) at hb'
      rw [instUnivShift] at hb'
      exact .fixCong hyun (dInstUnivPreservesTyping sub hty) (dInstUnivPreservesEq sub hEqTy) hb'
end

/-! ### 5.5 Context Conversion and Context Well-Formedness (`dCtxWf`) -/

/-- Context conversion for a `.bind` entry via weakening + `.var 0` substitution. -/
theorem dCtxConvBind {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (hs : DescSigWf env sig)
    {Γ : List DCtxEntry} {A₁ A₂ t T : DTm} {l : XingLevel}
    (hA₁ : DHasType env sig w Γ A₁ (.sort l))
    (hEq : DEqTm env sig w Γ A₁ A₂ (.sort l))
    (ht : DHasType env sig w (.bind A₁ :: Γ) t T) :
    DHasType env sig w (.bind A₂ :: Γ) t T := by
  have hw := dWeakeningAux he hs (e := .bind A₂) ht [.bind A₁] rfl
  have hv0 : DHasType env sig w (.bind A₂ :: Γ) (.var 0) (shift 1 0 A₁) :=
    .conv (.var rfl) (dWeakeningHead he hs hA₁) (.symm (dWeakeningHeadEq he hs hEq))
  have hsub := dSubstTopPreservesTyping he hs hw hv0
  change DHasType env sig w (.bind A₂ :: Γ) (substTop (.var 0) (shift 1 1 t)) (substTop (.var 0) (shift 1 1 T)) at hsub
  rw [substTopShift11, substTopShift11] at hsub
  exact hsub

/-- Context conversion for `DEqTm` on a `.bind` entry. -/
theorem dCtxConvBindEq {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (hs : DescSigWf env sig)
    {Γ : List DCtxEntry} {A₁ A₂ t u T : DTm} {l : XingLevel}
    (hA₁ : DHasType env sig w Γ A₁ (.sort l))
    (hEq : DEqTm env sig w Γ A₁ A₂ (.sort l))
    (ht : DEqTm env sig w (.bind A₁ :: Γ) t u T) :
    DEqTm env sig w (.bind A₂ :: Γ) t u T := by
  have hw := dWeakeningEqAux he hs (e := .bind A₂) ht [.bind A₁] rfl
  have hv0 : DHasType env sig w (.bind A₂ :: Γ) (.var 0) (shift 1 0 A₁) :=
    .conv (.var rfl) (dWeakeningHead he hs hA₁) (.symm (dWeakeningHeadEq he hs hEq))
  have hsub := dSubstTopPreservesEq he hs hw hv0
  change DEqTm env sig w (.bind A₂ :: Γ)
    (substTop (.var 0) (shift 1 1 t)) (substTop (.var 0) (shift 1 1 u)) (substTop (.var 0) (shift 1 1 T)) at hsub
  rw [substTopShift11, substTopShift11, substTopShift11] at hsub
  exact hsub

private theorem lookupTySameOutside (Γ : List DCtxEntry) (e₁ e₂ : DCtxEntry) :
    ∀ (Δ : List DCtxEntry) (k : Nat), k ≠ Δ.length →
      lookupTy (Δ ++ e₁ :: Γ) k = lookupTy (Δ ++ e₂ :: Γ) k
  | [], 0, hne => absurd rfl hne
  | [], _ + 1, _ => by
    change lookupTy (e₁ :: Γ) (_ + 1) = lookupTy (e₂ :: Γ) (_ + 1)
    rw [lookupTySucc, lookupTySucc]
  | .bind _ :: _, 0, _ => rfl
  | .defn _ _ :: _, 0, _ => rfl
  | e0 :: Δ, k + 1, hne => by
    change lookupTy (e0 :: (Δ ++ e₁ :: Γ)) (k + 1) = lookupTy (e0 :: (Δ ++ e₂ :: Γ)) (k + 1)
    rw [lookupTySucc, lookupTySucc,
        lookupTySameOutside Γ e₁ e₂ Δ k (fun hk => hne (congrArg Nat.succ hk))]

private theorem lookupValSameOutside (Γ : List DCtxEntry) (e₁ e₂ : DCtxEntry) :
    ∀ (Δ : List DCtxEntry) (k : Nat), k ≠ Δ.length →
      lookupVal (Δ ++ e₁ :: Γ) k = lookupVal (Δ ++ e₂ :: Γ) k
  | [], 0, hne => absurd rfl hne
  | [], _ + 1, _ => by
    change lookupVal (e₁ :: Γ) (_ + 1) = lookupVal (e₂ :: Γ) (_ + 1)
    rw [lookupValSucc, lookupValSucc]
  | .bind _ :: _, 0, _ => rfl
  | .defn _ _ :: _, 0, _ => rfl
  | e0 :: Δ, k + 1, hne => by
    change lookupVal (e0 :: (Δ ++ e₁ :: Γ)) (k + 1) = lookupVal (e0 :: (Δ ++ e₂ :: Γ)) (k + 1)
    rw [lookupValSucc, lookupValSucc,
        lookupValSameOutside Γ e₁ e₂ Δ k (fun hk => hne (congrArg Nat.succ hk))]

private theorem lookupTyAtLen (Γ : List DCtxEntry) (A v : DTm) :
    ∀ (Δ : List DCtxEntry), lookupTy (Δ ++ .defn A v :: Γ) Δ.length = some (shift (Δ.length + 1) 0 A)
  | [] => rfl
  | e0 :: Δ => by
    change lookupTy (e0 :: (Δ ++ .defn A v :: Γ)) (Δ.length + 1) = some (shift (Δ.length + 2) 0 A)
    rw [lookupTySucc, lookupTyAtLen Γ A v Δ]
    exact congrArg some (shiftAdd (Δ.length + 1) 1 0 A)

private theorem lookupValAtLen (Γ : List DCtxEntry) (A v : DTm) :
    ∀ (Δ : List DCtxEntry), lookupVal (Δ ++ .defn A v :: Γ) Δ.length = some (shift (Δ.length + 1) 0 v)
  | [] => rfl
  | e0 :: Δ => by
    change lookupVal (e0 :: (Δ ++ .defn A v :: Γ)) (Δ.length + 1) = some (shift (Δ.length + 2) 0 v)
    rw [lookupValSucc, lookupValAtLen Γ A v Δ]
    exact congrArg some (shiftAdd (Δ.length + 1) 1 0 v)

mutual
  /-- Context conversion for a `.defn` entry (`ty₁ ≡ ty₂`, `v₁ ≡ v₂ : ty₁`) in `DHasType`. -/
  theorem dCtxConvDefnAux {env : DescIndEnv} {sig : DSig} {w : WallMask}
      (he : DescEnvWf env) (hs : DescSigWf env sig)
      {Γ : List DCtxEntry} {ty₁ ty₂ v₁ v₂ : DTm} {l : XingLevel}
      (hTy₁ : DHasType env sig w Γ ty₁ (.sort l))
      (hEqTy : DEqTm env sig w Γ ty₁ ty₂ (.sort l))
      (hEqV : DEqTm env sig w Γ v₁ v₂ ty₁)
      {Γ' : List DCtxEntry} {t T : DTm} (h : DHasType env sig w Γ' t T) :
      ∀ (Δ : List DCtxEntry), Γ' = Δ ++ .defn ty₁ v₁ :: Γ →
        DHasType env sig w (Δ ++ .defn ty₂ v₂ :: Γ) t T := by
    match h with
    | @DHasType.var _ _ _ _ k T hk =>
      intro Δ hctx
      rw [hctx] at hk
      cases hc : natCmp k Δ.length with
      | lt =>
        have hlt := natCmpLtSpec hc
        have hne : k ≠ Δ.length := fun heq => Nat.lt_irrefl k (heq ▸ hlt)
        rw [lookupTySameOutside Γ (.defn ty₁ v₁) (.defn ty₂ v₂) Δ k hne] at hk
        exact .var hk
      | gt =>
        have hgt := natCmpGtSpec hc
        have hne : k ≠ Δ.length := fun heq => Nat.lt_irrefl k (heq ▸ hgt)
        rw [lookupTySameOutside Γ (.defn ty₁ v₁) (.defn ty₂ v₂) Δ k hne] at hk
        exact .var hk
      | eq =>
        have hkEq := natCmpEqSpec hc; subst hkEq
        have hTEq := lookupTySubstEq Γ (.defn ty₁ v₁) ty₁ rfl Δ T hk
        rw [hTEq]
        have hvar : DHasType env sig w (Δ ++ .defn ty₂ v₂ :: Γ) (.var Δ.length) (shift (Δ.length + 1) 0 ty₂) :=
          .var (lookupTyAtLen Γ ty₂ v₂ Δ)
        have hTy₁' := dWeakening he hs hTy₁ (Δ ++ [.defn ty₂ v₂])
        have hEqTy' := dWeakeningEq he hs (.symm hEqTy) (Δ ++ [.defn ty₂ v₂])
        rw [listAppendAssoc, listLengthAppend] at hTy₁' hEqTy'
        exact .conv hvar hTy₁' hEqTy'
    | .sort l => intro _ _; exact .sort l
    | .const id ls ty hty hlen hw => intro _ _; exact .const id ls ty hty hlen hw
    | .ind tag lvls d hd hlen => intro _ _; exact .ind tag lvls d hd hlen
    | .pi hA hB =>
      intro Δ hctx
      exact .pi (dCtxConvDefnAux he hs hTy₁ hEqTy hEqV hA Δ hctx)
        (dCtxConvDefnAux he hs hTy₁ hEqTy hEqV hB (.bind _ :: Δ) (congrArg (List.cons _) hctx))
    | .lam hA hb =>
      intro Δ hctx
      exact .lam (dCtxConvDefnAux he hs hTy₁ hEqTy hEqV hA Δ hctx)
        (dCtxConvDefnAux he hs hTy₁ hEqTy hEqV hb (.bind _ :: Δ) (congrArg (List.cons _) hctx))
    | .app hf ha =>
      intro Δ hctx
      exact .app (dCtxConvDefnAux he hs hTy₁ hEqTy hEqV hf Δ hctx)
        (dCtxConvDefnAux he hs hTy₁ hEqTy hEqV ha Δ hctx)
    | .letBind hty hv hb =>
      intro Δ hctx
      exact .letBind (dCtxConvDefnAux he hs hTy₁ hEqTy hEqV hty Δ hctx)
        (dCtxConvDefnAux he hs hTy₁ hEqTy hEqV hv Δ hctx)
        (dCtxConvDefnAux he hs hTy₁ hEqTy hEqV hb (.defn _ _ :: Δ) (congrArg (List.cons _) hctx))
    | .fix hyun hty hb =>
      intro Δ hctx
      exact .fix hyun (dCtxConvDefnAux he hs hTy₁ hEqTy hEqV hty Δ hctx)
        (dCtxConvDefnAux he hs hTy₁ hEqTy hEqV hb (.bind _ :: Δ) (congrArg (List.cons _) hctx))
    | .ctor tag ci lvls d c hd hc hlen => intro _ _; exact .ctor tag ci lvls d c hd hc hlen
    | .recTm tag recLvls d hd hlen => intro _ _; exact .recTm tag recLvls d hd hlen
    | .conv ht hB hEq =>
      intro Δ hctx
      exact .conv (dCtxConvDefnAux he hs hTy₁ hEqTy hEqV ht Δ hctx)
        (dCtxConvDefnAux he hs hTy₁ hEqTy hEqV hB Δ hctx)
        (dCtxConvDefnEqAux he hs hTy₁ hEqTy hEqV hEq Δ hctx)

  /-- Context conversion for a `.defn` entry (`ty₁ ≡ ty₂`, `v₁ ≡ v₂ : ty₁`) in `DEqTm`. -/
  theorem dCtxConvDefnEqAux {env : DescIndEnv} {sig : DSig} {w : WallMask}
      (he : DescEnvWf env) (hs : DescSigWf env sig)
      {Γ : List DCtxEntry} {ty₁ ty₂ v₁ v₂ : DTm} {l : XingLevel}
      (hTy₁ : DHasType env sig w Γ ty₁ (.sort l))
      (hEqTy : DEqTm env sig w Γ ty₁ ty₂ (.sort l))
      (hEqV : DEqTm env sig w Γ v₁ v₂ ty₁)
      {Γ' : List DCtxEntry} {t u T : DTm} (h : DEqTm env sig w Γ' t u T) :
      ∀ (Δ : List DCtxEntry), Γ' = Δ ++ .defn ty₁ v₁ :: Γ →
        DEqTm env sig w (Δ ++ .defn ty₂ v₂ :: Γ) t u T := by
    match h with
    | .refl ht => intro Δ hctx; exact .refl (dCtxConvDefnAux he hs hTy₁ hEqTy hEqV ht Δ hctx)
    | .symm h1 => intro Δ hctx; exact .symm (dCtxConvDefnEqAux he hs hTy₁ hEqTy hEqV h1 Δ hctx)
    | .trans h1 h2 =>
      intro Δ hctx
      exact .trans (dCtxConvDefnEqAux he hs hTy₁ hEqTy hEqV h1 Δ hctx)
        (dCtxConvDefnEqAux he hs hTy₁ hEqTy hEqV h2 Δ hctx)
    | .conv h1 hB hEq =>
      intro Δ hctx
      exact .conv (dCtxConvDefnEqAux he hs hTy₁ hEqTy hEqV h1 Δ hctx)
        (dCtxConvDefnAux he hs hTy₁ hEqTy hEqV hB Δ hctx)
        (dCtxConvDefnEqAux he hs hTy₁ hEqTy hEqV hEq Δ hctx)
    | .beta hA hb ha =>
      intro Δ hctx
      exact .beta (dCtxConvDefnAux he hs hTy₁ hEqTy hEqV hA Δ hctx)
        (dCtxConvDefnAux he hs hTy₁ hEqTy hEqV hb (.bind _ :: Δ) (congrArg (List.cons _) hctx))
        (dCtxConvDefnAux he hs hTy₁ hEqTy hEqV ha Δ hctx)
    | .zeta hty hv hb =>
      intro Δ hctx
      exact .zeta (dCtxConvDefnAux he hs hTy₁ hEqTy hEqV hty Δ hctx)
        (dCtxConvDefnAux he hs hTy₁ hEqTy hEqV hv Δ hctx)
        (dCtxConvDefnAux he hs hTy₁ hEqTy hEqV hb (.defn _ _ :: Δ) (congrArg (List.cons _) hctx))
    | @DEqTm.deltaLocal _ _ _ _ k T v hty hval =>
      intro Δ hctx
      rw [hctx] at hty hval
      cases hc : natCmp k Δ.length with
      | lt =>
        have hlt := natCmpLtSpec hc
        have hne : k ≠ Δ.length := fun heq => Nat.lt_irrefl k (heq ▸ hlt)
        rw [lookupTySameOutside Γ (.defn ty₁ v₁) (.defn ty₂ v₂) Δ k hne] at hty
        rw [lookupValSameOutside Γ (.defn ty₁ v₁) (.defn ty₂ v₂) Δ k hne] at hval
        exact .deltaLocal hty hval
      | gt =>
        have hgt := natCmpGtSpec hc
        have hne : k ≠ Δ.length := fun heq => Nat.lt_irrefl k (heq ▸ hgt)
        rw [lookupTySameOutside Γ (.defn ty₁ v₁) (.defn ty₂ v₂) Δ k hne] at hty
        rw [lookupValSameOutside Γ (.defn ty₁ v₁) (.defn ty₂ v₂) Δ k hne] at hval
        exact .deltaLocal hty hval
      | eq =>
        have hkEq := natCmpEqSpec hc; subst hkEq
        have hTEq := lookupTySubstEq Γ (.defn ty₁ v₁) ty₁ rfl Δ T hty
        have hvEq := lookupValSubstEqDefn Γ ty₁ v₁ Δ v hval
        rw [hTEq, hvEq]
        have hdel : DEqTm env sig w (Δ ++ .defn ty₂ v₂ :: Γ)
            (.var Δ.length) (shift (Δ.length + 1) 0 v₂) (shift (Δ.length + 1) 0 ty₂) :=
          .deltaLocal (lookupTyAtLen Γ ty₂ v₂ Δ) (lookupValAtLen Γ ty₂ v₂ Δ)
        have hTy₁' := dWeakening he hs hTy₁ (Δ ++ [.defn ty₂ v₂])
        have hEqTy' := dWeakeningEq he hs (.symm hEqTy) (Δ ++ [.defn ty₂ v₂])
        have hEqV' := dWeakeningEq he hs (.symm hEqV) (Δ ++ [.defn ty₂ v₂])
        rw [listAppendAssoc, listLengthAppend] at hTy₁' hEqTy' hEqV'
        exact .trans (.conv hdel hTy₁' hEqTy') hEqV'
    | .deltaConst id ls ty body hty hu hlen hw =>
      intro _ _; exact .deltaConst id ls ty body hty hu hlen hw
    | .iota tag ci d c recLvls params motive minors fields hd hc hr hp hm hf hL hR =>
      intro Δ hctx
      exact .iota tag ci d c recLvls params motive minors fields hd hc hr hp hm hf
        (dCtxConvDefnAux he hs hTy₁ hEqTy hEqV hL Δ hctx)
        (dCtxConvDefnAux he hs hTy₁ hEqTy hEqV hR Δ hctx)
    | .eta hA hf =>
      intro Δ hctx
      exact .eta (dCtxConvDefnAux he hs hTy₁ hEqTy hEqV hA Δ hctx)
        (dCtxConvDefnAux he hs hTy₁ hEqTy hEqV hf Δ hctx)
    | .sortLvl hl => intro _ _; exact .sortLvl hl
    | .constLvl id ty hty hlen hl hw => intro _ _; exact .constLvl id ty hty hlen hl hw
    | .indLvl tag d hd hlen hl => intro _ _; exact .indLvl tag d hd hlen hl
    | .ctorLvl tag ci d c hd hc hlen hl => intro _ _; exact .ctorLvl tag ci d c hd hc hlen hl
    | .recLvl tag d hd hlen hl => intro _ _; exact .recLvl tag d hd hlen hl
    | .piCong hA hB =>
      intro Δ hctx
      exact .piCong (dCtxConvDefnEqAux he hs hTy₁ hEqTy hEqV hA Δ hctx)
        (dCtxConvDefnEqAux he hs hTy₁ hEqTy hEqV hB (.bind _ :: Δ) (congrArg (List.cons _) hctx))
    | .lamCong hA hEqA hb =>
      intro Δ hctx
      exact .lamCong (dCtxConvDefnAux he hs hTy₁ hEqTy hEqV hA Δ hctx)
        (dCtxConvDefnEqAux he hs hTy₁ hEqTy hEqV hEqA Δ hctx)
        (dCtxConvDefnEqAux he hs hTy₁ hEqTy hEqV hb (.bind _ :: Δ) (congrArg (List.cons _) hctx))
    | .appCong hf ha =>
      intro Δ hctx
      exact .appCong (dCtxConvDefnEqAux he hs hTy₁ hEqTy hEqV hf Δ hctx)
        (dCtxConvDefnEqAux he hs hTy₁ hEqTy hEqV ha Δ hctx)
    | .letCong hty hEqTy' hv hb =>
      intro Δ hctx
      exact .letCong (dCtxConvDefnAux he hs hTy₁ hEqTy hEqV hty Δ hctx)
        (dCtxConvDefnEqAux he hs hTy₁ hEqTy hEqV hEqTy' Δ hctx)
        (dCtxConvDefnEqAux he hs hTy₁ hEqTy hEqV hv Δ hctx)
        (dCtxConvDefnEqAux he hs hTy₁ hEqTy hEqV hb (.defn _ _ :: Δ) (congrArg (List.cons _) hctx))
    | .fixCong hyun hty hEqTy' hb =>
      intro Δ hctx
      exact .fixCong hyun (dCtxConvDefnAux he hs hTy₁ hEqTy hEqV hty Δ hctx)
        (dCtxConvDefnEqAux he hs hTy₁ hEqTy hEqV hEqTy' Δ hctx)
        (dCtxConvDefnEqAux he hs hTy₁ hEqTy hEqV hb (.bind _ :: Δ) (congrArg (List.cons _) hctx))
end

/-- Top-level `.defn` context conversion for `DHasType`. -/
theorem dCtxConvDefn {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (hs : DescSigWf env sig)
    {Γ : List DCtxEntry} {ty₁ ty₂ v₁ v₂ t T : DTm} {l : XingLevel}
    (hTy₁ : DHasType env sig w Γ ty₁ (.sort l))
    (hEqTy : DEqTm env sig w Γ ty₁ ty₂ (.sort l))
    (hEqV : DEqTm env sig w Γ v₁ v₂ ty₁)
    (ht : DHasType env sig w (.defn ty₁ v₁ :: Γ) t T) :
    DHasType env sig w (.defn ty₂ v₂ :: Γ) t T :=
  dCtxConvDefnAux he hs hTy₁ hEqTy hEqV ht [] rfl

/-- Every variable type looked up in a well-formed context `DCtxWf` is itself a valid type. -/
theorem dLookupTyTyped {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (hs : DescSigWf env sig) :
    ∀ {Γ : List DCtxEntry}, DCtxWf env sig w Γ →
      ∀ {k : Nat} {T : DTm}, lookupTy Γ k = some T →
        ∃ l, DHasType env sig w Γ T (.sort l)
  | [], .nil, _, _, hk => nomatch hk
  | .bind A :: Γ, .bind hΓ hA, 0, T, hk => by
    cases Option.some.inj hk
    exact ⟨_, dWeakeningHead he hs hA⟩
  | .bind _ :: Γ, .bind hΓ _, k + 1, T, hk => by
    rw [lookupTySucc] at hk
    cases hl : lookupTy Γ k with
    | none => rw [hl] at hk; cases hk
    | some T0 =>
      rw [hl] at hk; cases Option.some.inj hk
      have ⟨l, hT0⟩ := dLookupTyTyped he hs hΓ hl
      exact ⟨l, dWeakeningHead he hs hT0⟩
  | .defn A v :: Γ, .defn hΓ hA _ _, 0, T, hk => by
    cases Option.some.inj hk
    exact ⟨_, dWeakeningHead he hs hA⟩
  | .defn _ _ :: Γ, .defn hΓ _ _ _, k + 1, T, hk => by
    rw [lookupTySucc] at hk
    cases hl : lookupTy Γ k with
    | none => rw [hl] at hk; cases hk
    | some T0 =>
      rw [hl] at hk; cases Option.some.inj hk
      have ⟨l, hT0⟩ := dLookupTyTyped he hs hΓ hl
      exact ⟨l, dWeakeningHead he hs hT0⟩

/-- Every local `let`-bound value looked up in a well-formed context `DCtxWf` has the variable's type. -/
theorem dLookupValTyped {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (hs : DescSigWf env sig) :
    ∀ {Γ : List DCtxEntry}, DCtxWf env sig w Γ →
      ∀ {k : Nat} {T v : DTm}, lookupTy Γ k = some T → lookupVal Γ k = some v →
        DHasType env sig w Γ v T
  | [], .nil, _, _, _, _, hv => nomatch hv
  | .bind _ :: _, .bind _ _, 0, _, _, _, hv => nomatch hv
  | .bind _ :: Γ, .bind hΓ _, k + 1, T, v, ht, hv => by
    rw [lookupTySucc] at ht; rw [lookupValSucc] at hv
    cases hl1 : lookupTy Γ k with
    | none => rw [hl1] at ht; cases ht
    | some T0 =>
      cases hl2 : lookupVal Γ k with
      | none => rw [hl2] at hv; cases hv
      | some v0 =>
        rw [hl1] at ht; rw [hl2] at hv
        cases Option.some.inj ht; cases Option.some.inj hv
        exact dWeakeningHead he hs (dLookupValTyped he hs hΓ hl1 hl2)
  | .defn A v0 :: Γ, .defn _ _ hv0 _, 0, T, v, ht, hv => by
    cases Option.some.inj ht; cases Option.some.inj hv
    exact dWeakeningHead he hs hv0
  | .defn _ _ :: Γ, .defn hΓ _ _ _, k + 1, T, v, ht, hv => by
    rw [lookupTySucc] at ht; rw [lookupValSucc] at hv
    cases hl1 : lookupTy Γ k with
    | none => rw [hl1] at ht; cases ht
    | some T0 =>
      cases hl2 : lookupVal Γ k with
      | none => rw [hl2] at hv; cases hv
      | some v0 =>
        rw [hl1] at ht; rw [hl2] at hv
        cases Option.some.inj ht; cases Option.some.inj hv
        exact dWeakeningHead he hs (dLookupValTyped he hs hΓ hl1 hl2)

/-- Combined context well-formedness invariant (`dCtxWf`): every bound variable type is a valid
    sort and every local `let` definition is well-typed at its declared type. -/
theorem dCtxWf {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (hs : DescSigWf env sig) {Γ : List DCtxEntry} (hΓ : DCtxWf env sig w Γ) :
    (∀ k T, lookupTy Γ k = some T → ∃ l, DHasType env sig w Γ T (.sort l)) ∧
    (∀ k T v, lookupTy Γ k = some T → lookupVal Γ k = some v → DHasType env sig w Γ v T) :=
  ⟨fun _ _ ht => dLookupTyTyped he hs hΓ ht, fun _ _ _ ht hv => dLookupValTyped he hs hΓ ht hv⟩

/-! ### 5.6 One-Step Reduction (`DStep`) and Wall Taint Monotonicity (`dWallTaintMonotonic`) -/

/-- Local context wall bound: every local `let` value in `Γ` has wall taint bounded by `w`. -/
inductive DCtxWallBound (sig : DSig) (w : WallMask) : List DCtxEntry → Prop where
  | nil : DCtxWallBound sig w []
  | bind {Γ : List DCtxEntry} {A : DTm} :
      DCtxWallBound sig w Γ → DCtxWallBound sig w (.bind A :: Γ)
  | defn {Γ : List DCtxEntry} {A v : DTm} :
      DCtxWallBound sig w Γ → wallLe (wallOfTm sig v) w → DCtxWallBound sig w (.defn A v :: Γ)

/-- Every well-formed context `DCtxWf` satisfies `DCtxWallBound`. -/
theorem dCtxWfToWallBound {env : DescIndEnv} {sig : DSig} {w : WallMask} :
    ∀ {Γ : List DCtxEntry}, DCtxWf env sig w Γ → DCtxWallBound sig w Γ
  | _, .nil => .nil
  | _, .bind hΓ _ => .bind (dCtxWfToWallBound hΓ)
  | _, .defn hΓ _ _ hw => .defn (dCtxWfToWallBound hΓ) hw

private theorem dCtxWallBoundLookup {sig : DSig} {w : WallMask} :
    ∀ {Γ : List DCtxEntry} {k : Nat} {v : DTm},
      DCtxWallBound sig w Γ → lookupVal Γ k = some v → wallLe (wallOfTm sig v) w
  | _, _, _, .nil, h => nomatch h
  | _, 0, _, .bind _, h => nomatch h
  | _, k + 1, _, .bind hΓ, h => by
    rw [lookupValSucc] at h
    cases hl : lookupVal _ k with
    | none => rw [hl] at h; cases h
    | some v0 =>
      rw [hl] at h; cases Option.some.inj h
      rw [wallOfShift]; exact dCtxWallBoundLookup hΓ hl
  | _, 0, _, .defn _ hw, h => by
    cases Option.some.inj h; rw [wallOfShift]; exact hw
  | _, k + 1, _, .defn hΓ _, h => by
    rw [lookupValSucc] at h
    cases hl : lookupVal _ k with
    | none => rw [hl] at h; cases h
    | some v0 =>
      rw [hl] at h; cases Option.some.inj h
      rw [wallOfShift]; exact dCtxWallBoundLookup hΓ hl

/-- One-step reduction `DStep env sig Γ t u` covering `β + ζ + ι + δ_local + δ_const` and
    structural congruences (never unfolding `fix` or `isHidden` constants). -/
inductive DStep (env : DescIndEnv) (sig : DSig) : List DCtxEntry → DTm → DTm → Prop where
  | beta {Γ : List DCtxEntry} (A body arg : DTm) :
      DStep env sig Γ (.app (.lam A body) arg) (substTop arg body)
  | zeta {Γ : List DCtxEntry} (ty val body : DTm) :
      DStep env sig Γ (.letBind ty val body) (substTop val body)
  | deltaLocal {Γ : List DCtxEntry} (k : Nat) (v : DTm) :
      lookupVal Γ k = some v →
      DStep env sig Γ (.var k) v
  | deltaConst {Γ : List DCtxEntry} (id : Nat) (ls : List XingLevel) (body : DTm) :
      sig.unfoldOf id = some body →
      ls.length = sig.arity id →
      DStep env sig Γ (.const id ls) (instUnivTm (levelAt ls) body)
  | iota {Γ : List DCtxEntry} (tag ci : Nat) (d : IndDesc) (c : CtorDesc)
      (recLvls clvls : List XingLevel) (params : List DTm) (motive : DTm)
      (minors indices cparams fields : List DTm) :
      env tag = some d →
      getCtorDesc d.ctors ci = some c →
      params.length = d.params.length →
      minors.length = d.ctors.length →
      indices.length = d.indices.length →
      cparams.length = d.params.length →
      fields.length = c.fields.length →
      DStep env sig Γ
        (appList (.recTm tag recLvls)
          (params ++ [motive] ++ minors ++ indices ++
            [appList (.ctor tag ci clvls) (cparams ++ fields)]))
        (iotaRhs tag ci d c recLvls params motive minors fields)
  | piDom {Γ : List DCtxEntry} {A A' B : DTm} :
      DStep env sig Γ A A' → DStep env sig Γ (.pi A B) (.pi A' B)
  | piCod {Γ : List DCtxEntry} {A B B' : DTm} :
      DStep env sig (.bind A :: Γ) B B' → DStep env sig Γ (.pi A B) (.pi A B')
  | lamDom {Γ : List DCtxEntry} {A A' b : DTm} :
      DStep env sig Γ A A' → DStep env sig Γ (.lam A b) (.lam A' b)
  | lamBody {Γ : List DCtxEntry} {A b b' : DTm} :
      DStep env sig (.bind A :: Γ) b b' → DStep env sig Γ (.lam A b) (.lam A b')
  | appFn {Γ : List DCtxEntry} {f f' a : DTm} :
      DStep env sig Γ f f' → DStep env sig Γ (.app f a) (.app f' a)
  | appArg {Γ : List DCtxEntry} {f a a' : DTm} :
      DStep env sig Γ a a' → DStep env sig Γ (.app f a) (.app f a')
  | letTy {Γ : List DCtxEntry} {ty ty' v b : DTm} :
      DStep env sig Γ ty ty' → DStep env sig Γ (.letBind ty v b) (.letBind ty' v b)
  | letVal {Γ : List DCtxEntry} {ty v v' b : DTm} :
      DStep env sig Γ v v' → DStep env sig Γ (.letBind ty v b) (.letBind ty v' b)
  | letBody {Γ : List DCtxEntry} {ty v b b' : DTm} :
      DStep env sig (.defn ty v :: Γ) b b' → DStep env sig Γ (.letBind ty v b) (.letBind ty v b')
  | fixTy {Γ : List DCtxEntry} {ty ty' b : DTm} :
      DStep env sig Γ ty ty' → DStep env sig Γ (.fix ty b) (.fix ty' b)
  | fixBody {Γ : List DCtxEntry} {ty b b' : DTm} :
      DStep env sig (.bind ty :: Γ) b b' → DStep env sig Γ (.fix ty b) (.fix ty b')

private theorem wallOfGetTmOrSort0Le (sig : DSig) :
    ∀ (xs : List DTm) (k : Nat), wallLe (wallOfTm sig (getTmOrSort0 xs k)) (wallOfList sig xs)
  | [], _ => wallLeLi _
  | _ :: _, 0 => wallLeJoinLeft _ _
  | _ :: xs, k + 1 => wallLeTrans (wallOfGetTmOrSort0Le sig xs k) (wallLeJoinRight _ _)

private theorem wallOfListTakeLe (sig : DSig) :
    ∀ (k : Nat) (xs : List DTm), wallLe (wallOfList sig (listTake k xs)) (wallOfList sig xs)
  | 0, _ => wallLeLi _
  | _ + 1, [] => wallLeLi _
  | k + 1, _ :: xs => wallJoinMono (wallLeRefl _) (wallOfListTakeLe sig k xs)

private theorem wallOfParamVars (sig : DSig) :
    ∀ (n off : Nat), wallOfList sig (paramVars n off) = WallMask.li
  | 0, _ => rfl
  | n + 1, off => by
    change wallJoin WallMask.li (wallOfList sig (paramVars n off)) = WallMask.li
    rw [wallOfParamVars sig n off]; rfl

private theorem wallOfInstUnivList (sig : DSig) (sub : Nat → XingLevel) :
    ∀ xs : List DTm, wallOfList sig (instUnivList sub xs) = wallOfList sig xs
  | [] => rfl
  | x :: xs => congr2 wallJoin (wallOfInstUniv sig sub x) (wallOfInstUnivList sig sub xs)

private theorem wallOfSubstArgsLe (sig : DSig) :
    ∀ (c : Nat) (args : List DTm) (t : DTm),
      wallLe (wallOfTm sig (substArgs c args t)) (wallJoin (wallOfTm sig t) (wallOfList sig args))
  | _, [], t => by
    change wallLe (wallOfTm sig t) (wallJoin (wallOfTm sig t) WallMask.li)
    rw [wallJoinLiRight]; exact wallLeRefl _
  | c, a :: as, t => by
    change wallLe (wallOfTm sig (substArgs c as (substAt (c + as.length) (shift (c + as.length) 0 a) t))) _
    have ih := wallOfSubstArgsLe sig c as (substAt (c + as.length) (shift (c + as.length) 0 a) t)
    have h1 := wallOfSubstLe sig (c + as.length) (shift (c + as.length) 0 a) t
    rw [wallOfShift] at h1
    have h2 := wallLeTrans ih (wallJoinMono h1 (wallLeRefl _))
    rw [wallJoinAssoc] at h2; exact h2

private theorem wallOfSubstArgsTelLe (sig : DSig) (args : List DTm) :
    ∀ (c : Nat) (ts : List DTm),
      wallLe (wallOfList sig (substArgsTel c args ts)) (wallJoin (wallOfList sig ts) (wallOfList sig args))
  | _, [] => wallLeLi _
  | c, t :: ts => by
    have h1 := wallOfSubstArgsLe sig c args t
    have h2 := wallOfSubstArgsTelLe sig args (c + 1) ts
    have h3 := wallJoinMono h1 h2
    exact wallLeTrans h3 (wallJoinLub
      (wallJoinLub (wallLeTrans (wallLeJoinLeft _ _) (wallLeJoinLeft _ _)) (wallLeJoinRight _ _))
      (wallJoinLub (wallLeTrans (wallLeJoinRight _ _) (wallLeJoinLeft _ _)) (wallLeJoinRight _ _)))

private theorem wallOfMapSubstArgsLe (sig : DSig) (c : Nat) (args : List DTm) :
    ∀ (ts : List DTm),
      wallLe (wallOfList sig (ts.map (substArgs c args))) (wallJoin (wallOfList sig ts) (wallOfList sig args))
  | [] => wallLeLi _
  | t :: ts => by
    have h1 := wallOfSubstArgsLe sig c args t
    have h2 := wallOfMapSubstArgsLe sig c args ts
    have h3 := wallJoinMono h1 h2
    exact wallLeTrans h3 (wallJoinLub
      (wallJoinLub (wallLeTrans (wallLeJoinLeft _ _) (wallLeJoinLeft _ _)) (wallLeJoinRight _ _))
      (wallJoinLub (wallLeTrans (wallLeJoinRight _ _) (wallLeJoinLeft _ _)) (wallLeJoinRight _ _)))

private theorem telWallLiList {sig : DSig} :
    ∀ {tel : List (DTm × XingLevel)}, telWallLi sig tel → wallOfList sig (tel.map Prod.fst) = WallMask.li
  | [], _ => rfl
  | (_, _) :: rest, ⟨h1, h2⟩ => by
    change wallJoin (wallOfTm sig _) (wallOfList sig (rest.map Prod.fst)) = WallMask.li
    rw [h1, telWallLiList h2]; rfl

private theorem wallOfBuildIhsLe {sig : DSig} {w : WallMask} (lvls : List XingLevel)
    {recPrefix : DTm} {params fields : List DTm}
    (hrp : wallLe (wallOfTm sig recPrefix) w)
    (hp : wallLe (wallOfList sig params) w)
    (hf : wallLe (wallOfList sig fields) w) :
    ∀ (j : Nat) (fs : List DescField),
      (∀ f, f ∈ fs → descFieldWallLi sig f) →
      wallLe (wallOfList sig (buildIhs lvls recPrefix params fields j fs)) w
  | _, [], _ => wallLeLi w
  | j, .plain _ _ :: fs, hli =>
    wallOfBuildIhsLe lvls hrp hp hf (j + 1) fs (fun f hf' => hli f (.tail _ hf'))
  | j, .recField binders retIndices :: fs, hli => by
    have ⟨hbLi, hrLi⟩ := hli _ (.head _)
    have hrest := wallOfBuildIhsLe lvls hrp hp hf (j + 1) fs (fun f hf' => hli f (.tail _ hf'))
    have hpref : wallLe (wallOfList sig (params ++ listTake j fields)) w := by
      rw [wallOfListAppend]
      exact wallJoinLub hp (wallLeTrans (wallOfListTakeLe sig j fields) hf)
    have hbTys : wallLe (wallOfList sig
        (substArgsTel 0 (params ++ listTake j fields) (instUnivList (levelAt lvls) (binders.map Prod.fst)))) w := by
      have h1 := wallOfSubstArgsTelLe sig (params ++ listTake j fields) 0
        (instUnivList (levelAt lvls) (binders.map Prod.fst))
      rw [wallOfInstUnivList, telWallLiList hbLi, wallJoinLiLeft] at h1
      exact wallLeTrans h1 hpref
    have hrIdxs : wallLe (wallOfList sig
        ((instUnivList (levelAt lvls) retIndices).map (substArgs binders.length (params ++ listTake j fields)))) w := by
      have h1 := wallOfMapSubstArgsLe sig binders.length (params ++ listTake j fields)
        (instUnivList (levelAt lvls) retIndices)
      rw [wallOfInstUnivList, hrLi, wallJoinLiLeft] at h1
      exact wallLeTrans h1 hpref
    have hIh : wallLe (wallOfTm sig (mkIhValue recPrefix (getTmOrSort0 fields j)
        (substArgsTel 0 (params ++ listTake j fields) (instUnivList (levelAt lvls) (binders.map Prod.fst)))
        ((instUnivList (levelAt lvls) retIndices).map (substArgs binders.length (params ++ listTake j fields))))) w := by
      unfold mkIhValue
      rw [wallOfMkLams, wallOfAppList, wallOfShift, wallOfListAppend]
      refine wallJoinLub hbTys (wallJoinLub hrp (wallJoinLub hrIdxs ?_))
      change wallLe (wallJoin (wallOfTm sig (appList (shift _ 0 (getTmOrSort0 fields j)) (paramVars _ 0))) WallMask.li) w
      rw [wallJoinLiRight, wallOfAppList, wallOfShift, wallOfParamVars, wallJoinLiRight]
      exact wallLeTrans (wallOfGetTmOrSort0Le sig fields j) hf
    exact wallJoinLub hIh hrest

private theorem getCtorDescMem : ∀ {cs : List CtorDesc} {ci : Nat} {c : CtorDesc},
    getCtorDesc cs ci = some c → c ∈ cs
  | [], _, _, h => nomatch h
  | c :: _, 0, _, h => by cases Option.some.inj h; exact .head _
  | _ :: cs, ci + 1, _, h => .tail _ (getCtorDescMem h)

/-- Wall taint monotonicity under `DStep` (`β + ζ + ι + δ_local + δ_const` + congruences):
    reducing a term whose wall taint is `≤ w` under a well-formed signature and `WallMask.li`
    inductive environment never introduces a taint outside `w`. -/
theorem dWallTaintMonotonic {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (heLi : DescEnvWallLi env sig) (hs : DescSigWf env sig)
    {Γ : List DCtxEntry} {t u : DTm}
    (hΓ : DCtxWallBound sig w Γ) (hw : wallLe (wallOfTm sig t) w)
    (hst : DStep env sig Γ t u) : wallLe (wallOfTm sig u) w := by
  induction hst with
  | beta _ body arg =>
    have hfn := wallLeTrans (wallLeJoinLeft _ _) hw
    have hb := wallLeTrans (wallLeJoinRight _ _) hfn
    have ha := wallLeTrans (wallLeJoinRight _ _) hw
    exact wallLeTrans (wallOfSubstLe sig 0 arg body) (wallJoinLub hb ha)
  | zeta _ val body =>
    have hrest := wallLeTrans (wallLeJoinRight _ _) hw
    have hv := wallLeTrans (wallLeJoinLeft _ _) hrest
    have hb := wallLeTrans (wallLeJoinRight _ _) hrest
    exact wallLeTrans (wallOfSubstLe sig 0 val body) (wallJoinLub hb hv)
  | deltaLocal _ _ hval => exact dCtxWallBoundLookup hΓ hval
  | deltaConst id ls body hu _ =>
    rw [wallOfInstUniv]
    exact wallLeTrans (hs.wallBound id body (unfoldOfSomeToDefOf hu)) hw
  | iota tag ci d c recLvls clvls params motive minors indices cparams fields hd hc _ _ _ _ _ =>
    rw [wallOfAppList, wallOfListAppend, wallOfListAppend, wallOfListAppend, wallOfListAppend] at hw
    have hpre := wallLeTrans (wallLeJoinRight _ _) hw
    have hpmmi := wallLeTrans (wallLeJoinLeft _ _) hpre
    have hpmm := wallLeTrans (wallLeJoinLeft _ _) hpmmi
    have hpm := wallLeTrans (wallLeJoinLeft _ _) hpmm
    have hp := wallLeTrans (wallLeJoinLeft _ _) hpm
    have hm := wallLeTrans (wallLeJoinLeft _ _) (wallLeTrans (wallLeJoinRight _ _) hpm)
    have hmins := wallLeTrans (wallLeJoinRight _ _) hpmm
    have hmajL := wallLeTrans (wallLeJoinRight _ _) hpre
    have hmaj := wallLeTrans (wallLeJoinLeft _ _) hmajL
    rw [wallOfAppList, wallOfListAppend] at hmaj
    have hfs := wallLeTrans (wallLeJoinRight _ _) (wallLeTrans (wallLeJoinRight _ _) hmaj)
    unfold iotaRhs
    rw [wallOfAppList, wallOfListAppend]
    have hrp : wallLe (wallOfTm sig (appList (.recTm tag recLvls) (params ++ [motive] ++ minors))) w := by
      rw [wallOfAppList, wallOfListAppend, wallOfListAppend]
      exact wallJoinLub (wallLeLi w) (wallJoinLub (wallJoinLub hp (wallJoinLub hm (wallLeLi w))) hmins)
    have hciLi := ((heLi tag d hd).2.2 c (getCtorDescMem hc)).1
    exact wallJoinLub (wallLeTrans (wallOfGetTmOrSort0Le sig minors ci) hmins)
      (wallJoinLub hfs (wallOfBuildIhsLe (recIndLvls d recLvls) hrp hp hfs 0 c.fields hciLi))
  | piDom _ ih =>
    exact wallJoinLub (ih hΓ (wallLeTrans (wallLeJoinLeft _ _) hw))
      (wallLeTrans (wallLeJoinRight _ _) hw)
  | piCod _ ih =>
    exact wallJoinLub (wallLeTrans (wallLeJoinLeft _ _) hw)
      (ih (.bind hΓ) (wallLeTrans (wallLeJoinRight _ _) hw))
  | lamDom _ ih =>
    exact wallJoinLub (ih hΓ (wallLeTrans (wallLeJoinLeft _ _) hw))
      (wallLeTrans (wallLeJoinRight _ _) hw)
  | lamBody _ ih =>
    exact wallJoinLub (wallLeTrans (wallLeJoinLeft _ _) hw)
      (ih (.bind hΓ) (wallLeTrans (wallLeJoinRight _ _) hw))
  | appFn _ ih =>
    exact wallJoinLub (ih hΓ (wallLeTrans (wallLeJoinLeft _ _) hw))
      (wallLeTrans (wallLeJoinRight _ _) hw)
  | appArg _ ih =>
    exact wallJoinLub (wallLeTrans (wallLeJoinLeft _ _) hw)
      (ih hΓ (wallLeTrans (wallLeJoinRight _ _) hw))
  | letTy _ ih =>
    exact wallJoinLub (ih hΓ (wallLeTrans (wallLeJoinLeft _ _) hw))
      (wallLeTrans (wallLeJoinRight _ _) hw)
  | letVal _ ih =>
    have hrest := wallLeTrans (wallLeJoinRight _ _) hw
    exact wallJoinLub (wallLeTrans (wallLeJoinLeft _ _) hw)
      (wallJoinLub (ih hΓ (wallLeTrans (wallLeJoinLeft _ _) hrest))
        (wallLeTrans (wallLeJoinRight _ _) hrest))
  | letBody _ ih =>
    have hrest := wallLeTrans (wallLeJoinRight _ _) hw
    have hv := wallLeTrans (wallLeJoinLeft _ _) hrest
    exact wallJoinLub (wallLeTrans (wallLeJoinLeft _ _) hw)
      (wallJoinLub hv (ih (.defn hΓ hv) (wallLeTrans (wallLeJoinRight _ _) hrest)))
  | fixTy _ ih =>
    have hrest := wallLeTrans (wallLeJoinRight _ _) hw
    exact wallJoinLub (wallLeTrans (wallLeJoinLeft _ _) hw)
      (wallJoinLub (ih hΓ (wallLeTrans (wallLeJoinLeft _ _) hrest))
        (wallLeTrans (wallLeJoinRight _ _) hrest))
  | fixBody _ ih =>
    have hrest := wallLeTrans (wallLeJoinRight _ _) hw
    exact wallJoinLub (wallLeTrans (wallLeJoinLeft _ _) hw)
      (wallJoinLub (wallLeTrans (wallLeJoinLeft _ _) hrest)
        (ih (.bind hΓ) (wallLeTrans (wallLeJoinRight _ _) hrest)))

/-! ### 5.7 Inversion Lemmas, Unconditional Type Validity (`dHasTypeValidType`), and Subject Reduction -/

/-- Reflexive-transitive chain of typed type-conversion steps (`DEqTm` at possibly distinct sorts). -/
inductive DTypeChain (env : DescIndEnv) (sig : DSig) (w : WallMask)
    (Γ : List DCtxEntry) : DTm → DTm → Prop where
  | refl (A : DTm) : DTypeChain env sig w Γ A A
  | step {A B C : DTm} {l : XingLevel} :
      DTypeChain env sig w Γ A B →
      DHasType env sig w Γ C (.sort l) →
      DEqTm env sig w Γ B C (.sort l) →
      DTypeChain env sig w Γ A C

theorem dTypeChainApply {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {t A B : DTm} (ht : DHasType env sig w Γ t A) :
    DTypeChain env sig w Γ A B → DHasType env sig w Γ t B
  | .refl _ => ht
  | .step hch hC hEq => .conv (dTypeChainApply ht hch) hC hEq

theorem dTypeChainApplyEq {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {t u A B : DTm} (ht : DEqTm env sig w Γ t u A) :
    DTypeChain env sig w Γ A B → DEqTm env sig w Γ t u B
  | .refl _ => ht
  | .step hch hC hEq => .conv (dTypeChainApplyEq ht hch) hC hEq

theorem dTypeChainTrans {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {A B C : DTm} (h1 : DTypeChain env sig w Γ A B) :
    DTypeChain env sig w Γ B C → DTypeChain env sig w Γ A C
  | .refl _ => h1
  | .step h2 hC hEq => .step (dTypeChainTrans h1 h2) hC hEq

theorem dTypeChainToErConv {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    {Γ : List DCtxEntry} {A B : DTm}
    (h : DTypeChain env sig w Γ A B) : ErConv env sig (eraseCtx Γ) (erase A) (erase B) := by
  induction h with
  | refl => exact .refl (erase A)
  | step _ _ hEq ih => exact .trans ih (deqTm_to_erConv hc he hEq)

theorem dTypeChainSortInj {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    {Γ : List DCtxEntry} {l₁ l₂ : XingLevel}
    (h : DTypeChain env sig w Γ (.sort l₁) (.sort l₂)) : LevelEq l₁ l₂ := by
  have ⟨_, _, h1, h2, hl⟩ := erConvChurchRosser hc he (dTypeChainToErConv hc he h)
  rw [erParStepsSortInv h1, erParStepsSortInv h2] at hl
  cases hl with
  | sort hle => exact hle

private theorem dVarInvAux {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {tm T : DTm} (h : DHasType env sig w Γ tm T) :
    ∀ {k : Nat}, tm = .var k → ∃ A, lookupTy Γ k = some A ∧ DTypeChain env sig w Γ A T :=
  match h with
  | .var hk => fun ht => by cases dVarIdxInj ht; exact ⟨_, hk, .refl _⟩
  | .conv ht0 hB hEq => fun ht =>
    let ⟨A, hk, hch⟩ := dVarInvAux ht0 ht
    ⟨A, hk, .step hch hB hEq⟩
  | .sort _ | .const _ _ _ _ _ _ | .ind _ _ _ _ _ | .pi _ _ | .lam _ _ | .app _ _
  | .letBind _ _ _ | .fix _ _ _ | .ctor _ _ _ _ _ _ _ _ | .recTm _ _ _ _ _ =>
    fun ht => nomatch ht

theorem dVarInv {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {k : Nat} {T : DTm}
    (h : DHasType env sig w Γ (.var k) T) :
    ∃ A, lookupTy Γ k = some A ∧ DTypeChain env sig w Γ A T :=
  dVarInvAux h rfl

private theorem dSortInvAux {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {tm T : DTm} (h : DHasType env sig w Γ tm T) :
    ∀ {l : XingLevel}, tm = .sort l → DTypeChain env sig w Γ (.sort (.succ l)) T :=
  match h with
  | .sort _ => fun ht => by cases dSortLvlInj ht; exact .refl _
  | .conv ht0 hB hEq => fun ht => .step (dSortInvAux ht0 ht) hB hEq
  | .var _ | .const _ _ _ _ _ _ | .ind _ _ _ _ _ | .pi _ _ | .lam _ _ | .app _ _
  | .letBind _ _ _ | .fix _ _ _ | .ctor _ _ _ _ _ _ _ _ | .recTm _ _ _ _ _ =>
    fun ht => nomatch ht

theorem dSortInv {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {l : XingLevel} {T : DTm}
    (h : DHasType env sig w Γ (.sort l) T) :
    DTypeChain env sig w Γ (.sort (.succ l)) T :=
  dSortInvAux h rfl

private def dGetConstId : DTm → Nat → Nat | .const id _, _ => id | _, d => d
private def dGetConstLvls : DTm → List XingLevel → List XingLevel | .const _ ls, _ => ls | _, d => d
private def dGetLamDom : DTm → DTm → DTm | .lam a _, _ => a | _, d => d
private def dGetLamBody : DTm → DTm → DTm | .lam _ b, _ => b | _, d => d
private def dGetLetTy : DTm → DTm → DTm | .letBind t _ _, _ => t | _, d => d
private def dGetLetVal : DTm → DTm → DTm | .letBind _ v _, _ => v | _, d => d
private def dGetLetBody : DTm → DTm → DTm | .letBind _ _ b, _ => b | _, d => d
private def dGetFixTy : DTm → DTm → DTm | .fix t _, _ => t | _, d => d
private def dGetFixBody : DTm → DTm → DTm | .fix _ b, _ => b | _, d => d

private theorem dConstIdInj {i₁ i₂ : Nat} {ls₁ ls₂ : List XingLevel}
    (h : DTm.const i₁ ls₁ = DTm.const i₂ ls₂) : i₁ = i₂ :=
  congrArg (fun t => dGetConstId t i₁) h
private theorem dConstLvlsInj {i₁ i₂ : Nat} {ls₁ ls₂ : List XingLevel}
    (h : DTm.const i₁ ls₁ = DTm.const i₂ ls₂) : ls₁ = ls₂ :=
  congrArg (fun t => dGetConstLvls t ls₁) h
private theorem dLamDomInj {a₁ a₂ b₁ b₂ : DTm} (h : DTm.lam a₁ b₁ = DTm.lam a₂ b₂) : a₁ = a₂ :=
  congrArg (fun t => dGetLamDom t a₁) h
private theorem dLamBodyInj {a₁ a₂ b₁ b₂ : DTm} (h : DTm.lam a₁ b₁ = DTm.lam a₂ b₂) : b₁ = b₂ :=
  congrArg (fun t => dGetLamBody t b₁) h
private theorem dLetTyInj {t₁ t₂ v₁ v₂ b₁ b₂ : DTm}
    (h : DTm.letBind t₁ v₁ b₁ = DTm.letBind t₂ v₂ b₂) : t₁ = t₂ :=
  congrArg (fun t => dGetLetTy t t₁) h
private theorem dLetValInj {t₁ t₂ v₁ v₂ b₁ b₂ : DTm}
    (h : DTm.letBind t₁ v₁ b₁ = DTm.letBind t₂ v₂ b₂) : v₁ = v₂ :=
  congrArg (fun t => dGetLetVal t v₁) h
private theorem dLetBodyInj {t₁ t₂ v₁ v₂ b₁ b₂ : DTm}
    (h : DTm.letBind t₁ v₁ b₁ = DTm.letBind t₂ v₂ b₂) : b₁ = b₂ :=
  congrArg (fun t => dGetLetBody t b₁) h
private theorem dFixTyInj {t₁ t₂ b₁ b₂ : DTm} (h : DTm.fix t₁ b₁ = DTm.fix t₂ b₂) : t₁ = t₂ :=
  congrArg (fun t => dGetFixTy t t₁) h
private theorem dFixBodyInj {t₁ t₂ b₁ b₂ : DTm} (h : DTm.fix t₁ b₁ = DTm.fix t₂ b₂) : b₁ = b₂ :=
  congrArg (fun t => dGetFixBody t b₁) h

private theorem dConstInvAux {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {tm T : DTm} (h : DHasType env sig w Γ tm T) :
    ∀ {id : Nat} {ls : List XingLevel}, tm = .const id ls →
      ∃ ty, sig.tyOf id = some ty ∧ ls.length = sig.arity id ∧ wallLe (sig.wallOf id) w ∧
        DTypeChain env sig w Γ (instUnivTm (levelAt ls) ty) T :=
  match h with
  | .const _ _ ty hty hlen hw => fun ht => by
    have hid := dConstIdInj ht; have hls := dConstLvlsInj ht
    subst hid; subst hls
    exact ⟨ty, hty, hlen, hw, .refl _⟩
  | .conv ht0 hB hEq => fun ht =>
    let ⟨ty, hty, hlen, hw, hch⟩ := dConstInvAux ht0 ht
    ⟨ty, hty, hlen, hw, .step hch hB hEq⟩
  | .var _ | .sort _ | .ind _ _ _ _ _ | .pi _ _ | .lam _ _ | .app _ _
  | .letBind _ _ _ | .fix _ _ _ | .ctor _ _ _ _ _ _ _ _ | .recTm _ _ _ _ _ =>
    fun ht => nomatch ht

theorem dConstInv {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {id : Nat} {ls : List XingLevel} {T : DTm}
    (h : DHasType env sig w Γ (.const id ls) T) :
    ∃ ty, sig.tyOf id = some ty ∧ ls.length = sig.arity id ∧ wallLe (sig.wallOf id) w ∧
      DTypeChain env sig w Γ (instUnivTm (levelAt ls) ty) T :=
  dConstInvAux h rfl

private theorem dPiInvAux {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {tm T : DTm} (h : DHasType env sig w Γ tm T) :
    ∀ {A B : DTm}, tm = .pi A B →
      ∃ l₁ l₂, DHasType env sig w Γ A (.sort l₁) ∧
        DHasType env sig w (.bind A :: Γ) B (.sort l₂) ∧
        DTypeChain env sig w Γ (.sort (.imax l₁ l₂)) T :=
  match h with
  | .pi hA hB => fun ht => by
    have h1 := dPiDomInj ht; have h2 := dPiCodInj ht
    subst h1; subst h2
    exact ⟨_, _, hA, hB, .refl _⟩
  | .conv ht0 hB hEq => fun ht =>
    let ⟨l₁, l₂, hA, hB', hch⟩ := dPiInvAux ht0 ht
    ⟨l₁, l₂, hA, hB', .step hch hB hEq⟩
  | .var _ | .sort _ | .const _ _ _ _ _ _ | .ind _ _ _ _ _ | .lam _ _ | .app _ _
  | .letBind _ _ _ | .fix _ _ _ | .ctor _ _ _ _ _ _ _ _ | .recTm _ _ _ _ _ =>
    fun ht => nomatch ht

theorem dPiInv {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {A B T : DTm}
    (h : DHasType env sig w Γ (.pi A B) T) :
    ∃ l₁ l₂, DHasType env sig w Γ A (.sort l₁) ∧
      DHasType env sig w (.bind A :: Γ) B (.sort l₂) ∧
      DTypeChain env sig w Γ (.sort (.imax l₁ l₂)) T :=
  dPiInvAux h rfl

private theorem dLamInvAux {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {tm T : DTm} (h : DHasType env sig w Γ tm T) :
    ∀ {A body : DTm}, tm = .lam A body →
      ∃ l B, DHasType env sig w Γ A (.sort l) ∧
        DHasType env sig w (.bind A :: Γ) body B ∧
        DTypeChain env sig w Γ (.pi A B) T :=
  match h with
  | .lam hA hb => fun ht => by
    have h1 := dLamDomInj ht; have h2 := dLamBodyInj ht
    subst h1; subst h2
    exact ⟨_, _, hA, hb, .refl _⟩
  | .conv ht0 hB hEq => fun ht =>
    let ⟨l, B, hA, hb, hch⟩ := dLamInvAux ht0 ht
    ⟨l, B, hA, hb, .step hch hB hEq⟩
  | .var _ | .sort _ | .const _ _ _ _ _ _ | .ind _ _ _ _ _ | .pi _ _ | .app _ _
  | .letBind _ _ _ | .fix _ _ _ | .ctor _ _ _ _ _ _ _ _ | .recTm _ _ _ _ _ =>
    fun ht => nomatch ht

theorem dLamInv {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {A body T : DTm}
    (h : DHasType env sig w Γ (.lam A body) T) :
    ∃ l B, DHasType env sig w Γ A (.sort l) ∧
      DHasType env sig w (.bind A :: Γ) body B ∧
      DTypeChain env sig w Γ (.pi A B) T :=
  dLamInvAux h rfl

private theorem dAppInvAux {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {tm T : DTm} (h : DHasType env sig w Γ tm T) :
    ∀ {fn arg : DTm}, tm = .app fn arg →
      ∃ A B, DHasType env sig w Γ fn (.pi A B) ∧
        DHasType env sig w Γ arg A ∧
        DTypeChain env sig w Γ (substTop arg B) T :=
  match h with
  | .app hf ha => fun ht => by
    have h1 := dAppFnInj ht; have h2 := dAppArgInj ht
    subst h1; subst h2
    exact ⟨_, _, hf, ha, .refl _⟩
  | .conv ht0 hB hEq => fun ht =>
    let ⟨A, B, hf, ha, hch⟩ := dAppInvAux ht0 ht
    ⟨A, B, hf, ha, .step hch hB hEq⟩
  | .var _ | .sort _ | .const _ _ _ _ _ _ | .ind _ _ _ _ _ | .pi _ _ | .lam _ _
  | .letBind _ _ _ | .fix _ _ _ | .ctor _ _ _ _ _ _ _ _ | .recTm _ _ _ _ _ =>
    fun ht => nomatch ht

theorem dAppInv {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {fn arg T : DTm}
    (h : DHasType env sig w Γ (.app fn arg) T) :
    ∃ A B, DHasType env sig w Γ fn (.pi A B) ∧
      DHasType env sig w Γ arg A ∧
      DTypeChain env sig w Γ (substTop arg B) T :=
  dAppInvAux h rfl

private theorem dLetInvAux {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {tm T : DTm} (h : DHasType env sig w Γ tm T) :
    ∀ {ty val body : DTm}, tm = .letBind ty val body →
      ∃ l B, DHasType env sig w Γ ty (.sort l) ∧
        DHasType env sig w Γ val ty ∧
        DHasType env sig w (.defn ty val :: Γ) body B ∧
        DTypeChain env sig w Γ (substTop val B) T :=
  match h with
  | .letBind hty hv hb => fun ht => by
    have h1 := dLetTyInj ht; have h2 := dLetValInj ht; have h3 := dLetBodyInj ht
    subst h1; subst h2; subst h3
    exact ⟨_, _, hty, hv, hb, .refl _⟩
  | .conv ht0 hB hEq => fun ht =>
    let ⟨l, B, hty, hv, hb, hch⟩ := dLetInvAux ht0 ht
    ⟨l, B, hty, hv, hb, .step hch hB hEq⟩
  | .var _ | .sort _ | .const _ _ _ _ _ _ | .ind _ _ _ _ _ | .pi _ _ | .lam _ _ | .app _ _
  | .fix _ _ _ | .ctor _ _ _ _ _ _ _ _ | .recTm _ _ _ _ _ =>
    fun ht => nomatch ht

theorem dLetInv {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {ty val body T : DTm}
    (h : DHasType env sig w Γ (.letBind ty val body) T) :
    ∃ l B, DHasType env sig w Γ ty (.sort l) ∧
      DHasType env sig w Γ val ty ∧
      DHasType env sig w (.defn ty val :: Γ) body B ∧
      DTypeChain env sig w Γ (substTop val B) T :=
  dLetInvAux h rfl

private theorem dFixInvAux {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {tm T : DTm} (h : DHasType env sig w Γ tm T) :
    ∀ {ty body : DTm}, tm = .fix ty body →
      ∃ l, w.yun = true ∧ DHasType env sig w Γ ty (.sort l) ∧
        DHasType env sig w (.bind ty :: Γ) body (shift 1 0 ty) ∧
        DTypeChain env sig w Γ ty T :=
  match h with
  | .fix hyun hty hb => fun ht => by
    have h1 := dFixTyInj ht; have h2 := dFixBodyInj ht
    subst h1; subst h2
    exact ⟨_, hyun, hty, hb, .refl _⟩
  | .conv ht0 hB hEq => fun ht =>
    let ⟨l, hyun, hty, hb, hch⟩ := dFixInvAux ht0 ht
    ⟨l, hyun, hty, hb, .step hch hB hEq⟩
  | .var _ | .sort _ | .const _ _ _ _ _ _ | .ind _ _ _ _ _ | .pi _ _ | .lam _ _ | .app _ _
  | .letBind _ _ _ | .ctor _ _ _ _ _ _ _ _ | .recTm _ _ _ _ _ =>
    fun ht => nomatch ht

theorem dFixInv {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {ty body T : DTm}
    (h : DHasType env sig w Γ (.fix ty body) T) :
    ∃ l, w.yun = true ∧ DHasType env sig w Γ ty (.sort l) ∧
      DHasType env sig w (.bind ty :: Γ) body (shift 1 0 ty) ∧
      DTypeChain env sig w Γ ty T :=
  dFixInvAux h rfl

/-- Type validity (regularity): every well-typed term in a well-formed context (`DCtxWf`),
    inductive environment (`DescEnvWf`, `DescEnvTypesWf`), and signature (`DescSigWf`,
    `DescSigDefsWf`) has a valid type living in some `Sort l`. -/
theorem dHasTypeValidType {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig) :
    ∀ {Γ : List DCtxEntry} {t T : DTm},
      DCtxWf env sig w Γ → DHasType env sig w Γ t T →
      ∃ l, DHasType env sig w Γ T (.sort l)
  | _, _, _, hΓ, .var hk => dLookupTyTyped he hs hΓ hk
  | _, _, _, _, .sort l => ⟨.succ (.succ l), .sort (.succ l)⟩
  | Γ, _, _, _, .const id ls ty hty _ hw =>
    let ⟨l, htyT⟩ := hsD.tyTyped id ty hty
    let hinst := dInstUnivPreservesTyping (levelAt ls) htyT
    let hw' := dWallMono hw hinst
    ⟨instLevel (levelAt ls) l,
      dWeakeningClosed he hs hw' Γ (instUnivClosed (levelAt ls) 0 ty (hs.closedTy id ty hty)) rfl⟩
  | Γ, _, _, _, .ind tag lvls d hd hlen =>
    let ⟨l, hty⟩ := heT.arityTyped tag d lvls hd hlen
    ⟨l, dWeakeningClosed he hs (dWallMono (wallLeLi w) hty) Γ (indArityClosed (he tag d hd) lvls) rfl⟩
  | _, _, _, _, .pi (l₁ := l₁) (l₂ := l₂) _ _ => ⟨.succ (.imax l₁ l₂), .sort (.imax l₁ l₂)⟩
  | _, _, _, hΓ, .lam hA hb =>
    let ⟨_, hB⟩ := dHasTypeValidType he heT hs hsD (.bind hΓ hA) hb
    ⟨_, .pi hA hB⟩
  | _, _, _, hΓ, .app hf ha =>
    let ⟨_, hPi⟩ := dHasTypeValidType he heT hs hsD hΓ hf
    let ⟨_, l₂, _, hB, _⟩ := dPiInv hPi
    ⟨l₂, dSubstTopPreservesTyping he hs hB ha⟩
  | _, _, _, hΓ, .letBind hty hv hb =>
    let ⟨lB, hB⟩ := dHasTypeValidType he heT hs hsD (.defn hΓ hty hv (dHasTypeWallBound hv)) hb
    ⟨lB, dSubstTopPreservesTypingDefn he hs hB hv⟩
  | _, _, _, _, .fix _ hty _ => ⟨_, hty⟩
  | Γ, _, _, _, .ctor tag ci lvls d c hd hc hlen =>
    let ⟨l, hty⟩ := heT.ctorTyped tag ci d c lvls hd hc hlen
    ⟨l, dWeakeningClosed he hs (dWallMono (wallLeLi w) hty) Γ (ctorTypeClosed (he tag d hd) hc lvls) rfl⟩
  | Γ, _, _, _, .recTm tag recLvls d hd hlen =>
    let ⟨l, hty⟩ := heT.recTyped tag d recLvls hd hlen
    ⟨l, dWeakeningClosed he hs (dWallMono (wallLeLi w) hty) Γ (recTypeClosed (he tag d hd) recLvls) rfl⟩
  | _, _, _, _, .conv _ hB _ => ⟨_, hB⟩

/-! #### Inductive/Constructor/Recursor Inversion, `DEqTm` Validity, and Type Uniqueness from `piInj` -/

private theorem dIndInvAux {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {tm T : DTm} (h : DHasType env sig w Γ tm T) :
    ∀ {tag : Nat} {lvls : List XingLevel}, tm = .ind tag lvls →
      ∃ d, env tag = some d ∧ lvls.length = d.univParams ∧ DTypeChain env sig w Γ (indArity d lvls) T :=
  match h with
  | .ind tag lvls d hd hlen => fun ht => by cases ht; exact ⟨d, hd, hlen, .refl _⟩
  | .conv ht0 hB hEq => fun ht =>
    let ⟨d, hd, hlen, hch⟩ := dIndInvAux ht0 ht
    ⟨d, hd, hlen, .step hch hB hEq⟩
  | .var _ | .sort _ | .const _ _ _ _ _ _ | .pi _ _ | .lam _ _ | .app _ _
  | .letBind _ _ _ | .fix _ _ _ | .ctor _ _ _ _ _ _ _ _ | .recTm _ _ _ _ _ =>
    fun ht => nomatch ht

theorem dIndInv {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {tag : Nat} {lvls : List XingLevel} {T : DTm}
    (h : DHasType env sig w Γ (.ind tag lvls) T) :
    ∃ d, env tag = some d ∧ lvls.length = d.univParams ∧ DTypeChain env sig w Γ (indArity d lvls) T :=
  dIndInvAux h rfl

private theorem dCtorInvAux {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {tm T : DTm} (h : DHasType env sig w Γ tm T) :
    ∀ {tag ci : Nat} {lvls : List XingLevel}, tm = .ctor tag ci lvls →
      ∃ d c, env tag = some d ∧ getCtorDesc d.ctors ci = some c ∧
        lvls.length = d.univParams ∧ DTypeChain env sig w Γ (ctorType tag d c lvls) T :=
  match h with
  | .ctor tag ci lvls d c hd hc hlen => fun ht => by cases ht; exact ⟨d, c, hd, hc, hlen, .refl _⟩
  | .conv ht0 hB hEq => fun ht =>
    let ⟨d, c, hd, hc, hlen, hch⟩ := dCtorInvAux ht0 ht
    ⟨d, c, hd, hc, hlen, .step hch hB hEq⟩
  | .var _ | .sort _ | .const _ _ _ _ _ _ | .ind _ _ _ _ _ | .pi _ _ | .lam _ _ | .app _ _
  | .letBind _ _ _ | .fix _ _ _ | .recTm _ _ _ _ _ =>
    fun ht => nomatch ht

theorem dCtorInv {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {tag ci : Nat} {lvls : List XingLevel} {T : DTm}
    (h : DHasType env sig w Γ (.ctor tag ci lvls) T) :
    ∃ d c, env tag = some d ∧ getCtorDesc d.ctors ci = some c ∧
      lvls.length = d.univParams ∧ DTypeChain env sig w Γ (ctorType tag d c lvls) T :=
  dCtorInvAux h rfl

private theorem dRecInvAux {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {tm T : DTm} (h : DHasType env sig w Γ tm T) :
    ∀ {tag : Nat} {lvls : List XingLevel}, tm = .recTm tag lvls →
      ∃ d, env tag = some d ∧ lvls.length = recLevelArity d ∧ DTypeChain env sig w Γ (recType tag d lvls) T :=
  match h with
  | .recTm tag lvls d hd hlen => fun ht => by cases ht; exact ⟨d, hd, hlen, .refl _⟩
  | .conv ht0 hB hEq => fun ht =>
    let ⟨d, hd, hlen, hch⟩ := dRecInvAux ht0 ht
    ⟨d, hd, hlen, .step hch hB hEq⟩
  | .var _ | .sort _ | .const _ _ _ _ _ _ | .ind _ _ _ _ _ | .pi _ _ | .lam _ _ | .app _ _
  | .letBind _ _ _ | .fix _ _ _ | .ctor _ _ _ _ _ _ _ _ =>
    fun ht => nomatch ht

theorem dRecInv {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {tag : Nat} {lvls : List XingLevel} {T : DTm}
    (h : DHasType env sig w Γ (.recTm tag lvls) T) :
    ∃ d, env tag = some d ∧ lvls.length = recLevelArity d ∧ DTypeChain env sig w Γ (recType tag d lvls) T :=
  dRecInvAux h rfl

/-- A `lam` term cannot be typed at a `sort` (even under typed function `η` and `fix`). -/
theorem dLamNotSort {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    {Γ : List DCtxEntry} {A b : DTm} {l : XingLevel}
    (h : DHasType env sig w Γ (.lam A b) (.sort l)) : False := by
  have ⟨_, _, _, _, hch⟩ := dLamInv h
  have ⟨_, _, h1, h2, hl⟩ := erConvChurchRosser hc he (dTypeChainToErConv hc he hch)
  have ⟨a', b', hc1, _, _⟩ := erParStepsPiInv h1
  rw [hc1, erParStepsSortInv h2] at hl
  cases hl

/-- Pointwise level-equal universe substitutions produce `DEqTm`-convertible instances of any
    well-typed term. -/
theorem dInstUnivLevelEq {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {sub₁ sub₂ : Nat → XingLevel} (hsub : ∀ k, LevelEq (sub₁ k) (sub₂ k)) :
    ∀ {Γ : List DCtxEntry} {t T : DTm},
      DHasType env sig w Γ t T →
      DEqTm env sig w (instUnivCtx sub₁ Γ) (instUnivTm sub₁ t) (instUnivTm sub₂ t) (instUnivTm sub₁ T)
  | Γ, _, _, .var hk => .refl (.var (lookupTyInstUniv sub₁ Γ _ _ hk))
  | _, _, _, .sort l => .sortLvl (instLevelEqCongr hsub l)
  | _, _, _, .const id ls ty hty hlen hw => by
    rw [instUnivTmLevelAt' sub₁ ls ty]
    exact .constLvl id ty hty ((listMapLen (instLevel sub₁) ls).trans hlen)
      (instLevelListEqCongr hsub ls) hw
  | _, _, _, .ind tag lvls d hd hlen => by
    rw [instUnivIndArity sub₁ d lvls]
    exact .indLvl tag d hd ((listMapLen (instLevel sub₁) lvls).trans hlen)
      (instLevelListEqCongr hsub lvls)
  | _, _, _, .ctor tag ci lvls d c hd hc hlen => by
    rw [instUnivCtorType sub₁ tag d c lvls]
    exact .ctorLvl tag ci d c hd hc ((listMapLen (instLevel sub₁) lvls).trans hlen)
      (instLevelListEqCongr hsub lvls)
  | _, _, _, .recTm tag recLvls d hd hlen => by
    rw [instUnivRecType sub₁ tag d recLvls]
    exact .recLvl tag d hd ((listMapLen (instLevel sub₁) recLvls).trans hlen)
      (instLevelListEqCongr hsub recLvls)
  | _, _, _, .pi hA hB => .piCong (dInstUnivLevelEq hsub hA) (dInstUnivLevelEq hsub hB)
  | _, _, _, .lam hA hb =>
    .lamCong (dInstUnivPreservesTyping sub₁ hA) (dInstUnivLevelEq hsub hA) (dInstUnivLevelEq hsub hb)
  | _, _, _, .app hf ha => by
    change DEqTm env sig w _ (.app _ _) (.app _ _) (instUnivTm sub₁ (substTop _ _))
    unfold substTop; rw [instUnivSubst]
    exact .appCong (dInstUnivLevelEq hsub hf) (dInstUnivLevelEq hsub ha)
  | _, _, _, .letBind hty hv hb => by
    change DEqTm env sig w _ (.letBind _ _ _) (.letBind _ _ _) (instUnivTm sub₁ (substTop _ _))
    unfold substTop; rw [instUnivSubst]
    exact .letCong (dInstUnivPreservesTyping sub₁ hty) (dInstUnivLevelEq hsub hty)
      (dInstUnivLevelEq hsub hv) (dInstUnivLevelEq hsub hb)
  | _, _, _, .fix hyun hty hb => by
    have ihb := dInstUnivLevelEq hsub hb
    change DEqTm env sig w _ _ _ (instUnivTm sub₁ (shift 1 0 _)) at ihb
    rw [instUnivShift] at ihb
    exact .fixCong hyun (dInstUnivPreservesTyping sub₁ hty) (dInstUnivLevelEq hsub hty) ihb
  | _, _, _, .conv ht hB hEq =>
    .conv (dInstUnivLevelEq hsub ht) (dInstUnivPreservesTyping sub₁ hB) (dInstUnivPreservesEq sub₁ hEq)

private def idParamLvlsFrom : Nat → Nat → List XingLevel
  | _, 0 => []
  | i, n + 1 => .param i :: idParamLvlsFrom (i + 1) n

private theorem idParamLvlsFromLen (i n : Nat) : (idParamLvlsFrom i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih (i + 1))

private theorem mapInstLevelIdParamFrom (ls : List XingLevel) :
    (idParamLvlsFrom 0 ls.length).map (instLevel (levelAt ls)) = ls := by
  have haux : ∀ (xs : List XingLevel) (sub : Nat → XingLevel) (i : Nat),
      (∀ k, k < xs.length → sub (i + k) = levelAt xs k) →
      (idParamLvlsFrom i xs.length).map (instLevel sub) = xs := by
    intro xs sub i h
    induction xs generalizing i with
    | nil => rfl
    | cons x xs ih =>
      change sub i :: (idParamLvlsFrom (i + 1) xs.length).map (instLevel sub) = x :: xs
      have h0 : sub i = x := by
        have := h 0 (Nat.zero_lt_succ _)
        rw [Nat.add_zero] at this; exact this
      have hrest := ih (i + 1) (fun k hk => by
        have := h (k + 1) (Nat.succ_lt_succ hk)
        have hidx : i + 1 + k = i + (k + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 k]
        rw [hidx]; exact this)
      rw [h0, hrest]
  exact haux ls (levelAt ls) 0 (fun _ _ => by rw [Nat.zero_add])

/-- Semantically equal universe level lists produce `DEqTm`-convertible inductive arities. -/
theorem dIndArityLevelEq {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (heT : DescEnvTypesWf env sig)
    {tag : Nat} {d : IndDesc} {ls₁ ls₂ : List XingLevel}
    (hd : env tag = some d) (hlen₁ : ls₁.length = d.univParams) (hll : LevelListEq ls₁ ls₂) :
    ∃ l, DHasType env sig w [] (indArity d ls₁) (.sort l) ∧
      DEqTm env sig w [] (indArity d ls₁) (indArity d ls₂) (.sort l) := by
  have hlenP : (idParamLvlsFrom 0 d.univParams).length = d.univParams := idParamLvlsFromLen 0 d.univParams
  have hlen₂ : ls₂.length = d.univParams := (levelListEqLen hll).symm.trans hlen₁
  have ⟨l0, h0⟩ := heT.arityTyped tag d (idParamLvlsFrom 0 d.univParams) hd hlenP
  have h1 := dInstUnivPreservesTyping (levelAt ls₁) h0
  have hEq := dInstUnivLevelEq (levelListEqAt hll) h0
  rw [instUnivIndArity, ← hlen₁, mapInstLevelIdParamFrom] at h1 hEq
  rw [instUnivIndArity, hlen₁, ← hlen₂, mapInstLevelIdParamFrom] at hEq
  exact ⟨instLevel (levelAt ls₁) l0, dWallMono (wallLeLi w) h1, dWallMonoEq (wallLeLi w) hEq⟩

/-- Semantically equal universe level lists produce `DEqTm`-convertible constructor types. -/
theorem dCtorTypeLevelEq {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (heT : DescEnvTypesWf env sig)
    {tag ci : Nat} {d : IndDesc} {c : CtorDesc} {ls₁ ls₂ : List XingLevel}
    (hd : env tag = some d) (hc : getCtorDesc d.ctors ci = some c)
    (hlen₁ : ls₁.length = d.univParams) (hll : LevelListEq ls₁ ls₂) :
    ∃ l, DHasType env sig w [] (ctorType tag d c ls₁) (.sort l) ∧
      DEqTm env sig w [] (ctorType tag d c ls₁) (ctorType tag d c ls₂) (.sort l) := by
  have hlenP : (idParamLvlsFrom 0 d.univParams).length = d.univParams := idParamLvlsFromLen 0 d.univParams
  have hlen₂ : ls₂.length = d.univParams := (levelListEqLen hll).symm.trans hlen₁
  have ⟨l0, h0⟩ := heT.ctorTyped tag ci d c (idParamLvlsFrom 0 d.univParams) hd hc hlenP
  have h1 := dInstUnivPreservesTyping (levelAt ls₁) h0
  have hEq := dInstUnivLevelEq (levelListEqAt hll) h0
  rw [instUnivCtorType, ← hlen₁, mapInstLevelIdParamFrom] at h1 hEq
  rw [instUnivCtorType, hlen₁, ← hlen₂, mapInstLevelIdParamFrom] at hEq
  exact ⟨instLevel (levelAt ls₁) l0, dWallMono (wallLeLi w) h1, dWallMonoEq (wallLeLi w) hEq⟩

/-- Semantically equal universe level lists produce `DEqTm`-convertible recursor types. -/
theorem dRecTypeLevelEq {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (heT : DescEnvTypesWf env sig)
    {tag : Nat} {d : IndDesc} {ls₁ ls₂ : List XingLevel}
    (hd : env tag = some d) (hlen₁ : ls₁.length = recLevelArity d) (hll : LevelListEq ls₁ ls₂) :
    ∃ l, DHasType env sig w [] (recType tag d ls₁) (.sort l) ∧
      DEqTm env sig w [] (recType tag d ls₁) (recType tag d ls₂) (.sort l) := by
  have hlenP : (idParamLvlsFrom 0 (recLevelArity d)).length = recLevelArity d := idParamLvlsFromLen 0 (recLevelArity d)
  have hlen₂ : ls₂.length = recLevelArity d := (levelListEqLen hll).symm.trans hlen₁
  have ⟨l0, h0⟩ := heT.recTyped tag d (idParamLvlsFrom 0 (recLevelArity d)) hd hlenP
  have h1 := dInstUnivPreservesTyping (levelAt ls₁) h0
  have hEq := dInstUnivLevelEq (levelListEqAt hll) h0
  rw [instUnivRecType, ← hlen₁, mapInstLevelIdParamFrom] at h1 hEq
  rw [instUnivRecType, hlen₁, ← hlen₂, mapInstLevelIdParamFrom] at hEq
  exact ⟨instLevel (levelAt ls₁) l0, dWallMono (wallLeLi w) h1, dWallMonoEq (wallLeLi w) hEq⟩

/-- Unconditional validity (both endpoints well-typed at the same type `T`) for `DEqTm`. -/
theorem dEqTmValid {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig) :
    ∀ {Γ : List DCtxEntry} {t u T : DTm},
      DCtxWf env sig w Γ → DEqTm env sig w Γ t u T →
      DHasType env sig w Γ t T ∧ DHasType env sig w Γ u T
  | _, _, _, _, _, .refl ht => ⟨ht, ht⟩
  | _, _, _, _, hΓ, .symm h =>
    let ⟨h1, h2⟩ := dEqTmValid he heT hs hsD hΓ h
    ⟨h2, h1⟩
  | _, _, _, _, hΓ, .trans h1 h2 =>
    ⟨(dEqTmValid he heT hs hsD hΓ h1).1, (dEqTmValid he heT hs hsD hΓ h2).2⟩
  | _, _, _, _, hΓ, .conv h hB hEq =>
    let ⟨h1, h2⟩ := dEqTmValid he heT hs hsD hΓ h
    ⟨.conv h1 hB hEq, .conv h2 hB hEq⟩
  | _, _, _, _, _, .beta hA hb ha =>
    ⟨.app (.lam hA hb) ha, dSubstTopPreservesTyping he hs hb ha⟩
  | _, _, _, _, _, .zeta hty hv hb =>
    ⟨.letBind hty hv hb, dSubstTopPreservesTypingDefn he hs hb hv⟩
  | _, _, _, _, hΓ, .deltaLocal hk hval =>
    ⟨.var hk, dLookupValTyped he hs hΓ hk hval⟩
  | Γ, _, _, _, _, .deltaConst id ls ty body hty hu hlen hw =>
    have hdef := unfoldOfSomeToDefOf hu
    have hb0 := dWallMono hw (dInstUnivPreservesTyping (levelAt ls) (hsD.defTyped id ty body hty hdef))
    ⟨.const id ls ty hty hlen hw,
     dWeakeningClosed he hs hb0 Γ
       (instUnivClosed (levelAt ls) 0 body (hs.closedDef id body hdef))
       (instUnivClosed (levelAt ls) 0 ty (hs.closedTy id ty hty))⟩
  | _, _, _, _, _, .iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL hR => ⟨hL, hR⟩
  | _, _, _, _, _, .eta (f := f) (A := A) (B := B) hA hf =>
    have hBody : DHasType env sig w (.bind A :: _) (.app (shift 1 0 f) (.var 0)) B := by
      have h := DHasType.app (dWeakeningHead (e := .bind A) he hs hf) (.var (k := 0) rfl)
      rwa [substTopShift11] at h
    ⟨.lam hA hBody, hf⟩
  | _, _, _, _, _, .sortLvl hl =>
    ⟨.sort _, .conv (.sort _) (.sort (.succ _)) (.symm (.sortLvl (levelEqSucc hl)))⟩
  | Γ, _, _, _, _, .constLvl (ls₁ := ls₁) (ls₂ := ls₂) id ty hty hlen₁ hll hw =>
    have hlen₂ : ls₂.length = sig.arity id := (levelListEqLen hll).symm.trans hlen₁
    have ⟨_, hty0⟩ := hsD.tyTyped id ty hty
    have hty1 := dWeakeningClosed he hs (dWallMono hw (dInstUnivPreservesTyping (levelAt ls₁) hty0)) Γ
      (instUnivClosed (levelAt ls₁) 0 ty (hs.closedTy id ty hty)) rfl
    have htyEq := dWeakeningClosedEq he hs (dWallMonoEq hw (dInstUnivLevelEq (levelListEqAt hll) hty0)) Γ
      (instUnivClosed (levelAt ls₁) 0 ty (hs.closedTy id ty hty))
      (instUnivClosed (levelAt ls₂) 0 ty (hs.closedTy id ty hty)) rfl
    ⟨.const id ls₁ ty hty hlen₁ hw,
     .conv (.const id ls₂ ty hty hlen₂ hw) hty1 (.symm htyEq)⟩
  | Γ, _, _, _, _, .indLvl (lvls₁ := ls₁) (lvls₂ := ls₂) tag d hd hlen₁ hll =>
    have hlen₂ : ls₂.length = d.univParams := (levelListEqLen hll).symm.trans hlen₁
    have ⟨_, hty0, hEq0⟩ := dIndArityLevelEq (w := w) heT hd hlen₁ hll
    have hty1 := dWeakeningClosed he hs hty0 Γ (indArityClosed (he tag d hd) ls₁) rfl
    have htyEq := dWeakeningClosedEq he hs hEq0 Γ
      (indArityClosed (he tag d hd) ls₁) (indArityClosed (he tag d hd) ls₂) rfl
    ⟨.ind tag ls₁ d hd hlen₁, .conv (.ind tag ls₂ d hd hlen₂) hty1 (.symm htyEq)⟩
  | Γ, _, _, _, _, .ctorLvl (lvls₁ := ls₁) (lvls₂ := ls₂) tag ci d c hd hc hlen₁ hll =>
    have hlen₂ : ls₂.length = d.univParams := (levelListEqLen hll).symm.trans hlen₁
    have ⟨_, hty0, hEq0⟩ := dCtorTypeLevelEq (w := w) heT hd hc hlen₁ hll
    have hty1 := dWeakeningClosed he hs hty0 Γ (ctorTypeClosed (he tag d hd) hc ls₁) rfl
    have htyEq := dWeakeningClosedEq he hs hEq0 Γ
      (ctorTypeClosed (he tag d hd) hc ls₁) (ctorTypeClosed (he tag d hd) hc ls₂) rfl
    ⟨.ctor tag ci ls₁ d c hd hc hlen₁, .conv (.ctor tag ci ls₂ d c hd hc hlen₂) hty1 (.symm htyEq)⟩
  | Γ, _, _, _, _, .recLvl (recLvls₁ := ls₁) (recLvls₂ := ls₂) tag d hd hlen₁ hll =>
    have hlen₂ : ls₂.length = recLevelArity d := (levelListEqLen hll).symm.trans hlen₁
    have ⟨_, hty0, hEq0⟩ := dRecTypeLevelEq (w := w) heT hd hlen₁ hll
    have hty1 := dWeakeningClosed he hs hty0 Γ (recTypeClosed (he tag d hd) ls₁) rfl
    have htyEq := dWeakeningClosedEq he hs hEq0 Γ
      (recTypeClosed (he tag d hd) ls₁) (recTypeClosed (he tag d hd) ls₂) rfl
    ⟨.recTm tag ls₁ d hd hlen₁, .conv (.recTm tag ls₂ d hd hlen₂) hty1 (.symm htyEq)⟩
  | _, _, _, _, hΓ, .piCong hA hB =>
    have ⟨hA1, hA2⟩ := dEqTmValid he heT hs hsD hΓ hA
    have ⟨hB1, hB2⟩ := dEqTmValid he heT hs hsD (.bind hΓ hA1) hB
    ⟨.pi hA1 hB1, .pi hA2 (dCtxConvBind he hs hA1 hA hB2)⟩
  | _, _, _, _, hΓ, .lamCong hA hEqA hb =>
    have ⟨_, hA2⟩ := dEqTmValid he heT hs hsD hΓ hEqA
    have ⟨hb1, hb2⟩ := dEqTmValid he heT hs hsD (.bind hΓ hA) hb
    have ⟨_, hBS⟩ := dHasTypeValidType he heT hs hsD (.bind hΓ hA) hb1
    ⟨.lam hA hb1,
     .conv (.lam hA2 (dCtxConvBind he hs hA hEqA hb2)) (.pi hA hBS) (.symm (.piCong hEqA (.refl hBS)))⟩
  | _, _, _, _, hΓ, .appCong hf ha =>
    have ⟨hf1, hf2⟩ := dEqTmValid he heT hs hsD hΓ hf
    have ⟨ha1, ha2⟩ := dEqTmValid he heT hs hsD hΓ ha
    have ⟨_, hPi⟩ := dHasTypeValidType he heT hs hsD hΓ hf1
    have ⟨_, _, hA, hB, _⟩ := dPiInv hPi
    ⟨.app hf1 ha1,
     .conv (.app hf2 ha2) (dSubstTopPreservesTyping he hs hB ha1) (.symm (dSubstEqTm hA hB ha1 ha2 ha))⟩
  | _, _, _, _, hΓ, .letCong hty hEqTy hv hb =>
    have ⟨_, hty2⟩ := dEqTmValid he heT hs hsD hΓ hEqTy
    have ⟨hv1, hv2⟩ := dEqTmValid he heT hs hsD hΓ hv
    have ⟨hb1, hb2⟩ := dEqTmValid he heT hs hsD (.defn hΓ hty hv1 (dHasTypeWallBound hv1)) hb
    have ⟨_, hBS⟩ := dHasTypeValidType he heT hs hsD (.defn hΓ hty hv1 (dHasTypeWallBound hv1)) hb1
    have hv2' : DHasType env sig w _ _ _ := .conv hv2 hty2 hEqTy
    have hBS' := dCtxConvDefn he hs hty hEqTy hv hBS
    have hTyEq : DEqTm env sig w _ (substTop _ _) (substTop _ _) (.sort _) :=
      .trans (.symm (.zeta hty hv1 hBS))
        (.trans (.letCong hty hEqTy hv (.refl hBS)) (.zeta hty2 hv2' hBS'))
    ⟨.letBind hty hv1 hb1,
     .conv (.letBind hty2 hv2' (dCtxConvDefn he hs hty hEqTy hv hb2))
       (dSubstTopPreservesTypingDefn he hs hBS hv1) (.symm hTyEq)⟩
  | _, _, _, _, hΓ, .fixCong hyun hty hEqTy hb =>
    have ⟨_, hty2⟩ := dEqTmValid he heT hs hsD hΓ hEqTy
    have ⟨hb1, hb2⟩ := dEqTmValid he heT hs hsD (.bind hΓ hty) hb
    have hb2' := DHasType.conv (dCtxConvBind he hs hty hEqTy hb2)
      (dWeakeningHead he hs hty2) (dWeakeningHeadEq he hs hEqTy)
    ⟨.fix hyun hty hb1, .conv (.fix hyun hty2 hb2') hty (.symm hEqTy)⟩

/-- Symmetry of `DTypeChain` under well-formed context and environment (unconditional). -/
theorem dTypeChainSymm {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    {Γ : List DCtxEntry} (hΓ : DCtxWf env sig w Γ)
    {A B : DTm} (h : DTypeChain env sig w Γ A B) : DTypeChain env sig w Γ B A := by
  induction h with
  | refl => exact .refl _
  | step _ _ hEq ih =>
    have ⟨hB, _⟩ := dEqTmValid he heT hs hsD hΓ hEq
    exact dTypeChainTrans (.step (.refl _) hB (.symm hEq)) ih

/-- Lifting a `DTypeChain` across a `Pi` codomain binder (unconditional). -/
theorem dTypeChainPiCod {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {A B₁ B₂ : DTm} {l₁ : XingLevel}
    (hA : DHasType env sig w Γ A (.sort l₁))
    (hch : DTypeChain env sig w (.bind A :: Γ) B₁ B₂) :
    DTypeChain env sig w Γ (.pi A B₁) (.pi A B₂) := by
  induction hch with
  | refl => exact .refl _
  | step _ hC hEq ih => exact .step ih (.pi hA hC) (.piCong (.refl hA) hEq)

/-- Lifting a `DTypeChain` across top-level `.bind` substitution (unconditional). -/
theorem dTypeChainSubstTop {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (hs : DescSigWf env sig)
    {Γ : List DCtxEntry} {A arg B₁ B₂ : DTm}
    (harg : DHasType env sig w Γ arg A)
    (hch : DTypeChain env sig w (.bind A :: Γ) B₁ B₂) :
    DTypeChain env sig w Γ (substTop arg B₁) (substTop arg B₂) := by
  induction hch with
  | refl => exact .refl _
  | step _ hC hEq ih =>
    exact .step ih (dSubstTopPreservesTyping he hs hC harg) (dSubstTopPreservesEq he hs hEq harg)

/-- Lifting a `DTypeChain` across top-level `.defn` substitution (unconditional). -/
theorem dTypeChainSubstTopDefn {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (hs : DescSigWf env sig)
    {Γ : List DCtxEntry} {ty val B₁ B₂ : DTm}
    (hv : DHasType env sig w Γ val ty)
    (hch : DTypeChain env sig w (.defn ty val :: Γ) B₁ B₂) :
    DTypeChain env sig w Γ (substTop val B₁) (substTop val B₂) := by
  induction hch with
  | refl => exact .refl _
  | step _ hC hEq ih =>
    exact .step ih (dSubstTopPreservesTypingDefn he hs hC hv) (dSubstTopPreservesEqDefn he hs hEq hv)

/-- Uniqueness of types up to `DTypeChain`, derived solely from typed Π-injectivity (`hpiInj`)
    plus the unconditional `dEqTmValid`, `dHasTypeValidType`, and `DTypeChain` closure lemmas. -/
theorem dTypeUniqOfPiInj {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    (hpiInj : ∀ {Γ : List DCtxEntry} {A₁ A₂ B₁ B₂ : DTm} {l₁ l₂ l₁' l₂' : XingLevel},
      DHasType env sig w Γ A₁ (.sort l₁) →
      DHasType env sig w (.bind A₁ :: Γ) B₁ (.sort l₂) →
      DHasType env sig w Γ A₂ (.sort l₁') →
      DHasType env sig w (.bind A₂ :: Γ) B₂ (.sort l₂') →
      DTypeChain env sig w Γ (.pi A₁ B₁) (.pi A₂ B₂) →
      LevelEq l₁ l₁' ∧ LevelEq l₂ l₂' ∧
      DEqTm env sig w Γ A₁ A₂ (.sort l₁) ∧
      DEqTm env sig w (.bind A₁ :: Γ) B₁ B₂ (.sort l₂)) :
    ∀ {Γ : List DCtxEntry} {t T₁ T₂ : DTm},
      DCtxWf env sig w Γ →
      DHasType env sig w Γ t T₁ →
      DHasType env sig w Γ t T₂ →
      DTypeChain env sig w Γ T₁ T₂
  | _, _, _, _, _, .var hk, h₂ =>
    let ⟨_, hk', hch⟩ := dVarInv h₂
    by rw [hk] at hk'; cases Option.some.inj hk'; exact hch
  | _, _, _, _, _, .sort _, h₂ => dSortInv h₂
  | _, _, _, _, _, .const _ _ _ hty _ _, h₂ =>
    let ⟨_, hty', _, _, hch⟩ := dConstInv h₂
    by rw [hty] at hty'; cases Option.some.inj hty'; exact hch
  | _, _, _, _, _, .ind _ _ _ hd _, h₂ =>
    let ⟨_, hd', _, hch⟩ := dIndInv h₂
    by rw [hd] at hd'; cases Option.some.inj hd'; exact hch
  | _, _, _, _, _, .ctor _ _ _ _ _ hd hc _, h₂ =>
    let ⟨_, _, hd', hc', _, hch⟩ := dCtorInv h₂
    by rw [hd] at hd'; cases Option.some.inj hd'; rw [hc] at hc'; cases Option.some.inj hc'; exact hch
  | _, _, _, _, _, .recTm _ _ _ hd _, h₂ =>
    let ⟨_, hd', _, hch⟩ := dRecInv h₂
    by rw [hd] at hd'; cases Option.some.inj hd'; exact hch
  | _, _, _, _, hΓ, .pi hA hB, h₂ =>
    let ⟨l₁', l₂', hA', hB', hch⟩ := dPiInv h₂
    have hl₁ := dTypeChainSortInj (descSigWfToUnfoldClosed hs) he
      (dTypeUniqOfPiInj he heT hs hsD hpiInj hΓ hA hA')
    have hl₂ := dTypeChainSortInj (descSigWfToUnfoldClosed hs) he
      (dTypeUniqOfPiInj he heT hs hsD hpiInj (.bind hΓ hA) hB hB')
    dTypeChainTrans
      (.step (.refl _) (.sort (.imax l₁' l₂')) (.symm (.sortLvl (levelEqSymm (levelEqImax hl₁ hl₂))))) hch
  | _, _, _, _, hΓ, .lam hA hb, h₂ =>
    let ⟨_, _, _, hb', hch⟩ := dLamInv h₂
    have hchB := dTypeUniqOfPiInj he heT hs hsD hpiInj (.bind hΓ hA) hb hb'
    dTypeChainTrans (dTypeChainPiCod hA hchB) hch
  | _, _, _, _, hΓ, .app hf ha, h₂ =>
    let ⟨_, _, hf', _, hch⟩ := dAppInv h₂
    have hchPi := dTypeUniqOfPiInj he heT hs hsD hpiInj hΓ hf hf'
    have ⟨_, hPi₁⟩ := dHasTypeValidType he heT hs hsD hΓ hf
    have ⟨_, hPi₂⟩ := dHasTypeValidType he heT hs hsD hΓ hf'
    have ⟨_, _, hA₁, hB₁, _⟩ := dPiInv hPi₁
    have ⟨_, _, hA₂, hB₂, _⟩ := dPiInv hPi₂
    have ⟨_, _, _, hEqB⟩ := hpiInj hA₁ hB₁ hA₂ hB₂ hchPi
    have ⟨_, hB₂'⟩ := dEqTmValid he heT hs hsD (.bind hΓ hA₁) hEqB
    dTypeChainTrans (dTypeChainSubstTop he hs ha (.step (.refl _) hB₂' hEqB)) hch
  | _, _, _, _, hΓ, .letBind hty hv hb, h₂ =>
    let ⟨_, _, _, _, hb', hch⟩ := dLetInv h₂
    have hchB := dTypeUniqOfPiInj he heT hs hsD hpiInj (.defn hΓ hty hv (dHasTypeWallBound hv)) hb hb'
    dTypeChainTrans (dTypeChainSubstTopDefn he hs hv hchB) hch
  | _, _, _, _, _, .fix _ _ _, h₂ =>
    let ⟨_, _, _, _, hch⟩ := dFixInv h₂
    hch
  | _, _, _, _, hΓ, .conv ht hB hEq, h₂ =>
    have hchA := dTypeUniqOfPiInj he heT hs hsD hpiInj hΓ ht h₂
    dTypeChainTrans (dTypeChainSymm he heT hs hsD hΓ (.step (.refl _) hB hEq)) hchA

/-- Same-term sort uniqueness derived solely from typed Π-injectivity (`hpiInj`). -/
theorem dSortUniqSameOfPiInj {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    (hpiInj : ∀ {Γ : List DCtxEntry} {A₁ A₂ B₁ B₂ : DTm} {l₁ l₂ l₁' l₂' : XingLevel},
      DHasType env sig w Γ A₁ (.sort l₁) →
      DHasType env sig w (.bind A₁ :: Γ) B₁ (.sort l₂) →
      DHasType env sig w Γ A₂ (.sort l₁') →
      DHasType env sig w (.bind A₂ :: Γ) B₂ (.sort l₂') →
      DTypeChain env sig w Γ (.pi A₁ B₁) (.pi A₂ B₂) →
      LevelEq l₁ l₁' ∧ LevelEq l₂ l₂' ∧
      DEqTm env sig w Γ A₁ A₂ (.sort l₁) ∧
      DEqTm env sig w (.bind A₁ :: Γ) B₁ B₂ (.sort l₂))
    {Γ : List DCtxEntry} {t : DTm} {l₁ l₂ : XingLevel}
    (hΓ : DCtxWf env sig w Γ)
    (h₁ : DHasType env sig w Γ t (.sort l₁))
    (h₂ : DHasType env sig w Γ t (.sort l₂)) :
    LevelEq l₁ l₂ :=
  dTypeChainSortInj (descSigWfToUnfoldClosed hs) he
    (dTypeUniqOfPiInj he heT hs hsD hpiInj hΓ h₁ h₂)

/-! #### Single-Redex Subject Reduction and Typed `ι`-Conversion on `DHasType` -/

/-- Subject reduction for local `let` (`ζ`) reduction on `DHasType` (under `DescEnvWf` and `DescSigWf`). -/
theorem dSubjectReductionZeta {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (hs : DescSigWf env sig)
    {Γ : List DCtxEntry} {ty val body T : DTm}
    (h : DHasType env sig w Γ (.letBind ty val body) T) :
    DHasType env sig w Γ (substTop val body) T ∧
    DEqTm env sig w Γ (.letBind ty val body) (substTop val body) T := by
  have ⟨_, _, hty, hv, hb, hch⟩ := dLetInv h
  exact ⟨dTypeChainApply (dSubstTopPreservesTypingDefn he hs hb hv) hch,
         dTypeChainApplyEq (.zeta hty hv hb) hch⟩

/-- Unconditional subject reduction for local `let` unfolding (`δ_local`) on `DHasType`. -/
theorem dSubjectReductionDeltaLocal {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (hs : DescSigWf env sig)
    {Γ : List DCtxEntry} {k : Nat} {v T : DTm}
    (hΓ : DCtxWf env sig w Γ)
    (h : DHasType env sig w Γ (.var k) T)
    (hval : lookupVal Γ k = some v) :
    DHasType env sig w Γ v T ∧ DEqTm env sig w Γ (.var k) v T := by
  have ⟨_, hk, hch⟩ := dVarInv h
  exact ⟨dTypeChainApply (dLookupValTyped he hs hΓ hk hval) hch,
         dTypeChainApplyEq (.deltaLocal hk hval) hch⟩

/-- Unconditional subject reduction for transparent global constant unfolding (`δ_const`) on `DHasType`. -/
theorem dSubjectReductionDeltaConst {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    {Γ : List DCtxEntry} {id : Nat} {ls : List XingLevel} {body T : DTm}
    (h : DHasType env sig w Γ (.const id ls) T)
    (hu : sig.unfoldOf id = some body) :
    DHasType env sig w Γ (instUnivTm (levelAt ls) body) T ∧
    DEqTm env sig w Γ (.const id ls) (instUnivTm (levelAt ls) body) T := by
  have ⟨ty, hty, hlen, hw, hch⟩ := dConstInv h
  have hdef := unfoldOfSomeToDefOf hu
  have hb0 := dWallMono hw (dInstUnivPreservesTyping (levelAt ls) (hsD.defTyped id ty body hty hdef))
  have hbΓ := dWeakeningClosed he hs hb0 Γ
    (instUnivClosed (levelAt ls) 0 body (hs.closedDef id body hdef))
    (instUnivClosed (levelAt ls) 0 ty (hs.closedTy id ty hty))
  exact ⟨dTypeChainApply hbΓ hch,
         dTypeChainApplyEq (.deltaConst id ls ty body hty hu hlen hw) hch⟩

/-- Unconditional subject reduction for a typed `β`-redex on `DHasType`. -/
theorem dSubjectReductionTypedBeta {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (hs : DescSigWf env sig)
    {Γ : List DCtxEntry} {A body arg B : DTm} {l : XingLevel}
    (hA : DHasType env sig w Γ A (.sort l))
    (hb : DHasType env sig w (.bind A :: Γ) body B)
    (ha : DHasType env sig w Γ arg A) :
    DHasType env sig w Γ (substTop arg body) (substTop arg B) ∧
    DEqTm env sig w Γ (.app (.lam A body) arg) (substTop arg body) (substTop arg B) :=
  ⟨dSubstTopPreservesTyping he hs hb ha, .beta hA hb ha⟩

/-- Typed `ι`-conversion witness on `DHasType`: given typing derivations for both the canonical
    `ι`-redex (`hL`) and its RHS (`hR`), pairs `hR` with the `DEqTm.iota` conversion proof.
    Note that `hR` is taken as a hypothesis; this lemma does not independently derive type
    preservation of `ι`-reduction from `hL` alone. -/
theorem dSubjectReductionTypedIota {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} (tag ci : Nat) (d : IndDesc) (c : CtorDesc)
    (recLvls : List XingLevel) (params : List DTm) (motive : DTm) (minors fields : List DTm)
    (hd : env tag = some d) (hc : getCtorDesc d.ctors ci = some c)
    (hr : recLvls.length = recLevelArity d) (hp : params.length = d.params.length)
    (hm : minors.length = d.ctors.length) (hf : fields.length = c.fields.length)
    (hL : DHasType env sig w Γ
      (appList (.recTm tag recLvls)
        (params ++ [motive] ++ minors ++
          instRetIndices (recIndLvls d recLvls) c params fields ++
          [appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields)]))
      (appList motive
        (instRetIndices (recIndLvls d recLvls) c params fields ++
          [appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields)])))
    (hR : DHasType env sig w Γ
      (iotaRhs tag ci d c recLvls params motive minors fields)
      (appList motive
        (instRetIndices (recIndLvls d recLvls) c params fields ++
          [appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields)]))) :
    DHasType env sig w Γ (iotaRhs tag ci d c recLvls params motive minors fields)
      (appList motive
        (instRetIndices (recIndLvls d recLvls) c params fields ++
          [appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields)])) ∧
    DEqTm env sig w Γ
      (appList (.recTm tag recLvls)
        (params ++ [motive] ++ minors ++
          instRetIndices (recIndLvls d recLvls) c params fields ++
          [appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields)]))
      (iotaRhs tag ci d c recLvls params motive minors fields)
      (appList motive
        (instRetIndices (recIndLvls d recLvls) c params fields ++
          [appList (.ctor tag ci (recIndLvls d recLvls)) (params ++ fields)])) :=
  ⟨hR, .iota tag ci d c recLvls params motive minors fields hd hc hr hp hm hf hL hR⟩

/-- Explicit typed `Pi` injectivity and untyped `ι`-preservation hypothesis for full subject
    reduction of arbitrary untyped `DStep` reductions on `DHasType`. Note that `iotaStep` assumes
    both typing and `DEqTm` preservation for untyped `ι`-reduction steps rather than deriving them. -/
structure DTypeInj (env : DescIndEnv) (sig : DSig) (w : WallMask) : Prop where
  piInj : ∀ Γ A₁ A₂ B₁ B₂ l₁ l₂ lB₁ lB₂,
    DHasType env sig w Γ A₁ (.sort l₁) →
    DHasType env sig w Γ A₂ (.sort l₂) →
    DHasType env sig w (.bind A₁ :: Γ) B₁ (.sort lB₁) →
    DHasType env sig w (.bind A₂ :: Γ) B₂ (.sort lB₂) →
    DTypeChain env sig w Γ (.pi A₁ B₁) (.pi A₂ B₂) →
    DEqTm env sig w Γ A₁ A₂ (.sort l₁) ∧
    DHasType env sig w Γ A₂ (.sort l₁) ∧
    (∀ arg, DHasType env sig w Γ arg A₁ → DHasType env sig w Γ arg A₂ →
      DTypeChain env sig w Γ (substTop arg B₁) (substTop arg B₂))
  iotaStep : ∀ Γ tag ci d c recLvls clvls params motive minors indices cparams fields T,
    env tag = some d → getCtorDesc d.ctors ci = some c →
    params.length = d.params.length → minors.length = d.ctors.length →
    indices.length = d.indices.length → cparams.length = d.params.length →
    fields.length = c.fields.length →
    DHasType env sig w Γ
      (appList (.recTm tag recLvls)
        (params ++ [motive] ++ minors ++ indices ++
          [appList (.ctor tag ci clvls) (cparams ++ fields)])) T →
    DHasType env sig w Γ (iotaRhs tag ci d c recLvls params motive minors fields) T ∧
    DEqTm env sig w Γ
      (appList (.recTm tag recLvls)
        (params ++ [motive] ++ minors ++ indices ++
          [appList (.ctor tag ci clvls) (cparams ++ fields)]))
      (iotaRhs tag ci d c recLvls params motive minors fields) T

/-- Full Subject Reduction (`dXingSubjectReduction`) for `DStep` (`β + ζ + ι + δ_local + δ_const`
    and all term congruences) on `DHasType`, simultaneously yielding `DEqTm env sig w Γ t u T`,
    under `DescEnvWf`, `DescEnvTypesWf`, `DescSigWf`, `DescSigDefsWf`, `DCtxWf`, and `DTypeInj`
    (whose `iotaStep` field assumes untyped `ι`-preservation). -/
theorem dXingSubjectReduction {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    (hinj : DTypeInj env sig w)
    {Γ : List DCtxEntry} {t u T : DTm}
    (hΓ : DCtxWf env sig w Γ) (ht : DHasType env sig w Γ t T) (hst : DStep env sig Γ t u) :
    DHasType env sig w Γ u T ∧ DEqTm env sig w Γ t u T := by
  induction hst generalizing T with
  | beta A body arg =>
    have ⟨A', B', hfn, harg, hch⟩ := dAppInv ht
    have ⟨lA, B, hA, hb, hchLam⟩ := dLamInv hfn
    have ⟨_, hPiA'B'⟩ := dHasTypeValidType he heT hs hsD hΓ hfn
    have ⟨lA', lB', hA', hB', _⟩ := dPiInv hPiA'B'
    have ⟨lB, hB⟩ := dHasTypeValidType he heT hs hsD (.bind hΓ hA) hb
    have ⟨hEqA, _, hSubCh⟩ := hinj.piInj _ A A' B B' lA lA' lB lB' hA hA' hB hB' hchLam
    have hargA : DHasType env sig w _ arg A := .conv harg hA (.symm hEqA)
    have hres : DHasType env sig w _ (substTop arg body) (substTop arg B) :=
      dSubstTopPreservesTyping he hs hb hargA
    have heqBeta : DEqTm env sig w _ (.app (.lam A body) arg) (substTop arg body) (substTop arg B) :=
      .beta hA hb hargA
    have hchAll := dTypeChainTrans (hSubCh arg hargA harg) hch
    exact ⟨dTypeChainApply hres hchAll, dTypeChainApplyEq heqBeta hchAll⟩
  | zeta _ _ _ => exact dSubjectReductionZeta he hs ht
  | deltaLocal _ _ hval => exact dSubjectReductionDeltaLocal he hs hΓ ht hval
  | deltaConst _ _ _ hu _ => exact dSubjectReductionDeltaConst he hs hsD ht hu
  | iota tag ci d c rl cl ps m mins idxs cps fs hd hc h1 h2 h3 h4 h5 =>
    exact hinj.iotaStep _ tag ci d c rl cl ps m mins idxs cps fs _ hd hc h1 h2 h3 h4 h5 ht
  | piDom _ ih =>
    have ⟨l₁, l₂, hA, hB, hch⟩ := dPiInv ht
    have ⟨hA', hEqA⟩ := ih hΓ hA
    have hB' := dCtxConvBind he hs hA hEqA hB
    exact ⟨dTypeChainApply (.pi hA' hB') hch, dTypeChainApplyEq (.piCong hEqA (.refl hB)) hch⟩
  | piCod _ ih =>
    have ⟨l₁, l₂, hA, hB, hch⟩ := dPiInv ht
    have ⟨hB', hEqB⟩ := ih (.bind hΓ hA) hB
    exact ⟨dTypeChainApply (.pi hA hB') hch, dTypeChainApplyEq (.piCong (.refl hA) hEqB) hch⟩
  | lamDom _ ih =>
    have ⟨l, B, hA, hb, hch⟩ := dLamInv ht
    have ⟨hA', hEqA⟩ := ih hΓ hA
    have hb' := dCtxConvBind he hs hA hEqA hb
    have ⟨lB, hB⟩ := dHasTypeValidType he heT hs hsD (.bind hΓ hA) hb
    have hPiAB : DHasType env sig w _ (.pi _ B) (.sort (.imax l lB)) := .pi hA hB
    have hLam' : DHasType env sig w _ (.lam _ _) (.pi _ B) :=
      .conv (.lam hA' hb') hPiAB (.symm (.piCong hEqA (.refl hB)))
    exact ⟨dTypeChainApply hLam' hch, dTypeChainApplyEq (.lamCong hA hEqA (.refl hb)) hch⟩
  | lamBody _ ih =>
    have ⟨l, B, hA, hb, hch⟩ := dLamInv ht
    have ⟨hb', hEqB⟩ := ih (.bind hΓ hA) hb
    exact ⟨dTypeChainApply (.lam hA hb') hch, dTypeChainApplyEq (.lamCong hA (.refl hA) hEqB) hch⟩
  | appFn _ ih =>
    have ⟨A, B, hf, ha, hch⟩ := dAppInv ht
    have ⟨hf', hEqF⟩ := ih hΓ hf
    exact ⟨dTypeChainApply (.app hf' ha) hch, dTypeChainApplyEq (.appCong hEqF (.refl ha)) hch⟩
  | appArg _ ih =>
    have ⟨A, B, hf, ha, hch⟩ := dAppInv ht
    have ⟨ha', hEqA⟩ := ih hΓ ha
    have ⟨_, hPi⟩ := dHasTypeValidType he heT hs hsD hΓ hf
    have ⟨_, l₂, hA, hB, _⟩ := dPiInv hPi
    have hSubA : DHasType env sig w _ (substTop _ B) (.sort l₂) :=
      dSubstTopPreservesTyping he hs hB ha
    have hSubEq := dSubstEqTm hA hB ha' ha (.symm hEqA)
    exact ⟨dTypeChainApply (.conv (.app hf ha') hSubA hSubEq) hch,
           dTypeChainApplyEq (.appCong (.refl hf) hEqA) hch⟩
  | letTy _ ih =>
    have ⟨l, B, hty, hv, hb, hch⟩ := dLetInv ht
    have ⟨hty', hEqTy⟩ := ih hΓ hty
    have hv' : DHasType env sig w _ _ _ := .conv hv hty' hEqTy
    have hb' := dCtxConvDefn he hs hty hEqTy (.refl hv) hb
    exact ⟨dTypeChainApply (.letBind hty' hv' hb') hch,
           dTypeChainApplyEq (.letCong hty hEqTy (.refl hv) (.refl hb)) hch⟩
  | letVal _ ih =>
    have ⟨l, B, hty, hv, hb, hch⟩ := dLetInv ht
    have ⟨hv', hEqV⟩ := ih hΓ hv
    have hb' := dCtxConvDefn he hs hty (.refl hty) hEqV hb
    have ⟨lB, hB⟩ := dHasTypeValidType he heT hs hsD (.defn hΓ hty hv (dHasTypeWallBound hv)) hb
    have hSubV : DHasType env sig w _ (substTop _ B) (.sort lB) :=
      dSubstTopPreservesTypingDefn he hs hB hv
    have hB' : DHasType env sig w (.defn _ _ :: _) B (.sort lB) :=
      dCtxConvDefn he hs hty (.refl hty) hEqV hB
    have hZ1 : DEqTm env sig w _ (.letBind _ _ B) (substTop _ B) (.sort lB) := .zeta hty hv hB
    have hZ2 : DEqTm env sig w _ (.letBind _ _ B) (substTop _ B) (.sort lB) := .zeta hty hv' hB'
    have hLC : DEqTm env sig w _ (.letBind _ _ B) (.letBind _ _ B) (.sort lB) :=
      .letCong hty (.refl hty) hEqV (.refl hB)
    have hSubEq : DEqTm env sig w _ (substTop _ B) (substTop _ B) (.sort lB) :=
      .trans (.symm hZ2) (.trans (.symm hLC) hZ1)
    exact ⟨dTypeChainApply (.conv (.letBind hty hv' hb') hSubV hSubEq) hch,
           dTypeChainApplyEq (.letCong hty (.refl hty) hEqV (.refl hb)) hch⟩
  | letBody _ ih =>
    have ⟨l, B, hty, hv, hb, hch⟩ := dLetInv ht
    have ⟨hb', hEqB⟩ := ih (.defn hΓ hty hv (dHasTypeWallBound hv)) hb
    exact ⟨dTypeChainApply (.letBind hty hv hb') hch,
           dTypeChainApplyEq (.letCong hty (.refl hty) (.refl hv) hEqB) hch⟩
  | fixTy _ ih =>
    have ⟨l, hyun, hty, hb, hch⟩ := dFixInv ht
    have ⟨hty', hEqTy⟩ := ih hΓ hty
    have hb1 : DHasType env sig w (.bind _ :: _) _ (shift 1 0 _) :=
      .conv hb (dWeakeningHead he hs hty') (dWeakeningHeadEq he hs hEqTy)
    have hb2 := dCtxConvBind he hs hty hEqTy hb1
    have hFix' : DHasType env sig w _ (.fix _ _) _ := .conv (.fix hyun hty' hb2) hty (.symm hEqTy)
    exact ⟨dTypeChainApply hFix' hch, dTypeChainApplyEq (.fixCong hyun hty hEqTy (.refl hb)) hch⟩
  | fixBody _ ih =>
    have ⟨l, hyun, hty, hb, hch⟩ := dFixInv ht
    have ⟨hb', hEqB⟩ := ih (.bind hΓ hty) hb
    exact ⟨dTypeChainApply (.fix hyun hty hb') hch,
           dTypeChainApplyEq (.fixCong hyun hty (.refl hty) hEqB) hch⟩

/-! ## 6. Concrete Non-Vacuous `wen-native` Typing and Boundary Witnesses -/

/-- Empty global signature (no declared constants). -/
def emptyDSig : DSig where
  arity := fun _ => 0
  tyOf := fun _ => none
  defOf := fun _ => none
  isHidden := fun _ => false
  wallOf := fun _ => WallMask.li

theorem emptyDSigWf (env : DescIndEnv) : DescSigWf env emptyDSig where
  closedTy := fun _ _ h => nomatch h
  closedDef := fun _ _ h => nomatch h
  univTy := fun _ _ h => nomatch h
  univDef := fun _ _ h => nomatch h
  wallBound := fun _ _ h => nomatch h
  declOrdered := ⟨fun n => n, fun _ _ h => by cases h with | inl h1 => cases h1 | inr h2 => cases h2⟩
  noAxiomLi := fun _ _ h => nomatch h
  fieldsConstSafe := fun _ _ _ _ _ => ⟨(fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩

theorem emptyDSigDefsWf (env : DescIndEnv) : DescSigDefsWf env emptyDSig where
  tyTyped := fun _ _ h => nomatch h
  defTyped := fun _ _ _ h => nomatch h

theorem wenCoreDescEnvWallLi (sig : DSig) : DescEnvWallLi wenCoreDescEnv sig := by
  intro tag d hd
  match tag with
  | 0 => cases Option.some.inj hd; exact ⟨trivial, trivial, fun _ hc => nomatch hc⟩
  | 1 =>
    cases Option.some.inj hd
    refine ⟨trivial, trivial, fun c hc => ?_⟩
    cases hc with
    | head => exact ⟨(fun _ hf => nomatch hf), rfl⟩
    | tail _ hc => cases hc
  | 2 =>
    cases Option.some.inj hd
    refine ⟨⟨rfl, rfl, trivial⟩, ⟨rfl, trivial⟩, fun c hc => ?_⟩
    cases hc with
    | head => exact ⟨(fun _ hf => nomatch hf), rfl⟩
    | tail _ hc => cases hc
  | 3 =>
    cases Option.some.inj hd
    refine ⟨trivial, trivial, fun c hc => ?_⟩
    cases hc with
    | head => exact ⟨(fun _ hf => nomatch hf), rfl⟩
    | tail _ hc =>
      cases hc with
      | head => exact ⟨(fun _ hf => nomatch hf), rfl⟩
      | tail _ hc => cases hc
  | 4 =>
    cases Option.some.inj hd
    refine ⟨trivial, trivial, fun c hc => ?_⟩
    cases hc with
    | head => exact ⟨(fun _ hf => nomatch hf), rfl⟩
    | tail _ hc =>
      cases hc with
      | head =>
        refine ⟨fun f hf => ?_, rfl⟩
        cases hf with | head => exact ⟨trivial, rfl⟩ | tail _ hf => cases hf
      | tail _ hc => cases hc
  | 5 =>
    cases Option.some.inj hd
    refine ⟨⟨rfl, rfl, trivial⟩, trivial, fun c hc => ?_⟩
    cases hc with
    | head =>
      refine ⟨fun f hf => ?_, rfl⟩
      cases hf with
      | head => rfl
      | tail _ hf => cases hf with | head => rfl | tail _ hf => cases hf
    | tail _ hc => cases hc
  | 6 =>
    cases Option.some.inj hd
    refine ⟨⟨rfl, rfl, trivial⟩, trivial, fun c hc => ?_⟩
    cases hc with
    | head =>
      refine ⟨fun f hf => ?_, rfl⟩
      cases hf with | head => rfl | tail _ hf => cases hf
    | tail _ hc =>
      cases hc with
      | head =>
        refine ⟨fun f hf => ?_, rfl⟩
        cases hf with | head => rfl | tail _ hf => cases hf
      | tail _ hc => cases hc
  | 7 =>
    cases Option.some.inj hd
    refine ⟨⟨rfl, rfl, trivial⟩, trivial, fun c hc => ?_⟩
    cases hc with
    | head =>
      refine ⟨fun f hf => ?_, rfl⟩
      cases hf with
      | head => rfl
      | tail _ hf => cases hf with | head => rfl | tail _ hf => cases hf
    | tail _ hc => cases hc
  | 8 =>
    cases Option.some.inj hd
    refine ⟨⟨rfl, rfl, trivial⟩, trivial, fun c hc => ?_⟩
    cases hc with
    | head =>
      refine ⟨fun f hf => ?_, rfl⟩
      cases hf with | head => rfl | tail _ hf => cases hf
    | tail _ hc =>
      cases hc with
      | head =>
        refine ⟨fun f hf => ?_, rfl⟩
        cases hf with | head => rfl | tail _ hf => cases hf
      | tail _ hc => cases hc
  | 9 =>
    cases Option.some.inj hd
    refine ⟨⟨rfl, rfl, trivial⟩, trivial, fun c hc => ?_⟩
    cases hc with
    | head =>
      refine ⟨fun f hf => ?_, rfl⟩
      cases hf with
      | head => rfl
      | tail _ hf => cases hf with | head => rfl | tail _ hf => cases hf
    | tail _ hc => cases hc
  | 10 =>
    cases Option.some.inj hd
    refine ⟨⟨rfl, rfl, trivial⟩, trivial, fun c hc => ?_⟩
    cases hc with
    | head =>
      refine ⟨fun f hf => ?_, rfl⟩
      cases hf with
      | head => rfl
      | tail _ hf => cases hf with | head => rfl | tail _ hf => cases hf
    | tail _ hc => cases hc
  | 11 =>
    cases Option.some.inj hd
    refine ⟨⟨rfl, trivial⟩, trivial, fun c hc => ?_⟩
    cases hc with
    | head => exact ⟨(fun _ hf => nomatch hf), rfl⟩
    | tail _ hc =>
      cases hc with
      | head =>
        refine ⟨fun f hf => ?_, rfl⟩
        cases hf with
        | head => rfl
        | tail _ hf => cases hf with | head => exact ⟨trivial, rfl⟩ | tail _ hf => cases hf
      | tail _ hc => cases hc
  | 12 =>
    cases Option.some.inj hd
    refine ⟨⟨rfl, rfl, rfl, trivial⟩, ⟨rfl, trivial⟩, fun c hc => ?_⟩
    cases hc with
    | head => exact ⟨(fun _ hf => nomatch hf), rfl⟩
    | tail _ hc =>
      cases hc with
      | head =>
        refine ⟨fun f hf => ?_, rfl⟩
        cases hf with
        | head => rfl
        | tail _ hf =>
          cases hf with
          | head => rfl
          | tail _ hf =>
            cases hf with
            | head => exact ⟨trivial, rfl⟩
            | tail _ hf => cases hf with | head => rfl | tail _ hf => cases hf
      | tail _ hc => cases hc
  | 13 =>
    cases Option.some.inj hd
    refine ⟨⟨rfl, rfl, rfl, trivial⟩, ⟨rfl, rfl, rfl, trivial⟩, fun c hc => ?_⟩
    cases hc with
    | head =>
      refine ⟨fun f hf => ?_, rfl⟩
      cases hf with | head => rfl | tail _ hf => cases hf
    | tail _ hc =>
      cases hc with
      | head =>
        refine ⟨fun f hf => ?_, rfl⟩
        cases hf with
        | head => rfl
        | tail _ hf =>
          cases hf with
          | head => rfl
          | tail _ hf =>
            cases hf with
            | head => rfl
            | tail _ hf =>
              cases hf with
              | head => rfl
              | tail _ hf =>
                cases hf with
                | head => rfl
                | tail _ hf =>
                  cases hf with
                  | head => rfl
                  | tail _ hf =>
                    cases hf with
                    | head => exact ⟨trivial, rfl⟩
                    | tail _ hf => cases hf
      | tail _ hc => cases hc
  | 14 =>
    cases Option.some.inj hd
    refine ⟨⟨rfl, trivial⟩, trivial, fun c hc => ?_⟩
    cases hc with
    | head =>
      refine ⟨fun f hf => ?_, rfl⟩
      cases hf with
      | head => rfl
      | tail _ hf =>
        cases hf with
        | head => rfl
        | tail _ hf =>
          cases hf with
          | head => rfl
          | tail _ hf =>
            cases hf with
            | head => rfl
            | tail _ hf =>
              cases hf with
              | head => rfl
              | tail _ hf =>
                cases hf with
                | head => rfl
                | tail _ hf =>
                  cases hf with
                  | head => rfl
                  | tail _ hf =>
                    cases hf with
                    | head => rfl
                    | tail _ hf =>
                      cases hf with
                      | head => rfl
                      | tail _ hf => cases hf
    | tail _ hc => cases hc
  | _ + 15 => cases hd

/-! ### 6.1 Concrete `Eq.symm`, `Eq.trans`, `Eq.subst`, and `Exists.elim` Derivations on `wenCoreDescEnv` -/

/-- Helper: `Eq [u] A a b : Prop` given `A : Sort u`, `a : A`, `b : A`. -/
private theorem dEqAppTyped {sig : DSig} {w : WallMask} {Γ : List DCtxEntry} {u : XingLevel}
    {A a b : DTm}
    (hA : DHasType wenCoreDescEnv sig w Γ A (.sort u))
    (ha : DHasType wenCoreDescEnv sig w Γ a A)
    (hb : DHasType wenCoreDescEnv sig w Γ b A) :
    DHasType wenCoreDescEnv sig w Γ (appList (.ind tagEq [u]) [A, a, b]) (.sort .zero) := by
  have hind : DHasType wenCoreDescEnv sig w Γ (.ind tagEq [u]) (indArity descEq [u]) :=
    .ind tagEq [u] descEq rfl rfl
  have h1 := DHasType.app hind hA
  have h2 := DHasType.app h1 ha
  change DHasType wenCoreDescEnv sig w Γ (appList (.ind tagEq [u]) [A, a])
    (.pi (substTop a (shift 1 0 A)) (.sort .zero)) at h2
  unfold substTop at h2; rw [substShift 0 a A] at h2
  exact DHasType.app h2 hb

/-- Helper: `Eq.refl [u] A a : Eq [u] A a a` given `A : Sort u`, `a : A`. -/
private theorem dEqReflTyped {sig : DSig} {w : WallMask} {Γ : List DCtxEntry} {u : XingLevel}
    {A a : DTm}
    (hA : DHasType wenCoreDescEnv sig w Γ A (.sort u))
    (ha : DHasType wenCoreDescEnv sig w Γ a A) :
    DHasType wenCoreDescEnv sig w Γ (appList (.ctor tagEq 0 [u]) [A, a])
      (appList (.ind tagEq [u]) [A, a, a]) := by
  have hctor : DHasType wenCoreDescEnv sig w Γ (.ctor tagEq 0 [u])
      (ctorType tagEq descEq { fields := [], retIndices := [.var 0] } [u]) :=
    .ctor tagEq 0 [u] descEq _ rfl rfl rfl
  have h1 := DHasType.app hctor hA
  have h2 := DHasType.app h1 ha
  -- `substTop a (substTop A (appList (ind tagEq [u]) [var 1, var 0, var 0]))` simplifies cleanly:
  change DHasType wenCoreDescEnv sig w Γ (appList (.ctor tagEq 0 [u]) [A, a])
    (appList (.ind tagEq [u]) [substTop a (shift 1 0 A), a, a]) at h2
  unfold substTop at h2; rw [substShift 0 a A] at h2
  exact h2

/-- Helper: `DEqTm` for 2-argument β-reduction `((λ x : A, λ h : E x, R x h) b p) ≡ R[b, p] : Sort ml`. -/
private theorem dBeta2 {env : DescIndEnv} {sig : DSig} {w : WallMask} {Γ : List DCtxEntry}
    {A E R b p : DTm} {lA lE ml : XingLevel}
    (hA : DHasType env sig w Γ A (.sort lA))
    (hE : DHasType env sig w (.bind A :: Γ) E (.sort lE))
    (hR : DHasType env sig w (.bind E :: .bind A :: Γ) R (.sort ml))
    (hb : DHasType env sig w Γ b A)
    (hp : DHasType env sig w Γ p (substTop b E))
    (he : DescEnvWf env) (hs : DescSigWf env sig) :
    DEqTm env sig w Γ
      (.app (.app (.lam A (.lam E R)) b) p)
      (substTop p (substAt 1 (shift 1 0 b) R)) (.sort ml) := by
  have hLam1 : DHasType env sig w (.bind A :: Γ) (.lam E R) (.pi E (.sort ml)) := .lam hE hR
  have hstep1 : DEqTm env sig w Γ (.app (.lam A (.lam E R)) b)
      (.lam (substTop b E) (substAt 1 (shift 1 0 b) R)) (.pi (substTop b E) (.sort ml)) :=
    .beta hA hLam1 hb
  have hApp1 : DEqTm env sig w Γ (.app (.app (.lam A (.lam E R)) b) p)
      (.app (.lam (substTop b E) (substAt 1 (shift 1 0 b) R)) p) (.sort ml) :=
    .appCong hstep1 (.refl hp)
  have hEb : DHasType env sig w Γ (substTop b E) (.sort lE) :=
    dSubstTopPreservesTyping he hs hE hb
  have hRb : DHasType env sig w (.bind (substTop b E) :: Γ) (substAt 1 (shift 1 0 b) R) (.sort ml) := by
    have hsub := dSubstPreservesTyping he hs (Δ := [.bind E]) hR hb
    change DHasType env sig w (.bind (substAt 0 (shift 0 0 b) E) :: Γ) (substAt 1 (shift 1 0 b) R) (.sort ml) at hsub
    rw [shiftZero] at hsub
    exact hsub
  have hstep2 : DEqTm env sig w Γ (.app (.lam (substTop b E) (substAt 1 (shift 1 0 b) R)) p)
      (substTop p (substAt 1 (shift 1 0 b) R)) (.sort ml) :=
    .beta hEb hRb hp
  exact .trans hApp1 hstep2

/-- `Eq.symm` term over `wenCoreDescEnv`:
    `λ (A : Sort u) (a b : A) (h : Eq [u] A a b), Eq.rec [0, u] A a (λ x _, Eq A x a) (Eq.refl A a) b h`. -/
def eqSymmTm (u : XingLevel) : DTm :=
  let eqRef := fun A a b => appList (.ind tagEq [u]) [A, a, b]
  let motive := .lam (.var 3) (.lam (eqRef (.var 4) (.var 3) (.var 0)) (eqRef (.var 5) (.var 1) (.var 4)))
  let refl := appList (.ctor tagEq 0 [u]) [.var 3, .var 2]
  .lam (.sort u) (.lam (.var 0) (.lam (.var 1) (.lam (eqRef (.var 2) (.var 1) (.var 0))
    (appList (.recTm tagEq [.zero, u]) [.var 3, .var 2, motive, refl, .var 1, .var 0]))))

/-- `Eq.symm` type: `Π (A : Sort u) (a b : A), Eq [u] A a b → Eq [u] A b a`. -/
def eqSymmTy (u : XingLevel) : DTm :=
  let eqRef := fun A a b => appList (.ind tagEq [u]) [A, a, b]
  .pi (.sort u) (.pi (.var 0) (.pi (.var 1) (.pi (eqRef (.var 2) (.var 1) (.var 0))
    (eqRef (.var 3) (.var 1) (.var 2)))))

/-- Concrete typing derivation for `Eq.symm` under `WallMask.li` in `wenCoreDescEnv`. -/
theorem eqSymmTyped (u : XingLevel) :
    DHasType wenCoreDescEnv emptyDSig WallMask.li [] (eqSymmTm u) (eqSymmTy u) := by
  have he := wenCoreDescEnvWf
  have hs := emptyDSigWf wenCoreDescEnv
  unfold eqSymmTm eqSymmTy
  refine .lam (.sort u) (.lam (.var rfl) (.lam (.var rfl) (.lam (l := .zero) ?_ ?_)))
  · exact dEqAppTyped (.var rfl) (.var rfl) (.var rfl)
  · let Γ₄ : List DCtxEntry :=
      [.bind (appList (.ind tagEq [u]) [.var 2, .var 1, .var 0]),
       .bind (.var 1), .bind (.var 0), .bind (.sort u)]
    let m : DTm := .lam (.var 3)
      (.lam (appList (.ind tagEq [u]) [.var 4, .var 3, .var 0])
        (appList (.ind tagEq [u]) [.var 5, .var 1, .var 4]))
    let refl : DTm := appList (.ctor tagEq 0 [u]) [.var 3, .var 2]
    have hA : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₄ (.var 3) (.sort u) := .var rfl
    have ha : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₄ (.var 2) (.var 3) := .var rfl
    have hb : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₄ (.var 1) (.var 3) := .var rfl
    have hh : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₄ (.var 0)
        (appList (.ind tagEq [u]) [.var 3, .var 2, .var 1]) := .var rfl
    have hE : DHasType wenCoreDescEnv emptyDSig WallMask.li (.bind (.var 3) :: Γ₄)
        (appList (.ind tagEq [u]) [.var 4, .var 3, .var 0]) (.sort .zero) :=
      dEqAppTyped (.var rfl) (.var rfl) (.var rfl)
    have hR : DHasType wenCoreDescEnv emptyDSig WallMask.li
        (.bind (appList (.ind tagEq [u]) [.var 4, .var 3, .var 0]) :: .bind (.var 3) :: Γ₄)
        (appList (.ind tagEq [u]) [.var 5, .var 1, .var 4]) (.sort .zero) :=
      dEqAppTyped (.var rfl) (.var rfl) (.var rfl)
    have hm : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₄ m
        (.pi (.var 3) (.pi (appList (.ind tagEq [u]) [.var 4, .var 3, .var 0]) (.sort .zero))) :=
      .lam hA (.lam hE hR)
    have hRefl : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₄ refl
        (appList (.ind tagEq [u]) [.var 3, .var 2, .var 2]) :=
      dEqReflTyped hA ha
    have hBetaRefl : DEqTm wenCoreDescEnv emptyDSig WallMask.li Γ₄
        (appList m [.var 2, refl]) (appList (.ind tagEq [u]) [.var 3, .var 2, .var 2]) (.sort .zero) :=
      dBeta2 hA hE hR ha hRefl he hs
    have hMaReflTy : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₄
        (appList m [.var 2, refl]) (.sort .zero) :=
      .app (.app hm ha) hRefl
    have hMin0 : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₄ refl (appList m [.var 2, refl]) :=
      .conv hRefl hMaReflTy (.symm hBetaRefl)
    have hRec : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₄
        (.recTm tagEq [.zero, u]) (recType tagEq descEq [.zero, u]) :=
      .recTm tagEq [.zero, u] descEq rfl rfl
    have hRecApp : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₄
        (appList (.recTm tagEq [.zero, u]) [.var 3, .var 2, m, refl, .var 1, .var 0])
        (appList m [.var 1, .var 0]) :=
      .app (.app (.app (.app (.app (.app hRec hA) ha) hm) hMin0) hb) hh
    have hBetaRes : DEqTm wenCoreDescEnv emptyDSig WallMask.li Γ₄
        (appList m [.var 1, .var 0]) (appList (.ind tagEq [u]) [.var 3, .var 1, .var 2]) (.sort .zero) :=
      dBeta2 hA hE hR hb hh he hs
    exact .conv hRecApp (dEqAppTyped hA hb ha) hBetaRes

/-- Indexed `ι`-reduction witness on `Eq.symm`: on `Eq.refl A a`, the recursor application inside
    `Eq.symm` reduces by `DEqTm.iota` to `Eq.refl A a`. -/
theorem eqSymmIota (u : XingLevel) :
    let Γ : List DCtxEntry := [.bind (.var 0), .bind (.sort u)]
    let m : DTm := .lam (.var 1)
      (.lam (appList (.ind tagEq [u]) [.var 2, .var 1, .var 0])
        (appList (.ind tagEq [u]) [.var 3, .var 1, .var 2]))
    let refl : DTm := appList (.ctor tagEq 0 [u]) [.var 1, .var 0]
    DEqTm wenCoreDescEnv emptyDSig WallMask.li Γ
      (appList (.recTm tagEq [.zero, u]) [.var 1, .var 0, m, refl, .var 0, refl])
      refl (appList (.ind tagEq [u]) [.var 1, .var 0, .var 0]) := by
  have he := wenCoreDescEnvWf
  have hs := emptyDSigWf wenCoreDescEnv
  let Γ : List DCtxEntry := [.bind (.var 0), .bind (.sort u)]
  let m : DTm := .lam (.var 1)
    (.lam (appList (.ind tagEq [u]) [.var 2, .var 1, .var 0])
      (appList (.ind tagEq [u]) [.var 3, .var 1, .var 2]))
  let refl : DTm := appList (.ctor tagEq 0 [u]) [.var 1, .var 0]
  have hA : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 1) (.sort u) := .var rfl
  have ha : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 0) (.var 1) := .var rfl
  have hE : DHasType wenCoreDescEnv emptyDSig WallMask.li (.bind (.var 1) :: Γ)
      (appList (.ind tagEq [u]) [.var 2, .var 1, .var 0]) (.sort .zero) :=
    dEqAppTyped (.var rfl) (.var rfl) (.var rfl)
  have hR : DHasType wenCoreDescEnv emptyDSig WallMask.li
      (.bind (appList (.ind tagEq [u]) [.var 2, .var 1, .var 0]) :: .bind (.var 1) :: Γ)
      (appList (.ind tagEq [u]) [.var 3, .var 1, .var 2]) (.sort .zero) :=
    dEqAppTyped (.var rfl) (.var rfl) (.var rfl)
  have hm : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ m
      (.pi (.var 1) (.pi (appList (.ind tagEq [u]) [.var 2, .var 1, .var 0]) (.sort .zero))) :=
    .lam hA (.lam hE hR)
  have hRefl : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ refl
      (appList (.ind tagEq [u]) [.var 1, .var 0, .var 0]) := dEqReflTyped hA ha
  have hBeta : DEqTm wenCoreDescEnv emptyDSig WallMask.li Γ
      (appList m [.var 0, refl]) (appList (.ind tagEq [u]) [.var 1, .var 0, .var 0]) (.sort .zero) :=
    dBeta2 hA hE hR ha hRefl he hs
  have hMin0 : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ refl (appList m [.var 0, refl]) :=
    .conv hRefl (.app (.app hm ha) hRefl) (.symm hBeta)
  have hRec : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ
      (.recTm tagEq [.zero, u]) (recType tagEq descEq [.zero, u]) :=
    .recTm tagEq [.zero, u] descEq rfl rfl
  have hL : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ
      (appList (.recTm tagEq [.zero, u]) [.var 1, .var 0, m, refl, .var 0, refl])
      (appList m [.var 0, refl]) :=
    .app (.app (.app (.app (.app (.app hRec hA) ha) hm) hMin0) ha) hRefl
  have hiota : DEqTm wenCoreDescEnv emptyDSig WallMask.li Γ
      (appList (.recTm tagEq [.zero, u]) [.var 1, .var 0, m, refl, .var 0, refl])
      refl (appList m [.var 0, refl]) :=
    .iota tagEq 0 descEq { fields := [], retIndices := [.var 0] } [.zero, u]
      [.var 1, .var 0] m [refl] [] rfl rfl rfl rfl rfl rfl hL hMin0
  exact .conv hiota (dEqAppTyped hA ha ha) hBeta

/-- `Eq.trans` term over `wenCoreDescEnv`. -/
def eqTransTm (u : XingLevel) : DTm :=
  let eqRef := fun A a b => appList (.ind tagEq [u]) [A, a, b]
  let motive := .lam (.var 5) (.lam (eqRef (.var 6) (.var 4) (.var 0)) (eqRef (.var 7) (.var 6) (.var 1)))
  .lam (.sort u) (.lam (.var 0) (.lam (.var 1) (.lam (.var 2)
    (.lam (eqRef (.var 3) (.var 2) (.var 1))
      (.lam (eqRef (.var 4) (.var 2) (.var 1))
        (appList (.recTm tagEq [.zero, u]) [.var 5, .var 3, motive, .var 1, .var 2, .var 0]))))))

/-- `Eq.trans` type: `Π (A : Sort u) (a b c : A), Eq [u] A a b → Eq [u] A b c → Eq [u] A a c`. -/
def eqTransTy (u : XingLevel) : DTm :=
  let eqRef := fun A a b => appList (.ind tagEq [u]) [A, a, b]
  .pi (.sort u) (.pi (.var 0) (.pi (.var 1) (.pi (.var 2)
    (.pi (eqRef (.var 3) (.var 2) (.var 1))
      (.pi (eqRef (.var 4) (.var 2) (.var 1))
        (eqRef (.var 5) (.var 4) (.var 2)))))))

/-- Concrete typing derivation for `Eq.trans` under `WallMask.li` in `wenCoreDescEnv`. -/
theorem eqTransTyped (u : XingLevel) :
    DHasType wenCoreDescEnv emptyDSig WallMask.li [] (eqTransTm u) (eqTransTy u) := by
  have he := wenCoreDescEnvWf
  have hs := emptyDSigWf wenCoreDescEnv
  unfold eqTransTm eqTransTy
  refine .lam (.sort u) (.lam (.var rfl) (.lam (.var rfl) (.lam (.var rfl)
    (.lam (l := .zero) ?_ (.lam (l := .zero) ?_ ?_)))))
  · exact dEqAppTyped (.var rfl) (.var rfl) (.var rfl)
  · exact dEqAppTyped (.var rfl) (.var rfl) (.var rfl)
  · let Γ₆ : List DCtxEntry :=
      [.bind (appList (.ind tagEq [u]) [.var 4, .var 2, .var 1]),
       .bind (appList (.ind tagEq [u]) [.var 3, .var 2, .var 1]),
       .bind (.var 2), .bind (.var 1), .bind (.var 0), .bind (.sort u)]
    let m : DTm := .lam (.var 5)
      (.lam (appList (.ind tagEq [u]) [.var 6, .var 4, .var 0])
        (appList (.ind tagEq [u]) [.var 7, .var 6, .var 1]))
    have hA : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₆ (.var 5) (.sort u) := .var rfl
    have ha : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₆ (.var 4) (.var 5) := .var rfl
    have hb : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₆ (.var 3) (.var 5) := .var rfl
    have hc : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₆ (.var 2) (.var 5) := .var rfl
    have hh1 : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₆ (.var 1)
        (appList (.ind tagEq [u]) [.var 5, .var 4, .var 3]) := .var rfl
    have hh2 : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₆ (.var 0)
        (appList (.ind tagEq [u]) [.var 5, .var 3, .var 2]) := .var rfl
    have hE : DHasType wenCoreDescEnv emptyDSig WallMask.li (.bind (.var 5) :: Γ₆)
        (appList (.ind tagEq [u]) [.var 6, .var 4, .var 0]) (.sort .zero) :=
      dEqAppTyped (.var rfl) (.var rfl) (.var rfl)
    have hR : DHasType wenCoreDescEnv emptyDSig WallMask.li
        (.bind (appList (.ind tagEq [u]) [.var 6, .var 4, .var 0]) :: .bind (.var 5) :: Γ₆)
        (appList (.ind tagEq [u]) [.var 7, .var 6, .var 1]) (.sort .zero) :=
      dEqAppTyped (.var rfl) (.var rfl) (.var rfl)
    have hm : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₆ m
        (.pi (.var 5) (.pi (appList (.ind tagEq [u]) [.var 6, .var 4, .var 0]) (.sort .zero))) :=
      .lam hA (.lam hE hR)
    have hReflB := dEqReflTyped hA hb
    have hBetaMin : DEqTm wenCoreDescEnv emptyDSig WallMask.li Γ₆
        (appList m [.var 3, appList (.ctor tagEq 0 [u]) [.var 5, .var 3]])
        (appList (.ind tagEq [u]) [.var 5, .var 4, .var 3]) (.sort .zero) :=
      dBeta2 hA hE hR hb hReflB he hs
    have hMin0 : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₆ (.var 1)
        (appList m [.var 3, appList (.ctor tagEq 0 [u]) [.var 5, .var 3]]) :=
      .conv hh1 (.app (.app hm hb) hReflB) (.symm hBetaMin)
    have hRec : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₆
        (.recTm tagEq [.zero, u]) (recType tagEq descEq [.zero, u]) :=
      .recTm tagEq [.zero, u] descEq rfl rfl
    have hRecApp : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₆
        (appList (.recTm tagEq [.zero, u]) [.var 5, .var 3, m, .var 1, .var 2, .var 0])
        (appList m [.var 2, .var 0]) :=
      .app (.app (.app (.app (.app (.app hRec hA) hb) hm) hMin0) hc) hh2
    have hBetaRes : DEqTm wenCoreDescEnv emptyDSig WallMask.li Γ₆
        (appList m [.var 2, .var 0]) (appList (.ind tagEq [u]) [.var 5, .var 4, .var 2]) (.sort .zero) :=
      dBeta2 hA hE hR hc hh2 he hs
    exact .conv hRecApp (dEqAppTyped hA ha hc) hBetaRes

/-- `Eq.subst` term over `wenCoreDescEnv`, exercising large elimination into arbitrary `Sort v`. -/
def eqSubstTm (u v : XingLevel) : DTm :=
  let eqRef := fun A a b => appList (.ind tagEq [u]) [A, a, b]
  let motive := .lam (.var 5) (.lam (eqRef (.var 6) (.var 4) (.var 0)) (.app (.var 6) (.var 1)))
  .lam (.sort u) (.lam (.pi (.var 0) (.sort v)) (.lam (.var 1) (.lam (.var 2)
    (.lam (eqRef (.var 3) (.var 1) (.var 0))
      (.lam (.app (.var 3) (.var 2))
        (appList (.recTm tagEq [v, u]) [.var 5, .var 3, motive, .var 0, .var 2, .var 1]))))))

/-- `Eq.subst` type: `Π (A : Sort u) (P : A → Sort v) (a b : A), Eq [u] A a b → P a → P b`. -/
def eqSubstTy (u v : XingLevel) : DTm :=
  let eqRef := fun A a b => appList (.ind tagEq [u]) [A, a, b]
  .pi (.sort u) (.pi (.pi (.var 0) (.sort v)) (.pi (.var 1) (.pi (.var 2)
    (.pi (eqRef (.var 3) (.var 1) (.var 0))
      (.pi (.app (.var 3) (.var 2))
        (.app (.var 4) (.var 2)))))))

/-- Concrete large-elimination typing derivation for `Eq.subst` under `WallMask.li`. -/
theorem eqSubstTyped (u v : XingLevel) :
    DHasType wenCoreDescEnv emptyDSig WallMask.li [] (eqSubstTm u v) (eqSubstTy u v) := by
  have he := wenCoreDescEnvWf
  have hs := emptyDSigWf wenCoreDescEnv
  unfold eqSubstTm eqSubstTy
  refine .lam (.sort u) (.lam (.pi (.var rfl) (.sort v)) (.lam (.var rfl) (.lam (.var rfl)
    (.lam (l := .zero) ?_ (.lam (l := v) ?_ ?_)))))
  · exact dEqAppTyped (.var rfl) (.var rfl) (.var rfl)
  · have hP5 : DHasType wenCoreDescEnv emptyDSig WallMask.li
        [.bind (appList (.ind tagEq [u]) [.var 3, .var 1, .var 0]),
         .bind (.var 2), .bind (.var 1), .bind (.pi (.var 0) (.sort v)), .bind (.sort u)]
        (.var 3) (.pi (.var 4) (.sort v)) := .var rfl
    exact .app hP5 (.var rfl)
  · let Γ₆ : List DCtxEntry :=
      [.bind (.app (.var 3) (.var 2)),
       .bind (appList (.ind tagEq [u]) [.var 3, .var 1, .var 0]),
       .bind (.var 2), .bind (.var 1),
       .bind (.pi (.var 0) (.sort v)), .bind (.sort u)]
    let m : DTm := .lam (.var 5)
      (.lam (appList (.ind tagEq [u]) [.var 6, .var 4, .var 0]) (.app (.var 6) (.var 1)))
    have hA : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₆ (.var 5) (.sort u) := .var rfl
    have hP : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₆ (.var 4) (.pi (.var 5) (.sort v)) := .var rfl
    have ha : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₆ (.var 3) (.var 5) := .var rfl
    have hb : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₆ (.var 2) (.var 5) := .var rfl
    have hh : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₆ (.var 1)
        (appList (.ind tagEq [u]) [.var 5, .var 3, .var 2]) := .var rfl
    have hpa : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₆ (.var 0) (.app (.var 4) (.var 3)) := .var rfl
    have hE : DHasType wenCoreDescEnv emptyDSig WallMask.li (.bind (.var 5) :: Γ₆)
        (appList (.ind tagEq [u]) [.var 6, .var 4, .var 0]) (.sort .zero) :=
      dEqAppTyped (.var rfl) (.var rfl) (.var rfl)
    have hR : DHasType wenCoreDescEnv emptyDSig WallMask.li
        (.bind (appList (.ind tagEq [u]) [.var 6, .var 4, .var 0]) :: .bind (.var 5) :: Γ₆)
        (.app (.var 6) (.var 1)) (.sort v) :=
      .app (A := .var 7) (B := .sort v) (.var rfl) (.var rfl)
    have hm : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₆ m
        (.pi (.var 5) (.pi (appList (.ind tagEq [u]) [.var 6, .var 4, .var 0]) (.sort v))) :=
      .lam hA (.lam hE hR)
    have hReflA := dEqReflTyped hA ha
    have hBetaMin : DEqTm wenCoreDescEnv emptyDSig WallMask.li Γ₆
        (appList m [.var 3, appList (.ctor tagEq 0 [u]) [.var 5, .var 3]])
        (.app (.var 4) (.var 3)) (.sort v) :=
      dBeta2 hA hE hR ha hReflA he hs
    have hMin0 : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₆ (.var 0)
        (appList m [.var 3, appList (.ctor tagEq 0 [u]) [.var 5, .var 3]]) :=
      .conv hpa (.app (.app hm ha) hReflA) (.symm hBetaMin)
    have hRec : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₆
        (.recTm tagEq [v, u]) (recType tagEq descEq [v, u]) :=
      .recTm tagEq [v, u] descEq rfl rfl
    have hRecApp : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₆
        (appList (.recTm tagEq [v, u]) [.var 5, .var 3, m, .var 0, .var 2, .var 1])
        (appList m [.var 2, .var 1]) :=
      .app (.app (.app (.app (.app (.app hRec hA) ha) hm) hMin0) hb) hh
    have hBetaRes : DEqTm wenCoreDescEnv emptyDSig WallMask.li Γ₆
        (appList m [.var 2, .var 1]) (.app (.var 4) (.var 2)) (.sort v) :=
      dBeta2 hA hE hR hb hh he hs
    exact .conv hRecApp (.app hP hb) hBetaRes

/-- Indexed `ι`-reduction witness on `Eq.subst`: substituting along `Eq.refl A a` returns `pa`. -/
theorem eqSubstIota (u v : XingLevel) :
    let Γ : List DCtxEntry :=
      [.bind (.app (.var 1) (.var 0)), .bind (.var 1), .bind (.pi (.var 0) (.sort v)), .bind (.sort u)]
    let m : DTm := .lam (.var 3)
      (.lam (appList (.ind tagEq [u]) [.var 4, .var 2, .var 0]) (.app (.var 4) (.var 1)))
    let refl : DTm := appList (.ctor tagEq 0 [u]) [.var 3, .var 1]
    DEqTm wenCoreDescEnv emptyDSig WallMask.li Γ
      (appList (.recTm tagEq [v, u]) [.var 3, .var 1, m, .var 0, .var 1, refl])
      (.var 0) (.app (.var 2) (.var 1)) := by
  have he := wenCoreDescEnvWf
  have hs := emptyDSigWf wenCoreDescEnv
  let Γ : List DCtxEntry :=
    [.bind (.app (.var 1) (.var 0)), .bind (.var 1), .bind (.pi (.var 0) (.sort v)), .bind (.sort u)]
  let m : DTm := .lam (.var 3)
    (.lam (appList (.ind tagEq [u]) [.var 4, .var 2, .var 0]) (.app (.var 4) (.var 1)))
  let refl : DTm := appList (.ctor tagEq 0 [u]) [.var 3, .var 1]
  have hA : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 3) (.sort u) := .var rfl
  have hP : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 2) (.pi (.var 3) (.sort v)) := .var rfl
  have ha : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 1) (.var 3) := .var rfl
  have hpa : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 0) (.app (.var 2) (.var 1)) := .var rfl
  have hE : DHasType wenCoreDescEnv emptyDSig WallMask.li (.bind (.var 3) :: Γ)
      (appList (.ind tagEq [u]) [.var 4, .var 2, .var 0]) (.sort .zero) :=
    dEqAppTyped (.var rfl) (.var rfl) (.var rfl)
  have hR : DHasType wenCoreDescEnv emptyDSig WallMask.li
      (.bind (appList (.ind tagEq [u]) [.var 4, .var 2, .var 0]) :: .bind (.var 3) :: Γ)
      (.app (.var 4) (.var 1)) (.sort v) :=
    .app (A := .var 5) (B := .sort v) (.var rfl) (.var rfl)
  have hm : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ m
      (.pi (.var 3) (.pi (appList (.ind tagEq [u]) [.var 4, .var 2, .var 0]) (.sort v))) :=
    .lam hA (.lam hE hR)
  have hRefl := dEqReflTyped hA ha
  have hBeta : DEqTm wenCoreDescEnv emptyDSig WallMask.li Γ
      (appList m [.var 1, refl]) (.app (.var 2) (.var 1)) (.sort v) :=
    dBeta2 hA hE hR ha hRefl he hs
  have hMin0 : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ (.var 0) (appList m [.var 1, refl]) :=
    .conv hpa (.app (.app hm ha) hRefl) (.symm hBeta)
  have hRec : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ
      (.recTm tagEq [v, u]) (recType tagEq descEq [v, u]) :=
    .recTm tagEq [v, u] descEq rfl rfl
  have hL : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ
      (appList (.recTm tagEq [v, u]) [.var 3, .var 1, m, .var 0, .var 1, refl])
      (appList m [.var 1, refl]) :=
    .app (.app (.app (.app (.app (.app hRec hA) ha) hm) hMin0) ha) hRefl
  have hiota : DEqTm wenCoreDescEnv emptyDSig WallMask.li Γ
      (appList (.recTm tagEq [v, u]) [.var 3, .var 1, m, .var 0, .var 1, refl])
      (.var 0) (appList m [.var 1, refl]) :=
    .iota tagEq 0 descEq { fields := [], retIndices := [.var 0] } [v, u]
      [.var 3, .var 1] m [.var 0] [] rfl rfl rfl rfl rfl rfl hL hMin0
  exact .conv hiota (.app hP ha) hBeta

/-- `Exists.elim` term over `wenCoreDescEnv` (`descExists` with `largeElim = false`). -/
def existsElimTm (u : XingLevel) : DTm :=
  let exTy := fun A P => appList (.ind tagExists [u]) [A, P]
  let motive := .lam (exTy (.var 4) (.var 3)) (.var 3)
  let min0 := .lam (.var 4) (.lam (.app (.var 4) (.var 0)) (.app (.app (.var 3) (.var 1)) (.var 0)))
  .lam (.sort u) (.lam (.pi (.var 0) (.sort .zero)) (.lam (.sort .zero)
    (.lam (.pi (.var 2) (.pi (.app (.var 2) (.var 0)) (.var 2)))
      (.lam (exTy (.var 3) (.var 2))
        (appList (.recTm tagExists [u]) [.var 4, .var 3, motive, min0, .var 0])))))

/-- `Exists.elim` type: `Π (A : Sort u) (P : A → Prop) (Q : Prop), (Π x, P x → Q) → Exists [u] A P → Q`. -/
def existsElimTy (u : XingLevel) : DTm :=
  let exTy := fun A P => appList (.ind tagExists [u]) [A, P]
  .pi (.sort u) (.pi (.pi (.var 0) (.sort .zero)) (.pi (.sort .zero)
    (.pi (.pi (.var 2) (.pi (.app (.var 2) (.var 0)) (.var 2)))
      (.pi (exTy (.var 3) (.var 2)) (.var 2)))))

private theorem dExistsAppTyped {sig : DSig} {w : WallMask} {Γ : List DCtxEntry} {u : XingLevel}
    {A P : DTm}
    (hA : DHasType wenCoreDescEnv sig w Γ A (.sort u))
    (hP : DHasType wenCoreDescEnv sig w Γ P (.pi A (.sort .zero))) :
    DHasType wenCoreDescEnv sig w Γ (appList (.ind tagExists [u]) [A, P]) (.sort .zero) := by
  have hind : DHasType wenCoreDescEnv sig w Γ (.ind tagExists [u]) (indArity descExists [u]) :=
    .ind tagExists [u] descExists rfl rfl
  exact .app (.app hind hA) hP

/-- Concrete typing derivation for `Exists.elim` under `WallMask.li` in `wenCoreDescEnv`. -/
theorem existsElimTyped (u : XingLevel) :
    DHasType wenCoreDescEnv emptyDSig WallMask.li [] (existsElimTm u) (existsElimTy u) := by
  unfold existsElimTm existsElimTy
  refine .lam (.sort u) (.lam (.pi (.var rfl) (.sort .zero)) (.lam (.sort .zero)
    (.lam (.pi (.var rfl) (.pi (.app (A := .var 3) (B := .sort .zero) (.var rfl) (.var rfl)) (.var rfl)))
      (.lam (l := .zero) ?_ ?_))))
  · exact dExistsAppTyped (.var rfl) (.var rfl)
  · let Γ₅ : List DCtxEntry :=
      [.bind (appList (.ind tagExists [u]) [.var 3, .var 2]),
       .bind (.pi (.var 2) (.pi (.app (.var 2) (.var 0)) (.var 2))),
       .bind (.sort .zero), .bind (.pi (.var 0) (.sort .zero)), .bind (.sort u)]
    let exTy : DTm := appList (.ind tagExists [u]) [.var 4, .var 3]
    let m : DTm := .lam exTy (.var 3)
    let min0 : DTm := .lam (.var 4) (.lam (.app (.var 4) (.var 0)) (.app (.app (.var 3) (.var 1)) (.var 0)))
    have hA : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₅ (.var 4) (.sort u) := .var rfl
    have hP : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₅ (.var 3) (.pi (.var 4) (.sort .zero)) := .var rfl
    have hQ : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₅ (.var 2) (.sort .zero) := .var rfl
    have hExTy : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₅ exTy (.sort .zero) :=
      dExistsAppTyped hA hP
    have hEx : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₅ (.var 0) exTy := .var rfl
    have hm : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₅ m (.pi exTy (.sort .zero)) :=
      .lam hExTy (.var rfl)
    have hMin0 : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₅ min0
        (.pi (.var 4) (.pi (.app (.var 4) (.var 0))
          (.app (shift 2 0 m) (appList (.ctor tagExists 0 [u]) [.var 6, .var 5, .var 1, .var 0])))) := by
      refine .lam hA (.lam (.app (A := .var 5) (B := .sort .zero) (.var rfl) (.var rfl)) ?_)
      let Γ₇ : List DCtxEntry := .bind (.app (.var 4) (.var 0)) :: .bind (.var 4) :: Γ₅
      have hA7 : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₇ (.var 6) (.sort u) := .var rfl
      have hP7 : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₇ (.var 5) (.pi (.var 6) (.sort .zero)) := .var rfl
      have hExTy7 : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₇
          (appList (.ind tagExists [u]) [.var 6, .var 5]) (.sort .zero) := dExistsAppTyped hA7 hP7
      have hCtor : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₇
          (.ctor tagExists 0 [u]) (ctorType tagExists descExists _ [u]) :=
        .ctor tagExists 0 [u] descExists _ rfl rfl rfl
      have hIntro : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₇
          (appList (.ctor tagExists 0 [u]) [.var 6, .var 5, .var 1, .var 0])
          (appList (.ind tagExists [u]) [.var 6, .var 5]) :=
        .app (.app (.app (.app hCtor hA7) hP7) (.var rfl)) (.var rfl)
      have hQ8 : DHasType wenCoreDescEnv emptyDSig WallMask.li
          (.bind (appList (.ind tagExists [u]) [.var 6, .var 5]) :: Γ₇) (.var 5) (.sort .zero) := .var rfl
      have hBeta : DEqTm wenCoreDescEnv emptyDSig WallMask.li Γ₇
          (.app (shift 2 0 m) (appList (.ctor tagExists 0 [u]) [.var 6, .var 5, .var 1, .var 0]))
          (.var 4) (.sort .zero) :=
        .beta hExTy7 hQ8 hIntro
      have hApp : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₇
          (.app (.app (.var 3) (.var 1)) (.var 0)) (.var 4) := by
        have hf7 : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₇ (.var 3)
            (.pi (.var 6) (.pi (.app (.var 6) (.var 0)) (.var 6))) := .var rfl
        have hw7 : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₇ (.var 1) (.var 6) := .var rfl
        have hfw : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₇ (.app (.var 3) (.var 1))
            (.pi (.app (.var 5) (.var 1)) (.var 5)) := .app hf7 hw7
        exact .app hfw (.var rfl)
      exact .conv hApp (.app (.lam hExTy7 hQ8) hIntro) (.symm hBeta)
    have hRec : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₅
        (.recTm tagExists [u]) (recType tagExists descExists [u]) :=
      .recTm tagExists [u] descExists rfl rfl
    have hRecApp : DHasType wenCoreDescEnv emptyDSig WallMask.li Γ₅
        (appList (.recTm tagExists [u]) [.var 4, .var 3, m, min0, .var 0])
        (.app m (.var 0)) :=
      .app (.app (.app (.app (.app hRec hA) hP) hm) hMin0) hEx
    have hBetaRes : DEqTm wenCoreDescEnv emptyDSig WallMask.li Γ₅
        (.app m (.var 0)) (.var 2) (.sort .zero) := by
      have hQ6 : DHasType wenCoreDescEnv emptyDSig WallMask.li (.bind exTy :: Γ₅) (.var 3) (.sort .zero) := .var rfl
      exact .beta hExTy hQ6 hEx
    exact .conv hRecApp hQ hBetaRes

/-! ### 6.2 Function η Witness, Opaque `Hidden` Pure-`理` Constant, `fix` Wall Refusal, and Boundary Witnesses -/

/-- Direct function `η` typed conversion witness for `f : Prop → Prop`. -/
theorem etaWitnessEq :
    let fnTy := DTm.pi (.sort .zero) (.sort .zero)
    DEqTm wenCoreDescEnv emptyDSig WallMask.li [.bind fnTy]
      (.lam (.sort .zero) (.app (.var 1) (.var 0))) (.var 0) fnTy :=
  .eta (.sort .zero) (.var rfl)

/-- Closed function `η` proof term: `λ (f : Prop → Prop), Eq.refl [Type 0] (Prop → Prop) f`. -/
def etaWitnessTm : DTm :=
  .lam (.pi (.sort .zero) (.sort .zero))
    (appList (.ctor tagEq 0 [.succ .zero]) [.pi (.sort .zero) (.sort .zero), .var 0])

/-- Closed function `η` goal type: `Π (f : Prop → Prop), Eq [Type 0] (Prop → Prop) f (λ x : Prop, f x)`. -/
def etaWitnessTy : DTm :=
  .pi (.pi (.sort .zero) (.sort .zero))
    (appList (.ind tagEq [.succ .zero])
      [.pi (.sort .zero) (.sort .zero), .var 0, .lam (.sort .zero) (.app (.var 1) (.var 0))])

/-- Closed typing witness requiring typed function `η`: `Eq.refl` proves `f = (λ x, f x)`. -/
theorem etaWitnessTyped :
    DHasType wenCoreDescEnv emptyDSig WallMask.li [] etaWitnessTm etaWitnessTy := by
  unfold etaWitnessTm etaWitnessTy
  let fnTy := DTm.pi (.sort .zero) (.sort .zero)
  refine .lam (.pi (.sort .zero) (.sort .zero)) ?_
  have hFnTy : DHasType wenCoreDescEnv emptyDSig WallMask.li [.bind fnTy] fnTy (.sort (.succ .zero)) :=
    .conv (.pi (.sort .zero) (.sort .zero)) (.sort (.succ .zero))
      (.symm (.sortLvl (l₁ := .succ .zero) (l₂ := .imax (.succ .zero) (.succ .zero)) (fun _ => rfl)))
  have hf : DHasType wenCoreDescEnv emptyDSig WallMask.li [.bind fnTy] (.var 0) fnTy := .var rfl
  have hEtaLam : DHasType wenCoreDescEnv emptyDSig WallMask.li [.bind fnTy]
      (.lam (.sort .zero) (.app (.var 1) (.var 0))) fnTy :=
    .lam (.sort .zero) (.app (A := .sort .zero) (B := .sort .zero) (.var rfl) (.var rfl))
  have hRefl : DHasType wenCoreDescEnv emptyDSig WallMask.li [.bind fnTy]
      (appList (.ctor tagEq 0 [.succ .zero]) [fnTy, .var 0])
      (appList (.ind tagEq [.succ .zero]) [fnTy, .var 0, .var 0]) :=
    dEqReflTyped hFnTy hf
  have hInd2 : DHasType wenCoreDescEnv emptyDSig WallMask.li [.bind fnTy]
      (appList (.ind tagEq [.succ .zero]) [fnTy, .var 0]) (.pi fnTy (.sort .zero)) :=
    .app (.app (.ind tagEq [.succ .zero] descEq rfl rfl) hFnTy) hf
  have hEqGoal : DEqTm wenCoreDescEnv emptyDSig WallMask.li [.bind fnTy]
      (appList (.ind tagEq [.succ .zero]) [fnTy, .var 0, .var 0])
      (appList (.ind tagEq [.succ .zero]) [fnTy, .var 0, .lam (.sort .zero) (.app (.var 1) (.var 0))])
      (.sort .zero) :=
    .appCong (.refl hInd2) (.symm etaWitnessEq)
  exact .conv hRefl (dEqAppTyped hFnTy hf hEtaLam) hEqGoal

/-- `hiddenLiSig` is well-formed (`DescSigWf` and `DescSigDefsWf`) over `wenCoreDescEnv`. -/
theorem hiddenLiSigWfWenCore : DescSigWf wenCoreDescEnv hiddenLiSig where
  closedTy := hiddenConstAllowedUnderLi.closedTy
  closedDef := hiddenConstAllowedUnderLi.closedDef
  univTy := hiddenConstAllowedUnderLi.univTy
  univDef := hiddenConstAllowedUnderLi.univDef
  wallBound := hiddenConstAllowedUnderLi.wallBound
  declOrdered := hiddenConstAllowedUnderLi.declOrdered
  noAxiomLi := hiddenConstAllowedUnderLi.noAxiomLi
  fieldsConstSafe := fun _ _ _ cid _ =>
    ⟨(fun _ hu => by cases cid with | zero => cases hu | succ _ => cases hu),
     (fun cid' _ _ hu => by cases cid' with | zero => cases hu | succ _ => cases hu)⟩

theorem hiddenLiSigDefsWfWenCore : DescSigDefsWf wenCoreDescEnv hiddenLiSig where
  tyTyped := fun id ty h => by
    cases id with
    | zero =>
      cases Option.some.inj h
      exact ⟨.imax (.succ .zero) (.succ .zero), .pi (.sort .zero) (.sort .zero)⟩
    | succ _ => cases h
  defTyped := fun id ty body hty hdef => by
    cases id with
    | zero =>
      cases Option.some.inj hty; cases Option.some.inj hdef
      exact .lam (.sort .zero) (.var rfl)
    | succ _ => cases hty

/-- `Hidden` pure-`理` constant typing witness: typed under `WallMask.li` with `unfoldOf = none`. -/
theorem hiddenConstTyped :
    DHasType wenCoreDescEnv hiddenLiSig WallMask.li [] (.const 0 []) (.pi (.sort .zero) (.sort .zero)) :=
  .const 0 [] (.pi (.sort .zero) (.sort .zero)) rfl rfl (wallLeRefl WallMask.li)

theorem hiddenConstOpaque : hiddenLiSig.unfoldOf 0 = none := rfl

private theorem erParStepsLamVar0Inv {env : DescIndEnv} {sig : DSig}
    {a b : ErTm} (h : ErParSteps env sig [] a b) (ha : a = .lam (.var 0)) : b = .lam (.var 0) := by
  induction h with
  | refl _ => exact ha
  | step h1 _ ih =>
    cases h1 with
    | lam hb =>
      have hbe := erLamInj ha; subst hbe
      have hvar0 : ∀ {x y : ErTm}, ErParStep env sig [.bind] x y → x = .var 0 → y = .var 0 := by
        intro x y hxy hx
        cases hxy with
        | var _ _ => exact hx
        | deltaLocal _ _ _ _ hl _ =>
          have hk := erVarInj hx; subst hk; cases hl
        | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          have ⟨hh, _⟩ := erAppListHeadInj (h₁ := .var 0) (h₂ := .recTm _ _) (xs₁ := []) rfl rfl hx.symm
          cases hh
        | sort _ _ | const _ _ _ | deltaConst _ _ _ _ _ _ | ind _ _ _ | ctor _ _ _ _ | recTm _ _ _
        | pi _ _ | lam _ | app _ _ | letBind _ _ _ | fix _ _ | beta _ _ | zeta _ _ | eta _ =>
          cases hx
      exact ih (congrArg ErTm.lam (hvar0 hb rfl))
    | eta _ =>
      have hbe := erLamInj ha
      cases hbe
    | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      have ⟨hh, _⟩ := erAppListHeadInj (h₁ := .lam (.var 0)) (h₂ := .recTm _ _) (xs₁ := []) rfl rfl ha.symm
      cases hh
    | var _ _ | deltaLocal _ _ _ _ _ _ | sort _ _ | const _ _ _ | deltaConst _ _ _ _ _ _
    | ind _ _ _ | ctor _ _ _ _ | recTm _ _ _ | pi _ _ | app _ _ | letBind _ _ _ | fix _ _
    | beta _ _ | zeta _ _ => cases ha

/-- Genuine semantic opacity of `Hidden` constants: `const 0 []` is NOT definitionally equal
    (`DEqTm`) to its checked body `λ x : Prop, x` under `hiddenLiSig`. -/
theorem hiddenConstNotDefEqBody :
    ¬ DEqTm wenCoreDescEnv hiddenLiSig WallMask.li []
      (.const 0 []) (.lam (.sort .zero) (.var 0)) (.pi (.sort .zero) (.sort .zero)) := by
  intro h
  have hc := descSigWfToUnfoldClosed hiddenLiSigWfWenCore
  have ⟨_, _, h1, h2, hl⟩ := erConvChurchRosser hc wenCoreDescEnvWf (deqTm_to_erConv hc wenCoreDescEnvWf h)
  rw [erParStepsHiddenConstInv rfl h1, erParStepsLamVar0Inv h2 rfl] at hl
  cases hl

/-- `fix` is strictly refused under the pure-`理` wall `WallMask.li`. -/
theorem fixInLiWallRefused (env : DescIndEnv) (sig : DSig)
    (Γ : List DCtxEntry) (ty body T : DTm) :
    ¬ DHasType env sig WallMask.li Γ (.fix ty body) T := by
  intro h
  have ⟨_, hyun, _, _, _⟩ := dFixInv h
  exact Bool.noConfusion hyun

/-- Self-referential signature dropping ONLY `DescSigDeclOrdered`: every other `DescSigWf` and
    `DescSigDefsWf` requirement holds, yet `descFalse` is inhabited under `WallMask.li`. -/
def nonOrderedFalseSig : DSig where
  arity := fun _ => 0
  tyOf := fun id => match id with | 0 => some (.ind tagFalse []) | _ => none
  defOf := fun id => match id with | 0 => some (.const 0 []) | _ => none
  isHidden := fun _ => false
  wallOf := fun _ => WallMask.li

theorem nonOrderedFalseSigNotOrdered : ¬ DescSigDeclOrdered nonOrderedFalseSig := by
  intro h
  exact h.acyclic 0 (.base rfl rfl)

/-- Boundary necessity witness: dropping `DescSigDeclOrdered` while keeping `closedTy`,
    `closedDef`, `univTy`, `univDef`, `wallBound`, `noAxiomLi`, `fieldsConstSafe`, and
    `DescSigDefsWf` inhabits `descFalse` (`tagFalse`) in the empty context under `WallMask.li`. -/
theorem declOrderNeededDesc :
    (∀ id ty, nonOrderedFalseSig.tyOf id = some ty → isClosedAt 0 ty = true) ∧
    (∀ id body, nonOrderedFalseSig.defOf id = some body → isClosedAt 0 body = true) ∧
    (∀ id ty, nonOrderedFalseSig.tyOf id = some ty → tmUnivsLt (nonOrderedFalseSig.arity id) ty = true) ∧
    (∀ id body, nonOrderedFalseSig.defOf id = some body → tmUnivsLt (nonOrderedFalseSig.arity id) body = true) ∧
    (∀ id body, nonOrderedFalseSig.defOf id = some body →
      wallLe (wallOfTm nonOrderedFalseSig body) (nonOrderedFalseSig.wallOf id)) ∧
    (∀ id ty, nonOrderedFalseSig.tyOf id = some ty → nonOrderedFalseSig.defOf id = none →
      nonOrderedFalseSig.wallOf id ≠ WallMask.li) ∧
    DescSigDefsWf wenCoreDescEnv nonOrderedFalseSig ∧
    DHasType wenCoreDescEnv nonOrderedFalseSig WallMask.li [] (.const 0 []) (.ind tagFalse []) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro id ty h; cases id with | zero => cases Option.some.inj h; rfl | succ _ => cases h
  · intro id body h; cases id with | zero => cases Option.some.inj h; rfl | succ _ => cases h
  · intro id ty h; cases id with | zero => cases Option.some.inj h; rfl | succ _ => cases h
  · intro id body h; cases id with | zero => cases Option.some.inj h; rfl | succ _ => cases h
  · intro id body h; cases id with | zero => cases Option.some.inj h; exact wallLeRefl _ | succ _ => cases h
  · intro id ty hty hdef; cases id with | zero => cases hdef | succ _ => cases hty
  · exact {
      tyTyped := fun id ty h => by
        cases id with
        | zero => cases Option.some.inj h; exact ⟨.zero, .ind tagFalse [] descFalse rfl rfl⟩
        | succ _ => cases h
      defTyped := fun id ty body hty hdef => by
        cases id with
        | zero =>
          cases Option.some.inj hty; cases Option.some.inj hdef
          exact .const 0 [] (.ind tagFalse []) rfl rfl (wallLeRefl _)
        | succ _ => cases hty
    }
  · exact .const 0 [] (.ind tagFalse []) rfl rfl (wallLeRefl _)

/-- Large elimination boundary witness: enabling `largeElim := true` on 2-constructor `Prop`
    family `descOr` violates `LargeElimOk`. -/
theorem orLargeElimRefused : ¬ LargeElimOk { descOr with largeElim := true } := by
  intro h
  cases h rfl with
  | inl hnz => exact hnz (fun _ => 0) rfl
  | inr hrest =>
    cases hrest with
    | inl hnil => cases hnil
    | inr hsingle =>
      have ⟨_, hceq, _⟩ := hsingle
      cases List.cons.inj hceq |>.2

/-- Empty descriptive inductive environment (no declared inductive families). -/
def emptyDescEnv : DescIndEnv := fun _ => none

/-- Inhabitation witness: `DescEnvTypesWf` holds for `(emptyDescEnv, emptyDSig)`. -/
theorem emptyDescEnvTypesWf : DescEnvTypesWf emptyDescEnv emptyDSig where
  arityTyped := fun _ _ _ h => nomatch h
  ctorTyped := fun _ _ _ _ _ h => nomatch h
  recTyped := fun _ _ _ h => nomatch h
  fieldsTyped := fun _ _ _ _ _ h => nomatch h

/-- Minimal non-empty inductive environment containing only `descFalse` at tag `0`. -/
def falseOnlyDescEnv : DescIndEnv
  | 0 => some descFalse
  | _ => none

/-- Non-vacuous inhabitation witness: `DescEnvTypesWf` holds for `(falseOnlyDescEnv, emptyDSig)`. -/
theorem falseDescEnvTypesWf : DescEnvTypesWf falseOnlyDescEnv emptyDSig where
  arityTyped := fun tag d lvls hd hlen => by
    cases tag with
    | zero =>
      cases Option.some.inj hd
      cases lvls with
      | nil => exact ⟨.succ .zero, .sort .zero⟩
      | cons _ _ => exact Nat.noConfusion hlen
    | succ _ => cases hd
  ctorTyped := fun tag ci d c lvls hd hc _ => by
    cases tag with
    | zero => cases Option.some.inj hd; cases hc
    | succ _ => cases hd
  recTyped := fun tag d recLvls hd hlen => by
    cases tag with
    | zero =>
      cases Option.some.inj hd
      cases recLvls with
      | nil => exact Nat.noConfusion hlen
      | cons ml rest =>
        cases rest with
        | nil =>
          have hInd0 : DHasType falseOnlyDescEnv emptyDSig WallMask.li [] (.ind 0 []) (.sort .zero) :=
            .ind 0 [] descFalse rfl rfl
          have hMotiveTy : DHasType falseOnlyDescEnv emptyDSig WallMask.li []
              (.pi (.ind 0 []) (.sort ml)) (.sort (.imax .zero (.succ ml))) :=
            .pi hInd0 (.sort ml)
          have hInd1 : DHasType falseOnlyDescEnv emptyDSig WallMask.li
              [.bind (.pi (.ind 0 []) (.sort ml))] (.ind 0 []) (.sort .zero) :=
            .ind 0 [] descFalse rfl rfl
          have hVar1 : DHasType falseOnlyDescEnv emptyDSig WallMask.li
              [.bind (.ind 0 []), .bind (.pi (.ind 0 []) (.sort ml))]
              (.var 1) (.pi (.ind 0 []) (.sort ml)) := .var rfl
          have hVar0 : DHasType falseOnlyDescEnv emptyDSig WallMask.li
              [.bind (.ind 0 []), .bind (.pi (.ind 0 []) (.sort ml))]
              (.var 0) (.ind 0 []) := .var rfl
          have hApp : DHasType falseOnlyDescEnv emptyDSig WallMask.li
              [.bind (.ind 0 []), .bind (.pi (.ind 0 []) (.sort ml))]
              (.app (.var 1) (.var 0)) (.sort ml) :=
            .app hVar1 hVar0
          exact ⟨.imax (.imax .zero (.succ ml)) (.imax .zero ml),
            .pi hMotiveTy (.pi hInd1 hApp)⟩
        | cons _ _ => exact Nat.noConfusion (Nat.succ.inj hlen)
    | succ _ => cases hd
  fieldsTyped := fun tag ci d c lvls hd hc _ => by
    cases tag with
    | zero => cases Option.some.inj hd; cases hc
    | succ _ => cases hd

/-- Singleton `Prop` inductive whose constructor misdeclares its field's universe level:
    `.plain (.sort .zero) .zero` passes syntactic `CtorUnivOk` and `LargeElimOk`, even though
    `Sort 0` actually has type `Sort 1`, not `Sort 0`. -/
def badBoxDesc : IndDesc where
  univParams := 0
  params := []
  indices := []
  resultLvl := .zero
  ctors := [{ fields := [.plain (.sort .zero) .zero], retIndices := [] }]
  largeElim := true

def badBoxEnv : DescIndEnv
  | 0 => some badBoxDesc
  | _ => none

/-- `badBoxEnv` passes every syntactic `DescEnvWf` check (including `CtorUnivOk` and `LargeElimOk`). -/
theorem badBoxEnvWf : DescEnvWf badBoxEnv := by
  intro tag d hd
  cases tag with
  | zero =>
    cases Option.some.inj hd
    exact {
      paramsWf := rfl
      indicesWf := rfl
      resultLvlWf := rfl
      ctorsWf := rfl
      ctorUnivOk := fun _ _ => .inl (fun _ => rfl)
      largeElimOk := fun _ => .inr (.inr ⟨{ fields := [.plain (.sort .zero) .zero], retIndices := [] },
        rfl, fun f hf => by cases hf with | head => exact fun _ => rfl | tail _ h => cases h⟩)
    }
  | succ _ => cases hd

/-- Misdeclared field-universe soundness witness: `badBoxEnv` passes syntactic `DescEnvWf`
    (`badBoxEnvWf`), yet is rejected by `DescEnvTypesWf` because `.sort .zero : .sort 1`, not
    `.sort 0`. -/
theorem badDeclaredFieldLvlRejected : ¬ DescEnvTypesWf badBoxEnv emptyDSig := by
  intro h
  have hSort : DHasType badBoxEnv emptyDSig WallMask.li [] (.sort .zero) (.sort .zero) :=
    (h.fieldsTyped 0 0 badBoxDesc { fields := [.plain (.sort .zero) .zero], retIndices := [] } []
      rfl rfl rfl).1
  have hLvl := dTypeChainSortInj (descSigWfToUnfoldClosed (emptyDSigWf badBoxEnv)) badBoxEnvWf
    (dSortInv hSort)
  exact Nat.noConfusion (hLvl (fun _ => 0))

end Dao.Core.WenSemantics.XingDescTyping

