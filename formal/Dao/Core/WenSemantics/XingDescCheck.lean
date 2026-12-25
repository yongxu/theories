import Dao.Core.WenSemantics.XingDescTyping

/-!
# Semantic Universe Level Deciders and Sound Bidirectional Type Checker

Executable semantic universe level deciders (`levelEqDec` and `levelLeqDec` matching the
branching symbolic normal-form algorithm of `daoli-wen-li/src/level.rs`), fuel-bounded
weak-head reduction (`dWhnfFuel`), function-η-aware conversion checking (`dConvFuel`), and
bidirectional type inference and checking (`dInferFuel` and `dCheckFuel`), together with
soundness proofs targeting `DHasType` and `DEqTm`.

**Main theorems.** `levelEqDecSound`, `levelLeqDecSound`, `levelListEqDecSound`,
`dWhnfFuelSound`, `dConvFuelSound`, `dSortOfFuelSound`, `dInferFuelSound`, `dCheckFuelSound`,
`dCheckFuelSoundClosed`, `dCheckFuelSoundEmpty`: every `true` answer of `levelEqDec` or
`levelLeqDec` entails semantic `LevelEq` or `levelLeq` (including `max u v = max v u` and
`imax` distribution; beyond `maxSplitParams = 12` distinct `imax`-RHS parameters, both deciders
fail closed by returning `false`, so `false` does not prove semantic inequality, whereas Rust
`daoli-wen-li/src/level.rs` allows up to 32 split parameters subject to fuel); under `DescEnvWf`,
`DescEnvTypesWf` (including constructor-field declared sort typing `fieldsTyped`), `DescSigWf`,
`DescSigDefsWf`, and `DCtxWf`, every successful `dWhnfFuel` and `dConvFuel` run on well-typed
operands (covering lazy δ, indexed ι, semantic level equality, and `lam`-vs-non-`lam` function η
while keeping `Hidden` constants and `fix` opaque) produces a `DEqTm` derivation, and every
accepted `dInferFuel` or `dCheckFuel` run (given a valid expected type for `dCheckFuel`) produces
a declarative `DHasType` derivation (returning `none` or `false` proves nothing).
-/

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

namespace Dao.Core.WenSemantics.XingDescCheck

open Dao.Core.WenSemantics.XingUnifiedMeta (
  XingLevel evalLevel instLevel levelAt LevelEq LevelListEq
  levelLeq levelIsAlwaysZero levelNeverZero
  levelEqRefl levelEqSymm levelEqTrans levelEqSucc levelEqMax levelEqImax
  levelListEqRefl levelListEqSymm levelListEqTrans levelListEqLen levelListEqAt levelListEqMap
  WallMask wallJoin wallLe wallLeBool wallLeBoolSound
  wallLeRefl wallLeTrans wallLeLi
  natBle natBlt natEqBool natCmp NatCmp natMax imaxNat
)
open Dao.Core.WenSemantics.XingDesc
open Dao.Core.WenSemantics.XingDescTyping

/-! ## 1. Semantic Universe Level Deciders (`levelLeqDec`, `levelEqDec`, `levelListEqDec`) -/

private theorem natMaxZeroLeft (a : Nat) : natMax 0 a = a := rfl

private theorem natMaxZeroRight : ∀ (a : Nat), natMax a 0 = a
  | 0 => rfl
  | _ + 1 => rfl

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

private theorem natMaxLeftLe : ∀ (a b : Nat), a ≤ natMax a b
  | 0, _ => Nat.zero_le _
  | a + 1, 0 => Nat.le_refl (a + 1)
  | a + 1, b + 1 => Nat.succ_le_succ (natMaxLeftLe a b)

private theorem natMaxRightLe : ∀ (a b : Nat), b ≤ natMax a b
  | 0, b => Nat.le_refl b
  | _ + 1, 0 => Nat.zero_le _
  | a + 1, b + 1 => Nat.succ_le_succ (natMaxRightLe a b)

private theorem natMaxLub : ∀ {a b c : Nat}, a ≤ c → b ≤ c → natMax a b ≤ c
  | 0, _, _, _, hb => hb
  | _ + 1, 0, _, ha, _ => ha
  | _ + 1, _ + 1, 0, ha, _ => absurd ha (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, _ + 1, ha, hb =>
    Nat.succ_le_succ (natMaxLub (Nat.le_of_succ_le_succ ha) (Nat.le_of_succ_le_succ hb))

private theorem natMaxEqRightOfLe : ∀ {a b : Nat}, a ≤ b → natMax a b = b
  | 0, _, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, h => congrArg Nat.succ (natMaxEqRightOfLe (Nat.le_of_succ_le_succ h))

private theorem imaxNatPos (a : Nat) : ∀ {b : Nat}, 1 ≤ b → imaxNat a b = natMax a b
  | 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _ => rfl

/-- Symbolic normal form `max(c, max_{(p, k) ∈ ps} (val p + k))` inside a single `imax` branch. -/
structure LevelNorm where
  c : Nat
  ps : List (Nat × Nat)

def evalPs (val : Nat → Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (p, k) :: rest => natMax (val p + k) (evalPs val rest)

def evalNorm (val : Nat → Nat) (n : LevelNorm) : Nat :=
  natMax n.c (evalPs val n.ps)

def normZero : LevelNorm := ⟨0, []⟩

def normIsZero (n : LevelNorm) : Bool :=
  match n.c, n.ps with
  | 0, [] => true
  | _, _ => false

def normSucc (n : LevelNorm) : LevelNorm :=
  ⟨n.c + 1, n.ps.map (fun pk => (pk.1, pk.2 + 1))⟩

def normMax (a b : LevelNorm) : LevelNorm :=
  ⟨natMax a.c b.c, a.ps ++ b.ps⟩

def normHasGe (p k : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (p', k') :: rest => (natEqBool p p' && natBle k k') || normHasGe p k rest

def normAllLeq (bs : List (Nat × Nat)) : List (Nat × Nat) → Bool
  | [] => true
  | (p, k) :: rest => normHasGe p k bs && normAllLeq bs rest

def normLeq (a b : LevelNorm) : Bool :=
  natBle a.c b.c && normAllLeq b.ps a.ps

private theorem evalNormSuccAux (val : Nat → Nat) :
    ∀ (ps : List (Nat × Nat)) (c : Nat),
      natMax (c + 1) (evalPs val (ps.map (fun pk => (pk.1, pk.2 + 1)))) =
        natMax c (evalPs val ps) + 1
  | [], c => by
    change natMax (c + 1) 0 = natMax c 0 + 1
    rw [natMaxZeroRight, natMaxZeroRight]
  | (p, k) :: rest, c => by
    change natMax (c + 1) (natMax (val p + (k + 1)) (evalPs val (rest.map (fun pk => (pk.1, pk.2 + 1))))) =
      natMax c (natMax (val p + k) (evalPs val rest)) + 1
    rw [← natMaxAssoc (c + 1) (val p + (k + 1)) _]
    have hstep : natMax (c + 1) (val p + (k + 1)) = natMax c (val p + k) + 1 := rfl
    rw [hstep, evalNormSuccAux val rest (natMax c (val p + k)), natMaxAssoc]

private theorem evalNormSucc (val : Nat → Nat) (n : LevelNorm) :
    evalNorm val (normSucc n) = evalNorm val n + 1 :=
  evalNormSuccAux val n.ps n.c

private theorem evalPsAppend (val : Nat → Nat) :
    ∀ (xs ys : List (Nat × Nat)),
      evalPs val (xs ++ ys) = natMax (evalPs val xs) (evalPs val ys)
  | [], ys => (natMaxZeroLeft (evalPs val ys)).symm
  | (p, k) :: xs, ys => by
    change natMax (val p + k) (evalPs val (xs ++ ys)) =
      natMax (natMax (val p + k) (evalPs val xs)) (evalPs val ys)
    rw [evalPsAppend val xs ys, natMaxAssoc]

private theorem evalNormMax (val : Nat → Nat) (a b : LevelNorm) :
    evalNorm val (normMax a b) = natMax (evalNorm val a) (evalNorm val b) := by
  unfold evalNorm normMax
  rw [evalPsAppend]
  calc natMax (natMax a.c b.c) (natMax (evalPs val a.ps) (evalPs val b.ps))
      = natMax a.c (natMax b.c (natMax (evalPs val a.ps) (evalPs val b.ps))) :=
          natMaxAssoc _ _ _
    _ = natMax a.c (natMax (natMax b.c (evalPs val a.ps)) (evalPs val b.ps)) := by
          rw [natMaxAssoc]
    _ = natMax a.c (natMax (natMax (evalPs val a.ps) b.c) (evalPs val b.ps)) := by
          rw [natMaxComm b.c (evalPs val a.ps)]
    _ = natMax a.c (natMax (evalPs val a.ps) (natMax b.c (evalPs val b.ps))) := by
          rw [natMaxAssoc]
    _ = natMax (natMax a.c (evalPs val a.ps)) (natMax b.c (evalPs val b.ps)) :=
          (natMaxAssoc _ _ _).symm

private theorem normIsZeroSound (val : Nat → Nat) :
    ∀ {n : LevelNorm}, normIsZero n = true → evalNorm val n = 0
  | ⟨0, []⟩, _ => rfl
  | ⟨0, _ :: _⟩, h => Bool.noConfusion h
  | ⟨_ + 1, _⟩, h => Bool.noConfusion h

private theorem normHasGeSound (val : Nat → Nat) (p k : Nat) :
    ∀ {bs : List (Nat × Nat)}, normHasGe p k bs = true → val p + k ≤ evalPs val bs
  | [], h => Bool.noConfusion h
  | (p', k') :: rest, h => by
    change ((natEqBool p p' && natBle k k') || normHasGe p k rest) = true at h
    cases h1 : (natEqBool p p' && natBle k k') with
    | true =>
      have ⟨hp, hk⟩ := boolAndTrue h1
      rw [natEqBoolTrue hp]
      exact Nat.le_trans (Nat.add_le_add_left (natBleTrueLe hk) (val p'))
        (natMaxLeftLe (val p' + k') (evalPs val rest))
    | false =>
      rw [h1] at h
      exact Nat.le_trans (normHasGeSound val p k h) (natMaxRightLe _ _)

private theorem normAllLeqSound (val : Nat → Nat) (bs : List (Nat × Nat)) :
    ∀ {as : List (Nat × Nat)}, normAllLeq bs as = true → evalPs val as ≤ evalPs val bs
  | [], _ => Nat.zero_le _
  | (p, k) :: _, h =>
    have ⟨h1, h2⟩ := boolAndTrue h
    natMaxLub (normHasGeSound val p k h1) (normAllLeqSound val bs h2)

private theorem normLeqSound (val : Nat → Nat) {a b : LevelNorm} (h : normLeq a b = true) :
    evalNorm val a ≤ evalNorm val b :=
  have ⟨hc, hps⟩ := boolAndTrue h
  natMaxLub
    (Nat.le_trans (natBleTrueLe hc) (natMaxLeftLe b.c (evalPs val b.ps)))
    (Nat.le_trans (normAllLeqSound val b.ps hps) (natMaxRightLe b.c (evalPs val b.ps)))

/-- Lookup the branch assumption on universe parameter `p`: `some false` = `0`, `some true` = `≥ 1`. -/
def lookupBranch : List (Nat × Bool) → Nat → Option Bool
  | [], _ => none
  | (q, b) :: rest, p =>
    match natEqBool p q with
    | true => some b
    | false => lookupBranch rest p

/-- Semantic satisfaction of a branch assignment by a valuation `val : Nat → Nat`. -/
def BranchMatches (env : List (Nat × Bool)) (val : Nat → Nat) : Prop :=
  ∀ p b, lookupBranch env p = some b →
    match b with
    | false => val p = 0
    | true => 1 ≤ val p

private theorem branchMatchesNil (val : Nat → Nat) : BranchMatches [] val :=
  fun _ _ h => nomatch h

private theorem branchMatchesConsFalse {env : List (Nat × Bool)} {val : Nat → Nat} {p : Nat}
    (hv : val p = 0) (hm : BranchMatches env val) : BranchMatches ((p, false) :: env) val := by
  intro q b h
  change (match natEqBool q p with | true => some false | false => lookupBranch env q) = some b at h
  cases he : natEqBool q p with
  | true =>
    rw [he] at h
    cases Option.some.inj h
    rw [natEqBoolTrue he]; exact hv
  | false =>
    rw [he] at h
    exact hm q b h

private theorem branchMatchesConsTrue {env : List (Nat × Bool)} {val : Nat → Nat} {p : Nat}
    (hv : 1 ≤ val p) (hm : BranchMatches env val) : BranchMatches ((p, true) :: env) val := by
  intro q b h
  change (match natEqBool q p with | true => some true | false => lookupBranch env q) = some b at h
  cases he : natEqBool q p with
  | true =>
    rw [he] at h
    cases Option.some.inj h
    rw [natEqBoolTrue he]; exact hv
  | false =>
    rw [he] at h
    exact hm q b h

/-- Evaluate a `XingLevel` into a `LevelNorm` under branch assumptions `env`.
    Returns `none` only if an `imax` right-hand side remains ambiguously zero/nonzero. -/
def evalBranch (env : List (Nat × Bool)) : XingLevel → Option LevelNorm
  | .zero => some normZero
  | .param p =>
    match lookupBranch env p with
    | some false => some normZero
    | some true => some ⟨1, [(p, 0)]⟩
    | none => some ⟨0, [(p, 0)]⟩
  | .succ a =>
    match evalBranch env a with
    | some na => some (normSucc na)
    | none => none
  | .max a b =>
    match evalBranch env a, evalBranch env b with
    | some na, some nb => some (normMax na nb)
    | _, _ => none
  | .imax a b =>
    match evalBranch env b with
    | none => none
    | some nb =>
      match normIsZero nb with
      | true => some normZero
      | false =>
        match natBle 1 nb.c with
        | true =>
          match evalBranch env a with
          | some na => some (normMax na nb)
          | none => none
        | false => none

private theorem evalBranchSound (env : List (Nat × Bool)) (val : Nat → Nat)
    (hm : BranchMatches env val) :
    ∀ {l : XingLevel} {n : LevelNorm}, evalBranch env l = some n → evalNorm val n = evalLevel val l
  | .zero, _, h => by cases Option.some.inj h; rfl
  | .param p, n, h => by
    change (match lookupBranch env p with
      | some false => some normZero
      | some true => some ⟨1, [(p, 0)]⟩
      | none => some ⟨0, [(p, 0)]⟩) = some n at h
    cases hl : lookupBranch env p with
    | none =>
      rw [hl] at h; cases Option.some.inj h
      change natMax 0 (natMax (val p + 0) 0) = val p
      rw [natMaxZeroLeft, natMaxZeroRight, Nat.add_zero]
    | some b =>
      rw [hl] at h
      cases b with
      | false =>
        cases Option.some.inj h
        exact (hm p false hl).symm
      | true =>
        cases Option.some.inj h
        have hpos : 1 ≤ val p := hm p true hl
        change natMax 1 (natMax (val p + 0) 0) = val p
        rw [natMaxZeroRight, Nat.add_zero]
        exact natMaxEqRightOfLe hpos
  | .succ a, n, h => by
    change (match evalBranch env a with | some na => some (normSucc na) | none => none) = some n at h
    cases ha : evalBranch env a with
    | none => rw [ha] at h; cases h
    | some na =>
      rw [ha] at h; cases Option.some.inj h
      rw [evalNormSucc, evalBranchSound env val hm ha]; rfl
  | .max a b, n, h => by
    change (match evalBranch env a, evalBranch env b with
      | some na, some nb => some (normMax na nb) | _, _ => none) = some n at h
    cases ha : evalBranch env a with
    | none => rw [ha] at h; cases h
    | some na =>
      cases hb : evalBranch env b with
      | none => rw [ha, hb] at h; cases h
      | some nb =>
        rw [ha, hb] at h; cases Option.some.inj h
        rw [evalNormMax, evalBranchSound env val hm ha, evalBranchSound env val hm hb]; rfl
  | .imax a b, n, h => by
    change (match evalBranch env b with
      | none => none
      | some nb =>
        match normIsZero nb with
        | true => some normZero
        | false =>
          match natBle 1 nb.c with
          | true =>
            match evalBranch env a with
            | some na => some (normMax na nb)
            | none => none
          | false => none) = some n at h
    cases hb : evalBranch env b with
    | none => rw [hb] at h; cases h
    | some nb =>
      rw [hb] at h; dsimp only at h
      have hvb := evalBranchSound env val hm hb
      cases hz : normIsZero nb with
      | true =>
        rw [hz] at h; cases Option.some.inj h
        have h0 : evalLevel val b = 0 := hvb.symm.trans (normIsZeroSound val hz)
        change 0 = imaxNat (evalLevel val a) (evalLevel val b)
        rw [h0]; rfl
      | false =>
        rw [hz] at h; dsimp only at h
        cases hpos : natBle 1 nb.c with
        | false => rw [hpos] at h; cases h
        | true =>
          rw [hpos] at h; dsimp only at h
          cases ha : evalBranch env a with
          | none => rw [ha] at h; cases h
          | some na =>
            rw [ha] at h; cases Option.some.inj h
            have h1 : 1 ≤ evalLevel val b :=
              Nat.le_trans (natBleTrueLe hpos) (hvb ▸ natMaxLeftLe nb.c (evalPs val nb.ps))
            rw [evalNormMax, evalBranchSound env val hm ha, hvb]
            exact (imaxNatPos (evalLevel val a) h1).symm

/-- Collect all universe parameters occurring in a level. -/
def collectLevelParams : XingLevel → List Nat
  | .zero => []
  | .param p => [p]
  | .succ a => collectLevelParams a
  | .max a b => collectLevelParams a ++ collectLevelParams b
  | .imax a b => collectLevelParams a ++ collectLevelParams b

/-- Collect all universe parameters occurring on the right-hand side of any `imax`. -/
def imaxRhsParams : XingLevel → List Nat
  | .zero => []
  | .param _ => []
  | .succ a => imaxRhsParams a
  | .max a b => imaxRhsParams a ++ imaxRhsParams b
  | .imax a b => collectLevelParams b ++ imaxRhsParams a ++ imaxRhsParams b

def natMemBool (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => natEqBool x y || natMemBool x ys

def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs =>
    match natMemBool x xs with
    | true => dedupNat xs
    | false => x :: dedupNat xs

/-- Branch split budget (`2^12 = 4096` branches max). Beyond `12` distinct `imax`-RHS parameters,
    `levelLeqDec` and `levelEqDec` fail closed by returning `false` (budget exhaustion does not
    entail semantic inequality; Rust `daoli-wen-li/src/level.rs` allows up to 32 subject to fuel). -/
def maxSplitParams : Nat := 12

def checkBranches (check : List (Nat × Bool) → Bool) :
    List Nat → List (Nat × Bool) → Bool
  | [], env => check env
  | p :: ps, env =>
    checkBranches check ps ((p, false) :: env) &&
    checkBranches check ps ((p, true) :: env)

private theorem checkBranchesSound {check : List (Nat × Bool) → Bool} {P : (Nat → Nat) → Prop}
    (hBase : ∀ env, check env = true → ∀ val, BranchMatches env val → P val) :
    ∀ (ps : List Nat) (env : List (Nat × Bool)),
      checkBranches check ps env = true → ∀ val, BranchMatches env val → P val
  | [], env, h, val, hm => hBase env h val hm
  | p :: ps, env, h, val, hm =>
    have ⟨h0, h1⟩ := boolAndTrue h
    match hv : val p with
    | 0 => checkBranchesSound hBase ps ((p, false) :: env) h0 val (branchMatchesConsFalse hv hm)
    | k + 1 =>
      checkBranchesSound hBase ps ((p, true) :: env) h1 val
        (branchMatchesConsTrue (by rw [hv]; exact Nat.succ_le_succ (Nat.zero_le k)) hm)

def levelSynEqBool : XingLevel → XingLevel → Bool
  | .zero, .zero => true
  | .param i, .param j => natEqBool i j
  | .succ a, .succ b => levelSynEqBool a b
  | .max a₁ b₁, .max a₂ b₂ => levelSynEqBool a₁ a₂ && levelSynEqBool b₁ b₂
  | .imax a₁ b₁, .imax a₂ b₂ => levelSynEqBool a₁ a₂ && levelSynEqBool b₁ b₂
  | _, _ => false

theorem levelSynEqBoolSound : ∀ {a b : XingLevel}, levelSynEqBool a b = true → a = b
  | .zero, .zero, _ => rfl
  | .param _, .param _, h => congrArg XingLevel.param (natEqBoolTrue h)
  | .succ _, .succ _, h => congrArg XingLevel.succ (levelSynEqBoolSound h)
  | .max _ _, .max _ _, h =>
    have ⟨h1, h2⟩ := boolAndTrue h
    match levelSynEqBoolSound h1, levelSynEqBoolSound h2 with
    | rfl, rfl => rfl
  | .imax _ _, .imax _ _, h =>
    have ⟨h1, h2⟩ := boolAndTrue h
    match levelSynEqBoolSound h1, levelSynEqBoolSound h2 with
    | rfl, rfl => rfl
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

private def checkLeqAt (a b : XingLevel) (env : List (Nat × Bool)) : Bool :=
  match evalBranch env a, evalBranch env b with
  | some na, some nb => normLeq na nb
  | _, _ => false

private theorem checkLeqAtSound (a b : XingLevel) (env : List (Nat × Bool))
    (h : checkLeqAt a b env = true) (val : Nat → Nat) (hm : BranchMatches env val) :
    evalLevel val a ≤ evalLevel val b := by
  unfold checkLeqAt at h
  cases ha : evalBranch env a with
  | none => rw [ha] at h; exact Bool.noConfusion h
  | some na =>
    cases hb : evalBranch env b with
    | none => rw [ha, hb] at h; exact Bool.noConfusion h
    | some nb =>
      rw [ha, hb] at h
      rw [← evalBranchSound env val hm ha, ← evalBranchSound env val hm hb]
      exact normLeqSound val h

/-- Sound semantic level inequality decider (`a ≤ b` under every parameter valuation), modeled on
    `daoli-wen-li/src/level.rs::level_leq`. Returns `false` if more than `maxSplitParams` (`12`)
    distinct `imax`-RHS parameters occur (budget exhaustion ≠ semantic inequality; Rust allows up
    to 32 subject to fuel). -/
def levelLeqDec (a b : XingLevel) : Bool :=
  match levelSynEqBool a b with
  | true => true
  | false =>
    let ps := dedupNat (imaxRhsParams a ++ imaxRhsParams b)
    match natBle ps.length maxSplitParams with
    | true => checkBranches (checkLeqAt a b) ps []
    | false => false

/-- Soundness of `levelLeqDec`: every `true` answer proves semantic `levelLeq a b`. -/
theorem levelLeqDecSound {a b : XingLevel} (h : levelLeqDec a b = true) : levelLeq a b := by
  unfold levelLeqDec at h
  cases hs : levelSynEqBool a b with
  | true =>
    rw [levelSynEqBoolSound hs]; exact fun _ => Nat.le_refl _
  | false =>
    rw [hs] at h
    let ps := dedupNat (imaxRhsParams a ++ imaxRhsParams b)
    cases hcap : natBle ps.length maxSplitParams with
    | false =>
      change (match natBle ps.length maxSplitParams with
        | true => checkBranches (checkLeqAt a b) ps [] | false => false) = true at h
      rw [hcap] at h; exact Bool.noConfusion h
    | true =>
      change (match natBle ps.length maxSplitParams with
        | true => checkBranches (checkLeqAt a b) ps [] | false => false) = true at h
      rw [hcap] at h
      intro val
      exact checkBranchesSound (checkLeqAtSound a b) ps [] h val (branchMatchesNil val)

/-- Sound semantic level equality decider (`a = b` under every parameter valuation), modeled on
    `daoli-wen-li/src/level.rs::level_eq` and accepting `max u v = max v u`. Fails closed by
    returning `false` if more than `maxSplitParams` (`12`) distinct `imax`-RHS parameters occur
    (budget exhaustion ≠ semantic inequality; Rust allows up to 32 subject to fuel). -/
def levelEqDec (a b : XingLevel) : Bool :=
  match levelSynEqBool a b with
  | true => true
  | false => levelLeqDec a b && levelLeqDec b a

/-- Soundness of `levelEqDec`: every `true` answer proves semantic `LevelEq a b`. -/
theorem levelEqDecSound {a b : XingLevel} (h : levelEqDec a b = true) : LevelEq a b := by
  unfold levelEqDec at h
  cases hs : levelSynEqBool a b with
  | true =>
    rw [levelSynEqBoolSound hs]; exact levelEqRefl _
  | false =>
    rw [hs] at h
    have ⟨h1, h2⟩ := boolAndTrue h
    intro val
    exact Nat.le_antisymm (levelLeqDecSound h1 val) (levelLeqDecSound h2 val)

/-- Pointwise semantic equality decider on universe level lists. -/
def levelListEqDec : List XingLevel → List XingLevel → Bool
  | [], [] => true
  | a :: as, b :: bs => levelEqDec a b && levelListEqDec as bs
  | _, _ => false

/-- Soundness of `levelListEqDec`: every `true` answer proves `LevelListEq ls₁ ls₂`. -/
theorem levelListEqDecSound :
    ∀ {ls₁ ls₂ : List XingLevel}, levelListEqDec ls₁ ls₂ = true → LevelListEq ls₁ ls₂
  | [], [], _ => .nil
  | _ :: _, _ :: _, h =>
    have ⟨h1, h2⟩ := boolAndTrue h
    .cons (levelEqDecSound h1) (levelListEqDecSound h2)
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h

/-- Executable witness: `levelEqDec` accepts `max u v = max v u` (closing the gap left by
    `XingUnifiedMeta.levelEqNormBool`). -/
theorem levelEqDecAcceptsMaxComm :
    levelEqDec (.max (.param 0) (.param 1)) (.max (.param 1) (.param 0)) = true := rfl

/-- Executable witness: `levelEqDec` accepts `imax u (imax v w) = imax (max u v) w`. -/
theorem levelEqDecAcceptsImaxAssoc :
    levelEqDec (.imax (.param 0) (.imax (.param 1) (.param 2)))
      (.imax (.max (.param 0) (.param 1)) (.param 2)) = true := rfl

/-- Executable witness: `levelEqDec` rejects `imax u v = imax v u`. -/
theorem levelEqDecRejectsImaxComm :
    levelEqDec (.imax (.param 0) (.param 1)) (.imax (.param 1) (.param 0)) = false := rfl

/-! ## 2. Fuel-Bounded WHNF, Function-η-Aware Conversion, and Bidirectional Type Checker -/

/-- Structural list drop on `DTm`. -/
def listDropDTm : Nat → List DTm → List DTm
  | 0, xs => xs
  | _ + 1, [] => []
  | n + 1, _ :: xs => listDropDTm n xs

private theorem listDropDTmLen :
    ∀ (n : Nat) (xs : List DTm), (listDropDTm n xs).length = xs.length - n
  | 0, _ => rfl
  | n + 1, [] => (Nat.zero_sub (n + 1)).symm
  | n + 1, _ :: xs => by
    change (listDropDTm n xs).length = (xs.length + 1) - (n + 1)
    rw [Nat.succ_sub_succ]
    exact listDropDTmLen n xs

/-- Syntactic equality on universe level lists. -/
def levelListSynEqBool : List XingLevel → List XingLevel → Bool
  | [], [] => true
  | a :: as, b :: bs => levelSynEqBool a b && levelListSynEqBool as bs
  | _, _ => false

theorem levelListSynEqBoolSound :
    ∀ {xs ys : List XingLevel}, levelListSynEqBool xs ys = true → xs = ys
  | [], [], _ => rfl
  | _ :: _, _ :: _, h =>
    have ⟨h1, h2⟩ := boolAndTrue h
    match levelSynEqBoolSound h1, levelListSynEqBoolSound h2 with
    | rfl, rfl => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h

/-- Structural syntactic equality on curried `DTm` terms. -/
def dTmEqBool : DTm → DTm → Bool
  | .var k₁, .var k₂ => natEqBool k₁ k₂
  | .sort l₁, .sort l₂ => levelSynEqBool l₁ l₂
  | .const i₁ ls₁, .const i₂ ls₂ => natEqBool i₁ i₂ && levelListSynEqBool ls₁ ls₂
  | .ind t₁ ls₁, .ind t₂ ls₂ => natEqBool t₁ t₂ && levelListSynEqBool ls₁ ls₂
  | .pi d₁ c₁, .pi d₂ c₂ => dTmEqBool d₁ d₂ && dTmEqBool c₁ c₂
  | .lam d₁ b₁, .lam d₂ b₂ => dTmEqBool d₁ d₂ && dTmEqBool b₁ b₂
  | .app f₁ a₁, .app f₂ a₂ => dTmEqBool f₁ f₂ && dTmEqBool a₁ a₂
  | .letBind t₁ v₁ b₁, .letBind t₂ v₂ b₂ =>
    dTmEqBool t₁ t₂ && dTmEqBool v₁ v₂ && dTmEqBool b₁ b₂
  | .fix t₁ b₁, .fix t₂ b₂ => dTmEqBool t₁ t₂ && dTmEqBool b₁ b₂
  | .ctor t₁ c₁ ls₁, .ctor t₂ c₂ ls₂ =>
    natEqBool t₁ t₂ && natEqBool c₁ c₂ && levelListSynEqBool ls₁ ls₂
  | .recTm t₁ ls₁, .recTm t₂ ls₂ => natEqBool t₁ t₂ && levelListSynEqBool ls₁ ls₂
  | _, _ => false

theorem dTmEqBoolSound : ∀ {a b : DTm}, dTmEqBool a b = true → a = b
  | .var _, .var _, h => congrArg DTm.var (natEqBoolTrue h)
  | .sort _, .sort _, h => congrArg DTm.sort (levelSynEqBoolSound h)
  | .const _ _, .const _ _, h =>
    have ⟨h1, h2⟩ := boolAndTrue h
    match natEqBoolTrue h1, levelListSynEqBoolSound h2 with | rfl, rfl => rfl
  | .ind _ _, .ind _ _, h =>
    have ⟨h1, h2⟩ := boolAndTrue h
    match natEqBoolTrue h1, levelListSynEqBoolSound h2 with | rfl, rfl => rfl
  | .pi _ _, .pi _ _, h =>
    have ⟨h1, h2⟩ := boolAndTrue h
    match dTmEqBoolSound h1, dTmEqBoolSound h2 with | rfl, rfl => rfl
  | .lam _ _, .lam _ _, h =>
    have ⟨h1, h2⟩ := boolAndTrue h
    match dTmEqBoolSound h1, dTmEqBoolSound h2 with | rfl, rfl => rfl
  | .app _ _, .app _ _, h =>
    have ⟨h1, h2⟩ := boolAndTrue h
    match dTmEqBoolSound h1, dTmEqBoolSound h2 with | rfl, rfl => rfl
  | .letBind _ _ _, .letBind _ _ _, h =>
    have ⟨h12, h3⟩ := boolAndTrue h
    have ⟨h1, h2⟩ := boolAndTrue h12
    match dTmEqBoolSound h1, dTmEqBoolSound h2, dTmEqBoolSound h3 with | rfl, rfl, rfl => rfl
  | .fix _ _, .fix _ _, h =>
    have ⟨h1, h2⟩ := boolAndTrue h
    match dTmEqBoolSound h1, dTmEqBoolSound h2 with | rfl, rfl => rfl
  | .ctor _ _ _, .ctor _ _ _, h =>
    have ⟨h12, h3⟩ := boolAndTrue h
    have ⟨h1, h2⟩ := boolAndTrue h12
    match natEqBoolTrue h1, natEqBoolTrue h2, levelListSynEqBoolSound h3 with | rfl, rfl, rfl => rfl
  | .recTm _ _, .recTm _ _, h =>
    have ⟨h1, h2⟩ := boolAndTrue h
    match natEqBoolTrue h1, levelListSynEqBoolSound h2 with | rfl, rfl => rfl
  | .var _, .sort _, h => Bool.noConfusion h
  | .var _, .const _ _, h => Bool.noConfusion h
  | .var _, .ind _ _, h => Bool.noConfusion h
  | .var _, .pi _ _, h => Bool.noConfusion h
  | .var _, .lam _ _, h => Bool.noConfusion h
  | .var _, .app _ _, h => Bool.noConfusion h
  | .var _, .letBind _ _ _, h => Bool.noConfusion h
  | .var _, .fix _ _, h => Bool.noConfusion h
  | .var _, .ctor _ _ _, h => Bool.noConfusion h
  | .var _, .recTm _ _, h => Bool.noConfusion h
  | .sort _, .var _, h => Bool.noConfusion h
  | .sort _, .const _ _, h => Bool.noConfusion h
  | .sort _, .ind _ _, h => Bool.noConfusion h
  | .sort _, .pi _ _, h => Bool.noConfusion h
  | .sort _, .lam _ _, h => Bool.noConfusion h
  | .sort _, .app _ _, h => Bool.noConfusion h
  | .sort _, .letBind _ _ _, h => Bool.noConfusion h
  | .sort _, .fix _ _, h => Bool.noConfusion h
  | .sort _, .ctor _ _ _, h => Bool.noConfusion h
  | .sort _, .recTm _ _, h => Bool.noConfusion h
  | .const _ _, .var _, h => Bool.noConfusion h
  | .const _ _, .sort _, h => Bool.noConfusion h
  | .const _ _, .ind _ _, h => Bool.noConfusion h
  | .const _ _, .pi _ _, h => Bool.noConfusion h
  | .const _ _, .lam _ _, h => Bool.noConfusion h
  | .const _ _, .app _ _, h => Bool.noConfusion h
  | .const _ _, .letBind _ _ _, h => Bool.noConfusion h
  | .const _ _, .fix _ _, h => Bool.noConfusion h
  | .const _ _, .ctor _ _ _, h => Bool.noConfusion h
  | .const _ _, .recTm _ _, h => Bool.noConfusion h
  | .ind _ _, .var _, h => Bool.noConfusion h
  | .ind _ _, .sort _, h => Bool.noConfusion h
  | .ind _ _, .const _ _, h => Bool.noConfusion h
  | .ind _ _, .pi _ _, h => Bool.noConfusion h
  | .ind _ _, .lam _ _, h => Bool.noConfusion h
  | .ind _ _, .app _ _, h => Bool.noConfusion h
  | .ind _ _, .letBind _ _ _, h => Bool.noConfusion h
  | .ind _ _, .fix _ _, h => Bool.noConfusion h
  | .ind _ _, .ctor _ _ _, h => Bool.noConfusion h
  | .ind _ _, .recTm _ _, h => Bool.noConfusion h
  | .pi _ _, .var _, h => Bool.noConfusion h
  | .pi _ _, .sort _, h => Bool.noConfusion h
  | .pi _ _, .const _ _, h => Bool.noConfusion h
  | .pi _ _, .ind _ _, h => Bool.noConfusion h
  | .pi _ _, .lam _ _, h => Bool.noConfusion h
  | .pi _ _, .app _ _, h => Bool.noConfusion h
  | .pi _ _, .letBind _ _ _, h => Bool.noConfusion h
  | .pi _ _, .fix _ _, h => Bool.noConfusion h
  | .pi _ _, .ctor _ _ _, h => Bool.noConfusion h
  | .pi _ _, .recTm _ _, h => Bool.noConfusion h
  | .lam _ _, .var _, h => Bool.noConfusion h
  | .lam _ _, .sort _, h => Bool.noConfusion h
  | .lam _ _, .const _ _, h => Bool.noConfusion h
  | .lam _ _, .ind _ _, h => Bool.noConfusion h
  | .lam _ _, .pi _ _, h => Bool.noConfusion h
  | .lam _ _, .app _ _, h => Bool.noConfusion h
  | .lam _ _, .letBind _ _ _, h => Bool.noConfusion h
  | .lam _ _, .fix _ _, h => Bool.noConfusion h
  | .lam _ _, .ctor _ _ _, h => Bool.noConfusion h
  | .lam _ _, .recTm _ _, h => Bool.noConfusion h
  | .app _ _, .var _, h => Bool.noConfusion h
  | .app _ _, .sort _, h => Bool.noConfusion h
  | .app _ _, .const _ _, h => Bool.noConfusion h
  | .app _ _, .ind _ _, h => Bool.noConfusion h
  | .app _ _, .pi _ _, h => Bool.noConfusion h
  | .app _ _, .lam _ _, h => Bool.noConfusion h
  | .app _ _, .letBind _ _ _, h => Bool.noConfusion h
  | .app _ _, .fix _ _, h => Bool.noConfusion h
  | .app _ _, .ctor _ _ _, h => Bool.noConfusion h
  | .app _ _, .recTm _ _, h => Bool.noConfusion h
  | .letBind _ _ _, .var _, h => Bool.noConfusion h
  | .letBind _ _ _, .sort _, h => Bool.noConfusion h
  | .letBind _ _ _, .const _ _, h => Bool.noConfusion h
  | .letBind _ _ _, .ind _ _, h => Bool.noConfusion h
  | .letBind _ _ _, .pi _ _, h => Bool.noConfusion h
  | .letBind _ _ _, .lam _ _, h => Bool.noConfusion h
  | .letBind _ _ _, .app _ _, h => Bool.noConfusion h
  | .letBind _ _ _, .fix _ _, h => Bool.noConfusion h
  | .letBind _ _ _, .ctor _ _ _, h => Bool.noConfusion h
  | .letBind _ _ _, .recTm _ _, h => Bool.noConfusion h
  | .fix _ _, .var _, h => Bool.noConfusion h
  | .fix _ _, .sort _, h => Bool.noConfusion h
  | .fix _ _, .const _ _, h => Bool.noConfusion h
  | .fix _ _, .ind _ _, h => Bool.noConfusion h
  | .fix _ _, .pi _ _, h => Bool.noConfusion h
  | .fix _ _, .lam _ _, h => Bool.noConfusion h
  | .fix _ _, .app _ _, h => Bool.noConfusion h
  | .fix _ _, .letBind _ _ _, h => Bool.noConfusion h
  | .fix _ _, .ctor _ _ _, h => Bool.noConfusion h
  | .fix _ _, .recTm _ _, h => Bool.noConfusion h
  | .ctor _ _ _, .var _, h => Bool.noConfusion h
  | .ctor _ _ _, .sort _, h => Bool.noConfusion h
  | .ctor _ _ _, .const _ _, h => Bool.noConfusion h
  | .ctor _ _ _, .ind _ _, h => Bool.noConfusion h
  | .ctor _ _ _, .pi _ _, h => Bool.noConfusion h
  | .ctor _ _ _, .lam _ _, h => Bool.noConfusion h
  | .ctor _ _ _, .app _ _, h => Bool.noConfusion h
  | .ctor _ _ _, .letBind _ _ _, h => Bool.noConfusion h
  | .ctor _ _ _, .fix _ _, h => Bool.noConfusion h
  | .ctor _ _ _, .recTm _ _, h => Bool.noConfusion h
  | .recTm _ _, .var _, h => Bool.noConfusion h
  | .recTm _ _, .sort _, h => Bool.noConfusion h
  | .recTm _ _, .const _ _, h => Bool.noConfusion h
  | .recTm _ _, .ind _ _, h => Bool.noConfusion h
  | .recTm _ _, .pi _ _, h => Bool.noConfusion h
  | .recTm _ _, .lam _ _, h => Bool.noConfusion h
  | .recTm _ _, .app _ _, h => Bool.noConfusion h
  | .recTm _ _, .letBind _ _ _, h => Bool.noConfusion h
  | .recTm _ _, .fix _ _, h => Bool.noConfusion h
  | .recTm _ _, .ctor _ _ _, h => Bool.noConfusion h

/-- Unroll a left-associated application spine into `(head, args)`. -/
def unappDTmAux : DTm → List DTm → DTm × List DTm
  | .app fn arg, acc => unappDTmAux fn (arg :: acc)
  | t, acc => (t, acc)

def unappDTm (t : DTm) : DTm × List DTm := unappDTmAux t []

private theorem appListUnappDTmAux :
    ∀ (t : DTm) (acc : List DTm),
      appList (unappDTmAux t acc).1 (unappDTmAux t acc).2 = appList t acc
  | .app fn arg, acc => appListUnappDTmAux fn (arg :: acc)
  | .var _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .ind _ _, _ => rfl
  | .pi _ _, _ => rfl
  | .lam _ _, _ => rfl
  | .letBind _ _ _, _ => rfl
  | .fix _ _, _ => rfl
  | .ctor _ _ _, _ => rfl
  | .recTm _ _, _ => rfl

theorem appListUnappDTm (t : DTm) : appList (unappDTm t).1 (unappDTm t).2 = t :=
  appListUnappDTmAux t []

/-! ### Higher-Order Type-Directed Combinators (`dConvType`, `dWhnfToPi`, `dCheckConvSpine`) -/

/-- Check convertibility of two types `A` and `B` using syntactic fast path or `sortF` + `levelEqDec` + `convF`. -/
def dConvType (sortF : DTm → Option XingLevel) (convF : DTm → DTm → DTm → Bool)
    (A B : DTm) : Bool :=
  match dTmEqBool A B with
  | true => true
  | false =>
    match A, B with
    | .sort l₁, .sort l₂ => levelEqDec l₁ l₂
    | _, _ =>
      match sortF A, sortF B with
      | some lA, some lB =>
        match levelEqDec lA lB with
        | true => convF A B (.sort lB)
        | false => false
      | _, _ => false

/-- Reduce a type `T` to a `Pi` type `(dom, cod)` using a syntactic fast path or `sortF` + `whnfF`. -/
def dWhnfToPi (sortF : DTm → Option XingLevel) (whnfF : DTm → DTm → Option DTm)
    (T : DTm) : Option (DTm × DTm) :=
  match T with
  | .pi dom cod => some (dom, cod)
  | _ =>
    match sortF T with
    | none => none
    | some lT =>
      match whnfF T (.sort lT) with
      | some (.pi dom cod) => some (dom, cod)
      | _ => none

/-- Check spine convertibility `appList f₁ sp₁ ≡ appList f₂ sp₂ : T` given `f₁ ≡ f₂ : fTy`. -/
def dCheckConvSpine (sortF : DTm → Option XingLevel) (whnfF : DTm → DTm → Option DTm)
    (checkF : DTm → DTm → Bool) (convF : DTm → DTm → DTm → Bool)
    (f₁ f₂ fTy : DTm) : List DTm → List DTm → DTm → Bool
  | [], [], T => dConvType sortF convF fTy T
  | a₁ :: rest₁, a₂ :: rest₂, T =>
    match dWhnfToPi sortF whnfF fTy with
    | none => false
    | some (dom, cod) =>
      match checkF a₁ dom && checkF a₂ dom && convF a₁ a₂ dom with
      | true =>
        dCheckConvSpine sortF whnfF checkF convF
          (.app f₁ a₁) (.app f₂ a₂) (substTop a₁ cod) rest₁ rest₂ T
      | false => false
  | _, _, _ => false

private theorem dConvTypeSound {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry}
    {sortF : DTm → Option XingLevel} {convF : DTm → DTm → DTm → Bool}
    (hSort : ∀ X l, sortF X = some l → DHasType env sig w Γ X (.sort l))
    (hConv : ∀ a b T, DHasType env sig w Γ a T → DHasType env sig w Γ b T →
      convF a b T = true → DEqTm env sig w Γ a b T)
    {A B : DTm} (h : dConvType sortF convF A B = true) :
    DTypeChain env sig w Γ A B := by
  unfold dConvType at h
  cases heq : dTmEqBool A B with
  | true => rw [dTmEqBoolSound heq]; exact .refl B
  | false =>
    rw [heq] at h; dsimp only at h
    have hFallback :
        (match sortF A, sortF B with
         | some lA, some lB =>
           match levelEqDec lA lB with
           | true => convF A B (.sort lB)
           | false => false
         | _, _ => false) = true →
        DTypeChain env sig w Γ A B := by
      intro hf
      cases hsA : sortF A with
      | none => rw [hsA] at hf; exact Bool.noConfusion hf
      | some lA =>
        cases hsB : sortF B with
        | none => rw [hsA, hsB] at hf; exact Bool.noConfusion hf
        | some lB =>
          rw [hsA, hsB] at hf; dsimp only at hf
          cases hl : levelEqDec lA lB with
          | false => rw [hl] at hf; exact Bool.noConfusion hf
          | true =>
            rw [hl] at hf; dsimp only at hf
            have hA := hSort A lA hsA
            have hB := hSort B lB hsB
            have hLvl := levelEqDecSound hl
            have hA' : DHasType env sig w Γ A (.sort lB) :=
              .conv hA (.sort lB) (.symm (.sortLvl (levelEqSymm hLvl)))
            exact .step (.refl A) hB (hConv A B (.sort lB) hA' hB hf)
    cases A with
    | sort l₁ =>
      cases B with
      | sort l₂ =>
        dsimp only at h
        have hLvl := levelEqDecSound h
        have hS2 : DHasType env sig w Γ (.sort l₂) (.sort (.succ l₁)) :=
          .conv (.sort l₂) (.sort (.succ l₁)) (.symm (.sortLvl (levelEqSucc hLvl)))
        exact .step (.refl (.sort l₁)) hS2 (.sortLvl hLvl)
      | var _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
      | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact hFallback h
    | var _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
    | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact hFallback h

private theorem dWhnfToPiSound {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry}
    {sortF : DTm → Option XingLevel} {whnfF : DTm → DTm → Option DTm}
    (hSort : ∀ X l, sortF X = some l → DHasType env sig w Γ X (.sort l))
    (hWhnf : ∀ t T t', DHasType env sig w Γ t T → whnfF t T = some t' →
      DEqTm env sig w Γ t t' T ∧ DHasType env sig w Γ t' T)
    {T dom cod : DTm}
    (hT : ∃ l, DHasType env sig w Γ T (.sort l))
    (h : dWhnfToPi sortF whnfF T = some (dom, cod)) :
    DTypeChain env sig w Γ T (.pi dom cod) ∧
    DTypeChain env sig w Γ (.pi dom cod) T ∧
    ∃ l₁ l₂, DHasType env sig w Γ dom (.sort l₁) ∧
      DHasType env sig w (.bind dom :: Γ) cod (.sort l₂) := by
  have hNonPi : ∀ {U : DTm},
      (match sortF U with
       | none => none
       | some lT =>
         match whnfF U (.sort lT) with
         | some (.pi d c) => some (d, c)
         | _ => none) = some (dom, cod) →
      DTypeChain env sig w Γ U (.pi dom cod) ∧
      DTypeChain env sig w Γ (.pi dom cod) U ∧
      ∃ l₁ l₂, DHasType env sig w Γ dom (.sort l₁) ∧
        DHasType env sig w (.bind dom :: Γ) cod (.sort l₂) := by
    intro U hU
    cases hs : sortF U with
    | none => rw [hs] at hU; cases hU
    | some lT =>
      rw [hs] at hU; dsimp only at hU
      cases hw : whnfF U (.sort lT) with
      | none => rw [hw] at hU; cases hU
      | some wT =>
        rw [hw] at hU
        cases wT with
        | pi d c =>
          cases Option.some.inj hU
          have hT' := hSort U lT hs
          have ⟨hEq, hPi⟩ := hWhnf U (.sort lT) (.pi dom cod) hT' hw
          have ⟨l₁, l₂, hd, hc, _⟩ := dPiInv hPi
          exact ⟨.step (.refl U) hPi hEq, .step (.refl _) hT' (.symm hEq), l₁, l₂, hd, hc⟩
        | var _ | sort _ | const _ _ | ind _ _ | lam _ _ | app _ _
        | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => cases hU
  cases T with
  | pi d c =>
    cases Option.some.inj h
    have ⟨_, hTi⟩ := hT
    have ⟨l₁, l₂, hd, hc, _⟩ := dPiInv hTi
    exact ⟨.refl _, .refl _, l₁, l₂, hd, hc⟩
  | var _ | sort _ | const _ _ | ind _ _ | lam _ _ | app _ _
  | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ =>
    exact hNonPi h

private theorem dCheckConvSpineSound {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (hs : DescSigWf env sig)
    {Γ : List DCtxEntry}
    {sortF : DTm → Option XingLevel} {whnfF : DTm → DTm → Option DTm}
    {checkF : DTm → DTm → Bool} {convF : DTm → DTm → DTm → Bool}
    (hSort : ∀ X l, sortF X = some l → DHasType env sig w Γ X (.sort l))
    (hWhnf : ∀ t T t', DHasType env sig w Γ t T → whnfF t T = some t' →
      DEqTm env sig w Γ t t' T ∧ DHasType env sig w Γ t' T)
    (hCheck : ∀ t T, (∃ l, DHasType env sig w Γ T (.sort l)) →
      checkF t T = true → DHasType env sig w Γ t T)
    (hConv : ∀ a b T, DHasType env sig w Γ a T → DHasType env sig w Γ b T →
      convF a b T = true → DEqTm env sig w Γ a b T) :
    ∀ {f₁ f₂ fTy : DTm} {sp₁ sp₂ : List DTm} {T : DTm},
      (∃ l, DHasType env sig w Γ fTy (.sort l)) →
      DEqTm env sig w Γ f₁ f₂ fTy →
      dCheckConvSpine sortF whnfF checkF convF f₁ f₂ fTy sp₁ sp₂ T = true →
      DEqTm env sig w Γ (appList f₁ sp₁) (appList f₂ sp₂) T := by
  intro f₁ f₂ fTy sp₁ sp₂ T
  induction sp₁ generalizing f₁ f₂ fTy sp₂ with
  | nil =>
    intro _ hEqF h
    cases sp₂ with
    | nil => exact dTypeChainApplyEq hEqF (dConvTypeSound hSort hConv h)
    | cons _ _ => exact Bool.noConfusion h
  | cons a₁ rest₁ ih =>
    intro hfTy hEqF h
    cases sp₂ with
    | nil => exact Bool.noConfusion h
    | cons a₂ rest₂ =>
      unfold dCheckConvSpine at h
      cases hpi : dWhnfToPi sortF whnfF fTy with
      | none => rw [hpi] at h; exact Bool.noConfusion h
      | some dc =>
        cases dc with
        | mk dom cod =>
          rw [hpi] at h; dsimp only at h
          cases hchk : checkF a₁ dom && checkF a₂ dom && convF a₁ a₂ dom with
          | false => rw [hchk] at h; exact Bool.noConfusion h
          | true =>
            rw [hchk] at h; dsimp only at h
            have ⟨h12, hEqB⟩ := boolAndTrue hchk
            have ⟨hC1, hC2⟩ := boolAndTrue h12
            have ⟨hChF, _, l₁, l₂, hDom, hCod⟩ := dWhnfToPiSound hSort hWhnf hfTy hpi
            have ha₁ := hCheck a₁ dom ⟨l₁, hDom⟩ hC1
            have ha₂ := hCheck a₂ dom ⟨l₁, hDom⟩ hC2
            have hEqA := hConv a₁ a₂ dom ha₁ ha₂ hEqB
            have hEqF' := dTypeChainApplyEq hEqF hChF
            have hNextTy : DHasType env sig w Γ (substTop a₁ cod) (.sort l₂) :=
              dSubstTopPreservesTyping he hs hCod ha₁
            exact ih (f₁ := .app f₁ a₁) (f₂ := .app f₂ a₂) (fTy := substTop a₁ cod) (sp₂ := rest₂)
              ⟨l₂, hNextTy⟩ (.appCong hEqF' hEqA) h

/-! ### Mutual Fuel-Bounded Checker (`dInferFuel`, `dSortOfFuel`, `dCheckFuel`, `dWhnfFuel`, `dConvFuel`) -/

mutual
  /-- Fuel-bounded bidirectional type inference matching `daoli-wen-li/src/check.rs::infer_`. -/
  def dInferFuel (env : DescIndEnv) (sig : DSig) (w : WallMask)
      (Γ : List DCtxEntry) : Nat → DTm → Option DTm
    | 0, _ => none
    | _ + 1, .var k => lookupTy Γ k
    | _ + 1, .sort l => some (.sort (.succ l))
    | _ + 1, .const id ls =>
      match sig.tyOf id with
      | none => none
      | some ty =>
        match natEqBool ls.length (sig.arity id) && wallLeBool (sig.wallOf id) w with
        | true => some (instUnivTm (levelAt ls) ty)
        | false => none
    | _ + 1, .ind tag lvls =>
      match env tag with
      | none => none
      | some d =>
        match natEqBool lvls.length d.univParams with
        | true => some (indArity d lvls)
        | false => none
    | fuel + 1, .pi A B =>
      match dSortOfFuel env sig w Γ fuel A with
      | none => none
      | some l₁ =>
        match dSortOfFuel env sig w (.bind A :: Γ) fuel B with
        | none => none
        | some l₂ => some (.sort (.imax l₁ l₂))
    | fuel + 1, .lam A body =>
      match dSortOfFuel env sig w Γ fuel A with
      | none => none
      | some _ =>
        match dInferFuel env sig w (.bind A :: Γ) fuel body with
        | none => none
        | some B => some (.pi A B)
    | fuel + 1, .app fn arg =>
      match dInferFuel env sig w Γ fuel fn with
      | none => none
      | some fty =>
        match dWhnfToPi (dSortOfFuel env sig w Γ fuel) (dWhnfFuel env sig w Γ fuel) fty with
        | none => none
        | some (A, B) =>
          match dCheckFuel env sig w Γ fuel arg A with
          | true => some (substTop arg B)
          | false => none
    | fuel + 1, .letBind ty val body =>
      match dSortOfFuel env sig w Γ fuel ty with
      | none => none
      | some _ =>
        match dCheckFuel env sig w Γ fuel val ty with
        | false => none
        | true =>
          match dInferFuel env sig w (.defn ty val :: Γ) fuel body with
          | none => none
          | some B => some (substTop val B)
    | fuel + 1, .fix ty body =>
      match w.yun with
      | false => none
      | true =>
        match dSortOfFuel env sig w Γ fuel ty with
        | none => none
        | some _ =>
          match dCheckFuel env sig w (.bind ty :: Γ) fuel body (shift 1 0 ty) with
          | true => some ty
          | false => none
    | _ + 1, .ctor tag ci lvls =>
      match env tag with
      | none => none
      | some d =>
        match getCtorDesc d.ctors ci with
        | none => none
        | some c =>
          match natEqBool lvls.length d.univParams with
          | true => some (ctorType tag d c lvls)
          | false => none
    | _ + 1, .recTm tag recLvls =>
      match env tag with
      | none => none
      | some d =>
        match natEqBool recLvls.length (recLevelArity d) with
        | true => some (recType tag d recLvls)
        | false => none

  /-- Fuel-bounded universe sort inference (`Γ ⊢ t : Sort l`). -/
  def dSortOfFuel (env : DescIndEnv) (sig : DSig) (w : WallMask)
      (Γ : List DCtxEntry) : Nat → DTm → Option XingLevel
    | 0, _ => none
    | _ + 1, .sort l => some (.succ l)
    | fuel + 1, t =>
      match dInferFuel env sig w Γ fuel t with
      | none => none
      | some ty =>
        match ty with
        | .sort l => some l
        | _ =>
          match dSortOfFuel env sig w Γ fuel ty with
          | none => none
          | some lTy =>
            match dWhnfFuel env sig w Γ fuel ty (.sort lTy) with
            | some (.sort l) => some l
            | _ => none

  /-- Fuel-bounded bidirectional type checking matching `daoli-wen-li/src/check.rs::check_`:
      `lam` and `letBind` are checked structurally against `T`; all other terms infer and check
      conversion via `dConvFuel`. -/
  def dCheckFuel (env : DescIndEnv) (sig : DSig) (w : WallMask)
      (Γ : List DCtxEntry) : Nat → DTm → DTm → Bool
    | 0, _, _ => false
    | fuel + 1, .lam A body, T =>
      match dSortOfFuel env sig w Γ fuel A with
      | none => false
      | some lA =>
        match dWhnfToPi (dSortOfFuel env sig w Γ fuel) (dWhnfFuel env sig w Γ fuel) T with
        | none => false
        | some (dom, cod) =>
          match dTmEqBool A dom with
          | true => dCheckFuel env sig w (.bind A :: Γ) fuel body cod
          | false =>
            match dSortOfFuel env sig w Γ fuel dom with
            | none => false
            | some lD =>
              match levelEqDec lA lD with
              | false => false
              | true =>
                match dConvFuel env sig w Γ fuel A dom (.sort lA) with
                | false => false
                | true => dCheckFuel env sig w (.bind A :: Γ) fuel body cod
    | fuel + 1, .letBind ty val body, T =>
      match dSortOfFuel env sig w Γ fuel ty with
      | none => false
      | some _ =>
        match dCheckFuel env sig w Γ fuel val ty with
        | false => false
        | true => dCheckFuel env sig w (.defn ty val :: Γ) fuel body (shift 1 0 T)
    | fuel + 1, t, T =>
      match dInferFuel env sig w Γ fuel t with
      | none => false
      | some A => dConvType (dSortOfFuel env sig w Γ fuel) (dConvFuel env sig w Γ fuel) A T

  /-- Fuel-bounded type-directed weak-head normal form (`β + ζ + indexed ι + δ_local + transparent
      δ_const`; never unfolds `isHidden` constants or `fix`). -/
  def dWhnfFuel (env : DescIndEnv) (sig : DSig) (w : WallMask)
      (Γ : List DCtxEntry) : Nat → DTm → DTm → Option DTm
    | 0, t, _ => some t
    | fuel + 1, .var k, T =>
      match lookupVal Γ k with
      | some v => dWhnfFuel env sig w Γ fuel v T
      | none => some (.var k)
    | fuel + 1, .const id ls, T =>
      match sig.unfoldOf id with
      | some body => dWhnfFuel env sig w Γ fuel (instUnivTm (levelAt ls) body) T
      | none => some (.const id ls)
    | fuel + 1, .letBind _ val body, T =>
      dWhnfFuel env sig w Γ fuel (substTop val body) T
    | fuel + 1, .app fn arg, T =>
      match fn with
      | .lam A body =>
        match dSortOfFuel env sig w Γ fuel A with
        | none => some (.app (.lam A body) arg)
        | some _ =>
          match dInferFuel env sig w (.bind A :: Γ) fuel body with
          | none => some (.app (.lam A body) arg)
          | some B =>
            match dCheckFuel env sig w Γ fuel arg A with
            | false => some (.app (.lam A body) arg)
            | true =>
              match dConvType (dSortOfFuel env sig w Γ fuel) (dConvFuel env sig w Γ fuel) (substTop arg B) T with
              | false => some (.app (.lam A body) arg)
              | true => dWhnfFuel env sig w Γ fuel (substTop arg body) T
      | _ =>
        let tryIota : Option DTm :=
          match unappDTm (.app fn arg) with
          | (.recTm tag recLvls, spine) =>
            match env tag with
            | none => some (.app fn arg)
            | some d =>
              let P := d.params.length
              let C := d.ctors.length
              let M := d.indices.length
              match natEqBool recLvls.length (recLevelArity d) &&
                  natEqBool spine.length (P + 1 + C + M + 1) with
              | false => some (.app fn arg)
              | true =>
                let params := listTake P spine
                let motive := getTmOrSort0 spine P
                let minors := listTake C (listDropDTm (P + 1) spine)
                let major := getTmOrSort0 spine (P + 1 + C + M)
                match dInferFuel env sig w Γ fuel major with
                | none => some (.app fn arg)
                | some majTy =>
                  match dWhnfFuel env sig w Γ fuel major majTy with
                  | none => some (.app fn arg)
                  | some majW =>
                    match unappDTm majW with
                    | (.ctor tag' ci _, cargs) =>
                      match natEqBool tag tag' with
                      | false => some (.app fn arg)
                      | true =>
                        match getCtorDesc d.ctors ci with
                        | none => some (.app fn arg)
                        | some c =>
                          match natEqBool cargs.length (P + c.fields.length) with
                          | false => some (.app fn arg)
                          | true =>
                            let fields := listDropDTm P cargs
                            let indLvls := recIndLvls d recLvls
                            let canIdxs := instRetIndices indLvls c params fields
                            let canCtor := appList (.ctor tag ci indLvls) (params ++ fields)
                            let canSpine := params ++ [motive] ++ minors ++ canIdxs ++ [canCtor]
                            let lhsCan := appList (.recTm tag recLvls) canSpine
                            let retTy := appList motive (canIdxs ++ [canCtor])
                            let rhs := iotaRhs tag ci d c recLvls params motive minors fields
                            match dSortOfFuel env sig w Γ fuel retTy with
                            | none => some (.app fn arg)
                            | some _ =>
                              match dCheckFuel env sig w Γ fuel lhsCan retTy &&
                                  dCheckFuel env sig w Γ fuel rhs retTy &&
                                  dConvType (dSortOfFuel env sig w Γ fuel) (dConvFuel env sig w Γ fuel) retTy T with
                              | false => some (.app fn arg)
                              | true =>
                                match dTmEqBool (.app fn arg) lhsCan ||
                                    dCheckConvSpine (dSortOfFuel env sig w Γ fuel)
                                      (dWhnfFuel env sig w Γ fuel)
                                      (dCheckFuel env sig w Γ fuel)
                                      (dConvFuel env sig w Γ fuel)
                                      (.recTm tag recLvls) (.recTm tag recLvls)
                                      (recType tag d recLvls) spine canSpine T with
                                | true => dWhnfFuel env sig w Γ fuel rhs T
                                | false => some (.app fn arg)
                    | _ => some (.app fn arg)
          | _ => some (.app fn arg)
        match dInferFuel env sig w Γ fuel fn with
        | none => tryIota
        | some fty =>
          match dWhnfFuel env sig w Γ fuel fn fty with
          | none => tryIota
          | some fn' =>
            match dTmEqBool fn fn' with
            | true => tryIota
            | false =>
              match dWhnfToPi (dSortOfFuel env sig w Γ fuel) (dWhnfFuel env sig w Γ fuel) fty with
              | none => tryIota
              | some (A, B) =>
                match dCheckFuel env sig w Γ fuel arg A &&
                    dConvType (dSortOfFuel env sig w Γ fuel) (dConvFuel env sig w Γ fuel) (substTop arg B) T with
                | true => dWhnfFuel env sig w Γ fuel (.app fn' arg) T
                | false => tryIota
    | _ + 1, t, _ => some t

  /-- Fuel-bounded typed conversion checker with syntactic fast path, lazy `δ` on matching
      `.const` heads, WHNF reduction, semantic `levelEqDec`, `lam`-vs-non-`lam` function `η`,
      and neutral spine comparison. -/
  def dConvFuel (env : DescIndEnv) (sig : DSig) (w : WallMask)
      (Γ : List DCtxEntry) : Nat → DTm → DTm → DTm → Bool
    | 0, _, _, _ => false
    | fuel + 1, a, b, T =>
      match dTmEqBool a b with
      | true => true
      | false =>
        let lazyDeltaOk : Bool :=
          match unappDTm a, unappDTm b with
          | (.const id₁ ls₁, sp₁), (.const id₂ ls₂, sp₂) =>
            match natEqBool id₁ id₂ with
            | false => false
            | true =>
              match sig.tyOf id₁ with
              | none => false
              | some ty =>
                match natEqBool ls₁.length (sig.arity id₁) &&
                    wallLeBool (sig.wallOf id₁) w &&
                    levelListEqDec ls₁ ls₂ with
                | false => false
                | true =>
                  dCheckConvSpine (dSortOfFuel env sig w Γ fuel)
                    (dWhnfFuel env sig w Γ fuel)
                    (dCheckFuel env sig w Γ fuel)
                    (dConvFuel env sig w Γ fuel)
                    (.const id₁ ls₁) (.const id₁ ls₂) (instUnivTm (levelAt ls₁) ty) sp₁ sp₂ T
          | _, _ => false
        match lazyDeltaOk with
        | true => true
        | false =>
          match dWhnfFuel env sig w Γ fuel a T, dWhnfFuel env sig w Γ fuel b T with
          | some aW, some bW =>
            match dTmEqBool aW bW with
            | true => true
            | false =>
              let hasLam : Bool :=
                match aW, bW with
                | .lam _ _, _ => true
                | _, .lam _ _ => true
                | _, _ => false
              match hasLam with
              | true =>
                match dWhnfToPi (dSortOfFuel env sig w Γ fuel) (dWhnfFuel env sig w Γ fuel) T with
                | none => false
                | some (dom, cod) =>
                  dConvFuel env sig w (.bind dom :: Γ) fuel
                    (.app (shift 1 0 aW) (.var 0)) (.app (shift 1 0 bW) (.var 0)) cod
              | false =>
                match aW, bW with
                | .sort l₁, .sort l₂ =>
                  levelEqDec l₁ l₂ &&
                    dConvType (dSortOfFuel env sig w Γ fuel) (dConvFuel env sig w Γ fuel) (.sort (.succ l₁)) T
                | .pi A₁ B₁, .pi A₂ B₂ =>
                  match dSortOfFuel env sig w Γ fuel A₁, dSortOfFuel env sig w Γ fuel A₂ with
                  | some l₁, some l₁' =>
                    match levelEqDec l₁ l₁' && dConvFuel env sig w Γ fuel A₁ A₂ (.sort l₁) with
                    | false => false
                    | true =>
                      match dSortOfFuel env sig w (.bind A₁ :: Γ) fuel B₁,
                            dSortOfFuel env sig w (.bind A₁ :: Γ) fuel B₂ with
                      | some l₂, some l₂' =>
                        levelEqDec l₂ l₂' &&
                          dConvFuel env sig w (.bind A₁ :: Γ) fuel B₁ B₂ (.sort l₂) &&
                          dConvType (dSortOfFuel env sig w Γ fuel) (dConvFuel env sig w Γ fuel)
                            (.sort (.imax l₁ l₂)) T
                      | _, _ => false
                  | _, _ => false
                | .fix ty₁ b₁, .fix ty₂ b₂ =>
                  match w.yun with
                  | false => false
                  | true =>
                    match dSortOfFuel env sig w Γ fuel ty₁, dSortOfFuel env sig w Γ fuel ty₂ with
                    | some l₁, some l₂ =>
                      levelEqDec l₁ l₂ &&
                        dConvFuel env sig w Γ fuel ty₁ ty₂ (.sort l₁) &&
                        dCheckFuel env sig w (.bind ty₁ :: Γ) fuel b₁ (shift 1 0 ty₁) &&
                        dCheckFuel env sig w (.bind ty₁ :: Γ) fuel b₂ (shift 1 0 ty₁) &&
                        dConvFuel env sig w (.bind ty₁ :: Γ) fuel b₁ b₂ (shift 1 0 ty₁) &&
                        dConvType (dSortOfFuel env sig w Γ fuel) (dConvFuel env sig w Γ fuel) ty₁ T
                    | _, _ => false
                | _, _ =>
                  match unappDTm aW, unappDTm bW with
                  | (.var k₁, sp₁), (.var k₂, sp₂) =>
                    match natEqBool k₁ k₂ with
                    | false => false
                    | true =>
                      match lookupTy Γ k₁ with
                      | none => false
                      | some hTy =>
                        dCheckConvSpine (dSortOfFuel env sig w Γ fuel)
                          (dWhnfFuel env sig w Γ fuel)
                          (dCheckFuel env sig w Γ fuel)
                          (dConvFuel env sig w Γ fuel)
                          (.var k₁) (.var k₁) hTy sp₁ sp₂ T
                  | (.const id₁ ls₁, sp₁), (.const id₂ ls₂, sp₂) =>
                    match natEqBool id₁ id₂ with
                    | false => false
                    | true =>
                      match sig.tyOf id₁ with
                      | none => false
                      | some ty =>
                        match natEqBool ls₁.length (sig.arity id₁) &&
                            wallLeBool (sig.wallOf id₁) w &&
                            levelListEqDec ls₁ ls₂ with
                        | false => false
                        | true =>
                          dCheckConvSpine (dSortOfFuel env sig w Γ fuel)
                            (dWhnfFuel env sig w Γ fuel)
                            (dCheckFuel env sig w Γ fuel)
                            (dConvFuel env sig w Γ fuel)
                            (.const id₁ ls₁) (.const id₁ ls₂) (instUnivTm (levelAt ls₁) ty) sp₁ sp₂ T
                  | (.ind t₁ ls₁, sp₁), (.ind t₂ ls₂, sp₂) =>
                    match natEqBool t₁ t₂ with
                    | false => false
                    | true =>
                      match env t₁ with
                      | none => false
                      | some d =>
                        match natEqBool ls₁.length d.univParams && levelListEqDec ls₁ ls₂ with
                        | false => false
                        | true =>
                          dCheckConvSpine (dSortOfFuel env sig w Γ fuel)
                            (dWhnfFuel env sig w Γ fuel)
                            (dCheckFuel env sig w Γ fuel)
                            (dConvFuel env sig w Γ fuel)
                            (.ind t₁ ls₁) (.ind t₁ ls₂) (indArity d ls₁) sp₁ sp₂ T
                  | (.ctor t₁ c₁ ls₁, sp₁), (.ctor t₂ c₂ ls₂, sp₂) =>
                    match natEqBool t₁ t₂ && natEqBool c₁ c₂ with
                    | false => false
                    | true =>
                      match env t₁ with
                      | none => false
                      | some d =>
                        match getCtorDesc d.ctors c₁ with
                        | none => false
                        | some c =>
                          match natEqBool ls₁.length d.univParams && levelListEqDec ls₁ ls₂ with
                          | false => false
                          | true =>
                            dCheckConvSpine (dSortOfFuel env sig w Γ fuel)
                              (dWhnfFuel env sig w Γ fuel)
                              (dCheckFuel env sig w Γ fuel)
                              (dConvFuel env sig w Γ fuel)
                              (.ctor t₁ c₁ ls₁) (.ctor t₁ c₁ ls₂) (ctorType t₁ d c ls₁) sp₁ sp₂ T
                  | (.recTm t₁ ls₁, sp₁), (.recTm t₂ ls₂, sp₂) =>
                    match natEqBool t₁ t₂ with
                    | false => false
                    | true =>
                      match env t₁ with
                      | none => false
                      | some d =>
                        match natEqBool ls₁.length (recLevelArity d) && levelListEqDec ls₁ ls₂ with
                        | false => false
                        | true =>
                          dCheckConvSpine (dSortOfFuel env sig w Γ fuel)
                            (dWhnfFuel env sig w Γ fuel)
                            (dCheckFuel env sig w Γ fuel)
                            (dConvFuel env sig w Γ fuel)
                            (.recTm t₁ ls₁) (.recTm t₁ ls₂) (recType t₁ d ls₁) sp₁ sp₂ T
                  | _, _ => false
          | _, _ => false
end

/-! ### Simultaneous Induction Soundness Proof (`SoundAt`) -/

private structure SoundAt (env : DescIndEnv) (sig : DSig) (w : WallMask) (fuel : Nat) : Prop where
  inferSound : ∀ Γ t T, DCtxWf env sig w Γ →
    dInferFuel env sig w Γ fuel t = some T → DHasType env sig w Γ t T
  sortSound : ∀ Γ t l, DCtxWf env sig w Γ →
    dSortOfFuel env sig w Γ fuel t = some l → DHasType env sig w Γ t (.sort l)
  checkSound : ∀ Γ t T, DCtxWf env sig w Γ →
    (∃ lT, DHasType env sig w Γ T (.sort lT)) →
    dCheckFuel env sig w Γ fuel t T = true → DHasType env sig w Γ t T
  whnfSound : ∀ Γ t T t', DCtxWf env sig w Γ → DHasType env sig w Γ t T →
    dWhnfFuel env sig w Γ fuel t T = some t' →
    DEqTm env sig w Γ t t' T ∧ DHasType env sig w Γ t' T
  convSound : ∀ Γ a b T, DCtxWf env sig w Γ →
    DHasType env sig w Γ a T → DHasType env sig w Γ b T →
    dConvFuel env sig w Γ fuel a b T = true → DEqTm env sig w Γ a b T

private theorem soundAtZero (env : DescIndEnv) (sig : DSig) (w : WallMask) :
    SoundAt env sig w 0 where
  inferSound := fun _ _ _ _ h => nomatch h
  sortSound := fun _ _ _ _ h => nomatch h
  checkSound := fun _ _ _ _ _ h => Bool.noConfusion h
  whnfSound := fun _ _ _ _ _ ht h => by cases Option.some.inj h; exact ⟨.refl ht, ht⟩
  convSound := fun _ _ _ _ _ _ _ h => Bool.noConfusion h

private theorem soundAtStep {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    {fuel : Nat} (ih : SoundAt env sig w fuel) :
    SoundAt env sig w (fuel + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  -- 1. dInferFuel
  · intro Γ t T hΓ h
    cases t with
    | var k => exact .var h
    | sort l => cases Option.some.inj h; exact .sort l
    | const id ls =>
      unfold dInferFuel at h
      cases hty : sig.tyOf id with
      | none => rw [hty] at h; cases h
      | some ty =>
        rw [hty] at h; dsimp only at h
        cases hc : natEqBool ls.length (sig.arity id) && wallLeBool (sig.wallOf id) w with
        | false => rw [hc] at h; cases h
        | true =>
          rw [hc] at h; cases Option.some.inj h
          have ⟨hl, hw⟩ := boolAndTrue hc
          exact .const id ls ty hty (natEqBoolTrue hl) (wallLeBoolSound hw)
    | ind tag lvls =>
      unfold dInferFuel at h
      cases hd : env tag with
      | none => rw [hd] at h; cases h
      | some d =>
        rw [hd] at h; dsimp only at h
        cases hl : natEqBool lvls.length d.univParams with
        | false => rw [hl] at h; cases h
        | true =>
          rw [hl] at h; cases Option.some.inj h
          exact .ind tag lvls d hd (natEqBoolTrue hl)
    | pi A B =>
      unfold dInferFuel at h
      cases hsA : dSortOfFuel env sig w Γ fuel A with
      | none => rw [hsA] at h; cases h
      | some l₁ =>
        rw [hsA] at h; dsimp only at h
        have hA := ih.sortSound Γ A l₁ hΓ hsA
        cases hsB : dSortOfFuel env sig w (.bind A :: Γ) fuel B with
        | none => rw [hsB] at h; cases h
        | some l₂ =>
          rw [hsB] at h; cases Option.some.inj h
          exact .pi hA (ih.sortSound (.bind A :: Γ) B l₂ (.bind hΓ hA) hsB)
    | lam A body =>
      unfold dInferFuel at h
      cases hsA : dSortOfFuel env sig w Γ fuel A with
      | none => rw [hsA] at h; cases h
      | some lA =>
        rw [hsA] at h; dsimp only at h
        have hA := ih.sortSound Γ A lA hΓ hsA
        cases hb : dInferFuel env sig w (.bind A :: Γ) fuel body with
        | none => rw [hb] at h; cases h
        | some B =>
          rw [hb] at h; cases Option.some.inj h
          exact .lam hA (ih.inferSound (.bind A :: Γ) body B (.bind hΓ hA) hb)
    | app fn arg =>
      unfold dInferFuel at h
      cases hf : dInferFuel env sig w Γ fuel fn with
      | none => rw [hf] at h; cases h
      | some fty =>
        rw [hf] at h; dsimp only at h
        have hfn := ih.inferSound Γ fn fty hΓ hf
        have hftyV := dHasTypeValidType he heT hs hsD hΓ hfn
        cases hpi : dWhnfToPi (dSortOfFuel env sig w Γ fuel) (dWhnfFuel env sig w Γ fuel) fty with
        | none => rw [hpi] at h; cases h
        | some ab =>
          cases ab with
          | mk A B =>
            rw [hpi] at h; dsimp only at h
            cases harg : dCheckFuel env sig w Γ fuel arg A with
            | false => rw [harg] at h; cases h
            | true =>
              rw [harg] at h; cases Option.some.inj h
              have ⟨hChF, _, l₁, _, hA, _⟩ := dWhnfToPiSound
                (fun X l => ih.sortSound Γ X l hΓ)
                (fun t T t' => ih.whnfSound Γ t T t' hΓ) hftyV hpi
              have ha := ih.checkSound Γ arg A hΓ ⟨l₁, hA⟩ harg
              exact .app (dTypeChainApply hfn hChF) ha
    | letBind ty val body =>
      unfold dInferFuel at h
      cases hsty : dSortOfFuel env sig w Γ fuel ty with
      | none => rw [hsty] at h; cases h
      | some lTy =>
        rw [hsty] at h; dsimp only at h
        have hty := ih.sortSound Γ ty lTy hΓ hsty
        cases hcv : dCheckFuel env sig w Γ fuel val ty with
        | false => rw [hcv] at h; cases h
        | true =>
          rw [hcv] at h; dsimp only at h
          have hv := ih.checkSound Γ val ty hΓ ⟨lTy, hty⟩ hcv
          cases hb : dInferFuel env sig w (.defn ty val :: Γ) fuel body with
          | none => rw [hb] at h; cases h
          | some B =>
            rw [hb] at h; cases Option.some.inj h
            exact .letBind hty hv (ih.inferSound (.defn ty val :: Γ) body B
              (.defn hΓ hty hv (dHasTypeWallBound hv)) hb)
    | fix ty body =>
      unfold dInferFuel at h
      cases hyun : w.yun with
      | false => rw [hyun] at h; cases h
      | true =>
        rw [hyun] at h; dsimp only at h
        cases hsty : dSortOfFuel env sig w Γ fuel ty with
        | none => rw [hsty] at h; cases h
        | some lTy =>
          rw [hsty] at h; dsimp only at h
          have hty := ih.sortSound Γ ty lTy hΓ hsty
          cases hcb : dCheckFuel env sig w (.bind ty :: Γ) fuel body (shift 1 0 ty) with
          | false => rw [hcb] at h; cases h
          | true =>
            rw [hcb] at h
            have hTEq := Option.some.inj h
            rw [← hTEq]
            exact .fix hyun hty (ih.checkSound (.bind ty :: Γ) body (shift 1 0 ty)
              (.bind hΓ hty) ⟨lTy, dWeakeningHead he hs hty⟩ hcb)
    | ctor tag ci lvls =>
      unfold dInferFuel at h
      cases hd : env tag with
      | none => rw [hd] at h; cases h
      | some d =>
        rw [hd] at h; dsimp only at h
        cases hc : getCtorDesc d.ctors ci with
        | none => rw [hc] at h; cases h
        | some c =>
          rw [hc] at h; dsimp only at h
          cases hl : natEqBool lvls.length d.univParams with
          | false => rw [hl] at h; cases h
          | true =>
            rw [hl] at h; cases Option.some.inj h
            exact .ctor tag ci lvls d c hd hc (natEqBoolTrue hl)
    | recTm tag recLvls =>
      unfold dInferFuel at h
      cases hd : env tag with
      | none => rw [hd] at h; cases h
      | some d =>
        rw [hd] at h; dsimp only at h
        cases hl : natEqBool recLvls.length (recLevelArity d) with
        | false => rw [hl] at h; cases h
        | true =>
          rw [hl] at h; cases Option.some.inj h
          exact .recTm tag recLvls d hd (natEqBoolTrue hl)
  -- 2. dSortOfFuel
  · intro Γ t l hΓ h
    have hNonSortTy : ∀ {u ty : DTm},
        DHasType env sig w Γ u ty →
        (match dSortOfFuel env sig w Γ fuel ty with
         | none => none
         | some lTy =>
           match dWhnfFuel env sig w Γ fuel ty (.sort lTy) with
           | some (.sort l0) => some l0
           | _ => none) = some l →
        DHasType env sig w Γ u (.sort l) := by
      intro u ty ht hty
      cases hsT : dSortOfFuel env sig w Γ fuel ty with
      | none => rw [hsT] at hty; cases hty
      | some lTy =>
        rw [hsT] at hty; dsimp only at hty
        have hTy := ih.sortSound Γ ty lTy hΓ hsT
        cases hw : dWhnfFuel env sig w Γ fuel ty (.sort lTy) with
        | none => rw [hw] at hty; cases hty
        | some wT =>
          rw [hw] at hty
          cases wT with
          | sort l0 =>
            cases Option.some.inj hty
            have ⟨hEq, hSort⟩ := ih.whnfSound Γ ty (.sort lTy) (.sort l) hΓ hTy hw
            exact .conv ht hSort hEq
          | var _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
          | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => cases hty
    have hNonSort : ∀ {u : DTm},
        (match dInferFuel env sig w Γ fuel u with
         | none => none
         | some ty =>
           match ty with
           | .sort l0 => some l0
           | _ =>
             match dSortOfFuel env sig w Γ fuel ty with
             | none => none
             | some lTy =>
               match dWhnfFuel env sig w Γ fuel ty (.sort lTy) with
               | some (.sort l0) => some l0
               | _ => none) = some l →
        DHasType env sig w Γ u (.sort l) := by
      intro u hu
      cases hi : dInferFuel env sig w Γ fuel u with
      | none => rw [hi] at hu; cases hu
      | some ty =>
        rw [hi] at hu; dsimp only at hu
        have ht := ih.inferSound Γ u ty hΓ hi
        cases ty with
        | sort l0 => cases Option.some.inj hu; exact ht
        | var _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
        | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ =>
          exact hNonSortTy ht hu
    cases t with
    | sort l0 =>
      unfold dSortOfFuel at h; cases Option.some.inj h; exact .sort l0
    | var _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
    | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ =>
      exact hNonSort h
  -- 3. dCheckFuel
  · intro Γ t T hΓ hTV h
    have hOther : ∀ {u : DTm},
        (match dInferFuel env sig w Γ fuel u with
         | none => false
         | some A => dConvType (dSortOfFuel env sig w Γ fuel) (dConvFuel env sig w Γ fuel) A T) = true →
        DHasType env sig w Γ u T := by
      intro u hu
      cases hi : dInferFuel env sig w Γ fuel u with
      | none => rw [hi] at hu; exact Bool.noConfusion hu
      | some A =>
        rw [hi] at hu; dsimp only at hu
        have ht := ih.inferSound Γ u A hΓ hi
        have hCh := dConvTypeSound
          (fun X l => ih.sortSound Γ X l hΓ)
          (fun a b T => ih.convSound Γ a b T hΓ) hu
        exact dTypeChainApply ht hCh
    cases t with
    | lam A body =>
      unfold dCheckFuel at h
      cases hsA : dSortOfFuel env sig w Γ fuel A with
      | none => rw [hsA] at h; exact Bool.noConfusion h
      | some lA =>
        rw [hsA] at h; dsimp only at h
        have hA := ih.sortSound Γ A lA hΓ hsA
        cases hpi : dWhnfToPi (dSortOfFuel env sig w Γ fuel) (dWhnfFuel env sig w Γ fuel) T with
        | none => rw [hpi] at h; exact Bool.noConfusion h
        | some dc =>
          cases dc with
          | mk dom cod =>
            rw [hpi] at h; dsimp only at h
            have ⟨_, hChBack, _, l₂, _, hCod⟩ := dWhnfToPiSound
              (fun X l => ih.sortSound Γ X l hΓ)
              (fun t T t' => ih.whnfSound Γ t T t' hΓ) hTV hpi
            cases heq : dTmEqBool A dom with
            | true =>
              rw [heq] at h; dsimp only at h
              have hAD := dTmEqBoolSound heq; subst hAD
              have hb := ih.checkSound (.bind A :: Γ) body cod (.bind hΓ hA) ⟨l₂, hCod⟩ h
              exact dTypeChainApply (.lam hA hb) hChBack
            | false =>
              rw [heq] at h; dsimp only at h
              cases hsD : dSortOfFuel env sig w Γ fuel dom with
              | none => rw [hsD] at h; exact Bool.noConfusion h
              | some lD =>
                rw [hsD] at h; dsimp only at h
                cases hlv : levelEqDec lA lD with
                | false => rw [hlv] at h; exact Bool.noConfusion h
                | true =>
                  rw [hlv] at h; dsimp only at h
                  have hDomD := ih.sortSound Γ dom lD hΓ hsD
                  have hLvl := levelEqDecSound hlv
                  have hDomA : DHasType env sig w Γ dom (.sort lA) :=
                    .conv hDomD (.sort lA) (.symm (.sortLvl hLvl))
                  cases hcv : dConvFuel env sig w Γ fuel A dom (.sort lA) with
                  | false => rw [hcv] at h; exact Bool.noConfusion h
                  | true =>
                    rw [hcv] at h; dsimp only at h
                    have hEqDom := ih.convSound Γ A dom (.sort lA) hΓ hA hDomA hcv
                    have hCodA : DHasType env sig w (.bind A :: Γ) cod (.sort l₂) :=
                      dCtxConvBind he hs hDomA (.symm hEqDom) hCod
                    have hb := ih.checkSound (.bind A :: Γ) body cod (.bind hΓ hA) ⟨l₂, hCodA⟩ h
                    have hLamDom : DHasType env sig w Γ (.lam A body) (.pi dom cod) :=
                      .conv (.lam hA hb) (.pi hDomA hCod) (.piCong hEqDom (.refl hCodA))
                    exact dTypeChainApply hLamDom hChBack
    | letBind ty val body =>
      unfold dCheckFuel at h
      cases hsty : dSortOfFuel env sig w Γ fuel ty with
      | none => rw [hsty] at h; exact Bool.noConfusion h
      | some lTy =>
        rw [hsty] at h; dsimp only at h
        have hty := ih.sortSound Γ ty lTy hΓ hsty
        cases hcv : dCheckFuel env sig w Γ fuel val ty with
        | false => rw [hcv] at h; exact Bool.noConfusion h
        | true =>
          rw [hcv] at h; dsimp only at h
          have hv := ih.checkSound Γ val ty hΓ ⟨lTy, hty⟩ hcv
          have ⟨lT, hT⟩ := hTV
          have hb := ih.checkSound (.defn ty val :: Γ) body (shift 1 0 T)
            (.defn hΓ hty hv (dHasTypeWallBound hv)) ⟨lT, dWeakeningHead he hs hT⟩ h
          have hlet : DHasType env sig w Γ (.letBind ty val body) (substTop val (shift 1 0 T)) :=
            .letBind hty hv hb
          unfold substTop at hlet; rw [substShift 0 val T] at hlet
          exact hlet
    | var _ | sort _ | const _ _ | ind _ _ | pi _ _ | app _ _
    | fix _ _ | ctor _ _ _ | recTm _ _ =>
      exact hOther h
  -- 4. dWhnfFuel
  · intro Γ t T t' hΓ ht h
    cases t with
    | var k =>
      unfold dWhnfFuel at h
      cases hv : lookupVal Γ k with
      | none => rw [hv] at h; cases Option.some.inj h; exact ⟨.refl ht, ht⟩
      | some v =>
        rw [hv] at h; dsimp only at h
        have ⟨hvT, hEq1⟩ := dSubjectReductionDeltaLocal he hs hΓ ht hv
        have ⟨hEq2, ht'⟩ := ih.whnfSound Γ v T t' hΓ hvT h
        exact ⟨.trans hEq1 hEq2, ht'⟩
    | const id ls =>
      unfold dWhnfFuel at h
      cases hu : sig.unfoldOf id with
      | none => rw [hu] at h; cases Option.some.inj h; exact ⟨.refl ht, ht⟩
      | some body =>
        rw [hu] at h; dsimp only at h
        have ⟨hbT, hEq1⟩ := dSubjectReductionDeltaConst he hs hsD ht hu
        have ⟨hEq2, ht'⟩ := ih.whnfSound Γ (instUnivTm (levelAt ls) body) T t' hΓ hbT h
        exact ⟨.trans hEq1 hEq2, ht'⟩
    | letBind ty val body =>
      unfold dWhnfFuel at h
      have ⟨hbT, hEq1⟩ := dSubjectReductionZeta he hs ht
      have ⟨hEq2, ht'⟩ := ih.whnfSound Γ (substTop val body) T t' hΓ hbT h
      exact ⟨.trans hEq1 hEq2, ht'⟩
    | app fn arg =>
      have hNonLamApp : ∀ {fn0 : DTm}, DHasType env sig w Γ (.app fn0 arg) T →
          (let tryIota : Option DTm :=
             match unappDTm (.app fn0 arg) with
             | (.recTm tag recLvls, spine) =>
               match env tag with
               | none => some (.app fn0 arg)
               | some d =>
                 let P := d.params.length
                 let C := d.ctors.length
                 let M := d.indices.length
                 match natEqBool recLvls.length (recLevelArity d) &&
                     natEqBool spine.length (P + 1 + C + M + 1) with
                 | false => some (.app fn0 arg)
                 | true =>
                   let params := listTake P spine
                   let motive := getTmOrSort0 spine P
                   let minors := listTake C (listDropDTm (P + 1) spine)
                   let major := getTmOrSort0 spine (P + 1 + C + M)
                   match dInferFuel env sig w Γ fuel major with
                   | none => some (.app fn0 arg)
                   | some majTy =>
                     match dWhnfFuel env sig w Γ fuel major majTy with
                     | none => some (.app fn0 arg)
                     | some majW =>
                       match unappDTm majW with
                       | (.ctor tag' ci _, cargs) =>
                         match natEqBool tag tag' with
                         | false => some (.app fn0 arg)
                         | true =>
                           match getCtorDesc d.ctors ci with
                           | none => some (.app fn0 arg)
                           | some c =>
                             match natEqBool cargs.length (P + c.fields.length) with
                             | false => some (.app fn0 arg)
                             | true =>
                               let fields := listDropDTm P cargs
                               let indLvls := recIndLvls d recLvls
                               let canIdxs := instRetIndices indLvls c params fields
                               let canCtor := appList (.ctor tag ci indLvls) (params ++ fields)
                               let canSpine := params ++ [motive] ++ minors ++ canIdxs ++ [canCtor]
                               let lhsCan := appList (.recTm tag recLvls) canSpine
                               let retTy := appList motive (canIdxs ++ [canCtor])
                               let rhs := iotaRhs tag ci d c recLvls params motive minors fields
                               match dSortOfFuel env sig w Γ fuel retTy with
                               | none => some (.app fn0 arg)
                               | some _ =>
                                 match dCheckFuel env sig w Γ fuel lhsCan retTy &&
                                     dCheckFuel env sig w Γ fuel rhs retTy &&
                                     dConvType (dSortOfFuel env sig w Γ fuel) (dConvFuel env sig w Γ fuel) retTy T with
                                 | false => some (.app fn0 arg)
                                 | true =>
                                   match dTmEqBool (.app fn0 arg) lhsCan ||
                                       dCheckConvSpine (dSortOfFuel env sig w Γ fuel)
                                         (dWhnfFuel env sig w Γ fuel)
                                         (dCheckFuel env sig w Γ fuel)
                                         (dConvFuel env sig w Γ fuel)
                                         (.recTm tag recLvls) (.recTm tag recLvls)
                                         (recType tag d recLvls) spine canSpine T with
                                   | true => dWhnfFuel env sig w Γ fuel rhs T
                                   | false => some (.app fn0 arg)
                       | _ => some (.app fn0 arg)
             | _ => some (.app fn0 arg)
           match dInferFuel env sig w Γ fuel fn0 with
           | none => tryIota
           | some fty =>
             match dWhnfFuel env sig w Γ fuel fn0 fty with
             | none => tryIota
             | some fn' =>
               match dTmEqBool fn0 fn' with
               | true => tryIota
               | false =>
                 match dWhnfToPi (dSortOfFuel env sig w Γ fuel) (dWhnfFuel env sig w Γ fuel) fty with
                 | none => tryIota
                 | some (A, B) =>
                   match dCheckFuel env sig w Γ fuel arg A &&
                       dConvType (dSortOfFuel env sig w Γ fuel) (dConvFuel env sig w Γ fuel) (substTop arg B) T with
                   | true => dWhnfFuel env sig w Γ fuel (.app fn' arg) T
                   | false => tryIota) = some t' →
          DEqTm env sig w Γ (.app fn0 arg) t' T ∧ DHasType env sig w Γ t' T := by
        intro fn0 ht0 h0
        have hTryIota : ∀ {res : Option DTm},
            (match unappDTm (.app fn0 arg) with
             | (.recTm tag recLvls, spine) =>
               match env tag with
               | none => some (.app fn0 arg)
               | some d =>
                 let P := d.params.length
                 let C := d.ctors.length
                 let M := d.indices.length
                 match natEqBool recLvls.length (recLevelArity d) &&
                     natEqBool spine.length (P + 1 + C + M + 1) with
                 | false => some (.app fn0 arg)
                 | true =>
                   let params := listTake P spine
                   let motive := getTmOrSort0 spine P
                   let minors := listTake C (listDropDTm (P + 1) spine)
                   let major := getTmOrSort0 spine (P + 1 + C + M)
                   match dInferFuel env sig w Γ fuel major with
                   | none => some (.app fn0 arg)
                   | some majTy =>
                     match dWhnfFuel env sig w Γ fuel major majTy with
                     | none => some (.app fn0 arg)
                     | some majW =>
                       match unappDTm majW with
                       | (.ctor tag' ci _, cargs) =>
                         match natEqBool tag tag' with
                         | false => some (.app fn0 arg)
                         | true =>
                           match getCtorDesc d.ctors ci with
                           | none => some (.app fn0 arg)
                           | some c =>
                             match natEqBool cargs.length (P + c.fields.length) with
                             | false => some (.app fn0 arg)
                             | true =>
                               let fields := listDropDTm P cargs
                               let indLvls := recIndLvls d recLvls
                               let canIdxs := instRetIndices indLvls c params fields
                               let canCtor := appList (.ctor tag ci indLvls) (params ++ fields)
                               let canSpine := params ++ [motive] ++ minors ++ canIdxs ++ [canCtor]
                               let lhsCan := appList (.recTm tag recLvls) canSpine
                               let retTy := appList motive (canIdxs ++ [canCtor])
                               let rhs := iotaRhs tag ci d c recLvls params motive minors fields
                               match dSortOfFuel env sig w Γ fuel retTy with
                               | none => some (.app fn0 arg)
                               | some _ =>
                                 match dCheckFuel env sig w Γ fuel lhsCan retTy &&
                                     dCheckFuel env sig w Γ fuel rhs retTy &&
                                     dConvType (dSortOfFuel env sig w Γ fuel) (dConvFuel env sig w Γ fuel) retTy T with
                                 | false => some (.app fn0 arg)
                                 | true =>
                                   match dTmEqBool (.app fn0 arg) lhsCan ||
                                       dCheckConvSpine (dSortOfFuel env sig w Γ fuel)
                                         (dWhnfFuel env sig w Γ fuel)
                                         (dCheckFuel env sig w Γ fuel)
                                         (dConvFuel env sig w Γ fuel)
                                         (.recTm tag recLvls) (.recTm tag recLvls)
                                         (recType tag d recLvls) spine canSpine T with
                                   | true => dWhnfFuel env sig w Γ fuel rhs T
                                   | false => some (.app fn0 arg)
                       | _ => some (.app fn0 arg)
             | _ => some (.app fn0 arg)) = res →
            res = some t' →
            DEqTm env sig w Γ (.app fn0 arg) t' T ∧ DHasType env sig w Γ t' T := by
          intro res hres hEqRes
          rw [hEqRes] at hres
          cases hun : unappDTm (.app fn0 arg) with
          | mk hd0 spine =>
            rw [hun] at hres
            cases hd0 with
            | recTm tag recLvls =>
              dsimp only at hres
              cases henv : env tag with
              | none => rw [henv] at hres; cases Option.some.inj hres; exact ⟨.refl ht0, ht0⟩
              | some d =>
                rw [henv] at hres; dsimp only at hres
                cases hlen : natEqBool recLvls.length (recLevelArity d) &&
                    natEqBool spine.length (d.params.length + 1 + d.ctors.length + d.indices.length + 1) with
                | false => rw [hlen] at hres; cases Option.some.inj hres; exact ⟨.refl ht0, ht0⟩
                | true =>
                  rw [hlen] at hres; dsimp only at hres
                  have ⟨hrB, hspB⟩ := boolAndTrue hlen
                  have hrLen := natEqBoolTrue hrB
                  have hspLen := natEqBoolTrue hspB
                  let P := d.params.length
                  let C := d.ctors.length
                  let M := d.indices.length
                  let params := listTake P spine
                  let motive := getTmOrSort0 spine P
                  let minors := listTake C (listDropDTm (P + 1) spine)
                  let major := getTmOrSort0 spine (P + 1 + C + M)
                  cases himaj : dInferFuel env sig w Γ fuel major with
                  | none => rw [himaj] at hres; cases Option.some.inj hres; exact ⟨.refl ht0, ht0⟩
                  | some majTy =>
                    rw [himaj] at hres; dsimp only at hres
                    cases hwmaj : dWhnfFuel env sig w Γ fuel major majTy with
                    | none => rw [hwmaj] at hres; cases Option.some.inj hres; exact ⟨.refl ht0, ht0⟩
                    | some majW =>
                      rw [hwmaj] at hres; dsimp only at hres
                      cases hunM : unappDTm majW with
                      | mk chd cargs =>
                        rw [hunM] at hres
                        cases chd with
                        | ctor tag' ci _ =>
                          dsimp only at hres
                          cases htEq : natEqBool tag tag' with
                          | false => rw [htEq] at hres; cases Option.some.inj hres; exact ⟨.refl ht0, ht0⟩
                          | true =>
                            rw [htEq] at hres; dsimp only at hres
                            cases hgc : getCtorDesc d.ctors ci with
                            | none => rw [hgc] at hres; cases Option.some.inj hres; exact ⟨.refl ht0, ht0⟩
                            | some c =>
                              rw [hgc] at hres; dsimp only at hres
                              cases hcl : natEqBool cargs.length (P + c.fields.length) with
                              | false => rw [hcl] at hres; cases Option.some.inj hres; exact ⟨.refl ht0, ht0⟩
                              | true =>
                                rw [hcl] at hres; dsimp only at hres
                                have hcLen := natEqBoolTrue hcl
                                let fields := listDropDTm P cargs
                                let indLvls := recIndLvls d recLvls
                                let canIdxs := instRetIndices indLvls c params fields
                                let canCtor := appList (.ctor tag ci indLvls) (params ++ fields)
                                let canSpine := params ++ [motive] ++ minors ++ canIdxs ++ [canCtor]
                                let lhsCan := appList (.recTm tag recLvls) canSpine
                                let retTy := appList motive (canIdxs ++ [canCtor])
                                let rhs := iotaRhs tag ci d c recLvls params motive minors fields
                                cases hsRet : dSortOfFuel env sig w Γ fuel retTy with
                                | none => rw [hsRet] at hres; cases Option.some.inj hres; exact ⟨.refl ht0, ht0⟩
                                | some lRet =>
                                  rw [hsRet] at hres; dsimp only at hres
                                  have hRetTy := ih.sortSound Γ retTy lRet hΓ hsRet
                                  cases hLR : dCheckFuel env sig w Γ fuel lhsCan retTy &&
                                      dCheckFuel env sig w Γ fuel rhs retTy &&
                                      dConvType (dSortOfFuel env sig w Γ fuel) (dConvFuel env sig w Γ fuel) retTy T with
                                  | false => rw [hLR] at hres; cases Option.some.inj hres; exact ⟨.refl ht0, ht0⟩
                                  | true =>
                                    rw [hLR] at hres; dsimp only at hres
                                    have ⟨hLR12, hRetConv⟩ := boolAndTrue hLR
                                    have ⟨hLB, hRB⟩ := boolAndTrue hLR12
                                    have hL := ih.checkSound Γ lhsCan retTy hΓ ⟨lRet, hRetTy⟩ hLB
                                    have hR := ih.checkSound Γ rhs retTy hΓ ⟨lRet, hRetTy⟩ hRB
                                    have hChRet := dConvTypeSound
                                      (fun X l => ih.sortSound Γ X l hΓ)
                                      (fun a b T => ih.convSound Γ a b T hΓ) hRetConv
                                    have hpLen : params.length = P :=
                                      listTakeLenLe P spine (by
                                        rw [hspLen]
                                        exact Nat.le_trans (Nat.le_add_right _ _)
                                          (Nat.le_trans (Nat.le_add_right _ _)
                                            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
                                    have hmLen : minors.length = C :=
                                      listTakeLenLe C (listDropDTm (P + 1) spine) (by
                                        rw [listDropDTmLen, hspLen, Nat.add_assoc, Nat.add_assoc, natAddSubCancelLeft]
                                        exact Nat.le_add_right _ _)
                                    have hfLen : fields.length = c.fields.length := by
                                      show (listDropDTm P cargs).length = c.fields.length
                                      rw [listDropDTmLen, hcLen, natAddSubCancelLeft]
                                    have hIota : DEqTm env sig w Γ lhsCan rhs retTy :=
                                      .iota tag ci d c recLvls params motive minors fields
                                        henv hgc hrLen hpLen hmLen hfLen hL hR
                                    have hIotaT := dTypeChainApplyEq hIota hChRet
                                    have hRT := dTypeChainApply hR hChRet
                                    cases heqLHS : dTmEqBool (.app fn0 arg) lhsCan with
                                    | true =>
                                      rw [heqLHS, Bool.true_or] at hres; dsimp only at hres
                                      have hSame := dTmEqBoolSound heqLHS
                                      rw [← hSame] at hIotaT
                                      have ⟨hEq2, ht'⟩ := ih.whnfSound Γ rhs T t' hΓ hRT hres
                                      exact ⟨.trans hIotaT hEq2, ht'⟩
                                    | false =>
                                      rw [heqLHS, Bool.false_or] at hres
                                      cases hsp : dCheckConvSpine (dSortOfFuel env sig w Γ fuel)
                                          (dWhnfFuel env sig w Γ fuel)
                                          (dCheckFuel env sig w Γ fuel)
                                          (dConvFuel env sig w Γ fuel)
                                          (.recTm tag recLvls) (.recTm tag recLvls)
                                          (recType tag d recLvls) spine canSpine T with
                                      | false => rw [hsp] at hres; cases Option.some.inj hres; exact ⟨.refl ht0, ht0⟩
                                      | true =>
                                        rw [hsp] at hres; dsimp only at hres
                                        have hRec : DHasType env sig w Γ (.recTm tag recLvls) (recType tag d recLvls) :=
                                          .recTm tag recLvls d henv hrLen
                                        have hRecTy := dHasTypeValidType he heT hs hsD hΓ hRec
                                        have hSpEq := dCheckConvSpineSound he hs
                                          (fun X l => ih.sortSound Γ X l hΓ)
                                          (fun t T t' => ih.whnfSound Γ t T t' hΓ)
                                          (fun t T => ih.checkSound Γ t T hΓ)
                                          (fun a b T => ih.convSound Γ a b T hΓ)
                                          hRecTy (.refl hRec) hsp
                                        have hAppEq : appList (.recTm tag recLvls) spine = .app fn0 arg := by
                                          have h1 := appListUnappDTm (.app fn0 arg)
                                          rw [hun] at h1; exact h1
                                        rw [hAppEq] at hSpEq
                                        have ⟨hEq2, ht'⟩ := ih.whnfSound Γ rhs T t' hΓ hRT hres
                                        exact ⟨.trans hSpEq (.trans hIotaT hEq2), ht'⟩
                        | var _ | sort _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
                        | letBind _ _ _ | fix _ _ | recTm _ _ =>
                          cases Option.some.inj hres; exact ⟨.refl ht0, ht0⟩
            | var _ | sort _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
            | letBind _ _ _ | fix _ _ | ctor _ _ _ =>
              cases Option.some.inj hres; exact ⟨.refl ht0, ht0⟩
        cases hinf : dInferFuel env sig w Γ fuel fn0 with
        | none => rw [hinf] at h0; exact hTryIota rfl h0
        | some fty =>
          rw [hinf] at h0; dsimp only at h0
          have hfn := ih.inferSound Γ fn0 fty hΓ hinf
          cases hwf : dWhnfFuel env sig w Γ fuel fn0 fty with
          | none => rw [hwf] at h0; exact hTryIota rfl h0
          | some fn' =>
            rw [hwf] at h0; dsimp only at h0
            cases hsame : dTmEqBool fn0 fn' with
            | true => rw [hsame] at h0; exact hTryIota rfl h0
            | false =>
              rw [hsame] at h0; dsimp only at h0
              cases hpi : dWhnfToPi (dSortOfFuel env sig w Γ fuel) (dWhnfFuel env sig w Γ fuel) fty with
              | none => rw [hpi] at h0; exact hTryIota rfl h0
              | some ab =>
                cases ab with
                | mk A B =>
                  rw [hpi] at h0; dsimp only at h0
                  cases hchk : dCheckFuel env sig w Γ fuel arg A &&
                      dConvType (dSortOfFuel env sig w Γ fuel) (dConvFuel env sig w Γ fuel) (substTop arg B) T with
                  | false => rw [hchk] at h0; exact hTryIota rfl h0
                  | true =>
                    rw [hchk] at h0; dsimp only at h0
                    have ⟨hArgB, hConvB⟩ := boolAndTrue hchk
                    have ⟨hEqFn, hFn'⟩ := ih.whnfSound Γ fn0 fty fn' hΓ hfn hwf
                    have hftyV := dHasTypeValidType he heT hs hsD hΓ hfn
                    have ⟨hChF, _, l₁, _, hA, _⟩ := dWhnfToPiSound
                      (fun X l => ih.sortSound Γ X l hΓ)
                      (fun t T t' => ih.whnfSound Γ t T t' hΓ) hftyV hpi
                    have ha := ih.checkSound Γ arg A hΓ ⟨l₁, hA⟩ hArgB
                    have hChT := dConvTypeSound
                      (fun X l => ih.sortSound Γ X l hΓ)
                      (fun a b T => ih.convSound Γ a b T hΓ) hConvB
                    have hAppEq : DEqTm env sig w Γ (.app fn0 arg) (.app fn' arg) T :=
                      dTypeChainApplyEq (.appCong (dTypeChainApplyEq hEqFn hChF) (.refl ha)) hChT
                    have hApp' : DHasType env sig w Γ (.app fn' arg) T :=
                      dTypeChainApply (.app (dTypeChainApply hFn' hChF) ha) hChT
                    have ⟨hEq2, ht'⟩ := ih.whnfSound Γ (.app fn' arg) T t' hΓ hApp' h0
                    exact ⟨.trans hAppEq hEq2, ht'⟩
      cases fn with
      | lam A body =>
        unfold dWhnfFuel at h; dsimp only at h
        cases hsA : dSortOfFuel env sig w Γ fuel A with
        | none => rw [hsA] at h; cases Option.some.inj h; exact ⟨.refl ht, ht⟩
        | some lA =>
          rw [hsA] at h; dsimp only at h
          have hA := ih.sortSound Γ A lA hΓ hsA
          cases hb : dInferFuel env sig w (.bind A :: Γ) fuel body with
          | none => rw [hb] at h; cases Option.some.inj h; exact ⟨.refl ht, ht⟩
          | some B =>
            rw [hb] at h; dsimp only at h
            have hB := ih.inferSound (.bind A :: Γ) body B (.bind hΓ hA) hb
            cases ha : dCheckFuel env sig w Γ fuel arg A with
            | false => rw [ha] at h; cases Option.some.inj h; exact ⟨.refl ht, ht⟩
            | true =>
              rw [ha] at h; dsimp only at h
              have harg := ih.checkSound Γ arg A hΓ ⟨lA, hA⟩ ha
              cases hct : dConvType (dSortOfFuel env sig w Γ fuel) (dConvFuel env sig w Γ fuel) (substTop arg B) T with
              | false => rw [hct] at h; cases Option.some.inj h; exact ⟨.refl ht, ht⟩
              | true =>
                rw [hct] at h; dsimp only at h
                have hCh := dConvTypeSound
                  (fun X l => ih.sortSound Γ X l hΓ)
                  (fun a b T => ih.convSound Γ a b T hΓ) hct
                have hSubT : DHasType env sig w Γ (substTop arg body) T :=
                  dTypeChainApply (dSubstTopPreservesTyping he hs hB harg) hCh
                have hBetaT : DEqTm env sig w Γ (.app (.lam A body) arg) (substTop arg body) T :=
                  dTypeChainApplyEq (.beta hA hB harg) hCh
                have ⟨hEq2, ht'⟩ := ih.whnfSound Γ (substTop arg body) T t' hΓ hSubT h
                exact ⟨.trans hBetaT hEq2, ht'⟩
      | var _ | sort _ | const _ _ | ind _ _ | pi _ _ | app _ _
      | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ =>
        exact hNonLamApp ht h
    | sort _ | ind _ _ | pi _ _ | lam _ _ | fix _ _ | ctor _ _ _ | recTm _ _ =>
      unfold dWhnfFuel at h; cases Option.some.inj h; exact ⟨.refl ht, ht⟩
  -- 5. dConvFuel
  · intro Γ a b T hΓ ha hb h
    unfold dConvFuel at h
    cases heq : dTmEqBool a b with
    | true => rw [dTmEqBoolSound heq]; exact .refl hb
    | false =>
      rw [heq] at h; dsimp only at h
      cases hlazy : (match unappDTm a, unappDTm b with
          | (.const id₁ ls₁, sp₁), (.const id₂ ls₂, sp₂) =>
            match natEqBool id₁ id₂ with
            | false => false
            | true =>
              match sig.tyOf id₁ with
              | none => false
              | some ty =>
                match natEqBool ls₁.length (sig.arity id₁) &&
                    wallLeBool (sig.wallOf id₁) w &&
                    levelListEqDec ls₁ ls₂ with
                | false => false
                | true =>
                  dCheckConvSpine (dSortOfFuel env sig w Γ fuel)
                    (dWhnfFuel env sig w Γ fuel)
                    (dCheckFuel env sig w Γ fuel)
                    (dConvFuel env sig w Γ fuel)
                    (.const id₁ ls₁) (.const id₁ ls₂) (instUnivTm (levelAt ls₁) ty) sp₁ sp₂ T
          | _, _ => false) with
      | true =>
        cases hua : unappDTm a with
        | mk ha0 sp₁ =>
          cases hub : unappDTm b with
          | mk hb0 sp₂ =>
            rw [hua, hub] at hlazy
            cases ha0 with
            | const id₁ ls₁ =>
              cases hb0 with
              | const id₂ ls₂ =>
                dsimp only at hlazy
                cases hid : natEqBool id₁ id₂ with
                | false => rw [hid] at hlazy; exact Bool.noConfusion hlazy
                | true =>
                  rw [hid] at hlazy; dsimp only at hlazy
                  have hidEq := natEqBoolTrue hid; subst hidEq
                  cases hty : sig.tyOf id₁ with
                  | none => rw [hty] at hlazy; exact Bool.noConfusion hlazy
                  | some ty =>
                    rw [hty] at hlazy; dsimp only at hlazy
                    cases hchk : natEqBool ls₁.length (sig.arity id₁) &&
                        wallLeBool (sig.wallOf id₁) w && levelListEqDec ls₁ ls₂ with
                    | false => rw [hchk] at hlazy; exact Bool.noConfusion hlazy
                    | true =>
                      rw [hchk] at hlazy; dsimp only at hlazy
                      have ⟨h12, hll⟩ := boolAndTrue hchk
                      have ⟨hlen, hwl⟩ := boolAndTrue h12
                      have hC : DHasType env sig w Γ (.const id₁ ls₁) (instUnivTm (levelAt ls₁) ty) :=
                        .const id₁ ls₁ ty hty (natEqBoolTrue hlen) (wallLeBoolSound hwl)
                      have hCTy := dHasTypeValidType he heT hs hsD hΓ hC
                      have hHead : DEqTm env sig w Γ (.const id₁ ls₁) (.const id₁ ls₂) (instUnivTm (levelAt ls₁) ty) :=
                        .constLvl id₁ ty hty (natEqBoolTrue hlen) (levelListEqDecSound hll) (wallLeBoolSound hwl)
                      have hSp := dCheckConvSpineSound he hs
                        (fun X l => ih.sortSound Γ X l hΓ)
                        (fun t T t' => ih.whnfSound Γ t T t' hΓ)
                        (fun t T => ih.checkSound Γ t T hΓ)
                        (fun a b T => ih.convSound Γ a b T hΓ)
                        hCTy hHead hlazy
                      have haEq : appList (.const id₁ ls₁) sp₁ = a := by
                        have h1 := appListUnappDTm a; rw [hua] at h1; exact h1
                      have hbEq : appList (.const id₁ ls₂) sp₂ = b := by
                        have h1 := appListUnappDTm b; rw [hub] at h1; exact h1
                      rw [haEq, hbEq] at hSp; exact hSp
              | var _ | sort _ | ind _ _ | pi _ _ | lam _ _ | app _ _
              | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact Bool.noConfusion hlazy
            | var _ | sort _ | ind _ _ | pi _ _ | lam _ _ | app _ _
            | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact Bool.noConfusion hlazy
      | false =>
        rw [hlazy] at h; dsimp only at h
        cases hwa : dWhnfFuel env sig w Γ fuel a T with
        | none => rw [hwa] at h; exact Bool.noConfusion h
        | some aW =>
          cases hwb : dWhnfFuel env sig w Γ fuel b T with
          | none => rw [hwa, hwb] at h; exact Bool.noConfusion h
          | some bW =>
            rw [hwa, hwb] at h; dsimp only at h
            have ⟨hEqA, haW⟩ := ih.whnfSound Γ a T aW hΓ ha hwa
            have ⟨hEqB, hbW⟩ := ih.whnfSound Γ b T bW hΓ hb hwb
            cases heqW : dTmEqBool aW bW with
            | true =>
              rw [dTmEqBoolSound heqW] at hEqA
              exact .trans hEqA (.symm hEqB)
            | false =>
              rw [heqW] at h; dsimp only at h
              cases hlam : (match aW, bW with
                  | .lam _ _, _ => true | _, .lam _ _ => true | _, _ => false) with
              | true =>
                rw [hlam] at h; dsimp only at h
                cases hpi : dWhnfToPi (dSortOfFuel env sig w Γ fuel) (dWhnfFuel env sig w Γ fuel) T with
                | none => rw [hpi] at h; exact Bool.noConfusion h
                | some dc =>
                  cases dc with
                  | mk dom cod =>
                    rw [hpi] at h; dsimp only at h
                    have hTV := dHasTypeValidType he heT hs hsD hΓ ha
                    have ⟨hChF, hChB, _, _, hDom, _⟩ := dWhnfToPiSound
                      (fun X l => ih.sortSound Γ X l hΓ)
                      (fun t T t' => ih.whnfSound Γ t T t' hΓ) hTV hpi
                    have haW' := dTypeChainApply haW hChF
                    have hbW' := dTypeChainApply hbW hChF
                    have haApp : DHasType env sig w (.bind dom :: Γ) (.app (shift 1 0 aW) (.var 0)) cod := by
                      have hw1 := dWeakeningHead he hs (e := .bind dom) haW'
                      have h1 : DHasType env sig w (.bind dom :: Γ) (.app (shift 1 0 aW) (.var 0))
                          (substTop (.var 0) (shift 1 1 cod)) := .app hw1 (.var rfl)
                      rw [substTopShift11] at h1; exact h1
                    have hbApp : DHasType env sig w (.bind dom :: Γ) (.app (shift 1 0 bW) (.var 0)) cod := by
                      have hw1 := dWeakeningHead he hs (e := .bind dom) hbW'
                      have h1 : DHasType env sig w (.bind dom :: Γ) (.app (shift 1 0 bW) (.var 0))
                          (substTop (.var 0) (shift 1 1 cod)) := .app hw1 (.var rfl)
                      rw [substTopShift11] at h1; exact h1
                    have hBody := ih.convSound (.bind dom :: Γ)
                      (.app (shift 1 0 aW) (.var 0)) (.app (shift 1 0 bW) (.var 0)) cod
                      (.bind hΓ hDom) haApp hbApp h
                    have hMid := dTypeChainApplyEq (dEqTmFunEta hDom haW' hbW' hBody) hChB
                    exact .trans hEqA (.trans hMid (.symm hEqB))
              | false =>
                rw [hlam] at h; dsimp only at h
                have hNeutral :
                    (match unappDTm aW, unappDTm bW with
                     | (.var k₁, sp₁), (.var k₂, sp₂) =>
                       match natEqBool k₁ k₂ with
                       | false => false
                       | true =>
                         match lookupTy Γ k₁ with
                         | none => false
                         | some hTy =>
                           dCheckConvSpine (dSortOfFuel env sig w Γ fuel)
                             (dWhnfFuel env sig w Γ fuel)
                             (dCheckFuel env sig w Γ fuel)
                             (dConvFuel env sig w Γ fuel)
                             (.var k₁) (.var k₁) hTy sp₁ sp₂ T
                     | (.const id₁ ls₁, sp₁), (.const id₂ ls₂, sp₂) =>
                       match natEqBool id₁ id₂ with
                       | false => false
                       | true =>
                         match sig.tyOf id₁ with
                         | none => false
                         | some ty =>
                           match natEqBool ls₁.length (sig.arity id₁) &&
                               wallLeBool (sig.wallOf id₁) w &&
                               levelListEqDec ls₁ ls₂ with
                           | false => false
                           | true =>
                             dCheckConvSpine (dSortOfFuel env sig w Γ fuel)
                               (dWhnfFuel env sig w Γ fuel)
                               (dCheckFuel env sig w Γ fuel)
                               (dConvFuel env sig w Γ fuel)
                               (.const id₁ ls₁) (.const id₁ ls₂) (instUnivTm (levelAt ls₁) ty) sp₁ sp₂ T
                     | (.ind t₁ ls₁, sp₁), (.ind t₂ ls₂, sp₂) =>
                       match natEqBool t₁ t₂ with
                       | false => false
                       | true =>
                         match env t₁ with
                         | none => false
                         | some d =>
                           match natEqBool ls₁.length d.univParams && levelListEqDec ls₁ ls₂ with
                           | false => false
                           | true =>
                             dCheckConvSpine (dSortOfFuel env sig w Γ fuel)
                               (dWhnfFuel env sig w Γ fuel)
                               (dCheckFuel env sig w Γ fuel)
                               (dConvFuel env sig w Γ fuel)
                               (.ind t₁ ls₁) (.ind t₁ ls₂) (indArity d ls₁) sp₁ sp₂ T
                     | (.ctor t₁ c₁ ls₁, sp₁), (.ctor t₂ c₂ ls₂, sp₂) =>
                       match natEqBool t₁ t₂ && natEqBool c₁ c₂ with
                       | false => false
                       | true =>
                         match env t₁ with
                         | none => false
                         | some d =>
                           match getCtorDesc d.ctors c₁ with
                           | none => false
                           | some c =>
                             match natEqBool ls₁.length d.univParams && levelListEqDec ls₁ ls₂ with
                             | false => false
                             | true =>
                               dCheckConvSpine (dSortOfFuel env sig w Γ fuel)
                                 (dWhnfFuel env sig w Γ fuel)
                                 (dCheckFuel env sig w Γ fuel)
                                 (dConvFuel env sig w Γ fuel)
                                 (.ctor t₁ c₁ ls₁) (.ctor t₁ c₁ ls₂) (ctorType t₁ d c ls₁) sp₁ sp₂ T
                     | (.recTm t₁ ls₁, sp₁), (.recTm t₂ ls₂, sp₂) =>
                       match natEqBool t₁ t₂ with
                       | false => false
                       | true =>
                         match env t₁ with
                         | none => false
                         | some d =>
                           match natEqBool ls₁.length (recLevelArity d) && levelListEqDec ls₁ ls₂ with
                           | false => false
                           | true =>
                             dCheckConvSpine (dSortOfFuel env sig w Γ fuel)
                               (dWhnfFuel env sig w Γ fuel)
                               (dCheckFuel env sig w Γ fuel)
                               (dConvFuel env sig w Γ fuel)
                               (.recTm t₁ ls₁) (.recTm t₁ ls₂) (recType t₁ d ls₁) sp₁ sp₂ T
                     | _, _ => false) = true →
                    DEqTm env sig w Γ aW bW T := by
                  intro hneu
                  cases hua : unappDTm aW with
                  | mk ha0 sp₁ =>
                    cases hub : unappDTm bW with
                    | mk hb0 sp₂ =>
                      rw [hua, hub] at hneu
                      have haEq : appList ha0 sp₁ = aW := by
                        have h1 := appListUnappDTm aW; rw [hua] at h1; exact h1
                      have hbEq : appList hb0 sp₂ = bW := by
                        have h1 := appListUnappDTm bW; rw [hub] at h1; exact h1
                      cases ha0 with
                      | var k₁ =>
                        cases hb0 with
                        | var k₂ =>
                          dsimp only at hneu
                          cases hk : natEqBool k₁ k₂ with
                          | false => rw [hk] at hneu; exact Bool.noConfusion hneu
                          | true =>
                            rw [hk] at hneu; dsimp only at hneu
                            have hkEq := natEqBoolTrue hk; subst hkEq
                            cases hlu : lookupTy Γ k₁ with
                            | none => rw [hlu] at hneu; exact Bool.noConfusion hneu
                            | some hTy =>
                              rw [hlu] at hneu; dsimp only at hneu
                              have hV : DHasType env sig w Γ (.var k₁) hTy := .var hlu
                              have hSp := dCheckConvSpineSound he hs
                                (fun X l => ih.sortSound Γ X l hΓ)
                                (fun t T t' => ih.whnfSound Γ t T t' hΓ)
                                (fun t T => ih.checkSound Γ t T hΓ)
                                (fun a b T => ih.convSound Γ a b T hΓ)
                                (dHasTypeValidType he heT hs hsD hΓ hV) (.refl hV) hneu
                              rw [haEq, hbEq] at hSp; exact hSp
                        | sort _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
                        | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact Bool.noConfusion hneu
                      | const id₁ ls₁ =>
                        cases hb0 with
                        | const id₂ ls₂ =>
                          dsimp only at hneu
                          cases hid : natEqBool id₁ id₂ with
                          | false => rw [hid] at hneu; exact Bool.noConfusion hneu
                          | true =>
                            rw [hid] at hneu; dsimp only at hneu
                            have hidEq := natEqBoolTrue hid; subst hidEq
                            cases hty : sig.tyOf id₁ with
                            | none => rw [hty] at hneu; exact Bool.noConfusion hneu
                            | some ty =>
                              rw [hty] at hneu; dsimp only at hneu
                              cases hc : natEqBool ls₁.length (sig.arity id₁) &&
                                  wallLeBool (sig.wallOf id₁) w && levelListEqDec ls₁ ls₂ with
                              | false => rw [hc] at hneu; exact Bool.noConfusion hneu
                              | true =>
                                rw [hc] at hneu; dsimp only at hneu
                                have ⟨h12, hll⟩ := boolAndTrue hc
                                have ⟨hlen, hwl⟩ := boolAndTrue h12
                                have hC : DHasType env sig w Γ (.const id₁ ls₁) (instUnivTm (levelAt ls₁) ty) :=
                                  .const id₁ ls₁ ty hty (natEqBoolTrue hlen) (wallLeBoolSound hwl)
                                have hSp := dCheckConvSpineSound he hs
                                  (fun X l => ih.sortSound Γ X l hΓ)
                                  (fun t T t' => ih.whnfSound Γ t T t' hΓ)
                                  (fun t T => ih.checkSound Γ t T hΓ)
                                  (fun a b T => ih.convSound Γ a b T hΓ)
                                  (dHasTypeValidType he heT hs hsD hΓ hC)
                                  (.constLvl id₁ ty hty (natEqBoolTrue hlen) (levelListEqDecSound hll) (wallLeBoolSound hwl))
                                  hneu
                                rw [haEq, hbEq] at hSp; exact hSp
                        | var _ | sort _ | ind _ _ | pi _ _ | lam _ _ | app _ _
                        | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact Bool.noConfusion hneu
                      | ind t₁ ls₁ =>
                        cases hb0 with
                        | ind t₂ ls₂ =>
                          dsimp only at hneu
                          cases ht1 : natEqBool t₁ t₂ with
                          | false => rw [ht1] at hneu; exact Bool.noConfusion hneu
                          | true =>
                            rw [ht1] at hneu; dsimp only at hneu
                            have htEq := natEqBoolTrue ht1; subst htEq
                            cases hd : env t₁ with
                            | none => rw [hd] at hneu; exact Bool.noConfusion hneu
                            | some d =>
                              rw [hd] at hneu; dsimp only at hneu
                              cases hc : natEqBool ls₁.length d.univParams && levelListEqDec ls₁ ls₂ with
                              | false => rw [hc] at hneu; exact Bool.noConfusion hneu
                              | true =>
                                rw [hc] at hneu; dsimp only at hneu
                                have ⟨hlen, hll⟩ := boolAndTrue hc
                                have hI : DHasType env sig w Γ (.ind t₁ ls₁) (indArity d ls₁) :=
                                  .ind t₁ ls₁ d hd (natEqBoolTrue hlen)
                                have hSp := dCheckConvSpineSound he hs
                                  (fun X l => ih.sortSound Γ X l hΓ)
                                  (fun t T t' => ih.whnfSound Γ t T t' hΓ)
                                  (fun t T => ih.checkSound Γ t T hΓ)
                                  (fun a b T => ih.convSound Γ a b T hΓ)
                                  (dHasTypeValidType he heT hs hsD hΓ hI)
                                  (.indLvl t₁ d hd (natEqBoolTrue hlen) (levelListEqDecSound hll))
                                  hneu
                                rw [haEq, hbEq] at hSp; exact hSp
                        | var _ | sort _ | const _ _ | pi _ _ | lam _ _ | app _ _
                        | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ => exact Bool.noConfusion hneu
                      | ctor t₁ c₁ ls₁ =>
                        cases hb0 with
                        | ctor t₂ c₂ ls₂ =>
                          dsimp only at hneu
                          cases htc : natEqBool t₁ t₂ && natEqBool c₁ c₂ with
                          | false => rw [htc] at hneu; exact Bool.noConfusion hneu
                          | true =>
                            rw [htc] at hneu; dsimp only at hneu
                            have ⟨ht1, hc1⟩ := boolAndTrue htc
                            have htEq := natEqBoolTrue ht1; subst htEq
                            have hcEq := natEqBoolTrue hc1; subst hcEq
                            cases hd : env t₁ with
                            | none => rw [hd] at hneu; exact Bool.noConfusion hneu
                            | some d =>
                              rw [hd] at hneu; dsimp only at hneu
                              cases hgc : getCtorDesc d.ctors c₁ with
                              | none => rw [hgc] at hneu; exact Bool.noConfusion hneu
                              | some c =>
                                rw [hgc] at hneu; dsimp only at hneu
                                cases hc : natEqBool ls₁.length d.univParams && levelListEqDec ls₁ ls₂ with
                                | false => rw [hc] at hneu; exact Bool.noConfusion hneu
                                | true =>
                                  rw [hc] at hneu; dsimp only at hneu
                                  have ⟨hlen, hll⟩ := boolAndTrue hc
                                  have hK : DHasType env sig w Γ (.ctor t₁ c₁ ls₁) (ctorType t₁ d c ls₁) :=
                                    .ctor t₁ c₁ ls₁ d c hd hgc (natEqBoolTrue hlen)
                                  have hSp := dCheckConvSpineSound he hs
                                    (fun X l => ih.sortSound Γ X l hΓ)
                                    (fun t T t' => ih.whnfSound Γ t T t' hΓ)
                                    (fun t T => ih.checkSound Γ t T hΓ)
                                    (fun a b T => ih.convSound Γ a b T hΓ)
                                    (dHasTypeValidType he heT hs hsD hΓ hK)
                                    (.ctorLvl t₁ c₁ d c hd hgc (natEqBoolTrue hlen) (levelListEqDecSound hll))
                                    hneu
                                  rw [haEq, hbEq] at hSp; exact hSp
                        | var _ | sort _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
                        | letBind _ _ _ | fix _ _ | recTm _ _ => exact Bool.noConfusion hneu
                      | recTm t₁ ls₁ =>
                        cases hb0 with
                        | recTm t₂ ls₂ =>
                          dsimp only at hneu
                          cases ht1 : natEqBool t₁ t₂ with
                          | false => rw [ht1] at hneu; exact Bool.noConfusion hneu
                          | true =>
                            rw [ht1] at hneu; dsimp only at hneu
                            have htEq := natEqBoolTrue ht1; subst htEq
                            cases hd : env t₁ with
                            | none => rw [hd] at hneu; exact Bool.noConfusion hneu
                            | some d =>
                              rw [hd] at hneu; dsimp only at hneu
                              cases hc : natEqBool ls₁.length (recLevelArity d) && levelListEqDec ls₁ ls₂ with
                              | false => rw [hc] at hneu; exact Bool.noConfusion hneu
                              | true =>
                                rw [hc] at hneu; dsimp only at hneu
                                have ⟨hlen, hll⟩ := boolAndTrue hc
                                have hR : DHasType env sig w Γ (.recTm t₁ ls₁) (recType t₁ d ls₁) :=
                                  .recTm t₁ ls₁ d hd (natEqBoolTrue hlen)
                                have hSp := dCheckConvSpineSound he hs
                                  (fun X l => ih.sortSound Γ X l hΓ)
                                  (fun t T t' => ih.whnfSound Γ t T t' hΓ)
                                  (fun t T => ih.checkSound Γ t T hΓ)
                                  (fun a b T => ih.convSound Γ a b T hΓ)
                                  (dHasTypeValidType he heT hs hsD hΓ hR)
                                  (.recLvl t₁ d hd (natEqBoolTrue hlen) (levelListEqDecSound hll))
                                  hneu
                                rw [haEq, hbEq] at hSp; exact hSp
                        | var _ | sort _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
                        | letBind _ _ _ | fix _ _ | ctor _ _ _ => exact Bool.noConfusion hneu
                      | sort _ | pi _ _ | lam _ _ | app _ _ | letBind _ _ _ | fix _ _ =>
                        exact Bool.noConfusion hneu
                cases aW with
                | sort l₁ =>
                  cases bW with
                  | sort l₂ =>
                    have ⟨hl, hct⟩ := boolAndTrue h
                    have hCh := dConvTypeSound
                      (fun X l => ih.sortSound Γ X l hΓ)
                      (fun a b T => ih.convSound Γ a b T hΓ) hct
                    exact .trans hEqA (.trans (dTypeChainApplyEq (.sortLvl (levelEqDecSound hl)) hCh) (.symm hEqB))
                  | var _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
                  | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ =>
                    exact .trans hEqA (.trans (hNeutral h) (.symm hEqB))
                | pi A₁ B₁ =>
                  cases bW with
                  | pi A₂ B₂ =>
                    dsimp only at h
                    cases hs1 : dSortOfFuel env sig w Γ fuel A₁ with
                    | none => rw [hs1] at h; exact Bool.noConfusion h
                    | some l₁ =>
                      cases hs2 : dSortOfFuel env sig w Γ fuel A₂ with
                      | none => rw [hs1, hs2] at h; exact Bool.noConfusion h
                      | some l₁' =>
                        rw [hs1, hs2] at h; dsimp only at h
                        cases hAchk : levelEqDec l₁ l₁' && dConvFuel env sig w Γ fuel A₁ A₂ (.sort l₁) with
                        | false => rw [hAchk] at h; exact Bool.noConfusion h
                        | true =>
                          rw [hAchk] at h; dsimp only at h
                          have ⟨hlA, hcvA⟩ := boolAndTrue hAchk
                          have hA₁ := ih.sortSound Γ A₁ l₁ hΓ hs1
                          have hA₂ := ih.sortSound Γ A₂ l₁' hΓ hs2
                          have hA₂' : DHasType env sig w Γ A₂ (.sort l₁) :=
                            .conv hA₂ (.sort l₁) (.symm (.sortLvl (levelEqDecSound hlA)))
                          have hEqDom := ih.convSound Γ A₁ A₂ (.sort l₁) hΓ hA₁ hA₂' hcvA
                          cases hsB1 : dSortOfFuel env sig w (.bind A₁ :: Γ) fuel B₁ with
                          | none => rw [hsB1] at h; exact Bool.noConfusion h
                          | some l₂ =>
                            cases hsB2 : dSortOfFuel env sig w (.bind A₁ :: Γ) fuel B₂ with
                            | none => rw [hsB1, hsB2] at h; exact Bool.noConfusion h
                            | some l₂' =>
                              rw [hsB1, hsB2] at h; dsimp only at h
                              have ⟨hB12, hct⟩ := boolAndTrue h
                              have ⟨hlB, hcvB⟩ := boolAndTrue hB12
                              have hB₁ := ih.sortSound (.bind A₁ :: Γ) B₁ l₂ (.bind hΓ hA₁) hsB1
                              have hB₂ := ih.sortSound (.bind A₁ :: Γ) B₂ l₂' (.bind hΓ hA₁) hsB2
                              have hB₂' : DHasType env sig w (.bind A₁ :: Γ) B₂ (.sort l₂) :=
                                .conv hB₂ (.sort l₂) (.symm (.sortLvl (levelEqDecSound hlB)))
                              have hEqCod := ih.convSound (.bind A₁ :: Γ) B₁ B₂ (.sort l₂)
                                (.bind hΓ hA₁) hB₁ hB₂' hcvB
                              have hCh := dConvTypeSound
                                (fun X l => ih.sortSound Γ X l hΓ)
                                (fun a b T => ih.convSound Γ a b T hΓ) hct
                              exact .trans hEqA (.trans (dTypeChainApplyEq (.piCong hEqDom hEqCod) hCh) (.symm hEqB))
                  | var _ | sort _ | const _ _ | ind _ _ | lam _ _ | app _ _
                  | letBind _ _ _ | fix _ _ | ctor _ _ _ | recTm _ _ =>
                    exact .trans hEqA (.trans (hNeutral h) (.symm hEqB))
                | fix ty₁ b₁ =>
                  cases bW with
                  | fix ty₂ b₂ =>
                    dsimp only at h
                    cases hyun : w.yun with
                    | false => rw [hyun] at h; exact Bool.noConfusion h
                    | true =>
                      rw [hyun] at h; dsimp only at h
                      cases hs1 : dSortOfFuel env sig w Γ fuel ty₁ with
                      | none => rw [hs1] at h; exact Bool.noConfusion h
                      | some l₁ =>
                        cases hs2 : dSortOfFuel env sig w Γ fuel ty₂ with
                        | none => rw [hs1, hs2] at h; exact Bool.noConfusion h
                        | some l₂ =>
                          rw [hs1, hs2] at h; dsimp only at h
                          have ⟨h12345, hct⟩ := boolAndTrue h
                          have ⟨h1234, hcvB⟩ := boolAndTrue h12345
                          have ⟨h123, hcb2⟩ := boolAndTrue h1234
                          have ⟨h12, hcb1⟩ := boolAndTrue h123
                          have ⟨hlT, hcvT⟩ := boolAndTrue h12
                          have hTy₁ := ih.sortSound Γ ty₁ l₁ hΓ hs1
                          have hTy₂ := ih.sortSound Γ ty₂ l₂ hΓ hs2
                          have hTy₂' : DHasType env sig w Γ ty₂ (.sort l₁) :=
                            .conv hTy₂ (.sort l₁) (.symm (.sortLvl (levelEqDecSound hlT)))
                          have hEqTy := ih.convSound Γ ty₁ ty₂ (.sort l₁) hΓ hTy₁ hTy₂' hcvT
                          have hShTy₁ : DHasType env sig w (.bind ty₁ :: Γ) (shift 1 0 ty₁) (.sort l₁) :=
                            dWeakeningHead he hs hTy₁
                          have hb₁ := ih.checkSound (.bind ty₁ :: Γ) b₁ (shift 1 0 ty₁) (.bind hΓ hTy₁) ⟨l₁, hShTy₁⟩ hcb1
                          have hb₂ := ih.checkSound (.bind ty₁ :: Γ) b₂ (shift 1 0 ty₁) (.bind hΓ hTy₁) ⟨l₁, hShTy₁⟩ hcb2
                          have hEqBody := ih.convSound (.bind ty₁ :: Γ) b₁ b₂ (shift 1 0 ty₁)
                            (.bind hΓ hTy₁) hb₁ hb₂ hcvB
                          have hCh := dConvTypeSound
                            (fun X l => ih.sortSound Γ X l hΓ)
                            (fun a b T => ih.convSound Γ a b T hΓ) hct
                          exact .trans hEqA (.trans (dTypeChainApplyEq (.fixCong hyun hTy₁ hEqTy hEqBody) hCh) (.symm hEqB))
                  | var _ | sort _ | const _ _ | ind _ _ | pi _ _ | lam _ _ | app _ _
                  | letBind _ _ _ | ctor _ _ _ | recTm _ _ =>
                    exact .trans hEqA (.trans (hNeutral h) (.symm hEqB))
                | var _ | const _ _ | ind _ _ | lam _ _ | app _ _
                | letBind _ _ _ | ctor _ _ _ | recTm _ _ =>
                  exact .trans hEqA (.trans (hNeutral h) (.symm hEqB))

private theorem soundAtAll {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig) :
    ∀ fuel : Nat, SoundAt env sig w fuel
  | 0 => soundAtZero env sig w
  | fuel + 1 => soundAtStep he heT hs hsD (soundAtAll he heT hs hsD fuel)

/-! ### Exported Checker Soundness Theorems -/

/-- Soundness of `dWhnfFuel` into `DEqTm` and `DHasType`. -/
theorem dWhnfFuelSound {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    {Γ : List DCtxEntry} {fuel : Nat} {t T t' : DTm}
    (hΓ : DCtxWf env sig w Γ) (ht : DHasType env sig w Γ t T)
    (hw : dWhnfFuel env sig w Γ fuel t T = some t') :
    DEqTm env sig w Γ t t' T ∧ DHasType env sig w Γ t' T :=
  (soundAtAll he heT hs hsD fuel).whnfSound Γ t T t' hΓ ht hw

/-- Soundness of function-η-aware `dConvFuel` into `DEqTm`. -/
theorem dConvFuelSound {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    {Γ : List DCtxEntry} {fuel : Nat} {a b T : DTm}
    (hΓ : DCtxWf env sig w Γ)
    (ha : DHasType env sig w Γ a T) (hb : DHasType env sig w Γ b T)
    (hconv : dConvFuel env sig w Γ fuel a b T = true) :
    DEqTm env sig w Γ a b T :=
  (soundAtAll he heT hs hsD fuel).convSound Γ a b T hΓ ha hb hconv

/-- Soundness of `dSortOfFuel` into `DHasType`. -/
theorem dSortOfFuelSound {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    {Γ : List DCtxEntry} {fuel : Nat} {t : DTm} {l : XingLevel}
    (hΓ : DCtxWf env sig w Γ) (h : dSortOfFuel env sig w Γ fuel t = some l) :
    DHasType env sig w Γ t (.sort l) :=
  (soundAtAll he heT hs hsD fuel).sortSound Γ t l hΓ h

/-- Soundness of bidirectional type inference `dInferFuel` into `DHasType`. -/
theorem dInferFuelSound {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    {Γ : List DCtxEntry} {fuel : Nat} {t T : DTm}
    (hΓ : DCtxWf env sig w Γ) (h : dInferFuel env sig w Γ fuel t = some T) :
    DHasType env sig w Γ t T :=
  (soundAtAll he heT hs hsD fuel).inferSound Γ t T hΓ h

/-- Soundness of bidirectional type checking `dCheckFuel` into `DHasType`. -/
theorem dCheckFuelSound {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    {Γ : List DCtxEntry} {fuel : Nat} {t T : DTm}
    (hΓ : DCtxWf env sig w Γ) (hT : ∃ lT, DHasType env sig w Γ T (.sort lT))
    (hchk : dCheckFuel env sig w Γ fuel t T = true) :
    DHasType env sig w Γ t T :=
  (soundAtAll he heT hs hsD fuel).checkSound Γ t T hΓ hT hchk

/-- Closed-context soundness of `dCheckFuel`. -/
theorem dCheckFuelSoundClosed {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    {fuel : Nat} {t T : DTm} {lT : XingLevel}
    (hT : DHasType env sig w [] T (.sort lT))
    (hchk : dCheckFuel env sig w [] fuel t T = true) :
    DHasType env sig w [] t T :=
  dCheckFuelSound he heT hs hsD .nil ⟨lT, hT⟩ hchk

/-- Direct closed empty-type soundness theorem for downstream consistency proofs:
    if `dCheckFuel` accepts `t` at an empty family `.ind emptyTag []` under `WallMask.li`,
    then `DHasType env sig WallMask.li [] t (.ind emptyTag [])`. -/
theorem dCheckFuelSoundEmpty {env : DescIndEnv} {sig : DSig}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    {emptyTag : Nat} {dEmpty : IndDesc}
    (hEmpty : env emptyTag = some dEmpty)
    (hUniv : dEmpty.univParams = 0)
    (hArity : indArity dEmpty [] = .sort .zero)
    {fuel : Nat} {t : DTm}
    (hchk : dCheckFuel env sig WallMask.li [] fuel t (.ind emptyTag []) = true) :
    DHasType env sig WallMask.li [] t (.ind emptyTag []) := by
  have hTy : DHasType env sig WallMask.li [] (.ind emptyTag []) (.sort .zero) := by
    have h1 : DHasType env sig WallMask.li [] (.ind emptyTag []) (indArity dEmpty []) :=
      .ind emptyTag [] dEmpty hEmpty hUniv.symm
    rw [hArity] at h1
    exact h1
  exact dCheckFuelSoundClosed he heT hs hsD hTy hchk

/-! ## 3. Concrete Executable Checker Witnesses -/

/-- Executable witness: `dCheckFuel` accepts `Eq.symm` over `wenCoreDescEnv`. -/
theorem dCheckFuelAcceptsEqSymm :
    dCheckFuel wenCoreDescEnv emptyDSig WallMask.li [] 24
      (eqSymmTm (.param 0)) (eqSymmTy (.param 0)) = true := rfl

/-- Executable witness: `dCheckFuel` accepts `Eq.subst` (large elimination) over `wenCoreDescEnv`. -/
theorem dCheckFuelAcceptsEqSubst :
    dCheckFuel wenCoreDescEnv emptyDSig WallMask.li [] 24
      (eqSubstTm (.param 0) (.param 1)) (eqSubstTy (.param 0) (.param 1)) = true := rfl

/-- Executable witness: `dCheckFuel` accepts `Eq.refl` proving `f = λ x, f x` via function `η`. -/
theorem dCheckFuelAcceptsEta :
    dCheckFuel wenCoreDescEnv emptyDSig WallMask.li [] 20
      etaWitnessTm etaWitnessTy = true := rfl

/-- Executable witness: `dConvFuel` verifies indexed `ι`-reduction on `Eq.rec ... (Eq.refl A a)`. -/
theorem dConvFuelAcceptsEqSymmIota :
    let Γ : List DCtxEntry := [.bind (.var 0), .bind (.sort .zero)]
    let m : DTm := .lam (.var 1)
      (.lam (appList (.ind tagEq [.zero]) [.var 2, .var 1, .var 0])
        (appList (.ind tagEq [.zero]) [.var 3, .var 1, .var 2]))
    let refl : DTm := appList (.ctor tagEq 0 [.zero]) [.var 1, .var 0]
    dConvFuel wenCoreDescEnv emptyDSig WallMask.li Γ 20
      (appList (.recTm tagEq [.zero, .zero]) [.var 1, .var 0, m, refl, .var 0, refl])
      refl (appList (.ind tagEq [.zero]) [.var 1, .var 0, .var 0]) = true := rfl

/-- Executable witness: `dCheckFuel` accepts a `Hidden` pure-`理` constant under `WallMask.li`. -/
theorem dCheckFuelAcceptsHiddenLi :
    dCheckFuel wenCoreDescEnv hiddenLiSig WallMask.li [] 10
      (.const 0 []) (.pi (.sort .zero) (.sort .zero)) = true := rfl

/-- Executable witness: `dConvFuel` refuses to unfold a `Hidden` constant to its body. -/
theorem dConvFuelRejectsHiddenUnfold :
    dConvFuel wenCoreDescEnv hiddenLiSig WallMask.li [] 10
      (.const 0 []) (.lam (.sort .zero) (.var 0)) (.pi (.sort .zero) (.sort .zero)) = false := rfl

/-- Executable witness: `dCheckFuel` rejects `fix` under `WallMask.li`. -/
theorem dCheckFuelRejectsFixInLi :
    dCheckFuel wenCoreDescEnv emptyDSig WallMask.li [] 10
      (.fix (.sort .zero) (.var 0)) (.sort .zero) = false := rfl

/-- Executable witness: `dCheckFuel` rejects an ill-typed application (`Prop` applied to `Prop`). -/
theorem dCheckFuelRejectsIllTyped :
    dCheckFuel wenCoreDescEnv emptyDSig WallMask.li [] 10
      (.app (.sort .zero) (.sort .zero)) (.sort .zero) = false := rfl

end Dao.Core.WenSemantics.XingDescCheck
