set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Zero-Axiom Dependent `Xing` PTS Metatheory (`Dao.Core.WenSemantics.XingDependentMeta`)

Strict Rank-0 `Init`-only (`#[]`, zero `sorry`, zero `propext`, zero `Classical.choice`,
zero `Quot.sound`, zero `.injEq` exemptions) formalization of the dependent-type PTS/CC core
of `Xing` (`wen/crates/daoli-wen-li/src/xing.rs`, `level.rs`, `check.rs`) and the 4-bit
monotonic epistemic wall lattice (`wen/crates/daoli-wen-ti/src/wall.rs`):

1. **Universe Levels (`XingLevel`, `evalLevel`, `instLevel`, `LevelEq`):**
   Models `zero`, `param`, `succ`, `max`, `imax` with semantic equivalence across all
   valuations `Nat → Nat`. Proves `instLevelEval`, `instLevelComp`, `imaxZeroRight`,
   `imaxSuccRight`, `imaxZeroLeft`, `imaxIdem`, `maxZeroLeft`, `maxZeroRight`, `maxComm`,
   `maxAssoc`, `maxIdem`, and `levelNormSound`.
2. **Epistemic 4-Bit Monotonic Wall Lattice (`WallMask`, `wallJoin`, `wallLe`):**
   Exact 4-bit encoding matching `daoli-wen-ti/src/wall.rs` (`LI = 0`, `YAN = 1`, `YUAN = 2`,
   `WEN = 4`, `YUN = 8`). Proves lattice laws and monotonic taint preservation.
3. **Dependent `Xing` Syntax (`XingTm`) & de Bruijn / Universe Algebra:**
   Covers `sort`, `var`, `const` (universe-polymorphic `Ext`/`ItemRef`), `pi`, `lam`, `app`,
   `letBind`, and `fix` (excluding `Ind`/`SelfInd`/`Ctor`/`Rec`, handled in sibling
   `XingInductiveMeta.lean`). Proves `shiftZero`, `shiftAdd`, `shiftShift`, `substShiftLt`,
   `substShiftGe`, `substShiftCancel`, `substComm`, `substCommZero`, `instUnivShift`,
   `instUnivSubst`, `instUnivId`, `instUnivComp`, and wall-invariance lemmas.
4. **Reduction, Parallel Reduction, Church-Rosser & Conversion:**
   Context-free β/ζ/δ one-step reduction (`Step`), multi-step (`Steps`), Takahashi parallel
   reduction (`ParStep`) with complete development `dev`, strict `parStepDiamond`,
   universe-level bisimulation (`TermLevelEq`), and full `Conv` yielding:
   - `convChurchRosser`
   - `convSortInj`
   - `convPiInj`
   - `convWallPreserved`
   - Operational `ExecStep` extending `Step` with `fixUnfold` (matching `xing.rs`: `Fix` is
     never unfolded by conversion).
5. **Dependent Typing (`HasType`), Regularity & Subject Reduction:**
   Full dependent typing with `Sort`, `Var` (dependent shifting `Lookup`), `Const` (universe
   instantiation + wall ceiling check), `Pi` (`imax`), `Lam`, `App`, dependent `Let`,
   `Fix` (explicitly gated on `WallMask.yun`), and `Conv`. Proves:
   - `weakening` (and `weakeningInsert`, `weakeningPrefix`)
   - `substPreservesTyping` (and `substPreservesTypingTop`)
   - `instUnivPreservesTyping`
   - `hasTypeValidType` (regularity under `SigWf` and `CtxWf`)
   - `ctxConv` (context conversion)
   - **`xingSubjectReduction`** (full β/ζ/δ + all 11 congruences)
   - **`fixUnfoldPreservesTyping`** and **`xingExecSubjectReduction`**
   - **`wallTaintMonotonic`** (and `wallTaintMonotonicExec`, `wallLiPreserved`)
6. **Non-Vacuous Witnesses:**
   - `exampleSigWf` (concrete polymorphic identity constant satisfying `SigWf`)
   - `fixInLiWallRefused` (and positive counterpart `fixInYunWallAccepted`)
   - `impredicativePropPiWitness` (`imax` collapses `Sort u → Sort 0` to `Sort 0`)

**Scope note:** `Ind`, `SelfInd`, `Ctor`, and `Rec` are excluded here and formalized by the
sibling module `XingInductiveMeta.lean`. Local `let`-definition transparency during conversion
(used in `check.rs`'s NbE `Ctx::define`) is also outside the context-free `Conv` modeled here;
`let` uses the standard syntactic dependent PTS rule `let x : A := v in b : B[0 := v]`.
Rust conversion also includes function η-equivalence; `Conv` here does not. No consistency or
normalization theorem is proved here, and `SigWf` in this file does not require declaration order: it
accepts `c := c` at any type, which Rust refuses. See `SigDeclOrdered` in `XingUnifiedMeta.lean`.
-/

namespace Dao.Core.WenSemantics.XingDependentMeta

/-! ## 1. Rank-0 Structural Arithmetic & Congruence Helpers -/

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

/-- Structural boolean `≤` on `Nat` (computes cleanly with zero axioms). -/
def natBle : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | m + 1, n + 1 => natBle m n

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

/-- Structural maximum on `Nat` (avoids any `propext` dependency in `Nat.max`). -/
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

private theorem natAddSubRight : ∀ (m n : Nat), (m + n) - n = m
  | _, 0 => rfl
  | m, n + 1 => by
    rw [Nat.add_succ, Nat.succ_sub_succ]
    exact natAddSubRight m n

private theorem natLtAddRight : ∀ {k m : Nat} (d : Nat), k < m → k < m + d :=
  fun d h => Nat.lt_of_lt_of_le h (Nat.le_add_right _ d)

private theorem natLePredOfLt : ∀ {j k : Nat}, j < k → j ≤ k - 1
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | _, _ + 1, h => Nat.le_of_succ_le_succ h

private theorem natMaxZeroLeft (b : Nat) : natMax 0 b = b := rfl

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

private theorem natMaxLeLeft : ∀ (a b : Nat), a ≤ natMax a b
  | 0, _ => Nat.zero_le _
  | a + 1, 0 => Nat.le_refl (a + 1)
  | a + 1, b + 1 => Nat.succ_le_succ (natMaxLeLeft a b)

private theorem natMaxLeRight : ∀ (a b : Nat), b ≤ natMax a b
  | 0, b => Nat.le_refl b
  | _ + 1, 0 => Nat.zero_le _
  | a + 1, b + 1 => Nat.succ_le_succ (natMaxLeRight a b)

private theorem natMaxLub : ∀ {a b c : Nat}, a ≤ c → b ≤ c → natMax a b ≤ c
  | 0, _, _, _, hb => hb
  | _ + 1, 0, _, ha, _ => ha
  | _ + 1, _ + 1, 0, ha, _ => absurd ha (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, _ + 1, ha, hb =>
    Nat.succ_le_succ (natMaxLub (Nat.le_of_succ_le_succ ha) (Nat.le_of_succ_le_succ hb))

private theorem natMaxMono {a₁ a₂ b₁ b₂ : Nat} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    natMax a₁ b₁ ≤ natMax a₂ b₂ :=
  natMaxLub (Nat.le_trans ha (natMaxLeLeft a₂ b₂)) (Nat.le_trans hb (natMaxLeRight a₂ b₂))

private theorem imaxNatZeroRight (a : Nat) : imaxNat a 0 = 0 := rfl

private theorem imaxNatSuccRight (a b : Nat) : imaxNat a (b + 1) = natMax a (b + 1) := rfl

private theorem imaxNatZeroLeft : ∀ (b : Nat), imaxNat 0 b = b
  | 0 => rfl
  | _ + 1 => rfl

private theorem imaxNatIdem : ∀ (a : Nat), imaxNat a a = a
  | 0 => rfl
  | a + 1 => natMaxIdem (a + 1)

private theorem imaxNatMono {a₁ a₂ b₁ b₂ : Nat} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    imaxNat a₁ b₁ ≤ imaxNat a₂ b₂ := by
  cases b₁ with
  | zero => exact Nat.zero_le _
  | succ b₁' =>
    cases b₂ with
    | zero => exact absurd hb (Nat.not_succ_le_zero _)
    | succ b₂' => exact natMaxMono ha hb

/-! ## 2. Universe Levels (`XingLevel`, `evalLevel`, `instLevel`, `LevelEq`) -/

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

/-- Lookup in a finite universe instantiation list (returns `.zero` out of bounds). -/
def levelAt : List XingLevel → Nat → XingLevel
  | [], _ => .zero
  | l :: _, 0 => l
  | _ :: ls, k + 1 => levelAt ls k

/-- Semantic equality across all parameter valuations. -/
def LevelEq (a b : XingLevel) : Prop :=
  ∀ val : Nat → Nat, evalLevel val a = evalLevel val b

/-- Semantic ordering across all parameter valuations. -/
def LevelLe (a b : XingLevel) : Prop :=
  ∀ val : Nat → Nat, evalLevel val a ≤ evalLevel val b

/-- Pointwise syntactic equality of universe levels modulo `LevelEq`. -/
inductive LevelListEq : List XingLevel → List XingLevel → Prop where
  | nil : LevelListEq [] []
  | cons {a b : XingLevel} {as bs : List XingLevel} :
      LevelEq a b → LevelListEq as bs → LevelListEq (a :: as) (b :: bs)

/-- Boolean equality test on `XingLevel` (used by `levelNorm`). -/
def levelEqBool : XingLevel → XingLevel → Bool
  | .zero, .zero => true
  | .param p, .param q => natEqBool p q
  | .succ a, .succ b => levelEqBool a b
  | .max a₁ b₁, .max a₂ b₂ => Bool.and (levelEqBool a₁ a₂) (levelEqBool b₁ b₂)
  | .imax a₁ b₁, .imax a₂ b₂ => Bool.and (levelEqBool a₁ a₂) (levelEqBool b₁ b₂)
  | _, _ => false

private theorem levelEqBoolSound : ∀ {a b : XingLevel}, levelEqBool a b = true → a = b
  | .zero, .zero, _ => rfl
  | .param p, .param q, h => congrArg XingLevel.param (natEqBoolTrue h)
  | .succ a, .succ b, h => congrArg XingLevel.succ (levelEqBoolSound h)
  | .max a₁ b₁, .max a₂ b₂, h =>
    match h1 : levelEqBool a₁ a₂, h2 : levelEqBool b₁ b₂ with
    | true, true => congr2 XingLevel.max (levelEqBoolSound h1) (levelEqBoolSound h2)
    | false, _ =>
      have hf : false = true := by
        change Bool.and (levelEqBool a₁ a₂) (levelEqBool b₁ b₂) = true at h
        rw [h1] at h; exact h
      Bool.noConfusion hf
    | true, false =>
      have hf : false = true := by
        change Bool.and (levelEqBool a₁ a₂) (levelEqBool b₁ b₂) = true at h
        rw [h1, h2] at h; exact h
      Bool.noConfusion hf
  | .imax a₁ b₁, .imax a₂ b₂, h =>
    match h1 : levelEqBool a₁ a₂, h2 : levelEqBool b₁ b₂ with
    | true, true => congr2 XingLevel.imax (levelEqBoolSound h1) (levelEqBoolSound h2)
    | false, _ =>
      have hf : false = true := by
        change Bool.and (levelEqBool a₁ a₂) (levelEqBool b₁ b₂) = true at h
        rw [h1] at h; exact h
      Bool.noConfusion hf
    | true, false =>
      have hf : false = true := by
        change Bool.and (levelEqBool a₁ a₂) (levelEqBool b₁ b₂) = true at h
        rw [h1, h2] at h; exact h
      Bool.noConfusion hf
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

theorem levelEqSymm {a b : XingLevel} (h : LevelEq a b) : LevelEq b a := fun val => (h val).symm

theorem levelEqTrans {a b c : XingLevel} (h1 : LevelEq a b) (h2 : LevelEq b c) : LevelEq a c :=
  fun val => (h1 val).trans (h2 val)

theorem levelEqSucc {a b : XingLevel} (h : LevelEq a b) : LevelEq (.succ a) (.succ b) :=
  fun val => congrArg Nat.succ (h val)

theorem levelEqMax {a₁ a₂ b₁ b₂ : XingLevel} (ha : LevelEq a₁ a₂) (hb : LevelEq b₁ b₂) :
    LevelEq (.max a₁ b₁) (.max a₂ b₂) :=
  fun val => congr2 natMax (ha val) (hb val)

theorem levelEqImax {a₁ a₂ b₁ b₂ : XingLevel} (ha : LevelEq a₁ a₂) (hb : LevelEq b₁ b₂) :
    LevelEq (.imax a₁ b₁) (.imax a₂ b₂) :=
  fun val => congr2 imaxNat (ha val) (hb val)

theorem levelLeRefl (a : XingLevel) : LevelLe a a := fun val => Nat.le_refl (evalLevel val a)

theorem levelLeTrans {a b c : XingLevel} (h1 : LevelLe a b) (h2 : LevelLe b c) : LevelLe a c :=
  fun val => Nat.le_trans (h1 val) (h2 val)

theorem levelLeSucc {a b : XingLevel} (h : LevelLe a b) : LevelLe (.succ a) (.succ b) :=
  fun val => Nat.succ_le_succ (h val)

theorem levelLeMax {a₁ a₂ b₁ b₂ : XingLevel} (ha : LevelLe a₁ a₂) (hb : LevelLe b₁ b₂) :
    LevelLe (.max a₁ b₁) (.max a₂ b₂) :=
  fun val => natMaxMono (ha val) (hb val)

theorem levelLeImax {a₁ a₂ b₁ b₂ : XingLevel} (ha : LevelLe a₁ a₂) (hb : LevelLe b₁ b₂) :
    LevelLe (.imax a₁ b₁) (.imax a₂ b₂) :=
  fun val => imaxNatMono (ha val) (hb val)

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

theorem imaxZeroLeft (b : XingLevel) : LevelEq (.imax .zero b) b :=
  fun val => imaxNatZeroLeft (evalLevel val b)

theorem imaxIdem (a : XingLevel) : LevelEq (.imax a a) a :=
  fun val => imaxNatIdem (evalLevel val a)

theorem maxZeroLeft (b : XingLevel) : LevelEq (.max .zero b) b := fun _ => rfl

theorem maxZeroRight (a : XingLevel) : LevelEq (.max a .zero) a :=
  fun val => natMaxZeroRight (evalLevel val a)

theorem maxIdem (a : XingLevel) : LevelEq (.max a a) a :=
  fun val => natMaxIdem (evalLevel val a)

theorem maxComm (a b : XingLevel) : LevelEq (.max a b) (.max b a) :=
  fun val => natMaxComm (evalLevel val a) (evalLevel val b)

theorem maxAssoc (a b c : XingLevel) : LevelEq (.max (.max a b) c) (.max a (.max b c)) :=
  fun val => natMaxAssoc (evalLevel val a) (evalLevel val b) (evalLevel val c)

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

/-- Sound local universe normalization matching `Level::normalize` in `daoli-wen-li/src/level.rs`. -/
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

/-- Impredicative `Prop` witness: for every universe level `u`, `Sort u → Sort 0` lands in
    `Sort 0` (i.e. `imax u 0 ≡ 0`). -/
theorem impredicativePropPiWitness (u : XingLevel) :
    LevelEq (.imax u .zero) .zero ∧ levelNorm (.imax u .zero) = .zero :=
  ⟨imaxZeroRight u, rfl⟩

/-! ## 3. Four-Bit Monotonic Epistemic Wall Lattice (`WallMask`) -/

/-- Four-bit orthogonal epistemic taint mask (`LI` is all `false`, i.e., `0`). -/
structure WallMask where
  yan  : Bool
  yuan : Bool
  wen  : Bool
  yun  : Bool

/-- Pure reason (`Wall::LI = 0`). -/
def WallMask.li : WallMask := ⟨false, false, false, false⟩
/-- Empirical check bit (`Wall::YAN = 1 << 0`). -/
def WallMask.yanBit : WallMask := ⟨true, false, false, false⟩
/-- Normative stance bit (`Wall::YUAN = 1 << 1`). -/
def WallMask.yuanBit : WallMask := ⟨false, true, false, false⟩
/-- Hearsay/asserted bit (`Wall::WEN = 1 << 2`). -/
def WallMask.wenBit : WallMask := ⟨false, false, true, false⟩
/-- General recursion / execution bit (`Wall::YUN = 1 << 3`). -/
def WallMask.yunBit : WallMask := ⟨false, false, false, true⟩

/-- Exact 4-bit encoding matching `daoli-wen-ti/src/wall.rs`. -/
def wallMaskToBits (w : WallMask) : Nat :=
  (match w.yan  with | true => 1 | false => 0) +
  (match w.yuan with | true => 2 | false => 0) +
  (match w.wen  with | true => 4 | false => 0) +
  (match w.yun  with | true => 8 | false => 0)

theorem wallMaskBitsLi : wallMaskToBits WallMask.li = 0 := rfl
theorem wallMaskBitsYan : wallMaskToBits WallMask.yanBit = 1 := rfl
theorem wallMaskBitsYuan : wallMaskToBits WallMask.yuanBit = 2 := rfl
theorem wallMaskBitsWen : wallMaskToBits WallMask.wenBit = 4 := rfl
theorem wallMaskBitsYun : wallMaskToBits WallMask.yunBit = 8 := rfl

/-- Monotonic join (bitwise OR) on the 4-bit epistemic wall lattice. -/
def wallJoin (a b : WallMask) : WallMask :=
  ⟨Bool.or a.yan b.yan, Bool.or a.yuan b.yuan, Bool.or a.wen b.wen, Bool.or a.yun b.yun⟩

/-- Componentwise implication order on `Bool`. -/
def boolLe (a b : Bool) : Prop := a = true → b = true

/-- Partial order on `WallMask` (`a ≤ b` iff every bit in `a` is set in `b`). -/
def wallLe (a b : WallMask) : Prop :=
  boolLe a.yan b.yan ∧ boolLe a.yuan b.yuan ∧ boolLe a.wen b.wen ∧ boolLe a.yun b.yun

private theorem wallMaskExt {a b : WallMask}
    (h1 : a.yan = b.yan) (h2 : a.yuan = b.yuan) (h3 : a.wen = b.wen) (h4 : a.yun = b.yun) :
    a = b := by
  cases a; cases b
  cases h1; cases h2; cases h3; cases h4
  rfl

private theorem boolOrIdem (x : Bool) : Bool.or x x = x := by cases x <;> rfl
private theorem boolOrComm (x y : Bool) : Bool.or x y = Bool.or y x := by cases x <;> cases y <;> rfl
private theorem boolOrAssoc (x y z : Bool) :
    Bool.or (Bool.or x y) z = Bool.or x (Bool.or y z) := by
  cases x <;> cases y <;> cases z <;> rfl
private theorem boolOrFalseLeft (x : Bool) : Bool.or false x = x := by cases x <;> rfl
private theorem boolOrFalseRight (x : Bool) : Bool.or x false = x := by cases x <;> rfl

private theorem boolLeRefl (x : Bool) : boolLe x x := fun h => h
private theorem boolLeTrans {x y z : Bool} (h1 : boolLe x y) (h2 : boolLe y z) : boolLe x z :=
  fun hx => h2 (h1 hx)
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

theorem wallJoinIdem (a : WallMask) : wallJoin a a = a :=
  wallMaskExt (boolOrIdem a.yan) (boolOrIdem a.yuan) (boolOrIdem a.wen) (boolOrIdem a.yun)

theorem wallJoinComm (a b : WallMask) : wallJoin a b = wallJoin b a :=
  wallMaskExt (boolOrComm a.yan b.yan) (boolOrComm a.yuan b.yuan)
    (boolOrComm a.wen b.wen) (boolOrComm a.yun b.yun)

theorem wallJoinAssoc (a b c : WallMask) :
    wallJoin (wallJoin a b) c = wallJoin a (wallJoin b c) :=
  wallMaskExt (boolOrAssoc a.yan b.yan c.yan) (boolOrAssoc a.yuan b.yuan c.yuan)
    (boolOrAssoc a.wen b.wen c.wen) (boolOrAssoc a.yun b.yun c.yun)

theorem wallJoinLiLeft (a : WallMask) : wallJoin WallMask.li a = a :=
  wallMaskExt (boolOrFalseLeft a.yan) (boolOrFalseLeft a.yuan)
    (boolOrFalseLeft a.wen) (boolOrFalseLeft a.yun)

theorem wallJoinLiRight (a : WallMask) : wallJoin a WallMask.li = a :=
  wallMaskExt (boolOrFalseRight a.yan) (boolOrFalseRight a.yuan)
    (boolOrFalseRight a.wen) (boolOrFalseRight a.yun)

theorem wallLeRefl (a : WallMask) : wallLe a a :=
  ⟨boolLeRefl a.yan, boolLeRefl a.yuan, boolLeRefl a.wen, boolLeRefl a.yun⟩

theorem wallLeTrans {a b c : WallMask} (h1 : wallLe a b) (h2 : wallLe b c) : wallLe a c :=
  ⟨boolLeTrans h1.1 h2.1, boolLeTrans h1.2.1 h2.2.1,
   boolLeTrans h1.2.2.1 h2.2.2.1, boolLeTrans h1.2.2.2 h2.2.2.2⟩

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

private theorem wallJoinDistRight (a b s : WallMask) :
    wallLe (wallJoin (wallJoin a s) (wallJoin b s)) (wallJoin (wallJoin a b) s) :=
  wallJoinLub
    (wallJoinLub
      (wallLeTrans (wallLeJoinLeft a b) (wallLeJoinLeft _ s))
      (wallLeJoinRight _ s))
    (wallJoinLub
      (wallLeTrans (wallLeJoinRight a b) (wallLeJoinLeft _ s))
      (wallLeJoinRight _ s))

private theorem wallJoinDist3Right (a b c s : WallMask) :
    wallLe (wallJoin (wallJoin a s) (wallJoin (wallJoin b s) (wallJoin c s)))
           (wallJoin (wallJoin a (wallJoin b c)) s) :=
  wallJoinLub
    (wallJoinLub
      (wallLeTrans (wallLeJoinLeft a (wallJoin b c)) (wallLeJoinLeft _ s))
      (wallLeJoinRight _ s))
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

/-! ## 4. Dependent `Xing` Syntax, de Bruijn Operations & Universe Instantiation -/

/-- Dependent PTS/CC subset of `Xing` (excluding `Ind`/`SelfInd`/`Ctor`/`Rec`, formalized in
    `XingInductiveMeta.lean`). `const` models both `Ext` and `ItemRef` with universe parameters. -/
inductive XingTm where
  | sort (lvl : XingLevel)
  | var (idx : Nat)
  | const (id : Nat) (univs : List XingLevel)
  | pi (dom : XingTm) (cod : XingTm)
  | lam (dom : XingTm) (body : XingTm)
  | app (fn : XingTm) (arg : XingTm)
  | letBind (ty : XingTm) (val : XingTm) (body : XingTm)
  | fix (ty : XingTm) (body : XingTm)

/-- Global constant signature (arity, universe-polymorphic type, optional body, wall ceiling). -/
structure Sig where
  arity  : Nat → Nat
  tyOf   : Nat → XingTm
  defOf  : Nat → Option XingTm
  wallOf : Nat → WallMask

/-! ### Explicit Constructor Projections & Discriminators (zero `.injEq`) -/

def XingTm.sortLvlOf : XingTm → XingLevel → XingLevel
  | .sort l, _ => l
  | _, d => d

def XingTm.piDomOf : XingTm → XingTm → XingTm
  | .pi a _, _ => a
  | _, d => d

def XingTm.piCodOf : XingTm → XingTm → XingTm
  | .pi _ b, _ => b
  | _, d => d

def XingTm.lamDomOf : XingTm → XingTm → XingTm
  | .lam a _, _ => a
  | _, d => d

def XingTm.lamBodyOf : XingTm → XingTm → XingTm
  | .lam _ b, _ => b
  | _, d => d

def XingTm.appFunOf : XingTm → XingTm → XingTm
  | .app f _, _ => f
  | _, d => d

def XingTm.appArgOf : XingTm → XingTm → XingTm
  | .app _ a, _ => a
  | _, d => d

def XingTm.constIdOf : XingTm → Nat → Nat
  | .const id _, _ => id
  | _, d => d

def XingTm.constUnivsOf : XingTm → List XingLevel → List XingLevel
  | .const _ ls, _ => ls
  | _, d => d

def XingTm.isSort : XingTm → Bool
  | .sort _ => true
  | _ => false

def XingTm.isPi : XingTm → Bool
  | .pi _ _ => true
  | _ => false

def XingTm.isLam : XingTm → Bool
  | .lam _ _ => true
  | _ => false

def XingTm.isFix : XingTm → Bool
  | .fix _ _ => true
  | _ => false

def XingTm.isVar : XingTm → Bool
  | .var _ => true
  | _ => false

def XingTm.isConst : XingTm → Bool
  | .const _ _ => true
  | _ => false

def XingTm.isApp : XingTm → Bool
  | .app _ _ => true
  | _ => false

def XingTm.isLet : XingTm → Bool
  | .letBind _ _ _ => true
  | _ => false

private theorem sortLvlInj {l₁ l₂ : XingLevel} (h : XingTm.sort l₁ = .sort l₂) : l₁ = l₂ :=
  congrArg (fun t => XingTm.sortLvlOf t l₁) h

private theorem piDomInj {a₁ a₂ b₁ b₂ : XingTm} (h : XingTm.pi a₁ b₁ = .pi a₂ b₂) : a₁ = a₂ :=
  congrArg (fun t => XingTm.piDomOf t a₁) h

private theorem piCodInj {a₁ a₂ b₁ b₂ : XingTm} (h : XingTm.pi a₁ b₁ = .pi a₂ b₂) : b₁ = b₂ :=
  congrArg (fun t => XingTm.piCodOf t b₁) h

private theorem lamDomInj {a₁ a₂ b₁ b₂ : XingTm} (h : XingTm.lam a₁ b₁ = .lam a₂ b₂) : a₁ = a₂ :=
  congrArg (fun t => XingTm.lamDomOf t a₁) h

private theorem lamBodyInj {a₁ a₂ b₁ b₂ : XingTm} (h : XingTm.lam a₁ b₁ = .lam a₂ b₂) : b₁ = b₂ :=
  congrArg (fun t => XingTm.lamBodyOf t b₁) h

/-! ### Exact de Bruijn Shift, Substitution, and Universe Instantiation -/

/-- Exact de Bruijn index shift: adds `d` to every free variable index `≥ c`. -/
def shift (d c : Nat) : XingTm → XingTm
  | .sort l => .sort l
  | .var k =>
    match natBle c k with
    | true => .var (k + d)
    | false => .var k
  | .const id ls => .const id ls
  | .pi dom cod => .pi (shift d c dom) (shift d (c + 1) cod)
  | .lam dom body => .lam (shift d c dom) (shift d (c + 1) body)
  | .app fn arg => .app (shift d c fn) (shift d c arg)
  | .letBind ty val body => .letBind (shift d c ty) (shift d c val) (shift d (c + 1) body)
  | .fix ty body => .fix (shift d c ty) (shift d (c + 1) body)

/-- Capture-avoiding single-variable substitution `t[j := s]`, eliminating binder `j`. -/
def substAt (j : Nat) (s : XingTm) : XingTm → XingTm
  | .sort l => .sort l
  | .var k =>
    match natCmp k j with
    | .lt => .var k
    | .eq => s
    | .gt => .var (k - 1)
  | .const id ls => .const id ls
  | .pi dom cod => .pi (substAt j s dom) (substAt (j + 1) (shift 1 0 s) cod)
  | .lam dom body => .lam (substAt j s dom) (substAt (j + 1) (shift 1 0 s) body)
  | .app fn arg => .app (substAt j s fn) (substAt j s arg)
  | .letBind ty val body =>
    .letBind (substAt j s ty) (substAt j s val) (substAt (j + 1) (shift 1 0 s) body)
  | .fix ty body => .fix (substAt j s ty) (substAt (j + 1) (shift 1 0 s) body)

/-- Simultaneous universe-level substitution across all `sort` and `const` nodes. -/
def instUniv (sub : Nat → XingLevel) : XingTm → XingTm
  | .sort l => .sort (instLevel sub l)
  | .var k => .var k
  | .const id ls => .const id (ls.map (instLevel sub))
  | .pi dom cod => .pi (instUniv sub dom) (instUniv sub cod)
  | .lam dom body => .lam (instUniv sub dom) (instUniv sub body)
  | .app fn arg => .app (instUniv sub fn) (instUniv sub arg)
  | .letBind ty val body => .letBind (instUniv sub ty) (instUniv sub val) (instUniv sub body)
  | .fix ty body => .fix (instUniv sub ty) (instUniv sub body)

/-- Monotonic epistemic wall taint of a `XingTm` under signature `sig`. -/
def termWall (sig : Sig) : XingTm → WallMask
  | .sort _ => WallMask.li
  | .var _ => WallMask.li
  | .const id _ => sig.wallOf id
  | .pi dom cod => wallJoin (termWall sig dom) (termWall sig cod)
  | .lam dom body => wallJoin (termWall sig dom) (termWall sig body)
  | .app fn arg => wallJoin (termWall sig fn) (termWall sig arg)
  | .letBind ty val body => wallJoin (termWall sig ty) (wallJoin (termWall sig val) (termWall sig body))
  | .fix ty body => wallJoin WallMask.yunBit (wallJoin (termWall sig ty) (termWall sig body))

/-- Free variables strictly below `n`. -/
def ClosedUpTo : Nat → XingTm → Prop
  | _, .sort _ => True
  | n, .var k => k < n
  | _, .const _ _ => True
  | n, .pi dom cod => ClosedUpTo n dom ∧ ClosedUpTo (n + 1) cod
  | n, .lam dom body => ClosedUpTo n dom ∧ ClosedUpTo (n + 1) body
  | n, .app fn arg => ClosedUpTo n fn ∧ ClosedUpTo n arg
  | n, .letBind ty val body => ClosedUpTo n ty ∧ ClosedUpTo n val ∧ ClosedUpTo (n + 1) body
  | n, .fix ty body => ClosedUpTo n ty ∧ ClosedUpTo (n + 1) body

/-! ### de Bruijn & Universe Commutation Lemmas -/

theorem shiftZero : ∀ (c : Nat) (t : XingTm), shift 0 c t = t
  | _, .sort _ => rfl
  | c, .var k => by
    show (match natBle c k with | true => XingTm.var (k + 0) | false => XingTm.var k) = .var k
    cases natBle c k <;> rfl
  | _, .const _ _ => rfl
  | c, .pi dom cod => congr2 XingTm.pi (shiftZero c dom) (shiftZero (c + 1) cod)
  | c, .lam dom body => congr2 XingTm.lam (shiftZero c dom) (shiftZero (c + 1) body)
  | c, .app fn arg => congr2 XingTm.app (shiftZero c fn) (shiftZero c arg)
  | c, .letBind ty val body =>
    congr3 XingTm.letBind (shiftZero c ty) (shiftZero c val) (shiftZero (c + 1) body)
  | c, .fix ty body => congr2 XingTm.fix (shiftZero c ty) (shiftZero (c + 1) body)

theorem shiftAdd : ∀ (d₁ d₂ c : Nat) (t : XingTm),
    shift d₂ c (shift d₁ c t) = shift (d₁ + d₂) c t
  | _, _, _, .sort _ => rfl
  | d₁, d₂, c, .var k => by
    cases h : natBle c k
    · show shift d₂ c (match natBle c k with
          | true => XingTm.var (k + d₁) | false => XingTm.var k) =
        (match natBle c k with
          | true => XingTm.var (k + (d₁ + d₂)) | false => XingTm.var k)
      rw [h]
      show (match natBle c k with
        | true => XingTm.var (k + d₂) | false => XingTm.var k) = XingTm.var k
      rw [h]
    · have hble' : natBle c (k + d₁) = true :=
        natBleOfLe (Nat.le_trans (natBleTrueLe h) (Nat.le_add_right k d₁))
      show shift d₂ c (match natBle c k with
          | true => XingTm.var (k + d₁) | false => XingTm.var k) =
        (match natBle c k with
          | true => XingTm.var (k + (d₁ + d₂)) | false => XingTm.var k)
      rw [h]
      show (match natBle c (k + d₁) with
        | true => XingTm.var (k + d₁ + d₂) | false => XingTm.var (k + d₁)) =
        XingTm.var (k + (d₁ + d₂))
      rw [hble']
      exact congrArg XingTm.var (Nat.add_assoc k d₁ d₂)
  | _, _, _, .const _ _ => rfl
  | d₁, d₂, c, .pi dom cod => congr2 XingTm.pi (shiftAdd d₁ d₂ c dom) (shiftAdd d₁ d₂ (c + 1) cod)
  | d₁, d₂, c, .lam dom body =>
    congr2 XingTm.lam (shiftAdd d₁ d₂ c dom) (shiftAdd d₁ d₂ (c + 1) body)
  | d₁, d₂, c, .app fn arg => congr2 XingTm.app (shiftAdd d₁ d₂ c fn) (shiftAdd d₁ d₂ c arg)
  | d₁, d₂, c, .letBind ty val body =>
    congr3 XingTm.letBind (shiftAdd d₁ d₂ c ty) (shiftAdd d₁ d₂ c val) (shiftAdd d₁ d₂ (c + 1) body)
  | d₁, d₂, c, .fix ty body =>
    congr2 XingTm.fix (shiftAdd d₁ d₂ c ty) (shiftAdd d₁ d₂ (c + 1) body)

theorem shiftShift : ∀ (d₁ d₂ c₁ c₂ : Nat), c₁ ≤ c₂ → ∀ (t : XingTm),
    shift d₂ (c₂ + d₁) (shift d₁ c₁ t) = shift d₁ c₁ (shift d₂ c₂ t)
  | _, _, _, _, _, .sort _ => rfl
  | d₁, d₂, c₁, c₂, hle, .var k => by
    cases h1 : natBle c₁ k
    · have hk_lt_c2 : k < c₂ := Nat.lt_of_lt_of_le (natBleFalseLt h1) hle
      have h2 : natBle c₂ k = false := natBleOfLt hk_lt_c2
      have h3 : natBle (c₂ + d₁) k = false := natBleOfLt (natLtAddRight d₁ hk_lt_c2)
      show shift d₂ (c₂ + d₁) (match natBle c₁ k with
          | true => XingTm.var (k + d₁) | false => XingTm.var k) =
        shift d₁ c₁ (match natBle c₂ k with
          | true => XingTm.var (k + d₂) | false => XingTm.var k)
      rw [h1, h2]
      show (match natBle (c₂ + d₁) k with
          | true => XingTm.var (k + d₂) | false => XingTm.var k) =
        (match natBle c₁ k with
          | true => XingTm.var (k + d₁) | false => XingTm.var k)
      rw [h3, h1]
    · cases h2 : natBle c₂ k
      · have h3 : natBle (c₂ + d₁) (k + d₁) = false :=
          natBleOfLt (Nat.add_lt_add_right (natBleFalseLt h2) d₁)
        show shift d₂ (c₂ + d₁) (match natBle c₁ k with
            | true => XingTm.var (k + d₁) | false => XingTm.var k) =
          shift d₁ c₁ (match natBle c₂ k with
            | true => XingTm.var (k + d₂) | false => XingTm.var k)
        rw [h1, h2]
        show (match natBle (c₂ + d₁) (k + d₁) with
            | true => XingTm.var (k + d₁ + d₂) | false => XingTm.var (k + d₁)) =
          (match natBle c₁ k with
            | true => XingTm.var (k + d₁) | false => XingTm.var k)
        rw [h3, h1]
      · have hc2_le_k : c₂ ≤ k := natBleTrueLe h2
        have h3 : natBle (c₂ + d₁) (k + d₁) = true := natBleOfLe (Nat.add_le_add_right hc2_le_k d₁)
        have h4 : natBle c₁ (k + d₂) = true :=
          natBleOfLe (Nat.le_trans hle (Nat.le_trans hc2_le_k (Nat.le_add_right k d₂)))
        show shift d₂ (c₂ + d₁) (match natBle c₁ k with
            | true => XingTm.var (k + d₁) | false => XingTm.var k) =
          shift d₁ c₁ (match natBle c₂ k with
            | true => XingTm.var (k + d₂) | false => XingTm.var k)
        rw [h1, h2]
        show (match natBle (c₂ + d₁) (k + d₁) with
            | true => XingTm.var (k + d₁ + d₂) | false => XingTm.var (k + d₁)) =
          (match natBle c₁ (k + d₂) with
            | true => XingTm.var (k + d₂ + d₁) | false => XingTm.var (k + d₂))
        rw [h3, h4]
        exact congrArg XingTm.var
          ((Nat.add_assoc k d₁ d₂).trans
            ((congrArg (Nat.add k) (Nat.add_comm d₁ d₂)).trans
              (Nat.add_assoc k d₂ d₁).symm))
  | _, _, _, _, _, .const _ _ => rfl
  | d₁, d₂, c₁, c₂, hle, .pi dom cod => by
    have ih := shiftShift d₁ d₂ (c₁ + 1) (c₂ + 1) (Nat.succ_le_succ hle) cod
    rw [Nat.succ_add c₂ d₁] at ih
    exact congr2 XingTm.pi (shiftShift d₁ d₂ c₁ c₂ hle dom) ih
  | d₁, d₂, c₁, c₂, hle, .lam dom body => by
    have ih := shiftShift d₁ d₂ (c₁ + 1) (c₂ + 1) (Nat.succ_le_succ hle) body
    rw [Nat.succ_add c₂ d₁] at ih
    exact congr2 XingTm.lam (shiftShift d₁ d₂ c₁ c₂ hle dom) ih
  | d₁, d₂, c₁, c₂, hle, .app fn arg =>
    congr2 XingTm.app (shiftShift d₁ d₂ c₁ c₂ hle fn) (shiftShift d₁ d₂ c₁ c₂ hle arg)
  | d₁, d₂, c₁, c₂, hle, .letBind ty val body => by
    have ih := shiftShift d₁ d₂ (c₁ + 1) (c₂ + 1) (Nat.succ_le_succ hle) body
    rw [Nat.succ_add c₂ d₁] at ih
    exact congr3 XingTm.letBind (shiftShift d₁ d₂ c₁ c₂ hle ty) (shiftShift d₁ d₂ c₁ c₂ hle val) ih
  | d₁, d₂, c₁, c₂, hle, .fix ty body => by
    have ih := shiftShift d₁ d₂ (c₁ + 1) (c₂ + 1) (Nat.succ_le_succ hle) body
    rw [Nat.succ_add c₂ d₁] at ih
    exact congr2 XingTm.fix (shiftShift d₁ d₂ c₁ c₂ hle ty) ih

/-- Shifting commutes with substitution when `c ≤ j`. -/
theorem shiftSubstLt : ∀ (d c j : Nat), c ≤ j → ∀ (s t : XingTm),
    shift d c (substAt j s t) = substAt (j + d) (shift d c s) (shift d c t)
  | _, _, _, _, _, .sort _ => rfl
  | d, c, j, hle, s, .var k => by
    show shift d c (match natCmp k j with
        | .lt => XingTm.var k | .eq => s | .gt => XingTm.var (k - 1)) =
      substAt (j + d) (shift d c s) (match natBle c k with
        | true => XingTm.var (k + d) | false => XingTm.var k)
    cases hc : natCmp k j with
    | lt =>
      have hk_lt_j : k < j := natCmpLtSpec hc
      cases hb : natBle c k with
      | false =>
        have hk_lt_jd : k < j + d := natLtAddRight d hk_lt_j
        show (match natBle c k with | true => XingTm.var (k + d) | false => XingTm.var k) =
          (match natCmp k (j + d) with
            | .lt => XingTm.var k | .eq => shift d c s | .gt => XingTm.var (k - 1))
        rw [hb, natCmpOfLt hk_lt_jd]
      | true =>
        have hkd_lt_jd : k + d < j + d := Nat.add_lt_add_right hk_lt_j d
        show (match natBle c k with | true => XingTm.var (k + d) | false => XingTm.var k) =
          (match natCmp (k + d) (j + d) with
            | .lt => XingTm.var (k + d) | .eq => shift d c s | .gt => XingTm.var (k + d - 1))
        rw [hb, natCmpOfLt hkd_lt_jd]
    | eq =>
      have hkeq : k = j := natCmpEqSpec hc
      rw [hkeq]
      have hb : natBle c j = true := natBleOfLe hle
      show shift d c s =
        substAt (j + d) (shift d c s) (match natBle c j with
          | true => XingTm.var (j + d) | false => XingTm.var j)
      rw [hb]
      show shift d c s = (match natCmp (j + d) (j + d) with
        | .lt => XingTm.var (j + d) | .eq => shift d c s | .gt => XingTm.var (j + d - 1))
      rw [natCmpOfEq rfl]
    | gt =>
      have hj_lt_k : j < k := natCmpGtSpec hc
      have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le j) hj_lt_k
      have hc_le_km1 : c ≤ k - 1 := Nat.le_trans hle (natLePredOfLt hj_lt_k)
      have hb1 : natBle c (k - 1) = true := natBleOfLe hc_le_km1
      have hb2 : natBle c k = true := natBleOfLe (Nat.le_trans hle (Nat.le_of_lt hj_lt_k))
      have hjd_lt_kd : j + d < k + d := Nat.add_lt_add_right hj_lt_k d
      show (match natBle c (k - 1) with
          | true => XingTm.var ((k - 1) + d) | false => XingTm.var (k - 1)) =
        substAt (j + d) (shift d c s) (match natBle c k with
          | true => XingTm.var (k + d) | false => XingTm.var k)
      rw [hb1, hb2]
      show XingTm.var ((k - 1) + d) = (match natCmp (k + d) (j + d) with
        | .lt => XingTm.var (k + d) | .eq => shift d c s | .gt => XingTm.var (k + d - 1))
      rw [natCmpOfGt hjd_lt_kd]
      exact congrArg XingTm.var (natPredAdd hk_pos)
  | _, _, _, _, _, .const _ _ => rfl
  | d, c, j, hle, s, .pi dom cod => by
    have hs := shiftShift 1 d 0 c (Nat.zero_le c) s
    have ih := shiftSubstLt d (c + 1) (j + 1) (Nat.succ_le_succ hle) (shift 1 0 s) cod
    rw [hs, Nat.succ_add j d] at ih
    exact congr2 XingTm.pi (shiftSubstLt d c j hle s dom) ih
  | d, c, j, hle, s, .lam dom body => by
    have hs := shiftShift 1 d 0 c (Nat.zero_le c) s
    have ih := shiftSubstLt d (c + 1) (j + 1) (Nat.succ_le_succ hle) (shift 1 0 s) body
    rw [hs, Nat.succ_add j d] at ih
    exact congr2 XingTm.lam (shiftSubstLt d c j hle s dom) ih
  | d, c, j, hle, s, .app fn arg =>
    congr2 XingTm.app (shiftSubstLt d c j hle s fn) (shiftSubstLt d c j hle s arg)
  | d, c, j, hle, s, .letBind ty val body => by
    have hs := shiftShift 1 d 0 c (Nat.zero_le c) s
    have ih := shiftSubstLt d (c + 1) (j + 1) (Nat.succ_le_succ hle) (shift 1 0 s) body
    rw [hs, Nat.succ_add j d] at ih
    exact congr3 XingTm.letBind (shiftSubstLt d c j hle s ty) (shiftSubstLt d c j hle s val) ih
  | d, c, j, hle, s, .fix ty body => by
    have hs := shiftShift 1 d 0 c (Nat.zero_le c) s
    have ih := shiftSubstLt d (c + 1) (j + 1) (Nat.succ_le_succ hle) (shift 1 0 s) body
    rw [hs, Nat.succ_add j d] at ih
    exact congr2 XingTm.fix (shiftSubstLt d c j hle s ty) ih

/-- Shifting commutes with substitution when `j ≤ c`. -/
theorem shiftSubstGe : ∀ (d c j : Nat), j ≤ c → ∀ (s t : XingTm),
    shift d c (substAt j s t) = substAt j (shift d c s) (shift d (c + 1) t)
  | _, _, _, _, _, .sort _ => rfl
  | d, c, j, hle, s, .var k => by
    show shift d c (match natCmp k j with
        | .lt => XingTm.var k | .eq => s | .gt => XingTm.var (k - 1)) =
      substAt j (shift d c s) (match natBle (c + 1) k with
        | true => XingTm.var (k + d) | false => XingTm.var k)
    cases hc : natCmp k j with
    | lt =>
      have hk_lt_j : k < j := natCmpLtSpec hc
      have hk_lt_c : k < c := Nat.lt_of_lt_of_le hk_lt_j hle
      have hb1 : natBle c k = false := natBleOfLt hk_lt_c
      have hb2 : natBle (c + 1) k = false := natBleOfLt (Nat.lt_trans hk_lt_c (Nat.lt_succ_self c))
      show (match natBle c k with | true => XingTm.var (k + d) | false => XingTm.var k) =
        substAt j (shift d c s) (match natBle (c + 1) k with
          | true => XingTm.var (k + d) | false => XingTm.var k)
      rw [hb1, hb2]
      show XingTm.var k = (match natCmp k j with
        | .lt => XingTm.var k | .eq => shift d c s | .gt => XingTm.var (k - 1))
      rw [hc]
    | eq =>
      have hkeq : k = j := natCmpEqSpec hc
      rw [hkeq]
      have hb2 : natBle (c + 1) j = false := natBleOfLt (Nat.lt_succ_of_le hle)
      show shift d c s =
        substAt j (shift d c s) (match natBle (c + 1) j with
          | true => XingTm.var (j + d) | false => XingTm.var j)
      rw [hb2]
      show shift d c s = (match natCmp j j with
        | .lt => XingTm.var j | .eq => shift d c s | .gt => XingTm.var (j - 1))
      rw [natCmpOfEq rfl]
    | gt =>
      have hj_lt_k : j < k := natCmpGtSpec hc
      have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le j) hj_lt_k
      cases hb1 : natBle c (k - 1) with
      | false =>
        have hkm1_lt_c : k - 1 < c := natBleFalseLt hb1
        have hk_lt_c1 : k < c + 1 := by
          have hs : (k - 1) + 1 < c + 1 := Nat.succ_lt_succ hkm1_lt_c
          rwa [natPredAddOne hk_pos] at hs
        have hb2 : natBle (c + 1) k = false := natBleOfLt hk_lt_c1
        show (match natBle c (k - 1) with
            | true => XingTm.var ((k - 1) + d) | false => XingTm.var (k - 1)) =
          substAt j (shift d c s) (match natBle (c + 1) k with
            | true => XingTm.var (k + d) | false => XingTm.var k)
        rw [hb1, hb2]
        show XingTm.var (k - 1) = (match natCmp k j with
          | .lt => XingTm.var k | .eq => shift d c s | .gt => XingTm.var (k - 1))
        rw [hc]
      | true =>
        have hc_le_km1 : c ≤ k - 1 := natBleTrueLe hb1
        have hc1_le_k : c + 1 ≤ k := by
          have hs : c + 1 ≤ (k - 1) + 1 := Nat.succ_le_succ hc_le_km1
          rwa [natPredAddOne hk_pos] at hs
        have hb2 : natBle (c + 1) k = true := natBleOfLe hc1_le_k
        have hj_lt_kd : j < k + d := natLtAddRight d hj_lt_k
        show (match natBle c (k - 1) with
            | true => XingTm.var ((k - 1) + d) | false => XingTm.var (k - 1)) =
          substAt j (shift d c s) (match natBle (c + 1) k with
            | true => XingTm.var (k + d) | false => XingTm.var k)
        rw [hb1, hb2]
        show XingTm.var ((k - 1) + d) = (match natCmp (k + d) j with
          | .lt => XingTm.var (k + d) | .eq => shift d c s | .gt => XingTm.var (k + d - 1))
        rw [natCmpOfGt hj_lt_kd]
        exact congrArg XingTm.var (natPredAdd hk_pos)
  | _, _, _, _, _, .const _ _ => rfl
  | d, c, j, hle, s, .pi dom cod => by
    have hs := shiftShift 1 d 0 c (Nat.zero_le c) s
    have ih := shiftSubstGe d (c + 1) (j + 1) (Nat.succ_le_succ hle) (shift 1 0 s) cod
    rw [hs] at ih
    exact congr2 XingTm.pi (shiftSubstGe d c j hle s dom) ih
  | d, c, j, hle, s, .lam dom body => by
    have hs := shiftShift 1 d 0 c (Nat.zero_le c) s
    have ih := shiftSubstGe d (c + 1) (j + 1) (Nat.succ_le_succ hle) (shift 1 0 s) body
    rw [hs] at ih
    exact congr2 XingTm.lam (shiftSubstGe d c j hle s dom) ih
  | d, c, j, hle, s, .app fn arg =>
    congr2 XingTm.app (shiftSubstGe d c j hle s fn) (shiftSubstGe d c j hle s arg)
  | d, c, j, hle, s, .letBind ty val body => by
    have hs := shiftShift 1 d 0 c (Nat.zero_le c) s
    have ih := shiftSubstGe d (c + 1) (j + 1) (Nat.succ_le_succ hle) (shift 1 0 s) body
    rw [hs] at ih
    exact congr3 XingTm.letBind (shiftSubstGe d c j hle s ty) (shiftSubstGe d c j hle s val) ih
  | d, c, j, hle, s, .fix ty body => by
    have hs := shiftShift 1 d 0 c (Nat.zero_le c) s
    have ih := shiftSubstGe d (c + 1) (j + 1) (Nat.succ_le_succ hle) (shift 1 0 s) body
    rw [hs] at ih
    exact congr2 XingTm.fix (shiftSubstGe d c j hle s ty) ih

/-- Standard alias for `shiftSubstLt` matching the prompt theorem list. -/
theorem substShift (d c j : Nat) (hle : c ≤ j) (s t : XingTm) :
    shift d c (substAt j s t) = substAt (j + d) (shift d c s) (shift d c t) :=
  shiftSubstLt d c j hle s t

/-- Substituting into a term freshly shifted over position `j` cancels the shift. -/
theorem substShiftCancel : ∀ (c d j : Nat), c ≤ j → j ≤ c + d → ∀ (s t : XingTm),
    substAt j s (shift (d + 1) c t) = shift d c t
  | _, _, _, _, _, _, .sort _ => rfl
  | c, d, j, hlo, hhi, s, .var k => by
    cases hb : natBle c k with
    | false =>
      have hk_lt_c : k < c := natBleFalseLt hb
      have hk_lt_j : k < j := Nat.lt_of_lt_of_le hk_lt_c hlo
      show substAt j s (match natBle c k with
          | true => XingTm.var (k + (d + 1)) | false => XingTm.var k) =
        (match natBle c k with | true => XingTm.var (k + d) | false => XingTm.var k)
      rw [hb]
      show (match natCmp k j with
        | .lt => XingTm.var k | .eq => s | .gt => XingTm.var (k - 1)) = XingTm.var k
      rw [natCmpOfLt hk_lt_j]
    | true =>
      have hc_le_k : c ≤ k := natBleTrueLe hb
      have hj_lt_k : j < k + (d + 1) := by
        have h1 : c + d ≤ k + d := Nat.add_le_add_right hc_le_k d
        have h2 : j ≤ k + d := Nat.le_trans hhi h1
        exact Nat.lt_succ_of_le h2
      show substAt j s (match natBle c k with
          | true => XingTm.var (k + (d + 1)) | false => XingTm.var k) =
        (match natBle c k with | true => XingTm.var (k + d) | false => XingTm.var k)
      rw [hb]
      show (match natCmp (k + (d + 1)) j with
        | .lt => XingTm.var (k + (d + 1)) | .eq => s | .gt => XingTm.var (k + (d + 1) - 1)) =
        XingTm.var (k + d)
      rw [natCmpOfGt hj_lt_k]
      rfl
  | _, _, _, _, _, _, .const _ _ => rfl
  | c, d, j, hlo, hhi, s, .pi dom cod => by
    have hhi' : j + 1 ≤ (c + 1) + d := by
      rw [Nat.succ_add c d]
      exact Nat.succ_le_succ hhi
    exact congr2 XingTm.pi
      (substShiftCancel c d j hlo hhi s dom)
      (substShiftCancel (c + 1) d (j + 1) (Nat.succ_le_succ hlo) hhi' (shift 1 0 s) cod)
  | c, d, j, hlo, hhi, s, .lam dom body => by
    have hhi' : j + 1 ≤ (c + 1) + d := by
      rw [Nat.succ_add c d]
      exact Nat.succ_le_succ hhi
    exact congr2 XingTm.lam
      (substShiftCancel c d j hlo hhi s dom)
      (substShiftCancel (c + 1) d (j + 1) (Nat.succ_le_succ hlo) hhi' (shift 1 0 s) body)
  | c, d, j, hlo, hhi, s, .app fn arg =>
    congr2 XingTm.app (substShiftCancel c d j hlo hhi s fn) (substShiftCancel c d j hlo hhi s arg)
  | c, d, j, hlo, hhi, s, .letBind ty val body => by
    have hhi' : j + 1 ≤ (c + 1) + d := by
      rw [Nat.succ_add c d]
      exact Nat.succ_le_succ hhi
    exact congr3 XingTm.letBind
      (substShiftCancel c d j hlo hhi s ty)
      (substShiftCancel c d j hlo hhi s val)
      (substShiftCancel (c + 1) d (j + 1) (Nat.succ_le_succ hlo) hhi' (shift 1 0 s) body)
  | c, d, j, hlo, hhi, s, .fix ty body => by
    have hhi' : j + 1 ≤ (c + 1) + d := by
      rw [Nat.succ_add c d]
      exact Nat.succ_le_succ hhi
    exact congr2 XingTm.fix
      (substShiftCancel c d j hlo hhi s ty)
      (substShiftCancel (c + 1) d (j + 1) (Nat.succ_le_succ hlo) hhi' (shift 1 0 s) body)

theorem substShiftCancelOne (c : Nat) (s t : XingTm) :
    substAt c s (shift 1 c t) = t := by
  have h := substShiftCancel c 0 c (Nat.le_refl c) (Nat.le_refl c) s t
  rwa [shiftZero c t] at h

/-- Substitution lemma / commutation for `i ≤ j`:
    `t[i := u][j := s] = t[j + 1 := ↑_i s][i := u[j := s]]`. -/
theorem substComm : ∀ (i j : Nat), i ≤ j → ∀ (u s t : XingTm),
    substAt j s (substAt i u t) =
      substAt i (substAt j s u) (substAt (j + 1) (shift 1 i s) t)
  | _, _, _, _, _, .sort _ => rfl
  | i, j, hle, u, s, .var k => by
    cases hki : natCmp k i with
    | lt =>
      have hk_lt_i : k < i := natCmpLtSpec hki
      have hk_lt_j : k < j := Nat.lt_of_lt_of_le hk_lt_i hle
      have hk_lt_j1 : k < j + 1 := Nat.lt_trans hk_lt_j (Nat.lt_succ_self j)
      show substAt j s (match natCmp k i with
          | .lt => XingTm.var k | .eq => u | .gt => XingTm.var (k - 1)) =
        substAt i (substAt j s u) (match natCmp k (j + 1) with
          | .lt => XingTm.var k | .eq => shift 1 i s | .gt => XingTm.var (k - 1))
      rw [hki, natCmpOfLt hk_lt_j1]
      show (match natCmp k j with
          | .lt => XingTm.var k | .eq => s | .gt => XingTm.var (k - 1)) =
        (match natCmp k i with
          | .lt => XingTm.var k | .eq => substAt j s u | .gt => XingTm.var (k - 1))
      rw [natCmpOfLt hk_lt_j, hki]
    | eq =>
      have hkeq : k = i := natCmpEqSpec hki
      rw [hkeq]
      have hi_lt_j1 : i < j + 1 := Nat.lt_succ_of_le hle
      show substAt j s (match natCmp i i with
          | .lt => XingTm.var i | .eq => u | .gt => XingTm.var (i - 1)) =
        substAt i (substAt j s u) (match natCmp i (j + 1) with
          | .lt => XingTm.var i | .eq => shift 1 i s | .gt => XingTm.var (i - 1))
      rw [natCmpOfEq rfl, natCmpOfLt hi_lt_j1]
      show substAt j s u = (match natCmp i i with
        | .lt => XingTm.var i | .eq => substAt j s u | .gt => XingTm.var (i - 1))
      rw [natCmpOfEq rfl]
    | gt =>
      have hi_lt_k : i < k := natCmpGtSpec hki
      have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le i) hi_lt_k
      cases hkj1 : natCmp k (j + 1) with
      | lt =>
        have hkm1_lt_j : k - 1 < j := natPredLt (natCmpLtSpec hkj1) hk_pos
        show substAt j s (match natCmp k i with
            | .lt => XingTm.var k | .eq => u | .gt => XingTm.var (k - 1)) =
          substAt i (substAt j s u) (match natCmp k (j + 1) with
            | .lt => XingTm.var k | .eq => shift 1 i s | .gt => XingTm.var (k - 1))
        rw [hki, hkj1]
        show (match natCmp (k - 1) j with
            | .lt => XingTm.var (k - 1) | .eq => s | .gt => XingTm.var (k - 1 - 1)) =
          (match natCmp k i with
            | .lt => XingTm.var k | .eq => substAt j s u | .gt => XingTm.var (k - 1))
        rw [natCmpOfLt hkm1_lt_j, hki]
      | eq =>
        have hkeq : k = j + 1 := natCmpEqSpec hkj1
        rw [hkeq]
        show substAt j s (match natCmp (j + 1) i with
            | .lt => XingTm.var (j + 1) | .eq => u | .gt => XingTm.var j) =
          substAt i (substAt j s u) (match natCmp (j + 1) (j + 1) with
            | .lt => XingTm.var (j + 1) | .eq => shift 1 i s | .gt => XingTm.var j)
        rw [natCmpOfGt (Nat.lt_succ_of_le hle), natCmpOfEq rfl]
        show (match natCmp j j with
            | .lt => XingTm.var j | .eq => s | .gt => XingTm.var (j - 1)) =
          substAt i (substAt j s u) (shift 1 i s)
        rw [natCmpOfEq rfl]
        exact (substShiftCancelOne i (substAt j s u) s).symm
      | gt =>
        have hj1_lt_k : j + 1 < k := natCmpGtSpec hkj1
        have hj_lt_km1 : j < k - 1 := natPredGt hj1_lt_k
        have hi_lt_km1 : i < k - 1 := Nat.lt_of_le_of_lt hle hj_lt_km1
        show substAt j s (match natCmp k i with
            | .lt => XingTm.var k | .eq => u | .gt => XingTm.var (k - 1)) =
          substAt i (substAt j s u) (match natCmp k (j + 1) with
            | .lt => XingTm.var k | .eq => shift 1 i s | .gt => XingTm.var (k - 1))
        rw [hki, hkj1]
        show (match natCmp (k - 1) j with
            | .lt => XingTm.var (k - 1) | .eq => s | .gt => XingTm.var (k - 1 - 1)) =
          (match natCmp (k - 1) i with
            | .lt => XingTm.var (k - 1) | .eq => substAt j s u | .gt => XingTm.var (k - 1 - 1))
        rw [natCmpOfGt hj_lt_km1, natCmpOfGt hi_lt_km1]
  | _, _, _, _, _, .const _ _ => rfl
  | i, j, hle, u, s, .pi dom cod => by
    have hu := shiftSubstLt 1 0 j (Nat.zero_le j) s u
    have hs := shiftShift 1 1 0 i (Nat.zero_le i) s
    have ih := substComm (i + 1) (j + 1) (Nat.succ_le_succ hle) (shift 1 0 u) (shift 1 0 s) cod
    rw [← hu, hs] at ih
    exact congr2 XingTm.pi (substComm i j hle u s dom) ih
  | i, j, hle, u, s, .lam dom body => by
    have hu := shiftSubstLt 1 0 j (Nat.zero_le j) s u
    have hs := shiftShift 1 1 0 i (Nat.zero_le i) s
    have ih := substComm (i + 1) (j + 1) (Nat.succ_le_succ hle) (shift 1 0 u) (shift 1 0 s) body
    rw [← hu, hs] at ih
    exact congr2 XingTm.lam (substComm i j hle u s dom) ih
  | i, j, hle, u, s, .app fn arg =>
    congr2 XingTm.app (substComm i j hle u s fn) (substComm i j hle u s arg)
  | i, j, hle, u, s, .letBind ty val body => by
    have hu := shiftSubstLt 1 0 j (Nat.zero_le j) s u
    have hs := shiftShift 1 1 0 i (Nat.zero_le i) s
    have ih := substComm (i + 1) (j + 1) (Nat.succ_le_succ hle) (shift 1 0 u) (shift 1 0 s) body
    rw [← hu, hs] at ih
    exact congr3 XingTm.letBind (substComm i j hle u s ty) (substComm i j hle u s val) ih
  | i, j, hle, u, s, .fix ty body => by
    have hu := shiftSubstLt 1 0 j (Nat.zero_le j) s u
    have hs := shiftShift 1 1 0 i (Nat.zero_le i) s
    have ih := substComm (i + 1) (j + 1) (Nat.succ_le_succ hle) (shift 1 0 u) (shift 1 0 s) body
    rw [← hu, hs] at ih
    exact congr2 XingTm.fix (substComm i j hle u s ty) ih

/-- β-reduction commutation specialization of `substComm` (`i = 0`). -/
theorem substCommZero (j : Nat) (u s t : XingTm) :
    substAt j s (substAt 0 u t) =
      substAt 0 (substAt j s u) (substAt (j + 1) (shift 1 0 s) t) :=
  substComm 0 j (Nat.zero_le j) u s t

theorem shiftClosed : ∀ {c d : Nat} {t : XingTm}, ClosedUpTo c t → shift d c t = t
  | _, _, .sort _, _ => rfl
  | c, _, .var k, h => by
    show (match natBle c k with | true => XingTm.var (k + _) | false => XingTm.var k) = .var k
    rw [natBleOfLt h]
  | _, _, .const _ _, _ => rfl
  | _, _, .pi dom cod, ⟨h1, h2⟩ => congr2 XingTm.pi (shiftClosed h1) (shiftClosed h2)
  | _, _, .lam dom body, ⟨h1, h2⟩ => congr2 XingTm.lam (shiftClosed h1) (shiftClosed h2)
  | _, _, .app fn arg, ⟨h1, h2⟩ => congr2 XingTm.app (shiftClosed h1) (shiftClosed h2)
  | _, _, .letBind ty val body, ⟨h1, h2, h3⟩ =>
    congr3 XingTm.letBind (shiftClosed h1) (shiftClosed h2) (shiftClosed h3)
  | _, _, .fix ty body, ⟨h1, h2⟩ => congr2 XingTm.fix (shiftClosed h1) (shiftClosed h2)

theorem substClosed : ∀ {j : Nat} {s t : XingTm}, ClosedUpTo j t → substAt j s t = t
  | _, _, .sort _, _ => rfl
  | _, _, .var k, h => by
    show (match natCmp k _ with | .lt => XingTm.var k | .eq => _ | .gt => XingTm.var (k - 1)) = .var k
    rw [natCmpOfLt h]
  | _, _, .const _ _, _ => rfl
  | _, _, .pi dom cod, ⟨h1, h2⟩ => congr2 XingTm.pi (substClosed h1) (substClosed h2)
  | _, _, .lam dom body, ⟨h1, h2⟩ => congr2 XingTm.lam (substClosed h1) (substClosed h2)
  | _, _, .app fn arg, ⟨h1, h2⟩ => congr2 XingTm.app (substClosed h1) (substClosed h2)
  | _, _, .letBind ty val body, ⟨h1, h2, h3⟩ =>
    congr3 XingTm.letBind (substClosed h1) (substClosed h2) (substClosed h3)
  | _, _, .fix ty body, ⟨h1, h2⟩ => congr2 XingTm.fix (substClosed h1) (substClosed h2)

theorem closedMono : ∀ {m n : Nat} {t : XingTm}, m ≤ n → ClosedUpTo m t → ClosedUpTo n t
  | _, _, .sort _, _, _ => trivial
  | _, _, .var _, hle, hk => Nat.lt_of_lt_of_le hk hle
  | _, _, .const _ _, _, _ => trivial
  | _, _, .pi _ _, hle, ⟨h1, h2⟩ =>
    ⟨closedMono hle h1, closedMono (Nat.succ_le_succ hle) h2⟩
  | _, _, .lam _ _, hle, ⟨h1, h2⟩ =>
    ⟨closedMono hle h1, closedMono (Nat.succ_le_succ hle) h2⟩
  | _, _, .app _ _, hle, ⟨h1, h2⟩ => ⟨closedMono hle h1, closedMono hle h2⟩
  | _, _, .letBind _ _ _, hle, ⟨h1, h2, h3⟩ =>
    ⟨closedMono hle h1, closedMono hle h2, closedMono (Nat.succ_le_succ hle) h3⟩
  | _, _, .fix _ _, hle, ⟨h1, h2⟩ =>
    ⟨closedMono hle h1, closedMono (Nat.succ_le_succ hle) h2⟩

theorem closedInstUniv (sub : Nat → XingLevel) :
    ∀ {n : Nat} {t : XingTm}, ClosedUpTo n t → ClosedUpTo n (instUniv sub t)
  | _, .sort _, _ => trivial
  | _, .var _, h => h
  | _, .const _ _, _ => trivial
  | _, .pi _ _, ⟨h1, h2⟩ => ⟨closedInstUniv sub h1, closedInstUniv sub h2⟩
  | _, .lam _ _, ⟨h1, h2⟩ => ⟨closedInstUniv sub h1, closedInstUniv sub h2⟩
  | _, .app _ _, ⟨h1, h2⟩ => ⟨closedInstUniv sub h1, closedInstUniv sub h2⟩
  | _, .letBind _ _ _, ⟨h1, h2, h3⟩ =>
    ⟨closedInstUniv sub h1, closedInstUniv sub h2, closedInstUniv sub h3⟩
  | _, .fix _ _, ⟨h1, h2⟩ => ⟨closedInstUniv sub h1, closedInstUniv sub h2⟩

theorem instUnivShift (sub : Nat → XingLevel) :
    ∀ (d c : Nat) (t : XingTm), instUniv sub (shift d c t) = shift d c (instUniv sub t)
  | _, _, .sort _ => rfl
  | d, c, .var k => by
    show instUniv sub (match natBle c k with
        | true => XingTm.var (k + d) | false => XingTm.var k) =
      (match natBle c k with | true => XingTm.var (k + d) | false => XingTm.var k)
    cases natBle c k <;> rfl
  | _, _, .const _ _ => rfl
  | d, c, .pi dom cod => congr2 XingTm.pi (instUnivShift sub d c dom) (instUnivShift sub d (c + 1) cod)
  | d, c, .lam dom body =>
    congr2 XingTm.lam (instUnivShift sub d c dom) (instUnivShift sub d (c + 1) body)
  | d, c, .app fn arg => congr2 XingTm.app (instUnivShift sub d c fn) (instUnivShift sub d c arg)
  | d, c, .letBind ty val body =>
    congr3 XingTm.letBind (instUnivShift sub d c ty) (instUnivShift sub d c val)
      (instUnivShift sub d (c + 1) body)
  | d, c, .fix ty body =>
    congr2 XingTm.fix (instUnivShift sub d c ty) (instUnivShift sub d (c + 1) body)

theorem instUnivSubst (sub : Nat → XingLevel) :
    ∀ (j : Nat) (s t : XingTm),
      instUniv sub (substAt j s t) = substAt j (instUniv sub s) (instUniv sub t)
  | _, _, .sort _ => rfl
  | j, s, .var k => by
    show instUniv sub (match natCmp k j with
        | .lt => XingTm.var k | .eq => s | .gt => XingTm.var (k - 1)) =
      (match natCmp k j with
        | .lt => XingTm.var k | .eq => instUniv sub s | .gt => XingTm.var (k - 1))
    cases natCmp k j <;> rfl
  | _, _, .const _ _ => rfl
  | j, s, .pi dom cod => by
    have ih := instUnivSubst sub (j + 1) (shift 1 0 s) cod
    rw [instUnivShift sub 1 0 s] at ih
    exact congr2 XingTm.pi (instUnivSubst sub j s dom) ih
  | j, s, .lam dom body => by
    have ih := instUnivSubst sub (j + 1) (shift 1 0 s) body
    rw [instUnivShift sub 1 0 s] at ih
    exact congr2 XingTm.lam (instUnivSubst sub j s dom) ih
  | j, s, .app fn arg =>
    congr2 XingTm.app (instUnivSubst sub j s fn) (instUnivSubst sub j s arg)
  | j, s, .letBind ty val body => by
    have ih := instUnivSubst sub (j + 1) (shift 1 0 s) body
    rw [instUnivShift sub 1 0 s] at ih
    exact congr3 XingTm.letBind (instUnivSubst sub j s ty) (instUnivSubst sub j s val) ih
  | j, s, .fix ty body => by
    have ih := instUnivSubst sub (j + 1) (shift 1 0 s) body
    rw [instUnivShift sub 1 0 s] at ih
    exact congr2 XingTm.fix (instUnivSubst sub j s ty) ih

theorem instUnivId : ∀ (t : XingTm), instUniv XingLevel.param t = t
  | .sort l => congrArg XingTm.sort (instLevelId l)
  | .var _ => rfl
  | .const id ls =>
    congrArg (XingTm.const id) (by
      induction ls with
      | nil => rfl
      | cons l ls ih => exact congr2 List.cons (instLevelId l) ih)
  | .pi dom cod => congr2 XingTm.pi (instUnivId dom) (instUnivId cod)
  | .lam dom body => congr2 XingTm.lam (instUnivId dom) (instUnivId body)
  | .app fn arg => congr2 XingTm.app (instUnivId fn) (instUnivId arg)
  | .letBind ty val body => congr3 XingTm.letBind (instUnivId ty) (instUnivId val) (instUnivId body)
  | .fix ty body => congr2 XingTm.fix (instUnivId ty) (instUnivId body)

theorem instUnivComp (s₁ s₂ : Nat → XingLevel) :
    ∀ (t : XingTm),
      instUniv s₂ (instUniv s₁ t) = instUniv (fun p => instLevel s₂ (s₁ p)) t
  | .sort l => congrArg XingTm.sort (instLevelComp s₁ s₂ l)
  | .var _ => rfl
  | .const id ls =>
    congrArg (XingTm.const id) (by
      induction ls with
      | nil => rfl
      | cons l ls ih => exact congr2 List.cons (instLevelComp s₁ s₂ l) ih)
  | .pi dom cod => congr2 XingTm.pi (instUnivComp s₁ s₂ dom) (instUnivComp s₁ s₂ cod)
  | .lam dom body => congr2 XingTm.lam (instUnivComp s₁ s₂ dom) (instUnivComp s₁ s₂ body)
  | .app fn arg => congr2 XingTm.app (instUnivComp s₁ s₂ fn) (instUnivComp s₁ s₂ arg)
  | .letBind ty val body =>
    congr3 XingTm.letBind (instUnivComp s₁ s₂ ty) (instUnivComp s₁ s₂ val) (instUnivComp s₁ s₂ body)
  | .fix ty body => congr2 XingTm.fix (instUnivComp s₁ s₂ ty) (instUnivComp s₁ s₂ body)

theorem instUnivConstDef (sub : Nat → XingLevel) (ls : List XingLevel) (d : XingTm) :
    instUniv sub (instUniv (levelAt ls) d) = instUniv (levelAt (ls.map (instLevel sub))) d := by
  rw [instUnivComp (levelAt ls) sub d]
  have hfn : ∀ (l : XingLevel),
      instLevel (fun p => instLevel sub (levelAt ls p)) l =
      instLevel (levelAt (ls.map (instLevel sub))) l := by
    intro l
    induction l with
    | zero => rfl
    | param p => exact (levelAtMap sub ls p).symm
    | succ a ih => exact congrArg XingLevel.succ ih
    | max a b iha ihb => exact congr2 XingLevel.max iha ihb
    | imax a b iha ihb => exact congr2 XingLevel.imax iha ihb
  have htm : ∀ (t : XingTm),
      instUniv (fun p => instLevel sub (levelAt ls p)) t =
      instUniv (levelAt (ls.map (instLevel sub))) t := by
    intro t
    induction t with
    | sort l => exact congrArg XingTm.sort (hfn l)
    | var _ => rfl
    | const id us =>
      exact congrArg (XingTm.const id) (by
        induction us with
        | nil => rfl
        | cons u us ih => exact congr2 List.cons (hfn u) ih)
    | pi a b iha ihb => exact congr2 XingTm.pi iha ihb
    | lam a b iha ihb => exact congr2 XingTm.lam iha ihb
    | app a b iha ihb => exact congr2 XingTm.app iha ihb
    | letBind a b c iha ihb ihc => exact congr3 XingTm.letBind iha ihb ihc
    | fix a b iha ihb => exact congr2 XingTm.fix iha ihb
  exact htm d

theorem listLengthMap {α β : Type} (f : α → β) : ∀ (ls : List α), (ls.map f).length = ls.length
  | [] => rfl
  | _ :: ls => congrArg Nat.succ (listLengthMap f ls)

/-! ### Wall Taint Invariance under de Bruijn & Universe Operations -/

theorem termWallShift (sig : Sig) :
    ∀ (d c : Nat) (t : XingTm), termWall sig (shift d c t) = termWall sig t
  | _, _, .sort _ => rfl
  | d, c, .var k => by
    show termWall sig (match natBle c k with
      | true => XingTm.var (k + d) | false => XingTm.var k) = WallMask.li
    cases natBle c k <;> rfl
  | _, _, .const _ _ => rfl
  | d, c, .pi dom cod => congr2 wallJoin (termWallShift sig d c dom) (termWallShift sig d (c + 1) cod)
  | d, c, .lam dom body =>
    congr2 wallJoin (termWallShift sig d c dom) (termWallShift sig d (c + 1) body)
  | d, c, .app fn arg => congr2 wallJoin (termWallShift sig d c fn) (termWallShift sig d c arg)
  | d, c, .letBind ty val body =>
    congr2 wallJoin (termWallShift sig d c ty)
      (congr2 wallJoin (termWallShift sig d c val) (termWallShift sig d (c + 1) body))
  | d, c, .fix ty body =>
    congrArg (wallJoin WallMask.yunBit)
      (congr2 wallJoin (termWallShift sig d c ty) (termWallShift sig d (c + 1) body))

theorem termWallInstUniv (sig : Sig) (sub : Nat → XingLevel) :
    ∀ (t : XingTm), termWall sig (instUniv sub t) = termWall sig t
  | .sort _ => rfl
  | .var _ => rfl
  | .const _ _ => rfl
  | .pi dom cod => congr2 wallJoin (termWallInstUniv sig sub dom) (termWallInstUniv sig sub cod)
  | .lam dom body => congr2 wallJoin (termWallInstUniv sig sub dom) (termWallInstUniv sig sub body)
  | .app fn arg => congr2 wallJoin (termWallInstUniv sig sub fn) (termWallInstUniv sig sub arg)
  | .letBind ty val body =>
    congr2 wallJoin (termWallInstUniv sig sub ty)
      (congr2 wallJoin (termWallInstUniv sig sub val) (termWallInstUniv sig sub body))
  | .fix ty body =>
    congrArg (wallJoin WallMask.yunBit)
      (congr2 wallJoin (termWallInstUniv sig sub ty) (termWallInstUniv sig sub body))

theorem termWallSubstAtLe (sig : Sig) :
    ∀ (j : Nat) (s t : XingTm),
      wallLe (termWall sig (substAt j s t)) (wallJoin (termWall sig t) (termWall sig s))
  | _, _, .sort _ => wallLeLi _
  | j, s, .var k => by
    show wallLe (termWall sig (match natCmp k j with
      | .lt => XingTm.var k | .eq => s | .gt => XingTm.var (k - 1)))
      (wallJoin WallMask.li (termWall sig s))
    cases natCmp k j
    · exact wallLeLi _
    · exact wallLeJoinRight WallMask.li (termWall sig s)
    · exact wallLeLi _
  | _, s, .const id _ => wallLeJoinLeft (sig.wallOf id) (termWall sig s)
  | j, s, .pi dom cod => by
    have ih1 := termWallSubstAtLe sig j s dom
    have ih2 := termWallSubstAtLe sig (j + 1) (shift 1 0 s) cod
    rw [termWallShift sig 1 0 s] at ih2
    exact wallLeTrans (wallJoinMono ih1 ih2) (wallJoinDistRight _ _ _)
  | j, s, .lam dom body => by
    have ih1 := termWallSubstAtLe sig j s dom
    have ih2 := termWallSubstAtLe sig (j + 1) (shift 1 0 s) body
    rw [termWallShift sig 1 0 s] at ih2
    exact wallLeTrans (wallJoinMono ih1 ih2) (wallJoinDistRight _ _ _)
  | j, s, .app fn arg =>
    wallLeTrans (wallJoinMono (termWallSubstAtLe sig j s fn) (termWallSubstAtLe sig j s arg))
      (wallJoinDistRight _ _ _)
  | j, s, .letBind ty val body => by
    have ih1 := termWallSubstAtLe sig j s ty
    have ih2 := termWallSubstAtLe sig j s val
    have ih3 := termWallSubstAtLe sig (j + 1) (shift 1 0 s) body
    rw [termWallShift sig 1 0 s] at ih3
    exact wallLeTrans (wallJoinMono ih1 (wallJoinMono ih2 ih3)) (wallJoinDist3Right _ _ _ _)
  | j, s, .fix ty body => by
    have ih1 := termWallSubstAtLe sig j s ty
    have ih2 := termWallSubstAtLe sig (j + 1) (shift 1 0 s) body
    rw [termWallShift sig 1 0 s] at ih2
    exact wallLeTrans (wallJoinMono (wallLeRefl WallMask.yunBit) (wallJoinMono ih1 ih2))
      (wallJoinDistFixRight _ _ _)

/-! ## 5. Reduction (`Step`, `Steps`), Parallel Reduction (`ParStep`), Church-Rosser & `Conv` -/

/-- Well-formedness predicates on `Sig` used by reduction metatheory (derived from `SigWf`). -/
def SigClosed (sig : Sig) : Prop :=
  ∀ id d, sig.defOf id = some d → ClosedUpTo 0 d

/-- Wall-bound predicate on `Sig`: every transparent body respects its constant's wall ceiling. -/
def SigWallBound (sig : Sig) : Prop :=
  ∀ id d, sig.defOf id = some d → wallLe (termWall sig d) (sig.wallOf id)

/-- Structural equality of terms modulo semantic universe-level equivalence (`LevelEq`). -/
inductive TermLevelEq : XingTm → XingTm → Prop where
  | sort {l₁ l₂ : XingLevel} : LevelEq l₁ l₂ → TermLevelEq (.sort l₁) (.sort l₂)
  | var (k : Nat) : TermLevelEq (.var k) (.var k)
  | const (id : Nat) {ls₁ ls₂ : List XingLevel} :
      LevelListEq ls₁ ls₂ → TermLevelEq (.const id ls₁) (.const id ls₂)
  | pi {a₁ a₂ b₁ b₂ : XingTm} :
      TermLevelEq a₁ a₂ → TermLevelEq b₁ b₂ → TermLevelEq (.pi a₁ b₁) (.pi a₂ b₂)
  | lam {a₁ a₂ b₁ b₂ : XingTm} :
      TermLevelEq a₁ a₂ → TermLevelEq b₁ b₂ → TermLevelEq (.lam a₁ b₁) (.lam a₂ b₂)
  | app {f₁ f₂ a₁ a₂ : XingTm} :
      TermLevelEq f₁ f₂ → TermLevelEq a₁ a₂ → TermLevelEq (.app f₁ a₁) (.app f₂ a₂)
  | letBind {t₁ t₂ v₁ v₂ b₁ b₂ : XingTm} :
      TermLevelEq t₁ t₂ → TermLevelEq v₁ v₂ → TermLevelEq b₁ b₂ →
      TermLevelEq (.letBind t₁ v₁ b₁) (.letBind t₂ v₂ b₂)
  | fix {t₁ t₂ b₁ b₂ : XingTm} :
      TermLevelEq t₁ t₂ → TermLevelEq b₁ b₂ → TermLevelEq (.fix t₁ b₁) (.fix t₂ b₂)

theorem termLevelEqRefl : ∀ (t : XingTm), TermLevelEq t t
  | .sort l => .sort (levelEqRefl l)
  | .var k => .var k
  | .const id ls => .const id (levelListEqRefl ls)
  | .pi a b => .pi (termLevelEqRefl a) (termLevelEqRefl b)
  | .lam a b => .lam (termLevelEqRefl a) (termLevelEqRefl b)
  | .app f a => .app (termLevelEqRefl f) (termLevelEqRefl a)
  | .letBind ty v b => .letBind (termLevelEqRefl ty) (termLevelEqRefl v) (termLevelEqRefl b)
  | .fix ty b => .fix (termLevelEqRefl ty) (termLevelEqRefl b)

theorem termLevelEqSymm : ∀ {t₁ t₂ : XingTm}, TermLevelEq t₁ t₂ → TermLevelEq t₂ t₁
  | _, _, .sort h => .sort (levelEqSymm h)
  | _, _, .var k => .var k
  | _, _, .const id h => .const id (levelListEqSymm h)
  | _, _, .pi ha hb => .pi (termLevelEqSymm ha) (termLevelEqSymm hb)
  | _, _, .lam ha hb => .lam (termLevelEqSymm ha) (termLevelEqSymm hb)
  | _, _, .app hf ha => .app (termLevelEqSymm hf) (termLevelEqSymm ha)
  | _, _, .letBind ht hv hb => .letBind (termLevelEqSymm ht) (termLevelEqSymm hv) (termLevelEqSymm hb)
  | _, _, .fix ht hb => .fix (termLevelEqSymm ht) (termLevelEqSymm hb)

theorem termLevelEqTrans :
    ∀ {t₁ t₂ t₃ : XingTm}, TermLevelEq t₁ t₂ → TermLevelEq t₂ t₃ → TermLevelEq t₁ t₃
  | _, _, _, .sort h1, .sort h2 => .sort (levelEqTrans h1 h2)
  | _, _, _, .var k, .var _ => .var k
  | _, _, _, .const id h1, .const _ h2 => .const id (levelListEqTrans h1 h2)
  | _, _, _, .pi ha1 hb1, .pi ha2 hb2 => .pi (termLevelEqTrans ha1 ha2) (termLevelEqTrans hb1 hb2)
  | _, _, _, .lam ha1 hb1, .lam ha2 hb2 => .lam (termLevelEqTrans ha1 ha2) (termLevelEqTrans hb1 hb2)
  | _, _, _, .app hf1 ha1, .app hf2 ha2 => .app (termLevelEqTrans hf1 hf2) (termLevelEqTrans ha1 ha2)
  | _, _, _, .letBind ht1 hv1 hb1, .letBind ht2 hv2 hb2 =>
    .letBind (termLevelEqTrans ht1 ht2) (termLevelEqTrans hv1 hv2) (termLevelEqTrans hb1 hb2)
  | _, _, _, .fix ht1 hb1, .fix ht2 hb2 => .fix (termLevelEqTrans ht1 ht2) (termLevelEqTrans hb1 hb2)

theorem termLevelEqShift (d c : Nat) :
    ∀ {t₁ t₂ : XingTm}, TermLevelEq t₁ t₂ → TermLevelEq (shift d c t₁) (shift d c t₂)
  | _, _, .sort h => .sort h
  | _, _, .var k => termLevelEqRefl _
  | _, _, .const id h => .const id h
  | _, _, .pi ha hb => .pi (termLevelEqShift d c ha) (termLevelEqShift d (c + 1) hb)
  | _, _, .lam ha hb => .lam (termLevelEqShift d c ha) (termLevelEqShift d (c + 1) hb)
  | _, _, .app hf ha => .app (termLevelEqShift d c hf) (termLevelEqShift d c ha)
  | _, _, .letBind ht hv hb =>
    .letBind (termLevelEqShift d c ht) (termLevelEqShift d c hv) (termLevelEqShift d (c + 1) hb)
  | _, _, .fix ht hb => .fix (termLevelEqShift d c ht) (termLevelEqShift d (c + 1) hb)

theorem termLevelEqSubst (j : Nat) :
    ∀ {s₁ s₂ t₁ t₂ : XingTm}, TermLevelEq s₁ s₂ → TermLevelEq t₁ t₂ →
      TermLevelEq (substAt j s₁ t₁) (substAt j s₂ t₂)
  | _, _, _, _, _, .sort h => .sort h
  | _, _, _, _, hs, .var k => by
    show TermLevelEq (match natCmp k j with
        | .lt => XingTm.var k | .eq => _ | .gt => XingTm.var (k - 1))
      (match natCmp k j with
        | .lt => XingTm.var k | .eq => _ | .gt => XingTm.var (k - 1))
    cases natCmp k j
    · exact .var k
    · exact hs
    · exact .var (k - 1)
  | _, _, _, _, _, .const id h => .const id h
  | _, _, _, _, hs, .pi ha hb =>
    .pi (termLevelEqSubst j hs ha) (termLevelEqSubst (j + 1) (termLevelEqShift 1 0 hs) hb)
  | _, _, _, _, hs, .lam ha hb =>
    .lam (termLevelEqSubst j hs ha) (termLevelEqSubst (j + 1) (termLevelEqShift 1 0 hs) hb)
  | _, _, _, _, hs, .app hf ha =>
    .app (termLevelEqSubst j hs hf) (termLevelEqSubst j hs ha)
  | _, _, _, _, hs, .letBind ht hv hb =>
    .letBind (termLevelEqSubst j hs ht) (termLevelEqSubst j hs hv)
      (termLevelEqSubst (j + 1) (termLevelEqShift 1 0 hs) hb)
  | _, _, _, _, hs, .fix ht hb =>
    .fix (termLevelEqSubst j hs ht) (termLevelEqSubst (j + 1) (termLevelEqShift 1 0 hs) hb)

theorem termLevelEqInstUniv {s₁ s₂ : Nat → XingLevel} (hs : ∀ p, LevelEq (s₁ p) (s₂ p)) :
    ∀ {t₁ t₂ : XingTm}, TermLevelEq t₁ t₂ → TermLevelEq (instUniv s₁ t₁) (instUniv s₂ t₂)
  | _, _, .sort (l₁ := l₁) (l₂ := l₂) h =>
    .sort (fun val => by
      have hc := instLevelCongr hs l₁ val
      exact hc.trans (by
        rw [instLevelEval val s₂ l₁, instLevelEval val s₂ l₂]
        exact h (fun p => evalLevel val (s₂ p))))
  | _, _, .var k => .var k
  | _, _, .const id h =>
    .const id (levelListEqTrans (by
      clear id
      induction h with
      | nil => exact .nil
      | cons hl _ ih => exact .cons (instLevelCongr hs _ ) ih) (levelListEqMap s₂ h))
  | _, _, .pi ha hb => .pi (termLevelEqInstUniv hs ha) (termLevelEqInstUniv hs hb)
  | _, _, .lam ha hb => .lam (termLevelEqInstUniv hs ha) (termLevelEqInstUniv hs hb)
  | _, _, .app hf ha => .app (termLevelEqInstUniv hs hf) (termLevelEqInstUniv hs ha)
  | _, _, .letBind ht hv hb =>
    .letBind (termLevelEqInstUniv hs ht) (termLevelEqInstUniv hs hv) (termLevelEqInstUniv hs hb)
  | _, _, .fix ht hb => .fix (termLevelEqInstUniv hs ht) (termLevelEqInstUniv hs hb)

theorem termLevelEqWall (sig : Sig) :
    ∀ {t₁ t₂ : XingTm}, TermLevelEq t₁ t₂ → termWall sig t₁ = termWall sig t₂
  | _, _, .sort _ => rfl
  | _, _, .var _ => rfl
  | _, _, .const _ _ => rfl
  | _, _, .pi ha hb => congr2 wallJoin (termLevelEqWall sig ha) (termLevelEqWall sig hb)
  | _, _, .lam ha hb => congr2 wallJoin (termLevelEqWall sig ha) (termLevelEqWall sig hb)
  | _, _, .app hf ha => congr2 wallJoin (termLevelEqWall sig hf) (termLevelEqWall sig ha)
  | _, _, .letBind ht hv hb =>
    congr2 wallJoin (termLevelEqWall sig ht)
      (congr2 wallJoin (termLevelEqWall sig hv) (termLevelEqWall sig hb))
  | _, _, .fix ht hb =>
    congrArg (wallJoin WallMask.yunBit)
      (congr2 wallJoin (termLevelEqWall sig ht) (termLevelEqWall sig hb))

/-- Single-step context-free conversion reduction (`β`, `ζ`, `δ`, plus all 11 congruences).
    Matches `daoli-wen-li/src/xing.rs`: `fix` is NOT unfolded by conversion. -/
inductive Step (sig : Sig) : XingTm → XingTm → Prop where
  | beta (dom body arg : XingTm) :
      Step sig (.app (.lam dom body) arg) (substAt 0 arg body)
  | zeta (ty val body : XingTm) :
      Step sig (.letBind ty val body) (substAt 0 val body)
  | delta (id : Nat) (ls : List XingLevel) (d : XingTm) :
      sig.defOf id = some d → ls.length = sig.arity id →
      Step sig (.const id ls) (instUniv (levelAt ls) d)
  | piDom {dom dom' cod : XingTm} :
      Step sig dom dom' → Step sig (.pi dom cod) (.pi dom' cod)
  | piCod {dom cod cod' : XingTm} :
      Step sig cod cod' → Step sig (.pi dom cod) (.pi dom cod')
  | lamDom {dom dom' body : XingTm} :
      Step sig dom dom' → Step sig (.lam dom body) (.lam dom' body)
  | lamBody {dom body body' : XingTm} :
      Step sig body body' → Step sig (.lam dom body) (.lam dom body')
  | appFun {fn fn' arg : XingTm} :
      Step sig fn fn' → Step sig (.app fn arg) (.app fn' arg)
  | appArg {fn arg arg' : XingTm} :
      Step sig arg arg' → Step sig (.app fn arg) (.app fn arg')
  | letTy {ty ty' val body : XingTm} :
      Step sig ty ty' → Step sig (.letBind ty val body) (.letBind ty' val body)
  | letVal {ty val val' body : XingTm} :
      Step sig val val' → Step sig (.letBind ty val body) (.letBind ty val' body)
  | letBody {ty val body body' : XingTm} :
      Step sig body body' → Step sig (.letBind ty val body) (.letBind ty val body')
  | fixTy {ty ty' body : XingTm} :
      Step sig ty ty' → Step sig (.fix ty body) (.fix ty' body)
  | fixBody {ty body body' : XingTm} :
      Step sig body body' → Step sig (.fix ty body) (.fix ty body')

/-- Reflexive-transitive closure of `Step`. -/
inductive Steps (sig : Sig) : XingTm → XingTm → Prop where
  | refl (t : XingTm) : Steps sig t t
  | step {t₁ t₂ t₃ : XingTm} : Step sig t₁ t₂ → Steps sig t₂ t₃ → Steps sig t₁ t₃

/-- Operational execution step extending `Step` with `fix` unfolding (never part of `Conv`). -/
inductive ExecStep (sig : Sig) : XingTm → XingTm → Prop where
  | conv {t t' : XingTm} : Step sig t t' → ExecStep sig t t'
  | fixUnfold (ty body : XingTm) :
      ExecStep sig (.fix ty body) (substAt 0 (.fix ty body) body)
  | appFun {fn fn' arg : XingTm} :
      ExecStep sig fn fn' → ExecStep sig (.app fn arg) (.app fn' arg)
  | lamBody {dom body body' : XingTm} :
      ExecStep sig body body' → ExecStep sig (.lam dom body) (.lam dom body')
  | letBody {ty val body body' : XingTm} :
      ExecStep sig body body' → ExecStep sig (.letBind ty val body) (.letBind ty val body')
  | fixBody {ty body body' : XingTm} :
      ExecStep sig body body' → ExecStep sig (.fix ty body) (.fix ty body')

/-- Definitional conversion: equivalence closure of `Step` and semantic universe equality `TermLevelEq`. -/
inductive Conv (sig : Sig) : XingTm → XingTm → Prop where
  | step {t₁ t₂ : XingTm} : Step sig t₁ t₂ → Conv sig t₁ t₂
  | lvlEq {t₁ t₂ : XingTm} : TermLevelEq t₁ t₂ → Conv sig t₁ t₂
  | refl (t : XingTm) : Conv sig t t
  | symm {t₁ t₂ : XingTm} : Conv sig t₁ t₂ → Conv sig t₂ t₁
  | trans {t₁ t₂ t₃ : XingTm} : Conv sig t₁ t₂ → Conv sig t₂ t₃ → Conv sig t₁ t₃

/-! ### `Steps` and `TermLevelEq` Simulation Helpers -/

theorem stepsTrans {sig : Sig} {a b c : XingTm} (h1 : Steps sig a b) (h2 : Steps sig b c) :
    Steps sig a c := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact .step hs (ih h2)

theorem stepsOne {sig : Sig} {a b : XingTm} (h : Step sig a b) : Steps sig a b :=
  .step h (.refl b)

theorem stepsPi {sig : Sig} {a a' b b' : XingTm} (ha : Steps sig a a') (hb : Steps sig b b') :
    Steps sig (.pi a b) (.pi a' b') := by
  have hl : ∀ {x y : XingTm}, Steps sig x y → Steps sig (.pi x b) (.pi y b) := by
    intro x y h; induction h with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (.piDom hs) ih
  have hr : ∀ {x y : XingTm}, Steps sig x y → Steps sig (.pi a' x) (.pi a' y) := by
    intro x y h; induction h with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (.piCod hs) ih
  exact stepsTrans (hl ha) (hr hb)

theorem stepsLam {sig : Sig} {a a' b b' : XingTm} (ha : Steps sig a a') (hb : Steps sig b b') :
    Steps sig (.lam a b) (.lam a' b') := by
  have hl : ∀ {x y : XingTm}, Steps sig x y → Steps sig (.lam x b) (.lam y b) := by
    intro x y h; induction h with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (.lamDom hs) ih
  have hr : ∀ {x y : XingTm}, Steps sig x y → Steps sig (.lam a' x) (.lam a' y) := by
    intro x y h; induction h with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (.lamBody hs) ih
  exact stepsTrans (hl ha) (hr hb)

theorem stepsApp {sig : Sig} {f f' a a' : XingTm} (hf : Steps sig f f') (ha : Steps sig a a') :
    Steps sig (.app f a) (.app f' a') := by
  have hl : ∀ {x y : XingTm}, Steps sig x y → Steps sig (.app x a) (.app y a) := by
    intro x y h; induction h with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (.appFun hs) ih
  have hr : ∀ {x y : XingTm}, Steps sig x y → Steps sig (.app f' x) (.app f' y) := by
    intro x y h; induction h with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (.appArg hs) ih
  exact stepsTrans (hl hf) (hr ha)

theorem stepsLet {sig : Sig} {t t' v v' b b' : XingTm}
    (ht : Steps sig t t') (hv : Steps sig v v') (hb : Steps sig b b') :
    Steps sig (.letBind t v b) (.letBind t' v' b') := by
  have h1 : ∀ {x y : XingTm}, Steps sig x y → Steps sig (.letBind x v b) (.letBind y v b) := by
    intro x y h; induction h with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (.letTy hs) ih
  have h2 : ∀ {x y : XingTm}, Steps sig x y → Steps sig (.letBind t' x b) (.letBind t' y b) := by
    intro x y h; induction h with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (.letVal hs) ih
  have h3 : ∀ {x y : XingTm}, Steps sig x y → Steps sig (.letBind t' v' x) (.letBind t' v' y) := by
    intro x y h; induction h with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (.letBody hs) ih
  exact stepsTrans (stepsTrans (h1 ht) (h2 hv)) (h3 hb)

theorem stepsFix {sig : Sig} {t t' b b' : XingTm} (ht : Steps sig t t') (hb : Steps sig b b') :
    Steps sig (.fix t b) (.fix t' b') := by
  have hl : ∀ {x y : XingTm}, Steps sig x y → Steps sig (.fix x b) (.fix y b) := by
    intro x y h; induction h with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (.fixTy hs) ih
  have hr : ∀ {x y : XingTm}, Steps sig x y → Steps sig (.fix t' x) (.fix t' y) := by
    intro x y h; induction h with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (.fixBody hs) ih
  exact stepsTrans (hl ht) (hr hb)

theorem stepShift {sig : Sig} (hc : SigClosed sig) (d c : Nat) {t t' : XingTm}
    (h : Step sig t t') : Step sig (shift d c t) (shift d c t') := by
  induction h generalizing c with
  | beta dom body arg =>
    have heq0 := shiftSubstGe d c 0 (Nat.zero_le c) arg body
    rw [heq0]
    exact .beta (shift d c dom) (shift d (c + 1) body) (shift d c arg)
  | zeta ty val body =>
    have heq0 := shiftSubstGe d c 0 (Nat.zero_le c) val body
    rw [heq0]
    exact .zeta (shift d c ty) (shift d c val) (shift d (c + 1) body)
  | delta id ls body hd hlen =>
    have hcl : ClosedUpTo c (instUniv (levelAt ls) body) :=
      closedMono (Nat.zero_le c) (closedInstUniv (levelAt ls) (hc id body hd))
    rw [shiftClosed hcl]
    exact .delta id ls body hd hlen
  | piDom _ ih => exact .piDom (ih c)
  | piCod _ ih => exact .piCod (ih (c + 1))
  | lamDom _ ih => exact .lamDom (ih c)
  | lamBody _ ih => exact .lamBody (ih (c + 1))
  | appFun _ ih => exact .appFun (ih c)
  | appArg _ ih => exact .appArg (ih c)
  | letTy _ ih => exact .letTy (ih c)
  | letVal _ ih => exact .letVal (ih c)
  | letBody _ ih => exact .letBody (ih (c + 1))
  | fixTy _ ih => exact .fixTy (ih c)
  | fixBody _ ih => exact .fixBody (ih (c + 1))

theorem stepSubst {sig : Sig} (hc : SigClosed sig) (j : Nat) (s : XingTm) {t t' : XingTm}
    (h : Step sig t t') : Step sig (substAt j s t) (substAt j s t') := by
  induction h generalizing j s with
  | beta dom body arg =>
    rw [substCommZero j arg s body]
    exact .beta (substAt j s dom) (substAt (j + 1) (shift 1 0 s) body) (substAt j s arg)
  | zeta ty val body =>
    rw [substCommZero j val s body]
    exact .zeta (substAt j s ty) (substAt j s val) (substAt (j + 1) (shift 1 0 s) body)
  | delta id ls body hd hlen =>
    have hcl : ClosedUpTo j (instUniv (levelAt ls) body) :=
      closedMono (Nat.zero_le j) (closedInstUniv (levelAt ls) (hc id body hd))
    rw [substClosed hcl]
    exact .delta id ls body hd hlen
  | piDom _ ih => exact .piDom (ih j s)
  | piCod _ ih => exact .piCod (ih (j + 1) (shift 1 0 s))
  | lamDom _ ih => exact .lamDom (ih j s)
  | lamBody _ ih => exact .lamBody (ih (j + 1) (shift 1 0 s))
  | appFun _ ih => exact .appFun (ih j s)
  | appArg _ ih => exact .appArg (ih j s)
  | letTy _ ih => exact .letTy (ih j s)
  | letVal _ ih => exact .letVal (ih j s)
  | letBody _ ih => exact .letBody (ih (j + 1) (shift 1 0 s))
  | fixTy _ ih => exact .fixTy (ih j s)
  | fixBody _ ih => exact .fixBody (ih (j + 1) (shift 1 0 s))

theorem stepInstUniv {sig : Sig} (sub : Nat → XingLevel) {t t' : XingTm}
    (h : Step sig t t') : Step sig (instUniv sub t) (instUniv sub t') := by
  induction h with
  | beta dom body arg =>
    rw [instUnivSubst sub 0 arg body]
    exact .beta (instUniv sub dom) (instUniv sub body) (instUniv sub arg)
  | zeta ty val body =>
    rw [instUnivSubst sub 0 val body]
    exact .zeta (instUniv sub ty) (instUniv sub val) (instUniv sub body)
  | delta id ls body hd hlen =>
    rw [instUnivConstDef sub ls body]
    exact .delta id (ls.map (instLevel sub)) body hd ((listLengthMap _ ls).trans hlen)
  | piDom _ ih => exact .piDom ih
  | piCod _ ih => exact .piCod ih
  | lamDom _ ih => exact .lamDom ih
  | lamBody _ ih => exact .lamBody ih
  | appFun _ ih => exact .appFun ih
  | appArg _ ih => exact .appArg ih
  | letTy _ ih => exact .letTy ih
  | letVal _ ih => exact .letVal ih
  | letBody _ ih => exact .letBody ih
  | fixTy _ ih => exact .fixTy ih
  | fixBody _ ih => exact .fixBody ih

theorem stepTermLevelEqSim {sig : Sig} {t₁ t₂ t₁' : XingTm}
    (heq : TermLevelEq t₁ t₂) (hs : Step sig t₁ t₁') :
    ∃ t₂', Step sig t₂ t₂' ∧ TermLevelEq t₁' t₂' := by
  induction hs generalizing t₂ with
  | beta dom body arg =>
    cases heq with
    | app hf ha =>
      cases hf with
      | lam _ hb =>
        exact ⟨substAt 0 _ _, .beta _ _ _, termLevelEqSubst 0 ha hb⟩
  | zeta ty val body =>
    cases heq with
    | letBind _ hv hb =>
      exact ⟨substAt 0 _ _, .zeta _ _ _, termLevelEqSubst 0 hv hb⟩
  | delta id ls d hd hlen =>
    cases heq with
    | const _ hls =>
      have hlen' : _ = sig.arity id := (levelListEqLen hls).symm.trans hlen
      exact ⟨instUniv (levelAt _) d, .delta id _ d hd hlen',
        termLevelEqInstUniv (levelListEqAt hls) (termLevelEqRefl d)⟩
  | piDom _ ih =>
    cases heq with
    | pi ha hb =>
      have ⟨a', hs', h'⟩ := ih ha
      exact ⟨.pi a' _, .piDom hs', .pi h' hb⟩
  | piCod _ ih =>
    cases heq with
    | pi ha hb =>
      have ⟨b', hs', h'⟩ := ih hb
      exact ⟨.pi _ b', .piCod hs', .pi ha h'⟩
  | lamDom _ ih =>
    cases heq with
    | lam ha hb =>
      have ⟨a', hs', h'⟩ := ih ha
      exact ⟨.lam a' _, .lamDom hs', .lam h' hb⟩
  | lamBody _ ih =>
    cases heq with
    | lam ha hb =>
      have ⟨b', hs', h'⟩ := ih hb
      exact ⟨.lam _ b', .lamBody hs', .lam ha h'⟩
  | appFun _ ih =>
    cases heq with
    | app hf ha =>
      have ⟨f', hs', h'⟩ := ih hf
      exact ⟨.app f' _, .appFun hs', .app h' ha⟩
  | appArg _ ih =>
    cases heq with
    | app hf ha =>
      have ⟨a', hs', h'⟩ := ih ha
      exact ⟨.app _ a', .appArg hs', .app hf h'⟩
  | letTy _ ih =>
    cases heq with
    | letBind ht hv hb =>
      have ⟨t', hs', h'⟩ := ih ht
      exact ⟨.letBind t' _ _, .letTy hs', .letBind h' hv hb⟩
  | letVal _ ih =>
    cases heq with
    | letBind ht hv hb =>
      have ⟨v', hs', h'⟩ := ih hv
      exact ⟨.letBind _ v' _, .letVal hs', .letBind ht h' hb⟩
  | letBody _ ih =>
    cases heq with
    | letBind ht hv hb =>
      have ⟨b', hs', h'⟩ := ih hb
      exact ⟨.letBind _ _ b', .letBody hs', .letBind ht hv h'⟩
  | fixTy _ ih =>
    cases heq with
    | fix ht hb =>
      have ⟨t', hs', h'⟩ := ih ht
      exact ⟨.fix t' _, .fixTy hs', .fix h' hb⟩
  | fixBody _ ih =>
    cases heq with
    | fix ht hb =>
      have ⟨b', hs', h'⟩ := ih hb
      exact ⟨.fix _ b', .fixBody hs', .fix ht h'⟩

theorem stepsTermLevelEqSim {sig : Sig} {t₁ t₂ t₁' : XingTm}
    (heq : TermLevelEq t₁ t₂) (hs : Steps sig t₁ t₁') :
    ∃ t₂', Steps sig t₂ t₂' ∧ TermLevelEq t₁' t₂' := by
  induction hs generalizing t₂ with
  | refl _ => exact ⟨t₂, .refl t₂, heq⟩
  | step hstep _ ih =>
    have ⟨m, hm, hmeq⟩ := stepTermLevelEqSim heq hstep
    have ⟨t₂', hrest, hfinal⟩ := ih hmeq
    exact ⟨t₂', .step hm hrest, hfinal⟩

/-! ### Parallel Reduction (`ParStep`), Takahashi Triangle & Church-Rosser -/

/-- Parallel β/ζ/δ reduction (never unfolds `fix`). -/
inductive ParStep (sig : Sig) : XingTm → XingTm → Prop where
  | sort (l : XingLevel) : ParStep sig (.sort l) (.sort l)
  | var (k : Nat) : ParStep sig (.var k) (.var k)
  | const (id : Nat) (ls : List XingLevel) : ParStep sig (.const id ls) (.const id ls)
  | delta (id : Nat) (ls : List XingLevel) (d : XingTm) :
      sig.defOf id = some d → ls.length = sig.arity id →
      ParStep sig (.const id ls) (instUniv (levelAt ls) d)
  | pi {a a' b b' : XingTm} :
      ParStep sig a a' → ParStep sig b b' → ParStep sig (.pi a b) (.pi a' b')
  | lam {a a' b b' : XingTm} :
      ParStep sig a a' → ParStep sig b b' → ParStep sig (.lam a b) (.lam a' b')
  | app {f f' a a' : XingTm} :
      ParStep sig f f' → ParStep sig a a' → ParStep sig (.app f a) (.app f' a')
  | letBind {t t' v v' b b' : XingTm} :
      ParStep sig t t' → ParStep sig v v' → ParStep sig b b' →
      ParStep sig (.letBind t v b) (.letBind t' v' b')
  | fix {t t' b b' : XingTm} :
      ParStep sig t t' → ParStep sig b b' → ParStep sig (.fix t b) (.fix t' b')
  | beta {dom b b' a a' : XingTm} :
      ParStep sig b b' → ParStep sig a a' →
      ParStep sig (.app (.lam dom b) a) (substAt 0 a' b')
  | zeta {ty v v' b b' : XingTm} :
      ParStep sig v v' → ParStep sig b b' →
      ParStep sig (.letBind ty v b) (substAt 0 v' b')

theorem parStepRefl {sig : Sig} : ∀ (t : XingTm), ParStep sig t t
  | .sort l => .sort l
  | .var k => .var k
  | .const id ls => .const id ls
  | .pi a b => .pi (parStepRefl a) (parStepRefl b)
  | .lam a b => .lam (parStepRefl a) (parStepRefl b)
  | .app f a => .app (parStepRefl f) (parStepRefl a)
  | .letBind t v b => .letBind (parStepRefl t) (parStepRefl v) (parStepRefl b)
  | .fix t b => .fix (parStepRefl t) (parStepRefl b)

theorem parStepOfStep {sig : Sig} {t t' : XingTm} (h : Step sig t t') : ParStep sig t t' := by
  induction h with
  | beta _ body arg => exact .beta (parStepRefl body) (parStepRefl arg)
  | zeta _ val body => exact .zeta (parStepRefl val) (parStepRefl body)
  | delta id ls d hd hlen => exact .delta id ls d hd hlen
  | piDom _ ih => exact .pi ih (parStepRefl _)
  | piCod _ ih => exact .pi (parStepRefl _) ih
  | lamDom _ ih => exact .lam ih (parStepRefl _)
  | lamBody _ ih => exact .lam (parStepRefl _) ih
  | appFun _ ih => exact .app ih (parStepRefl _)
  | appArg _ ih => exact .app (parStepRefl _) ih
  | letTy _ ih => exact .letBind ih (parStepRefl _) (parStepRefl _)
  | letVal _ ih => exact .letBind (parStepRefl _) ih (parStepRefl _)
  | letBody _ ih => exact .letBind (parStepRefl _) (parStepRefl _) ih
  | fixTy _ ih => exact .fix ih (parStepRefl _)
  | fixBody _ ih => exact .fix (parStepRefl _) ih

theorem stepsOfParStep {sig : Sig} {t t' : XingTm} (h : ParStep sig t t') : Steps sig t t' := by
  induction h with
  | sort _ => exact .refl _
  | var _ => exact .refl _
  | const _ _ => exact .refl _
  | delta id ls d hd hlen => exact stepsOne (.delta id ls d hd hlen)
  | pi _ _ iha ihb => exact stepsPi iha ihb
  | lam _ _ iha ihb => exact stepsLam iha ihb
  | app _ _ ihf iha => exact stepsApp ihf iha
  | letBind _ _ _ iht ihv ihb => exact stepsLet iht ihv ihb
  | fix _ _ iht ihb => exact stepsFix iht ihb
  | beta _ _ ihb iha =>
    exact stepsTrans (stepsApp (stepsLam (.refl _) ihb) iha) (stepsOne (.beta _ _ _))
  | zeta _ _ ihv ihb =>
    exact stepsTrans (stepsLet (.refl _) ihv ihb) (stepsOne (.zeta _ _ _))

theorem parStepShift {sig : Sig} (hc : SigClosed sig) (d c : Nat) {t t' : XingTm}
    (h : ParStep sig t t') : ParStep sig (shift d c t) (shift d c t') := by
  induction h generalizing c with
  | sort l => exact .sort l
  | var k => exact parStepRefl _
  | const id ls => exact .const id ls
  | delta id ls body hd hlen =>
    have hcl : ClosedUpTo c (instUniv (levelAt ls) body) :=
      closedMono (Nat.zero_le c) (closedInstUniv (levelAt ls) (hc id body hd))
    rw [shiftClosed hcl]
    exact .delta id ls body hd hlen
  | pi _ _ iha ihb => exact .pi (iha c) (ihb (c + 1))
  | lam _ _ iha ihb => exact .lam (iha c) (ihb (c + 1))
  | app _ _ ihf iha => exact .app (ihf c) (iha c)
  | letBind _ _ _ iht ihv ihb => exact .letBind (iht c) (ihv c) (ihb (c + 1))
  | fix _ _ iht ihb => exact .fix (iht c) (ihb (c + 1))
  | beta _ _ ihb iha =>
    rw [shiftSubstGe d c 0 (Nat.zero_le c) _ _]
    exact .beta (ihb (c + 1)) (iha c)
  | zeta _ _ ihv ihb =>
    rw [shiftSubstGe d c 0 (Nat.zero_le c) _ _]
    exact .zeta (ihv c) (ihb (c + 1))

theorem parStepSubst {sig : Sig} (hc : SigClosed sig) :
    ∀ {t t' : XingTm}, ParStep sig t t' →
      ∀ (j : Nat) {s s' : XingTm}, ParStep sig s s' →
        ParStep sig (substAt j s t) (substAt j s' t')
  | _, _, .sort l, _, _, _, _ => .sort l
  | _, _, .var k, j, s, s', hs => by
    show ParStep sig (match natCmp k j with
        | .lt => XingTm.var k | .eq => s | .gt => XingTm.var (k - 1))
      (match natCmp k j with
        | .lt => XingTm.var k | .eq => s' | .gt => XingTm.var (k - 1))
    cases natCmp k j
    · exact .var k
    · exact hs
    · exact .var (k - 1)
  | _, _, .const id ls, _, _, _, _ => .const id ls
  | _, _, .delta id ls d hd hlen, j, _, _, _ => by
    have hcl : ClosedUpTo j (instUniv (levelAt ls) d) :=
      closedMono (Nat.zero_le j) (closedInstUniv (levelAt ls) (hc id d hd))
    rw [substClosed hcl]
    exact .delta id ls d hd hlen
  | _, _, .pi ha hb, j, _, _, hs =>
    .pi (parStepSubst hc ha j hs) (parStepSubst hc hb (j + 1) (parStepShift hc 1 0 hs))
  | _, _, .lam ha hb, j, _, _, hs =>
    .lam (parStepSubst hc ha j hs) (parStepSubst hc hb (j + 1) (parStepShift hc 1 0 hs))
  | _, _, .app hf ha, j, _, _, hs =>
    .app (parStepSubst hc hf j hs) (parStepSubst hc ha j hs)
  | _, _, .letBind ht hv hb, j, _, _, hs =>
    .letBind (parStepSubst hc ht j hs) (parStepSubst hc hv j hs)
      (parStepSubst hc hb (j + 1) (parStepShift hc 1 0 hs))
  | _, _, .fix ht hb, j, _, _, hs =>
    .fix (parStepSubst hc ht j hs) (parStepSubst hc hb (j + 1) (parStepShift hc 1 0 hs))
  | _, _, .beta hb ha, j, s, s', hs => by
    rw [substCommZero j _ s' _]
    exact .beta (parStepSubst hc hb (j + 1) (parStepShift hc 1 0 hs)) (parStepSubst hc ha j hs)
  | _, _, .zeta hv hb, j, s, s', hs => by
    rw [substCommZero j _ s' _]
    exact .zeta (parStepSubst hc hv j hs) (parStepSubst hc hb (j + 1) (parStepShift hc 1 0 hs))

/-- Complete development of a `XingTm` (Takahashi's `t*`), unfolding β, ζ, and one-step δ. -/
def dev (sig : Sig) : XingTm → XingTm
  | .sort l => .sort l
  | .var k => .var k
  | .const id ls =>
    match sig.defOf id with
    | some d =>
      match natEqBool ls.length (sig.arity id) with
      | true => instUniv (levelAt ls) d
      | false => .const id ls
    | none => .const id ls
  | .pi a b => .pi (dev sig a) (dev sig b)
  | .lam a b => .lam (dev sig a) (dev sig b)
  | .app (.lam _ b) a => substAt 0 (dev sig a) (dev sig b)
  | .app f a => .app (dev sig f) (dev sig a)
  | .letBind _ v b => substAt 0 (dev sig v) (dev sig b)
  | .fix t b => .fix (dev sig t) (dev sig b)

private theorem parStepDevAppNonLam {sig : Sig} {f f' a a' : XingTm}
    (ihf : ParStep sig f' (dev sig f)) (iha : ParStep sig a' (dev sig a))
    (hnl : f.isLam = false) :
    ParStep sig (.app f' a') (dev sig (.app f a)) := by
  cases f with
  | lam _ _ => exact Bool.noConfusion hnl
  | sort _ => exact .app ihf iha
  | var _ => exact .app ihf iha
  | const _ _ => exact .app ihf iha
  | pi _ _ => exact .app ihf iha
  | app _ _ => exact .app ihf iha
  | letBind _ _ _ => exact .app ihf iha
  | fix _ _ => exact .app ihf iha

/-- **Takahashi's Triangle Property:** every parallel reduct of `t` parallel-reduces to `dev sig t`. -/
theorem parStepTriangle {sig : Sig} (hc : SigClosed sig) :
    ∀ {t t' : XingTm}, ParStep sig t t' → ParStep sig t' (dev sig t)
  | _, _, .sort l => .sort l
  | _, _, .var k => .var k
  | _, _, .const id ls => by
    show ParStep sig (.const id ls) (match sig.defOf id with
      | some d =>
        match natEqBool ls.length (sig.arity id) with
        | true => instUniv (levelAt ls) d
        | false => .const id ls
      | none => .const id ls)
    cases hd : sig.defOf id with
    | none => exact .const id ls
    | some d =>
      cases hl : natEqBool ls.length (sig.arity id) with
      | false => exact .const id ls
      | true => exact .delta id ls d hd (natEqBoolTrue hl)
  | _, _, .delta id ls d hd hlen => by
    show ParStep sig (instUniv (levelAt ls) d) (match sig.defOf id with
      | some d' =>
        match natEqBool ls.length (sig.arity id) with
        | true => instUniv (levelAt ls) d'
        | false => .const id ls
      | none => .const id ls)
    rw [hd, hlen, natEqBoolRefl]
    exact parStepRefl _
  | _, _, .pi ha hb => .pi (parStepTriangle hc ha) (parStepTriangle hc hb)
  | _, _, .lam ha hb => .lam (parStepTriangle hc ha) (parStepTriangle hc hb)
  | _, _, .app hf ha => by
    have ihf := parStepTriangle hc hf
    have iha := parStepTriangle hc ha
    cases hf with
    | lam _ hb =>
      cases ihf with
      | lam _ ihb => exact .beta ihb iha
    | sort _ | var _ | const _ _ | delta _ _ _ _ _ | pi _ _ | app _ _ | letBind _ _ _ | fix _ _
      | beta _ _ | zeta _ _ =>
      exact parStepDevAppNonLam ihf iha rfl
  | _, _, .letBind _ hv hb => .zeta (parStepTriangle hc hv) (parStepTriangle hc hb)
  | _, _, .fix ht hb => .fix (parStepTriangle hc ht) (parStepTriangle hc hb)
  | _, _, .beta hb ha =>
    parStepSubst hc (parStepTriangle hc hb) 0 (parStepTriangle hc ha)
  | _, _, .zeta hv hb =>
    parStepSubst hc (parStepTriangle hc hb) 0 (parStepTriangle hc hv)

/-- **Diamond Property for `ParStep`:** immediate corollary of Takahashi's triangle lemma. -/
theorem parStepDiamond {sig : Sig} (hc : SigClosed sig) {t t₁ t₂ : XingTm}
    (h1 : ParStep sig t t₁) (h2 : ParStep sig t t₂) :
    ∃ u, ParStep sig t₁ u ∧ ParStep sig t₂ u :=
  ⟨dev sig t, parStepTriangle hc h1, parStepTriangle hc h2⟩

/-- Multi-step parallel reduction (`ParSteps`). -/
inductive ParSteps (sig : Sig) : XingTm → XingTm → Prop where
  | refl (t : XingTm) : ParSteps sig t t
  | step {t₁ t₂ t₃ : XingTm} : ParStep sig t₁ t₂ → ParSteps sig t₂ t₃ → ParSteps sig t₁ t₃

private theorem parStepsStrip {sig : Sig} (hc : SigClosed sig) {t t₁ t₂ : XingTm}
    (h1 : ParStep sig t t₁) (h2 : ParSteps sig t t₂) :
    ∃ u, ParSteps sig t₁ u ∧ ParStep sig t₂ u := by
  induction h2 generalizing t₁ with
  | refl _ => exact ⟨t₁, .refl t₁, h1⟩
  | step hs _ ih =>
    have ⟨m, hm1, hm2⟩ := parStepDiamond hc h1 hs
    have ⟨u, hu1, hu2⟩ := ih hm2
    exact ⟨u, .step hm1 hu1, hu2⟩

private theorem parStepsConfluence {sig : Sig} (hc : SigClosed sig) {t t₁ t₂ : XingTm}
    (h1 : ParSteps sig t t₁) (h2 : ParSteps sig t t₂) :
    ∃ u, ParSteps sig t₁ u ∧ ParSteps sig t₂ u := by
  induction h1 generalizing t₂ with
  | refl _ => exact ⟨t₂, h2, .refl t₂⟩
  | step hs _ ih =>
    have ⟨m, hm1, hm2⟩ := parStepsStrip hc hs h2
    have ⟨u, hu1, hu2⟩ := ih hm1
    exact ⟨u, hu1, .step hm2 hu2⟩

private theorem parStepsOfSteps {sig : Sig} {t t' : XingTm} (h : Steps sig t t') :
    ParSteps sig t t' := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (parStepOfStep hs) ih

private theorem stepsOfParSteps {sig : Sig} {t t' : XingTm} (h : ParSteps sig t t') :
    Steps sig t t' := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact stepsTrans (stepsOfParStep hs) ih

theorem stepsConfluence {sig : Sig} (hc : SigClosed sig) {t t₁ t₂ : XingTm}
    (h1 : Steps sig t t₁) (h2 : Steps sig t t₂) :
    ∃ u, Steps sig t₁ u ∧ Steps sig t₂ u :=
  have ⟨u, hu1, hu2⟩ := parStepsConfluence hc (parStepsOfSteps h1) (parStepsOfSteps h2)
  ⟨u, stepsOfParSteps hu1, stepsOfParSteps hu2⟩

/-- **Church-Rosser for `Conv`:** any two convertible terms share reducts equal modulo `LevelEq`. -/
theorem convChurchRosser {sig : Sig} (hc : SigClosed sig) {t₁ t₂ : XingTm}
    (h : Conv sig t₁ t₂) :
    ∃ u₁ u₂, Steps sig t₁ u₁ ∧ Steps sig t₂ u₂ ∧ TermLevelEq u₁ u₂ := by
  induction h with
  | step hs => exact ⟨_, _, stepsOne hs, .refl _, termLevelEqRefl _⟩
  | lvlEq heq => exact ⟨_, _, .refl _, .refl _, heq⟩
  | refl t => exact ⟨t, t, .refl t, .refl t, termLevelEqRefl t⟩
  | symm _ ih =>
    have ⟨u₁, u₂, h1, h2, heq⟩ := ih
    exact ⟨u₂, u₁, h2, h1, termLevelEqSymm heq⟩
  | trans _ _ ih1 ih2 =>
    have ⟨a₁, a₂, ha1, ha2, haeq⟩ := ih1
    have ⟨b₁, b₂, hb1, hb2, hbeq⟩ := ih2
    have ⟨m, hma, hmb⟩ := stepsConfluence hc ha2 hb1
    have ⟨m₁, hm1, hm1eq⟩ := stepsTermLevelEqSim (termLevelEqSymm haeq) hma
    have ⟨m₂, hm2, hm2eq⟩ := stepsTermLevelEqSim hbeq hmb
    exact ⟨m₁, m₂, stepsTrans ha1 hm1, stepsTrans hb2 hm2,
      termLevelEqTrans (termLevelEqSymm hm1eq) hm2eq⟩

/-! ### Reduction Normal-Form Shape Lemmas & Injectivity of `Sort` and `Pi` -/

private theorem stepsSortInv {sig : Sig} {l : XingLevel} {u : XingTm}
    (h : Steps sig (.sort l) u) : u = .sort l := by
  cases h with
  | refl _ => rfl
  | step hs _ => cases hs

private theorem stepsPiInv {sig : Sig} {a b u : XingTm}
    (h : Steps sig (.pi a b) u) : ∃ a' b', u = .pi a' b' ∧ Steps sig a a' ∧ Steps sig b b' := by
  have hgen : ∀ {x y : XingTm}, Steps sig x y →
      ∀ a b, x = .pi a b → ∃ a' b', y = .pi a' b' ∧ Steps sig a a' ∧ Steps sig b b' := by
    intro x y hxy
    induction hxy with
    | refl _ =>
      intro a b hx; subst hx
      exact ⟨a, b, rfl, .refl a, .refl b⟩
    | step hs _ ih =>
      intro a b hx; subst hx
      cases hs with
      | piDom ha =>
        have ⟨a', b', hy, hra, hrb⟩ := ih _ _ rfl
        exact ⟨a', b', hy, .step ha hra, hrb⟩
      | piCod hb =>
        have ⟨a', b', hy, hra, hrb⟩ := ih _ _ rfl
        exact ⟨a', b', hy, hra, .step hb hrb⟩
  exact hgen h a b rfl

theorem convOfSteps {sig : Sig} {t u : XingTm} (h : Steps sig t u) : Conv sig t u := by
  induction h with
  | refl t => exact .refl t
  | step hs _ ih => exact .trans (.step hs) ih

theorem convPi {sig : Sig} {a₁ a₂ b₁ b₂ : XingTm}
    (ha : Conv sig a₁ a₂) (hb : Conv sig b₁ b₂) :
    Conv sig (.pi a₁ b₁) (.pi a₂ b₂) := by
  have hl : ∀ {x y : XingTm}, Conv sig x y → Conv sig (.pi x b₁) (.pi y b₁) := by
    intro x y h; induction h with
    | step hs => exact .step (.piDom hs)
    | lvlEq he => exact .lvlEq (.pi he (termLevelEqRefl b₁))
    | refl _ => exact .refl _
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  have hr : ∀ {x y : XingTm}, Conv sig x y → Conv sig (.pi a₂ x) (.pi a₂ y) := by
    intro x y h; induction h with
    | step hs => exact .step (.piCod hs)
    | lvlEq he => exact .lvlEq (.pi (termLevelEqRefl a₂) he)
    | refl _ => exact .refl _
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  exact .trans (hl ha) (hr hb)

theorem convShift {sig : Sig} (hc : SigClosed sig) (d c : Nat) {t₁ t₂ : XingTm}
    (h : Conv sig t₁ t₂) : Conv sig (shift d c t₁) (shift d c t₂) := by
  induction h with
  | step hs => exact .step (stepShift hc d c hs)
  | lvlEq he => exact .lvlEq (termLevelEqShift d c he)
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem convSubstLeft {sig : Sig} (hc : SigClosed sig) (j : Nat) (s : XingTm) {t₁ t₂ : XingTm}
    (h : Conv sig t₁ t₂) : Conv sig (substAt j s t₁) (substAt j s t₂) := by
  induction h generalizing j s with
  | step hs => exact .step (stepSubst hc j s hs)
  | lvlEq he => exact .lvlEq (termLevelEqSubst j (termLevelEqRefl s) he)
  | refl _ => exact .refl _
  | symm _ ih => exact .symm (ih j s)
  | trans _ _ ih1 ih2 => exact .trans (ih1 j s) (ih2 j s)

theorem convSubstRight {sig : Sig} (hc : SigClosed sig) :
    ∀ (j : Nat) {s₁ s₂ : XingTm} (t : XingTm),
      Conv sig s₁ s₂ → Conv sig (substAt j s₁ t) (substAt j s₂ t)
  | _, _, _, .sort _, _ => .refl _
  | j, s₁, s₂, .var k, hs => by
    show Conv sig (match natCmp k j with
        | .lt => XingTm.var k | .eq => s₁ | .gt => XingTm.var (k - 1))
      (match natCmp k j with
        | .lt => XingTm.var k | .eq => s₂ | .gt => XingTm.var (k - 1))
    cases natCmp k j
    · exact .refl _
    · exact hs
    · exact .refl _
  | _, _, _, .const _ _, _ => .refl _
  | j, _, _, .pi a b, hs =>
    convPi (convSubstRight hc j a hs) (convSubstRight hc (j + 1) b (convShift hc 1 0 hs))
  | j, _, _, .lam a b, hs => by
    have h1 := convSubstRight hc j a hs
    have h2 := convSubstRight hc (j + 1) b (convShift hc 1 0 hs)
    have hl : ∀ {x₁ x₂ y : XingTm}, Conv sig x₁ x₂ → Conv sig (.lam x₁ y) (.lam x₂ y) := by
      intro x₁ x₂ y hx
      induction hx with
      | step s => exact .step (.lamDom s)
      | lvlEq e => exact .lvlEq (.lam e (termLevelEqRefl y))
      | refl _ => exact .refl _
      | symm _ ih => exact .symm ih
      | trans _ _ i1 i2 => exact .trans i1 i2
    have hr : ∀ {x y₁ y₂ : XingTm}, Conv sig y₁ y₂ → Conv sig (.lam x y₁) (.lam x y₂) := by
      intro x y₁ y₂ hy
      induction hy with
      | step s => exact .step (.lamBody s)
      | lvlEq e => exact .lvlEq (.lam (termLevelEqRefl x) e)
      | refl _ => exact .refl _
      | symm _ ih => exact .symm ih
      | trans _ _ i1 i2 => exact .trans i1 i2
    exact .trans (hl h1) (hr h2)
  | j, _, _, .app f a, hs => by
    have hf := convSubstRight hc j f hs
    have ha := convSubstRight hc j a hs
    have hl : ∀ {x₁ x₂ y : XingTm}, Conv sig x₁ x₂ → Conv sig (.app x₁ y) (.app x₂ y) := by
      intro x₁ x₂ y hx
      induction hx with
      | step s => exact .step (.appFun s)
      | lvlEq e => exact .lvlEq (.app e (termLevelEqRefl y))
      | refl _ => exact .refl _
      | symm _ ih => exact .symm ih
      | trans _ _ i1 i2 => exact .trans i1 i2
    have hr : ∀ {x y₁ y₂ : XingTm}, Conv sig y₁ y₂ → Conv sig (.app x y₁) (.app x y₂) := by
      intro x y₁ y₂ hy
      induction hy with
      | step s => exact .step (.appArg s)
      | lvlEq e => exact .lvlEq (.app (termLevelEqRefl x) e)
      | refl _ => exact .refl _
      | symm _ ih => exact .symm ih
      | trans _ _ i1 i2 => exact .trans i1 i2
    exact .trans (hl hf) (hr ha)
  | j, _, _, .letBind ty v b, hs => by
    have h1 := convSubstRight hc j ty hs
    have h2 := convSubstRight hc j v hs
    have h3 := convSubstRight hc (j + 1) b (convShift hc 1 0 hs)
    have ht : ∀ {x₁ x₂ y z : XingTm}, Conv sig x₁ x₂ →
        Conv sig (.letBind x₁ y z) (.letBind x₂ y z) := by
      intro x₁ x₂ y z hx
      induction hx with
      | step s => exact .step (.letTy s)
      | lvlEq e => exact .lvlEq (.letBind e (termLevelEqRefl y) (termLevelEqRefl z))
      | refl _ => exact .refl _
      | symm _ ih => exact .symm ih
      | trans _ _ i1 i2 => exact .trans i1 i2
    have hv : ∀ {x y₁ y₂ z : XingTm}, Conv sig y₁ y₂ →
        Conv sig (.letBind x y₁ z) (.letBind x y₂ z) := by
      intro x y₁ y₂ z hy
      induction hy with
      | step s => exact .step (.letVal s)
      | lvlEq e => exact .lvlEq (.letBind (termLevelEqRefl x) e (termLevelEqRefl z))
      | refl _ => exact .refl _
      | symm _ ih => exact .symm ih
      | trans _ _ i1 i2 => exact .trans i1 i2
    have hb : ∀ {x y z₁ z₂ : XingTm}, Conv sig z₁ z₂ →
        Conv sig (.letBind x y z₁) (.letBind x y z₂) := by
      intro x y z₁ z₂ hz
      induction hz with
      | step s => exact .step (.letBody s)
      | lvlEq e => exact .lvlEq (.letBind (termLevelEqRefl x) (termLevelEqRefl y) e)
      | refl _ => exact .refl _
      | symm _ ih => exact .symm ih
      | trans _ _ i1 i2 => exact .trans i1 i2
    exact .trans (ht h1) (.trans (hv h2) (hb h3))
  | j, _, _, .fix ty b, hs => by
    have h1 := convSubstRight hc j ty hs
    have h2 := convSubstRight hc (j + 1) b (convShift hc 1 0 hs)
    have hl : ∀ {x₁ x₂ y : XingTm}, Conv sig x₁ x₂ → Conv sig (.fix x₁ y) (.fix x₂ y) := by
      intro x₁ x₂ y hx
      induction hx with
      | step s => exact .step (.fixTy s)
      | lvlEq e => exact .lvlEq (.fix e (termLevelEqRefl y))
      | refl _ => exact .refl _
      | symm _ ih => exact .symm ih
      | trans _ _ i1 i2 => exact .trans i1 i2
    have hr : ∀ {x y₁ y₂ : XingTm}, Conv sig y₁ y₂ → Conv sig (.fix x y₁) (.fix x y₂) := by
      intro x y₁ y₂ hy
      induction hy with
      | step s => exact .step (.fixBody s)
      | lvlEq e => exact .lvlEq (.fix (termLevelEqRefl x) e)
      | refl _ => exact .refl _
      | symm _ ih => exact .symm ih
      | trans _ _ i1 i2 => exact .trans i1 i2
    exact .trans (hl h1) (hr h2)

theorem convInstUniv {sig : Sig} (sub : Nat → XingLevel) {t₁ t₂ : XingTm}
    (h : Conv sig t₁ t₂) : Conv sig (instUniv sub t₁) (instUniv sub t₂) := by
  induction h with
  | step hs => exact .step (stepInstUniv sub hs)
  | lvlEq he => exact .lvlEq (termLevelEqInstUniv (fun p => levelEqRefl (sub p)) he)
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- **Sort Injectivity:** convertible sorts have semantically equal universe levels. -/
theorem convSortInj {sig : Sig} (hc : SigClosed sig) {l₁ l₂ : XingLevel}
    (h : Conv sig (.sort l₁) (.sort l₂)) : LevelEq l₁ l₂ := by
  have ⟨u₁, u₂, h1, h2, heq⟩ := convChurchRosser hc h
  rw [stepsSortInv h1, stepsSortInv h2] at heq
  cases heq with
  | sort hl => exact hl

/-- **Pi Injectivity:** convertible Π-types have convertible domains and codomains. -/
theorem convPiInj {sig : Sig} (hc : SigClosed sig) {a₁ a₂ b₁ b₂ : XingTm}
    (h : Conv sig (.pi a₁ b₁) (.pi a₂ b₂)) : Conv sig a₁ a₂ ∧ Conv sig b₁ b₂ := by
  have ⟨u₁, u₂, h1, h2, heq⟩ := convChurchRosser hc h
  have ⟨a₁', b₁', hu1, ha1, hb1⟩ := stepsPiInv h1
  have ⟨a₂', b₂', hu2, ha2, hb2⟩ := stepsPiInv h2
  rw [hu1, hu2] at heq
  cases heq with
  | pi haeq hbeq =>
    exact ⟨.trans (convOfSteps ha1) (.trans (.lvlEq haeq) (.symm (convOfSteps ha2))),
           .trans (convOfSteps hb1) (.trans (.lvlEq hbeq) (.symm (convOfSteps hb2)))⟩

theorem convPiNotSort {sig : Sig} (hc : SigClosed sig) {a b : XingTm} {l : XingLevel}
    (h : Conv sig (.pi a b) (.sort l)) : False := by
  have ⟨u₁, u₂, h1, h2, heq⟩ := convChurchRosser hc h
  have ⟨a', b', hu1, _, _⟩ := stepsPiInv h1
  rw [hu1, stepsSortInv h2] at heq
  cases heq

/-! ## 6. Epistemic Wall Taint Monotonicity under Reduction & Conversion -/

/-- **Wall taint monotonicity (`Step`):** no conversion step can introduce a new wall bit. -/
theorem wallTaintMonotonic {sig : Sig} (hwb : SigWallBound sig) {t t' : XingTm}
    (hs : Step sig t t') : wallLe (termWall sig t') (termWall sig t) := by
  induction hs with
  | beta dom body arg =>
    have hsub := termWallSubstAtLe sig 0 arg body
    exact wallLeTrans hsub
      (wallJoinLub
        (wallLeTrans (wallLeJoinRight (termWall sig dom) (termWall sig body))
          (wallLeJoinLeft _ (termWall sig arg)))
        (wallLeJoinRight _ (termWall sig arg)))
  | zeta ty val body =>
    have hsub := termWallSubstAtLe sig 0 val body
    exact wallLeTrans hsub
      (wallJoinLub
        (wallLeTrans (wallLeJoinRight (termWall sig val) (termWall sig body))
          (wallLeJoinRight (termWall sig ty) _))
        (wallLeTrans (wallLeJoinLeft (termWall sig val) (termWall sig body))
          (wallLeJoinRight (termWall sig ty) _)))
  | delta id ls d hd _ =>
    rw [termWallInstUniv sig (levelAt ls) d]
    exact hwb id d hd
  | piDom _ ih => exact wallJoinMono ih (wallLeRefl _)
  | piCod _ ih => exact wallJoinMono (wallLeRefl _) ih
  | lamDom _ ih => exact wallJoinMono ih (wallLeRefl _)
  | lamBody _ ih => exact wallJoinMono (wallLeRefl _) ih
  | appFun _ ih => exact wallJoinMono ih (wallLeRefl _)
  | appArg _ ih => exact wallJoinMono (wallLeRefl _) ih
  | letTy _ ih => exact wallJoinMono ih (wallLeRefl _)
  | letVal _ ih => exact wallJoinMono (wallLeRefl _) (wallJoinMono ih (wallLeRefl _))
  | letBody _ ih => exact wallJoinMono (wallLeRefl _) (wallJoinMono (wallLeRefl _) ih)
  | fixTy _ ih => exact wallJoinMono (wallLeRefl WallMask.yunBit) (wallJoinMono ih (wallLeRefl _))
  | fixBody _ ih => exact wallJoinMono (wallLeRefl WallMask.yunBit) (wallJoinMono (wallLeRefl _) ih)

theorem wallTaintMonotonicMulti {sig : Sig} (hwb : SigWallBound sig) {t t' : XingTm}
    (hs : Steps sig t t') : wallLe (termWall sig t') (termWall sig t) := by
  induction hs with
  | refl _ => exact wallLeRefl _
  | step hstep _ ih => exact wallLeTrans ih (wallTaintMonotonic hwb hstep)

/-- **Wall taint monotonicity (`ExecStep`, including `fixUnfold`):** recursion never lowers walls. -/
theorem wallTaintMonotonicExec {sig : Sig} (hwb : SigWallBound sig) {t t' : XingTm}
    (hs : ExecStep sig t t') : wallLe (termWall sig t') (termWall sig t) := by
  induction hs with
  | conv h => exact wallTaintMonotonic hwb h
  | fixUnfold ty body =>
    have hsub := termWallSubstAtLe sig 0 (.fix ty body) body
    exact wallLeTrans hsub
      (wallJoinLub
        (wallLeTrans (wallLeJoinRight (termWall sig ty) (termWall sig body))
          (wallLeJoinRight WallMask.yunBit _))
        (wallLeRefl _))
  | appFun _ ih => exact wallJoinMono ih (wallLeRefl _)
  | lamBody _ ih => exact wallJoinMono (wallLeRefl _) ih
  | letBody _ ih => exact wallJoinMono (wallLeRefl _) (wallJoinMono (wallLeRefl _) ih)
  | fixBody _ ih => exact wallJoinMono (wallLeRefl WallMask.yunBit) (wallJoinMono (wallLeRefl _) ih)

/-- **Conversion wall preservation:** convertible terms join at common reducts whose wall taint
    is equal and bounded by both sides; in particular, `LI`-pure terms meet at an `LI`-pure reduct. -/
theorem convWallPreserved {sig : Sig} (hc : SigClosed sig) (hwb : SigWallBound sig)
    {t₁ t₂ : XingTm} (h : Conv sig t₁ t₂) :
    ∃ u₁ u₂, Steps sig t₁ u₁ ∧ Steps sig t₂ u₂ ∧ TermLevelEq u₁ u₂ ∧
      wallLe (termWall sig u₁) (termWall sig t₁) ∧
      wallLe (termWall sig u₂) (termWall sig t₂) ∧
      termWall sig u₁ = termWall sig u₂ := by
  have ⟨u₁, u₂, h1, h2, heq⟩ := convChurchRosser hc h
  exact ⟨u₁, u₂, h1, h2, heq,
    wallTaintMonotonicMulti hwb h1,
    wallTaintMonotonicMulti hwb h2,
    termLevelEqWall sig heq⟩

theorem wallLiPreserved {sig : Sig} (hwb : SigWallBound sig) {t t' : XingTm}
    (hs : ExecStep sig t t') (hli : termWall sig t = WallMask.li) :
    termWall sig t' = WallMask.li := by
  have hle : wallLe (termWall sig t') WallMask.li := by
    rw [← hli]
    exact wallTaintMonotonicExec hwb hs
  exact wallLeAntisymm hle (wallLeLi _)

/-! ## 7. Dependent Contexts, `HasType`, Regularity & Subject Reduction -/

/-- Dependent de Bruijn context lookup (shifts retrieved type by `k + 1`). -/
inductive Lookup : List XingTm → Nat → XingTm → Prop where
  | here (Γ : List XingTm) (A : XingTm) : Lookup (A :: Γ) 0 (shift 1 0 A)
  | there (Γ : List XingTm) (A B : XingTm) (k : Nat) :
      Lookup Γ k A → Lookup (B :: Γ) (k + 1) (shift 1 0 A)

/-- Full dependent PTS/CC typing judgment for `Xing` (excluding `Ind`/`Rec`), parameterized by
    global signature `sig` and allowed epistemic wall ceiling `w : WallMask`. -/
inductive HasType (sig : Sig) (w : WallMask) : List XingTm → XingTm → XingTm → Prop where
  | sort {Γ : List XingTm} (l : XingLevel) :
      HasType sig w Γ (.sort l) (.sort (.succ l))
  | var {Γ : List XingTm} {k : Nat} {A : XingTm} :
      Lookup Γ k A → HasType sig w Γ (.var k) A
  | const {Γ : List XingTm} (id : Nat) (ls : List XingLevel) :
      ls.length = sig.arity id →
      wallLe (sig.wallOf id) w →
      HasType sig w Γ (.const id ls) (instUniv (levelAt ls) (sig.tyOf id))
  | pi {Γ : List XingTm} {A B : XingTm} {l₁ l₂ : XingLevel} :
      HasType sig w Γ A (.sort l₁) →
      HasType sig w (A :: Γ) B (.sort l₂) →
      HasType sig w Γ (.pi A B) (.sort (.imax l₁ l₂))
  | lam {Γ : List XingTm} {A b B : XingTm} {l₁ l₂ : XingLevel} :
      HasType sig w Γ A (.sort l₁) →
      HasType sig w (A :: Γ) b B →
      HasType sig w (A :: Γ) B (.sort l₂) →
      HasType sig w Γ (.lam A b) (.pi A B)
  | app {Γ : List XingTm} {f a A B : XingTm} :
      HasType sig w Γ f (.pi A B) →
      HasType sig w Γ a A →
      HasType sig w Γ (.app f a) (substAt 0 a B)
  | letBind {Γ : List XingTm} {A v b B : XingTm} {l₁ l₂ : XingLevel} :
      HasType sig w Γ A (.sort l₁) →
      HasType sig w Γ v A →
      HasType sig w (A :: Γ) b B →
      HasType sig w (A :: Γ) B (.sort l₂) →
      HasType sig w Γ (.letBind A v b) (substAt 0 v B)
  | fix {Γ : List XingTm} {A b : XingTm} {l : XingLevel} :
      w.yun = true →
      HasType sig w Γ A (.sort l) →
      HasType sig w (A :: Γ) b (shift 1 0 A) →
      HasType sig w Γ (.fix A b) A
  | conv {Γ : List XingTm} {t A B : XingTm} {l : XingLevel} :
      HasType sig w Γ t A →
      HasType sig w Γ B (.sort l) →
      Conv sig A B →
      HasType sig w Γ t B

/-- Well-formedness of a dependent context. -/
inductive CtxWf (sig : Sig) (w : WallMask) : List XingTm → Prop where
  | nil : CtxWf sig w []
  | cons {Γ : List XingTm} {A : XingTm} {l : XingLevel} :
      CtxWf sig w Γ → HasType sig w Γ A (.sort l) → CtxWf sig w (A :: Γ)

/-- Well-formedness of a global signature `sig`. -/
structure SigWf (sig : Sig) : Prop where
  tySorted : ∀ id, ∃ l, HasType sig (sig.wallOf id) [] (sig.tyOf id) (.sort l)
  defTyped : ∀ id d, sig.defOf id = some d → HasType sig (sig.wallOf id) [] d (sig.tyOf id)
  defWall  : ∀ id d, sig.defOf id = some d → wallLe (termWall sig d) (sig.wallOf id)

theorem lookupLt : ∀ {Γ : List XingTm} {k : Nat} {A : XingTm}, Lookup Γ k A → k < Γ.length
  | _, _, _, .here _ _ => Nat.succ_pos _
  | _, _, _, .there _ _ _ _ h => Nat.succ_lt_succ (lookupLt h)

theorem hasTypeClosed {sig : Sig} {w : WallMask} {Γ : List XingTm} {t T : XingTm}
    (h : HasType sig w Γ t T) : ClosedUpTo Γ.length t := by
  induction h with
  | sort _ => trivial
  | var hk => exact lookupLt hk
  | const _ _ _ _ => trivial
  | pi _ _ ihA ihB => exact ⟨ihA, ihB⟩
  | lam _ _ _ ihA ihb _ => exact ⟨ihA, ihb⟩
  | app _ _ ihf iha => exact ⟨ihf, iha⟩
  | letBind _ _ _ _ ihA ihv ihb _ => exact ⟨ihA, ihv, ihb⟩
  | fix _ _ _ ihA ihb => exact ⟨ihA, ihb⟩
  | conv _ _ _ iht _ => exact iht

theorem sigWfToClosed {sig : Sig} (hsig : SigWf sig) : SigClosed sig :=
  fun id d hd => hasTypeClosed (hsig.defTyped id d hd)

theorem sigWfToWallBound {sig : Sig} (hsig : SigWf sig) : SigWallBound sig :=
  hsig.defWall

/-- Every well-typed term respects the epistemic wall ceiling `w` of its typing judgment. -/
theorem hasTypeWallBound {sig : Sig} {w : WallMask} {Γ : List XingTm} {t T : XingTm}
    (h : HasType sig w Γ t T) : wallLe (termWall sig t) w := by
  induction h with
  | sort _ => exact wallLeLi w
  | var _ => exact wallLeLi w
  | const _ _ _ hw => exact hw
  | pi _ _ ihA ihB => exact wallJoinLub ihA ihB
  | lam _ _ _ ihA ihb _ => exact wallJoinLub ihA ihb
  | app _ _ ihf iha => exact wallLeTrans (wallJoinMono ihf iha) (wallJoinLub (wallLeRefl w) (wallLeRefl w))
  | letBind _ _ _ _ ihA ihv ihb _ => exact wallJoinLub ihA (wallJoinLub ihv ihb)
  | fix hyun _ _ ihA ihb =>
    have hy : wallLe WallMask.yunBit w :=
      ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h,
       fun h => Bool.noConfusion h, fun _ => hyun⟩
    exact wallJoinLub hy (wallJoinLub ihA ihb)
  | conv _ _ _ iht _ => exact iht

/-- Epistemic wall ceiling weakening: raising `w₁ ≤ w₂` preserves every typing derivation. -/
theorem hasTypeWallMono {sig : Sig} {w₁ w₂ : WallMask} (hw : wallLe w₁ w₂)
    {Γ : List XingTm} {t T : XingTm} (h : HasType sig w₁ Γ t T) : HasType sig w₂ Γ t T := by
  induction h with
  | sort l => exact .sort l
  | var hk => exact .var hk
  | const id ls hlen hle => exact .const id ls hlen (wallLeTrans hle hw)
  | pi _ _ ihA ihB => exact .pi ihA ihB
  | lam _ _ _ ihA ihb ihB => exact .lam ihA ihb ihB
  | app _ _ ihf iha => exact .app ihf iha
  | letBind _ _ _ _ ihA ihv ihb ihB => exact .letBind ihA ihv ihb ihB
  | fix hyun _ _ ihA ihb => exact .fix (hw.2.2.2 hyun) ihA ihb
  | conv _ _ hc iht ihB => exact .conv iht ihB hc

/-! ### Context Shifting, Weakening, Substitution & Universe Instantiation -/

private def shiftIdx (c k : Nat) : Nat :=
  match natBle c k with
  | true => k + 1
  | false => k

private theorem shiftIdxSucc (c k : Nat) :
    shiftIdx (c + 1) (k + 1) = shiftIdx c k + 1 := by
  unfold shiftIdx
  change (match natBle c k with | true => k + 1 + 1 | false => k + 1) =
    (match natBle c k with | true => k + 1 | false => k) + 1
  cases natBle c k <;> rfl

private theorem shiftVarEq (c k : Nat) :
    shift 1 c (.var k) = .var (shiftIdx c k) := by
  unfold shift shiftIdx
  cases natBle c k <;> rfl

/-- Shift each binder type in prefix `Γ₁` to account for inserting a new variable below `Γ₁`. -/
def shiftCtx (d : Nat) : List XingTm → List XingTm
  | [] => []
  | B :: Γ₁ => shift d Γ₁.length B :: shiftCtx d Γ₁

/-- Substitute `s` (typed in `Γ₂`) through prefix `Γ₁`. -/
def substCtx (s : XingTm) : List XingTm → List XingTm
  | [] => []
  | B :: Γ₁ => substAt Γ₁.length (shift Γ₁.length 0 s) B :: substCtx s Γ₁

private theorem substCtxLen (s : XingTm) : ∀ (Γ₁ : List XingTm), (substCtx s Γ₁).length = Γ₁.length
  | [] => rfl
  | _ :: Γ₁ => congrArg Nat.succ (substCtxLen s Γ₁)

private theorem lookupZeroInv {B T : XingTm} {rest : List XingTm}
    (h : Lookup (B :: rest) 0 T) : T = shift 1 0 B := by
  cases h; rfl

private theorem lookupSuccInv {B T : XingTm} {rest : List XingTm} {k : Nat}
    (h : Lookup (B :: rest) (k + 1) T) : ∃ T', T = shift 1 0 T' ∧ Lookup rest k T' :=
  Lookup.rec
    (motive := fun Γ n A _ =>
      match Γ, n with
      | _ :: r, j + 1 => ∃ A', A = shift 1 0 A' ∧ Lookup r j A'
      | _, _ => True)
    (fun _ _ => trivial)
    (fun _ A _ _ hk _ => ⟨A, rfl, hk⟩)
    h

private theorem lookupShiftIdx :
    ∀ (Γ₁ Γ₂ : List XingTm) (A T : XingTm) (k : Nat),
      Lookup (Γ₁ ++ Γ₂) k T →
      Lookup (shiftCtx 1 Γ₁ ++ A :: Γ₂) (shiftIdx Γ₁.length k) (shift 1 Γ₁.length T)
  | [], _, A, T, k, h => Lookup.there _ T A k h
  | B :: Γ₁, Γ₂, A, T, 0, h => by
    have hTB : T = shift 1 0 B := lookupZeroInv h
    rw [hTB]
    show Lookup (shift 1 Γ₁.length B :: (shiftCtx 1 Γ₁ ++ A :: Γ₂)) 0
      (shift 1 (Γ₁.length + 1) (shift 1 0 B))
    have hcomm : shift 1 (Γ₁.length + 1) (shift 1 0 B) = shift 1 0 (shift 1 Γ₁.length B) :=
      shiftShift 1 1 0 Γ₁.length (Nat.zero_le _) B
    rw [hcomm]
    exact Lookup.here (shiftCtx 1 Γ₁ ++ A :: Γ₂) (shift 1 Γ₁.length B)
  | B :: Γ₁, Γ₂, A, T, k + 1, h => by
    have ⟨T', hT', hk⟩ := lookupSuccInv h
    rw [hT']
    show Lookup (shift 1 Γ₁.length B :: (shiftCtx 1 Γ₁ ++ A :: Γ₂))
      (shiftIdx (Γ₁.length + 1) (k + 1))
      (shift 1 (Γ₁.length + 1) (shift 1 0 T'))
    rw [shiftIdxSucc Γ₁.length k]
    have hcomm : shift 1 (Γ₁.length + 1) (shift 1 0 T') = shift 1 0 (shift 1 Γ₁.length T') :=
      shiftShift 1 1 0 Γ₁.length (Nat.zero_le _) T'
    rw [hcomm]
    exact Lookup.there (shiftCtx 1 Γ₁ ++ A :: Γ₂) (shift 1 Γ₁.length T')
      (shift 1 Γ₁.length B) (shiftIdx Γ₁.length k)
      (lookupShiftIdx Γ₁ Γ₂ A T' k hk)

private theorem weakeningInsertAux {sig : Sig} {w : WallMask} (hc : SigClosed sig) (hsig : SigWf sig)
    {Δ : List XingTm} {t T : XingTm} (ht : HasType sig w Δ t T) :
    ∀ (Γ₁ Γ₂ : List XingTm) (A : XingTm), Δ = Γ₁ ++ Γ₂ →
      HasType sig w (shiftCtx 1 Γ₁ ++ A :: Γ₂) (shift 1 Γ₁.length t) (shift 1 Γ₁.length T) := by
  induction ht with
  | sort l => intro _ _ _ _; exact .sort l
  | var hk =>
    intro Γ₁ Γ₂ A hΔ; subst hΔ
    exact Eq.subst (motive := fun tm =>
        HasType sig w (shiftCtx 1 Γ₁ ++ A :: Γ₂) tm (shift 1 Γ₁.length _))
      (shiftVarEq Γ₁.length _).symm
      (HasType.var (lookupShiftIdx Γ₁ Γ₂ A _ _ hk))
  | const id ls hlen hwall =>
    intro Γ₁ _ _ _
    have htyCl : ClosedUpTo Γ₁.length (instUniv (levelAt ls) (sig.tyOf id)) := by
      have ⟨_, hts⟩ := hsig.tySorted id
      exact closedMono (Nat.zero_le _) (closedInstUniv (levelAt ls) (hasTypeClosed hts))
    rw [shiftClosed htyCl]
    exact .const id ls hlen hwall
  | pi _ _ ihdom ihcod =>
    intro Γ₁ Γ₂ A hΔ; subst hΔ
    exact .pi (ihdom Γ₁ Γ₂ A rfl) (ihcod (_ :: Γ₁) Γ₂ A rfl)
  | lam _ _ _ ihdom ihbody ihB =>
    intro Γ₁ Γ₂ A hΔ; subst hΔ
    exact .lam (ihdom Γ₁ Γ₂ A rfl) (ihbody (_ :: Γ₁) Γ₂ A rfl) (ihB (_ :: Γ₁) Γ₂ A rfl)
  | app _ _ ihfn iharg =>
    intro Γ₁ Γ₂ A hΔ; subst hΔ
    rw [shiftSubstGe 1 Γ₁.length 0 (Nat.zero_le _) _ _]
    exact .app (ihfn Γ₁ Γ₂ A rfl) (iharg Γ₁ Γ₂ A rfl)
  | letBind _ _ _ _ ihty ihval ihbody ihB =>
    intro Γ₁ Γ₂ A hΔ; subst hΔ
    rw [shiftSubstGe 1 Γ₁.length 0 (Nat.zero_le _) _ _]
    exact .letBind (ihty Γ₁ Γ₂ A rfl) (ihval Γ₁ Γ₂ A rfl)
      (ihbody (_ :: Γ₁) Γ₂ A rfl) (ihB (_ :: Γ₁) Γ₂ A rfl)
  | fix hyun _ _ ihty ihbody =>
    intro Γ₁ Γ₂ A hΔ; subst hΔ
    have ih := ihbody (_ :: Γ₁) Γ₂ A rfl
    change HasType sig w (shift 1 Γ₁.length _ :: (shiftCtx 1 Γ₁ ++ A :: Γ₂))
      (shift 1 (Γ₁.length + 1) _) (shift 1 (Γ₁.length + 1) (shift 1 0 _)) at ih
    rw [shiftShift 1 1 0 Γ₁.length (Nat.zero_le _)] at ih
    exact .fix hyun (ihty Γ₁ Γ₂ A rfl) ih
  | conv _ _ hconv iht ihB =>
    intro Γ₁ Γ₂ A hΔ; subst hΔ
    exact .conv (iht Γ₁ Γ₂ A rfl) (ihB Γ₁ Γ₂ A rfl) (convShift hc 1 Γ₁.length hconv)

/-- **Weakening (general insertion):** inserting `A` after prefix `Γ₁` preserves dependent typing. -/
theorem weakeningInsert {sig : Sig} {w : WallMask} (hc : SigClosed sig) (hsig : SigWf sig)
    (Γ₁ Γ₂ : List XingTm) (A : XingTm) {t T : XingTm}
    (ht : HasType sig w (Γ₁ ++ Γ₂) t T) :
    HasType sig w (shiftCtx 1 Γ₁ ++ A :: Γ₂) (shift 1 Γ₁.length t) (shift 1 Γ₁.length T) :=
  weakeningInsertAux hc hsig ht Γ₁ Γ₂ A rfl

/-- **Weakening (head extension):** extending `Γ` with `A` preserves dependent typing. -/
theorem weakening {sig : Sig} {w : WallMask} (hsig : SigWf sig)
    (Γ : List XingTm) (A : XingTm) {t T : XingTm}
    (ht : HasType sig w Γ t T) : HasType sig w (A :: Γ) (shift 1 0 t) (shift 1 0 T) :=
  weakeningInsert (sigWfToClosed hsig) hsig [] Γ A ht

/-- Weakening a term typed in `Γ₂` by prepending an arbitrary context prefix `Γ₁`. -/
theorem weakeningPrefix {sig : Sig} {w : WallMask} (hsig : SigWf sig) :
    ∀ (Γ₁ Γ₂ : List XingTm) {t T : XingTm},
      HasType sig w Γ₂ t T →
      HasType sig w (Γ₁ ++ Γ₂) (shift Γ₁.length 0 t) (shift Γ₁.length 0 T)
  | [], Γ₂, t, T, ht => by
    show HasType sig w Γ₂ (shift 0 0 t) (shift 0 0 T)
    rw [shiftZero 0 t, shiftZero 0 T]
    exact ht
  | A :: Γ₁, Γ₂, t, T, ht => by
    have ih := weakeningPrefix hsig Γ₁ Γ₂ ht
    have h1 := weakening hsig (Γ₁ ++ Γ₂) A ih
    rw [shiftAdd Γ₁.length 1 0 t, shiftAdd Γ₁.length 1 0 T] at h1
    exact h1

private theorem lookupLtPrefix :
    ∀ (Γ₁ Γ₂ : List XingTm) (A s T : XingTm) (k : Nat),
      k < Γ₁.length → Lookup (Γ₁ ++ A :: Γ₂) k T →
      Lookup (substCtx s Γ₁ ++ Γ₂) k (substAt Γ₁.length (shift Γ₁.length 0 s) T)
  | [], _, _, _, _, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | B :: Γ₁, Γ₂, _, s, T, 0, _, h => by
    have hTB : T = shift 1 0 B := lookupZeroInv h
    rw [hTB]
    show Lookup (substAt Γ₁.length (shift Γ₁.length 0 s) B :: (substCtx s Γ₁ ++ Γ₂)) 0
      (substAt (Γ₁.length + 1) (shift (Γ₁.length + 1) 0 s) (shift 1 0 B))
    have hcomm : shift 1 0 (substAt Γ₁.length (shift Γ₁.length 0 s) B) =
        substAt (Γ₁.length + 1) (shift 1 0 (shift Γ₁.length 0 s)) (shift 1 0 B) :=
      shiftSubstLt 1 0 Γ₁.length (Nat.zero_le _) (shift Γ₁.length 0 s) B
    rw [shiftAdd Γ₁.length 1 0 s] at hcomm
    rw [← hcomm]
    exact Lookup.here (substCtx s Γ₁ ++ Γ₂) (substAt Γ₁.length (shift Γ₁.length 0 s) B)
  | B :: Γ₁, Γ₂, A, s, T, k + 1, hlt, h => by
    have ⟨T', hT', hk⟩ := lookupSuccInv h
    rw [hT']
    show Lookup (substAt Γ₁.length (shift Γ₁.length 0 s) B :: (substCtx s Γ₁ ++ Γ₂)) (k + 1)
      (substAt (Γ₁.length + 1) (shift (Γ₁.length + 1) 0 s) (shift 1 0 T'))
    have hcomm : shift 1 0 (substAt Γ₁.length (shift Γ₁.length 0 s) T') =
        substAt (Γ₁.length + 1) (shift 1 0 (shift Γ₁.length 0 s)) (shift 1 0 T') :=
      shiftSubstLt 1 0 Γ₁.length (Nat.zero_le _) (shift Γ₁.length 0 s) T'
    rw [shiftAdd Γ₁.length 1 0 s] at hcomm
    rw [← hcomm]
    exact Lookup.there (substCtx s Γ₁ ++ Γ₂)
      (substAt Γ₁.length (shift Γ₁.length 0 s) T')
      (substAt Γ₁.length (shift Γ₁.length 0 s) B) k
      (lookupLtPrefix Γ₁ Γ₂ A s T' k (Nat.lt_of_succ_lt_succ hlt) hk)

private theorem lookupEqPrefix :
    ∀ (Γ₁ Γ₂ : List XingTm) (A T : XingTm),
      Lookup (Γ₁ ++ A :: Γ₂) Γ₁.length T → T = shift (Γ₁.length + 1) 0 A
  | [], _, _, _, h => lookupZeroInv h
  | _ :: Γ₁, Γ₂, A, T, h => by
    have ⟨T', hT', hk⟩ := lookupSuccInv h
    rw [hT', lookupEqPrefix Γ₁ Γ₂ A T' hk, shiftAdd (Γ₁.length + 1) 1 0 A]
    rfl

private theorem lookupGtPrefix :
    ∀ (Γ₁ Γ₂ : List XingTm) (A s T : XingTm) (k : Nat),
      Γ₁.length < k → Lookup (Γ₁ ++ A :: Γ₂) k T →
      Lookup (substCtx s Γ₁ ++ Γ₂) (k - 1) (substAt Γ₁.length (shift Γ₁.length 0 s) T)
  | [], _, _, _, _, 0, hgt, _ => absurd hgt (Nat.not_lt_zero _)
  | [], Γ₂, _, s, T, k + 1, _, h => by
    have ⟨T', hT', hk⟩ := lookupSuccInv h
    show Lookup Γ₂ k (substAt 0 (shift 0 0 s) T)
    rw [hT', shiftZero 0 s, substShiftCancelOne 0 s T']
    exact hk
  | _ :: _, _, _, _, _, 0, hgt, _ => absurd hgt (Nat.not_lt_zero _)
  | B :: Γ₁, Γ₂, A, s, T, k + 1, hgt, h => by
    have ⟨T', hT', hk⟩ := lookupSuccInv h
    have hgt' : Γ₁.length < k := Nat.lt_of_succ_lt_succ hgt
    have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt'
    have hrec := lookupGtPrefix Γ₁ Γ₂ A s T' k hgt' hk
    rw [hT']
    show Lookup (substAt Γ₁.length (shift Γ₁.length 0 s) B :: (substCtx s Γ₁ ++ Γ₂)) k
      (substAt (Γ₁.length + 1) (shift (Γ₁.length + 1) 0 s) (shift 1 0 T'))
    have hcomm : shift 1 0 (substAt Γ₁.length (shift Γ₁.length 0 s) T') =
        substAt (Γ₁.length + 1) (shift 1 0 (shift Γ₁.length 0 s)) (shift 1 0 T') :=
      shiftSubstLt 1 0 Γ₁.length (Nat.zero_le _) (shift Γ₁.length 0 s) T'
    rw [shiftAdd Γ₁.length 1 0 s] at hcomm
    rw [← hcomm]
    have hthere := Lookup.there (substCtx s Γ₁ ++ Γ₂)
      (substAt Γ₁.length (shift Γ₁.length 0 s) T')
      (substAt Γ₁.length (shift Γ₁.length 0 s) B) (k - 1) hrec
    rwa [natPredAddOne hk_pos] at hthere

private theorem substPreservesTypingAux {sig : Sig} {w : WallMask} (hsig : SigWf sig)
    {Δ : List XingTm} {t T : XingTm} (ht : HasType sig w Δ t T) :
    ∀ (Γ₁ Γ₂ : List XingTm) {A s : XingTm}, Δ = Γ₁ ++ A :: Γ₂ →
      HasType sig w Γ₂ s A →
      HasType sig w (substCtx s Γ₁ ++ Γ₂)
        (substAt Γ₁.length (shift Γ₁.length 0 s) t)
        (substAt Γ₁.length (shift Γ₁.length 0 s) T) := by
  induction ht with
  | sort l => intro _ _ _ _ _ _; exact .sort l
  | var hk =>
    intro Γ₁ Γ₂ A s hΔ hs; subst hΔ
    show HasType sig w (substCtx s Γ₁ ++ Γ₂)
      (match natCmp _ Γ₁.length with
        | .lt => XingTm.var _
        | .eq => shift Γ₁.length 0 s
        | .gt => XingTm.var (_ - 1))
      (substAt Γ₁.length (shift Γ₁.length 0 s) _)
    cases hcmp : natCmp _ Γ₁.length with
    | lt => exact .var (lookupLtPrefix Γ₁ Γ₂ A s _ _ (natCmpLtSpec hcmp) hk)
    | eq =>
      have hkeq := natCmpEqSpec hcmp
      rw [hkeq] at hk
      rw [lookupEqPrefix Γ₁ Γ₂ A _ hk]
      have hcancel := substShiftCancel 0 Γ₁.length Γ₁.length (Nat.zero_le _)
        (by rw [Nat.zero_add]; exact Nat.le_refl _) (shift Γ₁.length 0 s) A
      rw [hcancel]
      have hwk := weakeningPrefix hsig (substCtx s Γ₁) Γ₂ hs
      rwa [substCtxLen s Γ₁] at hwk
    | gt => exact .var (lookupGtPrefix Γ₁ Γ₂ A s _ _ (natCmpGtSpec hcmp) hk)
  | const id ls hlen hwall =>
    intro Γ₁ _ _ _ _ _
    have htyCl : ClosedUpTo Γ₁.length (instUniv (levelAt ls) (sig.tyOf id)) := by
      have ⟨_, hts⟩ := hsig.tySorted id
      exact closedMono (Nat.zero_le _) (closedInstUniv (levelAt ls) (hasTypeClosed hts))
    rw [substClosed htyCl]
    exact .const id ls hlen hwall
  | pi _ _ ihdom ihcod =>
    intro Γ₁ Γ₂ _ s hΔ hs; subst hΔ
    have ih2 := ihcod (_ :: Γ₁) Γ₂ rfl hs
    change HasType sig w (substAt Γ₁.length (shift Γ₁.length 0 s) _ :: (substCtx s Γ₁ ++ Γ₂))
      (substAt (Γ₁.length + 1) (shift (Γ₁.length + 1) 0 s) _)
      (substAt (Γ₁.length + 1) (shift (Γ₁.length + 1) 0 s) _) at ih2
    rw [← shiftAdd Γ₁.length 1 0 s] at ih2
    exact .pi (ihdom Γ₁ Γ₂ rfl hs) ih2
  | lam _ _ _ ihdom ihbody ihB =>
    intro Γ₁ Γ₂ _ s hΔ hs; subst hΔ
    have ihb := ihbody (_ :: Γ₁) Γ₂ rfl hs
    have ihB' := ihB (_ :: Γ₁) Γ₂ rfl hs
    change HasType sig w (substAt Γ₁.length (shift Γ₁.length 0 s) _ :: (substCtx s Γ₁ ++ Γ₂))
      (substAt (Γ₁.length + 1) (shift (Γ₁.length + 1) 0 s) _)
      (substAt (Γ₁.length + 1) (shift (Γ₁.length + 1) 0 s) _) at ihb
    change HasType sig w (substAt Γ₁.length (shift Γ₁.length 0 s) _ :: (substCtx s Γ₁ ++ Γ₂))
      (substAt (Γ₁.length + 1) (shift (Γ₁.length + 1) 0 s) _)
      (substAt (Γ₁.length + 1) (shift (Γ₁.length + 1) 0 s) _) at ihB'
    rw [← shiftAdd Γ₁.length 1 0 s] at ihb ihB'
    exact .lam (ihdom Γ₁ Γ₂ rfl hs) ihb ihB'
  | app _ _ ihfn iharg =>
    intro Γ₁ Γ₂ _ s hΔ hs; subst hΔ
    rw [substCommZero Γ₁.length _ (shift Γ₁.length 0 s) _]
    exact .app (ihfn Γ₁ Γ₂ rfl hs) (iharg Γ₁ Γ₂ rfl hs)
  | letBind _ _ _ _ ihty ihval ihbody ihB =>
    intro Γ₁ Γ₂ _ s hΔ hs; subst hΔ
    rw [substCommZero Γ₁.length _ (shift Γ₁.length 0 s) _]
    have ihb := ihbody (_ :: Γ₁) Γ₂ rfl hs
    have ihB' := ihB (_ :: Γ₁) Γ₂ rfl hs
    change HasType sig w (substAt Γ₁.length (shift Γ₁.length 0 s) _ :: (substCtx s Γ₁ ++ Γ₂))
      (substAt (Γ₁.length + 1) (shift (Γ₁.length + 1) 0 s) _)
      (substAt (Γ₁.length + 1) (shift (Γ₁.length + 1) 0 s) _) at ihb
    change HasType sig w (substAt Γ₁.length (shift Γ₁.length 0 s) _ :: (substCtx s Γ₁ ++ Γ₂))
      (substAt (Γ₁.length + 1) (shift (Γ₁.length + 1) 0 s) _)
      (substAt (Γ₁.length + 1) (shift (Γ₁.length + 1) 0 s) _) at ihB'
    rw [← shiftAdd Γ₁.length 1 0 s] at ihb ihB'
    exact .letBind (ihty Γ₁ Γ₂ rfl hs) (ihval Γ₁ Γ₂ rfl hs) ihb ihB'
  | fix hyun _ _ ihty ihbody =>
    intro Γ₁ Γ₂ _ s hΔ hs; subst hΔ
    have ihb := ihbody (_ :: Γ₁) Γ₂ rfl hs
    change HasType sig w (substAt Γ₁.length (shift Γ₁.length 0 s) _ :: (substCtx s Γ₁ ++ Γ₂))
      (substAt (Γ₁.length + 1) (shift (Γ₁.length + 1) 0 s) _)
      (substAt (Γ₁.length + 1) (shift (Γ₁.length + 1) 0 s) (shift 1 0 _)) at ihb
    rw [← shiftAdd Γ₁.length 1 0 s, ← shiftSubstLt 1 0 Γ₁.length (Nat.zero_le _)] at ihb
    exact .fix hyun (ihty Γ₁ Γ₂ rfl hs) ihb
  | conv _ _ hconv iht ihB =>
    intro Γ₁ Γ₂ _ s hΔ hs; subst hΔ
    exact .conv (iht Γ₁ Γ₂ rfl hs) (ihB Γ₁ Γ₂ rfl hs)
      (convSubstLeft (sigWfToClosed hsig) Γ₁.length (shift Γ₁.length 0 s) hconv)

/-- **Substitution Lemma (general position):** substituting `s : A` (typed in `Γ₂`) for variable
    `Γ₁.length` preserves dependent typing under `substCtx s Γ₁ ++ Γ₂`. -/
theorem substPreservesTyping {sig : Sig} {w : WallMask} (hsig : SigWf sig)
    (Γ₁ Γ₂ : List XingTm) {A s t T : XingTm}
    (ht : HasType sig w (Γ₁ ++ A :: Γ₂) t T) (hs : HasType sig w Γ₂ s A) :
    HasType sig w (substCtx s Γ₁ ++ Γ₂)
      (substAt Γ₁.length (shift Γ₁.length 0 s) t)
      (substAt Γ₁.length (shift Γ₁.length 0 s) T) :=
  substPreservesTypingAux hsig ht Γ₁ Γ₂ rfl hs

/-- Top-level substitution lemma matching β, ζ, and fix unfolding (`Γ₁ = []`). -/
theorem substPreservesTypingTop {sig : Sig} {w : WallMask} (hsig : SigWf sig)
    {Γ : List XingTm} {A B s body : XingTm}
    (hbody : HasType sig w (A :: Γ) body B) (hs : HasType sig w Γ s A) :
    HasType sig w Γ (substAt 0 s body) (substAt 0 s B) := by
  have h := substPreservesTyping hsig [] Γ hbody hs
  change HasType sig w Γ (substAt 0 (shift 0 0 s) body) (substAt 0 (shift 0 0 s) B) at h
  rwa [shiftZero 0 s] at h

/-- Context-wide universe level instantiation. -/
def instUnivCtx (sub : Nat → XingLevel) (Γ : List XingTm) : List XingTm :=
  Γ.map (instUniv sub)

private theorem lookupInstUniv (sub : Nat → XingLevel) :
    ∀ {Γ : List XingTm} {k : Nat} {A : XingTm},
      Lookup Γ k A → Lookup (instUnivCtx sub Γ) k (instUniv sub A)
  | _, _, _, .here Γ A => by
    rw [instUnivShift sub 1 0 A]
    exact .here (instUnivCtx sub Γ) (instUniv sub A)
  | _, _, _, .there Γ A B k hk => by
    rw [instUnivShift sub 1 0 A]
    exact .there (instUnivCtx sub Γ) (instUniv sub A) (instUniv sub B) k (lookupInstUniv sub hk)

/-- **Universe Instantiation Lemma:** simultaneous universe substitution preserves dependent typing. -/
theorem instUnivPreservesTyping {sig : Sig} {w : WallMask} (sub : Nat → XingLevel)
    {Γ : List XingTm} {t T : XingTm} (ht : HasType sig w Γ t T) :
    HasType sig w (instUnivCtx sub Γ) (instUniv sub t) (instUniv sub T) := by
  induction ht with
  | sort l => exact .sort (instLevel sub l)
  | var hk => exact .var (lookupInstUniv sub hk)
  | const id ls hlen hwall =>
    rw [instUnivConstDef sub ls (sig.tyOf id)]
    exact .const id (ls.map (instLevel sub)) ((listLengthMap _ ls).trans hlen) hwall
  | pi _ _ ihA ihB => exact .pi ihA ihB
  | lam _ _ _ ihA ihb ihB => exact .lam ihA ihb ihB
  | app _ _ ihf iha =>
    rw [instUnivSubst sub 0 _ _]
    exact .app ihf iha
  | letBind _ _ _ _ ihA ihv ihb ihB =>
    rw [instUnivSubst sub 0 _ _]
    exact .letBind ihA ihv ihb ihB
  | fix hyun _ _ ihA ihb =>
    rw [instUnivShift sub 1 0 _] at ihb
    exact .fix hyun ihA ihb
  | conv _ _ hconv iht ihB =>
    exact .conv iht ihB (convInstUniv sub hconv)

/-! ### Regularity, Context Conversion & Inversion (Generation) Lemmas -/

private theorem lookupValidType {sig : Sig} {w : WallMask} (hsig : SigWf sig) :
    ∀ {Γ : List XingTm} {k : Nat} {A : XingTm},
      CtxWf sig w Γ → Lookup Γ k A → ∃ l, HasType sig w Γ A (.sort l)
  | _, _, _, .cons _ hA, .here _ _ => ⟨_, weakening hsig _ _ hA⟩
  | _, _, _, .cons hΓ _, .there _ _ B _ hk =>
    have ⟨l, hA⟩ := lookupValidType hsig hΓ hk
    ⟨l, weakening hsig _ B hA⟩

private theorem piInvAux {sig : Sig} {w : WallMask} {Γ : List XingTm} {x y : XingTm}
    (hxy : HasType sig w Γ x y) :
    ∀ {A B : XingTm}, x = .pi A B →
      ∃ l₁ l₂, HasType sig w Γ A (.sort l₁) ∧
        HasType sig w (A :: Γ) B (.sort l₂) ∧
        Conv sig (.sort (.imax l₁ l₂)) y := by
  induction hxy with
  | pi hA hB =>
    intro A B hx
    have hAeq := piDomInj hx
    have hBeq := piCodInj hx
    subst hAeq; subst hBeq
    exact ⟨_, _, hA, hB, .refl _⟩
  | conv _ _ hconv ih _ =>
    intro A B hx
    have ⟨l₁, l₂, hA, hB, hc⟩ := ih hx
    exact ⟨l₁, l₂, hA, hB, .trans hc hconv⟩
  | sort _ | var _ | const _ _ _ _ | lam _ _ _ | app _ _ | letBind _ _ _ _ | fix _ _ _ =>
    intro _ _ hx; cases hx

theorem piInv {sig : Sig} {w : WallMask} {Γ : List XingTm} {A B T : XingTm}
    (h : HasType sig w Γ (.pi A B) T) :
    ∃ l₁ l₂, HasType sig w Γ A (.sort l₁) ∧
      HasType sig w (A :: Γ) B (.sort l₂) ∧
      Conv sig (.sort (.imax l₁ l₂)) T :=
  piInvAux h rfl

private theorem lamInvAux {sig : Sig} {w : WallMask} {Γ : List XingTm} {x y : XingTm}
    (hxy : HasType sig w Γ x y) :
    ∀ {A b : XingTm}, x = .lam A b →
      ∃ l₁ l₂ B, HasType sig w Γ A (.sort l₁) ∧
        HasType sig w (A :: Γ) b B ∧
        HasType sig w (A :: Γ) B (.sort l₂) ∧
        Conv sig (.pi A B) y := by
  induction hxy with
  | lam hA hb hB =>
    intro A b hx
    have hAeq := lamDomInj hx
    have hbeq := lamBodyInj hx
    subst hAeq; subst hbeq
    exact ⟨_, _, _, hA, hb, hB, .refl _⟩
  | conv _ _ hconv ih _ =>
    intro A b hx
    have ⟨l₁, l₂, B, hA, hb, hB, hc⟩ := ih hx
    exact ⟨l₁, l₂, B, hA, hb, hB, .trans hc hconv⟩
  | sort _ | var _ | const _ _ _ _ | pi _ _ | app _ _ | letBind _ _ _ _ | fix _ _ _ =>
    intro _ _ hx; cases hx

theorem lamInv {sig : Sig} {w : WallMask} {Γ : List XingTm} {A b T : XingTm}
    (h : HasType sig w Γ (.lam A b) T) :
    ∃ l₁ l₂ B, HasType sig w Γ A (.sort l₁) ∧
      HasType sig w (A :: Γ) b B ∧
      HasType sig w (A :: Γ) B (.sort l₂) ∧
      Conv sig (.pi A B) T :=
  lamInvAux h rfl

private theorem appInvAux {sig : Sig} {w : WallMask} {Γ : List XingTm} {x y : XingTm}
    (hxy : HasType sig w Γ x y) :
    ∀ {f a : XingTm}, x = .app f a →
      ∃ A B, HasType sig w Γ f (.pi A B) ∧
        HasType sig w Γ a A ∧
        Conv sig (substAt 0 a B) y := by
  induction hxy with
  | app hf ha =>
    intro _ _ hx; cases hx
    exact ⟨_, _, hf, ha, .refl _⟩
  | conv _ _ hconv ih _ =>
    intro _ _ hx
    have ⟨A, B, hf, ha, hc⟩ := ih hx
    exact ⟨A, B, hf, ha, .trans hc hconv⟩
  | sort _ | var _ | const _ _ _ _ | pi _ _ | lam _ _ _ | letBind _ _ _ _ | fix _ _ _ =>
    intro _ _ hx; cases hx

theorem appInv {sig : Sig} {w : WallMask} {Γ : List XingTm} {f a T : XingTm}
    (h : HasType sig w Γ (.app f a) T) :
    ∃ A B, HasType sig w Γ f (.pi A B) ∧
      HasType sig w Γ a A ∧
      Conv sig (substAt 0 a B) T :=
  appInvAux h rfl

private theorem letInvAux {sig : Sig} {w : WallMask} {Γ : List XingTm} {x y : XingTm}
    (hxy : HasType sig w Γ x y) :
    ∀ {A v b : XingTm}, x = .letBind A v b →
      ∃ l₁ l₂ B, HasType sig w Γ A (.sort l₁) ∧
        HasType sig w Γ v A ∧
        HasType sig w (A :: Γ) b B ∧
        HasType sig w (A :: Γ) B (.sort l₂) ∧
        Conv sig (substAt 0 v B) y := by
  induction hxy with
  | letBind hA hv hb hB =>
    intro _ _ _ hx; cases hx
    exact ⟨_, _, _, hA, hv, hb, hB, .refl _⟩
  | conv _ _ hconv ih _ =>
    intro _ _ _ hx
    have ⟨l₁, l₂, B, hA, hv, hb, hB, hc⟩ := ih hx
    exact ⟨l₁, l₂, B, hA, hv, hb, hB, .trans hc hconv⟩
  | sort _ | var _ | const _ _ _ _ | pi _ _ | lam _ _ _ | app _ _ | fix _ _ _ =>
    intro _ _ _ hx; cases hx

theorem letInv {sig : Sig} {w : WallMask} {Γ : List XingTm} {A v b T : XingTm}
    (h : HasType sig w Γ (.letBind A v b) T) :
    ∃ l₁ l₂ B, HasType sig w Γ A (.sort l₁) ∧
      HasType sig w Γ v A ∧
      HasType sig w (A :: Γ) b B ∧
      HasType sig w (A :: Γ) B (.sort l₂) ∧
      Conv sig (substAt 0 v B) T :=
  letInvAux h rfl

private theorem fixInvAux {sig : Sig} {w : WallMask} {Γ : List XingTm} {x y : XingTm}
    (hxy : HasType sig w Γ x y) :
    ∀ {A b : XingTm}, x = .fix A b →
      ∃ l, w.yun = true ∧ HasType sig w Γ A (.sort l) ∧
        HasType sig w (A :: Γ) b (shift 1 0 A) ∧
        Conv sig A y := by
  induction hxy with
  | fix hyun hA hb =>
    intro _ _ hx; cases hx
    exact ⟨_, hyun, hA, hb, .refl _⟩
  | conv _ _ hconv ih _ =>
    intro _ _ hx
    have ⟨l, hyun, hA, hb, hc⟩ := ih hx
    exact ⟨l, hyun, hA, hb, .trans hc hconv⟩
  | sort _ | var _ | const _ _ _ _ | pi _ _ | lam _ _ _ | app _ _ | letBind _ _ _ _ =>
    intro _ _ hx; cases hx

theorem fixInv {sig : Sig} {w : WallMask} {Γ : List XingTm} {A b T : XingTm}
    (h : HasType sig w Γ (.fix A b) T) :
    ∃ l, w.yun = true ∧ HasType sig w Γ A (.sort l) ∧
      HasType sig w (A :: Γ) b (shift 1 0 A) ∧
      Conv sig A T :=
  fixInvAux h rfl

private theorem constInvAux {sig : Sig} {w : WallMask} {Γ : List XingTm} {x y : XingTm}
    (hxy : HasType sig w Γ x y) :
    ∀ {id : Nat} {ls : List XingLevel}, x = .const id ls →
      ls.length = sig.arity id ∧ wallLe (sig.wallOf id) w ∧
        Conv sig (instUniv (levelAt ls) (sig.tyOf id)) y := by
  induction hxy with
  | const _ _ hlen hwall =>
    intro _ _ hx; cases hx
    exact ⟨hlen, hwall, .refl _⟩
  | conv _ _ hconv ih _ =>
    intro _ _ hx
    have ⟨hlen, hwall, hc⟩ := ih hx
    exact ⟨hlen, hwall, .trans hc hconv⟩
  | sort _ | var _ | pi _ _ | lam _ _ _ | app _ _ | letBind _ _ _ _ | fix _ _ _ =>
    intro _ _ hx; cases hx

theorem constInv {sig : Sig} {w : WallMask} {Γ : List XingTm} {id : Nat} {ls : List XingLevel}
    {T : XingTm} (h : HasType sig w Γ (.const id ls) T) :
    ls.length = sig.arity id ∧ wallLe (sig.wallOf id) w ∧
      Conv sig (instUniv (levelAt ls) (sig.tyOf id)) T :=
  constInvAux h rfl

/-- **Regularity (Type Validity):** every well-typed term in a well-formed context has a sorted type. -/
theorem hasTypeValidType {sig : Sig} {w : WallMask} (hsig : SigWf sig) :
    ∀ {Γ : List XingTm} {t T : XingTm},
      CtxWf sig w Γ → HasType sig w Γ t T → ∃ l, HasType sig w Γ T (.sort l)
  | _, _, _, _, .sort l => ⟨.succ (.succ l), .sort (.succ l)⟩
  | _, _, _, hctx, .var hk => lookupValidType hsig hctx hk
  | Γ, _, _, _, .const id ls _ hwall => by
    have ⟨l, hts⟩ := hsig.tySorted id
    have hmw : HasType sig w [] (sig.tyOf id) (.sort l) := hasTypeWallMono hwall hts
    have hi : HasType sig w [] (instUniv (levelAt ls) (sig.tyOf id)) (.sort (instLevel (levelAt ls) l)) :=
      instUnivPreservesTyping (levelAt ls) hmw
    have hcl0 : ClosedUpTo 0 (instUniv (levelAt ls) (sig.tyOf id)) := hasTypeClosed hi
    have hwk := weakeningPrefix hsig Γ [] hi
    rw [listAppendNil, shiftClosed hcl0] at hwk
    exact ⟨instLevel (levelAt ls) l, hwk⟩
  | _, _, _, _, .pi (l₁ := l₁) (l₂ := l₂) _ _ => ⟨.succ (.imax l₁ l₂), .sort (.imax l₁ l₂)⟩
  | _, _, _, _, .lam hA _ hB => ⟨_, .pi hA hB⟩
  | _, _, _, hctx, .app hf ha => by
    have ⟨_, hpi⟩ := hasTypeValidType hsig hctx hf
    have ⟨_, _, _, hB, _⟩ := piInv hpi
    exact ⟨_, substPreservesTypingTop hsig hB ha⟩
  | _, _, _, _, .letBind _ hv _ hB => ⟨_, substPreservesTypingTop hsig hB hv⟩
  | _, _, _, _, .fix _ hA _ => ⟨_, hA⟩
  | _, _, _, _, .conv _ hB _ => ⟨_, hB⟩

/-- Shift a conversion relation across a prefix `Γ₁`. -/
private theorem convShiftMulti {sig : Sig} (hc : SigClosed sig) (n : Nat) {t₁ t₂ : XingTm}
    (h : Conv sig t₁ t₂) : Conv sig (shift n 0 t₁) (shift n 0 t₂) :=
  convShift hc n 0 h

private theorem ctxConvAux {sig : Sig} {w : WallMask} (hsig : SigWf sig)
    {Δ : List XingTm} {t T : XingTm} (ht : HasType sig w Δ t T) :
    ∀ (Γ₁ Γ₂ : List XingTm) {A A' : XingTm} {lA : XingLevel}, Δ = Γ₁ ++ A :: Γ₂ →
      HasType sig w Γ₂ A (.sort lA) →
      Conv sig A A' →
      HasType sig w (Γ₁ ++ A' :: Γ₂) t T := by
  induction ht with
  | sort l => intro _ _ _ _ _ _ _ _; exact .sort l
  | var hk =>
    intro Γ₁ Γ₂ A A' lA hΔ hA hconv; subst hΔ
    have hvarConv : ∀ (k : Nat) (U : XingTm),
        Lookup (Γ₁ ++ A :: Γ₂) k U → HasType sig w (Γ₁ ++ A' :: Γ₂) (.var k) U := by
      intro k U hl
      cases hcmp : natCmp k Γ₁.length with
      | lt =>
        have hgen : ∀ (P : List XingTm) (m : Nat) (V : XingTm),
            m < P.length → Lookup (P ++ A :: Γ₂) m V → Lookup (P ++ A' :: Γ₂) m V := by
          intro P
          induction P with
          | nil => intro _ _ hlt _; exact absurd hlt (Nat.not_lt_zero _)
          | cons B P ih =>
            intro m V hlt hlk
            cases m with
            | zero =>
              rw [lookupZeroInv hlk]
              exact Lookup.here (P ++ A' :: Γ₂) B
            | succ m' =>
              have ⟨V', hV', hm'⟩ := lookupSuccInv hlk
              rw [hV']
              exact Lookup.there (P ++ A' :: Γ₂) V' B m' (ih m' V' (Nat.lt_of_succ_lt_succ hlt) hm')
        exact .var (hgen Γ₁ k U (natCmpLtSpec hcmp) hl)
      | eq =>
        have hkeq := natCmpEqSpec hcmp
        rw [hkeq] at hl ⊢
        rw [lookupEqPrefix Γ₁ Γ₂ A U hl]
        have hlkA' : Lookup (Γ₁ ++ A' :: Γ₂) Γ₁.length (shift (Γ₁.length + 1) 0 A') := by
          have hgen : ∀ (P : List XingTm),
              Lookup (P ++ A' :: Γ₂) P.length (shift (P.length + 1) 0 A') := by
            intro P
            induction P with
            | nil => exact Lookup.here Γ₂ A'
            | cons B P ih =>
              have hth := Lookup.there (P ++ A' :: Γ₂) (shift (P.length + 1) 0 A') B P.length ih
              rwa [shiftAdd (P.length + 1) 1 0 A'] at hth
          exact hgen Γ₁
        have hwkA : HasType sig w (Γ₁ ++ A' :: Γ₂) (shift (Γ₁.length + 1) 0 A) (.sort lA) := by
          have h := weakeningPrefix hsig (Γ₁ ++ [A']) Γ₂ hA
          have hlen : (Γ₁ ++ [A']).length = Γ₁.length + 1 := listLengthAppend Γ₁ [A']
          rw [hlen, listAppendAssoc] at h
          exact h
        exact .conv (.var hlkA') hwkA
          (convShiftMulti (sigWfToClosed hsig) (Γ₁.length + 1) (.symm hconv))
      | gt =>
        have hgen : ∀ (P : List XingTm) (m : Nat) (V : XingTm),
            P.length < m → Lookup (P ++ A :: Γ₂) m V → Lookup (P ++ A' :: Γ₂) m V := by
          intro P
          induction P with
          | nil =>
            intro m V hgt hlk
            cases m with
            | zero => exact absurd hgt (Nat.not_lt_zero _)
            | succ m' =>
              have ⟨V', hV', hm'⟩ := lookupSuccInv hlk
              rw [hV']
              exact Lookup.there Γ₂ V' A' m' hm'
          | cons B P ih =>
            intro m V hgt hlk
            cases m with
            | zero => exact absurd hgt (Nat.not_lt_zero _)
            | succ m' =>
              have ⟨V', hV', hm'⟩ := lookupSuccInv hlk
              rw [hV']
              exact Lookup.there (P ++ A' :: Γ₂) V' B m' (ih m' V' (Nat.lt_of_succ_lt_succ hgt) hm')
        exact .var (hgen Γ₁ k U (natCmpGtSpec hcmp) hl)
    exact hvarConv _ _ hk
  | const id ls hlen hwall => intro _ _ _ _ _ _ _ _; exact .const id ls hlen hwall
  | pi _ _ ihdom ihcod =>
    intro Γ₁ Γ₂ _ _ _ hΔ hA hconv; subst hΔ
    exact .pi (ihdom Γ₁ Γ₂ rfl hA hconv) (ihcod (_ :: Γ₁) Γ₂ rfl hA hconv)
  | lam _ _ _ ihdom ihbody ihB =>
    intro Γ₁ Γ₂ _ _ _ hΔ hA hconv; subst hΔ
    exact .lam (ihdom Γ₁ Γ₂ rfl hA hconv)
      (ihbody (_ :: Γ₁) Γ₂ rfl hA hconv)
      (ihB (_ :: Γ₁) Γ₂ rfl hA hconv)
  | app _ _ ihfn iharg =>
    intro Γ₁ Γ₂ _ _ _ hΔ hA hconv; subst hΔ
    exact .app (ihfn Γ₁ Γ₂ rfl hA hconv) (iharg Γ₁ Γ₂ rfl hA hconv)
  | letBind _ _ _ _ ihty ihval ihbody ihB =>
    intro Γ₁ Γ₂ _ _ _ hΔ hA hconv; subst hΔ
    exact .letBind (ihty Γ₁ Γ₂ rfl hA hconv)
      (ihval Γ₁ Γ₂ rfl hA hconv)
      (ihbody (_ :: Γ₁) Γ₂ rfl hA hconv)
      (ihB (_ :: Γ₁) Γ₂ rfl hA hconv)
  | fix hyun _ _ ihty ihbody =>
    intro Γ₁ Γ₂ _ _ _ hΔ hA hconv; subst hΔ
    exact .fix hyun (ihty Γ₁ Γ₂ rfl hA hconv) (ihbody (_ :: Γ₁) Γ₂ rfl hA hconv)
  | conv _ _ hc iht ihB =>
    intro Γ₁ Γ₂ _ _ _ hΔ hA hconv; subst hΔ
    exact .conv (iht Γ₁ Γ₂ rfl hA hconv) (ihB Γ₁ Γ₂ rfl hA hconv) hc

/-- **Context Conversion:** replacing a binder `A` with a convertible well-sorted `A'` preserves typing. -/
theorem ctxConv {sig : Sig} {w : WallMask} (hsig : SigWf sig)
    (Γ₁ Γ₂ : List XingTm) {A A' t T : XingTm} {lA : XingLevel}
    (ht : HasType sig w (Γ₁ ++ A :: Γ₂) t T)
    (hA : HasType sig w Γ₂ A (.sort lA))
    (hconv : Conv sig A A') :
    HasType sig w (Γ₁ ++ A' :: Γ₂) t T :=
  ctxConvAux hsig ht Γ₁ Γ₂ rfl hA hconv

theorem ctxConvTop {sig : Sig} {w : WallMask} (hsig : SigWf sig)
    {Γ : List XingTm} {A A' t T : XingTm} {lA : XingLevel}
    (ht : HasType sig w (A :: Γ) t T)
    (hA : HasType sig w Γ A (.sort lA))
    (hconv : Conv sig A A') :
    HasType sig w (A' :: Γ) t T :=
  ctxConv hsig [] Γ ht hA hconv

/-! ### Main Theorem: Dependent Subject Reduction (`xingSubjectReduction`) -/

/-- **Dependent `Xing` Subject Reduction (`Step`):** single-step β/ζ/δ reduction and all 11
    congruences strictly preserve dependent typing under every well-formed signature and context. -/
theorem xingSubjectReduction {sig : Sig} {w : WallMask} (hsig : SigWf sig)
    {Γ : List XingTm} {t t' T : XingTm}
    (hctx : CtxWf sig w Γ) (ht : HasType sig w Γ t T) (hs : Step sig t t') :
    HasType sig w Γ t' T := by
  have hc : SigClosed sig := sigWfToClosed hsig
  induction hs generalizing Γ T with
  | beta dom body arg =>
    have ⟨_, hTsort⟩ := hasTypeValidType hsig hctx ht
    have ⟨A', B', hlam, harg, hconvT⟩ := appInv ht
    have ⟨_, _, B, hdom, hbody, _, hconvPi⟩ := lamInv hlam
    have ⟨hconvA, hconvB⟩ := convPiInj hc hconvPi
    have hargDom : HasType sig w Γ arg dom := .conv harg hdom (.symm hconvA)
    have hres : HasType sig w Γ (substAt 0 arg body) (substAt 0 arg B) :=
      substPreservesTypingTop hsig hbody hargDom
    have hconvRes : Conv sig (substAt 0 arg B) T :=
      .trans (convSubstLeft hc 0 arg hconvB) hconvT
    exact .conv hres hTsort hconvRes
  | zeta ty val body =>
    have ⟨_, hTsort⟩ := hasTypeValidType hsig hctx ht
    have ⟨_, _, B, _, hval, hbody, _, hconvT⟩ := letInv ht
    have hres : HasType sig w Γ (substAt 0 val body) (substAt 0 val B) :=
      substPreservesTypingTop hsig hbody hval
    exact .conv hres hTsort hconvT
  | delta id ls d hd hlen =>
    have ⟨_, hTsort⟩ := hasTypeValidType hsig hctx ht
    have ⟨_, hwall, hconvT⟩ := constInv ht
    have hdef : HasType sig w [] d (sig.tyOf id) :=
      hasTypeWallMono hwall (hsig.defTyped id d hd)
    have hinst : HasType sig w [] (instUniv (levelAt ls) d) (instUniv (levelAt ls) (sig.tyOf id)) :=
      instUnivPreservesTyping (levelAt ls) hdef
    have hdCl0 : ClosedUpTo 0 (instUniv (levelAt ls) d) := hasTypeClosed hinst
    have htyCl0 : ClosedUpTo 0 (instUniv (levelAt ls) (sig.tyOf id)) := by
      have ⟨_, hts⟩ := hsig.tySorted id
      exact closedInstUniv (levelAt ls) (hasTypeClosed hts)
    have hwk := weakeningPrefix hsig Γ [] hinst
    rw [listAppendNil, shiftClosed hdCl0, shiftClosed htyCl0] at hwk
    exact .conv hwk hTsort hconvT
  | piDom hdom ih =>
    have ⟨_, hTsort⟩ := hasTypeValidType hsig hctx ht
    have ⟨l₁, l₂, hA, hB, hconvT⟩ := piInv ht
    have hA' : HasType sig w Γ _ (.sort l₁) := ih hctx hA
    have hB' : HasType sig w (_ :: Γ) _ (.sort l₂) := ctxConvTop hsig hB hA (.step hdom)
    exact .conv (.pi hA' hB') hTsort hconvT
  | piCod _ ih =>
    have ⟨_, hTsort⟩ := hasTypeValidType hsig hctx ht
    have ⟨l₁, l₂, hA, hB, hconvT⟩ := piInv ht
    have hB' : HasType sig w (_ :: Γ) _ (.sort l₂) := ih (.cons hctx hA) hB
    exact .conv (.pi hA hB') hTsort hconvT
  | lamDom hdom ih =>
    have ⟨_, hTsort⟩ := hasTypeValidType hsig hctx ht
    have ⟨l₁, l₂, B, hA, hb, hB, hconvT⟩ := lamInv ht
    have hA' : HasType sig w Γ _ (.sort l₁) := ih hctx hA
    have hb' : HasType sig w (_ :: Γ) _ B := ctxConvTop hsig hb hA (.step hdom)
    have hB' : HasType sig w (_ :: Γ) B (.sort l₂) := ctxConvTop hsig hB hA (.step hdom)
    have hconvPi : Conv sig (.pi _ B) (.pi _ B) :=
      convPi (.symm (.step hdom)) (.refl B)
    exact .conv (.lam hA' hb' hB') hTsort (.trans hconvPi hconvT)
  | lamBody _ ih =>
    have ⟨_, hTsort⟩ := hasTypeValidType hsig hctx ht
    have ⟨_, _, B, hA, hb, hB, hconvT⟩ := lamInv ht
    have hb' : HasType sig w (_ :: Γ) _ B := ih (.cons hctx hA) hb
    exact .conv (.lam hA hb' hB) hTsort hconvT
  | appFun _ ih =>
    have ⟨_, hTsort⟩ := hasTypeValidType hsig hctx ht
    have ⟨A, B, hf, ha, hconvT⟩ := appInv ht
    have hf' : HasType sig w Γ _ (.pi A B) := ih hctx hf
    exact .conv (.app hf' ha) hTsort hconvT
  | appArg harg ih =>
    have ⟨_, hTsort⟩ := hasTypeValidType hsig hctx ht
    have ⟨A, B, hf, ha, hconvT⟩ := appInv ht
    have ha' : HasType sig w Γ _ A := ih hctx ha
    have hconvSub : Conv sig (substAt 0 _ B) (substAt 0 _ B) :=
      convSubstRight hc 0 B (.symm (.step harg))
    exact .conv (.app hf ha') hTsort (.trans hconvSub hconvT)
  | letTy hty ih =>
    have ⟨_, hTsort⟩ := hasTypeValidType hsig hctx ht
    have ⟨l₁, l₂, B, hA, hv, hb, hB, hconvT⟩ := letInv ht
    have hA' : HasType sig w Γ _ (.sort l₁) := ih hctx hA
    have hv' : HasType sig w Γ _ _ := .conv hv hA' (.step hty)
    have hb' : HasType sig w (_ :: Γ) _ B := ctxConvTop hsig hb hA (.step hty)
    have hB' : HasType sig w (_ :: Γ) B (.sort l₂) := ctxConvTop hsig hB hA (.step hty)
    exact .conv (.letBind hA' hv' hb' hB') hTsort hconvT
  | letVal hval ih =>
    have ⟨_, hTsort⟩ := hasTypeValidType hsig hctx ht
    have ⟨_, _, B, hA, hv, hb, hB, hconvT⟩ := letInv ht
    have hv' : HasType sig w Γ _ _ := ih hctx hv
    have hconvSub : Conv sig (substAt 0 _ B) (substAt 0 _ B) :=
      convSubstRight hc 0 B (.symm (.step hval))
    exact .conv (.letBind hA hv' hb hB) hTsort (.trans hconvSub hconvT)
  | letBody _ ih =>
    have ⟨_, hTsort⟩ := hasTypeValidType hsig hctx ht
    have ⟨_, _, B, hA, hv, hb, hB, hconvT⟩ := letInv ht
    have hb' : HasType sig w (_ :: Γ) _ B := ih (.cons hctx hA) hb
    exact .conv (.letBind hA hv hb' hB) hTsort hconvT
  | fixTy hty ih =>
    have ⟨_, hTsort⟩ := hasTypeValidType hsig hctx ht
    have ⟨l, hyun, hA, hb, hconvT⟩ := fixInv ht
    have hA' : HasType sig w Γ _ (.sort l) := ih hctx hA
    have hb1 : HasType sig w (_ :: Γ) _ (shift 1 0 _) := ctxConvTop hsig hb hA (.step hty)
    have hb' : HasType sig w (_ :: Γ) _ (shift 1 0 _) :=
      .conv hb1 (weakening hsig Γ _ hA') (convShift hc 1 0 (.step hty))
    exact .conv (.fix hyun hA' hb') hTsort (.trans (.symm (.step hty)) hconvT)
  | fixBody _ ih =>
    have ⟨_, hTsort⟩ := hasTypeValidType hsig hctx ht
    have ⟨_, hyun, hA, hb, hconvT⟩ := fixInv ht
    have hb' : HasType sig w (_ :: Γ) _ (shift 1 0 _) := ih (.cons hctx hA) hb
    exact .conv (.fix hyun hA hb') hTsort hconvT

/-- **Fix Unfolding Preserves Typing:** unfolding `fix (self : A). b` to `b[0 := fix (self : A). b]`
    strictly preserves typing without requiring `fix` inside conversion. -/
theorem fixUnfoldPreservesTyping {sig : Sig} {w : WallMask} (hsig : SigWf sig)
    {Γ : List XingTm} {A b T : XingTm}
    (hctx : CtxWf sig w Γ) (ht : HasType sig w Γ (.fix A b) T) :
    HasType sig w Γ (substAt 0 (.fix A b) b) T := by
  have ⟨_, hTsort⟩ := hasTypeValidType hsig hctx ht
  have ⟨_, hyun, hA, hb, hconvT⟩ := fixInv ht
  have hfix : HasType sig w Γ (.fix A b) A := .fix hyun hA hb
  have hres := substPreservesTypingTop hsig hb hfix
  rw [substShiftCancelOne 0 (.fix A b) A] at hres
  exact .conv hres hTsort hconvT

/-- **Operational Subject Reduction (`ExecStep`):** β/ζ/δ and `fix` unfolding preserve typing. -/
theorem xingExecSubjectReduction {sig : Sig} {w : WallMask} (hsig : SigWf sig)
    {Γ : List XingTm} {t t' T : XingTm}
    (hctx : CtxWf sig w Γ) (ht : HasType sig w Γ t T) (hs : ExecStep sig t t') :
    HasType sig w Γ t' T := by
  induction hs generalizing Γ T with
  | conv hstep => exact xingSubjectReduction hsig hctx ht hstep
  | fixUnfold _ _ => exact fixUnfoldPreservesTyping hsig hctx ht
  | appFun _ ih =>
    have ⟨_, hTsort⟩ := hasTypeValidType hsig hctx ht
    have ⟨A, B, hf, ha, hconvT⟩ := appInv ht
    exact .conv (.app (ih hctx hf) ha) hTsort hconvT
  | lamBody _ ih =>
    have ⟨_, hTsort⟩ := hasTypeValidType hsig hctx ht
    have ⟨_, _, B, hA, hb, hB, hconvT⟩ := lamInv ht
    exact .conv (.lam hA (ih (.cons hctx hA) hb) hB) hTsort hconvT
  | letBody _ ih =>
    have ⟨_, hTsort⟩ := hasTypeValidType hsig hctx ht
    have ⟨_, _, B, hA, hv, hb, hB, hconvT⟩ := letInv ht
    exact .conv (.letBind hA hv (ih (.cons hctx hA) hb) hB) hTsort hconvT
  | fixBody _ ih =>
    have ⟨_, hTsort⟩ := hasTypeValidType hsig hctx ht
    have ⟨_, hyun, hA, hb, hconvT⟩ := fixInv ht
    exact .conv (.fix hyun hA (ih (.cons hctx hA) hb)) hTsort hconvT

/-! ## 8. Non-Vacuous Witnesses -/

/-- Concrete well-formed signature containing a universe-polymorphic identity function
    `id_u : Π (A : Sort p0). A → A` at constant `0` with wall `WallMask.li`. -/
def exampleSig : Sig where
  arity := fun
    | 0 => 1
    | _ => 0
  tyOf := fun
    | 0 => .pi (.sort (.param 0)) (.pi (.var 0) (.var 1))
    | _ => .sort .zero
  defOf := fun
    | 0 => some (.lam (.sort (.param 0)) (.lam (.var 0) (.var 0)))
    | _ => none
  wallOf := fun _ => WallMask.li

private theorem someInj {α : Type} {a b : α} (h : some a = some b) : a = b :=
  congrArg (fun o => match o with | some x => x | none => a) h

theorem exampleSigWf : SigWf exampleSig where
  tySorted := fun
    | 0 =>
      ⟨.imax (.succ (.param 0)) (.imax (.param 0) (.param 0)),
        HasType.pi (HasType.sort (.param 0))
          (HasType.pi
            (HasType.var (Lookup.here [] (.sort (.param 0))))
            (HasType.var (Lookup.there [.sort (.param 0)] (.sort (.param 0)) (.var 0) 0
              (Lookup.here [] (.sort (.param 0))))))⟩
    | _ + 1 => ⟨.succ .zero, HasType.sort .zero⟩
  defTyped := fun
    | 0, d, hd => by
      have hdEq : d = .lam (.sort (.param 0)) (.lam (.var 0) (.var 0)) := (someInj hd).symm
      rw [hdEq]
      have hA0 : HasType exampleSig WallMask.li [] (.sort (.param 0)) (.sort (.succ (.param 0))) :=
        HasType.sort (.param 0)
      have hv0 : HasType exampleSig WallMask.li [.sort (.param 0)] (.var 0) (.sort (.param 0)) :=
        HasType.var (Lookup.here [] (.sort (.param 0)))
      have hv1 : HasType exampleSig WallMask.li [.var 0, .sort (.param 0)] (.var 1) (.sort (.param 0)) :=
        HasType.var (Lookup.there [.sort (.param 0)] (.sort (.param 0)) (.var 0) 0
          (Lookup.here [] (.sort (.param 0))))
      have hx0 : HasType exampleSig WallMask.li [.var 0, .sort (.param 0)] (.var 0) (.var 1) :=
        HasType.var (Lookup.here [.sort (.param 0)] (.var 0))
      exact HasType.lam hA0 (HasType.lam hv0 hx0 hv1) (HasType.pi hv0 hv1)
    | _ + 1, _, hd => nomatch hd
  defWall := fun
    | 0, d, hd => by
      have hdEq : d = .lam (.sort (.param 0)) (.lam (.var 0) (.var 0)) := (someInj hd).symm
      rw [hdEq]
      exact wallLeLi _
    | _ + 1, _, hd => nomatch hd

/-- **Non-vacuous `Fix` refusal:** under `WallMask.li` (where `yun = false`), NO `Fix` term can be
    typed at any type in any context. -/
theorem fixInLiWallRefused (sig : Sig) (Γ : List XingTm) (A b T : XingTm) :
    ¬ HasType sig WallMask.li Γ (.fix A b) T := by
  intro h
  have ⟨_, hyun, _, _, _⟩ := fixInv h
  exact Bool.noConfusion hyun

/-- **Positive counterpart:** under `WallMask.yunBit`, `fix (self : Sort 0). self : Sort 0` is
    well-typed in the empty context, proving `fixInLiWallRefused` is a sharp boundary. -/
theorem fixInYunWallAccepted (sig : Sig) :
    HasType sig WallMask.yunBit [] (.fix (.sort .zero) (.var 0)) (.sort .zero) :=
  .fix rfl (.sort .zero) (.var (.here [] (.sort .zero)))

/-- **Non-vacuous `Fix` non-conversion witness:** `fix (self : Sort 0). self` is NOT convertible
    to `Sort 0`, even though `fix` unfolding is well-typed. -/
theorem fixNotConvSort (sig : Sig) (hc : SigClosed sig) :
    ¬ Conv sig (.fix (.sort .zero) (.var 0)) (.sort .zero) := by
  intro h
  have ⟨u₁, u₂, h1, h2, heq⟩ := convChurchRosser hc h
  have hfixInv : ∀ {x y : XingTm}, Steps sig x y → x = .fix (.sort .zero) (.var 0) →
      y = .fix (.sort .zero) (.var 0) := by
    intro x y hxy
    induction hxy with
    | refl _ => intro hx; exact hx
    | step hs _ ih =>
      intro hx; subst hx
      cases hs with
      | fixTy hty => cases hty
      | fixBody hb => cases hb
  rw [hfixInv h1 rfl, stepsSortInv h2] at heq
  cases heq

end Dao.Core.WenSemantics.XingDependentMeta
