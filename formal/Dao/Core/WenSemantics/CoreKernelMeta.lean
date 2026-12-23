set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Zero-Axiom Level-0 Bound Core Calculus Metatheory (`Dao.Core.WenSemantics.CoreKernelMeta`)

Strict Rank-0 `Init`-only (`#[]`, zero `sorry`, zero `propext`, zero `Classical.choice`,
zero `Quot.sound`, zero `.injEq` exemptions) formalization of the minimal Level-0 core calculus
matching `docs/design/wen-unification/WEN-CORE-SPEC-V1.zh.md`:

1. **Core Syntax (`L0Ty`, `L0Tm`):**
   Simple types (`base`, `arr`) and de Bruijn indexed terms (`var`, `lam`, `app`, `letBind`,
   `const`) matching the Level-0 binder and `Let` core of `Xing`.
2. **Epistemic 4-Bit Monotonic Wall Lattice (`WallMask`, `wallJoin`, `wallLe`, `wallOf`):**
   Exact 4-bit encoding matching `daoli-wen-ti/src/wall.rs` (`LI = 0`, `YAN = 1`, `YUAN = 2`,
   `WEN = 4`, `YUN = 8`). Proves `wallJoin` is idempotent, commutative, associative, with `li`
   as unit, and never clears any non-`LI` bit.
3. **Exact de Bruijn Operations (`shift`, `substAt`):**
   Proves `shiftZero`, `shiftAdd`, `shiftShift` (commutation), `wallOf_shift`, and
   `wallOf_substAt_le`.
4. **Operational Semantics & Typing (`Step`, `Steps`, `Lookup`, `HasType`):**
   Full single-step β/ζ reduction plus all congruence rules. Proves:
   - `weakening_insert` / `weakening`
   - `substPreservesTyping` / `substPreservesTypingTop`
   - **`subject_reduction`** (and `subject_reduction_multi`)
   - **`wallTaintMonotonic`** (and `wallTaintMonotonicMulti`, `wallLiPreserved`)
5. **Negative Witness (`naiveSubstBreaksTyping`):**
   Explicit counterexample showing naive non-shifting substitution under a binder breaks typing,
   whereas capture-avoiding `substAt` preserves the type of the exact same β-redex.

**Scope note:** This formalizes the simply-typed Level-0 λ/let core with constants and 4-bit wall
taint. Subject reduction for the dependent calculus with `Pi`, `Ind`, `Rec` and universe levels is
`uXingSubjectReduction` in `XingUnifiedMeta`, for a well-formed signature, environment and context.
That model is narrower than Rust `Xing`: its inductives have no parameters or indices, and its
conversion has no η.
-/

namespace Dao.Core.WenSemantics.CoreKernelMeta

/-! ## 1. Core Syntax (`L0Ty`, `L0Tm`) -/

/-- Level-0 simple types: atomic base types and function arrows. -/
inductive L0Ty where
  | base (id : Nat)
  | arr (dom : L0Ty) (cod : L0Ty)

/-- Level-0 de Bruijn core terms matching the binder/let/const subset of `Xing`. -/
inductive L0Tm where
  | var (idx : Nat)
  | lam (dom : L0Ty) (body : L0Tm)
  | app (fn : L0Tm) (arg : L0Tm)
  | letBind (ty : L0Ty) (val : L0Tm) (body : L0Tm)
  | const (id : Nat) (ty : L0Ty)

/-- Explicit boolean predicate distinguishing `L0Ty.base 0` (avoids `.injEq`). -/
def L0Ty.isBase0 : L0Ty → Bool
  | .base 0 => true
  | _ => false

/-- Explicit domain projection for `L0Ty`. -/
def L0Ty.domOf : L0Ty → L0Ty → L0Ty
  | .arr d _, _ => d
  | .base _, dflt => dflt

/-- Explicit codomain projection for `L0Ty`. -/
def L0Ty.codOf : L0Ty → L0Ty → L0Ty
  | .arr _ c, _ => c
  | .base _, dflt => dflt

theorem arrDomInj {A₁ A₂ B₁ B₂ : L0Ty} (h : L0Ty.arr A₁ B₁ = L0Ty.arr A₂ B₂) : A₁ = A₂ :=
  congrArg (fun t => L0Ty.domOf t A₁) h

theorem arrCodInj {A₁ A₂ B₁ B₂ : L0Ty} (h : L0Ty.arr A₁ B₁ = L0Ty.arr A₂ B₂) : B₁ = B₂ :=
  congrArg (fun t => L0Ty.codOf t B₁) h

theorem base0NeBase1 : L0Ty.base 0 ≠ L0Ty.base 1 :=
  fun h =>
    have hb : true = false := congrArg L0Ty.isBase0 h
    Bool.noConfusion hb

/-! ## 2. Four-Bit Monotonic Epistemic Wall Lattice -/

/-- Four-bit orthogonal epistemic taint mask (`LI` is all `false`, i.e., `0`). -/
structure WallMask where
  yan  : Bool
  yuan : Bool
  wen  : Bool
  yun  : Bool

/-- Pure reason (`Wall::LI = 0`). -/
def WallMask.li : WallMask := ⟨false, false, false, false⟩

/-- Empirical input bit (`Wall::YAN = 1 << 0`). -/
def WallMask.yanBit : WallMask := ⟨true, false, false, false⟩

/-- Normative/value stance bit (`Wall::YUAN = 1 << 1`). -/
def WallMask.yuanBit : WallMask := ⟨false, true, false, false⟩

/-- Hearsay/asserted bit (`Wall::WEN = 1 << 2`). -/
def WallMask.wenBit : WallMask := ⟨false, false, true, false⟩

/-- Execution/recursion bit (`Wall::YUN = 1 << 3`). -/
def WallMask.yunBit : WallMask := ⟨false, false, false, true⟩

/-- Exact 4-bit natural encoding matching `daoli-wen-ti/src/wall.rs`. -/
def wallMaskToBits (w : WallMask) : Nat :=
  (match w.yan  with | true => 1 | false => 0) +
  (match w.yuan with | true => 2 | false => 0) +
  (match w.wen  with | true => 4 | false => 0) +
  (match w.yun  with | true => 8 | false => 0)

theorem wallMaskToBits_li : wallMaskToBits WallMask.li = 0 := rfl
theorem wallMaskToBits_yan : wallMaskToBits WallMask.yanBit = 1 := rfl
theorem wallMaskToBits_yuan : wallMaskToBits WallMask.yuanBit = 2 := rfl
theorem wallMaskToBits_wen : wallMaskToBits WallMask.wenBit = 4 := rfl
theorem wallMaskToBits_yun : wallMaskToBits WallMask.yunBit = 8 := rfl

/-- Monotonic join (bitwise OR) on the 4-bit epistemic wall lattice. -/
def wallJoin (a b : WallMask) : WallMask :=
  ⟨Bool.or a.yan b.yan, Bool.or a.yuan b.yuan, Bool.or a.wen b.wen, Bool.or a.yun b.yun⟩

/-- Componentwise implication order on `Bool` (`false ≤ false`, `false ≤ true`, `true ≤ true`). -/
def boolLe (a b : Bool) : Prop := a = true → b = true

/-- Partial order on `WallMask` (`a ≤ b` iff every taint bit set in `a` is set in `b`). -/
def wallLe (a b : WallMask) : Prop :=
  boolLe a.yan b.yan ∧ boolLe a.yuan b.yuan ∧ boolLe a.wen b.wen ∧ boolLe a.yun b.yun

private theorem wallMask_ext {a b : WallMask}
    (h1 : a.yan = b.yan) (h2 : a.yuan = b.yuan) (h3 : a.wen = b.wen) (h4 : a.yun = b.yun) :
    a = b := by
  cases a; cases b
  cases h1; cases h2; cases h3; cases h4
  rfl

private theorem boolOr_idem (x : Bool) : Bool.or x x = x := by cases x <;> rfl
private theorem boolOr_comm (x y : Bool) : Bool.or x y = Bool.or y x := by cases x <;> cases y <;> rfl
private theorem boolOr_assoc (x y z : Bool) :
    Bool.or (Bool.or x y) z = Bool.or x (Bool.or y z) := by
  cases x <;> cases y <;> cases z <;> rfl
private theorem boolOr_false_left (x : Bool) : Bool.or false x = x := by cases x <;> rfl
private theorem boolOr_false_right (x : Bool) : Bool.or x false = x := by cases x <;> rfl

private theorem boolLe_refl (x : Bool) : boolLe x x := fun h => h
private theorem boolLe_trans {x y z : Bool} (h1 : boolLe x y) (h2 : boolLe y z) : boolLe x z :=
  fun hx => h2 (h1 hx)
private theorem boolLe_antisymm {x y : Bool} (h1 : boolLe x y) (h2 : boolLe y x) : x = y := by
  cases x <;> cases y
  · rfl
  · exact h2 rfl
  · exact (h1 rfl).symm
  · rfl
private theorem boolLe_or_left (x y : Bool) : boolLe x (Bool.or x y) := by
  cases x <;> cases y <;> intro h <;> first | rfl | exact Bool.noConfusion h
private theorem boolLe_or_right (x y : Bool) : boolLe y (Bool.or x y) := by
  cases x <;> cases y <;> intro h <;> first | rfl | exact Bool.noConfusion h
private theorem boolOr_mono {x₁ x₂ y₁ y₂ : Bool} (hx : boolLe x₁ x₂) (hy : boolLe y₁ y₂) :
    boolLe (Bool.or x₁ y₁) (Bool.or x₂ y₂) := by
  cases x₁ <;> cases y₁
  · intro h; exact Bool.noConfusion h
  · intro _; rw [hy rfl]; cases x₂ <;> rfl
  · intro _; rw [hx rfl]; rfl
  · intro _; rw [hx rfl]; rfl
private theorem boolLe_iff_or_eq (x y : Bool) : boolLe x y ↔ Bool.or x y = y := by
  constructor
  · intro h; cases x <;> cases y
    · rfl
    · rfl
    · exact (h rfl).symm
    · rfl
  · intro h hx; rw [hx] at h; rw [← h]; rfl

theorem wallJoin_idem (a : WallMask) : wallJoin a a = a :=
  wallMask_ext (boolOr_idem a.yan) (boolOr_idem a.yuan) (boolOr_idem a.wen) (boolOr_idem a.yun)

theorem wallJoin_comm (a b : WallMask) : wallJoin a b = wallJoin b a :=
  wallMask_ext (boolOr_comm a.yan b.yan) (boolOr_comm a.yuan b.yuan)
    (boolOr_comm a.wen b.wen) (boolOr_comm a.yun b.yun)

theorem wallJoin_assoc (a b c : WallMask) :
    wallJoin (wallJoin a b) c = wallJoin a (wallJoin b c) :=
  wallMask_ext (boolOr_assoc a.yan b.yan c.yan) (boolOr_assoc a.yuan b.yuan c.yuan)
    (boolOr_assoc a.wen b.wen c.wen) (boolOr_assoc a.yun b.yun c.yun)

theorem wallJoin_li_left (a : WallMask) : wallJoin WallMask.li a = a :=
  wallMask_ext (boolOr_false_left a.yan) (boolOr_false_left a.yuan)
    (boolOr_false_left a.wen) (boolOr_false_left a.yun)

theorem wallJoin_li_right (a : WallMask) : wallJoin a WallMask.li = a :=
  wallMask_ext (boolOr_false_right a.yan) (boolOr_false_right a.yuan)
    (boolOr_false_right a.wen) (boolOr_false_right a.yun)

theorem wallLe_refl (a : WallMask) : wallLe a a :=
  ⟨boolLe_refl a.yan, boolLe_refl a.yuan, boolLe_refl a.wen, boolLe_refl a.yun⟩

theorem wallLe_trans {a b c : WallMask} (h1 : wallLe a b) (h2 : wallLe b c) : wallLe a c :=
  ⟨boolLe_trans h1.1 h2.1, boolLe_trans h1.2.1 h2.2.1,
   boolLe_trans h1.2.2.1 h2.2.2.1, boolLe_trans h1.2.2.2 h2.2.2.2⟩

theorem wallLe_antisymm {a b : WallMask} (h1 : wallLe a b) (h2 : wallLe b a) : a = b :=
  wallMask_ext (boolLe_antisymm h1.1 h2.1) (boolLe_antisymm h1.2.1 h2.2.1)
    (boolLe_antisymm h1.2.2.1 h2.2.2.1) (boolLe_antisymm h1.2.2.2 h2.2.2.2)

theorem wallLe_li (a : WallMask) : wallLe WallMask.li a :=
  ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h,
   fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

theorem wallLe_join_left (a b : WallMask) : wallLe a (wallJoin a b) :=
  ⟨boolLe_or_left a.yan b.yan, boolLe_or_left a.yuan b.yuan,
   boolLe_or_left a.wen b.wen, boolLe_or_left a.yun b.yun⟩

theorem wallLe_join_right (a b : WallMask) : wallLe b (wallJoin a b) :=
  ⟨boolLe_or_right a.yan b.yan, boolLe_or_right a.yuan b.yuan,
   boolLe_or_right a.wen b.wen, boolLe_or_right a.yun b.yun⟩

theorem wallJoin_lub {a b c : WallMask} (ha : wallLe a c) (hb : wallLe b c) :
    wallLe (wallJoin a b) c :=
  ⟨fun h => match ha_y : a.yan, hb_y : b.yan with
      | true, _ => ha.1 ha_y
      | false, true => hb.1 hb_y
      | false, false =>
        have hf : false = true := by
          change Bool.or a.yan b.yan = true at h
          rw [ha_y, hb_y] at h; exact h
        Bool.noConfusion hf,
   fun h => match ha_y : a.yuan, hb_y : b.yuan with
      | true, _ => ha.2.1 ha_y
      | false, true => hb.2.1 hb_y
      | false, false =>
        have hf : false = true := by
          change Bool.or a.yuan b.yuan = true at h
          rw [ha_y, hb_y] at h; exact h
        Bool.noConfusion hf,
   fun h => match ha_y : a.wen, hb_y : b.wen with
      | true, _ => ha.2.2.1 ha_y
      | false, true => hb.2.2.1 hb_y
      | false, false =>
        have hf : false = true := by
          change Bool.or a.wen b.wen = true at h
          rw [ha_y, hb_y] at h; exact h
        Bool.noConfusion hf,
   fun h => match ha_y : a.yun, hb_y : b.yun with
      | true, _ => ha.2.2.2 ha_y
      | false, true => hb.2.2.2 hb_y
      | false, false =>
        have hf : false = true := by
          change Bool.or a.yun b.yun = true at h
          rw [ha_y, hb_y] at h; exact h
        Bool.noConfusion hf⟩

theorem wallJoin_mono {a₁ a₂ b₁ b₂ : WallMask} (ha : wallLe a₁ a₂) (hb : wallLe b₁ b₂) :
    wallLe (wallJoin a₁ b₁) (wallJoin a₂ b₂) :=
  ⟨boolOr_mono ha.1 hb.1, boolOr_mono ha.2.1 hb.2.1,
   boolOr_mono ha.2.2.1 hb.2.2.1, boolOr_mono ha.2.2.2 hb.2.2.2⟩

theorem wallLe_iff_join_eq (a b : WallMask) : wallLe a b ↔ wallJoin a b = b :=
  ⟨fun h => wallMask_ext ((boolLe_iff_or_eq _ _).mp h.1) ((boolLe_iff_or_eq _ _).mp h.2.1)
      ((boolLe_iff_or_eq _ _).mp h.2.2.1) ((boolLe_iff_or_eq _ _).mp h.2.2.2),
   fun h => ⟨(boolLe_iff_or_eq _ _).mpr (congrArg WallMask.yan h),
      (boolLe_iff_or_eq _ _).mpr (congrArg WallMask.yuan h),
      (boolLe_iff_or_eq _ _).mpr (congrArg WallMask.wen h),
      (boolLe_iff_or_eq _ _).mpr (congrArg WallMask.yun h)⟩⟩

/-- Joining never clears any non-`LI` bit (`YAN`, `YUAN`, `WEN`, `YUN`). -/
theorem wallJoin_never_clears_bits (a b : WallMask) :
    (a.yan = true → (wallJoin a b).yan = true) ∧
    (a.yuan = true → (wallJoin a b).yuan = true) ∧
    (a.wen = true → (wallJoin a b).wen = true) ∧
    (a.yun = true → (wallJoin a b).yun = true) ∧
    (b.yan = true → (wallJoin a b).yan = true) ∧
    (b.yuan = true → (wallJoin a b).yuan = true) ∧
    (b.wen = true → (wallJoin a b).wen = true) ∧
    (b.yun = true → (wallJoin a b).yun = true) :=
  ⟨(wallLe_join_left a b).1, (wallLe_join_left a b).2.1,
   (wallLe_join_left a b).2.2.1, (wallLe_join_left a b).2.2.2,
   (wallLe_join_right a b).1, (wallLe_join_right a b).2.1,
   (wallLe_join_right a b).2.2.1, (wallLe_join_right a b).2.2.2⟩

/-- Compute the monotonic epistemic wall taint of a Level-0 term given constant walls `cw`. -/
def wallOf (cw : Nat → WallMask) : L0Tm → WallMask
  | .var _ => WallMask.li
  | .const id _ => cw id
  | .lam _ body => wallOf cw body
  | .app fn arg => wallJoin (wallOf cw fn) (wallOf cw arg)
  | .letBind _ val body => wallJoin (wallOf cw val) (wallOf cw body)

/-! ## 3. Exact de Bruijn Helpers, `shift`, and `substAt` -/

/-- Structural boolean `≤` on `Nat` (computes cleanly with zero axioms). -/
def natBle : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | m + 1, n + 1 => natBle m n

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

private theorem natBle_true_le : ∀ {m n : Nat}, natBle m n = true → m ≤ n
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => Nat.succ_le_succ (natBle_true_le h)

private theorem natBle_of_le : ∀ {m n : Nat}, m ≤ n → natBle m n = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | m + 1, n + 1, h => by
    change natBle m n = true
    exact natBle_of_le (Nat.le_of_succ_le_succ h)

private theorem natBle_false_lt : ∀ {m n : Nat}, natBle m n = false → n < m
  | 0, _, h => Bool.noConfusion h
  | _ + 1, 0, _ => Nat.succ_pos _
  | _ + 1, _ + 1, h => Nat.succ_lt_succ (natBle_false_lt h)

private theorem natBle_of_lt : ∀ {m n : Nat}, n < m → natBle m n = false
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | m + 1, n + 1, h => by
    change natBle m n = false
    exact natBle_of_lt (Nat.lt_of_succ_lt_succ h)

private theorem natCmp_lt_spec : ∀ {k j : Nat}, natCmp k j = .lt → k < j
  | 0, 0, h => NatCmp.noConfusion h
  | 0, _ + 1, _ => Nat.succ_pos _
  | _ + 1, 0, h => NatCmp.noConfusion h
  | _ + 1, _ + 1, h => Nat.succ_lt_succ (natCmp_lt_spec h)

private theorem natCmp_eq_spec : ∀ {k j : Nat}, natCmp k j = .eq → k = j
  | 0, 0, _ => rfl
  | 0, _ + 1, h => NatCmp.noConfusion h
  | _ + 1, 0, h => NatCmp.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (natCmp_eq_spec h)

private theorem natCmp_gt_spec : ∀ {k j : Nat}, natCmp k j = .gt → j < k
  | 0, 0, h => NatCmp.noConfusion h
  | 0, _ + 1, h => NatCmp.noConfusion h
  | _ + 1, 0, _ => Nat.succ_pos _
  | _ + 1, _ + 1, h => Nat.succ_lt_succ (natCmp_gt_spec h)

/-- Congruence helper for two-argument constructors. -/
private theorem congr2 {α β γ : Type} (f : α → β → γ)
    {a₁ a₂ : α} {b₁ b₂ : β} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    f a₁ b₁ = f a₂ b₂ :=
  match ha, hb with
  | rfl, rfl => rfl

/-- Exact de Bruijn index shift: adds `d` to every free variable index `≥ c`. -/
def shift (d c : Nat) : L0Tm → L0Tm
  | .var k =>
    match natBle c k with
    | true => .var (k + d)
    | false => .var k
  | .const id ty => .const id ty
  | .lam dom body => .lam dom (shift d (c + 1) body)
  | .app fn arg => .app (shift d c fn) (shift d c arg)
  | .letBind ty val body => .letBind ty (shift d c val) (shift d (c + 1) body)

/-- Capture-avoiding single-variable substitution `t[j := s]` eliminating binder `j`.
    Variables `< j` are unchanged, variable `j` is replaced by `s`, and variables `> j`
    are decremented by `1`. Going under a binder increments `j` and shifts `s` by `1` at `0`. -/
def substAt (j : Nat) (s : L0Tm) : L0Tm → L0Tm
  | .var k =>
    match natCmp k j with
    | .lt => .var k
    | .eq => s
    | .gt => .var (k - 1)
  | .const id ty => .const id ty
  | .lam dom body => .lam dom (substAt (j + 1) (shift 1 0 s) body)
  | .app fn arg => .app (substAt j s fn) (substAt j s arg)
  | .letBind ty val body => .letBind ty (substAt j s val) (substAt (j + 1) (shift 1 0 s) body)

/-- Shifting by `0` leaves every term unchanged. -/
theorem shiftZero : ∀ (c : Nat) (t : L0Tm), shift 0 c t = t
  | c, .var k => by
    show (match natBle c k with | true => L0Tm.var (k + 0) | false => L0Tm.var k) = L0Tm.var k
    cases natBle c k <;> rfl
  | _, .const _ _ => rfl
  | c, .lam dom body => congrArg (L0Tm.lam dom) (shiftZero (c + 1) body)
  | c, .app fn arg => congr2 L0Tm.app (shiftZero c fn) (shiftZero c arg)
  | c, .letBind ty val body =>
    congr2 (L0Tm.letBind ty) (shiftZero c val) (shiftZero (c + 1) body)

/-- Consecutive shifts at the same cutoff compose additively. -/
theorem shiftAdd : ∀ (d₁ d₂ c : Nat) (t : L0Tm),
    shift d₂ c (shift d₁ c t) = shift (d₁ + d₂) c t
  | d₁, d₂, c, .var k => by
    cases h : natBle c k
    · change shift d₂ c (match natBle c k with
          | true => L0Tm.var (k + d₁) | false => L0Tm.var k) =
        (match natBle c k with
          | true => L0Tm.var (k + (d₁ + d₂)) | false => L0Tm.var k)
      rw [h]
      change (match natBle c k with
        | true => L0Tm.var (k + d₂) | false => L0Tm.var k) = L0Tm.var k
      rw [h]
    · have hle : c ≤ k := natBle_true_le h
      have hle' : c ≤ k + d₁ := Nat.le_trans hle (Nat.le_add_right k d₁)
      have hble' : natBle c (k + d₁) = true := natBle_of_le hle'
      change shift d₂ c (match natBle c k with
          | true => L0Tm.var (k + d₁) | false => L0Tm.var k) =
        (match natBle c k with
          | true => L0Tm.var (k + (d₁ + d₂)) | false => L0Tm.var k)
      rw [h]
      change (match natBle c (k + d₁) with
        | true => L0Tm.var (k + d₁ + d₂)
        | false => L0Tm.var (k + d₁)) = L0Tm.var (k + (d₁ + d₂))
      rw [hble']
      exact congrArg L0Tm.var (Nat.add_assoc k d₁ d₂)
  | _, _, _, .const _ _ => rfl
  | d₁, d₂, c, .lam dom body => congrArg (L0Tm.lam dom) (shiftAdd d₁ d₂ (c + 1) body)
  | d₁, d₂, c, .app fn arg => congr2 L0Tm.app (shiftAdd d₁ d₂ c fn) (shiftAdd d₁ d₂ c arg)
  | d₁, d₂, c, .letBind ty val body =>
    congr2 (L0Tm.letBind ty) (shiftAdd d₁ d₂ c val) (shiftAdd d₁ d₂ (c + 1) body)

/-- Commutation of de Bruijn shifts when `c₁ ≤ c₂`. -/
theorem shiftShift : ∀ (d₁ d₂ c₁ c₂ : Nat), c₁ ≤ c₂ → ∀ (t : L0Tm),
    shift d₂ (c₂ + d₁) (shift d₁ c₁ t) = shift d₁ c₁ (shift d₂ c₂ t)
  | d₁, d₂, c₁, c₂, hle, .var k => by
    cases h1 : natBle c₁ k
    · have hk_lt_c1 : k < c₁ := natBle_false_lt h1
      have hk_lt_c2 : k < c₂ := Nat.lt_of_lt_of_le hk_lt_c1 hle
      have hk_lt_c2d1 : k < c₂ + d₁ := Nat.lt_of_lt_of_le hk_lt_c2 (Nat.le_add_right c₂ d₁)
      have h2 : natBle c₂ k = false := natBle_of_lt hk_lt_c2
      have h3 : natBle (c₂ + d₁) k = false := natBle_of_lt hk_lt_c2d1
      show shift d₂ (c₂ + d₁) (match natBle c₁ k with
          | true => L0Tm.var (k + d₁) | false => L0Tm.var k) =
        shift d₁ c₁ (match natBle c₂ k with
          | true => L0Tm.var (k + d₂) | false => L0Tm.var k)
      rw [h1, h2]
      show (match natBle (c₂ + d₁) k with
          | true => L0Tm.var (k + d₂) | false => L0Tm.var k) =
        (match natBle c₁ k with
          | true => L0Tm.var (k + d₁) | false => L0Tm.var k)
      rw [h3, h1]
    · cases h2 : natBle c₂ k
      · have hk_lt_c2 : k < c₂ := natBle_false_lt h2
        have hkd1_lt : k + d₁ < c₂ + d₁ := Nat.add_lt_add_right hk_lt_c2 d₁
        have h3 : natBle (c₂ + d₁) (k + d₁) = false := natBle_of_lt hkd1_lt
        show shift d₂ (c₂ + d₁) (match natBle c₁ k with
            | true => L0Tm.var (k + d₁) | false => L0Tm.var k) =
          shift d₁ c₁ (match natBle c₂ k with
            | true => L0Tm.var (k + d₂) | false => L0Tm.var k)
        rw [h1, h2]
        show (match natBle (c₂ + d₁) (k + d₁) with
            | true => L0Tm.var (k + d₁ + d₂) | false => L0Tm.var (k + d₁)) =
          (match natBle c₁ k with
            | true => L0Tm.var (k + d₁) | false => L0Tm.var k)
        rw [h3, h1]
      · have hc2_le_k : c₂ ≤ k := natBle_true_le h2
        have hc2d1_le : c₂ + d₁ ≤ k + d₁ := Nat.add_le_add_right hc2_le_k d₁
        have h3 : natBle (c₂ + d₁) (k + d₁) = true := natBle_of_le hc2d1_le
        have hc1_le_kd2 : c₁ ≤ k + d₂ :=
          Nat.le_trans hle (Nat.le_trans hc2_le_k (Nat.le_add_right k d₂))
        have h4 : natBle c₁ (k + d₂) = true := natBle_of_le hc1_le_kd2
        show shift d₂ (c₂ + d₁) (match natBle c₁ k with
            | true => L0Tm.var (k + d₁) | false => L0Tm.var k) =
          shift d₁ c₁ (match natBle c₂ k with
            | true => L0Tm.var (k + d₂) | false => L0Tm.var k)
        rw [h1, h2]
        show (match natBle (c₂ + d₁) (k + d₁) with
            | true => L0Tm.var (k + d₁ + d₂) | false => L0Tm.var (k + d₁)) =
          (match natBle c₁ (k + d₂) with
            | true => L0Tm.var (k + d₂ + d₁) | false => L0Tm.var (k + d₂))
        rw [h3, h4]
        exact congrArg L0Tm.var
          ((Nat.add_assoc k d₁ d₂).trans
            ((congrArg (Nat.add k) (Nat.add_comm d₁ d₂)).trans
              (Nat.add_assoc k d₂ d₁).symm))
  | _, _, _, _, _, .const _ _ => rfl
  | d₁, d₂, c₁, c₂, hle, .lam dom body => by
    have hsucc : c₂ + 1 + d₁ = (c₂ + d₁) + 1 := Nat.succ_add c₂ d₁
    have ih := shiftShift d₁ d₂ (c₁ + 1) (c₂ + 1) (Nat.succ_le_succ hle) body
    rw [hsucc] at ih
    exact congrArg (L0Tm.lam dom) ih
  | d₁, d₂, c₁, c₂, hle, .app fn arg =>
    congr2 L0Tm.app (shiftShift d₁ d₂ c₁ c₂ hle fn) (shiftShift d₁ d₂ c₁ c₂ hle arg)
  | d₁, d₂, c₁, c₂, hle, .letBind ty val body => by
    have hsucc : c₂ + 1 + d₁ = (c₂ + d₁) + 1 := Nat.succ_add c₂ d₁
    have ih := shiftShift d₁ d₂ (c₁ + 1) (c₂ + 1) (Nat.succ_le_succ hle) body
    rw [hsucc] at ih
    exact congr2 (L0Tm.letBind ty) (shiftShift d₁ d₂ c₁ c₂ hle val) ih

theorem shiftConst (d c id : Nat) (ty : L0Ty) :
    shift d c (.const id ty) = .const id ty := rfl

theorem substAt_const (j : Nat) (s : L0Tm) (id : Nat) (ty : L0Ty) :
    substAt j s (.const id ty) = .const id ty := rfl

/-- Shifting never changes epistemic wall taint. -/
theorem wallOf_shift (cw : Nat → WallMask) :
    ∀ (d c : Nat) (t : L0Tm), wallOf cw (shift d c t) = wallOf cw t
  | d, c, .var k => by
    show wallOf cw (match natBle c k with
      | true => L0Tm.var (k + d) | false => L0Tm.var k) = WallMask.li
    cases natBle c k <;> rfl
  | _, _, .const _ _ => rfl
  | d, c, .lam _ body => wallOf_shift cw d (c + 1) body
  | d, c, .app fn arg => congr2 wallJoin (wallOf_shift cw d c fn) (wallOf_shift cw d c arg)
  | d, c, .letBind _ val body =>
    congr2 wallJoin (wallOf_shift cw d c val) (wallOf_shift cw d (c + 1) body)

/-- Substituting `s` into `t` produces wall taint bounded by `wallOf t ⊔ wallOf s`. -/
theorem wallOf_substAt_le (cw : Nat → WallMask) :
    ∀ (j : Nat) (s t : L0Tm),
      wallLe (wallOf cw (substAt j s t)) (wallJoin (wallOf cw t) (wallOf cw s))
  | j, s, .var k => by
    show wallLe (wallOf cw (match natCmp k j with
      | .lt => L0Tm.var k | .eq => s | .gt => L0Tm.var (k - 1)))
      (wallJoin WallMask.li (wallOf cw s))
    cases natCmp k j
    · exact wallLe_li _
    · exact wallLe_join_right WallMask.li (wallOf cw s)
    · exact wallLe_li _
  | _, s, .const id _ => wallLe_join_left (cw id) (wallOf cw s)
  | j, s, .lam _ body => by
    have ih := wallOf_substAt_le cw (j + 1) (shift 1 0 s) body
    rw [wallOf_shift cw 1 0 s] at ih
    exact ih
  | j, s, .app fn arg => by
    have ihf := wallOf_substAt_le cw j s fn
    have iha := wallOf_substAt_le cw j s arg
    have hjoin := wallJoin_mono ihf iha
    have hub : wallLe
        (wallJoin (wallJoin (wallOf cw fn) (wallOf cw s))
                  (wallJoin (wallOf cw arg) (wallOf cw s)))
        (wallJoin (wallJoin (wallOf cw fn) (wallOf cw arg)) (wallOf cw s)) :=
      wallJoin_lub
        (wallJoin_lub
          (wallLe_trans (wallLe_join_left _ _) (wallLe_join_left _ _))
          (wallLe_join_right _ _))
        (wallJoin_lub
          (wallLe_trans (wallLe_join_right _ _) (wallLe_join_left _ _))
          (wallLe_join_right _ _))
    exact wallLe_trans hjoin hub
  | j, s, .letBind _ val body => by
    have ihv := wallOf_substAt_le cw j s val
    have ihb := wallOf_substAt_le cw (j + 1) (shift 1 0 s) body
    rw [wallOf_shift cw 1 0 s] at ihb
    have hjoin := wallJoin_mono ihv ihb
    have hub : wallLe
        (wallJoin (wallJoin (wallOf cw val) (wallOf cw s))
                  (wallJoin (wallOf cw body) (wallOf cw s)))
        (wallJoin (wallJoin (wallOf cw val) (wallOf cw body)) (wallOf cw s)) :=
      wallJoin_lub
        (wallJoin_lub
          (wallLe_trans (wallLe_join_left _ _) (wallLe_join_left _ _))
          (wallLe_join_right _ _))
        (wallJoin_lub
          (wallLe_trans (wallLe_join_right _ _) (wallLe_join_left _ _))
          (wallLe_join_right _ _))
    exact wallLe_trans hjoin hub

/-! ## 4. Single-Step β/ζ Reduction & Wall Taint Monotonicity -/

/-- Full single-step β/ζ reduction relation with congruence under all binders and subterms. -/
inductive Step : L0Tm → L0Tm → Prop where
  | beta (dom : L0Ty) (body arg : L0Tm) :
      Step (.app (.lam dom body) arg) (substAt 0 arg body)
  | zeta (ty : L0Ty) (val body : L0Tm) :
      Step (.letBind ty val body) (substAt 0 val body)
  | appFun {fn fn' arg : L0Tm} :
      Step fn fn' → Step (.app fn arg) (.app fn' arg)
  | appArg {fn arg arg' : L0Tm} :
      Step arg arg' → Step (.app fn arg) (.app fn arg')
  | lamBody {dom : L0Ty} {body body' : L0Tm} :
      Step body body' → Step (.lam dom body) (.lam dom body')
  | letVal {ty : L0Ty} {val val' body : L0Tm} :
      Step val val' → Step (.letBind ty val body) (.letBind ty val' body)
  | letBody {ty : L0Ty} {val body body' : L0Tm} :
      Step body body' → Step (.letBind ty val body) (.letBind ty val body')

/-- Reflexive-transitive closure of `Step`. -/
inductive Steps : L0Tm → L0Tm → Prop where
  | refl (t : L0Tm) : Steps t t
  | step {t₁ t₂ t₃ : L0Tm} : Step t₁ t₂ → Steps t₂ t₃ → Steps t₁ t₃

/-- **Wall taint monotonicity:** no single β/ζ/congruence step can ever introduce a new taint bit. -/
theorem wallTaintMonotonic (cw : Nat → WallMask) {t t' : L0Tm} (hs : Step t t') :
    wallLe (wallOf cw t') (wallOf cw t) := by
  induction hs with
  | beta _ body arg =>
    exact wallOf_substAt_le cw 0 arg body
  | zeta _ val body =>
    have h := wallOf_substAt_le cw 0 val body
    rw [wallJoin_comm (wallOf cw body) (wallOf cw val)] at h
    exact h
  | appFun _ ih =>
    exact wallJoin_mono ih (wallLe_refl _)
  | appArg _ ih =>
    exact wallJoin_mono (wallLe_refl _) ih
  | lamBody _ ih =>
    exact ih
  | letVal _ ih =>
    exact wallJoin_mono ih (wallLe_refl _)
  | letBody _ ih =>
    exact wallJoin_mono (wallLe_refl _) ih

theorem wallTaintMonotonicMulti (cw : Nat → WallMask) {t t' : L0Tm} (hs : Steps t t') :
    wallLe (wallOf cw t') (wallOf cw t) := by
  induction hs with
  | refl _ => exact wallLe_refl _
  | step hstep _ ih => exact wallLe_trans ih (wallTaintMonotonic cw hstep)

/-- Pure `LI` (`wall_bits == 0`) terms stay strictly `LI` across all reduction steps. -/
theorem wallLiPreserved (cw : Nat → WallMask) {t t' : L0Tm}
    (hs : Step t t') (hli : wallOf cw t = WallMask.li) :
    wallOf cw t' = WallMask.li := by
  have hle : wallLe (wallOf cw t') WallMask.li := by
    rw [← hli]
    exact wallTaintMonotonic cw hs
  exact wallLe_antisymm hle (wallLe_li _)

/-! ## 5. Context Lookup, Typing, Weakening, Substitution & Subject Reduction -/

/-- Relational context lookup for de Bruijn indices. -/
inductive Lookup : List L0Ty → Nat → L0Ty → Prop where
  | here (Γ : List L0Ty) (A : L0Ty) : Lookup (A :: Γ) 0 A
  | there (Γ : List L0Ty) (A B : L0Ty) (k : Nat) :
      Lookup Γ k A → Lookup (B :: Γ) (k + 1) A

/-- Simple typing judgment for the Level-0 de Bruijn core calculus. -/
inductive HasType : List L0Ty → L0Tm → L0Ty → Prop where
  | var {Γ : List L0Ty} {k : Nat} {A : L0Ty} :
      Lookup Γ k A → HasType Γ (.var k) A
  | const {Γ : List L0Ty} {id : Nat} {A : L0Ty} :
      HasType Γ (.const id A) A
  | lam {Γ : List L0Ty} {A B : L0Ty} {body : L0Tm} :
      HasType (A :: Γ) body B → HasType Γ (.lam A body) (.arr A B)
  | app {Γ : List L0Ty} {fn arg : L0Tm} {A B : L0Ty} :
      HasType Γ fn (.arr A B) → HasType Γ arg A → HasType Γ (.app fn arg) B
  | letBind {Γ : List L0Ty} {val body : L0Tm} {A B : L0Ty} :
      HasType Γ val A → HasType (A :: Γ) body B → HasType Γ (.letBind A val body) B

private def shiftIdx (c k : Nat) : Nat :=
  match natBle c k with
  | true => k + 1
  | false => k

private theorem shiftIdx_succ (c k : Nat) :
    shiftIdx (c + 1) (k + 1) = shiftIdx c k + 1 := by
  unfold shiftIdx
  change (match natBle c k with | true => k + 1 + 1 | false => k + 1) =
    (match natBle c k with | true => k + 1 | false => k) + 1
  cases natBle c k <;> rfl

private theorem shiftVarEq (c k : Nat) :
    shift 1 c (.var k) = .var (shiftIdx c k) := by
  unfold shift shiftIdx
  cases natBle c k <;> rfl

private theorem lookup_zero_inv {B T : L0Ty} {rest : List L0Ty}
    (h : Lookup (B :: rest) 0 T) : T = B := by
  cases h; rfl

private theorem lookup_succ_inv {B T : L0Ty} {rest : List L0Ty} {k : Nat}
    (h : Lookup (B :: rest) (k + 1) T) : Lookup rest k T :=
  Lookup.rec
    (motive := fun Γ n A _ =>
      match Γ, n with
      | _ :: r, j + 1 => Lookup r j A
      | _, _ => True)
    (fun _ _ => trivial)
    (fun _ _ _ _ hk _ => hk)
    h

private theorem lookup_shift_idx :
    ∀ (Γ₁ Γ₂ : List L0Ty) (A T : L0Ty) (k : Nat),
      Lookup (Γ₁ ++ Γ₂) k T →
      Lookup (Γ₁ ++ A :: Γ₂) (shiftIdx Γ₁.length k) T
  | [], _, _, _, _, h => Lookup.there _ _ _ _ h
  | B :: Γ₁, Γ₂, A, T, 0, h =>
    have hTB : T = B := lookup_zero_inv h
    Eq.subst (motive := fun ty => Lookup (B :: (Γ₁ ++ A :: Γ₂)) 0 ty)
      hTB.symm (Lookup.here (Γ₁ ++ A :: Γ₂) B)
  | B :: Γ₁, Γ₂, A, T, k + 1, h =>
    have hk : Lookup (Γ₁ ++ Γ₂) k T := lookup_succ_inv h
    have hl := Lookup.there (Γ₁ ++ A :: Γ₂) T B (shiftIdx Γ₁.length k)
      (lookup_shift_idx Γ₁ Γ₂ A T k hk)
    Eq.subst (motive := fun n => Lookup (B :: (Γ₁ ++ A :: Γ₂)) n T)
      (shiftIdx_succ Γ₁.length k).symm hl

private theorem lookup_shift_insert
    (Γ₁ Γ₂ : List L0Ty) (A T : L0Ty) (k : Nat) (h : Lookup (Γ₁ ++ Γ₂) k T) :
    HasType (Γ₁ ++ A :: Γ₂) (shift 1 Γ₁.length (.var k)) T :=
  Eq.subst (motive := fun tm => HasType (Γ₁ ++ A :: Γ₂) tm T)
    (shiftVarEq Γ₁.length k).symm
    (HasType.var (lookup_shift_idx Γ₁ Γ₂ A T k h))

/-- **Weakening (general insertion):** inserting `A` after prefix `Γ₁` preserves typing
    under `shift 1 Γ₁.length`. -/
theorem weakening_insert :
    ∀ (Γ₁ Γ₂ : List L0Ty) (A : L0Ty) {t : L0Tm} {T : L0Ty},
      HasType (Γ₁ ++ Γ₂) t T → HasType (Γ₁ ++ A :: Γ₂) (shift 1 Γ₁.length t) T
  | Γ₁, Γ₂, A, _, T, .var hk => lookup_shift_insert Γ₁ Γ₂ A T _ hk
  | _, _, _, _, _, .const => HasType.const
  | Γ₁, Γ₂, A, _, _, .lam (A := dom) (body := body) hbody =>
    HasType.lam (weakening_insert (dom :: Γ₁) Γ₂ A hbody)
  | Γ₁, Γ₂, A, _, _, .app hfn harg =>
    HasType.app (weakening_insert Γ₁ Γ₂ A hfn) (weakening_insert Γ₁ Γ₂ A harg)
  | Γ₁, Γ₂, A, _, _, .letBind (A := ty) hval hbody =>
    HasType.letBind (weakening_insert Γ₁ Γ₂ A hval) (weakening_insert (ty :: Γ₁) Γ₂ A hbody)

/-- **Weakening (head extension):** extending `Γ` with `A` preserves typing under `shift 1 0`. -/
theorem weakening (Γ : List L0Ty) (A : L0Ty) {t : L0Tm} {T : L0Ty}
    (ht : HasType Γ t T) : HasType (A :: Γ) (shift 1 0 t) T :=
  weakening_insert [] Γ A ht

private theorem lookup_lt_prefix :
    ∀ (Γ₁ Γ₂ : List L0Ty) (A T : L0Ty) (k : Nat),
      k < Γ₁.length → Lookup (Γ₁ ++ A :: Γ₂) k T → Lookup (Γ₁ ++ Γ₂) k T
  | [], _, _, _, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | B :: Γ₁, Γ₂, _, T, 0, _, h =>
    have hTB : T = B := lookup_zero_inv h
    Eq.subst (motive := fun ty => Lookup (B :: (Γ₁ ++ Γ₂)) 0 ty)
      hTB.symm (Lookup.here (Γ₁ ++ Γ₂) B)
  | B :: Γ₁, Γ₂, A, T, k + 1, hlt, h =>
    Lookup.there (Γ₁ ++ Γ₂) T B k
      (lookup_lt_prefix Γ₁ Γ₂ A T k (Nat.lt_of_succ_lt_succ hlt) (lookup_succ_inv h))

private theorem lookup_eq_prefix :
    ∀ (Γ₁ Γ₂ : List L0Ty) (A T : L0Ty),
      Lookup (Γ₁ ++ A :: Γ₂) Γ₁.length T → T = A
  | [], _, _, _, h => lookup_zero_inv h
  | _ :: Γ₁, Γ₂, A, T, h => lookup_eq_prefix Γ₁ Γ₂ A T (lookup_succ_inv h)

private theorem lookup_gt_prefix :
    ∀ (Γ₁ Γ₂ : List L0Ty) (A T : L0Ty) (k : Nat),
      Γ₁.length < k → Lookup (Γ₁ ++ A :: Γ₂) k T → Lookup (Γ₁ ++ Γ₂) (k - 1) T
  | [], _, _, _, 0, hgt, _ => absurd hgt (Nat.not_lt_zero _)
  | [], _, _, _, _ + 1, _, h => lookup_succ_inv h
  | _ :: _, _, _, _, 0, hgt, _ => absurd hgt (Nat.not_lt_zero _)
  | B :: Γ₁, Γ₂, A, T, k + 1, hgt, h =>
    have hgt' : Γ₁.length < k := Nat.lt_of_succ_lt_succ hgt
    have hrec := lookup_gt_prefix Γ₁ Γ₂ A T k hgt' (lookup_succ_inv h)
    match k, hgt', hrec with
    | 0, hg0, _ => absurd hg0 (Nat.not_lt_zero _)
    | k' + 1, _, hr => Lookup.there (Γ₁ ++ Γ₂) T B k' hr

private theorem lookup_subst_clean :
    ∀ (Γ₁ Γ₂ : List L0Ty) {A T : L0Ty} {s : L0Tm} (k : Nat),
      Lookup (Γ₁ ++ A :: Γ₂) k T →
      HasType (Γ₁ ++ Γ₂) s A →
      HasType (Γ₁ ++ Γ₂) (substAt Γ₁.length s (.var k)) T := by
  intro Γ₁ Γ₂ A T s k hk hs
  show HasType (Γ₁ ++ Γ₂) (match natCmp k Γ₁.length with
    | .lt => L0Tm.var k
    | .eq => s
    | .gt => L0Tm.var (k - 1)) T
  cases hcmp : natCmp k Γ₁.length
  · exact HasType.var (lookup_lt_prefix Γ₁ Γ₂ A T k (natCmp_lt_spec hcmp) hk)
  · have hkeq : k = Γ₁.length := natCmp_eq_spec hcmp
    rw [hkeq] at hk
    have hTA : T = A := lookup_eq_prefix Γ₁ Γ₂ A T hk
    rw [hTA]
    exact hs
  · exact HasType.var (lookup_gt_prefix Γ₁ Γ₂ A T k (natCmp_gt_spec hcmp) hk)

/-- **Substitution Lemma (general position):** substituting `s : A` for variable `Γ₁.length`
    in `t : T` typed under `Γ₁ ++ A :: Γ₂` yields a term of type `T` under `Γ₁ ++ Γ₂`. -/
theorem substPreservesTyping :
    ∀ (Γ₁ Γ₂ : List L0Ty) {A T : L0Ty} {s t : L0Tm},
      HasType (Γ₁ ++ A :: Γ₂) t T →
      HasType (Γ₁ ++ Γ₂) s A →
      HasType (Γ₁ ++ Γ₂) (substAt Γ₁.length s t) T
  | Γ₁, Γ₂, _, _, _, _, .var hk, hs =>
    lookup_subst_clean Γ₁ Γ₂ _ hk hs
  | _, _, _, _, _, _, .const, _ => HasType.const
  | Γ₁, Γ₂, _, _, _, _, .lam (A := dom) (body := body) hbody, hs =>
    HasType.lam (substPreservesTyping (dom :: Γ₁) Γ₂ hbody (weakening (Γ₁ ++ Γ₂) dom hs))
  | Γ₁, Γ₂, _, _, _, _, .app hfn harg, hs =>
    HasType.app (substPreservesTyping Γ₁ Γ₂ hfn hs) (substPreservesTyping Γ₁ Γ₂ harg hs)
  | Γ₁, Γ₂, _, _, _, _, .letBind (A := ty) hval hbody, hs =>
    HasType.letBind
      (substPreservesTyping Γ₁ Γ₂ hval hs)
      (substPreservesTyping (ty :: Γ₁) Γ₂ hbody (weakening (Γ₁ ++ Γ₂) ty hs))

/-- Top-level substitution lemma matching β and ζ reduction (`Γ₁ = []`). -/
theorem substPreservesTypingTop {Γ : List L0Ty} {A B : L0Ty} {s body : L0Tm}
    (hbody : HasType (A :: Γ) body B) (hs : HasType Γ s A) :
    HasType Γ (substAt 0 s body) B :=
  substPreservesTyping [] Γ hbody hs

private theorem hasType_lam_inv {Γ : List L0Ty} {A C B : L0Ty} {body : L0Tm}
    (h : HasType Γ (.lam A body) (.arr C B)) :
    C = A ∧ HasType (A :: Γ) body B := by
  cases h with
  | lam hbody => exact ⟨rfl, hbody⟩

/-- **Subject Reduction (Type Preservation):** single-step β/ζ/congruence reduction strictly
    preserves typing in every context `Γ`. -/
theorem subject_reduction {Γ : List L0Ty} {t t' : L0Tm} {A : L0Ty}
    (ht : HasType Γ t A) (hs : Step t t') : HasType Γ t' A := by
  induction hs generalizing Γ A with
  | beta dom body arg =>
    cases ht with
    | app hfn harg =>
      have ⟨hEq, hbody⟩ := hasType_lam_inv hfn
      rw [hEq] at harg
      exact substPreservesTypingTop hbody harg
  | zeta _ val body =>
    cases ht with
    | letBind hval hbody =>
      exact substPreservesTypingTop hbody hval
  | appFun _ ih =>
    cases ht with
    | app hfn harg =>
      exact HasType.app (ih hfn) harg
  | appArg _ ih =>
    cases ht with
    | app hfn harg =>
      exact HasType.app hfn (ih harg)
  | lamBody _ ih =>
    cases ht with
    | lam hbody =>
      exact HasType.lam (ih hbody)
  | letVal _ ih =>
    cases ht with
    | letBind hval hbody =>
      exact HasType.letBind (ih hval) hbody
  | letBody _ ih =>
    cases ht with
    | letBind hval hbody =>
      exact HasType.letBind hval (ih hbody)

/-- Multi-step subject reduction corollary. -/
theorem subject_reduction_multi {Γ : List L0Ty} {t t' : L0Tm} {A : L0Ty}
    (ht : HasType Γ t A) (hs : Steps t t') : HasType Γ t' A := by
  induction hs with
  | refl _ => exact ht
  | step hstep _ ih => exact ih (subject_reduction ht hstep)

/-! ## 6. Negative Witness: Naive Non-Shifting Substitution Breaks Typing -/

/-- Buggy substitution that omits `shift 1 0 s` when descending under `lam` and `letBind`. -/
def naiveSubst (j : Nat) (s : L0Tm) : L0Tm → L0Tm
  | .var k =>
    match natCmp k j with
    | .lt => .var k
    | .eq => s
    | .gt => .var (k - 1)
  | .const id ty => .const id ty
  | .lam dom body => .lam dom (naiveSubst (j + 1) s body)
  | .app fn arg => .app (naiveSubst j s fn) (naiveSubst j s arg)
  | .letBind ty val body => .letBind ty (naiveSubst j s val) (naiveSubst (j + 1) s body)

/-- Explicit counterexample: under `Γ = [base 0]`, the β-redex
    `(λ (_ : base 0). λ (_ : base 1). #1) #0` has type `base 1 → base 0`.
    Capture-avoiding `substAt` yields `λ (_ : base 1). #1 : base 1 → base 0`,
    whereas `naiveSubst` captures `#0` under `λ (_ : base 1)`, yielding
    `λ (_ : base 1). #0`, which **cannot** have type `base 1 → base 0`. -/
theorem naiveSubstBreaksTyping :
    HasType [L0Ty.base 0]
      (.app (.lam (L0Ty.base 0) (.lam (L0Ty.base 1) (.var 1))) (.var 0))
      (.arr (L0Ty.base 1) (L0Ty.base 0)) ∧
    HasType [L0Ty.base 0]
      (substAt 0 (.var 0) (.lam (L0Ty.base 1) (.var 1)))
      (.arr (L0Ty.base 1) (L0Ty.base 0)) ∧
    ¬ HasType [L0Ty.base 0]
      (naiveSubst 0 (.var 0) (.lam (L0Ty.base 1) (.var 1)))
      (.arr (L0Ty.base 1) (L0Ty.base 0)) := by
  have hRedex :
      HasType [L0Ty.base 0]
        (.app (.lam (L0Ty.base 0) (.lam (L0Ty.base 1) (.var 1))) (.var 0))
        (.arr (L0Ty.base 1) (L0Ty.base 0)) :=
    HasType.app
      (HasType.lam (HasType.lam (HasType.var (Lookup.there _ _ _ 0 (Lookup.here _ _)))))
      (HasType.var (Lookup.here _ _))
  have hGood :
      HasType [L0Ty.base 0]
        (substAt 0 (.var 0) (.lam (L0Ty.base 1) (.var 1)))
        (.arr (L0Ty.base 1) (L0Ty.base 0)) :=
    subject_reduction hRedex (Step.beta _ _ _)
  have hBad :
      ¬ HasType [L0Ty.base 0]
        (naiveSubst 0 (.var 0) (.lam (L0Ty.base 1) (.var 1)))
        (.arr (L0Ty.base 1) (L0Ty.base 0)) := by
    intro h
    -- naiveSubst 0 (.var 0) (.lam (base 1) (.var 1)) computes to .lam (base 1) (.var 0)
    have hlam : HasType [L0Ty.base 0] (.lam (L0Ty.base 1) (.var 0))
        (.arr (L0Ty.base 1) (L0Ty.base 0)) := h
    cases hlam with
    | lam hbody =>
      cases hbody with
      | var lk =>
        cases lk
  exact ⟨hRedex, hGood, hBad⟩

end Dao.Core.WenSemantics.CoreKernelMeta
