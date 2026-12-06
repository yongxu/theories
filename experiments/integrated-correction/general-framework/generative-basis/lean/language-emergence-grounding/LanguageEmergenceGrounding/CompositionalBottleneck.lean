import Init

/-!
# Emergent Compositional Language via Discrete Channel Bottleneck (`LanguageEmergenceGrounding.CompositionalBottleneck`)

Direction A of Row `WM3` (`0` axioms `[]`, `0` `propext`, `0` `Classical.choice`, `0` `sorry`,
`0` warnings under `-DwarningAsError=true`, pure `import Init`).

Formalizes the information-theoretic bottleneck phase diagram for referential communication
over compositional attribute–object pairs `(a, b) : A × B`:

1. **Wide-Channel Holistic Memorization Wall (`|V| ≥ |A × B|`):**
   An injective holistic lookup table fits every observed training pair yet fails zero-shot
   generalization on held-out novel combinations (`holistic_table_fits_train_fails_novel`,
   `holistic_memorization_fails_novel_pair`).
2. **Too-Narrow `FiberSplit` Aliasing Wall (`|V| < |A × B|`):**
   Constructive pigeonhole on `Fin k → Fin l` (`l < k`, `pigeonhole_fin`) forces two distinct
   attribute–object pairs onto identical discrete messages (`narrow_channel_forces_fiber_split`),
   refuting every receiver (`narrow_channel_refutes_decoder`,
   `narrow_channel_3x3_bottleneck_witness`).
3. **Sweet-Spot Factorized Discrete Bottleneck (`X元` Compositional Emergence):**
   Under a 2-slot discrete bottleneck `V_A × V_B` (`m + n` slot symbols vs `m * n` meanings),
   any factor-respecting sender–receiver fitting a spanning cover (`m + n - 1` minimal cover
   `starSpanningList`) uniquely generalizes `100%` zero-shot to all `m * n` combinations
   (`compositional_bottleneck_zero_shot_generalization`,
   `compositional_bottleneck_unique_decoder`), and aligns pointwise across heterogeneous
   internal latent dimensions `d₁ ≠ d₂` (`heterogeneous_compositional_alignment`,
   `heterogeneous_7_13_witness`).
4. **Misaligned Factorization & Finite-Cover Boundary (`验 ⊭`):**
   Misaligned factor splits that leak object information off-cover break zero-shot transfer
   (`misaligned_factor_split_fails`, `misaligned_3x3_witness`), and passing any finite training
   cover never certifies the factorized-world premise off-cover
   (`finite_cover_undecided_outside_premise`).

## Scope & Limitations (Rule 2)

- **Proved here:** Constructive finite-domain theorems and explicit concrete witnesses over
  `ReferentialChannel`, `FactorizedChannel`, `SpanningCover`, and `HeterogeneousAgents`.
- **Not proved & failure walls:** Does not establish empirical correspondence to neural
  network training dynamics or gradient-based discrete bottlenecks outside these discrete
  channel models, nor does finite training-cover agreement certify compositional generalization
  without the factorized-world premise (`finite_cover_undecided_outside_premise`, `验 ⊭`).
-/

namespace LanguageEmergenceGrounding.CompositionalBottleneck

/-! ## 0. Zero-Axiom Constructive Arithmetic & List Helpers -/

/-- Structural Boolean equality on `Nat` (axiom-free). -/
def myNatBeq : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => myNatBeq a b

theorem myNatBeq_refl : ∀ a : Nat, myNatBeq a a = true
  | 0 => rfl
  | a + 1 => myNatBeq_refl a

theorem myNatBeq_eq : ∀ a b : Nat, myNatBeq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (myNatBeq_eq a b h)

theorem myNatBeq_false_ne : ∀ a b : Nat, myNatBeq a b = false → a ≠ b
  | 0, 0, h, _ => Bool.noConfusion h
  | 0, _ + 1, _, hEq => Nat.noConfusion hEq
  | _ + 1, 0, _, hEq => Nat.noConfusion hEq
  | a + 1, b + 1, h, hEq => myNatBeq_false_ne a b h (Nat.succ.inj hEq)

/-- Structural Boolean strict inequality `a < b` on `Nat` (axiom-free). -/
def myNatLt : Nat → Nat → Bool
  | 0, 0 => false
  | 0, _ + 1 => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => myNatLt a b

theorem myNatLt_true : ∀ a b : Nat, myNatLt a b = true → a < b
  | 0, 0, h => False.elim (Bool.noConfusion h)
  | _ + 1, 0, h => False.elim (Bool.noConfusion h)
  | 0, _ + 1, _ => Nat.zero_lt_succ _
  | a + 1, b + 1, h => Nat.succ_lt_succ (myNatLt_true a b h)

theorem myNatLt_false : ∀ a b : Nat, myNatLt a b = false → b ≤ a
  | 0, 0, _ => Nat.zero_le 0
  | _ + 1, 0, _ => Nat.zero_le _
  | 0, _ + 1, h => False.elim (Bool.noConfusion h)
  | a + 1, b + 1, h => Nat.succ_le_succ (myNatLt_false a b h)

theorem myNatLt_of_lt : ∀ a b : Nat, a < b → myNatLt a b = true
  | 0, 0, h => False.elim (Nat.not_lt_zero _ h)
  | _ + 1, 0, h => False.elim (Nat.not_lt_zero _ h)
  | 0, _ + 1, _ => rfl
  | a + 1, b + 1, h => myNatLt_of_lt a b (Nat.lt_of_succ_lt_succ h)

theorem myNatLt_of_le : ∀ a b : Nat, b ≤ a → myNatLt a b = false
  | 0, 0, _ => rfl
  | _ + 1, 0, _ => rfl
  | 0, _ + 1, h => False.elim (Nat.not_lt_zero _ h)
  | a + 1, b + 1, h => myNatLt_of_le a b (Nat.le_of_succ_le_succ h)

theorem mySubAddCancel : ∀ a b : Nat, b ≤ a → (a - b) + b = a
  | a, 0, _ => rfl
  | 0, _ + 1, h => False.elim (Nat.not_lt_zero _ h)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ]
    change ((a - b) + b) + 1 = a + 1
    rw [mySubAddCancel a b (Nat.le_of_succ_le_succ h)]

theorem myAddSubCancel : ∀ a b : Nat, (a + b) - b = a
  | a, 0 => rfl
  | a, b + 1 => by
    change ((a + b) + 1) - (b + 1) = a
    rw [Nat.succ_sub_succ]
    exact myAddSubCancel a b

theorem mySubLtOfLtAdd : ∀ a b c : Nat, a < b + c → c ≤ a → a - c < b
  | a, b, 0, h, _ => h
  | 0, _, _ + 1, _, hca => False.elim (Nat.not_lt_zero _ hca)
  | a + 1, b, c + 1, h, hca => by
    rw [Nat.succ_sub_succ]
    have hlt : a < b + c := Nat.lt_of_succ_lt_succ (Nat.lt_of_lt_of_eq h (Nat.add_assoc b c 1).symm)
    exact mySubLtOfLtAdd a b c hlt (Nat.le_of_succ_le_succ hca)

theorem myAddCommMulRight (a b c : Nat) : (a * b + c) + b = (a + 1) * b + c := by
  rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm c b, ← Nat.add_assoc]

theorem myLeAddRight (x y z : Nat) (h : z ≤ x) : z ≤ x + y :=
  Nat.le_trans h (Nat.le_add_right x y)

theorem myAppendLength {α : Type} : ∀ (xs ys : List α), (xs ++ ys).length = xs.length + ys.length
  | [], ys => by
    change ys.length = 0 + ys.length
    exact (Nat.zero_add ys.length).symm
  | x :: xs, ys => by
    change (x :: (xs ++ ys)).length = (x :: xs).length + ys.length
    change (xs ++ ys).length + 1 = (xs.length + 1) + ys.length
    rw [myAppendLength xs ys, Nat.add_assoc, Nat.add_comm ys.length 1, ← Nat.add_assoc]

/-! ## 1. Core Referential Channel & Observational Definitions -/

/-- A discrete referential communication channel over attribute–object pairs `A × B`
through message alphabet `V`. -/
structure ReferentialChannel (A B V : Type) where
  encode : A → B → V
  decode : V → A × B

/-- Exact decoding on all pairs satisfying predicate `S`. -/
def ExactOn {A B V : Type} (ch : ReferentialChannel A B V) (S : A → B → Prop) : Prop :=
  ∀ a b, S a b → ch.decode (ch.encode a b) = (a, b)

/-- Full zero-shot exactness across all combinations in `A × B`. -/
def ZeroShotExact {A B V : Type} (ch : ReferentialChannel A B V) : Prop :=
  ∀ a b, ch.decode (ch.encode a b) = (a, b)

/-- `FiberSplit`: two distinct input pairs collapse to the same discrete channel code. -/
def FiberSplit {A B V : Type} (enc : A → B → V) (p₁ p₂ : A × B) : Prop :=
  p₁ ≠ p₂ ∧ enc p₁.1 p₁.2 = enc p₂.1 p₂.2

/-- A factor-respecting 2-slot discrete bottleneck channel `V_A × V_B`, where slot 1 encodes `A`
and slot 2 encodes `B` independently. -/
structure FactorizedChannel (A B V_A V_B : Type) where
  encA : A → V_A
  encB : B → V_B
  decA : V_A → A
  decB : V_B → B

/-- View a `FactorizedChannel` as a `ReferentialChannel` over `V_A × V_B`. -/
def FactorizedChannel.toReferential {A B V_A V_B : Type}
    (fc : FactorizedChannel A B V_A V_B) : ReferentialChannel A B (V_A × V_B) where
  encode a b := (fc.encA a, fc.encB b)
  decode msg := (fc.decA msg.1, fc.decB msg.2)

/-- A training subset `Train` is a spanning cover of `A × B` when every attribute `a : A`
appears with some object `b : B` and every object `b : B` appears with some attribute `a : A`. -/
structure SpanningCover {A B : Type} (Train : A → B → Prop) : Prop where
  coverA : ∀ a : A, ∃ b : B, Train a b
  coverB : ∀ b : B, ∃ a : A, Train a b

/-! ## 2. Wide-Channel Holistic Memorization Wall (`|V| ≥ |A × B|`) -/

/-- Canonical flat index of `(a, b) : Fin m × Fin n` into `Fin (m * n)`. -/
def pairIndex {m n : Nat} (a : Fin m) (b : Fin n) : Fin (m * n) :=
  ⟨a.val * n + b.val, by
    have h1 : a.val * n + b.val < a.val * n + n := Nat.add_lt_add_left b.isLt (a.val * n)
    have h2 : a.val * n + n = (a.val + 1) * n := (Nat.succ_mul a.val n).symm
    have h3 : (a.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n a.isLt
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_eq h1 h2) h3⟩

/-- Step helper for `flatToPair`, decoupled from mutual recursion. -/
def flatToPairStep (m n x : Nat) (hx : x < (m + 1) * n)
    (recFn : (y : Nat) → y < m * n → Fin m × Fin n) :
    (b : Bool) → myNatLt x n = b → Fin (m + 1) × Fin n
  | true, h => (⟨0, Nat.zero_lt_succ m⟩, ⟨x, myNatLt_true x n h⟩)
  | false, h =>
    have hGe : n ≤ x := myNatLt_false x n h
    have hx' : x - n < m * n :=
      mySubLtOfLtAdd x (m * n) n (Nat.lt_of_lt_of_eq hx (Nat.succ_mul m n)) hGe
    let p := recFn (x - n) hx'
    (⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩, p.2)

/-- Constructive flat-to-pair decoder `Fin (m * n) → Fin m × Fin n` by structural recursion
on `m` (zero axioms). -/
def flatToPair : (m n x : Nat) → x < m * n → Fin m × Fin n
  | 0, n, x, hx =>
    False.elim (Nat.not_lt_zero x (Nat.lt_of_lt_of_eq hx (Nat.zero_mul n)))
  | m + 1, n, x, hx =>
    flatToPairStep m n x hx (flatToPair m n) (myNatLt x n) rfl

theorem flatToPairStep_true_aux (m n x : Nat) (hx : x < (m + 1) * n)
    (recFn : (y : Nat) → y < m * n → Fin m × Fin n)
    (h : myNatLt x n = true) :
    ∀ (b : Bool) (hb : myNatLt x n = b),
      flatToPairStep m n x hx recFn b hb = (⟨0, Nat.zero_lt_succ m⟩, ⟨x, myNatLt_true x n h⟩)
  | true, _ => rfl
  | false, hb => False.elim (Bool.noConfusion (h.symm.trans hb))

theorem flatToPairStep_false_aux (m n x : Nat) (hx : x < (m + 1) * n)
    (recFn : (y : Nat) → y < m * n → Fin m × Fin n)
    (h : myNatLt x n = false) :
    ∀ (b : Bool) (hb : myNatLt x n = b),
      flatToPairStep m n x hx recFn b hb =
        let p := recFn (x - n)
          (mySubLtOfLtAdd x (m * n) n (Nat.lt_of_lt_of_eq hx (Nat.succ_mul m n)) (myNatLt_false x n h))
        (⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩, p.2)
  | true, hb => False.elim (Bool.noConfusion (h.symm.trans hb))
  | false, _ => rfl

theorem flatToPair_step_true (m n x : Nat) (hx : x < (m + 1) * n)
    (h : myNatLt x n = true) :
    flatToPair (m + 1) n x hx = (⟨0, Nat.zero_lt_succ m⟩, ⟨x, myNatLt_true x n h⟩) :=
  flatToPairStep_true_aux m n x hx (flatToPair m n) h (myNatLt x n) rfl

theorem flatToPair_step_false (m n x : Nat) (hx : x < (m + 1) * n)
    (h : myNatLt x n = false) :
    flatToPair (m + 1) n x hx =
      let p := flatToPair m n (x - n)
        (mySubLtOfLtAdd x (m * n) n (Nat.lt_of_lt_of_eq hx (Nat.succ_mul m n)) (myNatLt_false x n h))
      (⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩, p.2) :=
  flatToPairStep_false_aux m n x hx (flatToPair m n) h (myNatLt x n) rfl

theorem flatToPair_congr (m n x y : Nat) (hxy : x = y) (hx : x < m * n) (hy : y < m * n) :
    flatToPair m n x hx = flatToPair m n y hy := by
  subst hxy
  rfl

theorem flatToPair_at_pairIndex_aux :
    ∀ (m n aVal bVal : Nat) (ha : aVal < m) (hb : bVal < n) (hLt : aVal * n + bVal < m * n),
      flatToPair m n (aVal * n + bVal) hLt = (⟨aVal, ha⟩, ⟨bVal, hb⟩)
  | 0, _, _, _, ha, _, _ => False.elim (Nat.not_lt_zero _ ha)
  | m + 1, n, 0, bVal, _, hb, hLt => by
    have hSum : 0 * n + bVal = bVal := by rw [Nat.zero_mul, Nat.zero_add]
    have hTrue : myNatLt (0 * n + bVal) n = true := by
      rw [hSum]
      exact myNatLt_of_lt bVal n hb
    rw [flatToPair_step_true m n (0 * n + bVal) hLt hTrue]
    apply Prod.ext <;> apply Fin.ext
    · rfl
    · exact hSum
  | m + 1, n, aVal + 1, bVal, ha, hb, hLt => by
    have hGe : n ≤ (aVal + 1) * n + bVal := by
      rw [Nat.succ_mul, Nat.add_assoc]
      exact Nat.le_trans (Nat.le_add_right n bVal) (Nat.le_add_left (n + bVal) (aVal * n))
    have hFalse : myNatLt ((aVal + 1) * n + bVal) n = false := myNatLt_of_le _ n hGe
    rw [flatToPair_step_false m n ((aVal + 1) * n + bVal) hLt hFalse]
    have hSub : ((aVal + 1) * n + bVal) - n = aVal * n + bVal := by
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm n bVal, ← Nat.add_assoc]
      exact myAddSubCancel (aVal * n + bVal) n
    have hLt' : aVal * n + bVal < m * n := by
      have h1 : aVal * n + bVal < aVal * n + n := Nat.add_lt_add_left hb (aVal * n)
      have h2 : aVal * n + n = (aVal + 1) * n := (Nat.succ_mul aVal n).symm
      have h3 : (aVal + 1) * n ≤ m * n := Nat.mul_le_mul_right n (Nat.lt_of_succ_lt_succ ha)
      exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_eq h1 h2) h3
    have hEqCall :
        flatToPair m n (((aVal + 1) * n + bVal) - n)
          (mySubLtOfLtAdd ((aVal + 1) * n + bVal) (m * n) n
            (Nat.lt_of_lt_of_eq hLt (Nat.succ_mul m n)) (myNatLt_false _ n hFalse)) =
          flatToPair m n (aVal * n + bVal) hLt' :=
      flatToPair_congr m n (((aVal + 1) * n + bVal) - n) (aVal * n + bVal) hSub _ hLt'
    have hIH := flatToPair_at_pairIndex_aux m n aVal bVal (Nat.lt_of_succ_lt_succ ha) hb hLt'
    dsimp only
    rw [hEqCall, hIH]

theorem flatToPair_pairIndex {m n : Nat} (a : Fin m) (b : Fin n) :
    flatToPair m n (pairIndex a b).val (pairIndex a b).isLt = (a, b) :=
  flatToPair_at_pairIndex_aux m n a.val b.val a.isLt b.isLt (pairIndex a b).isLt

theorem pairIndex_flatToPair :
    ∀ (m n x : Nat) (hx : x < m * n),
      pairIndex (flatToPair m n x hx).1 (flatToPair m n x hx).2 = ⟨x, hx⟩
  | 0, n, x, hx =>
    False.elim (Nat.not_lt_zero x (Nat.lt_of_lt_of_eq hx (Nat.zero_mul n)))
  | m + 1, n, x, hx => by
    cases h : myNatLt x n with
    | true =>
      rw [flatToPair_step_true m n x hx h]
      apply Fin.ext
      change 0 * n + x = x
      rw [Nat.zero_mul, Nat.zero_add]
    | false =>
      rw [flatToPair_step_false m n x hx h]
      have hGe : n ≤ x := myNatLt_false x n h
      have hx' : x - n < m * n :=
        mySubLtOfLtAdd x (m * n) n (Nat.lt_of_lt_of_eq hx (Nat.succ_mul m n)) hGe
      have hIH := pairIndex_flatToPair m n (x - n) hx'
      have hVal : (flatToPair m n (x - n) hx').1.val * n + (flatToPair m n (x - n) hx').2.val = x - n :=
        congrArg Fin.val hIH
      apply Fin.ext
      change ((flatToPair m n (x - n) hx').1.val + 1) * n + (flatToPair m n (x - n) hx').2.val = x
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm n _, ← Nat.add_assoc, hVal]
      exact mySubAddCancel x n hGe

/-- Holistic lookup decoder on `Fin (m * n)` that memorizes every pair where `inTrain a b = true`
and returns `fallback` on all unseen codes. -/
def holisticDecode (m n : Nat)
    (inTrain : Fin m → Fin n → Bool) (fallback : Fin m × Fin n)
    (v : Fin (m * n)) : Fin m × Fin n :=
  let p := flatToPair m n v.val v.isLt
  if inTrain p.1 p.2 then p else fallback

/-- Wide holistic channel with message capacity `m * n`. -/
def holisticChannel (m n : Nat)
    (inTrain : Fin m → Fin n → Bool) (fallback : Fin m × Fin n) :
    ReferentialChannel (Fin m) (Fin n) (Fin (m * n)) where
  encode := pairIndex
  decode := holisticDecode m n inTrain fallback

theorem holisticDecode_pairIndex (m n : Nat)
    (inTrain : Fin m → Fin n → Bool) (fallback : Fin m × Fin n)
    (a : Fin m) (b : Fin n) :
    holisticDecode m n inTrain fallback (pairIndex a b) =
      if inTrain a b then (a, b) else fallback := by
  unfold holisticDecode
  rw [flatToPair_pairIndex a b]

/-- General wide-channel memorization theorem: a holistic lookup channel with `|V| = m * n`
fits every training pair (`ExactOn`) yet fails on any held-out pair `(a₀, b₀)` with `fallback ≠ (a₀, b₀)`. -/
theorem holistic_table_fits_train_fails_novel
    (m n : Nat)
    (inTrain : Fin m → Fin n → Bool) (fallback : Fin m × Fin n)
    (a₀ : Fin m) (b₀ : Fin n)
    (hNovel : inTrain a₀ b₀ = false)
    (hDiff : fallback ≠ (a₀, b₀)) :
    ExactOn (holisticChannel m n inTrain fallback) (fun a b => inTrain a b = true) ∧
      ¬ ZeroShotExact (holisticChannel m n inTrain fallback) := by
  constructor
  · intro a b hTrain
    change holisticDecode m n inTrain fallback (pairIndex a b) = (a, b)
    rw [holisticDecode_pairIndex m n, hTrain]
    rfl
  · intro hZero
    have hAt := hZero a₀ b₀
    change holisticDecode m n inTrain fallback (pairIndex a₀ b₀) = (a₀, b₀) at hAt
    rw [holisticDecode_pairIndex m n, hNovel] at hAt
    exact hDiff hAt

/-- Concrete `3 × 3` training mask leaving `(2, 2)` held out while covering `8 / 9` pairs. -/
def mask3x3Novel22 (a b : Fin 3) : Bool :=
  !(myNatBeq a.val 2 && myNatBeq b.val 2)

/-- Explicit finite `3 × 3` witness (`|V| = 9`, `8` training pairs, `(2, 2)` held out):
a holistic channel achieves `100%` training accuracy yet fails zero-shot on `(2, 2)`. -/
theorem holistic_memorization_fails_novel_pair :
    ExactOn (holisticChannel 3 3 mask3x3Novel22 (⟨0, by decide⟩, ⟨0, by decide⟩))
        (fun a b => mask3x3Novel22 a b = true) ∧
      ¬ ZeroShotExact
        (holisticChannel 3 3 mask3x3Novel22 (⟨0, by decide⟩, ⟨0, by decide⟩)) := by
  apply holistic_table_fits_train_fails_novel 3 3
    mask3x3Novel22 (⟨0, by decide⟩, ⟨0, by decide⟩) ⟨2, by decide⟩ ⟨2, by decide⟩
  · rfl
  · intro hEq
    have hVal : (0 : Nat) = 2 := congrArg (fun p => p.1.val) hEq
    cases hVal

/-! ## 3. Too-Narrow `FiberSplit` Aliasing Wall (`|V| < |A × B|`) -/

/-- Decidable linear search on `0 .. k - 1` returning the first `i < k` with `f i = target`. -/
def findHitAux (f : Nat → Nat) (target : Nat) : Nat → Option Nat
  | 0 => none
  | k + 1 =>
    match findHitAux f target k with
    | some idx => some idx
    | none => if myNatBeq (f k) target then some k else none

theorem findHitAux_spec (f : Nat → Nat) (target k : Nat) :
    ∀ idx : Nat, findHitAux f target k = some idx → idx < k ∧ f idx = target := by
  induction k with
  | zero =>
    intro idx h
    cases h
  | succ k ih =>
    intro idx h
    unfold findHitAux at h
    cases hPrev : findHitAux f target k with
    | some prev =>
      rw [hPrev] at h
      cases h
      have hp := ih idx hPrev
      exact ⟨Nat.lt_succ_of_lt hp.1, hp.2⟩
    | none =>
      rw [hPrev] at h
      cases hEq : myNatBeq (f k) target with
      | true =>
        rw [hEq] at h
        cases h
        exact ⟨Nat.lt_succ_self k, myNatBeq_eq (f k) target hEq⟩
      | false =>
        rw [hEq] at h
        cases h

theorem findHitAux_none_spec (f : Nat → Nat) (target k : Nat) :
    findHitAux f target k = none → ∀ i, i < k → f i ≠ target := by
  induction k with
  | zero =>
    intro _ i hi
    exact False.elim (Nat.not_lt_zero i hi)
  | succ k ih =>
    intro h i hi
    unfold findHitAux at h
    cases hPrev : findHitAux f target k with
    | some prev =>
      rw [hPrev] at h
      cases h
    | none =>
      rw [hPrev] at h
      cases hEq : myNatBeq (f k) target with
      | true =>
        rw [hEq] at h
        cases h
      | false =>
        rw [hEq] at h
        cases Nat.lt_succ_iff_lt_or_eq.mp hi with
        | inl hlt => exact ih hPrev i hlt
        | inr heq =>
          subst heq
          exact myNatBeq_false_ne (f i) target hEq

/-- Constructive `Nat` pigeonhole: any map `f` taking `0 .. k - 1` into `0 .. l - 1` with `l < k`
collides on two distinct indices `x < k`, `y < k`, `x ≠ y`, `f x = f y`. -/
theorem pigeonhole_nat :
    ∀ (l k : Nat) (f : Nat → Nat),
      l < k →
      (∀ i, i < k → f i < l) →
      ∃ x y : Nat, x < k ∧ y < k ∧ x ≠ y ∧ f x = f y
  | 0, k, f, hk, hBound => by
    have h0 := hBound 0 hk
    exact False.elim (Nat.not_lt_zero (f 0) h0)
  | l + 1, k, f, hk, hBound => by
    have hkPos : 0 < k := Nat.lt_trans (Nat.zero_lt_succ l) hk
    let k1 := k - 1
    have hkSucc : k1 + 1 = k := mySubAddCancel k 1 hkPos
    have hlk1 : l < k1 := by
      have : l + 1 < k1 + 1 := by
        rw [hkSucc]
        exact hk
      exact Nat.lt_of_succ_lt_succ this
    cases hFirst : findHitAux f l k with
    | none =>
      have hNoL := findHitAux_none_spec f l k hFirst
      have hBoundSmall : ∀ i, i < k1 → f i < l := by
        intro i hi
        have hiK : i < k := by
          rw [← hkSucc]
          exact Nat.lt_succ_of_lt hi
        have hlt := hBound i hiK
        have hne := hNoL i hiK
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hne
      obtain ⟨x, y, hx, hy, hxy, hfeq⟩ := pigeonhole_nat l k1 f hlk1 hBoundSmall
      refine ⟨x, y, ?_, ?_, hxy, hfeq⟩
      · rw [← hkSucc]; exact Nat.lt_succ_of_lt hx
      · rw [← hkSucc]; exact Nat.lt_succ_of_lt hy
    | some x0 =>
      have hx0Spec := findHitAux_spec f l k x0 hFirst
      let swapIdx : Nat → Nat := fun i =>
        match myNatBeq i x0 with
        | true => k1
        | false => i
      have hSwapBound : ∀ i, i < k1 → swapIdx i < k := by
        intro i hi
        dsimp [swapIdx]
        cases hEq : myNatBeq i x0 with
        | true =>
          rw [← hkSucc]
          exact Nat.lt_succ_self k1
        | false =>
          rw [← hkSucc]
          exact Nat.lt_succ_of_lt hi
      have hSwapInj : ∀ i j, i < k1 → j < k1 → swapIdx i = swapIdx j → i = j := by
        intro i j hi hj hEq
        dsimp [swapIdx] at hEq
        cases hi0 : myNatBeq i x0 <;> cases hj0 : myNatBeq j x0
        · rw [hi0, hj0] at hEq
          exact hEq
        · rw [hi0, hj0] at hEq
          exact False.elim (Nat.ne_of_lt hi hEq)
        · rw [hi0, hj0] at hEq
          exact False.elim (Nat.ne_of_lt hj hEq.symm)
        · have hiVal : i = x0 := myNatBeq_eq i x0 hi0
          have hjVal : j = x0 := myNatBeq_eq j x0 hj0
          rw [hiVal, hjVal]
      let g : Nat → Nat := fun i => f (swapIdx i)
      cases hSecond : findHitAux g l k1 with
      | some y0 =>
        have hy0Spec := findHitAux_spec g l k1 y0 hSecond
        have hNeq : x0 ≠ swapIdx y0 := by
          intro hSame
          dsimp [swapIdx] at hSame
          cases hy0Eq : myNatBeq y0 x0 with
          | true =>
            rw [hy0Eq] at hSame
            dsimp only at hSame
            have hyVal : y0 = x0 := myNatBeq_eq y0 x0 hy0Eq
            have hyLt : y0 < k1 := hy0Spec.1
            rw [← hSame, hyVal] at hyLt
            exact Nat.lt_irrefl x0 hyLt
          | false =>
            rw [hy0Eq] at hSame
            exact myNatBeq_false_ne y0 x0 hy0Eq hSame.symm
        refine ⟨x0, swapIdx y0, hx0Spec.1, hSwapBound y0 hy0Spec.1, hNeq, ?_⟩
        rw [hx0Spec.2, ← hy0Spec.2]
      | none =>
        have hNoSecond := findHitAux_none_spec g l k1 hSecond
        have hBoundSmall : ∀ i, i < k1 → g i < l := by
          intro i hi
          have hlt := hBound (swapIdx i) (hSwapBound i hi)
          have hne := hNoSecond i hi
          exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hne
        obtain ⟨x, y, hx, hy, hxy, hgeq⟩ := pigeonhole_nat l k1 g hlk1 hBoundSmall
        refine ⟨swapIdx x, swapIdx y, hSwapBound x hx, hSwapBound y hy, ?_, hgeq⟩
        intro hSwEq
        exact hxy (hSwapInj x y hx hy hSwEq)

/-- Helper lifting `f : Fin k → Fin l` to `Nat → Nat` cleanly without dependent rewrites. -/
def finToNatStep {k l : Nat} (f : Fin k → Fin l) (i : Nat) : (b : Bool) → myNatLt i k = b → Nat
  | true, h => (f ⟨i, myNatLt_true i k h⟩).val
  | false, _ => 0

theorem finToNatStep_true_aux {k l : Nat} (f : Fin k → Fin l) (i : Nat) (hi : i < k)
    (hTrue : myNatLt i k = true) :
    ∀ (b : Bool) (hb : myNatLt i k = b), finToNatStep f i b hb = (f ⟨i, hi⟩).val
  | true, _ => rfl
  | false, hb => False.elim (Bool.noConfusion (hTrue.symm.trans hb))

theorem finToNatStep_true {k l : Nat} (f : Fin k → Fin l) (i : Nat) (hi : i < k) :
    finToNatStep f i (myNatLt i k) rfl = (f ⟨i, hi⟩).val :=
  finToNatStep_true_aux f i hi (myNatLt_of_lt i k hi) (myNatLt i k) rfl

/-- Constructive pigeonhole for `Fin k → Fin l` when `l < k`. -/
theorem pigeonhole_fin {k l : Nat} (f : Fin k → Fin l) (hlk : l < k) :
    ∃ x y : Fin k, x ≠ y ∧ f x = f y := by
  let fn : Nat → Nat := fun i => finToNatStep f i (myNatLt i k) rfl
  have hBound : ∀ i, i < k → fn i < l := by
    intro i hi
    dsimp [fn]
    rw [finToNatStep_true f i hi]
    exact (f ⟨i, hi⟩).isLt
  obtain ⟨x, y, hx, hy, hxy, hfn⟩ := pigeonhole_nat l k fn hlk hBound
  refine ⟨⟨x, hx⟩, ⟨y, hy⟩, ?_, ?_⟩
  · intro hFinEq
    apply hxy
    exact congrArg Fin.val hFinEq
  · dsimp [fn] at hfn
    rw [finToNatStep_true f x hx, finToNatStep_true f y hy] at hfn
    exact Fin.ext hfn

/-- **Too-Narrow `FiberSplit` Aliasing Wall:** whenever discrete channel size `c < m * n`,
every encoder `Fin m → Fin n → Fin c` forces two distinct attribute–object pairs onto the
same channel code (`FiberSplit`). -/
theorem narrow_channel_forces_fiber_split
    (m n c : Nat) (hc : c < m * n)
    (enc : Fin m → Fin n → Fin c) :
    ∃ p₁ p₂ : Fin m × Fin n, FiberSplit enc p₁ p₂ := by
  let flatEnc : Fin (m * n) → Fin c := fun idx =>
    let p := flatToPair m n idx.val idx.isLt
    enc p.1 p.2
  obtain ⟨x, y, hxy, hEq⟩ := pigeonhole_fin flatEnc hc
  refine ⟨flatToPair m n x.val x.isLt, flatToPair m n y.val y.isLt, ?_, hEq⟩
  intro hPairEq
  apply hxy
  have hL : pairIndex (flatToPair m n x.val x.isLt).1 (flatToPair m n x.val x.isLt).2 = x :=
    pairIndex_flatToPair m n x.val x.isLt
  have hR : pairIndex (flatToPair m n y.val y.isLt).1 (flatToPair m n y.val y.isLt).2 = y :=
    pairIndex_flatToPair m n y.val y.isLt
  rw [← hL, ← hR, hPairEq]

/-- Any `FiberSplit` collision refutes every possible receiver `dec : V → A × B`. -/
theorem narrow_channel_refutes_decoder {A B V : Type}
    (enc : A → B → V) (p₁ p₂ : A × B)
    (hSplit : FiberSplit enc p₁ p₂) :
    ∀ dec : V → A × B, ¬ ZeroShotExact ⟨enc, dec⟩ := by
  intro dec hZero
  have h1 := hZero p₁.1 p₁.2
  have h2 := hZero p₂.1 p₂.2
  change dec (enc p₁.1 p₁.2) = (p₁.1, p₁.2) at h1
  change dec (enc p₂.1 p₂.2) = (p₂.1, p₂.2) at h2
  rw [hSplit.2] at h1
  have hEq : p₁ = p₂ := by
    cases p₁
    cases p₂
    exact h1.symm.trans h2
  exact hSplit.1 hEq

/-- Concrete `3 × 3` witness with `c = 4 < 9`: every encoder forces a `FiberSplit` collision
and refutes every receiver. -/
theorem narrow_channel_3x3_bottleneck_witness
    (enc : Fin 3 → Fin 3 → Fin 4) (dec : Fin 4 → Fin 3 × Fin 3) :
    ¬ ZeroShotExact ⟨enc, dec⟩ := by
  obtain ⟨p₁, p₂, hSplit⟩ :=
    narrow_channel_forces_fiber_split 3 3 4 (by decide) enc
  exact narrow_channel_refutes_decoder enc p₁ p₂ hSplit dec

/-! ## 4. Sweet-Spot Factorized Discrete Bottleneck (`X元` Compositional Emergence) -/

/-- Build `k` pairs `(⟨0, hm⟩, ⟨i, ...⟩)` for `i = 1 .. k` (pure recursion, zero axioms). -/
def starRowAux (m n : Nat) (hm : 0 < m) : (k : Nat) → k ≤ n → List (Fin m × Fin n)
  | 0, _ => []
  | 1, _ => []
  | k + 1, hk =>
    let tail := starRowAux m n hm k (Nat.le_trans (Nat.le_succ k) hk)
    (⟨0, hm⟩, ⟨k, hk⟩) :: tail

theorem starRowAux_length (m n : Nat) (hm : 0 < m) :
    ∀ (k : Nat) (hk : k ≤ n), (starRowAux m n hm k hk).length = k - 1
  | 0, _ => rfl
  | 1, _ => rfl
  | k + 2, hk => by
    change (starRowAux m n hm (k + 1) (Nat.le_trans (Nat.le_succ (k + 1)) hk)).length + 1 = (k + 2) - 1
    rw [starRowAux_length m n hm (k + 1) _]
    rfl

/-- Build `k` column pairs `(⟨i, ...⟩, ⟨0, hn⟩)` for `i = 0 .. k - 1` (pure recursion, zero axioms). -/
def starColAux (m n : Nat) (hn : 0 < n) : (k : Nat) → k ≤ m → List (Fin m × Fin n)
  | 0, _ => []
  | k + 1, hk =>
    (⟨k, hk⟩, ⟨0, hn⟩) :: starColAux m n hn k (Nat.le_trans (Nat.le_succ k) hk)

theorem starColAux_length (m n : Nat) (hn : 0 < n) :
    ∀ (k : Nat) (hk : k ≤ m), (starColAux m n hn k hk).length = k
  | 0, _ => rfl
  | k + 1, hk => by
    change (starColAux m n hn k (Nat.le_trans (Nat.le_succ k) hk)).length + 1 = k + 1
    rw [starColAux_length m n hn k _]

/-- Explicit minimal L-shaped spanning cover of `Fin m × Fin n` (`m, n ≥ 1`) with
`m + (n - 1) = m + n - 1` pairs. -/
def starSpanningList (m n : Nat) (hm : 0 < m) (hn : 0 < n) : List (Fin m × Fin n) :=
  starColAux m n hn m (Nat.le_refl m) ++ starRowAux m n hm n (Nat.le_refl n)

theorem starSpanningList_length (m n : Nat) (hm : 0 < m) (hn : 0 < n) :
    (starSpanningList m n hm hn).length + 1 = m + n := by
  unfold starSpanningList
  rw [myAppendLength, starColAux_length, starRowAux_length, Nat.add_assoc,
      mySubAddCancel n 1 hn]

/-- The L-shaped `m + n - 1` subset is a valid `SpanningCover` of `Fin m × Fin n`. -/
theorem star_train_spanning_cover (m n : Nat) (hm : 0 < m) (hn : 0 < n) :
    SpanningCover (fun a : Fin m => fun b : Fin n => b.val = 0 ∨ a.val = 0) where
  coverA _ := ⟨⟨0, hn⟩, Or.inl rfl⟩
  coverB _ := ⟨⟨0, hm⟩, Or.inr rfl⟩

/-- **Sweet-Spot Compositional Zero-Shot Generalization:**
Any factor-respecting sender–receiver `fc : FactorizedChannel A B V_A V_B` that achieves exact
reconstruction on ANY `SpanningCover` `Train` (`|m + n - 1|` pairs) uniquely achieves `100%`
zero-shot exactness on ALL pairs `(a, b) : A × B`. -/
theorem compositional_bottleneck_zero_shot_generalization
    {A B V_A V_B : Type}
    (fc : FactorizedChannel A B V_A V_B)
    (Train : A → B → Prop)
    (hCover : SpanningCover Train)
    (hFit : ExactOn fc.toReferential Train) :
    ZeroShotExact fc.toReferential := by
  intro a b
  obtain ⟨b', hb'⟩ := hCover.coverA a
  obtain ⟨a', ha'⟩ := hCover.coverB b
  have h1 := hFit a b' hb'
  have h2 := hFit a' b ha'
  change (fc.decA (fc.encA a), fc.decB (fc.encB b')) = (a, b') at h1
  change (fc.decA (fc.encA a'), fc.decB (fc.encB b)) = (a', b) at h2
  have hDecA : fc.decA (fc.encA a) = a := congrArg Prod.fst h1
  have hDecB : fc.decB (fc.encB b) = b := congrArg Prod.snd h2
  change (fc.decA (fc.encA a), fc.decB (fc.encB b)) = (a, b)
  rw [hDecA, hDecB]

/-- Pointwise uniqueness of factorized decoders on surjective discrete bottleneck slots:
if `encA` and `encB` are surjective, any two decoders fitting `Train` agree pointwise on
every message symbol `(u, v) : V_A × V_B`. -/
theorem compositional_bottleneck_unique_decoder
    {A B V_A V_B : Type}
    (encA : A → V_A) (encB : B → V_B)
    (decA₁ decA₂ : V_A → A) (decB₁ decB₂ : V_B → B)
    (Train : A → B → Prop)
    (hCover : SpanningCover Train)
    (hSurjA : ∀ u : V_A, ∃ a : A, encA a = u)
    (hSurjB : ∀ v : V_B, ∃ b : B, encB b = v)
    (hFit₁ : ExactOn (FactorizedChannel.toReferential ⟨encA, encB, decA₁, decB₁⟩) Train)
    (hFit₂ : ExactOn (FactorizedChannel.toReferential ⟨encA, encB, decA₂, decB₂⟩) Train) :
    (∀ u : V_A, decA₁ u = decA₂ u) ∧ (∀ v : V_B, decB₁ v = decB₂ v) := by
  have hZ₁ := compositional_bottleneck_zero_shot_generalization ⟨encA, encB, decA₁, decB₁⟩ Train hCover hFit₁
  have hZ₂ := compositional_bottleneck_zero_shot_generalization ⟨encA, encB, decA₂, decB₂⟩ Train hCover hFit₂
  constructor
  · intro u
    obtain ⟨a, rfl⟩ := hSurjA u
    obtain ⟨b, _⟩ := hCover.coverA a
    have e1 : decA₁ (encA a) = a := congrArg Prod.fst (hZ₁ a b)
    have e2 : decA₂ (encA a) = a := congrArg Prod.fst (hZ₂ a b)
    exact e1.trans e2.symm
  · intro v
    obtain ⟨b, rfl⟩ := hSurjB v
    obtain ⟨a, _⟩ := hCover.coverB b
    have e1 : decB₁ (encB b) = b := congrArg Prod.snd (hZ₁ a b)
    have e2 : decB₂ (encB b) = b := congrArg Prod.snd (hZ₂ a b)
    exact e1.trans e2.symm

/-- Two agents with internal latent representations `Z₁`, `Z₂` communicating through a shared
factorized discrete bottleneck `V_A × V_B`. -/
structure HeterogeneousAgents (A B Z₁ Z₂ V_A V_B : Type) where
  latent₁ : A → B → Z₁
  latent₂ : A → B → Z₂
  proj₁ : Z₁ → V_A × V_B
  proj₂ : Z₂ → V_A × V_B
  fc₁ : FactorizedChannel A B V_A V_B
  fc₂ : FactorizedChannel A B V_A V_B
  factored₁ : ∀ a b, proj₁ (latent₁ a b) = (fc₁.encA a, fc₁.encB b)
  factored₂ : ∀ a b, proj₂ (latent₂ a b) = (fc₂.encA a, fc₂.encB b)

/-- Pointwise alignment record for two heterogeneous agents across a discrete bottleneck. -/
structure HeterogeneousAlignmentAt {A B Z₁ Z₂ V_A V_B : Type}
    (ha : HeterogeneousAgents A B Z₁ Z₂ V_A V_B) (a : A) (b : B) : Prop where
  exact₁ : ha.fc₁.toReferential.decode (ha.proj₁ (ha.latent₁ a b)) = (a, b)
  exact₂ : ha.fc₂.toReferential.decode (ha.proj₂ (ha.latent₂ a b)) = (a, b)
  slotAAligned : ha.fc₁.decA (ha.proj₁ (ha.latent₁ a b)).1 = ha.fc₂.decA (ha.proj₂ (ha.latent₂ a b)).1
  slotBAligned : ha.fc₁.decB (ha.proj₁ (ha.latent₁ a b)).2 = ha.fc₂.decB (ha.proj₂ (ha.latent₂ a b)).2

/-- **Heterogeneous Internal-Dimension Alignment:**
Even when Agent 1 and Agent 2 live in distinct internal latent spaces (`Z₁`, `Z₂`, e.g., `d₁ ≠ d₂`),
if both factorize cleanly into the discrete bottleneck `V_A × V_B` and agree on a `SpanningCover`,
then for ALL `(a, b) : A × B` their decoded semantics align pointwise (`sem₁ = sem₂ = (a, b)`)
and their slot representations align across the bottleneck. -/
theorem heterogeneous_compositional_alignment
    {A B Z₁ Z₂ V_A V_B : Type}
    (ha : HeterogeneousAgents A B Z₁ Z₂ V_A V_B)
    (Train : A → B → Prop)
    (hCover : SpanningCover Train)
    (hFit₁ : ExactOn ha.fc₁.toReferential Train)
    (hFit₂ : ExactOn ha.fc₂.toReferential Train) :
    ∀ a b, HeterogeneousAlignmentAt ha a b := by
  have hZ₁ := compositional_bottleneck_zero_shot_generalization ha.fc₁ Train hCover hFit₁
  have hZ₂ := compositional_bottleneck_zero_shot_generalization ha.fc₂ Train hCover hFit₂
  intro a b
  have p1 : ha.fc₁.toReferential.decode (ha.proj₁ (ha.latent₁ a b)) = (a, b) := by
    rw [ha.factored₁ a b]
    exact hZ₁ a b
  have p2 : ha.fc₂.toReferential.decode (ha.proj₂ (ha.latent₂ a b)) = (a, b) := by
    rw [ha.factored₂ a b]
    exact hZ₂ a b
  have f1 : ha.fc₁.decA (ha.proj₁ (ha.latent₁ a b)).1 = a := congrArg Prod.fst p1
  have f2 : ha.fc₂.decA (ha.proj₂ (ha.latent₂ a b)).1 = a := congrArg Prod.fst p2
  have s1 : ha.fc₁.decB (ha.proj₁ (ha.latent₁ a b)).2 = b := congrArg Prod.snd p1
  have s2 : ha.fc₂.decB (ha.proj₂ (ha.latent₂ a b)).2 = b := congrArg Prod.snd p2
  exact ⟨p1, p2, f1.trans f2.symm, s1.trans s2.symm⟩

/-- Concrete cyclic shift `(x + k) % 4` on `Fin 4` via explicit structural cases (zero axioms). -/
def shift1Fin4 (x : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨2, by decide⟩
  | 2 => ⟨3, by decide⟩
  | _ => ⟨0, by decide⟩

def shift3Fin4 (x : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => ⟨3, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨1, by decide⟩
  | _ => ⟨2, by decide⟩

def shift2Fin4 (x : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => ⟨2, by decide⟩
  | 1 => ⟨3, by decide⟩
  | 2 => ⟨0, by decide⟩
  | _ => ⟨1, by decide⟩

theorem shift3_shift1_Fin4 (x : Fin 4) : shift3Fin4 (shift1Fin4 x) = x := by
  cases x with | mk v hv =>
    match v with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | n + 4 =>
      exact False.elim (Nat.not_lt_zero n (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
        (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv)))))

theorem shift2_shift2_Fin4 (x : Fin 4) : shift2Fin4 (shift2Fin4 x) = x := by
  cases x with | mk v hv =>
    match v with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | n + 4 =>
      exact False.elim (Nat.not_lt_zero n (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
        (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv)))))

/-- Concrete heterogeneous witness with internal dimensions `d₁ = 7 ≠ d₂ = 13` over
`A = Fin 4`, `B = Fin 4` (`16` meanings over `4 + 4 = 8` slot symbols, trained on `7` pairs). -/
def heterog7x13 : HeterogeneousAgents (Fin 4) (Fin 4) (Fin 7 → Fin 4) (Fin 13 → Fin 4) (Fin 4) (Fin 4) where
  latent₁ a b i :=
    match i.val with
    | 0 => a
    | 1 => b
    | _ => ⟨0, by decide⟩
  latent₂ a b i :=
    match i.val with
    | 0 => b
    | 1 => a
    | _ => ⟨1, by decide⟩
  proj₁ z := (z ⟨0, by decide⟩, z ⟨1, by decide⟩)
  proj₂ z := (shift1Fin4 (z ⟨1, by decide⟩), shift2Fin4 (z ⟨0, by decide⟩))
  fc₁ := {
    encA := fun a => a
    encB := fun b => b
    decA := fun u => u
    decB := fun v => v
  }
  fc₂ := {
    encA := shift1Fin4
    encB := shift2Fin4
    decA := shift3Fin4
    decB := shift2Fin4
  }
  factored₁ a b := rfl
  factored₂ a b := rfl

theorem heterogeneous_7_13_witness :
    (7 : Nat) ≠ 13 ∧ (∀ a b : Fin 4, HeterogeneousAlignmentAt heterog7x13 a b) := by
  constructor
  · decide
  · have hCover : SpanningCover (fun a : Fin 4 => fun b : Fin 4 => b.val = 0 ∨ a.val = 0) :=
      star_train_spanning_cover 4 4 (by decide) (by decide)
    have hFit₁ : ExactOn heterog7x13.fc₁.toReferential
        (fun a : Fin 4 => fun b : Fin 4 => b.val = 0 ∨ a.val = 0) := by
      intro a b _
      rfl
    have hFit₂ : ExactOn heterog7x13.fc₂.toReferential
        (fun a : Fin 4 => fun b : Fin 4 => b.val = 0 ∨ a.val = 0) := by
      intro a b _
      apply Prod.ext
      · exact shift3_shift1_Fin4 a
      · exact shift2_shift2_Fin4 b
    exact heterogeneous_compositional_alignment heterog7x13
      (fun a : Fin 4 => fun b : Fin 4 => b.val = 0 ∨ a.val = 0) hCover hFit₁ hFit₂

/-! ## 5. Misaligned Factorization & Finite-Cover Boundary (`验 ⊭`) -/

/-- **Misaligned Factorization Wall:** if a sender fits `Train` with a factor-respecting
receiver `(decA, decB)` yet its slot 1 aliases two distinct attributes across objects
(`(enc a₁ b₁).1 = (enc a₂ b₂).1` with `a₁ ≠ a₂`), then zero-shot decoding MUST fail. -/
theorem misaligned_factor_split_fails
    {A B V_A V_B : Type}
    (enc : A → B → V_A × V_B)
    (decA : V_A → A) (decB : V_B → B)
    (a₁ a₂ : A) (b₁ b₂ : B)
    (hNeqA : a₁ ≠ a₂)
    (hSlot1Alias : (enc a₁ b₁).1 = (enc a₂ b₂).1) :
    ¬ ZeroShotExact ⟨enc, fun msg => (decA msg.1, decB msg.2)⟩ := by
  intro hZero
  have h1 : decA (enc a₁ b₁).1 = a₁ := congrArg Prod.fst (hZero a₁ b₁)
  have h2 : decA (enc a₂ b₂).1 = a₂ := congrArg Prod.fst (hZero a₂ b₂)
  rw [hSlot1Alias] at h1
  exact hNeqA (h1.symm.trans h2)

/-- Concrete `3 × 3` misaligned diagonal split via explicit `Fin 3` addition (zero axioms):
`slot1 (a, b) = (a + b) mod 3`, `slot2 (a, b) = b`. It fits all pairs `(a, 0)` when
`decA(u) = u` and `decB(v) = v`, yet fails on `(1, 1)` because `slot1(1, 1) = slot1(2, 0)`. -/
def addMod3 (a b : Fin 3) : Fin 3 :=
  match a.val with
  | 0 => b
  | 1 =>
    match b.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ =>
    match b.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩

def misalignedEnc3x3 (a b : Fin 3) : Fin 3 × Fin 3 :=
  (addMod3 a b, b)

theorem addMod3_zero_right (a b : Fin 3) (hb : b.val = 0) : addMod3 a b = a := by
  have hb0 : b = ⟨0, by decide⟩ := Fin.ext hb
  rw [hb0]
  cases a with | mk av hav =>
    match av with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | n + 3 =>
      exact False.elim (Nat.not_lt_zero n
        (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hav))))

theorem misaligned_3x3_witness :
    ExactOn ⟨misalignedEnc3x3, fun msg => msg⟩ (fun a b : Fin 3 => a.val < 3 ∧ b.val = 0) ∧
      ¬ ZeroShotExact ⟨misalignedEnc3x3, fun msg => msg⟩ := by
  constructor
  · intro a b hab
    unfold misalignedEnc3x3
    apply Prod.ext
    · exact addMod3_zero_right a b hab.2
    · rfl
  · refine misaligned_factor_split_fails misalignedEnc3x3 (fun u => u) (fun v => v)
      ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ?_ rfl
    intro hEq
    have hv : (1 : Nat) = 2 := congrArg Fin.val hEq
    exact Nat.noConfusion (Nat.succ.inj hv)

/-- **Finite-Cover Undecidedness Outside Premise (`验 ⊭`):**
Given any finite training mask `inTrain : A → B → Bool`, any reference `ReferentialChannel`
`ch₀` exact on all of `A × B`, a held-out pair `(a₀, b₀)` with `inTrain a₀ b₀ = false`, and an
alternative pair `(a₁, b₁) ≠ (a₀, b₀)`, there exists a rival channel `ch₁` that is
observationally identical to `ch₀` (identical messages and identical exact decoding) on EVERY
training pair in `inTrain`, yet decodes `(a₀, b₀)` to `(a₁, b₁) ≠ (a₀, b₀)`.
Hence passing any finite cover never certifies the factorized-world premise off-cover. -/
def rivalOffCoverChannel
    {A B V : Type}
    (decA_eq : A → A → Bool) (decB_eq : B → B → Bool)
    (ch₀ : ReferentialChannel A B V)
    (a₀ a₁ : A) (b₀ b₁ : B) : ReferentialChannel A B V where
  encode a b :=
    match decA_eq a a₀ with
    | true =>
      match decB_eq b b₀ with
      | true => ch₀.encode a₁ b₁
      | false => ch₀.encode a b
    | false => ch₀.encode a b
  decode := ch₀.decode

theorem finite_cover_undecided_outside_premise
    {A B V : Type}
    (eqA : A → A → Bool) (eqB : B → B → Bool)
    (hEqA : ∀ x y, eqA x y = true → x = y)
    (hEqB : ∀ x y, eqB x y = true → x = y)
    (hReflA : ∀ x, eqA x x = true)
    (hReflB : ∀ x, eqB x x = true)
    (ch₀ : ReferentialChannel A B V)
    (hExact₀ : ZeroShotExact ch₀)
    (inTrain : A → B → Bool)
    (a₀ a₁ : A) (b₀ b₁ : B)
    (hNovel : inTrain a₀ b₀ = false)
    (hNeq : (a₁, b₁) ≠ (a₀, b₀)) :
    (∀ a b, inTrain a b = true →
      (rivalOffCoverChannel eqA eqB ch₀ a₀ a₁ b₀ b₁).encode a b = ch₀.encode a b ∧
      (rivalOffCoverChannel eqA eqB ch₀ a₀ a₁ b₀ b₁).decode
        ((rivalOffCoverChannel eqA eqB ch₀ a₀ a₁ b₀ b₁).encode a b) = (a, b)) ∧
    ¬ ZeroShotExact (rivalOffCoverChannel eqA eqB ch₀ a₀ a₁ b₀ b₁) := by
  let ch₁ := rivalOffCoverChannel eqA eqB ch₀ a₀ a₁ b₀ b₁
  constructor
  · intro a b hTr
    cases hA : eqA a a₀ with
    | false =>
      have hEnc : ch₁.encode a b = ch₀.encode a b := by
        dsimp [ch₁, rivalOffCoverChannel]
        rw [hA]
      refine ⟨hEnc, ?_⟩
      dsimp [ch₁, rivalOffCoverChannel]
      rw [hA]
      exact hExact₀ a b
    | true =>
      cases hB : eqB b b₀ with
      | false =>
        have hEnc : ch₁.encode a b = ch₀.encode a b := by
          dsimp [ch₁, rivalOffCoverChannel]
          rw [hA, hB]
        refine ⟨hEnc, ?_⟩
        dsimp [ch₁, rivalOffCoverChannel]
        rw [hA, hB]
        exact hExact₀ a b
      | true =>
        have ha : a = a₀ := hEqA a a₀ hA
        have hb : b = b₀ := hEqB b b₀ hB
        subst ha; subst hb
        rw [hTr] at hNovel
        cases hNovel
  · intro hZero₁
    have hAt := hZero₁ a₀ b₀
    dsimp [ch₁, rivalOffCoverChannel] at hAt
    rw [hReflA a₀, hReflB b₀] at hAt
    dsimp only at hAt
    rw [hExact₀ a₁ b₁] at hAt
    exact hNeq hAt

end LanguageEmergenceGrounding.CompositionalBottleneck
