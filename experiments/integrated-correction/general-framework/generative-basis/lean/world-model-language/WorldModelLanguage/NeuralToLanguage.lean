import WorldModelLanguage.MetaPolarity

/-!
# Neural-to-Language Condensation Bridge (`X → X元`)

AI-written zero-axiom (`import Init`-backed via `WorldModelLanguage.MetaPolarity`, `[]` axiom profile,
`0` `sorry`) formalization of the `Neural → Language` leg of `World ↔ Neural ↔ Language`:

1. **Part 1 — Superposition-to-Symbol Condensation (`X → X元`):**
   - Finite-dimensional `Int` activation vectors `Vec d := Fin d → Int`, coherent dictionaries
     `IsCoherentDict`, and linear superposition `superpose D a := ∑ j, a j • D j`.
   - `coherent_sparse_recovers_masks`: bounded interference `2 * δ < S * tau` yields exact
     active feature recovery (`symReadout D tau S (superpose D a) i = true ↔ tau ≤ a i`).
   - `symbol_condense_exact_iff_fiberClosed`: exact decoder soundness-completeness iff
     `Closed (FiberRel sym) WorldViable`.
   - `coherent_sparse_package_sound` & `intersubjective_symbol_alignment`: lossless packaging
     into `SymCode M` with zero `FiberSplit`, shared identically across distinct substrates
     `D₁ : Fin M → Vec d₁` and `D₂ : Fin M → Vec d₂` (`coherent_sparse_nonvacuous_witness`,
     `intersubjective_alignment_witness`).
2. **Part 2 — Aliasing Obstruction Witness (`M > d` Superposition Collapse):**
   - Concrete `d = 2, M = 3` coherent dictionary `aliasDict` (`S = 25, μ = 15`), where viable
     `![6, 0, 0]` and distractor `![0, 5, 5]` collapse to the identical vector `![30, 0]`
     (`aliasing_same_activation`) and force a universal `FiberSplit` across every downstream
     symbolizer (`aliasing_forces_fiberSplit`).
3. **Part 3 — Dual-Timescale Concept Birth & Over-Fragmentation Wall:**
   - Fast-inference × slow-dictionary-expansion dynamics (`ConceptState`, `conceptProc`,
     `fastOnlyProc`).
   - `coarse_symbol_fast_inference_drains` vs `flow_tension_triggers_symbol_birth`, plus
     unbounded reserve breach `over_fragmentation_breaches_reserve_wall`.
4. **Part 4 — Honest Boundaries (`验 ⊭` and `独 ⊭`):**
   - `finite_prefix_undecided_aliasing` (`验 ⊭`): passing `N` probes never rules out aliasing at `N`.
   - `condensation_eval_indep` (`独 ⊭`): mechanistic condensation viability (`CondenseViable`)
     is `ParamIndep` of evaluative orientation and never entails `Unrestricted`.

Scope note: models discrete finite-dimensional `Int` vectors and two-timescale `Nat`/`Bool` traces;
continuous measure spaces, infinite-dimensional embeddings, and empirical LLM semantics lie outside.
-/

namespace WorldModelLanguage.NeuralToLanguage

open WorldModelLanguage.MetaPolarity

/-! ## Part 0: Zero-Axiom `Int` Order & Algebra Bridge Helpers -/

theorem nat_le_antisymm : ∀ {a b : Nat}, a ≤ b → b ≤ a → a = b
  | 0, 0, _, _ => rfl
  | _ + 1, 0, h, _ => absurd h (Nat.not_succ_le_zero _)
  | 0, _ + 1, _, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, h1, h2 =>
    congrArg Nat.succ (nat_le_antisymm (Nat.le_of_succ_le_succ h1) (Nat.le_of_succ_le_succ h2))

theorem int_nonneg_add : ∀ {x y : Int}, x.NonNeg → y.NonNeg → (x + y).NonNeg
  | Int.ofNat m, Int.ofNat n, _, _ => Int.NonNeg.mk (m + n)

theorem int_nonneg_ofNat_mul (k : Nat) : ∀ {x : Int}, x.NonNeg → (Int.ofNat k * x).NonNeg
  | Int.ofNat m, _ => Int.NonNeg.mk (k * m)

theorem int_le_refl (x : Int) : x ≤ x := by
  change (x + -x).NonNeg
  rw [int_add_right_neg]
  exact Int.NonNeg.mk 0

theorem int_le_trans {a b c : Int} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  change (b - a).NonNeg at hab
  change (c - b).NonNeg at hbc
  change (c - a).NonNeg
  have hAdd : (b - a) + (c - b) = c - a := by
    change (b + -a) + (c + -b) = c + -a
    rw [int_add_comm b (-a), int_add_assoc (-a) b (c + -b), int_add_comm c (-b),
      ← int_add_assoc b (-b) c, int_add_right_neg, int_zero_add, int_add_comm (-a) c]
  rw [← hAdd]
  exact int_nonneg_add hab hbc

theorem int_le_antisymm {a b : Int} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  change (b - a).NonNeg at h1
  change (a - b).NonNeg at h2
  rw [int_sub_eq_subNatNat] at h1 h2
  have hL1 := subNatNat_nonneg_to_le h1
  have hL2 := subNatNat_nonneg_to_le h2
  have hSumEq : intNeg b + intPos a = intPos b + intNeg a :=
    nat_le_antisymm hL1 (by rw [Nat.add_comm (intPos b) (intNeg a), Nat.add_comm (intNeg b) (intPos a)]; exact hL2)
  have h0 : b - a = 0 := by
    rw [int_sub_eq_subNatNat, hSumEq, subNatNat_of_ge (Nat.le_refl _), Nat.sub_self]
    rfl
  have hEq : a + (b - a) = b := by
    change a + (b + -a) = b
    rw [int_add_comm b (-a), ← int_add_assoc a (-a) b, int_add_right_neg, int_zero_add]
  rw [h0, int_add_zero] at hEq
  exact hEq

theorem int_lt_irrefl (a : Int) : ¬ a < a := by
  intro h
  change (a - (a + 1)).NonNeg at h
  rw [int_sub_eq_subNatNat] at h
  have hLe := subNatNat_nonneg_to_le h
  have hA1 : intPos (a + 1) + intNeg a = intNeg (a + 1) + intPos a + 1 := by
    cases a with
    | ofNat n =>
      change intPos (Int.ofNat (n + 1)) + 0 = intNeg (Int.ofNat (n + 1)) + n + 1
      dsimp only [intPos, intNeg]
      rw [Nat.add_zero, Nat.zero_add]
    | negSucc n =>
      cases n with
      | zero => rfl
      | succ k =>
        change intPos (Int.negSucc k) + (k + 2) = intNeg (Int.negSucc k) + 0 + 1
        change 0 + (k + 2) = (k + 1) + 0 + 1
        rw [Nat.zero_add, Nat.add_zero]
  rw [Nat.add_comm (intNeg a) (intPos (a + 1)), hA1, Nat.add_comm (intPos a) (intNeg (a + 1))] at hLe
  exact Nat.not_succ_le_self _ hLe

theorem int_lt_of_le_of_lt {a b c : Int} (hab : a ≤ b) (hbc : b < c) : a < c := by
  have h1 : a + 1 ≤ b + 1 := by
    change ((b + 1) - (a + 1)).NonNeg
    have hEq : (b + 1) - (a + 1) = b - a := by
      change (b + 1) + -(a + 1) = b + -a
      have h10 : (1 : Int) + (-1 : Int) = 0 := rfl
      rw [int_neg_add, int_add_comm (-a) (-1), int_add_assoc b 1 (-1 + -a),
        ← int_add_assoc 1 (-1) (-a), h10, int_zero_add]
    rw [hEq]
    exact hab
  exact int_le_trans h1 hbc

theorem int_le_of_lt {a b : Int} (h : a < b) : a ≤ b := by
  have h1 : a ≤ a + 1 := by
    change ((a + 1) - a).NonNeg
    have hEq : (a + 1) - a = 1 := by
      change (a + 1) + -a = 1
      rw [int_add_comm a 1, int_add_assoc 1 a (-a), int_add_right_neg, int_add_zero]
    rw [hEq]
    exact Int.NonNeg.mk 1
  exact int_le_trans h1 h

theorem int_add_le_add {a b c d : Int} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  change (b - a).NonNeg at hab
  change (d - c).NonNeg at hcd
  change ((b + d) - (a + c)).NonNeg
  have hEq : (b - a) + (d - c) = (b + d) - (a + c) := by
    change (b + -a) + (d + -c) = (b + d) + -(a + c)
    rw [int_neg_add, int_add_assoc b (-a) (d + -c), ← int_add_assoc (-a) d (-c),
      int_add_comm (-a) d, int_add_assoc d (-a) (-c), ← int_add_assoc b d (-a + -c)]
  rw [← hEq]
  exact int_nonneg_add hab hcd

theorem int_add_le_add_right {a b : Int} (h : a ≤ b) (c : Int) : a + c ≤ b + c :=
  int_add_le_add h (int_le_refl c)

theorem int_add_le_add_left {a b : Int} (h : a ≤ b) (c : Int) : c + a ≤ c + b :=
  int_add_le_add (int_le_refl c) h

theorem int_neg_le_neg {a b : Int} (h : a ≤ b) : -b ≤ -a := by
  change (-a - -b).NonNeg
  have hEq : -a - -b = b - a := by
    change -a + -(-b) = b + -a
    rw [Int.neg_neg, int_add_comm]
  rw [hEq]
  exact h

theorem int_sub_add_cancel (a b : Int) : a - b + b = a := by
  change a + -b + b = a
  rw [int_add_assoc, int_add_comm (-b) b, int_add_right_neg, int_add_zero]

theorem int_add_sub_cancel (a b : Int) : a + b - b = a := by
  change a + b + -b = a
  rw [int_add_assoc, int_add_right_neg, int_add_zero]

theorem int_sub_le_sub_right {a b : Int} (h : a ≤ b) (c : Int) : a - c ≤ b - c :=
  int_add_le_add_right h (-c)

theorem int_sub_nonneg_of_le {a b : Int} (h : a ≤ b) : 0 ≤ b - a := by
  have h0 : b - a - 0 = b - a := by
    change b + -a + -(0 : Int) = b + -a
    have hNeg0 : -(0 : Int) = 0 := rfl
    rw [hNeg0, int_add_zero]
  change (b - a - 0).NonNeg
  rw [h0]
  exact h

theorem int_add_sub_assoc (a b c : Int) : a + b - c = a + (b - c) := by
  change (a + b) + -c = a + (b + -c)
  exact int_add_assoc a b (-c)

theorem int_mul_zero (x : Int) : x * 0 = 0 := by
  rw [int_mul_comm]
  cases x with
  | ofNat n => change Int.ofNat (0 * n) = 0; rw [Nat.zero_mul]; rfl
  | negSucc n => change Int.negOfNat (0 * (n + 1)) = 0; rw [Nat.zero_mul]; rfl

theorem int_mul_sub (x y z : Int) : x * (y - z) = x * y - x * z := by
  change x * (y + -z) = x * y + -(x * z)
  rw [int_mul_add, int_mul_comm x (-z), int_neg_mul, int_mul_comm z x]

theorem int_mul_neg (x y : Int) : x * (-y) = -(x * y) := by
  rw [int_mul_comm, int_neg_mul, int_mul_comm]

theorem int_mul_assoc (x y z : Int) : (x * y) * z = x * (y * z) := by
  have hOfNat : ∀ (k m : Nat) (w : Int), (Int.ofNat k * Int.ofNat m) * w = Int.ofNat k * (Int.ofNat m * w) := by
    intro k m w
    have hProd : Int.ofNat k * Int.ofNat m = Int.ofNat (k * m) := rfl
    rw [hProd, ← subNatNat_pos_neg w, int_ofNat_mul_subNatNat, int_ofNat_mul_subNatNat,
      int_ofNat_mul_subNatNat, nat_mul_assoc k m _, nat_mul_assoc k m _]
  cases x with
  | ofNat k =>
    cases y with
    | ofNat m => exact hOfNat k m z
    | negSucc m =>
      have hNeg : Int.negSucc m = -(Int.ofNat (m + 1)) := rfl
      rw [hNeg, int_mul_neg, int_neg_mul, hOfNat k (m + 1) z, int_neg_mul, int_mul_neg]
  | negSucc k =>
    have hNegK : Int.negSucc k = -(Int.ofNat (k + 1)) := rfl
    rw [hNegK, int_neg_mul, int_neg_mul, int_neg_mul]
    apply congrArg Neg.neg
    cases y with
    | ofNat m => exact hOfNat (k + 1) m z
    | negSucc m =>
      have hNegM : Int.negSucc m = -(Int.ofNat (m + 1)) := rfl
      rw [hNegM, int_mul_neg, int_neg_mul, hOfNat (k + 1) (m + 1) z, int_neg_mul, int_mul_neg]

theorem int_mul_le_mul_of_nonneg_left {a b c : Int} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  change (b - a).NonNeg at h
  change (c - 0).NonNeg at hc
  have hNeg0 : -(0 : Int) = 0 := rfl
  have hc0 : c - 0 = c := by change c + -(0 : Int) = c; rw [hNeg0, int_add_zero]
  rw [hc0] at hc
  cases c with
  | negSucc _ => cases hc
  | ofNat k =>
    change (Int.ofNat k * b - Int.ofNat k * a).NonNeg
    rw [← int_mul_sub]
    exact int_nonneg_ofNat_mul k h

theorem int_mul_le_mul_of_nonneg_right {a b c : Int} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [int_mul_comm a c, int_mul_comm b c]
  exact int_mul_le_mul_of_nonneg_left h hc

/-! ## Part 1: Superposition-to-Symbol Condensation (`X → X元`) -/

abbrev Vec (d : Nat) : Type := Fin d → Int
abbrev SymCode (M : Nat) : Type := Fin M → Bool

def sumIdx : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + sumIdx n (fun i => f i.succ)

theorem sumIdx_congr : ∀ (n : Nat) {f g : Fin n → Int},
    (∀ i, f i = g i) → sumIdx n f = sumIdx n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    show f ⟨0, Nat.zero_lt_succ n⟩ + sumIdx n (fun i => f i.succ) =
      g ⟨0, Nat.zero_lt_succ n⟩ + sumIdx n (fun i => g i.succ)
    rw [h ⟨0, Nat.zero_lt_succ n⟩, sumIdx_congr n (fun i => h i.succ)]

theorem sumIdx_add : ∀ (n : Nat) (f g : Fin n → Int),
    sumIdx n (fun i => f i + g i) = sumIdx n f + sumIdx n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    show (f ⟨0, Nat.zero_lt_succ n⟩ + g ⟨0, Nat.zero_lt_succ n⟩) +
        sumIdx n (fun i => f i.succ + g i.succ) =
      (f ⟨0, Nat.zero_lt_succ n⟩ + sumIdx n (fun i => f i.succ)) +
        (g ⟨0, Nat.zero_lt_succ n⟩ + sumIdx n (fun i => g i.succ))
    rw [sumIdx_add n (fun i => f i.succ) (fun i => g i.succ)]
    rw [int_add_assoc, int_add_assoc]
    apply congrArg (Int.add _)
    rw [← int_add_assoc (g _), int_add_comm (g _) (sumIdx n _), int_add_assoc]

theorem sumIdx_neg : ∀ (n : Nat) (f : Fin n → Int),
    -(sumIdx n f) = sumIdx n (fun i => -(f i))
  | 0, _ => rfl
  | n + 1, f => by
    show -(f ⟨0, Nat.zero_lt_succ n⟩ + sumIdx n (fun i => f i.succ)) =
      -(f ⟨0, Nat.zero_lt_succ n⟩) + sumIdx n (fun i => -(f i.succ))
    rw [int_neg_add, sumIdx_neg n (fun i => f i.succ)]

theorem sumIdx_mul_left : ∀ (n : Nat) (c : Int) (f : Fin n → Int),
    sumIdx n (fun i => c * f i) = c * sumIdx n f
  | 0, c, _ => (int_mul_zero c).symm
  | n + 1, c, f => by
    show c * f ⟨0, Nat.zero_lt_succ n⟩ + sumIdx n (fun i => c * f i.succ) =
      c * (f ⟨0, Nat.zero_lt_succ n⟩ + sumIdx n (fun i => f i.succ))
    rw [sumIdx_mul_left n c (fun i => f i.succ), int_mul_add]

theorem sumIdx_comm : ∀ (m n : Nat) (f : Fin m → Fin n → Int),
    sumIdx m (fun i => sumIdx n (fun j => f i j)) =
    sumIdx n (fun j => sumIdx m (fun i => f i j))
  | 0, n, f => by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h0 : (0 : Int) = sumIdx n (fun j => sumIdx 0 (fun i => f i j.succ)) :=
        ih (fun i j => f i j.succ)
      show (0 : Int) = 0 + sumIdx n (fun j => sumIdx 0 (fun i => f i j.succ))
      rw [← h0, int_zero_add]
  | m + 1, n, f => by
    show sumIdx n (fun j => f ⟨0, Nat.zero_lt_succ m⟩ j) +
        sumIdx m (fun i => sumIdx n (fun j => f i.succ j)) =
      sumIdx n (fun j => f ⟨0, Nat.zero_lt_succ m⟩ j + sumIdx m (fun i => f i.succ j))
    rw [sumIdx_comm m n (fun i j => f i.succ j), ← sumIdx_add]

theorem sumIdx_le_sumIdx : ∀ (n : Nat) {f g : Fin n → Int},
    (∀ i, f i ≤ g i) → sumIdx n f ≤ sumIdx n g
  | 0, _, _, _ => int_le_refl 0
  | n + 1, _, _, h =>
    int_add_le_add (h ⟨0, Nat.zero_lt_succ n⟩) (sumIdx_le_sumIdx n (fun i => h i.succ))

def dot {d : Nat} (u v : Vec d) : Int :=
  sumIdx d (fun k => u k * v k)

def superpose {M d : Nat} (D : Fin M → Vec d) (a : Fin M → Int) : Vec d :=
  fun k => sumIdx M (fun j => a j * D j k)

theorem dot_superpose {M d : Nat} (D : Fin M → Vec d) (u : Vec d) (a : Fin M → Int) :
    dot u (superpose D a) = sumIdx M (fun j => a j * dot u (D j)) := by
  unfold dot superpose
  have h1 : sumIdx d (fun k => u k * sumIdx M (fun j => a j * D j k)) =
      sumIdx d (fun k => sumIdx M (fun j => u k * (a j * D j k))) :=
    sumIdx_congr d (fun k => (sumIdx_mul_left M (u k) (fun j => a j * D j k)).symm)
  rw [h1, sumIdx_comm d M]
  apply sumIdx_congr M
  intro j
  have h2 : sumIdx d (fun k => u k * (a j * D j k)) =
      sumIdx d (fun k => a j * (u k * D j k)) := by
    apply sumIdx_congr d
    intro k
    rw [← int_mul_assoc, int_mul_comm (u k) (a j), int_mul_assoc]
  rw [h2, sumIdx_mul_left]

def offDiagTerm {M : Nat} (i : Fin M) (f : Fin M → Int) (j : Fin M) : Int :=
  cond (Nat.beq j.val i.val) 0 (f j)

theorem sumIdx_split_at : ∀ (M : Nat) (i : Fin M) (f : Fin M → Int),
    sumIdx M f = f i + sumIdx M (offDiagTerm i f)
  | 0, i, _ => Fin.elim0 i
  | M + 1, ⟨0, _⟩, f => by
    show f ⟨0, Nat.zero_lt_succ M⟩ + sumIdx M (fun j => f j.succ) =
      f ⟨0, Nat.zero_lt_succ M⟩ + (0 + sumIdx M (fun j => offDiagTerm ⟨0, Nat.zero_lt_succ M⟩ f j.succ))
    rw [int_zero_add]
    apply congrArg (Int.add _)
    apply sumIdx_congr M
    intro _
    rfl
  | M + 1, ⟨k + 1, hk⟩, f => by
    have hk' : k < M := Nat.lt_of_succ_lt_succ hk
    have ih := sumIdx_split_at M ⟨k, hk'⟩ (fun j => f j.succ)
    have hOffEq : sumIdx M (fun j => offDiagTerm ⟨k + 1, hk⟩ f j.succ) =
        sumIdx M (offDiagTerm ⟨k, hk'⟩ (fun j => f j.succ)) :=
      sumIdx_congr M (fun _ => rfl)
    show f ⟨0, Nat.zero_lt_succ M⟩ + sumIdx M (fun j => f j.succ) =
      f ⟨k + 1, hk⟩ + (f ⟨0, Nat.zero_lt_succ M⟩ + sumIdx M (fun j => offDiagTerm ⟨k + 1, hk⟩ f j.succ))
    rw [ih, hOffEq]
    change f ⟨0, Nat.zero_lt_succ M⟩ + (f ⟨k + 1, hk⟩ +
        sumIdx M (offDiagTerm ⟨k, hk'⟩ (fun j => f j.succ))) =
      f ⟨k + 1, hk⟩ + (f ⟨0, Nat.zero_lt_succ M⟩ + sumIdx M (offDiagTerm ⟨k, hk'⟩ (fun j => f j.succ)))
    rw [← int_add_assoc (f ⟨0, _⟩), int_add_comm (f ⟨0, _⟩) (f ⟨k + 1, hk⟩), int_add_assoc]

def absZ (x : Int) : Int := Int.ofNat x.natAbs

theorem absZ_nonneg (x : Int) : 0 ≤ absZ x := Int.NonNeg.mk x.natAbs

theorem le_absZ : ∀ x : Int, x ≤ absZ x
  | .ofNat n => int_le_refl (Int.ofNat n)
  | .negSucc n => Int.NonNeg.mk ((n + 1) + (n + 1))

theorem neg_le_absZ : ∀ x : Int, -x ≤ absZ x
  | .ofNat n => by
    change (Int.ofNat n + -(-Int.ofNat n)).NonNeg
    rw [Int.neg_neg]
    exact Int.NonNeg.mk (n + n)
  | .negSucc n => int_le_refl (Int.ofNat (n + 1))

theorem absZ_mul (a b : Int) : absZ (a * b) = absZ a * absZ b := by
  unfold absZ
  rw [int_natAbs_mul]
  rfl

theorem mul_abs_bound {a b μ : Int} (hb : absZ b ≤ μ) :
    a * b ≤ absZ a * μ ∧ -(a * b) ≤ absZ a * μ := by
  have h1 : a * b ≤ absZ (a * b) := le_absZ (a * b)
  have h2 : -(a * b) ≤ absZ (a * b) := neg_le_absZ (a * b)
  have hMul : absZ a * absZ b ≤ absZ a * μ :=
    int_mul_le_mul_of_nonneg_left hb (absZ_nonneg a)
  rw [absZ_mul] at h1 h2
  exact ⟨int_le_trans h1 hMul, int_le_trans h2 hMul⟩

structure IsCoherentDict {M d : Nat} (D : Fin M → Vec d) (S μ : Int) : Prop where
  pos_diag : 0 < S
  diag_eq : ∀ i : Fin M, dot (D i) (D i) = S
  off_bound : ∀ i j : Fin M, i.val ≠ j.val → absZ (dot (D i) (D j)) ≤ μ

def offTargetMass {M : Nat} (a : Fin M → Int) (i : Fin M) : Int :=
  sumIdx M (offDiagTerm i (fun j => absZ (a j)))

theorem nat_beq_refl : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => nat_beq_refl n

theorem interference_bound {M d : Nat} {D : Fin M → Vec d} {S μ : Int}
    (hCoh : IsCoherentDict D S μ) (a : Fin M → Int) (i : Fin M) :
    dot (D i) (superpose D a) - a i * S ≤ μ * offTargetMass a i ∧
    -(dot (D i) (superpose D a) - a i * S) ≤ μ * offTargetMass a i := by
  rw [dot_superpose, sumIdx_split_at M i (fun j => a j * dot (D i) (D j)), hCoh.diag_eq i]
  have hSub : a i * S + sumIdx M (offDiagTerm i (fun j => a j * dot (D i) (D j))) - a i * S =
      sumIdx M (offDiagTerm i (fun j => a j * dot (D i) (D j))) := by
    rw [int_add_comm (a i * S), int_add_sub_cancel]
  rw [hSub]
  have hPosTerm : ∀ j : Fin M,
      offDiagTerm i (fun j => a j * dot (D i) (D j)) j ≤
      μ * offDiagTerm i (fun j => absZ (a j)) j := by
    intro j
    unfold offDiagTerm
    cases hEq : Nat.beq j.val i.val
    · have hNe : i.val ≠ j.val := fun h => by
        have hTrue : Nat.beq j.val i.val = true := by
          rw [h]
          exact nat_beq_refl j.val
        exact Bool.noConfusion (hEq.symm.trans hTrue)
      dsimp only [cond]
      have hB := (mul_abs_bound (hCoh.off_bound i j hNe) (a := a j)).1
      rw [int_mul_comm (absZ (a j)) μ] at hB
      exact hB
    · dsimp only [cond]
      rw [int_mul_zero]
      exact int_le_refl 0
  have hNegTerm : ∀ j : Fin M,
      -(offDiagTerm i (fun j => a j * dot (D i) (D j)) j) ≤
      μ * offDiagTerm i (fun j => absZ (a j)) j := by
    intro j
    unfold offDiagTerm
    cases hEq : Nat.beq j.val i.val
    · have hNe : i.val ≠ j.val := fun h => by
        have hTrue : Nat.beq j.val i.val = true := by
          rw [h]
          exact nat_beq_refl j.val
        exact Bool.noConfusion (hEq.symm.trans hTrue)
      dsimp only [cond]
      have hB := (mul_abs_bound (hCoh.off_bound i j hNe) (a := a j)).2
      rw [int_mul_comm (absZ (a j)) μ] at hB
      exact hB
    · dsimp only [cond]
      rw [(rfl : -(0 : Int) = 0), int_mul_zero]
      exact int_le_refl 0
  unfold offTargetMass
  rw [← sumIdx_mul_left]
  refine ⟨sumIdx_le_sumIdx M hPosTerm, ?_⟩
  rw [sumIdx_neg]
  exact sumIdx_le_sumIdx M hNegTerm

def symReadout {M d : Nat} (D : Fin M → Vec d) (tau S : Int) (v : Vec d) : SymCode M :=
  fun i => intBle (S * tau) (2 * dot (D i) v)

theorem coherent_sparse_recovers_masks {M d : Nat} {D : Fin M → Vec d} {S μ tau δ : Int}
    (hCoh : IsCoherentDict D S μ)
    (a : Fin M → Int)
    (hDich : ∀ i, a i = 0 ∨ tau ≤ a i)
    (hInt : ∀ i, μ * offTargetMass a i ≤ δ)
    (hMargin : 2 * δ < S * tau) :
    ∀ i : Fin M, symReadout D tau S (superpose D a) i = true ↔ tau ≤ a i := by
  intro i
  unfold symReadout
  have hB := interference_bound hCoh a i
  have hUp : dot (D i) (superpose D a) ≤ a i * S + δ := by
    have h1 : dot (D i) (superpose D a) - a i * S ≤ δ := int_le_trans hB.1 (hInt i)
    have h2 := int_add_le_add_right h1 (a i * S)
    rw [int_sub_add_cancel, int_add_comm δ (a i * S)] at h2
    exact h2
  have hLo : a i * S - δ ≤ dot (D i) (superpose D a) := by
    have h1 : -(dot (D i) (superpose D a) - a i * S) ≤ δ := int_le_trans hB.2 (hInt i)
    have h2 : -δ ≤ dot (D i) (superpose D a) - a i * S := by
      have hNeg := int_neg_le_neg h1
      rw [Int.neg_neg] at hNeg
      exact hNeg
    have h3 := int_add_le_add_right h2 (a i * S)
    rw [int_sub_add_cancel, int_add_comm (-δ) (a i * S)] at h3
    exact h3
  constructor
  · intro hBle
    have hGe : S * tau ≤ 2 * dot (D i) (superpose D a) := intBle_to_le hBle
    cases hDich i with
    | inl hZero =>
      rw [hZero, int_mul_comm 0 S, int_mul_zero, int_zero_add] at hUp
      have hTwo : 2 * dot (D i) (superpose D a) ≤ 2 * δ :=
        int_mul_le_mul_of_nonneg_left hUp (Int.NonNeg.mk 2)
      have hBad : S * tau ≤ 2 * δ := int_le_trans hGe hTwo
      exact absurd (int_lt_of_le_of_lt hBad hMargin) (int_lt_irrefl _)
    | inr hAct => exact hAct
  · intro hAct
    apply intBle_of_le
    have hS0 : 0 ≤ S := int_le_of_lt hCoh.pos_diag
    have hMul : tau * S ≤ a i * S := int_mul_le_mul_of_nonneg_right hAct hS0
    rw [int_mul_comm tau S] at hMul
    have hSub : S * tau - δ ≤ dot (D i) (superpose D a) :=
      int_le_trans (int_sub_le_sub_right hMul δ) hLo
    have hTwo : 2 * (S * tau - δ) ≤ 2 * dot (D i) (superpose D a) :=
      int_mul_le_mul_of_nonneg_left hSub (Int.NonNeg.mk 2)
    have hGap : S * tau ≤ 2 * (S * tau - δ) := by
      have hEq : 2 * (S * tau - δ) = S * tau + (S * tau - 2 * δ) := by
        rw [int_mul_sub, int_two_mul (S * tau), int_add_sub_assoc]
      rw [hEq]
      have hPos : 0 ≤ S * tau - 2 * δ := int_sub_nonneg_of_le (int_le_of_lt hMargin)
      have hAdd := int_add_le_add_left hPos (S * tau)
      rw [int_add_zero] at hAdd
      exact hAdd
    exact int_le_trans hGap hTwo

theorem symbol_condense_exact_iff_fiberClosed {W Q : Type} (sym : W → Q) (WorldViable : W → Prop) :
    (∃ dec : Q → Prop, ∀ w, dec (sym w) ↔ WorldViable w) ↔
    Closed (FiberRel sym) WorldViable := by
  constructor
  · rintro ⟨dec, hDec⟩ w₁ hw₁ w₂ hEq
    exact (hDec w₂).mp (hEq ▸ (hDec w₁).mpr hw₁)
  · intro hClosed
    refine ⟨fun q => ∃ w, sym w = q ∧ WorldViable w, fun w => ?_⟩
    constructor
    · rintro ⟨w', hw', hVw'⟩
      exact hClosed w' hVw' w hw'
    · intro hVw
      exact ⟨w, rfl, hVw⟩

theorem coherent_sparse_package_sound {W : Type} {M d : Nat}
    {D : Fin M → Vec d} {S μ tau δ : Int}
    (hCoh : IsCoherentDict D S μ)
    (feat : W → (Fin M → Int))
    (hDich : ∀ w i, feat w i = 0 ∨ tau ≤ feat w i)
    (hInt : ∀ w i, μ * offTargetMass (feat w) i ≤ δ)
    (hMargin : 2 * δ < S * tau)
    (WorldViable : W → Prop)
    (hMaskFactors : ∀ w₁ w₂, (∀ i, intBle tau (feat w₁ i) = intBle tau (feat w₂ i)) →
      WorldViable w₁ → WorldViable w₂) :
    ¬ (∃ x y, symReadout D tau S (superpose D (feat x)) = symReadout D tau S (superpose D (feat y)) ∧
        WorldViable x ∧ ¬ WorldViable y) ∧
    (∃ dec : SymCode M → Prop, ∀ w, dec (symReadout D tau S (superpose D (feat w))) ↔ WorldViable w) := by
  have hFib : Closed (FiberRel (fun w => symReadout D tau S (superpose D (feat w)))) WorldViable := by
    intro w₁ hw₁ w₂ hSymEq
    apply hMaskFactors w₁ w₂ _ hw₁
    intro i
    have h1 := coherent_sparse_recovers_masks hCoh (feat w₁) (hDich w₁) (hInt w₁) hMargin i
    have h2 := coherent_sparse_recovers_masks hCoh (feat w₂) (hDich w₂) (hInt w₂) hMargin i
    have hBitEq : symReadout D tau S (superpose D (feat w₁)) i =
        symReadout D tau S (superpose D (feat w₂)) i := congrFun hSymEq i
    cases hB1 : intBle tau (feat w₁ i) <;> cases hB2 : intBle tau (feat w₂ i)
    · rfl
    · have ht2 : tau ≤ feat w₂ i := intBle_to_le hB2
      have hs2 : symReadout D tau S (superpose D (feat w₂)) i = true := h2.mpr ht2
      have hs1 : symReadout D tau S (superpose D (feat w₁)) i = true := hBitEq.trans hs2
      have ht1 : tau ≤ feat w₁ i := h1.mp hs1
      have hTrue : intBle tau (feat w₁ i) = true := intBle_of_le ht1
      exact Bool.noConfusion (hB1.symm.trans hTrue)
    · have ht1 : tau ≤ feat w₁ i := intBle_to_le hB1
      have hs1 : symReadout D tau S (superpose D (feat w₁)) i = true := h1.mpr ht1
      have hs2 : symReadout D tau S (superpose D (feat w₂)) i = true := hBitEq.symm.trans hs1
      have ht2 : tau ≤ feat w₂ i := h2.mp hs2
      have hTrue : intBle tau (feat w₂ i) = true := intBle_of_le ht2
      exact Bool.noConfusion (hB2.symm.trans hTrue)
    · rfl
  refine ⟨?_, (symbol_condense_exact_iff_fiberClosed _ WorldViable).mpr hFib⟩
  rintro ⟨w₁, w₂, hEq, hw₁, hnw₂⟩
  exact hnw₂ (hFib w₁ hw₁ w₂ hEq)

theorem intersubjective_symbol_alignment {W : Type} {M d₁ d₂ : Nat}
    {D₁ : Fin M → Vec d₁} {D₂ : Fin M → Vec d₂}
    {S₁ μ₁ δ₁ S₂ μ₂ δ₂ tau : Int}
    (hCoh₁ : IsCoherentDict D₁ S₁ μ₁) (hCoh₂ : IsCoherentDict D₂ S₂ μ₂)
    (feat : W → (Fin M → Int))
    (hDich : ∀ w i, feat w i = 0 ∨ tau ≤ feat w i)
    (hInt₁ : ∀ w i, μ₁ * offTargetMass (feat w) i ≤ δ₁) (hMargin₁ : 2 * δ₁ < S₁ * tau)
    (hInt₂ : ∀ w i, μ₂ * offTargetMass (feat w) i ≤ δ₂) (hMargin₂ : 2 * δ₂ < S₂ * tau) :
    ∀ w i, symReadout D₁ tau S₁ (superpose D₁ (feat w)) i =
           symReadout D₂ tau S₂ (superpose D₂ (feat w)) i := by
  intro w i
  have h1 := coherent_sparse_recovers_masks hCoh₁ (feat w) (hDich w) (hInt₁ w) hMargin₁ i
  have h2 := coherent_sparse_recovers_masks hCoh₂ (feat w) (hDich w) (hInt₂ w) hMargin₂ i
  cases hB1 : symReadout D₁ tau S₁ (superpose D₁ (feat w)) i <;>
  cases hB2 : symReadout D₂ tau S₂ (superpose D₂ (feat w)) i
  · rfl
  · exact Bool.noConfusion (hB1.symm.trans (h1.mpr (h2.mp hB2)))
  · exact Bool.noConfusion (hB2.symm.trans (h2.mpr (h1.mp hB1)))
  · rfl

theorem fin2_cases {P : Fin 2 → Prop}
    (h0 : P ⟨0, Nat.zero_lt_succ 1⟩) (h1 : P ⟨1, Nat.lt_succ_self 1⟩) : ∀ i, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨k + 2, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))))

def sparseDict : Fin 2 → Vec 2 := fun i k =>
  cond (Nat.beq i.val 0)
    (cond (Nat.beq k.val 0) 13 0)
    (cond (Nat.beq k.val 0) 5 12)

theorem sparseDict_coherent : IsCoherentDict sparseDict 169 65 where
  pos_diag := Int.NonNeg.mk 168
  diag_eq := fin2_cases rfl rfl
  off_bound :=
    fin2_cases
      (fin2_cases (fun h => absurd rfl h) (fun _ => Int.NonNeg.mk 0))
      (fin2_cases (fun _ => Int.NonNeg.mk 0) (fun h => absurd rfl h))

theorem coherent_sparse_nonvacuous_witness (a : Fin 2 → Int)
    (hDich : ∀ i, a i = 0 ∨ 2 ≤ a i) (hUpper : ∀ i, a i ≤ 2) :
    ∀ i : Fin 2, symReadout sparseDict 2 169 (superpose sparseDict a) i = true ↔ 2 ≤ a i := by
  refine coherent_sparse_recovers_masks sparseDict_coherent a hDich (δ := 130) ?_ (Int.NonNeg.mk 77)
  intro i
  have hMass : offTargetMass a i ≤ 2 := by
    have hAbsLe : ∀ j : Fin 2, absZ (a j) ≤ 2 := fun j => by
      cases hDich j with
      | inl hz => rw [hz]; exact Int.NonNeg.mk 2
      | inr h2 =>
        have hEq : a j = 2 := int_le_antisymm (hUpper j) h2
        rw [hEq]; exact Int.NonNeg.mk 0
    rcases i with ⟨i, hi⟩
    match i with
    | 0 =>
      show 0 + (absZ (a ⟨1, Nat.lt_succ_self 1⟩) + 0) ≤ 2
      rw [int_zero_add, int_add_zero]
      exact hAbsLe ⟨1, Nat.lt_succ_self 1⟩
    | 1 =>
      show absZ (a ⟨0, Nat.zero_lt_succ 1⟩) + (0 + 0) ≤ 2
      rw [int_add_zero, int_add_zero]
      exact hAbsLe ⟨0, Nat.zero_lt_succ 1⟩
    | k + 2 => exact absurd hi (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))))
  exact int_mul_le_mul_of_nonneg_left hMass (Int.NonNeg.mk 65)

def orthoDict3 : Fin 2 → Vec 3 := fun i k =>
  cond (Nat.beq i.val 0)
    (cond (Nat.beq k.val 0) 1 0)
    (cond (Nat.beq k.val 1) 1 0)

theorem orthoDict3_coherent : IsCoherentDict orthoDict3 1 0 where
  pos_diag := Int.NonNeg.mk 0
  diag_eq := fin2_cases rfl rfl
  off_bound :=
    fin2_cases
      (fin2_cases (fun h => absurd rfl h) (fun _ => Int.NonNeg.mk 0))
      (fin2_cases (fun _ => Int.NonNeg.mk 0) (fun h => absurd rfl h))

theorem intersubjective_alignment_witness
    (feat : Bool → Fin 2 → Int)
    (hDich : ∀ w i, feat w i = 0 ∨ 2 ≤ feat w i)
    (hUpper : ∀ w i, feat w i ≤ 2) :
    ∀ w i, symReadout sparseDict 2 169 (superpose sparseDict (feat w)) i =
           symReadout orthoDict3 2 1 (superpose orthoDict3 (feat w)) i := by
  refine intersubjective_symbol_alignment sparseDict_coherent orthoDict3_coherent feat hDich (δ₁ := 130) (δ₂ := 0) ?_
    (Int.NonNeg.mk 77) ?_ (Int.NonNeg.mk 1)
  · intro w i
    have hMass : offTargetMass (feat w) i ≤ 2 := by
      have hAbsLe : ∀ j : Fin 2, absZ (feat w j) ≤ 2 := fun j => by
        cases hDich w j with
        | inl hz => rw [hz]; exact Int.NonNeg.mk 2
        | inr h2 =>
          have hEq : feat w j = 2 := int_le_antisymm (hUpper w j) h2
          rw [hEq]; exact Int.NonNeg.mk 0
      rcases i with ⟨i, hi⟩
      match i with
      | 0 =>
        show 0 + (absZ (feat w ⟨1, Nat.lt_succ_self 1⟩) + 0) ≤ 2
        rw [int_zero_add, int_add_zero]
        exact hAbsLe ⟨1, Nat.lt_succ_self 1⟩
      | 1 =>
        show absZ (feat w ⟨0, Nat.zero_lt_succ 1⟩) + (0 + 0) ≤ 2
        rw [int_add_zero, int_add_zero]
        exact hAbsLe ⟨0, Nat.zero_lt_succ 1⟩
      | k + 2 => exact absurd hi (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))))
    exact int_mul_le_mul_of_nonneg_left hMass (Int.NonNeg.mk 65)
  · intro _ _
    change (0 : Int) * _ ≤ 0
    rw [int_mul_comm, int_mul_zero]
    exact int_le_refl 0

/-! ## Part 2: Aliasing Obstruction Witness (`M > d` Superposition Collapse) -/

def aliasDict : Fin 3 → Vec 2 := fun i k =>
  cond (Nat.beq i.val 0)
    (cond (Nat.beq k.val 0) 5 0)
    (cond (Nat.beq i.val 1)
      (cond (Nat.beq k.val 0) 3 4)
      (cond (Nat.beq k.val 0) 3 (-4)))

def featActive : Fin 3 → Int := fun i =>
  cond (Nat.beq i.val 0) 6 0

def featDistractor : Fin 3 → Int := fun i =>
  cond (Nat.beq i.val 0) 0 5

def aliasWorldFeat (viable : Bool) : Fin 3 → Int :=
  cond viable featActive featDistractor

def aliasWorldViable (w : Bool) : Prop := w = true

theorem fin3_cases {P : Fin 3 → Prop}
    (h0 : P ⟨0, Nat.zero_lt_succ 2⟩)
    (h1 : P ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩)
    (h2 : P ⟨2, Nat.lt_succ_self 2⟩) : ∀ i, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨k + 3, h⟩ =>
    absurd h (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k)))))

theorem aliasDict_coherent : IsCoherentDict aliasDict 25 15 where
  pos_diag := Int.NonNeg.mk 24
  diag_eq := fin3_cases rfl rfl rfl
  off_bound :=
    fin3_cases
      (fin3_cases (fun h => absurd rfl h) (fun _ => Int.NonNeg.mk 0) (fun _ => Int.NonNeg.mk 0))
      (fin3_cases (fun _ => Int.NonNeg.mk 0) (fun h => absurd rfl h) (fun _ => Int.NonNeg.mk 8))
      (fin3_cases (fun _ => Int.NonNeg.mk 0) (fun _ => Int.NonNeg.mk 8) (fun h => absurd rfl h))

theorem aliasing_same_activation :
    ∀ k : Fin 2, superpose aliasDict featActive k = superpose aliasDict featDistractor k :=
  fin2_cases rfl rfl

theorem aliasing_forces_fiberSplit {Q : Type} (sym : Vec 2 → Q)
    (hExt : ∀ u v : Vec 2, (∀ k, u k = v k) → sym u = sym v) :
    (∃ x y, sym (superpose aliasDict (aliasWorldFeat x)) =
        sym (superpose aliasDict (aliasWorldFeat y)) ∧
      aliasWorldViable x ∧ ¬ aliasWorldViable y) ∧
    (∀ dec : Q → Prop, ¬ ∀ w, dec (sym (superpose aliasDict (aliasWorldFeat w))) ↔ aliasWorldViable w) := by
  have hSymEq : sym (superpose aliasDict (aliasWorldFeat true)) =
      sym (superpose aliasDict (aliasWorldFeat false)) :=
    hExt _ _ aliasing_same_activation
  refine ⟨⟨true, false, hSymEq, rfl, Bool.noConfusion⟩, fun dec hExact => ?_⟩
  have hT : dec (sym (superpose aliasDict (aliasWorldFeat true))) := (hExact true).mpr rfl
  have hF : dec (sym (superpose aliasDict (aliasWorldFeat false))) := hSymEq ▸ hT
  exact Bool.noConfusion ((hExact false).mp hF)

/-! ## Part 3: Dual-Timescale Concept Birth & Over-Fragmentation Wall -/

def boolEq : Bool → Bool → Bool
  | true, true => true
  | true, false => false
  | false, true => false
  | false, false => true

def fastStepDraw (w act : Bool) : Nat :=
  cond (boolEq w act) 0 3

def worldFloor : Nat := 1
def worldRenewal : Nat := 1
def obsCoarse (_ : Bool) : Nat := 0
def obsSplit (w : Bool) : Nat := cond w 1 0

structure ConceptState where
  world : Bool
  refined : Bool
  vocabDraw : Nat
  reserve : Nat

def conceptGuard (s : ConceptState) : Prop :=
  worldFloor ≤ s.reserve ∧ s.vocabDraw ≤ 1

def fastPolicy (refined : Bool) (w : Bool) : Bool :=
  cond refined (Nat.beq (obsSplit w) 1) (Nat.beq (obsCoarse w) 1)

def conceptStep (s : ConceptState) (doBirth : Bool) (s' : ConceptState) : Prop :=
  cond doBirth
    (s.refined = false ∧
     s'.world = s.world ∧
     s'.refined = true ∧
     s'.vocabDraw = s.vocabDraw + 1 ∧
     s'.reserve = s.reserve - 1)
    (let act := fastPolicy s.refined s.world
     let draw := fastStepDraw s.world act + s.vocabDraw
     s'.world = s.world ∧
     s'.refined = s.refined ∧
     s'.vocabDraw = s.vocabDraw ∧
     s'.reserve = s.reserve + worldRenewal - draw)

def conceptProc : Process ConceptState Bool := ⟨conceptStep⟩
def fastOnlyProc : Process ConceptState Unit := ⟨fun s _ s' => conceptStep s false s'⟩

theorem coarse_symbol_fast_inference_drains :
    (∃ x y, obsCoarse x = obsCoarse y ∧ fastStepDraw x true = 0 ∧ ¬ (fastStepDraw y true = 0)) ∧
    (∀ pol : Nat → Bool, ¬ ∀ w, fastStepDraw w (pol (obsCoarse w)) = 0) ∧
    ¬ Viable fastOnlyProc conceptGuard ⟨true, false, 0, 2⟩ := by
  refine ⟨⟨true, false, rfl, rfl, fun h => Nat.noConfusion h⟩, fun pol hOk => ?_, fun hViable => ?_⟩
  · have hT : fastStepDraw true (pol 0) = 0 := hOk true
    have hF : fastStepDraw false (pol 0) = 0 := hOk false
    cases hP : pol 0 <;> rw [hP] at hT hF
    · exact Nat.noConfusion hT
    · exact Nat.noConfusion hF
  · let sCrash : ConceptState := ⟨true, false, 0, 0⟩
    have hStep : fastOnlyProc.step ⟨true, false, 0, 2⟩ () sCrash := ⟨rfl, rfl, rfl, rfl⟩
    have hBad : worldFloor ≤ sCrash.reserve := (hViable sCrash (Reach.of_step hStep)).1
    exact Nat.not_succ_le_zero 0 hBad

theorem flow_tension_triggers_symbol_birth :
    (obsCoarse true = obsCoarse false ∧ fastStepDraw true false ≠ fastStepDraw false false) ∧
    (∀ w₁ w₂, obsSplit w₁ = obsSplit w₂ → w₁ = w₂) ∧
    (∀ w : Bool,
      ∃ s₁ : ConceptState,
        conceptProc.step ⟨w, false, 0, 3⟩ true s₁ ∧
        s₁.refined = true ∧
        Viable fastOnlyProc conceptGuard s₁) := by
  refine ⟨⟨rfl, fun h => Nat.noConfusion h⟩, fun w₁ w₂ hEq => ?_, fun w => ?_⟩
  · cases w₁ <;> cases w₂
    · rfl
    · exact Nat.noConfusion hEq
    · exact Nat.noConfusion hEq
    · rfl
  · refine ⟨⟨w, true, 1, 2⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
    let K : ConceptState → Prop := fun st =>
      st.refined = true ∧ st.vocabDraw = 1 ∧ 1 ≤ st.reserve
    have hCert : Certificate fastOnlyProc conceptGuard K :=
      { within := fun st ⟨_, hVoc, hRes⟩ => ⟨hRes, hVoc ▸ Nat.le_refl 1⟩
        closed := fun st _ st' hStep ⟨hRef, hVoc, hRes⟩ => by
          obtain ⟨_, hRef', hVoc', hRes'⟩ := hStep
          have hFast0 : fastStepDraw st.world (fastPolicy st.refined st.world) = 0 := by
            rw [hRef]
            cases st.world <;> rfl
          have hDraw1 : fastStepDraw st.world (fastPolicy st.refined st.world) + st.vocabDraw = 1 := by
            rw [hFast0, hVoc]
          have hResEq : st'.reserve = st.reserve := by
            rw [hRes']
            change st.reserve + 1 - (fastStepDraw st.world (fastPolicy st.refined st.world) + st.vocabDraw) = st.reserve
            rw [hDraw1, nat_add_sub_cancel_right]
          exact ⟨hRef'.trans hRef, hVoc'.trans hVoc, hResEq ▸ hRes⟩ }
    exact hCert.viable ⟨rfl, rfl, Nat.le_succ 1⟩

theorem over_fragmentation_breaches_reserve_wall
    (floor birthDraw reserveMax : Nat) (hDraw : 0 < birthDraw) :
    ∃ n : Nat, reserveMax < floor + n * birthDraw := by
  refine ⟨reserveMax + 1, ?_⟩
  have h1 : reserveMax + 1 ≤ (reserveMax + 1) * birthDraw :=
    Nat.le_trans (Nat.le_of_eq (Nat.mul_one (reserveMax + 1)).symm)
      (Nat.mul_le_mul_left (reserveMax + 1) hDraw)
  have h2 : (reserveMax + 1) * birthDraw ≤ floor + (reserveMax + 1) * birthDraw :=
    Nat.le_add_left _ floor
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self reserveMax) (Nat.le_trans h1 h2)

/-! ## Part 4: Boundaries (`验 ⊭` and `独 ⊭`) -/

/-- Model–world boundary (`验 ⊭`): passing any finite prefix `0 .. N-1` of non-aliased
probe checks never certifies global non-aliasing. -/
theorem finite_prefix_undecided_aliasing (N : Nat) :
    ∃ seq : Nat → (Bool → Fin 3 → Int),
      (∀ k, k < N →
        ∃ i : Fin 2, superpose aliasDict (seq k true) i ≠ superpose aliasDict (seq k false) i) ∧
      (∀ i : Fin 2, superpose aliasDict (seq N true) i = superpose aliasDict (seq N false) i) := by
  let clearPair : Bool → Fin 3 → Int := fun b =>
    cond b featActive (fun _ => 0)
  let seq : Nat → (Bool → Fin 3 → Int) := fun k =>
    cond (Nat.ble N k) aliasWorldFeat clearPair
  refine ⟨seq, fun k hk => ?_, ?_⟩
  · have hBle : Nat.ble N k = false := by
      cases h : Nat.ble N k
      · rfl
      · exact absurd (nat_le_of_ble_eq_true _ _ h) (fun hLe => Nat.not_lt_of_ge hLe hk)
    refine ⟨⟨0, Nat.zero_lt_succ 1⟩, ?_⟩
    show superpose aliasDict (cond (Nat.ble N k) aliasWorldFeat clearPair true) ⟨0, Nat.zero_lt_succ 1⟩ ≠
         superpose aliasDict (cond (Nat.ble N k) aliasWorldFeat clearPair false) ⟨0, Nat.zero_lt_succ 1⟩
    rw [hBle]
    exact fun h => Int.ofNat.inj h |> Nat.noConfusion
  · have hBle : Nat.ble N N = true := nat_ble_eq_true_of_le (Nat.le_refl N)
    intro i
    show superpose aliasDict (cond (Nat.ble N N) aliasWorldFeat clearPair true) i =
         superpose aliasDict (cond (Nat.ble N N) aliasWorldFeat clearPair false) i
    rw [hBle]
    exact aliasing_same_activation i

/-- Structural configuration of neural-to-language condensation viability (`理 ⊢`). -/
structure CondenseConfig where
  coherentMargin : Bool
  conceptBirth : Bool
  minReserve : Nat

def CondenseViable (c : CondenseConfig) : Prop :=
  c.coherentMargin = true ∧
  c.conceptBirth = true ∧
  1 ≤ c.minReserve

theorem condenseWitness_viable : ∃ c : CondenseConfig, CondenseViable c :=
  ⟨⟨true, true, 1⟩, rfl, rfl, Nat.le_refl 1⟩

/-- Evaluative independence (`独 ⊭`) over neural-to-language condensation configurations:
`CondenseViable` is `ParamIndep` of external normative significance, admits a bounded rival,
and never entails `Unrestricted`. -/
theorem condensation_eval_indep :
    let boundedRival : Bool → Prop := fun b => b = true
    Becoming.Kernel.Modal.ParamIndep (fun (c : CondenseConfig) (_ : Bool → Prop) => CondenseViable c) ∧
    (∃ c : CondenseConfig, CondenseViable c ∧ ¬ Unrestricted boundedRival) ∧
    ¬ (∀ (c : CondenseConfig) (sig : Bool → Prop), CondenseViable c → Unrestricted sig) := by
  intro boundedRival
  have hFail : ¬ Unrestricted boundedRival := fun hU => Bool.noConfusion (hU false)
  obtain ⟨c, hc⟩ := condenseWitness_viable
  exact ⟨fun _ _ _ h => h, ⟨c, hc, hFail⟩, fun hEntails => hFail (hEntails c boundedRival hc)⟩

end WorldModelLanguage.NeuralToLanguage