import CompositionalDepth.KarchmerWigderson
import CompositionalDepth.KRWPotentialAndTilting
import ProbabilityCore.DonskerVaradhan
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
Genuine two-stage composed Karchmer–Wigderson relations (`ComposedRel`, `ComposedKW`)
and the two-stage Universal Relation composition `UnivCompose m k` (`U_m ⋄ U_k`),
distinct from the flattened single-stage universal relation `U_{m*k}`.

Main results:
1. `RelProtocol`: binary deterministic communication protocols for arbitrary search
   relations, with exact `depth`/`leaves` equivalence to `CompositionalDepth.KWProtocol`.
2. `composed_rel_upper` and `univ_two_stage_compose_upper`: additive depth upper bound
   `D(U_m ⋄ U_k) ≤ D(U_m) + D(U_k)` and multiplicative leaf upper bound
   `L(U_m ⋄ U_k) ≤ L(U_m) * L(U_k)`.
3. Exact **EIRS (1991/2001) / Håstad–Wigderson (1993)** additive lower bound via the
   full-rank off-diagonal tensor operator `(J - I) ⊗ (J - I)` on `U_m × U_k` embedded
   into `U_m ⋄ U_k`:
   - `univ_direct_prod_leaves_lower_bound`: `2 ^ (m + k) ≤ 4 * p.leaves`
   - `univ_two_stage_compose_leaves_lower_bound`: `2 ^ (m + k) ≤ 4 * p.leaves`
   - `univ_two_stage_compose_depth_lower_bound`: `m + k ≤ p.depth + 2` (tight at `m = k = 1`).
4. Downward join to `ProbabilityCore.DonskerVaradhan` (`rel_protocol_dv_log_depth_lower_bound`,
   `dv_uniform_min_entropy_depth_bound`) together with the explicit `1/16` nonnegative
   monochromatic rectangle witness `univ_direct_prod_nonneg_leaf_wall`.
-/

namespace KRWComposition

open CompositionalDepth
open ProbabilityCore.DonskerVaradhan
open scoped BigOperators

/-! ## 1. General Communication Protocols for Search Relations -/

/-- A binary deterministic communication protocol between Alice (`α`) and Bob (`β`)
producing an output in `γ`. -/
inductive RelProtocol (α β γ : Type) where
  | leaf (out : γ)
  | alice (ask : α → Bool) (p0 p1 : RelProtocol α β γ)
  | bob (ask : β → Bool) (p0 p1 : RelProtocol α β γ)

def RelProtocol.depth {α β γ : Type} : RelProtocol α β γ → Nat
  | .leaf _ => 0
  | .alice _ p0 p1 | .bob _ p0 p1 => max p0.depth p1.depth + 1

def RelProtocol.leaves {α β γ : Type} : RelProtocol α β γ → Nat
  | .leaf _ => 1
  | .alice _ p0 p1 | .bob _ p0 p1 => p0.leaves + p1.leaves

def RelProtocol.run {α β γ : Type} : RelProtocol α β γ → α → β → γ
  | .leaf out, _, _ => out
  | .alice ask p0 p1, x, y => if ask x then p1.run x y else p0.run x y
  | .bob ask p0 p1, x, y => if ask y then p1.run x y else p0.run x y

def RelProtocol.mapInput {α α' β β' γ : Type} (fa : α' → α) (fb : β' → β) :
    RelProtocol α β γ → RelProtocol α' β' γ
  | .leaf out => .leaf out
  | .alice ask p0 p1 => .alice (fun x => ask (fa x)) (p0.mapInput fa fb) (p1.mapInput fa fb)
  | .bob ask p0 p1 => .bob (fun y => ask (fb y)) (p0.mapInput fa fb) (p1.mapInput fa fb)

def RelProtocol.mapOutput {α β γ γ' : Type} (g : γ → γ') :
    RelProtocol α β γ → RelProtocol α β γ'
  | .leaf out => .leaf (g out)
  | .alice ask p0 p1 => .alice ask (p0.mapOutput g) (p1.mapOutput g)
  | .bob ask p0 p1 => .bob ask (p0.mapOutput g) (p1.mapOutput g)

def RelProtocol.bind {α β γ δ : Type} (p : RelProtocol α β γ)
    (k : γ → RelProtocol α β δ) : RelProtocol α β δ :=
  match p with
  | .leaf out => k out
  | .alice ask p0 p1 => .alice ask (p0.bind k) (p1.bind k)
  | .bob ask p0 p1 => .bob ask (p0.bind k) (p1.bind k)

theorem RelProtocol.leaves_le_pow_depth {α β γ : Type} (p : RelProtocol α β γ) :
    p.leaves ≤ 2 ^ p.depth := by
  induction p with
  | leaf _ => exact Nat.le_refl 1
  | alice _ p0 p1 h0 h1 | bob _ p0 p1 h0 h1 =>
    have hl := Nat.le_trans h0 (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_left p0.depth p1.depth))
    have hr := Nat.le_trans h1 (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_right p0.depth p1.depth))
    change p0.leaves + p1.leaves ≤ 2 ^ (max p0.depth p1.depth + 1)
    rw [Nat.pow_succ, Nat.mul_two]
    exact Nat.add_le_add hl hr

theorem RelProtocol.run_mapInput {α α' β β' γ : Type} (fa : α' → α) (fb : β' → β)
    (p : RelProtocol α β γ) (x : α') (y : β') :
    (p.mapInput fa fb).run x y = p.run (fa x) (fb y) := by
  induction p with
  | leaf _ => rfl
  | alice ask p0 p1 h0 h1 =>
    simp only [RelProtocol.mapInput, RelProtocol.run]
    split <;> assumption
  | bob ask p0 p1 h0 h1 =>
    simp only [RelProtocol.mapInput, RelProtocol.run]
    split <;> assumption

theorem RelProtocol.depth_mapInput {α α' β β' γ : Type} (fa : α' → α) (fb : β' → β)
    (p : RelProtocol α β γ) : (p.mapInput fa fb).depth = p.depth := by
  induction p with
  | leaf _ => rfl
  | alice _ p0 p1 h0 h1 | bob _ p0 p1 h0 h1 =>
    simp only [RelProtocol.mapInput, RelProtocol.depth, h0, h1]

theorem RelProtocol.leaves_mapInput {α α' β β' γ : Type} (fa : α' → α) (fb : β' → β)
    (p : RelProtocol α β γ) : (p.mapInput fa fb).leaves = p.leaves := by
  induction p with
  | leaf _ => rfl
  | alice _ p0 p1 h0 h1 | bob _ p0 p1 h0 h1 =>
    simp only [RelProtocol.mapInput, RelProtocol.leaves, h0, h1]

theorem RelProtocol.run_mapOutput {α β γ γ' : Type} (g : γ → γ')
    (p : RelProtocol α β γ) (x : α) (y : β) :
    (p.mapOutput g).run x y = g (p.run x y) := by
  induction p with
  | leaf _ => rfl
  | alice ask p0 p1 h0 h1 | bob ask p0 p1 h0 h1 =>
    simp only [RelProtocol.mapOutput, RelProtocol.run]
    split <;> assumption

theorem RelProtocol.depth_mapOutput {α β γ γ' : Type} (g : γ → γ')
    (p : RelProtocol α β γ) : (p.mapOutput g).depth = p.depth := by
  induction p with
  | leaf _ => rfl
  | alice _ p0 p1 h0 h1 | bob _ p0 p1 h0 h1 =>
    simp only [RelProtocol.mapOutput, RelProtocol.depth, h0, h1]

theorem RelProtocol.leaves_mapOutput {α β γ γ' : Type} (g : γ → γ')
    (p : RelProtocol α β γ) : (p.mapOutput g).leaves = p.leaves := by
  induction p with
  | leaf _ => rfl
  | alice _ p0 p1 h0 h1 | bob _ p0 p1 h0 h1 =>
    simp only [RelProtocol.mapOutput, RelProtocol.leaves, h0, h1]

theorem RelProtocol.run_bind {α β γ δ : Type} (p : RelProtocol α β γ)
    (k : γ → RelProtocol α β δ) (x : α) (y : β) :
    (p.bind k).run x y = (k (p.run x y)).run x y := by
  induction p with
  | leaf _ => rfl
  | alice ask p0 p1 h0 h1 | bob ask p0 p1 h0 h1 =>
    simp only [RelProtocol.bind, RelProtocol.run]
    split <;> assumption

theorem RelProtocol.depth_bind {α β γ δ : Type} (p : RelProtocol α β γ)
    (k : γ → RelProtocol α β δ) {d : Nat} (hd : ∀ c, (k c).depth ≤ d) :
    (p.bind k).depth ≤ p.depth + d := by
  induction p with
  | leaf c => simpa [RelProtocol.bind, RelProtocol.depth] using hd c
  | alice _ p0 p1 h0 h1 | bob _ p0 p1 h0 h1 =>
    simp only [RelProtocol.bind, RelProtocol.depth]
    omega

theorem RelProtocol.leaves_bind {α β γ δ : Type} (p : RelProtocol α β γ)
    (k : γ → RelProtocol α β δ) {l : Nat} (hl : ∀ c, (k c).leaves ≤ l) :
    (p.bind k).leaves ≤ p.leaves * l := by
  induction p with
  | leaf c => simpa [RelProtocol.bind, RelProtocol.leaves] using hl c
  | alice _ p0 p1 h0 h1 | bob _ p0 p1 h0 h1 =>
    simp only [RelProtocol.bind, RelProtocol.leaves, Nat.add_mul]
    exact Nat.add_le_add h0 h1

/-! ### Exact Bridge to `CompositionalDepth.KWProtocol` -/

def kwToRel {n : Nat} : KWProtocol n → RelProtocol (Word n) (Word n) (Fin n)
  | .leaf i => .leaf i
  | .alice ask p0 p1 => .alice ask (kwToRel p0) (kwToRel p1)
  | .bob ask p0 p1 => .bob ask (kwToRel p0) (kwToRel p1)

def relToKW {n : Nat} : RelProtocol (Word n) (Word n) (Fin n) → KWProtocol n
  | .leaf i => .leaf i
  | .alice ask p0 p1 => .alice ask (relToKW p0) (relToKW p1)
  | .bob ask p0 p1 => .bob ask (relToKW p0) (relToKW p1)

theorem kwToRel_run {n : Nat} (p : KWProtocol n) (x y : Word n) :
    (kwToRel p).run x y = p.run x y := by
  induction p with
  | leaf _ => rfl
  | alice _ _ _ h0 h1 | bob _ _ _ h0 h1 =>
    simp only [kwToRel, RelProtocol.run, KWProtocol.run]
    split <;> assumption

theorem kwToRel_depth {n : Nat} (p : KWProtocol n) : (kwToRel p).depth = p.depth := by
  induction p with
  | leaf _ => rfl
  | alice _ _ _ h0 h1 | bob _ _ _ h0 h1 =>
    simp only [kwToRel, RelProtocol.depth, KWProtocol.depth, h0, h1]

theorem kwToRel_leaves {n : Nat} (p : KWProtocol n) : (kwToRel p).leaves = p.leaves := by
  induction p with
  | leaf _ => rfl
  | alice _ _ _ h0 h1 | bob _ _ _ h0 h1 =>
    simp only [kwToRel, RelProtocol.leaves, KWProtocol.leaves, h0, h1]

theorem relToKW_run {n : Nat} (p : RelProtocol (Word n) (Word n) (Fin n)) (x y : Word n) :
    (relToKW p).run x y = p.run x y := by
  induction p with
  | leaf _ => rfl
  | alice _ _ _ h0 h1 | bob _ _ _ h0 h1 =>
    simp only [relToKW, RelProtocol.run, KWProtocol.run]
    split <;> assumption

theorem relToKW_depth {n : Nat} (p : RelProtocol (Word n) (Word n) (Fin n)) :
    (relToKW p).depth = p.depth := by
  induction p with
  | leaf _ => rfl
  | alice _ _ _ h0 h1 | bob _ _ _ h0 h1 =>
    simp only [relToKW, RelProtocol.depth, KWProtocol.depth, h0, h1]

theorem relToKW_leaves {n : Nat} (p : RelProtocol (Word n) (Word n) (Fin n)) :
    (relToKW p).leaves = p.leaves := by
  induction p with
  | leaf _ => rfl
  | alice _ _ _ h0 h1 | bob _ _ _ h0 h1 =>
    simp only [relToKW, RelProtocol.leaves, KWProtocol.leaves, h0, h1]

/-! ## 2. Search Relations, `ComposedKW`, and Genuine Two-Stage `U_m ⋄ U_k` -/

/-- A bipartite search relation with a promise `valid` and acceptance predicate `accepts`. -/
structure SearchRel (α β γ : Type) where
  valid : α → β → Prop
  accepts : α → β → γ → Prop

def SolvesRel {α β γ : Type} (R : SearchRel α β γ) (p : RelProtocol α β γ) : Prop :=
  ∀ x y, R.valid x y → R.accepts x y (p.run x y)

/-- Standard Karchmer–Wigderson relation `KW_f` for `f : Word n → Bool`. -/
def kwRel {n : Nat} (f : Word n → Bool) : SearchRel (Word n) (Word n) (Fin n) where
  valid x y := f x = true ∧ f y = false
  accepts x y i := x i ≠ y i

/-- The Universal Relation `U_n` on `n`-bit words. -/
def UnivRel (n : Nat) : SearchRel (Word n) (Word n) (Fin n) where
  valid x y := ∃ i : Fin n, x i ≠ y i
  accepts x y i := x i ≠ y i

theorem solves_kwRel_iff {n : Nat} (f : Word n → Bool) (p : KWProtocol n) :
    SolvesRel (kwRel f) (kwToRel p) ↔ SolvesKW f p := by
  constructor
  · intro h x y hx hy
    simpa [kwToRel_run] using h x y ⟨hx, hy⟩
  · intro h x y ⟨hx, hy⟩
    simpa [kwToRel_run] using h x y hx hy

theorem solves_univRel_iff {n : Nat} (p : KWProtocol n) :
    SolvesRel (UnivRel n) (kwToRel p) ↔ SolvesUniv n p := by
  constructor
  · intro h x y hne
    simpa [kwToRel_run] using h x y hne
  · intro h x y hne
    simpa [kwToRel_run] using h x y hne

/-- Genuine two-stage composed Karchmer–Wigderson relation `KW_{f ⋄ g}` on `m` blocks of `k` bits. -/
def ComposedKW {m k : Nat} (f : Word m → Bool) (g : Word k → Bool) :
    SearchRel (Fin m → Word k) (Fin m → Word k) (Fin m × Fin k) where
  valid X Y := f (fun j => g (X j)) = true ∧ f (fun j => g (Y j)) = false
  accepts X Y out := X out.1 out.2 ≠ Y out.1 out.2

/-- Map a block-structured protocol for `ComposedKW f g` to a `CompositionalDepth.KWProtocol (k * m)`
solving `composeFn f g`, preserving exact depth and leaf count. -/
theorem kw_of_composedKW {m k : Nat} {f : Word m → Bool} {g : Word k → Bool}
    (p : RelProtocol (Fin m → Word k) (Fin m → Word k) (Fin m × Fin k))
    (hp : SolvesRel (ComposedKW f g) p) :
    ∃ q : KWProtocol (k * m),
      SolvesKW (composeFn f g) q ∧ q.depth = p.depth ∧ q.leaves = p.leaves := by
  let qRel := (p.mapInput (fun x j => blockWord x j) (fun y j => blockWord y j)).mapOutput
    (fun out => blockIndex out.1 out.2)
  refine ⟨relToKW qRel, ?_, ?_, ?_⟩
  · intro x y hx hy
    have hrun : (relToKW qRel).run x y =
        blockIndex (p.run (fun j => blockWord x j) (fun j => blockWord y j)).1
                   (p.run (fun j => blockWord x j) (fun j => blockWord y j)).2 := by
      simp [qRel, relToKW_run, RelProtocol.run_mapOutput, RelProtocol.run_mapInput]
    rw [hrun]
    exact hp (fun j => blockWord x j) (fun j => blockWord y j) ⟨hx, hy⟩
  · simp [qRel, relToKW_depth, RelProtocol.depth_mapOutput, RelProtocol.depth_mapInput]
  · simp [qRel, relToKW_leaves, RelProtocol.leaves_mapOutput, RelProtocol.leaves_mapInput]

/-- Input space for genuine two-stage relation composition: an outer word in `Word m`
together with `m` inner blocks in `Fin m → Word k`. -/
abbrev TwoStageInput (m k : Nat) := Word m × (Fin m → Word k)

/-- Genuine two-stage composition `R_out ⋄ R_in` of two search relations. -/
def ComposedRel {m k : Nat}
    (R_out : SearchRel (Word m) (Word m) (Fin m))
    (R_in : SearchRel (Word k) (Word k) (Fin k)) :
    SearchRel (TwoStageInput m k) (TwoStageInput m k) (Fin m × Fin k) where
  valid x y :=
    R_out.valid x.1 y.1 ∧
    ∀ j : Fin m, R_out.accepts x.1 y.1 j → R_in.valid (x.2 j) (y.2 j)
  accepts x y out :=
    R_out.accepts x.1 y.1 out.1 ∧ R_in.accepts (x.2 out.1) (y.2 out.1) out.2

/-- Genuine two-stage Universal Relation composition `U_m ⋄ U_k` (EIRS / Håstad–Wigderson). -/
def UnivCompose (m k : Nat) :
    SearchRel (TwoStageInput m k) (TwoStageInput m k) (Fin m × Fin k) :=
  ComposedRel (UnivRel m) (UnivRel k)

/-- Sequential two-stage composition of protocols: run `p_out` on the outer words to find `j`,
then run `p_in` on the `j`-th inner blocks to find `i`. -/
def composeRelProtocol {m k : Nat}
    (p_out : RelProtocol (Word m) (Word m) (Fin m))
    (p_in : RelProtocol (Word k) (Word k) (Fin k)) :
    RelProtocol (TwoStageInput m k) (TwoStageInput m k) (Fin m × Fin k) :=
  (p_out.mapInput Prod.fst Prod.fst).bind fun j =>
    (p_in.mapInput (fun x => x.2 j) (fun y => y.2 j)).mapOutput (fun i => (j, i))

theorem composed_rel_upper {m k : Nat}
    {R_out : SearchRel (Word m) (Word m) (Fin m)}
    {R_in : SearchRel (Word k) (Word k) (Fin k)}
    (p_out : RelProtocol (Word m) (Word m) (Fin m))
    (p_in : RelProtocol (Word k) (Word k) (Fin k))
    (h_out : SolvesRel R_out p_out) (h_in : SolvesRel R_in p_in) :
    let p := composeRelProtocol p_out p_in
    SolvesRel (ComposedRel R_out R_in) p ∧
      p.depth ≤ p_out.depth + p_in.depth ∧
      p.leaves ≤ p_out.leaves * p_in.leaves := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y ⟨hvo, hvi⟩
    have hj : R_out.accepts x.1 y.1 (p_out.run x.1 y.1) := h_out x.1 y.1 hvo
    have hi : R_in.accepts (x.2 (p_out.run x.1 y.1)) (y.2 (p_out.run x.1 y.1))
        (p_in.run (x.2 (p_out.run x.1 y.1)) (y.2 (p_out.run x.1 y.1))) :=
      h_in _ _ (hvi _ hj)
    simpa [composeRelProtocol, RelProtocol.run_bind, RelProtocol.run_mapInput,
      RelProtocol.run_mapOutput, ComposedRel] using And.intro hj hi
  · have h := RelProtocol.depth_bind (p_out.mapInput Prod.fst Prod.fst)
      (fun j => (p_in.mapInput (fun x : TwoStageInput m k => x.2 j)
        (fun y : TwoStageInput m k => y.2 j)).mapOutput (fun i => (j, i)))
      (d := p_in.depth) (fun j => by
        simp [RelProtocol.depth_mapOutput, RelProtocol.depth_mapInput])
    simpa [composeRelProtocol, RelProtocol.depth_mapInput] using h
  · have h := RelProtocol.leaves_bind (p_out.mapInput Prod.fst Prod.fst)
      (fun j => (p_in.mapInput (fun x : TwoStageInput m k => x.2 j)
        (fun y : TwoStageInput m k => y.2 j)).mapOutput (fun i => (j, i)))
      (l := p_in.leaves) (fun j => by
        simp [RelProtocol.leaves_mapOutput, RelProtocol.leaves_mapInput])
    simpa [composeRelProtocol, RelProtocol.leaves_mapInput] using h

/-- Matching additive upper bound for genuine two-stage `U_m ⋄ U_k`. -/
theorem univ_two_stage_compose_upper {m k : Nat}
    (pm : KWProtocol m) (pk : KWProtocol k)
    (hm : SolvesUniv m pm) (hk : SolvesUniv k pk) :
    let p := composeRelProtocol (kwToRel pm) (kwToRel pk)
    SolvesRel (UnivCompose m k) p ∧
      p.depth ≤ pm.depth + pk.depth ∧
      p.leaves ≤ pm.leaves * pk.leaves := by
  have h := composed_rel_upper (kwToRel pm) (kwToRel pk)
    ((solves_univRel_iff pm).mpr hm) ((solves_univRel_iff pk).mpr hk)
  simpa [UnivCompose, kwToRel_depth, kwToRel_leaves] using h

/-! ## 3. Direct Product `U_m × U_k` and Exact Embedding into `U_m ⋄ U_k` -/

abbrev ProdInput (m k : Nat) := Word m × Word k

/-- Direct product `U_m × U_k`: given `(a, u)` and `(b, v)` with `a ≠ b` and `u ≠ v`,
find `(j, i)` such that `a j ≠ b j` and `u i ≠ v i`. -/
def UnivDirectProd (m k : Nat) :
    SearchRel (ProdInput m k) (ProdInput m k) (Fin m × Fin k) where
  valid x y := (∃ j : Fin m, x.1 j ≠ y.1 j) ∧ (∃ i : Fin k, x.2 i ≠ y.2 i)
  accepts x y out := x.1 out.1 ≠ y.1 out.1 ∧ x.2 out.2 ≠ y.2 out.2

/-- Constant-block embedding `(a, u) ↦ (a, const_m u)` from `U_m × U_k` into `U_m ⋄ U_k`. -/
def constBlockEmbed {m k : Nat} (z : ProdInput m k) : TwoStageInput m k :=
  (z.1, fun _ => z.2)

theorem univ_direct_prod_of_two_stage {m k : Nat}
    (p : RelProtocol (TwoStageInput m k) (TwoStageInput m k) (Fin m × Fin k))
    (hp : SolvesRel (UnivCompose m k) p) :
    let q := p.mapInput constBlockEmbed constBlockEmbed
    SolvesRel (UnivDirectProd m k) q ∧ q.depth = p.depth ∧ q.leaves = p.leaves := by
  refine ⟨?_, p.depth_mapInput _ _, p.leaves_mapInput _ _⟩
  intro x y ⟨hne1, hne2⟩
  have hval : (UnivCompose m k).valid (constBlockEmbed x) (constBlockEmbed y) :=
    ⟨hne1, fun _ _ => hne2⟩
  simpa [RelProtocol.run_mapInput, constBlockEmbed, UnivCompose, ComposedRel, UnivRel,
    UnivDirectProd] using hp (constBlockEmbed x) (constBlockEmbed y) hval

/-! ## 4. EIRS / Håstad–Wigderson Additive Lower Bound via Full-Rank Tensor Operator -/

noncomputable section

def opOfKernel {α : Type*} [Fintype α] (K : α → α → ℝ) : (α → ℝ) →ₗ[ℝ] (α → ℝ) where
  toFun v x := ∑ y : α, K x y * v y
  map_add' u v := by
    funext x
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext x
    simp [Finset.mul_sum, mul_left_comm]

theorem opOfKernel_add {α : Type*} [Fintype α] (K₁ K₂ : α → α → ℝ) :
    opOfKernel (fun x y => K₁ x y + K₂ x y) = opOfKernel K₁ + opOfKernel K₂ := by
  ext v x
  simp [opOfKernel, add_mul, Finset.sum_add_distrib]

theorem finrank_range_add_le {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (L₁ L₂ : V →ₗ[ℝ] V) :
    Module.finrank ℝ (LinearMap.range (L₁ + L₂)) ≤
      Module.finrank ℝ (LinearMap.range L₁) + Module.finrank ℝ (LinearMap.range L₂) := by
  have hle : LinearMap.range (L₁ + L₂) ≤ LinearMap.range L₁ ⊔ LinearMap.range L₂ := by
    rintro _ ⟨v, rfl⟩
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  have hmono := Submodule.finrank_mono hle
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range L₁) (LinearMap.range L₂)
  omega

def rectKernel {α : Type*} [DecidableEq α] (S T : Finset α) (x y : α) : ℝ :=
  if x ∈ S ∧ y ∈ T then 1 else 0

theorem finrank_range_rectKernel_le_one {α : Type*} [Fintype α] [DecidableEq α]
    (S T : Finset α) :
    Module.finrank ℝ (LinearMap.range (opOfKernel (rectKernel S T))) ≤ 1 := by
  let indS : α → ℝ := fun x => if x ∈ S then 1 else 0
  have hle : LinearMap.range (opOfKernel (rectKernel S T)) ≤ Submodule.span ℝ ({indS} : Set (α → ℝ)) := by
    rintro _ ⟨v, rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨∑ y ∈ T, v y, ?_⟩
    funext x
    by_cases hx : x ∈ S
    · simp [opOfKernel, rectKernel, indS, hx, Finset.sum_ite_mem, Finset.univ_inter]
    · simp [opOfKernel, rectKernel, indS, hx]
  exact (Submodule.finrank_mono hle).trans ((finrank_span_le_card ({indS} : Set (α → ℝ))).trans (by simp))

def neqKernel (n : Nat) (a b : Word n) : ℝ :=
  if a ≠ b then 1 else 0

def neqInvKernel (n : Nat) (a b : Word n) : ℝ :=
  ((2 ^ n : ℝ) - 1)⁻¹ - if a = b then 1 else 0

theorem card_word_eq (n : Nat) : Fintype.card (Word n) = 2 ^ n := by
  simp [Word]

theorem neqKernel_mul_inv (n : Nat) (hn : 1 ≤ n) (a c : Word n) :
    ∑ b : Word n, neqKernel n a b * neqInvKernel n b c = if a = c then 1 else 0 := by
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    have hnat : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    exact_mod_cast hnat
  have hsub : ((2 : ℝ) ^ n - 1) ≠ 0 := by linarith
  have hcard : (Finset.univ.filter (fun b : Word n => a ≠ b)).card = 2 ^ n - 1 := by
    have hcompl : Finset.univ.filter (fun b : Word n => a ≠ b) = Finset.univ.erase a := by
      ext b
      simp [ne_comm]
    rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, card_word_eq]
  have hsum1 : ∑ b : Word n, (if a ≠ b then ((2 : ℝ) ^ n - 1)⁻¹ else 0) = 1 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]
    have hcast : ((2 ^ n - 1 : Nat) : ℝ) = (2 : ℝ) ^ n - 1 := by
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
      rw [Nat.cast_sub h1]
      simp
    rw [hcast]
    exact mul_inv_cancel₀ hsub
  have hsum2 : ∑ b : Word n, (if a ≠ b then (if b = c then (1 : ℝ) else 0) else 0) =
      if a ≠ c then 1 else 0 := by
    have hrew : ∀ b : Word n,
        (if a ≠ b then (if b = c then (1 : ℝ) else 0) else 0) =
        if b = c then (if a ≠ c then (1 : ℝ) else 0) else 0 := by
      intro b
      by_cases hbc : b = c
      · subst hbc; simp
      · simp [hbc]
    simp_rw [hrew]
    simp
  have hsplit : ∀ b : Word n,
      neqKernel n a b * neqInvKernel n b c =
        (if a ≠ b then ((2 : ℝ) ^ n - 1)⁻¹ else 0) -
        (if a ≠ b then (if b = c then (1 : ℝ) else 0) else 0) := by
    intro b
    unfold neqKernel neqInvKernel
    split_ifs <;> ring
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, hsum1, hsum2]
  by_cases hac : a = c <;> simp [hac]

def univProdKernel (m k : Nat) (x y : ProdInput m k) : ℝ :=
  neqKernel m x.1 y.1 * neqKernel k x.2 y.2

def univProdInvKernel (m k : Nat) (x y : ProdInput m k) : ℝ :=
  neqInvKernel m x.1 y.1 * neqInvKernel k x.2 y.2

theorem univProdKernel_comp_inv {m k : Nat} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (opOfKernel (univProdKernel m k)).comp (opOfKernel (univProdInvKernel m k)) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  funext x
  simp only [LinearMap.comp_apply, LinearMap.id_apply, opOfKernel, LinearMap.coe_mk, AddHom.coe_mk]
  calc
    ∑ y : ProdInput m k, univProdKernel m k x y * ∑ z : ProdInput m k, univProdInvKernel m k y z * v z
      = ∑ y : ProdInput m k, ∑ z : ProdInput m k,
          (univProdKernel m k x y * univProdInvKernel m k y z) * v z := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => by ring
    _ = ∑ z : ProdInput m k,
          (∑ y : ProdInput m k, univProdKernel m k x y * univProdInvKernel m k y z) * v z := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => (Finset.sum_mul ..).symm
    _ = ∑ z : ProdInput m k, (if x = z then (1 : ℝ) else 0) * v z := by
            refine Finset.sum_congr rfl fun z _ => ?_
            congr 1
            rw [Fintype.sum_prod_type]
            have hfact : ∀ b : Word m,
                (∑ w : Word k, univProdKernel m k x (b, w) * univProdInvKernel m k (b, w) z) =
                (neqKernel m x.1 b * neqInvKernel m b z.1) *
                (∑ w : Word k, neqKernel k x.2 w * neqInvKernel k w z.2) := by
              intro b
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun w _ => by
                simp only [univProdKernel, univProdInvKernel]
                ring
            simp_rw [hfact, neqKernel_mul_inv k hk, ← Finset.sum_mul, neqKernel_mul_inv m hm]
            rcases x with ⟨x1, x2⟩
            rcases z with ⟨z1, z2⟩
            by_cases h1 : x1 = z1 <;> by_cases h2 : x2 = z2 <;> simp [h1, h2]
    _ = v x := by
            have hrew : ∀ z : ProdInput m k,
                (if x = z then (1 : ℝ) else 0) * v z = if z = x then v x else 0 := by
              intro z
              by_cases h : z = x
              · subst h; simp
              · have h' : x ≠ z := Ne.symm h
                simp [h, h']
            simp_rw [hrew]
            simp

theorem finrank_range_univProdKernel {m k : Nat} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    Module.finrank ℝ (LinearMap.range (opOfKernel (univProdKernel m k))) = 2 ^ (m + k) := by
  have htop : LinearMap.range (opOfKernel (univProdKernel m k)) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro v
    refine ⟨opOfKernel (univProdInvKernel m k) v, ?_⟩
    have hcomp := LinearMap.congr_fun (univProdKernel_comp_inv hm hk) v
    simpa [LinearMap.comp_apply, LinearMap.id_apply] using hcomp
  rw [htop, finrank_top, Module.finrank_pi, Fintype.card_prod, card_word_eq, card_word_eq,
    ← pow_add]

def restrictKernel {α : Type*} [DecidableEq α] (A B : Finset α) (K : α → α → ℝ) (x y : α) : ℝ :=
  if x ∈ A ∧ y ∈ B then K x y else 0

theorem finrank_leaf_univProd_le_four {m k : Nat}
    (A B : Finset (ProdInput m k)) (j : Fin m) (i : Fin k)
    (hLeaf : ∀ x ∈ A, ∀ y ∈ B, (UnivDirectProd m k).valid x y →
      (UnivDirectProd m k).accepts x y (j, i)) :
    Module.finrank ℝ (LinearMap.range (opOfKernel (restrictKernel A B (univProdKernel m k)))) ≤ 4 := by
  let partA (α γ : Bool) : Finset (ProdInput m k) := A.filter fun x => x.1 j = α ∧ x.2 i = γ
  let partB (α γ : Bool) : Finset (ProdInput m k) := B.filter fun y => y.1 j = !α ∧ y.2 i = !γ
  have hdecomp : restrictKernel A B (univProdKernel m k) =
      fun x y =>
        ((rectKernel (partA false false) (partB false false) x y +
          rectKernel (partA false true) (partB false true) x y) +
         (rectKernel (partA true false) (partB true false) x y +
          rectKernel (partA true true) (partB true true) x y)) := by
    funext x y
    by_cases hxy : x ∈ A ∧ y ∈ B
    · rcases hxy with ⟨hxA, hyB⟩
      by_cases hne1 : x.1 ≠ y.1
      · by_cases hne2 : x.2 ≠ y.2
        · have hv1 : ∃ j' : Fin m, x.1 j' ≠ y.1 j' := by
            by_contra hall
            exact hne1 (funext fun j' => Classical.byContradiction fun hne => hall ⟨j', hne⟩)
          have hv2 : ∃ i' : Fin k, x.2 i' ≠ y.2 i' := by
            by_contra hall
            exact hne2 (funext fun i' => Classical.byContradiction fun hne => hall ⟨i', hne⟩)
          obtain ⟨hd1, hd2⟩ := hLeaf x hxA y hyB ⟨hv1, hv2⟩
          have hy1 : y.1 j = !(x.1 j) := by
            cases hx : x.1 j <;> cases hy : y.1 j <;> simp_all
          have hy2 : y.2 i = !(x.2 i) := by
            cases hx : x.2 i <;> cases hy : y.2 i <;> simp_all
          have hlhs : restrictKernel A B (univProdKernel m k) x y = 1 := by
            simp [restrictKernel, univProdKernel, neqKernel, hxA, hyB, hne1, hne2]
          rw [hlhs]
          cases h1 : x.1 j <;> cases h2 : x.2 i <;>
            simp [rectKernel, partA, partB, hxA, hyB, h1, h2, hy1, hy2]
        · have heq2 : x.2 = y.2 := Classical.byContradiction hne2
          have hlhs : restrictKernel A B (univProdKernel m k) x y = 0 := by
            simp [restrictKernel, univProdKernel, neqKernel, hxA, hyB, heq2]
          rw [hlhs]
          have hzero : ∀ α γ : Bool, rectKernel (partA α γ) (partB α γ) x y = 0 := by
            intro α γ
            unfold rectKernel
            rw [if_neg]
            rintro ⟨h1, h2⟩
            have hx2 := (Finset.mem_filter.mp h1).2.2
            have hy2 := (Finset.mem_filter.mp h2).2.2
            rw [heq2] at hx2
            have hcontra : γ = !γ := hx2.symm.trans hy2
            cases γ <;> cases hcontra
          simp [hzero]
      · have heq1 : x.1 = y.1 := Classical.byContradiction hne1
        have hlhs : restrictKernel A B (univProdKernel m k) x y = 0 := by
          simp [restrictKernel, univProdKernel, neqKernel, hxA, hyB, heq1]
        rw [hlhs]
        have hzero : ∀ α γ : Bool, rectKernel (partA α γ) (partB α γ) x y = 0 := by
          intro α γ
          unfold rectKernel
          rw [if_neg]
          rintro ⟨h1, h2⟩
          have hx1 := (Finset.mem_filter.mp h1).2.1
          have hy1 := (Finset.mem_filter.mp h2).2.1
          rw [heq1] at hx1
          have hcontra : α = !α := hx1.symm.trans hy1
          cases α <;> cases hcontra
        simp [hzero]
    · have hlhs : restrictKernel A B (univProdKernel m k) x y = 0 := by
        simp [restrictKernel, hxy]
      rw [hlhs]
      have hzero : ∀ α γ : Bool, rectKernel (partA α γ) (partB α γ) x y = 0 := by
        intro α γ
        unfold rectKernel
        rw [if_neg]
        rintro ⟨h1, h2⟩
        exact hxy ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1⟩
      simp [hzero]
  rw [hdecomp, opOfKernel_add, opOfKernel_add, opOfKernel_add]
  have h1 := finrank_range_add_le
    (opOfKernel (rectKernel (partA false false) (partB false false)) +
      opOfKernel (rectKernel (partA false true) (partB false true)))
    (opOfKernel (rectKernel (partA true false) (partB true false)) +
      opOfKernel (rectKernel (partA true true) (partB true true)))
  have h2 := finrank_range_add_le
    (opOfKernel (rectKernel (partA false false) (partB false false)))
    (opOfKernel (rectKernel (partA false true) (partB false true)))
  have h3 := finrank_range_add_le
    (opOfKernel (rectKernel (partA true false) (partB true false)))
    (opOfKernel (rectKernel (partA true true) (partB true true)))
  have r00 := finrank_range_rectKernel_le_one (partA false false) (partB false false)
  have r01 := finrank_range_rectKernel_le_one (partA false true) (partB false true)
  have r10 := finrank_range_rectKernel_le_one (partA true false) (partB true false)
  have r11 := finrank_range_rectKernel_le_one (partA true true) (partB true true)
  omega

theorem finrank_restrict_univProd_le {m k : Nat}
    (p : RelProtocol (ProdInput m k) (ProdInput m k) (Fin m × Fin k))
    (A B : Finset (ProdInput m k))
    (hp : ∀ x ∈ A, ∀ y ∈ B, (UnivDirectProd m k).valid x y →
      (UnivDirectProd m k).accepts x y (p.run x y)) :
    Module.finrank ℝ (LinearMap.range (opOfKernel (restrictKernel A B (univProdKernel m k)))) ≤
      4 * p.leaves := by
  induction p generalizing A B with
  | leaf out =>
    simpa [RelProtocol.leaves] using finrank_leaf_univProd_le_four A B out.1 out.2 hp
  | alice ask p0 p1 ih0 ih1 =>
    let A0 := A.filter fun x => ask x = false
    let A1 := A.filter fun x => ask x = true
    have hsplit : restrictKernel A B (univProdKernel m k) =
        fun x y => restrictKernel A0 B (univProdKernel m k) x y +
                   restrictKernel A1 B (univProdKernel m k) x y := by
      funext x y
      by_cases hx : x ∈ A
      · by_cases hy : y ∈ B
        · cases ha : ask x <;> simp [restrictKernel, A0, A1, hx, hy, ha]
        · simp [restrictKernel, A0, A1, hy]
      · simp [restrictKernel, A0, A1, hx]
    have h0 : Module.finrank ℝ (LinearMap.range (opOfKernel (restrictKernel A0 B (univProdKernel m k)))) ≤
        4 * p0.leaves := ih0 A0 B fun x hx y hy hv => by
      obtain ⟨hxA, hax⟩ := Finset.mem_filter.mp hx
      simpa [RelProtocol.run, hax] using hp x hxA y hy hv
    have h1 : Module.finrank ℝ (LinearMap.range (opOfKernel (restrictKernel A1 B (univProdKernel m k)))) ≤
        4 * p1.leaves := ih1 A1 B fun x hx y hy hv => by
      obtain ⟨hxA, hax⟩ := Finset.mem_filter.mp hx
      simpa [RelProtocol.run, hax] using hp x hxA y hy hv
    rw [hsplit, opOfKernel_add]
    have hadd := finrank_range_add_le
      (opOfKernel (restrictKernel A0 B (univProdKernel m k)))
      (opOfKernel (restrictKernel A1 B (univProdKernel m k)))
    change _ ≤ 4 * (p0.leaves + p1.leaves)
    omega
  | bob ask p0 p1 ih0 ih1 =>
    let B0 := B.filter fun y => ask y = false
    let B1 := B.filter fun y => ask y = true
    have hsplit : restrictKernel A B (univProdKernel m k) =
        fun x y => restrictKernel A B0 (univProdKernel m k) x y +
                   restrictKernel A B1 (univProdKernel m k) x y := by
      funext x y
      by_cases hx : x ∈ A
      · by_cases hy : y ∈ B
        · cases hb : ask y <;> simp [restrictKernel, B0, B1, hx, hy, hb]
        · simp [restrictKernel, B0, B1, hy]
      · simp [restrictKernel, B0, B1, hx]
    have h0 : Module.finrank ℝ (LinearMap.range (opOfKernel (restrictKernel A B0 (univProdKernel m k)))) ≤
        4 * p0.leaves := ih0 A B0 fun x hx y hy hv => by
      obtain ⟨hyB, hby⟩ := Finset.mem_filter.mp hy
      simpa [RelProtocol.run, hby] using hp x hx y hyB hv
    have h1 : Module.finrank ℝ (LinearMap.range (opOfKernel (restrictKernel A B1 (univProdKernel m k)))) ≤
        4 * p1.leaves := ih1 A B1 fun x hx y hy hv => by
      obtain ⟨hyB, hby⟩ := Finset.mem_filter.mp hy
      simpa [RelProtocol.run, hby] using hp x hx y hyB hv
    rw [hsplit, opOfKernel_add]
    have hadd := finrank_range_add_le
      (opOfKernel (restrictKernel A B0 (univProdKernel m k)))
      (opOfKernel (restrictKernel A B1 (univProdKernel m k)))
    change _ ≤ 4 * (p0.leaves + p1.leaves)
    omega

/-- Exact leaf lower bound for the direct product `U_m × U_k`: `2 ^ (m + k) ≤ 4 * p.leaves`. -/
theorem univ_direct_prod_leaves_lower_bound {m k : Nat} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (p : RelProtocol (ProdInput m k) (ProdInput m k) (Fin m × Fin k))
    (hp : SolvesRel (UnivDirectProd m k) p) :
    2 ^ (m + k) ≤ 4 * p.leaves := by
  have hfull : restrictKernel Finset.univ Finset.univ (univProdKernel m k) = univProdKernel m k := by
    funext x y
    simp [restrictKernel]
  have hrank := finrank_restrict_univProd_le p Finset.univ Finset.univ (fun x _ y _ hv => hp x y hv)
  rw [hfull, finrank_range_univProdKernel hm hk] at hrank
  exact hrank

/-- Exact additive depth lower bound for `U_m × U_k`: `m + k ≤ p.depth + 2`. -/
theorem univ_direct_prod_depth_lower_bound {m k : Nat} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (p : RelProtocol (ProdInput m k) (ProdInput m k) (Fin m × Fin k))
    (hp : SolvesRel (UnivDirectProd m k) p) :
    m + k ≤ p.depth + 2 := by
  apply CompositionalDepth.two_pow_reflects_le
  calc
    2 ^ (m + k) ≤ 4 * p.leaves := univ_direct_prod_leaves_lower_bound hm hk p hp
    _ ≤ 4 * 2 ^ p.depth := Nat.mul_le_mul_left 4 p.leaves_le_pow_depth
    _ = 2 ^ (p.depth + 2) := by
      rw [Nat.pow_add]
      ring

/-- **EIRS (1991/2001) / Håstad–Wigderson (1993) Leaf Lower Bound** for genuine two-stage
Universal Relation composition `U_m ⋄ U_k`: `2 ^ (m + k) ≤ 4 * p.leaves`. -/
theorem univ_two_stage_compose_leaves_lower_bound {m k : Nat} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (p : RelProtocol (TwoStageInput m k) (TwoStageInput m k) (Fin m × Fin k))
    (hp : SolvesRel (UnivCompose m k) p) :
    2 ^ (m + k) ≤ 4 * p.leaves := by
  obtain ⟨hq, _, hleaves⟩ := univ_direct_prod_of_two_stage p hp
  rw [← hleaves]
  exact univ_direct_prod_leaves_lower_bound hm hk _ hq

/-- **EIRS (1991/2001) / Håstad–Wigderson (1993) Additive Depth Lower Bound** for genuine
two-stage Universal Relation composition `U_m ⋄ U_k`: `m + k ≤ p.depth + 2`
(tight to the exact bit at `m = k = 1`). -/
theorem univ_two_stage_compose_depth_lower_bound {m k : Nat} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (p : RelProtocol (TwoStageInput m k) (TwoStageInput m k) (Fin m × Fin k))
    (hp : SolvesRel (UnivCompose m k) p) :
    m + k ≤ p.depth + 2 := by
  obtain ⟨hq, hdepth, _⟩ := univ_direct_prod_of_two_stage p hp
  rw [← hdepth]
  exact univ_direct_prod_depth_lower_bound hm hk _ hq

/-- Tightness witness at `m = 1, k = 1`: `U_1 ⋄ U_1` is solved at depth `0` with `1` leaf,
attaining equality in `1 + 1 = 0 + 2` and `2 ^ (1 + 1) = 4 * 1`. -/
theorem univ_two_stage_compose_tight_at_one :
    let p : RelProtocol (TwoStageInput 1 1) (TwoStageInput 1 1) (Fin 1 × Fin 1) :=
      .leaf (⟨0, by decide⟩, ⟨0, by decide⟩)
    SolvesRel (UnivCompose 1 1) p ∧ p.depth = 0 ∧ p.leaves = 1 ∧ 1 + 1 = p.depth + 2 := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro x y ⟨⟨j, hj⟩, hinner⟩
  have hj0 : j = ⟨0, by decide⟩ := Fin.eq_of_val_eq (by omega)
  subst hj0
  obtain ⟨i, hi⟩ := hinner ⟨0, by decide⟩ hj
  have hi0 : i = ⟨0, by decide⟩ := Fin.eq_of_val_eq (by omega)
  subst hi0
  exact ⟨hj, hi⟩

/-! ## 5. Downward Join to `ProbabilityCore.DonskerVaradhan` & Nonnegative Rectangle Wall -/

def relLeafRects {α β γ : Type} [DecidableEq α] [DecidableEq β] :
    RelProtocol α β γ → Finset (α × β) → List (Finset (α × β))
  | .leaf _, S => [S]
  | .alice ask p0 p1, S =>
      relLeafRects p0 (S.filter fun z => ask z.1 = false) ++
      relLeafRects p1 (S.filter fun z => ask z.1 = true)
  | .bob ask p0 p1, S =>
      relLeafRects p0 (S.filter fun z => ask z.2 = false) ++
      relLeafRects p1 (S.filter fun z => ask z.2 = true)

theorem relLeafRects_length_eq {α β γ : Type} [DecidableEq α] [DecidableEq β]
    (p : RelProtocol α β γ) (S : Finset (α × β)) :
    (relLeafRects p S).length = p.leaves := by
  induction p generalizing S with
  | leaf _ => rfl
  | alice _ p0 p1 ih0 ih1 | bob _ p0 p1 ih0 ih1 =>
    simp [relLeafRects, RelProtocol.leaves, ih0, ih1]

theorem rel_partitionFn_sum_leafRects_eq {α β γ : Type} [DecidableEq α] [DecidableEq β]
    (p : RelProtocol α β γ) (S : Finset (α × β)) (π ℓ : α × β → ℝ) (θ : ℝ) :
    ((relLeafRects p S).map (fun R => partitionFn R π ℓ θ)).sum = partitionFn S π ℓ θ := by
  induction p generalizing S with
  | leaf _ => simp [relLeafRects]
  | alice ask p0 p1 ih0 ih1 | bob ask p0 p1 ih0 ih1 =>
    simp only [relLeafRects, List.map_append, List.sum_append, ih0, ih1]
    exact CompositionalDepth.partitionFn_filter_bit S _ π ℓ θ

theorem relLeafRects_run_constant {α β γ : Type} [DecidableEq α] [DecidableEq β]
    (p : RelProtocol α β γ) (S : Finset (α × β))
    {R : Finset (α × β)} (hR : R ∈ relLeafRects p S) :
    R ⊆ S ∧ ∃ out, ∀ z ∈ R, p.run z.1 z.2 = out := by
  induction p generalizing S with
  | leaf out =>
    simp only [relLeafRects, List.mem_singleton] at hR
    exact ⟨hR.le, out, fun _ _ => rfl⟩
  | alice ask p0 p1 ih0 ih1 | bob ask p0 p1 ih0 ih1 =>
    rcases List.mem_append.mp hR with hl | hr
    · obtain ⟨hsub, out, hout⟩ := ih0 _ hl
      refine ⟨hsub.trans (Finset.filter_subset ..), out, fun z hz => ?_⟩
      simpa [RelProtocol.run, (Finset.mem_filter.mp (hsub hz)).2] using hout z hz
    · obtain ⟨hsub, out, hout⟩ := ih1 _ hr
      refine ⟨hsub.trans (Finset.filter_subset ..), out, fun z hz => ?_⟩
      simpa [RelProtocol.run, (Finset.mem_filter.mp (hsub hz)).2] using hout z hz

def IsRelCombRect {α β : Type} (R : Finset (α × β)) : Prop :=
  ∃ A : Finset α, ∃ B : Finset β, R = A ×ˢ B

def IsRelMono {α β γ : Type} (Rel : SearchRel α β γ) (R : Finset (α × β)) : Prop :=
  ∃ out : γ, ∀ z ∈ R, Rel.valid z.1 z.2 → Rel.accepts z.1 z.2 out

def IsRelMonoRect {α β γ : Type} (Rel : SearchRel α β γ) (R : Finset (α × β)) : Prop :=
  IsRelCombRect R ∧ IsRelMono Rel R

theorem relLeafRects_isCombRect {α β γ : Type} [DecidableEq α] [DecidableEq β]
    (p : RelProtocol α β γ) (S : Finset (α × β)) (hRect : IsRelCombRect S) :
    ∀ R ∈ relLeafRects p S, IsRelCombRect R := by
  induction p generalizing S with
  | leaf _ => simpa [relLeafRects] using hRect
  | alice ask p0 p1 ih0 ih1 =>
    obtain ⟨A, B, rfl⟩ := hRect
    have split (b : Bool) : IsRelCombRect ((A ×ˢ B).filter fun z => ask z.1 = b) :=
      ⟨_, B, Finset.filter_product_left (fun x => ask x = b)⟩
    intro R hR
    exact (List.mem_append.mp hR).elim (ih0 _ (split false) R) (ih1 _ (split true) R)
  | bob ask p0 p1 ih0 ih1 =>
    obtain ⟨A, B, rfl⟩ := hRect
    have split (b : Bool) : IsRelCombRect ((A ×ˢ B).filter fun z => ask z.2 = b) :=
      ⟨A, _, Finset.filter_product_right (fun y => ask y = b)⟩
    intro R hR
    exact (List.mem_append.mp hR).elim (ih0 _ (split false) R) (ih1 _ (split true) R)

theorem relLeafRects_mono {α β γ : Type} [DecidableEq α] [DecidableEq β]
    {Rel : SearchRel α β γ} (p : RelProtocol α β γ) (S : Finset (α × β))
    (solves : SolvesRel Rel p) {R : Finset (α × β)} (hR : R ∈ relLeafRects p S) :
    IsRelMono Rel R := by
  obtain ⟨_, out, hout⟩ := relLeafRects_run_constant p S hR
  exact ⟨out, fun z hz hv => hout z hz ▸ solves z.1 z.2 hv⟩

/-- General Donsker–Varadhan leaf lower bound for arbitrary search-relation protocols,
joining `RelProtocol` directly downward to `ProbabilityCore.DonskerVaradhan`. -/
theorem rel_protocol_dv_leaves_lower_bound {α β γ : Type} [DecidableEq α] [DecidableEq β]
    {Rel : SearchRel α β γ} (p : RelProtocol α β γ) (S : Finset (α × β))
    (π ℓ : α × β → ℝ) (θ : ℝ) {τ : ℝ}
    (hRect : IsRelCombRect S) (solves : SolvesRel Rel p)
    (cap : ∀ R ⊆ S, IsRelMonoRect Rel R → partitionFn R π ℓ θ ≤ τ) :
    partitionFn S π ℓ θ ≤ (p.leaves : ℝ) * τ := by
  rw [← rel_partitionFn_sum_leafRects_eq p]
  calc
    _ ≤ ((relLeafRects p S).map (fun _ => τ)).sum := by
      exact List.sum_le_sum fun R hR =>
        cap R (relLeafRects_run_constant p S hR).1
          ⟨relLeafRects_isCombRect p S hRect R hR, relLeafRects_mono p S solves hR⟩
    _ = ((relLeafRects p S).length : ℝ) * τ := by simp
    _ = (p.leaves : ℝ) * τ := by rw [relLeafRects_length_eq]

/-- General Donsker–Varadhan logarithmic depth lower bound for arbitrary search relations. -/
theorem rel_protocol_dv_log_depth_lower_bound {α β γ : Type} [DecidableEq α] [DecidableEq β]
    {Rel : SearchRel α β γ} (p : RelProtocol α β γ) (S : Finset (α × β))
    (π ℓ : α × β → ℝ) (θ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hz : 0 < partitionFn S π ℓ θ)
    (hRect : IsRelCombRect S) (solves : SolvesRel Rel p)
    (cap : ∀ R ⊆ S, IsRelMonoRect Rel R → partitionFn R π ℓ θ ≤ τ) :
    Real.log (partitionFn S π ℓ θ / τ) ≤ (p.depth : ℝ) * Real.log 2 := by
  have hleaves := rel_protocol_dv_leaves_lower_bound p S π ℓ θ hRect solves cap
  have hpow : (p.leaves : ℝ) ≤ (2 : ℝ) ^ p.depth := by exact_mod_cast p.leaves_le_pow_depth
  have hbound : partitionFn S π ℓ θ ≤ (2 : ℝ) ^ p.depth * τ :=
    hleaves.trans (mul_le_mul_of_nonneg_right hpow hτ.le)
  have hdiv := (div_le_iff₀ hτ).mpr hbound
  simpa only [Real.log_pow] using Real.log_le_log (div_pos hz hτ) hdiv

/-- Min-entropy / rectangle-density depth bound obtained from `DonskerVaradhan` with `ℓ = 0`
and uniform prior `π(z) = 1 / |S|` on a nonempty combinatorial rectangle `S`. -/
theorem dv_uniform_min_entropy_depth_bound {α β γ : Type} [DecidableEq α] [DecidableEq β]
    {Rel : SearchRel α β γ} (p : RelProtocol α β γ) (S : Finset (α × β))
    (hS : S.Nonempty) (hRect : IsRelCombRect S) (solves : SolvesRel Rel p)
    {M : ℝ} (hM : 0 < M)
    (cap : ∀ R ⊆ S, IsRelMonoRect Rel R → (R.card : ℝ) ≤ M) :
    Real.log ((S.card : ℝ) / M) ≤ (p.depth : ℝ) * Real.log 2 := by
  let π : α × β → ℝ := fun _ => (1 : ℝ) / (S.card : ℝ)
  let ℓ : α × β → ℝ := fun _ => 0
  have hScardPos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hZ : partitionFn S π ℓ 1 = 1 := by
    simp [partitionFn, π, ℓ]
    exact mul_inv_cancel₀ hScardPos.ne'
  have hτ : 0 < M / (S.card : ℝ) := div_pos hM hScardPos
  have hcap : ∀ R ⊆ S, IsRelMonoRect Rel R → partitionFn R π ℓ 1 ≤ M / (S.card : ℝ) := by
    intro R hRS hMono
    have hR : partitionFn R π ℓ 1 = (R.card : ℝ) / (S.card : ℝ) := by
      simp [partitionFn, π, ℓ, div_eq_mul_inv]
    rw [hR]
    exact div_le_div_of_nonneg_right (cap R hRS hMono) hScardPos.le
  have hbound := rel_protocol_dv_log_depth_lower_bound p S π ℓ 1 hτ (by linarith) hRect solves hcap
  rw [hZ, one_div_div] at hbound
  exact hbound

/-- Explicit nonnegative monochromatic rectangle wall for `U_m × U_k` (`1 ≤ m`, `1 ≤ k`):
fixing the first outer bit `(0, 1)` and first inner bit `(0, 1)` produces a monochromatic
combinatorial rectangle covering exactly `1 / 16` of the entire product space, capping any
uniform nonnegative rectangle-area bound at `4` bits while signed tensor rank gives `m + k - 2`. -/
theorem univ_direct_prod_nonneg_leaf_wall {m k : Nat} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    let j0 : Fin m := ⟨0, hm⟩
    let i0 : Fin k := ⟨0, hk⟩
    let A0 : Finset (ProdInput m k) := Finset.univ.filter fun x => x.1 j0 = false ∧ x.2 i0 = false
    let B0 : Finset (ProdInput m k) := Finset.univ.filter fun y => y.1 j0 = true ∧ y.2 i0 = true
    let R0 : Finset (ProdInput m k × ProdInput m k) := A0 ×ˢ B0
    IsRelMonoRect (UnivDirectProd m k) R0 ∧
      16 * R0.card = Fintype.card (ProdInput m k × ProdInput m k) := by
  intro j0 i0 A0 B0 R0
  refine ⟨⟨⟨A0, B0, rfl⟩, ⟨(j0, i0), ?_⟩⟩, ?_⟩
  · intro z hz _
    obtain ⟨hzA, hzB⟩ := Finset.mem_product.mp hz
    obtain ⟨hx1, hx2⟩ := (Finset.mem_filter.mp hzA).2
    obtain ⟨hy1, hy2⟩ := (Finset.mem_filter.mp hzB).2
    exact ⟨by rw [hx1, hy1]; decide, by rw [hx2, hy2]; decide⟩
  · have hhalf : ∀ (n : Nat) (idx : Fin n) (b : Bool),
        2 * (Finset.univ.filter fun w : Word n => w idx = b).card = 2 ^ n := by
      intro n idx b
      let flip : Word n → Word n := fun w t => if t = idx then !(w t) else w t
      have hbij : (Finset.univ.filter fun w : Word n => w idx = b).card =
          (Finset.univ.filter fun w : Word n => w idx = !b).card := by
        refine Finset.card_bij (fun w _ => flip w) ?_ ?_ ?_
        · intro w hw
          have hwb := (Finset.mem_filter.mp hw).2
          simp [flip, hwb]
        · intro w₁ _ w₂ _ heq
          funext t
          have ht := congrFun heq t
          by_cases hti : t = idx
          · subst hti
            simp only [flip, ↓reduceIte] at ht
            cases hw1 : w₁ t <;> cases hw2 : w₂ t <;> simp_all
          · simpa [flip, hti] using ht
        · intro w hw
          refine ⟨flip w, ?_, ?_⟩
          · have hwb := (Finset.mem_filter.mp hw).2
            simp [flip, hwb]
          · funext t
            by_cases hti : t = idx
            · subst hti; simp [flip]
            · simp [flip, hti]
      have hpart : (Finset.univ.filter fun w : Word n => w idx = b).card +
          (Finset.univ.filter fun w : Word n => w idx = !b).card = 2 ^ n := by
        rw [← Finset.card_union_of_disjoint]
        · have hunion : (Finset.univ.filter fun w : Word n => w idx = b) ∪
              (Finset.univ.filter fun w : Word n => w idx = !b) = Finset.univ := by
            ext w
            cases h : w idx <;> cases b <;> simp [h]
          rw [hunion, Finset.card_univ, card_word_eq]
        · refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
          have h1 := (Finset.mem_filter.mp hw1).2
          have h2 := (Finset.mem_filter.mp hw2).2
          have hc : b = !b := h1.symm.trans h2
          cases b <;> cases hc
      omega
    have hprodCard : ∀ (b1 b2 : Bool),
        4 * (Finset.univ.filter fun z : ProdInput m k => z.1 j0 = b1 ∧ z.2 i0 = b2).card =
        2 ^ m * 2 ^ k := by
      intro b1 b2
      have hEq : (Finset.univ.filter fun z : ProdInput m k => z.1 j0 = b1 ∧ z.2 i0 = b2) =
          (Finset.univ.filter fun a : Word m => a j0 = b1) ×ˢ
          (Finset.univ.filter fun u : Word k => u i0 = b2) := by
        ext ⟨a, u⟩
        simp
      rw [hEq, Finset.card_product]
      have h1 := hhalf m j0 b1
      have h2 := hhalf k i0 b2
      calc
        4 * ((Finset.univ.filter fun a : Word m => a j0 = b1).card *
             (Finset.univ.filter fun u : Word k => u i0 = b2).card)
          = (2 * (Finset.univ.filter fun a : Word m => a j0 = b1).card) *
            (2 * (Finset.univ.filter fun u : Word k => u i0 = b2).card) := by ring
        _ = 2 ^ m * 2 ^ k := by rw [h1, h2]
    have hA : 4 * A0.card = 2 ^ m * 2 ^ k := hprodCard false false
    have hB : 4 * B0.card = 2 ^ m * 2 ^ k := hprodCard true true
    have hFull : Fintype.card (ProdInput m k × ProdInput m k) = (2 ^ m * 2 ^ k) * (2 ^ m * 2 ^ k) := by
      simp [Fintype.card_prod]
    rw [hFull]
    calc
      16 * R0.card = (4 * A0.card) * (4 * B0.card) := by
        simp only [R0, Finset.card_product]
        ring
      _ = (2 ^ m * 2 ^ k) * (2 ^ m * 2 ^ k) := by rw [hA, hB]

end

end KRWComposition
