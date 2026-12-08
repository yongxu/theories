import DaoliGrammar.Substrate
import DaoliGrammar.UniversalCombinators

/-!
# CognitiveSubstrate.ComputationFiber

Strictly `0`-axiom `Init`-only computability, confluence, and headroom fiber:
1. Fuelled partial evaluators (`FuelFamily`, `FuelMonotone`, `UniversalEval`,
   `universal_invariance`, `chaitin_sound_certifier_wall`, bridged by `DaoliL2HostBridge`).
2. Constructive well-founded Newman's lemma (`newman_confluence`) over unified `VReach`.
3. Non-monotone anchor headroom downgrade (`HeadroomSpec`, `openEnded_upgrade_down_witness`).
-/

set_option genInjectivity false

namespace CognitiveSubstrate

universe u

/-! ## 1. Fuelled Partial Evaluators, Universality & Chaitin Wall (`#088` Core) -/

/-- Numbered family of fuelled partial functions `(index, input, fuel) ↦ Option output`. -/
def FuelFamily : Type := Nat → Nat → Nat → Option Nat

def FuelMonotone (run : FuelFamily) : Prop :=
  ∀ e w f x, run e w f = some x → run e w (f + 1) = some x

theorem fuelMonotone_add (run : FuelFamily) (hm : FuelMonotone run) (e w x : Nat) :
    ∀ f d : Nat, run e w f = some x → run e w (f + d) = some x
  | _, 0, h => h
  | f, d + 1, h => hm e w (f + d) x (fuelMonotone_add run hm e w x f d h)

def Computes (run : FuelFamily) (e w x : Nat) : Prop :=
  ∃ f : Nat, run e w f = some x

private theorem computes_unique_aux (run : FuelFamily) (hm : FuelMonotone run) {e w x y : Nat}
    (hx : Computes run e w x) (hy : Computes run e w y) : x = y := by
  rcases hx with ⟨f₁, hf₁⟩
  rcases hy with ⟨f₂, hf₂⟩
  have h1 : run e w (f₁ + f₂) = some x := fuelMonotone_add run hm e w x f₁ f₂ hf₁
  have h2 : run e w (f₁ + f₂) = some y := by
    rw [Nat.add_comm]
    exact fuelMonotone_add run hm e w y f₂ f₁ hf₂
  exact Option.some.inj (h1.symm.trans h2)

/-- Universal member `U` under pairing `pair e w`. -/
def UniversalEval (run : FuelFamily) (U : Nat) (pair : Nat → Nat → Nat) : Prop :=
  ∀ e w x, Computes run e w x ↔ Computes run U (pair e w) x

/-- Pairing overhead bound relative to a description size function `size`. -/
def PairingOverhead (size : Nat → Nat) (pair : Nat → Nat → Nat) (o : Nat → Nat) : Prop :=
  ∀ e w, size (pair e w) ≤ size w + o e

def DescribedWithin (run : FuelFamily) (size : Nat → Nat) (e k x : Nat) : Prop :=
  ∃ w : Nat, size w ≤ k ∧ Computes run e w x

/-- **Universal invariance (`0` axioms):** whatever `e` describes within `k`, universal `U`
describes within `k + o e`. -/
theorem universal_invariance (run : FuelFamily) (size o : Nat → Nat) (U : Nat)
    (pair : Nat → Nat → Nat) (hU : UniversalEval run U pair)
    (hOvh : PairingOverhead size pair o) {e k x : Nat}
    (hDesc : DescribedWithin run size e k x) :
    DescribedWithin run size U (k + o e) x := by
  rcases hDesc with ⟨w, hsz, hcomp⟩
  exact ⟨pair e w, Nat.le_trans (hOvh e w) (Nat.add_le_add_right hsz (o e)), (hU e w x).mp hcomp⟩

/-- A sound certifier `s` outputs on `n` only values having NO description within `n` under `U`. -/
def SoundComplexityCertifier (run : FuelFamily) (size : Nat → Nat) (U s : Nat) : Prop :=
  ∀ n x, Computes run s n x → ¬ DescribedWithin run size U n x

/-- **Berry/Chaitin Sound-Certifier Wall (`0` axioms, `#088` core):**
for every `n` with enough room (`size n + o s ≤ n`), a sound certifier `s` outputs nothing on `n`. -/
theorem chaitin_sound_certifier_wall (run : FuelFamily) (size o : Nat → Nat) (U s : Nat)
    (pair : Nat → Nat → Nat) (hU : UniversalEval run U pair)
    (hOvh : PairingOverhead size pair o)
    (hSound : SoundComplexityCertifier run size U s)
    {n : Nat} (hRoom : size n + o s ≤ n) :
    ∀ x, ¬ Computes run s n x := by
  intro x hComp
  rcases universal_invariance run size o U pair hU hOvh ⟨n, Nat.le_refl (size n), hComp⟩ with
    ⟨d, hd, hUc⟩
  exact hSound n x hComp ⟨d, Nat.le_trans hd hRoom, hUc⟩

/-! ## 2. Finite List Membership, Deduplication & FlatMap Distinctness (`#072`, `#092`) -/

abbrev InList {α : Type u} (x : α) (xs : List α) : Prop := x ∈ xs

abbrev ListDistinct {α : Type u} (xs : List α) : Prop := Becoming.Distinct xs

abbrev memNat (x : Nat) (xs : List Nat) : Bool := xs.contains x

def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs =>
    let rest := dedupNat xs
    match memNat x rest with | true => rest | false => x :: rest

/-- Deduplication always yields a duplicate-free list (`#092`: `GenerativeViability.Core.distinct_dedupNat`). -/
theorem distinct_dedupNat : ∀ l : List Nat, ListDistinct (dedupNat l)
  | [] => trivial
  | x :: xs => by
    dsimp [dedupNat]
    cases hm : memNat x (dedupNat xs) with
    | true => exact distinct_dedupNat xs
    | false => exact ⟨Becoming.ListTests.contains_false_iff.mp hm, distinct_dedupNat xs⟩

def DisjointLists {α : Type u} (l₁ l₂ : List α) : Prop :=
  ∀ x, InList x l₁ → InList x l₂ → False

abbrev listFlatMap {α : Type u} {β : Type v} (f : α → List β) (xs : List α) : List β :=
  xs.flatMap f

/-- Pairwise-disjoint `flatMap` distinctness (`#072`: `ScaleIrreducibility.Core.distinct_append_flatMap`). -/
theorem distinct_append_flatMap {α : Type u} {β : Type v} (f : α → List β) :
    ∀ xs : List α,
      ListDistinct xs →
      (∀ x, InList x xs → ListDistinct (f x)) →
      (∀ x₁ x₂, InList x₁ xs → InList x₂ xs → x₁ ≠ x₂ → DisjointLists (f x₁) (f x₂)) →
      ListDistinct (listFlatMap f xs)
  | [], _, _, _ => trivial
  | x :: xs, ⟨hnin, hdx⟩, hdistF, hpair => by
    have hfx : ListDistinct (f x) := hdistF x (.head xs)
    have hrec : ListDistinct (listFlatMap f xs) :=
      distinct_append_flatMap f xs hdx
        (fun z hz => hdistF z (.tail x hz))
        (fun a b ha hb hne => hpair a b (.tail x ha) (.tail x hb) hne)
    refine Becoming.distinct_append hfx hrec ?_
    intro y hyx hyrest
    rcases Becoming.ListTests.mem_flatMap_iff.mp hyrest with ⟨x', hx', hyx'⟩
    exact hpair x x' (.head xs) (.tail x hx') (fun heq => hnin (heq ▸ hx')) y hyx hyx'

/-! ## 3. Constructive `0`-Axiom Newman's Lemma (`#007`, Folded onto `VReach`) -/

abbrev RStar {α : Type u} (R : α → α → Prop) : α → α → Prop := VReach R

theorem rstar_trans {α : Type u} {R : α → α → Prop} {x y z : α}
    (h1 : RStar R x y) (h2 : RStar R y z) : RStar R x z :=
  VReach.trans h1 h2

theorem rstar_single {α : Type u} {R : α → α → Prop} {x y : α} (h : R x y) : RStar R x y :=
  VReach.single h

def Joinable {α : Type u} (R : α → α → Prop) (y z : α) : Prop :=
  ∃ w, RStar R y w ∧ RStar R z w

def LocallyConfluent {α : Type u} (R : α → α → Prop) : Prop :=
  ∀ x y z, R x y → R x z → Joinable R y z

def ConfluentAt {α : Type u} (R : α → α → Prop) (x : α) : Prop :=
  ∀ y z, RStar R x y → RStar R x z → Joinable R y z

/-- Constructive well-founded Newman's lemma (`#007`, `0` axioms). -/
theorem newman_confluence {α : Type u} (R : α → α → Prop)
    (hwf : WellFounded (fun y x => R x y)) (hloc : LocallyConfluent R) :
    ∀ x, ConfluentAt R x := by
  intro x
  refine hwf.induction x ?_
  intro a ih y z hay haz
  cases hay with
  | inl hEq => exact ⟨z, hEq ▸ haz, VReach.refl z⟩
  | inr hRy =>
    cases haz with
    | inl hEq => exact ⟨y, VReach.refl y, hEq ▸ Or.inr hRy⟩
    | inr hRz =>
      have step_cases : ∀ {u v : α}, Becoming.Kernel.FiniteCounting.Reach R u v →
          ∃ b, R u b ∧ VReach R b v := fun h => match h with
        | .one hab => ⟨_, hab, VReach.refl _⟩
        | .more hab hbv => ⟨_, hab, Or.inr hbv⟩
      rcases step_cases hRy with ⟨b, hab, hby⟩
      rcases step_cases hRz with ⟨c, hac, hcz⟩
      rcases hloc a b c hab hac with ⟨u, hbu, hcu⟩
      rcases ih b hab y u hby hbu with ⟨v, hyv, huv⟩
      have hcv : VReach R c v := VReach.trans hcu huv
      rcases ih c hac v z hcv hcz with ⟨w, hvw, hzw⟩
      exact ⟨w, VReach.trans hyv hvw, hzw⟩

/-! ## 4. Multi-Step Catalytic Exponential Branching (`#018`) -/

abbrev natPow (k t : Nat) : Nat := k ^ t

/-- Multi-step exponential branching bound along homogeneous catalytic growth (`#018`, `0` axioms). -/
theorem catalytic_branching_power_le (sz : Nat → Nat) (S k : Nat)
    (hstep : ∀ j, sz (S + j) * k ≤ sz (S + j + 1)) :
    ∀ T : Nat, sz S * natPow k T ≤ sz (S + T)
  | 0 => by change sz S * 1 ≤ sz S; rw [Nat.mul_one]; exact Nat.le_refl _
  | t + 1 => by
    change sz S * (natPow k t * k) ≤ sz (S + t + 1)
    have hmul : (sz S * natPow k t) * k ≤ sz (S + t) * k :=
      Nat.mul_le_mul_right k (catalytic_branching_power_le sz S k hstep t)
    rw [← Becoming.mul_assoc_nat]
    exact Nat.le_trans hmul (hstep t)

/-! ## 5. Unified Combinators & Resolving the `8/125` Ring-1 Items -/

/-! ### 5.1 `#006`: Strict Rank-Guarded DAG with Transitive `linkIf` (`FinDAG`) -/

structure FinDAG (α : Type u) where
  rank : α → Nat
  edge : α → α → Prop
  guarded : ∀ x y, edge x y → rank x < rank y

theorem FinDAG.rank_lt_of_reach {α : Type u} (G : FinDAG α) :
    ∀ {x y : α}, Becoming.Kernel.FiniteCounting.Reach G.edge x y → G.rank x < G.rank y
  | _, _, .one h => G.guarded _ _ h
  | _, _, .more h rest => Nat.lt_trans (G.guarded _ _ h) (G.rank_lt_of_reach rest)

theorem FinDAG.ordered_of_strict_guarded_edges {α : Type u} (G : FinDAG α) :
    (∀ x y, Becoming.Kernel.FiniteCounting.Reach G.edge x y → G.rank x < G.rank y) ∧
      (∀ x, ¬ Becoming.Kernel.FiniteCounting.Reach G.edge x x) :=
  ⟨fun _ _ hr => G.rank_lt_of_reach hr,
   fun x hcyc => Nat.lt_irrefl (G.rank x) (G.rank_lt_of_reach hcyc)⟩

private theorem rawLinkIf_rank_lt {α : Type u} (G : FinDAG α) (cond : α → α → Prop) :
    ∀ {x y : α},
      Becoming.Kernel.FiniteCounting.Reach
        (fun a b => G.edge a b ∨ (cond a b ∧ G.rank a < G.rank b)) x y →
      G.rank x < G.rank y
  | _, _, .one (.inl h) => G.guarded _ _ h
  | _, _, .one (.inr ⟨_, hlt⟩) => hlt
  | _, _, .more (.inl h) rest => Nat.lt_trans (G.guarded _ _ h) (rawLinkIf_rank_lt G cond rest)
  | _, _, .more (.inr ⟨_, hlt⟩) rest => Nat.lt_trans hlt (rawLinkIf_rank_lt G cond rest)

/-- Transitive strict rank-guarded closure of conditional edge insertion `linkIf`. -/
def FinDAG.linkIf {α : Type u} (G : FinDAG α) (cond : α → α → Prop) : FinDAG α where
  rank := G.rank
  edge x y :=
    Becoming.Kernel.FiniteCounting.Reach
      (fun a b => G.edge a b ∨ (cond a b ∧ G.rank a < G.rank b)) x y
  guarded _ _ hr := rawLinkIf_rank_lt G cond hr

theorem FinDAG.linkIf_ordered_cor {α : Type u} (G : FinDAG α) (cond : α → α → Prop) :
    (∀ a b c, (G.linkIf cond).edge a b → (G.linkIf cond).edge b c → (G.linkIf cond).edge a c) ∧
      (∀ x, ¬ Becoming.Kernel.FiniteCounting.Reach (G.linkIf cond).edge x x) :=
  ⟨fun _ _ _ hab hbc => Becoming.Kernel.FiniteCounting.Reach.trans hab hbc,
   ((G.linkIf cond).ordered_of_strict_guarded_edges).2⟩

theorem FinDAG.third_ordered_cor {α : Type u} (G : FinDAG α)
    {a b c : α} (hab : G.edge a b) (hbc : G.edge b c) :
    (G.linkIf (fun x z => x = a ∧ z = c)).edge a c ∧
    (G.linkIf (fun x z => x = a ∧ z = c)).rank a <
      (G.linkIf (fun x z => x = a ∧ z = c)).rank c ∧
    ∀ x, ¬ Becoming.Kernel.FiniteCounting.Reach
      (G.linkIf (fun u v => u = a ∧ v = c)).edge x x :=
  ⟨Becoming.Kernel.FiniteCounting.Reach.more (.inl hab) (.one (.inl hbc)),
   Nat.lt_trans (G.guarded a b hab) (G.guarded b c hbc),
   (G.linkIf_ordered_cor (fun u v => u = a ∧ v = c)).2⟩

/-! ### 5.2 `#005`: Downward-Closed Stable Partition Linear Extension (`frontPos`) -/

private def countPrefix (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countPrefix p n + match p n with | true => 1 | false => 0

abbrev countTruePrefix (p : Nat → Bool) : Nat → Nat := countPrefix p

abbrev countFalsePrefix (p : Nat → Bool) : Nat → Nat := countPrefix (fun i => !p i)

def frontPos (p : Nat → Bool) (n x : Nat) : Nat :=
  match p x with
  | true => countTruePrefix p x
  | false => countTruePrefix p n + countFalsePrefix p x

private theorem countPrefix_mono (p : Nat → Bool) :
    ∀ {a b : Nat}, a ≤ b → countPrefix p a ≤ countPrefix p b
  | _, 0, h => Nat.le_zero.mp h ▸ Nat.le_refl _
  | _, _ + 1, h => match Nat.eq_or_lt_of_le h with
    | .inl hEq => hEq ▸ Nat.le_refl _
    | .inr hLt => Nat.le_trans (countPrefix_mono p (Nat.le_of_lt_succ hLt)) (Nat.le_add_right _ _)

private theorem countPrefix_lt_of_true (p : Nat → Bool) {a b : Nat}
    (hLt : a < b) (hTrue : p a = true) : countPrefix p a < countPrefix p b := by
  have hStep : countPrefix p a + 1 ≤ countPrefix p (a + 1) := by
    change countPrefix p a + 1 ≤ countPrefix p a + match p a with | true => 1 | false => 0
    rw [hTrue]; exact Nat.le_refl _
  exact Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hStep) (countPrefix_mono p hLt)

/-- Downward-closed stable-partition linear extension (`#005`, `0` axioms). -/
theorem stable_partition_front_extension (p : Nat → Bool) (n : Nat)
    (lt : Nat → Nat → Prop)
    (hSub : ∀ a b, lt a b → a < b)
    (hDownClosed : ∀ a b, lt a b → p b = true → p a = true) :
    (∀ j x, j < n → p j = true → p x = false → frontPos p n j < frontPos p n x) ∧
      (∀ x y, x < n → lt x y → frontPos p n x < frontPos p n y) := by
  refine ⟨?_, ?_⟩
  · intro j x hj hTrue hFalse
    unfold frontPos; rw [hTrue, hFalse]
    exact Nat.lt_of_lt_of_le (countPrefix_lt_of_true p hj hTrue) (Nat.le_add_right _ _)
  · intro x y hxLtN hxy
    have hLt : x < y := hSub x y hxy
    unfold frontPos
    cases hx : p x with
    | true => cases hy : p y with
      | true => exact countPrefix_lt_of_true p hLt hx
      | false => exact Nat.lt_of_lt_of_le (countPrefix_lt_of_true p hxLtN hx) (Nat.le_add_right _ _)
    | false => cases hy : p y with
      | true => exact absurd (hx.symm.trans (hDownClosed x y hxy hy)) Bool.false_ne_true
      | false =>
        exact Nat.add_lt_add_left
          (countPrefix_lt_of_true (fun i => !p i) hLt (by dsimp only; rw [hx]; rfl))
          (countTruePrefix p n)

/-! ### 5.3 `#014`: Sparse GF(2) Inner Product (`sparseF2Dot` + pair bridge) -/

def sparseF2Dot (supp : List Nat) (v : Nat → Bool) : Bool :=
  match supp with
  | [] => false
  | i :: rest => Bool.xor (v i) (sparseF2Dot rest v)

theorem sparseF2Dot_pair (i j : Nat) (v : Nat → Bool) :
    sparseF2Dot [i, j] v = Bool.xor (v i) (v j) := by
  change Bool.xor (v i) (Bool.xor (v j) false) = Bool.xor (v i) (v j)
  cases v j <;> rfl

theorem sparseF2Dot_xor_linear (supp : List Nat) (u v : Nat → Bool) :
    sparseF2Dot supp (fun i => Bool.xor (u i) (v i)) =
      Bool.xor (sparseF2Dot supp u) (sparseF2Dot supp v) := by
  induction supp with
  | nil => rfl
  | cons i rest ih =>
    change Bool.xor (Bool.xor (u i) (v i)) (sparseF2Dot rest (fun j => Bool.xor (u j) (v j))) =
      Bool.xor (Bool.xor (u i) (sparseF2Dot rest u)) (Bool.xor (v i) (sparseF2Dot rest v))
    rw [ih]
    cases u i <;> cases v i <;> cases sparseF2Dot rest u <;> cases sparseF2Dot rest v <;> rfl

theorem sparseF2Dot_zero_of_outside (supp : List Nat) (v : Nat → Bool)
    (hZero : ∀ i, InList i supp → v i = false) :
    sparseF2Dot supp v = false := by
  induction supp with
  | nil => rfl
  | cons i rest ih =>
    change Bool.xor (v i) (sparseF2Dot rest v) = false
    rw [hZero i (.head rest), ih (fun j hj => hZero j (.tail i hj))]; rfl

/-! ### 5.4 `#024`: Trajectory Blanket Readout Equivalence (`SensorTrajectoryBridge`) -/

structure SensorTrajectoryBridge (State : Type u) where
  sensory : (Nat → State) → Nat → Bool
  probe : State → Bool
  specQ : State → Prop
  read_spec : ∀ s, specQ s ↔ probe s = true
  succ_read : ∀ (ext : Nat → State) (t : Nat), sensory ext (t + 1) = probe (ext t)

/-- Genuine trajectory readout equivalence (`#024`, `0` axioms). -/
theorem SensorTrajectoryBridge.blanket_iff_through {State : Type u}
    (B : SensorTrajectoryBridge State) (ext₁ ext₂ : Nat → State) (n : Nat)
    (hInit : B.sensory ext₁ 0 = B.sensory ext₂ 0) :
    (∀ k, k < n + 2 → B.sensory ext₁ k = B.sensory ext₂ k) ↔
      Becoming.Kernel.Modal.ContextEq
        (fun t (ext : Nat → State) => t ≤ n ∧ B.specQ (ext t)) ext₁ ext₂ := by
  constructor
  · intro hAgree t
    have hProbe : ∀ ht : t ≤ n, B.probe (ext₁ t) = B.probe (ext₂ t) := fun ht =>
      (B.succ_read ext₁ t).symm.trans
        ((hAgree (t + 1) (Nat.succ_lt_succ (Nat.lt_succ_of_le ht))).trans (B.succ_read ext₂ t))
    exact ⟨fun ⟨ht, hq₁⟩ => ⟨ht, (B.read_spec (ext₂ t)).mpr ((hProbe ht).symm.trans ((B.read_spec (ext₁ t)).mp hq₁))⟩,
           fun ⟨ht, hq₂⟩ => ⟨ht, (B.read_spec (ext₁ t)).mpr ((hProbe ht).trans ((B.read_spec (ext₂ t)).mp hq₂))⟩⟩
  · intro hCtx k hk
    cases k with
    | zero => exact hInit
    | succ t =>
      have ht : t ≤ n := Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hk)
      have hEqQ : B.specQ (ext₁ t) ↔ B.specQ (ext₂ t) :=
        ⟨fun h => ((hCtx t).mp ⟨ht, h⟩).2, fun h => ((hCtx t).mpr ⟨ht, h⟩).2⟩
      have hEqP : B.probe (ext₁ t) = true ↔ B.probe (ext₂ t) = true :=
        (B.read_spec (ext₁ t)).symm.trans (hEqQ.trans (B.read_spec (ext₂ t)))
      exact (B.succ_read ext₁ t).trans ((Becoming.bool_eq_of_iff hEqP).trans (B.succ_read ext₂ t).symm)

/-! ### 5.5 `#003`: Coproduct Range Widening (`RangeIncludes`, `RangeWidens`, `rangeWidens_coproduct`) -/

def RangeIncludes {Run : Type u} {State : Type v} {Item : Type w}
    (eval : Run → Nat → State) (P : State → Item → Prop) (r₁ r₂ : Run) : Prop :=
  ∀ t x, P (eval r₂ t) x → P (eval r₁ t) x

def RangeWidens {Run : Type u} {State : Type v} {Item : Type w}
    (eval : Run → Nat → State) (P : State → Item → Prop) (r₁ r₂ : Run) : Prop :=
  RangeIncludes eval P r₁ r₂ ∧ ∃ t x, P (eval r₁ t) x ∧ ¬ P (eval r₂ t) x

theorem rangeWidens_coproduct {Run : Type u} {State : Type v}
    {Item₁ Item₂ : Type w}
    (eval : Run → Nat → State)
    (A : State → Item₁ → Prop) (B : State → Item₂ → Prop)
    {r₁ r₂ : Run}
    (hWid : RangeWidens eval A r₁ r₂)
    (hInc : RangeIncludes eval B r₁ r₂) :
    RangeWidens eval (fun s => Sum.elim (A s) (B s)) r₁ r₂ :=
  ⟨fun t x hx => match x with | .inl a => hWid.1 t a hx | .inr b => hInc t b hx,
   match hWid.2 with | ⟨t, a, ha₁, hna₂⟩ => ⟨t, .inl a, ha₁, hna₂⟩⟩

/-- Honest 1-node `fromOne` vs `antichain` coproduct widening witness (`#003`, `0` axioms). -/
theorem fromOne_coproduct_widening_witness :
    RangeWidens (fun (r : Nat → Nat) (t : Nat) => r t)
      (fun sz => Sum.elim (fun i : Nat => i < sz) (fun (_ : Unit) => False))
      (fun t => 1 + t) (fun t => t) :=
  rangeWidens_coproduct (fun (r : Nat → Nat) (t : Nat) => r t)
    (fun sz (i : Nat) => i < sz) (fun _ (_ : Unit) => False)
    ⟨fun t _ hi => Nat.lt_of_lt_of_le hi (Nat.le_add_left t 1),
     0, 0, Nat.zero_lt_succ 0, Nat.not_lt_zero 0⟩
    (fun _ _ hf => hf)

/-! ### 5.6 `#035`: Dense-Below Non-Cover at Fixed `top` & `OmegaPlusOne` (`DenseBelowNoCover`) -/

def IsStrictCover {α : Type u} (lt : α → α → Prop) (x y : α) : Prop :=
  lt x y ∧ ∀ z, lt x z → ¬ lt z y

/-- Local dense-below non-cover at a fixed target `top` (`#035`, `0` axioms). -/
theorem DenseBelowNoCover {α : Type u} (lt : α → α → Prop) (top : α)
    (hDenseBelow : ∀ x, lt x top → ∃ z, lt x z ∧ lt z top) :
    ∀ x : α, ¬ IsStrictCover lt x top := fun x ⟨hxTop, hNoBetween⟩ =>
  match hDenseBelow x hxTop with | ⟨z, hxz, hzTop⟩ => hNoBetween z hxz hzTop

def omegaPrec : Option Nat → Option Nat → Prop
  | some a, some b => a < b
  | some _, none => True
  | none, some _ => False
  | none, none => False

/-- Concrete `ω + 1` (`Option Nat`) verification: no element covers the top `none` (`#035`). -/
theorem omegaPlusOne_no_link_into_top (x : Option Nat) :
    ¬ IsStrictCover omegaPrec x none :=
  DenseBelowNoCover omegaPrec none
    (fun y hy => match y with | none => nomatch hy | some a => ⟨some (a + 1), Nat.lt_succ_self a, trivial⟩) x

/-! ### 5.7 `#008`: Honest Finite Cayley Witness -/

inductive Fin3Word : Type where
  | w012 | w021 | w102 | w120 | w201 | w210

def applySwap3 (idx : Nat) : Fin3Word → Fin3Word
  | .w012 => match idx with | 0 => .w102 | 1 => .w021 | _ + 2 => .w012
  | .w021 => match idx with | 0 => .w201 | 1 => .w012 | _ + 2 => .w021
  | .w102 => match idx with | 0 => .w012 | 1 => .w120 | _ + 2 => .w102
  | .w120 => match idx with | 0 => .w210 | 1 => .w102 | _ + 2 => .w120
  | .w201 => match idx with | 0 => .w021 | 1 => .w210 | _ + 2 => .w201
  | .w210 => match idx with | 0 => .w120 | 1 => .w201 | _ + 2 => .w210

def applySwaps3 : List Nat → Fin3Word → Fin3Word
  | [], w => w
  | k :: rest, w => applySwaps3 rest (applySwap3 k w)

def ValidSwaps3 (swaps : List Nat) : Prop :=
  ∀ k, InList k swaps → k < 2

theorem decide_in_swap_block (blk : List Nat) (k : Nat) :
    InList k blk ∨ ¬ InList k blk :=
  match h : memNat k blk with
  | true => Or.inl (Becoming.ListTests.contains_true_iff.mp h)
  | false => Or.inr (Becoming.ListTests.contains_false_iff.mp h)

/-- Honest finite Cayley rearrangement witness (`#008`, `0` axioms). -/
theorem cayley_block_rearranges_witness :
    (applySwaps3 [1] .w021 = .w012 ∧ ValidSwaps3 [1]) ∧
    (applySwaps3 [0] .w102 = .w012 ∧ ValidSwaps3 [0]) ∧
    (applySwaps3 [1, 0] .w201 = .w120 ∧ ValidSwaps3 [1, 0]) := by
  refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
  · intro _ hk; cases hk with | head => exact Nat.lt_succ_self 1 | tail _ ht => nomatch ht
  · intro _ hk; cases hk with | head => exact Nat.zero_lt_succ 1 | tail _ ht => nomatch ht
  · intro _ hk; cases hk with | head => exact Nat.lt_succ_self 1 | tail _ ht =>
      cases ht with | head => exact Nat.zero_lt_succ 1 | tail _ ht2 => nomatch ht2

/-! ### 5.8 `#020`: Anchor-Headroom Non-Monotone Downgrade (`HeadroomSpec`) -/

structure HeadroomSpec (Epoch : Type u) where
  anchorFloor : Nat
  siteMargin : Epoch → Nat
  anchorPreserved : Nat → Epoch → Prop

def HeadroomSpec.hasHeadroom {Epoch : Type u} (H : HeadroomSpec Epoch)
    (e : Epoch) (reserve : Nat) : Prop :=
  H.anchorFloor + H.siteMargin e ≤ reserve ∧ H.anchorPreserved reserve e

/-- Anchor-headroom non-monotone downgrade (`#020`, `0` axioms). -/
theorem HeadroomSpec.nonmonotone_downgrade {Epoch : Type u} (H : HeadroomSpec Epoch)
    {e e' : Epoch} {reserve : Nat}
    (hDown : H.siteMargin e' ≤ H.siteMargin e)
    (hHigh : H.anchorFloor + H.siteMargin e ≤ reserve)
    (hAnchor : H.anchorPreserved reserve e') :
    H.hasHeadroom e' reserve :=
  ⟨Nat.le_trans (Nat.add_le_add_left hDown H.anchorFloor) hHigh, hAnchor⟩

def unboundedEpochSpec : HeadroomSpec Nat where
  anchorFloor := 3
  siteMargin e := e + 1
  anchorPreserved r _ := 3 ≤ r

theorem openEnded_upgrade_down_witness (e r : Nat) (hr : 4 ≤ r) :
    unboundedEpochSpec.hasHeadroom 0 r ∧
    (3 + (e + 1) ≤ r → unboundedEpochSpec.hasHeadroom e r) :=
  ⟨⟨hr, Nat.le_trans (Nat.le_succ 3) hr⟩, fun hHigh => ⟨hHigh, Nat.le_trans (Nat.le_succ 3) hr⟩⟩

end CognitiveSubstrate
