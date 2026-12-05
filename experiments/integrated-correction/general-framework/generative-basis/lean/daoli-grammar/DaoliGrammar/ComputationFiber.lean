import DaoliGrammar.Substrate
import DaoliGrammar.PhaseSplits
import DaoliGrammar.SemiringFieldFiber
import Becoming.Kernel.FiniteCounting
import Becoming.Kernel.Modal

/-!
# CognitiveSubstrate.ComputationFiber

Cracks `W_OTHER` universal computability (`#088` core), finite list distinctness (`#072`,
`#092`), constructive Newman's lemma confluence (`#007`), and `T`-step catalytic exponential
branching (`#018`) inside the strictly `0`-axiom `Init`-only microkernel:
1. Fuelled partial evaluators (`FuelFamily`, `UniversalEval`, `PairingOverhead`,
   `universal_invariance`, `SoundComplexityCertifier`, `chaitin_sound_certifier_wall`).
2. Finite list membership & distinctness combinatorics (`InList`, `ListDistinct`, `dedupNat`,
   `distinct_dedupNat`, `distinct_append`, `distinct_append_flatMap`).
3. Constructive well-founded confluence (`RStar`, `Joinable`, `LocallyConfluent`,
   `newman_confluence`).
4. Multi-step catalytic exponential branching (`natPow`, `catalytic_branching_power_le`).
-/

set_option genInjectivity false

namespace CognitiveSubstrate

universe u v w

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

theorem computes_unique (run : FuelFamily) (hm : FuelMonotone run) {e w x y : Nat}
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
  refine ⟨pair e w, Nat.le_trans (hOvh e w) (Nat.add_le_add_right hsz (o e)), ?_⟩
  exact (hU e w x).mp hcomp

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
  have hSelf : DescribedWithin run size s (size n) x :=
    ⟨n, Nat.le_refl (size n), hComp⟩
  have hUniv : DescribedWithin run size U (size n + o s) x :=
    universal_invariance run size o U pair hU hOvh hSelf
  rcases hUniv with ⟨d, hd, hUc⟩
  exact hSound n x hComp ⟨d, Nat.le_trans hd hRoom, hUc⟩

/-! ## 2. Finite List Membership, Deduplication & FlatMap Distinctness (`#072`, `#092`) -/

inductive InList {α : Type u} (x : α) : List α → Prop where
  | head (xs : List α) : InList x (x :: xs)
  | tail {y : α} {xs : List α} : InList x xs → InList x (y :: xs)

theorem inList_nil {α : Type u} (x : α) : ¬ InList x [] := by
  intro h
  cases h

theorem inList_append_iff {α : Type u} (x : α) : ∀ (l₁ l₂ : List α),
    InList x (l₁ ++ l₂) ↔ InList x l₁ ∨ InList x l₂
  | [], l₂ => ⟨fun h => Or.inr h, fun h => match h with | Or.inl hn => False.elim (inList_nil x hn) | Or.inr hr => hr⟩
  | y :: ys, l₂ => by
    constructor
    · intro h
      cases h with
      | head => exact Or.inl (InList.head ys)
      | tail ht =>
        cases (inList_append_iff x ys l₂).mp ht with
        | inl hl => exact Or.inl (InList.tail hl)
        | inr hr => exact Or.inr hr
    · intro h
      cases h with
      | inl hl =>
        cases hl with
        | head => exact InList.head (ys ++ l₂)
        | tail ht => exact InList.tail ((inList_append_iff x ys l₂).mpr (Or.inl ht))
      | inr hr =>
        exact InList.tail ((inList_append_iff x ys l₂).mpr (Or.inr hr))

inductive ListDistinct {α : Type u} : List α → Prop where
  | nil : ListDistinct []
  | cons {x : α} {xs : List α} : (¬ InList x xs) → ListDistinct xs → ListDistinct (x :: xs)

abbrev natEqb : Nat → Nat → Bool := CognitiveSubstrate.natEq

abbrev natEqb_true_iff : ∀ a b : Nat, natEqb a b = true ↔ a = b :=
  CognitiveSubstrate.natEq_true_iff

abbrev natEqb_false_iff {a b : Nat} : natEqb a b = false ↔ a ≠ b :=
  CognitiveSubstrate.natEq_false_iff

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if natEqb x y then true else memNat x ys

theorem memNat_true_iff (x : Nat) : ∀ l : List Nat, memNat x l = true ↔ InList x l
  | [] => ⟨fun h => Bool.noConfusion h, fun h => False.elim (inList_nil x h)⟩
  | y :: ys => by
    dsimp [memNat]
    cases hxy : natEqb x y with
    | true =>
      exact ⟨fun _ => by rw [(natEqb_true_iff x y).mp hxy]; exact InList.head ys, fun _ => rfl⟩
    | false =>
      constructor
      · intro hm
        exact InList.tail ((memNat_true_iff x ys).mp hm)
      · intro hin
        cases hin with
        | head => exact False.elim ((natEqb_false_iff.mp hxy) rfl)
        | tail ht => exact (memNat_true_iff x ys).mpr ht

theorem memNat_false_iff {x : Nat} {l : List Nat} : memNat x l = false ↔ ¬ InList x l := by
  cases h : memNat x l with
  | false =>
    refine ⟨fun _ hin => ?_, fun _ => rfl⟩
    exact Bool.noConfusion (h.symm.trans ((memNat_true_iff x l).mpr hin))
  | true =>
    refine ⟨fun hf => Bool.noConfusion hf, fun hn => False.elim (hn ((memNat_true_iff x l).mp h))⟩

def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs =>
    let rest := dedupNat xs
    if memNat x rest then rest else x :: rest

/-- Deduplication always yields a duplicate-free list (`#092`: `GenerativeViability.Core.distinct_dedupNat`). -/
theorem distinct_dedupNat : ∀ l : List Nat, ListDistinct (dedupNat l)
  | [] => ListDistinct.nil
  | x :: xs => by
    dsimp [dedupNat]
    cases hm : memNat x (dedupNat xs) with
    | true => exact distinct_dedupNat xs
    | false => exact ListDistinct.cons (memNat_false_iff.mp hm) (distinct_dedupNat xs)

def DisjointLists {α : Type u} (l₁ l₂ : List α) : Prop :=
  ∀ x, InList x l₁ → InList x l₂ → False

theorem distinct_append {α : Type u} : ∀ {l₁ l₂ : List α},
    ListDistinct l₁ → ListDistinct l₂ → DisjointLists l₁ l₂ → ListDistinct (l₁ ++ l₂)
  | [], _, _, h₂, _ => h₂
  | x :: xs, l₂, ListDistinct.cons hnin hxs, h₂, hdisj => by
    have hdisj' : DisjointLists xs l₂ := fun z hzx hzl => hdisj z (InList.tail hzx) hzl
    have hrec := distinct_append hxs h₂ hdisj'
    refine ListDistinct.cons ?_ hrec
    intro hin
    cases (inList_append_iff x xs l₂).mp hin with
    | inl hx => exact hnin hx
    | inr hl => exact hdisj x (InList.head xs) hl

def listFlatMap {α : Type u} {β : Type v} (f : α → List β) : List α → List β
  | [] => []
  | x :: xs => f x ++ listFlatMap f xs

theorem inList_listFlatMap_iff {α : Type u} {β : Type v} (f : α → List β) (y : β) :
    ∀ xs : List α, InList y (listFlatMap f xs) ↔ ∃ x, InList x xs ∧ InList y (f x)
  | [] =>
    ⟨fun h => False.elim (inList_nil y h),
     fun ⟨x, hx, _⟩ => False.elim (inList_nil x hx)⟩
  | x :: xs => by
    dsimp [listFlatMap]
    constructor
    · intro hin
      cases (inList_append_iff y (f x) (listFlatMap f xs)).mp hin with
      | inl hf => exact ⟨x, InList.head xs, hf⟩
      | inr hr =>
        rcases (inList_listFlatMap_iff f y xs).mp hr with ⟨x', hx', hy⟩
        exact ⟨x', InList.tail hx', hy⟩
    · rintro ⟨x', hx', hy⟩
      cases hx' with
      | head => exact (inList_append_iff y (f x) (listFlatMap f xs)).mpr (Or.inl hy)
      | tail htail =>
        exact (inList_append_iff y (f x) (listFlatMap f xs)).mpr
          (Or.inr ((inList_listFlatMap_iff f y xs).mpr ⟨x', htail, hy⟩))

/-- Pairwise-disjoint `flatMap` distinctness (`#072`: `ScaleIrreducibility.Core.distinct_append_flatMap`). -/
theorem distinct_append_flatMap {α : Type u} {β : Type v} (f : α → List β) :
    ∀ xs : List α,
      ListDistinct xs →
      (∀ x, InList x xs → ListDistinct (f x)) →
      (∀ x₁ x₂, InList x₁ xs → InList x₂ xs → x₁ ≠ x₂ → DisjointLists (f x₁) (f x₂)) →
      ListDistinct (listFlatMap f xs)
  | [], _, _, _ => ListDistinct.nil
  | x :: xs, ListDistinct.cons hnin hdx, hdistF, hpair => by
    dsimp [listFlatMap]
    have hfx : ListDistinct (f x) := hdistF x (InList.head xs)
    have hrec : ListDistinct (listFlatMap f xs) :=
      distinct_append_flatMap f xs hdx
        (fun z hz => hdistF z (InList.tail hz))
        (fun a b ha hb hne => hpair a b (InList.tail ha) (InList.tail hb) hne)
    refine distinct_append hfx hrec ?_
    intro y hyx hyrest
    rcases (inList_listFlatMap_iff f y xs).mp hyrest with ⟨x', hx', hyx'⟩
    have hne : x ≠ x' := fun heq => hnin (heq ▸ hx')
    exact hpair x x' (InList.head xs) (InList.tail hx') hne y hyx hyx'

/-! ## 3. Constructive `0`-Axiom Newman's Lemma (`#007`) -/

inductive RStar {α : Type u} (R : α → α → Prop) : α → α → Prop where
  | refl (x : α) : RStar R x x
  | step {x y z : α} : R x y → RStar R y z → RStar R x z

theorem rstar_trans {α : Type u} {R : α → α → Prop} {x y z : α}
    (h1 : RStar R x y) (h2 : RStar R y z) : RStar R x z := by
  induction h1 with
  | refl _ => exact h2
  | step hstep _ ih => exact RStar.step hstep (ih h2)

theorem rstar_single {α : Type u} {R : α → α → Prop} {x y : α} (h : R x y) : RStar R x y :=
  RStar.step h (RStar.refl y)

def Joinable {α : Type u} (R : α → α → Prop) (y z : α) : Prop :=
  ∃ w, RStar R y w ∧ RStar R z w

def LocallyConfluent {α : Type u} (R : α → α → Prop) : Prop :=
  ∀ x y z, R x y → R x z → Joinable R y z

def ConfluentAt {α : Type u} (R : α → α → Prop) (x : α) : Prop :=
  ∀ y z, RStar R x y → RStar R x z → Joinable R y z

/-- Constructive well-founded Newman's lemma (`#007`: `OneEndWhateverOrder.paths_join_of_joinable_forks`, `0` axioms). -/
theorem newman_confluence {α : Type u} (R : α → α → Prop)
    (hwf : WellFounded (fun y x => R x y)) (hloc : LocallyConfluent R) :
    ∀ x, ConfluentAt R x := by
  intro x
  refine hwf.induction x ?_
  intro a ih y z hay haz
  cases hay with
  | refl => exact ⟨z, haz, RStar.refl z⟩
  | step hab hby =>
    cases haz with
    | refl => exact ⟨y, RStar.refl y, RStar.step hab hby⟩
    | step hac hcz =>
      rcases hloc a _ _ hab hac with ⟨u, hbu, hcu⟩
      rcases ih _ hab y u hby hbu with ⟨v, hyv, huv⟩
      have hcv : RStar R _ v := rstar_trans hcu huv
      rcases ih _ hac v z hcv hcz with ⟨w, hvw, hzw⟩
      exact ⟨w, rstar_trans hyv hvw, hzw⟩

/-! ## 4. Multi-Step Catalytic Exponential Branching (`#018`) -/

def natPow : Nat → Nat → Nat
  | _, 0 => 1
  | k, t + 1 => natPow k t * k

/-- Multi-step exponential branching bound along homogeneous catalytic growth (`#018`, `0` axioms). -/
theorem catalytic_branching_power_le (sz : Nat → Nat) (S k : Nat)
    (hstep : ∀ j, sz (S + j) * k ≤ sz (S + j + 1)) :
    ∀ T : Nat, sz S * natPow k T ≤ sz (S + T)
  | 0 => by
    change sz S * 1 ≤ sz S
    rw [Nat.mul_one]
    exact Nat.le_refl _
  | t + 1 => by
    dsimp [natPow]
    have ih : sz S * natPow k t ≤ sz (S + t) := catalytic_branching_power_le sz S k hstep t
    have hmul : (sz S * natPow k t) * k ≤ sz (S + t) * k := Nat.mul_le_mul_right k ih
    rw [← nat_mul_assoc]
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

def countTruePrefix (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countTruePrefix p n + match p n with | true => 1 | false => 0

def countFalsePrefix (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countFalsePrefix p n + match p n with | true => 0 | false => 1

def frontPos (p : Nat → Bool) (n x : Nat) : Nat :=
  match p x with
  | true => countTruePrefix p x
  | false => countTruePrefix p n + countFalsePrefix p x

theorem countTruePrefix_mono (p : Nat → Bool) :
    ∀ {a b : Nat}, a ≤ b → countTruePrefix p a ≤ countTruePrefix p b
  | a, 0, h => by
    cases Nat.le_zero.mp h
    exact Nat.le_refl _
  | a, b + 1, h =>
    match Nat.eq_or_lt_of_le h with
    | .inl hEq => hEq ▸ Nat.le_refl _
    | .inr hLt =>
      Nat.le_trans (countTruePrefix_mono p (Nat.le_of_lt_succ hLt))
        (Nat.le_add_right _ _)

theorem countTruePrefix_lt_of_true (p : Nat → Bool) {a b : Nat}
    (hLt : a < b) (hTrue : p a = true) :
    countTruePrefix p a < countTruePrefix p b := by
  have hStep : countTruePrefix p a + 1 ≤ countTruePrefix p (a + 1) := by
    change countTruePrefix p a + 1 ≤
      countTruePrefix p a + match p a with | true => 1 | false => 0
    rw [hTrue]
    exact Nat.le_refl _
  exact Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hStep) (countTruePrefix_mono p hLt)

theorem countFalsePrefix_mono (p : Nat → Bool) :
    ∀ {a b : Nat}, a ≤ b → countFalsePrefix p a ≤ countFalsePrefix p b
  | a, 0, h => by
    cases Nat.le_zero.mp h
    exact Nat.le_refl _
  | a, b + 1, h =>
    match Nat.eq_or_lt_of_le h with
    | .inl hEq => hEq ▸ Nat.le_refl _
    | .inr hLt =>
      Nat.le_trans (countFalsePrefix_mono p (Nat.le_of_lt_succ hLt))
        (Nat.le_add_right _ _)

theorem countFalsePrefix_lt_of_false (p : Nat → Bool) {a b : Nat}
    (hLt : a < b) (hFalse : p a = false) :
    countFalsePrefix p a < countFalsePrefix p b := by
  have hStep : countFalsePrefix p a + 1 ≤ countFalsePrefix p (a + 1) := by
    change countFalsePrefix p a + 1 ≤
      countFalsePrefix p a + match p a with | true => 0 | false => 1
    rw [hFalse]
    exact Nat.le_refl _
  exact Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hStep) (countFalsePrefix_mono p hLt)

/-- Downward-closed stable-partition linear extension (`#005`, `0` axioms):
all `p`-true nodes `< n` strictly precede all `p`-false nodes, and any downward-closed
strict order `lt ⊆ (<)` is strictly preserved by `frontPos p n`. -/
theorem stable_partition_front_extension (p : Nat → Bool) (n : Nat)
    (lt : Nat → Nat → Prop)
    (hSub : ∀ a b, lt a b → a < b)
    (hDownClosed : ∀ a b, lt a b → p b = true → p a = true) :
    (∀ j x, j < n → p j = true → p x = false → frontPos p n j < frontPos p n x) ∧
      (∀ x y, x < n → lt x y → frontPos p n x < frontPos p n y) := by
  refine ⟨?_, ?_⟩
  · intro j x hj hTrue hFalse
    unfold frontPos
    rw [hTrue, hFalse]
    exact Nat.lt_of_lt_of_le
      (countTruePrefix_lt_of_true p hj hTrue)
      (Nat.le_add_right _ _)
  · intro x y hxLtN hxy
    have hLt : x < y := hSub x y hxy
    unfold frontPos
    cases hx : p x with
    | true =>
      cases hy : p y with
      | true => exact countTruePrefix_lt_of_true p hLt hx
      | false =>
        exact Nat.lt_of_lt_of_le
          (countTruePrefix_lt_of_true p hxLtN hx)
          (Nat.le_add_right _ _)
    | false =>
      cases hy : p y with
      | true =>
        exact absurd (hx.symm.trans (hDownClosed x y hxy hy)) Bool.false_ne_true
      | false =>
        exact Nat.add_lt_add_left (countFalsePrefix_lt_of_false p hLt hx) (countTruePrefix p n)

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
    have hi : v i = false := hZero i (InList.head rest)
    have hrest : sparseF2Dot rest v = false :=
      ih (fun j hj => hZero j (InList.tail hj))
    change Bool.xor (v i) (sparseF2Dot rest v) = false
    rw [hi, hrest]
    rfl

/-! ### 5.4 `#024`: Trajectory Blanket Readout Equivalence (`SensorTrajectoryBridge`) -/

structure SensorTrajectoryBridge (State : Type u) where
  sensory : (Nat → State) → Nat → Bool
  probe : State → Bool
  specQ : State → Prop
  read_spec : ∀ s, specQ s ↔ probe s = true
  succ_read : ∀ (ext : Nat → State) (t : Nat), sensory ext (t + 1) = probe (ext t)

private theorem bool_eq_iff_true_eq {a b : Bool} :
    a = b ↔ (a = true ↔ b = true) := by
  cases a <;> cases b <;> constructor <;> intro h
  all_goals first | rfl | exact ⟨fun _ => rfl, fun _ => rfl⟩ | exact Bool.noConfusion h |
    exact Bool.noConfusion (h.mp rfl) | exact Bool.noConfusion (h.mpr rfl) |
    exact ⟨fun f => Bool.noConfusion f, fun f => Bool.noConfusion f⟩

/-- Genuine trajectory readout equivalence (`#024`, `0` axioms):
horizon `n + 2` sensory agreement holds iff external trajectories satisfy `Becoming.Kernel.Modal.ContextEq`
across all `t ≤ n` threshold readouts. -/
theorem SensorTrajectoryBridge.blanket_iff_through {State : Type u}
    (B : SensorTrajectoryBridge State) (ext₁ ext₂ : Nat → State) (n : Nat)
    (hInit : B.sensory ext₁ 0 = B.sensory ext₂ 0) :
    (∀ k, k < n + 2 → B.sensory ext₁ k = B.sensory ext₂ k) ↔
      Becoming.Kernel.Modal.ContextEq
        (fun t (ext : Nat → State) => t ≤ n ∧ B.specQ (ext t)) ext₁ ext₂ := by
  constructor
  · intro hAgree t
    constructor
    · intro ⟨ht, hq₁⟩
      have hk : t + 1 < n + 2 := Nat.succ_lt_succ (Nat.lt_succ_of_le ht)
      have hSens : B.sensory ext₁ (t + 1) = B.sensory ext₂ (t + 1) := hAgree (t + 1) hk
      have hProbe : B.probe (ext₁ t) = B.probe (ext₂ t) :=
        (B.succ_read ext₁ t).symm.trans (hSens.trans (B.succ_read ext₂ t))
      have hp₁ : B.probe (ext₁ t) = true := (B.read_spec (ext₁ t)).mp hq₁
      exact ⟨ht, (B.read_spec (ext₂ t)).mpr (hProbe.symm.trans hp₁)⟩
    · intro ⟨ht, hq₂⟩
      have hk : t + 1 < n + 2 := Nat.succ_lt_succ (Nat.lt_succ_of_le ht)
      have hSens : B.sensory ext₁ (t + 1) = B.sensory ext₂ (t + 1) := hAgree (t + 1) hk
      have hProbe : B.probe (ext₁ t) = B.probe (ext₂ t) :=
        (B.succ_read ext₁ t).symm.trans (hSens.trans (B.succ_read ext₂ t))
      have hp₂ : B.probe (ext₂ t) = true := (B.read_spec (ext₂ t)).mp hq₂
      exact ⟨ht, (B.read_spec (ext₁ t)).mpr (hProbe.trans hp₂)⟩
  · intro hCtx k hk
    cases k with
    | zero => exact hInit
    | succ t =>
      have ht : t ≤ n := Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hk)
      have hEqQ : B.specQ (ext₁ t) ↔ B.specQ (ext₂ t) :=
        ⟨fun h => ((hCtx t).mp ⟨ht, h⟩).2, fun h => ((hCtx t).mpr ⟨ht, h⟩).2⟩
      have hEqP : B.probe (ext₁ t) = true ↔ B.probe (ext₂ t) = true :=
        (B.read_spec (ext₁ t)).symm.trans (hEqQ.trans (B.read_spec (ext₂ t)))
      exact (B.succ_read ext₁ t).trans ((bool_eq_iff_true_eq.mpr hEqP).trans (B.succ_read ext₂ t).symm)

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
    RangeWidens eval (fun s => Sum.elim (A s) (B s)) r₁ r₂ := by
  refine ⟨?_, ?_⟩
  · intro t x hx
    cases x with
    | inl a => exact hWid.1 t a hx
    | inr b => exact hInc t b hx
  · rcases hWid.2 with ⟨t, a, ha₁, hna₂⟩
    exact ⟨t, Sum.inl a, ha₁, hna₂⟩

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
    ∀ x : α, ¬ IsStrictCover lt x top := by
  intro x ⟨hxTop, hNoBetween⟩
  rcases hDenseBelow x hxTop with ⟨z, hxz, hzTop⟩
  exact hNoBetween z hxz hzTop

def omegaPrec : Option Nat → Option Nat → Prop
  | some a, some b => a < b
  | some _, none => True
  | none, some _ => False
  | none, none => False

/-- Concrete `ω + 1` (`Option Nat`) verification: no element covers the top `none` (`#035`). -/
theorem omegaPlusOne_no_link_into_top (x : Option Nat) :
    ¬ IsStrictCover omegaPrec x none := by
  apply DenseBelowNoCover omegaPrec none
  intro y hy
  cases y with
  | none => cases hy
  | some a => exact ⟨some (a + 1), Nat.lt_succ_self a, trivial⟩

/-! ### 5.7 `#008`: Honest Finite Cayley Witness (Reusing `memNat`, Zero Duplicate Helpers) -/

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
  | true => Or.inl ((memNat_true_iff k blk).mp h)
  | false => Or.inr (memNat_false_iff.mp h)

/-- Honest finite Cayley rearrangement witness (`#008`, `0` axioms):
verifies explicit adjacent-swap blocks realizing `w021 → w012`, `w102 → w012`, and `w201 → w120`
while reusing `memNat` without duplicate membership helpers. -/
theorem cayley_block_rearranges_witness :
    (applySwaps3 [1] .w021 = .w012 ∧ ValidSwaps3 [1]) ∧
    (applySwaps3 [0] .w102 = .w012 ∧ ValidSwaps3 [0]) ∧
    (applySwaps3 [1, 0] .w201 = .w120 ∧ ValidSwaps3 [1, 0]) := by
  refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
  · intro k hk
    cases hk with
    | head => exact Nat.lt_succ_self 1
    | tail ht => exact False.elim (inList_nil k ht)
  · intro k hk
    cases hk with
    | head => exact Nat.zero_lt_succ 1
    | tail ht => exact False.elim (inList_nil k ht)
  · intro k hk
    cases hk with
    | head => exact Nat.lt_succ_self 1
    | tail ht =>
      cases ht with
      | head => exact Nat.zero_lt_succ 1
      | tail ht2 => exact False.elim (inList_nil k ht2)

/-! ### 5.8 `#020`: Anchor-Headroom Non-Monotone Downgrade (`HeadroomSpec`) -/

structure HeadroomSpec (Epoch : Type u) where
  anchorFloor : Nat
  siteMargin : Epoch → Nat
  anchorPreserved : Nat → Epoch → Prop

def HeadroomSpec.hasHeadroom {Epoch : Type u} (H : HeadroomSpec Epoch)
    (e : Epoch) (reserve : Nat) : Prop :=
  H.anchorFloor + H.siteMargin e ≤ reserve ∧ H.anchorPreserved reserve e

/-- Anchor-headroom non-monotone downgrade (`#020`, `0` axioms):
whenever target epoch `e'` has no larger margin than `e` and preserves the anchor at `reserve`,
a valid epoch state downgrades directly to `e'` without requiring monotone epoch ordering. -/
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
    (3 + (e + 1) ≤ r → unboundedEpochSpec.hasHeadroom e r) := by
  refine ⟨⟨hr, Nat.le_trans (Nat.le_succ 3) hr⟩, fun hHigh => ?_⟩
  exact ⟨hHigh, Nat.le_trans (Nat.le_succ 3) hr⟩

end CognitiveSubstrate
