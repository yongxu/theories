import CognitiveSubstrate.ValueBase
import CognitiveSubstrate.PhaseSplits
import CognitiveSubstrate.SemiringFieldFiber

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

universe u v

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

def natEqb : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => natEqb a b

theorem natEqb_true_iff : ∀ a b : Nat, natEqb a b = true ↔ a = b
  | 0, 0 => ⟨fun _ => rfl, fun _ => rfl⟩
  | 0, _ + 1 => ⟨fun h => Bool.noConfusion h, fun h => Nat.noConfusion h⟩
  | _ + 1, 0 => ⟨fun h => Bool.noConfusion h, fun h => Nat.noConfusion h⟩
  | a + 1, b + 1 =>
    ⟨fun h => congrArg Nat.succ ((natEqb_true_iff a b).mp h),
     fun h => (natEqb_true_iff a b).mpr (Nat.succ.inj h)⟩

theorem natEqb_false_iff {a b : Nat} : natEqb a b = false ↔ a ≠ b := by
  cases h : natEqb a b with
  | false =>
    refine ⟨fun _ heq => ?_, fun _ => rfl⟩
    have ht : natEqb a b = true := (natEqb_true_iff a b).mpr heq
    exact Bool.noConfusion (h.symm.trans ht)
  | true =>
    refine ⟨fun hf => Bool.noConfusion hf, fun hne => False.elim (hne ((natEqb_true_iff a b).mp h))⟩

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

end CognitiveSubstrate
