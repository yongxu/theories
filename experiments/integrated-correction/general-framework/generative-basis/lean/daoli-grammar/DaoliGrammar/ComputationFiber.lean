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

/-! ## 2. Constructive `0`-Axiom Newman's Lemma (`#007`, Folded onto `VReach`) -/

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

/-! ## 3. Anchor-Headroom Non-Monotone Downgrade (`#020`) -/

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
