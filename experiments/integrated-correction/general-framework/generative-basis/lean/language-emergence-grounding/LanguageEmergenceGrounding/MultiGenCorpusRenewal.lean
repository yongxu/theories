import Init

/-!
# Multi-Generation `World <-> Model <-> Corpus` Co-Evolution (`LanguageEmergenceGrounding.MultiGenCorpusRenewal`)

Part 2 (Direction B) of Row `WM3` (`0` axioms `[]`, `0` `propext`, `0` `Classical.choice`,
`0` `Quot.sound`, `0` `sorry`, `0` warnings, `import Init` only).

Formalizes four core theorems on multi-generation `World <-> Model <-> Corpus` co-evolution
(Model Collapse vs. Grounded Cultural Renewal `贯` & `idiom_drift`):

1. **Pure Synthetic Extinction Irreversibility (`alpha = 1, gamma = 0`):**
   - `pure_synthetic_extinction_irreversible`: under any `NoConceptResurrection` transition
     (generation `g + 1` reads only generation `g`'s corpus), once a concept distinction is
     lost at generation `g₁`, it remains lost for all `g₂ ≥ g₁`.
   - `pure_synthetic_collapses_within_bound`: positive per-generation compression loss
     `delta ≥ 1` drives active support down to the 1-state symbolic `meta-attractor` (`support = 1`)
     within at most `s₀.support - 1` generations (with explicit witness
     `pure_collapse_and_idiom_drift_concrete_witness`).
2. **Diachronic `idiom_drift` Hollowing:**
   - `synthetic_idiom_drift_hollows_meaning`: pure synthetic self-refit keeps surface corpus
     consistency `surfaceConsistent = true` at every generation `g`, while world-viability
     discrimination `viabilityDisc` collapses to `0` for `g ≥ s₀.viabilityDisc`
     (with explicit witness `pure_collapse_and_idiom_drift_concrete_witness`).
3. **Sharp Grounded Renewal Threshold (`delta ≤ gamma` vs. `gamma < delta`):**
   - `grounded_renewal_preserves_support_forever`: live world-residual `贯` inflow `gamma ≥ delta`
     preserves active concept support `≥ floor` for all `g : Nat`.
   - `grounded_renewal_absorbs_shift`: with active live inflow `0 < gamma` and `delta < gamma`,
     a novel shifted world concept is absorbed at `g ≥ 1` and post-shift support dips recover
     to `cap` within `cap - s₀.support` generations.
   - `subthreshold_grounding_collapses_within_bound`: when `gamma < delta`, even with positive
     grounding `gamma > 0`, active support collapses to `1` within `s₀.support - 1` generations.
4. **Overlapping-Generations Archive Advantage (`IT12`-resonant) & `独 ⊭` Independence:**
   - `anchored_archive_lowers_renewal_floor`: retaining an anchored multi-generation archive
     (`anchor ≥ 1`) strictly lowers the required live `gamma` floor (`delta - anchor < delta`)
     and sustains support on an intermediate `gamma` where memoryless replacement collapses.
   - `multigen_dynamics_eval_indep`: identical multi-generation dynamical orbits admit
     strictly opposite evaluative stances (`独 ⊭`).

## Scope & Limitations (Rule 2)

- **Proved here:** Constructive discrete-generation theorems over `CorpusGenState`, integer
  support/viability counters, and Boolean concept indicators in `Init`-only Lean 4 (`[]` axioms).
- **Not proved & failure walls:** Does not establish empirical correspondence to real-world
  language model training runs or biological cultural transmission outside these discrete
  state transitions (Rule 2 correspondence wall). Finite passing trajectories never certify
  unbounded future stability (`验 ⊭`), and dynamical persistence or collapse never entails a
  normative choice (`独 ⊭`, `multigen_dynamics_eval_indep`).
-/

namespace LanguageEmergenceGrounding.MultiGenCorpusRenewal

/-! ## 0. Pure Constructive `Nat` Helpers (Zero-Axiom `[]`) -/

/-- Clamp a natural number below at `1` (`max 1 n`). -/
def clampOne : Nat → Nat
  | 0 => 1
  | k + 1 => k + 1

/-- `1 ≤ clampOne n`. -/
theorem one_le_clampOne : ∀ n : Nat, 1 ≤ clampOne n
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.succ_le_succ (Nat.zero_le k)

/-- If `1 ≤ n`, then `clampOne n = n`. -/
theorem clampOne_eq_of_one_le : ∀ {n : Nat}, 1 ≤ n → clampOne n = n
  | 0, h => nomatch h
  | _ + 1, _ => rfl

/-- If `1 ≤ n` and `n ≤ b`, then `clampOne n ≤ b`. -/
theorem clampOne_le_of_le : ∀ {n b : Nat}, 1 ≤ b → n ≤ b → clampOne n ≤ b
  | 0, _, hB, _ => hB
  | _ + 1, _, _, hN => hN

/-- Constructive minimum of two natural numbers. -/
def natMin : Nat → Nat → Nat
  | 0, _ => 0
  | _, 0 => 0
  | a + 1, b + 1 => (natMin a b) + 1

/-- `natMin a b ≤ a`. -/
theorem natMin_le_left : ∀ a b : Nat, natMin a b ≤ a
  | 0, _ => Nat.zero_le 0
  | _ + 1, 0 => Nat.zero_le _
  | a + 1, b + 1 => Nat.succ_le_succ (natMin_le_left a b)

/-- `natMin a b ≤ b`. -/
theorem natMin_le_right : ∀ a b : Nat, natMin a b ≤ b
  | 0, b => Nat.zero_le b
  | _ + 1, 0 => Nat.zero_le 0
  | a + 1, b + 1 => Nat.succ_le_succ (natMin_le_right a b)

/-- If `c ≤ a` and `c ≤ b`, then `c ≤ natMin a b`. -/
theorem le_natMin : ∀ {c a b : Nat}, c ≤ a → c ≤ b → c ≤ natMin a b
  | 0, _, _, _, _ => Nat.zero_le _
  | _ + 1, 0, _, hA, _ => nomatch hA
  | _ + 1, _ + 1, 0, _, hB => nomatch hB
  | _ + 1, _ + 1, _ + 1, hA, hB =>
    Nat.succ_le_succ (le_natMin (Nat.le_of_succ_le_succ hA) (Nat.le_of_succ_le_succ hB))

/-- `a ≤ b → natMin a b = a`. -/
theorem natMin_eq_left : ∀ {a b : Nat}, a ≤ b → natMin a b = a
  | 0, _, _ => rfl
  | _ + 1, 0, h => nomatch h
  | _ + 1, _ + 1, h => congrArg Nat.succ (natMin_eq_left (Nat.le_of_succ_le_succ h))

/-- `b ≤ a → natMin a b = b`. -/
theorem natMin_eq_right : ∀ {a b : Nat}, b ≤ a → natMin a b = b
  | 0, 0, _ => rfl
  | _ + 1, 0, _ => rfl
  | 0, _ + 1, h => nomatch h
  | _ + 1, _ + 1, h => congrArg Nat.succ (natMin_eq_right (Nat.le_of_succ_le_succ h))

/-- `b ≤ a → b + (a - b) = a`. -/
theorem nat_add_sub_cancel : ∀ {a b : Nat}, b ≤ a → b + (a - b) = a
  | a, 0, _ => Nat.zero_add a
  | 0, _ + 1, h => nomatch h
  | a + 1, b + 1, h => by
    have ih := nat_add_sub_cancel (Nat.le_of_succ_le_succ h)
    calc (b + 1) + ((a + 1) - (b + 1))
        = (b + 1) + (a - b) := congrArg ((b + 1) + ·) (Nat.succ_sub_succ_eq_sub a b)
      _ = (b + (a - b)) + 1 := Nat.succ_add b (a - b)
      _ = a + 1 := congrArg Nat.succ ih

/-- `a ≤ b → a - b = 0`. -/
theorem nat_sub_eq_zero : ∀ {a b : Nat}, a ≤ b → a - b = 0
  | 0, b, _ => Nat.zero_sub b
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h =>
    (Nat.succ_sub_succ_eq_sub a b).trans (nat_sub_eq_zero (Nat.le_of_succ_le_succ h))

/-- `a - b = 0 → a ≤ b`. -/
theorem nat_le_of_sub_eq_zero : ∀ {a b : Nat}, a - b = 0 → a ≤ b
  | 0, b, _ => Nat.zero_le b
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h =>
    Nat.succ_le_succ (nat_le_of_sub_eq_zero ((Nat.succ_sub_succ_eq_sub a b).symm.trans h))

/-- `a ≤ b → a - c ≤ b - c`. -/
theorem nat_sub_le_sub_right : ∀ {a b : Nat} (c : Nat), a ≤ b → a - c ≤ b - c
  | _, _, 0, h => h
  | 0, b, c + 1, _ => by
    rw [Nat.zero_sub]
    exact Nat.zero_le (b - (c + 1))
  | _ + 1, 0, _ + 1, h => nomatch h
  | a + 1, b + 1, c + 1, h => by
    rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]
    exact nat_sub_le_sub_right c (Nat.le_of_succ_le_succ h)

/-- `b ≤ c → a - c ≤ a - b`. -/
theorem nat_sub_le_sub_left : ∀ (a : Nat) {b c : Nat}, b ≤ c → a - c ≤ a - b
  | a, 0, c, _ => Nat.sub_le a c
  | 0, b + 1, c, _ => by
    rw [Nat.zero_sub, Nat.zero_sub]
    exact Nat.le_refl 0
  | _ + 1, _ + 1, 0, h => nomatch h
  | a + 1, b + 1, c + 1, h => by
    rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]
    exact nat_sub_le_sub_left a (Nat.le_of_succ_le_succ h)

/-- `a ≤ b + c → a - c ≤ b`. -/
theorem nat_sub_le_of_le_add : ∀ {a b c : Nat}, a ≤ b + c → a - c ≤ b
  | a, b, 0, h => h
  | 0, b, c + 1, _ => by
    rw [Nat.zero_sub]
    exact Nat.zero_le b
  | a + 1, b, c + 1, h => by
    rw [Nat.succ_sub_succ_eq_sub]
    exact nat_sub_le_of_le_add (Nat.le_of_succ_le_succ h)

/-- `a + c ≤ b → a ≤ b - c`. -/
theorem nat_le_sub_of_add_le : ∀ {a b c : Nat}, a + c ≤ b → a ≤ b - c
  | a, b, 0, h => h
  | _, 0, _ + 1, h => nomatch h
  | a, b + 1, c + 1, h => by
    rw [Nat.succ_sub_succ_eq_sub]
    exact nat_le_sub_of_add_le (Nat.le_of_succ_le_succ h)

/-- `b ≤ c → a ≤ a + c - b`. -/
theorem nat_le_add_sub_of_le : ∀ (a : Nat) {b c : Nat}, b ≤ c → a ≤ a + c - b
  | a, 0, c, _ => Nat.le_add_right a c
  | _, _ + 1, 0, h => nomatch h
  | a, b + 1, c + 1, h => by
    rw [Nat.add_succ, Nat.succ_sub_succ_eq_sub]
    exact nat_le_add_sub_of_le a (Nat.le_of_succ_le_succ h)

/-- `b + 1 ≤ c → a + 1 ≤ a + c - b`. -/
theorem nat_succ_le_add_sub_of_lt : ∀ (a : Nat) {b c : Nat}, b + 1 ≤ c → a + 1 ≤ a + c - b
  | a, 0, c, h => Nat.add_le_add_left h a
  | _, _ + 1, 0, h => nomatch h
  | a, b + 1, c + 1, h => by
    rw [Nat.add_succ a c, Nat.succ_sub_succ_eq_sub]
    exact nat_succ_le_add_sub_of_lt a (Nat.le_of_succ_le_succ h)

/-- `b + 1 ≤ c → a + b - c ≤ a - 1`. -/
theorem nat_add_sub_le_pred_of_lt : ∀ (a : Nat) {b c : Nat}, b + 1 ≤ c → a + b - c ≤ a - 1
  | a, 0, c, h => nat_sub_le_sub_left a h
  | 0, b + 1, c, h => by
    have hLe : 0 + (b + 1) ≤ c := by
      rw [Nat.zero_add]
      exact Nat.le_trans (Nat.le_succ (b + 1)) h
    have hZ : 0 + (b + 1) - c = 0 := nat_sub_eq_zero hLe
    rw [hZ]
    exact Nat.zero_le _
  | a + 1, b + 1, 0, h => nomatch h
  | a + 1, b + 1, c + 1, h => by
    rw [Nat.add_succ, Nat.succ_sub_succ_eq_sub]
    exact nat_add_sub_le_pred_of_lt (a + 1) (Nat.le_of_succ_le_succ h)

/-- `c ≤ b → b - (c + 1) + 1 = b - c`? Rather: `c < b → b - (c + 1) ≤ b - c`. More directly:
when `s + 1 ≤ s + gamma - delta` and `s + gamma - delta ≤ cap`, `cap - (s + gamma - delta) ≤ cap - s - 1`. -/
theorem nat_sub_le_sub_of_succ_le : ∀ {cap x y : Nat}, y + 1 ≤ x → x ≤ cap → cap - x ≤ cap - y - 1
  | cap, x, y, hYx, hXcap => by
    have h1 : cap - x ≤ cap - (y + 1) := nat_sub_le_sub_left cap hYx
    have h2 : cap - (y + 1) = cap - y - 1 := Nat.sub_succ cap y
    rw [← h2]
    exact h1

/-! ## 1. Multi-Generation Corpus State & Orbits -/

/-- Discrete state of a generation `g` in the `World <-> Model <-> Corpus` loop. -/
structure CorpusGenState where
  support : Nat
  viabilityDisc : Nat
  surfaceConsistent : Bool
  hasConcept : Nat → Bool

/-- Deterministic generational trajectory from initial state `s₀` under transition `step`. -/
def genOrbit (step : CorpusGenState → CorpusGenState) (s₀ : CorpusGenState) :
    Nat → CorpusGenState
  | 0 => s₀
  | g + 1 => step (genOrbit step s₀ g)

/-- Head-recursive scalar orbit on `Nat`, matching `genOrbit`. -/
def natOrbit (f : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | k + 1 => f (natOrbit f x k)

/-- Shift lemma: `natOrbit f x (k + 1) = natOrbit f (f x) k`. -/
theorem natOrbit_succ (f : Nat → Nat) (x : Nat) :
    ∀ k : Nat, natOrbit f x (k + 1) = natOrbit f (f x) k
  | 0 => rfl
  | k + 1 => by
    change f (natOrbit f x (k + 1)) = f (natOrbit f (f x) k)
    rw [natOrbit_succ f x k]

/-- A state sits in the 1-state symbolic `meta-attractor` when active support equals `1`. -/
def IsMetaAttractor (s : CorpusGenState) : Prop :=
  s.support = 1

/-- Pure synthetic closure condition: generation `g + 1` cannot resurrect any concept absent
from generation `g`. -/
def NoConceptResurrection (step : CorpusGenState → CorpusGenState) : Prop :=
  ∀ (s : CorpusGenState) (c : Nat),
    (step s).hasConcept c = true → s.hasConcept c = true

/-- One step of `NoConceptResurrection` preserves `hasConcept c = false`. -/
theorem no_resurrection_step_preserves_false
    (step : CorpusGenState → CorpusGenState)
    (hNoRes : NoConceptResurrection step)
    (s : CorpusGenState) (c : Nat)
    (hLost : s.hasConcept c = false) :
    (step s).hasConcept c = false := by
  cases hNext : (step s).hasConcept c with
  | false => rfl
  | true =>
    have hPrev : s.hasConcept c = true := hNoRes s c hNext
    rw [hLost] at hPrev
    cases hPrev

/-- Auxiliary offset preservation of concept extinction under `NoConceptResurrection`. -/
theorem no_resurrection_offset_preserves_false
    (step : CorpusGenState → CorpusGenState)
    (hNoRes : NoConceptResurrection step)
    (s₀ : CorpusGenState) (c g₁ : Nat)
    (hLost : (genOrbit step s₀ g₁).hasConcept c = false) :
    ∀ k : Nat, (genOrbit step s₀ (g₁ + k)).hasConcept c = false
  | 0 => hLost
  | k + 1 =>
    no_resurrection_step_preserves_false step hNoRes (genOrbit step s₀ (g₁ + k)) c
      (no_resurrection_offset_preserves_false step hNoRes s₀ c g₁ hLost k)

/-- **Pure Synthetic Extinction Irreversibility (`alpha = 1, gamma = 0`):**
Under any `NoConceptResurrection` transition, once a concept distinction `c` is lost at
generation `g₁`, it remains lost at every subsequent generation `g₂ ≥ g₁`. -/
theorem pure_synthetic_extinction_irreversible
    (step : CorpusGenState → CorpusGenState)
    (hNoRes : NoConceptResurrection step)
    (s₀ : CorpusGenState) (c g₁ g₂ : Nat)
    (hLe : g₁ ≤ g₂)
    (hLost : (genOrbit step s₀ g₁).hasConcept c = false) :
    (genOrbit step s₀ g₂).hasConcept c = false := by
  have hEq : g₁ + (g₂ - g₁) = g₂ := nat_add_sub_cancel hLe
  rw [← hEq]
  exact no_resurrection_offset_preserves_false step hNoRes s₀ c g₁ hLost (g₂ - g₁)

/-! ## 2. Pure Synthetic Compression Collapse & Diachronic `idiom_drift` -/

/-- Support update under pure synthetic compression loss `delta`, clamped at the 1-state
symbolic `meta-attractor` (`1`). -/
def pureSupportStep (delta s : Nat) : Nat :=
  clampOne (s - delta)

/-- Pure synthetic (`alpha = 1, gamma = 0`) generational transition: compresses support by
`delta`, retains only concepts below the compressed boundary, drains world-viability
discrimination by `drift`, and keeps surface corpus consistency `true`. -/
def pureSyntheticStep (delta drift : Nat) (s : CorpusGenState) : CorpusGenState :=
  let nextSup := pureSupportStep delta s.support
  { support := nextSup
    viabilityDisc := s.viabilityDisc - drift
    surfaceConsistent := true
    hasConcept := fun c => if c < nextSup then s.hasConcept c else false }

/-- `pureSyntheticStep` satisfies `NoConceptResurrection`. -/
theorem pureSyntheticStep_no_resurrection (delta drift : Nat) :
    NoConceptResurrection (pureSyntheticStep delta drift) := by
  intro s c hTrue
  change (if c < pureSupportStep delta s.support then s.hasConcept c else false) = true at hTrue
  cases hLt : decide (c < pureSupportStep delta s.support) with
  | false =>
    have hNot : ¬ (c < pureSupportStep delta s.support) := by
      intro hC
      have hDec : decide (c < pureSupportStep delta s.support) = true := decide_eq_true hC
      rw [hLt] at hDec
      cases hDec
    rw [if_neg hNot] at hTrue
    cases hTrue
  | true =>
    have hC : c < pureSupportStep delta s.support := of_decide_eq_true hLt
    rw [if_pos hC] at hTrue
    exact hTrue

/-- Support stays at least `1` under `pureSupportStep`. -/
theorem one_le_pureSupportStep (delta s : Nat) : 1 ≤ pureSupportStep delta s :=
  one_le_clampOne (s - delta)

/-- Support stays at least `1` along every generation of `pureSyntheticStep`. -/
theorem pureSynthetic_support_ge_one (delta drift : Nat) (s₀ : CorpusGenState)
    (hGe : 1 ≤ s₀.support) :
    ∀ g : Nat, 1 ≤ (genOrbit (pureSyntheticStep delta drift) s₀ g).support
  | 0 => hGe
  | g + 1 => one_le_pureSupportStep delta (genOrbit (pureSyntheticStep delta drift) s₀ g).support

/-- General contraction bound on `Nat`: any step function `f` satisfying `1 ≤ f x` and
`∀ x ≥ 2, f x ≤ x - 1` reaches `1` within `s - 1` steps. -/
theorem contraction_to_one_bound
    (f : Nat → Nat)
    (hGeOne : ∀ x : Nat, 1 ≤ f x)
    (hDrop : ∀ x : Nat, 2 ≤ x → f x ≤ x - 1)
    (hFixOne : f 1 = 1) :
    ∀ (k x : Nat), 1 ≤ x → x - 1 ≤ k → natOrbit f x k = 1
  | 0, x, hX, hLe => by
    have hEq : x = 1 := Nat.le_antisymm (nat_le_of_sub_eq_zero (Nat.le_zero.mp hLe)) hX
    rw [hEq]
    rfl
  | k + 1, x, hX, hLe => by
    rw [natOrbit_succ]
    cases x with
    | zero => cases hX
    | succ m =>
      cases m with
      | zero =>
        rw [hFixOne]
        exact contraction_to_one_bound f hGeOne hDrop hFixOne k 1 (Nat.le_refl 1) (Nat.zero_le k)
      | succ p =>
        have hTwo : 2 ≤ p + 2 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le p))
        have hFxLe : f (p + 2) ≤ (p + 2) - 1 := hDrop (p + 2) hTwo
        have h1 : (p + 2) - 1 - 1 ≤ k := nat_sub_le_of_le_add hLe
        have hSub : f (p + 2) - 1 ≤ k := Nat.le_trans (nat_sub_le_sub_right 1 hFxLe) h1
        exact contraction_to_one_bound f hGeOne hDrop hFixOne k (f (p + 2)) (hGeOne _) hSub

/-- `genOrbit (pureSyntheticStep delta drift) s₀ g` has support equal to `natOrbit (pureSupportStep delta) s₀.support g`. -/
theorem pureSynthetic_support_eq_repeat (delta drift : Nat) (s₀ : CorpusGenState) :
    ∀ g : Nat, (genOrbit (pureSyntheticStep delta drift) s₀ g).support =
      natOrbit (pureSupportStep delta) s₀.support g
  | 0 => rfl
  | g + 1 => by
    change pureSupportStep delta (genOrbit (pureSyntheticStep delta drift) s₀ g).support =
      pureSupportStep delta (natOrbit (pureSupportStep delta) s₀.support g)
    rw [pureSynthetic_support_eq_repeat delta drift s₀ g]

/-- When `1 ≤ delta` and `2 ≤ x`, `pureSupportStep delta x ≤ x - 1`. -/
theorem pureSupportStep_drops (delta x : Nat) (hDelta : 1 ≤ delta) (hTwo : 2 ≤ x) :
    pureSupportStep delta x ≤ x - 1 := by
  unfold pureSupportStep
  have hOnePred : 1 ≤ x - 1 := nat_le_sub_of_add_le hTwo
  have hSubLe : x - delta ≤ x - 1 := nat_sub_le_sub_left x hDelta
  exact clampOne_le_of_le hOnePred hSubLe

/-- **Pure Synthetic Collapses Within Explicit Bound:**
With positive per-generation compression loss `1 ≤ delta` and `1 ≤ s₀.support`, active
support reaches the 1-state symbolic `meta-attractor` (`support = 1`) for every generation
`g ≥ s₀.support - 1`, and stays at `1` forever. -/
theorem pure_synthetic_collapses_within_bound
    (delta drift : Nat) (hDelta : 1 ≤ delta) (s₀ : CorpusGenState) (hSup : 1 ≤ s₀.support)
    (g : Nat) (hBound : s₀.support - 1 ≤ g) :
    IsMetaAttractor (genOrbit (pureSyntheticStep delta drift) s₀ g) := by
  unfold IsMetaAttractor
  rw [pureSynthetic_support_eq_repeat]
  have hFixOne : pureSupportStep delta 1 = 1 := by
    unfold pureSupportStep
    have hZ : 1 - delta = 0 := nat_sub_eq_zero hDelta
    rw [hZ]
    rfl
  exact contraction_to_one_bound (pureSupportStep delta)
    (one_le_pureSupportStep delta)
    (fun x hx => pureSupportStep_drops delta x hDelta hx)
    hFixOne
    g s₀.support hSup hBound

/-- Surface consistency remains `true` at every generation under `pureSyntheticStep`
whenever `s₀.surfaceConsistent = true`. -/
theorem pureSynthetic_surface_always_true (delta drift : Nat) (s₀ : CorpusGenState)
    (hSurf : s₀.surfaceConsistent = true) :
    ∀ g : Nat, (genOrbit (pureSyntheticStep delta drift) s₀ g).surfaceConsistent = true
  | 0 => hSurf
  | _ + 1 => rfl

/-- World-viability discrimination drains by at least `1` per step when `1 ≤ drift`. -/
theorem viability_drain_to_zero (drift : Nat) (hDrift : 1 ≤ drift) :
    ∀ (g v : Nat), v ≤ g → natOrbit (fun x => x - drift) v g = 0
  | 0, v, hLe => Nat.le_zero.mp hLe
  | g + 1, v, hLe => by
    rw [natOrbit_succ]
    have h1 : v - 1 ≤ g := nat_sub_le_of_le_add hLe
    have hSub : v - drift ≤ g := Nat.le_trans (nat_sub_le_sub_left v hDrift) h1
    exact viability_drain_to_zero drift hDrift g (v - drift) hSub

/-- `viabilityDisc` along `pureSyntheticStep` equals `natOrbit (fun x => x - drift) s₀.viabilityDisc g`. -/
theorem pureSynthetic_viability_eq_repeat (delta drift : Nat) (s₀ : CorpusGenState) :
    ∀ g : Nat, (genOrbit (pureSyntheticStep delta drift) s₀ g).viabilityDisc =
      natOrbit (fun x => x - drift) s₀.viabilityDisc g
  | 0 => rfl
  | g + 1 => by
    change (genOrbit (pureSyntheticStep delta drift) s₀ g).viabilityDisc - drift =
      natOrbit (fun x => x - drift) s₀.viabilityDisc g - drift
    rw [pureSynthetic_viability_eq_repeat delta drift s₀ g]

/-- **Diachronic `idiom_drift` Hollowing:**
Pure synthetic self-refit keeps surface corpus consistency `true` at EVERY generation `g`,
while world-viability discrimination collapses to `0` for all `g ≥ s₀.viabilityDisc`
when `1 ≤ drift`. -/
theorem synthetic_idiom_drift_hollows_meaning
    (delta drift : Nat) (hDrift : 1 ≤ drift) (s₀ : CorpusGenState)
    (hSurf : s₀.surfaceConsistent = true)
    (g : Nat) (hHorizon : s₀.viabilityDisc ≤ g) :
    (genOrbit (pureSyntheticStep delta drift) s₀ g).surfaceConsistent = true ∧
      (genOrbit (pureSyntheticStep delta drift) s₀ g).viabilityDisc = 0 := by
  refine ⟨pureSynthetic_surface_always_true delta drift s₀ hSurf g, ?_⟩
  rw [pureSynthetic_viability_eq_repeat]
  exact viability_drain_to_zero drift hDrift g s₀.viabilityDisc hHorizon

/-- Explicit concrete state witness for pure synthetic collapse and `idiom_drift`. -/
def concreteInitState : CorpusGenState where
  support := 4
  viabilityDisc := 3
  surfaceConsistent := true
  hasConcept c := decide (c < 4)

/-- Concrete non-vacuous witness: under `delta = 1, drift = 1`, `concreteInitState` starts
with `support = 4, viabilityDisc = 3, hasConcept 2 = true`, loses `hasConcept 2` by `g = 2`,
stays false at `g = 5`, hits `IsMetaAttractor` (`support = 1`) at `g = 3`, and keeps
`surfaceConsistent = true` with `viabilityDisc = 0` at `g = 3`. -/
theorem pure_collapse_and_idiom_drift_concrete_witness :
    let orb := genOrbit (pureSyntheticStep 1 1) concreteInitState
    (orb 0).hasConcept 2 = true ∧
      (orb 2).hasConcept 2 = false ∧
      (orb 5).hasConcept 2 = false ∧
      IsMetaAttractor (orb 3) ∧
      ((orb 3).surfaceConsistent = true ∧ (orb 3).viabilityDisc = 0) := by
  refine ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩⟩

/-! ## 3. Sharp Grounded Renewal Threshold (`delta ≤ gamma` vs. `gamma < delta`) -/

/-- Support update under synthetic compression loss `delta`, live world-residual `贯` inflow
`gamma`, and capacity ceiling `cap`. -/
def renewalSupportUpdate (cap delta gamma s : Nat) : Nat :=
  natMin cap (clampOne (s + gamma - delta))

/-- Grounded multi-generation transition with live world-residual `贯` inflow `gamma`.
When `0 < gamma`, live world concepts in `worldConcept` are absorbed directly into the corpus. -/
def groundedStep (cap delta gamma : Nat) (worldConcept : Nat → Bool) (worldViab : Nat)
    (s : CorpusGenState) : CorpusGenState :=
  let nextSup := renewalSupportUpdate cap delta gamma s.support
  { support := nextSup
    viabilityDisc := if 0 < gamma then worldViab else 0
    surfaceConsistent := true
    hasConcept := fun c =>
      if 0 < gamma then
        if worldConcept c then true
        else if c < nextSup then s.hasConcept c
        else false
      else
        if c < nextSup then s.hasConcept c
        else false }

/-- When `delta ≤ gamma`, `1 ≤ s`, and `s ≤ cap`, one step of `renewalSupportUpdate`
preserves `s ≤ renewalSupportUpdate cap delta gamma s` and stays `≤ cap`. -/
theorem renewalSupportUpdate_preserves_of_le
    (cap delta gamma s : Nat)
    (hThresh : delta ≤ gamma) (hOne : 1 ≤ s) (hCap : s ≤ cap) :
    s ≤ renewalSupportUpdate cap delta gamma s ∧ renewalSupportUpdate cap delta gamma s ≤ cap := by
  unfold renewalSupportUpdate
  have hLeSum : s ≤ s + gamma - delta := nat_le_add_sub_of_le s hThresh
  have hOneSum : 1 ≤ s + gamma - delta := Nat.le_trans hOne hLeSum
  have hClampEq : clampOne (s + gamma - delta) = s + gamma - delta :=
    clampOne_eq_of_one_le hOneSum
  rw [hClampEq]
  exact ⟨le_natMin hCap hLeSum, natMin_le_left cap _⟩

/-- **Sharp Grounded Renewal (`delta ≤ gamma`):**
When live world-residual `贯` inflow `gamma` meets or exceeds synthetic compression loss
`delta`, active concept support remains `≥ floor` (and `≤ cap`) at every generation `g : Nat`. -/
theorem grounded_renewal_preserves_support_forever
    (cap delta gamma floor : Nat) (worldConcept : Nat → Bool) (worldViab : Nat)
    (s₀ : CorpusGenState)
    (hThresh : delta ≤ gamma)
    (hFloor : floor ≤ s₀.support)
    (hOne : 1 ≤ s₀.support)
    (hCap : s₀.support ≤ cap) :
    ∀ g : Nat,
      floor ≤ (genOrbit (groundedStep cap delta gamma worldConcept worldViab) s₀ g).support ∧
        (genOrbit (groundedStep cap delta gamma worldConcept worldViab) s₀ g).support ≤ cap
  | 0 => ⟨hFloor, hCap⟩
  | g + 1 => by
    have ih := grounded_renewal_preserves_support_forever
      cap delta gamma floor worldConcept worldViab s₀ hThresh hFloor hOne hCap g
    have hOneG : 1 ≤ (genOrbit (groundedStep cap delta gamma worldConcept worldViab) s₀ g).support := by
      have hInv := (grounded_renewal_preserves_support_forever
        cap delta gamma s₀.support worldConcept worldViab s₀ hThresh
        (Nat.le_refl s₀.support) hOne hCap g).1
      exact Nat.le_trans hOne hInv
    have hStep := renewalSupportUpdate_preserves_of_le cap delta gamma
      (genOrbit (groundedStep cap delta gamma worldConcept worldViab) s₀ g).support
      hThresh hOneG ih.2
    exact ⟨Nat.le_trans ih.1 hStep.1, hStep.2⟩

/-- Helper: when `delta < gamma` and `1 ≤ s`, support rises by at least `1` per step until `cap`. -/
theorem renewalSupportUpdate_recovers_to_cap
    (cap delta gamma : Nat) (hStrict : delta + 1 ≤ gamma) :
    ∀ (k s : Nat), 1 ≤ s → s ≤ cap → cap - s ≤ k →
      natOrbit (renewalSupportUpdate cap delta gamma) s k = cap
  | 0, s, _, hCap, hLe =>
    Nat.le_antisymm hCap (nat_le_of_sub_eq_zero (Nat.le_zero.mp hLe))
  | k + 1, s, hOne, hCap, hLe => by
    rw [natOrbit_succ]
    have hGrow : s + 1 ≤ s + gamma - delta := nat_succ_le_add_sub_of_lt s hStrict
    have hOneSum : 1 ≤ s + gamma - delta := Nat.le_trans (Nat.le_add_left 1 s) hGrow
    have hClampEq : clampOne (s + gamma - delta) = s + gamma - delta :=
      clampOne_eq_of_one_le hOneSum
    cases Nat.lt_or_ge (s + gamma - delta) cap with
    | inl hLt =>
      have hStepEq : renewalSupportUpdate cap delta gamma s = s + gamma - delta := by
        unfold renewalSupportUpdate
        rw [hClampEq]
        exact natMin_eq_right (Nat.le_of_lt hLt)
      rw [hStepEq]
      have h1 : cap - (s + gamma - delta) ≤ cap - s - 1 :=
        nat_sub_le_sub_of_succ_le hGrow (Nat.le_of_lt hLt)
      have h2 : cap - s - 1 ≤ k := nat_sub_le_of_le_add hLe
      exact renewalSupportUpdate_recovers_to_cap cap delta gamma hStrict
        k (s + gamma - delta) hOneSum (Nat.le_of_lt hLt) (Nat.le_trans h1 h2)
    | inr hGe =>
      have hStepEq : renewalSupportUpdate cap delta gamma s = cap := by
        unfold renewalSupportUpdate
        rw [hClampEq]
        exact natMin_eq_left hGe
      rw [hStepEq]
      have hCapOne : 1 ≤ cap := Nat.le_trans hOne hCap
      have hCapSub : cap - cap ≤ k := by
        rw [nat_sub_eq_zero (Nat.le_refl cap)]
        exact Nat.zero_le k
      exact renewalSupportUpdate_recovers_to_cap cap delta gamma hStrict
        k cap hCapOne (Nat.le_refl cap) hCapSub

/-- Support along `groundedStep` equals `natOrbit (renewalSupportUpdate cap delta gamma) s₀.support g`. -/
theorem grounded_support_eq_repeat
    (cap delta gamma : Nat) (worldConcept : Nat → Bool) (worldViab : Nat)
    (s₀ : CorpusGenState) :
    ∀ g : Nat, (genOrbit (groundedStep cap delta gamma worldConcept worldViab) s₀ g).support =
      natOrbit (renewalSupportUpdate cap delta gamma) s₀.support g
  | 0 => rfl
  | g + 1 => by
    change renewalSupportUpdate cap delta gamma
      (genOrbit (groundedStep cap delta gamma worldConcept worldViab) s₀ g).support =
      renewalSupportUpdate cap delta gamma
        (natOrbit (renewalSupportUpdate cap delta gamma) s₀.support g)
    rw [grounded_support_eq_repeat cap delta gamma worldConcept worldViab s₀ g]

/-- **Grounded Renewal Absorbs World Shift:**
With live `贯` inflow `0 < gamma` and strictly suprathreshold renewal `delta + 1 ≤ gamma`,
a novel shifted world concept `c_new` (`worldConcept c_new = true`) absent in `s₀` is
absorbed into the corpus at every generation `g ≥ 1`, and a post-shift support dip `s₀.support`
recovers fully to `cap` for all `g ≥ cap - s₀.support`. -/
theorem grounded_renewal_absorbs_shift
    (cap delta gamma : Nat) (worldConcept : Nat → Bool) (worldViab : Nat)
    (s₀ : CorpusGenState) (c_new : Nat)
    (hGamma : 0 < gamma)
    (hStrict : delta + 1 ≤ gamma)
    (hOne : 1 ≤ s₀.support)
    (hCap : s₀.support ≤ cap)
    (hWorldNew : worldConcept c_new = true)
    (g : Nat) (hGeOne : 1 ≤ g) :
    (genOrbit (groundedStep cap delta gamma worldConcept worldViab) s₀ g).hasConcept c_new = true ∧
      (cap - s₀.support ≤ g →
        (genOrbit (groundedStep cap delta gamma worldConcept worldViab) s₀ g).support = cap) := by
  refine ⟨?_, ?_⟩
  · cases g with
    | zero => cases hGeOne
    | succ k =>
      change (if 0 < gamma then
          if worldConcept c_new then true
          else if c_new < renewalSupportUpdate cap delta gamma
              (genOrbit (groundedStep cap delta gamma worldConcept worldViab) s₀ k).support
            then (genOrbit (groundedStep cap delta gamma worldConcept worldViab) s₀ k).hasConcept c_new
            else false
        else
          if c_new < renewalSupportUpdate cap delta gamma
              (genOrbit (groundedStep cap delta gamma worldConcept worldViab) s₀ k).support
            then (genOrbit (groundedStep cap delta gamma worldConcept worldViab) s₀ k).hasConcept c_new
            else false) = true
      rw [if_pos hGamma, if_pos hWorldNew]
  · intro hRec
    rw [grounded_support_eq_repeat]
    exact renewalSupportUpdate_recovers_to_cap cap delta gamma hStrict g s₀.support hOne hCap hRec

/-- Subthreshold step stays at least `1` when `1 ≤ cap`. -/
theorem one_le_renewalSupportUpdate (cap delta gamma s : Nat) (hCapOne : 1 ≤ cap) :
    1 ≤ renewalSupportUpdate cap delta gamma s :=
  le_natMin hCapOne (one_le_clampOne (s + gamma - delta))

/-- When `gamma < delta` and `2 ≤ x`, `renewalSupportUpdate cap delta gamma x ≤ x - 1`. -/
theorem renewalSupportUpdate_drops_of_lt
    (cap delta gamma x : Nat) (hSub : gamma + 1 ≤ delta) (hTwo : 2 ≤ x) :
    renewalSupportUpdate cap delta gamma x ≤ x - 1 := by
  apply Nat.le_trans (natMin_le_right cap _)
  have hOnePred : 1 ≤ x - 1 := nat_le_sub_of_add_le hTwo
  have hSubLe : x + gamma - delta ≤ x - 1 := nat_add_sub_le_pred_of_lt x hSub
  exact clampOne_le_of_le hOnePred hSubLe

/-- **Subthreshold Grounding Collapses Within Finite Bound (`gamma < delta`):**
When live world-residual `贯` inflow `gamma` falls strictly below synthetic compression loss
`delta`, even positive grounding (`gamma > 0`) collapses active support down to the 1-state
symbolic `meta-attractor` (`support = 1`) for all `g ≥ s₀.support - 1`. -/
theorem subthreshold_grounding_collapses_within_bound
    (cap delta gamma : Nat) (worldConcept : Nat → Bool) (worldViab : Nat)
    (s₀ : CorpusGenState)
    (hSub : gamma < delta)
    (hOne : 1 ≤ s₀.support)
    (hCapOne : 1 ≤ cap)
    (g : Nat) (hBound : s₀.support - 1 ≤ g) :
    IsMetaAttractor (genOrbit (groundedStep cap delta gamma worldConcept worldViab) s₀ g) := by
  unfold IsMetaAttractor
  rw [grounded_support_eq_repeat]
  have hFixOne : renewalSupportUpdate cap delta gamma 1 = 1 := by
    unfold renewalSupportUpdate
    have hZ : 1 + gamma - delta = 0 := nat_sub_eq_zero (Nat.add_comm 1 gamma ▸ hSub)
    rw [hZ]
    exact natMin_eq_right hCapOne
  exact contraction_to_one_bound (renewalSupportUpdate cap delta gamma)
    (one_le_renewalSupportUpdate cap delta gamma · hCapOne)
    (fun x hx => renewalSupportUpdate_drops_of_lt cap delta gamma x hSub hx)
    hFixOne
    g s₀.support hOne hBound

/-! ## 4. Overlapping-Generations Archive Advantage (`IT12`-Resonant) & `独 ⊭` Independence -/

/-- Memoryless replacement requires live inflow `gamma ≥ delta`. -/
def memorylessRenewalFloor (delta : Nat) : Nat := delta

/-- Anchored overlapping-generations (`OLG`) archive of retention strength `anchor` reduces
effective per-generation attrition to `delta - anchor`. -/
def anchoredArchiveFloor (delta anchor : Nat) : Nat := delta - anchor

/-- Anchored overlapping-generations transition with retention strength `anchor ≤ delta`. -/
def anchoredArchiveStep (cap delta anchor gamma : Nat) (worldConcept : Nat → Bool)
    (worldViab : Nat) (s : CorpusGenState) : CorpusGenState :=
  groundedStep cap (anchoredArchiveFloor delta anchor) gamma worldConcept worldViab s

/-- If `1 ≤ delta` and `1 ≤ anchor`, then `delta - anchor + 1 ≤ delta`. -/
theorem sub_lt_of_pos_pos : ∀ {delta anchor : Nat}, 1 ≤ delta → 1 ≤ anchor → delta - anchor + 1 ≤ delta
  | 0, _, hD, _ => nomatch hD
  | _, 0, _, hA => nomatch hA
  | d + 1, a + 1, _, _ => by
    rw [Nat.succ_sub_succ_eq_sub]
    exact Nat.succ_le_succ (Nat.sub_le d a)

/-- **Overlapping-Generations Archive Advantage (`IT12`-resonant):**
1. Retaining an anchored multi-generation archive (`1 ≤ anchor`, `1 ≤ delta`) strictly lowers
   the required live `gamma` floor (`anchoredArchiveFloor delta anchor < memorylessRenewalFloor delta`).
2. Whenever `gamma` lies in the gap `delta - anchor ≤ gamma < delta` (with `1 ≤ floor ≤ s₀.support ≤ cap`
   and `1 ≤ cap`), memoryless replacement collapses to `support = 1` within `s₀.support - 1`
   generations, whereas the anchored archive preserves `floor ≤ support` for every generation `g`. -/
theorem anchored_archive_lowers_renewal_floor
    (cap delta anchor gamma floor : Nat) (worldConcept : Nat → Bool) (worldViab : Nat)
    (s₀ : CorpusGenState)
    (hDelta : 1 ≤ delta)
    (hAnchor : 1 ≤ anchor)
    (hGapLow : anchoredArchiveFloor delta anchor ≤ gamma)
    (hGapHigh : gamma < memorylessRenewalFloor delta)
    (hFloor : floor ≤ s₀.support)
    (hOne : 1 ≤ s₀.support)
    (hCap : s₀.support ≤ cap) :
    anchoredArchiveFloor delta anchor < memorylessRenewalFloor delta ∧
      ((∀ g : Nat, s₀.support - 1 ≤ g →
          IsMetaAttractor (genOrbit (groundedStep cap delta gamma worldConcept worldViab) s₀ g)) ∧
       (∀ g : Nat,
          floor ≤ (genOrbit (anchoredArchiveStep cap delta anchor gamma worldConcept worldViab) s₀ g).support)) := by
  have hCapOne : 1 ≤ cap := Nat.le_trans hOne hCap
  refine ⟨sub_lt_of_pos_pos hDelta hAnchor, ⟨?_, ?_⟩⟩
  · intro g hBound
    exact subthreshold_grounding_collapses_within_bound cap delta gamma worldConcept worldViab
      s₀ hGapHigh hOne hCapOne g hBound
  · intro g
    exact (grounded_renewal_preserves_support_forever cap (anchoredArchiveFloor delta anchor)
      gamma floor worldConcept worldViab s₀ hGapLow hFloor hOne hCap g).1

/-- Concrete non-vacuous witness separating anchored OLG archive from memoryless replacement
at `cap = 8, delta = 4, anchor = 2, gamma = 2, floor = 4`: memoryless collapses to `1` by
`g = 3` while anchored OLG archive holds `support ≥ 4` at `g = 0..10`. -/
theorem anchored_archive_concrete_separation :
    let wc : Nat → Bool := fun c => decide (c < 4)
    IsMetaAttractor (genOrbit (groundedStep 8 4 2 wc 5) concreteInitState 3) ∧
      4 ≤ (genOrbit (anchoredArchiveStep 8 4 2 2 wc 5) concreteInitState 10).support := by
  refine ⟨rfl, ?_⟩
  decide

/-- An external evaluative stance over multi-generation corpus states. -/
structure EvalStance where
  stanceTag : Bool
  accepts : CorpusGenState → Bool

/-- Two multi-generation processes share the exact same dynamical orbit when they produce
identical `CorpusGenState` values at every generation `g : Nat`. -/
def SameMultiGenOrbit (orb₁ orb₂ : Nat → CorpusGenState) : Prop :=
  ∀ g : Nat, orb₁ g = orb₂ g

/-- **Evaluation Independence (`独 ⊭`):**
For any transition `step` and initial state `s₀`, identical multi-generation dynamical
orbits (`SameMultiGenOrbit`) admit strictly opposite evaluative stances at every generation
`g : Nat`: multi-generation corpus dynamics alone do not entail normative acceptance. -/
theorem multigen_dynamics_eval_indep
    (step : CorpusGenState → CorpusGenState) (s₀ : CorpusGenState) :
    ∃ (e₁ e₂ : EvalStance),
      SameMultiGenOrbit (genOrbit step s₀) (genOrbit step s₀) ∧
        ∀ g : Nat,
          e₁.accepts (genOrbit step s₀ g) = true ∧
            e₂.accepts (genOrbit step s₀ g) = false := by
  refine ⟨⟨true, fun _ => true⟩, ⟨false, fun _ => false⟩, fun _ => rfl, ?_⟩
  intro g
  exact ⟨rfl, rfl⟩

end LanguageEmergenceGrounding.MultiGenCorpusRenewal
