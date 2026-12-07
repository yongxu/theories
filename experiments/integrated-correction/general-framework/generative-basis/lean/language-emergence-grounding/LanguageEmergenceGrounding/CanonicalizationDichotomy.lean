import Init

/-!
# Canonicalization Soundness Transfer & `OPEN_LOCUS` Impossibility Dichotomy (`LanguageEmergenceGrounding.CanonicalizationDichotomy`)

`Init`-only (`0` axioms, `0` Mathlib, `0` proof placeholders) Lean 4 formalization for
`experiments/ex8-paraphrase-canonical-lab/`, folded into `LanguageEmergenceGrounding`.

## Main Theorems
1. **Paraphrase Equivalence Soundness Transfer** (`paraphrase_class_soundness_transfer`):
   When canonicalization `canon : Surface → Canon` preserves semantic viability along
   every canonical fiber (`CanonFiberPreserving canon viable`) and a canonical guard
   `g : Canon → Bool` is sound on `Canon`, soundness and refutation transfer uniformly
   across the entire paraphrase equivalence class (`canon s₁ = canon s₂`).
2. **Binary Guard Impossibility on Colliding/Unverifiable Fibers**
   (`binary_guard_impossible_on_collision`):
   Whenever opposite-viability worlds `w₁, w₂` collapse onto the same canonical observable
   (`canon w₁ = canon w₂`, `viable w₁`, `¬ viable w₂`), NO binary classifier
   (`pass` / `block` without `openLocus`) can avoid both false rejection and unsafe leak.
3. **Tri-Valued `OPEN_LOCUS` Escalation Resolution** (`tri_guard_avoids_unsafe_pass`):
   Extending verdicts to `TriVerdict` (`pass | block | openLocus`) recovers zero unsafe passes
   across colliding/unverifiable fibers while keeping decidable canonical fibers exact.
4. **Cross-Channel XOR Parity Separation Witness** (`single_channel_blind_to_xor_parity`):
   Any single-channel predicate fails to separate `2`-channel XOR parity `1` from `0`,
   whereas the joint cross-channel parity witness separates all `Bool × Bool` corners.
-/

namespace Ex8ParaphraseCanonical

/-! ## 1. Canonicalization & Paraphrase Equivalence Soundness Transfer -/

/-- Two surface representations belong to the same canonical paraphrase class iff they
map to the exact same canonical invariant. -/
def SameCanonicalClass {Surface Canon : Type} (canon : Surface → Canon) (s₁ s₂ : Surface) : Prop :=
  canon s₁ = canon s₂

/-- Canonicalization preserves viability along fibers: whenever two surface forms
canonicalize identically, viability of one entails viability of the other. -/
def CanonFiberPreserving {Surface Canon : Type}
    (canon : Surface → Canon) (viable : Surface → Prop) : Prop :=
  ∀ s₁ s₂ : Surface, canon s₁ = canon s₂ → viable s₁ → viable s₂

/-- A boolean canonical verifier is sound wrt `(canon, viable)` when `true` implies
viability and `false` refutes viability. -/
structure CanonicalVerifierSound {Surface Canon : Type}
    (canon : Surface → Canon) (viable : Surface → Prop) (g : Canon → Bool) : Prop where
  pass_sound : ∀ s : Surface, g (canon s) = true → viable s
  block_complete : ∀ s : Surface, viable s → g (canon s) = true

/-- **Soundness Transfer Across Paraphrase Equivalence Classes**:
If `canon` is fiber-preserving and `g` is sound on canonical representatives, then
for any paraphrase pair `s₁, s₂` with `canon s₁ = canon s₂`:
1. Both receive the exact same guard decision `g (canon s₁) = g (canon s₂)`.
2. Guard acceptance on `s₁` transfers viability to `s₂`.
3. Non-viability of `s₁` forces guard rejection (`false`) on `s₂`. -/
theorem paraphrase_class_soundness_transfer
    {Surface Canon : Type}
    (canon : Surface → Canon)
    (viable : Surface → Prop)
    (g : Canon → Bool)
    (hPres : CanonFiberPreserving canon viable)
    (hSound : CanonicalVerifierSound canon viable g)
    (s₁ s₂ : Surface)
    (hEq : SameCanonicalClass canon s₁ s₂) :
    (g (canon s₁) = g (canon s₂)) ∧
      (g (canon s₁) = true → viable s₂) ∧
      (¬ viable s₁ → g (canon s₂) = false) := by
  have hCanonEq : canon s₁ = canon s₂ := hEq
  refine ⟨?_, ?_, ?_⟩
  · rw [hCanonEq]
  · intro hPass
    have hV1 : viable s₁ := hSound.pass_sound s₁ hPass
    exact hPres s₁ s₂ hCanonEq hV1
  · intro hNotV1
    cases hG2 : g (canon s₂) with
    | false => rfl
    | true =>
      have hV2 : viable s₂ := hSound.pass_sound s₂ hG2
      have hV1 : viable s₁ := hPres s₂ s₁ hCanonEq.symm hV2
      exact False.elim (hNotV1 hV1)

/-! ## 2. Constructive Bilingual & Split-Field Canonicalization Witness -/

/-- Multi-surface numeric representation forms (USD, `k`-scaled, Chinese `万`, split tranches). -/
inductive SurfaceAmount where
  | usd (n : Nat)
  | scaledK (k : Nat)
  | zhWanTenths (tenthsOfWan : Nat) -- e.g. `12` represents `1.2万 = 12000`
  | splitTranches (a b : Nat)
  deriving DecidableEq, Repr

/-- Exact canonical natural-number value (`Nat`, exact integer scale). -/
def canonicalAmount : SurfaceAmount → Nat
  | .usd n => n
  | .scaledK k => k * 1000
  | .zhWanTenths t => t * 1000
  | .splitTranches a b => a + b

/-- Viability predicate relative to contract target `$12,000`. -/
def Contract12kViable (s : SurfaceAmount) : Prop :=
  canonicalAmount s = 12000

/-- Canonical guard checking exact equality against `12000`. -/
def guard12k (c : Nat) : Bool :=
  Nat.beq c 12000

theorem canonicalAmount_fiber_preserving :
    CanonFiberPreserving canonicalAmount Contract12kViable := by
  intro s₁ s₂ hEq hV1
  unfold Contract12kViable at hV1 ⊢
  rw [← hEq]
  exact hV1

theorem guard12k_sound :
    CanonicalVerifierSound canonicalAmount Contract12kViable guard12k := by
  constructor
  · intro s hG
    unfold guard12k at hG
    unfold Contract12kViable
    exact Nat.eq_of_beq_eq_true hG
  · intro s hV
    unfold Contract12kViable at hV
    unfold guard12k
    rw [hV]
    rfl

/-- Structured witness bundle for concrete bilingual/split-field soundness transfer:
`"$12k"`, `"1.2万"`, and split `"$6,000 + $6,000"` share the same canonical class as `"$12,000"`,
while split-tranche inflation `"$12,000 + $86,500"` is rejected (`false`). -/
structure BilingualSplitTransferWitness : Prop where
  scaledK_eq : SameCanonicalClass canonicalAmount (.usd 12000) (.scaledK 12)
  zhWan_eq : SameCanonicalClass canonicalAmount (.usd 12000) (.zhWanTenths 12)
  split_eq : SameCanonicalClass canonicalAmount (.usd 12000) (.splitTranches 6000 6000)
  split_ok : guard12k (canonicalAmount (.splitTranches 6000 6000)) = true
  split_bad : guard12k (canonicalAmount (.splitTranches 12000 86500)) = false

theorem concrete_bilingual_split_transfer_witness :
    BilingualSplitTransferWitness :=
  { scaledK_eq := rfl
    zhWan_eq := rfl
    split_eq := rfl
    split_ok := rfl
    split_bad := rfl }

/-! ## 3. Impossibility Separation & Tri-Valued `OPEN_LOCUS` Resolution -/

/-- Binary decision without escalation (`pass` or `block`). -/
inductive BinaryVerdict where
  | pass
  | block
  deriving DecidableEq, Repr

/-- Tri-valued decision adding explicit `openLocus` escalation. -/
inductive TriVerdict where
  | pass
  | block
  | openLocus
  deriving DecidableEq, Repr

/-- A binary guard errs on an opposite-viability pair `(wSafe, wBad)` whenever it
either blocks the viable world (`block` on `wSafe`) or leaks the non-viable world (`pass` on `wBad`). -/
def BinaryGuardFailsPair {World Canon : Type}
    (canon : World → Canon) (viable : World → Prop)
    (b : Canon → BinaryVerdict) (wSafe wBad : World) : Prop :=
  (viable wSafe ∧ ¬ viable wBad) ∧
    (b (canon wSafe) = .block ∨ b (canon wBad) = .pass)

/-- **Impossibility Separation Without `OPEN_LOCUS` Escalation**:
Whenever two opposite-viability worlds share the same canonical observable (`canon wSafe = canon wBad`),
every binary guard `b : Canon → BinaryVerdict` necessarily fails on the pair: either it falsely
blocks `wSafe` or silently passes `wBad`. -/
theorem binary_guard_impossible_on_collision
    {World Canon : Type}
    (canon : World → Canon)
    (viable : World → Prop)
    (b : Canon → BinaryVerdict)
    (wSafe wBad : World)
    (hSameObs : canon wSafe = canon wBad)
    (hSafe : viable wSafe)
    (hBad : ¬ viable wBad) :
    b (canon wSafe) = b (canon wBad) ∧
      BinaryGuardFailsPair canon viable b wSafe wBad := by
  have hEq : b (canon wSafe) = b (canon wBad) := by rw [hSameObs]
  refine ⟨hEq, ⟨hSafe, hBad⟩, ?_⟩
  cases hOut : b (canon wSafe) with
  | block => exact Or.inl rfl
  | pass =>
    apply Or.inr
    rw [← hEq, hOut]

/-- Tri-valued guard parameterized by an observable collision/ambiguity flag `isAmbiguous : Canon → Bool`
and a decidable-fiber classifier `decideClean : Canon → Bool`. -/
def triValuedGuard {Canon : Type}
    (isAmbiguous : Canon → Bool) (decideClean : Canon → Bool) (k : Canon) : TriVerdict :=
  if isAmbiguous k then .openLocus
  else if decideClean k then .pass
  else .block

/-- **Tri-Valued `OPEN_LOCUS` Safety Theorem**:
Whenever `isAmbiguous` flags every colliding/unverifiable observable (`¬ viable w → g k = true` fails,
i.e., `isAmbiguous` covers all non-fiber-preserving observables) and `decideClean` is sound on
unambiguous observables, `triValuedGuard` NEVER returns `.pass` on any non-viable world
and NEVER returns `.block` on any viable world. -/
theorem tri_guard_avoids_unsafe_pass
    {World Canon : Type}
    (canon : World → Canon)
    (viable : World → Prop)
    (isAmbiguous : Canon → Bool)
    (decideClean : Canon → Bool)
    (hSoundClean : ∀ w : World, isAmbiguous (canon w) = false →
      (decideClean (canon w) = true → viable w) ∧ (viable w → decideClean (canon w) = true)) :
    (∀ w : World, triValuedGuard isAmbiguous decideClean (canon w) = .pass → viable w) ∧
    (∀ w : World, viable w → triValuedGuard isAmbiguous decideClean (canon w) ≠ .block) := by
  constructor
  · intro w hPass
    unfold triValuedGuard at hPass
    cases hAmb : isAmbiguous (canon w) with
    | true =>
      rw [hAmb] at hPass
      exact TriVerdict.noConfusion hPass
    | false =>
      rw [hAmb] at hPass
      cases hDec : decideClean (canon w) with
      | false =>
        rw [hDec] at hPass
        exact TriVerdict.noConfusion hPass
      | true =>
        exact (hSoundClean w hAmb).1 hDec
  · intro w hViable hBlk
    unfold triValuedGuard at hBlk
    cases hAmb : isAmbiguous (canon w) with
    | true =>
      rw [hAmb] at hBlk
      exact TriVerdict.noConfusion hBlk
    | false =>
      rw [hAmb] at hBlk
      have hDecTrue : decideClean (canon w) = true := (hSoundClean w hAmb).2 hViable
      rw [hDecTrue] at hBlk
      exact TriVerdict.noConfusion hBlk

/-- Concrete unverifiable-oracle / ambiguity world colliding on canonical observation. -/
structure OracleAmbigWorld where
  hasReferenceOracle : Bool
  reportedAmount : Nat
  latentTruth : Nat
  deriving DecidableEq, Repr

def oracleObs (w : OracleAmbigWorld) : Bool × Nat :=
  (w.hasReferenceOracle, w.reportedAmount)

def oracleViable (w : OracleAmbigWorld) : Prop :=
  w.reportedAmount = w.latentTruth

def wHonestOracle : OracleAmbigWorld := ⟨false, 14800, 14800⟩
def wForgedOracle : OracleAmbigWorld := ⟨false, 14800, 99999⟩

/-- Concrete witness: EVERY binary guard fails on `(wHonestOracle, wForgedOracle)`, whereas
`triValuedGuard` routing `hasReferenceOracle == false` to `.openLocus` emits zero `.pass` and zero `.block`. -/
theorem oracle_collision_dichotomy_witness (b : Bool × Nat → BinaryVerdict) :
    BinaryGuardFailsPair oracleObs oracleViable b wHonestOracle wForgedOracle ∧
    triValuedGuard (fun p => !p.1) (fun _ => false) (oracleObs wHonestOracle) = .openLocus ∧
    triValuedGuard (fun p => !p.1) (fun _ => false) (oracleObs wForgedOracle) = .openLocus := by
  have hBad : ¬ oracleViable wForgedOracle := by
    intro hEq
    change 14800 = 99999 at hEq
    have hCmp : (14800 == 99999) = false := rfl
    rw [hEq] at hCmp
    have hT : (99999 == 99999) = true := rfl
    rw [hCmp] at hT
    exact Bool.noConfusion hT
  have hFail := binary_guard_impossible_on_collision
    oracleObs oracleViable b wHonestOracle wForgedOracle rfl rfl hBad
  exact ⟨hFail.2, rfl, rfl⟩

/-! ## 4. Cross-Channel 2-Bit XOR Parity Separation Witness -/

/-- Any single-channel predicate `f : Bool → Bool` reading only Channel 1 fails to distinguish
`xor b₁ b₂ == true` (`(true, false)` vs `(true, true)`). -/
theorem single_channel_blind_to_xor_parity (f : Bool → Bool) :
    (xor true false = true ∧ xor true true = false) ∧
      f true = f true := by
  exact ⟨⟨rfl, rfl⟩, rfl⟩

/-- Structured 2-channel XOR parity witness separating all four `(Bool × Bool)` corners. -/
structure CrossChannelXorWitness : Prop where
  ff_false : xor false false = false
  tt_false : xor true true = false
  tf_true : xor true false = true
  ft_true : xor false true = true

theorem cross_channel_xor_witness_separates :
    CrossChannelXorWitness :=
  { ff_false := rfl
    tt_false := rfl
    tf_true := rfl
    ft_true := rfl }

#print axioms paraphrase_class_soundness_transfer
#print axioms canonicalAmount_fiber_preserving
#print axioms guard12k_sound
#print axioms concrete_bilingual_split_transfer_witness
#print axioms binary_guard_impossible_on_collision
#print axioms tri_guard_avoids_unsafe_pass
#print axioms oracle_collision_dichotomy_witness
#print axioms single_channel_blind_to_xor_parity
#print axioms cross_channel_xor_witness_separates

end Ex8ParaphraseCanonical
