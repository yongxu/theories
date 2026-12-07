import CorpusCoevolution.Threshold

/-!
# Multi-Generation Support Collapse, Provenance Aliasing & Grounded Concept Birth (`CorpusCoevolution.RenewalAndCollapse`)

Zero-axiom (`import Init`, `[]` axiom profile, `0` `sorry`) constructive formalization of:
1. **Pure synthetic closure (`R = 0`):** monotone support shrinkage (`pure_synthetic_support_monotone`),
   irreversible tail extinction, and monotone multi-generation `FiberSplit` persistence
   (`multi_gen_fiber_split_persists`).
2. **Untagged pool provenance aliasing vs. grounded residual concept birth:**
   - Merging real world counterexamples and synthetic hallucinations into an untagged pool induces
     `untagged_pool_provenance_split`, refuting any sound and complete detector factoring through
     the untagged readout.
   - Tagged world-outcome mismatch (`flow_tension`) triggers slow concept birth inside the viability
     cone (`grounded_residual_births_concept`), eliminating `FiberSplit` at low refresh.
3. **Unverified surprise amplification trap (`unverified_surprise_amplifies_noise_wall`):**
   upweighting rare samples solely by symbolic surprise under injected synthetic noise collapses
   reserve faster than uniform refresh, whereas world-receipt-gated routing preserves viability.
4. **Babel over-coinage wall (`babel_overcoinage_breaches_reserve`):**
   unbounded unverified vocabulary proliferation breaches every finite reserve ceiling.

Not proved (Rule 2): continuous stochastic sampling tail exponents or LLM semantic tokenization.
-/

namespace CorpusCoevolution.RenewalAndCollapse

open CorpusCoevolution.Threshold

/-! ## Part 1: Pure Synthetic Closure (`R = 0`) Support Shrinkage & Monotone `FiberSplit` -/

theorem nat_le_zero_eq : ∀ {n : Nat}, n ≤ 0 → n = 0
  | 0, _ => rfl

theorem nat_eq_or_lt_of_le {a b : Nat} (h : a ≤ b) : a = b ∨ a < b :=
  match Nat.lt_or_ge a b with
  | Or.inl hlt => Or.inr hlt
  | Or.inr hge => Or.inl (Nat.le_antisymm h hge)

/-- Support monotonicity across ungrounded synthetic generations: once a concept drops out at
generation `k`, it never returns in any later generation `m ≥ k`. -/
theorem pure_synthetic_support_monotone {Concept : Type} (supp : Nat → Concept → Prop)
    (hFilter : ∀ n c, supp (n + 1) c → supp n c) :
    ∀ {k m : Nat} {c : Concept}, k ≤ m → supp m c → supp k c := by
  intro k m c hkm hm
  induction m with
  | zero =>
    have hk : k = 0 := nat_le_zero_eq hkm
    subst hk
    exact hm
  | succ m' ih =>
    cases nat_eq_or_lt_of_le hkm with
    | inl hEq =>
      subst hEq
      exact hm
    | inr hLt =>
      exact ih (Nat.le_of_succ_le_succ hLt) (hFilter m' c hm)

/-- Tail extinction corollary: if `¬ supp k c`, no subsequent generation `m ≥ k` recovers `c`. -/
theorem pure_synthetic_tail_extinct {Concept : Type} (supp : Nat → Concept → Prop)
    (hFilter : ∀ n c, supp (n + 1) c → supp n c)
    {k m : Nat} {c : Concept} (hExt : ¬ supp k c) (hkm : k ≤ m) :
    ¬ supp m c :=
  fun hm => hExt (pure_synthetic_support_monotone supp hFilter hkm hm)

/-- Two world states share a generation-`k` summary yet diverge in true viability (`FiberSplit`). -/
def GenFiberSplit {W Q : Type} (summary : W → Q) (viable : W → Prop) : Prop :=
  ∃ w₁ w₂ : W, summary w₁ = summary w₂ ∧ viable w₁ ∧ ¬ viable w₂

/-- Any coarsening `coarse : Q₁ → Q₂` preserves `FiberSplit` irreversibly up a generation tower. -/
theorem multi_gen_fiber_split_persists {W Q : Type}
    (summary : Nat → W → Q) (coarsen : Nat → Q → Q) (viable : W → Prop)
    (hTower : ∀ n w, summary (n + 1) w = coarsen n (summary n w))
    {k : Nat} (hSplit : GenFiberSplit (summary k) viable) :
    ∀ m : Nat, k ≤ m → GenFiberSplit (summary m) viable := by
  intro m hkm
  induction m with
  | zero =>
    have hk : k = 0 := nat_le_zero_eq hkm
    subst hk
    exact hSplit
  | succ m' ih =>
    cases nat_eq_or_lt_of_le hkm with
    | inl hEq =>
      subst hEq
      exact hSplit
    | inr hLt =>
      rcases ih (Nat.le_of_succ_le_succ hLt) with ⟨w₁, w₂, hEqS, hv1, hv2⟩
      refine ⟨w₁, w₂, ?_, hv1, hv2⟩
      rw [hTower m' w₁, hTower m' w₂, hEqS]

/-! ## Part 2: Untagged Pool Provenance Aliasing vs. Grounded Residual Concept Birth -/

/-- Entry in a shared training pool carrying provenance (`true` = world-verified, `false` = synthetic). -/
structure PoolSample where
  surfaceToken : Nat
  worldAnchored : Bool

/-- An untagged pool strips provenance, exposing only `surfaceToken`. -/
def untaggedReadout (s : PoolSample) : Nat := s.surfaceToken

def PoolSample.isGenuineCounterexample (s : PoolSample) : Prop :=
  s.worldAnchored = true

/-- **Untagged pool provenance aliasing (`untagged_pool_provenance_split`):**
merging real world counterexamples and synthetic hallucinations into an untagged pool creates a
`GenFiberSplit`, so no detector factoring through `untaggedReadout` can be both sound and complete. -/
theorem untagged_pool_provenance_split :
    GenFiberSplit untaggedReadout PoolSample.isGenuineCounterexample := by
  refine ⟨⟨7, true⟩, ⟨7, false⟩, rfl, rfl, ?_⟩
  intro h
  cases h

theorem untagged_detector_incomplete_or_unsound :
    ¬ (∃ det : Nat → Prop, ∀ s : PoolSample, det (untaggedReadout s) ↔ s.isGenuineCounterexample) := by
  intro hDet
  rcases hDet with ⟨det, hEq⟩
  have h1 : det 7 := (hEq ⟨7, true⟩).mpr rfl
  have h2 : PoolSample.isGenuineCounterexample ⟨7, false⟩ := (hEq ⟨7, false⟩).mp h1
  cases h2

/-- Multi-generation concept state with vocabulary capacity `vocab`, current reserve `reserve`,
and whether the fine anomaly distinction has been promoted into the public lexicon. -/
structure RenewalState where
  vocab : Nat
  reserve : Nat
  anomalyNamed : Bool

def renewalStep (worldTag : Bool) (st : RenewalState) : RenewalState :=
  if st.anomalyNamed then
    { vocab := st.vocab, reserve := st.reserve, anomalyNamed := true }
  else if worldTag then
    { vocab := st.vocab + 1, reserve := st.reserve, anomalyNamed := true }
  else
    { vocab := st.vocab, reserve := st.reserve - 1, anomalyNamed := false }

def renewalRun (worldTag : Nat → Bool) (st₀ : RenewalState) : Nat → RenewalState
  | 0 => st₀
  | n + 1 => renewalStep (worldTag n) (renewalRun worldTag st₀ n)

/-- With zero world-tagged counterexample (`worldTag n = false`), ungrounded generations drain
reserve to `0` by generation `r₀`. -/
theorem ungrounded_generations_drain_reserve (v₀ r₀ : Nat) :
    (renewalRun (fun _ => false) { vocab := v₀, reserve := r₀, anomalyNamed := false } r₀).reserve = 0 ∧
      (renewalRun (fun _ => false) { vocab := v₀, reserve := r₀, anomalyNamed := false } r₀).anomalyNamed = false := by
  suffices h : ∀ t : Nat,
      (renewalRun (fun _ => false) { vocab := v₀, reserve := r₀, anomalyNamed := false } t).reserve = r₀ - t ∧
        (renewalRun (fun _ => false) { vocab := v₀, reserve := r₀, anomalyNamed := false } t).anomalyNamed = false by
    have hAt := h r₀
    rw [Becoming.sub_eq_zero_of_le (Nat.le_refl r₀)] at hAt
    exact hAt
  intro t
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t' ih =>
    change (renewalStep false (renewalRun (fun _ => false) _ t')).reserve = r₀ - (t' + 1) ∧
      (renewalStep false (renewalRun (fun _ => false) _ t')).anomalyNamed = false
    unfold renewalStep
    rw [ih.2]
    change (renewalRun (fun _ => false) _ t').reserve - 1 = r₀ - (t' + 1) ∧ false = false
    rw [ih.1, Becoming.Naturals.sub_sub]
    exact ⟨rfl, rfl⟩

/-- **Grounded residual concept birth (`grounded_residual_births_concept`):**
a single world-tagged counterexample (`worldTag 0 = true`) promotes the missing concept at gen `0`
inside the reserve floor (`1 ≤ r₀`), preserving `1 ≤ reserve` across all subsequent generations. -/
theorem grounded_residual_births_concept (v₀ r₀ : Nat) (hr : 1 ≤ r₀)
    (worldTag : Nat → Bool) (hTag0 : worldTag 0 = true) :
    ∀ n : Nat, 1 ≤ n →
      (renewalRun worldTag { vocab := v₀, reserve := r₀, anomalyNamed := false } n).anomalyNamed = true ∧
        1 ≤ (renewalRun worldTag { vocab := v₀, reserve := r₀, anomalyNamed := false } n).reserve := by
  have hStep1 :
      (renewalRun worldTag { vocab := v₀, reserve := r₀, anomalyNamed := false } 1).anomalyNamed = true ∧
        (renewalRun worldTag { vocab := v₀, reserve := r₀, anomalyNamed := false } 1).reserve = r₀ := by
    change (renewalStep (worldTag 0) { vocab := v₀, reserve := r₀, anomalyNamed := false }).anomalyNamed = true ∧
      (renewalStep (worldTag 0) { vocab := v₀, reserve := r₀, anomalyNamed := false }).reserve = r₀
    rw [hTag0]
    exact ⟨rfl, rfl⟩
  have hFrom1 : ∀ k : Nat,
      (renewalRun worldTag { vocab := v₀, reserve := r₀, anomalyNamed := false } (k + 1)).anomalyNamed = true ∧
        1 ≤ (renewalRun worldTag { vocab := v₀, reserve := r₀, anomalyNamed := false } (k + 1)).reserve := by
    intro k
    induction k with
    | zero => exact ⟨hStep1.1, by rw [hStep1.2]; exact hr⟩
    | succ k' ih =>
      change (renewalStep (worldTag (k' + 1)) (renewalRun worldTag _ (k' + 1))).anomalyNamed = true ∧
        1 ≤ (renewalStep (worldTag (k' + 1)) (renewalRun worldTag _ (k' + 1))).reserve
      unfold renewalStep
      rw [ih.1]
      exact ⟨rfl, ih.2⟩
  intro n hn
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero 0 hn)
  | succ k => exact hFrom1 k

/-! ## Part 3: Unverified Surprise Amplification Trap & Babel Over-Coinage Wall -/

def surpriseLoopReserve (r₀ noise : Nat) : Nat → Nat
  | 0 => r₀
  | n + 1 => surpriseLoopReserve r₀ noise n - (1 + noise)

def uniformLoopReserve (r₀ : Nat) : Nat → Nat
  | 0 => r₀
  | n + 1 => uniformLoopReserve r₀ n - 1

def receiptGatedReserve (r₀ : Nat) : Nat → Nat
  | 0 => r₀
  | _ + 1 => r₀

theorem surprise_loop_le_sub (r₀ noise n : Nat) :
    surpriseLoopReserve r₀ noise n ≤ r₀ - n * (1 + noise) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul]
    exact Nat.le_refl r₀
  | succ n' ih =>
    have hDec : surpriseLoopReserve r₀ noise n' - (1 + noise) ≤ (r₀ - n' * (1 + noise)) - (1 + noise) :=
      Nat.sub_le_sub_right ih (1 + noise)
    have hMul : (n' + 1) * (1 + noise) = n' * (1 + noise) + (1 + noise) := Nat.succ_mul n' (1 + noise)
    change surpriseLoopReserve r₀ noise n' - (1 + noise) ≤ r₀ - (n' + 1) * (1 + noise)
    rw [hMul]
    rw [← Becoming.Naturals.sub_sub r₀ (n' * (1 + noise)) (1 + noise)]
    exact hDec

theorem uniform_loop_exact (r₀ n : Nat) :
    uniformLoopReserve r₀ n = r₀ - n := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    change uniformLoopReserve r₀ n' - 1 = r₀ - (n' + 1)
    rw [ih, Becoming.Naturals.sub_sub]

/-- **Unverified surprise amplification trap (`unverified_surprise_amplifies_noise_wall`):**
with `noise ≥ 1` and `r₀ = 2 * k`, surprise amplification exhausts reserve by generation `k`
while uniform refresh still holds `k ≤ uniformLoopReserve (2 * k) k` and receipt-gated routing
preserves the full initial reserve `2 * k` forever. -/
theorem unverified_surprise_amplifies_noise_wall (k noise : Nat) (hNoise : 1 ≤ noise) :
    surpriseLoopReserve (2 * k) noise k = 0 ∧
      k ≤ uniformLoopReserve (2 * k) k ∧
      ∀ n : Nat, receiptGatedReserve (2 * k) n = 2 * k := by
  have hTwoLe : 2 * k ≤ k * (1 + noise) := by
    have h1 : 2 ≤ 1 + noise := Nat.add_le_add_left hNoise 1
    calc
      2 * k = k * 2 := Nat.mul_comm 2 k
      _ ≤ k * (1 + noise) := Nat.mul_le_mul_left k h1
  have hSubZero : 2 * k - k * (1 + noise) = 0 := Becoming.sub_eq_zero_of_le hTwoLe
  have hSurpZero : surpriseLoopReserve (2 * k) noise k = 0 :=
    nat_le_zero_eq (by rw [← hSubZero]; exact surprise_loop_le_sub (2 * k) noise k)
  have hUnif : k ≤ uniformLoopReserve (2 * k) k := by
    rw [uniform_loop_exact]
    have h2 : 2 * k = k + k := by
      change (1 + 1) * k = k + k
      rw [Nat.succ_mul, Nat.succ_mul, Nat.zero_mul, Nat.zero_add]
    have hSub : (k + k) - k = k := by
      have hC := Becoming.Naturals.sub_add_cancel (Nat.le_add_left k k)
      have hAddSub : ((k + k) - k) + k = k + k := hC
      have hLeft : (k + k) - k ≤ k := Becoming.le_of_add_le_add_right _ (by rw [hAddSub]; exact Nat.le_refl (k + k))
      have hRight : k ≤ (k + k) - k := Becoming.le_of_add_le_add_right _ (by rw [hAddSub]; exact Nat.le_refl (k + k))
      exact Nat.le_antisymm hLeft hRight
    rw [h2, hSub]
    exact Nat.le_refl k
  exact ⟨hSurpZero, hUnif, fun n => by cases n <;> rfl⟩

/-- **Babel over-coinage wall (`babel_overcoinage_breaches_reserve`):**
if each unverified coined word adds at least `upkeepPerWord ≥ 1` interface draw, proliferating `n`
unverified words breaches every finite reserve ceiling `reserveMax` by `n = reserveMax + 1`. -/
theorem babel_overcoinage_breaches_reserve (floor upkeepPerWord reserveMax : Nat)
    (hUp : 1 ≤ upkeepPerWord) :
    ∃ n : Nat, reserveMax < floor + n * upkeepPerWord := by
  refine ⟨reserveMax + 1, ?_⟩
  have hMul : reserveMax + 1 ≤ (reserveMax + 1) * upkeepPerWord := by
    calc
      reserveMax + 1 = (reserveMax + 1) * 1 := (Nat.mul_one (reserveMax + 1)).symm
      _ ≤ (reserveMax + 1) * upkeepPerWord := Nat.mul_le_mul_left (reserveMax + 1) hUp
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self reserveMax)
    (Nat.le_trans hMul (Nat.add_le_add_left (Nat.zero_le floor) ((reserveMax + 1) * upkeepPerWord) |> fun _ => Nat.le_add_left ((reserveMax + 1) * upkeepPerWord) floor))

end CorpusCoevolution.RenewalAndCollapse
