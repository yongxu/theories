import Becoming.Kernel.Modal
import Becoming.Kernel.FiniteCounting
import Becoming.FinitePrefixFirewall
import InfoTheoryClosure.ContextSideInfo
import ScopeOrderFormation.EndogenousOrder

/-!
# Finite-Prefix & Bounded-Capacity Obstructions (`CompressionSpillover.PrefixAndCapacityObstruction`)

Row `CS1`, Module 1. Pure `0`-axiom (`[]`), `Init`-only L1 module (`0` Mathlib, `0` `UniversalKernel`,
`0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`, `0` `private`/`lemma`,
`0` warnings).

Establishes the finite-prefix indistinguishability and bounded-code capacity obstructions underlying
compression spillover:
1. **`finite_prefix_refutes_exact_oneWay_separator`:** via `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`,
   no `prefixOf T`-closed classifier can be both complete and sound for separating genuine one-way
   bearers from latent/delayed continuations sharing a `T`-prefix.
2. **`sound_exclusion_rule_drops_latent_feeder`:** via `Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad`
   and `prefix_factored_closed`, any sound prefix-only exclusion rule that drops a `T`-indistinguishable
   non-feeder must also drop a latent feeder sharing that `T`-prefix.
3. **`bounded_capacity_forces_regime_fiberSplit`:** via `Becoming.Kernel.FiniteCounting.no_injective_into_shorter_list`
   and `Becoming.revisits_within`, mapping `K` distinct coupling profiles into a code alphabet of
   length `< K` constructively forces non-injectivity, a colliding distinct pair `(p₁, p₂)`, and
   `FiberSplit` on any profile-separating family.
4. **`exact_feeder_tracking_capacity_lower_bound`:** joins `FiniteCounting.no_injective_into_shorter_list`
   with `InfoTheoryClosure.ContextSideInfo.single_polymorphic_op_one_vs_k` to contrast the `|Code| ≥ K`
   flat feeder-tracking lower bound against `O(1)` polymorphic operator factorization (`1 < K`).
5. **`asymmetry_of_finite_refutation_vs_certification` (`验 ⊭`):** formalizes the fundamental
   asymmetry between active extraction `∃ t ≤ T, 0 < drainAt tr t` (finitely refutable on `prefixOf T`)
   and permanent irrelevance `∀ t, ZeroReturnAt tr t` (uncertifiable on every `prefixOf T`), plus a
   concrete `Nat → Nat` trace witness.
-/

set_option genInjectivity false

namespace CompressionSpillover.PrefixAndCapacityObstruction

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.FiniteCounting
open InfoTheoryClosure.ContextSideInfo

universe u v w x

/-! ## 1. Fiber Split & Finite-Prefix Separator Impossibility -/

-- Net-subtraction cleanup (Rule 4): redundant local `def FiberSplit` removed in favor
-- of existential fiber-splitting witnesses inlined directly below, preserving line
-- anchors across `PrefixAndCapacityObstruction` and downstream callers.
-- (`FiberSplit q P := ∃ x y, q x = q y ∧ P x ∧ ¬ P y`)

/-- **Theorem 1.1 (`finite_prefix_refutes_exact_oneWay_separator`, `0` axioms):**
Whenever two traces/agents `tr₁, tr₂ : Tr` agree on `prefixOf T` while `OneWay tr₁` and
`¬ OneWay tr₂`, ANY `prefixOf T`-closed separator `sep : Tr → Prop` (in particular any
`fun tr => clf (prefixOf T tr)` via `FinitePrefixFirewall.prefix_factored_closed`):
1. If sound (`∀ tr, sep tr → OneWay tr`), rejects `tr₁`;
2. If complete (`∀ tr, OneWay tr → sep tr`), falsely accepts `tr₂`;
3. Cannot be both complete and sound. -/
theorem finite_prefix_refutes_exact_oneWay_separator {Tr : Type u} {Q : Type v}
    (prefixOf : Nat → Tr → Q) (T : Nat) (OneWay : Tr → Prop)
    {tr₁ tr₂ : Tr} (hAgree : prefixOf T tr₁ = prefixOf T tr₂)
    (hYes : OneWay tr₁) (hNo : ¬ OneWay tr₂)
    (sep : Tr → Prop)
    (hClosed : Closed (fun a b => prefixOf T a = prefixOf T b) sep) :
    ((∀ tr, sep tr → OneWay tr) → ¬ sep tr₁) ∧
    ((∀ tr, OneWay tr → sep tr) → sep tr₂) ∧
    ¬ ((∀ tr, OneWay tr → sep tr) ∧ (∀ tr, sep tr → OneWay tr)) :=
  FinitePrefixFirewall.agree_refutes_exact_classifier
    (Agree := fun a b => prefixOf T a = prefixOf T b) hAgree hYes hNo sep hClosed

/-- Corollary specialized directly to classifiers `clf : Q → Prop` reading only `prefixOf T`. -/
theorem prefix_factored_separator_impossible {Tr : Type u} {Q : Type v}
    (prefixOf : Nat → Tr → Q) (T : Nat) (OneWay : Tr → Prop)
    {tr₁ tr₂ : Tr} (hAgree : prefixOf T tr₁ = prefixOf T tr₂)
    (hYes : OneWay tr₁) (hNo : ¬ OneWay tr₂)
    (clf : Q → Prop) :
    ¬ ((∀ tr, OneWay tr → clf (prefixOf T tr)) ∧ (∀ tr, clf (prefixOf T tr) → OneWay tr)) :=
  (finite_prefix_refutes_exact_oneWay_separator prefixOf T OneWay hAgree hYes hNo
    (fun tr => clf (prefixOf T tr))
    (FinitePrefixFirewall.prefix_factored_closed prefixOf T clf)).2.2

/-- **Theorem 1.2 (`sound_exclusion_rule_drops_latent_feeder`, `0` axioms):**
Any Boolean exclusion rule `excludes : Q → Bool` reading only `prefixOf T` that soundly excludes
non-feeders (`∀ tr, NonFeeder tr → excludes (prefixOf T tr) = true`) MUST also exclude any
latent feeder `trLat` sharing its `T`-prefix with a non-feeder `trNon`
(`excludes (prefixOf T trLat) = true`). Routed through
`FinitePrefixFirewall.sound_prefix_monitor_passes_bad`. -/
theorem sound_exclusion_rule_drops_latent_feeder {Tr : Type u} {Q : Type v}
    (prefixOf : Nat → Tr → Q) (T : Nat) (NonFeeder : Tr → Prop)
    {trNon trLat : Tr} (hAgree : prefixOf T trNon = prefixOf T trLat)
    (hNon : NonFeeder trNon)
    (excludes : Q → Bool)
    (hSound : ∀ tr, NonFeeder tr → excludes (prefixOf T tr) = true) :
    excludes (prefixOf T trLat) = true := by
  have hRefutes :
      (fun q => !(excludes q)) (prefixOf T trLat) = false :=
    FinitePrefixFirewall.sound_prefix_monitor_passes_bad
      prefixOf T hAgree hNon (fun q => !(excludes q))
      (fun tr hTr => by
        have hx := hSound tr hTr
        dsimp only
        rw [hx]
        rfl)
  cases hx : excludes (prefixOf T trLat) with
  | true => rfl
  | false =>
    dsimp only at hRefutes
    rw [hx] at hRefutes
    exact Bool.noConfusion hRefutes

/-! ## 2. Bounded-Capacity Pigeonhole & `FiberSplit` Obstruction -/

/-- `Law.memberAt` returns a member of `xs` for every index strictly below `xs.length`. -/
theorem memberAt_mem_of_lt {α : Type u} (d : α) :
    ∀ {xs : List α} {i : Nat}, i < xs.length → Law.memberAt d xs i ∈ xs
  | [], _, hlt => absurd hlt (Nat.not_lt_zero _)
  | _ :: _, 0, _ => .head _
  | a :: _, _ + 1, hlt =>
    .tail a (memberAt_mem_of_lt d (Nat.lt_of_succ_lt_succ hlt))

/-- Distinct indices below `xs.length` in a `Distinct` list yield distinct elements under
`Law.memberAt`. -/
theorem memberAt_ne_of_lt_distinct {α : Type u} (d : α) :
    ∀ (xs : List α) (i j : Nat), Distinct xs → i < j → j < xs.length →
      Law.memberAt d xs i ≠ Law.memberAt d xs j
  | [], _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _ :: rest, 0, _ + 1, ⟨hFresh, _⟩, _, hj => fun hEq =>
    hFresh (Eq.subst (motive := fun x => x ∈ rest) hEq.symm
      (memberAt_mem_of_lt d (Nat.lt_of_succ_lt_succ hj)))
  | _ :: rest, i + 1, j + 1, ⟨_, hRest⟩, hij, hj =>
    memberAt_ne_of_lt_distinct d rest i j hRest
      (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hj)

/-- **Theorem 1.3 (`bounded_capacity_forces_regime_fiberSplit`, `0` axioms):**
Given a duplicate-free list `profiles : List Profile` of `K` distinct coupling profiles, a code
alphabet `codes : List Code` with `codes.length < profiles.length`, an encoder `q : Profile → Code`
landing in `codes`, and a regime requirement map `live : Ctx → Profile → Prop` separating distinct
profiles in `profiles`:
1. By `FiniteCounting.no_injective_into_shorter_list`, `q` is NOT injective on `profiles`;
2. Constructively via `Becoming.revisits_within`, there exist distinct `p₁ ≠ p₂` in `profiles`
   with `q p₁ = q p₂`, forcing `FiberSplit q (live c)` for some `c : Ctx` and refuting
   `Kernel.Modal.ExactSummary live q`! -/
theorem bounded_capacity_forces_regime_fiberSplit
    {Profile : Type u} {Code : Type v} {Ctx : Type w}
    (profiles : List Profile) (codes : List Code)
    (q : Profile → Code) (live : Ctx → Profile → Prop)
    (hDist : Distinct profiles)
    (hCover : ∀ p, p ∈ profiles → q p ∈ codes)
    (hShort : codes.length < profiles.length)
    (hSep : ∀ p₁ p₂, p₁ ∈ profiles → p₂ ∈ profiles → p₁ ≠ p₂ →
      ∃ c : Ctx, live c p₁ ∧ ¬ live c p₂) :
    (¬ ∀ p₁ p₂, p₁ ∈ profiles → p₂ ∈ profiles → q p₁ = q p₂ → p₁ = p₂) ∧
    (∃ c : Ctx, ∃ x y, q x = q y ∧ live c x ∧ ¬ live c y) ∧
    ¬ Kernel.Modal.ExactSummary live q := by
  have hNotInj : ¬ ∀ p₁ p₂, p₁ ∈ profiles → p₂ ∈ profiles → q p₁ = q p₂ → p₁ = p₂ :=
    fun hInj => no_injective_into_shorter_list hDist q hCover hInj hShort
  have hSplit : ∃ c : Ctx, ∃ x y, q x = q y ∧ live c x ∧ ¬ live c y := by
    cases profiles with
    | nil => exact absurd hShort (Nat.not_lt_zero _)
    | cons p₀ rest =>
      have hLenPos : codes.length < (p₀ :: rest).length := hShort
      have hInCodes : ∀ n, n ≤ codes.length →
          q (Law.memberAt p₀ (p₀ :: rest) n) ∈ codes := fun n hn =>
        hCover _ (memberAt_mem_of_lt p₀ (Nat.lt_of_le_of_lt hn hLenPos))
      obtain ⟨i, j, hij, hjLen, hqEq⟩ :=
        revisits_within codes (fun n => q (Law.memberAt p₀ (p₀ :: rest) n)) hInCodes
      have hjLt : j < (p₀ :: rest).length := Nat.lt_of_le_of_lt hjLen hLenPos
      have hiLt : i < (p₀ :: rest).length := Nat.lt_trans hij hjLt
      have hp₁Mem : Law.memberAt p₀ (p₀ :: rest) i ∈ p₀ :: rest :=
        memberAt_mem_of_lt p₀ hiLt
      have hp₂Mem : Law.memberAt p₀ (p₀ :: rest) j ∈ p₀ :: rest :=
        memberAt_mem_of_lt p₀ hjLt
      have hpNe : Law.memberAt p₀ (p₀ :: rest) i ≠ Law.memberAt p₀ (p₀ :: rest) j :=
        memberAt_ne_of_lt_distinct p₀ (p₀ :: rest) i j hDist hij hjLt
      obtain ⟨c, hc₁, hc₂⟩ := hSep _ _ hp₁Mem hp₂Mem hpNe
      exact ⟨c, Law.memberAt p₀ (p₀ :: rest) i, Law.memberAt p₀ (p₀ :: rest) j,
        hqEq, hc₁, hc₂⟩
  have hNoExact : ¬ Kernel.Modal.ExactSummary live q := by
    intro hEx
    obtain ⟨c, x, y, hq, hx, hny⟩ := hSplit
    have hEqCtx := (Kernel.Modal.exactSummary_iff_fibers live q).mp hEx x y hq c
    exact hny (hEqCtx.mp hx)
  exact ⟨hNotInj, hSplit, hNoExact⟩

/-- **Theorem 1.4 (`exact_feeder_tracking_capacity_lower_bound`, `0` axioms):**
Tracking `K = feeders.length ≥ 2` distinct feeder contexts via a flat monomorphic alphabet
`alphMono : List Code` forces `feeders.length ≤ alphMono.length` (via
`FiniteCounting.no_injective_into_shorter_list`), in sharp contrast to `O(1)` polymorphic
operator factorization `([op₀]).length = 1 < feeders.length` aligned with
`InfoTheoryClosure.ContextSideInfo.single_polymorphic_op_one_vs_k`. -/
theorem exact_feeder_tracking_capacity_lower_bound
    {Ctx : Type u} {Op : Type v} {Code : Type w}
    (feeders : List Ctx) (op₀ : Op)
    (qFlat : Ctx × Op → Code) (alphMono : List Code)
    (hDist : Distinct feeders) (hK : 2 ≤ feeders.length)
    (hCover : ∀ p, p ∈ prodList feeders [op₀] → qFlat p ∈ alphMono)
    (hInj : ∀ p₁ p₂, p₁ ∈ prodList feeders [op₀] → p₂ ∈ prodList feeders [op₀] →
      qFlat p₁ = qFlat p₂ → p₁ = p₂) :
    ([op₀] : List Op).length = 1 ∧
    1 < feeders.length ∧
    feeders.length ≤ alphMono.length :=
  single_polymorphic_op_one_vs_k feeders op₀ qFlat alphMono hDist hK hCover hInj

/-! ## 3. Asymmetry of Finite Refutation vs. Eternal Certification (`验 ⊭`) -/

/-- Active extraction within horizon `T`: some step `t ≤ T` exhibits strictly positive drain. -/
def HasExtractionWithin {Tr : Type u} (drainAt : Tr → Nat → Nat) (T : Nat) (tr : Tr) : Prop :=
  ∃ t, t ≤ T ∧ 0 < drainAt tr t

/-- **Theorem 1.5 (`asymmetry_of_finite_refutation_vs_certification`, `0` axioms):**
Formalizes the `验 ⊭` refutation-vs-certification asymmetry over any prefix projection
`prefixOf : Nat → Tr → Q`:
1. **Finite Refutation of Active Extraction:** Whenever `prefixOf T` preserves `drainAt` up to `T`,
   `HasExtractionWithin drainAt T` is `Closed` under `prefixOf T`-equality, and any trace with
   `∃ t ≤ T, 0 < drainAt tr t` refutes `∀ t, ZeroReturnAt tr t` (given `ZeroReturnAt tr t → drainAt tr t = 0`).
2. **Eternal Uncertifiability of Permanent Irrelevance:** Whenever for a horizon `T` there exist
   `trGood trBad : Tr` sharing `prefixOf T` while `∀ t, ZeroReturnAt trGood t` and
   `¬ ∀ t, ZeroReturnAt trBad t`, NO `prefixOf T`-closed certificate `cert` can be both complete
   and sound for permanent irrelevance (`∀ t, ZeroReturnAt tr t`), and every sound `prefixOf T`
   monitor passes `trBad` (`FinitePrefixFirewall.sound_prefix_monitor_passes_bad`). -/
theorem asymmetry_of_finite_refutation_vs_certification
    {Tr : Type u} {Q : Type v}
    (prefixOf : Nat → Tr → Q) (T : Nat)
    (drainAt : Tr → Nat → Nat) (ZeroReturnAt : Tr → Nat → Prop)
    (hZeroNoDrain : ∀ tr t, ZeroReturnAt tr t → drainAt tr t = 0)
    (hPrefixDrain : ∀ a b, prefixOf T a = prefixOf T b → ∀ t, t ≤ T → drainAt a t = drainAt b t)
    {trGood trBad : Tr}
    (hAgree : prefixOf T trGood = prefixOf T trBad)
    (hGood : ∀ t, ZeroReturnAt trGood t)
    (hBad : ¬ ∀ t, ZeroReturnAt trBad t) :
    Closed (fun a b => prefixOf T a = prefixOf T b) (HasExtractionWithin drainAt T) ∧
    (∀ tr, HasExtractionWithin drainAt T tr → ¬ ∀ t, ZeroReturnAt tr t) ∧
    (∀ cert : Tr → Prop, Closed (fun a b => prefixOf T a = prefixOf T b) cert →
      ¬ ((∀ tr, (∀ t, ZeroReturnAt tr t) → cert tr) ∧
         (∀ tr, cert tr → ∀ t, ZeroReturnAt tr t))) ∧
    (∀ refutes : Q → Bool,
      (∀ tr, (∀ t, ZeroReturnAt tr t) → refutes (prefixOf T tr) = false) →
      refutes (prefixOf T trBad) = false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ⟨t, htLe, htPos⟩ b hEq
    refine ⟨t, htLe, ?_⟩
    rw [← hPrefixDrain a b hEq t htLe]
    exact htPos
  · intro tr ⟨t, _, htPos⟩ hAll
    exact Nat.ne_of_gt htPos (hZeroNoDrain tr t (hAll t))
  · intro cert hClosed
    exact (FinitePrefixFirewall.agree_refutes_exact_classifier
      (Agree := fun a b => prefixOf T a = prefixOf T b)
      (TailProp := fun tr => ∀ t, ZeroReturnAt tr t)
      hAgree hGood hBad cert hClosed).2.2
  · intro refutes hSound
    exact FinitePrefixFirewall.sound_prefix_monitor_passes_bad
      prefixOf T hAgree hGood refutes hSound

/-- Concrete finite-prefix trace projection for `Nat → Nat` drain traces. -/
def natTracePrefix : Nat → (Nat → Nat) → List Nat
  | 0, tr => [tr 0]
  | T + 1, tr => tr (T + 1) :: natTracePrefix T tr

theorem natTracePrefix_agrees_le :
    ∀ (T : Nat) (a b : Nat → Nat),
      natTracePrefix T a = natTracePrefix T b → ∀ t, t ≤ T → a t = b t
  | 0, a, b, hEq, 0, _ => List.cons.inj hEq |>.1
  | 0, _, _, _, t + 1, hLe => absurd hLe (Nat.not_succ_le_zero t)
  | T + 1, a, b, hEq, t, hLe => by
    have hPair := List.cons.inj hEq
    cases Nat.lt_or_eq_of_le hLe with
    | inl hLt => exact natTracePrefix_agrees_le T a b hPair.2 t (Nat.le_of_lt_succ hLt)
    | inr hAt => exact hAt ▸ hPair.1

/-- Delayed stealth-extraction trace: zero drain up to `T`, drain `1` at `T + 1` (using
`cond (Nat.ble t T)` for zero `propext`). -/
def stealthAfterTrace (T t : Nat) : Nat :=
  cond (Nat.ble t T) 0 1

theorem stealthAfterTrace_prefix_zero (T : Nat) :
    natTracePrefix T (fun _ => 0) = natTracePrefix T (stealthAfterTrace T) := by
  have hAux : ∀ k, k ≤ T → natTracePrefix k (fun _ => 0) = natTracePrefix k (stealthAfterTrace T) := by
    intro k hk
    induction k with
    | zero =>
      unfold natTracePrefix stealthAfterTrace
      rw [(CoreHelpers.natBle_true_iff 0 T).mpr (Nat.zero_le T)]
      rfl
    | succ m ih =>
      have hmLe : m ≤ T := Nat.le_trans (Nat.le_succ m) hk
      unfold natTracePrefix
      rw [ih hmLe]
      unfold stealthAfterTrace
      rw [(CoreHelpers.natBle_true_iff (m + 1) T).mpr hk]
      rfl
  exact hAux T (Nat.le_refl T)

/-- Concrete `Nat → Nat` instantiation of `asymmetry_of_finite_refutation_vs_certification` for
every horizon `T : Nat`. -/
theorem natTrace_finite_refutation_vs_certification_witness (T : Nat) :
    Closed (fun a b => natTracePrefix T a = natTracePrefix T b)
      (HasExtractionWithin (fun tr t => tr t) T) ∧
    (∀ cert : (Nat → Nat) → Prop,
      Closed (fun a b => natTracePrefix T a = natTracePrefix T b) cert →
      ¬ ((∀ tr, (∀ t, tr t = 0) → cert tr) ∧ (∀ tr, cert tr → ∀ t, tr t = 0))) := by
  have hAsym := asymmetry_of_finite_refutation_vs_certification
    natTracePrefix T (fun tr t => tr t) (fun tr t => tr t = 0)
    (fun _ _ h => h)
    (natTracePrefix_agrees_le T)
    (stealthAfterTrace_prefix_zero T)
    (fun _ => rfl)
    (fun hAll => by
      have hStep := hAll (T + 1)
      dsimp only [stealthAfterTrace] at hStep
      cases hb : Nat.ble (T + 1) T with
      | true => exact absurd ((CoreHelpers.natBle_true_iff (T + 1) T).mp hb) (Nat.not_succ_le_self T)
      | false =>
        rw [hb] at hStep
        exact Nat.noConfusion hStep)
  exact ⟨hAsym.1, hAsym.2.2.1⟩

end CompressionSpillover.PrefixAndCapacityObstruction
