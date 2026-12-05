import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.Enriched
import Becoming.GrammarLaws

/-!
# ScaleRenormalization — L1 Zero-Axiom Core (`ScaleRenormalization.RenormalizationCore`)

Pure `0`-axiom (`[]`), `Init`-only unified renormalization and cross-scale morphism nucleus
depending solely on `Becoming.Kernel.{Modal, DissipativeOpen, Enriched}` and `Becoming.GrammarLaws`
(zero `Mathlib`, zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `sorry`).

Formalizes one unified **Coupled Space–Time Renormalization System** (`Unfolding`, `RGMorphism`)
and proves the exact L1 boundary between **cross-scale self-similarity** and **cross-scale breaking**:
1. **Temporal Blocking (`stepPow`) & Functorial Renormalization (`RGMorphism`, `rg_id`, `rg_comp`, `rg_iter`):**
   Pairs temporal stride `stride > 0` (`stepPow`) with spatial coarse-graining `proj : S₁ → S₂`
   obeying `forward_sound`. Composes multiplicatively in time (`k₁ * k₂`) and sequentially in space.
2. **Exact Cross-Scale Self-Similarity (`ExactLifting`):**
   Transfers `Modal.Closed`, eternal `Modal.Gfp` viability (`rg_exact_preserves_gfp_viability`),
   and `AG EF` open future (`rg_exact_preserves_open_future`) identically across scales.
3. **Algebraic Self-Similarity of Dissipation (`rg_dissipative_temporal_blocking`, `rg_dissipative_spatial_pooling`):**
   Both `k`-step temporal blocking (`trace_paired_le`) and spatial network pooling (`Network.pooled`)
   map `DiscreteDissipative` open systems to `DiscreteDissipative` open systems at the macro scale.
4. **Exact Breaking Boundary (`rg_macro_pullback_exact_iff_fiber_closed`, `rg_fiber_split_refutes_macro_cert`):**
   A macro certificate `C : S₂ → Prop` exactly recovers micro `Gfp` viability iff `Gfp` is closed
   under `FiberRel R.proj`; any `FiberSplit` refutes every sound-and-complete macro monitor,
   witnessed constructively by `rg_non_lifting_breaks_viability_witness`.
-/

namespace ScaleRenormalization.RenormalizationCore

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.Kernel.Enriched
open Generative

universe u v w z

/-! ## 1. Relational Unfolding and Temporal Blocking (`stepPow`) -/

/-- A bare relational unfolding on state carrier `S` (`«际» S`). -/
structure Unfolding (S : Type u) where
  step : S → S → Prop

/-- `k`-step temporal blocking of relation `step`. -/
def stepPow {S : Type u} (step : S → S → Prop) : Nat → S → S → Prop
  | 0, x, y => x = y
  | k + 1, x, z => ∃ y, step x y ∧ stepPow step k y z

/-- Reflexive-transitive reachability (`«所闭»`). -/
def reach {S : Type u} (U : Unfolding S) : S → S → Prop :=
  «所闭» U.step

/-- Strict positive-step reachability (`«及»`). -/
def strictReach {S : Type u} (U : Unfolding S) : S → S → Prop :=
  «及» U.step

/-- Past reachability (converse reflexive-transitive closure). -/
def pastReach {S : Type u} (U : Unfolding S) : S → S → Prop :=
  «所闭» («逆» U.step)

theorem stepPow_one_iff {S : Type u} (step : S → S → Prop) (x y : S) :
    stepPow step 1 x y ↔ step x y :=
  ⟨fun ⟨_, hxy, hyz⟩ => Eq.subst (motive := fun t => step x t) hyz hxy,
   fun hxy => ⟨y, hxy, rfl⟩⟩

theorem stepPow_add {S : Type u} (step : S → S → Prop) :
    ∀ (m n : Nat) {x y z : S},
      stepPow step m x y → stepPow step n y z → stepPow step (m + n) x z
  | 0, n, x, _, z, hxy, hyz => by
    subst hxy
    simpa [Nat.zero_add] using hyz
  | m + 1, n, x, y, z, ⟨mid, hxmid, hmidy⟩, hyz => by
    rw [Nat.succ_add]
    exact ⟨mid, hxmid, stepPow_add step m n hmidy hyz⟩

theorem stepPow_mul {S : Type u} (step : S → S → Prop) (k : Nat) :
    ∀ (m : Nat) {x z : S},
      stepPow (stepPow step k) m x z → stepPow step (m * k) x z
  | 0, x, z, h => by
    have heq : x = z := h
    subst heq
    rw [Nat.zero_mul]
    exact rfl
  | m + 1, x, z, ⟨mid, hxmid, hmidz⟩ => by
    rw [Nat.succ_mul, Nat.add_comm]
    exact stepPow_add step k (m * k) hxmid (stepPow_mul step k m hmidz)

theorem stepPow_implies_reach {S : Type u} (U : Unfolding S) :
    ∀ (k : Nat) {x y : S}, stepPow U.step k x y → reach U x y
  | 0, x, _, h => h ▸ «所闭之自反» U.step x
  | k + 1, _, _, ⟨_, h1, h2⟩ =>
    «所闭之传递» («缘在所闭» h1) (stepPow_implies_reach U k h2)

theorem reach_implies_exists_stepPow {S : Type u} (U : Unfolding S) {x y : S}
    (h : reach U x y) : ∃ k : Nat, stepPow U.step k x y :=
  h (fun z => ∃ k : Nat, stepPow U.step k x z)
    (fun _ b ⟨k, hk⟩ hbc => ⟨k + 1, stepPow_add U.step k 1 hk ((stepPow_one_iff U.step _ b).mpr hbc)⟩)
    ⟨0, rfl⟩

theorem closed_implies_stepPow_closed {S : Type u} (step : S → S → Prop) {P : S → Prop}
    (hClosed : Closed step P) : ∀ (k : Nat), Closed (stepPow step k) P
  | 0, _, hx, _, heq => heq ▸ hx
  | k + 1, _, hx, _, ⟨mid, h1, h2⟩ =>
    closed_implies_stepPow_closed step hClosed k mid (hClosed _ hx mid h1) _ h2

theorem reach_closed_of_step_closed {S : Type u} (U : Unfolding S) {P : S → Prop}
    (hClosed : Closed U.step P) : Closed (reach U) P :=
  fun _ hx _ hReach => hReach P (fun a b ha hab => hClosed a ha b hab) hx

/-! ## 2. Space–Time Renormalization Morphisms (`RGMorphism`) -/

/-- A space–time renormalization coarse-graining from micro-unfolding `U₁` to macro-unfolding `U₂`:
blocks `stride > 0` micro-steps into one macro-step along `proj : S₁ → S₂`. -/
structure RGMorphism {S₁ : Type u} {S₂ : Type v}
    (U₁ : Unfolding S₁) (U₂ : Unfolding S₂) where
  stride : Nat
  stride_pos : 0 < stride
  proj : S₁ → S₂
  forward_sound : ∀ s t, stepPow U₁.step stride s t → U₂.step (proj s) (proj t)

/-- Identity renormalization morphism (`stride = 1`, `proj = id`). -/
def rg_id {S : Type u} (U : Unfolding S) : RGMorphism U U where
  stride := 1
  stride_pos := Nat.zero_lt_succ 0
  proj := fun x => x
  forward_sound := fun s t h => (stepPow_one_iff U.step s t).mp h

/-- Multiplicativity of positive strides. -/
theorem mul_pos_of_pos : ∀ {a b : Nat}, 0 < a → 0 < b → 0 < a * b
  | 0, _, ha, _ => absurd ha (Nat.lt_irrefl 0)
  | _ + 1, 0, _, hb => absurd hb (Nat.lt_irrefl 0)
  | _ + 1, b + 1, _, _ => by
    rw [Nat.succ_mul]
    exact Nat.add_pos_right _ (Nat.zero_lt_succ b)

/-- Sequential composition of renormalization morphisms (`stride = k₁ * k₂`, `proj = R₂.proj ∘ R₁.proj`). -/
def rg_comp {S₁ : Type u} {S₂ : Type v} {S₃ : Type w}
    {U₁ : Unfolding S₁} {U₂ : Unfolding S₂} {U₃ : Unfolding S₃}
    (R₂ : RGMorphism U₂ U₃) (R₁ : RGMorphism U₁ U₂) : RGMorphism U₁ U₃ where
  stride := R₂.stride * R₁.stride
  stride_pos := mul_pos_of_pos R₂.stride_pos R₁.stride_pos
  proj := fun s => R₂.proj (R₁.proj s)
  forward_sound := by
    intro s t hPow
    have hLift : ∀ (m : Nat) {x z : S₁},
        stepPow (stepPow U₁.step R₁.stride) m x z →
        stepPow U₂.step m (R₁.proj x) (R₁.proj z) := by
      intro m
      induction m with
      | zero =>
        intro x z h
        exact congrArg R₁.proj h
      | succ m ih =>
        intro x z ⟨mid, h1, h2⟩
        exact ⟨R₁.proj mid, R₁.forward_sound x mid h1, ih h2⟩
    have hSplit : ∀ (m k : Nat) {x z : S₁},
        stepPow U₁.step (m * k) x z → stepPow (stepPow U₁.step k) m x z := by
      intro m
      induction m with
      | zero =>
        intro k x z h
        simpa [Nat.zero_mul] using h
      | succ m ih =>
        intro k x z h
        rw [Nat.succ_mul, Nat.add_comm] at h
        have hSplitAdd : ∀ (a b : Nat) {p r : S₁},
            stepPow U₁.step (a + b) p r →
            ∃ q, stepPow U₁.step a p q ∧ stepPow U₁.step b q r := by
          intro a
          induction a with
          | zero =>
            intro b p r hp
            exact ⟨p, rfl, by simpa [Nat.zero_add] using hp⟩
          | succ a iha =>
            intro b p r hp
            rw [Nat.succ_add] at hp
            obtain ⟨mid, h1, h2⟩ := hp
            obtain ⟨q, hq1, hq2⟩ := iha b h2
            exact ⟨q, ⟨mid, h1, hq1⟩, hq2⟩
        obtain ⟨mid, h1, h2⟩ := hSplitAdd k (m * k) h
        exact ⟨mid, h1, ih k h2⟩
    exact R₂.forward_sound (R₁.proj s) (R₁.proj t) (hLift R₂.stride (hSplit R₂.stride R₁.stride hPow))

/-- `n`-fold iteration of an endomorphic renormalization step `R : RGMorphism U U`. -/
def rg_iter {S : Type u} {U : Unfolding S} (R : RGMorphism U U) : Nat → RGMorphism U U
  | 0 => rg_id U
  | n + 1 => rg_comp R (rg_iter R n)

/-- Fiber equivalence induced by a spatial coarse-graining projection `proj`. -/
def FiberRel {S₁ : Type u} {S₂ : Type v} (proj : S₁ → S₂) (x y : S₁) : Prop :=
  proj x = proj y

/-- A predicate `P` splits a fiber of `proj` when two states with identical projection differ on `P`. -/
def FiberSplit {S₁ : Type u} {S₂ : Type v} (proj : S₁ → S₂) (P : S₁ → Prop) : Prop :=
  ∃ x y, proj x = proj y ∧ P x ∧ ¬ P y

/-- Exact path lifting (bisimulation-style upward/downward match) across an RG morphism. -/
def ExactLifting {S₁ : Type u} {S₂ : Type v} {U₁ : Unfolding S₁} {U₂ : Unfolding S₂}
    (R : RGMorphism U₁ U₂) : Prop :=
  ∀ s q', U₂.step (R.proj s) q' → ∃ t, stepPow U₁.step R.stride s t ∧ R.proj t = q'

theorem rg_comp_exactLifting {S₁ : Type u} {S₂ : Type v} {S₃ : Type w}
    {U₁ : Unfolding S₁} {U₂ : Unfolding S₂} {U₃ : Unfolding S₃}
    {R₂ : RGMorphism U₂ U₃} {R₁ : RGMorphism U₁ U₂}
    (h₂ : ExactLifting R₂) (h₁ : ExactLifting R₁) :
    ExactLifting (rg_comp R₂ R₁) := by
  intro s r' hStep
  dsimp only [rg_comp] at hStep ⊢
  obtain ⟨q', hqPow, hqProj⟩ := h₂ (R₁.proj s) r' hStep
  have hLiftBack : ∀ (m : Nat) (x : S₁) (q : S₂),
      stepPow U₂.step m (R₁.proj x) q →
      ∃ t, stepPow U₁.step (m * R₁.stride) x t ∧ R₁.proj t = q := by
    intro m
    induction m with
    | zero =>
      intro x q hq
      have h0 : stepPow U₁.step (0 * R₁.stride) x x := by
        rw [Nat.zero_mul]
        exact rfl
      exact ⟨x, h0, hq⟩
    | succ m ih =>
      intro x q ⟨qMid, hq1, hq2⟩
      obtain ⟨mid, hPowMid, hProjMid⟩ := h₁ x qMid hq1
      have hq2' : stepPow U₂.step m (R₁.proj mid) q := hProjMid ▸ hq2
      obtain ⟨t, hPowTail, hProjTail⟩ := ih mid q hq2'
      refine ⟨t, ?_, hProjTail⟩
      rw [Nat.succ_mul, Nat.add_comm]
      exact stepPow_add U₁.step R₁.stride (m * R₁.stride) hPowMid hPowTail
  obtain ⟨t, htPow, htProj⟩ := hLiftBack R₂.stride s q' hqPow
  exact ⟨t, htPow, congrArg R₂.proj htProj |>.trans hqProj⟩

/-! ## 3. Cross-Scale Self-Similarity Theorems (`ExactLifting`) -/

/-- Pullback of any macro-closed predicate is closed under the `stride`-blocked micro-unfolding. -/
theorem rg_closed_pullback {S₁ : Type u} {S₂ : Type v}
    {U₁ : Unfolding S₁} {U₂ : Unfolding S₂} (R : RGMorphism U₁ U₂)
    {C : S₂ → Prop} (hC : Closed U₂.step C) :
    Closed (stepPow U₁.step R.stride) (fun s => C (R.proj s)) :=
  fun s hs t hPow => hC (R.proj s) hs (R.proj t) (R.forward_sound s t hPow)

/-- Under `ExactLifting`, closure of `fun s => C (R.proj s)` on the micro-block forces closure
of `C` on all `R.proj`-reachable macro states (`C` restricted to `Set.range R.proj`). -/
theorem rg_exact_preserves_closed_pushforward {S₁ : Type u} {S₂ : Type v}
    {U₁ : Unfolding S₁} {U₂ : Unfolding S₂} (R : RGMorphism U₁ U₂)
    (hExact : ExactLifting R) {C : S₂ → Prop}
    (hMicro : Closed (stepPow U₁.step R.stride) (fun s => C (R.proj s))) :
    ∀ s q', C (R.proj s) → U₂.step (R.proj s) q' → C q' := by
  intro s q' hs hStep
  obtain ⟨t, hPow, htProj⟩ := hExact s q' hStep
  exact htProj ▸ hMicro s hs t hPow

/-- Under `ExactLifting` and guard compatibility (`∀ s, g₁ s ↔ g₂ (R.proj s)`),
eternal `Modal.Gfp` viability is **strictly self-similar** across scales. -/
theorem rg_exact_preserves_gfp_viability {S₁ : Type u} {S₂ : Type v}
    {U₁ : Unfolding S₁} {U₂ : Unfolding S₂} (R : RGMorphism U₁ U₂)
    (hExact : ExactLifting R) {g₁ : S₁ → Prop} {g₂ : S₂ → Prop}
    (hGuard : ∀ s, g₁ s ↔ g₂ (R.proj s)) (s : S₁) :
    Gfp (guardBoxOp (stepPow U₁.step R.stride) g₁) s ↔
    Gfp (guardBoxOp U₂.step g₂) (R.proj s) := by
  constructor
  · rintro ⟨K, hPost, hs⟩
    let K₂ : S₂ → Prop := fun q => ∃ x, R.proj x = q ∧ K x
    refine ⟨K₂, ?_, ⟨s, rfl, hs⟩⟩
    intro q ⟨x, hxProj, hxK⟩
    have hxPost := hPost x hxK
    refine ⟨(hGuard x).mp hxPost.1 |> fun hg => hxProj ▸ hg, ?_⟩
    intro q' hStep
    have hStep' : U₂.step (R.proj x) q' := hxProj ▸ hStep
    obtain ⟨t, hPow, htProj⟩ := hExact x q' hStep'
    exact ⟨t, htProj, hxPost.2 t hPow⟩
  · rintro ⟨K₂, hPost₂, hs₂⟩
    refine ⟨fun x => K₂ (R.proj x), ?_, hs₂⟩
    intro x hx
    have hxPost := hPost₂ (R.proj x) hx
    refine ⟨(hGuard x).mpr hxPost.1, ?_⟩
    intro t hPow
    exact hxPost.2 (R.proj t) (R.forward_sound x t hPow)

/-- Open future (`AG EF live`): from every reachable state, a `live`-state remains reachable. -/
def OpenFuture {S : Type u} (step : S → S → Prop) (live : S → Prop) (s : S) : Prop :=
  ∀ t, «所闭» step s t → ∃ u, «所闭» step t u ∧ live u

/-- Under `ExactLifting`, `OpenFuture` transfers self-similarly across scales whenever
`live₁ s ↔ live₂ (R.proj s)`. -/
theorem rg_exact_preserves_open_future {S₁ : Type u} {S₂ : Type v}
    {U₁ : Unfolding S₁} {U₂ : Unfolding S₂} (R : RGMorphism U₁ U₂)
    (hExact : ExactLifting R) {live₁ : S₁ → Prop} {live₂ : S₂ → Prop}
    (hLive : ∀ s, live₁ s ↔ live₂ (R.proj s)) (s : S₁) :
    OpenFuture (stepPow U₁.step R.stride) live₁ s ↔
    OpenFuture U₂.step live₂ (R.proj s) := by
  have hMacroToMicro : ∀ q' x, «所闭» U₂.step (R.proj x) q' →
      ∃ y, «所闭» (stepPow U₁.step R.stride) x y ∧ R.proj y = q' := by
    intro q' x hReach
    have hLift : ∀ a b, «所闭» U₂.step a b →
        ∀ x', R.proj x' = a → ∃ y, «所闭» (stepPow U₁.step R.stride) x' y ∧ R.proj y = b := by
      intro a b hab
      exact hab (fun z => ∀ x', R.proj x' = a →
          ∃ y, «所闭» (stepPow U₁.step R.stride) x' y ∧ R.proj y = z)
        (fun p q hp hpq x' hx' => by
          obtain ⟨mid, hMidReach, hMidProj⟩ := hp x' hx'
          obtain ⟨nxt, hStepPow, hNxtProj⟩ := hExact mid q (hMidProj ▸ hpq)
          exact ⟨nxt, «所闭之传递» hMidReach («缘在所闭» hStepPow), hNxtProj⟩)
        (fun x' hx' => ⟨x', «所闭之自反» _ x', hx'⟩)
    exact hLift (R.proj x) q' hReach x rfl
  constructor
  · intro hOpen₁ q' hReach₂
    obtain ⟨t, hReach₁, htProj⟩ := hMacroToMicro q' s hReach₂
    obtain ⟨u, hTU, huLive⟩ := hOpen₁ t hReach₁
    refine ⟨R.proj u, ?_, (hLive u).mp huLive⟩
    rw [← htProj]
    exact «保之所闭» R.proj (fun a b hab => «缘在所闭» (R.forward_sound a b hab)) hTU
  · intro hOpen₂ t hReach₁
    have hReach₂ : «所闭» U₂.step (R.proj s) (R.proj t) :=
      «保之所闭» R.proj (fun a b hab => «缘在所闭» (R.forward_sound a b hab)) hReach₁
    obtain ⟨q', hReachQ', hLiveQ'⟩ := hOpen₂ (R.proj t) hReach₂
    obtain ⟨u, hTU, huProj⟩ := hMacroToMicro q' t hReachQ'
    exact ⟨u, hTU, (hLive u).mpr (huProj ▸ hLiveQ')⟩

/-! ## 4. Algebraic Self-Similarity of Dissipation (Temporal Blocking & Spatial Pooling) -/

/-- `k`-step temporal blocking of a `DiscreteDissipative` component with uniform input rate bounds
`s d : U → V` produces a `DiscreteDissipative` component at the block scale (`U_block := List U`),
proving algebraic self-similarity of dissipation in time via `DiscreteDissipative.trace_paired_le`. -/
def rg_dissipative_temporal_blocking {V : Type u} {M : OrderedScale V} (hI : Interchange M)
    {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) (s d : U → V)
    (hs : ∀ x u x', D.step x u x' → M.le (s u) (D.outRate u (D.out x u)))
    (hd : ∀ x u x', D.step x u x' → M.le (D.inRate u (D.out x u)) (d u)) :
    DiscreteDissipative V M X (List U) X where
  step := fun x us x' => Trace ⟨D.step⟩ x us x'
  out := fun x _ => x
  storage := D.storage
  inRate := fun us _ => M.sum us d
  outRate := fun us _ => M.sum us s
  dissipative := fun _ _ _ hTr =>
    D.trace_paired_le hI (P := ⟨D.step⟩) s d (fun _ _ _ h => h) hs hd hTr

/-- Spatial network pooling maps any `Network` over an `Interchange` scale into a single
`DiscreteDissipative` component (`Network.pooled`), yielding spatial self-similarity of dissipation
and neutral-link invariance (`Network.neutral_of_links`). -/
def rg_dissipative_spatial_pooling {V : Type u} {M : OrderedScale V} {ι : Type q}
    {X : Type v} {U : Type w}
    (N : Network V M ι X U) (hI : Interchange M) :
    DiscreteDissipative V M X U X :=
  N.pooled hI

theorem rg_dissipative_spatial_pooling_neutral {V : Type u} {M : OrderedScale V} {ι : Type q}
    {X : Type v} {U : Type w}
    (N : Network V M ι X U) (hI : Interchange M)
    (hCancel : RightCancellative M)
    (σ : ι → ι) (hσ : (N.nodes.map σ).Perm N.nodes)
    {Allowed : X → U → Prop} {guard : X → Prop} (R : V)
    (hLink : ∀ x u, Allowed x u → ∀ j, j ∈ N.nodes → M.le (N.inRate j x u) (N.outRate (σ j) x u))
    (hSound : ∀ x, (rg_dissipative_spatial_pooling N hI).sublevel R x → guard x)
    {x : X} (hx : (rg_dissipative_spatial_pooling N hI).sublevel R x) :
    Gfp (guardBoxOp ((rg_dissipative_spatial_pooling N hI).allowedStepRel Allowed) guard) x :=
  (neutral_pair_gfp_viability (rg_dissipative_spatial_pooling N hI) R hCancel
    (N.neutral_of_links hI σ hσ hLink) hSound hx).1

/-! ## 5. Exact Breaking Boundary: Fiber Irreducibility & Non-Lifting Wall -/

/-- Whenever a micro-property `P` splits a fiber of `R.proj`, no macro-factorizing certificate
(`Closed (FiberRel R.proj) cert`) can be both sound and complete for `P`. -/
theorem rg_fiber_split_refutes_macro_cert {S₁ : Type u} {S₂ : Type v}
    {U₁ : Unfolding S₁} {U₂ : Unfolding S₂} (R : RGMorphism U₁ U₂)
    {P : S₁ → Prop} (hSplit : FiberSplit R.proj P)
    (cert : S₁ → Prop) (hClosed : Closed (FiberRel R.proj) cert) :
    ¬ ((∀ s, P s → cert s) ∧ (∀ s, cert s → P s)) := by
  obtain ⟨x, y, hEq, hx, hy⟩ := hSplit
  exact (agree_refutes_closed_cert (Agree := FiberRel R.proj) hEq hx hy cert hClosed).2.2

/-- **Exact Cross-Scale Viability Boundary (`rg_macro_pullback_exact_iff_fiber_closed`):**
Across ANY renormalization morphism `R : RGMorphism U₁ U₂`, there exists a macro-level certificate
`C : S₂ → Prop` recovering the micro `Gfp` viability kernel (`∀ s, C (R.proj s) ↔ Gfp ... s`)
**if and only if** the micro `Gfp` kernel is `Closed` under `FiberRel R.proj`. -/
theorem rg_macro_pullback_exact_iff_fiber_closed {S₁ : Type u} {S₂ : Type v}
    {U₁ : Unfolding S₁} {U₂ : Unfolding S₂} (R : RGMorphism U₁ U₂)
    (g₁ : S₁ → Prop) :
    (∃ C : S₂ → Prop, ∀ s, C (R.proj s) ↔ Gfp (guardBoxOp (stepPow U₁.step R.stride) g₁) s) ↔
    Closed (FiberRel R.proj) (Gfp (guardBoxOp (stepPow U₁.step R.stride) g₁)) := by
  constructor
  · rintro ⟨C, hC⟩ x hx y hEq
    exact (hC y).mp (hEq ▸ ((hC x).mpr hx))
  · intro hClosed
    refine ⟨fun q => ∃ x, R.proj x = q ∧ Gfp (guardBoxOp (stepPow U₁.step R.stride) g₁) x, ?_⟩
    intro s
    constructor
    · rintro ⟨x, hxProj, hxGfp⟩
      exact hClosed x hxGfp s hxProj
    · intro hsGfp
      exact ⟨s, rfl, hsGfp⟩

/-- Concrete `0`-axiom witness where macro-unfolding is eternally viable (`Gfp`) everywhere while
micro-fiber `(0, true)` fails the guard in 1 step, refuting every macro certificate. -/
def microSplitUnfolding : Unfolding Nat where
  step s t := (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 2)

def macroConstUnfolding : Unfolding Nat where
  step a b := a = 0 ∧ b = 0

def nonLiftingRG : RGMorphism microSplitUnfolding macroConstUnfolding where
  stride := 1
  stride_pos := Nat.zero_lt_succ 0
  proj _ := 0
  forward_sound := fun _ _ _ => ⟨rfl, rfl⟩

def nonLiftingGuard₁ (s : Nat) : Prop := s = 0 ∨ s = 1

def nonLiftingGuard₂ (a : Nat) : Prop := a = 0

theorem rg_non_lifting_breaks_viability_witness :
    Gfp (guardBoxOp macroConstUnfolding.step nonLiftingGuard₂) 0 ∧
    Gfp (guardBoxOp (stepPow microSplitUnfolding.step nonLiftingRG.stride) nonLiftingGuard₁) 0 ∧
    nonLiftingGuard₁ 1 ∧
    ¬ Gfp (guardBoxOp (stepPow microSplitUnfolding.step nonLiftingRG.stride) nonLiftingGuard₁) 1 ∧
    FiberSplit nonLiftingRG.proj
      (Gfp (guardBoxOp (stepPow microSplitUnfolding.step nonLiftingRG.stride) nonLiftingGuard₁)) ∧
    ¬ ∃ C : Nat → Prop, ∀ s, C (nonLiftingRG.proj s) ↔
      Gfp (guardBoxOp (stepPow microSplitUnfolding.step nonLiftingRG.stride) nonLiftingGuard₁) s := by
  have hMacro : Gfp (guardBoxOp macroConstUnfolding.step nonLiftingGuard₂) 0 :=
    ⟨fun a => a = 0,
     fun a ha => Eq.subst (motive := fun x => guardBoxOp macroConstUnfolding.step nonLiftingGuard₂ (fun z => z = 0) x) ha.symm
       ⟨rfl, fun _ hb => hb.2⟩,
     rfl⟩
  have hZero : Gfp (guardBoxOp (stepPow microSplitUnfolding.step nonLiftingRG.stride) nonLiftingGuard₁) 0 :=
    ⟨fun s => s = 0,
     fun s hs => Eq.subst
       (motive := fun x => guardBoxOp (stepPow microSplitUnfolding.step nonLiftingRG.stride) nonLiftingGuard₁ (fun z => z = 0) x)
       hs.symm
       ⟨Or.inl rfl, fun t ht =>
         Or.elim ((stepPow_one_iff microSplitUnfolding.step 0 t).mp ht)
           (fun h => h.2)
           (fun h => False.elim (@Nat.noConfusion False 0 1 h.1))⟩,
     rfl⟩
  have hOneNot : ¬ Gfp (guardBoxOp (stepPow microSplitUnfolding.step nonLiftingRG.stride) nonLiftingGuard₁) 1 :=
    fun hEx => Exists.elim hEx fun K hPair =>
      have h2 : K 2 := (hPair.1 1 hPair.2).2 2
        ((stepPow_one_iff microSplitUnfolding.step 1 2).mpr (Or.inr ⟨rfl, rfl⟩))
      Or.elim (hPair.1 2 h2).1
        (fun h20 => @Nat.noConfusion False 2 0 h20)
        (fun h21 => @Nat.noConfusion False 2 1 h21 (fun h10 => @Nat.noConfusion False 1 0 h10))
  have hSplit : FiberSplit nonLiftingRG.proj
      (Gfp (guardBoxOp (stepPow microSplitUnfolding.step nonLiftingRG.stride) nonLiftingGuard₁)) :=
    ⟨0, 1, rfl, hZero, hOneNot⟩
  have hNoCert : ¬ ∃ C : Nat → Prop, ∀ s, C (nonLiftingRG.proj s) ↔
      Gfp (guardBoxOp (stepPow microSplitUnfolding.step nonLiftingRG.stride) nonLiftingGuard₁) s :=
    fun hEx =>
      have hClosed := (rg_macro_pullback_exact_iff_fiber_closed nonLiftingRG nonLiftingGuard₁).mp hEx
      hOneNot (hClosed 0 hZero 1 rfl)
  exact ⟨hMacro, hZero, Or.inr rfl, hOneNot, hSplit, hNoCert⟩

end ScaleRenormalization.RenormalizationCore


