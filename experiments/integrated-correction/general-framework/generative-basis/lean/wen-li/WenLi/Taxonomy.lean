import WenLi.Laws
import WenLi.Naming
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.Diagonal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence

set_option genInjectivity false

/-!
# WenLi.Taxonomy — Eightfold Emergent Taxonomy & Cycle Feedback (`道 · 律 · 愿 · 法 · 术 · 器 · 验 · 名`) (`0` axioms)

Unifies and ports the complete `WenFibTaxonomy` formalization onto the purified `WenLi` Laws
(`境 · 衡 · 迭 · 格`) and adds `eightfold_cycle_feedback`:
1. **`名`**: `ming_ke_ming_fei_chang_ming` (`Diagonal`), plus `ExactName` / `coarseName_splits_fiber`
   from `WenLi.Naming`.
2. **`道`**: `dao_ke_dao_slice_true` (real grounded truth on finite slices, rejecting relativism)
   paired with `dao_fei_chang_dao_unexhausted` (`道可道，非常道`).
3. **`律` & `愿`**: `lu_pullback_preserved`, `lu_falsified_by_counterexample`, `lu_blocks_yuan` (`独 ⊭`).
4. **`法` & `术`**: `FaPrinciple`, `ShuCraft`, `ke_zhou_qiu_jian_shift_breaks_shu` (`刻舟求剑`),
   `fa_instantiates_new_shu_on_new_window` (`有道无术，术尚可求`).
5. **`器`**: `qi_finite_dissipation_fails_unfed` (`器必有毁`) and `non_vessel_fa_survives_qi_break` (`君子不器`).
6. **`验`**: `yan_refutes_false_claim` and `yan_blocks_eternal_cert` (`验 ⊭`).
7. **Pairwise Non-Collapse**: `separation_lu_vs_yuan`, `separation_fa_vs_shu`, `separation_shu_vs_qi`,
   `separation_yan_vs_lu`.
8. **Eightfold Cycle Feedback (`eightfold_cycle_feedback`)**: jointly proves the four upward/downward
   learning loops (`验 → 律`, `验 → 境`, `验 → 名`, `器必有毁 → 法`).
-/

namespace WenLi

open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.Kernel.Diagonal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence

universe u v w z

/-! ## 1. `名` — Open Naming Boundary (`名可名，非常名`) -/

/-- **名可名，非常名 (`ming_ke_ming_fei_chang_ming`):** No fixed-stratum self-indexed naming
family `ψ : Code → Code → Prop` can realize every predicate over `Code`, and its diagonal gap
`fun c => ¬ ψ c c` is always missed. -/
theorem ming_ke_ming_fei_chang_ming {Code : Type u} (ψ : Code → Code → Prop) :
    (¬ ∀ g : Code → Prop, Says Iff ψ g) ∧ ¬ Says Iff ψ (fun c => ¬ ψ c c) :=
  ⟨claims_incomplete ψ, claims_gap ψ⟩

/-! ## 2. `道` — Real Truth on Slices & Open Unfolding (`道可道，非常道`) -/

/-- A concrete slice of the unfolding `Dao` holds when a nonempty fiber witnesses `PiV`. -/
theorem dao_ke_dao_slice_true {Inner : Type u} {Outer : Type v}
    (v : View Inner Outer) (A : Inner → Prop) {b : Outer}
    (hNon : ViewInhabited v b) (hPi : PiV v A b) :
    DingV v A b ∧ ¬ QueV v A b :=
  ⟨⟨hNon, hPi⟩, dingV_not_queV ⟨hNon, hPi⟩⟩

/-- **道可道，非常道 (`dao_fei_chang_dao_unexhausted`):** No single fixed-stratum naming
relation realizes every predicate on `A`. -/
theorem dao_fei_chang_dao_unexhausted {A : Type u} (ψ : A → A → Prop) :
    ¬ ∀ g : A → Prop, Says Iff ψ g :=
  claims_incomplete ψ

/-! ## 3. `律` (Invariant) & `愿` (Public Orientation under `独 ⊭`) -/

/-- `律` holds universally on an outer carrier `Outer` and pulls back to any finer view `v`. -/
theorem lu_pullback_preserved {Inner : Type u} {Outer : Type v}
    (v : View Inner Outer) (L : Outer → Prop) (hL : ∀ b, L b) :
    ∀ e, pullback v L e :=
  fun e => hL (v.proj e)

/-- A single counter-witness `e` refutes a candidate `律` and blocks `DingV` over `v.proj e`. -/
theorem lu_falsified_by_counterexample {Inner : Type u} {Outer : Type v}
    (v : View Inner Outer) (L : Inner → Prop) {e : Inner} (hFail : ¬ L e) :
    (¬ ∀ x, L x) ∧ ¬ DingV v L (v.proj e) :=
  ⟨fun hAll => hFail (hAll e), fun hD => hFail (hD.2 e rfl)⟩

/-- **律不推愿 (`lu_blocks_yuan`):** Any dynamics-only `律` (`Independent law`) satisfiable at
`(d, v)` alongside a rival evaluative parameter `v₀` violating `Target` (`愿`) cannot entail
`∀ d' v', law d' v' → Target v'`. -/
theorem lu_blocks_yuan {D : Type u} {V : Type v} {law : D → V → Prop}
    (hInd : Independent law) {Target : V → Prop} {d : D} {v : V}
    (hHolds : law d v) {v₀ : V} (hFails : ¬ Target v₀) :
    ¬ (∀ d' v', law d' v' → Target v') :=
  Independent.cannot_entail hInd hHolds hFails

/-! ## 4. `法` (Cross-Window Principle) & `术` (Local Craft under `略`) -/

/-- `法`: a constructive policy over an explicit domain of windows `B : W → Prop`, guaranteed to
produce a viable action on every window in `B`. -/
structure FaPrinciple (W : Type u) (S : Type v) (Act : Type w)
    (B : W → Prop) (Viable : W → S → Act → Prop) where
  choose : ∀ w, B w → S → Act
  sound : ∀ w (hw : B w) s, Viable w s (choose w hw s)

/-- `术`: a concrete action `act₀` specialized to one local observation view `σ₀`, packaged
with its safe-omission proof `LueV` (`略(σ₀)`) on the home world `w₀`. -/
structure ShuCraft (W : Type u) (S : Type v) (O : Type w) (Act : Type z)
    (Viable : W → S → Act → Prop) where
  w₀ : W
  σ₀ : View S O
  act₀ : S → Act
  homeClosed : LueV σ₀ (fun s => Viable w₀ s (act₀ s))

/-- **刻舟求剑 (`ke_zhou_qiu_jian_shift_breaks_shu`):** When a local `术` (`act₀`) is blindly
applied in a shifted view `σ₁` / world `w₁` that splits viability (`QueV`), safe omission
`LueV` is refuted and there exists a concrete failing state in fiber `o₁`. -/
theorem ke_zhou_qiu_jian_shift_breaks_shu {W : Type u} {S : Type v} {O : Type w} {Act : Type z}
    {Viable : W → S → Act → Prop} (shu : ShuCraft W S O Act Viable)
    (w₁ : W) (σ₁ : View S O) {o₁ : O}
    (hSplit : QueV σ₁ (fun s => Viable w₁ s (shu.act₀ s)) o₁) :
    ¬ LueV σ₁ (fun s => Viable w₁ s (shu.act₀ s)) ∧
    (∃ s, σ₁.proj s = o₁ ∧ ¬ Viable w₁ s (shu.act₀ s)) :=
  ⟨fun hL => lueV_not_queV hL hSplit, hSplit.2⟩

/-- **有道无术，术尚可求 (`fa_instantiates_new_shu_on_new_window`):** Any `法` valid over `B`
constructively yields a sound local action on any new window `w₁` satisfying `B w₁` (and is
automatically `LueV` on the discrete view `⟨id⟩`). -/
theorem fa_instantiates_new_shu_on_new_window {W : Type u} {S : Type v} {Act : Type w}
    {B : W → Prop} {Viable : W → S → Act → Prop}
    (fa : FaPrinciple W S Act B Viable) (w₁ : W) (hw₁ : B w₁) :
    ∃ act₁ : S → Act, (∀ s, Viable w₁ s (act₁ s)) ∧
      LueV (⟨fun s : S => s⟩ : View S S) (fun s => Viable w₁ s (act₁ s)) :=
  ⟨fa.choose w₁ hw₁, fa.sound w₁ hw₁,
   fun _ hx _ heq => Eq.subst (motive := fun s => Viable w₁ s (fa.choose w₁ hw₁ s)) heq hx⟩

/-! ## 5. `器` — Finite Vessel Dissipation (`器必有毁`) & `君子不器` -/

private theorem total_eq_zero_of_all_zero (l : List Nat) (f : Nat → Nat)
    (hf : ∀ a, f a = 0) : Becoming.total l f = 0 := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    exact (congrArg (· + Becoming.total tl f) (hf a)).trans
      ((Nat.zero_add (Becoming.total tl f)).trans ih)

private theorem total_ge_len (l : List Nat) (f : Nat → Nat)
    (hPos : ∀ a, 1 ≤ f a) : l.length ≤ Becoming.total l f := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a tl ih =>
    exact Nat.le_trans (Nat.succ_le_succ ih)
      (Nat.le_trans (Nat.le_of_eq (Nat.add_comm (Becoming.total tl f) 1))
        (Nat.add_le_add_right (hPos a) (Becoming.total tl f)))

private theorem wenli_steps_length (S n : Nat) : (Becoming.steps S n).length = n := by
  induction n generalizing S with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih (S + 1))

/-- **器必有毁 (`qi_finite_dissipation_fails_unfed`):** Any finite-storage vessel (`DiscreteDissipative`)
with zero supply (`inRate = 0`) and positive step draw (`1 ≤ outRate`) cannot sustain an infinite
run: every trajectory must halt before `storage (x 0) + 1` steps. -/
theorem qi_finite_dissipation_fails_unfed {X : Type u} {U : Type v} {Y : Type w}
    (D : DiscreteDissipative Nat natOrderedScale X U Y)
    (hZeroIn : ∀ u y, D.inRate u y = 0)
    (hPosOut : ∀ u y, 1 ≤ D.outRate u y)
    (x : Nat → X) (u : Nat → U) :
    ¬ (∀ t, D.step (x t) (u t) (x (t + 1))) := by
  intro hRun
  let n : Nat := D.storage (x 0) + 1
  have hBal := nat_stretch_balance D x u hRun 0 n
  have hIn0 : Becoming.total (Becoming.steps 0 n) (fun t => D.inRate (u t) (D.out (x t) (u t))) = 0 :=
    total_eq_zero_of_all_zero (Becoming.steps 0 n) _ (fun t => hZeroIn (u t) (D.out (x t) (u t)))
  have hOutGe : n ≤ Becoming.total (Becoming.steps 0 n) (fun t => D.outRate (u t) (D.out (x t) (u t))) :=
    Nat.le_trans (Nat.le_of_eq (wenli_steps_length 0 n).symm)
      (total_ge_len (Becoming.steps 0 n) _ (fun t => hPosOut (u t) (D.out (x t) (u t))))
  have hLeft : n ≤ D.storage (x (0 + n)) + Becoming.total (Becoming.steps 0 n) (fun t => D.outRate (u t) (D.out (x t) (u t))) :=
    Nat.le_trans hOutGe (Nat.le_add_left _ _)
  have hRight : D.storage (x 0) + Becoming.total (Becoming.steps 0 n) (fun t => D.inRate (u t) (D.out (x t) (u t))) = D.storage (x 0) :=
    congrArg (D.storage (x 0) + ·) hIn0
  have hBound : D.storage (x 0) + 1 ≤ D.storage (x 0) :=
    Nat.le_trans hLeft (Nat.le_trans hBal (Nat.le_of_eq hRight))
  exact Nat.not_succ_le_self (D.storage (x 0)) hBound

/-- **君子不器 (`non_vessel_fa_survives_qi_break`):** When a fixed vessel `v₁` fails viability
under shifted world `w₁` while a cross-vessel `FaPrinciple` over `B` still applies at `w₁`,
viability is constructively preserved via a genuinely distinct vessel `v₂ ≠ v₁`. -/
theorem non_vessel_fa_survives_qi_break {W : Type u} {S : Type v} {Vessel : Type w}
    {B : W → Prop} {Viable : W → S → Vessel → Prop}
    (fa : FaPrinciple W S Vessel B Viable)
    {w₁ : W} (hw₁ : B w₁) (s : S) (v₁ : Vessel) (hBreak : ¬ Viable w₁ s v₁) :
    ∃ v₂ : Vessel, v₂ ≠ v₁ ∧ Viable w₁ s v₂ :=
  ⟨fa.choose w₁ hw₁ s,
   fun hEq => hBreak (Eq.subst (motive := fun v => Viable w₁ s v) hEq (fa.sound w₁ hw₁ s)),
   fa.sound w₁ hw₁ s⟩

/-! ## 6. `验` — Empirical Refutation & Non-Certification of Eternal Truth (`验 ⊭`) -/

/-- **验可证伪 (`yan_refutes_false_claim`):** A single observed failure witness `t` constructively
refutes a universal claim. -/
theorem yan_refutes_false_claim {T : Type u} (P : T → Prop) {t : T} (hFail : ¬ P t) :
    ¬ (∀ x, P x) :=
  fun hAll => hFail (hAll t)

/-- **验不推常 (`yan_blocks_eternal_cert`):** Any classifier `cert` closed under finite prefix
agreement `pref T a = pref T b` cannot be both sound and complete for an eternal property
`Eternal` whenever `trGood` and `trBad` share the prefix up to `T` and split `Eternal`. -/
theorem yan_blocks_eternal_cert {Tr : Type u} {Q : Type v}
    (pref : Nat → Tr → Q) (T : Nat) {Eternal : Tr → Prop}
    {trGood trBad : Tr} (hAgree : pref T trGood = pref T trBad)
    (hYes : Eternal trGood) (hNo : ¬ Eternal trBad)
    (cert : Tr → Prop) (hClosed : Closed (fun a b => pref T a = pref T b) cert) :
    ((∀ tr, cert tr → Eternal tr) → ¬ cert trGood) ∧
    ((∀ tr, Eternal tr → cert tr) → cert trBad) ∧
    ¬ ((∀ tr, Eternal tr → cert tr) ∧ (∀ tr, cert tr → Eternal tr)) :=
  agree_refutes_exact_classifier (Agree := fun a b => pref T a = pref T b)
    hAgree hYes hNo cert hClosed

/-! ## 7. Pairwise Non-Collapse Witnesses (`律 ≠ 愿`, `法 ≠ 术`, `术 ≠ 器`, `验 ≠ 律`) -/

theorem separation_lu_vs_yuan :
    ∃ (law : Unit → Bool → Prop) (Target : Bool → Prop),
      Independent law ∧ (∃ d v, law d v ∧ ¬ Target false) ∧ ¬ (∀ d v, law d v → Target v) :=
  ⟨fun _ _ => True, fun v => v = true, fun _ _ _ h => h, ⟨(), true, trivial, Bool.noConfusion⟩,
   fun h => Bool.noConfusion (h () false trivial)⟩

theorem separation_fa_vs_shu :
    ∃ (fa : FaPrinciple Bool Unit Bool (fun _ => True) (fun w _ a => a = w))
      (shu : ShuCraft Bool Unit Unit Bool (fun w _ a => a = w)),
      (∀ w s, (fa.choose w trivial s) = w) ∧
      ¬ (shu.act₀ () = true) :=
  ⟨⟨fun w _ _ => w, fun _ _ _ => rfl⟩,
   ⟨false, ⟨fun _ => ()⟩, fun _ => false, fun _ hx _ _ => hx⟩,
   fun _ _ => rfl,
   Bool.noConfusion⟩

theorem separation_shu_vs_qi :
    ∃ D : DiscreteDissipative Nat natOrderedScale Nat Unit Unit,
      (∀ u y, D.inRate u y = 0) ∧ (∀ u y, 1 ≤ D.outRate u y) ∧
      ∀ (x : Nat → Nat) (u : Nat → Unit), ¬ (∀ t, D.step (x t) (u t) (x (t + 1))) :=
  let D : DiscreteDissipative Nat natOrderedScale Nat Unit Unit :=
    { step := fun s _ s' => s' + 1 ≤ s
      out := fun _ _ => ()
      storage := fun s => s
      inRate := fun _ _ => 0
      outRate := fun _ _ => 1
      dissipative := fun _ _ _ h => h }
  ⟨D, fun _ _ => rfl, fun _ _ => Nat.le_refl 1,
   fun x u => qi_finite_dissipation_fails_unfed D (fun _ _ => rfl) (fun _ _ => Nat.le_refl 1) x u⟩

theorem separation_yan_vs_lu :
    (∀ n : Nat, (fun _ : Nat => true) n = true) ∧
    ∀ cert : (Nat → Bool) → Prop,
      Closed (fun (a b : Nat → Bool) => a 0 = b 0) cert →
      (∀ tr, cert tr → ∀ n, tr n = true) → ¬ cert (fun _ => true) :=
  ⟨fun _ => rfl,
   fun cert hCl =>
     (yan_blocks_eternal_cert (fun T (tr : Nat → Bool) => tr T) 0
       (trGood := fun _ => true)
       (trBad := fun n => match n with | 0 => true | _ + 1 => false)
       rfl (fun _ => rfl) (fun h => Bool.noConfusion (h 1)) cert hCl).1⟩

/-! ## 8. Eightfold Cycle Feedback (`验 → 律 / 境 / 名` & `器必有毁 → 法`) -/

/-- **Eightfold Cycle Feedback (`eightfold_cycle_feedback`, `0` axioms):**
Unifies the live upward/downward correction cycle of the eightfold taxonomy:
1. **`验 → 律`**: an empirical failure witness refutes a candidate universal law `L` and blocks `DingV`;
2. **`验 → 境`**: an empirical fiber-split witness reopens `QueV` and refutes `LueV` on the stale view `v`;
3. **`验 → 名`**: an empirical counterexample on a `CalibratedEdge` (`S2`) splits the name projection
   and refutes `ExactName` without requiring `S1` mutation;
4. **`器必有毁 → 法`**: when an unfed finite vessel `D` cannot sustain an infinite run and fixed
   vessel `v₁` breaks, a cross-vessel `FaPrinciple` over `B` constructively yields a distinct viable
   replacement `v₂ ≠ v₁`. -/
theorem eightfold_cycle_feedback
    {Inner : Type u} {Outer : Type v} {W : Type u} {S : Type v} {Vessel : Type w}
    {X : Type u} {U : Type v} {Y : Type w}
    (v : View Inner Outer) (L : Inner → Prop) {ePos eNeg : Inner} {b : Outer}
    (hPos : v.proj ePos = b) (hNeg : v.proj eNeg = b) (hLPos : L ePos) (hLNeg : ¬ L eNeg)
    (edge : CalibratedEdge Inner Outer L)
    (hEdgePosSub : edge.subScope ePos)
    (hEdgePos : edge.view.proj ePos = b) (hEdgeNeg : edge.view.proj eNeg = b)
    (D : DiscreteDissipative Nat natOrderedScale X U Y)
    (hZeroIn : ∀ u y, D.inRate u y = 0) (hPosOut : ∀ u y, 1 ≤ D.outRate u y)
    {B : W → Prop} {Viable : W → S → Vessel → Prop}
    (fa : FaPrinciple W S Vessel B Viable) {w₁ : W} (hw₁ : B w₁) (s : S)
    (v₁ : Vessel) (hBreak : ¬ Viable w₁ s v₁) :
    -- (1) 验 → 律
    ((¬ ∀ x, L x) ∧ ¬ DingV v L (v.proj eNeg)) ∧
    -- (2) 验 → 境
    (¬ LueV v L ∧ QueV v L b) ∧
    -- (3) 验 → 名
    (¬ edge.subScope eNeg ∧ ¬ ExactName edge.view L ∧ QueV edge.view L b) ∧
    -- (4) 器必有毁 → 法
    ((∀ (x : Nat → X) (u : Nat → U), ¬ ∀ t, D.step (x t) (u t) (x (t + 1))) ∧
      ∃ v₂ : Vessel, v₂ ≠ v₁ ∧ Viable w₁ s v₂) := by
  have hEdge := calibratedEdge_shift_reopens_que edge hEdgePosSub hEdgePos hEdgeNeg hLPos hLNeg
  exact ⟨lu_falsified_by_counterexample v L hLNeg,
         shift_reopens_que ⟨ePos, eNeg, hPos, hNeg, hLPos, hLNeg⟩,
         hEdge,
         ⟨fun x u => qi_finite_dissipation_fails_unfed D hZeroIn hPosOut x u,
          non_vessel_fa_survives_qi_break fa hw₁ s v₁ hBreak⟩⟩

end WenLi
