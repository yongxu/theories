import Becoming.OpenComposition

/-!
# Polynomial Composition Core (`Becoming.PolyCompositionCore`)

Light core of `Becoming.PolyComposition` (`L1`, `0` axioms, importing ONLY `Becoming.OpenComposition`
with zero `Reconfiguration`, `PoolFromCourse`, or `RelSpan` dependencies):

* `sumPortDraws` and its list-monotone / `map` / `append` laws;
* Mode-dependent `PolyComponent`, `PolyContract`, `polySiteDraw`, `polyClosedStep`,
  `polyClosedProcess`, `polyClosedGuard`, `polyClosedInv`;
* Horizontal composition (`PolyComponent.compose`, `composeRoute`, `PolyContract.compose`) and
  boundary hiding (`PolyComponent.hide`, `PolyContract.hide`, routed through
  `OpenComposition.closed_margin_certificate`);
* Closed-loop viability (`poly_close_viable_on_K`, `poly_close_viable`, `poly_close_kernel`,
  `poly_close_kernel_allModes`, `poly_close_kernel_allModes_on_K`) and anchored self-modification
  (`AnchoredBase`, `AnchoredInit`, `AnchoredModeAdmit`, `ModeRefines`, `anchoredSelfModComponent`,
  `anchoredSelfModContract`, `anchored_selfMod_viable`, `monotone_selfWidening_viable`).

Opens `namespace Becoming.PolyComposition` so every fully qualified declaration name is preserved.
AI-written (Explanatory Compression Wave 3, 27 November 2026).
-/

namespace Becoming.PolyComposition

open Generative

/-! ## Port-List Draw Summation -/

/-- Sum a `Nat`-valued port quantity over a list of ports, returning `f k` definitionally on `[k]`. -/
def sumPortDraws {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | [a], f => f a
  | a :: b :: rest, f => f a + sumPortDraws (b :: rest) f

theorem sumPortDraws_le {α : Type} {f g : α → Nat} :
    ∀ {ports : List α}, (∀ a, a ∈ ports → f a ≤ g a) →
      sumPortDraws ports f ≤ sumPortDraws ports g
  | [], _ => Nat.le_refl 0
  | [a], h => h a (.head _)
  | a :: _ :: _, h =>
    Nat.add_le_add (h a (.head _)) (sumPortDraws_le fun x mem => h x (.tail _ mem))

theorem sumPortDraws_map {α β : Type} (g : α → β) (f : β → Nat) :
    ∀ ports : List α, sumPortDraws (ports.map g) f = sumPortDraws ports (fun a => f (g a))
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => congrArg (f (g a) + ·) (sumPortDraws_map g f (b :: rest))

theorem sumPortDraws_append {α : Type} (f : α → Nat) :
    ∀ xs ys : List α, sumPortDraws (xs ++ ys) f = sumPortDraws xs f + sumPortDraws ys f
  | [], ys => (Nat.zero_add (sumPortDraws ys f)).symm
  | [a], [] => (Nat.add_zero (f a)).symm
  | [_], _ :: _ => rfl
  | a :: b :: rest, ys =>
    (congrArg (f a + ·) (sumPortDraws_append f (b :: rest) ys)).trans
      (Nat.add_assoc (f a) (sumPortDraws (b :: rest) f) (sumPortDraws ys f)).symm

/-! ## Mode-Dependent Polynomial Components & Contracts -/

/-- A mode-dependent polynomial adaptive component whose internal state `S m`, observation `Obs m`,
disturbance `Dist m`, internal ports `Int m`, and exposed ports `Ext m` depend on its current mode
`m : Mode`, and whose step `next` may dynamically switch modes. -/
structure PolyComponent (Mode : Type) (S Obs Dist Int Ext : Mode → Type) where
  next : (p : Σ m, S m) → Obs p.1 × Bool → Dist p.1 → Σ m', S m'
  drawInt : (p : Σ m, S m) → Int p.1 → Nat
  drawExt : (p : Σ m, S m) → Ext p.1 → Nat
  emitAlarm : (m : Mode) → S m → Obs m → Bool
  silenceLoad : (p : Σ m, S m) → Nat
  favours : (p : Σ m, S m) → Prop

/-- The disturbed transition process of a `PolyComponent`. -/
def PolyComponent.process {Mode : Type} {S Obs Dist Int Ext : Mode → Type}
    (C : PolyComponent Mode S Obs Dist Int Ext)
    (tol : (m : Mode) → Obs m × Bool → Dist m → Prop) :
    Process (Σ m, S m) (Σ m, (Obs m × Bool) × Dist m) where
  step p a p' :=
    ∃ hm : a.1 = p.1,
      tol p.1 (hm ▸ a.2.1) (hm ▸ a.2.2) ∧
      p' = C.next p (hm ▸ a.2.1) (hm ▸ a.2.2)

/-- An assume-guarantee contract over a `PolyComponent` from initial configuration `init : Σ m, S m`. -/
structure PolyContract {Mode : Type} {S Obs Dist Int Ext : Mode → Type}
    (C : PolyComponent Mode S Obs Dist Int Ext) (init : Σ m, S m) where
  tol : (m : Mode) → Obs m × Bool → Dist m → Prop
  warnObs : (m : Mode) → Obs m → Prop
  preCapInt : (m : Mode) → Int m → Nat
  preCapExt : (m : Mode) → Ext m → Nat
  postAllowanceInt : (m : Mode) → Int m → Nat
  postAllowanceExt : (m : Mode) → Ext m → Nat
  maxSilence : Mode → Nat
  maxLag : Mode → Nat
  K : (Σ m, S m) → Prop
  eta : (Σ m, S m) → Nat
  init_in : K init
  cert : Viability.Certificate (C.process tol)
    (fun p =>
      (∀ j, C.drawInt p j ≤ preCapInt p.1 j) ∧
      (∀ k, C.drawExt p k ≤ preCapExt p.1 k) ∧
      C.silenceLoad p ≤ maxSilence p.1 ∧
      (eta p = 0 → ¬ C.favours p ∧
        (∀ j, C.drawInt p j ≤ postAllowanceInt p.1 j) ∧
        (∀ k, C.drawExt p k ≤ postAllowanceExt p.1 k))) K
  eta_bound : ∀ p, K p → eta p ≤ maxLag p.1
  emits_on_warn : ∀ m s obs, K ⟨m, s⟩ → warnObs m obs → C.emitAlarm m s obs = true
  eta_alarm_step : ∀ m s obs dist, tol m (obs, true) dist → K ⟨m, s⟩ → 0 < eta ⟨m, s⟩ →
    eta (C.next ⟨m, s⟩ (obs, true) dist) < eta ⟨m, s⟩
  eta_alarm_zero : ∀ m s obs dist, tol m (obs, true) dist → K ⟨m, s⟩ → eta ⟨m, s⟩ = 0 →
    eta (C.next ⟨m, s⟩ (obs, true) dist) = 0

/-- Total boundary draw routed from a `PolyComponent` onto substrate site `site`. -/
def polySiteDraw {Mode : Type} {S Obs Dist Int Ext : Mode → Type} {Site : Type}
    (C : PolyComponent Mode S Obs Dist Int Ext)
    (route : (m : Mode) → Site → List (Ext m))
    (p : Σ m, S m) (site : Site) : Nat :=
  sumPortDraws (route p.1 site) (C.drawExt p)

/-- One closed-loop step of a `PolyComponent` interacting with a coupled site-indexed substrate `G`,
routing external ports along `route p.1 site`. -/
def polyClosedStep {Mode : Type} {S Obs Dist Int Ext : Mode → Type} {Site Env : Type}
    (C : PolyComponent Mode S Obs Dist Int Ext)
    (route : (m : Mode) → Site → List (Ext m))
    (obs : (m : Mode) → (Site → Nat) → Obs m)
    (channel : Bool → Nat → Env → Bool)
    (G : Site → (Site → Nat) → Nat)
    (envDraw : Env → Site → Nat)
    (st : (Site → Nat) × (Σ m, S m))
    (act : Env × Dist st.2.1) :
    (Site → Nat) × (Σ m, S m) :=
  let o := obs st.2.1 st.1
  let al := channel (C.emitAlarm st.2.1 st.2.2 o) (C.silenceLoad st.2) act.1
  let H := fun site => polySiteDraw C route st.2 site + envDraw act.1 site
  (RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G H st.1,
   C.next st.2 (o, al) act.2)

/-- Closed-loop transition process of a `PolyComponent` carrying a `PolyContract`. -/
def polyClosedProcess {Mode : Type} {S Obs Dist Int Ext : Mode → Type} {Site Env : Type}
    (C : PolyComponent Mode S Obs Dist Int Ext)
    (route : (m : Mode) → Site → List (Ext m))
    {init : Σ m, S m}
    (c : PolyContract C init)
    (obs : (m : Mode) → (Site → Nat) → Obs m)
    (channel : Bool → Nat → Env → Bool)
    (G : Site → (Site → Nat) → Nat)
    (envDraw : Env → Site → Nat)
    (jointAdm : Env → Prop) :
    Process ((Site → Nat) × (Σ m, S m)) (Env × (Σ m, Dist m)) where
  step st act st' :=
    ∃ hm : act.2.1 = st.2.1,
      jointAdm act.1 ∧
      (∀ ob, c.tol st.2.1 ob (hm ▸ act.2.2)) ∧
      st' = polyClosedStep C route obs channel G envDraw st (act.1, hm ▸ act.2.2)

/-- Viability guard for a closed `PolyComponent` (port draw caps are checked per port, no unused `route`). -/
def polyClosedGuard {Mode : Type} {S Obs Dist Int Ext : Mode → Type} {Site : Type}
    (C : PolyComponent Mode S Obs Dist Int Ext)
    {init : Σ m, S m}
    (c : PolyContract C init)
    (x_crit : Site → Nat)
    (st : (Site → Nat) × (Σ m, S m)) : Prop :=
  (∀ site, x_crit site ≤ st.1 site) ∧
  (∀ j, C.drawInt st.2 j ≤ c.preCapInt st.2.1 j) ∧
  (∀ k, C.drawExt st.2 k ≤ c.preCapExt st.2.1 k) ∧
  C.silenceLoad st.2 ≤ c.maxSilence st.2.1 ∧
  (c.eta st.2 = 0 → ¬ C.favours st.2 ∧
    (∀ j, C.drawInt st.2 j ≤ c.postAllowanceInt st.2.1 j) ∧
    (∀ k, C.drawExt st.2 k ≤ c.postAllowanceExt st.2.1 k))

/-- Inductive lag-margin invariant for a closed `PolyComponent` relative to site envelope `sitePreCap`. -/
def polyClosedInv {Mode : Type} {S Obs Dist Int Ext : Mode → Type} {Site : Type}
    {C : PolyComponent Mode S Obs Dist Int Ext} {init : Σ m, S m}
    (c : PolyContract C init)
    (sitePreCap envCap x_crit : Site → Nat)
    (st : (Site → Nat) × (Σ m, S m)) : Prop :=
  c.K st.2 ∧ ∀ site, x_crit site + c.eta st.2 * (sitePreCap site + envCap site) ≤ st.1 site

/-! ## Horizontal Composition & Boundary Hiding for `PolyComponent` -/

/-- Horizontal gluing of two `PolyComponent`s across mode product `Mode₁ × Mode₂`. -/
def PolyComponent.compose
    {Mode₁ Mode₂ : Type}
    {S₁ Obs₁ Dist₁ Int₁ Ext₁ : Mode₁ → Type}
    {S₂ Obs₂ Dist₂ Int₂ Ext₂ : Mode₂ → Type}
    (A : PolyComponent Mode₁ S₁ Obs₁ Dist₁ Int₁ Ext₁)
    (B : PolyComponent Mode₂ S₂ Obs₂ Dist₂ Int₂ Ext₂) :
    PolyComponent (Mode₁ × Mode₂)
      (fun m => S₁ m.1 × S₂ m.2)
      (fun m => Obs₁ m.1 × Obs₂ m.2)
      (fun m => Dist₁ m.1 × Dist₂ m.2)
      (fun m => Sum (Int₁ m.1) (Int₂ m.2))
      (fun m => Sum (Ext₁ m.1) (Ext₂ m.2)) where
  next p oa d :=
    let p₁ := A.next ⟨p.1.1, p.2.1⟩ (oa.1.1, oa.2) d.1
    let p₂ := B.next ⟨p.1.2, p.2.2⟩ (oa.1.2, oa.2) d.2
    ⟨(p₁.1, p₂.1), (p₁.2, p₂.2)⟩
  drawInt p
    | .inl j₁ => A.drawInt ⟨p.1.1, p.2.1⟩ j₁
    | .inr j₂ => B.drawInt ⟨p.1.2, p.2.2⟩ j₂
  drawExt p
    | .inl k₁ => A.drawExt ⟨p.1.1, p.2.1⟩ k₁
    | .inr k₂ => B.drawExt ⟨p.1.2, p.2.2⟩ k₂
  emitAlarm m s oa := A.emitAlarm m.1 s.1 oa.1 || B.emitAlarm m.2 s.2 oa.2
  silenceLoad p := A.silenceLoad ⟨p.1.1, p.2.1⟩ + B.silenceLoad ⟨p.1.2, p.2.2⟩
  favours p := A.favours ⟨p.1.1, p.2.1⟩ ∨ B.favours ⟨p.1.2, p.2.2⟩

/-- Route composition onto shared substrate `Site`. -/
def composeRoute {Mode₁ Mode₂ : Type} {Ext₁ : Mode₁ → Type} {Ext₂ : Mode₂ → Type} {Site : Type}
    (route₁ : (m₁ : Mode₁) → Site → List (Ext₁ m₁))
    (route₂ : (m₂ : Mode₂) → Site → List (Ext₂ m₂))
    (m : Mode₁ × Mode₂) (site : Site) : List (Sum (Ext₁ m.1) (Ext₂ m.2)) :=
  (route₁ m.1 site).map Sum.inl ++ (route₂ m.2 site).map Sum.inr

/-- Horizontal composition of `PolyContract`s on `PolyComponent.compose`. -/
def PolyContract.compose
    {Mode₁ Mode₂ : Type}
    {S₁ Obs₁ Dist₁ Int₁ Ext₁ : Mode₁ → Type}
    {S₂ Obs₂ Dist₂ Int₂ Ext₂ : Mode₂ → Type}
    {A : PolyComponent Mode₁ S₁ Obs₁ Dist₁ Int₁ Ext₁}
    {B : PolyComponent Mode₂ S₂ Obs₂ Dist₂ Int₂ Ext₂}
    {init₁ : Σ m₁, S₁ m₁} {init₂ : Σ m₂, S₂ m₂}
    (cA : PolyContract A init₁) (cB : PolyContract B init₂) :
    PolyContract (A.compose B) ⟨(init₁.1, init₂.1), (init₁.2, init₂.2)⟩ where
  tol m oa d := cA.tol m.1 (oa.1.1, oa.2) d.1 ∧ cB.tol m.2 (oa.1.2, oa.2) d.2
  warnObs m oa := cA.warnObs m.1 oa.1 ∨ cB.warnObs m.2 oa.2
  preCapInt m
    | .inl j₁ => cA.preCapInt m.1 j₁
    | .inr j₂ => cB.preCapInt m.2 j₂
  preCapExt m
    | .inl k₁ => cA.preCapExt m.1 k₁
    | .inr k₂ => cB.preCapExt m.2 k₂
  postAllowanceInt m
    | .inl j₁ => cA.postAllowanceInt m.1 j₁
    | .inr j₂ => cB.postAllowanceInt m.2 j₂
  postAllowanceExt m
    | .inl k₁ => cA.postAllowanceExt m.1 k₁
    | .inr k₂ => cB.postAllowanceExt m.2 k₂
  maxSilence m := cA.maxSilence m.1 + cB.maxSilence m.2
  maxLag m := CoreHelpers.natMax (cA.maxLag m.1) (cB.maxLag m.2)
  K p := cA.K ⟨p.1.1, p.2.1⟩ ∧ cB.K ⟨p.1.2, p.2.2⟩
  eta p := CoreHelpers.natMax (cA.eta ⟨p.1.1, p.2.1⟩) (cB.eta ⟨p.1.2, p.2.2⟩)
  init_in := ⟨cA.init_in, cB.init_in⟩
  cert :=
    ⟨fun p ⟨hA, hB⟩ =>
      let wA := cA.cert.within ⟨p.1.1, p.2.1⟩ hA
      let wB := cB.cert.within ⟨p.1.2, p.2.2⟩ hB
      ⟨fun j => match j with
         | .inl j₁ => wA.1 j₁
         | .inr j₂ => wB.1 j₂,
       fun k => match k with
         | .inl k₁ => wA.2.1 k₁
         | .inr k₂ => wB.2.1 k₂,
       Nat.add_le_add wA.2.2.1 wB.2.2.1,
       fun hEta =>
         have hEtaA : cA.eta ⟨p.1.1, p.2.1⟩ = 0 :=
           Nat.eq_zero_of_le_zero
             (Nat.le_trans (CoreHelpers.le_natMax_left _ _) (Nat.le_of_eq hEta))
         have hEtaB : cB.eta ⟨p.1.2, p.2.2⟩ = 0 :=
           Nat.eq_zero_of_le_zero
             (Nat.le_trans (CoreHelpers.le_natMax_right _ _) (Nat.le_of_eq hEta))
         let pA := wA.2.2.2 hEtaA
         let pB := wB.2.2.2 hEtaB
         ⟨fun fav => match fav with
            | .inl fA => pA.1 fA
            | .inr fB => pB.1 fB,
          fun j => match j with
            | .inl j₁ => pA.2.1 j₁
            | .inr j₂ => pB.2.1 j₂,
          fun k => match k with
            | .inl k₁ => pA.2.2 k₁
            | .inr k₂ => pB.2.2 k₂⟩⟩,
     fun p a p' step ⟨hA, hB⟩ => by
       obtain ⟨m, s⟩ := p
       obtain ⟨m', oa, d⟩ := a
       obtain ⟨hm, htol, heq⟩ := step
       cases hm
       subst heq
       exact ⟨cA.cert.closed ⟨m.1, s.1⟩ ⟨m.1, ((oa.1.1, oa.2), d.1)⟩ _ ⟨rfl, htol.1, rfl⟩ hA,
              cB.cert.closed ⟨m.2, s.2⟩ ⟨m.2, ((oa.1.2, oa.2), d.2)⟩ _ ⟨rfl, htol.2, rfl⟩ hB⟩⟩
  eta_bound p hK :=
    let ⟨hA, hB⟩ := hK
    CoreHelpers.natMax_le
      (Nat.le_trans (cA.eta_bound ⟨p.1.1, p.2.1⟩ hA) (CoreHelpers.le_natMax_left _ _))
      (Nat.le_trans (cB.eta_bound ⟨p.1.2, p.2.2⟩ hB) (CoreHelpers.le_natMax_right _ _))
  emits_on_warn m s oa hK warn := by
    obtain ⟨hA, hB⟩ := hK
    change (A.emitAlarm m.1 s.1 oa.1 || B.emitAlarm m.2 s.2 oa.2) = true
    cases warn with
    | inl wA =>
      rw [cA.emits_on_warn m.1 s.1 oa.1 hA wA]
      rfl
    | inr wB =>
      rw [cB.emits_on_warn m.2 s.2 oa.2 hB wB]
      exact CoreHelpers.bool_or_true_right _
  eta_alarm_step m s oa d htol hK pos := by
    obtain ⟨hA, hB⟩ := hK
    have stepA : cA.eta (A.next ⟨m.1, s.1⟩ (oa.1, true) d.1) <
        CoreHelpers.natMax (cA.eta ⟨m.1, s.1⟩) (cB.eta ⟨m.2, s.2⟩) := by
      cases Nat.eq_zero_or_pos (cA.eta ⟨m.1, s.1⟩) with
      | inl hEA =>
        rw [cA.eta_alarm_zero m.1 s.1 oa.1 d.1 htol.1 hA hEA]
        exact pos
      | inr hposA =>
        exact Nat.lt_of_lt_of_le
          (cA.eta_alarm_step m.1 s.1 oa.1 d.1 htol.1 hA hposA)
          (CoreHelpers.le_natMax_left _ _)
    have stepB : cB.eta (B.next ⟨m.2, s.2⟩ (oa.2, true) d.2) <
        CoreHelpers.natMax (cA.eta ⟨m.1, s.1⟩) (cB.eta ⟨m.2, s.2⟩) := by
      cases Nat.eq_zero_or_pos (cB.eta ⟨m.2, s.2⟩) with
      | inl hEB =>
        rw [cB.eta_alarm_zero m.2 s.2 oa.2 d.2 htol.2 hB hEB]
        exact pos
      | inr hposB =>
        exact Nat.lt_of_lt_of_le
          (cB.eta_alarm_step m.2 s.2 oa.2 d.2 htol.2 hB hposB)
          (CoreHelpers.le_natMax_right _ _)
    change CoreHelpers.natMax (cA.eta (A.next ⟨m.1, s.1⟩ (oa.1, true) d.1))
        (cB.eta (B.next ⟨m.2, s.2⟩ (oa.2, true) d.2)) <
      CoreHelpers.natMax (cA.eta ⟨m.1, s.1⟩) (cB.eta ⟨m.2, s.2⟩)
    cases Nat.decLe
        (cA.eta (A.next ⟨m.1, s.1⟩ (oa.1, true) d.1))
        (cB.eta (B.next ⟨m.2, s.2⟩ (oa.2, true) d.2)) with
    | isTrue le =>
      rw [show CoreHelpers.natMax (cA.eta (A.next ⟨m.1, s.1⟩ (oa.1, true) d.1))
          (cB.eta (B.next ⟨m.2, s.2⟩ (oa.2, true) d.2)) =
          cB.eta (B.next ⟨m.2, s.2⟩ (oa.2, true) d.2) from if_pos le]
      exact stepB
    | isFalse notLe =>
      rw [show CoreHelpers.natMax (cA.eta (A.next ⟨m.1, s.1⟩ (oa.1, true) d.1))
          (cB.eta (B.next ⟨m.2, s.2⟩ (oa.2, true) d.2)) =
          cA.eta (A.next ⟨m.1, s.1⟩ (oa.1, true) d.1) from if_neg notLe]
      exact stepA
  eta_alarm_zero m s oa d htol hK hEta := by
    obtain ⟨hA, hB⟩ := hK
    have hEtaA : cA.eta ⟨m.1, s.1⟩ = 0 :=
      Nat.eq_zero_of_le_zero
        (Nat.le_trans (CoreHelpers.le_natMax_left _ _) (Nat.le_of_eq hEta))
    have hEtaB : cB.eta ⟨m.2, s.2⟩ = 0 :=
      Nat.eq_zero_of_le_zero
        (Nat.le_trans (CoreHelpers.le_natMax_right _ _) (Nat.le_of_eq hEta))
    have zA := cA.eta_alarm_zero m.1 s.1 oa.1 d.1 htol.1 hA hEtaA
    have zB := cB.eta_alarm_zero m.2 s.2 oa.2 d.2 htol.2 hB hEtaB
    show CoreHelpers.natMax (cA.eta (A.next ⟨m.1, s.1⟩ (oa.1, true) d.1))
        (cB.eta (B.next ⟨m.2, s.2⟩ (oa.2, true) d.2)) = 0
    rw [zA, zB]
    rfl

/-- Boundary hiding (`PolyComponent.hide`): encapsulates a static hidden site family `ExtHide`
inside mode-dependent state `(s, xh)` evolving under `G_hide`. -/
def PolyComponent.hide
    {Mode : Type} {S Obs ObsOuter Dist Int ExtKeep : Mode → Type} {ExtHide : Type}
    (C : PolyComponent Mode S Obs Dist Int (fun m => Sum (ExtKeep m) ExtHide))
    (G_hide : ExtHide → (ExtHide → Nat) → Nat)
    (wireObs : (m : Mode) → ObsOuter m → (ExtHide → Nat) → Obs m) :
    PolyComponent Mode (fun m => S m × (ExtHide → Nat)) ObsOuter Dist
      (fun m => Sum (Int m) ExtHide) ExtKeep where
  next p oa d :=
    let obsC := wireObs p.1 oa.1 p.2.2
    let alEff := oa.2 || C.emitAlarm p.1 p.2.1 obsC
    let s' := C.next ⟨p.1, p.2.1⟩ (obsC, alEff) d
    let xh' := RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole
      G_hide (fun k => C.drawExt ⟨p.1, p.2.1⟩ (Sum.inr k)) p.2.2
    ⟨s'.1, (s'.2, xh')⟩
  drawInt p
    | .inl j => C.drawInt ⟨p.1, p.2.1⟩ j
    | .inr k => C.drawExt ⟨p.1, p.2.1⟩ (Sum.inr k)
  drawExt p k := C.drawExt ⟨p.1, p.2.1⟩ (Sum.inl k)
  emitAlarm m p o := C.emitAlarm m p.1 (wireObs m o p.2)
  silenceLoad p := C.silenceLoad ⟨p.1, p.2.1⟩
  favours p := C.favours ⟨p.1, p.2.1⟩

/-- Contract for `PolyComponent.hide` with explicit hidden-site envelope bounds parallel to `poly_close_viable`. -/
def PolyContract.hide
    {Mode : Type} {S Obs ObsOuter Dist Int ExtKeep : Mode → Type} {ExtHide : Type}
    {C : PolyComponent Mode S Obs Dist Int (fun m => Sum (ExtKeep m) ExtHide)}
    {init : Σ m, S m}
    (c : PolyContract C init)
    (G_hide : ExtHide → (ExtHide → Nat) → Nat)
    (wireObs : (m : Mode) → ObsOuter m → (ExtHide → Nat) → Obs m)
    (tolOuter : (m : Mode) → ObsOuter m × Bool → Dist m → Prop)
    (warnOuter : (m : Mode) → ObsOuter m → Prop)
    (hidePreCap hidePostAllowance : ExtHide → Nat)
    (maxLagHide : Nat)
    (hide_pre_bound : ∀ m k, c.preCapExt m (Sum.inr k) ≤ hidePreCap k)
    (hide_post_bound : ∀ m k, c.postAllowanceExt m (Sum.inr k) ≤ hidePostAllowance k)
    (hide_lag_bound : ∀ m, c.maxLag m ≤ maxLagHide)
    (x_crit_hide warnHide H_safe_hide x₀_hide : ExtHide → Nat)
    (tol_lifts : ∀ m o xh al b d, tolOuter m (o, al) d → c.tol m (wireObs m o xh, b) d)
    (G_hide_rises : ∀ k, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (G_hide k))
    (wire_outer_warn : ∀ m o xh, warnOuter m o → c.warnObs m (wireObs m o xh))
    (wire_hide_warn : ∀ m s o xh, c.K ⟨m, s⟩ → (∃ k, xh k < warnHide k) →
      c.warnObs m (wireObs m o xh))
    (hide_post_viable : ∀ k, x_crit_hide k ≤
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G_hide H_safe_hide x_crit_hide k)
    (hide_post_allowance : ∀ k, hidePostAllowance k ≤ H_safe_hide k)
    (hide_warn_margin : ∀ k, x_crit_hide k + (maxLagHide + 1) * hidePreCap k ≤ warnHide k)
    (hide_init_margin : ∀ k, x_crit_hide k + c.eta init * hidePreCap k ≤ x₀_hide k) :
    PolyContract (C.hide G_hide wireObs) ⟨init.1, (init.2, x₀_hide)⟩ where
  tol := tolOuter
  warnObs := warnOuter
  preCapInt m
    | .inl j => c.preCapInt m j
    | .inr k => c.preCapExt m (Sum.inr k)
  preCapExt m k := c.preCapExt m (Sum.inl k)
  postAllowanceInt m
    | .inl j => c.postAllowanceInt m j
    | .inr k => c.postAllowanceExt m (Sum.inr k)
  postAllowanceExt m k := c.postAllowanceExt m (Sum.inl k)
  maxSilence := c.maxSilence
  maxLag := c.maxLag
  K p := c.K ⟨p.1, p.2.1⟩ ∧ ∀ k, x_crit_hide k + c.eta ⟨p.1, p.2.1⟩ * hidePreCap k ≤ p.2.2 k
  eta p := c.eta ⟨p.1, p.2.1⟩
  init_in := ⟨c.init_in, hide_init_margin⟩
  cert := OpenComposition.closed_margin_certificate G_hide_rises hide_post_viable hide_warn_margin
    (fun p hK _ =>
      let w := c.cert.within ⟨p.1, p.2.1⟩ hK
      ⟨fun j => match j with | .inl j₁ => w.1 j₁ | .inr k => w.2.1 (Sum.inr k),
       fun k => w.2.1 (Sum.inl k), w.2.2.1, fun h0 =>
         let q := w.2.2.2 h0
         ⟨q.1, fun j => match j with | .inl j₁ => q.2.1 j₁ | .inr k => q.2.2 (Sum.inr k),
          fun k => q.2.2 (Sum.inl k)⟩⟩)
    (fun ⟨m, s, xh⟩ ⟨m', ⟨o, al⟩, d⟩ p' ⟨hm, hadm, heq⟩ hK _ => by
      cases hm; subst heq
      let obsC := wireObs m o xh
      let alEff := al || C.emitAlarm m s obsC
      let s' := C.next ⟨m, s⟩ (obsC, alEff) d
      have tolC : c.tol m (obsC, alEff) d := tol_lifts m o xh al alEff d hadm
      have hK' : c.K s' := c.cert.closed ⟨m, s⟩ ⟨m, ((obsC, alEff), d)⟩ s' ⟨rfl, tolC, rfl⟩ hK
      have wP := c.cert.within ⟨m, s⟩ hK
      refine ⟨hK', Nat.le_trans (c.eta_bound s' hK') (hide_lag_bound s'.1),
        fun k => C.drawExt ⟨m, s⟩ (Sum.inr k), fun _ => rfl,
        fun j => Nat.le_trans (wP.2.1 (Sum.inr j)) (hide_pre_bound m j), fun k below => ?_⟩
      have alTrue : alEff = true :=
        (congrArg (al || ·) (c.emits_on_warn m s obsC hK (wire_hide_warn m s o xh hK ⟨k, below⟩))).trans
          (CoreHelpers.bool_or_true_right al)
      have tolTrue : c.tol m (obsC, true) d := alTrue ▸ tolC
      exact ⟨fun h0 => ⟨Eq.subst (motive := fun b => c.eta (C.next ⟨m, s⟩ (obsC, b) d) = 0) alTrue.symm
          (c.eta_alarm_zero m s obsC d tolTrue hK h0),
        fun j => Nat.le_trans ((wP.2.2.2 h0).2.2 (Sum.inr j))
          (Nat.le_trans (hide_post_bound m j) (hide_post_allowance j))⟩,
        fun pos => Eq.subst (motive := fun b => c.eta (C.next ⟨m, s⟩ (obsC, b) d) + 1 ≤ c.eta ⟨m, s⟩)
          alTrue.symm (c.eta_alarm_step m s obsC d tolTrue hK pos)⟩)
  eta_bound p hp := c.eta_bound ⟨p.1, p.2.1⟩ hp.1
  emits_on_warn m p o hp w := c.emits_on_warn m p.1 (wireObs m o p.2) hp.1 (wire_outer_warn m o p.2 w)
  eta_alarm_step m p o d adm hp pos := by
    have alTrue : (true || C.emitAlarm m p.1 (wireObs m o p.2)) = true := rfl
    show c.eta (C.next ⟨m, p.1⟩ (wireObs m o p.2, true || C.emitAlarm m p.1 (wireObs m o p.2)) d) <
      c.eta ⟨m, p.1⟩
    rw [alTrue]
    exact c.eta_alarm_step m p.1 (wireObs m o p.2) d (tol_lifts m o p.2 true true d adm) hp.1 pos
  eta_alarm_zero m p o d adm hp h0 := by
    have alTrue : (true || C.emitAlarm m p.1 (wireObs m o p.2)) = true := rfl
    show c.eta (C.next ⟨m, p.1⟩ (wireObs m o p.2, true || C.emitAlarm m p.1 (wireObs m o p.2)) d) = 0
    rw [alTrue]
    exact c.eta_alarm_zero m p.1 (wireObs m o p.2) d (tol_lifts m o p.2 true true d adm) hp.1 h0

/-! ## Closed-Loop Viability for `PolyComponent` -/

/-- General closed-loop viability theorem with envelope bounds guarded on inhabited `c.K` modes. -/
theorem poly_close_viable_on_K
    {Mode : Type} {S Obs Dist Int Ext : Mode → Type} {Site Env : Type}
    (C : PolyComponent Mode S Obs Dist Int Ext)
    (route : (m : Mode) → Site → List (Ext m))
    {init : Σ m, S m}
    (c : PolyContract C init)
    (obs : (m : Mode) → (Site → Nat) → Obs m)
    (channel : Bool → Nat → Env → Bool)
    (G : Site → (Site → Nat) → Nat)
    (envDraw : Env → Site → Nat) (envCap : Site → Nat) (jointAdm : Env → Prop)
    (env_within : ∀ env, jointAdm env → ∀ site, envDraw env site ≤ envCap site)
    (sitePreCap sitePostCap : Site → Nat)
    (maxLagEnv maxSilenceEnv : Nat)
    (pre_cap_bound : ∀ m s site, c.K ⟨m, s⟩ → sumPortDraws (route m site) (c.preCapExt m) ≤ sitePreCap site)
    (post_cap_bound : ∀ m s site, c.K ⟨m, s⟩ → sumPortDraws (route m site) (c.postAllowanceExt m) ≤ sitePostCap site)
    (lag_bound : ∀ m s, c.K ⟨m, s⟩ → c.maxLag m ≤ maxLagEnv)
    (silence_bound : ∀ m s, c.K ⟨m, s⟩ → c.maxSilence m ≤ maxSilenceEnv)
    (x_crit warnLevel H_safe x₀ : Site → Nat)
    (ModeGuard : (Site → Nat) → Mode → Prop)
    (mode_guard_init : ModeGuard x₀ init.1)
    (mode_guard_step : ∀ x p env d,
      polyClosedInv c sitePreCap envCap x_crit (x, p) →
      ModeGuard x p.1 → jointAdm env → (∀ ob, c.tol p.1 ob d) →
      let st' := polyClosedStep C route obs channel G envDraw (x, p) (env, d)
      ModeGuard st'.1 st'.2.1)
    (obs_detects : ∀ m s x site, c.K ⟨m, s⟩ → ModeGuard x m →
      x site < warnLevel site → c.warnObs m (obs m x))
    (channel_fires : ∀ load env, jointAdm env → load ≤ maxSilenceEnv →
      channel true load env = true)
    (G_rises : ∀ site, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (G site))
    (post_viable : ∀ site, x_crit site ≤
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G H_safe x_crit site)
    (post_allowance : ∀ site, sitePostCap site + envCap site ≤ H_safe site)
    (warn_margin : ∀ site, x_crit site + (maxLagEnv + 1) * (sitePreCap site + envCap site) ≤ warnLevel site)
    (init_margin : ∀ site, x_crit site + c.eta init * (sitePreCap site + envCap site) ≤ x₀ site) :
    polyClosedInv c sitePreCap envCap x_crit (x₀, init) ∧
    ModeGuard x₀ init.1 ∧
    Viability.Certificate (polyClosedProcess C route c obs channel G envDraw jointAdm)
      (polyClosedGuard C c x_crit)
      (fun st => polyClosedInv c sitePreCap envCap x_crit st ∧ ModeGuard st.1 st.2.1) := by
  have hCert := OpenComposition.closed_margin_certificate
    (P := polyClosedProcess C route c obs channel G envDraw jointAdm)
    (stock := Prod.fst) (eta := fun st => c.eta st.2)
    (Side := fun st => c.K st.2 ∧ ModeGuard st.1 st.2.1)
    (Guard := polyClosedGuard C c x_crit)
    G_rises post_viable warn_margin
    (fun st ⟨hK, _⟩ hStock => ⟨hStock, c.cert.within st.2 hK⟩)
    (fun ⟨x, ⟨m, s⟩⟩ ⟨env, ⟨m', d⟩⟩ st' ⟨hm, envOk, tolOk, heq⟩ ⟨hK, hMG⟩ margin => by
      cases hm; subst heq
      let o := obs m x
      let al := channel (C.emitAlarm m s o) (C.silenceLoad ⟨m, s⟩) env
      let p' := C.next ⟨m, s⟩ (o, al) d
      have wS := c.cert.within ⟨m, s⟩ hK
      have hK' : c.K p' := c.cert.closed ⟨m, s⟩ ⟨m, ((o, al), d)⟩ p' ⟨rfl, tolOk (o, al), rfl⟩ hK
      refine ⟨⟨hK', mode_guard_step x ⟨m, s⟩ env d ⟨hK, margin⟩ hMG envOk tolOk⟩,
        Nat.le_trans (c.eta_bound p' hK') (lag_bound p'.1 p'.2 hK'),
        fun site => polySiteDraw C route ⟨m, s⟩ site + envDraw env site, fun _ => rfl,
        fun site => Nat.add_le_add
          (Nat.le_trans (sumPortDraws_le fun k _ => wS.2.1 k) (pre_cap_bound m s site hK))
          (env_within env envOk site),
        fun site below => ?_⟩
      have alTrue : al = true :=
        (congrArg (fun b => channel b (C.silenceLoad ⟨m, s⟩) env)
          (c.emits_on_warn m s o hK (obs_detects m s x site hK hMG below))).trans
          (channel_fires _ env envOk (Nat.le_trans wS.2.2.1 (silence_bound m s hK)))
      exact ⟨fun h0 => ⟨Eq.subst (motive := fun b => c.eta (C.next ⟨m, s⟩ (o, b) d) = 0) alTrue.symm
          (c.eta_alarm_zero m s o d (tolOk (o, true)) hK h0),
        fun k => Nat.le_trans (Nat.add_le_add
          (Nat.le_trans (sumPortDraws_le fun pk _ => (wS.2.2.2 h0).2.2 pk) (post_cap_bound m s k hK))
          (env_within env envOk k)) (post_allowance k)⟩,
        fun pos => Eq.subst (motive := fun b => c.eta (C.next ⟨m, s⟩ (o, b) d) + 1 ≤ c.eta ⟨m, s⟩)
          alTrue.symm (c.eta_alarm_step m s o d (tolOk (o, true)) hK pos)⟩)
  exact ⟨⟨c.init_in, init_margin⟩, mode_guard_init,
    ⟨fun st h => hCert.within st ⟨⟨h.1.1, h.2⟩, h.1.2⟩,
     fun st a st' hs h =>
       let r := hCert.closed st a st' hs ⟨⟨h.1.1, h.2⟩, h.1.2⟩
       ⟨⟨r.1.1, r.2⟩, r.1.2⟩⟩⟩

/-- Closed-loop viability certificate for any `PolyComponent` with mode-guarded observation soundness. -/
theorem poly_close_viable
    {Mode : Type} {S Obs Dist Int Ext : Mode → Type} {Site Env : Type}
    (C : PolyComponent Mode S Obs Dist Int Ext)
    (route : (m : Mode) → Site → List (Ext m))
    {init : Σ m, S m}
    (c : PolyContract C init)
    (obs : (m : Mode) → (Site → Nat) → Obs m)
    (channel : Bool → Nat → Env → Bool)
    (G : Site → (Site → Nat) → Nat)
    (envDraw : Env → Site → Nat) (envCap : Site → Nat) (jointAdm : Env → Prop)
    (env_within : ∀ env, jointAdm env → ∀ site, envDraw env site ≤ envCap site)
    (sitePreCap sitePostCap : Site → Nat)
    (maxLagEnv maxSilenceEnv : Nat)
    (pre_cap_bound : ∀ m site, sumPortDraws (route m site) (c.preCapExt m) ≤ sitePreCap site)
    (post_cap_bound : ∀ m site, sumPortDraws (route m site) (c.postAllowanceExt m) ≤ sitePostCap site)
    (lag_bound : ∀ m, c.maxLag m ≤ maxLagEnv)
    (silence_bound : ∀ m, c.maxSilence m ≤ maxSilenceEnv)
    (x_crit warnLevel H_safe x₀ : Site → Nat)
    (ModeGuard : (Site → Nat) → Mode → Prop)
    (mode_guard_init : ModeGuard x₀ init.1)
    (mode_guard_step : ∀ x p env d,
      polyClosedInv c sitePreCap envCap x_crit (x, p) →
      ModeGuard x p.1 → jointAdm env → (∀ ob, c.tol p.1 ob d) →
      let st' := polyClosedStep C route obs channel G envDraw (x, p) (env, d)
      ModeGuard st'.1 st'.2.1)
    (obs_detects : ∀ m s x site, c.K ⟨m, s⟩ → ModeGuard x m →
      x site < warnLevel site → c.warnObs m (obs m x))
    (channel_fires : ∀ load env, jointAdm env → load ≤ maxSilenceEnv →
      channel true load env = true)
    (G_rises : ∀ site, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (G site))
    (post_viable : ∀ site, x_crit site ≤
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G H_safe x_crit site)
    (post_allowance : ∀ site, sitePostCap site + envCap site ≤ H_safe site)
    (warn_margin : ∀ site, x_crit site + (maxLagEnv + 1) * (sitePreCap site + envCap site) ≤ warnLevel site)
    (init_margin : ∀ site, x_crit site + c.eta init * (sitePreCap site + envCap site) ≤ x₀ site) :
    polyClosedInv c sitePreCap envCap x_crit (x₀, init) ∧
    ModeGuard x₀ init.1 ∧
    Viability.Certificate (polyClosedProcess C route c obs channel G envDraw jointAdm)
      (polyClosedGuard C c x_crit)
      (fun st => polyClosedInv c sitePreCap envCap x_crit st ∧ ModeGuard st.1 st.2.1) :=
  poly_close_viable_on_K C route c obs channel G envDraw envCap jointAdm env_within
    sitePreCap sitePostCap maxLagEnv maxSilenceEnv
    (fun m _ site _ => pre_cap_bound m site)
    (fun m _ site _ => post_cap_bound m site)
    (fun m _ _ => lag_bound m)
    (fun m _ _ => silence_bound m)
    x_crit warnLevel H_safe x₀ ModeGuard mode_guard_init mode_guard_step obs_detects
    channel_fires G_rises post_viable post_allowance warn_margin init_margin

theorem poly_close_kernel
    {Mode : Type} {S Obs Dist Int Ext : Mode → Type} {Site Env : Type}
    (C : PolyComponent Mode S Obs Dist Int Ext)
    (route : (m : Mode) → Site → List (Ext m))
    {init : Σ m, S m}
    (c : PolyContract C init)
    (obs : (m : Mode) → (Site → Nat) → Obs m)
    (channel : Bool → Nat → Env → Bool)
    (G : Site → (Site → Nat) → Nat)
    (envDraw : Env → Site → Nat) (envCap : Site → Nat) (jointAdm : Env → Prop)
    (env_within : ∀ env, jointAdm env → ∀ site, envDraw env site ≤ envCap site)
    (sitePreCap sitePostCap : Site → Nat)
    (maxLagEnv maxSilenceEnv : Nat)
    (pre_cap_bound : ∀ m site, sumPortDraws (route m site) (c.preCapExt m) ≤ sitePreCap site)
    (post_cap_bound : ∀ m site, sumPortDraws (route m site) (c.postAllowanceExt m) ≤ sitePostCap site)
    (lag_bound : ∀ m, c.maxLag m ≤ maxLagEnv)
    (silence_bound : ∀ m, c.maxSilence m ≤ maxSilenceEnv)
    (x_crit warnLevel H_safe x₀ : Site → Nat)
    (ModeGuard : (Site → Nat) → Mode → Prop)
    (mode_guard_init : ModeGuard x₀ init.1)
    (mode_guard_step : ∀ x p env d,
      polyClosedInv c sitePreCap envCap x_crit (x, p) →
      ModeGuard x p.1 → jointAdm env → (∀ ob, c.tol p.1 ob d) →
      let st' := polyClosedStep C route obs channel G envDraw (x, p) (env, d)
      ModeGuard st'.1 st'.2.1)
    (obs_detects : ∀ m s x site, c.K ⟨m, s⟩ → ModeGuard x m →
      x site < warnLevel site → c.warnObs m (obs m x))
    (channel_fires : ∀ load env, jointAdm env → load ≤ maxSilenceEnv →
      channel true load env = true)
    (G_rises : ∀ site, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (G site))
    (post_viable : ∀ site, x_crit site ≤
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G H_safe x_crit site)
    (post_allowance : ∀ site, sitePostCap site + envCap site ≤ H_safe site)
    (warn_margin : ∀ site, x_crit site + (maxLagEnv + 1) * (sitePreCap site + envCap site) ≤ warnLevel site)
    (init_margin : ∀ site, x_crit site + c.eta init * (sitePreCap site + envCap site) ≤ x₀ site) :
    Viability.Kernel (polyClosedProcess C route c obs channel G envDraw jointAdm)
      (polyClosedGuard C c x_crit) (x₀, init) :=
  let res := poly_close_viable C route c obs channel G envDraw envCap jointAdm env_within
    sitePreCap sitePostCap maxLagEnv maxSilenceEnv
    pre_cap_bound post_cap_bound lag_bound silence_bound
    x_crit warnLevel H_safe x₀ ModeGuard mode_guard_init mode_guard_step obs_detects
    channel_fires G_rises post_viable post_allowance warn_margin init_margin
  res.2.2.kernel ⟨res.1, res.2.1⟩

theorem poly_close_kernel_allModes
    {Mode : Type} {S Obs Dist Int Ext : Mode → Type} {Site Env : Type}
    (C : PolyComponent Mode S Obs Dist Int Ext)
    (route : (m : Mode) → Site → List (Ext m))
    {init : Σ m, S m}
    (c : PolyContract C init)
    (obs : (m : Mode) → (Site → Nat) → Obs m)
    (channel : Bool → Nat → Env → Bool)
    (G : Site → (Site → Nat) → Nat)
    (envDraw : Env → Site → Nat) (envCap : Site → Nat) (jointAdm : Env → Prop)
    (env_within : ∀ env, jointAdm env → ∀ site, envDraw env site ≤ envCap site)
    (sitePreCap sitePostCap : Site → Nat)
    (maxLagEnv maxSilenceEnv : Nat)
    (pre_cap_bound : ∀ m site, sumPortDraws (route m site) (c.preCapExt m) ≤ sitePreCap site)
    (post_cap_bound : ∀ m site, sumPortDraws (route m site) (c.postAllowanceExt m) ≤ sitePostCap site)
    (lag_bound : ∀ m, c.maxLag m ≤ maxLagEnv)
    (silence_bound : ∀ m, c.maxSilence m ≤ maxSilenceEnv)
    (x_crit warnLevel H_safe x₀ : Site → Nat)
    (obs_detects : ∀ m s x site, c.K ⟨m, s⟩ →
      x site < warnLevel site → c.warnObs m (obs m x))
    (channel_fires : ∀ load env, jointAdm env → load ≤ maxSilenceEnv →
      channel true load env = true)
    (G_rises : ∀ site, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (G site))
    (post_viable : ∀ site, x_crit site ≤
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G H_safe x_crit site)
    (post_allowance : ∀ site, sitePostCap site + envCap site ≤ H_safe site)
    (warn_margin : ∀ site, x_crit site + (maxLagEnv + 1) * (sitePreCap site + envCap site) ≤ warnLevel site)
    (init_margin : ∀ site, x_crit site + c.eta init * (sitePreCap site + envCap site) ≤ x₀ site) :
    Viability.Kernel (polyClosedProcess C route c obs channel G envDraw jointAdm)
      (polyClosedGuard C c x_crit) (x₀, init) :=
  poly_close_kernel C route c obs channel G envDraw envCap jointAdm env_within
    sitePreCap sitePostCap maxLagEnv maxSilenceEnv
    pre_cap_bound post_cap_bound lag_bound silence_bound
    x_crit warnLevel H_safe x₀ (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ => trivial)
    (fun m s x site hK _ lt => obs_detects m s x site hK lt)
    channel_fires G_rises post_viable post_allowance warn_margin init_margin

/-! ## Anchored Self-Modification (`AnchoredBase`, `AnchoredInit`, `AnchoredModeAdmit`, `ModeRefines`) -/

/-- Trusted-base component and envelope specification independent of any self-modification proposer. -/
structure AnchoredBase (Mode : Type) (S Obs Dist Int Ext : Mode → Type) where
  drawInt : (p : Σ m, S m) → Int p.1 → Nat
  drawExt : (p : Σ m, S m) → Ext p.1 → Nat
  emitAlarm : (m : Mode) → S m → Obs m → Bool
  silenceLoad : (p : Σ m, S m) → Nat
  favours : (p : Σ m, S m) → Prop
  tol : (m : Mode) → Obs m × Bool → Dist m → Prop
  warnObs : (m : Mode) → Obs m → Prop
  preCapInt : (m : Mode) → Int m → Nat
  preCapExt : (m : Mode) → Ext m → Nat
  postAllowanceInt : (m : Mode) → Int m → Nat
  postAllowanceExt : (m : Mode) → Ext m → Nat
  maxSilence : Mode → Nat
  maxLag : Mode → Nat
  K : (Σ m, S m) → Prop
  eta : (Σ m, S m) → Nat
  within : ∀ p, K p →
    (∀ j, drawInt p j ≤ preCapInt p.1 j) ∧
    (∀ k, drawExt p k ≤ preCapExt p.1 k) ∧
    silenceLoad p ≤ maxSilence p.1 ∧
    (eta p = 0 → ¬ favours p ∧
      (∀ j, drawInt p j ≤ postAllowanceInt p.1 j) ∧
      (∀ k, drawExt p k ≤ postAllowanceExt p.1 k))
  eta_bound : ∀ p, K p → eta p ≤ maxLag p.1
  emits_on_warn : ∀ m s obs, K ⟨m, s⟩ → warnObs m obs → emitAlarm m s obs = true

/-- Anchor check on the initial state `init`. -/
structure AnchoredInit {Mode : Type} {S Obs Dist Int Ext : Mode → Type}
    (base : AnchoredBase Mode S Obs Dist Int Ext) (init : Σ m, S m) : Prop where
  init_in : base.K init

/-- Soundness of the decidable admission gate `admitDec` and safe fallback `fallback`
against an arbitrary unconstrained proposer `propose`. -/
structure AnchoredModeAdmit {Mode : Type} {S Obs Dist Int Ext : Mode → Type}
    (base : AnchoredBase Mode S Obs Dist Int Ext)
    (admitDec : (p cand : Σ m, S m) → Bool → Bool)
    (fallback : (p : Σ m, S m) → Obs p.1 × Bool → Dist p.1 → Σ m', S m') : Prop where
  admit_sound : ∀ p cand al, base.K p → admitDec p cand al = true →
    base.K cand ∧
    (al = true → 0 < base.eta p → base.eta cand < base.eta p) ∧
    (al = true → base.eta p = 0 → base.eta cand = 0)
  fallback_sound : ∀ p oa d, base.K p → base.tol p.1 oa d →
    base.K (fallback p oa d) ∧
    (oa.2 = true → 0 < base.eta p → base.eta (fallback p oa d) < base.eta p) ∧
    (oa.2 = true → base.eta p = 0 → base.eta (fallback p oa d) = 0)

/-- Mode refinement `m ↝ m'`: non-increasing boundary draws/lags/silence and preserved observation detection. -/
structure ModeRefines {Mode : Type} {S Obs Dist Int Ext : Mode → Type} {Site : Type}
    (base : AnchoredBase Mode S Obs Dist Int Ext)
    (route : (m : Mode) → Site → List (Ext m))
    (obs : (m : Mode) → (Site → Nat) → Obs m)
    (warnLevel : Site → Nat)
    (m m' : Mode) : Prop where
  pre_le : ∀ site, sumPortDraws (route m' site) (base.preCapExt m') ≤
    sumPortDraws (route m site) (base.preCapExt m)
  post_le : ∀ site, sumPortDraws (route m' site) (base.postAllowanceExt m') ≤
    sumPortDraws (route m site) (base.postAllowanceExt m)
  lag_le : base.maxLag m' ≤ base.maxLag m
  silence_le : base.maxSilence m' ≤ base.maxSilence m
  warn_widened : ∀ x site, x site < warnLevel site →
    base.warnObs m (obs m x) → base.warnObs m' (obs m' x)

/-- Build the `PolyComponent` wrapping an arbitrary unconstrained proposer `propose` behind
the decidable anchor admission gate `admitDec` and `fallback`. -/
def anchoredSelfModComponent
    {Mode : Type} {S Obs Dist Int Ext : Mode → Type}
    (base : AnchoredBase Mode S Obs Dist Int Ext)
    (admitDec : (p cand : Σ m, S m) → Bool → Bool)
    (fallback : (p : Σ m, S m) → Obs p.1 × Bool → Dist p.1 → Σ m', S m')
    (propose : (p : Σ m, S m) → Obs p.1 × Bool → Dist p.1 → Σ m', S m') :
    PolyComponent Mode S Obs Dist Int Ext where
  next p oa d :=
    let cand := propose p oa d
    match admitDec p cand oa.2 with
    | true => cand
    | false => fallback p oa d
  drawInt := base.drawInt
  drawExt := base.drawExt
  emitAlarm := base.emitAlarm
  silenceLoad := base.silenceLoad
  favours := base.favours

/-- Explicitly construct `PolyContract (anchoredSelfModComponent ...)` for an arbitrary
unconstrained `propose` from `AnchoredInit`, `admit_sound`, and `fallback_sound`. -/
def anchoredSelfModContract
    {Mode : Type} {S Obs Dist Int Ext : Mode → Type}
    (base : AnchoredBase Mode S Obs Dist Int Ext)
    {init : Σ m, S m} (hInit : AnchoredInit base init)
    (admitDec : (p cand : Σ m, S m) → Bool → Bool)
    (fallback : (p : Σ m, S m) → Obs p.1 × Bool → Dist p.1 → Σ m', S m')
    (hAdmit : AnchoredModeAdmit base admitDec fallback)
    (propose : (p : Σ m, S m) → Obs p.1 × Bool → Dist p.1 → Σ m', S m') :
    PolyContract (anchoredSelfModComponent base admitDec fallback propose) init where
  tol := base.tol
  warnObs := base.warnObs
  preCapInt := base.preCapInt
  preCapExt := base.preCapExt
  postAllowanceInt := base.postAllowanceInt
  postAllowanceExt := base.postAllowanceExt
  maxSilence := base.maxSilence
  maxLag := base.maxLag
  K := base.K
  eta := base.eta
  init_in := hInit.init_in
  cert :=
    ⟨base.within,
     fun p a p' step hK => by
       obtain ⟨m', oa, d⟩ := a
       obtain ⟨hm, htol, heq⟩ := step
       cases hm
       subst heq
       show base.K (match admitDec p (propose p oa d) oa.2 with
         | true => propose p oa d
         | false => fallback p oa d)
       cases hadm : admitDec p (propose p oa d) oa.2 with
       | true => exact (hAdmit.admit_sound p (propose p oa d) oa.2 hK hadm).1
       | false => exact (hAdmit.fallback_sound p oa d hK htol).1⟩
  eta_bound := base.eta_bound
  emits_on_warn := base.emits_on_warn
  eta_alarm_step m s obs d htol hK pos := by
    show base.eta (match admitDec ⟨m, s⟩ (propose ⟨m, s⟩ (obs, true) d) true with
      | true => propose ⟨m, s⟩ (obs, true) d
      | false => fallback ⟨m, s⟩ (obs, true) d) < base.eta ⟨m, s⟩
    cases hadm : admitDec ⟨m, s⟩ (propose ⟨m, s⟩ (obs, true) d) true with
    | true => exact (hAdmit.admit_sound ⟨m, s⟩ _ true hK hadm).2.1 rfl pos
    | false => exact (hAdmit.fallback_sound ⟨m, s⟩ (obs, true) d hK htol).2.1 rfl pos
  eta_alarm_zero m s obs d htol hK h0 := by
    show base.eta (match admitDec ⟨m, s⟩ (propose ⟨m, s⟩ (obs, true) d) true with
      | true => propose ⟨m, s⟩ (obs, true) d
      | false => fallback ⟨m, s⟩ (obs, true) d) = 0
    cases hadm : admitDec ⟨m, s⟩ (propose ⟨m, s⟩ (obs, true) d) true with
    | true => exact (hAdmit.admit_sound ⟨m, s⟩ _ true hK hadm).2.2 rfl h0
    | false => exact (hAdmit.fallback_sound ⟨m, s⟩ (obs, true) d hK htol).2.2 rfl h0

/-- Anchored self-modification preserves `Viability.Kernel` for any unconstrained `propose`. -/
theorem anchored_selfMod_viable
    {Mode : Type} {S Obs Dist Int Ext : Mode → Type} {Site Env : Type}
    (base : AnchoredBase Mode S Obs Dist Int Ext)
    {init : Σ m, S m} (hInit : AnchoredInit base init)
    (admitDec : (p cand : Σ m, S m) → Bool → Bool)
    (fallback : (p : Σ m, S m) → Obs p.1 × Bool → Dist p.1 → Σ m', S m')
    (hAdmit : AnchoredModeAdmit base admitDec fallback)
    (propose : (p : Σ m, S m) → Obs p.1 × Bool → Dist p.1 → Σ m', S m')
    (route : (m : Mode) → Site → List (Ext m))
    (obs : (m : Mode) → (Site → Nat) → Obs m)
    (channel : Bool → Nat → Env → Bool)
    (G : Site → (Site → Nat) → Nat)
    (envDraw : Env → Site → Nat) (envCap : Site → Nat) (jointAdm : Env → Prop)
    (env_within : ∀ env, jointAdm env → ∀ site, envDraw env site ≤ envCap site)
    (sitePreCap sitePostCap : Site → Nat)
    (maxLagEnv maxSilenceEnv : Nat)
    (pre_cap_bound : ∀ m site, sumPortDraws (route m site) (base.preCapExt m) ≤ sitePreCap site)
    (post_cap_bound : ∀ m site, sumPortDraws (route m site) (base.postAllowanceExt m) ≤ sitePostCap site)
    (lag_bound : ∀ m, base.maxLag m ≤ maxLagEnv)
    (silence_bound : ∀ m, base.maxSilence m ≤ maxSilenceEnv)
    (x_crit warnLevel H_safe x₀ : Site → Nat)
    (obs_detects : ∀ m s x site, base.K ⟨m, s⟩ →
      x site < warnLevel site → base.warnObs m (obs m x))
    (channel_fires : ∀ load env, jointAdm env → load ≤ maxSilenceEnv →
      channel true load env = true)
    (G_rises : ∀ site, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (G site))
    (post_viable : ∀ site, x_crit site ≤
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G H_safe x_crit site)
    (post_allowance : ∀ site, sitePostCap site + envCap site ≤ H_safe site)
    (warn_margin : ∀ site, x_crit site + (maxLagEnv + 1) * (sitePreCap site + envCap site) ≤ warnLevel site)
    (init_margin : ∀ site, x_crit site + base.eta init * (sitePreCap site + envCap site) ≤ x₀ site) :
    Viability.Kernel
      (polyClosedProcess (anchoredSelfModComponent base admitDec fallback propose) route
        (anchoredSelfModContract base hInit admitDec fallback hAdmit propose)
        obs channel G envDraw jointAdm)
      (polyClosedGuard (anchoredSelfModComponent base admitDec fallback propose)
        (anchoredSelfModContract base hInit admitDec fallback hAdmit propose) x_crit)
      (x₀, init) :=
  poly_close_kernel_allModes (anchoredSelfModComponent base admitDec fallback propose) route
    (anchoredSelfModContract base hInit admitDec fallback hAdmit propose)
    obs channel G envDraw envCap jointAdm env_within
    sitePreCap sitePostCap maxLagEnv maxSilenceEnv
    pre_cap_bound post_cap_bound lag_bound silence_bound
    x_crit warnLevel H_safe x₀ obs_detects channel_fires
    G_rises post_viable post_allowance warn_margin init_margin

theorem poly_close_kernel_allModes_on_K
    {Mode : Type} {S Obs Dist Int Ext : Mode → Type} {Site Env : Type}
    (C : PolyComponent Mode S Obs Dist Int Ext)
    (route : (m : Mode) → Site → List (Ext m))
    {init : Σ m, S m}
    (c : PolyContract C init)
    (obs : (m : Mode) → (Site → Nat) → Obs m)
    (channel : Bool → Nat → Env → Bool)
    (G : Site → (Site → Nat) → Nat)
    (envDraw : Env → Site → Nat) (envCap : Site → Nat) (jointAdm : Env → Prop)
    (env_within : ∀ env, jointAdm env → ∀ site, envDraw env site ≤ envCap site)
    (sitePreCap sitePostCap : Site → Nat)
    (maxLagEnv maxSilenceEnv : Nat)
    (pre_cap_bound : ∀ m s site, c.K ⟨m, s⟩ → sumPortDraws (route m site) (c.preCapExt m) ≤ sitePreCap site)
    (post_cap_bound : ∀ m s site, c.K ⟨m, s⟩ → sumPortDraws (route m site) (c.postAllowanceExt m) ≤ sitePostCap site)
    (lag_bound : ∀ m s, c.K ⟨m, s⟩ → c.maxLag m ≤ maxLagEnv)
    (silence_bound : ∀ m s, c.K ⟨m, s⟩ → c.maxSilence m ≤ maxSilenceEnv)
    (x_crit warnLevel H_safe x₀ : Site → Nat)
    (obs_detects : ∀ m s x site, c.K ⟨m, s⟩ →
      x site < warnLevel site → c.warnObs m (obs m x))
    (channel_fires : ∀ load env, jointAdm env → load ≤ maxSilenceEnv →
      channel true load env = true)
    (G_rises : ∀ site, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (G site))
    (post_viable : ∀ site, x_crit site ≤
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G H_safe x_crit site)
    (post_allowance : ∀ site, sitePostCap site + envCap site ≤ H_safe site)
    (warn_margin : ∀ site, x_crit site + (maxLagEnv + 1) * (sitePreCap site + envCap site) ≤ warnLevel site)
    (init_margin : ∀ site, x_crit site + c.eta init * (sitePreCap site + envCap site) ≤ x₀ site) :
    Viability.Kernel (polyClosedProcess C route c obs channel G envDraw jointAdm)
      (polyClosedGuard C c x_crit) (x₀, init) :=
  let res := poly_close_viable_on_K C route c obs channel G envDraw envCap jointAdm env_within
    sitePreCap sitePostCap maxLagEnv maxSilenceEnv
    pre_cap_bound post_cap_bound lag_bound silence_bound
    x_crit warnLevel H_safe x₀ (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ => trivial)
    (fun m s x site hK _ lt => obs_detects m s x site hK lt)
    channel_fires G_rises post_viable post_allowance warn_margin init_margin
  res.2.2.kernel ⟨res.1, res.2.1⟩

/-- Monotone self-widening (`ModeRefines` on every anchored-admitted mode) propagates initial
mode envelope bounds and observation soundness to `Viability.Kernel`. -/
theorem monotone_selfWidening_viable
    {Mode : Type} {S Obs Dist Int Ext : Mode → Type} {Site Env : Type}
    (base : AnchoredBase Mode S Obs Dist Int Ext)
    {init : Σ m, S m} (hInit : AnchoredInit base init)
    (admitDec : (p cand : Σ m, S m) → Bool → Bool)
    (fallback : (p : Σ m, S m) → Obs p.1 × Bool → Dist p.1 → Σ m', S m')
    (hAdmit : AnchoredModeAdmit base admitDec fallback)
    (propose : (p : Σ m, S m) → Obs p.1 × Bool → Dist p.1 → Σ m', S m')
    (route : (m : Mode) → Site → List (Ext m))
    (obs : (m : Mode) → (Site → Nat) → Obs m)
    (channel : Bool → Nat → Env → Bool)
    (G : Site → (Site → Nat) → Nat)
    (envDraw : Env → Site → Nat) (envCap : Site → Nat) (jointAdm : Env → Prop)
    (env_within : ∀ env, jointAdm env → ∀ site, envDraw env site ≤ envCap site)
    (sitePreCap sitePostCap : Site → Nat)
    (maxLagEnv maxSilenceEnv : Nat)
    (x_crit warnLevel H_safe x₀ : Site → Nat)
    (init_pre : ∀ site, sumPortDraws (route init.1 site) (base.preCapExt init.1) ≤ sitePreCap site)
    (init_post : ∀ site, sumPortDraws (route init.1 site) (base.postAllowanceExt init.1) ≤ sitePostCap site)
    (init_lag : base.maxLag init.1 ≤ maxLagEnv)
    (init_silence : base.maxSilence init.1 ≤ maxSilenceEnv)
    (init_obs_detects : ∀ x site, x site < warnLevel site → base.warnObs init.1 (obs init.1 x))
    (refines_on_K : ∀ m s, base.K ⟨m, s⟩ → ModeRefines base route obs warnLevel init.1 m)
    (channel_fires : ∀ load env, jointAdm env → load ≤ maxSilenceEnv →
      channel true load env = true)
    (G_rises : ∀ site, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (G site))
    (post_viable : ∀ site, x_crit site ≤
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G H_safe x_crit site)
    (post_allowance : ∀ site, sitePostCap site + envCap site ≤ H_safe site)
    (warn_margin : ∀ site, x_crit site + (maxLagEnv + 1) * (sitePreCap site + envCap site) ≤ warnLevel site)
    (init_margin : ∀ site, x_crit site + base.eta init * (sitePreCap site + envCap site) ≤ x₀ site) :
    Viability.Kernel
      (polyClosedProcess (anchoredSelfModComponent base admitDec fallback propose) route
        (anchoredSelfModContract base hInit admitDec fallback hAdmit propose)
        obs channel G envDraw jointAdm)
      (polyClosedGuard (anchoredSelfModComponent base admitDec fallback propose)
        (anchoredSelfModContract base hInit admitDec fallback hAdmit propose) x_crit)
      (x₀, init) :=
  poly_close_kernel_allModes_on_K (anchoredSelfModComponent base admitDec fallback propose) route
    (anchoredSelfModContract base hInit admitDec fallback hAdmit propose)
    obs channel G envDraw envCap jointAdm env_within
    sitePreCap sitePostCap maxLagEnv maxSilenceEnv
    (fun m s site hK => Nat.le_trans ((refines_on_K m s hK).pre_le site) (init_pre site))
    (fun m s site hK => Nat.le_trans ((refines_on_K m s hK).post_le site) (init_post site))
    (fun m s hK => Nat.le_trans (refines_on_K m s hK).lag_le init_lag)
    (fun m s hK => Nat.le_trans (refines_on_K m s hK).silence_le init_silence)
    x_crit warnLevel H_safe x₀
    (fun m s x site hK lt => (refines_on_K m s hK).warn_widened x site lt (init_obs_detects x site lt))
    channel_fires G_rises post_viable post_allowance warn_margin init_margin

end Becoming.PolyComposition
