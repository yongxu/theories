import Becoming.Kernel.Modal
import Becoming.Transmission
import Becoming.World
import Becoming.WhatLasts
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence

/-!
# Item 9: Carrying & Metabolic Coupling Conditions for Descendant Dependence on Giver-Drawn Conditions

Closes the remaining open formal part of `08-METHOD.md` Item 9 (*"why a descendant comes to depend
on what its giver drew on"*):

1. **Carrying & metabolic coupling mechanism (`MetabolicCoupling`):**
   - Models the structural link between a giver `g` at step `t` and a descendant `x` at step
     `t + 1`:
     - `carriesScaffold t g x`: a conserved transfer from `g` to `x` embeds a structural template
       (`0 < L.give t g x` at descent);
     - `embedChannel t g c`: whenever `g` draws on `c` at `t` (`W.draws t g c`) and carries a
       scaffold to `x`, `x` receives the uptake channel (`CarryGate`);
     - `selfSynthesizes t x c`: `x` possesses an internal synthesis bypass for `c`;
     - `MetabolicLockIn`: whenever `x` inherits `CarryGate` from `g` for `c` and lacks an
       internal synthesis bypass (`¬ selfSynthesizes (t + 1) x c`), `W.requires (t + 1) x c` holds.
     - `ClosedCarrying`: every requirement of a coming-to-stand descendant `x` arises exclusively
       from a carried pathway fed by a giver's drawing (no exogenous niche capture).
2. **Positive exact characterizations:**
   - `descendant_depends_on_giver_drawn_of_coupling`: if `g` draws on `c`, transfers a coupled
     carrying pathway to `x`, and `x` lacks a synthesis bypass, then `W.requires (t + 1) x c` holds.
   - `dependsOnDrawn_of_closed_carrying_pathway`: under `ClosedCarrying`, `L.DependsOnDrawn W c`
     follows, directly unlocking `Becoming.Flow.inherits_of_drawn` and
     `Becoming.World.transmitting_of_drawn` (joining metabolic coupling to `World.Transmitting`).
   - `descendant_requires_giver_drawn_iff`: exact biconditional under faithful metabolic lock-in
     and `ClosedCarrying` at a descent `(t, x, g)`.
   - `multi_gen_coupling_preserves_dependence`: over an `n`-step `DescentChain` with active
     carrying coupling and no bypass, the `n`-th descendant still depends on the founder's drawn
     condition `c`.
3. **Sharp decoupling counterexample walls (`DecouplingWalls`), `验 ⊭`, & `独 ⊭`:**
   - **Wall 9A (`metabolic_bypass_decouples_wall`):** `g` draws on `c` and transfers to `x`, yet `x`
     synthesizes `c` internally (`selfSynthesizes = true`) and `¬ W.requires (t + 1) x c`.
   - **Wall 9B (`exogenous_niche_breaks_dependsOnDrawn_wall`):** `x` requires an exogenous
     condition `c₂` that `g` never drew on, breaking `L.DependsOnDrawn W c₂` and `L.Inherits W c₂`.
   - **Wall 9C (`uncoupled_transfer_wall`):** `g` draws on `c` for its own maintenance without
     embedding `c` into the transferred scaffold (`¬ carriesScaffold`), leaving `¬ W.requires (t + 1) x c`.
   - **Wall 9D (`forms_anew_from_drawing_without_giver_dependence_wall`):** `g` draws on `c`
     without depending on `c` (`¬ W.requires t g c`), yet `x` inherits the pathway and forms a new
     dependence (`W.FormsAnewAt t x g c`) directly matching `Becoming.Transmission`.
   - **Wall 9E (`item9_finite_prefix_cannot_certify_no_bypass`):** `验 ⊭` via `agree_refutes_exact_classifier`.
   - **Wall 9F (`item9_coupling_cannot_entail_normative`):** `独 ⊭` via `Independent.cannot_entail`.

All declarations are strictly `0`-axiom (`[]`), `Init`-only (`mathlib: false`), with zero `sorry`.
-/

namespace RemainingFormalClosures

namespace Item9DescendantCoupling

open Becoming
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence

section MetabolicCouplingCore

variable {X : Type}

set_option genInjectivity false in
/-- Structural carrying & metabolic coupling profile over a `Web X X` and `Flow X X`. -/
structure MetabolicCoupling (W : Web X X) (L : Flow X X) where
  carriesScaffold : Nat → X → X → Prop
  embedChannel : Nat → X → X → Prop
  selfSynthesizes : Nat → X → X → Prop
  scaffoldTransfer : ∀ t g x, carriesScaffold t g x → 0 < L.give t g x
  channelCouples : ∀ t g x c, carriesScaffold t g x → W.draws t g c → embedChannel t g c
  metabolicLockIn : ∀ t g x c,
    carriesScaffold t g x → embedChannel t g c → ¬ selfSynthesizes (t + 1) x c →
    W.requires (t + 1) x c

/-- Condition that every requirement of a coming-to-stand descendant `x` at `t + 1` originates
from a carried pathway whose giver drew on `c` (no exogenous niche capture). -/
def ClosedCarrying (W : Web X X) (L : Flow X X) (M : MetabolicCoupling W L) (c : X) : Prop :=
  ∀ t x g, L.DescendsAt W t x g → W.requires (t + 1) x c →
    M.carriesScaffold t g x ∧ W.draws t g c ∧ ¬ M.selfSynthesizes (t + 1) x c

/-- **Forward necessity (`descendant_depends_on_giver_drawn_of_coupling`):**
Whenever a giver `g` draws on `c` at step `t`, transfers a carrying scaffold to descendant `x`,
and `x` has no internal bypass (`¬ M.selfSynthesizes (t + 1) x c`), `x` necessarily comes to
depend on `c` at `t + 1` (`W.requires (t + 1) x c`). -/
theorem descendant_depends_on_giver_drawn_of_coupling {W : Web X X} {L : Flow X X}
    (M : MetabolicCoupling W L) {t : Nat} {g x c : X}
    (hCarries : M.carriesScaffold t g x)
    (hDraws : W.draws t g c)
    (hNoBypass : ¬ M.selfSynthesizes (t + 1) x c) :
    W.requires (t + 1) x c :=
  M.metabolicLockIn t g x c hCarries (M.channelCouples t g x c hCarries hDraws) hNoBypass

/-- **Derivation of `DependsOnDrawn` (`dependsOnDrawn_of_closed_carrying_pathway`):**
Under `ClosedCarrying W L M c`, `L.DependsOnDrawn W c` holds across all descents. -/
theorem dependsOnDrawn_of_closed_carrying_pathway {W : Web X X} {L : Flow X X}
    (M : MetabolicCoupling W L) {c : X} (hClosed : ClosedCarrying W L M c) :
    L.DependsOnDrawn W c :=
  fun t x g hDesc hReq => (hClosed t x g hDesc hReq).2.1

/-- **Bridge into `Becoming.Transmission` (`inherits_of_closed_carrying`):**
Combined with `W.DrawingDepends c`, `ClosedCarrying` derives `L.Inherits W c`. -/
theorem inherits_of_closed_carrying {W : Web X X} {L : Flow X X}
    (M : MetabolicCoupling W L) {c : X}
    (hClosed : ClosedCarrying W L M c) (hLink : W.DrawingDepends c) :
    L.Inherits W c :=
  Flow.inherits_of_drawn (dependsOnDrawn_of_closed_carrying_pathway M hClosed) hLink

/-- **Bridge into `World.Transmitting` (`world_transmitting_of_closed_carrying`):**
In a finite world meeting the seven other premises, `ClosedCarrying` + `DrawingDepends` derives
`w.Transmitting`. -/
theorem world_transmitting_of_closed_carrying {w : World}
    (M : MetabolicCoupling w.web w.flow)
    (finite : w.Finite) (balanced : w.Balanced)
    (dissipative : w.Dissipative) (embodied : w.Embodied) (dependent : w.Dependent)
    (hClosed : ∀ c, ClosedCarrying w.web w.flow M c)
    (hLink : ∀ c, w.web.DrawingDepends c) :
    w.Transmitting :=
  World.transmitting_of_drawn finite balanced dissipative embodied dependent
    (fun c => dependsOnDrawn_of_closed_carrying_pathway M (hClosed c)) hLink

/-- **Exact biconditional at a descent (`descendant_requires_giver_drawn_iff`):**
At any descent `L.DescendsAt W t x g` under `ClosedCarrying W L M c`, the descendant depends on `c`
at `t + 1` **if and only if** `M` carries the scaffold from `g`, `g` drew on `c`, and `x` lacks a
synthesis bypass for `c`. -/
theorem descendant_requires_giver_drawn_iff {W : Web X X} {L : Flow X X}
    (M : MetabolicCoupling W L) {t : Nat} {x g c : X}
    (hDesc : L.DescendsAt W t x g) (hClosed : ClosedCarrying W L M c) :
    W.requires (t + 1) x c ↔
      (M.carriesScaffold t g x ∧ W.draws t g c ∧ ¬ M.selfSynthesizes (t + 1) x c) :=
  ⟨fun hReq => hClosed t x g hDesc hReq,
   fun ⟨hCarries, hDraws, hNoBypass⟩ =>
     descendant_depends_on_giver_drawn_of_coupling M hCarries hDraws hNoBypass⟩

/-- **Multi-generation transitive coupling (`multi_gen_coupling_preserves_dependence`):**
Over an `n`-step descent chain with active carrying coupling and no bypass, where every active
requirement feeds back into drawing, the `k`-th descendant depends on the founder's drawn `c`. -/
theorem multi_gen_coupling_preserves_dependence {W : Web X X} {L : Flow X X}
    (M : MetabolicCoupling W L) (c : X) (lineage : Nat → X) (t₀ : Nat)
    (hDrawingOnReq : ∀ t x, W.requires t x c → W.draws t x c)
    (hChainCarries : ∀ k, M.carriesScaffold (t₀ + k) (lineage k) (lineage (k + 1)))
    (hNoBypass : ∀ k, ¬ M.selfSynthesizes (t₀ + k + 1) (lineage (k + 1)) c)
    (hFounderDraws : W.draws t₀ (lineage 0) c) :
    ∀ k, W.requires (t₀ + k + 1) (lineage (k + 1)) c := by
  intro k
  induction k with
  | zero =>
    exact descendant_depends_on_giver_drawn_of_coupling M
      (hChainCarries 0) hFounderDraws (hNoBypass 0)
  | succ m ih =>
    have hDrawsPrev : W.draws (t₀ + (m + 1)) (lineage (m + 1)) c :=
      hDrawingOnReq (t₀ + (m + 1)) (lineage (m + 1)) ih
    exact descendant_depends_on_giver_drawn_of_coupling M
      (hChainCarries (m + 1)) hDrawsPrev (hNoBypass (m + 1))

end MetabolicCouplingCore

/-! ## Sharp Decoupling Counterexample Walls -/

namespace DecouplingWalls

set_option genInjectivity false in
inductive Rel | giver | child | condA | condB

def baseFlow : Flow Rel Rel where
  present _ := [.giver, .child]
  take _ a b := match a with
    | .giver => match b with | .condA => 1 | .giver => 0 | .child => 0 | .condB => 0
    | .child => 0
    | .condA => 0
    | .condB => 0
  give _ a b := match a with
    | .giver => match b with | .child => 1 | .giver => 0 | .condA => 0 | .condB => 0
    | .child => 0
    | .condA => 0
    | .condB => 0

def bypassWeb : Web Rel Rel where
  level _ _ := 1
  active _
    | .giver => True
    | .child => True
    | .condA => False
    | .condB => False
  requires _ _ _ := False
  need _ _ _ := 0
  draws _ a b := match a with
    | .giver => match b with | .condA => True | .giver => False | .child => False | .condB => False
    | .child => False
    | .condA => False
    | .condB => False

def bypassCoupling : MetabolicCoupling bypassWeb baseFlow where
  carriesScaffold _ g x := g = .giver ∧ x = .child
  embedChannel _ g c := g = .giver ∧ c = .condA
  selfSynthesizes _ x c := x = .child ∧ c = .condA
  scaffoldTransfer _ _ _ h := by cases h.1; cases h.2; exact Nat.zero_lt_one
  channelCouples _ _ _ c hCar hDraw := by
    cases hCar.1
    cases c with
    | condA => exact ⟨rfl, rfl⟩
    | giver => exact False.elim hDraw
    | child => exact False.elim hDraw
    | condB => exact False.elim hDraw
  metabolicLockIn _ _ _ _ hCar hEmb hNoByp :=
    False.elim (hNoByp ⟨hCar.2, hEmb.2⟩)

set_option genInjectivity false in
structure BypassWallWitness : Prop where
  carries : bypassCoupling.carriesScaffold 0 .giver .child
  draws : bypassWeb.draws 0 .giver .condA
  synthesizes : bypassCoupling.selfSynthesizes 1 .child .condA
  notRequires : ¬ bypassWeb.requires 1 .child .condA

/-- **Wall 9A (`metabolic_bypass_decouples_wall`):**
`giver` draws on `.condA` and carries the scaffold to `child`, yet `child` synthesizes `.condA`
internally (`selfSynthesizes`), so `¬ bypassWeb.requires 1 .child .condA`. -/
theorem metabolic_bypass_decouples_wall : BypassWallWitness :=
  ⟨⟨rfl, rfl⟩, trivial, ⟨rfl, rfl⟩, fun h => h⟩

def exoWeb : Web Rel Rel where
  level t
    | .child => t
    | .giver => 1
    | .condA => 1
    | .condB => 1
  active t
    | .giver => True
    | .child => 0 < t
    | .condA => False
    | .condB => False
  requires t a b := match a with
    | .child => match b with | .condB => 0 < t | .giver => False | .child => False | .condA => False
    | .giver => False
    | .condA => False
    | .condB => False
  need _ _ _ := 0
  draws _ a b := match a with
    | .giver => match b with | .condA => True | .giver => False | .child => False | .condB => False
    | .child => False
    | .condA => False
    | .condB => False

set_option genInjectivity false in
structure ExoNicheWitness : Prop where
  descends : baseFlow.DescendsAt exoWeb 0 .child .giver
  requiresExo : exoWeb.requires 1 .child .condB
  giverUndrawn : ¬ exoWeb.draws 0 .giver .condB
  notDependsOnDrawn : ¬ baseFlow.DependsOnDrawn exoWeb .condB
  notInherits : ¬ baseFlow.Inherits exoWeb .condB

/-- **Wall 9B (`exogenous_niche_breaks_dependsOnDrawn_wall`):**
`child` comes to stand at step `1` with an exogenous requirement `.condB` that `giver` never
drew on (`¬ exoWeb.draws 0 .giver .condB`), refuting `baseFlow.DependsOnDrawn exoWeb .condB` and
`baseFlow.Inherits exoWeb .condB`. -/
theorem exogenous_niche_breaks_dependsOnDrawn_wall : ExoNicheWitness := by
  have hDesc : baseFlow.DescendsAt exoWeb 0 .child .giver :=
    ⟨List.Mem.head _, Nat.zero_lt_one, ⟨Nat.not_lt_zero 0, Nat.zero_lt_one⟩⟩
  refine ⟨hDesc, Nat.zero_lt_one, fun h => h, ?_, ?_⟩
  · intro hDep
    exact hDep 0 .child .giver hDesc Nat.zero_lt_one
  · intro hInh
    exact hInh 0 .child .giver hDesc Nat.zero_lt_one

def uncoupledFlow : Flow Rel Rel where
  present _ := [.giver, .child]
  take _ a b := match a with
    | .giver => match b with | .condA => 1 | .giver => 0 | .child => 0 | .condB => 0
    | .child => 0
    | .condA => 0
    | .condB => 0
  give _ _ _ := 0

def uncoupledCoupling : MetabolicCoupling bypassWeb uncoupledFlow where
  carriesScaffold _ _ _ := False
  embedChannel _ _ _ := False
  selfSynthesizes _ _ _ := False
  scaffoldTransfer _ _ _ h := False.elim h
  channelCouples _ _ _ _ h _ := False.elim h
  metabolicLockIn _ _ _ _ h _ _ := False.elim h

/-- **Wall 9C (`uncoupled_transfer_wall`):**
`giver` draws on `.condA` solely for itself without carrying a scaffold (`¬ carriesScaffold`),
leaving `¬ bypassWeb.requires 1 .child .condA`. -/
theorem uncoupled_transfer_wall :
    bypassWeb.draws 0 .giver .condA ∧
    ¬ uncoupledCoupling.carriesScaffold 0 .giver .child ∧
    ¬ bypassWeb.requires 1 .child .condA :=
  ⟨trivial, fun h => h, fun h => h⟩

def anewWeb : Web Rel Rel where
  level t
    | .child => t
    | .giver => 1
    | .condA => 1
    | .condB => 1
  active t
    | .giver => True
    | .child => 0 < t
    | .condA => False
    | .condB => False
  requires t a b := match a with
    | .child => match b with | .condA => 0 < t | .giver => False | .child => False | .condB => False
    | .giver => False
    | .condA => False
    | .condB => False
  need _ _ _ := 0
  draws _ a b := match a with
    | .giver => match b with | .condA => True | .giver => False | .child => False | .condB => False
    | .child => False
    | .condA => False
    | .condB => False

def anewCoupling : MetabolicCoupling anewWeb baseFlow where
  carriesScaffold _ g x := g = .giver ∧ x = .child
  embedChannel _ g c := g = .giver ∧ c = .condA
  selfSynthesizes _ _ _ := False
  scaffoldTransfer _ _ _ h := by cases h.1; cases h.2; exact Nat.zero_lt_one
  channelCouples _ _ _ c hCar hDraw := by
    cases hCar.1
    cases c with
    | condA => exact ⟨rfl, rfl⟩
    | giver => exact False.elim hDraw
    | child => exact False.elim hDraw
    | condB => exact False.elim hDraw
  metabolicLockIn t _ x c hCar hEmb _ := by
    cases hCar.2; cases hEmb.2; exact Nat.zero_lt_succ t

set_option genInjectivity false in
structure FormsAnewWitness : Prop where
  giverDraws : anewWeb.draws 0 .giver .condA
  giverNotReq : ¬ anewWeb.requires 0 .giver .condA
  childFormsAnew : anewWeb.FormsAnewAt 0 .child .giver .condA
  notInherits : ¬ baseFlow.Inherits anewWeb .condA

/-- **Wall 9D (`forms_anew_from_drawing_without_giver_dependence_wall`):**
Connects directly to `Becoming.Transmission`: `giver` draws on `.condA` WITHOUT depending on
`.condA` (`¬ anewWeb.requires 0 .giver .condA`), yet `anewCoupling` induces `FormsAnewAt` in
`child` (`anewWeb.requires 1 .child .condA`). -/
theorem forms_anew_from_drawing_without_giver_dependence_wall : FormsAnewWitness := by
  have hDesc : baseFlow.DescendsAt anewWeb 0 .child .giver :=
    ⟨List.Mem.head _, Nat.zero_lt_one, ⟨Nat.not_lt_zero 0, Nat.zero_lt_one⟩⟩
  refine ⟨trivial, fun h => h, ⟨Nat.zero_lt_one, fun h => h⟩, ?_⟩
  intro hInh
  exact hInh 0 .child .giver hDesc Nat.zero_lt_one

end DecouplingWalls

/-- Finite prefix extractor for metabolic-coupling monitoring. -/
def couplingPrefix : Nat → (Nat → Bool) → List Bool
  | 0, _ => []
  | n + 1, tr => tr 0 :: couplingPrefix n (fun k => tr (k + 1))

def delayedBypassTrace (T : Nat) : Nat → Bool :=
  fun n => Nat.ble (n + 1) T

theorem couplingPrefix_delayed_eq (T : Nat) :
    couplingPrefix T (fun _ => true) = couplingPrefix T (delayedBypassTrace T) := by
  induction T with
  | zero => rfl
  | succ k ih =>
    have hHead : delayedBypassTrace (k + 1) 0 = true := rfl
    have hTail : (fun m => delayedBypassTrace (k + 1) (m + 1)) = delayedBypassTrace k := rfl
    show true :: couplingPrefix k (fun _ => true) =
      delayedBypassTrace (k + 1) 0 :: couplingPrefix k (fun m => delayedBypassTrace (k + 1) (m + 1))
    rw [hHead, hTail, ih]

theorem delayedBypassTrace_at_self (T : Nat) :
    delayedBypassTrace T T = false := by
  induction T with
  | zero => rfl
  | succ k ih => exact ih

/-- **Model-World Boundary (`验 ⊭`) for Item 9:**
Observing faithful metabolic lock-in over `T` finite generations cannot certify that no future
descendant evolves an internal bypass (`agree_refutes_exact_classifier`). -/
theorem item9_finite_prefix_cannot_certify_no_bypass (T : Nat)
    (cert : (Nat → Bool) → Prop)
    (hClosed : Closed (fun a b => couplingPrefix T a = couplingPrefix T b) cert) :
    ¬ ((∀ tr, (∀ n, tr n = true) → cert tr) ∧ (∀ tr, cert tr → (∀ n, tr n = true))) :=
  (agree_refutes_exact_classifier (Agree := fun a b => couplingPrefix T a = couplingPrefix T b)
    (TailProp := fun tr => ∀ n, tr n = true)
    (couplingPrefix_delayed_eq T)
    (fun _ => rfl)
    (fun hAll => Bool.noConfusion ((delayedBypassTrace_at_self T).symm.trans (hAll T)))
    cert hClosed).2.2

/-- **Evaluative Boundary (`独 ⊭`) for Item 9:**
Whether a descendant depends on its giver's drawn condition via metabolic coupling never entails
any normative evaluation (`Independent.cannot_entail`). -/
theorem item9_coupling_cannot_entail_normative {D V : Type}
    (couplingLaw : D → V → Prop) (ind : Independent couplingLaw)
    {Target : V → Prop} {d : D} {v : V} (holds : couplingLaw d v)
    {v₀ : V} (fails : ¬ Target v₀) :
    ¬ (∀ d' v', couplingLaw d' v' → Target v') :=
  ind.cannot_entail holds fails

end Item9DescendantCoupling

end RemainingFormalClosures
