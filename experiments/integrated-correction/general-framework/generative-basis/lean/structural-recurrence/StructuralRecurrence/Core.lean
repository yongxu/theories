import Becoming.Grammar
import Becoming.Arising
import Becoming.Continuation
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall

/-!
# StructuralRecurrence.Core — Cross-Carrier Recurrence, Coupled Renewal/Drawdown, and Firewalls (`L1`, `0` axioms)

AI-written (Row `SR1`, 6 December 2026). Pure `0`-axiom, `Init`-only core module extending the
`Becoming` relational spine without axioms, `propext`, `Classical.choice`, or `Quot.sound`.

Formalizes exact dynamical boundaries (keeping all philosophical/traditional terms in the Common Ground
layer):
1. **Grammar bridges (`«生»`, `«异»`, `«生生»`, `«位核»`):**
   - `shengsheng_yields_recurring_arising` unfolds `Becoming.«生生»` via `Becoming.«生生之展»`.
   - `seat_core_preserves_arising_and_ceasing` calls `Becoming.«位同则生亡同»` on two-way core seats.
   - `different_lives_via_yi` exposes `Becoming.«异»` as continuation within a coarser class while a
     finer class distinguishes occurrences.
2. **Cross-carrier structural recurrence (`ClassArises`, `ClassUnceasing`, `DiverseReinstantiation`):**
   - Captures an invariant structural class `cls : F → S` re-arising across potentially distinct
     carriers and distinct contingent contexts `ctx : Nat → F → Ctx` (`ctx t₁ f₁ ≠ ctx t₂ f₂`).
3. **Direct proof-term joins to `Becoming.Arising` & `Becoming.Continuation`:**
   - `classUnceasing_needs_renewal`, `classUnceasing_needs_activeRenewer`,
     `dissipation_ends_classUnceasing`, `diverseReinstantiation_needs_renewal`,
     `classUnceasing_needs_fed_from_beyond`, and `deficit_ends_classUnceasing`.
4. **Firewall 1 & Firewall 2 joins (`FinitePrefixFirewall`, `Kernel.Modal.ParamIndep`):**
   - `finite_prefix_cannot_certify_classUnceasing` and `dynamics_not_entails_stewardship`, plus
     the explicit `conditional_stewardship_bridge` showing that freezing depleted conditions refutes
     any goal entailing unceasing class recurrence.

Not proved and outside this module (Rule 2 limitations): empirical premise calibration on living
systems or weights, finite-sample certification of eternal recurrence, or normative obligations.
-/

namespace StructuralRecurrence

universe u v w

section GrammarBridge

/-- **Grammar Bridge (`«生生»`):** Any occurrence in `Becoming.«生生»` conditions a renewed
beginning `«生»` whose continuation line reaches another occurrence in `Becoming.«生生»`. -/
theorem shengsheng_yields_recurring_arising {α : Type u} {R E : Becoming.«际» α} {x : α}
    (h : Becoming.«生生» R E x) :
    ∃ y w, R x y ∧ Becoming.«生» R E y ∧ Becoming.«相续» R E y w ∧ Becoming.«生生» R E w :=
  Becoming.«生生之展» h

/-- **Two-Way Seat Equivalence Preserves Beginning and Ending (`«位核»`):** Occurrences sharing
a two-way bisimulation seat under class `E` share beginning (`«生»`) and ending (`«亡»`). -/
theorem seat_core_preserves_arising_and_ceasing {α : Type u} {R E : Becoming.«际» α}
    (hE : Becoming.«类» E) {y y' : α} (hk : Becoming.«位核» R E y y') :
    (Becoming.«生» R E y → Becoming.«生» R E y') ∧
    (Becoming.«亡» R E y → Becoming.«亡» R E y') :=
  Becoming.«位同则生亡同» hE hk

/-- **Relational Variation Within an Enduring Class (`«异»`):** Continuation under coarser class `E`
while finer class `F` distinguishes the two occurrences. -/
theorem different_lives_via_yi {α : Type u} {R E F : Becoming.«际» α} {x y : α}
    (hCont : Becoming.«续» R E x y) (hApart : ¬ F x y) :
    Becoming.«异» R E F x y :=
  ⟨hCont, hApart⟩

end GrammarBridge

section Recurrence

variable {F C : Type}

/-- Structural class `s : S` (assigned by `cls : F → S`) arises at step `t` in `W` when some
carrier `f` of class `s` arises across step `t`. -/
def ClassArises (W : Becoming.Web F C) {S : Type u} (cls : F → S) (s : S) (t : Nat) : Prop :=
  ∃ f, cls f = s ∧ W.Arises t f

/-- Structural class `s` recurs unceasingly in `W` when it arises at arbitrarily late steps. -/
def ClassUnceasing (W : Becoming.Web F C) {S : Type u} (cls : F → S) (s : S) : Prop :=
  ∀ N, ∃ t, N ≤ t ∧ ClassArises W cls s t

/-- **Diverse Reinstantiation:** Structural class `s` keeps arising arbitrarily late with at least
two instantiations realizing distinct contingent contexts `ctx t₁ f₁ ≠ ctx t₂ f₂`. -/
def DiverseReinstantiation (W : Becoming.Web F C) {S : Type u} {Ctx : Type v}
    (cls : F → S) (ctx : Nat → F → Ctx) (s : S) : Prop :=
  ∀ N, ∃ t₁ t₂ f₁ f₂,
    N ≤ t₁ ∧ N ≤ t₂ ∧
    cls f₁ = s ∧ cls f₂ = s ∧
    W.Arises t₁ f₁ ∧ W.Arises t₂ f₂ ∧
    ctx t₁ f₁ ≠ ctx t₂ f₂

/-- Diverse reinstantiation implies unceasing recurrence of the structural class `s`. -/
theorem diverseReinstantiation_implies_classUnceasing {W : Becoming.Web F C}
    {S : Type u} {Ctx : Type v} {cls : F → S} {ctx : Nat → F → Ctx} {s : S}
    (hDiv : DiverseReinstantiation W cls ctx s) : ClassUnceasing W cls s :=
  fun N =>
    match hDiv N with
    | ⟨t₁, _, f₁, _, hLe, _, hCls, _, hArise, _, _⟩ => ⟨t₁, hLe, f₁, hCls, hArise⟩

/-- Unceasing recurrence of structural class `s` implies unceasing arising on `W`. -/
theorem classUnceasing_implies_webUnceasing {W : Becoming.Web F C}
    {S : Type u} {cls : F → S} {s : S}
    (hCls : ClassUnceasing W cls s) : W.Unceasing :=
  fun N =>
    match hCls N with
    | ⟨t, hLe, f, _, hArise⟩ => ⟨t, f, hLe, hArise⟩

/-- Where arising depletes a finite family of conditions `cs`, unceasing class recurrence requires
conditions in `cs` to keep rising at arbitrarily late steps (`Becoming.Web.Unceasing.rises`). -/
theorem classUnceasing_needs_renewal {W : Becoming.Web F C} {S : Type u} {cls : F → S} {s : S}
    {cs : List C} (hDepletes : W.Depletes cs fun t => ∃ f, W.Arises t f)
    (hCls : ClassUnceasing W cls s) (T : Nat) :
    ¬ ∀ t, T ≤ t → W.Still cs t :=
  Becoming.Web.Unceasing.rises W hDepletes (classUnceasing_implies_webUnceasing hCls) T

/-- When every condition rise is made by an active formation renewing it, unceasing class
recurrence forces active renewing formations to recur (`Becoming.Web.Unceasing.activeRenewer_recurs`). -/
theorem classUnceasing_needs_activeRenewer {W : Becoming.Web F C} {S : Type u} {cls : F → S} {s : S}
    {renews : Nat → F → C → Prop} {cs : List C}
    (hMade : W.RenewedBy renews)
    (hDepletes : W.Depletes cs fun t => ∃ f, W.Arises t f)
    (hCls : ClassUnceasing W cls s) (T : Nat) :
    ¬ ∀ t, T ≤ t → ∀ f, ¬ W.ActiveRenewer renews cs t f :=
  Becoming.Web.Unceasing.activeRenewer_recurs W hMade hDepletes
    (classUnceasing_implies_webUnceasing hCls) T

/-- If a monotone-nonincreasing quantity `q` drops strictly whenever any formation arises, no
structural class recurs unceasingly (`Becoming.Web.dissipation_arising_not_recurring`). -/
theorem dissipation_ends_classUnceasing {W : Becoming.Web F C} {S : Type u} {cls : F → S} {s : S}
    (q : Nat → Nat) (hUnrestored : ∀ t, q (t + 1) ≤ q t)
    (hDissipates : ∀ t f, W.Arises t f → q (t + 1) < q t) :
    ¬ ClassUnceasing W cls s :=
  fun hCls =>
    Becoming.Web.dissipation_arising_not_recurring W q hUnrestored hDissipates
      (classUnceasing_implies_webUnceasing hCls)

/-- Diverse reinstantiation across contexts inherits the renewal requirement on depleting families. -/
theorem diverseReinstantiation_needs_renewal {W : Becoming.Web F C}
    {S : Type u} {Ctx : Type v} {cls : F → S} {ctx : Nat → F → Ctx} {s : S}
    {cs : List C} (hDepletes : W.Depletes cs fun t => ∃ f, W.Arises t f)
    (hDiv : DiverseReinstantiation W cls ctx s) (T : Nat) :
    ¬ ∀ t, T ≤ t → W.Still cs t :=
  classUnceasing_needs_renewal hDepletes (diverseReinstantiation_implies_classUnceasing hDiv) T

/-- **External Feeding Necessity (`Becoming.Flow.fed_from_beyond`):**
Under balance and dissipation, when a finite condition family `ds` without repetition is enclosed
around from `T₀` and every arising of structural class `s` induces taking from `ds`, unceasing
class recurrence forces `ds` to be fed from beyond at arbitrarily late steps
(`¬ ∀ t, N ≤ t → ¬ L.FedFromBeyond ds t`). -/
theorem classUnceasing_needs_fed_from_beyond [DecidableEq C]
    {L : Becoming.Flow F C} {W : Becoming.Web F C}
    {S : Type u} {cls : F → S} {s : S} {ds : List C} {T₀ : Nat}
    (balances : L.Balances W) (dissipative : L.Dissipative)
    (distinct : Becoming.Distinct ds)
    (around : ∀ t, T₀ ≤ t → L.Around ds t)
    (hTakes : ∀ t f, cls f = s → W.Arises t f → 0 < L.takers ds t)
    (hCls : ClassUnceasing W cls s) (N : Nat) :
    ¬ ∀ t, N ≤ t → ¬ L.FedFromBeyond ds t :=
  Becoming.Flow.fed_from_beyond balances dissipative distinct around
    (fun M =>
      match hCls M with
      | ⟨t, hLe, f, hClsF, hArise⟩ => ⟨t, hLe, hTakes t f hClsF hArise⟩)
    N

/-- **Self-Undercutting Deficit Ends Class Recurrence (`Becoming.Flow.below_of_deficit_within`,
`family_stays_below_at`, `family_ends_below_at`):**
Under balance and supported gated givers on `ds`, if every carrier of class `s` is active only when
supported and requires `e ∈ ds` at need at least `m`, then a deficit over `n` steps drawing
`W.stock ds T` below `n * loss + m` renders `ClassUnceasing W cls s` impossible. -/
theorem deficit_ends_classUnceasing
    {L : Becoming.Flow F C} {W : Becoming.Web F C}
    {S : Type u} {cls : F → S} {s : S} {ds : List C} {m T n loss : Nat} {e : C}
    (balances : ∀ j, L.BalancesOn W ds (T + j))
    (gated : ∀ j f, f ∈ L.present (T + j) → ∀ d, d ∈ ds → 0 < L.give (T + j) f d →
      ∃ c, c ∈ ds ∧ W.requires (T + j) f c ∧ m ≤ W.need (T + j) f c)
    (givers : ∀ j, ∀ d, d ∈ ds → L.GiversSupported W (T + j) d)
    (deficit : ∀ j, j < n → L.replenishment ds (T + j) + loss ≤ L.uptake ds (T + j))
    (start : W.stock ds T < n * loss + m)
    (inside : e ∈ ds)
    (dependent : ∀ t f, cls f = s → W.active t f → W.Supported t f)
    (needs_e : ∀ t f, cls f = s → W.requires t f e ∧ m ≤ W.need t f e) :
    ¬ ClassUnceasing W cls s := by
  intro hCls
  match hCls (T + n) with
  | ⟨t, hLe, f, hClsF, _, hActive⟩ =>
    have hBelowN : W.stock ds (T + n) < m :=
      Becoming.Flow.below_of_deficit_within
        (fun k _ => balances k) deficit start
    obtain ⟨k, hEq⟩ := Becoming.le_dest hLe
    have hStays : W.stock ds (T + n + (k + 1)) < m :=
      Becoming.Flow.family_stays_below_at (L := L) (W := W) (ds := ds) (m := m) (T := T + n)
        hBelowN (k + 1)
        (fun j _ => Eq.subst (motive := fun x => L.BalancesOn W ds x)
          (Nat.add_assoc T n j).symm (balances (n + j)))
        (fun j g _ => Eq.subst (motive := fun x =>
          g ∈ L.present x → ∀ d, d ∈ ds → 0 < L.give x g d →
          ∃ c, c ∈ ds ∧ W.requires x g c ∧ m ≤ W.need x g c)
          (Nat.add_assoc T n j).symm (gated (n + j) g))
        (fun j _ => Eq.subst (motive := fun x => ∀ d, d ∈ ds → L.GiversSupported W x d)
          (Nat.add_assoc T n j).symm (givers (n + j)))
    have hSub : t + 1 = T + n + (k + 1) :=
      (congrArg (fun x => x + 1) hEq).trans (Nat.add_assoc (T + n) k 1)
    have hDead : ¬ W.active (T + n + (k + 1)) f :=
      Becoming.Flow.family_ends_below_at
        (dependent (T + n + (k + 1)) f hClsF)
        hStays inside
        (needs_e (T + n + (k + 1)) f hClsF).1
        (needs_e (T + n + (k + 1)) f hClsF).2
    exact hDead (Eq.subst (motive := fun x => W.active x f) hSub hActive)

end Recurrence

section FirewallsAndBridge

variable {F C : Type}

/-- **Firewall 1 (`Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`):**
Any certificate `cert` closed under finite-prefix indistinguishability `Agree` cannot be both sound
and complete for `ClassUnceasing` whenever two webs agree on `Agree` and split on `ClassUnceasing`. -/
theorem finite_prefix_cannot_certify_classUnceasing
    {S : Type u} {cls : F → S} {s : S}
    {Agree : Becoming.Web F C → Becoming.Web F C → Prop}
    {w₁ w₂ : Becoming.Web F C}
    (hAgree : Agree w₁ w₂)
    (hYes : ClassUnceasing w₁ cls s)
    (hNo : ¬ ClassUnceasing w₂ cls s)
    (cert : Becoming.Web F C → Prop)
    (hClosed : Becoming.Kernel.Modal.Closed Agree cert) :
    ((∀ w, cert w → ClassUnceasing w cls s) → ¬ cert w₁) ∧
    ((∀ w, ClassUnceasing w cls s → cert w) → cert w₂) ∧
    ¬ ((∀ w, ClassUnceasing w cls s → cert w) ∧ (∀ w, cert w → ClassUnceasing w cls s)) :=
  Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier
    (TailProp := fun w => ClassUnceasing w cls s) hAgree hYes hNo cert hClosed

/-- **Firewall 2 (`Becoming.Kernel.Modal.ParamIndep.cannot_entail`):**
Any dynamics-only recurrence law invariant under evaluative choice parameter `V` cannot entail a
stewardship/desire target `Target : V → Prop` whenever a counter-choice `v₀` violates `Target`. -/
theorem dynamics_not_entails_stewardship
    {D : Type u} {V : Type v} {law : D → V → Prop}
    (hIndep : Becoming.Kernel.Modal.ParamIndep law)
    {Target : V → Prop} {d : D} {v v₀ : V}
    (hHolds : law d v) (hFails : ¬ Target v₀) :
    ¬ (∀ d' v', law d' v' → Target v') :=
  hIndep.cannot_entail hHolds hFails

/-- **Explicit Conditional Stewardship Bridge:**
Given an explicit commitment `Goal` that implies unceasing recurrence of class `s` on `W`,
together with depleting arising on `cs`, any course that stalls condition rises in `cs` from `T`
onward (`∀ t, T ≤ t → W.Still cs t`) refutes `Goal`. -/
theorem conditional_stewardship_bridge
    {W : Becoming.Web F C} {S : Type u} {cls : F → S} {s : S}
    {cs : List C} {Goal : Prop}
    (hGoalNeedsRecurrence : Goal → ClassUnceasing W cls s)
    (hDepletes : W.Depletes cs fun t => ∃ f, W.Arises t f)
    {T : Nat} (hStills : ∀ t, T ≤ t → W.Still cs t) :
    ¬ Goal :=
  fun hGoal =>
    classUnceasing_needs_renewal hDepletes (hGoalNeedsRecurrence hGoal) T hStills

end FirewallsAndBridge

end StructuralRecurrence
