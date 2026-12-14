import AfterLanding
import Dao.Core.Handoff

/-!
# Delivery Outcomes and Observation Criterion (`Delivery`)

Step 4 physical outcome and `Handoff` observation interface for choosing one recipient
(`Dest.a` / `Dest.b`) after the 4-breeder origin lake's first mooring (`moored 2 1`).
Downstream plugs in arbitrary `S O : Type`, `X : Handoff.Range S`, `L : Handoff.Channel S Unit Unit O`,
and `stock : S → Dest → Nat` without importing any concrete propagation graph.

- **Physical**: `Dest`, `Dest.other`, `Capped`, `Recruits`, `Live`, `CanDeliver`, `Win`,
  `firstMooring`, `onlyFirstMooring`, `canDeliverForced`, `winIff`, `emptyCannotDeliver`, `oppositeWins`.
- **One-shot delivery (`Dock`, `deliveryProcess`, `deliveryChannel`)**: `(origin, avail, stock)` starts at
  `firstDock st = dockOf firstMooring.1 st = ⟨2, 1, st⟩`; action `d` needs only `1 ≤ avail`, updates
  recipients via `delivered`, keeps `origin`, and decrements `avail`. With full state report (`v ↦ v`),
  `firstDockStep` and `noSecondDelivery` show `Win st d` iff that same successor `v` keeps `v.origin`
  and some recipient recruiting, and from the first 1-recruit mooring no second delivery is executable.
- **Observation**: `postRange`, `dockRange`, `dockRangeCommon`, `CommonWin`, `PolicyWins`,
  `policyWinsIffCapped`, `existsPolicyIff`, `oppositeSplit`, `emptyNoPolicy`.
-/

namespace Delivery

open Dao.Core.Unfolding Dao.Core.LandedCatch Dao.Core.LandedCatch.State Dao.Core.LandedCatch.Act
open Dao.Core

inductive Dest | a | b deriving DecidableEq

/-- The opposite recipient lake. -/
def Dest.other : Dest → Dest | .a => .b | .b => .a

/-! ## 1. Origin Mooring, Singleton Route, and Physical Fulfillment -/

/-- Neither recipient lake already holds a breeding pair before delivery. -/
def Capped (stock : Dest → Nat) : Prop := ∀ x : Dest, stock x ≤ 1

/-- Site with stock `n` produces a recruit on a fresh haul. -/
def Recruits (n : Nat) : Prop := ∃ t, Step 1 raw (fishing n 0) haul t ∧ catchCount t = 1

/-- Joint post-delivery liveness: origin still recruits and some recipient starts recruiting. -/
def Live (r : Nat) (stock : Dest → Nat) (route : List Dest) : Prop :=
  Recruits r ∧ ∃ x : Dest, Recruits (stock x + AfterLanding.arrivals x route)

/-- Origin provenance coupled with landed budget and joint post-delivery liveness. -/
def CanDeliver (stock : Dest → Nat) (route : List Dest) : Prop :=
  ∃ r k, Reach (plant 4) (fishing 4 0) (moored r k) ∧ route.length ≤ k ∧ Live r stock route

/-- Fulfilling the promise by sending the single landed recruit to destination `d`. -/
def Win (stock : Dest → Nat) (d : Dest) : Prop := CanDeliver stock [d]

/-- From `AfterLanding.crossing`: first real mooring leaves 2 breeders (recruiting) and 1 recruit. -/
theorem firstMooring : Reach (plant 4) (fishing 4 0) (moored 2 1) ∧ Recruits 2 :=
  ⟨(AfterLanding.crossing (show Dest.b ≠ Dest.a from by decide)).1,
    (AfterLanding.canStartIff (fun _ : Dest => 2) [] .a).mpr rfl⟩

/-- Any reachable mooring from `fishing 4 0` keeping the origin recruiting with `1 ≤ k` is `(2, 1)`. -/
theorem onlyFirstMooring {r k : Nat}
    (path : Reach (plant 4) (fishing 4 0) (moored r k)) (orig : Recruits r) (pos : 1 ≤ k) :
    r = 2 ∧ k = 1 := by
  have hbook : k + (r + 1) = 4 := (plantAudit (by decide) path).1
  have hr : 2 ≤ r := (healthyIffRecruiting (fishing r 0)).mpr
    ((AfterLanding.canStartIff (fun _ : Dest => r) [] .a).mp orig)
  omega

private theorem arrivalsLeLength (x : Dest) :
    ∀ route : List Dest, AfterLanding.arrivals x route ≤ route.length
  | [] => Nat.zero_le 0
  | y :: ys => by
    have ih := arrivalsLeLength x ys
    change (if x = y then AfterLanding.arrivals x ys + 1 else AfterLanding.arrivals x ys) ≤
      ys.length + 1
    by_cases h : x = y
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega

/-- Under `Capped stock`, any fulfilling route from `fishing 4 0` must be `[d]` with `stock d = 1`. -/
theorem canDeliverForced {stock : Dest → Nat} {route : List Dest}
    (hcap : Capped stock) (h : CanDeliver stock route) :
    ∃ d : Dest, route = [d] ∧ stock d = 1 := by
  obtain ⟨r, k, path, budget, orig, x, hx⟩ := h
  have hpair : 2 ≤ stock x + AfterLanding.arrivals x route :=
    (healthyIffRecruiting (fishing _ 0)).mpr ((AfterLanding.canStartIff stock route x).mp hx)
  have hcapx : stock x ≤ 1 := hcap x
  have harr : 1 ≤ AfterLanding.arrivals x route := by omega
  have hlen : 1 ≤ route.length := Nat.le_trans harr (arrivalsLeLength x route)
  have ⟨_, hk⟩ := onlyFirstMooring path orig (Nat.le_trans hlen budget)
  have hlen1 : route.length = 1 := by omega
  cases route with
  | nil => cases hlen1
  | cons d rest =>
    cases rest with
    | cons _ _ => cases hlen1
    | nil =>
      by_cases hxd : x = d
      · subst hxd
        have h1 : AfterLanding.arrivals x [x] = 1 := if_pos rfl
        exact ⟨x, rfl, by omega⟩
      · have h0 : AfterLanding.arrivals x [d] = 0 := if_neg hxd
        omega

/-- Core physical criterion: under `Capped stock`, delivering `[d]` fulfills the promise iff `stock d = 1`. -/
theorem winIff {stock : Dest → Nat} (hcap : Capped stock) (d : Dest) :
    Win stock d ↔ stock d = 1 := by
  constructor
  · intro h; obtain ⟨d', eq, hd'⟩ := canDeliverForced hcap h; cases eq; exact hd'
  · intro hd
    refine ⟨2, 1, firstMooring.1, Nat.le_refl 1, firstMooring.2, d,
      (AfterLanding.canStartIff stock [d] d).mpr ?_⟩
    have h1 : AfterLanding.arrivals d [d] = 1 := if_pos rfl
    rw [h1, hd]; rfl

/-- Physical impossibility when both recipients are empty: no mooring and no route can win. -/
theorem emptyCannotDeliver {stock : Dest → Nat}
    (hempty : ∀ x : Dest, stock x = 0) (route : List Dest) : ¬ CanDeliver stock route := by
  intro h
  have hcap : Capped stock := fun x => by rw [hempty x]; omega
  obtain ⟨d, _, hd⟩ := canDeliverForced hcap h
  rw [hempty d] at hd; omega

/-- When exactly one recipient holds a breeder, that destination wins and the other fails. -/
theorem oppositeWins {stock : Dest → Nat} {d : Dest}
    (hd : stock d = 1) (ho : stock d.other = 0) : Win stock d ∧ ¬ Win stock d.other := by
  have hcap : Capped stock := by
    intro x; cases d <;> cases x <;> simp only [Dest.other] at ho <;> omega
  exact ⟨(winIff hcap d).mpr hd, fun h => by have := (winIff hcap d.other).mp h; omega⟩

/-! ## 2. One-Shot Physical Delivery Process and Channel -/

/-- Post-mooring delivery state: origin residual, available landed catch, and recipient stocks. -/
structure Dock where
  origin : Nat
  avail : Nat
  stock : Dest → Nat

/-- Recipient stocks after executing singleton delivery `[d]`. -/
def delivered (stock : Dest → Nat) (d : Dest) : Dest → Nat :=
  fun x => stock x + AfterLanding.arrivals x [d]

/-- Pre-delivery state `(2, 1, stock)` constructed from an actual reachable mooring (`firstMooring`). -/
def dockOf {r k : Nat} (_ : Reach (plant 4) (fishing 4 0) (moored r k)) (stock : Dest → Nat) : Dock :=
  ⟨r, k, stock⟩

def firstDock (stock : Dest → Nat) : Dock := dockOf firstMooring.1 stock

/-- One-shot physical delivery: enabled iff `1 ≤ u.avail` (independent of `u.stock`),
updating recipients by `delivered`, keeping `u.origin`, and decrementing `u.avail`. -/
def deliveryProcess : Process Dock Dest where
  step u d v := 1 ≤ u.avail ∧ v = ⟨u.origin, u.avail - 1, delivered u.stock d⟩

/-- Delivery channel reporting the entire post-delivery state `v`. -/
def deliveryChannel : Handoff.Channel Dock Unit Dest Dock where
  move _ := deliveryProcess
  report _ _ _ v := v

/-- From `firstDock st` (one recruit from `firstMooring`), a real step `firstDock st —d→ v`
fulfills `Win st d` iff that same successor `v` keeps `v.origin` recruiting and lets some
recipient recruit, and leaves no second delivery executable from `v`. -/
theorem firstDockStep (st : Dest → Nat) (d : Dest) {v : Dock}
    (hstep : deliveryProcess.step (firstDock st) d v) :
    (Win st d ↔ Recruits v.origin ∧ ∃ x : Dest, Recruits (v.stock x)) ∧
    (∀ d' : Dest, ¬ Enabled deliveryProcess v d') := by
  rcases hstep with ⟨_, rfl⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨r, k, path, budget, orig, x, hx⟩
    have ⟨hr, _⟩ := onlyFirstMooring path orig budget
    subst hr; exact ⟨orig, x, hx⟩
  · rintro ⟨orig, x, hx⟩
    exact ⟨2, 1, firstMooring.1, Nat.le_refl 1, orig, x, hx⟩
  · rintro d' ⟨_, hpos, _⟩
    simp [firstDock, dockOf] at hpos

/-! ## 3. General Observation Interface (`Dao.Core.Handoff`) -/

section Observation

variable {S O : Type}

/-- Nonempty range of physical successors compatible with a realized report `o`. -/
def postRange (L : Handoff.Channel S Unit Unit O) (X : Handoff.Range S)
    (o : O) (live : ∃ t, Handoff.after L X () () o t) : Handoff.Range S :=
  ⟨Handoff.after L X () () o, live⟩

/-- Push a nonempty range of physical states into `firstDock` pre-delivery states. -/
def dockRange (stock : S → Dest → Nat) (Y : Handoff.Range S) : Handoff.Range Dock where
  mem u := ∃ t, Y.mem t ∧ u = firstDock (stock t)
  witness := let ⟨t, ht⟩ := Y.witness; ⟨firstDock (stock t), t, ht, rfl⟩

/-- On every post-report range pushed into `firstDock`, both actions are `Handoff.Common`. -/
theorem dockRangeCommon (stock : S → Dest → Nat) (Y : Handoff.Range S) (d : Dest) :
    Handoff.Common deliveryChannel (dockRange stock Y) () d := by
  rintro _ ⟨t, _, rfl⟩
  exact ⟨⟨2, 0, delivered (stock t) d⟩, Nat.le_refl 1, rfl⟩

/-- From the first 1-recruit mooring (`dockRange stock Y`), any observed delivery step—even with
`deliveryChannel`'s full post-delivery state report—lands in a range `Z` with no second delivery. -/
theorem noSecondDelivery (stock : S → Dest → Nat) (Y : Handoff.Range S)
    (d : Dest) {Z : Handoff.Range Dock}
    (hstep : ((Handoff.observed deliveryChannel).move ()).step (dockRange stock Y) d Z) :
    ∀ d' : Dest,
      ¬ Handoff.Common deliveryChannel Z () d' ∧
      ¬ Enabled ((Handoff.observed deliveryChannel).move ()) Z d' := by
  rcases hstep with ⟨_, o, ⟨v, hv⟩, rfl⟩
  intro d'
  have hno : ¬ Handoff.Common deliveryChannel
      ⟨Handoff.after deliveryChannel (dockRange stock Y) () d o, ⟨v, hv⟩⟩ () d' := by
    intro hcom
    obtain ⟨_, hpos, _⟩ := hcom v hv
    obtain ⟨_, ⟨_, _, rfl⟩, ⟨_, rfl⟩, _⟩ := hv
    simp [firstDock, dockOf] at hpos
  exact ⟨hno, fun hen => hno ((Handoff.enabledIff deliveryChannel _ () d').mp hen)⟩

/-- Destination `d` wins on every physical successor compatible with report `o`. -/
def CommonWin (L : Handoff.Channel S Unit Unit O) (X : Handoff.Range S)
    (stock : S → Dest → Nat) (o : O) (d : Dest) : Prop :=
  ∀ t, Handoff.after L X () () o t → Win (stock t) d

/-- Report-reading policy `f : O → Dest` wins on every compatible successor of every report. -/
def PolicyWins (L : Handoff.Channel S Unit Unit O) (X : Handoff.Range S)
    (stock : S → Dest → Nat) (f : O → Dest) : Prop :=
  ∀ o t, Handoff.after L X () () o t → Win (stock t) (f o)

/-- Fixed-policy criterion under `Capped`. -/
theorem policyWinsIffCapped (L : Handoff.Channel S Unit Unit O) (X : Handoff.Range S)
    (stock : S → Dest → Nat)
    (hcap : ∀ o t, Handoff.after L X () () o t → Capped (stock t))
    (f : O → Dest) :
    PolicyWins L X stock f ↔ ∀ o t, Handoff.after L X () () o t → stock t (f o) = 1 :=
  ⟨fun h o t ht => (winIff (hcap o t ht) (f o)).mp (h o t ht),
   fun h o t ht => (winIff (hcap o t ht) (f o)).mpr (h o t ht)⟩

/-- A winning report policy exists iff every realized report has a common winning destination. -/
theorem existsPolicyIff (L : Handoff.Channel S Unit Unit O) (X : Handoff.Range S)
    (stock : S → Dest → Nat) :
    (∃ f : O → Dest, PolicyWins L X stock f) ↔
      ∀ o, (∃ t, Handoff.after L X () () o t) → ∃ d : Dest, CommonWin L X stock o d := by
  constructor
  · rintro ⟨f, hf⟩ o _; exact ⟨f o, fun t ht => hf o t ht⟩
  · intro h
    open Classical in
    refine ⟨fun o => if CommonWin L X stock o .a then .a else .b, ?_⟩
    intro o t ht; dsimp only
    by_cases ha : CommonWin L X stock o .a
    · rw [if_pos ha]; exact ha t ht
    · rw [if_neg ha]
      obtain ⟨d, hd⟩ := h o ⟨t, ht⟩
      cases d with
      | a => exact absurd hd ha
      | b => exact hd t ht

/-- Opposite-choice split under one report: both actions are `Handoff.Common` on the `firstDock`
post-report range, each state has an opposite unique winner, and no report policy wins. -/
theorem oppositeSplit (L : Handoff.Channel S Unit Unit O) (X : Handoff.Range S)
    (stock : S → Dest → Nat) {o : O} {t₁ t₂ : S}
    (ht₁ : Handoff.after L X () () o t₁) (ht₂ : Handoff.after L X () () o t₂)
    (ha₁ : stock t₁ .a = 1) (hb₁ : stock t₁ .b = 0)
    (ha₂ : stock t₂ .a = 0) (hb₂ : stock t₂ .b = 1) :
    Handoff.Common deliveryChannel (dockRange stock (postRange L X o ⟨t₁, ht₁⟩)) () .a ∧
    Handoff.Common deliveryChannel (dockRange stock (postRange L X o ⟨t₁, ht₁⟩)) () .b ∧
    (Win (stock t₁) .a ∧ ¬ Win (stock t₁) .b) ∧
    (Win (stock t₂) .b ∧ ¬ Win (stock t₂) .a) ∧
    ¬ ∃ f : O → Dest, PolicyWins L X stock f := by
  have w₁ := oppositeWins (d := .a) ha₁ hb₁
  have w₂ := oppositeWins (d := .b) hb₂ ha₂
  refine ⟨dockRangeCommon stock _ .a, dockRangeCommon stock _ .b, w₁, w₂, ?_⟩
  rintro ⟨f, hf⟩
  cases h : f o with
  | a => exact w₂.2 (by change Win (stock t₂) .a; rw [← h]; exact hf o t₂ ht₂)
  | b => exact w₁.2 (by change Win (stock t₁) .b; rw [← h]; exact hf o t₁ ht₁)

/-- Empty recipients on every compatible successor of a feasible channel step defeat every policy. -/
theorem emptyNoPolicy (L : Handoff.Channel S Unit Unit O) (X : Handoff.Range S)
    (stock : S → Dest → Nat)
    (hstep : Handoff.Common L X () ())
    (hempty : ∀ o t, Handoff.after L X () () o t → ∀ x : Dest, stock t x = 0) :
    ¬ ∃ f : O → Dest, PolicyWins L X stock f := by
  obtain ⟨s, hs⟩ := X.witness
  obtain ⟨t, hst⟩ := hstep s hs
  have hafter : Handoff.after L X () () (L.report () s () t) t := ⟨s, hs, hst, rfl⟩
  rintro ⟨f, hf⟩
  exact emptyCannotDeliver (hempty _ t hafter) [f (L.report () s () t)] (hf _ t hafter)

end Observation

end Delivery
