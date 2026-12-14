import Arrival

set_option autoImplicit false

/-!
# Hop-by-Hop Relay, Evidence Distortions, and Successor Handover (`Relay`)

Step 4 downstream of `Arrival` (`policy_iff`, `exists_policy_iff`) and `Delivery` (`firstDockStep`):
plugs report maps `read : List Place → O` directly into `Arrival.timelyChannel` (no hidden state).
-/

namespace Relay

open Dao.Core Dao.Core.Unfolding Delivery Arrival
open Redistribution Redistribution.FivePlaces

/-! ## 1. Terminal-Mark Projection and Hop-by-Hop Relay -/

/-- Extract the terminal `.a`/`.b` record from probe word `w` (never reads `u`, `stock`, `side`). -/
def probeDest : List Place → Option Dest
  | [.a] => some .a
  | [.b] => some .b
  | _ :: rest => probeDest rest
  | [] => none

/-- Step-by-step relay across `gates : List Bool` in `n` rounds: open forwards, closed drops to
`none`, each hop costs `1`, and once arrived (`[]`) the record waits at the receiver. -/
def relay {α : Type} : List Bool → Nat → Option α → Option α
  | [], _, msg => msg
  | _, 0, _ => none
  | gate :: rest, n + 1, msg => relay rest n (if gate then msg else none)

def AllOpen (gates : List Bool) : Prop := ∀ g ∈ gates, g = true

/-- Report map for `Arrival.timelyChannel`: project `w`, then step through `relay gates n`. -/
def relayRead (gates : List Bool) (n : Nat) (w : List Place) : Option Dest := relay gates n (probeDest w)

theorem relay_none {α : Type} : ∀ (gates : List Bool) (n : Nat), relay gates n (none : Option α) = none
  | [], _ | _ :: _, 0 => rfl
  | g :: rest, n + 1 => by cases g <;> exact relay_none rest n
theorem relay_eq_of_open_le {α : Type} {msg : Option α} :
    ∀ (gates : List Bool) (n : Nat), AllOpen gates → gates.length ≤ n → relay gates n msg = msg
  | [], _, _, _ => rfl
  | _ :: _, 0, _, hle => absurd hle (by simp)
  | g :: rest, n + 1, hopen, hle => by
    have hg : g = true := hopen g (by simp); subst hg
    exact relay_eq_of_open_le rest n (fun x hx => hopen x (by simp [hx])) (Nat.le_of_succ_le_succ hle)
theorem relay_eq_none_of_lt {α : Type} :
    ∀ (gates : List Bool) (n : Nat) (msg : Option α), n < gates.length → relay gates n msg = none
  | [], _, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: rest, n + 1, _, hlt => relay_eq_none_of_lt rest n _ (Nat.lt_of_succ_lt_succ hlt)
theorem relay_eq_none_of_closed {α : Type} :
    ∀ (gates : List Bool) (n : Nat) (msg : Option α), false ∈ gates → relay gates n msg = none
  | [], _, _, hc => nomatch hc
  | _ :: _, 0, _, _ => rfl
  | _ :: rest, n + 1, _, hc => by
    rcases List.mem_cons.mp hc with rfl | hm
    · exact relay_none rest n
    · exact relay_eq_none_of_closed rest n _ hm

/-- `relayRead` distinguishes the two actual probe words iff all gates are open and `gates.length ≤ n`. -/
theorem relayRead_distinguishes_iff (gates : List Bool) (n : Nat) :
    relayRead gates n [.centre, .a] ≠ relayRead gates n [.centre, .b] ↔
      AllOpen gates ∧ gates.length ≤ n := by
  constructor
  · intro hne; refine ⟨fun g hg => ?_, ?_⟩
    · cases g
      · exact absurd ((relay_eq_none_of_closed gates n _ hg).trans (relay_eq_none_of_closed gates n _ hg).symm) hne
      · rfl
    · by_cases hle : gates.length ≤ n
      · exact hle
      · have hlt := Nat.lt_of_not_ge hle
        exact absurd ((relay_eq_none_of_lt gates n _ hlt).trans (relay_eq_none_of_lt gates n _ hlt).symm) hne
  · rintro ⟨ho, hl⟩ heq
    rw [relayRead, relayRead, relay_eq_of_open_le gates n ho hl, relay_eq_of_open_le gates n ho hl] at heq
    simp [probeDest] at heq

/-! ## 2. Policy Existence, Fixed Decoder, and Real Dispatch Successors -/

/-- Joint post-delivery liveness of an actual `Dock` successor. -/
def DockLive (v : Dock) : Prop := Recruits v.origin ∧ ∃ x : Dest, Recruits (v.stock x)
/-- Every real `deliveryProcess` step from `firstDock (stock t)` guided by `f` lands in a live
`Dock` successor and leaves no second dispatch enabled. -/
def DispatchWins {O : Type} (read : List Place → O) (f : O → Dest) : Prop :=
  ∀ o t v, Handoff.after (timelyChannel read) prepRange () () o t →
    deliveryProcess.step (firstDock (stock t)) (f o) v →
    DockLive v ∧ ∀ d' : Dest, ¬ Enabled deliveryProcess v d'
/-- Fixed decoder: act on the received destination, defaulting to `.a` when `none`. -/
def decodeA : Option Dest → Dest | some d => d | none => .a

/-- Bridge from `PolicyWins` to real `deliveryProcess` successors via `Delivery.firstDockStep`. -/
theorem policyWins_iff_dispatch {O : Type} (read : List Place → O) (f : O → Dest) :
    PolicyWins (timelyChannel read) prepRange stock f ↔ DispatchWins read f := by
  constructor
  · intro hf o t v ht hs
    have hfd := firstDockStep (stock t) (f o) hs; exact ⟨hfd.1.mp (hf o t ht), hfd.2⟩
  · intro hd o t ht
    have hs : deliveryProcess.step (firstDock (stock t)) (f o) ⟨2, 0, delivered (stock t) (f o)⟩ := ⟨Nat.le_refl 1, rfl⟩
    exact (firstDockStep (stock t) (f o) hs).1.mpr (hd o t _ ht hs).1

/-- Arbitrary chain & gate policy-existence criterion via `Arrival.exists_policy_iff`. -/
theorem relay_exists_policy_iff (gates : List Bool) (n : Nat) :
    (∃ f : Option Dest → Dest, PolicyWins (timelyChannel (relayRead gates n)) prepRange stock f) ↔
      AllOpen gates ∧ gates.length ≤ n :=
  (exists_policy_iff (relayRead gates n)).trans (relayRead_distinguishes_iff gates n)

/-- Same iff criterion for the fixed decoder `decodeA` via `Arrival.policy_iff`. -/
theorem relay_decodeA_iff (gates : List Bool) (n : Nat) :
    PolicyWins (timelyChannel (relayRead gates n)) prepRange stock decodeA ↔
      AllOpen gates ∧ gates.length ≤ n :=
  ⟨fun h => (relay_exists_policy_iff gates n).mp ⟨decodeA, h⟩,
   fun ⟨ho, hl⟩ => (policy_iff (relayRead gates n) decodeA).mpr
     ⟨by rw [relayRead, relay_eq_of_open_le gates n ho hl]; rfl,
      by rw [relayRead, relay_eq_of_open_le gates n ho hl]; rfl⟩⟩

/-- Same iff criterion directly on real `deliveryProcess` successors under `decodeA`. -/
theorem relay_dispatch_decodeA_iff (gates : List Bool) (n : Nat) :
    DispatchWins (relayRead gates n) decodeA ↔ AllOpen gates ∧ gates.length ≤ n :=
  (policyWins_iff_dispatch (relayRead gates n) decodeA).symm.trans (relay_decodeA_iff gates n)

/-! ## 3. Direct, Blocked, Irrelevant, Detour, and Swapped Evidence -/

theorem direct_one_wins :
    PolicyWins (timelyChannel (relayRead [true] 1)) prepRange stock decodeA ∧ DispatchWins (relayRead [true] 1) decodeA :=
  have h : AllOpen [true] ∧ [true].length ≤ 1 := ⟨fun _ hg => by simp at hg; exact hg, by decide⟩
  ⟨(relay_decodeA_iff [true] 1).mpr h, (relay_dispatch_decodeA_iff [true] 1).mpr h⟩

theorem blocked_no_policy (n : Nat) :
    ¬ ∃ f : Option Dest → Dest, PolicyWins (timelyChannel (relayRead [false] n)) prepRange stock f := by
  rw [relay_exists_policy_iff]; rintro ⟨ho, _⟩; exact Bool.false_ne_true (ho false (by simp))

/-- Irrelevant report: records only whether `.centre` appeared in `w`. -/
def centreMovedRead (w : List Place) : Bool := decide (.centre ∈ w)
theorem centreMoved_no_policy :
    ¬ ∃ f : Bool → Dest, PolicyWins (timelyChannel centreMovedRead) prepRange stock f := by
  rw [exists_policy_iff]; exact fun h => h rfl

theorem detour_one_no_policy :
    ¬ ∃ f : Option Dest → Dest, PolicyWins (timelyChannel (relayRead [true, true] 1)) prepRange stock f := by
  rw [relay_exists_policy_iff]; rintro ⟨_, hle⟩; simp at hle
theorem detour_two_recovers :
    PolicyWins (timelyChannel (relayRead [true, true] 2)) prepRange stock decodeA ∧
    DispatchWins (relayRead [true, true] 2) decodeA :=
  have h : AllOpen [true, true] ∧ [true, true].length ≤ 2 := ⟨fun _ hg => by simp at hg; exact hg, by decide⟩
  ⟨(relay_decodeA_iff [true, true] 2).mpr h, (relay_dispatch_decodeA_iff [true, true] 2).mpr h⟩

/-- Endpoint-swapped report and compensating opposite decoder. -/
def swapRead (gates : List Bool) (n : Nat) (w : List Place) : Option Dest := (relayRead gates n w).map Dest.other
def decodeSwap : Option Dest → Dest := fun o => (decodeA o).other

theorem swap_distinguishes_decodeA_both_wrong_decodeSwap_wins
    {gates : List Bool} {n : Nat} (ho : AllOpen gates) (hl : gates.length ≤ n) :
    (∃ f : Option Dest → Dest, PolicyWins (timelyChannel (swapRead gates n)) prepRange stock f) ∧
    (∀ v, deliveryProcess.step (firstDock (stock (timelyState .left .a)))
      (decodeA (swapRead gates n [.centre, .a])) v → ¬ DockLive v) ∧
    (∀ v, deliveryProcess.step (firstDock (stock (timelyState .right .b)))
      (decodeA (swapRead gates n [.centre, .b])) v → ¬ DockLive v) ∧
    PolicyWins (timelyChannel (swapRead gates n)) prepRange stock decodeSwap ∧
    DispatchWins (swapRead gates n) decodeSwap := by
  have hA : swapRead gates n [.centre, .a] = some .b := by rw [swapRead, relayRead, relay_eq_of_open_le gates n ho hl]; rfl
  have hB : swapRead gates n [.centre, .b] = some .a := by rw [swapRead, relayRead, relay_eq_of_open_le gates n ho hl]; rfl
  have hswap : PolicyWins (timelyChannel (swapRead gates n)) prepRange stock decodeSwap :=
    (policy_iff (swapRead gates n) decodeSwap).mpr ⟨by rw [hA]; rfl, by rw [hB]; rfl⟩
  refine ⟨(exists_policy_iff (swapRead gates n)).mpr (by rw [hA, hB]; simp), ?_, ?_,
    hswap, (policyWins_iff_dispatch (swapRead gates n) decodeSwap).mp hswap⟩
  · intro v hs hl; rw [hA] at hs; exact (win_of_u_left (t := timelyState .left .a) rfl).2 ((firstDockStep _ .b hs).1.mpr hl)
  · intro v hs hl; rw [hB] at hs; exact (win_of_u_right (t := timelyState .right .b) rfl).2 ((firstDockStep _ .a hs).1.mpr hl)

/-! ## 4. Successor Handover from the Same Stock (Explicit Wait Assumptions) -/

/-- External waiting assumptions (supplied explicitly; never derives waiting rights or value):
`canWait` allows deferring lock one round; `preservesFish` keeps `Dock` stocks unchanged. -/
structure WaitAssumption (wait : Dock → Dock → Prop) : Prop where
  canWait : ∀ d : Dock, ∃ d', wait d d'
  preservesFish : ∀ d d', wait d d' → d' = d

/-- Early round-1 dispatch on `[true, true]` spends the single recruit: every real dispatch blocks
any round-2 re-dispatch even with the new report, and some compatible state fails `DockLive`. -/
theorem detour_early_dispatch_blocks_successor (f₁ : Option Dest → Dest) :
    (∀ o₁ t v₁, Handoff.after (timelyChannel (relayRead [true, true] 1)) prepRange () () o₁ t →
      deliveryProcess.step (firstDock (stock t)) (f₁ o₁) v₁ →
      ∀ f₂ : Option Dest → Dest, ¬ Enabled deliveryProcess v₁ (f₂ (relayRead [true, true] 2 t.w))) ∧
    (∃ t v₁, Handoff.after (timelyChannel (relayRead [true, true] 1)) prepRange () () none t ∧
      Handoff.after (timelyChannel (relayRead [true, true] 2)) prepRange () () (relayRead [true, true] 2 t.w) t ∧
      deliveryProcess.step (firstDock (stock t)) (f₁ none) v₁ ∧ ¬ DockLive v₁ ∧
      ∀ f₂ : Option Dest → Dest, ¬ Enabled deliveryProcess v₁ (f₂ (relayRead [true, true] 2 t.w))) := by
  refine ⟨fun _ t _ _ hs _ => (firstDockStep (stock t) _ hs).2 _, ?_⟩
  cases f₁ none with
  | a =>
    have hs : deliveryProcess.step (firstDock (stock (timelyState .right .b))) .a
        ⟨2, 0, delivered (stock (timelyState .right .b)) .a⟩ := ⟨Nat.le_refl 1, rfl⟩
    exact ⟨timelyState .right .b, _, timely_after_witness _ (Or.inr ⟨rfl, rfl, rfl⟩),
      timely_after_witness _ (Or.inr ⟨rfl, rfl, rfl⟩), hs,
      fun hl => (win_of_u_right (t := timelyState .right .b) rfl).2 ((firstDockStep _ .a hs).1.mpr hl),
      fun _ => (firstDockStep _ .a hs).2 _⟩
  | b =>
    have hs : deliveryProcess.step (firstDock (stock (timelyState .left .a))) .b
        ⟨2, 0, delivered (stock (timelyState .left .a)) .b⟩ := ⟨Nat.le_refl 1, rfl⟩
    exact ⟨timelyState .left .a, _, timely_after_witness _ (Or.inl ⟨rfl, rfl, rfl⟩),
      timely_after_witness _ (Or.inl ⟨rfl, rfl, rfl⟩), hs,
      fun hl => (win_of_u_left (t := timelyState .left .a) rfl).2 ((firstDockStep _ .b hs).1.mpr hl),
      fun _ => (firstDockStep _ .b hs).2 _⟩

/-- Under explicit `WaitAssumption wait`, leaving without dispatching lets a successor decide from
the arrived round-2 report on the same `firstDock (stock t)` and guarantee `DockLive`. -/
theorem detour_wait_handover_wins {wait : Dock → Dock → Prop} (hw : WaitAssumption wait) :
    ∀ o₂ t, Handoff.after (timelyChannel (relayRead [true, true] 2)) prepRange () () o₂ t →
      (∃ d₂ v₂, wait (firstDock (stock t)) d₂ ∧ deliveryProcess.step d₂ (decodeA o₂) v₂ ∧ DockLive v₂) ∧
      (∀ d₂ v₂, wait (firstDock (stock t)) d₂ → deliveryProcess.step d₂ (decodeA o₂) v₂ →
        DockLive v₂ ∧ ∀ d' : Dest, ¬ Enabled deliveryProcess v₂ d') := by
  intro o₂ t ht; have hdisp := detour_two_recovers.2 o₂ t
  refine ⟨?_, fun d₂ v₂ hd₂ hs => hdisp v₂ ht (hw.preservesFish _ _ hd₂ ▸ hs)⟩
  obtain ⟨d₂, hd₂⟩ := hw.canWait (firstDock (stock t)); have heq := hw.preservesFish _ _ hd₂
  have hs : deliveryProcess.step d₂ (decodeA o₂) ⟨2, 0, delivered (stock t) (decodeA o₂)⟩ := by rw [heq]; exact ⟨Nat.le_refl 1, rfl⟩
  exact ⟨d₂, _, hd₂, hs, (hdisp _ ht (heq ▸ hs)).1⟩

end Relay
