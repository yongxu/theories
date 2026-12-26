import Dao.Core.Witnesses

/-!
Round 4 scratch (build): "optimising on a window drives the state where the window cannot see".

Checked against the real `Dao.Core.Unfolding.{Process, Trace, Reach, Invariant}`,
`Dao.Core.Persistence.{ViabilityKernel, ViabilityCert, kernelCert}` and
`Dao.Core.Observation.{Frontier, Exceeds, Rising, Room, Least, leastOfRoom, Unread, turn, turnUnread}`,
and, for the instances of §6, `Dao.Core.Witnesses.{FisheryPlace, fisherySplit, fisheryLow,
storeProxyOrder, fisherySplitShared, fisherySourceApart}`.

`KnowsAlways`, `ReachLift`, `FiberLift` are the round-two / round-three scratch definitions, repeated
verbatim (they are not in the library).

Style: term proofs plus `induction` / `obtain` / `rw` / `exact` / `show`.
No `simp`, `omega`, `decide`, `funext`, `propext`. `#print axioms` for everything at the end.
-/

namespace Blind

open Dao.Core.Arithmetic Dao.Core.Unfolding Dao.Core.Observation Dao.Core.Persistence

universe u v w x

/-! ## 0. The objects of the centre (repeated) and the two new words -/

section Centre

variable {S : Type u} {A : Type v} {O : Type w}

/-- (round 2) "The reader knows it persists": every state with the same reading is in the kernel. -/
def KnowsAlways (P : Process S A) (q : S → O) (G : S → Prop) (s : S) : Prop :=
  ∀ t, q s = q t → ViabilityKernel P G t

/-- (round 1) Same reading, same set of reachable readings ("no learning"). -/
def ReachLift (P : Process S A) (q : S → O) : Prop :=
  ∀ s t, q s = q t → ∀ t', Reach P t t' → ∃ s', Reach P s s' ∧ q s' = q t'

/-- (round 3) Labelled one-step lifting on fibres. -/
def FiberLift (P : Process S A) (q : S → O) : Prop :=
  ∀ s t, q s = q t → ∀ a t', P.step t a t' → ∃ s', P.step s a s' ∧ q s' = q t'

/-- `KnowsAlways` relative to a feasible set `E` (the fishery lesson: fibre-mates that the
process can never be in do not count). `KnowsAlways` is `KnowsOn (fun _ => True)`. -/
def KnowsOn (E : S → Prop) (P : Process S A) (q : S → O) (G : S → Prop) (s : S) : Prop :=
  ∀ t, E t → q s = q t → ViabilityKernel P G t

/-- The reading is consistent with persistence: some state with this reading is in the kernel.
(The fibre-saturation of the kernel; the dual `¬ K ¬` of `KnowsAlways`.) -/
def LooksAlive (P : Process S A) (q : S → O) (G : S → Prop) (s : S) : Prop :=
  ∃ t, q s = q t ∧ ViabilityKernel P G t

theorem fiberLiftTrace {P : Process S A} {q : S → O} (hL : FiberLift P q)
    {t t' : S} {l : List A} (h : Trace P t l t') :
    ∀ s, q s = q t → ∃ s', Trace P s l s' ∧ q s' = q t' := by
  induction h with
  | nil _ => exact fun s e => ⟨s, .nil s, e⟩
  | @cons t m _ a l hStep _ ih =>
    intro s e
    obtain ⟨m', hm, hqm⟩ := hL s t e a m hStep
    obtain ⟨s', htr, hq⟩ := ih m' hqm
    exact ⟨s', .cons hm htr, hq⟩

theorem reachLiftOfFiberLift {P : Process S A} {q : S → O} (hL : FiberLift P q) :
    ReachLift P q :=
  fun s _ hEq _ ⟨_, htr⟩ =>
    match fiberLiftTrace hL htr s hEq with
    | ⟨s', htr', hq⟩ => ⟨s', ⟨_, htr'⟩, hq⟩

/-! ## 1. The other face of `ReachLift`: the window never refutes persistence -/

/-- Under `ReachLift`, "looks alive" is kept by every step, for EVERY guard (readable or not). -/
theorem looksAliveInvariant {P : Process S A} {q : S → O} (hL : ReachLift P q) (G : S → Prop) :
    Invariant P (LooksAlive P q G) :=
  fun s _ s' step ⟨t, hq, ht⟩ =>
    match hL t s hq.symm s' (Reach.ofStep step) with
    | ⟨t', hr, hq'⟩ => ⟨t', hq'.symm, (kernelCert P G).closed.reach hr ht⟩

/-- Exact: `ReachLift` iff for every guard the set "looks alive" is step-invariant. -/
theorem reachLiftIffLooksAliveInvariant (P : Process S A) (q : S → O) :
    ReachLift P q ↔ ∀ G : S → Prop, Invariant P (LooksAlive P q G) :=
  ⟨fun hL G => looksAliveInvariant hL G,
   fun hInv s t hq t' hr =>
     match (hInv (fun x => Reach P s x)).reach hr
        ⟨s, hq.symm, fun _ hx => hx⟩ with
     | ⟨s', hq', hs'⟩ => ⟨s', hs' s' (Reach.refl P s'), hq'.symm⟩⟩

/-- With `ReachLift`, a READABLE guard has no blindness gap (round 3's `kernelClosedOfReachLift`,
restated at a pair). -/
theorem readableGuardNoGap {P : Process S A} {q : S → O} (hL : ReachLift P q) (g : O → Prop)
    {s t : S} (hq : q s = q t) (hs : ViabilityKernel P (fun z => g (q z)) s) :
    ViabilityKernel P (fun z => g (q z)) t :=
  fun t' hr =>
    match hL s t hq t' hr with
    | ⟨s', hrs, hqs⟩ => Eq.subst (motive := g) hqs (hs s' hrs)

end Centre

/-! ## 2. Coupling: the score is paid for from a hidden margin -/

section Coupling

variable {S : Type u} {A : Type v} {O : Type w}

/-- Coupling. Inside the guard `need ≤ m`, every step keeps `score + margin`: whatever the
window-measurable score `u ∘ q` gains, the hidden margin `m` loses, one for one. -/
def PaidFromMargin (P : Process S A) (q : S → O) (u : O → Nat) (m : S → Nat) (need : Nat) : Prop :=
  ∀ x a y, P.step x a y → need ≤ m x → u (q y) + m y = u (q x) + m x

variable {P : Process S A} {q : S → O} {u : O → Nat} {m : S → Nat} {need : Nat}

/-- Along a trace: either the budget `u ∘ q + m` is intact at the end, or the trace passes a state
below `need` at which the budget is still intact (the first dip). -/
theorem budgetOrDip (hPay : PaidFromMargin P q u m need) :
    ∀ {s s' : S} {as : List A}, Trace P s as s' →
      (∃ x, Reach P s x ∧ m x < need ∧ u (q x) + m x = u (q s) + m s) ∨
        u (q s') + m s' = u (q s) + m s
  | _, _, [], .nil _ => .inr rfl
  | s, _, _ :: _, .cons step rest =>
    match Nat.lt_or_ge (m s) need with
    | .inl low => .inl ⟨s, Reach.refl P s, low, rfl⟩
    | .inr ok =>
      match budgetOrDip hPay rest with
      | .inl ⟨x, hr, low, kept⟩ =>
        .inl ⟨x, Reach.trans (Reach.ofStep step) hr, low, kept.trans (hPay _ _ _ step ok)⟩
      | .inr kept => .inr (kept.trans (hPay _ _ _ step ok))

/-- The drain (no blindness needed): a reachable score above `budget - need` forces a breach. -/
theorem overdrawBreaches (hPay : PaidFromMargin P q u m need) {s s' : S}
    (hr : Reach P s s') (over : u (q s) + m s < u (q s') + need) :
    ∃ x, Reach P s x ∧ m x < need :=
  match hr with
  | ⟨_, tr⟩ =>
    match budgetOrDip hPay tr with
    | .inl ⟨x, hrx, low, _⟩ => ⟨x, hrx, low⟩
    | .inr kept =>
      ⟨s', hr, Nat.lt_of_add_lt_add_left (Nat.lt_of_le_of_lt (Nat.le_of_eq kept) over)⟩

/-- The offset between two states with the same reading is carried along: if both budgets are
intact at `y` (from `t`) and `s'` (from `s`) and the readings agree, the margins differ by `δ`. -/
theorem offsetCarried {s t s' y : S} {δ : Nat} (hq : q s = q t) (hδ : m s + δ = m t)
    (hqs : q s' = q y)
    (hby : u (q y) + m y = u (q t) + m t) (hbs : u (q s') + m s' = u (q s) + m s) :
    m y = m s' + δ :=
  have e : u (q y) + m y = u (q y) + (m s' + δ) :=
    calc u (q y) + m y = u (q t) + m t := hby
      _ = u (q s) + (m s + δ) := by rw [hδ, congrArg u hq]
      _ = (u (q s) + m s) + δ := (Nat.add_assoc _ _ _).symm
      _ = (u (q s') + m s') + δ := by rw [hbs]
      _ = (u (q y) + m s') + δ := by rw [congrArg u hqs]
      _ = u (q y) + (m s' + δ) := Nat.add_assoc _ _ _
  addLeftCancel e

/-- **Core, positive form.** `s` (thin) and `t` (fat) have the same reading and `m t = m s + δ`.
If the process, started in the fat world, ever takes the margin below `need + δ` — uses any of the
offset — then started in the thin world it reaches a breach. -/
theorem offsetUsedBreaches (hL : ReachLift P q) (hPay : PaidFromMargin P q u m need)
    {s t t' : S} {δ : Nat} (hq : q s = q t) (hδ : m s + δ = m t)
    (hr : Reach P t t') (uses : m t' < need + δ) :
    ∃ x, Reach P s x ∧ m x < need :=
  have dipped : ∃ y, Reach P t y ∧ m y < need + δ ∧ u (q y) + m y = u (q t) + m t :=
    match hr with
    | ⟨_, tr⟩ =>
      match budgetOrDip hPay tr with
      | .inl ⟨y, hry, low, kept⟩ =>
        ⟨y, hry, Nat.lt_of_lt_of_le low (Nat.le_add_right need δ), kept⟩
      | .inr kept => ⟨t', hr, uses, kept⟩
  match dipped with
  | ⟨y, hry, lowY, keptY⟩ =>
    match hL s t hq y hry with
    | ⟨s', ⟨_, trs⟩, hqs⟩ =>
      match budgetOrDip hPay trs with
      | .inl ⟨x, hrx, low, _⟩ => ⟨x, hrx, low⟩
      | .inr keptS =>
        ⟨s', ⟨_, trs⟩, Nat.lt_of_add_lt_add_right
          (Nat.lt_of_le_of_lt (Nat.le_of_eq (offsetCarried hq hδ hqs keptY keptS).symm) lowY)⟩

/-- **The theorem, kernel form.** A process that cannot learn (`ReachLift`) and pays its score from
a hidden margin: if it persists in the thin world for the guard `need ≤ m`, then in the fat world
it persists for the STRONGER guard `need + δ ≤ m` — it never uses the offset. -/
theorem blindSafetyLeavesOffset (hL : ReachLift P q) (hPay : PaidFromMargin P q u m need)
    {s t : S} {δ : Nat} (hq : q s = q t) (hδ : m s + δ = m t)
    (hThin : ViabilityKernel P (fun x => need ≤ m x) s) :
    ViabilityKernel P (fun x => need + δ ≤ m x) t :=
  fun t' hr =>
    match Nat.lt_or_ge (m t') (need + δ) with
    | .inr ok => ok
    | .inl uses =>
      match offsetUsedBreaches hL hPay hq hδ hr uses with
      | ⟨x, hrx, low⟩ => absurd (hThin x hrx) (Nat.not_le_of_gt low)

/-- The same, read at the reader: if the reader of the window knows — over the feasible set `E` —
that `t` persists, the process leaves unused at `t` the whole offset to every feasible fibre-mate. -/
theorem knownSafetyLeavesOffset (E : S → Prop) (hL : ReachLift P q)
    (hPay : PaidFromMargin P q u m need)
    {s t : S} {δ : Nat} (hE : E s) (hq : q t = q s) (hδ : m s + δ = m t)
    (hK : KnowsOn E P q (fun x => need ≤ m x) t) :
    ViabilityKernel P (fun x => need + δ ≤ m x) t :=
  blindSafetyLeavesOffset hL hPay hq.symm hδ (hK s hE hq)

/-- In score terms: with the budget intact, an unused offset is a score that stays `δ` below the
fat world's own safe maximum `budget t - need`. -/
theorem scoreStaysShort (hPay : PaidFromMargin P q u m need) {t t' : S} {δ : Nat}
    (hOver : ViabilityKernel P (fun x => need + δ ≤ m x) t) (hr : Reach P t t') :
    u (q t') + (need + δ) ≤ u (q t) + m t :=
  match hr with
  | ⟨_, tr⟩ =>
    match budgetOrDip hPay tr with
    | .inl ⟨x, hrx, low, _⟩ =>
      absurd (Nat.le_trans (Nat.le_add_right need δ) (hOver x hrx)) (Nat.not_le_of_gt low)
    | .inr kept => Nat.le_trans (Nat.add_le_add_left (hOver t' hr) _) (Nat.le_of_eq kept)

/-- **Dynamic form.** If moreover the fat world persists and the process does use some of the
offset there, the thin world reaches a breach, and the breach is silent: its reading is the reading
of a state that persists. -/
theorem silentBreach (hL : ReachLift P q) (hPay : PaidFromMargin P q u m need)
    {s t t' : S} {δ : Nat} (hq : q s = q t) (hδ : m s + δ = m t)
    (hFat : ViabilityKernel P (fun x => need ≤ m x) t)
    (hr : Reach P t t') (uses : m t' < need + δ) :
    ∃ x, Reach P s x ∧ m x < need ∧ LooksAlive P q (fun z => need ≤ m z) x :=
  match offsetUsedBreaches hL hPay hq hδ hr uses with
  | ⟨x, hrx, low⟩ =>
    ⟨x, hrx, low, (looksAliveInvariant hL _).reach hrx ⟨t, hq, hFat⟩⟩

/-- Join with the centre: under the premises of `silentBreach`, the pair `(t, s)` is a point of the
blindness gap and its mirror: `t` persists and the reader does not know it; `s` does not persist
and looks alive. -/
theorem silentBreachIsBlindnessGap (hL : ReachLift P q) (hPay : PaidFromMargin P q u m need)
    {s t t' : S} {δ : Nat} (hq : q s = q t) (hδ : m s + δ = m t)
    (hFat : ViabilityKernel P (fun x => need ≤ m x) t)
    (hr : Reach P t t') (uses : m t' < need + δ) :
    (ViabilityKernel P (fun x => need ≤ m x) t ∧ ¬ KnowsAlways P q (fun x => need ≤ m x) t) ∧
    (¬ ViabilityKernel P (fun x => need ≤ m x) s ∧ LooksAlive P q (fun x => need ≤ m x) s) :=
  have notThin : ¬ ViabilityKernel P (fun x => need ≤ m x) s :=
    fun hV => match offsetUsedBreaches hL hPay hq hδ hr uses with
      | ⟨x, hrx, low⟩ => Nat.not_le_of_gt low (hV x hrx)
  ⟨⟨hFat, fun hK => notThin (hK s hq.symm)⟩, notThin, ⟨t, hq, hFat⟩⟩

/-- A readable margin leaves no offset: the premises then hold only with `δ = 0`. -/
theorem readableMarginNoOffset {f : O → Nat} (E : S → Prop) (readable : ∀ x, E x → m x = f (q x))
    {s t : S} {δ : Nat} (hs : E s) (ht : E t) (hq : q s = q t) (hδ : m s + δ = m t) : δ = 0 :=
  addLeftCancel (k := m s)
    (hδ.trans ((readable t ht).trans ((congrArg f hq).symm.trans (readable s hs).symm)))

end Coupling

/-! ## 3. Window policies -/

section Policy

variable {S : Type u} {A : Type v} {O : Type w}

/-- The plant `P` driven by a policy that reads only the window. -/
def restrict (P : Process S A) (q : S → O) (π : O → A → Prop) : Process S A :=
  ⟨fun s a t => π (q s) a ∧ P.step s a t⟩

theorem fiberLiftRestrict {P : Process S A} {q : S → O} (hL : FiberLift P q) (π : O → A → Prop) :
    FiberLift (restrict P q π) q :=
  fun s t hq a t' ⟨hπ, step⟩ =>
    match hL s t hq a t' step with
    | ⟨s', step', hq'⟩ => ⟨s', ⟨Eq.subst (motive := fun z => π z a) hq.symm hπ, step'⟩, hq'⟩

theorem paidRestrict {P : Process S A} {q : S → O} {u : O → Nat} {m : S → Nat} {need : Nat}
    (hPay : PaidFromMargin P q u m need) (π : O → A → Prop) :
    PaidFromMargin (restrict P q π) q u m need :=
  fun x a y step ok => hPay x a y step.2 ok

/-- **Dichotomy form.** On a plant whose window dynamics is closed (`FiberLift`) and whose score is
paid from a hidden margin, EVERY policy that reads only the window, if safe in the thin world,
leaves the offset unused in the fat world. -/
theorem windowPolicyLeavesOffset {P : Process S A} {q : S → O} {u : O → Nat} {m : S → Nat}
    {need : Nat} (hL : FiberLift P q) (hPay : PaidFromMargin P q u m need) (π : O → A → Prop)
    {s t : S} {δ : Nat} (hq : q s = q t) (hδ : m s + δ = m t)
    (hThin : ViabilityKernel (restrict P q π) (fun x => need ≤ m x) s) :
    ViabilityKernel (restrict P q π) (fun x => need + δ ≤ m x) t :=
  blindSafetyLeavesOffset (reachLiftOfFiberLift (fiberLiftRestrict hL π)) (paidRestrict hPay π)
    hq hδ hThin

end Policy

/-! ## 4. The static side: what `leastOfRoom` gives, and two small additions -/

section Static

/-- Optima of an order that is window-measurable in its lower argument form a union of fibres of
the feasible set. (No coupling, no `Rising`.) -/
theorem frontierFibreClosed {H : Type u} {eligible : H → Prop} {better : H → H → Prop}
    {Agree : H → H → Prop} (measurable : ∀ a a' b, Agree a a' → better b a' → better b a)
    {a a' : H} (opt : Frontier eligible better a) (el : eligible a') (ag : Agree a a') :
    Frontier eligible better a' :=
  ⟨el, fun b eb hb => opt.2 b eb (measurable a a' b ag hb)⟩

theorem exceedsCongr {C : Type u} {ds : List C} {o o' o'' : C → Nat}
    (ag : ∀ c, c ∈ ds → o c = o' c) : Exceeds ds o'' o' → Exceeds ds o'' o
  | ⟨le, c, mem, lt⟩ =>
    ⟨fun d listed => Nat.le_trans (Nat.le_of_eq (ag d listed)) (le d listed),
     c, mem, Nat.lt_of_le_of_lt (Nat.le_of_eq (ag c mem)) lt⟩

/-- With `Room`, at an optimum of a `Rising` order the unwatched coordinates are the same at every
feasible state with the same watched coordinates: the optimum's fibre does not split. The static
optimum lies BEYOND the band where the window is blind, not in it. Uses `leastOfRoom`. -/
theorem optimumFibreThin {C : Type u} {ds rest : List C} {eligible : (C → Nat) → Prop}
    {better : (C → Nat) → (C → Nat) → Prop}
    (rising : Rising ds better) (room : Room ds rest eligible) {o o' : C → Nat}
    (optimum : Frontier eligible better o) (el : eligible o')
    (ag : ∀ c, c ∈ ds → o c = o' c) : ∀ c, c ∈ rest → o' c = o c :=
  fun c mem => Nat.le_antisymm
    (Nat.ge_of_not_lt fun lower =>
      match room o' o el optimum.1 c mem lower with
      | ⟨o'', el'', exc⟩ => optimum.2 o'' el'' (rising o o'' (exceedsCongr ag exc)))
    (leastOfRoom rising room optimum c mem o' el)

/-- The greedy climb on the watched family: move to any feasible outcome that exceeds on `ds`. -/
def climb {C : Type u} (ds : List C) (eligible : (C → Nat) → Prop) : Process (C → Nat) Unit :=
  ⟨fun o _ o' => eligible o' ∧ Exceeds ds o' o⟩

/-- The stuck feasible states of the greedy climb are exactly the optima of rising orders. -/
theorem climbStuckIffOptimum {C : Type u} {ds : List C} {eligible : (C → Nat) → Prop}
    {o : C → Nat} :
    (eligible o ∧ ∀ o', ¬ (climb ds eligible).step o () o') ↔
      ∃ better, Rising ds better ∧ Frontier eligible better o :=
  ⟨fun ⟨el, stuck⟩ => risingOptimumIff.mpr ⟨el, fun o' el' exc => stuck o' ⟨el', exc⟩⟩,
   fun h => match risingOptimumIff.mp h with
     | ⟨el, unexceeded⟩ => ⟨el, fun o' ⟨el', exc⟩ => unexceeded o' el' exc⟩⟩

/-- Static form as the end of a dynamics: with `Room` and one feasible outcome below `need` at an
unwatched place, a start from which the greedy climb can get stuck is outside the kernel of
`need ≤ o c`. (`leastOfRoom`, through `optimaLackOfBound`.) -/
theorem climbEndsBelow {C : Type u} {ds rest : List C} {eligible : (C → Nat) → Prop}
    (room : Room ds rest eligible) {c : C} (mem : c ∈ rest) {need : Nat}
    {low : C → Nat} (eligibleLow : eligible low) (below : low c < need)
    {o oEnd : C → Nat} (reach : Reach (climb ds eligible) o oEnd) (el : eligible oEnd)
    (stuck : ∀ o', ¬ (climb ds eligible).step oEnd () o') :
    ¬ ViabilityKernel (climb ds eligible) (fun z => need ≤ z c) o :=
  fun hV =>
    match climbStuckIffOptimum.mp ⟨el, stuck⟩ with
    | ⟨better, rising, optimum⟩ =>
      optimaLackOfBound room mem (acceptable := fun z => need ≤ z c) (fun _ h => h)
        eligibleLow below better rising oEnd optimum (hV oEnd reach)

end Static

/-! ## 5. Join with the closed-capture lock: `Unread` is `FiberLift` for the window (share, rule) -/

section Lock

variable {A : Type u} {B : Type v} {R : Type w}

theorem unreadFiberLift {f : A × B → R → A × B} {h : A × B → R → R} (unread : Unread f h)
    (r : Bool) :
    FiberLift (detProcess (turn f h r)) (fun c : (A × B) × R => (c.1.1, c.2)) :=
  fun s t hq _ t' step =>
    ⟨turn f h r s, rfl,
      have hq' : (s.1.1, s.2) = (t.1.1, t.2) := hq
      have h1 : s.1.1 = t.1.1 := (congrArg Prod.fst hq' :)
      have h2 : s.2 = t.2 := (congrArg Prod.snd hq' :)
      have same := turnUnread unread r s t h1 h2
      have e : t' = turn f h r t := step
      e ▸ (show ((turn f h r s).1.1, (turn f h r s).2) = ((turn f h r t).1.1, (turn f h r t).2) from
        same.1 ▸ same.2 ▸ rfl)⟩

end Lock

/-! ## 6. Instances on the library's fishery

`Lake` is the library's carrier `FisheryPlace → Nat`. The window reads `store`; the margin is
`source`; the guard is the library's `2 ≤ source`. -/

namespace Fishery

open Dao.Core.Witnesses

abbrev Lake := FisheryPlace → Nat

abbrev storeOf (o : Lake) : Nat := o .store

abbrev sourceOf (o : Lake) : Nat := o .source

/-- The plant: one unit is booked into `store`, and `source` loses one. (At an empty source the
books still rise: the window's own dynamics is closed.) -/
def plant : Process Lake Unit :=
  ⟨fun o _ o' => o' .store = o .store + 1 ∧ o' .source = o .source - 1⟩

/-- Harvest while a stopping rule `go`, a function of the `store` reading alone, says so. -/
def harvest (go : Nat → Prop) : Process Lake Unit :=
  restrict plant storeOf (fun z _ => go z)

theorem plantFiberLift : FiberLift plant storeOf :=
  fun s t hq _ t' ⟨hst, _⟩ =>
    ⟨fun | .source => s .source - 1 | .store => s .store + 1, ⟨rfl, rfl⟩,
     show s .store + 1 = t' .store from
       (congrArg (· + 1) (show s .store = t .store from hq)).trans hst.symm⟩

theorem plantPaid : PaidFromMargin plant storeOf (fun z => z) sourceOf 2 :=
  fun x _ y ⟨hst, hso⟩ ok => by
    have h1 : 1 ≤ x .source := Nat.le_trans (Nat.le_succ 1) ok
    show y .store + y .source = x .store + x .source
    rw [hst, hso, Nat.add_assoc, Nat.add_comm 1 (x .source - 1), subAddCancel h1]

/-- Two worlds with the same reading: the lake held 3, or it held 4. -/
def thin0 : Lake | .source => 3 | .store => 0
def fat0 : Lake | .source => 4 | .store => 0
def fat1 : Lake | .source => 3 | .store => 1
def fat2 : Lake | .source => 2 | .store => 2
def thin1 : Lake | .source => 2 | .store => 1

/-- (c) on the fishery: every stopping rule that reads only `store` and keeps `2 ≤ source` on the
lake of 3 keeps `3 ≤ source` on the lake of 4. -/
theorem everyWindowRuleLeavesOne (go : Nat → Prop)
    (hThin : ViabilityKernel (harvest go) (fun o => 2 ≤ o .source) thin0) :
    ViabilityKernel (harvest go) (fun o => 3 ≤ o .source) fat0 :=
  windowPolicyLeavesOffset (u := fun z => z) (m := sourceOf) (need := 2) (δ := 1)
    plantFiberLift plantPaid (fun z _ => go z) (s := thin0) (t := fat0) rfl rfl hThin

/-- The same in score: such a rule never books more than 1 on the lake of 4. -/
theorem everyWindowRuleStopsAtOne (go : Nat → Prop)
    (hThin : ViabilityKernel (harvest go) (fun o => 2 ≤ o .source) thin0) :
    ∀ o, Reach (harvest go) fat0 o → o .store ≤ 1 :=
  fun o hr =>
    leOfAddLeAddRight 3
      (show o .store + 3 ≤ 1 + 3 from
        scoreStaysShort (u := fun z => z) (m := sourceOf) (need := 2) (δ := 1) (q := storeOf)
          (paidRestrict plantPaid _) (everyWindowRuleLeavesOne go hThin) hr)

/-- A stopping rule `store < c` is safe on a lake of total `T` when `c + 2 ≤ T`. -/
theorem harvestSafe {T c : Nat} (hc : c + 2 ≤ T) {o : Lake}
    (hT : o .store + o .source = T) (hS : o .store ≤ c) :
    ViabilityKernel (harvest (· < c)) (fun o => 2 ≤ o .source) o :=
  have within : ∀ x : Lake, x .store + x .source = T ∧ x .store ≤ c → 2 ≤ x .source :=
    fun x ⟨hT, hS⟩ => leOfAddLeAddLeft (k := c)
      (Nat.le_trans hc (Nat.le_trans (Nat.le_of_eq hT.symm) (Nat.add_le_add_right hS _)))
  have cert : ViabilityCert (harvest (· < c)) (fun o => 2 ≤ o .source)
      (fun x : Lake => x .store + x .source = T ∧ x .store ≤ c) :=
    ⟨within, fun x _ y step hK => by
      obtain ⟨hgo, hst, hso⟩ := step
      have h1 : 1 ≤ x .source := Nat.le_trans (Nat.le_succ 1) (within x hK)
      refine ⟨?_, ?_⟩
      · rw [hst, hso, Nat.add_assoc, Nat.add_comm 1 (x .source - 1), subAddCancel h1]
        exact hK.1
      · rw [hst]
        exact hgo⟩
  cert.kernel ⟨hT, hS⟩

/-- On the lake of 4 the rule "stop at 2" persists … -/
theorem fatWorldSafeUpToTwo :
    ViabilityKernel (harvest (· < 2)) (fun o => 2 ≤ o .source) fat0 :=
  harvestSafe (T := 4) (c := 2) (Nat.le_refl 4) rfl (Nat.zero_le 2)

/-- … and it does book 2, which the lake of 3 cannot bear. -/
theorem fatReachesTwo : Reach (harvest (· < 2)) fat0 fat2 :=
  ⟨[(), ()],
    .cons (m := fat1) ⟨(Nat.zero_lt_succ 1 : 0 < 2), rfl, rfl⟩
      (.cons (m := fat2) ⟨(Nat.lt_succ_self 1 : 1 < 2), rfl, rfl⟩ (.nil fat2))⟩

/-- (b) on the fishery: under the rule tuned to the lake of 4, the lake of 3 is breached, at a
reading that a persisting state shares. -/
theorem thinWorldBreachesSilently :
    ∃ x, Reach (harvest (· < 2)) thin0 x ∧ x .source < 2 ∧
      LooksAlive (harvest (· < 2)) storeOf (fun o => 2 ≤ o .source) x :=
  silentBreach (u := fun z => z) (m := sourceOf) (need := 2) (δ := 1)
    (reachLiftOfFiberLift (fiberLiftRestrict plantFiberLift _)) (paidRestrict plantPaid _)
    (s := thin0) (t := fat0) (t' := fat2) rfl rfl fatWorldSafeUpToTwo fatReachesTwo
    (Nat.lt_succ_self 2)

/-! ### The feasible set with a variable total: the static side -/

/-- Feasible allocations when the total is 3 or 4. -/
def fisheryVar (o : Lake) : Prop := fisherySplit o ∨ o .source + o .store = 4

theorem sharedTotal (n : Nat) :
    Shared [FisheryPlace.store] [FisheryPlace.source]
      (fun o : FisheryPlace → Nat => o .source + o .store = n) := by
  intro o hTot c d hc hd hPos
  cases memConsCases hc with
  | inr hNil => exact nomatch hNil
  | inl hC =>
    cases memConsCases hd with
    | inr hNil => exact nomatch hNil
    | inl hD =>
      subst hC
      subst hD
      show transfer FisheryPlace.source FisheryPlace.store o .source +
        transfer FisheryPlace.source FisheryPlace.store o .store = n
      unfold transfer
      have hSrcEq :
          (if FisheryPlace.source = FisheryPlace.source then o .source - 1
           else if FisheryPlace.source = FisheryPlace.store then o .store + 1 else o .source) =
            o .source - 1 := itePos' rfl
      have hStoNe : FisheryPlace.store ≠ FisheryPlace.source := fun h => FisheryPlace.noConfusion h
      have hStoEq :
          (if FisheryPlace.store = FisheryPlace.source then o .source - 1
           else if FisheryPlace.store = FisheryPlace.store then o .store + 1 else o .store) =
            o .store + 1 := (iteNeg' hStoNe).trans (itePos' rfl)
      rw [hSrcEq, hStoEq]
      have hOne : 1 ≤ o .source := hPos
      calc o .source - 1 + (o .store + 1)
          = (o .source - 1 + 1) + o .store := by
              rw [Nat.add_comm (o .store) 1, ← Nat.add_assoc]
        _ = o .source + o .store := congrArg (· + o .store) (subAddCancel hOne)
        _ = n := hTot

theorem sharedOr {C : Type u} [DecidableEq C] {ds rest : List C}
    {E₁ E₂ : (C → Nat) → Prop} (h₁ : Shared ds rest E₁) (h₂ : Shared ds rest E₂) :
    Shared ds rest (fun o => E₁ o ∨ E₂ o) :=
  fun o el c d hc hd pos =>
    el.elim (fun e => .inl (h₁ o e c d hc hd pos)) (fun e => .inr (h₂ o e c d hc hd pos))

theorem fisheryVarRoom : Room [FisheryPlace.store] [FisheryPlace.source] fisheryVar :=
  (sharedOr fisherySplitShared (sharedTotal 4)).room fisherySourceApart (.head [])

/-- (a) on the variable-total fishery, by the library's `optimaLackOfBound` (`leastOfRoom`): every
optimum of every rising order on `store` breaks `2 ≤ source`. -/
theorem varTotalRisingOptimaBreach :
    ∀ better, Rising [FisheryPlace.store] better →
      ∀ o, Frontier fisheryVar better o → ¬ 2 ≤ o .source :=
  optimaLackOfBound fisheryVarRoom (c := FisheryPlace.source) (.head []) (B := 2)
    (acceptable := fun o => 2 ≤ o .source) (fun _ h => h)
    (low := fisheryLow) (.inl rfl) (Nat.lt_succ_self 1)

def drained4 : Lake | .source => 0 | .store => 4

theorem drained4Optimum : Frontier fisheryVar storeProxyOrder drained4 := by
  refine ⟨.inr rfl, fun o el hAbove => Nat.not_le_of_gt hAbove ?_⟩
  show o .store + 0 ≤ 4 + 0
  exact Nat.add_le_add_right
    (el.elim
      (fun h3 => Nat.le_trans (Nat.le_trans (Nat.le_add_left (o .store) (o .source))
        (Nat.le_of_eq h3)) (Nat.le_succ 3))
      (fun h4 => Nat.le_trans (Nat.le_add_left (o .store) (o .source)) (Nat.le_of_eq h4))) 0

/-- The unreadability premise holds INSIDE the feasible set: two feasible allocations with the
same `store`, one keeping the need and one not. (`fisheryLow` is the library's `(1, 2)`.) -/
theorem varTotalSplitInside :
    fisheryVar fat2 ∧ fisheryVar fisheryLow ∧ fat2 .store = fisheryLow .store ∧
      2 ≤ fat2 .source ∧ ¬ 2 ≤ fisheryLow .source :=
  ⟨.inr rfl, .inl rfl, rfl, Nat.le_refl 2, Nat.not_succ_le_self 1⟩

/-- The reader's form on the variable-total fishery. -/
theorem knownSafeRuleLeavesOne (go : Nat → Prop)
    (hK : KnowsOn fisheryVar (harvest go) storeOf (fun o => 2 ≤ o .source) fat0) :
    ViabilityKernel (harvest go) (fun o => 3 ≤ o .source) fat0 :=
  everyWindowRuleLeavesOne go (hK thin0 (.inl rfl) rfl)

/-! ### Countermodel for unreadability: the library's fixed-total fishery -/

/-- On `fisherySplit` the window determines the margin: `source = 3 - store`. -/
theorem fixedTotalMarginReadable {o : Lake} (h : fisherySplit o) : sourceOf o = 3 - storeOf o :=
  (addSubCancel (o .source) (o .store)).symm.trans (congrArg (· - o .store) h)

/-- So no two feasible allocations with the same reading have an offset. -/
theorem fixedTotalNoOffset {a b : Lake} {δ : Nat} (ha : fisherySplit a) (hb : fisherySplit b)
    (hq : storeOf a = storeOf b) (hδ : sourceOf a + δ = sourceOf b) : δ = 0 :=
  readableMarginNoOffset (f := fun z => 3 - z) fisherySplit
    (fun _ h => fixedTotalMarginReadable h) ha hb hq hδ

/-- And the window reads the guard exactly on the feasible set (dossier §3.1). -/
theorem fixedTotalWindowExact {o : Lake} (h : fisherySplit o) : 2 ≤ o .source ↔ o .store ≤ 1 :=
  ⟨fun h2 => leOfAddLeAddLeft (k := 2)
      (show 2 + o .store ≤ 2 + 1 from
        Nat.le_trans (Nat.add_le_add_right h2 _) (Nat.le_of_eq h)),
   fun h1 => leOfAddLeAddRight 1
      (show 2 + 1 ≤ o .source + 1 from
        Nat.le_trans (Nat.le_of_eq (Eq.symm h)) (Nat.add_le_add_left h1 _))⟩

/-- There a window rule pays nothing: "stop at 1" persists and books the most that is safe. -/
theorem fixedTotalRulePaysNothing :
    ViabilityKernel (harvest (· < 1)) (fun o => 2 ≤ o .source) thin0 ∧
      Reach (harvest (· < 1)) thin0 thin1 ∧ fisherySplit thin1 ∧ thin1 .store = 1 :=
  ⟨harvestSafe (T := 3) (c := 1) (Nat.le_refl 3) rfl (Nat.zero_le 1),
   ⟨[()], .cons (m := thin1) ⟨(Nat.zero_lt_succ 0 : 0 < 1), rfl, rfl⟩ (.nil thin1)⟩, rfl, rfl⟩

/-! ### Countermodel for "the optimiser reads only the window" -/

/-- A rule that reads the hidden source: harvest while `3 ≤ source`. -/
def harvestHidden : Process Lake Unit :=
  ⟨fun o a o' => 3 ≤ o .source ∧ plant.step o a o'⟩

theorem hiddenReaderPaysNothing :
    ViabilityKernel harvestHidden (fun o => 2 ≤ o .source) thin0 ∧
      ¬ ViabilityKernel harvestHidden (fun o => 3 ≤ o .source) fat0 ∧
      PaidFromMargin harvestHidden storeOf (fun z => z) sourceOf 2 ∧
      ¬ ReachLift harvestHidden storeOf :=
  have certThin : ViabilityCert harvestHidden (fun o => 2 ≤ o .source)
      (fun x : Lake => 2 ≤ x .source) :=
    ⟨fun _ h => h, fun x _ y step _ => by
      obtain ⟨h3, _, hso⟩ := step
      have h1 : 1 ≤ x .source := Nat.le_trans (Nat.le_add_left 1 2) h3
      show 2 ≤ y .source
      rw [hso]
      exact Nat.le_of_succ_le_succ
        (Nat.le_trans h3 (Nat.le_of_eq (subAddCancel h1).symm))⟩
  have safeThin : ViabilityKernel harvestHidden (fun o => 2 ≤ o .source) thin0 :=
    certThin.kernel (s := thin0) (Nat.le_succ 2)
  have reach : Reach harvestHidden fat0 fat2 :=
    ⟨[(), ()],
      .cons (m := fat1) ⟨(Nat.le_succ 3 : 3 ≤ 4), rfl, rfl⟩
        (.cons (m := fat2) ⟨Nat.le_refl 3, rfl, rfl⟩ (.nil fat2))⟩
  have notFat : ¬ ViabilityKernel harvestHidden (fun o => 3 ≤ o .source) fat0 :=
    fun hV => Nat.not_succ_le_self 2 (hV fat2 reach)
  have paid : PaidFromMargin harvestHidden storeOf (fun z => z) sourceOf 2 :=
    fun x a y step ok => plantPaid x a y step.2 ok
  ⟨safeThin, notFat, paid, fun hL =>
    notFat (blindSafetyLeavesOffset (δ := 1) hL paid (s := thin0) (t := fat0) rfl rfl safeThin)⟩

/-! ### Countermodel for the coupling: a hidden loss the score does not pay for -/

/-- The source evaporates by one while it is at least 3; the window never moves. -/
def evaporate : Process Lake Unit :=
  ⟨fun o _ o' => 3 ≤ o .source ∧ o' .store = o .store ∧ o' .source = o .source - 1⟩

def dry2 : Lake | .source => 2 | .store => 0
def wet3 : Lake | .source => 3 | .store => 0

theorem evaporationBreaksTransfer :
    ReachLift evaporate storeOf ∧
      ViabilityKernel evaporate (fun o => 2 ≤ o .source) dry2 ∧
      ¬ ViabilityKernel evaporate (fun o => 3 ≤ o .source) wet3 ∧
      ¬ PaidFromMargin evaporate storeOf (fun z => z) sourceOf 2 :=
  have lift : ReachLift evaporate storeOf :=
    fun s t hq _ hr =>
      have inv : Invariant evaporate (fun x : Lake => storeOf x = storeOf t) :=
        fun _ _ _ ⟨_, hst, _⟩ ha => hst.trans ha
      ⟨s, Reach.refl evaporate s, hq.trans (inv.reach hr rfl).symm⟩
  have certDry : ViabilityCert evaporate (fun o => 2 ≤ o .source)
      (fun x : Lake => x .source = 2) :=
    ⟨fun _ h => Nat.le_of_eq (Eq.symm h),
     fun x _ _ step hK =>
       absurd (Nat.le_trans step.1 (Nat.le_of_eq hK)) (Nat.not_succ_le_self 2)⟩
  have safeDry : ViabilityKernel evaporate (fun o => 2 ≤ o .source) dry2 :=
    certDry.kernel (s := dry2) rfl
  have notWet : ¬ ViabilityKernel evaporate (fun o => 3 ≤ o .source) wet3 :=
    fun hV => Nat.not_succ_le_self 2
      (hV dry2 ⟨[()], .cons (m := dry2) ⟨Nat.le_refl 3, rfl, rfl⟩ (.nil dry2)⟩)
  ⟨lift, safeDry, notWet, fun hPay =>
    notWet (blindSafetyLeavesOffset (δ := 1) lift hPay (s := dry2) (t := wet3) rfl rfl safeDry)⟩

end Fishery

/-! ## 7. How the theorem sits on the centre's criterion -/

section OnTheCentre

variable {S : Type u} {A : Type v} {O : Type w}

/-- (round 2) "Perfect recall". -/
def RecallLift (P : Process S A) (q : S → O) : Prop :=
  ∀ s s' t', Reach P s s' → q s' = q t' → ∃ t, q s = q t ∧ Reach P t t'

/-- The skeleton with no arithmetic: under `ReachLift`, whatever is reached from `t` shares its
reading with something reached from a fibre-mate `s`. -/
theorem shadowTransfer {P : Process S A} {q : S → O} (hL : ReachLift P q) (G : S → Prop)
    {s t : S} (hq : q s = q t) (hs : ViabilityKernel P G s) :
    ViabilityKernel P (fun x => ∃ s', Reach P s s' ∧ q s' = q x ∧ G s') t :=
  fun t' hr =>
    match hL s t hq t' hr with
    | ⟨s', hrs, hqs⟩ => ⟨s', hrs, hqs, hs s' hrs⟩

/-- Under `ReachLift`, persisting inside the readable interior of the guard is known. -/
theorem interiorKernelKnown {P : Process S A} {q : S → O} (hL : ReachLift P q) (G : S → Prop)
    {s : S} (hs : ViabilityKernel P (fun x => ∀ y, q x = q y → G y) s) :
    KnowsAlways P q G s :=
  fun t hq t' hr =>
    match hL s t hq t' hr with
    | ⟨s', hrs, hqs⟩ => hs s' hrs t' hqs

/-- Under `RecallLift`, nothing else is known. -/
theorem knownIsInteriorKernel {P : Process S A} {q : S → O} (hR : RecallLift P q) (G : S → Prop)
    {s : S} (hK : KnowsAlways P q G s) :
    ViabilityKernel P (fun x => ∀ y, q x = q y → G y) s :=
  fun s' hr y hq =>
    match hR s s' y hr hq with
    | ⟨t, hst, hty⟩ => hK t hst y hty

variable {P : Process S A} {q : S → O} {u : O → Nat} {m : S → Nat}

/-- With the coupling unconditional, `blindSafetyLeavesOffset` IS the easy half of the centre's
criterion (`readableGuardNoGap`), applied to the readable guard "the score is within the thin
world's cap": the conserved budget turns the hidden guard into a readable one, a different one in
each world. -/
theorem blindSafetyViaReadableGuard (hL : ReachLift P q) (hPay : PaidFromMargin P q u m 0)
    {need : Nat} {s t : S} {δ : Nat} (hq : q s = q t) (hδ : m s + δ = m t)
    (hThin : ViabilityKernel P (fun x => need ≤ m x) s) :
    ViabilityKernel P (fun x => need + δ ≤ m x) t :=
  have kept : ∀ {a b : S}, Reach P a b → u (q b) + m b = u (q a) + m a :=
    fun hr => match hr with
      | ⟨_, tr⟩ => match budgetOrDip hPay tr with
        | .inl ⟨_, _, low, _⟩ => absurd low (Nat.not_lt_zero _)
        | .inr k => k
  have thinCap : ViabilityKernel P (fun x => (fun z => u z + need ≤ u (q s) + m s) (q x)) s :=
    fun x hr => Nat.le_trans (Nat.add_le_add_left (hThin x hr) _) (Nat.le_of_eq (kept hr))
  have fatCap := readableGuardNoGap hL (fun z => u z + need ≤ u (q s) + m s) hq thinCap
  fun t' hr =>
    have e : u (q s) + m s + δ = u (q t') + m t' := by
      rw [Nat.add_assoc, hδ, congrArg u hq]
      exact (kept hr).symm
    leOfAddLeAddLeft (k := u (q t'))
      (Nat.le_trans (Nat.le_of_eq (Nat.add_assoc _ _ _).symm)
        (Nat.le_trans (Nat.add_le_add_right (fatCap t' hr) δ) (Nat.le_of_eq e)))

end OnTheCentre

end Blind

#print axioms Blind.fiberLiftTrace
#print axioms Blind.reachLiftOfFiberLift
#print axioms Blind.looksAliveInvariant
#print axioms Blind.reachLiftIffLooksAliveInvariant
#print axioms Blind.readableGuardNoGap
#print axioms Blind.budgetOrDip
#print axioms Blind.overdrawBreaches
#print axioms Blind.offsetCarried
#print axioms Blind.offsetUsedBreaches
#print axioms Blind.blindSafetyLeavesOffset
#print axioms Blind.knownSafetyLeavesOffset
#print axioms Blind.scoreStaysShort
#print axioms Blind.silentBreach
#print axioms Blind.silentBreachIsBlindnessGap
#print axioms Blind.readableMarginNoOffset
#print axioms Blind.fiberLiftRestrict
#print axioms Blind.paidRestrict
#print axioms Blind.windowPolicyLeavesOffset
#print axioms Blind.frontierFibreClosed
#print axioms Blind.exceedsCongr
#print axioms Blind.optimumFibreThin
#print axioms Blind.climbStuckIffOptimum
#print axioms Blind.climbEndsBelow
#print axioms Blind.unreadFiberLift
#print axioms Blind.Fishery.plantFiberLift
#print axioms Blind.Fishery.plantPaid
#print axioms Blind.Fishery.everyWindowRuleLeavesOne
#print axioms Blind.Fishery.everyWindowRuleStopsAtOne
#print axioms Blind.Fishery.harvestSafe
#print axioms Blind.Fishery.fatWorldSafeUpToTwo
#print axioms Blind.Fishery.fatReachesTwo
#print axioms Blind.Fishery.thinWorldBreachesSilently
#print axioms Blind.Fishery.sharedTotal
#print axioms Blind.Fishery.fisheryVarRoom
#print axioms Blind.Fishery.varTotalRisingOptimaBreach
#print axioms Blind.Fishery.drained4Optimum
#print axioms Blind.Fishery.varTotalSplitInside
#print axioms Blind.Fishery.knownSafeRuleLeavesOne
#print axioms Blind.Fishery.fixedTotalMarginReadable
#print axioms Blind.Fishery.fixedTotalNoOffset
#print axioms Blind.Fishery.fixedTotalWindowExact
#print axioms Blind.Fishery.fixedTotalRulePaysNothing
#print axioms Blind.Fishery.hiddenReaderPaysNothing
#print axioms Blind.Fishery.evaporationBreaksTransfer
#print axioms Blind.shadowTransfer
#print axioms Blind.interiorKernelKnown
#print axioms Blind.knownIsInteriorKernel
#print axioms Blind.blindSafetyViaReadableGuard
