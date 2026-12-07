import Becoming.Exhaustion
import Becoming.DrawnBeyond
import Becoming.RunTurns
import Becoming.DeadlineCore

/-!
# When success spends its reserve, and what it takes to start again

Requests grow strictly with visible success alone. Each paid unit adds one to success. While
reserve is positive, payment is the smaller of demand and reserve plus the initial request b.
Given balance, total inflow at most b, and positive b and first two reserves, payment rises
initially and reserve first empties by step r 0 + 1. The stop rule makes payment zero there.
With exactly b entering reserve per drawing step, a strict fall from one drawing step to the
next occurs iff twice the earlier payment exceeds the earlier reserve plus twice b. The first
overlarge request spends everything available. From five units payment falls before depletion;
from ten it rises until the stop. Clearing success, refilling one unit a step and restarting
at capacity M give a full-state period n + M, where n is first depletion. Walls vary supply,
refill, restart and clearing separately. On a monotone band with only two rests, the basin
boundary fixes both switching pushes. The threshold selects the same endpoint at
every time from H onward (`two_rest_stays`). Either push can be smaller, or they can tie.

Joins by proof: capped_turn uses more_accumulates, rise_lowers_beyond_inflow and
RunTurns.turns_where_order_breaks on the time index, comparing its drawn takes. The cycle calls
capped_turn, Flow.restores and Law.orbit_mul. The band calls BandRest.rests_on_band and
RegimeMargin.leading_exact. TurningInTime (rising use meets stock) and EvolutionaryDrawdown
(selection depletes a cohort) are neighbouring mechanisms, with no case identification.
-/

namespace Becoming
namespace Reversal

def PositiveThrough (r : Nat → Nat) (t : Nat) : Prop := ∀ j, j ≤ t → 0 < r j

/-- The first empty reserve, the initial rise, and a pair of successive comparisons that turn. -/
def TurnAt (r a : Nat → Nat) (n : Nat) : Prop :=
  2 ≤ n ∧ n ≤ r 0 + 1 ∧ r n = 0 ∧ a n = 0 ∧ (∀ i, i < n → 0 < r i) ∧
  a 0 < a 1 ∧ ∃ k, k + 1 < n ∧ a k ≤ a (k + 1) ∧ a (k + 2) < a (k + 1)

theorem capped_turn {F : Type} (L : Flow F Bool) (W : Web F Bool) (f : F) (q : Nat → Nat)
    (balance : L.Balances W) (rising : ∀ x y, x < y → q x < q y) :
    let s := fun t => W.level t true
    let r := fun t => W.level t false
    let a := fun t => L.take t f false
    let b := q (s 0)
    0 < b → 0 < r 0 → 0 < r 1 → (∀ t, r t = 0 → a t = 0) →
    (∀ t, PositiveThrough r t → L.inflow [true, false] t ≤ b ∧
      a t = min (q (s t)) (r t + b) ∧ s (t + 1) = s t + a t) →
    ∃ n, TurnAt r a n := by
  intro s r a b base r0 r1 stops funded
  have earlier {t i} (p : PositiveThrough r t) (le : i ≤ t) : PositiveThrough r i :=
    fun j hj => p j (Nat.le_trans hj le)
  have p0 : PositiveThrough r 0 := fun j le => Nat.eq_zero_of_le_zero le ▸ r0
  have p1 : PositiveThrough r 1 := fun j le => (Nat.lt_or_eq_of_le le).elim
    (fun lt => p0 j (Nat.le_of_lt_succ lt)) (fun e => e ▸ r1)
  have minAbove {v x y : Nat} (hx : v ≤ x) (hy : v ≤ y) : v ≤ min x y := by
    show v ≤ (if x ≤ y then x else y)
    cases Nat.decLe x y with
    | isTrue _ => exact hx
    | isFalse _ => exact hy
  have success : ∀ t, PositiveThrough r t → s 0 ≤ s t := by
    intro t
    induction t with
    | zero => exact fun _ => Nat.le_refl _
    | succ t ih =>
      intro p
      have prev := earlier p (Nat.le_succ t)
      rw [(funded t prev).2.2]
      exact Nat.le_trans (ih prev) (Nat.le_add_right _ _)
  have paid {t} (p : PositiveThrough r t) : b ≤ a t := by
    rw [(funded t p).2.1]
    exact minAbove ((Nat.lt_or_eq_of_le (success t p)).elim
      (fun lt => Nat.le_of_lt (rising _ _ lt)) (fun eq => Nat.le_of_eq (congrArg q eq)))
      (Nat.le_add_left _ _)
  have over {t} (p : PositiveThrough r t) (pos : 0 < t) : b < a t := by
    have gain := more_accumulates (g := s) (T := 0) (n := t) (by
      intro i lt
      rw [Nat.zero_add]
      have pre := earlier p (Nat.le_of_lt lt)
      show s i < s (i + 1)
      rw [(funded i pre).2.2]
      exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le base (paid pre)))
    rw [Nat.zero_add] at gain
    rw [(funded t p).2.1]
    exact minAbove (rising _ _ (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) gain))
      ((Nat.add_comm (r t) b) ▸ Nat.lt_add_of_pos_right (p t (Nat.le_refl t)))
  have budget {t} (p : PositiveThrough r t) : r (t + 1) + a t ≤ r t + b := by
    have h := balance.rise_lowers_beyond_inflow (ds := [true]) (rest := [false]) (t := t)
    change s (t + 1) + r (t + 1) ≤ s t + r t + L.inflow [true, false] t at h
    rw [(funded t p).2.2, Nat.add_assoc, Nat.add_comm (a t), Nat.add_assoc] at h
    exact Nat.le_trans (Naturals.le_of_add_le_add_left h) (Nat.add_le_add_left (funded t p).1 _)
  have first : a 0 = b := (funded 0 p0).2.1.trans (if_pos (Nat.le_add_left b (r 0)))
  have left : ∀ i, PositiveThrough r i → r (i + 1) + i ≤ r 0 := by
    intro i
    induction i with
    | zero =>
      intro p
      have h := budget p
      rw [first] at h
      exact le_of_add_le_add_right b h
    | succ i ih =>
      intro p
      have h := over p (Nat.zero_lt_succ i)
      have fall : r (i + 2) + 1 ≤ r (i + 1) := le_of_add_le_add_right b (by
        rw [Nat.add_assoc, Nat.add_comm 1 b]
        exact Nat.le_trans (Nat.add_le_add_left h _) (budget p))
      rw [show r (i+2) + (i+1) = (r (i+2)+1)+i from Nat.add_right_comm _ i 1]
      exact Nat.le_trans (Nat.add_le_add_right fall i) (ih (earlier p (Nat.le_succ i)))
  obtain all | ⟨n, bound, empty, before⟩ := first_of_decided
    (P := fun i => 0 < r i) (Q := fun i => r i = 0)
    (fun i => (Nat.eq_zero_or_pos (r i)).symm) (r 0 + 1)
  · have bound := left (r 0) (earlier all (Nat.le_succ _))
    have pos := all _ (Nat.le_refl _)
    exact False.elim (Nat.not_lt_of_ge bound (Nat.lt_add_of_pos_left pos))
  · cases n with
    | zero => exact False.elim (Nat.ne_of_gt r0 empty)
    | succ m =>
      cases m with
      | zero => exact False.elim (Nat.ne_of_gt r1 empty)
      | succ m =>
        have rise : a 0 < a 1 := first ▸ over p1 (Nat.zero_lt_succ 0)
        have pre : PositiveThrough r (m + 1) := fun i le => before i (Nat.lt_succ_of_le le)
        have gone := stops _ empty
        have clock (i : Nat) : Law.orbit Nat.succ 0 i = i :=
          (Law.succ_orbit 0 i).trans (Nat.zero_add i)
        have fail : ¬ a (Law.orbit Nat.succ 0 (m + 1)) ≤ a (Law.orbit Nat.succ 0 (m + 2)) := by
          rw [clock, clock, gone]
          exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le base (paid pre))
        obtain ⟨k, hk, up, down⟩ := RunTurns.turns_where_order_breaks
          (rel := fun i j => a i ≤ a j) (g := Nat.succ) (x := 0) (fun _ _ => Nat.decLe _ _)
          (Nat.le_of_lt rise) fail
        change a (Law.orbit Nat.succ 0 k) ≤ a (Law.orbit Nat.succ 0 (k+1)) at up
        change ¬ a ((Law.orbit Nat.succ 0 k)+1) ≤ a ((Law.orbit Nat.succ 0 (k+1))+1) at down
        rw [clock, clock] at up down
        exact ⟨_, Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m)), bound, empty, gone,
          before, rise, k, Nat.succ_lt_succ hk, up, Nat.lt_of_not_le down⟩

/-! ## Release, recovery and restart -/

structure State where
  drawing : Bool
  success : Nat
  reserve : Nat
  deriving DecidableEq

def start (M : Nat) : State := ⟨true, 0, M⟩

def draw (q supply : Nat → Nat) (x : State) : Nat :=
  min (q x.success) (x.reserve + supply x.success)

def activeTake (q supply : Nat → Nat) (x : State) : Nat :=
  if x.drawing then draw q supply x else 0

def step (q supply : Nat → Nat) (release : State → State) (x : State) : State :=
  if x.drawing then
    let a := draw q supply x
    let r := x.reserve + supply x.success - a
    ⟨decide (0 < r), x.success + a, r⟩
  else release x

def refill (M : Nat) (x : State) : State :=
  ⟨decide (M ≤ x.reserve + 1), 0, x.reserve + 1⟩

abbrev course (q : Nat → Nat) (M : Nat) :=
  Law.orbit (step q (fun _ => q 0) (refill M)) (start M)

/-- The same orbit read as a two-condition web and a flow. During release the spent success
leaves the web and the surviving source supplies one unit to reserve. -/
def web (x : Nat → State) : Web Unit Bool :=
  ⟨fun t c => if c then (x t).success else (x t).reserve,
   fun _ _ => True, fun _ _ _ => False, fun _ _ _ => 0, fun _ _ _ => False⟩

def flow (q : Nat → Nat) (x : Nat → State) : Flow Unit Bool :=
  let a := fun t => activeTake q (fun _ => q 0) (x t)
  ⟨fun _ => [()], fun t _ c =>
    if c then (if (x t).drawing then 0 else (x t).success) else a t,
   fun t _ c => if c then a t else (if (x t).drawing then q 0 else 1)⟩

theorem course_balances (q : Nat → Nat) (M : Nat) :
    (flow q (course q M)).Balances (web (course q M)) := by
  intro t c
  let x := course q M t
  change (if c then (step q _ (refill M) x).success else (step q _ (refill M) x).reserve) +
    (if c then (if x.drawing then 0 else x.success) else activeTake q _ x) =
    (if c then x.success else x.reserve) +
      (if c then activeTake q _ x else (if x.drawing then q 0 else 1))
  dsimp only [step, activeTake]
  cases c <;> cases h : x.drawing
  · rfl
  · exact Naturals.sub_add_cancel (RegimeMargin.Peaked.min_le_right' _ _)
  · exact Nat.zero_add _
  · rfl

theorem drawing_accounts (q : Nat → Nat) (M i : Nat) :
    let x := course q M
    let a := activeTake q (fun _ => q 0) (x i)
    (x i).drawing = true → (x (i+1)).reserve + a = (x i).reserve + q 0 ∧
      a = draw q (fun _ => q 0) (x i) ∧ (x (i+1)).success = (x i).success + a := by
  intro x a on
  change (step q _ (refill M) (x i)).reserve + activeTake q _ (x i) = _ ∧
    activeTake q _ (x i) = _ ∧ (step q _ (refill M) (x i)).success = _ + activeTake q _ (x i)
  dsimp only [step, activeTake]
  rw [on]
  exact ⟨Naturals.sub_add_cancel (RegimeMargin.Peaked.min_le_right' _ _), rfl, rfl⟩

/-- On consecutive drawing steps the exact reserve balance decides the sign of the change in
take. A request above all available stock takes it all, so the following reserve is zero. -/
theorem take_fall_iff (q : Nat → Nat) (M t : Nat) (rising : ∀ u v, u < v → q u < q v) :
    let x := course q M
    let r := fun i => (x i).reserve
    let a := fun i => activeTake q (fun _ => q 0) (x i)
    let b := q 0
    (x t).drawing = true → (x (t+1)).drawing = true →
      (r (t+1) + b < q (x (t+1)).success → a (t+1) = r (t+1) + b ∧ r (t+2) = 0) ∧
      (a (t+1) < a t ↔ r t + 2*b < 2*a t) := by
  intro x r a b on nextOn
  obtain ⟨stock, pay, credit⟩ := drawing_accounts q M t on
  obtain ⟨nextStock, nextPay, _⟩ := drawing_accounts q M (t+1) nextOn
  change r (t+1) + a t = r t + b at stock
  change a t = min (q (x t).success) (r t + b) at pay
  change r (t+2) + a (t+1) = r (t+1) + b at nextStock
  change a (t+1) = min (q (x (t+1)).success) (r (t+1) + b) at nextPay
  have demand : a t ≤ q (x (t+1)).success := by
    have le : (x t).success ≤ (x (t+1)).success := credit ▸ Nat.le_add_right _ _
    have within : a t ≤ q (x t).success := by
      rw [pay]
      exact RegimeMargin.Peaked.min_le_left' _ _
    exact Nat.le_trans within ((Nat.lt_or_eq_of_le le).elim
      (fun lt => Nat.le_of_lt (rising _ _ lt)) (fun eq => Nat.le_of_eq (congrArg q eq)))
  have compare : r (t+1) + b < a t ↔ r t + 2*b < 2*a t := by
    rw [Naturals.two_mul b, Naturals.two_mul (a t), ← Nat.add_assoc, ← stock,
      Nat.add_comm (r (t+1)) (a t), Nat.add_assoc]
    exact Naturals.add_lt_add_left_iff.symm
  cases Nat.decLe (q (x (t+1)).success) (r (t+1) + b) with
  | isTrue fits =>
    rw [nextPay.trans (if_pos fits)]
    exact ⟨fun clip => absurd clip (Nat.not_lt_of_ge fits),
      ⟨fun fall => absurd fall (Nat.not_lt_of_ge demand),
       fun large => absurd (compare.2 large) (Nat.not_lt_of_ge (Nat.le_trans demand fits))⟩⟩
  | isFalse exceeds =>
    have clipped := nextPay.trans (if_neg exceeds)
    rw [clipped] at nextStock ⊢
    exact ⟨fun _ => ⟨rfl, add_right_cancel _ (nextStock.trans (Nat.zero_add _).symm)⟩, compare⟩

theorem cycle (q : Nat → Nat) (M : Nat) (rising : ∀ x y, x < y → q x < q y)
    (base : 0 < q 0) (capacity : 0 < M) :
    let x := course q M
    ∃ n, TurnAt (fun t => (x t).reserve) (fun t => activeTake q (fun _ => q 0) (x t)) n ∧
      ∀ j, x ((n + M) * j) = start M := by
  intro x
  let supply := fun (_ : Nat) => q 0
  let next := step q supply (refill M)
  have advance (t : Nat) : x (t + 1) = next (x t) := rfl
  have firstReserve : (x 1).reserve = M := by
    change M + q 0 - min (q 0) (M + q 0) = M
    rw [show min (q 0) (M + q 0) = q 0 from if_pos (Nat.le_add_left _ _)]
    exact Naturals.add_sub_cancel _ _
  have off : ∀ t, (x t).reserve = 0 → (x t).drawing = false := by
    intro t hz
    cases t with
    | zero => exact False.elim (Nat.ne_of_gt capacity hz)
    | succ t =>
      rw [advance] at hz ⊢
      dsimp only [next, step] at hz ⊢
      cases h : (x t).drawing <;> rw [h] at hz
      · exact False.elim (Naturals.succ_ne_zero _ hz)
      · change (x t).reserve + supply (x t).success - draw q supply (x t) = 0 at hz
        change decide (0 < (x t).reserve + supply (x t).success - draw q supply (x t)) = false
        rw [hz]; rfl
  have onPath : ∀ t, PositiveThrough (fun j => (x j).reserve) t → (x t).drawing = true := by
    intro t
    induction t with
    | zero => exact fun _ => rfl
    | succ t ih =>
      intro p
      have on := ih (fun j le => p j (Nat.le_succ_of_le le))
      have pos : 0 < (x (t+1)).reserve := p (t + 1) (Nat.le_refl _)
      rw [advance] at pos ⊢
      dsimp only [next, step] at pos ⊢
      rw [if_pos on] at pos ⊢
      exact decide_eq_true pos
  have balance := course_balances q M
  obtain ⟨n, turn⟩ := capped_turn (flow q x) (web x) () q balance
    rising base capacity
    (show 0 < (x 1).reserve from firstReserve ▸ capacity) (fun t hz => by
      change activeTake q supply (x t) = 0
      rw [activeTake, off t hz]; rfl) (by
      intro t p
      have on := onPath t p
      refine ⟨?_, (drawing_accounts q M t on).2⟩
      change excess (activeTake q supply (x t) + (if (x t).drawing then q 0 else 1))
        ((if (x t).drawing then 0 else (x t).success) + activeTake q supply (x t)) ≤ q 0
      rw [on]
      change excess (_ + q 0) (0 + activeTake q supply (x t)) ≤ q 0
      rw [Nat.zero_add]
      exact excess_le_of_le_add (Nat.le_refl _))
  have empty : (x n).reserve = 0 := turn.2.2.1
  have resting : ∀ k, k < M → (x (n+k)).drawing = false ∧ (x (n+k)).reserve ≤ k := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨off n empty, Nat.le_of_eq empty⟩
    | succ k ih =>
      intro lt
      obtain ⟨rest, bound⟩ := ih (Nat.lt_trans (Nat.lt_succ_self k) lt)
      have short := Nat.lt_of_le_of_lt (Nat.succ_le_succ bound) lt
      rw [show n + (k+1) = (n+k)+1 from rfl, advance]
      dsimp only [next, step]
      rw [rest]
      exact ⟨decide_eq_false (Nat.not_le_of_gt short), Nat.succ_le_succ bound⟩
  have restored := Flow.restores (L := flow q x) (W := web x) balance (T := n) (c := false) (m := M) (by
    intro k lt _
    change k < M - (x n).reserve at lt
    rw [empty, Nat.sub_zero] at lt
    change activeTake q supply (x (n+k)) < (if (x (n+k)).drawing then q 0 else 1)
    rw [activeTake, (resting k lt).1]
    exact Nat.zero_lt_succ 0)
  change M ≤ (x (n + (M - (x n).reserve))).reserve at restored
  rw [empty, Nat.sub_zero] at restored
  refine ⟨n, turn, Law.orbit_mul (next := next) (s := start M) (p := n+M) ?_⟩
  change x (n+M) = start M
  obtain ⟨k, cap⟩ := exists_add_of_le capacity
  have last : k < M := cap ▸ Nat.lt_succ_self k
  obtain ⟨rest, bound⟩ := resting k last
  rw [cap, show n+(k+1) = (n+k)+1 from rfl, advance] at restored ⊢
  dsimp only [next, step] at restored ⊢
  rw [rest] at restored ⊢
  have full : (x (n+k)).reserve + 1 = k + 1 := Nat.le_antisymm (Nat.succ_le_succ bound) restored
  change refill M (x (n+k)) = start (k+1)
  unfold refill
  rw [full, cap, decide_eq_true (Nat.le_refl (k+1))]
  rfl

/-! ## Bounded state pulses between two rests -/

def threshold (g : Nat → Nat) (H : Nat) : Nat :=
  RegimeMargin.leading (fun a => decide (Law.orbit g a H = 0)) (H + 1)

structure TwoRests (g : Nat → Nat) (H : Nat) : Prop where
  positive : 0 < H
  mono : ∀ a b, a ≤ b → b ≤ H → g a ≤ g b
  low : g 0 = 0
  high : g H = H
  onlyEnds : ∀ x, x ≤ H → g x = x → x = 0 ∨ x = H

theorem two_rest_pushes (g : Nat → Nat) (H : Nat) (rests : TwoRests g H) :
    let θ := threshold g H
    let endAt := fun x => Law.orbit g x H
    0 < θ ∧ θ ≤ H ∧ (∀ x, x ≤ H → endAt x = if x < θ then 0 else H) ∧
    H - θ + 1 ≤ H ∧
    (∀ d, d ≤ H → ((endAt (H-d) = 0 ↔ H-θ+1 ≤ d) ∧ (endAt d = H ↔ θ ≤ d))) ∧
    (H - θ + 1 < θ ↔ H + 1 < 2 * θ) ∧ (θ < H - θ + 1 ↔ 2 * θ ≤ H) ∧
    (1 < θ → endAt (θ-1) = 0 ∧ endAt ((θ-1)+1) = H ∧ endAt 1 = 0) := by
  intro θ endAt
  obtain ⟨positive, mono, low, high, onlyEnds⟩ := rests
  have keeps (a) (ha : a ≤ H) : g a ≤ H := high ▸ mono a H ha (Nat.le_refl _)
  have ordered {a b} (le : a ≤ b) (hb : b ≤ H) (k : Nat) :
      Law.orbit g a k ≤ Law.orbit g b k ∧ Law.orbit g b k ≤ H :=
    Lasting.orbit_mono (rel := fun u v => u ≤ v ∧ v ≤ H)
      (fun u v h => ⟨mono u v h.1 h.2, keeps v h.2⟩) ⟨le, hb⟩ k
  have endpoints (x) (hx : x ≤ H) : endAt x = 0 ∨ endAt x = H := by
    obtain ⟨N, early, still⟩ := BandRest.rests_on_band mono keeps hx
    obtain ⟨k, time⟩ := le_dest early
    apply onlyEnds _ (ordered (Nat.le_refl x) hx H).2
    exact time ▸ still k
  have cut := RegimeMargin.leading_exact (P := fun a => endAt a = 0) (hi := H)
    (fun a b hb zero le => Nat.eq_zero_of_le_zero (zero ▸ (ordered (a := a) (b := b) le hb H).1))
    (d := fun a => decide (endAt a = 0)) (fun _ _ => ⟨decide_eq_true, of_decide_eq_true⟩)
  have fixed {v} (h : g v = v) : endAt v = v := by
    have rep := Law.orbit_mul (next := g) (s := v) (p := 1) h H
    rw [Nat.one_mul] at rep
    exact rep
  have pos : 0 < θ := (cut 0 (Nat.zero_le _)).1 (fixed low)
  have top : θ ≤ H := Nat.ge_of_not_lt fun lt =>
    Nat.ne_of_gt positive ((fixed high).symm.trans ((cut H (Nat.le_refl _)).2 lt))
  have basin (x) (hx : x ≤ H) : endAt x = if x < θ then 0 else H := by
    cases Nat.decLt x θ with
    | isTrue lt => exact (cut x hx).2 lt
    | isFalse ge => exact (endpoints x hx).resolve_left (fun zero => ge ((cut x hx).1 zero))
  have sum := Naturals.sub_add_cancel top
  have mirror : H - (H - θ) = θ := by
    conv => lhs; lhs; rw [← sum]
    exact Naturals.add_sub_cancel_left _ _
  have costFits : H - θ + 1 ≤ H := Nat.le_trans (Nat.add_le_add_left pos _) (Nat.le_of_eq sum)
  refine ⟨pos, top, basin, costFits, ?_, ?_, ?_, ?_⟩
  · intro d hd
    refine ⟨(cut (H-d) (Nat.sub_le H d)).trans ⟨?_, ?_⟩, ?_⟩
    · intro lt
      exact Nat.lt_of_not_ge fun le => Nat.not_le_of_gt lt
        (Nat.le_trans (Nat.le_of_eq mirror.symm) (Naturals.sub_antitone H le))
    · intro large
      exact Nat.lt_of_lt_of_eq (CoreHelpers.sub_lt_sub_of_lt large hd) mirror
    · constructor
      · intro atHigh
        exact Nat.ge_of_not_lt fun lt => Nat.ne_of_gt positive
          (atHigh.symm.trans ((cut d hd).2 lt))
      · intro le
        exact (basin d hd).trans (if_neg (Nat.not_lt_of_ge le))
  · have shift : θ + (H - θ + 1) = H + 1 := by
      rw [← Nat.add_assoc, Naturals.add_sub_of_le top]
    rw [← shift, Naturals.two_mul]
    exact Naturals.add_lt_add_left_iff.symm
  · have doubled : 2 * θ ≤ H ↔ θ ≤ H - θ := by
      conv => lhs; rhs; rw [← sum]
      rw [Naturals.two_mul]
      exact ⟨le_of_add_le_add_right θ, fun le => Nat.add_le_add_right le θ⟩
    exact ⟨fun lt => doubled.2 (Nat.le_of_lt_succ lt), fun le => Nat.lt_succ_of_le (doubled.1 le)⟩
  · intro aboveOne
    have unit := Naturals.sub_add_cancel pos
    have below : θ - 1 < θ := unit ▸ Nat.lt_succ_self _
    exact ⟨(cut _ (Nat.le_trans (Nat.sub_le _ _) top)).2 below,
      unit ▸ (basin θ top).trans (if_neg (Nat.lt_irrefl _)),
      (cut 1 (Nat.le_trans pos top)).2 aboveOne⟩

/-- At every time from H on, the same basin threshold gives the endpoint. -/
theorem two_rest_stays (g : Nat → Nat) (H : Nat) (rests : TwoRests g H)
    {x n : Nat} (within : x ≤ H) (late : H ≤ n) :
    Law.orbit g x n = if x < threshold g H then 0 else H := by
  induction late with
  | refl => exact (two_rest_pushes g H rests).2.2.1 x within
  | step _ ih =>
    change g (Law.orbit g x _) = _
    rw [ih]
    cases Nat.decLt x (threshold g H) with
    | isTrue lt => rw [if_pos lt]; exact rests.low
    | isFalse ge => rw [if_neg ge]; exact rests.high

/-! ## Frozen course and walls -/

theorem frozen_run :
    let x := course Nat.succ 5
    ([0,1,2,3,4].map fun t => activeTake Nat.succ (fun _ => 1) (x t)) = [1,2,4,2,0] ∧
    ([0,1,2,3,4].map fun t => (x t).reserve) = [5,5,4,1,0] ∧
    ([0,1,2,3].map fun t => decide ((x t).reserve + 1 < (x t).success + 1)) =
      [false,false,false,true] ∧
    x 4 = ⟨false,9,0⟩ ∧ x 9 = start 5 ∧ x 18 = start 5 ∧
    activeTake Nat.succ (fun _ => 1) (x 3) < activeTake Nat.succ (fun _ => 1) (x 2) := by
  refine ⟨by decide, by decide, by decide, rfl, rfl, rfl, ?_⟩
  exact (take_fall_iff Nat.succ 5 2 (fun _ _ => Nat.succ_lt_succ) rfl rfl).2.mpr (by decide)

/-- With the same request rule and ten reserve units, take first falls at the stop. -/
theorem rises_until_empty :
    let x := course Nat.succ 10
    ([0,1,2,3,4].map fun t => activeTake Nat.succ (fun _ => 1) (x t)) = [1,2,4,7,0] ∧
    ([0,1,2,3,4].map fun t => (x t).reserve) = [10,10,9,6,0] := by decide

/-- Matching every request keeps the initial reserve for the whole orbit, for any release rule. -/
theorem matching_inflow (q : Nat → Nat) (M : Nat) (pos : 0 < M) (release : State → State) :
    ∀ t, let x := Law.orbit (step q q release) (start M) t
         x.drawing = true ∧ x.reserve = M := by
  intro t
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    let x := Law.orbit (step q q release) (start M) t
    obtain ⟨on, stock⟩ := ih
    change (step q q release x).drawing = true ∧ (step q q release x).reserve = M
    change x.drawing = true at on
    change x.reserve = M at stock
    have pay : draw q q x = q x.success := if_pos (Nat.le_add_left _ _)
    unfold step
    rw [if_pos on]
    dsimp only
    rw [pay, Naturals.add_sub_cancel, stock]
    exact ⟨decide_eq_true pos, rfl⟩

theorem empty_absorbs (k : Nat) :
    Law.orbit (step Nat.succ (fun _ => 1) id) (start 5) (4+k) = ⟨false,9,0⟩ :=
  LastChange.still_stays (LastChange.still_of_fixed_at (N := 4)
    (next := step Nat.succ (fun _ => 1) id) (s := start 5) rfl) k

def holdFull (M : Nat) (x : State) : State :=
  if x.reserve < M then ⟨false, 0, x.reserve + 1⟩ else x

theorem refilled_absorbs (k : Nat) :
    Law.orbit (step Nat.succ (fun _ => 1) (holdFull 5)) (start 5) (9+k) = ⟨false,0,5⟩ :=
  LastChange.still_stays (LastChange.still_of_fixed_at (N := 9)
    (next := step Nat.succ (fun _ => 1) (holdFull 5)) (s := start 5) rfl) k

/-- Retaining spent success permits refill and restart, but changes the state at n + M. -/
theorem uncleared_restart :
    let release := fun x : State => { refill 5 x with success := x.success }
    let x := Law.orbit (step Nat.succ (fun _ => 1) release) (start 5)
    x 4 = ⟨false,9,0⟩ ∧ x 9 = ⟨true,9,5⟩ ∧ x 9 ≠ start 5 := by decide

def thresholdStep (t x : Nat) : Nat := if x < t then 0 else 5

/-- Every indicated step satisfies the hypotheses of two_rest_pushes, including at the endpoints. -/
theorem three_orders :
    (∀ t, 0 < t → t ≤ 5 → TwoRests (thresholdStep t) 5) ∧
    ([2,3,4].map fun t => let θ := threshold (thresholdStep t) 5; (5-θ+1, θ)) =
      [(4,2),(3,3),(2,4)] := by
  refine ⟨fun t pos within => ⟨by decide, ?_, if_pos pos, if_neg (Nat.not_lt_of_ge within), ?_⟩, rfl⟩
  · intro a b le _
    unfold thresholdStep
    cases Nat.decLt a t with
    | isTrue ha => rw [if_pos ha] <;> exact Nat.zero_le _
    | isFalse ha => rw [if_neg ha, if_neg (fun hb => ha (Nat.lt_of_le_of_lt le hb))] <;> exact Nat.le_refl _
  · intro x _ fixed
    cases Nat.decLt x t with
    | isTrue h => exact Or.inl (fixed.symm.trans (if_pos h))
    | isFalse h => exact Or.inr (fixed.symm.trans (if_neg h))

end Reversal
end Becoming
