import Passive

/-! What is visible at the physical ports when there is no outside input? -/
set_option autoImplicit false
namespace Organizing.Ports

def Mirror (h k : H) := net h = -net k ∧ wire h = !wire k

private theorem flip_sign (x : Int) : sign (-x) = (sign x).map Bool.not := by
  by_cases a : 0 < x
  · simp [sign,a]; omega
  by_cases b : x < 0
  · simp [sign,a,b]
  rw [show x = 0 by omega]
  rfl

theorem Mirror.visible {h k : H} (m : Mirror h k) : port h = port k := by
  rw [routing,routing,m.2]
  unfold role
  rw [m.1,flip_sign]
  cases wire k <;> cases sign (net k) with
  | none => rfl
  | some r => cases r <;> rfl

theorem length_after (h w : H) : (w.foldl add h).length = h.length + w.length := by
  induction w generalizing h with
  | nil => rfl
  | cons e w ih => rw [List.foldl_cons,ih]; simp [add]; omega

/-- Both sites return the same physical word. The crossing changes the
sign of its contribution, and both traces grow by equally many events. -/
theorem Mirror.next (F : Bank) {h k : H} (m : Mirror h k) :
    Mirror (run add (reply (passive F)) h ()) (run add (reply (passive F)) k ()) := by
  unfold run reply
  rw [m.visible]
  cases port k with
  | none => exact m
  | some p =>
    constructor
    · simp only [append_net, passive, through_net, m.1, m.2]
      cases wire k <;> simp <;> omega
    · have w := m.2
      simp only [wire, length_after, passive, List.length_map]
      apply Bool.eq_iff_iff.mpr
      have wParity := Bool.eq_iff_iff.mp w
      simp [wire] at wParity ⊢
      omega

theorem physical_agreement (F : Bank) {h k : H} (m : Mirror h k) (n : Nat) :
    port (cycle (passive F) h n) = port (cycle (passive F) k n) := by
  induction n generalizing h k with
  | zero => exact m.visible
  | succ n ih => exact ih (m.next F)

/-- A fixed physical response for each port. No unmatched events needed. -/
def fixed (a b : Nat) (p : Bool) : H :=
  List.replicate (if p then a else b) (single (!p))

theorem fixed_iff (a b : Nat) :
    Preserves add ask (reply (passive (fixed a b))) ↔ a = b := by
  rw [passive_test]
  simp [fixed,copies]; omega

theorem fixed_law (a : Nat) : Opposing (passive (fixed a a)) a a := by
  rw [passive_opposes]
  simp [fixed,copies]

/-- Feed two matched events. In both trials the same first physical
port acts. Only its actual return changes the wiring for the next round.
The same role then acts through the other port. -/
theorem switch_after_return :
    let h : H := [single true,single true]
    let R := passive (fixed 1 1)
    let blocked := passive (fun _ => [])
    port h = some true ∧
    role (cycle R h 1) = role (cycle blocked h 1) ∧
    port (cycle R h 1) = some false ∧ port (cycle blocked h 1) = some true ∧
    role (cycle R h 2) = none ∧ role (cycle blocked h 2) = some true :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The tester sees each port reading before choosing the two fixed
emissions for this round. The log is newest first. No direct injection
into the internal trace or observation of its wiring is allowed. -/
def probe (choose : List (Option Bool) → Bank) (past : List (Option Bool)) (h : H) :
    Nat → List (Option Bool)
  | 0 => past
  | n+1 =>
    let log := port h :: past
    probe choose log (run add (reply (passive (choose log))) h ()) n

theorem adaptive (choose : List (Option Bool) → Bank) (past : List (Option Bool))
    {h k : H} (m : Mirror h k) (n : Nat) :
    probe choose past h n = probe choose past k n := by
  induction n generalizing h k past with
  | zero => rfl
  | succ n ih =>
    rw [probe, probe, m.visible]
    exact ih _ (m.next _)

end Organizing.Ports
