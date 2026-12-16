import Physical

/-! Both the experimental input and the reading now use the physical
ports. Keep the very same autonomous response and synchronization. -/
set_option autoImplicit false
namespace Organizing.Ports
open Dao.Core.Continuation

def outside (h : H) : Int := if wire h then -net h else net h
def observe (r : Option Bool) (h : H) := port h = r
def inject (h : H) (e : Event) := add h (throughWire (wire h) e)

/-- The crossing is sampled once for this packet. -/
def receive (h w : H) := (w.map (throughWire (wire h))).foldl add h

theorem read_outside (h : H) : port h = sign (outside h) := by
  have neg (p : Concern.Reaction.Pulses) :
      Concern.Reaction.diff (Concern.Reaction.swap p) = -Concern.Reaction.diff p := by
    simp [Concern.Reaction.diff, Concern.Reaction.swap]; omega
  unfold port physical outside net
  cases wire h <;> simp [neg]

theorem packet (h w : H) :
    outside (receive h w) =
      if w.length % 2 = 1 then -(outside h + net w) else outside h + net w := by
  unfold outside receive
  rw [append_net, through_net]
  simp only [wire, length_after, List.length_map, decide_eq_true_eq]
  repeat' first | split | omega

theorem inject_outside (h : H) (e : Event) :
    outside (inject h e) = -(outside h + value e) := by
  have one : net [e] = value e := by
    change net (add [] e) = _
    rw [add_net]; exact Int.zero_add _
  have eq := packet h [e]
  rw [one, if_pos (by rfl)] at eq
  exact eq

/-- A pulse and an unmatched event shift the physical quantity by
one unit. Repeat to implement every signed displacement. -/
theorem shift (z : Int) : ∃ w : H, ∀ h, outside (w.foldl inject h) = outside h + z := by
  obtain ⟨u,rfl⟩ := prepare z
  induction u with
  | nil => exact ⟨[], fun h => (Int.add_zero _).symm⟩
  | cons e u ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨e::quiet::w, fun h => ?_⟩
    change outside (w.foldl inject (inject (inject h e) quiet)) =
      outside h + net (add u e)
    rw [hw, inject_outside, inject_outside, add_net]
    have q : value quiet = 0 := rfl
    omega

theorem outside_old (h k : H) : Same inject observe h k ↔ outside h = outside k := by
  constructor
  · intro e
    obtain ⟨w,hw⟩ := shift (-outside h)
    have t := e (w,none)
    simp only [after, observe, read_outside, sign_none, hw] at t
    omega
  · refine sameOfClosed (fun x y => outside x = outside y) ?_ ?_ h k
    · intro x y eq r
      simp only [observe, read_outside, eq]
    · intro x y eq e
      simp only [inject_outside,eq]

/-- A different pair of return words may be supplied on each trial. -/
def react (h : H) (F : Bank) := run add (reply (passive F)) h ()

theorem outside_exact (h k : H) :
    Same (extendStep inject react) (extendAsk observe observe) h k ↔
      outside h = outside k := by
  constructor
  · exact fun e => (outside_old h k).mp (extensionRefines inject observe _ observe h k e)
  · refine sameOfClosed (fun x y => outside x = outside y) ?_ ?_ h k
    · intro x y eq c
      cases c <;> simp only [extendAsk, observe, read_outside, eq]
    · intro x y eq a
      cases a with
      | inl e => simp only [extendStep, inject_outside,eq]
      | inr F =>
        have pq : port x = port y := by rw [read_outside, read_outside,eq]
        simp only [extendStep,react,run,reply,pq]
        cases port y with
        | none => exact eq
        | some p =>
          change outside (receive x (F p)) = outside (receive y (F p))
          rw [packet,packet,eq]

/-- Control for interpreting the switch. Count and content can differ.
A frozen two-pulse packet and two separately routed pulses differ too. -/
theorem controls :
    let h : H := [single true, single true]
    let one := receive h [single false]
    let pad := receive h [single false,quiet]
    let two := receive h [single false,single false]
    let separate := inject (inject h (single false)) (single false)
    net one = net pad ∧ port one ≠ port pad ∧
    net (receive h [quiet]) = net h ∧ port (receive h [quiet]) ≠ port h ∧
    port two = none ∧ port separate = some true := by
  decide

end Organizing.Ports
