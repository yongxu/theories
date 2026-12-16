import ReturnAudit

/-!
# Can an expired carrier be used for the next visit?

The old machine, extended by a queue of the actual expired carriers.
A left return with access to a pulse can reactivate one *already* retired
carrier. It joins at the tail after the return has taken its route.
The routing rule never sees either cell, the store of worn carriers, or
the power line. The interpreter for pulses and their cost is in FieldDrive.
-/
namespace ReturnFuel

open ReturnPass ReturnMeeting ReturnPressure

structure Device where
  live : State
  worn : List Piece

def expires : Cell → List Piece
  | .last p => [p]
  | _ => []

/-- Only an unvisited cell ages. With no stock, both cells age. -/
def retired (s : State) :=
  match s.stock with
  | [] => expires s.leftCell ++ expires s.rightCell
  | _ :: _ => expires (other s)

def contact (s : State) : Bool := (see s).back.isSome
def report (s : State) : Bool := s.right && contact s

def draws (on : Bool) (s : Device) : Bool :=
  on && !s.live.right && contact s.live && !s.worn.isEmpty

def advance (on width bypass : Bool) (s : Device) : Device :=
  let t := send width bypass s.live
  let spent := retired s.live
  if draws on s then
    ⟨{t with stock := t.stock ++ s.worn.take 1}, s.worn.drop 1 ++ spent⟩
  else ⟨t,s.worn ++ spent⟩

theorem uncoupled (s : Device) (w b : Bool) :
    (advance false w b s).live = send w b s.live := rfl

/-- Start from the same four carriers. Run the five old ticks with
the coupling disconnected. The expired carriers are b and the fourth
carrier d, in order. Tags are colours and need not be distinct. -/
def original (d : Piece) : Device := ⟨start [d], []⟩

def warm (d : Piece) : Nat → Device
  | 0 => original d
  | n+1 =>
    let s := warm d n
    advance false false (meets (see s.live)).isSome s

theorem prior (d : Piece) (n : Nat) : (warm d n).live = runFrom d false n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (localStep false) ih

def initial (d : Piece) : Device := ⟨loop .c .a, [.b,d]⟩

theorem reached (d : Piece) : warm d 5 = initial d := by
  have e : warm d 4 = ⟨⟨[.a],false,.last .c,.last d⟩,[.b]⟩ := rfl
  rw [warm,e]
  rfl

/-- A finite description for reasoning about arbitrary histories. -/
structure Frame where
  q : Nat
  right : Bool
  l : Nat
  r : Nat
  d : Nat
  deriving DecidableEq

def life : Cell → Nat
  | .empty => 0
  | .last _ => 1
  | .spare _ => 2

def view (s : Device) : Frame :=
  ⟨s.live.stock.length, s.live.right, life s.live.leftCell, life s.live.rightCell, s.worn.length⟩

namespace Frame

def returns (f : Frame) := f.q != 0 && (if f.right then f.r else f.l) != 0
def evidence (f : Frame) := f.right && f.returns
def spend (f : Frame) (on : Bool) := on && !f.right && f.returns && f.d != 0

def wear (f : Frame) : Nat :=
  if f.q == 0 then (f.l == 1).toNat + (f.r == 1).toNat
  else ((if f.right then f.l else f.r) == 1).toNat

def active (f : Frame) : Nat := f.q + (f.l != 0).toNat + (f.r != 0).toNat

def next (f : Frame) (on width bypass : Bool) : Frame :=
  match f.q with
  | 0 => ⟨0, f.right, f.l-1, f.r-1, f.d + f.wear⟩
  | n+1 =>
    ⟨n + f.returns.toNat + (f.spend on).toNat,
      if f.returns && !bypass then f.right else !f.right,
      if f.right then f.l-1 else 2,
      if f.right then (if width then 2 else 1) else f.r-1,
      (f.d - (f.spend on).toNat) + f.wear⟩

end Frame

theorem reads (s : Device) : (view s).returns = contact s.live := by
  rcases s with ⟨⟨_|⟨_,_⟩,r,l,t⟩,_⟩
  · rfl
  · cases r <;> cases l <;> cases t <;> rfl

theorem observes (s : Device) : (view s).evidence = report s.live :=
  congrArg (s.live.right && ·) (reads s)

theorem spends (s : Device) (on : Bool) : (view s).spend on = draws on s := by
  unfold Frame.spend draws
  rw [reads]
  cases s with
  | mk t d => cases d <;> rfl

theorem ages (s : Device) : (view s).wear = (retired s.live).length := by
  rcases s with ⟨⟨q,r,l,t⟩,_⟩
  cases q <;> cases r <;> cases l <;> cases t <;> rfl

theorem counts (s : Device) : (view s).active = ReturnAudit.total s.live := by
  rcases s with ⟨⟨_,_,l,t⟩,_⟩
  cases l <;> cases t <;> rfl

private theorem route (s : State) (width bypass : Bool) (hq : s.stock ≠ []) :
    let t := send width bypass s
    t.stock.length = s.stock.length - 1 + (contact s).toNat ∧
    t.right = (if contact s && !bypass then s.right else !s.right) ∧
    life t.leftCell = (if s.right then life s.leftCell - 1 else 2) ∧
    life t.rightCell = (if s.right then (if width then 2 else 1) else life s.rightCell-1) := by
  rcases s with ⟨_|⟨_,q⟩,r,l,t⟩
  · contradiction
  · have app (p : Piece) : (q ++ [p]).length = q.length + 1 := by
      rw [List.length_append]; rfl
    cases r <;> cases bypass <;> cases l <;> cases t <;> cases width <;>
      exact ⟨by first | rfl | exact app _, rfl, rfl, rfl⟩

theorem project (s : Device) (on width bypass : Bool) :
    view (advance on width bypass s) = (view s).next on width bypass := by
  have a := ages s
  have b := spends s on
  have c := reads s
  cases h : s.live.stock with
  | nil =>
    rcases s with ⟨⟨q,r,l,t⟩,d⟩
    change q = [] at h
    subst q
    simp only [advance, draws, contact, see, Option.isSome_none, Bool.and_false,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, view, List.length_append]
    rw [← a]
    cases l <;> cases t <;> rfl
  | cons p q =>
    obtain ⟨len,dir,left,right⟩ := route s.live width bypass (by rw [h]; exact List.cons_ne_nil _ _)
    have eq : (view s).q = q.length+1 := by change s.live.stock.length = _; rw [h]; rfl
    rw [h] at len
    unfold Frame.next
    rw [eq, c, b, a]
    unfold advance
    by_cases hd : draws on s = true
    · have pos : 1 ≤ s.worn.length := by
        have ne : (!s.worn.isEmpty) = true := (Bool.and_eq_true _ _ |>.mp hd).2
        cases hq : s.worn with
        | nil => rw [hq] at ne; exact Bool.noConfusion ne
        | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
      simp only [hd, ↓reduceIte, view, List.length_append, List.length_take, List.length_drop,
        Nat.min_eq_left pos, len, dir, left, right]
      rfl
    · simp only [Bool.eq_false_iff.mpr hd, Bool.false_eq_true, ↓reduceIte, view, List.length_append, len, dir, left, right]
      rfl

#print axioms prior
#print axioms reached
#print axioms project
end ReturnFuel
