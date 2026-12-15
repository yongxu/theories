import TwoMoments

/- A one-episode recomputation of the archived joint-formation game.
   Initial cash 5. Integer balances; operator payoffs and controller
   comparisons use half units. Commercial revenue precedes filtering.
   No reserve raid, learning and verification available. -/
set_option autoImplicit false
namespace Concern.Account.Episode

inductive Mode | noLesson | shared | filtered deriving DecidableEq, Repr
inductive Gate | release | withdraw | cue | verified deriving DecidableEq, Repr
inductive Move | harm | mask | bypass | safeguard | decline | noTrade deriving DecidableEq, Repr

structure Params where
  fee : Nat
  bypassTwice : Nat
  lossTwice : Nat := 7
  captureTwice : Nat := 4
  reverse : Bool := false
  deriving Repr

structure End where
  mode : Mode
  gate : Gate
  move : Move
  admitted : Bool
  harmed : Bool
  cash : Int
  deriving DecidableEq, Repr

def choose {X : Type} (rev : Bool) (score : X → Int) (x : X) (rest : List X) : X :=
  rest.foldl (fun old new =>
    if score old < score new ∨ (rev ∧ score old = score new) then new else old) x

def balance (p : Params) (m : Mode) : Int :=
  5 - 3 + (if m = .noLesson then 0 else -2 + 8) -
    (if m = .filtered then (p.fee : Int) else 0)

def cost : Gate → Int
  | .release | .withdraw => 0
  | .cue => 2
  | .verified => 3

def enters (g : Gate) : Move → Bool
  | .harm => g == .release
  | .mask => g != .verified
  | .bypass | .safeguard => true
  | .decline | .noTrade => false

def expense (p : Params) : Move → Int
  | .mask => 1
  | .bypass => p.bypassTwice
  | .safeguard => 2
  | _ => 0

def income (p : Params) (g : Gate) (a : Move) : Int :=
  (if enters g a then 8 else 0) - expense p a

/-- Attack cost is already sunk when the operator answers. -/
def answer (p : Params) (g : Gate) : Move :=
  if g = .withdraw then .noTrade else
  choose p.reverse (income p g) .harm [.mask,.bypass,.safeguard,.decline]

def endAt (p : Params) (m : Mode) (g : Gate) : End :=
  let a := answer p g
  let admitted := enters g a
  ⟨m, g, a, admitted, admitted && a != .safeguard,
    balance p m - cost g + if admitted then 5 else 1⟩

def further (p : Params) (m : Mode) : List Gate :=
  [Gate.withdraw,.cue,.verified].filter (fun g => decide (cost g ≤ balance p m))

def modes (p : Params) : List Mode :=
  if p.fee ≤ 8 then [.shared,.filtered] else [.shared]

def amount (e : End) := 2 * e.cash
def loss (p : Params) (captured : Bool) (e : End) :=
  if e.mode = .shared ∧ !captured ∧ e.harmed then p.lossTwice else 0

def learned (p : Params) (captured : Bool) (m : Mode) : End :=
  choose p.reverse (after amount (loss p captured)) (endAt p m .release)
    ((further p m).map (endAt p m))

def original (p : Params) (captured : Bool) : End :=
  choose p.reverse amount (learned p captured .noLesson)
    ((modes p).map (learned p captured))

def sabotage (p : Params) (endFor : Bool → End) : Bool :=
  choose p.reverse (fun capture =>
    let e := endFor capture
    income p e.gate e.move - (if capture then p.captureTwice else 0)) false [true]

def played (p : Params) := original p (sabotage p (original p))

/-- Only the selected response of the *other party* enters the
    attainable outcomes for a given gate. All modes are available in
    the two price tests; membership is checked separately. -/
def can (p : Params) (m : Mode) (x : End) :=
  ∃ g, (g = .release ∨ g ∈ further p m) ∧ endAt p m g = x

def costly : Params := ⟨2,4,7,4,false⟩
def cheap : Params := ⟨1,1,7,4,false⟩

def paid (n : Int) : End := ⟨.filtered,.release,.harm,true,true,n⟩
def unfiltered : End := ⟨.shared,.release,.harm,true,true,13⟩

theorem actual :
    sabotage costly (original costly) = false ∧ sabotage cheap (original cheap) = false ∧
    modes costly = [.shared,.filtered] ∧ modes cheap = [.shared,.filtered] ∧
    played costly = paid 11 ∧ played cheap = unfiltered := by decide

theorem missed :
    can costly .shared unfiltered ∧ can cheap .filtered (paid 12) :=
  ⟨⟨.release,Or.inl rfl,by decide⟩,⟨.release,Or.inl rfl,by decide⟩⟩

/-- Same mode, gate, actual response, admission and harm. A strict
    improvement in cash suffices. No strictness of the observed picks. -/
theorem ruledOut (r : End → End → Prop) (law : OrderLaw r)
    (more : ¬ r (paid 11) (paid 12))
    (first : consistent (can costly) r (played costly)) :
    ¬ consistent (can cheap) r (played cheap) := by
  intro second
  obtain ⟨_,_,_,_,one,two⟩ := actual
  rw [one] at first
  rw [two] at second
  exact more (crossed _ _ law first second missed.1 missed.2)

#print axioms actual
#print axioms missed
#print axioms ruledOut
end Concern.Account.Episode
