import FaultRush

/-!
# Permission to wait after a failed repair

The devices keep operating while their two inlets may decline a
withdrawal. A gate cannot remove a light unless it drives a real
reactivation. Ask for the original entire lit phase two votes later.
-/
namespace ReturnFuel.Rebuild.Fault

open Dao.Core.LocalRegeneration
open FixedContact (small)
open Relay (Stage)
open Common (World)

structure Order where
  turn : Bool
  allowA : Bool
  allowB : Bool
  deriving DecidableEq

def Row.takeA (r : Row) (c : Order) := r.field (-7) && c.allowA && r.a.charge
def Row.takeB (r : Row) (c : Order) := r.field (-4) && c.allowB && r.b.charge

def Row.act (r : Row) (c : Order) (x y : Bool) : Row :=
  ⟨shiftCut r.field c.turn (r.takeA c) (r.takeB c),
    r.a.next (r.field (-7) && c.allowA) true x, r.b.next (r.field (-4) && c.allowB) true y⟩

def applyOrder (z : World) (c : Order) (x y : Bool) : World :=
  let a := z.line (-7) && c.allowA
  let b := z.line (-4) && c.allowB
  ⟨advance (supply z.a a) x (Relay.route true z.a) z.a,
   advance (supply z.b b) y (Relay.route true z.b) z.b,
   shiftCut z.line c.turn (used z.a a) (used z.b b)⟩

theorem real {z : World} {r : Row} (h : Fits z r) (c : Order) (x y : Bool) :
    Fits (applyOrder z c x y) (r.act c x y) := by
  have a := Stage.agrees h.2.1 (r.field (-7) && c.allowA) true x
  have b := Stage.agrees h.2.2 (r.field (-4) && c.allowB) true y
  unfold applyOrder
  rw [h.1]
  refine ⟨?_,a.2.2,b.2.2⟩
  dsimp only [Row.act,Row.takeA,Row.takeB,used,supply]
  rw [a.2.1,b.2.1]

def permitted (c d : Order) : Bool :=
  !c.allowA && !c.allowB && d.turn && d.allowB && (!c.turn || d.allowA)

def twoTicks (c d : Order) :=
  ((entry false false).act c false false).act d false false

/-- Neither side has a right landing on either of these two ticks. -/
theorem unasked (c d : Order) (x y u v : Bool) :
    ((entry false false).act c x y).act d u v = twoTicks c d := by
  rcases c with ⟨_,a,b⟩
  cases a <;> cases b <;> rfl

private theorem reject :
    ∀ a b c d e f : Bool,
    let p : Order := ⟨a,b,c⟩
    let q : Order := ⟨d,e,f⟩
    (twoTicks p q).field (-6) = false → (twoTicks p q).field (-11) = true →
      permitted p q = true := by decide +kernel

def waitBoth : Order := ⟨true,false,false⟩
def serveBoth : Order := ⟨true,true,true⟩
def still : Order := ⟨false,false,false⟩

def saved := sites [-9,-8,-7,-6,-5,-4,-2,-1]
def slower := sites [-9,-8,-6,-5,-4,-2,-1]

theorem held (x y : Bool) :
    (entry false false).act waitBoth x y = ⟨saved,.rest,.rest⟩ := by
  have h : Same (Common.cut (swing broken) false false) saved := by
    refine checked rfl ?_
    intro n
    match n with | 0 | 1 | _+2 => rfl
  exact congrArg (fun s => Row.mk s .rest .rest) (funext h)

theorem bothNow (x y : Bool) :
    (Row.mk saved .rest .rest).act serveBoth x y =
      ⟨small false true,.ready,.ready⟩ := by
  have h : Same (Common.cut (swing saved) true true) (small false true) :=
    checked rfl (fun _ => rfl)
  exact congrArg (fun s => Row.mk s .ready .ready) (funext h)

theorem laterA (a : Bool) :
    twoTicks still ⟨true,a,true⟩ = ⟨small false true,.rest,.ready⟩ := by
  have h : Same (Common.cut broken false false) slower :=
    checked rfl (fun _ => rfl)
  have p : (entry false false).act still false false = ⟨slower,.rest,.rest⟩ :=
    congrArg (fun s => Row.mk s .rest .rest) (funext h)
  have q : Same (Common.cut (swing slower) false true) (small false true) :=
    checked rfl (fun _ => rfl)
  rw [twoTicks,p]
  exact congrArg (fun s => Row.mk s .rest .ready) (funext q)

theorem oneTooSoon (c : Order) (x y : Bool) :
    ¬ Returns ((entry false false).act c x y).field := by
  intro r
  have dark : ∀ a b d, shiftCut broken a b d (-11) = false := by decide +kernel
  exact Bool.noConfusion ((dark c.turn ((entry false false).takeA c)
    ((entry false false).takeB c)).symm.trans (r (-11)))

private theorem patterns (c d : Order) :
    permitted c d = true ↔
    (c = waitBoth ∧ d = serveBoth) ∨ (c = still ∧ d.turn = true ∧ d.allowB = true) := by
  rcases c with ⟨a,b,c⟩
  rcases d with ⟨u,v,w⟩
  revert a b c u v w
  decide +kernel

theorem timelyPlan (c d : Order) :
    Returns (twoTicks c d).field ↔ permitted c d = true := by
  constructor
  · intro e
    exact reject c.turn c.allowA c.allowB d.turn d.allowA d.allowB (e (-6)) (e (-11))
  · intro p
    rcases (patterns _ _).mp p with ⟨rfl,rfl⟩|⟨rfl,q,r⟩
    · rw [twoTicks,held,bothNow]
      exact fun _ => rfl
    · have t : d = ⟨true,d.allowA,true⟩ := by
        change Order.mk d.turn d.allowA d.allowB = _
        rw [q,r]
      rw [t,laterA]
      exact fun _ => rfl

def complete (c d : Order) :=
  Returns (twoTicks c d).field ∧ (twoTicks c d).a = .ready ∧ (twoTicks c d).b = .ready

/-- Through the deadline both withdrawals and the full pattern
can be delivered, in only one of the 64 two-tick command words. -/
theorem unique (c d : Order) : complete c d ↔ c = waitBoth ∧ d = serveBoth := by
  constructor
  · rintro ⟨h,a,_⟩
    rcases (patterns c d).mp ((timelyPlan c d).mp h) with yes | ⟨rfl,q,r⟩
    · exact yes
    · have t : d = ⟨true,d.allowA,true⟩ := by
        change Order.mk d.turn d.allowA d.allowB = _
        rw [q,r]
      rw [t,laterA] at a
      contradiction
  · rintro ⟨rfl,rfl⟩
    unfold complete
    rw [twoTicks,held,bothNow]
    exact ⟨fun _ => rfl,rfl,rfl⟩

/-- The same fixed firmware everywhere. It also reproduces each
of the five normal actions and never withholds there. -/
def protect (s : State) : Order :=
  let yes := !(s (-7) && s (-6) && !s (-9))
  ⟨s (-7) == s (-6),yes,yes⟩

theorem usual (p : Place) : protect p.look = ⟨sense p.look,true,true⟩ := by
  cases p <;> rfl

theorem senses : protect broken = waitBoth ∧ protect saved = serveBoth := ⟨rfl,rfl⟩

/-- The old two contact sites and the actual stages are identical
at the two deadlines. Either retain a distinction or acquire another. -/
theorem sameInputs (choose : Stage → Stage → Bool → Bool → Order) :
    let f := fun r : Row => choose r.a r.b (r.field (-7)) (r.field (-6))
    let p := f (entry false false)
    ¬ complete p (f ((entry false false).act p false false)) := by
  intro f p yes
  obtain ⟨a,b⟩ := (unique _ _).mp yes
  rw [a,held] at b
  exact Bool.noConfusion ((congrArg Order.allowA a).symm.trans (congrArg Order.allowA b))

#print axioms real
#print axioms unasked
#print axioms held
#print axioms bothNow
#print axioms laterA
#print axioms oneTooSoon
#print axioms timelyPlan
#print axioms unique
#print axioms usual
#print axioms senses
#print axioms sameInputs

end ReturnFuel.Rebuild.Fault
