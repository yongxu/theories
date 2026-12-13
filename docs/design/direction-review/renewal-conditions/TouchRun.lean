import Visitor

/-!
# Allow the old local contact as well as travel

At the beginning of a tick the reader may consume the lights under
its two-site detector. It learns no extra bit about what it consumed.
Then the switch, devices, vote and displacement proceed as before.
Past tick 15 the two machines run independently of their supply.
-/
namespace ReturnFuel.Rebuild.Fault.Front.Touch

open Dao.Core.LocalRegeneration
open ReturnPass (Piece)
open Common (World)

structure Action where
  strike : Bool
  byOne : Move 1

def contact (s : State) (i : Int) (a : Action) : State :=
  if a.strike then remove [i,i+1] s else s

def actual (r : Reader) (a : Action) :=
  let s := contact r.scene.line r.place a
  walk false 1 {r with scene := {r.scene with line := s}} a.byOne

theorem passive (r : Reader) (j : Move 1) : actual r ⟨false,j⟩ = walk false 1 r j := rfl

structure Plot where
  field : State
  pos : Int

def switchAt (s : State) := if s (-7) == s (-6) then swing s else s

def go (p : Plot) (a : Action) : Plot :=
  ⟨step (switchAt (contact p.field p.pos a)),p.pos+a.byOne.val⟩

def read (p : Plot) := register p.field p.pos
def openAt (here : Bool) (d : Nat) : Plot := ⟨(path false here (15+d)).field,10⟩

variable (u z : Piece) (here : Bool)

def attach (n : Nat) (p : Plot) : Reader :=
  ⟨n,{machines u z false here n with line := p.field},p.pos⟩

theorem start (d : Nat) : arrive u z false here (15+d) 10 =
    attach u z here (15+d) (openAt here d) := by
  rw [arrive,attach,openAt,← (followsPath u z false here (15+d)).1]

theorem fixed (n : Nat) (l : 15 ≤ n) (s : State) :
    let w := machines u z false here n
    applyOrder {w with line := s} (order false n s) (width n) (width n) =
      {machines u z false here (n+1) with line := step (switchAt s)} := by
  intro w
  have frames := followsPath u z false here n
  have done := (kept false here).2.2 n (by change 6 ≤ n; omega)
  have a (yes : Bool) : used w.a yes = false :=
    (Relay.Stage.agrees frames.2.1 yes true true).2.1.trans (by rw [done.1,Bool.and_false])
  have b (yes : Bool) : used w.b yes = false :=
    (Relay.Stage.agrees frames.2.2 yes true true).2.1.trans (by rw [done.2,Bool.and_false])
  have same (v : Device) (off : ∀ on, used v on = false) (x y : Bool) :
      advance (supply v x) (width n) (Relay.route true v) v =
      advance (supply v y) (width n) (Relay.route true v) v := by
    unfold used at off
    unfold advance
    rw [off,off]
  have clear (t : State) : Common.cut t false false = step t := by
    apply congrArg step
    funext i
    unfold FixedContact.leave
    split <;> simp
  have rs : shiftCut s (order false n s).turn false false = step (switchAt s) := by
    rw [shiftCut,clear,order,if_neg (by omega : n ≠ 3)]
    rfl
  rw [machines]
  dsimp only [applyOrder]
  rw [a,b,rs,same w.a a _ (w.line (-7) && (order false n w.line).allowA),
    same w.b b _ (w.line (-4) && (order false n w.line).allowB)]

theorem one (n : Nat) (l : 15 ≤ n) (p : Plot) (a : Action) :
    actual (attach u z here n p) a = attach u z here (n+1) (go p a) := by
  dsimp only [actual,attach,walk,go]
  rw [fixed u z here n l]

theorem all (d : Nat) (word : List Action) :
    word.foldl actual (arrive u z false here (15+d) 10) =
      attach u z here (15+d+word.length) (word.foldl go (openAt here d)) := by
  have h (w : List Action) (p : Plot) (n : Nat) (l : 15 ≤ n) :
      w.foldl actual (attach u z here n p) = attach u z here (n+w.length) (w.foldl go p) := by
    induction w generalizing n p with
    | nil => rfl
    | cons a w ih =>
      rw [List.foldl_cons,List.foldl_cons,one _ _ _ n l,ih _ _ (by omega),
        List.length_cons,show n+1+w.length = n+(w.length+1) by omega]
  rw [start,h _ _ _ (by omega)]

theorem question (d : Nat) (word : List Action) :
    Dao.Core.Continuation.after actual ask (word,()) (arrive u z false here (15+d) 10) ↔
      read (word.foldl go (openAt here d)) = true := by
  change ask () (word.foldl _ _) ↔ _
  rw [all]
  rfl

#print axioms passive
#print axioms start
#print axioms one
#print axioms all
#print axioms question

end ReturnFuel.Rebuild.Fault.Front.Touch
