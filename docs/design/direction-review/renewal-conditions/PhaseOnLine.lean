import Alternation
import FieldDrive

/-!
# No wire carrying time or remote width

At handoff the target is the current outlet reading. A left return
that already waited, with no remaining pressure on the right, toggles
that target. To start an attempt, wait for the opposite outlet reading.
The next delivery will then see the target phase.
-/
namespace ReturnFuel.Relay

open ReturnPass (Piece)
open ReturnPressure (pressure)
open Dao.Core.LocalRegeneration (State Same)

structure Circuit where
  device : Device
  line : State
  target : Bool

def missedHere (s : Device) : Bool := oldReturn s.live && !pressure s.live

def adjust (z : Circuit) : Bool :=
  if missedHere z.device then !z.target else z.target

def offer (z : Circuit) := tap z.line && engage z.device

def runStep (w : Bool) (z : Circuit) : Circuit :=
  let turn := route (tap z.line != adjust z) z.device
  ⟨advance (offer z) w turn z.device, takeStep (draws (offer z) z.device) z.line, adjust z⟩

def machine (d : Piece) (first : Bool) (w : Stream) : Nat → Circuit
  | 0 => ⟨warm d 5,source first,tap (source first)⟩
  | i+1 => runStep (w i) (machine d first w i)

def encode (b : Bool) (m : Nat) := if m%2 = 0 then b else !b

theorem output (b : Bool) (n m : Nat) (w : Stream) :
    (clock b n != encode b m) = change m w n := by
  have h : clock b n = encode b n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [clock,ih]
      unfold encode
      split <;> split <;> first | omega | rfl | exact Bool.not_not _
  rw [h]
  unfold encode change
  split <;> split <;> first
    | (rw [decide_eq_false (by omega)]; cases b <;> rfl)
    | (rw [decide_eq_true (by omega)]; cases b <;> rfl)

private theorem readsMiss (s : Device) :
    missedHere s = (!(view s).right && (view s).returns && ((view s).l == 1) &&
      !(decide (2 ≤ (view s).r))) := by
  rw [reads]
  rcases s with ⟨⟨q,r,l,x⟩,d⟩
  cases r <;> cases x <;> rfl

theorem detected (d : Piece) (p : Stream) (w : Stream) (i : Nat) :
    missedHere ((trial d p change).go w (i+1)) =
      (((trial d p change).go w i).live.right && !w i) := by
  have eq (n : Nat) : view ((trial d p change).go w n) = (point p change w n).atStage.frame :=
    (represents _ _ _ _ _).2
  rw [readsMiss,eq,show ((trial d p change).go w i).live.right =
    (point p change w i).atStage.frame.right from congrArg Frame.right (eq i)]
  rw [point]
  dsimp only
  cases (point p change w i).atStage <;> cases h : w i <;> cases p i <;>
    cases change (point p change w i).misses w i <;> rfl

private theorem toggle (b : Bool) (m : Nat) (x : Bool) :
    (if x then !encode b m else encode b m) = encode b (m+x.toNat) := by
  cases x
  · rfl
  · change (!encode b m) = encode b (m+1)
    unfold encode
    split <;> split <;> first | omega | rfl | exact Bool.not_not _

variable (d : Piece) (first : Bool) (w : Stream)

theorem realizes (i : Nat) :
    let z := machine d first w i
    let p := clock first
    let x := delivery d p change w i
    z.device = x.2 ∧ Same z.line (source (p i)) ∧ adjust z = encode first x.1 := by
  induction i with
  | zero =>
    rw [machine,reached]
    cases first <;> exact ⟨rfl,fun _ => rfl,rfl⟩
  | succ i ih =>
    let z := machine d first w i
    let p := clock first
    let x := delivery d p change w i
    have ok : draws (offer z) z.device = true → tap z.line = true := by
      intro h
      cases e : tap z.line
      · unfold offer at h; rw [e] at h; contradiction
      · rfl
    obtain ⟨lit,grows,_⟩ := regrows ih.2.1 _ ok
    have same : (machine d first w (i+1)).device = (delivery d p change w (i+1)).2 := by
      change (runStep (w i) z).device = _
      have a : z.device = x.2 := ih.1
      have f : adjust z = encode first x.1 := ih.2.2
      simp only [runStep,offer,f,show tap z.line = clock first i from lit,a]
      rw [output first i x.1 w]
      rfl
    refine ⟨same,grows,?_⟩
    change (if missedHere (machine d first w (i+1)).device then !adjust z else adjust z) = _
    rw [same,show missedHere (delivery d p change w (i+1)).2 =
      (x.2.live.right && !w i) from detected d p w i,show adjust z = encode first x.1 from ih.2.2]
    exact toggle first x.1 _

theorem outlet (n : Nat) :
    let z := machine d first w n
    let t := trial d (clock first) change
    tap z.line = clock first n ∧ offer z = t.input w n ∧
      (draws (offer z) z.device = true →
        z.line (-7) ≠ Dao.Core.LocalRegeneration.remove [-7] z.line (-7)) := by
  intro z t
  have ok : draws (offer z) z.device = true → tap z.line = true := by
    intro h
    cases e : tap z.line
    · unfold offer at h; rw [e] at h; contradiction
    · rfl
  have a : Same z.line (source (clock first n)) := (realizes d first w n).2.1
  obtain ⟨lit,_,actual⟩ := regrows a _ ok
  refine ⟨lit,?_,actual⟩
  have eq : z.device = (delivery d (clock first) change w n).2 := (realizes d first w n).1
  unfold offer
  rw [lit,eq]; rfl

def withdrawals := total fun n =>
  let z := machine d first w n
  (draws (offer z) z.device).toNat

theorem ledger (i : Nat) :
    let t := trial d (clock first) change
    let y := point (clock first) change w i
    let z := machine d first w i
    withdrawals d first w i = y.misses + y.atStage.credit ∧
    RenewalLedger.Trace (fun _ => True) (Book.level 2 2) (t.events w i)
      (Book.book (view z.device)) ∧ (view z.device).active + z.device.worn.length = 4 := by
  intro t y z
  have eq : z.device = t.go w i := (realizes d first w i).1
  have count : withdrawals d first w i = t.paid w i := by
    unfold withdrawals Trials.paid
    apply congrArg (fun f => total f i)
    funext n
    dsimp only
    have h : (machine d first w n).device = t.go w n := (realizes d first w n).1
    rw [(outlet d first w n).2.1,h]
  rw [eq]
  exact ⟨count.trans (bill ..),t.recorded _ _,t.material _ _⟩

/-- A single actual device works path by path, without knowing
which parity will work or whether any will work. -/
theorem onLine :
    Succeeds (fun i => view (machine d first w i).device) ↔ Tail w := by
  let t := trial d (clock first) change
  have eq : (fun i => view (machine d first w i).device) = t.state w :=
    funext fun i => congrArg view (realizes d first w i).1
  rw [eq]
  refine ⟨fun ok => ?_,fun h => toTail _ _ d (pulses first) h⟩
  have win : t.Wins (fun v => v = w) := by rintro v rfl; exact ok
  exact needsTail win rfl

#print axioms output
#print axioms detected
#print axioms realizes
#print axioms outlet
#print axioms ledger
#print axioms onLine
end ReturnFuel.Relay
