import SameWeather

/-!
# Keep the outcome of a real first exchange

When a handoff happens, each side latches whether its first left
return reactivated a carrier. Both sides then use the same reader,
with neither a time input nor a direct width input. The initial
priority gate is still supplied. Closing it does not teach a role.
-/
namespace ReturnFuel.Common

open Dao.Core.LocalRegeneration (State)
open ReturnPass (Piece)
open Relay (engage route)
open FixedContact (small)

structure World where
  a : Device
  b : Device
  line : State

namespace World

def handoff (d e : Piece) : World := ⟨warm d 5,warm e 5,small false true⟩

def left (s : World) := s.line (-7) && engage s.a
def gotA (s : World) := draws s.left s.a
def right (s : World) := (s.line (-4) && !s.gotA) && engage s.b
def gotB (s : World) := draws s.right s.b

def localTurn (z : Device) (lit remembered : Bool) := route (lit != remembered) z

/-- Read the own site before its possible removal, even on a turn
where the other return has priority. Each on-site bit goes through
the very same switch. Width enters only the carrier transition. -/
def move (s : World) (ma mb x y : Bool) : World :=
  ⟨advance s.left x (localTurn s.a (s.line (-7)) ma) s.a,
   advance s.right y (localTurn s.b (s.line (-4)) mb) s.b,
   cut s.line s.gotA s.gotB⟩

def run (d e : Piece) (ma mb : Bool) (x y : Stream) : Nat → World
  | 0 => handoff d e
  | i+1 => (run d e ma mb x y i).move ma mb (x i) (y i)

def saved (d e : Piece) :=
  let h := handoff d e
  run d e h.gotA h.gotB

/-- Cut just B's connection from its first receipt to its later
routing. Leave the switch at the same setting as A's. -/
def clamped (d e : Piece) :=
  let h := handoff d e
  run d e h.gotA true

theorem difference (d e : Piece) :
    (handoff d e).gotA = true ∧ (handoff d e).gotB = false := by
  unfold handoff
  rw [reached,reached]
  exact ⟨rfl,rfl⟩

theorem noClock (n : Nat) (odd : Bool) (w : Stream) (m : Nat) :
    (clock true n != !odd) = slot odd m w n := by
  have h : clock true n = Relay.encode true n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [clock,ih]
      unfold Relay.encode
      split <;> split <;> first | omega | rfl | exact Bool.not_not _
  rw [h]
  unfold Relay.encode slot
  cases odd <;> split <;> first
    | (rw [decide_eq_false (by simp; omega)]; rfl)
    | (rw [decide_eq_true (by simp; omega)]; rfl)

def observe (t : Pair) (x y : Stream) (i : Nat) : World :=
  ⟨(t.a y).go x i,(t.b x).go y i,t.line x y i⟩

theorem replay (d e : Piece) (a b : Bool) (x y : Stream) (i : Nat) :
    run d e (!a) (!b) x y i = observe (priority d e (slot a) (slot b)) x y i := by
  let t := priority d e (slot a) (slot b)
  induction i with
  | zero =>
    rw [run,handoff,reached,reached]
    rfl
  | succ i ih =>
    let z := observe t x y i
    obtain ⟨fa,fb⟩ := actual d e (slot a) (slot b) x y i
    have lit : z.line (-7) = clock true i := fa.symm
    have other : z.line (-4) = clock true i := by
      have h := (outlets (b:=clock true i) (live:=true) (survives d e (slot a) (slot b) x y i)).2
      exact h.trans (Bool.and_true _)
    have aIn : z.left = (t.a y).input x i := by unfold left; rw [lit]; rfl
    have aOut : z.gotA = t.da x y i := by unfold gotA; rw [aIn]; rfl
    have bIn : z.right = (t.b x).input y i := by
      have p : (z.line (-4) && !t.da x y i) = spare d (slot a) x i := fb.symm
      unfold right; rw [aOut,p]; rfl
    have bOut : z.gotB = t.db x y i := by unfold gotB; rw [bIn]; rfl
    rw [run,ih]
    change z.move (!a) (!b) (x i) (y i) = observe t x y (i+1)
    unfold move localTurn
    rw [aIn,bIn,lit,other,noClock i a x 0,noClock i b y 0,aOut,bOut]
    rfl

theorem works (d e : Piece) (x y : Stream) (i : Nat) :
    saved d e x y i = observe (stagger d e) x y i := by
  unfold saved
  rw [(difference d e).1,(difference d e).2]
  exact replay d e false true x y i

end World

def gust : Stream := blot (late 0) 4

def payments (f : Nat → World) := total fun n =>
  (f n).gotA.toNat + (f n).gotB.toNat

private theorem expenses (d e : Piece) (a b : Bool) (x y : Stream) (i : Nat) :
    let t := priority d e (slot a) (slot b)
    payments (World.run d e (!a) (!b) x y) i = (t.a y).paid x i + (t.b x).paid y i := by
  intro t
  induction i with
  | zero => rfl
  | succ i ih =>
    let z := World.observe t x y i
    obtain ⟨fa,fb⟩ := actual d e (slot a) (slot b) x y i
    have lit : z.line (-7) = clock true i := fa.symm
    have aIn : z.left = (t.a y).input x i := by unfold World.left; rw [lit]; rfl
    have aOut : z.gotA = t.da x y i := by unfold World.gotA; rw [aIn]; rfl
    have bIn : z.right = (t.b x).input y i := by
      have p : (z.line (-4) && !t.da x y i) = spare d (slot a) x i := fb.symm
      unfold World.right; rw [aOut,p]; rfl
    have bOut : z.gotB = t.db x y i := by unfold World.gotB; rw [bIn]; rfl
    let f := World.run d e (!a) (!b) x y
    have eq : f i = z := World.replay d e a b x y i
    change payments f i + ((f i).gotA.toNat + (f i).gotB.toNat) =
      (t.a y).paid x i + (t.da x y i).toNat + ((t.b x).paid y i + (t.db x y i).toNat)
    rw [eq,aOut,bOut,show payments f i = _ from ih]
    omega

theorem savedCost (d e : Piece) (x y : Stream) (i : Nat) :
    payments (World.saved d e x y) i = ((stagger d e).a y).paid x i +
      ((stagger d e).b x).paid y i := by
  unfold World.saved
  rw [(World.difference d e).1,(World.difference d e).2]
  exact expenses d e false true x y i

theorem cutCost (d e : Piece) (x y : Stream) (i : Nat) :
    let t := priority d e (slot false) (slot false)
    payments (World.clamped d e x y) i = (t.a y).paid x i + (t.b x).paid y i := by
  unfold World.clamped
  rw [(World.difference d e).1]
  exact expenses d e false false x y i

/-- Project the sample through the exact six-state account. This
avoids asking the kernel to unfold four neighbours recursively through
both full worlds on each comparison. -/
private def following (i : Nat) :=
  clock true i && !(clock true i &&
    (Relay.point (clock true) (slot false) gust i).atStage.charge)

private theorem second (d : Piece) : spare d (slot false) gust = following := by
  funext i
  unfold spare take following
  rw [Relay.drawsAt]

private theorem imageB (d e : Piece) (b : Bool) (i : Nat) :
    view (World.run d e true (!b) gust gust i).b =
      (Relay.point following (slot b) gust i).atStage.frame := by
  have h := World.replay d e false b gust gust i
  simp only [Bool.not_false] at h
  rw [h]
  change (Relay.trial e (spare d (slot false) gust) (slot b)).state gust i = _
  rw [second]
  exact (Relay.represents ..).2

private theorem cost (d e : Piece) (b : Bool) (i : Nat) :
    let a := Relay.point (clock true) (slot false) gust i
    let c := Relay.point following (slot b) gust i
    payments (World.run d e true (!b) gust gust) i =
      a.misses + a.atStage.credit + (c.misses + c.atStage.credit) := by
  have h := expenses d e false b gust gust i
  simp only [Bool.not_false] at h
  dsimp only
  rw [h]
  change (Relay.trial d (clock true) (slot false)).paid gust i +
    (Relay.trial e (spare d (slot false) gust) (slot b)).paid gust i = _
  rw [second,Relay.bill,Relay.bill]

private theorem sameWhenSingle (z : World) (h : (view z.b).q = 1) (a b x y : Bool) :
    z.move true a x y = z.move true b x y := by
  have no : decide (2 ≤ z.b.live.stock.length) = false :=
    decide_eq_false (by change (view z.b).q = 1 at h; change ¬2 ≤ (view z.b).q; omega)
  simp only [World.move,World.localTurn,Relay.route,no,Bool.false_and]

theorem oneGust (d e : Piece) :
    let r := World.saved d e gust gust
    let s := World.clamped d e gust gust
    (∀ i, i ≤ 3 → r i = s i) ∧
    (r 4).a.live.right = true ∧ (view (r 4).b).right = false ∧
    (s 4).a.live.right = true ∧ (view (s 4).b).right = true ∧
    payments r 9 = 3 ∧ payments s 9 = 4 := by
  unfold World.saved World.clamped
  rw [(World.difference d e).1,(World.difference d e).2]
  dsimp only
  have a (b : Bool) : (World.run d e true (!b) gust gust 4).a.live.right = true := by
    have h := World.replay d e false b gust gust 4
    simp only [Bool.not_false] at h
    rw [h]
    change ((Relay.trial d (clock true) (slot false)).state gust 4).right = true
    rw [(Relay.represents ..).2]
    rfl
  have a1 := a true
  have a2 := a false
  have eb := imageB d e true
  have eb' := imageB d e false
  have eq1 := cost d e true 9
  have eq2 := cost d e false 9
  simp only [Bool.not_false,Bool.not_true] at a1 a2 eb eb' eq1 eq2
  refine ⟨?_,a1,?_,a2,?_,?_,?_⟩
  · intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have small : (view (World.run d e true false gust gust i).b).q = 1 := by
        rw [eb i]
        match i with
        | 0 | 1 | 2 => rfl
        | _+3 => omega
      rw [World.run,World.run,← ih (by omega)]
      exact sameWhenSingle _ small _ _ _ _
  · rw [eb 4]
    decide +kernel
  · rw [eb' 4]
    decide +kernel
  · rw [eq1]; decide +kernel
  · rw [eq2]; decide +kernel

#print axioms World.difference
#print axioms World.replay
#print axioms World.works
#print axioms savedCost
#print axioms oneGust
end ReturnFuel.Common
