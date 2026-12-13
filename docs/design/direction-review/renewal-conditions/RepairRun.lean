import RepairSignal
import Placement

/-!
# Where the three repair ticks fit

The requested withdrawals must occur on the original lit phase.
If both take, neither may need the very next lit phase. No additional
cooldown is assumed. Check one line, recomputing the switch and the
cost from the actual sites on each tick.
-/
namespace ReturnFuel.Rebuild

open Dao.Core.LocalRegeneration
open FixedContact (small)

def service (s : State) (a b : Bool) := Common.cut (if sense s then swing s else s) a b

/-- Five pictures for the proof. The switch does not read these names. -/
inductive Place where
  | lit | shade | bare | lifted | settle
  deriving DecidableEq

namespace Place

def look : Place → State
  | .lit => small false true
  | .shade => small true true
  | .bare => small true false
  | .lifted => middle
  | .settle => poised

def on : Place → Bool
  | .lit | .lifted => true
  | _ => false

def owing : Place → Nat
  | .lit | .shade => 0
  | .bare => 2
  | .lifted | .settle => 1

def next (a b : Bool) : Place → Place
  | .lit => if a && b then .bare else .shade
  | .shade | .settle => .lit
  | .bare => .lifted
  | .lifted => .settle

theorem day (p : Place) (a b : Bool) : (p.next a b).on = !p.on := by
  cases p <;> cases a <;> cases b <;> rfl

private theorem idle (s : State) :
    Same (service s false false) (tick sense s) := by
  apply Same.step
  intro i
  unfold FixedContact.leave
  repeat
    first | split | simp

theorem follows (p : Place) (a b : Bool) (can : a = true ∨ b = true → p = .lit) :
    Same (service p.look a b) (p.next a b).look ∧
    (sense p.look).toNat + (p.next a b).owing = p.owing + 2 * (a && b).toNat ∧
    (sense p.look = true → p.look (-10) ≠ p.look (-8)) := by
  cases p with
  | lit =>
    have q := Common.renew (b:=true) (live:=true) (s:=small false true) (u:=a) (v:=b)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    cases a <;> cases b <;> exact ⟨q,rfl,by intro e; contradiction⟩
  | shade | bare | lifted | settle =>
    cases a <;> cases b <;>
      first | exact False.elim (by cases can (.inl rfl))
            | exact False.elim (by cases can (.inr rfl))
            | skip
    all_goals refine ⟨(idle _).trans ?_,rfl,?_⟩
    all_goals first | exact LeastSupply.enough.idle true | exact forth | exact pause | exact back |
      (intro e; contradiction) | (intro _; decide)

end Place

structure Spaced (u v : Stream) : Prop where
  lit : ∀ i, u i = true ∨ v i = true → clock true i = true
  gap : ∀ i, u i = true → v i = true → u (i+2) = false ∧ v (i+2) = false

variable (u v : Stream)

def scene : Nat → Place
  | 0 => .lit
  | i+1 => (scene i).next (u i) (v i)

def line : Nat → State
  | 0 => small false true
  | i+1 => service (line i) (u i) (v i)

def doubles := total (fun i => (u i && v i).toNat)
def changed := total (fun i => (sense (line u v i)).toNat)

theorem phase (n : Nat) : (scene u v n).on = clock true n := by
  induction n with
  | zero => rfl
  | succ i ih => rw [scene,Place.day,ih,clock]

theorem justAfter {n : Nat} (h : scene u v n = .lifted) :
    ∃ i, n = i + 2 ∧ u i = true ∧ v i = true := by
  match n with
  | 0 => contradiction
  | 1 =>
    rw [scene,scene] at h
    cases a : u 0 <;> cases b : v 0 <;> rw [a,b] at h <;> contradiction
  | i+2 =>
    refine ⟨i,rfl,?_⟩
    rw [scene,scene] at h
    have prior (p : Place) (a b : Bool) : p.next a b = .lifted → p = .bare := by
      cases p <;> cases a <;> cases b <;> decide
    have double (p : Place) (a b : Bool) : p.next a b = .bare → a = true ∧ b = true := by
      cases p <;> cases a <;> cases b <;> decide
    exact double _ _ _ (prior _ _ _ h)

variable {u v : Stream}

theorem whenNeeded (h : Spaced u v) (n : Nat)
    (req : u n = true ∨ v n = true) : scene u v n = .lit := by
  have q := (phase u v n).trans (h.lit n req)
  cases e : scene u v n <;> rw [e] at q <;> first | rfl | contradiction | skip
  obtain ⟨i,eq,a,b⟩ := justAfter u v e
  obtain ⟨m,k⟩ := h.gap i a b
  rw [eq,m,k] at req
  cases req <;> contradiction

theorem actual (h : Spaced u v) (n : Nat) : Same (line u v n) (scene u v n).look := by
  induction n with
  | zero => exact fun _ => rfl
  | succ i ih =>
    rw [line,funext ih,scene]
    exact ((scene u v i).follows _ _ (whenNeeded h i)).1

/-- Every switch firing moves an occupied site. A double draw incurs
exactly two movements, some of which may still be outstanding. -/
theorem balance (h : Spaced u v) (n : Nat) :
    changed u v n + (scene u v n).owing = 2 * doubles u v n ∧
    (sense (line u v n) = true → line u v n (-10) ≠ line u v n (-8)) := by
  refine ⟨?_,by rw [funext (actual h n)]; exact ((scene u v n).follows _ _ (whenNeeded h n)).2.2⟩
  induction n with
  | zero => rfl
  | succ i ih =>
    have cost := ((scene u v i).follows _ _ (whenNeeded h i)).2.1
    change changed u v i + (sense (line u v i)).toNat + (scene u v (i+1)).owing =
      2 * (doubles u v i + (u i && v i).toNat)
    rw [funext (actual h i),scene]
    omega


theorem restored (h : Spaced u v) {n : Nat} (a : u n = true) (b : v n = true) :
    Same (line u v (n+1)) (small true false) ∧
    Same (line u v (n+2)) middle ∧
    Same (line u v (n+3)) poised ∧
    Same (line u v (n+4)) (small false true) := by
  have w : scene u v (n+1) = .bare := by rw [scene,whenNeeded h n (.inl a),a,b]; rfl
  have m : scene u v (n+2) = .lifted := by rw [scene,w]; rfl
  have p : scene u v (n+3) = .settle := by rw [scene,m]; rfl
  have f : scene u v (n+4) = .lit := by rw [scene,p]; rfl
  exact ⟨(actual h (n+1)).trans (by rw [w]; exact fun _ => rfl),
    (actual h (n+2)).trans (by rw [m]; exact fun _ => rfl),
    (actual h (n+3)).trans (by rw [p]; exact fun _ => rfl),
    (actual h (n+4)).trans (by rw [f]; exact fun _ => rfl)⟩

theorem clearSoon (u v : Stream) (n : Nat) :
    ∃ k, n ≤ k ∧ k ≤ n+3 ∧ (scene u v k).owing = 0 := by
  cases e : scene u v n with
  | lit | shade => exact ⟨n,by omega,by omega,by rw [e]; rfl⟩
  | bare => exact ⟨n+3,by omega,by omega,by rw [scene,scene,scene,e]; rfl⟩
  | lifted => exact ⟨n+2,by omega,by omega,by rw [scene,scene,e]; rfl⟩
  | settle => exact ⟨n+1,by omega,by omega,by rw [scene,e]; rfl⟩

theorem costIff (h : Spaced u v) (B : Nat) :
    (∀ n, changed u v n ≤ B) ↔ ∀ n, 2 * doubles u v n ≤ B := by
  constructor
  · intro cap n
    obtain ⟨k,nk,_,paid⟩ := clearSoon u v n
    have p := (balance h k).1
    have q := cap k
    have a : doubles u v n ≤ doubles u v k := ReturnFuel.grows _ nk
    omega
  · intro cap n
    have := (balance h n).1
    specialize cap n
    omega

#print axioms whenNeeded
#print axioms actual
#print axioms restored
#print axioms balance
#print axioms clearSoon
#print axioms costIff

end ReturnFuel.Rebuild
