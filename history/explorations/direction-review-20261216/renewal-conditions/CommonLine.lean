import PhaseOnLine

/-!
# Two junctions use the same six sites

The first junction draws at −7, the second at −4. Both sites are
lit on the initial tick. We update *one* line from the two actual
withdrawals before checking that the scheduled inputs really exist.
A simultaneous withdrawal can prevent all later withdrawals.
-/
namespace ReturnFuel.Common

open Dao.Core.LocalRegeneration (State Same step)
open ReturnPass (Piece)
open FixedContact (small leave)
open Trials

/-- The left behavior may depend on the right history and vice versa.
The warm-up tag at either junction is fixed before either history. -/
structure Pair where
  a : Stream → Trials
  b : Stream → Trials
  fixedA : ∀ u v, (a u).tag = (a v).tag
  fixedB : ∀ u v, (b u).tag = (b v).tag

def take (t : Trials) (w : Stream) (n : Nat) := draws (t.input w n) (t.go w n)
def cut (s : State) (u v : Bool) := step (leave s (u,false) (v,false))

theorem outlets {s : State} {b live : Bool} (h : Same s (small (!b) live)) :
    s (-7) = (b && live) ∧ s (-4) = (b && live) := by
  rw [h _,h _]
  cases b <;> cases live <;> exact ⟨rfl,rfl⟩

/-- The two cuts happen at distinct sites. The loss of the next
supply is a theorem about the old four-neighbour rule. -/
theorem renew {s : State} {b live : Bool} (h : Same s (small (!b) live))
    {u v : Bool} (a : u = true → s (-7) = true) (c : v = true → s (-4) = true) :
    Same (cut s u v) (small b (live && !(u && v))) := by
  have aux := FixedContact.supply (wide:=false) (b:=!b) (live:=live) h u v
  have lu := (outlets h).1
  have lv := (outlets h).2
  rw [lu] at a
  rw [lv] at c
  rw [Bool.not_not] at aux
  cases b <;> cases live <;> cases u <;> cases v <;>
    first | exact aux | exact False.elim (Bool.noConfusion (a rfl)) |
      exact False.elim (Bool.noConfusion (c rfl))

namespace Pair
variable (t : Pair)

def da (x y : Stream) := take (t.a y) x
def db (x y : Stream) := take (t.b x) y

def line (x y : Stream) : Nat → State
  | 0 => small false true
  | n+1 => cut (line x y n) (t.da x y n) (t.db x y n)

/-- An input is allowed only when that outlet is really lit.
This is stronger than merely requiring withdrawal at a lit site. -/
def Wired : Prop := ∀ x y i,
    ((t.a y).input x i = true → t.line x y i (-7) = true) ∧
    ((t.b x).input y i = true → t.line x y i (-4) = true)

def intact (x y : Stream) : Nat → Bool
  | 0 => true
  | i+1 => intact x y i && !(t.da x y i && t.db x y i)

def Both (D E : Stream → Prop) := ∀ x, D x → ∀ y, E y →
  Succeeds ((t.a y).state x) ∧ Succeeds ((t.b x).state y)

def Finite (D E : Stream → Prop) : Prop :=
  ∀ x, D x → ∀ y, E y → ∀ n, ∃ k, ∀ v, D v → ∀ z, E z → Agree k x v → Agree k y z →
    ∀ i, i ≤ n → (t.a y).state x i = (t.a z).state v i ∧
      (t.b x).state y i = (t.b v).state z i

def Tied (D : Stream → Prop) : Prop :=
  ∀ w, D w → ∀ n, t.da w w n = t.db w w n

def TotalCap (D E : Stream → Prop) (n : Nat) :=
  ∀ x, D x → ∀ y, E y → ∀ i, (t.a y).paid x i + (t.b x).paid y i ≤ n

variable {t : Pair} {D E : Stream → Prop}

private theorem powered {r : Trials} {w : Stream} {n : Nat} (a : take r w n = true) :
    r.input w n = true := by
  unfold take at a
  cases h : r.input w n
  · rw [h] at a; contradiction
  · rfl

theorem phase (wire : t.Wired) (x y : Stream) (i : Nat) :
    Same (t.line x y i) (small (!(clock true i)) (t.intact x y i)) := by
  induction i with
  | zero => exact fun _ => rfl
  | succ i ih =>
    rw [line,intact,clock,Bool.not_not]
    exact renew ih (fun a => (wire x y i).1 (powered a)) (fun c => (wire x y i).2 (powered c))

theorem lost (wire : t.Wired) {x y : Stream} {i : Nat}
    (a : t.da x y i = true) (b : t.db x y i = true) (j : Nat) (h : i < j) :
    t.line x y j (-7) = false ∧ t.line x y j (-4) = false := by
  have off : t.intact x y j = false := by
    induction h with
    | refl => rw [intact,a,b]; exact Bool.and_false _
    | step _ ih => rw [intact,ih]; rfl
  rw [(outlets (phase wire x y j)).1,(outlets (phase wire x y j)).2,off,Bool.and_false]
  exact ⟨rfl,rfl⟩

def diagonal (t : Pair) : Trials where
  tag := (t.a (late 0)).tag
  go w := (t.a w).go w
  input w := (t.a w).input w
  start w := by rw [(t.a w).start,t.fixedA w (late 0)]
  move w := (t.a w).move w

/-- In equal histories equal withdrawals permit at most one
reactivation per junction, even with arbitrary memory and preview. -/
theorem tiedBill (wire : t.Wired) (symm : t.Tied D) : t.diagonal.Limit D 1 := by
  intro w hw n
  have h : t.diagonal.paid w n + (t.intact w w n).toNat = 1 := by
    induction n with
    | zero => rfl
    | succ i ih =>
      change t.diagonal.paid w i + (t.da w w i).toNat + (t.intact w w (i+1)).toNat = _
      rw [intact,← symm w hw i]
      cases a : t.da w w i
      · simpa using ih
      · have lit := (wire w w i).1 (powered a)
        rw [(outlets (phase wire w w i)).1] at lit
        have on := (Bool.and_eq_true _ _ |>.mp lit).2
        rw [on] at ih ⊢
        exact ih
  omega

theorem tiedNeedsWindow (wire : t.Wired) (symm : t.Tied D) (fin : t.Finite D D)
    (ok : t.Both D D) : EventuallyKnown D := by
  have f : t.diagonal.Finite D := by
    intro w hw n
    obtain ⟨k,h⟩ := fin w hw w hw n
    exact ⟨k,fun v hv eq i hi => (h v hv v hv eq eq i hi).1⟩
  exact oneNeeded f (fun w h => (ok w h w h).1) (tiedBill wire symm)

end Pair

def together (a b : Trials) : Pair := ⟨fun _ => a,fun _ => b,fun _ _ => rfl,fun _ _ => rfl⟩

theorem separate {a b : Trials} {D E : Stream → Prop} (fa : a.Finite D) (fb : b.Finite E) :
    (together a b).Finite D E := by
  intro x hx y hy n
  obtain ⟨k,h⟩ := fa x hx n
  obtain ⟨l,g⟩ := fb y hy n
  exact ⟨max k l,fun v hv z hz a' b' i hi =>
    ⟨h v hv (fun j u => a' j (by omega)) i hi, g z hz (fun j u => b' j (by omega)) i hi⟩⟩

/-- Synchronised withdrawal is sometimes enough. It can accomplish
both tasks even while extinguishing all future supply. -/
theorem tiedIff (d e : Piece) (D : Stream → Prop) :
    (∃ t : Pair, (t.a (late 0)).tag = d ∧ (t.b (late 0)).tag = e ∧
      t.Wired ∧ t.Tied D ∧ t.Finite D D ∧ t.Both D D) ↔ EventuallyKnown D := by
  constructor
  · rintro ⟨_,_,_,w,h,f,g⟩
    exact Pair.tiedNeedsWindow w h f g
  · intro known
    let t := together (release d (ring D)) (release e (ring D))
    have finite (p : Piece) : (release p (ring D)).Finite D :=
      releaseFinite _ _ (fun x y n h => onPast _ x y n (fun j hj => h j (by omega)))
    refine ⟨t,rfl,rfl,?_,?_,separate (finite d) (finite e),fun x hx y hy =>
      ⟨knownSuffices d known x hx,knownSuffices e known y hy⟩⟩
    · intro x y i
      cases i with
      | zero => exact ⟨fun _ => rfl,fun _ => rfl⟩
      | succ _ => exact ⟨fun h => Bool.noConfusion h,fun h => Bool.noConfusion h⟩
    · intro w _ i
      cases i <;> rfl

theorem noTies {t : Pair} (wire : t.Wired) (fin : t.Finite (Brief 1) (Brief 1))
    (win : t.Both (Brief 1) (Brief 1)) : ¬ t.Tied (Brief 1) := by
  intro tied
  have known := Pair.tiedNeedsWindow wire tied fin win
  have risk : Exposed (Brief 1) 1 (late 0) := exposedBrief 1
  exact risk.2 (known _ risk.1)

#print axioms renew
#print axioms Pair.phase
#print axioms Pair.lost
#print axioms Pair.tiedBill
#print axioms tiedIff
#print axioms noTies
end ReturnFuel.Common
