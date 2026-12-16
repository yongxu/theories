import CommonLine

/-!
# A request at one outlet leaves a turn at the other

Give A first access. Do not alternate grants by decree. The previous
draw itself prevents A from consuming the next lit tick. This is a
fact about the four-carrier process and the spacing of the outlet.
-/
namespace ReturnFuel.Common

open Trials
open ReturnPass (Piece)
open Relay (Permit trial point delivery)

def spare (d : Piece) (u : Permit) (x : Stream) : Stream :=
  fun n => clock true n && !take (trial d (clock true) u) x n

def priority (d e : Piece) (u v : Permit) : Pair where
  a _ := trial d (clock true) u
  b x := trial e (spare d u x) v
  fixedA _ _ := rfl
  fixedB _ _ := rfl

variable (d e : Piece) (u v : Permit) (x y : Stream)

theorem letsThrough (i : Nat) (hit : take (trial d (clock true) u) x i = true) :
    spare d u x (i+2) = true := by
  unfold take at hit
  rw [Relay.drawsAt] at hit
  obtain ⟨lit,charged⟩ := (Bool.and_eq_true _ _ |>.mp hit)
  have h : (point (clock true) u x (i+1)).atStage = .ready := by
    rw [Relay.point]
    dsimp only
    rw [lit]
    cases eq : (point (clock true) u x i).atStage <;> rw [eq] at charged <;>
      first | rfl | contradiction
  unfold spare take
  rw [Relay.drawsAt,show clock true (i+2) = true from (Bool.not_not _).trans lit,Relay.point]
  dsimp only
  rw [h]
  cases u (point (clock true) u x (i+1)).misses x (i+1) <;> rfl

theorem recurring : Recurrent (spare d u x) := by
  intro k
  obtain ⟨i,ki,h⟩ := pulses true k
  cases a : take (trial d (clock true) u) x i
  · exact ⟨i,ki,by dsimp only; unfold spare; rw [h,a]; rfl⟩
  · exact ⟨i+2,by omega,letsThrough _ _ _ _ a⟩

/-- The provisional clocks used to define the two histories are
reproduced by this single evolving line after the actual removals. -/
theorem survives (n : Nat) :
    Dao.Core.LocalRegeneration.Same ((priority d e u v).line x y n)
      (source (clock true n)) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ i ih =>
    let t := priority d e u v
    have a (h : t.da x y i = true) : clock true i = true :=
      drawNeedsPulse (w:=x) (i:=i) (Relay.access d (clock true) u) h
    have b (h : t.db x y i = true) : spare d u x i = true :=
      drawNeedsPulse (w:=y) (i:=i) (Relay.access e (spare d u x) v) h
    have single : (t.da x y i && t.db x y i) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨on,other⟩ := (Bool.and_eq_true _ _ |>.mp h)
      have no : (!t.da x y i) = true := (Bool.and_eq_true _ _ |>.mp (b other)).2
      rw [on] at no
      contradiction
    have read := outlets (live:=true) (b:=clock true i) ih
    have after := renew (live:=true) (b:=clock true i) (u:=t.da x y i) (v:=t.db x y i) ih
      (fun h => read.1.trans (by rw [a h]; rfl))
      (fun h => read.2.trans (by rw [(Bool.and_eq_true _ _ |>.mp (b h)).1]; rfl))
    rw [single] at after
    rw [Pair.line,clock,source,Bool.not_not]
    exact after

theorem actual (i : Nat) :
    let t := priority d e u v
    clock true i = t.line x y i (-7) ∧
      spare d u x i = (t.line x y i (-4) && !t.da x y i) := by
  intro t
  have read := outlets (live:=true) (b:=clock true i) (survives d e u v x y i)
  simp only [Bool.and_true] at read
  refine ⟨read.1.symm,?_⟩
  exact congrArg (· && !t.da x y i) read.2.symm

theorem wired : (priority d e u v).Wired := by
  intro a b i
  obtain ⟨p,q⟩ := actual d e u v a b i
  constructor
  · intro h
    rw [← p]
    exact Relay.access d _ u a i h
  · intro h
    have g := Relay.access e (spare d u a) v b i h
    rw [q] at g
    exact (Bool.and_eq_true _ _ |>.mp g).1

def Local (u : Permit) := ∀ m x y i, Agree i x y → u m x i = u m y i

theorem finite {D E : Stream → Prop} (past : Local u) (past' : Local v) :
    (priority d e u v).Finite D E := by
  intro l _ r _ n
  refine ⟨n,fun a _ b _ h g i hi => ?_⟩
  have eq (j : Nat) (jn : j ≤ n) : delivery d (clock true) u l j = delivery d (clock true) u a j :=
    Relay.samePast _ _ _ past (fun t ht => h t (by omega))
  have sp (j : Nat) (jn : j < n) : spare d u l j = spare d u a j := by
    simp only [spare,take,trial,eq j (Nat.le_of_lt jn)]
  have other : delivery e (spare d u l) v r i = delivery e (spare d u a) v b i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Relay.delivery,Relay.delivery,ih (by omega),g i hi,sp i hi]
      simp only [past' _ r b i (fun j hj => g j (by omega))]
  exact ⟨congrArg (fun t : Nat × Device => view t.2) (eq i hi),
    congrArg (fun t : Nat × Device => view t.2) other⟩

theorem shared : (priority d e Relay.change Relay.change).Both Tail Tail :=
  fun a ha _ hb =>
    ⟨Relay.toTail _ _ _ (pulses true) ha,Relay.toTail _ _ _ (recurring d _ a) hb⟩

theorem ordinary : (priority d e Relay.free Relay.free).Both Lasting Lasting :=
  fun a ha b hb =>
    ⟨Relay.easy d _ (pulses true) a ha, Relay.easy e _ (recurring d _ a) b hb⟩

#print axioms letsThrough
#print axioms recurring
#print axioms survives
#print axioms actual
#print axioms wired
#print axioms finite
#print axioms shared
#print axioms ordinary
end ReturnFuel.Common
