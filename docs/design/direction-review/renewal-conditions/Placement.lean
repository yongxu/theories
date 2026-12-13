import FirstReturn

/-!
# Change the site, remove the priority gate and the stored bit

One cable from each of the old left and right pairs. The two
junctions do not observe each other. Both use the same rule as if
alone. The starting phase, cable positions and physical linkages
are fixed. The shared field is computed once after both actions.
-/
namespace ReturnFuel.Common.Sites

open Relay (Stage point engage route free trial)
open Dao.Core.LocalRegeneration (State Same step)
open FixedContact (small leave pulse)
open ReturnPass (Piece)

def firstSite (a : Bool) : Int := if a then -6 else -7
def secondSite (b : Bool) : Int := if b then -5 else -4

def supplyA (a : Bool) (z : World) := z.line (firstSite a) && engage z.a
def supplyB (b : Bool) (z : World) := z.line (secondSite b) && engage z.b

def turn (a b x y : Bool) (z : World) : World :=
  let pa := supplyA a z
  let pb := supplyB b z
  let l := pulse (!a) (draws pa z.a)
  let r := pulse (!b) (draws pb z.b)
  ⟨advance pa x (route true z.a) z.a,
   advance pb y (route true z.b) z.b,
   step (leave z.line l r)⟩

def run (a b : Bool) (d e : Piece) (x y : Stream) : Nat → World
  | 0 => World.handoff d e
  | n+1 => turn a b (x n) (y n) (run a b d e x y n)

structure Configuration where
  left : Stage
  right : Stage
  live : Bool

def available (a phase live : Bool) := (a == phase) && live

def tick (a b phase x y : Bool) (c : Configuration) : Configuration :=
  let u := available a phase c.live
  let v := available b phase c.live
  ⟨c.left.next u true x, c.right.next v true y,
    c.live && !((u && c.left.charge) && (v && c.right.charge))⟩

def observe (a b : Bool) (x y : Stream) : Nat → Configuration
  | 0 => ⟨.rest,.rest,true⟩
  | n+1 => tick a b (clock false n) (x n) (y n) (observe a b x y n)

def Models (z : World) (c : Configuration) (phase : Bool) :=
  view z.a = c.left.frame ∧ view z.b = c.right.frame ∧ Same z.line (small phase c.live)

private theorem openAt {s : State} {phase live : Bool} (h : Same s (small phase live))
    (a b : Bool) :
    s (firstSite a) = available a phase live ∧ s (secondSite b) = available b phase live := by
  rw [h _,h _]
  cases phase <;> cases live <;> cases a <;> cases b <;> exact ⟨rfl,rfl⟩

private theorem action {s : State} {phase live : Bool} (h : Same s (small phase live))
    (a b u v : Bool) :
    Same (step (leave s (pulse (!a) (available a phase live && u))
                        (pulse (!b) (available b phase live && v))))
      (small (!phase) (live && !((available a phase live && u) &&
                                  (available b phase live && v)))) := by
  let f := fun t z => available t phase live && z
  have left (t z : Bool) : pulse (!phase) (live && f t z) = pulse (!t) (f t z) := by
    unfold f
    cases phase <;> cases live <;> cases t <;> cases z <;> rfl
  have g := FixedContact.supply (wide:=false) (b:=phase) (live:=live) h (f a u) (f b v)
  rw [left,left] at g
  exact g

theorem projects (a b : Bool) (d e : Piece) (x y : Stream) (n : Nat) :
    Models (run a b d e x y n) (observe a b x y n) (clock false n) := by
  induction n with
  | zero =>
    rw [run,World.handoff,reached,reached,observe]
    exact ⟨rfl,rfl,fun _ => rfl⟩
  | succ i ih =>
    obtain ⟨l,r,h⟩ := ih
    obtain ⟨p,q⟩ := openAt h a b
    have f := Stage.agrees l (available a (clock false i) (observe a b x y i).live) true (x i)
    have g := Stage.agrees r (available b (clock false i) (observe a b x y i).live) true (y i)
    rw [run,observe,clock]
    unfold turn supplyA supplyB
    rw [p,q]
    refine ⟨f.2.2,g.2.2,?_⟩
    dsimp only
    rw [f.2.1,g.2.1]
    exact action h a b _ _

private theorem scheduled (a : Bool) (n : Nat) :
    available a (clock false n) true = clock (!a) n := by
  induction n with
  | zero => cases a <;> rfl
  | succ i ih =>
    rw [clock,clock,← ih]
    cases a <;> cases clock false i <;> rfl

theorem apart {a b : Bool} (h : a ≠ b) (x y : Stream) (n : Nat) :
    observe a b x y n =
      ⟨(point (clock (!a)) free x n).atStage,(point (clock (!b)) free y n).atStage,true⟩ := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [observe,ih,tick,Relay.point,Relay.point,scheduled,scheduled]
    have ex : (clock (!a) i && clock (!b) i) = false := by
      rw [← scheduled,← scheduled]
      cases a <;> cases b <;> cases clock false i <;> first | rfl | contradiction
    dsimp only
    have off (u v : Bool) : ((clock (!a) i && u) && (clock (!b) i && v)) = false := by
      cases h' : clock (!a) i
      · rfl
      · rw [h'] at ex
        have e : clock (!b) i = false := (Bool.true_and _).symm.trans ex
        rw [e]; exact Bool.and_false _
    rw [off]; rfl

variable {a b : Bool} (d e : Piece) (x y : Stream)

theorem tracks (h : a ≠ b) (i : Nat) :
    let z := run a b d e x y i
    view z.a = (trial d (clock (!a)) free).state x i ∧
    view z.b = (trial e (clock (!b)) free).state y i ∧
    Same z.line (small (clock false i) true) := by
  have m := projects a b d e x y i
  rw [apart h] at m
  exact ⟨m.1.trans (Relay.represents ..).2.symm,m.2.1.trans (Relay.represents ..).2.symm,m.2.2⟩

def Both (a b : Bool) (d e : Piece) (x y : Stream) :=
  Succeeds (fun i => view (run a b d e x y i).a) ∧
  Succeeds (fun i => view (run a b d e x y i).b)

theorem works (h : a ≠ b) (hx : Lasting x) (hy : Lasting y) : Both a b d e x y := by
  unfold Both
  rw [funext (fun i => (tracks d e x y h i).1),funext (fun i => (tracks d e x y h i).2.1)]
  exact ⟨Relay.easy _ _ (pulses _) x hx,Relay.easy _ _ (pulses _) y hy⟩

def trouble (a : Bool) : Stream := blot (late 0) (2+a.toNat)

theorem ends (a : Bool) : Lasting (trouble a) := by
  refine ⟨4,fun i hi => ?_⟩
  have h : a.toNat ≤ 1 := by cases a <;> decide
  unfold trouble blot
  rw [if_neg (by omega)]
  exact decide_eq_true (Nat.zero_le _)

theorem togetherFails (a : Bool) : ¬ Both a a d e (trouble a) (trouble a) := by
  intro yes
  have dead (i : Nat) (h : 5 ≤ i) :
      observe a a (trouble a) (trouble a) i = ⟨.rest,.rest,false⟩ := by
    induction h with
    | refl => cases a <;> rfl
    | @step i _ ih =>
      rw [observe,ih]
      cases a <;> cases clock false i <;> rfl
  obtain ⟨k,h⟩ := yes.1.2.1
  have death := projects a a d e (trouble a) (trouble a) (max k 5)
  rw [dead _ (Nat.le_max_right _ _)] at death
  have later := h _ (Nat.le_max_left k 5)
  dsimp only at later
  rw [death.1] at later
  exact Nat.not_lt_zero _ later

theorem placementIff (a b : Bool) :
    (∀ x y, Lasting x → Lasting y → Both a b d e x y) ↔ a ≠ b := by
  constructor
  · intro yes eq
    subst b
    exact togetherFails d e a (yes _ _ (ends a) (ends a))
  · exact fun h u v hu hv => works d e u v h hu hv

private def phaseFits (s : Stage) (p : Bool) :=
  match s with
  | .ready | .stay => p = false
  | .launch | .receive => p = true
  | _ => True

private theorem aligned (a : Bool) (i : Nat) :
    phaseFits (point (clock (!a)) free x i).atStage (clock (!a) i) := by
  induction i with
  | zero => trivial
  | succ i ih =>
    rw [Relay.point,clock]
    dsimp only
    generalize (point (clock (!a)) free x i).atStage = s at ih ⊢
    cases s <;> cases h : clock (!a) i <;> rw [h] at ih <;> cases x i <;>
      first | rfl | trivial | contradiction

/-- The permission used by the earlier construction is redundant:
on a two-deep left queue the raw pulse has just gone dark. -/
theorem alignedVisits (a : Bool) (i : Nat) :
    point (clock (!a)) free x i = point (clock (!a)) (slot a) x i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Relay.point,Relay.point,← ih]
    have p := aligned x a i
    generalize point (clock (!a)) free x i = t at p ⊢
    rcases t with ⟨m,s⟩
    cases s <;> first | rfl | skip
    have dark : clock (!a) i = false := p
    have start : slot a m x i = true := by
      have eq : clock true i = available false (clock false i) true := (scheduled false i).symm
      rw [← World.noClock,eq]
      rw [← scheduled] at dark
      cases a <;> cases h : clock false i <;> rw [h] at dark <;> first | contradiction | rfl
    rw [start]; rfl

def bill (a b : Bool) (d e : Piece) (x y : Stream) := total fun i =>
  let z := run a b d e x y i
  (draws (supplyA a z) z.a).toNat + (draws (supplyB b z) z.b).toNat

theorem useAt (h : a ≠ b) (i : Nat) :
    let z := run a b d e x y i
    draws (supplyA a z) z.a = take (trial d (clock (!a)) free) x i ∧
    draws (supplyB b z) z.b = take (trial e (clock (!b)) free) y i := by
  intro z
  have m := projects a b d e x y i
  rw [apart h] at m
  obtain ⟨u,v⟩ := openAt m.2.2 a b
  dsimp only at u v
  rw [scheduled] at u v
  unfold supplyA supplyB take
  unfold z
  rw [u,v,Relay.drawsAt,Relay.drawsAt]
  exact ⟨(Stage.agrees m.1 _ true true).2.1,(Stage.agrees m.2.1 _ true true).2.1⟩

theorem account (h : a ≠ b) (i : Nat) :
    bill a b d e x y i =
      (trial d (clock (!a)) free).paid x i + (trial e (clock (!b)) free).paid y i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    let z := run a b d e x y i
    let u := trial d (clock (!a)) free
    let v := trial e (clock (!b)) free
    change bill a b d e x y i + ((draws (supplyA a z) z.a).toNat + (draws (supplyB b z) z.b).toNat) =
      u.paid x i + (take u x i).toNat + (v.paid y i + (take v y i).toNat)
    unfold z u v
    rw [ih,(useAt d e x y h i).1,(useAt d e x y h i).2]; omega

theorem sameCap {n : Nat} (changes : Brief n (weather x y)) (i : Nat) :
    bill false true d e x y i ≤ n+2 := by
  rw [account d e x y (by decide : false ≠ true),Relay.bill,Relay.bill,
    alignedVisits x false,alignedVisits y true]
  have credit (s : Stage) : s.credit ≤ 1 := by cases s <;> decide
  have c := Nat.le_trans (jointHits (clock (!false)) (clock (!true)) x y i) (changes i)
  have u := credit (point (clock (!false)) (slot false) x i).atStage
  have v := credit (point (clock (!true)) (slot true) y i).atStage
  omega

/-- The bound is sharp even for this ungated pair of sites. -/
theorem sharp (n b : Nat) :
    (∀ w, Brief n w → ∀ i, bill false true d e w w i ≤ b) ↔ n+2 ≤ b := by
  constructor
  · intro cap
    let r := trial d (clock true) free
    let s := trial e (clock false) free
    let t := together r s
    let R := fun u v => u = v ∧ Brief n u
    apply sharedLower (t:=t) (R:=R) (fun _ h => ⟨rfl,h⟩)
    rintro w _ ⟨rfl,hw⟩
    refine ⟨Relay.easy d _ (pulses true) w (stabilizes hw),
      Relay.easy e _ (pulses false) w (stabilizes hw),?_,?_⟩
    · intro j
      have f : t.Finite Lasting Lasting := separate
        (Relay.finite _ _ _ _ (fun _ _ _ _ _ => rfl)) (Relay.finite _ _ _ _ (fun _ _ _ _ _ => rfl))
      obtain ⟨k,hk⟩ := f w (stabilizes hw) w (stabilizes hw) j
      refine ⟨k,?_⟩
      rintro v _ ⟨rfl,hv⟩
      exact hk v (stabilizes hv) v (stabilizes hv)
    · intro j
      have h := cap w hw j
      rw [account d e w w (by decide : false ≠ true)] at h
      exact h
  · intro le w hw i
    have eq : weather w w = w := funext (fun j => Bool.and_self _)
    exact Nat.le_trans (sameCap d e w w (n:=n) (by rw [eq]; exact hw) i) le

#print axioms sharp
#print axioms projects
#print axioms apart
#print axioms tracks
#print axioms togetherFails
#print axioms placementIff
#print axioms alignedVisits
#print axioms account
#print axioms sameCap
end ReturnFuel.Common.Sites
