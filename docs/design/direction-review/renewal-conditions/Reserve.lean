import Flickers

/-!
# If supply can stop, how much can be stored in advance?

Pay for one or two carriers while exchanging only on the left. Simulate
the rule for a replenishable outlet starting after that. A reserved
carrier is already in the real queue at the time the simulated controller
would have to request it. Compare the two queues on every tick.
-/
namespace ReturnFuel
open Trials
open ReturnPass (Piece)

def offers (p : Stream) := total fun n => (p n).toNat

theorem available {t : Trials} {p : Stream} (a : t.Uses p) (w : Stream) (i : Nat) :
    t.paid w i ≤ offers p i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    change t.paid w i + (draws (t.input w i) (t.go w i)).toNat ≤ offers p i + (p i).toNat
    apply Nat.add_le_add ih
    cases hit : draws (t.input w i) (t.go w i)
    · exact Nat.zero_le _
    · rw [drawNeedsPulse a hit]; exact Nat.le_refl _

namespace Reserve
variable (d : Piece) (D : Stream → Prop) (b k : Nat) (s : Stream)

noncomputable def schedule (w : Stream) (i : Nat) : Bool :=
  let x := Relay.delivery d (late k) (Relay.permit D b) w i
  Relay.route (Relay.permit D b x.1 w i) x.2

noncomputable def stored : Trials := feedback d s (fun w i _ => schedule d D b k w i)

noncomputable def reference : Trials := Relay.trial d (late k) (Relay.permit D b)

theorem finite : (stored d D b k s).Finite D := by
  intro w _ n
  refine ⟨n,fun v _ h i hi => ?_⟩
  induction i with
  | zero => rfl
  | succ i ih =>
    have a : Agree i w v := fun j hj => h j (by omega)
    have f : schedule d D b k w i = schedule d D b k v i := by
      unfold schedule
      rw [Relay.samePast _ _ _ (Relay.past D b) a]
      simp only [Relay.past D b _ w v i a]
    unfold stored at *
    rw [feedbackStep,feedbackStep,ih (by omega),h i hi,f]

theorem delay (w : Stream) {i : Nat} (ik : i ≤ k) :
    (reference d D b k).state w i = (waiting 1).2 ∧
    (reference d D b k).paid w i = 0 := by
  have h : Relay.point (late k) (Relay.permit D b) w i = ⟨0,.rest⟩ := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Relay.point,ih (by omega),show late k i = false from decide_eq_false (by omega)]
      rfl
  unfold reference
  rw [(Relay.represents d _ _ w i).2,Relay.bill,h]
  exact ⟨rfl,rfl⟩

/-- Both arms have the same direction and resident lifetimes. The
physical queue is ahead by exactly the unused part of the reserve. -/
structure Along (x y : Frame) (bank used : Nat) : Prop where
  covered : used ≤ bank
  count : x.q + used = y.q + bank
  dir : x.right = y.right
  left : x.l = y.l
  right : x.r = y.r

theorem Along.more {x y : Frame} {a b : Nat} (h : Along x y a b) : y.q ≤ x.q := by
  have := h.count
  have := h.covered
  omega

private theorem together {x y : Frame} {a b : Nat} (h : Along x y a b) (hy : 0 < y.q)
    (p u width turn : Bool)
    (funded : b + (y.spend u).toNat ≤ a + (x.spend p).toNat) :
    Along (x.next p width turn) (y.next u width turn)
      (a + (x.spend p).toNat) (b + (y.spend u).toNat) := by
  have hx := Nat.lt_of_lt_of_le hy h.more
  have eq : x.returns = y.returns := by
    simp only [Frame.returns,h.dir,h.left,h.right,bne_iff_ne.mpr (Nat.ne_of_gt hx),
      bne_iff_ne.mpr (Nat.ne_of_gt hy)]
  have c := h.count
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hx)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hy)
  unfold Frame.next
  rw [hm,hn,eq,h.dir,h.left,h.right]
  exact ⟨funded,by dsimp only; omega,rfl,rfl,rfl⟩

theorem ready {x y : Frame} {a used : Nat} (h : Along x y a used)
    (mat : x.active + x.d = 4) (old : y = (waiting 1).2)
    (zero : used = 0) (small : a < 2) : x.spend true = true := by
  have q := h.more
  have c := h.count
  have l : x.l = 2 := h.left.trans (by rw [old]; rfl)
  have r : x.r = 0 := h.right.trans (by rw [old]; rfl)
  have dir : x.right = false := h.dir.trans (by rw [old]; rfl)
  have len : y.q = 1 := by rw [old]; rfl
  simp [Frame.active,l,r] at mat
  have hx : x.q ≠ 0 := by omega
  have hd : x.d ≠ 0 := by omega
  simp [Frame.spend,Frame.returns,dir,l,hx,hd]

structure Pack (s : Stream) (k n : Nat) : Prop where
  small : n ≤ 2
  full : offers s k = n
  bounded : ∀ i, offers s i ≤ n

theorem simulate (bundle : Pack s k (b+1)) {w : Stream}
    (spent : ∀ i, (reference d D b k).paid w i ≤ b+1) (i : Nat) :
    Along ((stored d D b k s).state w i) ((reference d D b k).state w i)
      (offers s i) ((reference d D b k).paid w i) := by
  let a := stored d D b k s
  let r := reference d D b k
  have coverage (n : Nat) : r.paid w n ≤ offers s n := by
    by_cases h : n ≤ k
    · rw [show r.paid w n = 0 from (delay d D b k w h).2]
      exact Nat.zero_le _
    · have g : offers s k ≤ offers s n := grows _ (by omega : k ≤ n)
      rw [bundle.full] at g
      exact Nat.le_trans (spent _) g
  change Along (a.state w i) (r.state w i) (offers s i) (r.paid w i)
  induction i with
  | zero => exact ⟨Nat.le_refl _,rfl,rfl,rfl,rfl⟩
  | succ i ih =>
    have pa : (a.state w i).spend (s i) = s i := by
      cases e : s i
      · rfl
      · have g : offers s i + (s i).toNat ≤ b+1 := bundle.bounded (i+1)
        rw [e] at g
        change offers s i + 1 ≤ b+1 at g
        have small := bundle.small
        have h : i < k := by
          apply Nat.lt_of_not_ge
          intro ki
          have o : offers s k ≤ offers s i := grows _ ki
          rw [bundle.full] at o
          omega
        obtain ⟨old,z⟩ := delay d D b k w (Nat.le_of_lt h)
        exact ready ih (a.material w i) old z (by omega)
    have pr : r.paid w (i+1) = r.paid w i + ((r.state w i).spend (r.input w i)).toNat := by
      unfold Trials.state; rw [spends]; rfl
    have ha : a.state w (i+1) =
        (a.state w i).next (s i) (w i) (schedule d D b k w i) := project ..
    have hr : r.state w (i+1) =
        (r.state w i).next (r.input w i) (w i) (schedule d D b k w i) := project ..
    have cover := coverage (i+1)
    rw [pr] at cover
    have same := together ih (Relay.safe d _ _ w i).1 (s i) (r.input w i)
      (w i) (schedule d D b k w i) (by rw [pa]; exact cover)
    rw [pa] at same
    rw [ha,hr,pr]
    exact same

theorem works (bundle : Pack s k (b+1)) (empty : ∀ w, ¬ Exposed D (b+1) w) :
    (stored d D b k s).Wins D ∧ (stored d D b k s).Limit D (b+1) := by
  have power : Recurrent (late k) :=
    fun i => ⟨max i k,Nat.le_max_left _ _,decide_eq_true (Nat.le_max_right _ _)⟩
  obtain ⟨win,limit⟩ := Relay.feasible d power empty
  let a := stored d D b k s
  let r := reference d D b k
  constructor
  · intro w hw
    have ok : Succeeds (r.state w) := win w hw
    have h := simulate d D b k s bundle (limit w hw)
    have alive (i : Nat) : viable (a.state w i) :=
      ⟨Nat.lt_of_lt_of_le (ok.1 i).1 (h i).more,by rw [(h i).left]; exact (ok.1 i).2⟩
    obtain ⟨j,hj⟩ := ok.2.1
    refine ⟨alive,⟨j,fun i ji => ?_⟩,?_⟩
    · rw [(h i).right]
      exact hj i ji
    · intro n
      obtain ⟨i,ni,hit⟩ := ok.2.2 n
      refine ⟨i,ni,?_⟩
      change (a.state w i).evidence = true
      change (r.state w i).evidence = true at hit
      have f : (a.state w i).right = (r.state w i).right := (h i).dir
      have g : (a.state w i).r = (r.state w i).r := (h i).right
      have l : (a.state w i).l = (r.state w i).l := (h i).left
      simp only [Frame.evidence,Frame.returns,f,g,l,
        bne_iff_ne.mpr (Nat.ne_of_gt (alive i).1),bne_iff_ne.mpr (Nat.ne_of_gt (ok.1 i).1)] at hit ⊢
      exact hit
  · exact fun w _ i => Nat.le_trans (available (t:=a) (p:=s) (fun _ _ h => h) w i)
      (bundle.bounded _)

def first (p : Stream) (n : Nat) : Stream :=
  fun i => p i && decide (offers p i < n)

theorem firstCount (p : Stream) (n i : Nat) :
    offers (first p n) i = min (offers p i) n := by
  induction i with
  | zero => exact (Nat.zero_min _).symm
  | succ i ih =>
    change offers (first p n) i + (first p n i).toNat = min (offers p i + (p i).toNat) n
    rw [ih]
    unfold first
    by_cases h : offers p i < n
    · rw [decide_eq_true h]
      cases p i <;> simp <;> omega
    · rw [decide_eq_false h]
      simp
      omega

theorem funded {p : Stream} (count : ∃ j, b+1 ≤ offers p j)
    (small : b+1 ≤ 2) (empty : ∀ w, ¬ Exposed D (b+1) w) :
    ∃ t : Trials, t.tag = d ∧ t.Uses p ∧ t.Finite D ∧ t.Wins D ∧ t.Limit D (b+1) := by
  obtain ⟨j,hj⟩ := count
  have pack : Pack (first p (b+1)) j (b+1) :=
    ⟨small,(firstCount ..).trans (Nat.min_eq_right hj),
      fun i => by rw [firstCount]; exact Nat.min_le_right _ _⟩
  exact ⟨stored d D b j (first p (b+1)),rfl,
    fun _ _ h => (Bool.and_eq_true _ _ |>.mp h).1,finite _ _ _ _ _,works d D b j _ pack empty⟩

end Reserve

/-- Actual supply opportunities and the capacity of the four pieces. -/
structure Supply (D : Stream → Prop) (p : Stream) : Prop where
  one : ∀ w, D w → ∃ j, 1 ≤ offers p j
  two : ∀ w, Exposed D 1 w → ∃ j, 2 ≤ offers p j
  more : ∀ w, Exposed D 2 w → Recurrent p

theorem supplyNeeded {D : Stream → Prop} {p : Stream} {t : Trials}
    (access : t.Uses p) (fin : t.Finite D) (win : t.Wins D) : Supply D p := by
  have need {n : Nat} {w : Stream} (h : Exposed D n w) : ∃ i, n+1 ≤ offers p i := by
    obtain ⟨v,i,_,_,cost⟩ := exceeds fin win h
    exact ⟨i,Nat.le_trans cost (available access v i)⟩
  exact ⟨fun _ h => need (n:=0) h, fun _ h => need h, fun _ h => reserve access fin win h⟩

theorem relax {D : Stream → Prop} {p : Stream} {d : Piece} {b a : Nat} (le : a ≤ b)
    (h : ∃ t : Trials, t.tag = d ∧ t.Uses p ∧ t.Finite D ∧ t.Wins D ∧ t.Limit D a) :
    ∃ t : Trials, t.tag = d ∧ t.Uses p ∧ t.Finite D ∧ t.Wins D ∧ t.Limit D b := by
  obtain ⟨t,tag,access,f,win,cost⟩ := h
  exact ⟨t,tag,access,f,win,fun w hw i => Nat.le_trans (cost w hw i) le⟩

/-- This form covers every class (including the empty one), offered
schedule and natural-number budget. The class and schedule are fixed
before quantifying over controllers. -/
theorem resourceIff (d : Piece) (D : Stream → Prop) (p : Stream) (b : Nat) :
    (∃ t : Trials, t.tag = d ∧ t.Uses p ∧ t.Finite D ∧ t.Wins D ∧ t.Limit D b) ↔
    Supply D p ∧ ∀ w, ¬ Exposed D b w := by
  classical
  constructor
  · rintro ⟨t,_,a,f,g,c⟩
    exact ⟨supplyNeeded a f g,necessaryLimit f g c⟩
  rintro ⟨s,empty⟩
  by_cases inhabited : ∃ w, D w
  · obtain ⟨w,hw⟩ := inhabited
    cases b with
    | zero => exact False.elim (empty w hw)
    | succ b =>
      by_cases one : ∃ v, Exposed D 1 v
      · obtain ⟨v,hv⟩ := one
        by_cases two : ∃ u, Exposed D 2 u
        · obtain ⟨u,hu⟩ := two
          exact (Relay.budgetIff d D b (s.more u hu)).mpr empty
        · have le : 2 ≤ b+1 := by
            cases b with
            | zero => exact False.elim (empty v hv)
            | succ b => omega
          exact relax le (Reserve.funded d D 1 (s.two v hv) (Nat.le_refl _)
            (fun u h => two ⟨u,h⟩))
      · exact relax (Nat.succ_pos b) (Reserve.funded d D 0 (s.one w hw) (by decide)
          (fun u h => one ⟨u,h⟩))
  · exact ⟨localRun remember false d p,rfl,fun _ _ h => h,localFinite _ _ _ _ _,
      fun v h => False.elim (inhabited ⟨v,h⟩),fun v h => False.elim (inhabited ⟨v,h⟩)⟩

#print axioms Reserve.simulate
#print axioms Reserve.works
#print axioms Reserve.funded
#print axioms supplyNeeded
#print axioms resourceIff
end ReturnFuel
