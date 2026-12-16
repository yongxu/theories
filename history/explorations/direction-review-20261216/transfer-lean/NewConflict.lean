import HiddenMove
import OrderLoss

/-!
# When can single checks miss a loss?

Under the intrinsic representation laws, this global question about
arbitrary finite groups is equivalent to a local question about three
one-step alternatives. The local event is precisely the birth of an
exclusion in Turns.lean.
-/

namespace NewConflict

open Intrinsic Intrinsic.System Possibility

universe u v
variable {S : Type u} {D : System S} {x y z : S}

/-- Two alternatives can be exchanged with a third. Only after that
third step are their transported results mutually exclusive. -/
def Birth (D : System S) :=
  ∃ w a b c u v, D.step w a ∧ D.step w b ∧ D.step w c ∧ a ≠ c ∧ b ≠ c ∧
    D.Above a c u ∧ D.Above b c v ∧ ¬ D.Neighbor a b ∧ D.Neighbor u v

def Together (D : System S) (x y z : S) :=
  ∃ t, D.Reach x t ∧ D.Reach y t ∧ D.Reach z t

def Triples (D : System S) :=
  ∀ ⦃x y z⦄, D.Bounded x y → D.Bounded x z → D.Bounded y z → Together D x y z

private theorem nearby (h : D.Laws) {w : S}
    (a : D.step w x) (b : D.step w y) (c : D.step w z)
    (ab : D.Bounded x y) (ac : D.Bounded x z) (bc : D.Bounded y z)
    (no : ¬ Together D x y z) : Birth D := by
  have ne : x ≠ z := by
    rintro rfl
    obtain ⟨t,xt,yt⟩ := ab
    exact no ⟨t,xt,yt,xt⟩
  have nf : y ≠ z := by
    rintro rfl
    obtain ⟨t,xt,yt⟩ := ab
    exact no ⟨t,xt,yt,yt⟩
  obtain ⟨u,au,cu⟩ := (h.square_iff a c ne).mp ac
  obtain ⟨v,bv,cv⟩ := (h.square_iff b c nf).mp bc
  exact ⟨w,x,y,z,u,v,a,b,c,ne,nf,⟨au,cu⟩,⟨bv,cv⟩,
    (h.birth a b c ne nf ⟨au,cu⟩ ⟨bv,cv⟩).mpr ⟨ab,no⟩⟩

/-- Lower any one of three states by one step, and the obstruction
vanishes. Join the three predecessors. All three missing last steps
can now be transported to that *same* state. -/
private theorem minimal (h : D.Laws) {a b c : S}
    (ax : D.step a x) (by' : D.step b y) (cz : D.step c z)
    (one : Together D a y z) (two : Together D x b z) (three : Together D x y c)
    (no : ¬ Together D x y z) : Birth D := by
  obtain ⟨p,ap,yp,zp⟩ := one
  obtain ⟨q,xq,bq,zq⟩ := two
  obtain ⟨r,xr,yr,cr⟩ := three
  obtain ⟨i,ab⟩ := h.joins (x := a) (y := b) ⟨p,ap,(Reach.ofStep by').trans yp⟩
  have ip := ab.2.2 p ap ((Reach.ofStep by').trans yp)
  have iq := ab.2.2 q ((Reach.ofStep ax).trans xq) bq
  have ir := ab.2.2 r ((Reach.ofStep ax).trans xr) ((Reach.ofStep by').trans yr)
  obtain ⟨w,ic⟩ := h.joins (x := i) (y := c) ⟨p,ip,(Reach.ofStep cz).trans zp⟩
  have wp := ic.2.2 p ip ((Reach.ofStep cz).trans zp)
  have wq := ic.2.2 q iq ((Reach.ofStep cz).trans zq)
  have wr := ic.2.2 r ir cr
  obtain ⟨u,xw⟩ := h.joins (x := x) (y := w) ⟨q,xq,wq⟩
  obtain ⟨v,yw⟩ := h.joins (x := y) (y := w) ⟨r,yr,wr⟩
  obtain ⟨t,zw⟩ := h.joins (x := z) (y := w) ⟨p,zp,wp⟩
  have wu := h.transport_step ax (ab.1.trans ic.1)
    (fun k => no ⟨p,k.trans wp,yp,zp⟩) xw
  have wv := h.transport_step by' (ab.2.1.trans ic.1)
    (fun k => no ⟨q,xq,k.trans wq,zq⟩) yw
  have wt := h.transport_step cz ic.2.1
    (fun k => no ⟨r,xr,yr,k.trans wr⟩) zw
  refine nearby h wu wv wt ⟨r,xw.2.2 _ xr wr,yw.2.2 _ yr wr⟩
    ⟨q,xw.2.2 _ xq wq,zw.2.2 _ zq wq⟩ ⟨p,yw.2.2 _ yp wp,zw.2.2 _ zp wp⟩ ?_
  rintro ⟨s,us,vs,ts⟩
  exact no ⟨s,xw.1.trans us,yw.1.trans vs,zw.1.trans ts⟩

private theorem back (r : D.Reach x y) (ok : D.Bounded y z) : D.Bounded x z :=
  let ⟨t,yt,zt⟩ := ok
  ⟨t,r.trans yt,zt⟩

private theorem backRight (r : D.Reach x y) (ok : D.Bounded z y) : D.Bounded z x :=
  let ⟨t,zt,yt⟩ := ok
  ⟨t,zt,r.trans yt⟩

private theorem extend (h : D.Laws) (safe : ¬ Birth D)
    (rx : D.Reach D.root x) (ry : D.Reach D.root y) (rz : D.Reach D.root z)
    (xy : D.Bounded x y) (xz : D.Bounded x z) (yz : D.Bounded y z) :
    Together D x y z := by
  induction rx generalizing y z with
  | refl =>
    obtain ⟨t,yt,zt⟩ := yz
    exact ⟨t,ry.trans yt,yt,zt⟩
  | tail _ ax ia =>
    induction ry generalizing z with
    | refl =>
      obtain ⟨t,xt,zt⟩ := xz
      exact ⟨t,xt,rz.trans zt,zt⟩
    | tail rb by' ib =>
      induction rz with
      | refl =>
        obtain ⟨t,xt,yt⟩ := xy
        exact ⟨t,xt,yt,h.rooted t⟩
      | tail rc cz ic =>
        have one := ia (rb.tail by') (rc.tail cz) (back (.ofStep ax) xy) (back (.ofStep ax) xz) yz
        have two := ib (rc.tail cz) (backRight (.ofStep by') xy) xz (back (.ofStep by') yz)
        have three := ic (backRight (.ofStep cz) xz) (backRight (.ofStep cz) yz)
        exact Classical.byContradiction fun miss => safe (minimal h ax by' cz one two three miss)

theorem triplesIff (h : D.Laws) : Triples D ↔ ¬ Birth D := by
  constructor
  · rintro all ⟨_,_,_,_,u,v,a,b,c,ne,nf,ac,bc,old,new⟩
    obtain ⟨ab,no⟩ := (h.birth a b c ne nf ac bc).mp ⟨old,new⟩
    exact no (all ab ⟨u,.ofStep ac.1,.ofStep ac.2⟩ ⟨v,.ofStep bc.1,.ofStep bc.2⟩)
  · exact fun safe _ _ _ => extend h safe (h.rooted _) (h.rooted _) (h.rooted _)

variable {E : Type v} {src : E → S}

private theorem gather (h : D.Laws) (all : Triples D) (xs : List E)
    (pairs : ∀ e ∈ xs, ∀ f ∈ xs, D.Bounded (src e) (src f)) :
    ∃ w, (∀ e ∈ xs, D.Reach (src e) w) ∧
      ∀ t, (∀ e ∈ xs, D.Bounded (src e) t) → D.Bounded w t := by
  induction xs with
  | nil => exact ⟨D.root,(fun _ m => nomatch m),fun t _ => ⟨t,h.rooted t,.refl _⟩⟩
  | cons e xs ih =>
    obtain ⟨w,met,more⟩ := ih (fun f p g q => pairs f (.tail _ p) g (.tail _ q))
    obtain ⟨u,j⟩ := h.joins (more (src e) (fun f m => pairs f (.tail _ m) e (.head _)))
    refine ⟨u,?_,?_⟩
    · intro f m
      cases m with
      | head => exact j.2.1
      | tail _ p => exact (met f p).trans j.1
    · intro t ok
      obtain ⟨r,wr,er,tr⟩ := all ⟨u,j.1,j.2.1⟩
        (more t (fun f m => ok f (.tail _ m))) (ok e (.head _))
      exact ⟨r,j.2.2 _ wr er,tr⟩

/-- No completeness condition on the chosen origins is needed in this direction. -/
theorem fromTriples (h : D.Laws) (all : Triples D) (src : E → S) : Helly D src 2 := by
  intro xs small
  have pairs : ∀ e ∈ xs, ∀ f ∈ xs, D.Bounded (src e) (src f) := by
    intro e p f q
    have sub : [e,f] ⊆ xs := by
      intro g m
      rcases List.mem_cons.mp m with he | tail
      · exact he ▸ p
      · exact (List.mem_singleton.mp tail) ▸ q
    obtain ⟨t,_,ok⟩ := small _ sub (Nat.le_refl _)
    exact ⟨t,ok e (.head _),ok f (.tail _ (.head _))⟩
  obtain ⟨w,yes,_⟩ := gather h all xs pairs
  exact ⟨w,h.rooted _,yes⟩

private theorem pack (h : D.Laws) (joint : Helly D src 2) (xs : List E)
    (pairs : ∀ e ∈ xs, ∀ f ∈ xs, D.Bounded (src e) (src f)) :
    Can D src D.root xs := by
  apply joint
  intro us sub len
  match us with
  | [] => exact ⟨_,.refl _,fun _ m => nomatch m⟩
  | [e] =>
    refine ⟨src e,h.rooted _,?_⟩
    intro f m
    have eq := List.mem_singleton.mp m
    subst f
    exact .refl _
  | [e,f] =>
    obtain ⟨w,ew,fw⟩ := pairs e (sub (.head _)) f (sub (.tail _ (.head _)))
    refine ⟨w,h.rooted _,?_⟩
    intro g m
    rcases List.mem_cons.mp m with he | tail
    · exact he ▸ ew
    · exact (List.mem_singleton.mp tail) ▸ fw
  | _::_::_::_ => exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ
      (Nat.le_of_succ_le_succ len))).elim

private theorem reverseBound (ok : D.Bounded x y) : D.Bounded y x :=
  let ⟨t,xt,yt⟩ := ok
  ⟨t,yt,xt⟩

theorem toTriples (h : D.Laws) (basis : Basis D src) (joint : Helly D src 2) :
    Triples D := by
  intro x y z xy xz yz
  obtain ⟨xs,dx⟩ := basis.describe x (h.rooted x)
  obtain ⟨ys,dy⟩ := basis.describe y (h.rooted y)
  obtain ⟨zs,dz⟩ := basis.describe z (h.rooted z)
  let group := xs ++ (ys ++ zs)
  have lift : ∀ e ∈ group, ∀ t, D.Bounded x t → D.Bounded y t →
      D.Bounded z t → D.Bounded (src e) t := by
    intro e m t xt yt zt
    rcases List.mem_append.mp m with mx | rest
    · exact back ((dx x).mp (.refl _) e mx) xt
    rcases List.mem_append.mp rest with my | mz
    · exact back ((dy y).mp (.refl _) e my) yt
    · exact back ((dz z).mp (.refl _) e mz) zt
  have pairs : ∀ e ∈ group, ∀ f ∈ group, D.Bounded (src e) (src f) := by
    intro e p f q
    exact lift e p _ (reverseBound (lift f q x ⟨x,.refl _,.refl _⟩
      (reverseBound xy) (reverseBound xz)))
      (reverseBound (lift f q y xy ⟨y,.refl _,.refl _⟩ (reverseBound yz)))
      (reverseBound (lift f q z xz yz ⟨z,.refl _,.refl _⟩))
  obtain ⟨w,_,met⟩ := pack h joint group pairs
  exact ⟨w,(dx w).mpr fun e m => met e (List.mem_append.mpr (.inl m)),
    (dy w).mpr fun e m => met e (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl m)))),
    (dz w).mpr fun e m => met e (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr m))))⟩

theorem pairIff (h : D.Laws) (basis : Basis D src) :
    Helly D src 2 ↔ ¬ Birth D :=
  (Iff.intro (toTriples h basis) (fun all => fromTriples h all src)).trans (triplesIff h)

theorem singleIff (h : D.Laws) (basis : Basis D src) :
    Detects D src 1 ↔ ¬ Birth D :=
  (detectsIff basis).trans (pairIff h basis)

/-- Compare Meeting. The third event is immediately available before
and after *either* step. Only after both does it become impossible. -/
def Closes (D : System S) (x a b t : S) (e : D.Event) :=
  D.step x a ∧ D.step x b ∧ a ≠ b ∧ D.step a t ∧ D.step b t ∧
    D.Next D.Present x e ∧ D.Next D.Present a e ∧ D.Next D.Present b e ∧
    ¬ May D t (fun z => D.Present z e)

theorem closesIff (h : D.Laws) :
    Birth D ↔ ∃ x a b t e, Closes D x a b t e := by
  constructor
  · rintro ⟨x,a,b,c,u,v,xa,xb,xc,ac,bc,au,bv,old,new⟩
    obtain ⟨ab,no⟩ := (h.birth xa xb xc ac bc au bv).mp ⟨old,new⟩
    have ne : a ≠ b := by
      rintro rfl
      exact no ⟨u,.ofStep au.1,.ofStep au.1,.ofStep au.2⟩
    obtain ⟨t,at',bt⟩ := (h.square_iff xa xb ne).mp ab
    obtain ⟨e,ce⟩ := OrderLoss.label h xc
    have induced := h.join_of_new xc ce.2.2 ce.2.1
    refine ⟨x,a,b,t,e,xa,xb,ne,at',bt,⟨c,ce⟩,
      ⟨u,(OrderLoss.opposite h xc xa ac.symm au.2 au.1 e).mp ce⟩,
      ⟨v,(OrderLoss.opposite h xc xb bc.symm bv.2 bv.1 e).mp ce⟩,?_⟩
    rintro ⟨s,ts,es⟩
    have hit := (Reach.ofStep at').trans ts
    exact no ⟨s,hit,(Reach.ofStep bt).trans ts,induced.2.2 s ((Reach.ofStep xa).trans hit) es⟩
  · rintro ⟨x,a,b,t,e,xa,xb,ne,at',bt,⟨c,xc,nx,ce⟩,⟨u,au,_,ue⟩,⟨v,bv,_,ve⟩,lost⟩
    have j := h.join_of_new xc ce nx
    refine nearby h xa xb xc ⟨t,.ofStep at',.ofStep bt⟩
      ⟨u,.ofStep au,j.2.2 u ((Reach.ofStep xa).tail au) ue⟩
      ⟨v,.ofStep bv,j.2.2 v ((Reach.ofStep xb).tail bv) ve⟩ ?_
    rintro ⟨s,as',bs,cs⟩
    exact lost ⟨s,(h.square_join xa xb ne at' bt).2.2 s as' bs,Reach.trans ce cs⟩

theorem ambiguous {a b t : S} {e : D.Event} (h : D.Laws) (close : Closes D x a b t e) :
    let F := fun s => May D s (fun z => D.Present z e)
    ∃ i j, i ≠ j ∧ OrderLoss.At D F x t i ∧ OrderLoss.At D F x t j := by
  have possible : ∀ s, D.Next D.Present s e → May D s (fun z => D.Present z e) :=
    fun _ ⟨u,su,_,ue⟩ => ⟨u,.ofStep su,ue⟩
  obtain ⟨xa,xb,ne,at',bt,start,left,right,no⟩ := close
  exact OrderLoss.two h ⟨x,a,b,t,.refl _,xa,xb,ne,at',bt,.refl _,possible _ start,no,
    iff_of_true (possible _ left) (possible _ right)⟩

open Dao.Core.Handoff Dao.Core.Persistence FuturePolicy Responsible Horizon

/-- Characterize the universal policy test using only the local
unlabeled step relation, without quantifying over hypothetical events. -/
theorem policyIff (h : D.Laws) :
    ¬ Birth D ↔
      ∀ (R A O : Type u) (L : Channel S R A O) (due : Range S → R → Prop)
        (want : R → S → List D.Event → Prop) (start : Range S),
        Physical D L → Menu L due →
        ((∃ rule, Serves L due (protect D (fun e => e.val) want) start rule) ↔
        ∀ n, through L due (inspect D (fun e => e.val) want 1) n start) :=
  (pairIff h (FutureEvents.basis h)).symm.trans (HiddenMove.boundary h 1)

#print axioms triplesIff
#print axioms fromTriples
#print axioms toTriples
#print axioms pairIff
#print axioms singleIff
#print axioms closesIff
#print axioms ambiguous
#print axioms policyIff

end NewConflict
