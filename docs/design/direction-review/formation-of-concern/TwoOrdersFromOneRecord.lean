import WhatAChoiceReveals

/-! Even agreement on the existence of a fixed comparison need not give
one comparison that fits independently of the duplicate law. Both strict
exclusions and both menus are supplied for this new test. -/
set_option autoImplicit false
namespace Concern.Arrangements.Orders
open Composite Finset
variable {G : Type*} [Group G] [DecidableEq G]

def log := Comparisons.log (fun _ : Bool => false) (fun _ => True)

def explains {Z : Type*} (view : Bool × Bool → Z) (r : Z → Z → Prop) :=
  OrderLaw r ∧ ∀ o, log o → Agrees view r o o.offered

def above {Z : Type*} (r : Z → Z → Prop) (a b : Z) := r a b ∧ ¬ r b a

theorem twoTrials {Z : Type*} (view : Bool × Bool → Z) (r : Z → Z → Prop) :
    explains view r ↔ OrderLaw r ∧
      above r (view (false,false)) (view (false,true)) ∧
      above r (view (true,false)) (view (true,true)) := by
  constructor
  · rintro ⟨ord,h⟩
    have each (i : Bool) : above r (view (i,false)) (view (i,true)) := by
      have this := h (Comparisons.trial (fun _ : Bool => false) (fun _ => True) i) ⟨i,rfl⟩
      refine ⟨this.1 (i,false) rfl (i,true) rfl, fun bad =>
        this.2 (i,true) ⟨trivial,rfl⟩ ?_⟩
      exact fun y hy => ord.chain bad (this.1 (i,false) rfl y hy)
    exact ⟨ord,each false,each true⟩
  · rintro ⟨ord,h,k⟩
    refine ⟨ord, ?_⟩
    rintro o ⟨i,rfl⟩
    have each : above r (view (i,false)) (view (i,true)) := by cases i <;> assumption
    constructor
    · rintro _ rfl ⟨j,a⟩ (eq : j = i)
      subst j
      cases a
      · exact ord.refl _
      · exact each.1
    · rintro _ ⟨_,rfl⟩ win
      exact each.2 (win (i,false) rfl)

/-- Each trial chooses the shorter script and explicitly rejects the
other one. The first trial compares xy against xy,xy,yx. The second
compares yx against xy,xy. No requirement to offer these options in
the original protocol is inferred. -/
def option (x y : G) : Bool × Bool → Script G
  | (false,false) => [(x,y)]
  | (false,true) => [(x,y),(x,y),(y,x)]
  | (true,false) => [(y,x)]
  | (true,true) => [(x,y),(x,y)]

def view (s : State G) (x y : G) (law : Rule G) (p : Bool × Bool) :=
  follow (applyRule law) s (option x y p)

structure Start (s : State G) (x y : G) : Prop where
  on : enabled s x y
  xy : x*y ∉ s
  yx : y*x ∉ s

variable {s : State G} {x y : G}

theorem realized (h : Start s x y) (f k : Rule G) (i : Bool) :
    film f s (option x y (i,false)) = film k s (option x y (i,false)) := by
  have h' : enabled s y x := ⟨h.on.2.1,h.on.1,h.on.2.2.symm⟩
  cases i
  · simp only [option, film, (production f).fresh s (x,y) h.on h.xy,
      (production k).fresh s (x,y) h.on h.xy]
  · simp only [option, film, (production f).fresh s (y,x) h' h.yx,
      (production k).fresh s (y,x) h' h.yx]

/-- Under erasure the first single product strictly outranks the
second. Retention forces the reverse. Each law separately permits
both trials to be explained by a time-independent ranking. -/
theorem order_iff (h : Start s x y) (f : Rule G) (r : State G → State G → Prop) :
    let u := insert (x*y) s
    let v := insert (y*x) s
    explains (view s x y f) r ↔ OrderLaw r ∧
      if f u (x,y) then above r u (insert (y*x) u) ∧ above r v u
      else above r u v ∧ above r v s := by
  let u := insert (x*y) s
  have on : enabled u x y :=
    ⟨mem_insert_of_mem h.on.1,mem_insert_of_mem h.on.2.1,h.on.2.2⟩
  have rev : enabled s y x := ⟨h.on.2.1,h.on.1,h.on.2.2.symm⟩
  have rev' : enabled u y x := ⟨on.2.1,on.1,on.2.2.symm⟩
  have gone : y*x ∉ u := by simp [u,h.on.2.2.symm,h.yx]
  have once : applyRule f s (x,y) = u := (production f).fresh _ _ h.on h.xy
  have twice : applyRule f u (x,y) = if f u (x,y) then u else s := by
    have undo : step u x y = s := by
      rw [step,if_pos on]
      simp [u,Composite.flip,h.xy]
    have hit : x*y ∈ u := mem_insert_self ..
    simp [applyRule,on,hit,undo]
  have other : applyRule f s (y,x) = insert (y*x) s :=
    (production f).fresh _ _ rev h.yx
  have last : applyRule f u (y,x) = insert (y*x) u :=
    (production f).fresh _ _ rev' gone
  dsimp only
  rw [twoTrials]
  change _ ↔ OrderLaw r ∧ if f u (x,y) then _ else _
  cases e : f u (x,y) <;>
    simp only [view,option,follow,once,twice,e,other,last,Bool.false_eq_true,
      if_true,if_false] <;> rfl

private theorem three {Z : Type*} [DecidableEq Z] {a b c : Z}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ r, OrderLaw r ∧ above r a b ∧ above r b c := by
  let score := fun t : Z => if t = a then 2 else if t = b then 1 else 0
  refine ⟨fun t v => score v ≤ score t, ⟨fun _ => le_rfl,fun h k => le_trans k h⟩, ?_⟩
  simp [above,score, Ne.symm ab, Ne.symm ac, Ne.symm bc]

theorem perLaw (h : Start s x y) (f : Rule G) : Fits (view s x y f) log := by
  let u := insert (x*y) s
  let v := insert (y*x) s
  let both := insert (y*x) u
  have xy : x*y ∉ v := by simp [v,h.on.2.2,h.xy]
  have yx : y*x ∉ u := by simp [u,h.on.2.2.symm,h.yx]
  have xU : x*y ∈ u := mem_insert_self ..
  have yV : y*x ∈ v := mem_insert_self ..
  have ne : u ≠ v := fun eq => xy (eq ▸ xU)
  change ∃ r, explains (view s x y f) r
  simp only [order_iff h]
  by_cases bit : f u (x,y) = true
  · have q : v ≠ both := fun eq => xy (eq.symm ▸ (show x*y ∈ both from mem_insert_of_mem xU))
    have p : u ≠ both := fun eq => yx (eq.symm ▸ (show y*x ∈ both from mem_insert_self ..))
    obtain ⟨r,l,k,m⟩ := three ne.symm q p
    exact ⟨r,l,if_pos bit ▸ And.intro m k⟩
  · obtain ⟨r,l,k,m⟩ := three ne (show u ≠ s from fun eq => h.xy (eq ▸ xU))
      (show v ≠ s from fun eq => h.yx (eq ▸ yV))
    exact ⟨r,l,if_neg bit ▸ And.intro k m⟩

/-- A common explanation over a nonempty class exists precisely when
the class already settles the unobserved duplicate on this pair. -/
theorem common_iff (h : Start s x y) (admitLaw : Rule G → Prop)
    (witness : ∃ f, admitLaw f) :
    (∃ r, ∀ f, admitLaw f → explains (view s x y f) r) ↔
      ∀ f k, admitLaw f → admitLaw k →
        f (insert (x*y) s) (x,y) = k (insert (x*y) s) (x,y) := by
  constructor
  · rintro ⟨r,all⟩ f k hf hk
    have a := (order_iff h f r).mp (all f hf)
    have b := (order_iff h k r).mp (all k hk)
    cases e : f (insert (x*y) s) (x,y) <;> cases d : k (insert (x*y) s) (x,y) <;>
      simp only [e,d,Bool.false_eq_true,if_true,if_false] at a b ⊢
    · exact (a.2.1.2 b.2.2.1).elim
    · exact (b.2.1.2 a.2.2.1).elim
  · intro unique
    obtain ⟨f,good⟩ := witness
    obtain ⟨r,works⟩ : ∃ r, explains (view s x y f) r := perLaw h f
    refine ⟨r,fun k hk => (order_iff h k r).mpr ?_⟩
    rw [← unique f k good hk]
    exact (order_iff h f r).mp works

/-- The information missing from the fixed explanation is exactly the
one duplicate class not tried. This is relative to the specified labels
and complete old screens after each attempt. -/
theorem singleOrder_iff {C : Type*} [DecidableEq C] (h : Start s x y)
    (label : State G → Call G → C) (src : State G) (data : Script G → Prop) :
    (∃ r, ∀ rule : C → Bool,
      (∀ l, data l → film (table label rule) src l = film old src l) →
        explains (view s x y (table label rule)) r) ↔
      ∃ l, data l ∧ seen label src l (label (insert (x*y) s) (x,y)) := by
  let u := insert (x*y) s
  have dup : repeats u (x,y) :=
    ⟨⟨mem_insert_of_mem h.on.1,mem_insert_of_mem h.on.2.1,h.on.2.2⟩,mem_insert_self ..⟩
  rw [← identified_iff label src data u (x,y) dup]
  constructor
  · rintro ⟨r,all⟩ rule ok
    apply (sameStep _ _ _).mpr
    intro _
    have a := (order_iff h old r).mp (all (fun _ => false) (fun _ _ => rfl))
    have b := (order_iff h _ r).mp (all rule ok)
    rw [if_neg (show ¬old u (x,y) = true by simp [old])] at a
    cases e : table label rule u (x,y) with
    | false => rfl
    | true =>
      rw [if_pos e] at b
      exact (a.2.1.2 b.2.2.1).elim
  · intro locked
    obtain ⟨r,works⟩ : ∃ r, explains (view s x y old) r := perLaw h old
    refine ⟨r, fun rule ok => (order_iff h _ _).mpr ?_⟩
    have eq := (sameStep _ _ _).mp (locked rule ok) dup
    change table label rule (insert (x*y) s) (x,y) =
      old (insert (x*y) s) (x,y) at eq
    rw [eq]
    exact (order_iff h old r).mp works

open JointDecision.Attempts JointDecision.Attempts.Futures
open JointDecision.Attempts.Futures.Handoff Shared Four Four.Local
open JointDecision.Attempts.Futures.Handoff.Shared.Pending
set_option maxRecDepth 4096

theorem prepared : Start (now false) b g := ⟨by decide,by decide,by decide⟩

def past (law : Rule M) :=
  ∀ j, film law source (before j) = film old source (before j) ∧
    film law source (before j ++ remaining j) = film old source (before j ++ remaining j)

omit [Group G] [DecidableEq G] in
/-- A single preference for shorter scripts survives every intervention
above. The negative result is specific to ranking the final stock. -/
theorem shorter (x y : G) :
    explains (fun p => (option x y p).length) (fun m n => m ≤ n) := by
  rw [twoTrials]
  refine ⟨⟨fun _ => le_rfl,fun h k => le_trans h k⟩, ?_⟩
  simp [above,option]

/-- New test menus at the same actual stock, with the pending call
suspended. Access to the two menus and strict exclusions are hypotheses. -/
theorem atOldCut :
    (∀ f k : Rule M, ∀ i, film f (now false) (option b g (i,false)) =
        film k (now false) (option b g (i,false))) ∧
    (∀ f, Fits (view (now false) b g f) log) ∧
    ¬ ∃ r, ∀ f, past f → explains (view (now false) b g f) r := by
  refine ⟨realized prepared,perLaw prepared,fun shared => ?_⟩
  have ok : past old := fun _ => ⟨rfl,rfl⟩
  have wrong := (common_iff prepared past ⟨old,ok⟩).mp shared old involutiveLeft ok matchesHistory
  exact Bool.noConfusion (show false = true from wrong)

end Concern.Arrangements.Orders
