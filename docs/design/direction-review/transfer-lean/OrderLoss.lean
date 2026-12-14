import PathLoss

/-!
# When can endpoints identify the event at which a possibility was lost?

Compare all paths from x to y. A downward condition can cross from true
to false only once. Its crossing event is ambiguous exactly when a single
legal swap already exhibits the ambiguity. Both middle states can still
meet the condition, or neither can. This is about order, not blame.
-/

namespace OrderLoss

open Intrinsic Intrinsic.System PathLoss Possibility

universe u v
variable {S : Type u} {D : System S} {x y a b t : S} {F : S → Prop}

/-- The interval contains a swappable pair. Both intermediate states
give the same answer, and completing the pair changes the answer. -/
def Flip (D : System S) (F : S → Prop) (x y : S) :=
  ∃ w a b t, D.Reach x w ∧ D.step w a ∧ D.step w b ∧ a ≠ b ∧
    D.step a t ∧ D.step b t ∧ D.Reach t y ∧ F w ∧ ¬ F t ∧ (F a ↔ F b)

/-- Some route across this interval loses the selected possibility at e. -/
def At (D : System S) (F : S → Prop) (x y : S) (e : D.Event) :=
  ∃ a b, D.Reach x a ∧ D.LastStep a b e ∧ D.Reach b y ∧ F a ∧ ¬ F b

theorem label (h : D.Laws) (s : D.step a b) :
    ∃ e, D.LastStep a b e := by
  obtain ⟨e,absent,new⟩ := (h.step_iff_adds a b).mp s
  exact ⟨e,s,absent,(new e).mpr (.inr rfl)⟩

theorem opposite (h : D.Laws) (xa : D.step x a) (xb : D.step x b) (ne : a ≠ b)
    (at' : D.step a t) (bt : D.step b t) (e : D.Event) :
    D.LastStep x a e ↔ D.LastStep b t e := by
  constructor
  · rintro ⟨_,nx,yes⟩
    refine ⟨bt,fun be => h.fork_not_reach xa xb ne ?_,Reach.trans yes (.ofStep at')⟩
    exact (h.join_of_new xa yes nx).2.2 b (.ofStep xb) be
  · rintro ⟨_,nb,yes⟩
    refine ⟨xa,fun xe => nb (Reach.trans xe (.ofStep xb)),?_⟩
    exact ((h.irr_join_iff e.property (h.square_join xa xb ne at' bt)).mp yes).resolve_right nb

private theorem separate (h : D.Laws) {e f : D.Event}
    (ea : D.LastStep x a e) (fb : D.LastStep x b f) (ne : a ≠ b) : e ≠ f := by
  rintro rfl
  exact h.fork_not_reach ea.1 fb.1 ne
    ((h.join_of_new ea.1 ea.2.2 ea.2.1).2.2 b (.ofStep fb.1) fb.2.2)

theorem two (h : D.Laws) (flip : Flip D F x y) :
    ∃ e f, e ≠ f ∧ At D F x y e ∧ At D F x y f := by
  obtain ⟨w,a,b,t,xw,wa,wb,ne,au,bu,ty,start,finish,same⟩ := flip
  obtain ⟨e,ea⟩ := label h wa
  obtain ⟨f,fb⟩ := label h wb
  refine ⟨e,f,separate h ea fb ne,?_⟩
  by_cases fa : F a
  · exact ⟨⟨b,t,xw.tail wb,(opposite h wa wb ne au bu e).mp ea,ty,same.mp fa,finish⟩,
      ⟨a,t,xw.tail wa,(opposite h wb wa ne.symm bu au f).mp fb,ty,fa,finish⟩⟩
  · exact ⟨⟨w,a,xw,ea,(Reach.ofStep au).trans ty,start,fa⟩,
      ⟨w,b,xw,fb,(Reach.ofStep bu).trans ty,start,fun ok => fa (same.mpr ok)⟩⟩

private def Tracks (F : S → Prop) (e : D.Event) {x y : S} : D.Path x y → Prop
  | .nil _ => True
  | @Path.cons _ _ w a _ _ rest =>
      (F w → ¬ F a → D.LastStep w a e) ∧ Tracks F e rest

private theorem past (down : Downward D F) (e : D.Event) (p : D.Path x y) (no : ¬ F x) :
    Tracks F e p := by
  induction p with
  | nil => trivial
  | cons s _ ih =>
    exact ⟨fun yes => (no yes).elim, ih fun ok => no (down (.ofStep s) ok)⟩

private theorem track (h : D.Laws) (down : Downward D F) (p : D.Path x y)
    (yes : F x) (no : ¬ F y) : ∃ e : D.Event, Tracks F e p := by
  induction p with
  | nil => exact (no yes).elim
  | @cons x a y step rest ih =>
    by_cases next : F a
    · obtain ⟨e,ok⟩ := ih next no
      exact ⟨e,fun _ absent => (absent next).elim,ok⟩
    · obtain ⟨e,hit⟩ := label h step
      exact ⟨e,fun _ _ => hit,past down e rest next⟩

private theorem move (h : D.Laws) (down : Downward D F)
    (xa : D.step x a) (xb : D.step x b) (ne : a ≠ b)
    (au : D.step a t) (bu : D.step b t) (r : D.Path t y) (e : D.Event)
    (fixed : ¬ Flip D F x y) :
    Tracks F e (.cons xa (.cons au r)) → Tracks F e (.cons xb (.cons bu r)) := by
  rintro ⟨left,right,tail⟩
  refine ⟨?_,?_,tail⟩
  · intro start miss
    have stop : ¬ F t := fun ok => miss (down (.ofStep bu) ok)
    have good : F a := Classical.byContradiction fun bad =>
      fixed ⟨x,a,b,t,.refl _,xa,xb,ne,au,bu,r.reach,start,stop,iff_of_false bad miss⟩
    exact (opposite h xb xa ne.symm bu au e).mpr (right good stop)
  · intro good stop
    have start := down (.ofStep xb) good
    have miss : ¬ F a := fun ok =>
      fixed ⟨x,a,b,t,.refl _,xa,xb,ne,au,bu,r.reach,start,stop,iff_of_true ok good⟩
    exact (opposite h xa xb ne au bu e).mp (left start miss)

private theorem invariant (h : D.Laws) (down : Downward D F) (e : D.Event)
    {p q : D.Path x y} (swap : Swaps p q) (fixed : ¬ Flip D F x y) :
    Tracks F e p ↔ Tracks F e q := by
  induction swap with
  | refl => exact Iff.rfl
  | symm _ ih => exact (ih fixed).symm
  | trans _ _ ih ij => exact (ih fixed).trans (ij fixed)
  | cons edge _ ih =>
    apply and_congr_right
    intro _
    apply ih
    rintro ⟨w,a,b,t,r,rest⟩
    exact fixed ⟨w,a,b,t,(Reach.ofStep edge).trans r,rest⟩
  | square xa xb ne au bu r =>
    exact ⟨move h down xa xb ne au bu r e fixed,
      move h down xb xa ne.symm bu au r e fixed⟩

private theorem strip (p : D.Path x a) (r : D.Path a y) (e : D.Event)
    (ok : Tracks F e (p.append r)) : Tracks F e r := by
  induction p with
  | nil => exact ok
  | cons _ _ ih => exact ih r ok.2

private theorem read (h : D.Laws) (down : Downward D F) (p : D.Path x y) {e f : D.Event}
    (ok : Tracks F e p) (fixed : ¬ Flip D F x y) (hit : At D F x y f) : f = e := by
  obtain ⟨a,b,xa,add,by',yes,no⟩ := hit
  obtain ⟨pre⟩ := xa.hasPath
  obtain ⟨post⟩ := by'.hasPath
  have ready := (invariant h down e
    (h.paths_connected p (pre.append (.cons add.1 post))) fixed).mp ok
  have found := (strip pre (.cons add.1 post) e ready).1 yes no
  exact (((h.step_iff_adds a b).mp add.1).of_fresh found.2.1 found.2.2 f).mp
    add.2.2 |>.resolve_left add.2.1

/-- Quantify over every possible route. If two different events can be
the first loss, swapping just two adjacent steps suffices to show it. -/
theorem flipIff (h : D.Laws) (down : Downward D F) :
    Flip D F x y ↔ ∃ e f, e ≠ f ∧ At D F x y e ∧ At D F x y f := by
  refine ⟨two h,?_⟩
  rintro ⟨e,f,ne,ea,fb⟩
  obtain ⟨a,b,xa,ab,by',yes,no⟩ := ea
  obtain ⟨p⟩ := (xa.tail ab.1 |>.trans by').hasPath
  obtain ⟨g,ok⟩ := track h down p (down xa yes) (fun fy => no (down by' fy))
  apply Classical.byContradiction
  intro fixed
  exact ne ((read h down p ok fixed (f := e) ⟨a,b,xa,ab,by',yes,no⟩).trans
    (read h down p ok fixed fb).symm)

private theorem someAt (h : D.Laws) (down : Downward D F)
    (xy : D.Reach x y) (yes : F x) (no : ¬ F y) : ∃ e, At D F x y e := by
  obtain ⟨p⟩ := xy.hasPath
  obtain ⟨a,b,pre,step,post,_,ok,stop⟩ := (crossing down p).mp ⟨yes,no⟩
  obtain ⟨e,new⟩ := label h step
  exact ⟨e,a,b,pre.reach,new,post.reach,ok,stop⟩

/-- With a real loss, absence of a flip is equivalent to a single
event describing *every* intermediate answer, including on other paths. -/
theorem fixedIff (h : D.Laws) (down : Downward D F)
    (xy : D.Reach x y) (yes : F x) (no : ¬ F y) :
    ¬ Flip D F x y ↔ ∃ e : D.Event, ∀ z, D.Reach x z → D.Reach z y →
      (F z ↔ ¬ D.Present z e) := by
  constructor
  · intro fixed
    obtain ⟨e,hit⟩ := someAt h down xy yes no
    have same : ∀ f, At D F x y f → f = e :=
      fun f tag => Classical.byContradiction fun ne =>
        fixed ((flipIff h down).mpr ⟨f,e,ne,tag,hit⟩)
    refine ⟨e,fun z xz zy => ?_⟩
    constructor
    · intro ok ze
      obtain ⟨f,a,b,za,ab,by',fa,nb⟩ := someAt h down zy ok no
      have eq := same f ⟨a,b,xz.trans za,ab,by',fa,nb⟩
      subst f
      exact ab.2.1 (Reach.trans ze za)
    · intro absent
      apply Classical.byContradiction
      intro stop
      obtain ⟨f,a,b,xa,ab,bz,fa,nb⟩ := someAt h down xz yes stop
      have eq := same f ⟨a,b,xa,ab,bz.trans zy,fa,nb⟩
      subst f
      exact absent (Reach.trans ab.2.2 bz)
  · rintro ⟨e,byEvent⟩ flip
    have same : ∀ f, At D F x y f → f = e := by
      rintro f ⟨a,b,xa,ab,by',fa,nb⟩
      have na := (byEvent a xa ((Reach.ofStep ab.1).trans by')).mp fa
      have eb := Classical.byContradiction fun miss =>
        nb ((byEvent b (xa.tail ab.1) by').mpr miss)
      exact ((((h.step_iff_adds a b).mp ab.1).of_fresh na eb f).mp ab.2.2).resolve_left ab.2.1
    obtain ⟨f,g,ne,hf,hg⟩ := two h flip
    exact ne ((same f hf).trans (same g hg).symm)

#print axioms label
#print axioms opposite
#print axioms two
#print axioms flipIff
#print axioms fixedIff

end OrderLoss
