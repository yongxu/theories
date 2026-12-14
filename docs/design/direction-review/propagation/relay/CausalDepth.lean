import Presentation

/-! Parallel depth is an invariant of the unlabelled relation. A layer
is the least upper bound of its immediately available moves. No choice
of a linear order or of event names occurs in its definition. -/
namespace Intrinsic.System
universe u v
variable {S : Type u} {E : Type v} {D : System S} {x y z : S}

def Batch (D : System S) (x y : S) : Prop :=
  D.Reach x y ∧ ∀ z, D.Reach x z →
    (∀ b, D.step x b → D.Reach b y → D.Reach b z) → D.Reach y z

/-- Empty batches are allowed. -/
inductive Schedule (D : System S) : Nat → S → S → Prop
  | start (x : S) : Schedule D 0 x x
  | extend {n x y z} : Schedule D n x y → D.Batch y z → Schedule D (n+1) x z

theorem Batch.idle (D : System S) (x : S) : D.Batch x x :=
  ⟨.refl x, fun _ h _ => h⟩

theorem Batch.single (h : D.step x y) : D.Batch x y :=
  ⟨.ofStep h,fun _ _ upper => upper _ h (.refl y)⟩

theorem Reach.schedule (h : D.Reach x y) : ∃ n, D.Schedule n x y := by
  induction h with
  | refl => exact ⟨0,.start _⟩
  | tail _ step ih =>
    obtain ⟨n,r⟩ := ih
    exact ⟨n+1,.extend r (.single step)⟩

theorem Schedule.reach {n} (h : D.Schedule n x y) : D.Reach x y := by
  induction h with
  | start => exact .refl _
  | extend _ b ih => exact ih.trans b.1

theorem Schedule.serial {m n : Nat} (a : D.Schedule m x y) (b : D.Schedule n y z) :
    D.Schedule (m+n) x z := by
  induction b with
  | start => exact a
  | extend _ h ih => exact .extend (ih a) h

namespace Presentation

variable (P : D.Presentation E)

/-- A raw layer adds exactly a compatible collection whose prerequisites
are already present. The empty collection is included. -/
theorem batch_iff : D.Batch x y ↔ D.Reach x y ∧
    ∀ e, P.seen y e → ¬ P.seen x e → ∀ f, P.net.prec f e → P.seen x f := by
  constructor
  · rintro ⟨xy,least⟩
    let U := fun e => P.seen y e ∧ ∀ f, P.net.prec f e → P.seen x f
    have down : Down P.net U := by
      intro a b p h
      exact ⟨P.down y p h.1,fun f q => h.2 f (P.net.precTrans q p)⟩
    obtain ⟨z,hz⟩ := P.realize y U (fun _ h => h.1) down
    have sub := (P.reach_iff x y).mp xy
    have xz : D.Reach x z := (P.reach_iff x z).mpr fun e h =>
      (hz e).mpr ⟨sub _ h,fun _ p => P.down x p h⟩
    have upper (b : S) (step : D.step x b) (by' : D.Reach b y) : D.Reach b z := by
      apply (P.reach_iff b z).mpr
      intro e he
      apply (hz e).mpr
      refine ⟨(P.reach_iff b y).mp by' _ he,?_⟩
      intro f p
      by_cases seen : P.seen x e
      · exact P.down x p seen
      · exact ((P.seen_step_iff step seen he f).mp (P.down b p he)).resolve_right
          (fun eq => P.net.precIrrefl e (eq ▸ p))
    have yz := (P.reach_iff _ _).mp (least z xz upper)
    exact ⟨xy,fun e h _ => ((hz e).mp (yz e h)).2⟩
  · rintro ⟨xy,ready⟩
    refine ⟨xy,fun z xz upper => (P.reach_iff y z).mpr ?_⟩
    intro e h
    by_cases old : P.seen x e
    · exact (P.reach_iff _ _).mp xz _ old
    · have sub := (P.reach_iff _ _).mp xy
      obtain ⟨b,step,hb⟩ := P.advance_within sub h ⟨old,ready e h old⟩
      have by' : D.Reach b y := (P.reach_iff b y).mpr fun f a =>
        ((hb f).mp a).elim (sub f) (fun eq => eq ▸ h)
      exact (P.reach_iff _ _).mp (upper b step by') _ ((hb e).mpr (.inr rfl))

/-- A chain of n+1 fresh events ending at e, measured above x. -/
def Deep (x : S) : Nat → E → Prop
  | 0,e => ¬P.seen x e
  | n+1,e => ∃ f, P.net.prec f e ∧ Deep x n f

theorem deep_up {p q : E} (h : P.net.prec p q) (n : Nat) :
    P.Deep x n p → P.Deep x n q := by
  cases n with
  | zero => exact fun no a => no (P.down x h a)
  | succ n =>
    rintro ⟨f,b,c⟩
    exact ⟨f,P.net.precTrans b h,c⟩

theorem fresh {n : Nat} {e : E} (h : P.Deep x n e) : ¬ P.seen x e := by
  induction n generalizing e with
  | zero => exact h
  | succ n ih =>
    obtain ⟨f,p,b⟩ := h
    exact fun t => ih b (P.down _ p t)

theorem depth_iff (n : Nat) : D.Schedule n x y ↔
    D.Reach x y ∧ ∀ e, P.seen y e → ¬P.Deep x n e := by
  induction n generalizing y with
  | zero =>
    constructor
    · intro a
      cases a
      exact ⟨.refl _,fun _ h no => no h⟩
    · rintro ⟨xy,b⟩
      have eq : x = y := P.ext fun e => ⟨(P.reach_iff x y).mp xy e,
        fun h => Classical.byContradiction (b e h)⟩
      subst y
      exact .start _
  | succ n ih =>
    constructor
    · intro a
      refine ⟨a.reach,?_⟩
      cases a with
      | @extend _ _ z _ earlier batch =>
        intro e he deep
        obtain ⟨f,p,hf⟩ := deep
        have haveF : P.seen z f := by
          by_cases h : P.seen z e
          · exact P.down z p h
          · exact (P.batch_iff.mp batch).2 e he h f p
        exact (ih.mp earlier).2 _ haveF hf
    · rintro ⟨xy,b⟩
      let U := fun e => P.seen y e ∧ ¬ P.Deep x n e
      have down : Down P.net U := fun _ _ p h =>
        ⟨P.down y p h.1,fun t => h.2 (P.deep_up p _ t)⟩
      obtain ⟨z,hz⟩ := P.realize y U (fun _ h => h.1) down
      have xz : D.Reach x z := (P.reach_iff x z).mpr fun e h =>
        (hz e).mpr ⟨(P.reach_iff _ _).mp xy e h,fun t => P.fresh t h⟩
      have zy : D.Reach z y := (P.reach_iff z y).mpr fun e h => ((hz e).mp h).1
      refine .extend (ih.mpr ⟨xz,fun e h => ((hz e).mp h).2⟩)
        (P.batch_iff.mpr ⟨zy,?_⟩)
      exact fun e h _ f p => (hz f).mpr ⟨P.down y p h,fun t => b e h ⟨f,p,t⟩⟩

end Presentation
end Intrinsic.System
