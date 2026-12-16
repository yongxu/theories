import Paths
import FuturePolicy

/-!
# Locate the first loss inside a physical action

An action can realize several physical steps. A caller can give an
actual execution path. If only its endpoints are known, every possible
realization contains a first loss; the crossing events may differ.
-/

namespace PathLoss

open Possibility Intrinsic Intrinsic.System

universe u v
variable {S : Type u} {D : System S} {x y z : S}

theorem divide (xy : D.Reach x y) (yz : D.Reach y z) :
    Keeps D x z ↔ Keeps D x y ∧ Keeps D y z := by
  constructor
  · intro whole
    constructor
    · intro t xt
      obtain ⟨u,zu,tu⟩ := whole t xt
      exact ⟨u,yz.trans zu,tu⟩
    · exact fun t yt => whole t (xy.trans yt)
  · rintro ⟨first,last⟩ t xt
    obtain ⟨u,yu,tu⟩ := first t xt
    obtain ⟨v,zv,uv⟩ := last u yu
    exact ⟨v,zv,tu.trans uv⟩

theorem self (D : System S) (x : S) : Keeps D x x :=
  fun t xt => ⟨t,xt,.refl _⟩

/-- Truth can be lost but cannot return. In particular, this holds for
the possibility of achieving an arbitrary goal by a finite route. -/
def Downward (D : System S) (F : S → Prop) :=
  ∀ ⦃s t⦄, D.Reach s t → F t → F s

def AtStep (p : D.Path x y) (test : S → S → Prop) :=
  ∃ (a b : S) (pre : D.Path x a) (step : D.step a b) (post : D.Path b y),
    p = pre.append (.cons step post) ∧ test a b

theorem crossing {F : S → Prop} (down : Downward D F) (p : D.Path x y) :
    F x ∧ ¬ F y ↔ AtStep p (fun a b => F a ∧ ¬ F b) := by
  constructor
  · induction p with
    | nil => exact fun ⟨yes,no⟩ => (no yes).elim
    | @cons x m y step rest ih =>
      rintro ⟨start,finish⟩
      by_cases before : F m
      · obtain ⟨a,b,pre,edge,post,eq,cut⟩ := ih ⟨before,finish⟩
        exact ⟨a,b,.cons step pre,edge,post,congrArg (Path.cons step) eq,cut⟩
      · exact ⟨x,m,.nil _,step,rest,rfl,start,before⟩
  · rintro ⟨_,_,pre,_,post,_,yes,no⟩
    exact ⟨down pre.reach yes,fun ok => no (down post.reach ok)⟩

/-- The small witness fails at the very step at which the specified full
group first becomes impossible. It was possible all along the prefix. -/
theorem groupIff {E : Type v} {src : E → S} {k : Nat} (det : Detects D src k)
    (start : D.Reach D.root x) (p : D.Path x y) (xs : List E) :
    Can D src x xs ∧ ¬ Can D src y xs ↔
      AtStep p (fun a b => Can D src a xs ∧
        ∃ us : List E, us ⊆ xs ∧ us.length ≤ k ∧ ¬ Can D src b us) := by
  have down : Downward D (fun t => Can D src t xs) := fun _ _ r => earlier r
  apply (crossing down p).trans
  constructor
  · rintro ⟨a,b,pre,edge,post,eq,ok,lost⟩
    refine ⟨a,b,pre,edge,post,eq,ok,?_⟩
    apply Classical.byContradiction
    intro no
    apply lost
    apply det (start.trans pre.reach) edge xs ok
    intro us sub len
    exact Classical.byContradiction fun miss => no ⟨us,sub,len,miss⟩
  · rintro ⟨a,b,pre,edge,post,eq,ok,us,sub,_,miss⟩
    refine ⟨a,b,pre,edge,post,eq,ok,?_⟩
    rintro ⟨t,bt,hit⟩
    exact miss ⟨t,bt,fun e m => hit e (sub m)⟩

/-- The prefix to this step has lost no persistent possibility. -/
def First (p : D.Path x y) (test : S → S → Prop) :=
  AtStep p (fun a b => Keeps D x a ∧ test a b)

theorem firstIff (p : D.Path x y) :
    ¬ Keeps D x y ↔ First p (fun a b => ¬ Keeps D a b) := by
  have down : Downward D (Keeps D x) := by
    intro a b ab ok t xt
    obtain ⟨u,bu,tu⟩ := ok t xt
    exact ⟨u,ab.trans bu,tu⟩
  constructor
  · intro lost
    obtain ⟨a,b,pre,step,post,eq,safe,no⟩ := (crossing down p).mp ⟨self D x,lost⟩
    exact ⟨a,b,pre,step,post,eq,safe,
      fun ok => no ((divide pre.reach (.ofStep step)).mpr ⟨safe,ok⟩)⟩
  · rintro ⟨_,_,pre,step,post,_,_,lost⟩ whole
    exact lost ((divide pre.reach (.ofStep step)).mp (down post.reach whole)).2

def Excludes (D : System S) (a b : S) :=
  ∃ z u v e, D.Reach a z ∧ D.Join b z u ∧ D.LastStep a b e ∧
    D.LastStep z u e ∧ D.step z v ∧ D.Neighbor u v

theorem witnessIff (h : D.Laws) (p : D.Path x y) :
    ¬ Keeps D x y ↔ First p (Excludes D) := by
  apply (firstIff p).trans
  constructor
  · rintro ⟨a,b,pre,step,post,eq,safe,lost⟩
    exact ⟨a,b,pre,step,post,eq,safe,(FutureEvents.lossIff h step).mp lost⟩
  · rintro ⟨a,b,pre,step,post,eq,safe,lost⟩
    exact ⟨a,b,pre,step,post,eq,safe,(FutureEvents.lossIff h step).mpr lost⟩

theorem actionIff {R A O : Type u} {L : Dao.Core.Handoff.Channel S R A O}
    (h : D.Laws) (exec : FuturePolicy.Physical D L) {d : R} {b : A}
    (step : (L.move d).step x b y) :
    ¬ Keeps D x y ↔ ∀ p : D.Path x y, First p (Excludes D) := by
  obtain ⟨p⟩ := (exec d x b y step).hasPath
  exact ⟨fun no route => (witnessIff h route).mp no,fun all => (witnessIff h p).mpr (all p)⟩

#print axioms divide
#print axioms self
#print axioms crossing
#print axioms groupIff
#print axioms firstIff
#print axioms witnessIff
#print axioms actionIff

end PathLoss
