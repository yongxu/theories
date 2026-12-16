import LocalClasses
import WhoActs

/-! Recover the two-way encounter criterion from local classes. Either
site can have the uninformative sender view, so neither can answer on
its own for every history, even when their joint action is exact. -/
set_option autoImplicit false
namespace InTime.Missing
open InTime.WhoActs JointDecision.Attempts Composite

variable {A V W : Type*}

def require (P : A → Prop) (cmd : Option A) := ∃ a, cmd = some a ∧ P a

private theorem twoOnly (P : A → Prop) (cmd : Bool → Option A) :
    served (require P) (fun _ => False) cmd ↔ alone P (cmd false) (cmd true) := by
  constructor
  · rintro (⟨⟨_,bad,_⟩,_⟩ | ⟨i,a,_,act,⟨b,eq,ok⟩,idle⟩)
    · contradiction
    · cases Option.some.inj eq
      cases i
      · exact .inr ⟨idle true id (by decide),_,act,ok⟩
      · exact .inl ⟨idle false id (by decide),_,act,ok⟩
  · rintro (⟨idle,a,act,ok⟩ | ⟨idle,a,act,ok⟩)
    · exact .inr ⟨true,a,id,act,⟨a,rfl,ok⟩,by intro i _ diff; cases i <;> simp_all⟩
    · exact .inr ⟨false,a,id,act,⟨a,rfl,ok⟩,by intro i _ diff; cases i <;> simp_all⟩

/-- Background, sender, and which of the two histories occurred.
Only the resulting value is locally visible. -/
def paired (s p q : W → V) (w : W × Bool × Bool) (i : Bool) :=
  if i = w.2.1 then s w.1 else if w.2.2 then q w.1 else p w.1

def task (P Q : A → Prop) (w : W × Bool × Bool) :=
  require (if w.2.2 then Q else P)

theorem twoClasses (P Q : A → Prop) (s p q : W → V) :
    Missing.covers (paired s p q) (fun _ l => l = fun _ => False) (task P Q) ↔
      ∃ f g, WhoActs.covers P Q s p q f g := by
  rw [← byLocalClasses]
  have turn (B : A → Prop) (x y : Option A) : alone B x y ↔ alone B y x := Or.comm
  constructor
  · rintro ⟨r,ok⟩
    have get (w : W) (i a : Bool) := (twoOnly _ _).mp (ok (w,i,a) _ rfl)
    exact ⟨r false,r true,fun w => ⟨get w false false,(turn _ _ _).mp (get w true false)⟩,
      fun w => ⟨get w false true,(turn _ _ _).mp (get w true true)⟩⟩
  · rintro ⟨f,g,first,second⟩
    refine ⟨fun i => if i then g else f, ?_⟩
    rintro ⟨w,i,a⟩ _ rfl
    apply (twoOnly _ _).mpr
    cases i <;> cases a
    · exact (first w).1
    · exact (second w).1
    · exact (turn _ _ _).mp (first w).2
    · exact (turn _ _ _).mp (second w).2

variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {h j : Past}

theorem changesHands [Nonempty W] (fr : d.Free) (ne : h ≠ j) (s p q : W → V) :
    let good := task (W := W) (restore d h) (restore d j)
    (Missing.covers (paired s p q) (fun _ l => l = fun _ => False) good ↔ separate s p q) ∧
    ∀ i, ¬ ∃ decideHere : V → Option (Plan G), ∀ w, good w (decideHere (paired s p q w i)) := by
  intro good
  refine ⟨(twoClasses ..).trans (restoration fr ne s p q), ?_⟩
  rintro i ⟨f,works⟩
  obtain ⟨w⟩ := ‹Nonempty W›
  have a : require (restore d h) (f (s w)) := by
    simpa [paired] using works (w,i,false)
  have b : require (restore d j) (f (s w)) := by
    simpa [paired] using works (w,i,true)
  obtain ⟨x,sent,one⟩ := a
  obtain ⟨y,same,two⟩ := b
  exact incompatible fr ne x one (Option.some.inj (same.symm.trans sent) ▸ two)

end InTime.Missing
