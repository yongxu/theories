import WhoseNextQuestion
import NoRoomForASign

/-! A second recipient can sometimes afford two attempts without
being told which preparation was made. They need a common safe
probe and a single pair that works on every missed branch. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p : Plan G} {n m : ℕ} {L K : Script G}

variable {a b : G} {T : State G → Prop}

def worksTogether (T : State G → Prop) (z : G) (p : Plan G) :=
  ∀ t, T t → fulfills t t z 2 p ∧ fulfills t (insert z t) z 2 p

def commonTest (t : State G) (z x y : G) :=
  ¬enabled t x y ∧ enabled (insert z t) x y ∧ x*y ∉ t

def probeThenMake (x y a b : G) : Plan G :=
  .ask x y (.ask x y .stop .stop) (.ask a b .stop .stop)

theorem meetsBoth (out : z ∉ t) (safe : commonTest t z x y)
    (on : enabled t a b) (prod : a*b = z) :
    endsAt t t (insert z t) 2 (probeThenMake x y a b) ∧
    endsAt (insert z t) (insert z t) (insert z t) 2 (probeThenMake x y a b) := by
  obtain ⟨off,hit,new⟩ := safe
  have other : x*y ≠ z := by
    intro eq
    obtain ⟨i,j,h⟩ := hit
    exact off ⟨(mem_insert.mp i).resolve_left ((different h).1.trans_eq eq),
      (mem_insert.mp j).resolve_left ((different h).2.trans_eq eq),h⟩
  have fresh : x*y ∉ insert z t := by simp [other,new]
  have left : step t a b = insert z t := (exchanges out on prod).1
  constructor
  · rw [endsAt,finish,probeThenMake,path,if_neg off,path,path,keptDuring,keptDuring,
      keptDuring,run,run,run,show step t x y = t from if_neg off,left]
    exact ⟨⟨Subset.refl _,Subset.refl _,subset_insert ..⟩,rfl⟩
  rw [endsAt,finish,probeThenMake,path,if_pos hit,path,path,keptDuring,keptDuring,
    keptDuring,run,run,run,Composite.undo]
  refine ⟨⟨Subset.refl _,?_,Subset.refl _⟩,rfl⟩
  rw [inserted hit fresh]
  exact subset_insert ..

theorem firstAndSecond {m₁ m₂ : G} {p₁ q₁ : Plan G} (out : z ∉ s)
    (l : fulfills s s z 2 (.ask x y p (.ask m₁ m₂ p₁ q₁)))
    (r : fulfills s (insert z s) z 2 (.ask x y p (.ask m₁ m₂ p₁ q₁))) :
    commonTest s z x y ∧ enabled s m₁ m₂ ∧ m₁*m₂ = z := by
  obtain ⟨off,on⟩ := firstIsAProbe out l.1 r.1
  have new : x*y ∉ s := by
    intro m
    have h := (continueHere r).1 m
    rw [step,if_pos on,target] at h
    exact h (mem_insert_of_mem m)
  have done := l.1
  rw [finish,path,if_neg off,run,show step s x y = s from if_neg off] at done
  change z ∈ step s m₁ m₂ at done
  have hit : enabled s m₁ m₂ := Classical.byContradiction fun no =>
    out ((show step s m₁ m₂ = s from if_neg no) ▸ done)
  exact ⟨⟨off,on,new⟩,hit,Classical.byContradiction fun ne =>
    out ((notChanged s (Ne.symm ne)).mp done)⟩

theorem commonCalls (out : ∀ t, T t → z ∉ t) :
    (∃ p, worksTogether T z p) ↔ ∃ x y a b, ∀ t, T t →
      commonTest t z x y ∧ enabled t a b ∧ a*b = z := by
  constructor
  · rintro ⟨p,ok⟩
    cases p with
    | stop =>
      exact ⟨1,1,1,1,fun t h => (out _ h (ok t h).1.1).elim⟩
    | ask x y yes no =>
      cases no with
      | stop =>
        refine ⟨1,1,1,1,fun t h => ?_⟩
        obtain ⟨l,r⟩ := ok _ h
        have off := (firstIsAProbe (out _ h) l.1 r.1).1
        have done := l.1
        rw [finish,path,if_neg off,run,show step t x y = t from if_neg off] at done
        exact (out _ h done).elim
      | ask a b u v =>
        exact ⟨x,y,a,b,fun t h => firstAndSecond (out _ h) (ok t h).1 (ok t h).2⟩
  rintro ⟨x,y,a,b,all⟩
  refine ⟨probeThenMake x y a b,fun t h => ?_⟩
  obtain ⟨safe,on,prod⟩ := all _ h
  obtain ⟨l,r⟩ := meetsBoth (out t h) safe on prod
  exact ⟨⟨by rw [l.2];exact mem_insert_self ..,l.1⟩,by rw [r.2];exact mem_insert_self ..,
    throughDeadline (fun _ time => (subset_insert ..).trans (keptAt r.1 time))⟩

/-- The first call of any successful two-step policy involves the
target. Its partner belongs to every possible preparation. -/
theorem outsideOriginal {q : Plan G} (out : z ∉ t) (sub : s ⊆ t) (blocked : blockedBy s s z)
    (l : fulfills s t z 2 (.ask x y p q)) (r : fulfills s (insert z t) z 2 (.ask x y p q)) :
    (x = z ∧ y ∈ t ∧ y ∉ s) ∨ (y = z ∧ x ∈ t ∧ x ∉ s) := by
  obtain ⟨miss,hit⟩ := firstIsAProbe out l.1 r.1
  have harm : x*y ∉ s := by
    intro old
    have keeps := (continueHere r).1 old
    rw [step,if_pos hit,target] at keeps
    exact keeps (mem_insert_of_mem (sub old))
  obtain ⟨a,b,diff⟩ := hit
  rcases mem_insert.mp a with eq|here
  · subst x
    have hy := (mem_insert.mp b).resolve_left (fun e => diff (by rw [e]))
    exact .inl ⟨rfl,hy,fun h => harm (blocked y h diff.symm).2⟩
  have eq := (mem_insert.mp b).resolve_right fun h => miss ⟨here,h,diff⟩
  subst y
  exact .inr ⟨rfl,here,fun h => harm (blocked x h diff).1⟩

end JointDecision.Attempts.Futures
