import Power

/-! From failure to keep a family together to an actual decision point.
The same deadline is charged along every branch. Nothing assumes that
an action determines its successor, or that the menu is finite. -/
set_option autoImplicit false
namespace Change

open Dao.Core.Unfolding Dao.Core.Composition

universe u v
variable {S A : Type u} {I : Type v}
variable (P : Process S A) (g : I → S → Prop)

def Together (s : S) := ∀ i, g i s

/-- Separate policies for each obligation exist, but no joint one. -/
def Gap (n : Nat) (s : S) :=
  (∀ i, Win P (g i) n s) ∧ ¬ Win P (Together g) n s

/-- After this action, any one obligation can still be singled out
and honoured, even if its identity is disclosed only after the outcome. -/
def Open (n : Nat) (s : S) (a : A) :=
  Enabled P s a ∧ ∀ t, P.step s a t → ∀ i, Win P (g i) n t

/-- If the target is already true, it survives every actual move.
Otherwise the first move of its individual policy keeps it within reach. -/
theorem one {n : Nat} {s : S} (stable : ∀ i, Invariant P (g i))
    (h : Gap P g (n+1) s) (i : I) :
    ∃ a, Plays P s a (Win P (g i) n) := by
  have any : ∃ a, Enabled P s a := by
    apply Classical.byContradiction
    intro no
    refine h.2 (now _ (p := Together g) (s := s) ?_ _)
    intro j
    rcases (next P (g j) s n).mp (h.1 j) with yes | ⟨a,on,_⟩
    · exact yes
    · exact (no ⟨a,on⟩).elim
  rcases (next P (g i) s n).mp (h.1 i) with yes | win
  · obtain ⟨a,on⟩ := any
    exact ⟨a,on,fun t e => now _ (stable i s a t e yes) n⟩
  · exact win

theorem project (i : I) {s : S} {n : Nat} (h : Win P (Together g) n s) :
    Win P (g i) n s := by
  induction n generalizing s with
  | zero => exact h i
  | succ n ih =>
    rcases (next P _ s n).mp h with all | ⟨a,on,w⟩
    · exact now _ (all i) _
    · exact (next P _ s n).mpr (.inr ⟨a,on,fun t e => ih (w t e)⟩)

/-- A finite counterstrategy. A move that drops some obligation already
fails. For every move that keeps each one separately, some possible
outcome continues the counterstrategy with one fewer tick. -/
def Trap : Nat → S → Prop
  | 0, _ => False
  | n+1, s => (∀ i, Win P (g i) (n+1) s) ∧ ¬ Together g s ∧
      ∀ a, Open P g n s a → ∃ t, P.step s a t ∧ Trap n t

theorem trapIff (n : Nat) (s : S) : Trap P g n s ↔ Gap P g n s := by
  induction n generalizing s with
  | zero => exact ⟨False.elim, fun h => h.2 h.1⟩
  | succ n ih =>
    constructor
    · rintro ⟨each,notYet,block⟩
      refine ⟨each,?_⟩
      intro win
      rcases (next P _ s n).mp win with done | ⟨a,on,w⟩
      · exact notYet done
      obtain ⟨t,e,bad⟩ := block a ⟨on,fun t e i => project P g i (w t e)⟩
      exact ((ih t).mp bad).2 (w t e)
    · intro h
      refine ⟨h.1,fun done => h.2 (now _ done _),?_⟩
      intro a hold
      apply Classical.byContradiction
      intro none
      apply h.2
      refine (next P _ s n).mpr (.inr ⟨a,hold.1,?_⟩)
      intro t e
      exact Classical.byContradiction fun fail =>
        none ⟨t,e,(ih t).mpr ⟨hold.2 t e,fail⟩⟩

/-- An actual trace in the given process, with the original budget
accounted for. The stronger universal quantifier is in trapIff. -/
theorem locate {n : Nat} {s : S} (h : Gap P g n s) :
    ∃ w t k, Trace P s w t ∧ w.length + (k+1) = n ∧
      Gap P g (k+1) t ∧ ¬ ∃ a, Open P g k t a := by
  induction n generalizing s with
  | zero => exact (h.2 h.1).elim
  | succ n ih =>
    by_cases can : ∃ a, Open P g n s a
    · obtain ⟨a,ok⟩ := can
      obtain ⟨u,e,tail⟩ := ((trapIff P g _ _).mpr h).2.2 a ok
      obtain ⟨w,t,k,tr,len,gap,lost⟩ := ih ((trapIff P g _ _).mp tail)
      exact ⟨a::w,t,k,.cons e tr,by simp only [List.length_cons]; omega,gap,lost⟩
    · exact ⟨[],s,n,.nil s,Nat.zero_add _,h,can⟩

def protects (n : Nat) (s : S) (i : I) (a : A) :=
  Plays P s a (Win P (g i) n)

def Cross (n : Nat) (s : S) :=
  ∃ a b i j, protects P g n s i a ∧ ¬ protects P g n s i b ∧
    protects P g n s j b ∧ ¬ protects P g n s j a

/-- Finite *goals* suffice, even with arbitrarily many actions.
A nested family of rows would have a member covering every column. -/
theorem crossing {n : Nat} {s : S} (stable : ∀ i, Invariant P (g i))
    (finite : ∃ xs : List I, ∀ i, i ∈ xs) (h : Gap P g (n+1) s)
    (stuck : ¬ ∃ a, Open P g n s a) : Cross P g n s := by
  classical
  let ok := protects P g n s
  have someI : ∃ i, ¬ g i s := by
    apply Classical.byContradiction
    intro none
    exact h.2 (now P (p := Together g) (s := s)
      (fun i => Classical.byContradiction fun no => none ⟨i,no⟩) _)
  obtain ⟨seed,_⟩ := someI
  obtain ⟨first,on,_⟩ := one P g stable h seed
  apply Classical.byContradiction
  intro no
  have collect (xs : List I) : ∃ a, Enabled P s a ∧ ∀ i ∈ xs, ok i a := by
    induction xs with
    | nil => exact ⟨first,on,fun _ m => nomatch m⟩
    | cons i xs ih =>
      obtain ⟨a,oa,ha⟩ := ih
      obtain ⟨b,hb⟩ := one P g stable h i
      by_cases ai : ok i a
      · exact ⟨a,oa,fun j m => (List.mem_cons.mp m).elim (fun e => e.symm ▸ ai) (ha j)⟩
      · refine ⟨b,hb.1,?_⟩
        intro j m
        rcases List.mem_cons.mp m with rfl | prev
        · exact hb
        exact Classical.byContradiction fun miss => no ⟨b,a,i,j,hb,ai,ha j prev,miss⟩
  obtain ⟨xs,all⟩ := finite
  obtain ⟨a,enabled,cover⟩ := collect xs
  exact stuck ⟨a,enabled,fun t e i => (cover i (all i)).2 t e⟩

theorem noRanking {n : Nat} {s : S} (cross : Cross P g n s)
    (R : A → A → Prop)
    (total : ∀ a b, Enabled P s a → Enabled P s b → R a b ∨ R b a) :
    ¬ (∀ a b, R a b → ∀ i, protects P g n s i a → protects P g n s i b) := by
  obtain ⟨a,b,i,j,ai,bi,bj,aj⟩ := cross
  intro preserve
  exact (total a b ai.1 bj.1).elim
    (fun le => bi (preserve a b le i ai)) (fun le => aj (preserve b a le j bj))

/-- This version directly specialises the repository's common obstruction
on the actual enabled menu, regardless of disabled commands. -/
theorem enabledObstruction {n : Nat} {s : S} (cross : Cross P g n s)
    (R : TotalPreorder {a // Enabled P s a}) :
    ¬ SafeOrder (fun i a => protects P g n s i a.val) R.le := by
  obtain ⟨a,b,i,j,ai,bi,bj,aj⟩ := cross
  exact totalRefutesCrossedRelations (fun i a => protects P g n s i a.val)
    R.le R.total (a := ⟨a,ai.1⟩) (b := ⟨b,bj.1⟩) (c := i) (d := j) ai bi bj aj

theorem decision {n : Nat} {s : S} (stable : ∀ i, Invariant P (g i))
    (finite : ∃ xs : List I, ∀ i, i ∈ xs) (h : Gap P g n s) :
    ∃ w t k, Trace P s w t ∧ w.length + (k+1) = n ∧
      Gap P g (k+1) t ∧ (¬ ∃ a, Open P g k t a) ∧ Cross P g k t := by
  obtain ⟨w,t,k,path,budget,gap,lost⟩ := locate P g h
  exact ⟨w,t,k,path,budget,gap,lost,crossing P g stable finite gap lost⟩

end Change
