import HistoryTree
import Ongoing

/-!
# A test for when every explanation must distinguish equal readings

This asks about actual descendants of the two options. Merely finding
two states elsewhere with equal readings and different goal values
would not give the required evidence.
-/
set_option autoImplicit false
namespace PastNeeded

open Intrinsic Intrinsic.System Possibility DisclosedEnds EvidenceClosure
open RouteRecord CommonOrigin Ongoing

universe u v
variable {S : Type u} {V : Type v} {D : System S} {x y : S}
  {q : S → V} {p : S → Prop} {f : (S → Prop) → Prop}

def Meets (D : System S) (q : S → V) (x y : S) :=
  ∀ t, D.Reach x t → ∃ u v, D.Reach t u ∧ D.Reach y v ∧ q u = q v

def Split (D : System S) (q : S → V) (x y : S) (p : S → Prop) :=
  ∃ u v, D.Reach x u ∧ D.Reach y v ∧ q u = q v ∧ p u ∧ ¬ p v

theorem meetsIff : Meets D q x y ↔
    ∀ p, Persistent D p → May D x p → ¬ May D y p → Split D q x y p := by
  constructor
  · rintro meet p valid ⟨t,xt,pt⟩ absent
    obtain ⟨u,v,tu,yv,same⟩ := meet t xt
    exact ⟨u,v,xt.trans tu,yv,same,valid tu pt,fun pv => absent ⟨v,yv,pv⟩⟩
  · intro all t xt
    by_cases yes : May D y (D.Reach t)
    · obtain ⟨u,yu,tu⟩ := yes
      exact ⟨u,u,tu,yu,rfl⟩
    · obtain ⟨u,v,_,yv,same,tu,_⟩ :=
        all (D.Reach t) (fun _ _ r h => h.trans r) ⟨t,xt,.refl _⟩ yes
      exact ⟨u,v,tu,yv,same⟩

theorem required (meet : Meets D q x y) (ok : ∀ p, f p → Persistent D p)
    (no : ¬ Preserves (future D) f y x) :
    ∃ p, f p ∧ May D x p ∧ ¬ May D y p ∧ Split D q x y p := by
  apply Classical.byContradiction
  intro none
  apply no
  intro p m yes
  exact Classical.byContradiction fun bad =>
    none ⟨p,m,yes,bad,meetsIff.mp meet p (ok p m) yes bad⟩

theorem atDecision (s : Sequence D) (fits : ∀ i, Reads (visit s i) f)
    {i : Nat} {y : S} (denial : s.reject i y)
    (meet : Meets D q (s.atTime (i+1)) y) :
    ∃ p, f p ∧ May D (s.atTime (i+1)) p ∧ ¬ May D y p ∧
      Split D q (s.atTime (i+1)) y p := by
  have h := readIff.mp (fits (i+1))
  exact required meet h.1 (h.2.2 y ((denied s _ y).mpr ⟨i,Nat.lt_succ_self _,denial⟩))

theorem project {h k : D.History} (r : D.history.Reach h k) :
    D.Reach (endpoint h) (endpoint k) :=
  (history_reach_iff D h _).mpr ⟨k,r,rfl⟩

/-- For this specific projection, the generic test reduces to the
original opportunity relation on physical states. -/
theorem historyIff (h k : D.History) :
    Meets D.history endpoint h k ↔ Keeps D (endpoint h) (endpoint k) := by
  constructor
  · intro test t r
    obtain ⟨w,hw,rfl⟩ := (history_reach_iff D h _).mp r
    obtain ⟨u,v,wu,kv,same⟩ := test w hw
    exact ⟨endpoint u,same.symm ▸ project kv,project wu⟩
  · intro keep w hw
    obtain ⟨t,kt,wt⟩ := keep _ (project hw)
    obtain ⟨u,wu,eu⟩ := (history_reach_iff D w _).mp wt
    obtain ⟨v,kv,ev⟩ := (history_reach_iff D k _).mp kt
    exact ⟨u,v,wu,kv,eu.trans ev.symm⟩

#print axioms meetsIff
#print axioms required
#print axioms atDecision
#print axioms project
#print axioms historyIff

end PastNeeded
