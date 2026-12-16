import ForcedPhase

/-!
# The required goal distinctions of a minimal online reading

The two stop classes will be *recovered* in every explaining family.
Only their truth on physically reachable states is determined. Other
goals may be present. No prediction of intent is made.
-/
set_option autoImplicit false
namespace PhaseEnds

open Intrinsic Intrinsic.System Possibility Ongoing Fulfillment CommonOrigin
open Beforehand Prospective ReadingRoute OnlineReading ForcedPhase

universe u v
variable {S : Type u} {V : Type v} {D : System S} (s : Sequence D) {a : S}
  {q : S → V} {report color : S → Bool} {f : (S → Prop) → Prop}

def EndAt (D : System S) (color : S → Bool) (b : Bool) (x : S) :=
  ¬ Live D x ∧ color x = b

def IncludesBoth (color : S → Bool) (f : (S → Prop) → Prop) :=
  ∀ b, ∃ p, f p ∧ ∀ t, D.Reach (s.atTime 0) t → (p t ↔ EndAt D color b t)

variable (alt : Alternates D (s.atTime 0) color)
include alt

theorem adjacent (n : Nat) : color (s.atTime n) ≠ color (s.atTime (n+1)) :=
  alt (later s (Nat.zero_le _)) (s.step n)

theorem stops (offer : CanEnd s) (n : Nat) (b : Bool) :
    ∃ i x, n ≤ i ∧ D.step (s.atTime i) x ∧ EndAt D color b x := by
  obtain ⟨x,e,d⟩ := offer n
  obtain ⟨y,h,r⟩ := offer (n+1)
  have same : color x = color (s.atTime (n+1)) :=
    (sameSide _ _ (color x) (adjacent s alt n)).resolve_left
      (alt (later s (Nat.zero_le _)) e) |>.symm
  have ne := alt (later s (Nat.zero_le _)) h
  rcases sameSide _ _ b ne with left | right
  · exact ⟨n,x,Nat.le_refl _,e,d,same.trans left⟩
  · exact ⟨n+1,y,Nat.le_succ _,h,r,right⟩

variable (bit : Signal D report) (read : Exact s report q color)
include bit read

/-- Every currently attainable reading can be reproduced from
any later actual position, possibly by ending there or one step later. -/
theorem reproduce (offer : CanEnd s) {t : S} (r : D.Reach (s.atTime 0) t) (n : Nat) :
    ∃ u, D.Reach (s.atTime n) u ∧ q t = q u := by
  by_cases l : Live D t
  · have yes (i : Nat) (e : color (s.atTime i) = color t) : q t = q (s.atTime i) :=
      (read _ _ r (later s (Nat.zero_le _))).mpr
        ⟨e.symm,((bit _).mpr l).trans ((bit _).mpr (goes s i)).symm⟩
    rcases sameSide _ _ (color t) (adjacent s alt n) with eq|eq
    · exact ⟨_,.refl _,yes n eq⟩
    · exact ⟨_,.ofStep (s.step n),yes _ eq⟩
  · obtain ⟨i,x,le,e,d,same⟩ := stops s alt offer n (color t)
    exact ⟨x,(later s le).tail e,
      (read _ _ r ((later s (Nat.zero_le _)).tail e)).mpr
        ⟨same.symm,sameReport bit ⟨fun h => (l h).elim,fun h => (d h).elim⟩⟩⟩

theorem necessary (offer : CanEnd s) (obs : RecordsStops a s)
    (ok : Fits s q f) : IncludesBoth s color f := by
  intro b
  obtain ⟨i,x,le,e,dx,other⟩ := stops s alt offer 1 (!b)
  have bad := (obs.2 _ _).mpr ⟨e,dx⟩
  have rx := (later s (Nat.zero_le i)).tail e
  obtain ⟨p,m,v,vis,l,miss⟩ := reason s q ok ((unionIff s _).mpr ⟨i,bad⟩)
  have endOnly : ∀ t, D.Reach (s.atTime 0) t → p t → EndAt D color b t := by
    intro t r pt
    have dead : ¬ Live D t := by
      intro live
      have no (j : Nat) (small : j ≤ i) (same : color (s.atTime j) = color t) : False := by
        have eq := (read _ _ r (later s (Nat.zero_le _))).mpr
          ⟨same.symm,((bit _).mpr live).trans ((bit _).mpr (goes s j)).symm⟩
        exact miss ⟨x,.refl _,v ((later s small).tail e) (vis _ pt _ eq)⟩
      exact (sameSide _ _ (color t) (adjacent s alt 0)).elim (no 0 (Nat.zero_le _)) (no 1 le)
    refine ⟨dead,?_⟩
    have ne : color x ≠ color t := by
      intro same
      have eq := (read _ _ r rx).mpr
        ⟨same.symm,sameReport bit ⟨fun h => (dead h).elim,fun h => (dx h).elim⟩⟩
      exact miss ⟨x,.refl _,vis _ pt _ eq⟩
    rw [other] at ne
    exact ((sameSide (!b) b _ (by cases b <;> decide)).resolve_left ne).symm
  obtain ⟨u,ru,pu⟩ := l 0
  obtain ⟨du,cu⟩ := endOnly u ru pu
  refine ⟨p,m,fun t rt => ⟨endOnly t rt,?_⟩⟩
  rintro ⟨d,ct⟩
  exact vis _ pu _ ((read _ _ ru rt).mpr ⟨cu.trans ct.symm,
    sameReport bit ⟨fun h => (du h).elim,fun h => (d h).elim⟩⟩)

theorem fitsIff (offer : CanEnd s) (obs : RecordsStops a s) :
    Fits s q f ↔ (∀ p, f p → Persistent D p ∧ Visible q p) ∧ IncludesBoth s color f := by
  constructor
  · intro ok
    exact ⟨fun p m => ⟨(readIff.mp (ok.1 0)).1 p m,ok.2 p m⟩,necessary s alt bit read offer obs ok⟩
  · rintro ⟨valid,both⟩
    refine ⟨?_,fun p m => (valid p m).2⟩
    intro n
    apply readIff.mpr
    refine ⟨fun p m => (valid p m).1,?_,?_⟩
    · rintro p m ⟨t,r,h⟩
      obtain ⟨u,ru,same⟩ := reproduce s alt bit read offer r n
      exact ⟨u,ru,(valid p m).2 t h u same⟩
    · intro x neg keep
      obtain ⟨i,_,bad⟩ := (denied s _ x).mp neg
      obtain ⟨e,d⟩ := (obs.2 i x).mp bad
      obtain ⟨p,m,desc⟩ := both (!color x)
      obtain ⟨j,t,le,y,h⟩ := stops s alt offer n (!color x)
      have pt := (desc t ((later s (Nat.zero_le _)).tail y)).mpr h
      have px := (atStop d).mp (keep p m ⟨t,(later s le).tail y,pt⟩)
      have no := ((desc x ((later s (Nat.zero_le _)).tail e)).mp px).2
      exact (show color x ≠ !color x by cases color x <;> decide) no

omit alt bit read in
theorem unavoidable {r : S → Fin 4} (signal : Signal D report)
    (law : Updates D report r) (obs : RecordsStops a s) (offer : CanEnd s)
    (ok : Fits s r f) :
    ∃ c : Fin 4 → Bool,
      Alternates D (s.atTime 0) (fun x => c (r x)) ∧
      Exact s report r (fun x => c (r x)) ∧ IncludesBoth s (fun x => c (r x)) f := by
  obtain ⟨c,h,g⟩ := recovered s signal law obs offer ok
  exact ⟨c,h,g,necessary s h signal g offer obs ok⟩

#print axioms adjacent
#print axioms stops
#print axioms reproduce
#print axioms necessary
#print axioms fitsIff
#print axioms unavoidable

end PhaseEnds
