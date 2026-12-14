import RouteRecord
import Incompatible

/-!
# What can still justify a past exclusion?

Every persistent goal is available to the explanation. Its attainability
is derived from the same one-step relation as the walk. An exclusion is
never read off from the absence of an action.
-/
set_option autoImplicit false
namespace RouteOpportunity

open Intrinsic Intrinsic.System Possibility RouteRecord EvidenceClosure DisclosedEnds

universe u
variable {S : Type u} {D : System S} {m : Move S} {l : List (Move S)}
  {a z x y : S} {U : S → Prop}

/-- Coverage by the actually chosen continuation and the certified
alternatives. No need to expose every available state by name. -/
def Seen (D : System S) (l : List (Move S)) :=
  ∀ m ∈ l, Covers D.Bounded (fun x => x = m.chosen ∨ m.exposed x) m.source

def Consistent (D : System S) (l : List (Move S)) := Admits (Persistent D) (future D) l

theorem earlier (D : System S) : Earlier D (future D) :=
  fun _ _ r _ ⟨t,h,p⟩ => ⟨t,r.trans h,p⟩

theorem seenIff : Seen D l ↔ Adequate (Persistent D) (future D) l := by
  constructor
  · rintro all m k p stable ⟨t,st,pt⟩
    obtain ⟨b,alt,v,bv,tv⟩ := Incompatible.dense.mp (all m k) t st
    have hit : future D b p := ⟨v,bv,stable tv pt⟩
    rcases alt with rfl | other
    · exact .inl hit
    · exact .inr ⟨b,other,hit⟩
  · intro all m k
    apply Incompatible.dense.mpr
    intro t st
    rcases all m k (D.Reach t) (fun _ _ r tr => tr.trans r) ⟨t,st,.refl _⟩ with hit | ⟨b,o,h⟩
    · exact ⟨_,.inl rfl,hit⟩
    · exact ⟨b,.inr o,h⟩

theorem full (step : D.step x y) :
    Covers D.Bounded (fun t => t = y ∨ D.step x t) x := by
  apply Incompatible.dense.mpr
  intro z r
  have cases' : z = x ∨ ∃ u, D.step x u ∧ D.Reach u z := by
    induction r with
    | refl => exact .inl rfl
    | tail _ e ih =>
      rcases ih with rfl | ⟨u,xu,uz⟩
      · exact .inr ⟨_,e,.refl _⟩
      · exact .inr ⟨u,xu,uz.tail e⟩
  rcases cases' with rfl | ⟨u,xu,uz⟩
  · exact ⟨y,.inl rfl,y,.refl _,.ofStep step⟩
  · exact ⟨u,.inr xu,_,uz,.refl _⟩

theorem endpointsIff (run : Along D a l z) :
    Seen D l ↔ ∀ p, Eligible (Persistent D) (future D) (yes l) p ↔
      Persistent D p ∧ (May D a p → May D z p) :=
  seenIff.trans (RouteRecord.endpointsIff (earlier D) run)

def Away (D : System S) (x : S) (t : S) := ¬ D.Bounded x t

theorem persists (D : System S) (x : S) : Persistent D (Away D x) :=
  fun _ _ r n ⟨u,xu,tu⟩ => n ⟨u,xu,r.trans tu⟩

theorem absent (D : System S) (x : S) : ¬ May D x (Away D x) :=
  fun ⟨t,xt,n⟩ => n ⟨t,xt,.refl _⟩

/-- The greatest persistent goal not achievable from x is already
determined by reachability. -/
theorem greatest {p : S → Prop} (valid : Persistent D p) (miss : ¬ May D x p)
    (t : S) (pt : p t) : Away D x t :=
  fun ⟨u,xu,tu⟩ => miss ⟨u,xu,valid tu pt⟩

theorem available :
    May D z (Away D x) ↔ ¬ Keeps D z x := by
  constructor
  · exact fun ⟨t,r,n⟩ k => n (k t r)
  · exact fun h => Classical.byContradiction fun no =>
      h fun t r => Classical.byContradiction fun n => no ⟨t,r,n⟩

def Open (D : System S) (U : S → Prop) (z : S) := ∀ x, U x → ¬ Keeps D z x

theorem consistentIff (run : Along D a l z) (seen : Seen D l) :
    Consistent D l ↔ Open D (excluded l) z := by
  rw [Consistent,RouteRecord.fitsIff (earlier D) run (seenIff.mp seen)]
  constructor
  · intro all x ex keep
    obtain ⟨p,v,hit,miss⟩ := all x ex
    exact miss ((keepsIff D z x).mp keep p v hit)
  · exact fun h x ex => ⟨Away D x,persists D x,available.mpr (h _ ex),absent D x⟩

/-- A canonical explanation derived from the *rejected alternatives*
alone. It does not name the endpoint, the chosen alternatives, or a
preselected family of goals. -/
def Reasons (D : System S) (U : S → Prop) (p : S → Prop) :=
  ∃ x, U x ∧ p = Away D x

theorem reasonsIff (run : Along D a l z) (seen : Seen D l) :
    Consistent D l ↔
      Explains (Persistent D) (future D) (yes l) (no l) (Reasons D (excluded l)) := by
  refine ⟨?_,fun h => ⟨_,h⟩⟩
  intro fit
  have free := (consistentIff run seen).mp fit
  apply (familyIff (earlier D) run (seenIff.mp seen) _).mpr
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact persists D x
  · rintro _ ⟨x,h,rfl⟩ _
    exact available.mpr (free x h)
  · intro x ex keep
    exact absent D x (keep _ ⟨x,ex,rfl⟩ (available.mpr (free x ex)))

#print axioms earlier
#print axioms seenIff
#print axioms full
#print axioms endpointsIff
#print axioms persists
#print axioms absent
#print axioms greatest
#print axioms available
#print axioms consistentIff
#print axioms reasonsIff

end RouteOpportunity
