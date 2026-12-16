import Ongoing

/-!
# Attainability kept forever need not become joint fulfillment

An end counts here only if it was attainable at the origin. A family
may always preserve that possibility while it cannot jointly attain
all those ends at any point, even off the recorded route.
-/
set_option autoImplicit false
namespace Fulfillment

open Intrinsic Intrinsic.System Possibility RouteRecord RouteOpportunity
open LastingReasons CommonOrigin Ongoing DisclosedEnds EvidenceClosure

universe u
variable {S : Type u} {D : System S} (s : Sequence D)
    {f : (S → Prop) → Prop} {p : S → Prop}

def ExplainsAll (f : (S → Prop) → Prop) := ∀ i, Reads (visit s i) f

def Met (f : (S → Prop) → Prop) (t : S) :=
  ∀ p, f p → May D (s.atTime 0) p → p t

def Repeated := ∀ n, ∃ i, n ≤ i ∧ ∃ x, s.reject i x

theorem repeatedIff : Repeated s ↔ ¬ ∃ n, QuietFrom s n := by
  constructor
  · rintro many ⟨n,h⟩
    obtain ⟨i,le,x,p⟩ := many n
    exact h i le x p
  · intro none n
    exact Classical.byContradiction fun miss => none ⟨n,fun i le x h => miss ⟨i,le,x,h⟩⟩

theorem remains (fit : ExplainsAll s f) (mem : f p) (hit : May D (s.atTime 0) p)
    (i : Nat) : May D (s.atTime i) p :=
  (readIff.mp (fit i)).2.1 p mem hit

/-- Even fulfillment on an unchosen path would separate that state
from every rejected alternative. -/
theorem avoids (fit : ExplainsAll s f) {t : S} (done : Met s f t) :
    Apart D (Union (visit s)) t := by
  rintro x ⟨i,mem⟩ ⟨y,xy,ty⟩
  obtain ⟨valid,_,deny⟩ := readIff.mp (fit i)
  apply deny x mem
  intro p m hit
  have start := RouteOpportunity.earlier D (reached (visit s i).run) p hit
  exact ⟨y,xy,valid p m ty (done p m start)⟩

/-- Repeated *strict* choices rule out simultaneous fulfillment even
in principle, under complete comparisons. The conclusion is stronger
than a statement about what was actually achieved so far. -/
theorem impossible (all : Full s) (many : Repeated s) (fit : ExplainsAll s f) :
    ¬ ∃ t, D.Reach (s.atTime 0) t ∧ Met s f t := by
  rintro ⟨t,r,done⟩
  obtain ⟨n,_,quiet⟩ := escape s all r (avoids s fit done)
  exact (repeatedIff s).mp many ⟨n,quiet⟩

theorem eventually (all : Full s) {n : Nat} (quiet : QuietFrom s n)
    (fit : ExplainsAll s f) (mem : f p) (hit : May D (s.atTime 0) p) :
    ∃ i, p (s.atTime i) := by
  obtain ⟨t,r,h⟩ := remains s fit mem hit n
  obtain ⟨i,_,eq⟩ := afterQuiet s all quiet r
  exact ⟨i,eq.symm ▸ h⟩

private theorem simultaneous (fit : ExplainsAll s f)
    (each : ∀ p, f p → May D (s.atTime 0) p → ∃ i, p (s.atTime i))
    (ps : List (S → Prop)) :
    ∃ n, ∀ p ∈ ps, f p → May D (s.atTime 0) p → p (s.atTime n) := by
  induction ps with
  | nil => exact ⟨0,fun _ m => nomatch m⟩
  | cons p ps ih =>
    obtain ⟨n,h⟩ := ih
    have valid := (readIff.mp (fit 0)).1
    by_cases active : f p ∧ May D (s.atTime 0) p
    · obtain ⟨i,yes⟩ := each p active.1 active.2
      refine ⟨max i n,?_⟩
      intro q m u v
      cases m with
      | head => exact valid p u (later s (Nat.le_max_left ..)) yes
      | tail _ k => exact valid q u (later s (Nat.le_max_right ..)) (h q k u v)
    · refine ⟨n,?_⟩
      intro q m u v
      cases m with
      | head => exact (active ⟨u,v⟩).elim
      | tail _ k => exact h q k u v

/-- For any actual time, no completeness of the reported menu of
rejections is needed. Even one later exclusion precludes having already
met all the initially achievable ends at that time. -/
theorem noJointTime (fit : ExplainsAll s f) (n : Nat)
    (many : ∃ i, n ≤ i ∧ ∃ x, s.reject i x) :
    ¬ Met s f (s.atTime n) := by
  intro done
  obtain ⟨i,le,x,h⟩ := many
  exact avoids s fit done x ((unionIff s x).mpr ⟨i,h⟩)
    ⟨x,.refl _,(later s le).tail (s.available i x h)⟩

theorem postponed (many : Repeated s) (fit : ExplainsAll s f) (finite : FinitePred f) :
    ∃ p, f p ∧ (∀ n, May D (s.atTime n) p) ∧ ∀ n, ¬ p (s.atTime n) := by
  obtain ⟨ps,cover⟩ := finite
  apply Classical.byContradiction
  intro no
  have each : ∀ p, f p → May D (s.atTime 0) p → ∃ i, p (s.atTime i) :=
    fun p m h => Classical.byContradiction fun miss =>
      no ⟨p,m,remains s fit m h,fun n v => miss ⟨n,v⟩⟩
  obtain ⟨n,done⟩ := simultaneous s fit each ps
  exact noJointTime s fit n (many n) fun p h => done _ (cover p h) h

/-- For a finite explaining family, endless verified rejections are
equivalent to permanent postponement of at least one of its reachable
goals, even though that goal remains possible after every step.
Only the reverse direction needs Full (see postponed). -/
theorem finiteIff (all : Full s) (fit : ExplainsAll s f) (finite : FinitePred f) :
    Repeated s ↔ ∃ p, f p ∧ (∀ n, May D (s.atTime n) p) ∧ ∀ n, ¬ p (s.atTime n) := by
  constructor
  · exact fun many => postponed s many fit finite
  · rintro ⟨p,m,h,no⟩
    apply (repeatedIff s).mpr
    rintro ⟨n,quiet⟩
    obtain ⟨i,v⟩ := eventually s all quiet fit m (h 0)
    exact no i v

/-- With complete comparisons, co-fulfillment of the attainable ends
of any family anywhere is equivalent to fulfillment at a finite
time on the route itself. -/
theorem metIff (all : Full s) (fit : ExplainsAll s f) :
    (∃ t, D.Reach (s.atTime 0) t ∧ Met s f t) ↔ ∃ n, Met s f (s.atTime n) := by
  constructor
  · rintro ⟨t,r,done⟩
    obtain ⟨n,eq,_⟩ := escape s all r (avoids s fit done)
    exact ⟨n,eq.symm ▸ done⟩
  · exact fun ⟨n,done⟩ => ⟨_,later s (Nat.zero_le n),done⟩

#print axioms repeatedIff
#print axioms remains
#print axioms avoids
#print axioms impossible
#print axioms eventually
#print axioms noJointTime
#print axioms postponed
#print axioms finiteIff
#print axioms metIff

end Fulfillment
