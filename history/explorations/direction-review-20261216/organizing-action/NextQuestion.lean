import TwoTraces

/-! All observations here are of the work port. A tester never reads
the auxiliary traces directly, including after a completed episode. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts
open Dao.Core.Continuation

def agreeOn (p q : Pages) (h : H) :=
  ∀ i, view p h i = view q h i

/-- The last physical switch has no visible consequence when the
remaining unit is consumed. Thus a question can be one beat too short. -/
theorem legible (p q : Pages) (h : H) :
    agreeOn p q h ↔
    min (size p.previous) (size h - 1) = min (size q.previous) (size h - 1) := by
  constructor
  · intro eq
    have a : ¬(size p.previous < size q.previous ∧ size p.previous + 2 ≤ size h) :=
      fun u => exposes p q h _ rfl u.1 u.2 (eq _)
    have b : ¬(size q.previous < size p.previous ∧ size q.previous + 2 ≤ size h) :=
      fun u => exposes q p h _ rfl u.1 u.2 (eq _).symm
    omega
  · intro eq i
    unfold view
    by_cases late : size h ≤ i
    · rw [(first_silence p h i).mpr late,(first_silence q h i).mpr late]
    rw [common p q h i (by omega)]

abbrev Test := H × Nat × Option Bool
def reads (t : Test) (p : Pages) : Prop := view p t.1 t.2.1 = t.2.2

theorem first_page {p q : Pages} (e : ∀ t, reads t p ↔ reads t q) :
    size p.previous = size q.previous := by
  obtain ⟨h,long⟩ := sizes (size p.previous + size q.previous + 1)
  have a : agreeOn p q h := fun i => (e (h,i,view q h i)).mpr rfl
  have := (legible ..).mp a
  omega

/-- Both magnitudes, and only those, predict all future work ports.
One intervening episode suffices to expose a hidden second difference. -/
theorem two_pages (p q : Pages) :
    Same pass reads p q ↔ counts p = counts q := by
  constructor
  · intro e
    have a := first_page (sameNow e)
    have b := first_page (sameNow (sameStep e [single true]))
    change (counts (pass p _)).1 = (counts (pass q _)).1 at b
    rw [handoff,handoff] at b
    exact Prod.ext a (Nat.add_right_cancel b)
  · apply sameOfClosed (fun x y => counts x = counts y)
    · intro x y eq t
      have v := (legible x y t.1).mpr (by rw [show size x.previous = size y.previous
          from congrArg Prod.fst eq])
      exact iff_of_eq (congrArg (· = t.2.2) (v t.2.1))
    · intro x y eq h
      simp only [counts,Prod.mk.injEq] at eq
      rw [handoff,handoff,eq.1,eq.2]

/-- Use d extra beats on the expiring trace before handing it over
as the next writing surface. The other trace keeps its marks. -/
def drain (h : H) : Nat → H
  | 0 => h
  | i+1 => spend (drain h i)

theorem drain_size (h : H) (i : Nat) : size (drain h i) = size h - i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [drain,spend_size,ih]; omega

def rest (p : Pages) (h : H) (d : Nat) : Pages :=
  let out := pass p h
  ⟨out.previous, drain out.next d⟩

def blank : Pages := ⟨[],[]⟩

theorem rest_counts (p : Pages) (h : H) (d : Nat) :
    counts (rest p h d) =
      (size p.next + size h, size p.previous - (size h + d)) := by
  have e := handoff p h
  simp only [counts,Prod.mk.injEq] at e
  simp only [counts,rest,drain_size,e.1,e.2,Nat.sub_sub]

/-- Compare with running the same episode on two blank pages. A late
pause cannot unwrite residue already mixed into the fresh record. -/
theorem timely (p : Pages) (h : H) (d : Nat) :
    Same pass reads (rest p h d) (pass blank h) ↔
      size p.next = 0 ∧ size p.previous ≤ size h + d := by
  rw [two_pages,rest_counts,handoff,show size blank.next = 0 by rfl,
    show size blank.previous = 0 by rfl,Prod.mk.injEq]
  omega

/-- If the two inputs to the writer can be probed independently, every
pair of magnitudes is already reachable from blank in two episodes. -/
theorem reachable (r s : Nat) :
    ∃ a b, counts (pass (pass blank a) b) = (r,s) := by
  obtain ⟨a,ha⟩ := sizes (s+r)
  obtain ⟨b,hb⟩ := sizes r
  have e : counts (pass blank a) = (s+r,0) := by
    rw [handoff,ha,show size blank.next = 0 by rfl,show size blank.previous = 0 by rfl]
    simp
  simp only [counts,Prod.mk.injEq] at e
  refine ⟨a,b,?_⟩
  rw [handoff,e.1,e.2,hb,Prod.mk.injEq]
  omega

end Organizing.Ports.Drafts
