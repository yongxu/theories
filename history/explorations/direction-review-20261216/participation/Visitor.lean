import Outing
import Succession

/-! The size of the smallest obstruction need not be two, or even bounded.
    Derive the obstruction from the actual appointment problem. -/
set_option autoImplicit false
namespace Participation.Visitor
open Dao.Core.Observation Meeting

variable {P J M : Type}

theorem chain {v : P → J → Prop} {a b c : P}
    (left : Can v a b) (right : Can v b c) : Can v a c := by
  apply cuts.mpr
  intro side ne
  by_cases h : side a = side b
  · exact cuts.mp right side (fun eq => ne (h.trans eq))
  · exact cuts.mp left side h

/-- Members keep the old visits. Nobody has yet visited the newcomer's home. -/
def join (f : J → J) (d : J) : Option J → Option J
  | none => some d
  | some i => some (f i)

theorem lift {f : J → J} {i j : J} (d : J) (r : Follows f i j) :
    Follows (join f d) (some i) (some j) := by
  induction r with
  | start => exact .start
  | next _ ih => exact ih.next

def connects (f : J → J) (b lost d : J) :=
  Can (lose (visits (join f d)) (some lost)) none (some b)

theorem visitorIff {f : J → J} (circle : OneOrbit f) (b lost d : J) :
    connects f b lost d ↔ d ≠ lost := by
  constructor
  · intro can e
    subst d
    apply split (v := lose (visits (join f lost)) (some lost))
      (a := none) (b := some b) Option.isSome (by simp) _ can
    have same (i j : Option J) (h : lose (visits (join f lost)) (some lost) i j) :
        i.isSome = j.isSome := by
      rcases h with ⟨rfl|rfl,ne⟩
      · rfl
      · cases i with
        | none => exact (ne rfl).elim
        | some _ => rfl
    rintro j ⟨i,k,a,c,ne⟩
    exact ne ((same i j a).trans (same k j c).symm)
  · intro ne
    have keep : some d ≠ some lost := fun h => ne (Option.some.inj h)
    have reach : Protected (join f d) (some d) (some b) :=
      protectedIff.mpr ⟨lift d (circle d b),lift d (circle b d)⟩
    exact chain (viaRoute (Route.here.forward (j := some d) ⟨Or.inr rfl,keep⟩
      ⟨Or.inl rfl,keep⟩)) (reach (some lost))

/-- The newcomer has to act before seeing the erasure. Losing any one
    possibility from the set of candidates supplies a common action. -/
theorem oneDecision {f : J → J} (circle : OneOrbit f) (b : J) (B : J → Prop) :
    (∃ d, ∀ lost, B lost → connects f b lost d) ↔ ∃ site, ¬ B site := by
  constructor
  · rintro ⟨d,h⟩
    exact ⟨d,fun hd => (visitorIff circle b d d).mp (h d hd) rfl⟩
  · rintro ⟨site,no⟩
    exact ⟨site,fun l bl => (visitorIff circle b l site).mpr fun eq => no (eq.symm ▸ bl)⟩

theorem actionReport {f : J → J} (circle : OneOrbit f) (b : J) (report : J → M) :
    Response.Shared (fun _ => True) report (connects f b) ↔
      ∀ msg, ∃ site, report site ≠ msg := by
  refine (GeneralInquiry.sharedIff (fun _ => True) report (connects f b)).trans ?_
  refine forall_congr' fun msg => ?_
  simpa only [true_implies] using oneDecision circle b (fun s => report s = msg)

/-- A nonconstant report suffices, even when neither of its answers
    identifies which site was erased. -/
theorem nonconstant {f : J → J} (circle : OneOrbit f) (b : J) (report : J → M) :
    Response.Shared (fun _ => True) report (connects f b) ↔
      ∃ i j, report i ≠ report j := by
  rw [actionReport circle b]
  constructor
  · intro h
    obtain ⟨i,ne⟩ := h (report b)
    exact ⟨i,b,ne⟩
  · rintro ⟨i,j,ne⟩ msg
    by_cases h : report i = msg
    · exact ⟨j,fun eq => ne (h.trans eq.symm)⟩
    · exact ⟨i,h⟩

theorem evenPairs {f : J → J} (circle : OneOrbit f) (b : J)
    (three : ∀ i j : J, ∃ d, d ≠ i ∧ d ≠ j) :
    (∀ i j, ∃ d, connects f b i d ∧ connects f b j d) ∧
    ¬ ∃ d, ∀ lost, connects f b lost d := by
  constructor
  · intro i j
    obtain ⟨d,x,y⟩ := three i j
    exact ⟨d,(visitorIff circle b i d).mpr x,(visitorIff circle b j d).mpr y⟩
  · rintro ⟨d,h⟩
    exact (visitorIff circle b d d).mp (h d) rfl

/- Now give the visitor no information but allow a member to reroute.
    Insert the newcomer immediately after one designated member. -/
variable [DecidableEq J]
def welcome (f : J → J) (s : J) : Option J → Option J
  | none => some (f s)
  | some i => if i = s then none else some (f i)

theorem includeMembers {f : J → J} (s : J) {i j : J} (r : Follows f i j) :
    Follows (welcome f s) (some i) (some j) := by
  induction r with
  | start => exact .start
  | @next j r ih =>
    by_cases e : j = s
    · subst j
      have h : Follows (welcome f s) (some i) none := by simpa [welcome] using ih.next
      exact h.next
    · simpa [welcome,e] using ih.next

theorem welcomeWorks {f : J → J} (circle : OneOrbit f) (s : J) :
    Robust (visits (welcome f s)) := by
  apply orbitSuffices
  have enter (i : J) : Follows (welcome f s) (some i) none := by
    simpa [welcome] using (includeMembers s (circle i s)).next
  intro a b
  cases a with
  | none =>
    cases b with
    | none => exact .start
    | some j =>
      have first : Follows (welcome f s) none (some (f s)) := .next .start
      exact first.trans (includeMembers s (circle (f s) j))
  | some i =>
    cases b with
    | none => exact enter i
    | some j => exact includeMembers s (circle i j)

end Participation.Visitor
