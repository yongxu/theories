import KeepJustTheBirths
import Becoming.SeedReach

/-! Replace any number of invisible attempts by a condition on the
initial outside alone. The old least-invariant theorem supplies the
upper bound. The converse will build the contacts one by one. -/
namespace Composite.Ties.Return.Interval
open Finset Generative Becoming.SeedReachProcesses
variable {H : Type*} [Group H] [DecidableEq H]

def unseenMoves (f : Call H) (n : Nat) : Process (Scene H) (Call H) where
  step s g t := t = act s g ∧ atRange t f n = atRange s f n

/-- A static binary closure. Each newly included operation must
lie outside the set of queried members m. -/
def CanForm (m u : State H) (x : H) :=
  ∀ P : H → Prop, (∀ a ∈ u, P a) →
    (∀ a b, P a → P b → a*b ≠ b*a → a*b ∉ m → P (a*b)) → P x

variable {s t : Scene H} {f g : Call H} {n : Nat} {l : Script H} {x : H}

theorem steps_in_between :
    Trace (unseenMoves f n) s l t ↔ Unnoticed f n s l ∧ t = sceneAfter s l := by
  induction l generalizing s with
  | nil => rw [trace_nil_iff];exact ⟨fun h => ⟨trivial,h.symm⟩,fun p => p.2.symm⟩
  | cons g l ih =>
    rw [trace_cons_iff]
    constructor
    · rintro ⟨_,⟨rfl,m⟩,z⟩
      exact ⟨⟨m,(ih.mp z).1⟩,(ih.mp z).2⟩
    · rintro ⟨⟨m,v⟩,z⟩
      exact ⟨_,⟨rfl,m⟩,ih.mpr ⟨v,z⟩⟩

theorem from_earlier :
    FromSeed (unseenMoves f n) (· = s) t ↔ ∃ l, Unnoticed f n s l ∧ t = sceneAfter s l := by
  constructor
  · rintro ⟨_,rfl,l,y⟩;exact ⟨l,steps_in_between.mp y⟩
  · rintro ⟨l,y⟩;exact ⟨s,rfl,l,steps_in_between.mpr y⟩

theorem Unnoticed.derivable (a : Made s) (h : enabled s.here f.1 f.2)
    (u : Unnoticed f n s l) (z : x ∉ reach s f n) (v : x ∈ (sceneAfter s l).here) :
    CanForm (reach s f n) (outside s f n) x := by
  intro P base join
  let I (r : Scene H) := Made r ∧ atRange r f n = atRange s f n ∧
    ∀ p ∈ r.here, p ∉ reach s f n → P p
  have b : ∀ r, r = s → I r := by
    rintro _ rfl
    exact ⟨a,rfl,fun p k j => base _ (mem_sdiff.mpr ⟨k,j⟩)⟩
  have d : Becoming.Invariant (unseenMoves f n) I := by
    rintro r g _ ⟨rfl,q⟩ ⟨e,j,w⟩
    refine ⟨e.after g,q.trans j,?_⟩
    intro p y m
    by_cases b : p ∈ r.here
    · exact w _ b m
    obtain ⟨c,rfl⟩ := newly_seen b y
    have k := (unseen_fresh e (same_actors a e h j) c b).mp q
    rw [same_range a e h j,among,not_or] at k
    exact join _ _ (w _ c.1 k.1) (w _ c.2.1 k.2) c.2.2 m
  have r : FromSeed (unseenMoves f n) (· = s) (sceneAfter s l) :=
    from_earlier.mpr ⟨l,u,rfl⟩
  exact ((fromSeed_iff_invariant.mp r) I b d).2.2 x v z

end Composite.Ties.Return.Interval
