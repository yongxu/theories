import BusyWindow
import Strength

set_option autoImplicit false
namespace Concern.Reaction.Window
open OldUse

universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w n lag : Nat} {r : Round edge x y}
  {h k : Memory S}

/-- The public record and the recent numbers of occupied sites. No origin
    or content of an unrecorded return is stored in the second field. -/
structure State (S : Type u) where
  book : Memory S
  busy : List Nat

/-- A local mark can retain one timely return. A timely return which
    finds no mark travels on to the sites used in early cancellation. -/
def unbound (o : S) (life : Nat) (trip : Trip edge x) (left : Nat) : Nat :=
  if timely o life trip ∧ left = 0 then 1 else 0

theorem unbound_iff (trip : Trip edge x) (m : Nat) :
    unbound o life trip m = 1 ↔
      trip.stop = o ∧ m = 0 ∧ ∃ j, Back trip.back o life x trip.ticks j ∧ 0 < j := by
  by_cases arrived : trip.stop = o
  · have path := trip.home
    rw [arrived] at path
    rw [contact_iff path]; simp [unbound,timely,arrived,And.comm]
  · simp [unbound,timely,arrived]

def frame (o : S) (life w : Nat) (r : Round edge x y) (h : Memory S) : Frame where
  pulses := contest w o r h true
  back z := unbound o life r.first z.l + unbound o life r.second z.r

def save (o : S) (life : Nat) (trip : Trip edge x) (m : Nat) (h : Memory S) :=
  if 0 < m ∧ timely o life trip then ((),x)::h else h

theorem save_iff (trip : Trip edge x) (m : Nat) :
    k = save o life trip m h ↔
      (m = 0 ∧ k = h) ∨ (0 < m ∧ Write o life trip h k) := by
  cases m with
  | zero => simp [save]
  | succ m => simp [save,timely,writes_iff]

def capture (o : S) (life : Nat) (r : Round edge x y) (z : Pulses) (h : Memory S) :=
  save o life r.second z.r (save o life r.first z.l h)

/-- Complete production after the early pair reactions. Each free
    return can occupy at most one of the used sites. That site cannot
    take part in the next lag rounds. -/
def post (o : S) (life w : Nat) (r : Round edge x y) (s : State S)
    (u : Nat) (z : Pulses) : State S :=
  ⟨capture o life r z s.book, hold (frame o life w r s.book) u z :: s.busy⟩

def tick (n lag : Nat) (o : S) (life w : Nat) (s : State S) (r : Round edge x y) :=
  let p := contest w o r s.book true
  let u := min (free n lag s.busy) (demand p)
  post o life w r s u (leftOver p u)

/-- The closed form above follows from the local reactions. Both early
    pairings and the binding of returns to sites use the same Early law. -/
theorem tick_iff (s t : State S) :
    t = tick n lag o life w s r ↔
    ∃ u z v residual mid,
      Early (free n lag s.busy) (contest w o r s.book true) u z ∧
      Early u ⟨u,(frame o life w r s.book).back z⟩ v residual ∧
      (z.l = 0 ∧ mid = s.book ∨ 0 < z.l ∧ Write o life r.first s.book mid) ∧
      (z.r = 0 ∧ t.book = mid ∨ 0 < z.r ∧ Write o life r.second mid t.book) ∧
      t.busy = v :: s.busy := by
  constructor
  · intro eq
    subst t
    let p := contest w o r s.book true
    let u := min (free n lag s.busy) (demand p)
    let z := leftOver p u
    let v := hold (frame o life w r s.book) u z
    refine ⟨u,z,v,_,save o life r.first z.l s.book,early_iff.mpr ⟨rfl,rfl⟩,
      early_iff.mpr ⟨?_,rfl⟩,(save_iff ..).mp rfl,(save_iff ..).mp rfl,rfl⟩
    simp [v,hold,demand]
  · rintro ⟨u,z,v,_,mid,e,b,f,g,log⟩
    obtain ⟨hu,hz⟩ := production e
    obtain ⟨hv,_⟩ := production b
    have book := (save_iff ..).mpr g
    rw [(save_iff ..).mpr f] at book
    have cap : v = hold (frame o life w r s.book) u z := by
      simpa [hold,demand] using hv
    rw [cap] at log
    have eq : t = post o life w r s u z := by
      cases t
      simp only at book log; unfold post capture; rw [← book, ← log]
    rw [eq,hz,hu]
    rfl

/-- If all pairs can be cancelled early, the original selection of whose
    experience may be written is recovered, down to the literal record. -/
theorem old_step {z : Pulses} {u : Nat} {p : Nat}
    (e : Early p (contest w o r h true) u z)
    (fits : demand (contest w o r h true) ≤ p) :
    ∃ side, ActWith (contest w o) o life r h side (capture o life r z h) := by
  obtain ⟨l,rgt⟩ := (access_iff e).2 fits
  by_cases a : 0 < z.l
  · have b : z.r = 0 := by
      have notBoth : ¬ Both z := fun b => Nat.not_lt_of_le fits ((joint_mark e).1 b)
      unfold Both at notBoth
      omega
    refine ⟨_,.first (l.1 a) ?_⟩
    apply (writes_iff ..).2
    simp [capture,save,a,b,timely]
  · by_cases b : 0 < z.r
    · refine ⟨_,.second (rgt.1 b) ?_⟩
      apply (writes_iff ..).2
      simp [capture,save,a,b,timely]
    · have silent : diff (contest w o r h true) = 0 := by
        have noL : ¬ Left (contest w o r h true) := fun ha => a (l.2 ha)
        have noR : ¬ Right (contest w o r h true) := fun hb => b (rgt.2 hb)
        simp only [left_iff,right_iff] at noL noR
        omega
      have same : capture o life r z h = h := by simp [capture,save,a,b]
      rw [same]
      exact ⟨_,.silent ((silent_iff ..).2 silent)⟩

end Concern.Reaction.Window
