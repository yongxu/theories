import Disturbance
import Limited

/-! Allow one new event on the work trace per beat. A decision on
the current reading already permits the first event on that beat. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival

theorem wave_split (a : Bool) (i n : Nat) (le : i ≤ n) :
    ∃ tail, wave a n = wave a i ++ tail ∧ tail.length = n-i := by
  induction n with
  | zero =>
    have z : i = 0 := by omega
    subst i; exact ⟨[],rfl,rfl⟩
  | succ n ih =>
    by_cases eq : i = n+1
    · subst i; exact ⟨[],by simp,by simp⟩
    obtain ⟨xs,e,s⟩ := ih (by omega)
    refine ⟨xs ++ [if n%2 = 0 then none else some a],?_,?_⟩
    · rw [wave,e,List.append_assoc]
    · rw [List.length_append,s,List.length_cons,List.length_nil]; omega

theorem ending (w : Work) (a : Bool) :
    wave a (beats w) = wave a (beats w-2) ++ [some a,none] := by
  have odd := w.odd
  have inner : size w.v ≠ 0 := mt (silent _).mpr (by rw [w.inner]; simp)
  let k := beats w-2
  have e : beats w = (k+1)+1 := by unfold k beats; omega
  have p : k%2 = 1 := by unfold k beats; omega
  change wave a (beats w) = wave a k ++ _
  conv => lhs; rw [e,wave,wave]
  rw [if_neg (by omega),if_pos (by omega),List.append_assoc]
  rfl

abbrev Log := List (Option Bool)

def HasTime (f : Reader) (L : Nat) (xs : Log) (a : Bool) :=
  ∃ front rest, xs = front ++ rest ∧ L ≤ rest.length+1 ∧
    f (front.filterMap id) = some a

theorem by_cut (f : Reader) (fixed : Irrevocable f) (a : Bool) (x y : Log) :
    HasTime f (y.length+1) (x ++ y) a ↔ f (x.filterMap id) = some a := by
  refine ⟨?_,fun e => ⟨x,y,rfl,Nat.le_refl _,e⟩⟩
  rintro ⟨u,v,e,le,h⟩
  have n := congrArg List.length e
  simp only [List.length_append] at n
  have seen := congrArg (List.take x.length) e
  rw [List.take_append_of_le_length (Nat.le_refl _),List.take_length,
    List.take_append,List.take_of_length_le (by omega)] at seen
  rw [seen,List.filterMap_append]
  exact fixed _ _ _ h

variable {w : Work}

theorem latest (q : Window w) (i : Nat) (d : H) (f : Reader) (fixed : Irrevocable f) :
    HasTime f (size w.u) (path q i d) (wire d) ↔
    f (live q.desk.ear (q.early i) d ++ List.replicate (size w.v) (wire d)) = some (wire d) := by
  have odd := w.odd
  obtain ⟨ys,sep,n⟩ := wave_split (wire d) (2*size w.v+1) (beats w) (by unfold beats; omega)
  have e : size w.u = ys.length+1 := by rw [n]; unfold beats; omega
  rw [path,timeline _ _ (q.resumed i d).1,sep,← List.append_assoc,e,by_cut _ fixed,
    List.filterMap_append,live_wave,show (2*size w.v+1)/2 = size w.v by omega]
  rfl

def WaitsForCertainty (w : Work) :=
  ∃ f : Reader, Irrevocable f ∧ ∀ (q : Window w) i d,
    HasTime f (size w.u) (path q i d) (wire d)

/-- The lower bound only needs three queues. Each is already in the
readable range at the visit. The future evidence is real joint work. -/
theorem too_late {f : Reader} (fixed : Irrevocable f)
    (short : size w.v = 1)
    (a : HasTime f (size w.u) (path (backlog w 1) 1 []) (wire []))
    (b : HasTime f (size w.u) (path (backlog w 2) 4 [quiet]) (wire [quiet]))
    (c : HasTime f (size w.u) (path (backlog w 3) 6 [quiet]) (wire [quiet])) : False := by
  have eq (n j : Nat) (d : H) (h : H) (amount : outside h = -(2*(n:Int))) (le : j ≤ 2*n) :
      live (backlog w n).desk.ear ((backlog w n).early j) d = live h j d := by
    have sig := before_use w n j d h amount le
    rw [available] at sig
    exact List.append_cancel_right sig
  rw [latest _ _ _ _ fixed,short,eq _ _ _ (List.replicate 2 (single false))
    (by decide) (by decide)] at a
  rw [latest _ _ _ _ fixed,short,eq _ _ _ (List.replicate 4 (single false))
    (by decide) (by decide)] at b
  rw [latest _ _ _ _ fixed,short,eq _ _ _ (List.replicate 6 (single false))
    (by decide) (by decide)] at c
  exact ambiguous f fixed [false] (by decide) a [true] [true] b c

theorem time_to_wait (q : Window w) (i : Nat) (d : H) (le : 2 ≤ size w.v) :
    HasTime (listen none) (size w.u) (path q i d) (wire d) := by
  rw [latest _ _ _ _ (latch _),show size w.v = 2+(size w.v-2) by omega,
    ← List.replicate_append_replicate,← List.append_assoc]
  exact latch none _ _ _ (reopen _ _ (Nat.min_le_right ..) d)

theorem start_iff (w : Work) : WaitsForCertainty w ↔ 2 ≤ size w.v := by
  constructor
  · rintro ⟨f,fixed,works⟩
    have pos : size w.v ≠ 0 := mt (silent _).mpr (by rw [w.inner]; simp)
    by_cases le : 2 ≤ size w.v
    · exact le
    exact (too_late (w := w) fixed (by omega) (works _ _ _) (works _ _ _) (works _ _ _)).elim
  · intro le
    refine ⟨listen none,latch _,?_⟩
    intro q i d
    exact time_to_wait _ _ _ le

/-- A different supply of prior information removes the obstruction
even at V = 1. The timing and count assumptions both matter. -/
theorem small_queue (q : Window w) (i : Nat) (d : H) (short : size w.v = 1)
    (even : size q.desk.ear % 2 = 0) (cap : size q.desk.ear ≤ 4)
    (low : size q.desk.ear ≤ i+1) :
    HasTime (limited none 4) (size w.u) (path q i d) (wire d) := by
  rw [latest _ _ _ _ (fixes _ _),short]
  exact fifth _ _ _ even (Nat.min_le_right ..) (by unfold Window.early; omega) cap

end Organizing.Ports.Drafts.Feedback.Arrival
