import EarlyPairs

set_option autoImplicit false
namespace Concern.Reaction.Window

/-- Bound sites return to use after lag further rounds. The log is
    newest first. Only its first lag entries are read. -/
def load (lag : Nat) (used : List Nat) := (used.take lag).sum
def free (n lag : Nat) (used : List Nat) := n - load lag used

/-- How many free returns meet bound sites depends on which activities
    remained at the marking time. The old comparison supplies no input
    to the interaction. -/
structure Frame where
  pulses : Pulses
  back : Pulses → Nat

def hold (a : Frame) (u : Nat) (z : Pulses) := min u (a.back z)

def predicted (a : Frame) :=
  hold a (demand a.pulses) (leftOver a.pulses (demand a.pulses))

inductive Course (n lag : Nat) : List Nat → List Frame → List Pulses → Prop where
  | stop (prev) : Course n lag prev [] []
  | next {prev} {p : Frame} {u z xs zs} : Early (free n lag prev) p.pulses u z →
      Course n lag (hold p u z::prev) xs zs → Course n lag prev (p::xs) (z::zs)

/-- This condition uses *offered* pairs at every cut, not how many
    actually bound a site. It can be checked before replay. -/
def FitsWindows (n lag : Nat) (prev : List Nat) (xs : List Frame) :=
  ∀ head p tail, xs = head ++ p :: tail →
    demand p.pulses + load lag ((head.map predicted).reverse ++ prev) ≤ n

inductive OldAccess : List Frame → List Pulses → Prop where
  | nil : OldAccess [] []
  | cons {p : Frame} {z : Pulses} {xs : List Frame} {zs : List Pulses} :
      ((0 < z.l ↔ Left p.pulses) ∧ (0 < z.r ↔ Right p.pulses)) →
      OldAccess xs zs → OldAccess (p::xs) (z::zs)

variable {n lag : Nat} {prev : List Nat} {p : Frame} {xs : List Frame} {zs : List Pulses}

theorem windows_cons :
    FitsWindows n lag prev (p::xs) ↔
      demand p.pulses + load lag prev ≤ n ∧ FitsWindows n lag (predicted p::prev) xs := by
  constructor
  · intro all
    refine ⟨by simpa using all [] p xs rfl, ?_⟩
    intro head q tail eq
    simpa using all (p::head) q tail (by rw [eq]; rfl)
  · rintro ⟨first,rest⟩ head q tail eq
    cases head with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      simpa using first
    | cons i head =>
      simp only [List.cons_append,List.cons.injEq] at eq
      obtain ⟨rfl,eq⟩ := eq
      simpa using rest head q tail eq

theorem carry {u z} (live : load lag prev ≤ n)
    (run : Early (free n lag prev) p.pulses u z) : load lag (hold p u z::prev) ≤ n := by
  have bound := (production run).1
  have sub : load lag (hold p u z::prev) ≤ hold p u z + load lag prev := by
    cases lag with
    | zero => simp [load]
    | succ k =>
      simp only [load,List.take_succ_cons,List.sum_cons,List.take_add_one (l := prev),
        List.sum_append]
      omega
  unfold free at bound
  unfold hold at *
  omega

/-- Exact for arbitrary histories and any recovery lag, including zero.
    Demand may come from a previous round's outcome. This is a statement
    about the sequence that actually entered the local interactions. -/
theorem window_iff (live : load lag prev ≤ n) (run : Course n lag prev xs zs) :
    OldAccess xs zs ↔ FitsWindows n lag prev xs := by
  induction run with
  | stop =>
    constructor
    · intro _ head p tail impossible
      cases head <;> cases impossible
    · intro _
      exact .nil
  | @next prev p u z xs zs e _ ih =>
    have next := ih (carry live e)
    have actual := (production e).1
    have full : demand p.pulses ≤ free n lag prev → hold p u z = predicted p := by
      intro fits
      rw [(production e).2,actual,Nat.min_eq_right fits]
      rfl
    refine Iff.trans ?_ windows_cons.symm
    constructor
    · intro eq
      cases eq with
      | cons same later =>
        have bound := (access_iff e).1 same
        rw [full bound] at next
        exact ⟨by unfold free at bound; omega,next.1 later⟩
    · rintro ⟨bound,later⟩
      have enough : demand p.pulses ≤ free n lag prev := by unfold free; omega
      rw [full enough] at next
      exact .cons ((access_iff e).2 enough) (next.2 later)

end Concern.Reaction.Window
