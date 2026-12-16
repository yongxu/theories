import Margins

/-! A message has two possible meanings. Both transmissions must
meet the same deadline and hand on the specified balance. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

def CanTell (h g : H) (n : Nat) :=
  ∃ xs ys : List Bool, xs.length = n ∧ ys.length = n ∧
    outside (walk h xs) = outside g ∧ outside (walk h ys) = outside g ∧
    path h xs ≠ path h ys

/-- The two approaches to zero visit the same live unit. -/
def Meet (h g : H) := ∃ b, lastOld h = some b ∧ lastOld g = some b

def Room (h g : H) (n : Nat) :=
  n%2 = (size h+size g)%2 ∧
    (size h+size g < n ∨ (size h+size g = n ∧ Meet h g))

theorem shared (h g : H) (p : Option Bool) (on : p ≠ none)
    (x : Fixed h (size h) p) (y : Fixed g (size g) p) : Meet h g := by
  have a := x.2 rfl on
  have b := y.2 rfl on
  unfold Meet
  rcases l : lastOld h with _|u <;> rcases r : lastOld g with _|v <;>
    simp [l,r] at a b ⊢ <;> simp_all

/-- Allow every active word. In particular, a sender may have
selected it while watching the whole intervening history. -/
theorem necessary (h g : H) (n : Nat) (ok : CanTell h g n) : Room h g n := by
  obtain ⟨xs,ys,l,r,x,y,ne⟩ := ok
  constructor
  · have parity := (OneLook.range h false xs).2
    have endSize : size (walk h xs) = size g := by rw [size,x]; rfl
    unfold walk at endSize
    omega
  by_cases long : size h+size g < n
  · exact .inl long
  right
  let i := min n (size h)
  let j := n-i
  have sum : n = i+j := by unfold j i; omega
  have a : i ≤ size h := Nat.min_le_right ..
  have b : j ≤ size g := by unfold j i; omega
  obtain ⟨p,pp,hp,gp,_⟩ := frame h g xs i j (l.trans sum) a b x
  obtain ⟨q,qq,hq,gq,_⟩ := frame h g ys i j (r.trans sum) a b y
  have different : p ≠ q := by intro eq; rw [pp,qq,eq] at ne; contradiction
  have start : i = size h := by
    by_cases early : i < size h
    · exact (different ((hp.1 early).trans (hq.1 early).symm)).elim
    · omega
  have finish : j = size g := by
    by_cases early : j < size g
    · exact (different ((gp.1 early).trans (gq.1 early).symm)).elim
    · omega
  refine ⟨by omega,?_⟩
  rw [start] at hp hq
  rw [finish] at gp gq
  by_cases on : p = none
  · exact shared h g q (fun eq => different (on.trans eq.symm)) hq gq
  · exact shared h g p on hp gp

/-- A two-beat distinction at one shared point, with the same
prefix and suffix in the two transmissions. -/
def Local (h g : H) (n : Nat) :=
  ∃ u v : List Bool, u.length + 2 + v.length = n ∧
    size (walk h u) ≤ 1 ∧ outside (walk (walk h u) v) = outside g

theorem local_message (h g : H) (n : Nat) (ok : Local h g n) : CanTell h g n := by
  obtain ⟨u,v,len,room,finish⟩ := ok
  have ends (b : Bool) : outside (walk h (u++(b::b::v))) = outside g := by
    rw [walk_append,walk_cons,walk_cons]
    exact (eq_walk (OneLook.double _ _) v).trans finish
  refine ⟨u++(true::true::v),u++(false::false::v),?_,?_,ends _,ends _,?_⟩
  · simp; omega
  · simp; omega
  · intro same
    rw [path_append,path_append,path_cons,path_cons,path_cons,path_cons] at same
    have e := List.append_cancel_left same
    exact ((binary_iff _).mpr room) (List.cons.inj (List.cons.inj e).2).1

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
