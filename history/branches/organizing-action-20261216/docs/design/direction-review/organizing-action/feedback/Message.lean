import MessageBound

/-! Recover the exact range by constructing a common route with
room for a single doubled sign. The other actions need not encode
anything. The start and end balances here are fixed in advance. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

theorem approach (h : H) (n : Nat) (le : n ≤ size h) :
    ∃ xs : List Bool, xs.length = n ∧ walk h xs = drain h n := by
  induction n generalizing h with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ n ih =>
    obtain ⟨b,read⟩ := start_sign h
    have on := read (by omega)
    have act : hit h (!b) = spend h := by rw [spend,on]; rfl
    obtain ⟨xs,len,ends⟩ := ih (spend h) (by rw [spend_size]; omega)
    exact ⟨(!b)::xs,by rw [List.length_cons,len],by rw [walk_cons,act,ends,drain_succ]⟩

theorem approach_unit {h : H} {b : Bool} (live : lastOld h = some b) :
    0 < size h ∧ ∃ xs : List Bool, xs.length = size h-1 ∧
      outside (walk h xs) = if b then 1 else -1 := by
  unfold lastOld at live
  have mag := drain_size h (size h-1)
  have on : port (drain h (size h-1)) ≠ none := by rw [live]; simp
  rw [Ne,silent] at on
  obtain ⟨xs,len,hit⟩ := approach h (size h-1) (by omega)
  refine ⟨by omega,xs,len,?_⟩
  rw [hit]
  have a : size (drain h (size h-1)) = 1 := by omega
  rw [size] at a
  rw [read_outside] at live
  rcases show outside (drain h (size h-1)) = 1 ∨ outside (drain h (size h-1)) = -1 by
      omega with pos|neg
  · rw [pos] at live ⊢; cases b <;> first | rfl | contradiction
  · rw [neg] at live ⊢; cases b <;> first | rfl | contradiction

theorem construct (h g : H) (n : Nat) (room : Room h g n) : Local h g n := by
  obtain ⟨parity,slack|⟨tight,⟨b,x,y⟩⟩⟩ := room
  · obtain ⟨u,nu,su⟩ := (OneLook.reach h false (n-size g-2)).mpr ⟨by omega,by omega⟩
    obtain ⟨v,nv,sv⟩ := (OneLook.reach g false (size g)).mpr ⟨Nat.le_refl _,rfl⟩
    have meet : outside (walk h u) = outside (walk g v) := by
      unfold size at su sv
      unfold walk; omega
    exact ⟨u,v.reverse,by rw [List.length_reverse]; omega,by unfold walk; rw [su]; decide,
      (eq_walk meet _).trans (reverse_walk _ _)⟩
  · obtain ⟨p,u,nu,su⟩ := approach_unit x
    obtain ⟨q,v,nv,sv⟩ := approach_unit y
    exact ⟨u,v.reverse,by rw [List.length_reverse]; omega,
      by rw [size,su]; cases b <;> decide,
      (eq_walk (su.trans sv.symm) _).trans (reverse_walk _ _)⟩

theorem exact (h g : H) (n : Nat) : CanTell h g n ↔ Room h g n :=
  ⟨necessary h g n,fun e => local_message h g n (construct h g n e)⟩

/-- Every positive answer already has a witness with a single
location at which the two transmissions part and reunite. -/
theorem local_iff (h g : H) (n : Nat) : CanTell h g n ↔ Local h g n :=
  ⟨fun ok => construct h g n (necessary h g n ok),local_message h g n⟩

theorem self_meet (h : H) : Meet h h ↔ 0 < size h := by
  rw [Meet]
  constructor
  · rintro ⟨_,a,_⟩; exact (approach_unit a).1
  · intro pos
    have on : lastOld h ≠ none := by rw [lastOld,Ne,silent,drain_size]; omega
    obtain ⟨b,a⟩ := Option.ne_none_iff_exists'.mp on
    exact ⟨b,a,a⟩

/-- Leave the receiver with exactly its original balance. -/
theorem restored (h : H) (n : Nat) :
    CanTell h h n ↔ n%2 = 0 ∧ 2*max 1 (size h) ≤ n := by
  rw [exact,Room,self_meet]
  omega

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
