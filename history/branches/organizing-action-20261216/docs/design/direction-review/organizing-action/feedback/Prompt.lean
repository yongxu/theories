import Backlog

/-! Is there ANY safe way to start before a repeat, including a
reader with unlimited memory? Real queues supply both completions. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival

theorem fill (b : Bool) (xs : List Bool) (waiting : listen (some (!b)) xs = none) :
    ∃ n tail, xs ++ tail = pairs b n := by
  cases xs with
  | nil => exact ⟨0,[],rfl⟩
  | cons a ys =>
    have same : a = b := by
      cases a <;> cases b <;> first | rfl | contradiction
    subst a
    cases ys with
    | nil => exact ⟨1,[!b],rfl⟩
    | cons c xs =>
      have next : c = !b := by
        cases c <;> cases b <;> first | rfl | contradiction
      subst c
      have rest : listen (some (!b)) xs = none := by cases b <;> exact waiting
      obtain ⟨n,t,e⟩ := fill b xs rest
      exact ⟨n+1,t,by simp [pairs,e]⟩

theorem alternating (xs : List Bool) (waiting : listen none xs = none) :
    ∃ b n tail, xs ++ tail = pairs b n := by
  cases xs with
  | nil => exact ⟨false,0,[],rfl⟩
  | cons b xs => exact ⟨b,fill b (b::xs) (by cases b <;> exact waiting)⟩

theorem cleared_first (w : Work) (b : Bool) (n : Nat) (d : H) :
    (path (queue w b n) (2*n) d).filterMap id =
      pairs b n ++ [wire d] ++ List.replicate (count w) (wire d) := by
  have s : size (queue w b n).desk.ear = 2*n := by
    rw [size,accumulated]; split <;> omega
  have first : 0 < size (queue w b n).desk.ear → port (queue w b n).desk.ear = some b := by
    intro pos
    rw [read_outside,accumulated]
    cases b <;> unfold sign <;> repeat' first | contradiction | omega | split | rfl
  rw [available,Window.early,s,Nat.min_self,complete _ _ _ _ s first]

def Possible (w : Work) (xs : List Bool) (b : Bool) :=
  ∃ (q : Window w) (i : Nat) (d : H) (tail : List Bool), wire d = b ∧ (path q i d).filterMap id = xs ++ tail

/-- Even full early service, the same job sizes and a queue of ordinary
prior work suffice to keep both answers possible before the repeat. -/
theorem can_still_be (w : Work) (xs : List Bool) (waiting : listen none xs = none)
    (d : H) :
    ∃ b n tail, (path (queue w b n) (2*n) d).filterMap id = xs ++ tail := by
  obtain ⟨b,n,t,e⟩ := alternating xs waiting
  refine ⟨b,n,t ++ [wire d] ++ List.replicate (count w) (wire d),?_⟩
  rw [cleared_first,← e]
  simp [List.append_assoc]

/-- A first repeat is the earliest sufficient evidence wherever this
experiment is possible. An impossible history need not have an answer. -/
theorem prompt (w : Work) (enough : 2 ≤ count w) (xs : List Bool) :
    listen none xs = none ↔ ∀ b, Possible w xs b := by
  constructor
  · intro waiting b
    obtain ⟨d,_,e⟩ := realizable 0 b
    obtain ⟨c,n,t,g⟩ := can_still_be w xs waiting d
    exact ⟨queue w c n,2*n,d,t,e,g⟩
  · intro both
    cases e : listen none xs with
    | none => rfl
    | some b =>
      obtain ⟨q,i,d,t,k,x⟩ := both (!b)
      have agree := determined enough q i d
      rw [x,latch _ _ _ _ e,k] at agree
      cases b <;> contradiction

end Organizing.Ports.Drafts.Feedback.Arrival
