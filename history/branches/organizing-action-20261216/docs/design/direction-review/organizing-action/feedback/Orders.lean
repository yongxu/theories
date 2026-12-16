import Coupled

/-! Which pulse words can actually occur? Keep the very same
visibility condition and remove every externally marked silent beat. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival

def live (h : H) (j : Nat) (d : H) : List Bool :=
  (whole h j d).filterMap id

def pairs (b : Bool) : Nat → List Bool
  | 0 => []
  | n+1 => b :: (!b) :: pairs b n

theorem grow (b : Bool) (n : Nat) :
    pairs b (n+1) = pairs b n ++ [b,!b] := by
  induction n with
  | zero => rfl
  | succ i ih =>
    change b :: (!b) :: pairs b (i+1) = b :: (!b) :: (pairs b i ++ [b,!b])
    rw [ih]

theorem train (h : H) (b : Bool) (n : Nat) (le : 2*n ≤ size h)
    (start : 0 < size h → port h = some b) :
    (repairs h (2*n)).filterMap id = pairs b n ∧
    (2*n < size h → port (drain h (2*n)) = some b) := by
  induction n generalizing h with
  | zero => exact ⟨rfl,start⟩
  | succ n ih =>
    have a := start (by omega)
    have c : port (spend h) = some (!b) := by rw [spend_port _ (by omega),a]; rfl
    have f : size (spend (spend h)) = size h - 2 := by rw [spend_size,spend_size]; omega
    have t := ih (spend (spend h)) (by omega) (fun pos => by
      rw [spend_port _ (by rw [spend_size]; omega),c]; simp)
    rw [Nat.mul_succ,repairs,repairs,drain_succ,drain_succ,a,c,pairs]
    exact ⟨congrArg (fun xs => b :: (!b) :: xs) t.1,fun pos => t.2 (by omega)⟩

theorem final_repair (h : H) (m : Nat) :
    repairs h (m+1) = repairs h m ++ [port (drain h m)] := by
  induction m generalizing h with
  | zero => rfl
  | succ m ih =>
    rw [repairs,ih,drain_succ]
    rfl

theorem released (h d : H) (z : size h = 0) :
    (reports h d).filterMap id = [wire d] := by
  rw [short_report h d (by omega),smallLog,if_pos (by unfold size at z; omega)]
  rfl

theorem complete (h d : H) (b : Bool) (n : Nat) (amount : size h = 2*n)
    (start : 0 < size h → port h = some b) :
    live h (2*n) d = pairs b n ++ [wire d] := by
  rw [live,whole,List.filterMap_append,(train h b n (by omega) start).1,
    released _ _ (by rw [drain_size]; omega)]

theorem remaining (h d : H) (b : Bool) (n : Nat) (amount : size h = 2*(n+1))
    (start : port h = some b) :
    live h (2*n+1) d = if wire d = b then pairs b (n+2) else pairs b (n+1) ++ [wire d] := by
  have t := train h b n (by omega) (fun _ => start)
  have a := t.2 (by omega)
  have s : port (drain h (2*n+1)) = some (!b) := by
    rw [drain,spend_port _ (by rw [drain_size]; omega),a]; rfl
  have unit : size (drain h (2*n+1)) = 1 := by rw [drain_size]; omega
  have tail : (reports (drain h (2*n+1)) d).filterMap id =
      if wire d = b then [!b,b,!b] else [!b,!b] := by
    rw [short_report _ _ (by omega)]
    rw [read_outside] at s
    unfold size at unit
    generalize outside (drain h (2*n+1)) = x at *
    rcases show x = 1 ∨ x = -1 by omega with e|e <;> subst x <;> cases b <;>
      cases wire d <;> first | rfl | contradiction
  rw [live,whole,List.filterMap_append,final_repair,a,List.filterMap_append,t.1,tail,
    grow b (n+1),grow b n]
  cases b <;> cases wire d <;> simp [List.append_assoc]

theorem start_sign (h : H) : ∃ b, 0 < size h → port h = some b := by
  cases g : port h with
  | none => rw [silent] at g; exact ⟨false,by intro; omega⟩
  | some b => exact ⟨b,fun _ => rfl⟩

/-- An odd length ends with the answer. Even length has at least
two alternating pairs and the answer is the first sign. -/
theorem shape (h : H) (j : Nat) (d : H) (even : size h % 2 = 0)
    (le : j ≤ size h) (low : size h ≤ j+1) :
    (∃ b n, live h j d = pairs b n ++ [wire d]) ∨
    (∃ n, live h j d = pairs (wire d) (n+2)) := by
  obtain ⟨b,start⟩ := start_sign h
  by_cases fin : size h = j
  · left
    refine ⟨b,j/2,?_⟩
    have e := complete h d b (j/2) (by omega) start
    rw [show 2*(j/2) = j by omega] at e
    exact e
  · have e := remaining h d b (j/2) (by omega) (start (by omega))
    rw [show 2*(j/2)+1 = j by omega] at e
    split at e
    next k => exact .inr ⟨j/2,by rw [k]; exact e⟩
    next => exact .inl ⟨b,j/2+1,e⟩

/-- The range of old workloads affects the maximum prefix length.
Every even cost up to L−V is reachable on this single work family. -/
theorem reachable (w : Work) (n : Nat) (le : 2*n ≤ size w.u - size w.v) (a : Bool) :
    let q := round (2*n) a a w.u w.v (openDesk w.u)
    outside q.ear = orient a (2*(n:Int)) ∧ size q.ear = 2*n ∧
      size q.pages.previous = size w.u ∧ size q.pages.next = 0 := by
  have ready := (opening w.positive).1
  have e := again ready w.short (2*n) a a
  have v : outside (round (2*n) a a w.u w.v (openDesk w.u)).ear = orient a (2*(n:Int)) := by
    rw [balance ready w.positive w.inner w.short,Nat.min_eq_left le]
    simp [residue,swing,show 2*n%2 = 0 by omega]
  refine ⟨v,?_,e.1,e.2.1⟩
  dsimp only
  rw [size,v]
  cases a <;> simp [orient] <;> omega

end Organizing.Ports.Drafts.Feedback.Arrival
