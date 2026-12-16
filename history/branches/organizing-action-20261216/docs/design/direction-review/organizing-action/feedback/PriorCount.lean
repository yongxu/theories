import Commitment

/-! What does the writer need to know about earlier work if no
more evidence will arrive? Allow an arbitrary message about its cost. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival

theorem length_pairs (b : Bool) (n : Nat) : (pairs b n).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pairs,ih]; omega

theorem more (b : Bool) (n k : Nat) :
    pairs b (n+k) = pairs b n ++ pairs b k := by
  induction n with
  | zero => simp [pairs]
  | succ n ih => rw [Nat.succ_add,pairs,pairs,ih]; rfl

/-- Pulse r + 1 carries the answer, whether or not another pulse follows. -/
theorem at_amount (h : H) (j : Nat) (d : H) (n : Nat) (amount : size h = 2*n)
    (le : j ≤ size h) (low : size h ≤ j+1) :
    ∃ b tail, live h j d = pairs b n ++ wire d :: tail := by
  obtain ⟨b,start⟩ := start_sign h
  by_cases fin : j = 2*n
  · exact ⟨b,[],fin.symm ▸ complete h d b n amount start⟩
  cases n with
  | zero => omega
  | succ n =>
    have t := remaining h d b n amount (start (by omega))
    rw [show j = 2*n+1 by omega,t]
    split
    next eq => exact ⟨b,[!b],by rw [eq,grow b (n+1)]⟩
    next => exact ⟨b,[],rfl⟩

def takePulse (i : Nat) : Reader := fun xs => xs[i]?

theorem waits (i : Nat) : Irrevocable (takePulse i) := by
  intro xs ys b eq
  have lt : i < xs.length := by
    apply Classical.byContradiction
    intro ng
    have ge : xs.length ≤ i := by omega
    simp [takePulse,List.getElem?_eq_none ge] at eq
  unfold takePulse
  rw [List.getElem?_append_left lt]
  exact eq

theorem known (h : H) (j : Nat) (d : H) (n : Nat) (amount : size h = 2*n)
    (le : j ≤ size h) (low : size h ≤ j+1) :
    takePulse (2*n) (live h j d) = some (wire d) := by
  obtain ⟨b,tail,word⟩ := at_amount h j d n amount le low
  rw [takePulse,word,List.getElem?_append_right (by simp [length_pairs]),length_pairs,Nat.sub_self]
  rfl

def WithNotice {T : Type} (P : Nat → Prop) (tell : Nat → T) (full : Bool) :=
  ∃ f : T → Reader, (∀ t, Irrevocable (f t)) ∧ ∀ (n : Nat), P n →
    ∀ h j d, size h = 2*n → j ≤ size h → size h ≤ j+1 → (full = true → j = size h) →
      f (tell n) (live h j d) = some (wire d)

theorem old_word (n : Nat) (d : H) :
    ∃ h, size h = 2*n ∧ live h (2*n) d = pairs false n ++ [wire d] := by
  obtain ⟨h,eq⟩ := realize (-(2*(n:Int)))
  have amount : size h = 2*n := by rw [size,eq]; omega
  refine ⟨h,amount,complete _ _ _ _ amount ?_⟩
  intro pos
  rw [read_outside,eq]
  unfold sign
  repeat' first | omega | split | rfl

theorem shorter (n m : Nat) (lt : n < m) :
    ∃ tail, pairs false m ++ [true] = (pairs false n ++ [false]) ++ tail := by
  have k : m = n + ((m-n-1)+1) := by omega
  exact ⟨true :: (pairs false (m-n-1) ++ [true]), by
    rw [show pairs false m = _ from congrArg (pairs false) k,more,pairs]
    simp⟩

/-- In particular a fixed beginning and only a bound on the cost cannot
supply a stopping test when the bound admits two distinct even costs. -/
theorem notice_iff {T : Type} (P : Nat → Prop) (tell : Nat → T) (full : Bool) :
    WithNotice P tell full ↔ ∀ n m, P n → P m → tell n = tell m → n = m := by
  constructor
  · rintro ⟨f,stable,works⟩
    have bad (n m : Nat) (pn : P n) (pm : P m) (same : tell n = tell m) (lt : n < m) :
        False := by
      obtain ⟨h,s,x⟩ := old_word n []
      obtain ⟨g,t,y⟩ := old_word m [quiet]
      have a := works n pn h (2*n) [] s (by omega) (by omega) (by intro; omega)
      have b := works m pm g (2*m) [quiet] t (by omega) (by omega) (by intro; omega)
      obtain ⟨tail,e⟩ := shorter n m lt
      rw [x,show wire [] = false by rfl,same] at a
      rw [y,show wire [quiet] = true by rfl,e,stable _ _ _ _ a] at b
      contradiction
    intro n m pn pm same
    have a : ¬ n < m := bad n m pn pm same
    have b : ¬ m < n := bad m n pm pn same.symm
    omega
  · intro inj
    classical
    let code : T → Nat := fun t =>
        if p : ∃ n, P n ∧ tell n = t then p.choose else 0
    refine ⟨fun t => takePulse (2*code t),fun _ => waits _,?_⟩
    intro n pn h j d amount le low _
    have p : ∃ a, P a ∧ tell a = tell n := ⟨n,pn,rfl⟩
    have e : code (tell n) = n := by
      simp only [code,dif_pos p]
      exact inj _ _ p.choose_spec.1 pn p.choose_spec.2
    dsimp only
    rw [e]
    exact known _ _ _ _ amount le low

end Organizing.Ports.Drafts.Feedback.Arrival
