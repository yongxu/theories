import FixedPolicy

/-! Give every check and every emission one unit of time. A check
does not generate an extra sample at the listener. A visit can stop
after different numbers of emissions at different starting balances. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

def cut : Nat → Plan → Plan
  | 0,_ => .done
  | _+1,.done => .done
  | t+1,.put b p => .put b (cut t p)
  | t+1,.ask p q => .ask (cut t p) (cut t q)

def elapsed (h : H) (p : Plan) := (run h p).length + cost h p

theorem limited (t : Nat) (p : Plan) (h : H) :
    (fixedWord (cut t p)).length + (asks (cut t p)).length ≤ t ∧
    (run h (cut t p)).length ≤ t := by
  induction t generalizing h p with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ t ih =>
    cases p with
    | done => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    | put b p =>
      have bound := ih p (hit h b)
      rw [cut,fixedWord,asks,run,List.length_cons,List.length_map,List.length_cons]
      omega
    | ask p q =>
      have a := ih p h
      have b := ih q h
      rw [cut,fixedWord,asks,run,List.length_cons]
      split <;> omega

theorem prefix_cut (t : Nat) (h : H) (p : Plan) :
    ∃ xs, run h p = run h (cut t p) ++ xs := by
  induction t generalizing h p with
  | zero => exact ⟨_,rfl⟩
  | succ t ih =>
    cases p with
    | done => exact ⟨[],rfl⟩
    | put b p =>
      obtain ⟨xs,eq⟩ := ih (hit h b) p
      exact ⟨xs,by rw [cut,run,run,eq]; rfl⟩
    | ask p q =>
      rw [cut,run,run]
      split <;> apply ih

theorem have_time (t i : Nat) (h : H) (p : Plan) (room : i + cost h p ≤ t) :
    (run h (cut t p)).take i = (run h p).take i := by
  induction p generalizing t i h with
  | done => cases t <;> rfl
  | put b p ih =>
    rw [cost] at room
    cases i with
    | zero => rfl
    | succ i =>
      cases t with
      | zero => omega
      | succ t =>
        rw [cut,run,run,List.take_succ_cons,List.take_succ_cons,ih t i _ (by omega)]
  | ask p q a b =>
    rw [cost] at room
    cases t with
    | zero => omega
    | succ t =>
      rw [cut,run,run]
      by_cases z : port h = none
      · simp only [if_pos z] at room ⊢
        exact a t i h (by omega)
      · simp only [if_neg z] at room ⊢
        exact b t i h (by omega)

theorem finished (h : H) (p : Plan) (t : Nat) (byThen : elapsed h p ≤ t) :
    run h (cut t p) = run h p := by
  have eq := have_time t (run h p).length h p byThen
  obtain ⟨xs,len⟩ := prefix_cut t h p
  have short : (run h (cut t p)).length ≤ (run h p).length := by
    rw [len,List.length_append]; omega
  rwa [List.take_of_length_le short,List.take_length] at eq

def Serial (m a t : Nat) (p : Bool → Plan) :=
  a ≤ t ∧
  (∀ h, size h ≤ m → ∀ b, elapsed h (p b) ≤ t ∧ outside (walk h (run h (p b))) = outside h) ∧
  ∃ read : Reader, Irrevocable read ∧
    ∀ h, size h ≤ m → ∀ b, read (voices h (run h (cut a (p b)))) = some b

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
