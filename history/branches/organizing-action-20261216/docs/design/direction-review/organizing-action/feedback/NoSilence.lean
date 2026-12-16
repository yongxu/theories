import FirstSilence

/-! If the visible sign agrees, the first part of the visit
stays live. After an initial silence, the same indication comes
from a full alternation starting one pulse later. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

theorem stays_live (h : H) (xs : List Bool) (k : Nat) (live : none ∉ path h xs) :
    none ∉ path h (xs.take k) := by
  obtain ⟨v,eq⟩ := extends_path h (xs.take k) (xs.drop k)
  rw [List.take_append_drop] at eq
  rw [eq] at live
  exact fun x => live (List.mem_append_left _ x)

theorem no_gap (h : H) (b : Bool) (d e q : Nat)
    (on : port h = some b) (large : 1 < size h ∨ 0 < d+q) :
    none ∉ path h ((run h (flex d e b q)).take (2*d+q+1)) := by
  induction q generalizing h b with
  | zero =>
    by_cases pos : 0 < d
    · rw [flex,run_line,List.take_append_of_le_length (by rw [(paid _ _ h).1]; omega)]
      exact stays_live _ _ _ (agrees h b d on)
    · rw [show d=0 by omega,flex,run_line]
      have long : 1 < size h := by omega
      cases e with
      | zero =>
        change none ∉ [port h]
        simp [on]
      | succ =>
        change none ∉ [port h,port (hit h (!b))]
        unfold hit; rw [invisible h long,on]; simp
  | succ q ih =>
    have next := away h b on
    have up := turn_size h b b on
    rw [if_pos rfl] at up
    have live : 0 < size h := by
      by_cases z : size h = 0
      · rw [(silent h).mpr z] at on; contradiction
      · omega
    rw [live_step _ _ _ _ _ (by simp [on]),List.take_succ_cons,path_cons,on]
    by_cases blank : d+q+e = 0
    · rw [show d=0 by omega,show q=0 by omega,show e=0 by omega]
      change none ∉ [some b,port (hit h b),port (hit (hit h b) b)]
      have same : port (hit (hit h b) b) = some b := by
        rw [read_outside,OneLook.double,← read_outside,on]
      simp [same,next]
    · rw [List.take_append_of_le_length (by rw [(duration ..).1]; unfold beats; omega)]
      simp only [List.mem_cons,reduceCtorEq,false_or]
      exact ih _ _ next (.inl (by omega))

theorem answer_away (h : H) (b : Bool) (d e q : Nat) (on : port h = some b)
    (pos : 0 < d+q) :
    readBy (2*d+q) (voices h ((run h (flex d e b q)).take (2*d+q+1))) = some b := by
  have live := no_gap h b d e q on (.inr pos)
  have len := (entire ..).mpr live
  rw [List.length_take,(duration ..).1,beats] at len
  rw [late_answer _ _ (by omega) (alternating _ _ live)]
  obtain ⟨v,start⟩ := starts_live h _ on ((run h (flex d e b q)).take (2*d+q+1))
  rw [start]; rfl

theorem answer_from_zero (h : H) (b : Bool) (k N : Nat)
    (room : k+1 < 2*N) (z : port h = none) :
    readBy k (voices h ((reflect N (!b)).take (k+1))) = some b := by
  have y : outside h = 0 := by rw [read_outside,sign_none] at z; exact z
  have start : port (hit h (!b)) = some b := by
    rw [read_outside,hit_outside,y]; cases b <;> rfl
  cases N with
  | zero => omega
  | succ N =>
    have eq : reflect (N+1) (!b) = (!b)::(reflect N b ++ [!b]) := by simp [reflect,alternate]
    rw [eq,List.take_succ_cons,voice_cons,z]
    dsimp only
    rw [List.take_append_of_le_length (by rw [(returns _ _ h).1]; omega)]
    obtain ⟨len,no,first⟩ := live_prefix _ b N k start (by omega)
    rw [late_answer _ _ (by omega) no,first]; rfl

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
