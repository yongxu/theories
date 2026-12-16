import HearZero

/-! For a nonzero start the probing plan acts as though it had
known the distance to zero. It does not need a magnitude report. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

theorem into (h : H) (b : Bool) (on : port h = some (!b)) :
    size (hit h b)+1 = size h ∧
    (port (hit h b) ≠ none → port (hit h b) = some b) := by
  have pos := turn_size h b (!b) on
  have live : 0 < size h := by
    by_cases z : size h = 0
    · rw [(silent h).mpr z] at on; contradiction
    · omega
  rw [if_neg (by cases b <;> decide)] at pos
  refine ⟨by omega,?_⟩
  intro a
  have long : 1 < size h := by
    have ne := mt (silent _).mpr a
    omega
  unfold hit
  rw [invisible h long,on]; cases b <;> rfl

theorem live_prefix (h : H) (b : Bool) (N k : Nat) (on : port h = some b)
    (le : k ≤ 2*N) :
    (voices h ((reflect N b).take k)).length = k+1 ∧
    listen none (voices h ((reflect N b).take k)) = none ∧
    (voices h ((reflect N b).take k)).head? = some b := by
  have full_path := reflect_live h b N on
  obtain ⟨v,eq⟩ := extends_path h ((reflect N b).take k) ((reflect N b).drop k)
  rw [List.take_append_drop] at eq
  rw [eq] at full_path
  have live : none ∉ path h ((reflect N b).take k) :=
    fun x => full_path (List.mem_append_left _ x)
  obtain ⟨u,start⟩ := starts_live h b on ((reflect N b).take k)
  refine ⟨?_,alternating _ _ live,by rw [start]; rfl⟩
  rw [(entire ..).mpr live,List.length_take,(returns N b h).1]; omega

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
