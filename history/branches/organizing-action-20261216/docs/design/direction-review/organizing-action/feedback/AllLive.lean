import OneClock

/-! With one clock, the path answering "live" might be impossible.
If so, every start in the entire interval was tested somewhere
along that path. The clock still has to allow that many questions. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

theorem complete_list (m : Nat) (p : Plan)
    (never : ¬ ∃ h, size h ≤ m ∧ run h p = fixedWord p) :
    2*m+1 ≤ (asks p).length := by
  let places := (asks p).map (fun i => i+(m:Int))
  have covers : ∀ i : Nat, 0 ≤ i → i < 0+(2*m+1) → (i : Int) ∈ places := by
    intro i _ hi
    obtain ⟨h,n,w⟩ := realizable ((i:Int)-m) false
    have eq : outside h = (i:Int)-m := by simp [outside,n,w]
    have small : size h ≤ m := by rw [size,eq]; omega
    have member : outside h ∈ asks p := by
      by_cases yes : outside h ∈ asks p
      · exact yes
      · exact (never ⟨h,small,execute h p yes⟩).elim
    exact List.mem_map.mpr ⟨outside h,member,by omega⟩
  have n := count_places places _ _ covers
  rwa [show places.length = (asks p).length by simp [places]] at n

theorem never_cost (m : Nat) (p : Plan) (pos : 0 < m)
    (never : ¬ ∃ h, size h ≤ m ∧ run h p = fixedWord p) :
    3*m ≤ (fixedWord p).length + (asks p).length := by
  obtain ⟨h,n,w⟩ := realizable m false
  have y : outside h = m := by simp [outside,n,w]
  have mag : size h = m := by rw [size,y]; omega
  have on : port h = some true := by rw [read_outside,y]; simp [sign,pos]
  let i := (run h p).length + (fixedWord p).length
  have differs : (run h p).take i ≠ (fixedWord p).take i := by
    rw [List.take_of_length_le (by unfold i; omega),List.take_of_length_le (by unfold i; omega)]
    exact fun eq => never ⟨h,by omega,eq⟩
  have away := (allowances _ _ _ on (parting h p i differs).2).1
  rw [List.length_take] at away
  have many := complete_list _ _ never
  omega

theorem serial_cost (m t : Nat) (p : Bool → Plan) (pos : 0 < m)
    (read : Reader) (fixed : Irrevocable read)
    (yes : ∀ h, size h ≤ m → ∀ b, read (voices h (run h (cut t (p b)))) = some b) :
    2*m+1 ≤ t ∧
    ((∀ h, size h ≤ m → ∀ b, outside (walk h (run h (cut t (p b)))) = outside h) → 3*m ≤ t) := by
  obtain ⟨b,no⟩ := exclude (m:=m) (k:=t) (p:=fun b => cut t (p b)) read fixed (by
    intro h sm b
    dsimp only
    rw [List.take_of_length_le (limited t (p b) h).2,yes h sm])
  have bound := (limited t (p b) []).1
  obtain ⟨early,late⟩ := spend_at pos no
  rw [List.take_of_length_le (by omega)] at early late
  refine ⟨by omega,?_⟩
  intro ret
  by_cases real : ∃ h, size h ≤ m ∧ run h (cut t (p b)) = fixedWord (cut t (p b))
  · obtain ⟨h,sm,eq⟩ := real
    have back := ret h sm b
    rw [eq] at back
    have same : size (walk h (fixedWord (cut t (p b)))) = size h := by rw [size,back]; rfl
    have even := (OneLook.range h false (fixedWord (cut t (p b)))).2
    unfold walk at same
    have price := late (fun g => same_return h g _ (by omega) back)
    omega
  · have paid := never_cost m _ pos real
    omega

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
