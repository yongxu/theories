import HearZero

/-! Charge every query on the actual run. The path obtained by
answering "live" to every query need not have been possible. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

def cost (h : H) : Plan → Nat
  | .done => 0
  | .put b p => cost (hit h b) p
  | .ask p q => (if port h = none then cost h p else cost h q) + 1

def fixedWord : Plan → List Bool
  | .done => []
  | .put b p => b :: fixedWord p
  | .ask _ q => fixedWord q

/-- In order, the starts detected by queries on the path
where every previous query has been answered "live". -/
def asks : Plan → List Int
  | .done => []
  | .put b p => (asks p).map (back b)
  | .ask _ q => 0 :: asks q

theorem backwards (h : H) (b : Bool) (xs : List Int) :
    outside h ∈ xs.map (back b) ↔ outside (hit h b) ∈ xs := by
  rw [List.mem_map]
  constructor
  · rintro ⟨z,inList,eq⟩
    rw [hit_outside,← eq]
    rwa [show -(back b z + if b then 1 else -1) = z by unfold back unit; omega]
  · intro yes
    exact ⟨_,yes,by rw [hit_outside]; unfold back unit; omega⟩

theorem execute (h : H) (p : Plan) (miss : outside h ∉ asks p) :
    run h p = fixedWord p := by
  induction p generalizing h with
  | done => rfl
  | put b p ih =>
    rw [run,fixedWord,ih _ (fun x => miss ((backwards h b _).mpr x))]
  | ask p q _ ih =>
    have live : port h ≠ none := by
      rw [Ne,read_outside,sign_none]
      exact fun z => miss (List.mem_cons.mpr (Or.inl z))
    rw [run,if_neg live,fixedWord,ih h (fun x => miss (List.mem_cons.mpr (Or.inr x)))]

theorem pay_first (h : H) (p : Plan) (i : Nat) (miss : outside h ∉ (asks p).take i) :
    min i (asks p).length ≤ cost h p := by
  induction p generalizing h i with
  | done => simp [asks]
  | put b p ih =>
    rw [asks,← List.map_take] at miss
    rw [asks,List.length_map,cost]
    exact ih _ _ (fun x => miss ((backwards h b _).mpr x))
  | ask p q _ ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [asks,List.take_succ_cons,List.mem_cons] at miss
      have live : port h ≠ none := by rw [Ne,read_outside,sign_none]; exact fun z => miss (.inl z)
      have paid := ih h i (fun x => miss (.inr x))
      rw [asks,List.length_cons,cost,if_neg live]; omega

def Affordable (m q : Nat) (p : Plan) := ∀ h, size h ≤ m → cost h p ≤ q

/-- For q<m, among starts 0 through m, one evades even the
first q+1 proposed tests. Its actual bill establishes the bound. -/
theorem realized (m q : Nat) (p : Plan) (few : q < m) (cheap : Affordable m q p) :
    (asks p).length ≤ q ∧ ∃ h, size h ≤ m ∧ run h p = fixedWord p := by
  have gap : ∃ i : Nat, i ≤ m ∧ (i : Int) ∉ (asks p).take (q+1) := by
    by_cases ex : ∃ i : Nat, i ≤ m ∧ (i : Int) ∉ (asks p).take (q+1)
    · exact ex
    have many := count_places ((asks p).take (q+1)) 0 (m+1) (by
      intro i _ hi
      by_cases yes : (i : Int) ∈ (asks p).take (q+1)
      · exact yes
      · exact (ex ⟨i,by omega,yes⟩).elim)
    rw [List.length_take] at many; omega
  obtain ⟨i,small,no⟩ := gap
  obtain ⟨h,net,w⟩ := realizable i false
  have y : outside h = i := by simp [outside,net,w]
  have sm : size h ≤ m := by rw [size,y]; omega
  rw [← y] at no
  have limit := cheap h sm
  have first := pay_first h p _ no
  have len : (asks p).length ≤ q := by omega
  rw [List.take_of_length_le (by omega)] at no
  exact ⟨len,h,sm,execute h p no⟩

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
