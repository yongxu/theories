import Potential
import FiniteLog

/-! Every separated subadditive integer timetable is the exact port
clock of a homogeneous copying experiment. The site (x,j) is a j-step
buffer at x. Each output may consult only one predecessor. -/
namespace Relay.Travel
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] (D : Travel G)

def Separated := ∀ x, D.ticks x = 0 → x = 0

abbrev Stock (G : Type*) := G × ℕ → Bool

def panel (G : Type*) : Survey (Stock G) (G × ℕ) Bool := ⟨id⟩

def socket (i : G × ℕ) : Port (panel G) where
  site := i
  holds b v := v = b
  possible b := ⟨fun _ => b,rfl⟩
  distinct _ h k := Bool.false_ne_true (h.symm.trans k)

def floorPort (x : G) (_ : Unit) := socket (x,0)

omit [AddCommGroup G] in
theorem isolated (i : G × ℕ) : (socket i).isolated := by
  let y : Stock G := fun j => if j = i then true else false
  refine ⟨fun _ => false,y,⟨?_,fun j n => (if_neg n).symm⟩,rfl,?_⟩
  · change false ≠ y i
    simp [y]
  · exact if_pos rfl

def Edge (i j : G × ℕ) := D.ticks (j.1-i.1) + j.2 ≤ i.2 + 1

def wiring : Lab (Stock G) := fun f => ∀ j, ∃ i, D.Edge i j ∧ ∀ x, f x j = x i

theorem finite : (panel G).FiniteQueries D.wiring := by
  intro f a j
  obtain ⟨i,_,k⟩ := a j
  exact ⟨{i},fun x y s => (k x).trans ((s _ (Finset.mem_singleton_self _)).trans (k y).symm)⟩

theorem explained : (panel G).Explained D.wiring := Survey.local_trace Survey.array D.finite

theorem reflects {i j : G × ℕ} (p : (panel G).Direct D.wiring i j) : D.Edge i j := by
  obtain ⟨f,a,x,y,edit,neq⟩ := p
  obtain ⟨k,d,e⟩ := a j
  by_cases h : k = i
  · exact h ▸ d
  · exact (neq ((e x).trans ((edit.2 k h).trans (e y).symm))).elim

theorem send {i j : G × ℕ} (p : D.Edge i j) : Delivers D.wiring 1 (socket i) (socket j) := by
  let f (x : Stock G) := fun k => if k = j then x i else x k
  have a : D.wiring f := by
    intro k
    by_cases eq : k = j
    · subst k; exact ⟨_,p,fun x => if_pos rfl⟩
    · exact ⟨k,by simp [Edge,D.idle],fun x => if_neg eq⟩
  exact ⟨f,Run.single a,fun _ _ h => (if_pos rfl).trans h⟩

def perm (z : G) : Stock G ≃ Stock G where
  toFun x j := x (j.1-z,j.2)
  invFun x j := x (z+j.1,j.2)
  left_inv x := by ext j; simp
  right_inv x := by ext j; simp

def shift (z : G) : Rename D.wiring where
  move := perm z
  allowed := by
    intro f a j
    obtain ⟨i,d,e⟩ := a (j.1-z,j.2)
    refine ⟨(z+i.1,i.2),?_,fun x => e ((perm z).symm x)⟩
    simp only [Edge] at d ⊢
    rw [show j.1 - (z+i.1) = j.1-z-i.1 by abel]
    exact d

theorem fill (x : G) (m : ℕ) :
    Delivers D.wiring m (socket (x,0)) (socket (x,m)) := by
  induction m with
  | zero => exact .stay _ _
  | succ m h => exact h.serial (D.send (by simp [Edge,D.idle]))

theorem planned (sep : D.Separated) (x : G) :
    Delivers D.wiring (D.ticks x) (socket (0,0)) (socket (x,0)) := by
  cases h : D.ticks x with
  | zero => rw [sep x h]; exact .stay _ _
  | succ m => exact (D.fill 0 m).serial (D.send (by simp [Edge,h]))

def realize (sep : D.Separated) : Medium D.wiring floorPort where
  ref := ()
  shift z := by
    refine ⟨D.shift z,fun x _ b w => ?_⟩
    change w (x,0) = b ↔ w (z+x-z,0) = b
    simp
  reach x := ⟨_,D.planned sep x⟩
  change _ _ := ⟨0,.stay _ _⟩

theorem cost {j : G × ℕ} {n : ℕ} (p : (panel G).Via D.wiring n (0,0) j) :
    D.ticks j.1 + j.2 ≤ n := by
  generalize h : ((0,0) : G × ℕ) = i at p
  induction p with
  | stay => rw [← h]; simp [D.idle]
  | wait _ ih => exact (ih h).trans (Nat.le_succ _)
  | @next n i j k _ t ih =>
    have d := D.reflects t
    have u := D.join (k.1-j.1) j.1
    rw [sub_add_cancel] at u
    unfold Edge at d
    specialize ih h
    omega

theorem realizes (sep : D.Separated) (x : G) : (D.realize sep).clock.ticks x = D.ticks x := by
  refine le_antisymm ((duration_le _).mpr (D.planned sep x)) ?_
  have d := (fastest ((D.realize sep).reach x)).via D.explained (isolated _)
  exact D.cost d

end
end Relay.Travel
