import Message

/-! A fixed writer and reader for every initial balance in a
bounded interval. Neither receives a report of the balance. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

def Uniform (m n : Nat) (write : Bool → List Bool) :=
  (∀ b, (write b).length = n) ∧
  (∀ h, size h ≤ m → ∀ b, outside (walk h (write b)) = outside h) ∧
  ∃ read : Log → Bool, ∀ h, size h ≤ m → ∀ b, read (path h (write b)) = b

def alternate (b : Bool) : Nat → List Bool
  | 0 => []
  | n+1 => b :: alternate (!b) n

def reflect (m : Nat) (b : Bool) := alternate b m ++ (alternate b m).reverse

theorem length_out (b : Bool) (m : Nat) : (alternate b m).length = m := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih => rw [alternate,List.length_cons,ih]

theorem returns (m : Nat) (b : Bool) (h : H) :
    (reflect m b).length = 2*m ∧ outside (walk h (reflect m b)) = outside h := by
  rw [reflect,List.length_append,List.length_reverse,length_out,walk_append,reverse_walk]
  omega

def orient (m : Nat) (x : Int) := if m%2 = 0 then x else -x
def moveBy (b : Bool) (m : Nat) : Int := if b then m else -(m:Int)

theorem outward (h : H) (m : Nat) (b : Bool) :
    outside (walk h (alternate b m)) = orient m (outside h + moveBy b m) := by
  induction m generalizing b h with
  | zero => cases b <;> simp [moveBy,orient,alternate,walk,OneLook.sendWord]
  | succ m ih =>
    rw [alternate,walk_cons,ih,hit_outside]
    unfold orient moveBy
    cases b <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true] <;>
      split <;> split <;> omega

def facing (m : Nat) (v : Option Bool) := if m%2 = 0 then v else v.map (!·)

theorem face (m : Nat) (x : Int) : facing m (sign (orient m x)) = sign x := by
  unfold orient facing
  split
  · rfl
  · unfold sign; repeat' first | omega | split | rfl

def interpret (initial center : Option Bool) :=
  if initial = some false then decide (center ≠ some false)
  else decide (center = some true)

theorem interpret_signs (m : Nat) (pos : 0 < m) (y : Int) (small : y.natAbs ≤ m) (b : Bool) :
    interpret (sign y) (sign (y+moveBy b m)) = b := by
  unfold interpret sign moveBy
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
    repeat' first | omega | contradiction | split | rfl | decide

theorem front_size (h : H) (xs : List Bool) : (front h xs).length = xs.length := by
  induction xs generalizing h with
  | nil => rfl
  | cons b xs ih => rw [front,List.length_cons,List.length_cons,ih]

theorem head (h : H) (xs : List Bool) : (path h xs).head? = some (port h) := by
  cases xs <;> rfl

def readAt (m : Nat) (xs : Log) :=
  interpret (xs.head?.getD none) (facing m ((xs.drop m).head?.getD none))

theorem known_bound (m : Nat) (pos : 0 < m) : Uniform m (2*m) (reflect m) := by
  refine ⟨fun b => (returns m b []).1,fun h _ b => (returns m b h).2,readAt m,?_⟩
  intro h low b
  have length : (front h (alternate b m)).length = m := by rw [front_size,length_out]
  rw [readAt,head,Option.getD_some,reflect,path_append,List.drop_append,length,
    List.drop_eq_nil_of_le (by omega),List.nil_append,Nat.sub_self,List.drop_zero,
    head,Option.getD_some,read_outside,read_outside,outward,face]
  exact interpret_signs m pos _ low b

theorem on_each {m n : Nat} {write : Bool → List Bool} (ok : Uniform m n write)
    (h : H) (le : size h ≤ m) : CanTell h h n := by
  obtain ⟨len,endAt,read,readAll⟩ := ok
  refine ⟨write true,write false,len _,len _,endAt _ le _,endAt _ le _,?_⟩
  intro eq
  have no := readAll h le true
  rw [eq,readAll h le false] at no
  contradiction

theorem budget {m n : Nat} {write : Bool → List Bool} (ok : Uniform m n write) :
    n%2 = 0 ∧ 2*max 1 m ≤ n := by
  obtain ⟨h,len⟩ := sizes m
  have bound := (restored h n).mp (on_each ok h (by omega))
  rwa [len] at bound

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
