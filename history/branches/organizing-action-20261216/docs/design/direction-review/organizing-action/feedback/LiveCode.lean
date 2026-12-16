import Fastest

/-! A reader told when to answer can ignore the silent beats.
It still does not know the initial magnitude. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

def voices (h : H) (xs : List Bool) := (path h xs).filterMap id

theorem voice_cons (h : H) (b : Bool) (xs : List Bool) :
    voices h (b::xs) = match port h with
      | none => voices (hit h b) xs
      | some a => a::voices (hit h b) xs := by
  rw [voices,path_cons]
  cases port h <;> rfl

theorem first_live (h : H) (b : Bool) (xs : List Bool) :
    (voices h (b::xs)).head? = some ((port h).getD (!b)) := by
  rw [voice_cons]
  cases a : port h with
  | some c => rfl
  | none =>
    have second : port (hit h b) = some (!b) := by
      rw [read_outside,sign_none] at a
      rw [read_outside,hit_outside,a]
      cases b <;> rfl
    cases xs with
    | nil => change ([port (hit h b)].filterMap id).head? = _; rw [second]; rfl
    | cons c xs => rw [voice_cons,second]; rfl

theorem gap (h : H) (b : Bool) (m : Nat) :
    none ∈ path h (alternate b m) ↔ size h ≤ m ∧ port h ≠ some b := by
  induction m generalizing h b with
  | zero =>
    change none ∈ [port h] ↔ _
    by_cases zero : port h = none
    · simp [zero,(silent _).mp zero]
    · have nz := mt (silent h).mpr zero
      simp [Ne.symm zero,nz]
  | succ m ih =>
    rw [alternate,path_cons,List.mem_cons,ih]
    simp only [size,read_outside,hit_outside]
    generalize outside h = y
    unfold sign
    cases b <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true] <;>
      repeat' first | omega | split | decide | contradiction | simp

theorem full_length (xs : Log) :
    (xs.filterMap id).length = xs.length ↔ none ∉ xs := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases a
    · have le := List.length_filterMap_le id xs
      simp; omega
    · simp [ih]

theorem full (h : H) (m : Nat) (b : Bool) (bound : size h ≤ m) :
    (voices h (reflect m b)).length = 2*m+1 ↔ port h = some b := by
  have len : (path h (reflect m b)).length = 2*m+1 := by
    rw [path,List.length_append,front_size,(returns m b h).1]; rfl
  rw [voices,← len,full_length,reflect,path_append,reverse_path h _ _ rfl,
    List.mem_append,List.mem_reverse,gap,and_iff_right bound]
  have sub : none ∈ front h (alternate b m) → port h ≠ some b := by
    intro x
    exact ((gap h b m).mp (List.mem_append_left _ x)).2
  by_cases a : port h = some b
  · simp [a]; exact fun x => sub x a
  · simp [a]

def readLive (m : Nat) (ys : List Bool) :=
  let first := ys.head?.getD false
  if ys.length = 2*m+1 then first else !first

theorem with_end (h : H) (m : Nat) (b : Bool) (bound : size h ≤ m) (pos : 0 < m) :
    readLive m (voices h (reflect m b)) = b := by
  have start : (voices h (reflect m b)).head? = some ((port h).getD (!b)) := by
    cases m with
    | zero => contradiction
    | succ m =>
      rw [reflect,alternate,List.cons_append,first_live]
  simp only [readLive,start,Option.getD_some,full h m b bound]
  rcases port h with _|(_|_) <;> cases b <;> rfl

def Readable (m : Nat) (encode : Bool → List Bool) :=
  ∃ read : Reader, Irrevocable read ∧
    ∀ h, size h ≤ m → ∀ b, read (voices h (encode b)) = some b

def WithoutEnd (m n : Nat) (encode : Bool → List Bool) :=
  (∀ b, (encode b).length = n) ∧
  (∀ h, size h ≤ m → ∀ b, outside (walk h (encode b)) = outside h) ∧
  Readable m encode

theorem weaker {m n : Nat} {encode : Bool → List Bool} (work : WithoutEnd m n encode) :
    Uniform m n encode := by
  obtain ⟨len,returns,read,_,ok⟩ := work
  refine ⟨len,returns,fun xs => (read (xs.filterMap id)).getD false,?_⟩
  intro h le b
  change (read (voices h (encode b))).getD false = _
  rw [ok h le b]; rfl

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
