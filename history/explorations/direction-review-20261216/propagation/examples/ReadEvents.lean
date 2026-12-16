import PulseTotals

/-! Interpret the actual reception symbols. Both is a
single event, with one red return included in the block. -/
namespace Radar.Radiation.Signal.Memory

inductive Reception where
  | red
  | blue
  | both
deriving DecidableEq, Repr

variable {Z : Type*}

def react (a : Device Z) (v : Z) : Reception → Z
  | .red => a.red v
  | .blue => a.blue v
  | .both => a.both v

def block (n : ℕ) (tie : Bool) : List Reception :=
  if tie then List.replicate (n-1) .red ++ [.both]
  else List.replicate n .red ++ [.blue]

def events (k : ℕ → ℕ) (tie : ℕ → Bool) : ℕ → List Reception
  | 0 => []
  | i+1 => events k tie i ++ block (k i) (tie i)

def listen (a : Device Z) (k : ℕ → ℕ) (tie : ℕ → Bool) (n : ℕ) :=
  (events k tie n).foldl (react a) a.init

theorem reds (a : Device Z) (v : Z) (n : ℕ) :
    (List.replicate n .red).foldl (react a) v = a.red^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ',List.foldl_append,ih,Function.iterate_succ_apply']
    rfl

theorem reaction (a : Device Z) (k : ℕ → ℕ) (tie : ℕ → Bool) (n : ℕ) :
    let v := listen a k tie n
    listen a k tie (n+1) = if tie n then a.both (a.red^[k n-1] v)
      else a.blue (a.red^[k n] v) := by
  unfold listen
  rw [events,List.foldl_append,block]
  split_ifs <;> rw [List.foldl_append,reds] <;> rfl

theorem no_ties (a : Device Z) (k : ℕ → ℕ) (n : ℕ) :
    listen a k (fun _ => false) n = readThrough a k n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [reaction,Bool.false_eq_true,if_false,readThrough,ih]

theorem as_counted {k : ℕ → ℕ} {tie : ℕ → Bool} {n : ℕ}
    (h : ∀ j < n, tie j → 0 < k j) :
    listen recorder k tie n = readThrough recorder k n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have i := ih (fun j l => h _ (Nat.lt_succ_of_lt l))
    rw [reaction,readThrough,i]
    split_ifs with t
    · rw [from_tie,← Function.iterate_succ_apply' recorder.red,
        show (k n - 1).succ = k n by have := h _ (Nat.lt_succ_self _) t; omega]
    rfl

theorem before_blue (v : Logbook) (n : ℕ) :
    recorder.result (recorder.red^[n] v) = recorder.result v := by
  rw [red_count]
  rfl

end Radar.Radiation.Signal.Memory
