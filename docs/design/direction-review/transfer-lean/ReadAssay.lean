import DelayEffect

/-!
# Executable decision from signed observations

Results in order: a fixed interpretation by means, a fixed interpretation
by polarity. The input protocol supplies a known trained margin and
records equality as well as the two strict signs. The decoder never
reads the wiring, retained bypass, or size of a test response.
-/
set_option autoImplicit false
namespace ReadAssay

open Concern.Reaction Concern.Reaction.OldUse GateReading FlightUse AssaySize ProbeCount FlightCount
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w v : Nat} {h k : Memory S} {r s t : Round edge x y}
  {rs : List (Round edge x y)}

def sign (z : Int) : Ordering :=
  if 0 < z then .gt else if z < 0 then .lt else .eq

def orient (n : Int) (up down : Bool) :=
  if 0 ≤ n then (up,down) else (down,up)

def decode (n : Int) : List Ordering → Bool × Bool
  | [a] => orient n (a == .gt) (a == .lt)
  | [a,b] => orient n (a != .lt) (b != .gt)
  | _ => (false,false)

def expected (v : Nat) (n b : Int) :=
  if n.natAbs < v then []
  else if v = 1 ∨ (v = 2 ∧ n % 2 = 0) then [sign b]
  else [sign (b - v),sign (b + v)]

/-- An integer allocation with the same readings, when one exists.
This is an arithmetic witness, not an estimate of the hidden split. -/
def sample (v : Nat) (n : Int) : List Ordering → Int
  | [.lt] | [.lt,.lt] => (n - v - 2)/2
  | [.gt] | [.gt,.gt] => (n + v + 2)/2
  | [.lt,.eq] => (n - v)/2
  | [.eq,.gt] => (n + v)/2
  | _ => n/2

def report (v : Nat) (n : Int) (xs : List Ordering) :=
  if 0 < v ∧ expected v n (2 * sample v n xs - n) = xs then some (decode n xs) else none

theorem represents (pos : 0 < v) (n a : Int) :
    let xs := expected v n (2*a-n)
    expected v n (2 * sample v n xs - n) = xs := by
  have lt (x : Int) (h : x < 0) : sign x = .lt := by
    simp [sign,h,show ¬ 0 < x by omega]
  have gt (x : Int) (h : 0 < x) : sign x = .gt := by simp [sign,h]
  have eq (x : Int) (h : x = 0) : sign x = .eq := by simp [sign,h]
  dsimp only [expected]
  split
  · rfl
  · split
    · by_cases p : 0 < 2*a-n
      · rw [gt _ p,sample,gt _ (by omega)]
      by_cases m : 2*a-n < 0
      · rw [lt _ m,sample,lt _ (by omega)]
      rw [eq (2*a-n) (by omega),sample,eq _ (by omega)] <;> decide
    · by_cases p : 0 < 2*a-n-v
      · rw [gt _ p,gt (2*a-n+v) (by omega),sample,gt _ (by omega),gt _ (by omega)]
      by_cases e : 2*a-n-v = 0
      · rw [eq _ e,gt (2*a-n+v) (by omega),sample,eq _ (by omega),gt _ (by omega)]
      rw [lt (2*a-n-v) (by omega)]
      by_cases m : 2*a-n+v < 0
      · rw [lt _ m,sample,lt _ (by omega),lt _ (by omega)]
      by_cases t : 2*a-n+v = 0
      · rw [eq _ t,sample,lt _ (by omega),eq _ (by omega)]
      rw [gt (2*a-n+v) (by omega),sample,lt _ (by omega),gt _ (by omega)] <;> decide

theorem accepted (v : Nat) (n : Int) (xs : List Ordering) :
    (∃ p, report v n xs = some p) ↔ 0 < v ∧ ∃ a : Int, expected v n (2*a-n) = xs := by
  unfold report
  constructor
  · rintro ⟨p,h⟩
    split at h
    · rename_i ok
      exact ⟨ok.1,_,ok.2⟩
    · contradiction
  · rintro ⟨pos,a,rfl⟩
    exact ⟨_,if_pos ⟨pos,represents pos n a⟩⟩

theorem signs (z : Int) :
    ((sign z == .gt) = true ↔ 0 < z) ∧ ((sign z == .lt) = true ↔ z < 0) ∧
    ((sign z != .lt) = true ↔ 0 ≤ z) ∧ ((sign z != .gt) = true ↔ z ≤ 0) := by
  unfold sign
  split
  · simp; omega
  · split <;> simp <;> omega

theorem readSigns (pos : 0 < v) (n a : Int) :
    let b := 2*a-n
    let p := decode n (expected v n b)
    (p.1 = true ↔ CanExplain v n b) ∧ (p.2 = true ↔ CanExplain v n (-b)) := by
  intro b p
  unfold p b expected
  split
  · simp only [decode,CanExplain,Bool.false_eq_true,false_iff]
    omega
  · split <;> rw [decode] <;> unfold orient <;> split <;>
      simp only [CanExplain,(signs _).1,(signs _).2.1,(signs _).2.2.1,(signs _).2.2.2] <;> omega

def observe (f : Split x y) (o : S) (v : Nat) (h : Memory S) (q : Query edge x y) :=
  sign (diff (wire f quiet h (supply v o q.1) q.2 true))

theorem measured (one : FirstOnly o life r) (two : SecondOnly o life s)
    (f : Split x y) (v : Nat) (h : Memory S) :
    (plan v (diff (read x y h)) r s).map (observe f o v h) =
      expected v (diff (read x y h)) (2 * diff (f.outside h) - diff (read x y h)) := by
  have hi : diff (supply v o r) = v := by simp [supply,one.1.1,one.2,diff]
  have lo : diff (supply v o s) = -(v : Int) := by simp [supply,two.1.1,two.2,diff]; omega
  have z : diff (supply v o (both r s)) = 0 := by simp [supply,both,one.1.1,two.1.1,diff]
  unfold plan expected
  split
  · rfl
  · split <;> simp only [List.map_cons,List.map_nil,observe,readout,if_true,score,hi,lo,z,
      Int.sub_zero,Int.sub_neg]

theorem correct (one : FirstOnly o life r) (two : SecondOnly o life s)
    (f : Split x y) (pos : 0 < v) (h : Memory S) :
    let n := diff (read x y h)
    let xs := (plan v n r s).map (observe f o v h)
    ∃ p, report v n xs = some p ∧ (p.1 = true ↔ supported edge o v f h means) ∧
      (p.2 = true ↔ supported edge o v f h polarity) := by
  intro n xs
  unfold xs n
  rw [measured one two,(splitIff one two v f h).1,(splitIff one two v f h).2]
  exact ⟨_,if_pos ⟨pos,represents pos _ _⟩,readSigns pos _ _⟩

/-- The training and probe strengths may differ. A post-training
reading uses a frozen memory. Count is optimal even against a test
that observes both placements, though only one is needed. -/
theorem run (ne : x ≠ y) (one : FirstOnly o life r) (two : SecondOnly o life s)
    (f : Split x y) (pos : 0 < v) (done : HistoryWith (wiredAt f w o) o life rs [] h) :
    let n := total w o life rs
    let qs := plan v n r s
    let xs := qs.map (observe f o v h)
    (∀ k, budget edge o x y v h k ↔ qs.length ≤ k) ∧
    ∃ p, report v n xs = some p ∧ (p.1 = true ↔ supported edge o v f h means) ∧
      (p.2 = true ↔ supported edge o v f h polarity) := by
  rw [← formed _ ne done]
  exact ⟨fun k => by rw [ProbeCount.exact one two pos,ProbeCount.length],
    correct one two f pos h⟩

#guard report 0 4 [] == none
#guard report 1 1 [] == none
#guard report 2 1 [] == some (false,false)
#guard report 2 2 [.gt] == some (true,false)
#guard report 2 (-2) [.gt] == some (false,true)
#guard report 2 2 [.eq] == some (false,false)
#guard report 2 3 [.lt,.gt] == some (false,false)
#guard report 3 3 [.eq,.gt] == some (true,false)
#guard report 3 3 [.lt,.eq] == some (false,true)
#guard report 3 3 [.eq,.eq] == none
#guard report 2 3 [.eq,.gt] == none
#guard report 1 1 [.eq] == none

#print axioms represents
#print axioms accepted
#print axioms signs
#print axioms readSigns
#print axioms measured
#print axioms correct
#print axioms run

end ReadAssay
