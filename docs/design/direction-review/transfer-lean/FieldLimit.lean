import FieldReturn
import Dao.Core.FiniteLog

/-!
# Which repetitions are informative?

Two distinct experiments with the very same equal-rank transport.
(1) Observe all earlier rows, for a fixed bottom boundary. Even the
inputs must have been changed at the first crossing.
(2) Supply finitely many west inputs to test an unknown bottom
boundary. Here every probe counts, including unchanged inputs.
-/

namespace FieldLimit

open Contact FieldReturn Dao.Core.FiniteLog

universe u
variable {G : Type u} [Group G]

def Central (d : G) := ∀ a, Commute d a

variable (s : Nat → G) (i : Nat)

def netOp := s (i+1) * s i

def moves (w : Nat → G) (j : Nat) := (grid s w).v (i+1) j ≠ (grid s w).v i j

def returns (w : Nat → G) (j : Nat) := (grid s w).v (i+2) j = (grid s w).v i j

theorem movesIff (w : Nat → G) (j : Nat) :
    moves s i w j ↔ ¬ Commute (s i) ((grid s w).v i j) := by
  unfold moves
  rw [crossing,ne_eq,fixed]

theorem returnsIff (w : Nat → G) (j : Nat) :
    returns s i w j ↔ Commute (netOp s i) ((grid s w).v i j) := by
  unfold returns
  rw [crossing,crossing,← compose,fixed]
  rfl

/-- A prefix includes every site of every earlier row, even if the
observer would in practice have no access to such a record. -/
def record (n : Nat) (w : Nat → G) (k j : Nat) : Option (G × G) :=
  if j < n then some ((grid s w).h k j,(grid s w).v k j) else none

def Active (w : Nat → G) := ∀ j, moves s i w j

def Always (w : Nat → G) := ∀ j, returns s i w j

def AdmitsReturn := ∃ a, ¬ Commute (s i) a ∧ Commute (netOp s i) a

theorem row (w v : Nat → G) (j : Nat) (same : w j = v j) (k : Nat) :
    (grid s w).v k j = (grid s v).v k j := by
  induction k with
  | zero => exact same
  | succ k ih => rw [crossing,crossing,ih]

/-- Extend any prefix by an arbitrary pattern of actual successes and
failures, always changing the input. Only the west boundary is varied. -/
theorem extend (good : AdmitsReturn s i) (bad : ¬ Central (netOp s i))
    (n : Nat) (w : Nat → G) (bits : Nat → Bool) :
    ∃ v, record s n v = record s n w ∧
      (∀ j, j < n → v j = w j) ∧
      ∀ j, n ≤ j → moves s i v j ∧ (returns s i v j ↔ bits j = true) := by
  obtain ⟨a,changed,ok⟩ := good
  obtain ⟨b,hb⟩ := not_forall.mp bad
  obtain ⟨c,changed',no⟩ := partner changed hb
  obtain ⟨t,targets⟩ := feed s i (fun j => if bits j then a else c)
  let v (j : Nat) := if j < n then w j else t j
  have same (j : Nat) (h : j < n) : v j = w j := if_pos h
  refine ⟨v,?_,same,?_⟩
  · funext k j
    unfold record
    split
    · rename_i h
      rw [horizontal,horizontal,row s v w j (same j h)]
    · rfl
  · intro j hj
    rw [movesIff,returnsIff,row s v t j (if_neg (Nat.not_lt.mpr hj)),targets]
    cases bits j
    · exact ⟨changed',fun e => (no e.symm).elim,fun e => Bool.noConfusion e⟩
    · exact ⟨changed,fun _ => rfl,fun _ => ok⟩

theorem splitIff (n : Nat) :
    PrefixSplit (record s) (Active s i) (Always s i) n ↔
      AdmitsReturn s i ∧ ¬ Central (netOp s i) := by
  constructor
  · rintro ⟨w,v,all,_,_,ok,bad⟩
    exact ⟨⟨_,(movesIff s i w 0).mp (all 0),(returnsIff s i w 0).mp (ok 0)⟩,
      fun central => bad fun j => (returnsIff s i v j).mpr (central _)⟩
  · rintro ⟨good,bad⟩
    obtain ⟨w,_,_,all⟩ := extend s i good bad 0 s (fun _ => true)
    obtain ⟨v,eq,same,fail⟩ := extend s i good bad n w (fun _ => false)
    refine ⟨w,v,fun j => (all j (Nat.zero_le _)).1,?_,eq.symm,
      fun j => (all j (Nat.zero_le _)).2.mpr rfl,?_⟩
    · intro j
      by_cases h : j < n
      · rw [movesIff,row s v w j (same j h)]
        exact (movesIff s i w j).mp (all j (Nat.zero_le _)).1
      · exact (fail j (Nat.le_of_not_lt h)).1
    · exact fun h => Bool.noConfusion ((fail n (Nat.le_refl n)).2.mp (h n))

theorem certIff (n : Nat) :
    ExactPrefixCert (record s) (Active s i) (Always s i) n ↔
      (AdmitsReturn s i → Central (netOp s i)) := by
  rw [exactRange (fun _ _ => Classical.byContradiction),splitIff]
  exact ⟨fun h e => Classical.byContradiction fun z => h ⟨e,z⟩,
    fun f pair => pair.2 (f pair.1)⟩

theorem missed (n : Nat) (good : AdmitsReturn s i) (bad : ¬ Central (netOp s i))
    (alarm : (Nat → Nat → Option (G × G)) → Bool)
    (sound : SoundAlarm (record s) (Active s i) (Always s i) n alarm) :
    ∃ w, Active s i w ∧ ¬ Always s i w ∧ alarm (record s n w) = false :=
  splitPassesBad ((splitIff s i n).mpr ⟨good,bad⟩) alarm sound

/-- Only the outer inputs occur in this condition. -/
def Separates (w : Nat → G) (n : Nat) :=
  ∀ d, (∀ j, j < n → Commute d (w j)) → Central d

theorem shift (g : G) {w : Nat → G} {n : Nat} (h : Separates w n) :
    Separates (fun j => carry g (w j)) n := by
  intro d all
  have c : Central (carry g⁻¹ d) := h _ (fun j hj =>
    (move_test g⁻¹ d _).mpr (by rw [inv_inv]; exact all j hj))
  intro t
  have eq := (move_test g⁻¹ d _).mp (c (carry g⁻¹ t))
  rw [inv_inv] at eq
  have back : carry g (carry g⁻¹ t) = t := by simpa only [inv_inv] using undo g⁻¹ t
  rwa [back] at eq

/-- An arbitrary unknown prefix transports all probes in the same way. -/
theorem inside {w : Nat → G} {n : Nat} (h : Separates w n) :
    Separates ((grid s w).v i) n := by
  induction i with
  | zero => exact h
  | succ k ih =>
    intro d all
    apply shift (s k) ih d
    intro j hj
    have eq := all j hj
    rw [crossing] at eq
    exact eq

def Universal := ∀ w j, returns s i w j

theorem universalIff : Universal s i ↔ Central (netOp s i) := by
  constructor
  · intro all v
    obtain ⟨w,h⟩ := feed s i (fun _ => v)
    exact h 0 ▸ (returnsIff s i w 0).mp (all w 0)
  · exact fun c w j => (returnsIff s i w j).mpr (c _)

theorem testIff (w : Nat → G) (n : Nat) :
    (∀ bottom : Nat → G, (∀ j, j < n → returns bottom i w j) → Universal bottom i) ↔
      Separates w n := by
  constructor
  · intro all d tests
    let b (k : Nat) := if k = i then d else 1
    have prefixEq (k : Nat) (hk : k ≤ i) (j : Nat) : (grid b w).v k j = w j := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [crossing,ih (by omega)]
        simp only [b,if_neg (show k ≠ i by omega),carry,one_mul,inv_one,mul_one]
    have pair : netOp b i = d := by
      simp only [netOp,b,if_neg (Nat.succ_ne_self _),if_pos rfl,one_mul]
    rw [← pair,← universalIff]
    apply all
    intro j hj
    rw [returnsIff,pair,prefixEq i (Nat.le_refl i)]
    exact tests j hj
  · intro sep b passed
    apply (universalIff b i).mpr
    exact inside b i sep _ (fun j hj => (returnsIff b i w j).mp (passed j hj))

/-- A single probe never suffices in a noncommutative group. -/
theorem oneIff (w : Nat → G) : Separates w 1 ↔ ∀ d : G, Central d := by
  constructor
  · intro h d
    have z : Central (w 0) := h _ (fun j hj => by
      have : j = 0 := by omega
      rw [this])
    exact h d (fun j hj => by
      have : j = 0 := by omega
      rw [this]
      exact (z d).symm)
  · exact fun all d _ => all d

#print axioms movesIff
#print axioms returnsIff
#print axioms row
#print axioms extend
#print axioms splitIff
#print axioms certIff
#print axioms missed
#print axioms shift
#print axioms inside
#print axioms universalIff
#print axioms testIff
#print axioms oneIff

end FieldLimit
