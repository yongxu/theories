import Remaining

/-!
# A later interaction can create, remove, or restore usable evidence.

The following calculation applies to an actual word. The contact graph
may be infinite and an edge may occur any number of times.
-/

namespace Influence

open Contact Remaining

variable {V : Type} [DecidableEq V] {G : V → V → Prop}

/-- Append an event. Run it backwards to obtain the old coordinates.
The destination changes sign and the source picks up twice its old
coefficient. A self-contact leaves all coefficients fixed. -/
theorem next (w : Word G) (t i : V) (b : Edge G) :
    weight (w ++ [b]) t i =
      weight w t i + weight w t b.dst * (2 * (unit i b.src - unit i b.dst)) := by
  have off (j) (h : j ≠ b.dst) : hit (unit i) b j = unit i j := if_neg h
  have d := Remaining.oneSite w t b.dst _ _ off
  have eq : hit (unit i) b b.dst - unit i b.dst = 2 * (unit i b.src - unit i b.dst) := by
    rw [hit,if_pos rfl]
    omega
  rw [eq] at d
  have a : weight (w ++ [b]) t i = back w (hit (unit i) b) t := by
    rw [weight,back,List.reverse_append]
    rfl
  rw [a,show weight w t i = back w (unit i) t from rfl]
  omega

/-- For every modulus and mask, adjoining a contact can change the set
of missing readings at its source alone. -/
theorem stableAway (w : Word G) (t i : V) (b : Edge G) (other : i ≠ b.src) (g d : Int) :
    g ∣ weight (w ++ [b]) t i * d ↔ g ∣ weight w t i * d := by
  rw [next,unit,unit,if_neg (Ne.symm other)]
  by_cases eq : b.dst = i
  · subst i
    rw [if_pos rfl,show ∀ a : Int, a + a * (2 * (0-1)) = -a from fun a => by omega,
      Int.neg_mul,Int.dvd_neg]
  · rw [if_neg eq,Int.sub_zero,Int.mul_zero,Int.mul_zero,Int.add_zero]

theorem changeIff (w : Word G) (t : V) (g : Int) (mask : V → Int) (b : Edge G) :
    Reads (w ++ [b]) t g mask ↔
    (∀ i, i ≠ b.src → g ∣ weight w t i * mask i) ∧
      g ∣ (weight w t b.src +
        weight w t b.dst * (2 * (1 - unit b.src b.dst))) * mask b.src := by
  have atSrc := next w t b.src b
  rw [show unit b.src b.src = 1 from if_pos rfl] at atSrc
  constructor
  · intro h
    exact ⟨fun i ne => (stableAway w t i b ne g _).mp (h i),atSrc ▸ h b.src⟩
  · rintro ⟨all,one⟩ i
    by_cases eq : i = b.src
    · subst i
      rwa [atSrc]
    · exact (stableAway w t i b eq g _).mpr (all i eq)

/-- Repeated reflections leave each coordinate's parity fixed. -/
theorem parity (w : Word G) (x : Field V) (i : V) :
    run w x i % 2 = x i % 2 := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih =>
    change run w (hit x b) i % 2 = _
    rw [ih,hit]
    split <;> omega

theorem weightParity (w : Word G) (t i : V) :
    weight w t i % 2 = unit i t % 2 := parity w.reverse (unit i) t

/-- Only occurrences actually targeting t enter this list. -/
def sources (w : Word G) (t : V) :=
  (w.filter (fun b => decide (b.dst = t))).map Edge.src

theorem sourcesAppend (w v : Word G) (t : V) :
    sources (w ++ v) t = sources w t ++ sources v t := by
  simp only [sources,List.filter_append,List.map_append]

theorem sourcesOne (b : Edge G) (t : V) :
    sources [b] t = if b.dst = t then [b.src] else [] := by
  by_cases h : b.dst = t <;> simp [sources,h]

theorem parityCount (w : Word G) (t i : V) (ne : i ≠ t) :
    weight w t i % 4 = 2 * (((sources w t).count i : Int) % 2) := by
  refine Seed.snocInduct (fun u => weight u t i % 4 =
      2 * (((sources u t).count i : Int) % 2)) ?_ ?_ w
  · change unit i t % 4 = 2 * ((0:Int) % 2)
    rw [unit,if_neg (Ne.symm ne)]
    rfl
  intro u b ih
  rw [next,sourcesAppend,sourcesOne,List.count_append,Int.natCast_add]
  have even := weightParity u t b.dst
  by_cases h : b.dst = t
  · rw [h,unit,if_pos rfl] at even
    rw [h,if_pos rfl,List.count_singleton,unit,unit,if_neg (Ne.symm ne)]
    by_cases p : b.src = i
    · rw [if_pos p,if_pos (beq_iff_eq.mpr p)]
      omega
    · rw [if_neg p,if_neg (fun e => p (beq_iff_eq.mp e))]
      omega
  · rw [unit,if_neg (Ne.symm h)] at even
    rw [if_neg h,List.count_nil,unit,unit]
    split <;> split <;> omega

private theorem oddFour {a d : Int} (odd : a % 2 = 1) : (4:Int) ∣ a * d ↔ (4:Int) ∣ d := by
  rw [Int.dvd_iff_emod_eq_zero,Int.mul_emod,Int.dvd_iff_emod_eq_zero]
  have two : a % 4 = 1 ∨ a % 4 = 3 := by omega
  rcases two with h|h <;> rw [h] <;> constructor <;> intro he <;> omega

/-- A complete criterion for recovering a reading modulo four. The
terminal value at t is indispensable. At all other sites it suffices
to distinguish parity, and only a source with odd count needs that. -/
theorem four (w : Word G) (t : V) (mask : V → Int) :
    Reads w t 4 mask ↔
      (4:Int) ∣ mask t ∧
      ∀ i, i ≠ t → ¬ (2:Int) ∣ mask i → (sources w t).count i % 2 = 0 := by
  have dst : (4:Int) ∣ weight w t t * mask t ↔ (4:Int) ∣ mask t :=
    oddFour (by rw [weightParity,unit,if_pos rfl]; rfl)
  have off (i : V) (ne : i ≠ t) :
      (4:Int) ∣ weight w t i * mask i ↔
        (¬ (2:Int) ∣ mask i → (sources w t).count i % 2 = 0) := by
    rw [Int.dvd_iff_emod_eq_zero,Int.mul_emod,parityCount w t i ne]
    by_cases h : ((sources w t).count i : Int) % 2 = 0
    · rw [h,Int.mul_zero,Int.zero_mul]
      exact ⟨fun _ _ => by omega,fun _ => rfl⟩
    have odd : ((sources w t).count i : Int) % 2 = 1 := by omega
    rw [odd,Int.mul_one]
    constructor
    · intro eq bad
      exact False.elim (bad (by omega))
    · intro cond
      by_cases dv : (2:Int) ∣ mask i
      · omega
      · have zero := cond dv
        omega
  constructor
  · intro ok
    exact ⟨dst.mp (ok t),fun i ne => (off i ne).mp (ok i)⟩
  · rintro ⟨atT,out⟩ i
    by_cases h : i = t
    · subst i
      exact dst.mpr atT
    · exact (off i h).mpr (out i h)

#print axioms next
#print axioms stableAway
#print axioms changeIff
#print axioms parity
#print axioms weightParity
#print axioms sourcesAppend
#print axioms sourcesOne
#print axioms parityCount
#print axioms four

end Influence
