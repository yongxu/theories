import Opportunity

/-! Alternative dynamics. The source loses the increment passed to the
recipient, for both data and response coefficients. No availability list. -/
namespace Division
variable {I K : Type} [Fintype K] [DecidableEq I]

def pass (s : Stock I K) (v : Values I) (m b : I) : Values I :=
  fun i => if i = m then v m - v m * gain (s m) (s b) else send s v m b i

theorem same_payment (s : Stock I K) (m b i : I) (k : K) :
    pay s m b i k = pass s (fun j => s j k) m b i := by
  rw [pay,pass,retain,mul_comm]

def Allowed (s : Stock I K) : Plan I → Prop
  | [] => True
  | (i,j)::L => Meets s i j ∧ Allowed (pay s i j) L

def exchange (s : Stock I K) (v : Values I) : Plan I → Values I
  | [] => v
  | (i,j)::L => exchange (pay s i j) (pass s v i j) L

variable {s : Stock I K} {a b i j : I}

omit [DecidableEq I] in
theorem no_meeting (z : s i = fun _ => 0) (j : I) : ¬Meets s i j := by
  simp [Meets,z,gain]

theorem no_revival (z : s i = fun _ => 0) {p q : I} (on : Meets s p q) :
    pay s p q i = fun _ => 0 := by
  have x : i ≠ p := by rintro rfl; exact no_meeting z _ on
  have y : i ≠ q := by rintro rfl; exact no_meeting z _ on.rev
  funext k
  rw [pay,if_neg x,untouched s y,z]

/-- Once an operation has spent its last response, it can neither
initiate nor receive any event of any length of the same dynamics. -/
theorem excluded (z : s i = fun _ => 0) {L : Plan I} (ok : Allowed s L) :
    ∀ p ∈ L, p.1 ≠ i ∧ p.2 ≠ i := by
  induction L generalizing s with
  | nil => simp
  | cons pair L ih =>
    obtain ⟨x,y⟩ := pair
    rw [Allowed] at ok
    intro p m
    rcases List.mem_cons.mp m with rfl|h
    · exact ⟨by change x ≠ i; rintro rfl; exact no_meeting z _ ok.1,
        by change y ≠ i; rintro rfl; exact no_meeting z _ ok.1.rev⟩
    · exact ih (no_revival z ok.1) ok.2 p h

theorem passes_unit (v : Values I) (ne : i ≠ j) (unit : gain (s i) (s j) = 1) :
    pass s v i j i = 0 ∧ pass s v i j j = v j + v i := by
  simp [pass,ne.symm,effect,unit]

/-- Paying for a unit use between opposite responses exhausts both. -/
theorem final_pair (ne : i ≠ j) (unit : gain (s i) (s j) = 1)
    (opp : ∀ k, s i k + s j k = 0)
    (other : ∀ r, r ≠ i → r ≠ j → s r = fun _ => 0) :
    pay s i j = fun _ _ => 0 := by
  have on : Meets s i j := ⟨ne,by rw [unit]; decide⟩
  funext r
  by_cases e : r = i
  · subst r; exact spent unit
  by_cases f : r = j
  · subst r; funext k
    have b := paid (s := s) ne k
    rw [spent unit,zero_add,opp] at b
    exact b
  exact no_revival (other r e f) on

end Division
