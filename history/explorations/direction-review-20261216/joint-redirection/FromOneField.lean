import NoArchive
import Expenditure

/-! Values are not part of Division.Formed. Here are two distinct
ways to constrain them: conservation at each division, and sampling
the same unknown field at each site. We derive when they agree. -/
set_option autoImplicit false
namespace JointDecision.Field
open Division
variable {I K : Type} [Fintype K] {s : Stock I K}
    {t : Stock (Option I) (Option K)} {p : I}

def datum (s : Stock I K) (w : K → ℤ) : Values I := fun i => gain (s i) w

theorem actualSample (s : Stock I K) (w : K → ℤ) (i : I) :
    (sample (s i) ⟨0,w,0⟩).y = datum s w i := by
  change 0 + gain w (s i) = gain (s i) w
  rw [zero_add,swap]

def tail (w : Option K → ℤ) : K → ℤ := fun k => w (some k)
def join (u : K → ℤ) (x : ℤ) : Option K → ℤ
  | none => x
  | some k => u k

theorem separate (t : Stock (Option I) (Option K)) (w : Option K → ℤ) :
    datum t w none = gain (tail (t none)) (tail w) - t none none * w none := by
  simp [datum,gain,tail,Fintype.sum_option];ring

def collapse [DecidableEq I] (p : I) (v : Values (Option I)) : Values I :=
  fun i => v (some i) + if i = p then v none else 0

theorem rebuild [DecidableEq I] {v u : Values (Option I)}
    (old : collapse p v = collapse p u) (new : v none = u none) : v = u := by
  funext i
  cases i with
  | none => exact new
  | some i =>
    have eq := congrFun old i
    simp only [collapse,new] at eq
    exact add_right_cancel eq

theorem oldValue [DecidableEq I] (h : Balance s p t) (w : Option K → ℤ) :
    collapse p (datum t w) = datum s (tail w) := by
  funext i
  rw [collapse]
  by_cases e : i = p
  · subst i
    rw [if_pos rfl,add_comm,datum,datum,datum,gain,gain,gain,← neg_add,
      ← Finset.sum_add_distrib]
    simp only [← add_mul,h.balance]
    rw [Fintype.sum_option]
    simp [tail,extend]
  · rw [if_neg e,add_zero,datum,h.away _ e,gain,Fintype.sum_option]
    simp [tail,extend,datum,gain]

def balanced [Fintype I] (v : Values I) := ∑ i, v i = 0

theorem conservation [Fintype I] [DecidableEq I] (p : I) (v : Values (Option I)) :
    balanced (collapse p v) ↔ balanced v := by
  simp [balanced,collapse,Finset.sum_add_distrib,Fintype.sum_option,add_comm]

/-- Keep the old readings. The exact missing condition for a new
sample is divisibility by the fresh coefficient, including zero. -/
theorem fork [DecidableEq I] (h : Balance s p t) (v : Values (Option I)) :
    (∃ w, datum t w = v) ↔
    ∃ u, datum s u = collapse p v ∧ t none none ∣ gain (tail (t none)) u - v none := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨tail w,(oldValue h w).symm,w none,by rw [separate];ring⟩
  · rintro ⟨u,old,x,eq⟩
    refine ⟨join u x,rebuild (p := p) ?_ ?_⟩
    · rw [oldValue h]; exact old
    · rw [separate]
      change _ - t none none * x = _
      rw [← eq]
      change gain (tail (t none)) u - _ = _
      omega

variable [DecidableEq I]

theorem sameContact (s : Stock I K) (w : K → ℤ) (i j : I) :
    Division.send s (datum s w) i j = datum (retain s i j) w := by
  funext k
  rw [effect]
  by_cases e : k = j
  · subst k
    rw [if_pos rfl,datum,datum,datum,retained,tilt_gain,mul_comm]
  · rw [if_neg e,datum,datum,untouched _ e]

theorem sameExchange (s : Stock I K) (w : K → ℤ) (i j : I) :
    pass s (datum s w) i j = datum (pay s i j) w := by
  funext k
  by_cases e : k = i
  · subst k
    have eq : pay s i j i = fun r => s i r + (-gain (s i) (s j))*s i r := by
      funext z; simp [pay,sub_eq_add_neg]
    rw [pass,if_pos rfl,datum,datum,eq,add_gain]
    ring
  · have eq : pay s i j k = retain s i j k := by funext z;rw [pay,if_neg e]
    rw [pass,if_neg e,sameContact,datum,datum,eq]

theorem kept (s : Stock I K) (w : K → ℤ) (P : Plan I) :
    play s (datum s w) P = datum (Raw.stock s P) w := by
  induction P generalizing s with
  | nil => rfl
  | cons p P ih =>
    obtain ⟨i,j⟩ := p
    rw [play,sameContact,ih];rfl

end JointDecision.Field
