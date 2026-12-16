import AllOrders
import ComingAfter
import LastCall

/-! Use the original three recorded even powers. B and a recorded
power leave a sign. These three signs are distinct from either even
partner, from all powers and from the temporary reverse translation. -/
set_option autoImplicit false
namespace InTime.Arrivals
open Composite Finset JointDecision.Hidden JointDecision.Arrival
universe u
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G} {i j : Past}

theorem spacedPair (ne : i ≠ j) : gap powers i j := by
  have a := i.property
  have b := j.property
  have neq : i.val ≠ j.val := fun e => ne (Subtype.ext e)
  simp only [powers,mem_insert,mem_singleton] at a b
  by_cases g : j.val = i.val + 2 ∨ i.val = j.val + 2
  · exact ⟨0,by decide,g⟩
  exact ⟨2,by decide,by omega⟩

theorem noNext (i j : Past) : i.val ≠ j.val + 1 := by
  have a := i.property
  have b := j.property
  simp only [powers,mem_insert,mem_singleton] at a b
  omega

def sign (d : Two G) (i : Past) := d.b * d.mark i

def compare (d : Two G) (i j : Past) : Call G :=
  if j.val < i.val then (sign d j,d.mark (i.val-j.val-2))
  else (d.mark (j.val-i.val-2),sign d j)

omit [DecidableEq G] in
theorem nextSign (d : Two G) {k : ℕ} (e : i.val = j.val+(k+2)) :
    sign d j * d.mark k = sign d i := by
  simp only [sign,Two.mark,mul_assoc,← pow_add,e]
  rw [show j.val+2+(k+2) = j.val+(k+2)+2 by omega]

omit [DecidableEq G] in
theorem aroundB (d : Two G) (k : ℕ) : d.mark k * d.b * d.mark k = d.b := by
  rw [Two.mark,← d.one,Two.f,← mul_assoc,← pow_add]
  rw [Nat.add_comm (k+2) 1,pow_add,mul_assoc,mul_assoc,← mul_assoc _ d.a,← Two.f,d.back]

omit [DecidableEq G] in
theorem previousSign (d : Two G) {k : ℕ} (e : i.val = j.val+(k+2)) :
    d.mark k * sign d i = sign d j := by
  have h := aroundB d k
  rw [← nextSign d e,show sign d j = d.b*d.mark j by rfl,mul_assoc d.b]
  have swap : d.mark j * d.mark k = d.mark k * d.mark j := by
    simp only [Two.mark,← pow_add,add_comm]
  rw [swap,← mul_assoc d.b,← mul_assoc,← mul_assoc,h]

variable (fr : d.Free)
include fr

omit [DecidableEq G] in
theorem unique : Function.Injective (sign d) :=
  fun _ _ e => Subtype.ext (fr.mark_inj (mul_left_cancel e))

omit [DecidableEq G] in
theorem notEven (i j : Past) : sign d i ≠ partner d j :=
  fun h => noNext i j ((fromB fr).mp h)

omit [DecidableEq G] in
theorem cannotCommute (i : Past) : d.r * sign d i ≠ sign d i * d.r := by
  intro h
  have e : d.mark i * d.r = d.r * d.mark i := by rw [Two.mark,← pow_succ,← pow_succ']
  rw [sign,← mul_assoc,mul_assoc d.b,e,← mul_assoc] at h
  exact fr.clash 1 (by rw [Two.one];exact mul_right_cancel h)

omit [DecidableEq G] in
theorem separate (i : Past) (k : ℕ) : sign d i ≠ d.r^k := by
  intro h
  exact cannotCommute fr i (by rw [h,← pow_succ,← pow_succ'])

omit [DecidableEq G] in
theorem notA (i : Past) : sign d i ≠ d.a := by
  intro e
  have eq : d.mark i = d.r := by
    rw [Two.r,← e,sign,← mul_assoc,d.bb,one_mul]
  have := fr (show d.r^(i.val+2) = d.r^1 by rw [pow_one];exact eq)
  omega

theorem outsideBase (i : Past) (p : Past) : sign d i ∉ leftWith d powers p := by
  intro m
  simp only [leftWith,mem_insert,mem_erase,Two.home,mem_union,Two.seed,mem_singleton] at m
  rcases m with a|⟨ne,(b|b)|marks⟩
  · exact notEven fr i p a
  · exact ne b
  · have e := mul_left_cancel (show d.b * d.mark i = d.b * 1 by rw [mul_one];exact b)
    have := fr (show d.r^(i.val+2) = d.r^0 by rw [pow_zero];exact e)
    omega
  obtain ⟨k,_,eq⟩ := mem_image.mp marks
  exact separate fr _ _ eq.symm

omit [DecidableEq G] in
theorem raiseSign (k : ℕ) : d.mark k * d.b ≠ d.b * d.mark k := by
  intro h
  have p := aroundB d k
  rw [h,mul_assoc] at p
  have q := mul_left_cancel (show d.b * (d.mark k * d.mark k) = d.b * 1 by rw [mul_one];exact p)
  rw [Two.mark,← pow_add] at q
  have := fr (q.trans (pow_zero _).symm)
  omega

omit [DecidableEq G] in
theorem doesAct (i : Past) (k : ℕ) : sign d i * d.mark k ≠ d.mark k * sign d i := by
  intro e
  have swap : d.mark i * d.mark k = d.mark k * d.mark i := by
    simp only [Two.mark,← pow_add,add_comm]
  unfold sign at e
  rw [mul_assoc,swap,← mul_assoc,← mul_assoc] at e
  exact raiseSign fr k (mul_right_cancel e.symm)

omit [DecidableEq G] in
theorem checkSign (ne : i ≠ j) {s : State G} (avail : ∀ k ∈ powers, d.mark k ∈ s) :
    let c := compare d i j
    c.1*c.2 = sign d i ∧ (enabled s c.1 c.2 ↔ sign d j ∈ s) := by
  obtain ⟨k,m,h|h⟩ := spacedPair ne
  · simp only [compare,if_neg (show ¬ j.val < i.val by omega),
      show j.val-i.val-2 = k by omega]
    exact ⟨previousSign d h,fun a => a.2.1,fun l => ⟨avail k m,l,(doesAct fr _ _).symm⟩⟩
  simp only [compare,if_pos (show j.val < i.val by omega),
    show i.val-j.val-2 = k by omega]
  exact ⟨nextSign d h,fun a => a.1,fun l => ⟨l,avail k m,doesAct fr _ _⟩⟩

def scratch (d : Two G) (p q : Past) :=
  let c := testTogether d p q
  c.1*c.2

omit [DecidableEq G] in
theorem scratchDiff {p q : Past} (ne : p ≠ q) (i : Past) :
    sign d i ≠ scratch d p q := by
  intro same
  apply cannotCommute fr i
  rw [same]
  have h (k : ℕ) : d.r * (d.mark k)⁻¹ = (d.mark k)⁻¹ * d.r :=
    (Commute.refl d.r).pow_right (k+2) |>.inv_right
  obtain ⟨k,_,e|e⟩ := spacedPair ne
  · simp only [scratch,testTogether,if_pos (show p.val < q.val by omega)]
    rw [(backward (d := d) e).2]
    exact h k
  simp only [scratch,testTogether,if_neg (show ¬p.val < q.val by omega)]
  rw [(backward (d := d) e).2]
  exact h k

end InTime.Arrivals
