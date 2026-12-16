import MakingRoom
import AlreadyThere

/-! When both partners are present, their meeting in one order
creates a previously absent translation. A second meeting can
release it, without ever removing any of the original stock. -/
set_option autoImplicit false
namespace JointDecision.Hidden
open Composite Finset Attempts
universe u
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G}
    {P : Finset ℕ} {i j k : ℕ}

omit [DecidableEq G] in
theorem reflection (d : Two G) (i : ℕ) : partner d i * partner d i = 1 := by
  change (d.a * d.mark i) * partner d i = _
  rw [mul_assoc,undo,d.aa]

def testTogether (d : Two G) (i j : ℕ) : Call G :=
  if i < j then (partner d j,partner d i) else (partner d i,partner d j)

variable (fr : d.Free)
include fr

omit fr [DecidableEq G] in
theorem backward (eq : j = i+(k+2)) :
    partner d i * partner d j = d.mark k ∧
    partner d j * partner d i = (d.mark k)⁻¹ := by
  have h : partner d i * partner d j = d.mark k := by
    rw [eq,← plusMark,← mul_assoc,reflection,one_mul]
  refine ⟨h,?_⟩
  rw [← h,mul_inv_rev,inv_eq_of_mul_eq_one_right (reflection d j),
    inv_eq_of_mul_eq_one_right (reflection d i)]

omit [DecidableEq G] in
theorem negative (k r : ℕ) : (d.mark k)⁻¹ ≠ d.mark r := by
  intro e
  have h : d.r^(k+2+(r+2)) = d.r^0 := by
    rw [pow_add,pow_zero,← Two.mark,← Two.mark,← e,mul_inv_cancel]
  have := fr h
  omega

theorem direction (P : Finset ℕ) (eq : j = i+(k+2)) :
    let x := partner d j
    let y := partner d i
    let z := both d P i j
    enabled z x y ∧ x*y ∉ z ∧ x*y ≠ d.a := by
  intro x y z
  obtain ⟨pos,neg⟩ := backward (d := d) eq
  have nc : x*y ≠ y*x := by rw [show x*y = _ from neg,show y*x = _ from pos];exact negative fr _ _
  have notA : (d.mark k)⁻¹ ≠ d.a := by
    intro h
    have e := congrArg Inv.inv h
    rw [inv_inv,inv_eq_of_mul_eq_one_right d.aa] at e
    exact fr.separate 0 (k+2) (by rw [Two.zero];exact e.symm)
  refine ⟨⟨mem_insert_self ..,mem_insert_of_mem (mem_insert_self ..),nc⟩,?_,neg ▸ notA⟩
  intro mem
  have h : x*y ∈ (d.home P).erase d.a := (mem_insert.mp
    ((mem_insert.mp mem).resolve_left (different nc).1.symm)).resolve_left (different nc).2.symm
  have origin := (mem_erase.mp h).2
  rw [show x*y = _ from neg,Two.home,mem_union,Two.seed,mem_insert,mem_singleton] at origin
  rcases origin with (e|e)|marks
  · exact notA e
  · have v := congrArg Inv.inv e
    rw [inv_inv,inv_eq_of_mul_eq_one_right d.bb] at v
    exact fr.separate 1 (k+2) (by rw [Two.one];exact v.symm)
  obtain ⟨r,_,same⟩ := mem_image.mp marks
  exact negative fr k r same.symm

theorem whenTogether (ne : i ≠ j) (g : gap P i j) :
    let c := testTogether d i j
    let z := both d P i j
    (enabled z c.1 c.2 ∧ c.1*c.2 ∉ z ∧ c.1*c.2 ≠ d.a) ∧
    ¬enabled (leftWith d P i) c.1 c.2 ∧ ¬enabled (leftWith d P j) c.1 c.2 := by
  intro c z
  obtain ⟨k,_,h|h⟩ := g
  · simp only [c,testTogether,if_pos (show i < j by omega)]
    exact ⟨direction fr P h,fun a => missingPartner fr P ne a.1,
      fun b => missingPartner fr P (Ne.symm ne) b.2.1⟩
  simp only [c,testTogether,if_neg (show ¬i < j by omega)]
  have e := direction fr P h
  dsimp only at e
  rw [eitherOrder] at e
  exact ⟨e,fun a => missingPartner fr P ne a.2.1,
    fun b => missingPartner fr P (Ne.symm ne) b.1⟩

end JointDecision.Hidden
