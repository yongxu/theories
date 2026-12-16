import ReturnAttempts

/-! Can one partner give rise to another after A has gone?
The controller is not used here. Compute all possible one-step
sources directly in the remaining stock. -/
set_option autoImplicit false
namespace JointDecision.Hidden
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G}
  {P : Finset ℕ} {i j k : ℕ}

/-- This definition also covers a temporary partner whose index need
not be in P. For a recorded index it is exactly Attempts.departed. -/
def leftWith (d : Two G) (P : Finset ℕ) (i : ℕ) :=
  insert (partner d i) ((d.home P).erase d.a)

def gap (P : Finset ℕ) (i j : ℕ) :=
  ∃ k ∈ P, j = i + (k+2) ∨ i = j + (k+2)

omit [DecidableEq G] in
theorem plusMark (d : Two G) (i k : ℕ) :
    partner d i * d.mark k = partner d (i + (k+2)) := by
  simp only [partner,Two.mark,mul_assoc,← pow_add]
  rw [show i+2+(k+2) = i+(k+2)+2 by omega]

omit [DecidableEq G] in
theorem minusMark (d : Two G) (j k : ℕ) :
    d.mark k * partner d (j + (k+2)) = partner d j := by
  rw [show j + (k+2) = k + (j+2) by omega,← plusMark,← mul_assoc,undo]
  rfl

variable (fr : d.Free)
include fr

omit [DecidableEq G] in
theorem clashMark (i k : ℕ) :
    partner d i * d.mark k ≠ d.mark k * partner d i := by
  intro e
  rw [plusMark] at e
  have same := (minusMark d (i+(k+2)) k).trans e
  have eq := distinct fr (mul_left_cancel same)
  omega

theorem leftBefore {h : P} :
    Attempts.departed d P h = leftWith d P h := by
  have ne : partner d h ≠ d.a := by simpa using notF fr h 0
  rw [Attempts.departed,scene,erase_insert_of_ne ne,leftWith]

theorem missingPartner (P : Finset ℕ) (ne : i ≠ j) :
    partner d j ∉ leftWith d P i := by
  intro m
  have same := (mem_insert.mp m).resolve_right (fun h => outside fr j P (mem_erase.mp h).2)
  exact ne (distinct fr same.symm)

theorem availableMark (mem : k ∈ P) : d.mark k ∈ (d.home P).erase d.a := by
  have h : d.mark k ≠ d.a := by simpa [Two.mark] using (fr.separate 0 (k+2)).symm
  exact mem_erase.mpr ⟨h,(fr.read P k).mpr mem⟩

omit [DecidableEq G] in
/-- B can use a mark whose exponent is one higher than the desired one. -/
theorem fromB : d.b * d.mark k = partner d j ↔ k = j+1 := by
  have h : d.b * d.mark (j+1) = partner d j := by
    change d.b * d.r^(j+1+2) = d.a * d.r^(j+2)
    rw [show j+1+2 = (j+2)+1 by omega,pow_succ',← mul_assoc,Two.r,← mul_assoc,d.bb,one_mul]
  exact ⟨fun e => fr.mark_inj (mul_left_cancel (e.trans h.symm)),fun e => e.symm ▸ h⟩

omit [DecidableEq G] in
theorem markB (k j : ℕ) : d.mark k * d.b ≠ partner d j := by
  rw [Two.mark,← d.one,Two.f,← mul_assoc,← pow_add,← Two.f]
  exact (notF fr _ _).symm

/-- No restriction to a prepared menu of pairs. -/
theorem sources {x y : G} (on : enabled (leftWith d P i) x y)
    (hit : x*y = partner d j) :
    (j+1 ∈ P ∧ x = d.b ∧ y = d.mark (j+1)) ∨ gap P i j := by
  have parts {z : G} (mem : z ∈ leftWith d P i) :
      z = partner d i ∨ z = d.b ∨ ∃ k ∈ P, z = d.mark k := by
    simp only [leftWith,mem_insert,mem_erase,Two.home,mem_union,Two.seed,mem_singleton,
      mem_image] at mem
    rcases mem with rfl|⟨ne,(e|e)|⟨k,m,rfl⟩⟩
    · exact .inl rfl
    · exact (ne e).elim
    · exact .inr (.inl e)
    exact .inr (.inr ⟨_,m,rfl⟩)
  obtain ⟨u,v,nc⟩ := on
  rcases parts u with rfl|rfl|⟨a,ma,rfl⟩ <;>
    rcases parts v with rfl|rfl|⟨b,mb,rfl⟩
  · exact (nc rfl).elim
  · have e := mul_left_cancel (a := d.a)
      (show d.a * (d.mark i * d.b) = d.a * d.mark j by rw [← mul_assoc];exact hit)
    exact (fr.separate (i+2+1) (j+2) (by
      rw [Two.f,pow_succ,mul_assoc,show d.r*d.a = d.b by simp [Two.r,mul_assoc,d.aa]]
      exact e)).elim
  · rw [plusMark] at hit
    exact .inr ⟨_,mb,.inl (distinct fr hit.symm)⟩
  · rw [partner,← mul_assoc,← Two.r,Two.mark,← pow_succ'] at hit
    exact (notR fr _ _ hit.symm).elim
  · exact (nc rfl).elim
  · have eq := (fromB fr).mp hit
    exact .inl ⟨eq ▸ mb,rfl,congrArg d.mark eq⟩
  · have e := mul_left_cancel (hit.trans (minusMark d j a).symm)
    exact .inr ⟨_,ma,.inr (distinct fr e)⟩
  · exact (markB fr _ _ hit).elim
  · simp only [Two.mark,← pow_add] at hit
    exact (notR fr _ _ hit.symm).elim

def across (d : Two G) (i j : ℕ) : Call G :=
  if i < j then (partner d i,d.mark (j-i-2)) else (d.mark (i-j-2),partner d i)

omit [DecidableEq G] in
theorem alongGap {s : State G} (has : gap P i j) (atI : partner d i ∈ s)
    (marks : ∀ l ∈ P, d.mark l ∈ s) :
    let c := across d i j
    enabled s c.1 c.2 ∧ c.1*c.2 = partner d j := by
  obtain ⟨k,m,rfl|rfl⟩ := has
  · simp only [across,if_pos (show i < i+(k+2) by omega),
      show i+(k+2)-i-2 = k by omega]
    exact ⟨⟨atI,marks k m,clashMark fr _ _⟩,plusMark d i k⟩
  simp only [across,if_neg (show ¬j+(k+2) < j by omega),
    show j+(k+2)-j-2 = k by omega]
  exact ⟨⟨marks k m,atI,(clashMark fr _ _).symm⟩,minusMark d j k⟩

theorem firstStep (ne : i ≠ j) :
    (∃ x y, step (leftWith d P i) x y = insert (partner d j) (leftWith d P i)) ↔
    j+1 ∈ P ∨ gap P i j := by
  have miss := missingPartner fr P ne
  constructor
  · rintro ⟨x,y,eq⟩
    have mem : partner d j ∈ step (leftWith d P i) x y := eq.symm ▸ mem_insert_self ..
    unfold step at mem
    split at mem
    · rename_i yes
      refine (sources fr yes (j := j) ?_).imp And.left id
      by_contra h
      exact miss ((other _ (Ne.symm h)).mp mem)
    exact (miss mem).elim
  intro has
  have existsCall : ∃ x y, enabled (leftWith d P i) x y ∧ x*y = partner d j := by
    rcases has with mem|g
    · have on : d.b ∈ (d.home P).erase d.a := by
        have ne' : d.b ≠ d.a := by simpa using fr.diff (show 1 ≠ 0 by decide)
        exact mem_erase.mpr ⟨ne',by simp [Two.home,Two.seed]⟩
      have e := (fromB fr (k := j+1) (j := j)).mpr rfl
      exact ⟨_,_,⟨mem_insert_of_mem on,mem_insert_of_mem (availableMark fr mem),
        fun nc => markB fr _ _ (nc.symm.trans e)⟩,e⟩
    exact ⟨_,_,alongGap fr g (mem_insert_self ..)
      (fun _ m => mem_insert_of_mem (availableMark fr m))⟩
  obtain ⟨x,y,on,e⟩ := existsCall
  exact ⟨x,y,by rw [step,if_pos on,e,Composite.flip,if_neg miss]⟩

end JointDecision.Hidden
