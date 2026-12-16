import BetweenPartners

/-! A missing intermediate mark can always be bypassed without
ever bringing A back. We allow failed attempts in the lower bound. -/
set_option autoImplicit false
namespace JointDecision.Hidden
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G}
    {P : Finset ℕ} {s : State G} {i j : ℕ}

/-- A is absent at the start, at each intermediate state and at the end. -/
def away (a : G) (s : State G) : Script G → Prop
  | [] => a ∉ s
  | (x,y)::L => a ∉ s ∧ away a (step s x y) L

def both (d : Two G) (P : Finset ℕ) (i j : ℕ) :=
  insert (partner d j) (leftWith d P i)

theorem eitherOrder (d : Two G) (P : Finset ℕ) (i j : ℕ) :
    both d P i j = both d P j i := insert_comm ..

theorem firstActive {z x y : G} (miss : z ∉ s) (start : enabled s x y)
    {L : Script G} (len : L.length ≤ 1) (ok : run (step s x y) L = insert z s) :
    step s x y = insert z s := by
  match L with
  | [] => exact ok
  | _::_::_ => simp at len
  | [(u,v)] =>
    change step (step s x y) u v = insert z s at ok
    by_cases finish : enabled (step s x y) u v
    · rw [step,if_pos finish,step,if_pos start] at ok
      by_cases hit : x*y = z
      · rw [step,if_pos start,hit,Composite.flip,if_neg miss]
      by_cases same : u*v = x*y
      · rw [same,twice] at ok
        exact (miss (ok.symm ▸ mem_insert_self ..)).elim
      have e := congrArg (fun t => x*y ∈ t) ok
      simp only [other _ (Ne.symm same),target,mem_insert,hit,false_or] at e
      exact (iff_not_self (Iff.of_eq e).symm).elim
    rwa [step,if_neg finish] at ok

/-- To add exactly one absent product in at most two attempts,
there must already be a way to add it in a single contact. -/
theorem atMostTwo {z : G} (miss : z ∉ s) {L : Script G} (len : L.length ≤ 2)
    (ok : run s L = insert z s) : ∃ x y, step s x y = insert z s := by
  have different : s ≠ insert z s := fun e => miss (e.symm ▸ mem_insert_self ..)
  match L with
  | [] => exact (different ok).elim
  | (x,y)::T =>
    rw [run] at ok
    have bound := Nat.le_of_succ_le_succ (show T.length+1 ≤ 1+1 from len)
    by_cases on : enabled s x y
    · exact ⟨x,y,firstActive miss on bound ok⟩
    rw [step,if_neg on] at ok
    match T with
    | [] => exact (different ok).elim
    | [(u,v)] => exact ⟨u,v,ok⟩
    | _::_::_ => simp at bound

variable (fr : d.Free)
include fr

theorem absent (P : Finset ℕ) (i : ℕ) : d.a ∉ leftWith d P i := by
  have ne : d.a ≠ partner d i := by simpa using (notF fr i 0).symm
  simp [leftWith,ne]

theorem stillAbsent (P : Finset ℕ) (i j : ℕ) : d.a ∉ both d P i j := by
  have ne : d.a ≠ partner d j := by simpa using (notF fr j 0).symm
  simp [both,ne,absent fr]

/-- Make a temporary partner at the SUM of the two exponents,
let it make the other partner, then release the temporary one. -/
theorem withoutFirst (mi : i ∈ P) (mj : j ∈ P) (ne : i ≠ j) :
    let L : Script G := [(partner d i,d.mark j),(d.mark i,partner d (i+(j+2))),
      (partner d i,d.mark j)]
    Live (leftWith d P i) L ∧
      away d.a (leftWith d P i) L ∧ run (leftWith d P i) L = both d P i j := by
  let k := i + (j+2)
  let s := leftWith d P i
  let t := insert (partner d k) s
  let r := insert (partner d j) t
  have u : i ≠ k := by unfold k;omega
  have v : j ≠ k := by unfold k;omega
  have ik := distinct fr
  have one : enabled s (partner d i) (d.mark j) :=
    ⟨mem_insert_self ..,mem_insert_of_mem (availableMark fr mj),clashMark fr _ _⟩
  have first : step s (partner d i) (d.mark j) = t := by
    rw [step,if_pos one,plusMark,Composite.flip,if_neg (missingPartner fr P u)]
  have two : enabled t (d.mark i) (partner d k) :=
    ⟨mem_insert_of_mem (mem_insert_of_mem (availableMark fr mi)),mem_insert_self ..,
      (clashMark fr _ _).symm⟩
  have second : step t (d.mark i) (partner d k) = r := by
    have out : partner d j ∉ t := by
      simp [t,ik.ne v,s,missingPartner fr P ne]
    rw [step,if_pos two,show k = j + (i+2) by unfold k;omega,minusMark,
      Composite.flip,if_neg out]
  have three : enabled r (partner d i) (d.mark j) :=
    ⟨mem_insert_of_mem (mem_insert_of_mem one.1),
      mem_insert_of_mem (mem_insert_of_mem one.2.1),one.2.2⟩
  have third : step r (partner d i) (d.mark j) = both d P i j := by
    have e : r = insert (partner d k) (both d P i j) := insert_comm ..
    have out : partner d k ∉ both d P i j := by
      simp [both,ik.ne (Ne.symm v),missingPartner fr P u]
    rw [step,if_pos three,plusMark,e,Composite.flip,if_pos (mem_insert_self ..),
      erase_insert out]
  have absentK : d.a ≠ partner d k := by simpa using (notF fr k 0).symm
  have absentJ : d.a ≠ partner d j := by simpa using (notF fr j 0).symm
  let L := [(partner d i,d.mark j),(d.mark i,partner d k),(partner d i,d.mark j)]
  change Live s L ∧ away d.a s L ∧ run s L = both d P i j
  simp only [L,Live,away,run,first,second,third]
  exact ⟨⟨one,two,three,trivial⟩,⟨absent fr _ _,by simp [t,s,absentK,absent fr],
    by simp [r,t,s,absentK,absentJ,absent fr],stillAbsent fr _ _ _⟩,trivial⟩

/-- Allowing failed attempts or a temporary return of A cannot
reduce the least cost. A budget is an upper bound. -/
theorem oneOrThree (mi : i ∈ P) (mj : j ∈ P) (ne : i ≠ j) (n : ℕ) :
    let s := leftWith d P i
    let t := both d P i j
    let fits := 3 ≤ n ∨ 1 ≤ n ∧ (j+1 ∈ P ∨ gap P i j)
    ((∃ L : Script G, L.length ≤ n ∧ run s L = t) ↔ fits) ∧
    ((∃ L : Script G, L.length ≤ n ∧ Live s L ∧ away d.a s L ∧ run s L = t) ↔ fits) := by
  intro s t fits
  have need : (∃ L : Script G, L.length ≤ n ∧ run s L = t) → fits := by
    rintro ⟨L,len,ok⟩
    by_cases long : 3 ≤ n
    · exact .inl long
    have nonempty : L ≠ [] := by
      rintro rfl
      exact missingPartner fr P ne (show partner d j ∈ s from
        (show s = t from ok).symm ▸ mem_insert_self ..)
    exact .inr ⟨(List.length_pos_iff.mpr nonempty).trans_le len,
      (firstStep fr ne).mp (atMostTwo (missingPartner fr P ne) (L := L) (by omega) ok)⟩
  have sufficient : fits →
      ∃ L : Script G, L.length ≤ n ∧ Live s L ∧ away d.a s L ∧ run s L = t := by
    rintro (large|⟨h,has⟩)
    · exact ⟨[(partner d i,d.mark j),(d.mark i,partner d (i+(j+2))),
        (partner d i,d.mark j)],large,withoutFirst fr mi mj ne⟩
    obtain ⟨x,y,eq⟩ := (firstStep fr ne).mpr has
    change step s x y = t at eq
    have live : enabled s x y := by
      by_contra off
      rw [step,if_neg off] at eq
      exact missingPartner fr P ne (show partner d j ∈ s from eq.symm ▸ mem_insert_self ..)
    exact ⟨[(x,y)],h,⟨live,trivial⟩,⟨absent fr _ _,by rw [away,eq];exact stillAbsent fr _ _ _⟩,eq⟩
  have weaken : ∀ L : Script G, L.length ≤ n ∧ Live s L ∧ away d.a s L ∧ run s L = t →
      L.length ≤ n ∧ run s L = t := fun _ h => ⟨h.1,h.2.2.2⟩
  exact ⟨⟨need,fun h => Exists.imp weaken (sufficient h)⟩,
    ⟨fun h => need (Exists.imp weaken h),sufficient⟩⟩

end JointDecision.Hidden
