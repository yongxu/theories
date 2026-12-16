import LeastSupply

/-!
# How much can four sites grow without starting a spreading interval?

The positions can be any integers. At the first transition from at most
four occupied sites to more than four, either a triple appears within
two more ticks, or the two phases have five sites each, forever.
-/
namespace ReturnFuel.Seed

open Dao.Core.LocalRegeneration TripleGrowth

def Few (n : Nat) (s : State) : Prop := ∃ xs, xs.length ≤ n ∧ Same s (sites xs)

def Five (s : State) : Prop :=
  ∃ xs : List Int, xs.length = 5 ∧ xs.Nodup ∧ Same s (sites xs)

def Locked (s : State) : Prop :=
  Five s ∧ Five (step s) ∧ Same (step (step s)) s

def Spreads (s : State) : Prop := ∃ n : Nat, ∃ i : Int, Solid (evolve s n) i (i+2)

def Soon (s : State) : Prop := ∃ n : Nat, n ≤ 2 ∧ ∃ i : Int, Solid (evolve s n) i (i+2)

private def Next (s : State) : Prop := Few 4 s ∨ Locked s ∨ Soon s

private def shift (a : Int) (s : State) : State := fun i => s (i-a)

private theorem shiftList (a : Int) (xs : List Int) :
    Same (shift a (sites xs)) (sites (xs.map (a + ·))) := by
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [shift,sites,List.contains_iff_mem,List.mem_map]
  exact ⟨fun h => ⟨i-a,h,by omega⟩, fun ⟨j,h,e⟩ => (show i-a = j by omega) ▸ h⟩

private theorem shiftStep {s t : State} {a : Int} (h : Same s (shift a t)) :
    Same (step s) (shift a (step t)) := by
  intro i
  unfold step
  rw [h,h,h,h]
  unfold shift
  rw [show i-2-a = i-a-2 by omega,show i-1-a = i-a-1 by omega,
    show i+1-a = i-a+1 by omega,show i+2-a = i-a+2 by omega]

private theorem shiftFew {s t : State} {a : Int} {n : Nat} (h : Same s (shift a t))
    (f : Few n t) : Few n s := by
  obtain ⟨xs,b,e⟩ := f
  exact ⟨xs.map (a + ·),by simpa using b,h.trans
    ((show Same (shift a t) (shift a (sites xs)) from fun i => e (i-a)).trans (shiftList a xs))⟩

private theorem shiftFive {s t : State} {a : Int} (h : Same s (shift a t))
    (f : Five t) : Five s := by
  obtain ⟨xs,len,nd,e⟩ := f
  refine ⟨xs.map (a + ·),by simpa using len,?_,h.trans
    ((show Same (shift a t) (shift a (sites xs)) from fun i => e (i-a)).trans (shiftList a xs))⟩
  clear len e
  induction xs with
  | nil => exact .nil
  | cons y ys ih =>
    obtain ⟨fresh,d⟩ := List.nodup_cons.mp nd
    apply List.nodup_cons.mpr
    refine ⟨?_,ih d⟩
    intro bad
    obtain ⟨z,m,eq⟩ := List.mem_map.mp bad
    change a+z = a+y at eq
    exact fresh ((show z = y by omega) ▸ m)

private theorem shiftNext {s t : State} {a : Int} (h : Same s (shift a t)) (q : Next t) :
    Next s := by
  rcases q with f | ⟨f,g,r⟩ | ⟨n,b,i,w⟩
  · exact .inl (shiftFew h f)
  · exact .inr (.inl ⟨shiftFive h f,shiftFive (shiftStep h) g,
      fun j => (shiftStep (shiftStep h) j).trans ((r (j-a)).trans (h j).symm)⟩)
  · have p : Same (evolve s n) (shift a (evolve t n)) := by
      clear w b
      induction n with
      | zero => exact h
      | succ k ih => exact shiftStep ih
    refine .inr (.inr ⟨n,b,i+a,fun j l u => ?_⟩)
    exact (p j).trans (w (j-a) (by omega) (by omega))

private theorem congrNext {s t : State} (h : Same s t) (q : Next t) : Next s := by
  apply shiftNext (a:=0) _ q
  intro i
  simpa [shift] using h i

private def chain (x y z : Fin 5) : List Int :=
  [0,x.val,x.val+y.val,x.val+y.val+z.val]

-- Only for normalized chains. Every site outside this interval has
-- at most one voter. The interval does not truncate the evolution.
private def one (xs : List Int) :=
  (((List.range 15).map fun k : Nat => (k : Int) - 1).filter (step (sites xs)))

private theorem oneEq {xs : List Int} (bounded : ∀ j ∈ xs, 0 ≤ j ∧ j ≤ 12) :
    Same (step (sites xs)) (sites (one xs)) := by
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [one,sites,List.contains_iff_mem,List.mem_filter,List.mem_map,List.mem_range]
  refine ⟨fun hi => ⟨?_,hi⟩,fun v => v.2⟩
  have b : Supported (sites xs) 0 12 :=
    fun j u => bounded j (List.contains_iff_mem.mp u)
  obtain ⟨l,u⟩ := stepSupported _ _ _ b i hi
  exact ⟨(i+1).toNat,by omega,by omega⟩

private def fiveL : List Int := [-1,2,3,6,7]
private def fiveR : List Int := [1,2,5,6,9]

private theorem five (xs : List Int) (h : xs = fiveL ∨ xs = fiveR) : Locked (sites xs) := by
  rcases h with rfl | rfl
  · have p : Same (step (sites fiveL)) (sites [0,1,4,5,8]) := checked rfl (fun _ => rfl)
    exact ⟨⟨_,by decide,by decide,fun _ => rfl⟩,⟨_,by decide,by decide,p⟩,
      p.step.trans (checked rfl (fun _ => rfl))⟩
  · have p : Same (step (sites fiveR)) (sites [0,3,4,7,8]) := checked rfl (fun _ => rfl)
    exact ⟨⟨_,by decide,by decide,fun _ => rfl⟩,⟨_,by decide,by decide,p⟩,
      p.step.trans (checked rfl (fun _ => rfl))⟩

private def three (s : State) : Bool :=
  ([-1,1,2,4,3,0,6] : List Int).any fun i => s i && s (i+1) && s (i+2)

private theorem threeSolid {s : State} (n : Nat) (early : n ≤ 2) (h : three (evolve s n) = true) : Soon s := by
  obtain ⟨i,_,p⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at p
  refine ⟨n,early,i,fun j l u => ?_⟩
  rcases (show j=i ∨ j=i+1 ∨ j=i+2 by omega) with rfl | rfl | rfl
  · exact p.1.1
  · exact p.1.2
  · exact p.2

private def passed (xs : List Int) : Bool :=
  decide (xs.length ≤ 4) || xs == fiveL || xs == fiveR ||
  three (sites xs) || three (step (sites xs)) || three (step (step (sites xs)))

set_option maxHeartbeats 700000 in
private theorem table : ∀ x y z : Fin 5, passed (one (chain x y z)) = true := by
  decide +kernel

private theorem near (x y z : Fin 5) : Next (step (sites (chain x y z))) := by
  apply congrNext (oneEq (xs := chain x y z) ?_)
  · have p := table x y z
    simp only [passed,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at p
    rcases p with ((((a|a)|a)|a)|a)|a
    · exact .inl ⟨_,a,fun _ => rfl⟩
    · exact .inr (.inl (five _ (.inl a)))
    · exact .inr (.inl (five _ (.inr a)))
    · exact .inr (.inr (threeSolid 0 (by decide) a))
    · exact .inr (.inr (threeSolid 1 (by decide) a))
    · exact .inr (.inr (threeSolid 2 (by decide) a))
  · intro i mem
    simp only [chain,List.mem_cons,List.not_mem_nil,or_false] at mem
    omega


private theorem chainAt {a b c d : Int} (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (p : b ≤ a+4) (q : c ≤ b+4) (r : d ≤ c+4) :
    Next (step (sites [a,b,c,d])) := by
  let x : Fin 5 := ⟨(b-a).toNat,by omega⟩
  let y : Fin 5 := ⟨(c-b).toNat,by omega⟩
  let z : Fin 5 := ⟨(d-c).toNat,by omega⟩
  have m : (chain x y z).map (a + ·) = [a,b,c,d] := by
    simp only [chain,List.map_cons,List.map_nil,x,y,z,List.cons.injEq]
    exact ⟨by omega,by omega,by omega,by omega,trivial⟩
  have h := shiftList a (chain x y z)
  rw [m] at h
  exact shiftNext (shiftStep h.symm) (near x y z)

private theorem unionAt (xs ys : List Int) (i : Int) :
    sites (xs ++ ys) i = (sites xs i || sites ys i) := by
  apply Bool.eq_iff_iff.mpr
  simp [sites]

/-- Across a gap greater than four there is no common receiver. -/
private theorem apart (xs ys : List Int) (k : Int)
    (l : ∀ j ∈ xs, j ≤ k) (r : ∀ j ∈ ys, k+4 < j) (i : Int) :
    step (sites (xs ++ ys)) i = (step (sites xs) i || step (sites ys) i) := by
  unfold step
  rw [unionAt,unionAt,unionAt,unionAt]
  by_cases b : i ≤ k+2
  · have off (j : Int) (hj : j ≤ k+4) : sites ys j = false := by
      cases on : sites ys j
      · rfl
      · have := r j (List.contains_iff_mem.mp on)
        omega
    rw [off (i-2) (by omega),off (i-1) (by omega),off (i+1) (by omega),off (i+2) (by omega)]
    simp only [show fire false false false false = false by rfl,Bool.or_false]
  · have off (j : Int) (hj : k < j) : sites xs j = false := by
      cases on : sites xs j
      · rfl
      · have := l j (List.contains_iff_mem.mp on)
        omega
    rw [off (i-2) (by omega),off (i-1) (by omega),off (i+1) (by omega),off (i+2) (by omega)]
    simp only [Bool.false_or]
    rfl

private theorem alone (a i : Int) : step (sites [a]) i = false := by
  have p : Same (step (sites [0])) (sites []) := checked rfl (fun _ => rfl)
  have h := shiftList a [0]
  simp only [List.map_cons,List.map_nil,Int.add_zero] at h
  exact (shiftStep h.symm i).trans (p _)

private theorem pair (a b : Int) (ab : a ≤ b) : Few 2 (step (sites [a,b])) := by
  by_cases far : a+4 < b
  · refine ⟨[],by decide,fun i => ?_⟩
    have w := apart [a] [b] a (by simp) (by simpa) i
    rw [alone,alone] at w
    exact w
  have h := shiftList a [0,b-a]
  simp only [List.map_cons,List.map_nil,Int.add_zero,show a+(b-a) = b by omega] at h
  apply shiftFew (shiftStep h.symm)
  rcases (show b-a=0 ∨ b-a=1 ∨ b-a=2 ∨ b-a=3 ∨ b-a=4 by omega) with u|u|u|u|u <;> rw [u]
  · exact ⟨[],by decide,checked rfl (fun _ => rfl)⟩
  · exact ⟨[-1,2],by decide,checked rfl (fun _ => rfl)⟩
  · exact ⟨[1],by decide,checked rfl (fun _ => rfl)⟩
  · exact ⟨[1,2],by decide,checked rfl (fun _ => rfl)⟩
  · exact ⟨[2],by decide,checked rfl (fun _ => rfl)⟩

private theorem rightEnd {a b c d : Int} (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (p : b ≤ a+4) (q : c ≤ b+4) : Next (step (sites [a,b,c,d])) := by
  by_cases r : d ≤ c+4
  · exact chainAt ab bc cd p q r
  apply congrNext _ (chainAt ab bc (Int.le_refl c) p q (by omega))
  have drop : Same (sites [a,b,c]) (sites [a,b,c,c]) := by
    intro i
    apply Bool.eq_iff_iff.mpr
    simp [sites]
  intro i
  have h := apart [a,b,c] [d] c (by simp; omega) (by simp; omega) i
  rw [alone,Bool.or_false] at h
  exact h.trans (drop.step i)

private theorem ordered {a b c d : Int} (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) :
    Next (step (sites [a,b,c,d])) := by
  by_cases q : c ≤ b+4
  · by_cases p : b ≤ a+4
    · exact rightEnd ab bc cd p q
    apply congrNext _ (rightEnd (Int.le_refl b) bc cd (by omega) q)
    have drop : Same (sites [b,c,d]) (sites [b,b,c,d]) := by
      intro i
      apply Bool.eq_iff_iff.mpr
      simp [sites]
    intro i
    have h := apart [a] [b,c,d] a (by simp) (by simp; omega) i
    rw [alone,Bool.false_or] at h
    exact h.trans (drop.step i)
  · obtain ⟨xs,x,w⟩ := pair a b ab
    obtain ⟨ys,y,v⟩ := pair c d cd
    left
    refine ⟨xs++ys,by rw [List.length_append]; omega,fun i => ?_⟩
    have h := apart [a,b] [c,d] b (by simp; omega) (by simp; omega) i
    rw [w i,v i,← unionAt] at h
    exact h

private theorem next {s : State} (small : Few 4 s) : Next (step s) := by
  obtain ⟨xs,len,h⟩ := small
  let cmp := fun x y : Int => decide (x ≤ y)
  have v : Same s (sites (xs.mergeSort cmp)) := by
    apply h.trans
    intro i
    apply Bool.eq_iff_iff.mpr
    simp [sites]
  have p : (xs.mergeSort cmp).Pairwise (· ≤ ·) := by
    have q := List.pairwise_mergeSort (le:=cmp) (by simp [cmp]; intros; omega)
      (by simp [cmp]; intros; omega) xs
    simpa [cmp] using q
  have k : (xs.mergeSort cmp).length ≤ 4 := by simpa using len
  generalize xs.mergeSort cmp = l at p v k
  match l with
  | [] => exact .inl ⟨[],by decide,v.step.trans (checked rfl (fun _ => rfl))⟩
  | [a] => exact .inl ⟨[],by decide,v.step.trans (alone a)⟩
  | [a,b] =>
    obtain ⟨l,len,z⟩ := pair a b (by simpa [List.pairwise_cons] using p)
    exact .inl ⟨l,by omega,v.step.trans z⟩
  | [a,b,c] =>
    have e : Same (sites [a,b,c]) (sites [a,b,c,c]) := by
      intro i
      apply Bool.eq_iff_iff.mpr
      simp [sites]
    simp [List.pairwise_cons] at p
    exact congrNext (v.trans e).step (ordered (by omega) (by omega) (Int.le_refl c))
  | [a,b,c,d] =>
    simp [List.pairwise_cons] at p
    exact congrNext v.step (ordered (by omega) (by omega) (by omega))
  | _::_::_::_::_::_ => simp at k


private theorem later (s : State) (t n : Nat) :
    Same (evolve (evolve s t) n) (evolve s (t+n)) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => exact ih.step

private theorem stays {s : State} (q : Locked s) : Locked (step s) := by
  obtain ⟨⟨xs,len,d,h⟩,p,f⟩ := q
  exact ⟨p,⟨xs,len,d,f.trans h⟩,f.step⟩

/-- The first crossing of four either locks in five or forces a solid triple. -/
theorem firstCross {s : State} (f : Few 4 s) (more : ¬ Few 4 (step s)) :
    Locked (step s) ∨ Soon (step s) :=
  (next f).resolve_left more

theorem quietBound {s : State} (f : Few 4 s) (quiet : ¬ Spreads s) (t : Nat) :
    Few 5 (evolve s t) := by
  have p : Few 4 (evolve s t) ∨ Locked (evolve s t) := by
    induction t with
    | zero => exact .inl f
    | succ t ih =>
      rcases ih with p|p
      · rcases next p with r|r|⟨n,_,i,u⟩
        · exact .inl r
        · exact .inr r
        · apply False.elim
          apply quiet
          refine ⟨t+1+n,i,fun j l v => ?_⟩
          exact (later s (t+1) n j).symm.trans (u j l v)
      · exact .inr (stays p)
  rcases p with ⟨xs,len,h⟩|p
  · exact ⟨xs,by omega,h⟩
  · obtain ⟨xs,len,_,v⟩ := p.1
    exact ⟨xs,by omega,v⟩

private theorem bounded {s : State} {n : Nat} (h : Few n s) : ∃ l r, Supported s l r := by
  obtain ⟨xs,len,p⟩ := h
  have b : ∃ l r, ∀ j ∈ xs, l ≤ j ∧ j ≤ r := by
    clear p len
    induction xs with
    | nil => exact ⟨0,0,by simp⟩
    | cons x xs ih =>
      obtain ⟨l,r,b⟩ := ih
      refine ⟨min x l,max x r,fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with eq | mem
      · omega
      · have := b j mem
        omega
  obtain ⟨l,r,z⟩ := b
  exact ⟨l,r,fun j hj => z j (List.contains_iff_mem.mp ((p j).symm.trans hj))⟩

/-- Even an arbitrarily late, exactly repeating two-phase tail is small. -/
theorem periodicFour {s : State} (f : Few 4 s) (t : Nat)
    (per : Same (step (step (evolve s t))) (evolve s t)) :
    Few 5 (evolve s t) := by
  apply quietBound f
  rintro ⟨n,i,v⟩
  obtain ⟨l,r,b⟩ := bounded f
  have p (k : Nat) : Same (evolve s (t+k+k)) (evolve s t) := by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      rw [show t+(k+1)+(k+1) = t+k+k+1+1 by omega]
      exact ih.step.step.trans per
  let j := r+(t:Int)+1
  let k := n+(j-i).natAbs
  let d := t+k+k-n
  have lit := grows _ _ v d j (by unfold d k; omega) (by unfold d k; omega)
  have e := (later s n d j).symm.trans lit
  rw [show n+d = t+k+k by unfold d k; omega,p k] at e
  have := (supportGrowsAtMost _ _ _ b t _ e).2
  unfold j at this
  omega

private theorem card {xs ys : List Int} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp nd
    have present := sub (.head _ : x ∈ x :: xs)
    have inc : xs ⊆ ys.erase x := by
      intro y hy
      have ne : y ≠ x := fun h => fresh (h ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub (.tail _ hy))
    have h := ih distinct inc
    rw [List.length_erase_of_mem present] at h
    cases ys with
    | nil => contradiction
    | cons => simpa using h

theorem tooMany {s : State} {n : Nat} {xs : List Int} (f : Few n s)
    (nd : xs.Nodup) (count : n < xs.length) (on : ∀ i ∈ xs, s i = true) : False := by
  obtain ⟨ys,len,e⟩ := f
  have h := card (ys:=ys) nd (fun {i} v => List.contains_iff_mem.mp ((e i).symm.trans (on i v)))
  omega

/-- Not even a different supply meeting the four-port contract of
LeastSupply can be reached by waiting after an arbitrary placement of four. -/
theorem noSupply {s : State} (f : Few 4 s) (t : Nat) {q : Bool → State}
    (h : LeastSupply.Supplies q) (b : Bool) : ¬ Same (evolve s t) (q b) := by
  intro e
  have per : Same (step (step (evolve s t))) (evolve s t) := by
    apply (e.step.trans (h.idle b)).step.trans
    rw [← Bool.not_not b] at e
    exact (h.idle (!b)).trans e.symm
  have five := periodicFour f t per
  have on : ∀ i, FixedContact.small b true i = true → evolve s t i = true :=
    fun i hi => (e i).trans (LeastSupply.least h b i hi)
  cases b
  · exact tooMany (xs:=[-11,-8,-7,-4,-3,0]) five (by decide) (by decide)
      (fun i m => on i (List.contains_iff_mem.mpr m))
  · exact tooMany (xs:=[-10,-9,-6,-5,-2,-1]) five (by decide) (by decide)
      (fun i m => on i (List.contains_iff_mem.mpr m))

/-- The fifth site can actually be produced by four. -/
theorem attainsFive :
    let s := sites [0,1,5,8]
    Few 4 s ∧ Locked (step s) ∧ ¬ Few 4 (step s) := by
  intro s
  have h : Same (step s) (sites fiveL) := checked rfl (fun _ => rfl)
  have e := funext h
  refine ⟨⟨_,by decide,fun _ => rfl⟩,e.symm ▸ five fiveL (.inl rfl),fun f => ?_⟩
  exact tooMany (xs:=fiveL) f (by decide) (by decide)
    (fun i m => (h i).trans (List.contains_iff_mem.mpr m))

/-- Five initial sites suffice to reach the least supply in one tick. -/
theorem attainsSix :
    let s := sites [-10,-9,-5,-2,-1]
    Few 5 s ∧ Same (step s) (FixedContact.small false true) :=
  ⟨⟨_,by decide,fun _ => rfl⟩,checked rfl (fun _ => rfl)⟩

#print axioms firstCross
#print axioms quietBound
#print axioms periodicFour
#print axioms noSupply
#print axioms attainsFive
#print axioms attainsSix

end ReturnFuel.Seed
