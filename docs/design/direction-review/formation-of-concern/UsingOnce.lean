import SharedStock

/- A characterization for arbitrary lengths and ratios. Assign distinct
outcomes to some rows that actually offer them. An unassigned row cannot
offer an outcome assigned later. The direction of the strict count matters:
on ties, the first menu is scanned first. -/

set_option autoImplicit false
namespace OrbitAudit.Stock

variable {S X : Type} {A B : List S} {d : List (S → X)} {xs spent : List X}

def point (b : Bool) : Nat := if b then 1 else 0

def left (r : List (Entry X)) := r.countP (fun e => e.2.1)
def right (r : List (Entry X)) := r.countP (fun e => e.2.2)

theorem leftStep (e : Entry X) (r : List (Entry X)) :
    left (e::r) = left r + point e.2.1 := by rw [left,List.countP_cons]; rfl

theorem rightStep (e : Entry X) (r : List (Entry X)) :
    right (e::r) = right r + point e.2.2 := by rw [right,List.countP_cons]; rfl

private theorem menuMax (w : X → Nat) (l r : List X) :
    evalSet w (l ++ r) = max (evalSet w l) (evalSet w r) := by
  have h : ∀ z, evalSet w (l ++ r) ≤ z ↔ evalSet w l ≤ z ∧ evalSet w r ≤ z := by
    intro z
    rw [belowAll,List.forall_mem_append,belowAll,belowAll]
  apply Nat.le_antisymm
  · rw [h]; omega
  have := (h _).mp (Nat.le_refl _)
  omega

private theorem collected (w : X → Nat) (l : List X) {x : X} (got : collect w l = some x) :
    x ∈ l ∧ w x = evalSet w l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [collect] at got
    change x ∈ a::l ∧ w x = natMax (w a) (evalSet w l)
    split at got
    · have he : a = x := Option.some.inj got
      subst a
      refine ⟨List.mem_cons_self ..,?_⟩
      unfold natMax
      split <;> omega
    obtain ⟨mem,eq⟩ := ih got
    refine ⟨List.mem_cons_of_mem _ mem,?_⟩
    unfold natMax
    split <;> omega

private theorem gotOne (w : X → Nat) (l : List X) (pos : 0 < evalSet w l) :
    ∃ x, collect w l = some x := by
  induction l with
  | nil => simp [evalSet,foldNatMax] at pos
  | cons x xs ih =>
    rw [collect]
    split
    · exact ⟨_,rfl⟩
    · exact ih (by omega)

/-- Scanning L first on ties is used here. -/
private theorem rightOnly (w : X → Nat) (l r : List X) {x : X}
    (positive : 0 < w x) (got : collect w (l ++ r) = some x) (missing : x ∉ l) :
    evalSet w l < evalSet w r := by
  induction l with
  | nil =>
    rw [List.nil_append] at got
    change 0 < evalSet w r
    exact (collected w _ got).2 ▸ positive
  | cons a l ih =>
    rw [List.cons_append,collect] at got
    split at got
    · exact False.elim (missing (List.mem_cons.mpr (.inl (Option.some.inj got).symm)))
    have h := ih got (fun e => missing (List.mem_cons_of_mem _ e))
    rename_i low
    rw [menuMax] at low
    change natMax (w a) (evalSet w l) < evalSet w r
    unfold natMax
    split <;> omega

variable [DecidableEq X]

/-- Scores do not occur in the assignment rules. The list indexes only
outcomes assigned a positive score when the assignment is realized. -/
inductive Allocation (A B : List S) :
    List (S → X) → List X → Nat → Nat → Prop
  | done : Allocation A B [] [] 0 0
  | skip {m : S → X} {d ys a b} (clear : ∀ y ∈ ys, ¬ offered A B m y)
      (more : Allocation A B d ys a b) : Allocation A B (m::d) ys a b
  | take {m : S → X} {d ys a b} (x : X) (here : offered A B m x) (once : x ∉ ys)
      (more : Allocation A B d ys a b) :
      Allocation A B (m::d) (x::ys) (a + point (flag A B m x)) (b + point (flag B A m x))


private theorem together (m : S → X) (z : X) :
    z ∈ openTo A m spent ++ openTo B m spent ↔ offered A B m z ∧ z ∉ spent := by
  rw [List.mem_append,accessible,accessible,offered,or_and_right]

omit [DecidableEq X] in
/-- A row containing only zero scores may consume a zero, but cannot
consume anything in a later positive allocation. -/
private theorem zeroEvent (w : X → Nat) {l r : List X}
    (zero : evalSet w (l ++ r) = 0) :
    (event w l r).2.1 = false ∧ (event w l r).2.2 = false := by
  rw [menuMax] at zero
  have lhs : evalSet w l = 0 := by omega
  have rhs : evalSet w r = 0 := by omega
  simp [event,strictlyPrefersB,lhs,rhs]
  rfl

private theorem unchanged (w : X → Nat) {m : S → X}
    (clear : ∀ y ∈ xs, ¬ offered A B m y) (new : ∀ y ∈ xs, y ∉ spent) :
    ∀ y ∈ xs, y ∉
      (event w (openTo A m spent) (openTo B m spent)).1.toList ++ spent := by
  intro y hy bad
  rcases List.mem_append.mp bad with now | prior
  · change y ∈ (collect w (openTo A m spent ++ openTo B m spent)).toList at now
    cases he : collect w (openTo A m spent ++ openTo B m spent) with
    | none => simp [he] at now
    | some z =>
      have eq : y = z := by simpa [he] using now
      subst z
      exact clear y hy ((together ..).mp (collected w _ he).1).1
  exact new y hy prior

private theorem recorded (w : X → Nat) (m : S → X) (x : X)
    (pos : 0 < w x) (got : collect w (openTo A m spent ++ openTo B m spent) = some x) :
    point (event w (openTo A m spent) (openTo B m spent)).2.1 ≤ point (flag A B m x) ∧
    point (flag B A m x) ≤ point (event w (openTo A m spent) (openTo B m spent)).2.2 := by
  obtain ⟨mem,hi⟩ := collected w _ got
  obtain ⟨either,free⟩ := (together ..).mp mem
  rw [menuMax] at hi
  constructor
  · by_cases yes : strictlyPrefersB w (openTo B m spent) (openTo A m spent) = true
    · have no : x ∉ B.map m := by
        intro bad
        have hb : x ∈ openTo B m spent := (accessible ..).mpr ⟨bad,free⟩
        have atMost := (belowAll w (openTo B m spent) _).mp (Nat.le_refl _) x hb
        rw [strictlyPrefersB,Nat.blt_eq] at yes
        omega
      have own := (flag_iff (A := A) (B := B) m x).mpr ⟨Or.resolve_right either no,no⟩
      simp [event,yes,own]
    simp [event,point,yes]
  · by_cases own : flag B A m x = true
    · have missing : x ∉ openTo A m spent :=
        fun bad => ((flag_iff m x).mp own).2 ((accessible ..).mp bad).1
      have yes : strictlyPrefersB w (openTo A m spent) (openTo B m spent) = true := by
        rw [strictlyPrefersB,Nat.blt_eq]
        exact rightOnly w _ _ pos got missing
      simp [event,yes,own]
    simp [point,own]

/-- Round a realized trace to an allocation. A strict win on the left
survives. A new strict win on the right cannot appear. -/
theorem allocate (w : X → Nat) (spent : List X) (d : List (S → X)) (A B : List S) :
    ∃ ys a b, Allocation A B d ys a b ∧
      (∀ y ∈ ys, y ∉ spent ∧ 0 < w y) ∧
      left (play A B w spent d) ≤ a ∧ b ≤ right (play A B w spent d) := by
  induction d generalizing spent with
  | nil => exact ⟨[],0,0,.done,by simp,Nat.le_refl _,Nat.le_refl _⟩
  | cons m ms ih =>
    let l := openTo A m spent
    let r := openTo B m spent
    let e := event w l r
    obtain ⟨ys,a,b,alloc,new,ha,hb⟩ := ih (e.1.toList ++ spent)
    have free : ∀ y ∈ ys, y ∉ spent ∧ 0 < w y := by
      intro y hy
      exact ⟨fun bad => (new y hy).1 (List.mem_append_right _ bad),(new y hy).2⟩
    rw [play]
    simp only [leftStep,rightStep]
    by_cases positive : 0 < evalSet w (l ++ r)
    · obtain ⟨x,got⟩ := gotOne w _ positive
      obtain ⟨mem,high⟩ := collected w _ got
      obtain ⟨here,hx⟩ := (together ..).mp mem
      have pos : 0 < w x := by rwa [high]
      have once : x ∉ ys := by
        intro hy
        have bad := (new x hy).1
        have eq : e.1 = some x := got
        rw [eq] at bad
        exact bad (List.mem_cons_self ..)
      obtain ⟨x1,x2⟩ := recorded w m x pos got
      refine ⟨x::ys,_,_,.take x here once alloc,?_,Nat.add_le_add ha x1,Nat.add_le_add hb x2⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | old
      · exact ⟨hx,pos⟩
      exact free y old
    have zero := Nat.eq_zero_of_le_zero (Nat.le_of_not_gt positive)
    have clear : ∀ y ∈ ys, ¬ offered A B m y := by
      intro y hy here
      have high := (belowAll w _ _).mp (Nat.le_of_eq zero) y
        ((together ..).mpr ⟨here,(free y hy).1⟩)
      exact Nat.not_le_of_gt (free y hy).2 high
    obtain ⟨zl,zr⟩ := zeroEvent w zero
    refine ⟨ys,a,b,.skip clear alloc,free,?_,?_⟩
    · exact (Nat.add_le_add ha (Nat.le_of_eq (congrArg point zl)))
    · exact Nat.le_trans hb (Nat.le_add_right _ _)


/-- Give descending scores to the assigned outcomes, zero elsewhere. -/
def levels (xs : List X) (z : X) : Nat := priority xs z - 1

private theorem absent {y : X} (notUsed : y ∉ xs) : levels xs y = 0 := by
  induction xs with
  | nil => rfl
  | cons x ys ih =>
    have ne : y ≠ x := fun e => notUsed (List.mem_cons.mpr (.inl e))
    unfold levels
    rw [priority,if_neg ne]
    exact ih fun bad => notUsed (List.mem_cons_of_mem _ bad)

/-- Every allocation is realizable with one fixed scoring. It is
unnecessary to postulate permissions to skip actions in the process. -/
theorem enact {a b : Nat} (alloc : Allocation A B d xs a b) (spent : List X)
    (w : X → Nat) (new : ∀ y ∈ xs, y ∉ spent) (same : ∀ z, z ∉ spent → w z = levels xs z) :
    left (play A B w spent d) = a ∧ right (play A B w spent d) = b := by
  induction alloc generalizing spent with
  | done => exact ⟨rfl,rfl⟩
  | @skip m ms ys a b clear _ ih =>
    let l := openTo A m spent
    let r := openTo B m spent
    let e := event w l r
    have low : evalSet w (l ++ r) = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply (belowAll _ _ _).mpr
      intro y hy
      obtain ⟨here,free⟩ := (together ..).mp hy
      rw [same y free,absent (fun h => clear y h here)]
      exact Nat.le_refl _
    obtain ⟨x1,x2⟩ := zeroEvent w low
    have match' : ∀ z, z ∉ e.1.toList ++ spent → w z = levels ys z :=
      fun z hz => same z (fun bad => hz (List.mem_append_right _ bad))
    obtain ⟨le,ri⟩ := ih _ (unchanged w clear new) match'
    change left (e :: play A B w (e.1.toList ++ spent) ms) = a ∧
      right (e :: play A B w (e.1.toList ++ spent) ms) = b
    change e.2.1 = false at x1
    change e.2.2 = false at x2
    rw [leftStep,rightStep,le,ri,x1,x2]
    exact ⟨rfl,rfl⟩
  | @take m ms ys a b x here once _ ih =>
    have free := new x (List.mem_cons_self ..)
    have high : w x = ys.length + 1 := by
      rw [same x free,levels,priority,if_pos rfl]
      omega
    have chosen := topEvent w m x (by omega) free here (by
      intro z hz ne
      rw [same z hz,levels,priority,if_neg ne,high]
      have := bounds ys z
      omega)
    have avail : ∀ y ∈ ys, y ∉ x::spent := by
      intro y hy bad
      rcases List.mem_cons.mp bad with rfl | old
      · exact once hy
      exact new y (List.mem_cons_of_mem _ hy) old
    have match' : ∀ z, z ∉ x::spent → w z = levels ys z := by
      intro z hz
      rw [same z (fun bad => hz (List.mem_cons_of_mem _ bad)),levels,priority,
        if_neg (fun he => hz (List.mem_cons.mpr (.inl he)))]
      rfl
    obtain ⟨le,ri⟩ := ih _ avail match'
    rw [play]
    simp only [chosen,leftStep,rightStep]
    exact ⟨congrArg (· + point (flag A B m x)) le,
      congrArg (· + point (flag B A m x)) ri⟩

/-- Exact test for the once-only, first-menu-first process. No restriction
on the number of rows, menu overlap, empty menus, or repeated outcomes. -/
theorem dynamic_iff (A B : List S) (d : List (S → X)) (k : Nat) :
    (∀ w : X → Nat, k * left (play A B w [] d) ≤ right (play A B w [] d)) ↔
    (∀ ys a b, Allocation A B d ys a b → k * a ≤ b) := by
  constructor
  · intro universal ys a b alloc
    obtain ⟨l,r⟩ := enact alloc [] (levels ys) (by simp) (fun _ _ => rfl)
    rw [← l,← r]
    exact universal _
  · intro enough w
    obtain ⟨ys,a,b,alloc,_,l,r⟩ := allocate w [] d A B
    exact Nat.le_trans (Nat.mul_le_mul_left _ l) (Nat.le_trans (enough ys a b alloc) r)



private def available (A B : List S) (m : S → X) := A.map m ++ B.map m

omit [DecidableEq X] in
private theorem available_iff (m : S → X) (x : X) :
    x ∈ available A B m ↔ offered A B m x := List.mem_append

/-- Enumerate from the end, so all prizes promised for later use are
known when deciding which extensions to the previous row are feasible. -/
def testWith (A B : List S) :
    List (S → X) → (List X → Nat → Nat → Bool) → Bool
  | [], accept => accept [] 0 0
  | m::ms, accept =>
      testWith A B ms fun ys a b =>
        (if ys.all (fun y => decide (y ∉ available A B m)) then accept ys a b else true) &&
        (available A B m).all (fun x =>
          if x ∈ ys then true else
            accept (x::ys) (a + point (flag A B m x)) (b + point (flag B A m x)))

theorem testWith_iff (A B : List S) (d : List (S → X))
    (accept : List X → Nat → Nat → Bool) :
    testWith A B d accept = true ↔
      ∀ ys a b, Allocation A B d ys a b → accept ys a b = true := by
  induction d generalizing accept with
  | nil =>
    rw [testWith]
    constructor
    · intro h ys a b alloc
      cases alloc
      exact h
    · exact fun h => h _ _ _ .done
  | cons m ms ih =>
    rw [testWith,ih]
    simp only [Bool.and_eq_true,List.all_eq_true,available_iff]
    constructor
    · intro ok ys a b alloc
      cases alloc with
      | skip clear more =>
        have skip := (ok _ _ _ more).1
        split at skip
        · exact skip
        · rename_i blocked
          exact False.elim (blocked fun y hy => decide_eq_true
            fun mem => clear y hy ((available_iff m y).mp mem))
      | take x here once more =>
        have take := (ok _ _ _ more).2 x here
        rwa [if_neg once] at take
    · intro ok ys a b more
      constructor
      · split
        · rename_i clear
          exact ok _ _ _ (.skip (fun y hy bad => of_decide_eq_true (clear y hy)
            ((available_iff m y).mpr bad)) more)
        · rfl
      · intro x here
        split
        · rfl
        · rename_i once
          exact ok _ _ _ (.take x here once more)

def test (A B : List S) (k : Nat) (d : List (S → X)) : Bool :=
  testWith A B d fun _ a b => decide (k * a ≤ b)

theorem test_iff (A B : List S) (k : Nat) (d : List (S → X)) :
    test A B k d = true ↔
      ∀ w : X → Nat, k * left (play A B w [] d) ≤ right (play A B w [] d) := by
  rw [test,testWith_iff,dynamic_iff]
  simp only [decide_eq_true_eq]

#print axioms allocate
#print axioms enact
#print axioms dynamic_iff
#print axioms testWith_iff
#print axioms test_iff

/-- When every score is positive there are no unassigned nonempty rows.
Give the actual withdrawals descending priority and leave every other
prize above zero. This avoids the zero-valued extension used by enact. -/
theorem reprice {w : X → Nat} (positive : ∀ z, 0 < w z) (A B : List S)
    (d : List (S → X)) (spent : List X) :
    ∃ xs : List X, ∀ v : X → Nat, (∀ z, z ∉ spent → v z = priority xs z) →
      left (play A B w spent d) ≤ right (play B A v spent d) ∧
      left (play B A v spent d) ≤ right (play A B w spent d) := by
  induction d generalizing spent with
  | nil => exact ⟨[],fun _ _ => ⟨Nat.le_refl _,Nat.le_refl _⟩⟩
  | cons m ms ih =>
    let l := openTo A m spent
    let r := openTo B m spent
    by_cases has : 0 < evalSet w (l ++ r)
    · obtain ⟨x,got⟩ := gotOne w _ has
      obtain ⟨here,free⟩ := (together ..).mp (collected w _ got).1
      obtain ⟨xs,tail⟩ := ih (x::spent)
      refine ⟨x::xs,?_⟩
      intro v same
      have high : v x = xs.length + 2 := by rw [same _ free,priority,if_pos rfl]
      have later : ∀ z, z ∉ x::spent → v z = priority xs z := by
        intro z hz
        rw [same z (fun bad => hz (List.mem_cons_of_mem _ bad)),priority,
          if_neg (fun he => hz (List.mem_cons.mpr (.inl he)))]
      have chosen := topEvent (A := B) (B := A) v m x (by omega) free (Or.symm here) (by
        intro z hz ne
        rw [same z hz,priority,if_neg ne,high]
        have := bounds xs z
        omega)
      obtain ⟨a,b⟩ := tail v later
      obtain ⟨aa,bb⟩ := recorded w m x (positive x) got
      have eq : (event w (openTo A m spent) (openTo B m spent)).1 = some x := got
      simp only [play,chosen,eq,leftStep,rightStep]
      exact ⟨Nat.add_le_add a aa,Nat.add_le_add b bb⟩
    · have empty : l ++ r = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro z hz
        have le := (belowAll w _ _).mp (Nat.le_of_not_gt has) z hz
        exact Nat.not_le_of_gt (positive z) le
      have l0 : openTo A m spent = [] := (List.append_eq_nil_iff.mp empty).1
      have r0 : openTo B m spent = [] := (List.append_eq_nil_iff.mp empty).2
      obtain ⟨xs,tail⟩ := ih spent
      refine ⟨xs,?_⟩
      intro v same
      simp only [play,l0,r0,leftStep,rightStep]
      exact tail v same

theorem tiedFirstPositive {k : Nat}
    (last : ∀ w : X → Nat, (∀ z, 0 < w z) →
      k * right (play B A w [] d) ≤ left (play B A w [] d)) :
    ∀ w : X → Nat, (∀ z, 0 < w z) →
      k * left (play A B w [] d) ≤ right (play A B w [] d) := by
  intro w pos
  obtain ⟨xs,repr⟩ := reprice pos A B d []
  obtain ⟨a,b⟩ := repr (priority xs) (fun _ _ => rfl)
  exact Nat.le_trans (Nat.mul_le_mul_left k a)
    (Nat.le_trans (last _ fun z => (bounds xs z).1) b)

#print axioms reprice
#print axioms tiedFirstPositive
end OrbitAudit.Stock
