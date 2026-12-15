import BeforeAssigningScores

/- What exactly is forced by k times as many strict wins at k+1 rows?
No equality of the row supports is assumed. The result uses only the labels
offered to the two sides before any assignment of scores. -/
set_option autoImplicit false
namespace OrbitAudit.Stock

variable {S X : Type} {A B : List S} {d : List (S → X)} {k : Nat}

/-- A prize accessible by one side and not by the other on this row. -/
def only (A B : List S) (m : S → X) (x : X) : Prop :=
  x ∈ A.map m ∧ x ∉ B.map m

/-- Removing *one occurrence* leaves all other rows, including repetitions. -/
def across (A B : List S) (d : List (S → X)) : Prop :=
  ∀ m rest, d.Perm (m::rest) → ∀ x, only A B m x → ∀ n ∈ rest, only B A n x

variable [DecidableEq X]

def highlight (x z : X) : Nat := if z = x then 1 else 0

private theorem highlighted (x : X) (m : S → X) :
    strictlyPrefersB (highlight x ∘ m) B A = true ↔ only A B m x := by
  rw [strictlyPrefersB, Nat.blt_eq, ← peak_iff]
  constructor
  · rintro ⟨a,ha,pos,hi⟩
    have xa : m a = x := by
      by_cases he : m a = x
      · exact he
      simp [Function.comp, highlight, he] at pos
    refine ⟨List.mem_map.mpr ⟨a,ha,xa⟩, ?_⟩
    intro hb
    obtain ⟨b,hb,xb⟩ := List.mem_map.mp hb
    have bad := hi b hb
    simp [Function.comp, xa, xb] at bad
  · rintro ⟨ha,hb⟩
    obtain ⟨a,ha,xa⟩ := List.mem_map.mp ha
    refine ⟨a,ha,by simp [Function.comp, highlight, xa], ?_⟩
    intro b mem
    have xb : m b ≠ x := fun he => hb (List.mem_map.mpr ⟨b,mem,he⟩)
    simp [Function.comp,highlight,xa,xb]

def won (A B : List S) (w : X → Nat) (m : S → X) : Bool :=
  strictlyPrefersB (w ∘ m) B A

def ratio (A B : List S) (d : List (S → X)) (k : Nat) (w : X → Nat) : Prop :=
  k * tally (scored d w) A B ≤ tally (scored d w) B A

section
omit [DecidableEq X]

private theorem counted (w : X → Nat) :
    tally (scored d w) A B = d.countP (won A B w) := by
  simp only [tally,scored,List.countP_map]
  rfl

private theorem opposite {m : S → X} {w : X → Nat} (win : won A B w m = true) :
    won B A w m ≠ true := by
  simp only [won,strictlyPrefersB,Nat.blt_eq,ne_eq] at *
  omega

theorem ratio_iff (len : d.length = k+1) (w : X → Nat) :
    ratio A B d k w ↔
      ∀ m rest, d.Perm (m::rest) → won A B w m = true → ∀ n ∈ rest, won B A w n = true := by
  rw [ratio,counted,counted]
  constructor
  · intro val m rest perm up
    rw [perm.countP_eq (won A B w),perm.countP_eq (won B A w),
      List.countP_cons, List.countP_cons, if_pos up, if_neg (opposite up),
      Nat.add_zero, Nat.mul_add, Nat.mul_one] at val
    have size := perm.length_eq
    rw [List.length_cons] at size
    exact List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length (by omega))
  · intro all
    by_cases pos : 0 < d.countP (won A B w)
    · obtain ⟨m,mem,up⟩ := List.countP_pos_iff.mp pos
      obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp mem
      have perm : (p ++ m::q).Perm (m::(p++q)) := List.perm_middle
      have rest := all m _ perm up
      have no := List.countP_eq_zero.mpr (fun n hn => opposite (rest n hn))
      rw [perm.countP_eq (won A B w),perm.countP_eq (won B A w),
        List.countP_cons, List.countP_cons, if_pos up, if_neg (opposite up),
        List.countP_eq_length.mpr rest, no, Nat.zero_add, Nat.mul_one]
      have size := perm.length_eq
      rw [List.length_cons] at size
      omega
    · rw [Nat.eq_zero_of_le_zero (Nat.le_of_not_gt pos), Nat.mul_zero]
      exact Nat.zero_le _

end

/-- At k+1 rows a single binary test per outcome already forces the
cross-row condition. No full coverage or disjointness of menus is assumed. -/
theorem forcedAcross (len : d.length = k+1)
    (tested : ∀ x : X, ratio A B d k (highlight x)) :
    across A B d := by
  intro m rest perm x hm n hn
  exact (highlighted x n).mp ((ratio_iff len _).mp (tested x) m rest perm
    ((highlighted x m).mpr hm) n hn)

theorem checkedAcross (len : d.length = k+1)
    (pass : Tiers.check A B k d.length d 0 0 = true) : across A B d :=
  forcedAcross len (fun x => (Tiers.universal_iff A B d k).mp pass (highlight x))


/-- The second condition compares ALL alternatives of the other row,
including ones shared by the two sides there. -/
def included (A B : List S) (d : List (S → X)) : Prop :=
  ∀ m rest, d.Perm (m::rest) → ∀ x, only A B m x →
    ∀ n ∈ rest, ∀ y ∈ A.map n, y ∈ B.map m

def two (x y z : X) : Nat := if z = x ∨ z = y then 1 else 0

theorem localTest (len : d.length = k+1)
    (tested : ∀ x y : X, ratio A B d k (two x y)) :
    across A B d ∧ included A B d := by
  constructor
  · apply forcedAcross len
    intro x
    have eq : two x x = highlight x := by funext z; simp [two,highlight]
    rw [← eq]
    exact tested x x
  · intro m rest perm x hx n hn y hy
    by_cases ok : y ∈ B.map m
    · exact ok
    have first : won A B (two x y) m = true := by
      rw [won,strictlyPrefersB,Nat.blt_eq,← peak_iff]
      obtain ⟨a,ha,he⟩ := List.mem_map.mp hx.1
      refine ⟨a,ha,by simp [Function.comp,two,he],?_⟩
      intro b hb
      have low : ¬(m b = x ∨ m b = y) := by
        rintro (h | h)
        · exact hx.2 (List.mem_map.mpr ⟨b,hb,h⟩)
        · exact ok (List.mem_map.mpr ⟨b,hb,h⟩)
      simp only [Function.comp_apply,two,if_neg low,he,true_or,if_true]
      exact Nat.zero_lt_succ _
    have later := (ratio_iff len _).mp (tested x y) m rest perm first n hn
    rw [won,strictlyPrefersB,Nat.blt_eq,← peak_iff] at later
    obtain ⟨b,_,_,top⟩ := later
    obtain ⟨a,ha,he⟩ := List.mem_map.mp hy
    have bad := top a ha
    simp [Function.comp,two,he] at bad
    split at bad <;> omega

omit [DecidableEq X] in
theorem fromLocal (len : d.length = k+1) (h : across A B d) (inc : included A B d)
    (w : X → Nat) : ratio A B d k w := by
  apply (ratio_iff len w).mpr
  intro m rest perm first n hn
  rw [won,strictlyPrefersB,Nat.blt_eq,← peak_iff] at first ⊢
  obtain ⟨a,ha,pos,top⟩ := first
  have own : only A B m (m a) := by
    refine ⟨List.mem_map_of_mem ha,fun ht => ?_⟩
    obtain ⟨b,hb,he⟩ := List.mem_map.mp ht
    have bad := top b hb
    simp [Function.comp,he] at bad
  obtain ⟨b,hb,he⟩ := List.mem_map.mp (h m rest perm _ own n hn).1
  refine ⟨b,hb,by simpa only [Function.comp_apply,he] using pos,?_⟩
  intro c hc
  have key := inc m rest perm _ own n hn (n c) (List.mem_map_of_mem hc)
  obtain ⟨e,hb',he'⟩ := List.mem_map.mp key
  simpa only [Function.comp_apply,he,he'] using top e hb'

/-- Two-level scores with at most two labels on the upper level suffice
in this k+1-row argument. Larger tables need not reduce this way. -/
theorem two_iff (len : d.length = k+1) :
    (∀ w : X → Nat, ratio A B d k w) ↔
    (∀ x y : X, ratio A B d k (two x y)) := by
  constructor
  · exact fun h x y => h (two x y)
  intro tested
  obtain ⟨h,inc⟩ := localTest len tested
  exact fromLocal len h inc

theorem structure_iff (len : d.length = k+1) :
    Tiers.check A B k d.length d 0 0 = true ↔ across A B d ∧ included A B d := by
  rw [Tiers.universal_iff]
  exact ⟨fun h => localTest len ((two_iff len).mp h),fun h => fromLocal len h.1 h.2⟩

#print axioms ratio_iff
#print axioms forcedAcross
#print axioms checkedAcross
#print axioms localTest
#print axioms fromLocal
#print axioms two_iff
#print axioms structure_iff

end OrbitAudit.Stock
