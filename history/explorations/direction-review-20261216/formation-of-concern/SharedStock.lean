import TightRows

/- Static guarantees and a stock shared between the rows. A prize available
by two routes disappears from both upon collection. No choice rule has access
to future rows. All menu comparisons use the same evalSet as OrbitAudit. -/
set_option autoImplicit false
namespace OrbitAudit.Stock

variable {S X : Type} {A B : List S} {d : List (S → X)}

variable [DecidableEq X]

omit [DecidableEq X] in
private theorem restAcross {m : S → X} (h : across A B (m::d)) :
    across A B d := by
  intro n rest perm x hx row hr
  exact h n (m::rest) ((perm.cons m).trans (List.Perm.swap ..)) x hx row
    (List.mem_cons_of_mem _ hr)

omit [DecidableEq X] in
private theorem earlier {m n : S → X} {x : X} (h : across A B (m::d))
    (hn : n ∈ d) (on : only A B n x) : only B A m x := by
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp hn
  have perm : (m::(p ++ n::q)).Perm (n::m::(p ++ q)) :=
    (List.perm_middle.cons m).trans (List.Perm.swap ..)
  exact h n _ perm x on m (List.mem_cons_self ..)


/-- A list of witnesses, one per row. No numerical ranking yet. -/
def listed (A B : List S) : List (S → X) → List X → Prop
  | [], [] => True
  | m::ms, x::xs => only A B m x ∧ listed A B ms xs
  | _, _ => False

def shift : List (S → X) → List (S → X)
  | [] => []
  | m::ms => ms ++ [m]

section
omit [DecidableEq X]

theorem sameRows (d : List (S → X)) : (shift d).Perm d := by
  cases d with
  | nil => exact .nil
  | cons m ms => exact List.perm_append_comm

theorem getList (h : ∀ m ∈ d, ∃ x, only A B m x) :
    ∃ xs, listed A B d xs := by
  induction d with
  | nil => exact ⟨[],trivial⟩
  | cons m ms ih =>
    obtain ⟨x,hx⟩ := h m (List.mem_cons_self ..)
    obtain ⟨xs,ha⟩ := ih fun n hn => h n (List.mem_cons_of_mem _ hn)
    exact ⟨x::xs,hx,ha⟩

variable {xs : List X}

theorem fromList (plan : listed A B d xs) (x : X) (hx : x ∈ xs) :
    ∃ m ∈ d, only A B m x := by
  induction d generalizing xs with
  | nil => cases xs <;> simp [listed] at plan hx
  | cons m ms ih =>
    cases xs with
    | nil => contradiction
    | cons y ys =>
      rw [listed] at plan
      rcases List.mem_cons.mp hx with rfl | hy
      · exact ⟨m,List.mem_cons_self ..,plan.1⟩
      obtain ⟨n,hn,yes⟩ := ih plan.2 hy
      exact ⟨n,List.mem_cons_of_mem _ hn,yes⟩

theorem distinctPlan (h : across A B d) (plan : listed A B d xs) : xs.Nodup := by
  induction d generalizing xs with
  | nil => cases xs <;> simp_all [listed]
  | cons m ms ih =>
    cases xs with
    | nil => contradiction
    | cons x ys =>
      rw [listed] at plan
      refine List.nodup_cons.mpr ⟨?_, ih (restAcross h) plan.2⟩
      intro hx
      obtain ⟨n,hn,yes⟩ := fromList plan.2 x hx
      exact (earlier h hn yes).2 plan.1.1

private theorem passAlong (h : across A B d) (plan : listed A B d xs)
    (first : S → X) (x : X) (ne : d ≠ [])
    (front : ∀ m ∈ d, only B A m x)
    (back : ∀ y ∈ xs, only B A first y) : listed B A (d ++ [first]) (x::xs) := by
  induction d generalizing x xs with
  | nil => contradiction
  | cons m ms ih =>
    cases xs with
    | nil => contradiction
    | cons y ys =>
      rw [listed] at plan
      rw [List.cons_append,listed]
      refine ⟨front m (List.mem_cons_self ..), ?_⟩
      by_cases empty : ms = []
      · subst ms
        cases ys with
        | nil => exact ⟨back y (List.mem_cons_self ..), trivial⟩
        | cons => simp [listed] at plan
      exact ih (restAcross h) plan.2 y empty (h m ms (.refl _) y plan.1)
        fun z hz => back z (List.mem_cons_of_mem _ hz)

theorem rotatedPlan (large : 2 ≤ d.length) (h : across A B d)
    (plan : listed A B d xs) : listed B A (shift d) xs := by
  cases d with
  | nil => simp at large
  | cons m ms =>
    cases xs with
    | nil => contradiction
    | cons x ys =>
      rw [listed] at plan
      apply passAlong (restAcross h) plan.2 m x
      · rintro rfl
        simp at large
      · exact h m ms (.refl _) x plan.1
      · intro y hy
        obtain ⟨n,hn,yes⟩ := fromList plan.2 y hy
        exact earlier h hn yes

end


/-- Actual choices see only currently available outcomes. The stock is
shared across rows and sides, and one occurrence spent removes every
route to that outcome. A tied maximum is selected by first position. -/
def openTo (L : List S) (m : S → X) (spent : List X) : List X :=
  (L.map m).filter (fun z => decide (z ∉ spent))

def collect (w : X → Nat) : List X → Option X
  | [] => none
  | x::xs => if evalSet w xs ≤ w x then some x else collect w xs

abbrev Entry (X : Type) := Option X × Bool × Bool

def event (w : X → Nat) (left right : List X) : Entry X :=
  (collect w (left ++ right), strictlyPrefersB w right left, strictlyPrefersB w left right)

def play (A B : List S) (w : X → Nat) (spent : List X) :
    List (S → X) → List (Entry X)
  | [] => []
  | m::ms =>
    let e := event w (openTo A m spent) (openTo B m spent)
    e :: play A B w (e.1.toList ++ spent) ms

def leftWin (x : X) : Entry X := (some x, true, false)
def rightWin (x : X) : Entry X := (some x, false, true)

theorem accessible (m : S → X) (spent : List X) (z : X) :
    z ∈ openTo A m spent ↔ z ∈ A.map m ∧ z ∉ spent := by
  simp [openTo]

section
omit [DecidableEq X]

theorem belowAll (w : X → Nat) (l : List X) (n : Nat) :
    evalSet w l ≤ n ↔ ∀ z ∈ l, w z ≤ n := by
  induction l with
  | nil => simp [evalSet, foldNatMax]
  | cons x l ih =>
    change natMax (w x) (evalSet w l) ≤ n ↔ _
    rw [List.forall_mem_cons, ← ih]
    unfold natMax
    split <;> omega

theorem takesMax (w : X → Nat) (l : List X) {x : X}
    (hx : x ∈ l) (top : ∀ y ∈ l, y ≠ x → w y < w x) : collect w l = some x := by
  induction l with
  | nil => contradiction
  | cons y ys ih =>
    rw [collect]
    by_cases same : y = x
    · subst y
      rw [if_pos]
      apply (belowAll _ _ _).mpr
      intro z hz
      by_cases he : z = x
      · exact Nat.le_of_eq (congrArg w he)
      exact Nat.le_of_lt (top z (List.mem_cons_of_mem _ hz) he)
    · have hx' : x ∈ ys := (List.mem_cons.mp hx).resolve_left (Ne.symm same)
      have lo := top y (List.mem_cons_self ..) same
      have ht : ¬evalSet w ys ≤ w y :=
        fun le => Nat.not_le_of_gt lo ((belowAll _ _ _).mp le x hx')
      rw [if_neg ht]
      exact ih hx' (fun z hz => top z (List.mem_cons_of_mem _ hz))

end

/-- An outcome not on the list is still worth a positive amount. -/
def priority : List X → X → Nat
  | [], _ => 1
  | x::xs, z => if z = x then xs.length + 2 else priority xs z

theorem bounds (xs : List X) (z : X) :
    0 < priority xs z ∧ priority xs z ≤ xs.length + 1 := by
  induction xs with
  | nil => simp [priority]
  | cons x xs ih =>
    rw [priority,List.length_cons]
    split <;> omega


def offered (A B : List S) (m : S → X) (x : X) :=
  x ∈ A.map m ∨ x ∈ B.map m

variable {spent : List X}

def flag (A B : List S) (m : S → X) (x : X) : Bool :=
  decide (x ∈ A.map m ∧ x ∉ B.map m)

theorem flag_iff (m : S → X) (x : X) : flag A B m x = true ↔ only A B m x :=
  decide_eq_true_iff

def entry (A B : List S) (m : S → X) (x : X) : Entry X :=
  (some x, flag A B m x, flag B A m x)

private theorem atPeak (w : X → Nat) (m : S → X) (x : X) (pos : 0 < w x)
    (free : x ∉ spent) (mem : offered A B m x)
    (top : ∀ z, z ∉ spent → z ≠ x → w z < w x) :
    strictlyPrefersB w (openTo B m spent) (openTo A m spent) = flag A B m x := by
  apply Bool.eq_iff_iff.mpr
  rw [flag_iff,strictlyPrefersB,Nat.blt_eq,← peak_iff]
  constructor
  · rintro ⟨z,hz,_,hi⟩
    have no : x ∉ B.map m := by
      intro hb
      have lo := hi x ((accessible ..).mpr ⟨hb,free⟩)
      by_cases he : z = x
      · subst z; omega
      have h := top z ((accessible ..).mp hz).2 he
      omega
    exact ⟨Or.resolve_right mem no,no⟩
  · intro sole
    refine ⟨x,(accessible ..).mpr ⟨sole.1,free⟩,pos,?_⟩
    intro z hz
    obtain ⟨hb,open'⟩ := (accessible ..).mp hz
    exact top z open' fun he => sole.2 (he ▸ hb)

theorem topEvent (w : X → Nat) (m : S → X) (x : X) (pos : 0 < w x)
    (free : x ∉ spent) (mem : offered A B m x)
    (top : ∀ z, z ∉ spent → z ≠ x → w z < w x) :
    event w (openTo A m spent) (openTo B m spent) = entry A B m x := by
  have available : x ∈ openTo A m spent ++ openTo B m spent := by
    rcases mem with l | r
    · exact List.mem_append_left _ ((accessible ..).mpr ⟨l,free⟩)
    · exact List.mem_append_right _ ((accessible ..).mpr ⟨r,free⟩)
  have take := takesMax w _ available (by
    intro y hy
    rcases List.mem_append.mp hy with l | r
    · exact top _ ((accessible ..).mp l).2
    · exact top _ ((accessible ..).mp r).2)
  have rev : offered B A m x := Or.symm mem
  unfold event entry
  rw [take,atPeak w m x pos free mem top,atPeak w m x pos free rev top]

/-- A shared deletion can never create an exclusive route to a prize
formerly accessible to both parties on the same row. -/
theorem needed (spent : List X) (w : X → Nat)
    (wins : ∀ e ∈ play A B w spent d, e.2.1 = true) :
    ∀ m ∈ d, ∃ x, only A B m x := by
  induction d generalizing spent with
  | nil => simp
  | cons m ms ih =>
    rw [play] at wins
    let e := event w (openTo A m spent) (openTo B m spent)
    have first : strictlyPrefersB w (openTo B m spent) (openTo A m spent) = true :=
      wins _ (List.mem_cons_self ..)
    rw [strictlyPrefersB,Nat.blt_eq,← peak_iff] at first
    intro n hn
    rcases List.mem_cons.mp hn with rfl | h
    · obtain ⟨x,hx,_,top⟩ := first
      obtain ⟨offered,free⟩ := (accessible ..).mp hx
      refine ⟨x,offered,fun bad => ?_⟩
      exact Nat.lt_irrefl _ (top x ((accessible ..).mpr ⟨bad,free⟩))
    exact ih (e.1.toList ++ spent) (fun z hz => wins z (List.mem_cons_of_mem _ hz)) n h



omit [DecidableEq X] in
theorem listSize {xs : List X} (plan : listed A B d xs) : xs.length = d.length := by
  induction d generalizing xs with
  | nil => cases xs <;> simp_all [listed]
  | cons m ms ih =>
    cases xs with
    | nil => contradiction
    | cons x ys =>
      rw [listed] at plan
      exact congrArg Nat.succ (ih plan.2)

#print axioms sameRows
#print axioms rotatedPlan
#print axioms topEvent
#print axioms needed
end OrbitAudit.Stock
