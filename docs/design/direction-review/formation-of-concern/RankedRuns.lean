import SharedStock

/- A second exact test by score compression. It also works when zero-valued
prizes are forbidden and for arbitrary Boolean questions about the realized
trace, including reversing the direction of a comparison. -/

set_option autoImplicit false
namespace OrbitAudit.Stock

variable {S X : Type} {A B : List S} {d : List (S → X)} {w v : X → Nat} {L : List X}

/-- Zero matters because an empty menu has value zero. -/
def sameOrder (L : List X) (w v : X → Nat) : Prop :=
  (∀ x ∈ L, (0 < w x ↔ 0 < v x)) ∧
  ∀ x ∈ L, ∀ y ∈ L, (w x < w y ↔ v x < v y)

private theorem compareMenus (ord : sameOrder L w v) {l r : List X}
    (hl : ∀ z ∈ l, z ∈ L) (hr : ∀ z ∈ r, z ∈ L) :
    evalSet w l < evalSet w r ↔ evalSet v l < evalSet v r := by
  rw [← peak_iff,← peak_iff]
  constructor
  · rintro ⟨x,hx,pos,high⟩
    exact ⟨x,hx,(ord.1 x (hr x hx)).mp pos,fun y hy =>
      (ord.2 y (hl y hy) x (hr x hx)).mp (high y hy)⟩
  · rintro ⟨x,hx,pos,high⟩
    exact ⟨x,hx,(ord.1 x (hr x hx)).mpr pos,fun y hy =>
      (ord.2 y (hl y hy) x (hr x hx)).mpr (high y hy)⟩

private theorem singleton (w : X → Nat) (x : X) : evalSet w [x] = w x := by
  change natMax (w x) 0 = w x
  unfold natMax
  split <;> omega

private theorem collect_eq (ord : sameOrder L w v) (l : List X) (hl : ∀ z ∈ l, z ∈ L) :
    collect w l = collect v l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have sub : ∀ z ∈ l, z ∈ L := fun z hz => hl z (List.mem_cons_of_mem _ hz)
    have one : ∀ z ∈ [x], z ∈ L := by simpa using hl x (List.mem_cons_self ..)
    have cmp := compareMenus ord one sub
    rw [singleton,singleton] at cmp
    rw [collect,collect,ih sub]
    split <;> split <;> first | rfl | omega

private theorem event_eq (ord : sameOrder L w v) {l r : List X}
    (hl : ∀ z ∈ l, z ∈ L) (hr : ∀ z ∈ r, z ∈ L) : event w l r = event v l r := by
  have both : ∀ z ∈ l ++ r, z ∈ L := by rw [List.forall_mem_append]; exact ⟨hl,hr⟩
  have ble : strictlyPrefersB w l r = strictlyPrefersB v l r := by
    apply Bool.eq_iff_iff.mpr
    rw [strictlyPrefersB,strictlyPrefersB,Nat.blt_eq,Nat.blt_eq]
    exact compareMenus ord hl hr
  have ale : strictlyPrefersB w r l = strictlyPrefersB v r l := by
    apply Bool.eq_iff_iff.mpr
    rw [strictlyPrefersB,strictlyPrefersB,Nat.blt_eq,Nat.blt_eq]
    exact compareMenus ord hr hl
  rw [event,event,ble,ale,collect_eq ord _ both]

variable [DecidableEq X]

theorem sameRun (ord : sameOrder L w v) (spent : List X)
    (includes : ∀ m ∈ d, ∀ z, offered A B m z → z ∈ L) :
    play A B w spent d = play A B v spent d := by
  induction d generalizing spent with
  | nil => rfl
  | cons m ms ih =>
    have here := includes m (List.mem_cons_self ..)
    have l : ∀ z ∈ openTo A m spent, z ∈ L :=
      fun z hz => here z (.inl ((accessible ..).mp hz).1)
    have r : ∀ z ∈ openTo B m spent, z ∈ L :=
      fun z hz => here z (.inr ((accessible ..).mp hz).1)
    simp only [play,event_eq ord l r]
    rw [ih _ (fun n hn => includes n (List.mem_cons_of_mem _ hn))]

section
omit [DecidableEq X]

/-- Count positive labels up to this score. Equal scores need not occupy
consecutive ranks. They need only remain equal. -/
def rank (L : List X) (w : X → Nat) (n : Nat) :=
  L.countP (fun z => decide (0 < w z ∧ w z ≤ n))

private theorem monotone (L : List X) (w : X → Nat) {n m : Nat} (h : n ≤ m) :
    rank L w n ≤ rank L w m := by
  apply List.countP_mono_left
  intro x _ yes
  rw [decide_eq_true_eq] at yes ⊢
  exact ⟨yes.1,Nat.le_trans yes.2 h⟩

private theorem rises (w : X → Nat) {x : X} (hx : x ∈ L) {n : Nat} (h : n < w x) :
    rank L w n < rank L w (w x) := by
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp hx
  have perm : (p ++ x::q).Perm (x::(p++q)) := List.perm_middle
  have mono := monotone (p++q) w (Nat.le_of_lt h)
  unfold rank at *
  rw [perm.countP_eq (fun z => decide (0 < w z ∧ w z ≤ n)),
      perm.countP_eq (fun z => decide (0 < w z ∧ w z ≤ w x)),
      List.countP_cons,List.countP_cons,if_neg (by simp [Nat.not_le_of_gt h]),
      if_pos (by simp [Nat.lt_of_le_of_lt (Nat.zero_le n) h])]
  omega

theorem compress (L : List X) (w : X → Nat) : sameOrder L w (fun x => rank L w (w x)) := by
  constructor
  · intro x hx
    have zero : rank L w 0 = 0 := List.countP_eq_zero.mpr (by
      intro z _
      rw [decide_eq_true_eq]
      omega)
    constructor
    · intro pos; exact Nat.lt_of_le_of_lt (Nat.zero_le _) (rises w hx pos)
    intro pos
    change 0 < rank L w (w x) at pos
    by_cases h : w x = 0
    · rw [h,zero] at pos; omega
    omega
  intro x _ y hy
  refine ⟨fun h => rises w hy h,?_⟩
  intro h
  exact Nat.lt_of_not_ge (fun bad => Nat.not_le_of_gt h (monotone L w bad))

end


/-- Only scores on offered labels affect the trace. -/
def scores (positive : Bool) (n : Nat) : List X → List (X → Nat)
  | [] => [fun _ => 1]
  | x::xs =>
      ((List.range (n+1)).filter (fun t => !positive || decide (0 < t))).flatMap
        (fun t => (scores positive n xs).map (fun s z => if z = x then t else s z))

private theorem admitted {w : X → Nat} {positive : Bool} {n : Nat}
    (inList : w ∈ scores positive n L) (yes : positive = true) :
    ∀ x, 0 < w x := by
  subst positive
  induction L generalizing w with
  | nil =>
    rw [scores,List.mem_singleton] at inList
    subst w; exact fun _ => Nat.zero_lt_succ _
  | cons x xs ih =>
    rw [scores,List.mem_flatMap] at inList
    obtain ⟨t,ht,has⟩ := inList
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp has
    have hi : 0 < t := by simpa using (List.mem_filter.mp ht).2
    intro z
    change 0 < if z = x then t else s z
    split
    · exact hi
    exact ih hs z

private theorem represent (w : X → Nat) (positive : Bool) (n : Nat)
    (le : ∀ x ∈ L, w x ≤ n) (pos : positive = true → ∀ x ∈ L, 0 < w x) :
    ∃ v ∈ scores positive n L, ∀ x ∈ L, v x = w x := by
  induction L with
  | nil => exact ⟨fun _ => 1,List.mem_cons_self ..,by simp⟩
  | cons x xs ih =>
    obtain ⟨v,hv,eq⟩ := ih (fun z hz => le z (List.mem_cons_of_mem _ hz))
      (fun yes z hz => pos yes z (List.mem_cons_of_mem _ hz))
    refine ⟨fun z => if z = x then w x else v z,?_,?_⟩
    · rw [scores,List.mem_flatMap]
      refine ⟨w x,List.mem_filter.mpr ⟨List.mem_range.mpr
        (Nat.lt_succ_of_le (le x (List.mem_cons_self ..))),?_⟩,
        List.mem_map.mpr ⟨v,hv,rfl⟩⟩
      cases positive
      · rfl
      simpa using pos rfl x (List.mem_cons_self ..)
    intro z hz
    change (if z = x then w x else v z) = w z
    split
    · rename_i he; exact congrArg w he.symm
    · rename_i ne; exact eq z ((List.mem_cons.mp hz).resolve_left ne)

theorem representative (positive : Bool) (L : List X) (w : X → Nat)
    (pos : positive = true → ∀ x, 0 < w x) :
    ∃ v ∈ scores positive L.length L, sameOrder L w v := by
  let u := fun x => rank L w (w x)
  have h : sameOrder L w u := compress L w
  have bound : ∀ x ∈ L, u x ≤ L.length := fun _ _ => List.countP_le_length
  obtain ⟨v,hv,eq⟩ := represent u positive _ bound
    (fun yes x hx => (h.1 x hx).mp (pos yes x))
  refine ⟨v,hv,?_,?_⟩
  · intro x hx
    rw [eq x hx]
    exact h.1 x hx
  intro x hx y hy
  rw [eq x hx,eq y hy]
  exact h.2 x hx y hy

def checkRuns (positive : Bool) (A B : List S) (d : List (S → X))
    (accept : List (Entry X) → Bool) : Bool :=
  let labels := Tiers.labels d A B
  (scores positive labels.length labels).all (fun w => accept (play A B w [] d))

theorem runs_iff (positive : Bool) (A B : List S) (d : List (S → X))
    (accept : List (Entry X) → Bool) :
    checkRuns positive A B d accept = true ↔
      ∀ w : X → Nat, (positive = true → ∀ x, 0 < w x) → accept (play A B w [] d) = true := by
  simp only [checkRuns,List.all_eq_true]
  constructor
  · intro tested w pos
    obtain ⟨v,hv,ord⟩ := representative positive (Tiers.labels d A B) w pos
    have inside : ∀ m ∈ d, ∀ z, offered A B m z → z ∈ Tiers.labels d A B := by
      intro m hm z ha
      rw [Tiers.labels,List.mem_eraseDups,List.mem_flatMap]
      refine ⟨m,hm,?_⟩
      rw [List.map_append,List.mem_append]
      exact ha
    rw [sameRun ord [] inside]
    exact tested _ hv
  exact fun h w hw => h w (admitted hw)

#print axioms sameRun
#print axioms compress
#print axioms representative
#print axioms runs_iff
end OrbitAudit.Stock
