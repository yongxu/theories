import OrbitAudit

/- A finite test for the whole class of common natural-number scores.
No relabelling maps or exchangeability requirements. Each option in each row
has an outcome label. Its value may be unknown but agrees across all uses of
that label. In particular empty menus have the archived maximum zero. -/

set_option autoImplicit false
namespace OrbitAudit.Tiers

variable {S X : Type} {A B : List S}

def guarantees (A B : List S) (d : List (S → X)) (k left right : Nat) : Prop :=
  ∀ w : X → Nat, left + k * tally (scored d w) A B ≤ right + tally (scored d w) B A

/-- One candidate highest remaining tier of labels. -/
def reaches (L : List S) (tier : X → Bool) (m : S → X) : Bool :=
  L.any (fun s => tier (m s))

def oneSide (A B : List S) (tier : X → Bool) (m : S → X) : Bool :=
  reaches A tier m && !reaches B tier m

def belowTier (A B : List S) (tier : X → Bool) (m : S → X) : Bool :=
  !reaches A tier m && !reaches B tier m

private theorem max_le (L : List S) (u : S → Nat) (n : Nat) :
    evalSet u L ≤ n ↔ ∀ x ∈ L, u x ≤ n := by
  induction L with
  | nil => simp [evalSet, foldNatMax]
  | cons a l ih =>
    change natMax (u a) (evalSet u l) ≤ n ↔ _
    rw [List.forall_mem_cons, ← ih]
    unfold natMax
    split <;> omega

private theorem max_mem (L : List S) (u : S → Nat) (pos : 0 < evalSet u L) :
    ∃ x ∈ L, u x = evalSet u L := by
  induction L with
  | nil => simp [evalSet, foldNatMax] at pos
  | cons a l ih =>
    change 0 < natMax (u a) (evalSet u l) at pos
    change ∃ x ∈ a :: l, u x = natMax (u a) (evalSet u l)
    unfold natMax at *
    split
    · rename_i h
      rw [if_pos h] at pos
      obtain ⟨x, hx, he⟩ := ih pos
      exact ⟨x, List.mem_cons_of_mem _ hx, he⟩
    · exact ⟨a, List.mem_cons_self .., rfl⟩

private theorem member_le (L : List S) (u : S → Nat) (x : S) (hx : x ∈ L) :
    u x ≤ evalSet u L :=
  (max_le L u _).mp (Nat.le_refl _) _ hx

private theorem sameMax {u v : S → Nat} {L : List S} (h : ∀ x ∈ L, u x = v x) :
    evalSet u L = evalSet v L := by
  induction L with
  | nil => rfl
  | cons x l ih =>
    change natMax (u x) (evalSet u l) = natMax (v x) (evalSet v l)
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private def top (L : List S) (w : X → Nat) (tier : X → Bool) (n : Nat) (m : S → X) :=
  ∀ s ∈ L, w (m s) ≤ n ∧ (w (m s) = n ↔ tier (m s) = true)

private theorem topValue {L : List S} {m : S → X} {w : X → Nat} {tier : X → Bool}
    {n : Nat} (pn : 0 < n) (h : top L w tier n m) :
    evalSet (w ∘ m) L ≤ n ∧ (evalSet (w ∘ m) L = n ↔ reaches L tier m = true) := by
  have b := (max_le L (w ∘ m) n).mpr (fun x hx => (h x hx).1)
  refine ⟨b, ?_⟩
  unfold reaches
  rw [List.any_eq_true]
  constructor
  · intro eq
    obtain ⟨x, hx, hv⟩ := max_mem L (w ∘ m) (by omega)
    exact ⟨x,hx,(h x hx).2.mp (hv.trans eq)⟩
  · rintro ⟨x, hx, hx'⟩
    exact Nat.le_antisymm b ((h x hx).2.mpr hx' ▸ member_le L (w ∘ m) x hx)

private theorem touched {m : S → X} {w : X → Nat} {tier : X → Bool}
    {n : Nat} (pn : 0 < n) (h : top (A ++ B) w tier n m)
    (hot : belowTier A B tier m = false) :
    strictlyPrefersB (w ∘ m) B A = oneSide A B tier m := by
  obtain ⟨ba, ha⟩ := topValue (L := A) (m := m) (tier := tier) (w := w) pn
    (fun x hx => h x (List.mem_append_left B hx))
  obtain ⟨bb, hb⟩ := topValue (L := B) (m := m) (tier := tier) (w := w) pn
    (fun x hx => h x (List.mem_append_right A hx))
  unfold belowTier at hot
  unfold strictlyPrefersB oneSide
  apply Bool.eq_iff_iff.mpr
  rw [Nat.blt_eq]
  cases xa : reaches A tier m <;> cases xb : reaches B tier m <;>
    simp [xa, xb] at hot ha hb ⊢ <;> omega

private theorem partition {Y : Type} (d : List Y) (p q keep : Y → Bool)
    (h : ∀ y ∈ d, (keep y = true → q y = false) ∧ (keep y = false → p y = q y)) :
    d.countP p = d.countP q + (d.filter keep).countP p := by
  induction d with
  | nil => rfl
  | cons m d ih =>
    have prev := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have now := h m (List.mem_cons_self ..)
    cases hm : keep m with
    | false => simp [hm, List.countP_cons, prev, now.2 hm, Nat.add_right_comm]
    | true => simp [hm, List.countP_cons, prev, now.1 hm, Nat.add_assoc]

private theorem splitCount {d : List (S → X)} {w : X → Nat} {tier : X → Bool}
    {n : Nat} (pn : 0 < n) (h : ∀ m ∈ d, top (A ++ B) w tier n m) :
    tally (scored d w) A B = d.countP (oneSide A B tier) +
      tally (scored (d.filter (belowTier A B tier)) w) A B := by
  unfold tally scored
  rw [List.countP_map, List.countP_map]
  apply partition
  intro m hm
  refine ⟨?_, touched pn (h m hm)⟩
  simp [belowTier, oneSide]
  intro ha _
  simp [ha]

private theorem splitOther {d : List (S → X)} {w : X → Nat} {tier : X → Bool}
    {n : Nat} (pn : 0 < n) (h : ∀ m ∈ d, top (A ++ B) w tier n m) :
    tally (scored d w) B A = d.countP (oneSide B A tier) +
      tally (scored (d.filter (belowTier A B tier)) w) B A := by
  have ht : ∀ m ∈ d, top (B ++ A) w tier n m := by
    intro m hm x hx
    exact h m hm x (by simpa [List.mem_append, or_comm] using hx)
  have eq : belowTier A B tier = belowTier B A tier := by
    funext m
    simp [belowTier, Bool.and_comm]
  rw [eq]
  exact splitCount pn ht


private theorem reads {d : List (S → X)} {u v : X → Nat}
    (h : ∀ m ∈ d, ∀ s ∈ A ++ B, u (m s) = v (m s)) :
    tally (scored d u) A B = tally (scored d v) A B := by
  unfold tally scored
  rw [List.countP_map, List.countP_map]
  apply List.countP_congr
  intro m hm
  have ha : evalSet (u ∘ m) A = evalSet (v ∘ m) A :=
    sameMax (fun s hs => h m hm s (List.mem_append_left B hs))
  have hb : evalSet (u ∘ m) B = evalSet (v ∘ m) B :=
    sameMax (fun s hs => h m hm s (List.mem_append_right A hs))
  simp [Function.comp_apply, strictlyPrefersB, ha, hb]

private theorem zeros (d : List (S → X)) (A B : List S) :
    tally (scored d (fun _ => 0)) A B = 0 := by
  have z : ∀ L : List S, evalSet (fun _ => 0) L = 0 :=
    fun L => Nat.eq_zero_of_le_zero ((max_le L _ 0).mpr fun _ _ => Nat.le_refl 0)
  induction d with
  | nil => rfl
  | cons a d ih =>
    unfold tally scored at *
    rw [List.map_cons, List.countP_cons, ih]
    simp [strictlyPrefersB, Function.comp_def, z]

private def ceiling (d : List (S → X)) (L : List S) (u : X → Nat) : Nat :=
  evalSet (fun m => evalSet (u ∘ m) L) d

private theorem covers {d : List (S → X)} {m : S → X} {L : List S} {s : S}
    (u : X → Nat) (hm : m ∈ d) (hs : s ∈ L) : u (m s) ≤ ceiling d L u :=
  Nat.le_trans (member_le _ (u ∘ m) s hs)
    (member_le d (fun row => evalSet (u ∘ row) L) m hm)

private theorem highest {d : List (S → X)} {L : List S} {u : X → Nat}
    (pos : 0 < ceiling d L u) :
    ∃ m ∈ d, ∃ s ∈ L, u (m s) = ceiling d L u := by
  obtain ⟨m, hm, h⟩ := max_mem d (fun row => evalSet (u ∘ row) L) pos
  change evalSet (u ∘ m) L = ceiling d L u at h
  obtain ⟨s, hs, eq⟩ := max_mem L (u ∘ m) (by omega)
  exact ⟨m, hm, s, hs, eq.trans h⟩

private theorem below_iff (m : S → X) (tier : X → Bool) (A B : List S) :
    belowTier A B tier m = true ↔ ∀ s ∈ A ++ B, tier (m s) = false := by
  rw [List.forall_mem_append]
  simp [belowTier, reaches, List.any_eq_false]

/-- Build a finite list of every subset of the labels. -/
def subsets : List X → List (List X)
  | [] => [[]]
  | x :: xs => let t := subsets xs; t ++ t.map (x :: ·)

theorem filtered_mem (l : List X) (p : X → Bool) : l.filter p ∈ subsets l := by
  induction l with
  | nil => exact List.mem_cons_self ..
  | cons x xs ih =>
    cases hx : p x
    · rw [List.filter_cons_of_neg (by simp [hx] : ¬p x = true)]
      exact List.mem_append_left _ ih
    · rw [List.filter_cons_of_pos hx]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

variable [DecidableEq X]

def labels (d : List (S → X)) (A B : List S) :=
  (d.flatMap (fun m => (A ++ B).map m)).eraseDups

def marked (chosen : List X) (x : X) : Bool := decide (x ∈ chosen)

private theorem contains {d : List (S → X)} {m : S → X} {s : S}
    (hm : m ∈ d) (hs : s ∈ A ++ B) : m s ∈ labels d A B :=
  List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨m,hm,List.mem_map.mpr ⟨s,hs,rfl⟩⟩)

omit [DecidableEq X] in
private theorem liftScore (d : List (S → X)) (A B : List S) (w : X → Nat)
    (tier : X → Bool) :
    ∃ v : X → Nat, ∃ n, 0 < n ∧
      (∀ m ∈ d, top (A ++ B) v tier n m) ∧
      ∀ m ∈ d.filter (belowTier A B tier), ∀ s ∈ A ++ B, v (m s) = w (m s) := by
  let n := ceiling d (A ++ B) w + 1
  refine ⟨fun x => if tier x then n else w x,n,Nat.succ_pos _,?_,?_⟩
  · intro m hm s hs
    have b : w (m s) < n := Nat.lt_succ_of_le (covers w hm hs)
    cases h : tier (m s) <;> simp [h, Nat.le_of_lt b, Nat.ne_of_lt b]
  · intro m hm s hs
    have h := (below_iff m tier A B).mp (List.mem_filter.mp hm).2 s hs
    simp [h]

omit [DecidableEq X] in
private theorem manyZeros {d : List (S → X)} {w : X → Nat}
    (h : ∀ m ∈ d, ∀ s ∈ A ++ B, w (m s) = 0) :
    tally (scored d w) A B = 0 :=
  Eq.trans (reads (v := fun _ => 0) h) (zeros _ _ _)


omit [DecidableEq X] in
private theorem addScores {d : List (S → X)} {w : X → Nat} {tier : X → Bool}
    {n : Nat} (pn : 0 < n) (h : ∀ m ∈ d, top (A ++ B) w tier n m)
    (k left right : Nat) :
    (left + k * tally (scored d w) A B ≤ right + tally (scored d w) B A) ↔
    (left + k * d.countP (oneSide A B tier) +
        k * tally (scored (d.filter (belowTier A B tier)) w) A B ≤
     right + d.countP (oneSide B A tier) +
        tally (scored (d.filter (belowTier A B tier)) w) B A) := by
  rw [splitCount pn h, splitOther pn h, Nat.mul_add, Nat.add_assoc, Nat.add_assoc right]

/-- If every common score works then the remaining rows can be given any
scores below the first tier. Conversely any failure has an actual first tier. -/
theorem firstTier_iff (d : List (S → X)) (A B : List S) (k left right : Nat) :
    guarantees A B d k left right ↔
      left ≤ right ∧ ∀ t ∈ subsets (labels d A B),
        let keep := belowTier A B (marked t)
        (d.filter keep).length < d.length →
        guarantees A B (d.filter keep) k
          (left + k * d.countP (oneSide A B (marked t)))
          (right + d.countP (oneSide B A (marked t))) := by
  constructor
  · intro valid
    refine ⟨by simpa only [zeros, Nat.mul_zero, Nat.add_zero] using valid (fun _ => 0), ?_⟩
    intro t _ _ _ w
    obtain ⟨v,n,pn,topv,eq⟩ := liftScore d A B w (marked t)
    have r := (addScores pn topv k left right).mp (valid v)
    have flip : ∀ m ∈ d.filter (belowTier A B (marked t)), ∀ s ∈ B ++ A, v (m s) = w (m s) :=
      fun m hm s hs => eq m hm s (by simpa [List.mem_append, or_comm] using hs)
    rw [reads eq, reads flip] at r
    exact r
  · rintro ⟨zero,dd⟩ w
    let n := ceiling d (A ++ B) w
    by_cases pn : 0 < n
    · let t := (labels d A B).filter (fun x => decide (w x = n))
      have tin : t ∈ subsets (labels d A B) := filtered_mem _ _
      have ht : ∀ m ∈ d, top (A ++ B) w (marked t) n m := by
        intro m hm s hs
        refine ⟨covers w hm hs, ?_⟩
        simp [marked,t, contains hm hs]
      have shrinks : (d.filter (belowTier A B (marked t))).length < d.length := by
        apply Nat.lt_of_le_of_ne (List.length_filter_le _ _)
        intro eq
        obtain ⟨m,hm,s,hs,mx⟩ := highest pn
        have cold := (below_iff m (marked t) A B).mp
          (List.length_filter_eq_length_iff.mp eq m hm) s hs
        have hot := (ht m hm s hs).2.mp mx
        exact Bool.noConfusion (cold.symm.trans hot)
      exact (addScores pn ht k left right).mpr (dd t tin shrinks w)
    · have eq : ∀ m ∈ d, ∀ s ∈ A ++ B, w (m s) = 0 :=
        fun m hm s hs => Nat.eq_zero_of_le_zero (Nat.le_trans (covers w hm hs) (Nat.le_of_not_gt pn))
      have flip : ∀ m ∈ d, ∀ s ∈ B ++ A, w (m s) = 0 :=
        fun m hm s hs => eq m hm s (by simpa [List.mem_append, or_comm] using hs)
      rw [manyZeros eq, manyZeros flip, Nat.mul_zero, Nat.add_zero, Nat.add_zero]
      exact zero

/-- Each nonempty tier resolves at least one remaining row. The finite tree
of possible tiers can be very large. No bound on actual scores is part of the input. -/
def check (A B : List S) (k : Nat) : Nat → List (S → X) → Nat → Nat → Bool
  | 0, _, left,right => decide (left ≤ right)
  | n+1, d, left,right =>
    decide (left ≤ right) && (subsets (labels d A B)).all fun t =>
      let more := d.filter (belowTier A B (marked t))
      if more.length < d.length then
        check A B k n more (left + k * d.countP (oneSide A B (marked t)))
          (right + d.countP (oneSide B A (marked t)))
      else true

theorem check_iff (A B : List S) (k n : Nat) (d : List (S → X))
    (left right : Nat) (time : d.length ≤ n) :
    check A B k n d left right = true ↔ guarantees A B d k left right := by
  induction n generalizing d left right with
  | zero =>
    have hd : d = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero time)
    subst d
    simp [check, guarantees, scored, tally]
  | succ n ih =>
    rw [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      firstTier_iff d A B k left right]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro t
    apply forall_congr'
    intro _
    dsimp only
    split
    · rename_i short
      rw [ih _ _ _ (by omega)]
      simp [short]
    · rename_i flat
      simp [flat]

/-- An exact test from the assignments of outcome labels alone. -/
theorem universal_iff (A B : List S) (d : List (S → X)) (k : Nat) :
    check A B k d.length d 0 0 = true ↔
      ∀ w : X → Nat, k * tally (scored d w) A B ≤ tally (scored d w) B A := by
  rw [check_iff _ _ _ _ _ _ _ (Nat.le_refl _)]
  simp only [guarantees, Nat.zero_add]


/- Four rows already separate the full question from checking only binary
scores or only strict orders. Menus are [0] and [1,2], and the three labels
stand for outcomes, without a specified value. -/

def binaryMiss := [three 0 1 2, three 1 2 2, three 2 0 1, three 2 0 2]
def strictMiss := [three 0 0 1, three 0 0 2, three 1 0 0, three 2 0 2]

def twoToOne (d : List (Nat → Nat)) (w : Nat → Nat) : Prop :=
  2 * tally (scored d w) [0] [1,2] ≤ tally (scored d w) [1,2] [0]

theorem allBinaryPass :
    (∀ x y z : Bool, twoToOne binaryMiss (three x.toNat y.toNat z.toNat)) ∧
    tally (scored binaryMiss (three 2 1 0)) [0] [1,2] = 2 ∧
    tally (scored binaryMiss (three 2 1 0)) [1,2] [0] = 2 ∧
    ¬ twoToOne binaryMiss (three 2 1 0) := by
  unfold twoToOne
  decide

theorem sixStrictPass :
    (∀ w ∈ [three 0 1 2, three 0 2 1, three 1 0 2, three 1 2 0, three 2 0 1, three 2 1 0],
      twoToOne strictMiss w) ∧
    ¬ twoToOne strictMiss (three 0 1 0) := by
  simp only [List.forall_mem_cons]
  unfold twoToOne
  decide

theorem runs :
    check [0] [1,2] 2 4 binaryMiss 0 0 = false ∧
    check [0] [1,2] 2 4 strictMiss 0 0 = false ∧
    check [0] [1,2] 2 4 [mark 1, mark 0, mark 1, mark 2] 0 0 = true := by
  decide

#print axioms firstTier_iff
#print axioms check_iff
#print axioms universal_iff
#print axioms allBinaryPass
#print axioms sixStrictPass
#print axioms runs


/-- Two copies of the last pair contribute two B wins exactly when labels
2 and 3 differ. They never create an A win. -/
def mixedMiss := binaryMiss ++ [three 2 2 3, three 3 3 2, three 2 2 3, three 3 3 2]

private theorem maxDef (x y : Nat) : natMax x y = max x y := by
  unfold natMax
  split <;> omega

theorem mixed_iff (w : Nat → Nat) :
    ¬ twoToOne mixedMiss w ↔ w 0 > w 1 ∧ w 1 > w 2 ∧ w 2 = w 3 := by
  simp only [twoToOne, mixedMiss, binaryMiss, scored, tally, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil, List.countP_cons, List.countP_nil,
    strictlyPrefersB, Nat.blt_eq, evalSet, foldNatMax, List.foldr_cons, List.foldr_nil,
    Function.comp_apply, maxDef, Nat.max_zero, three]
  have never (a b : Nat) : ¬ max a b < a := by omega
  have never' (a b : Nat) : ¬ max a b < b := by omega
  have above (a b : Nat) : a < max a b ↔ a < b := by omega
  have above' (a b : Nat) : b < max a b ↔ b < a := by omega
  simp [never, never', above, above']
  repeat' (first | omega | split)

#print axioms mixed_iff
end OrbitAudit.Tiers
