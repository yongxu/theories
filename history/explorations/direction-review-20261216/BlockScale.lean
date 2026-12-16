import TripleGrowth

/-!
# When does a block of sites behave like one site?

Use the original infinite line. Block j consists of bj,...,bj+b-1, also for
negative j. The observation is computed from the sites, with no extra clock.
-/

namespace BlockScale

open Dao.Core.LocalRegeneration TripleGrowth

abbrev Block (b : Nat) := Fin b → Bool

def block (b : Nat) (s : State) (j : Int) : Block b :=
  fun k => s (k.val + j * (b : Int))

def project {b : Nat} {A : Type} (g : Block b → A) (s : State) : Int → A :=
  fun j => g (block b s j)

/-- A block is lit as soon as any of its sites is lit. -/
def occupied (b : Nat) : State → State :=
  project (b := b) (fun v => decide (∃ k, v k = true))

private theorem index {b : Nat} (k : Fin b) (j : Int) :
    ((k.val : Int) + j * b) / b = j := by
  have lt := k.isLt
  rw [Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)]
  omega

theorem lit {b : Nat} (hb : 0 < b) (s : State) (j : Int) :
    occupied b s j = true ↔ ∃ i : Int, s i = true ∧ i / b = j := by
  unfold occupied project
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨k, on⟩
    exact ⟨_, on, index k j⟩
  · rintro ⟨i, on, rfl⟩
    have lo := Int.emod_nonneg i (show (b : Int) ≠ 0 by omega)
    have hi := Int.emod_lt_of_pos i (show 0 < (b : Int) by omega)
    refine ⟨⟨(i % b).toNat, by omega⟩, ?_⟩
    unfold block
    dsimp
    rwa [Int.toNat_of_nonneg lo, Int.mul_comm, Int.emod_add_mul_ediv]

/-- Grouping blocks again agrees with grouping once, on *all* configurations. -/
theorem compose {b c : Nat} (hb : 0 < b) (hc : 0 < c) (s : State) :
    Same (occupied c (occupied b s)) (occupied (b*c) s) := by
  intro j
  rw [Bool.eq_iff_iff, lit hc, lit (Nat.mul_pos hb hc)]
  simp only [lit hb, Int.natCast_mul, ← Int.ediv_ediv_of_nonneg (Int.natCast_nonneg b)]
  constructor
  · rintro ⟨_, ⟨i, on, rfl⟩, h⟩
    exact ⟨i, on, h⟩
  · rintro ⟨i, on, h⟩
    exact ⟨_, ⟨i, on, rfl⟩, h⟩

/-- All and only the sites in the closed interval are lit. -/
def Segment (s : State) (l r : Int) : Prop :=
  ∀ i, s i = true ↔ l ≤ i ∧ i ≤ r

variable {s : State} {l r : Int} {b : Nat}

theorem Segment.run (h : Segment s l r) (w : l + 2 ≤ r) (t : Nat) :
    Segment (evolve s t) (l - t) (r + t) :=
  growsExactly s l r w (fun i a z => (h i).mpr ⟨a,z⟩) (fun i => (h i).mp) t

theorem Segment.group (h : Segment s l r) (w : l ≤ r) (hb : 0 < b) :
    Segment (occupied b s) (l / b) (r / b) := by
  have pos : 0 < (b : Int) := by omega
  intro j
  rw [lit hb, Int.ediv_le_iff_le_mul pos, Int.le_ediv_iff_mul_le pos]
  constructor
  · rintro ⟨i, on, eq⟩
    have a := (h i).mp on
    have lo := (Int.le_ediv_iff_mul_le pos).mp (show j ≤ i / b by omega)
    have hi := (Int.ediv_le_iff_le_mul pos).mp (show i / b ≤ j by omega)
    omega
  · rintro ⟨a,z⟩
    refine ⟨max l (j * b), (h _).mpr (by omega), Int.le_antisymm ?_ ?_⟩
    · exact (Int.ediv_le_iff_le_mul pos).mpr (by omega)
    · exact (Int.le_ediv_iff_mul_le pos).mpr (by omega)

theorem Segment.agree {u : State} (h : Segment s l r) (g : Segment u l r) : Same s u :=
  fun i => Bool.eq_iff_iff.mpr ((h i).trans (g i).symm)

theorem Segment.sample (h : Segment s l r) (w : l + 2 ≤ r) (hb : 0 < b) (n : Nat) :
    Segment (occupied b (evolve s (n*b))) (l / b - n) (r / b + n) := by
  have a := (h.run w (n*b)).group (by omega) hb
  rwa [Int.natCast_mul, Int.sub_mul_ediv_right _ _ (by omega),
    Int.add_mul_ediv_right _ _ (by omega)] at a

/-- With three or more occupied blocks the very same four-neighbour rule
runs at the block scale, for arbitrarily many ticks. -/
theorem commute (h : Segment s l r) (w : l + 2 ≤ r) (hb : 0 < b)
    (wide : l / b + 2 ≤ r / b) (n : Nat) :
    Same (occupied b (evolve s (n*b))) (evolve (occupied b s) n) :=
  (h.sample w hb n).agree ((h.group (by omega) hb).run wide n)

/-- The fine line retains the leftmost occupied block for *any* delay.
On the coarse line this requires two lit neighbours on its right. -/
private theorem needsThree (h : Segment s l r) (w : l + 2 ≤ r) (hb : 0 < b) (d : Nat)
    (once : occupied b (evolve s d) (l/b) = step (occupied b s) (l/b)) :
    l / b + 2 ≤ r / b := by
  have fine := (h.run w d).group (b := b) (by omega) hb
  have stays : occupied b (evolve s d) (l/b) = true :=
    (fine _).mpr ⟨Int.ediv_le_ediv (by omega) (by omega),
      Int.ediv_le_ediv (by omega) (by omega)⟩
  by_cases enough : l / b + 2 ≤ r / b
  · exact enough
  have atBlock := h.group (by omega) hb
  have off (i : Int) (outside : i < l/b ∨ r/b < i) : occupied b s i = false := by
    cases e : occupied b s i
    · rfl
    · have bounds := (atBlock i).mp e
      omega
  rw [once] at stays
  unfold step at stays
  rw [off (l/b-2) (by omega), off (l/b-1) (by omega), off (l/b+2) (by omega)] at stays
  have never (v : Bool) : fire false false v false = false := by cases v <;> rfl
  rw [never] at stays
  contradiction

theorem commuteIff (h : Segment s l r) (w : l + 2 ≤ r) (hb : 0 < b) :
    Same (occupied b (evolve s b)) (step (occupied b s)) ↔ l / b + 2 ≤ r / b := by
  constructor
  · exact fun ok => needsThree h w hb b (ok _)
  · intro wide
    simpa only [Nat.one_mul, evolve] using commute h w hb wide 1

/-- Fix the entire growing segment. All coarse times agree under a constant
stride precisely when both scales match and the coarse segment can grow. -/
theorem clockIff (h : Segment s l r) (w : l + 2 ≤ r) (hb : 0 < b) (d : Nat) :
    (∀ n, Same (occupied b (evolve s (n*d))) (evolve (occupied b s) n)) ↔
      d = b ∧ l / b + 2 ≤ r / b := by
  constructor
  · intro ok
    have once := ok 1 (l/b)
    rw [Nat.one_mul] at once
    have wide := needsThree h w hb d once
    have matchAt := ok b
    rw [Nat.mul_comm b d] at matchAt
    have left := h.sample w hb d
    have right := (h.group (by omega) hb).run wide b
    have e (i : Int) := (left i).symm.trans ((Bool.eq_iff_iff.mp (matchAt i)).trans (right i))
    have a := e (r/b + d)
    have z := e (r/b + b)
    exact ⟨by omega, wide⟩
  · rintro ⟨rfl,wide⟩
    exact commute h w hb wide

/-! Fix the same four lit blocks −3,...,0. Vary both edge positions inside
their blocks. The two adjacent dark blocks can reveal both hidden offsets. -/

abbrev Edges (b : Nat) := Fin b × Fin b

def band (p : Edges b) : State := fun i =>
  decide ((p.1.val : Int) - 3 * b ≤ i ∧ i ≤ (p.2.val : Int))

private theorem bandSegment (p : Edges b) :
    Segment (band p) ((p.1.val : Int) - 3 * b) p.2.val :=
  by intro i; simp [band]

private theorem bandWide (p : Edges b) : (p.1.val : Int) - 3 * b + 2 ≤ p.2.val := by
  have := p.1.isLt
  omega

theorem sampledBand (p : Edges b) (n : Nat) :
    Segment (occupied b (evolve (band p) (n*b))) (-3 - (n : Int)) n := by
  have a := p.1.isLt
  have z := p.2.isLt
  have h := (bandSegment p).sample (b := b) (bandWide p) (by omega) n
  rw [Int.sub_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega),
      Int.ediv_eq_zero_of_lt (by omega) (by omega)] at h
  simpa using h

/-- Neither the entire coarse spatial record nor waiting indefinitely at this
sampling rate distinguishes the b² different edge pairs. -/
theorem sameMovie (p q : Edges b) (n : Nat) :
    Same (occupied b (evolve (band p) (n*b))) (occupied b (evolve (band q) (n*b))) :=
  (sampledBand p n).agree (sampledBand q n)

theorem arrivals (p : Edges b) (t : Nat) :
    (occupied b (evolve (band p) t) (-4) = true ↔ p.1.val < t) ∧
    (occupied b (evolve (band p) t) 1 = true ↔ b ≤ p.2.val + t) := by
  have := p.1.isLt
  have pos : 0 < (b : Int) := by omega
  have h := ((bandSegment p).run (bandWide p) t).group (b := b) (by omega) (by omega)
  rw [h, h, Int.ediv_le_iff_le_mul pos, Int.le_ediv_iff_mul_le pos,
    Int.ediv_le_iff_le_mul pos, Int.le_ediv_iff_mul_le pos]
  omega

def sides (p : Edges b) (t : Nat) :=
  let s := occupied b (evolve (band p) t)
  (s (-4), s 1)

/-- Reading just the two outside neighbours for one block period separates
all pairs. Any code answering even these queries must distinguish them. -/
theorem sidesIff (p q : Edges b) :
    (∀ t ≤ b, sides p t = sides q t) ↔ p = q := by
  constructor
  · intro h
    have left (t : Nat) (ht : t ≤ b) : p.1.val < t ↔ q.1.val < t := by
      rw [← (arrivals p t).1, ← (arrivals q t).1]
      exact Bool.eq_iff_iff.mp (congrArg Prod.fst (h t ht))
    have right (t : Nat) (ht : t ≤ b) : b ≤ p.2.val + t ↔ b ≤ q.2.val + t := by
      rw [← (arrivals p t).2, ← (arrivals q t).2]
      exact Bool.eq_iff_iff.mp (congrArg Prod.snd (h t ht))
    have a := left (p.1.val+1) p.1.isLt
    have c := left (q.1.val+1) q.1.isLt
    have d := right (b-p.2.val) (by omega)
    have e := right (b-q.2.val) (by omega)
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · rintro rfl t _
    rfl

/-! No uniform nonconstant binary projection works on all finite seeds. -/

def FiniteSeed (s : State) : Prop := ∃ l r, Supported s l r

private def tile (hb : 0 < b) (pattern : Int → Block b) : State :=
  fun i => pattern (i / b) ⟨(i % b).toNat, by
    have := Int.emod_lt_of_pos i (show 0 < (b : Int) by omega)
    omega⟩

private theorem readTile (hb : 0 < b) (pattern : Int → Block b) (j : Int) :
    block b (tile hb pattern) j = pattern j := by
  funext k
  unfold block tile
  rw [index k j]
  congr 1
  apply Fin.ext
  have := k.isLt
  simp [Int.emod_eq_of_lt (show 0 ≤ (k.val : Int) by omega) (show (k.val : Int) < b by omega)]

/-- Lay out v, full, full, v, v, with all other sites dark. At the middle
block the fine line keeps full forever. Three coarse neighbours vote for v. -/
theorem fiveBlocks (hb : 2 ≤ b) (g : Block b → Bool) (v : Block b)
    (diff : g v ≠ g (fun _ => true)) :
    ∃ x, FiniteSeed x ∧ ∀ d, project g (evolve x d) 0 ≠ step (project g x) 0 := by
  have pos : 0 < (b : Int) := by omega
  let pattern : Int → Block b := fun j =>
    if -1 ≤ j ∧ j ≤ 0 then fun _ => true else
    if -2 ≤ j ∧ j ≤ 2 then v else fun _ => false
  let x := tile (b := b) (by omega) pattern
  have finite : FiniteSeed x := by
    refine ⟨-2 * b, 3 * b - 1, ?_⟩
    intro i on
    have range : -2 ≤ i / b ∧ i / b ≤ 2 := by
      by_cases a : -2 ≤ i / b ∧ i / b ≤ 2
      · exact a
      · have no : ¬(-1 ≤ i / b ∧ i / b ≤ 0) := by omega
        simp [x, tile, pattern, no, a] at on
    rw [Int.le_ediv_iff_mul_le pos, Int.ediv_le_iff_le_mul pos] at range
    omega
  have solid : Solid x (-(b : Int)) ((b : Int)-1) := by
    intro i lo hi
    have inside : -1 ≤ i / b ∧ i / b ≤ 0 := by
      rw [Int.le_ediv_iff_mul_le pos, Int.ediv_le_iff_le_mul pos]
      omega
    simp [x, tile, pattern, inside]
  have keep (d : Nat) : Solid (evolve x d) (-(b : Int)) ((b : Int)-1) := by
    induction d with
    | zero => exact solid
    | succ d ih =>
      intro i lo hi
      exact stepSolid _ _ _ (by omega) ih i (by omega) (by omega)
  refine ⟨x, finite, fun d => ?_⟩
  have full : block b (evolve x d) 0 = fun _ => true := by
    funext k
    have := k.isLt
    unfold block
    rw [Int.zero_mul]
    exact keep d _ (by omega) (by omega)
  have read (j : Int) : project g x j = g (pattern j) :=
    congrArg g (readTile _ pattern j)
  change g (block b (evolve x d) 0) ≠ _
  rw [full, step, read, read, read, read]
  change g (fun _ => true) ≠ fire (g v) (g (fun _ => true)) (g v) (g v)
  revert diff
  cases g v <;> cases g (fun _ => true) <;> decide

/-! Even if we change the coarse law, a code distinguishing empty from full
must distinguish at least one more symbol to predict later coarse lines. -/

private def bar (l r : Int) : State := fun i => decide (l ≤ i ∧ i ≤ r)

private theorem barSeg (l r : Int) : Segment (bar l r) l r := by
  intro i
  simp [bar]

private theorem finiteBar (l r : Int) : FiniteSeed (bar l r) :=
  ⟨l, r, fun i => (barSeg l r i).mp⟩

private theorem pairDark (a : Int) (ha : a = -2 ∨ a = -1) (t : Nat) (i : Int) (hi : 2 ≤ i) :
    evolve (bar a (a+1)) t i = false := by
  let ends := sites [a-1,a+2]
  have out : Same (step (bar a (a+1))) ends := by
    rcases ha with rfl | rfl <;> exact checked rfl (fun _ => rfl)
  have back : Same (step ends) (bar a (a+1)) := by
    rcases ha with rfl | rfl <;> exact checked rfl (fun _ => rfl)
  have cycle (n : Nat) : Same (evolve (bar a (a+1)) n) (bar a (a+1)) ∨
      Same (evolve (bar a (a+1)) n) ends := by
    induction n with
    | zero => exact .inl (fun _ => rfl)
    | succ n ih =>
      rcases ih with h | h
      · exact .inr (h.step.trans out)
      · exact .inl (h.step.trans back)
  rcases cycle t with h | h <;> rw [h] <;> simp [bar, ends, sites] <;> omega

/-- The only possible disagreement between the two initial lines is in block 0. -/
private theorem context {A : Type} (g : Block b → A) (hb : 2 ≤ b) (a z : Int)
    (ha : a = -2 ∨ a = -1) (hz : 0 ≤ z ∧ z < b)
    (eq : g (block b (bar a (a+1)) 0) = g (block b (bar a z) 0)) :
    project g (bar a (a+1)) = project g (bar a z) := by
  funext j
  by_cases here : j = 0
  · subst j
    exact eq
  apply congrArg g
  funext k
  have other : (k.val : Int) + j * b < 0 ∨ b ≤ (k.val : Int) + j * b := by
    by_cases near : (k.val : Int) + j * b < 0
    · exact .inl near
    by_cases far : b ≤ (k.val : Int) + j * b
    · exact .inr far
    exact False.elim (here ((index k j).symm.trans (Int.ediv_eq_zero_of_lt (by omega) (by omega))))
  rw [Bool.eq_iff_iff]
  simp only [block, bar, decide_eq_true_eq]
  omega

/-- At any t ≥ 2b, the second block is dark on the oscillating pair and
full on the growing segment. Any predictor seeing the entire initial
projection has to distinguish those two inputs. -/
private theorem separate {A : Type} (g : Block b → A) (hb : 2 ≤ b)
    (contrast : g (fun _ => false) ≠ g (fun _ => true)) {t : Nat} (late : 2*b ≤ t)
    (ok : ∀ x y, FiniteSeed x → FiniteSeed y → project g x = project g y →
      project g (evolve x t) 1 = project g (evolve y t) 1)
    (a z : Int) (ha : a = -2 ∨ a = -1) (hz : 0 ≤ z ∧ z < b) (width : a+2 ≤ z) :
    g (block b (bar a (a+1)) 0) ≠ g (block b (bar a z) 0) := by
  intro eq
  have same := ok _ _ (finiteBar _ _) (finiteBar _ _) (context g hb a z ha hz eq)
  have dark : block b (evolve (bar a (a+1)) t) 1 = fun _ => false := by
    funext k
    unfold block
    rw [Int.one_mul]
    exact pairDark a ha t _ (by omega)
  have full : block b (evolve (bar a z) t) 1 = fun _ => true := by
    funext k
    have := k.isLt
    unfold block
    rw [Int.one_mul]
    exact ((barSeg _ _).run width t _).mpr (by omega)
  unfold project at same
  rw [dark, full] at same
  exact contrast same

def firstOnly (b : Nat) : Block b := fun k => decide (k.val = 0)

/-- The third symbol is forced by changing only what abuts the block on
its left. No assumptions on locality or the dynamics of the predictor. -/
theorem thirdSymbol {A : Type} (g : Block b → A) (hb : 2 ≤ b)
    (contrast : g (fun _ => false) ≠ g (fun _ => true)) {t : Nat} (late : 2*b ≤ t)
    (ok : ∀ x y, FiniteSeed x → FiniteSeed y → project g x = project g y →
      project g (evolve x t) 1 = project g (evolve y t) 1) :
    g (fun _ => false) ≠ g (firstOnly b) ∧ g (firstOnly b) ≠ g (fun _ => true) := by
  have first (a : Int) (ha : a ≤ 0) : block b (bar a 0) 0 = firstOnly b := by
    funext k
    rw [Bool.eq_iff_iff]
    simp only [block, bar, firstOnly, decide_eq_true_eq, Int.zero_mul]
    omega
  have empty : block b (bar (-2) (-2+1)) 0 = fun _ => false := by
    funext k
    simp [block, bar]
    <;> omega
  have full : block b (bar (-1) (b-1 : Int)) 0 = fun _ => true := by
    funext k
    have := k.isLt
    simp [block, bar]
    <;> omega
  have x := separate g hb contrast late ok (-2) 0 (by omega) (by omega) (by omega)
  have y := separate g hb contrast late ok (-1) (b-1) (by omega) (by omega) (by omega)
  rw [empty, first _ (by omega)] at x
  rw [show (-1 : Int)+1 = 0 by rfl, first _ (by omega), full] at y
  exact ⟨x,y⟩

/-- Even a predictor of a single distant reading with access to *every*
initial block fails on some finite seed. The predictor may depend on t. -/
theorem noBinary (g : Block b → Bool) (hb : 2 ≤ b)
    (contrast : g (fun _ => false) ≠ g (fun _ => true)) {t : Nat} (late : 2*b ≤ t)
    (predict : State → Bool) :
    ¬ ∀ x, FiniteSeed x → predict (project g x) = project g (evolve x t) 1 := by
  intro all
  have h := thirdSymbol g hb contrast late (by
    intro x y hx hy same
    rw [← all x hx, ← all y hy, same])
  have impossible : ∀ a c d : Bool, a ≠ d → ¬ (a ≠ c ∧ c ≠ d) := by decide
  exact impossible _ _ _ contrast h

#print axioms compose
#print axioms commute
#print axioms commuteIff
#print axioms clockIff
#print axioms sameMovie
#print axioms arrivals
#print axioms sidesIff
#print axioms fiveBlocks
#print axioms thirdSymbol
#print axioms noBinary

end BlockScale
