import Worth

/-!
# A single false-delivery budget across three evolving proposals

A plan is a finite tree after the past has been fixed. A context branch can
model information, such as a fresh setting, available *before* paying for
the next sign. At each read, under the null, either sign has conditional
probability 1/2 given the entire history including that setting. The three
accounts all use the same sign. Only the continuation may depend on that
sign. The two stake vectors in the tree let us state this last requirement
explicitly and test its removal.

A check is optional. Insert checks after every read for the event of ever
crossing the threshold, or check only when delivery is under consideration.
The process starts once. Resetting balances after failures or starting a
fresh account for every fitted program would require a separate argument.
-/

namespace Evidence
noncomputable section

abbrev Book := Fin 3 → ℝ
abbrev Stake := Fin 3 → Set.Icc (-1 : ℝ) 1

def start : Book := ![1/4, 1/4, 1/2]
def capital (u : Book) := ∑ i, u i

def step (u : Book) (b : Stake) (y : Bool) : Book :=
  fun i => u i * (1 + (if y then 1 else -1) * (b i).val)

theorem inactive (u : Book) (b : Stake) (i : Fin 3) (idle : (b i).val = 0) (y : Bool) :
    step u b y i = u i := by simp [step, idle]

/-- For normalized inputs these factors are likelihood ratios against
the fair sign in the finite family used for one-question pricing. -/
theorem likelihood (w : FiniteProb.FinDist (Fin 3)) (b : Stake) (y : Bool) (i : Fin 3) :
    step w.w b y i = 2 * Worth.weight w (fun j => (b j).val) y i := by
  unfold step Worth.weight
  ring

private theorem safe (u : Book) (b : Stake) (y : Bool) (ok : ∀ i, 0 ≤ u i) :
    ∀ i, 0 ≤ step u b y i := by
  intro i
  refine mul_nonneg (ok i) ?_
  obtain ⟨lo,hi⟩ := (b i).property
  cases y <;> norm_num <;> linarith

theorem fair (u : Book) (b : Stake) :
    capital (step u b true) + capital (step u b false) = 2 * capital u := by
  unfold capital
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [step]
  ring

inductive Plan
  | stop
  | check (rest : Plan)
  | context (p : Set.Icc (0 : ℝ) 1) (left right : Plan)
  | read (bet : Bool → Stake) (yes no : Plan)

def prior : Plan → Prop
  | .stop => True
  | .check rest => prior rest
  | .context _ l r => prior l ∧ prior r
  | .read b l r => b true = b false ∧ prior l ∧ prior r

/-- Recursively compute the null probability of at least one delivery.
Any number of steps without a paid sign can precede the next read. -/
def chance (t : ℝ) : Plan → Book → ℝ
  | .stop, _ => 0
  | .check rest, u => if ∃ i, t ≤ u i then 1 else chance t rest u
  | .context p l r, u => p.val * chance t l u + (1-p.val) * chance t r u
  | .read b l r, u =>
      (chance t l (step u (b true) true) + chance t r (step u (b false) false)) / 2

theorem budget (t : ℝ) (tree : Plan) (honest : prior tree)
    (u : Book) (ok : ∀ i, 0 ≤ u i) :
    t * chance t tree u ≤ capital u := by
  induction tree generalizing u with
  | stop =>
      rw [chance, mul_zero]
      exact Finset.sum_nonneg fun i _ => ok i
  | check rest ih =>
      rw [chance]
      split
      · rename_i hit
        obtain ⟨i, hi⟩ := hit
        rw [mul_one]
        exact hi.trans (Finset.single_le_sum (f := u) (fun j _ => ok j) (Finset.mem_univ i))
      · exact ih honest u ok
  | context p l r ihl ihr =>
      have left := mul_le_mul_of_nonneg_left (ihl honest.1 u ok) p.property.1
      have right := mul_le_mul_of_nonneg_left (ihr honest.2 u ok)
        (sub_nonneg.mpr p.property.2)
      rw [chance]
      linarith only [left, right]
  | read b l r ihl ihr =>
      obtain ⟨fixed, hl, hr⟩ := honest
      rw [chance, fixed]
      have left := ihl hl _ (safe u (b false) true ok)
      have right := ihr hr _ (safe u (b false) false ok)
      linarith only [left, right, fair u (b false)]

/-- The threshold applies to each account separately, with a single
probability budget covering all checks, readers and proposals on the tree. -/
theorem tenth (tree : Plan) (honest : prior tree) :
    chance 10 tree start ≤ 1/10 := by
  have nonneg : ∀ i, 0 ≤ start i := by intro i; fin_cases i <;> norm_num [start]
  have total : capital start = 1 := by norm_num [capital, start, Fin.sum_univ_succ]
  linarith only [budget 10 tree honest start nonneg, total]

/-- Signed integer code k represents (4/5) k/1024. -/
def grid (k : Fin 3 → ℤ) (range : ∀ i, |k i| ≤ 1024) : Stake := fun i =>
  ⟨(4/5) * (k i : ℝ) / 1024, by
    have bound : |(k i : ℝ)| ≤ 1024 := by exact_mod_cast range i
    obtain ⟨lo,hi⟩ := abs_le.mp bound
    constructor <;> linarith⟩

/-- An exact integer update at each tick, including a zero forecast. -/
theorem ticks (k : Fin 3 → ℤ) (range : ∀ i, |k i| ≤ 1024)
    (u : Book) (i : Fin 3) (y : Bool) (n d : ℤ) (entry : u i = (n:ℝ)/d) :
    step u (grid k range) y i =
      ((n * (1280 + if y then k i else -k i) : ℤ) : ℝ) / ((1280*d : ℤ) : ℝ) := by
  cases y <;> simp [step, grid, entry, div_eq_mul_inv] <;> ring

/-! Counterexample. Enter the sign itself after seeing it. Every update
multiplies the third account by 9/5 and leaves both older accounts idle. -/

def hindsight (y : Bool) : Stake := fun i =>
  if i = 2 then ⟨if y then 4/5 else -4/5, by cases y <;> norm_num⟩
  else ⟨0, by norm_num⟩

def cheat : ℕ → Plan
  | 0 => .check .stop
  | n+1 => .read hindsight (cheat n) (cheat n)

private theorem forced (n : ℕ) (u : Book) (rich : 10 ≤ u 2 * (9/5)^n) :
    chance 10 (cheat n) u = 1 := by
  induction n generalizing u with
  | zero =>
      have hit : ∃ i, 10 ≤ u i := ⟨2, by simpa using rich⟩
      rw [cheat, chance, if_pos hit]
  | succ n ih =>
      have next (y : Bool) : chance 10 (cheat n) (step u (hindsight y) y) = 1 := by
        apply ih
        rw [pow_succ] at rich
        cases y <;> norm_num [step, hindsight] <;> linarith
      rw [cheat, chance, next, next]
      norm_num

theorem tooLate : ¬ prior (cheat 6) ∧ chance 10 (cheat 6) start = 1 := by
  have certain : chance 10 (cheat 6) start = 1 := by
    apply forced
    change (10 : ℝ) ≤ 1/2 * (9/5)^6
    norm_num
  exact ⟨fun h => by linarith only [tenth _ h, certain], certain⟩

end
#print axioms inactive
#print axioms likelihood
#print axioms fair
#print axioms budget
#print axioms tenth
#print axioms ticks
#print axioms tooLate
end Evidence
