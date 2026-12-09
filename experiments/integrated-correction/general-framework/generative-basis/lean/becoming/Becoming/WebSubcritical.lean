import Becoming.WebEnsembles
import Becoming.SurvivingDraws
import Becoming.Flow
import Becoming.ConditionalWeights
import Becoming.CoreHelpers

/-!
# Connection below the degree bound

On the length-`N` courses with natural kept and dropped weights `p, q`, write `D = p+q`
and `r = Δ*p`. The orbit starts at `s₀` and uses threshold one throughout.

* If `OneLink ups` holds (each position names at most one link up to reversal) and every in-list
  has length at most `Δ`, the mass of first arrival at any fixed formation at distance `n`,
  multiplied by `D^n`, is at most `r^n * D^N`.
* If `OneLink ups` holds, the out-lists cover every in-link and have length at most `Δ`,
  all starts occur in `srcs`, and the formations in `all` are listed without repetition,
  the sum over `all` of first-arrival masses at distance `n`, multiplied by `D^n`, is at most
  `srcs.length * r^n * D^N`.
* If `OneLink ups` holds, the out-lists cover every in-link and have length at most `Δ`,
  all starts occur in `srcs`, `all` is without repetition, and `c + r = D`, then at every
  finite time `t` the sum over `all` of reached masses, multiplied by `c`, is at most
  `srcs.length * D * D^N`.

The finite estimates leave open giant components, a lattice critical share, the sharp
nonbacktracking count `Δ (Δ - 1) ^ (n - 1)` on webs listing reverse links, a coupling with
a tree, and limits in course length or web size. The path obstruction to a positive
distance-uniform floor above `1/Δ` is an argument outside the proofs of this module.
-/

namespace Becoming.WebSubcritical

open Typicality (weight)
open Correlation (entry)
open ConditionalWeights (mass_none mass_eq_total)
open WebEnsembles (keptThreshold KeptReach kept_reach reach_gives)

variable {α β : Type}

/-- Drop zero positions and take the predecessor of each positive position, in list order. -/
def shift : List Nat → List Nat
  | [] => []
  | 0 :: xs => shift xs
  | (i + 1) :: xs => i :: shift xs

/-- Position `i` occurs after shifting exactly when `i+1` occurred before shifting. -/
theorem mem_shift {i : Nat} : ∀ {xs}, i ∈ shift xs ↔ i + 1 ∈ xs
  | [] => ⟨(fun m => nomatch m), (fun m => nomatch m)⟩
  | 0 :: _ => ⟨fun h => .tail _ (mem_shift.mp h), fun h =>
      (mem_cons_cases h).elim (fun e => nomatch e) mem_shift.mpr⟩
  | (_ + 1) :: _ => ⟨fun h => (mem_cons_cases h).elim
      (fun e => ListTests.mem_cons_iff.mpr (.inl (congrArg Nat.succ e)))
      (fun m => .tail _ (mem_shift.mp m)), fun h => (mem_cons_cases h).elim
      (fun e => ListTests.mem_cons_iff.mpr (.inl (Nat.succ.inj e)))
      (fun m => .tail _ (mem_shift.mpr m))⟩

/-- Shifting a list of distinct positions preserves distinctness. -/
theorem shift_distinct : ∀ {xs}, Distinct xs → Distinct (shift xs)
  | [], _ => trivial
  | 0 :: xs, d => shift_distinct (xs := xs) d.2
  | (_ + 1) :: _, d => ⟨fun m => d.1 (mem_shift.mp m), shift_distinct d.2⟩

/-- For distinct positions, the original length is the shifted length plus one if zero occurred. -/
theorem shift_length : ∀ (xs : List Nat), Distinct xs →
    xs.length = (shift xs).length + (xs.contains 0).toNat
  | [], _ => rfl
  | 0 :: xs, d => by
    have ih := shift_length xs d.2
    rw [ListTests.contains_false_iff.mpr d.1] at ih
    exact congrArg Nat.succ ih
  | (i + 1) :: xs, d => by
    change xs.length + 1 = ((shift xs).length + 1) + (xs.contains 0).toNat
    rw [shift_length xs d.2, Nat.add_right_comm]

/-- On a course with head `b`, all requests pass exactly when the shifted requests pass on
its tail and, if zero was requested, `b` is true. -/
theorem shift_event (b : Bool) (w : List Bool) (xs : List Nat) :
    xs.all (entry (b :: w)) = ((!xs.contains 0 || b) && (shift xs).all (entry w)) := by
  apply bool_eq_of_iff
  constructor
  · intro h
    apply bool_and_true
    · cases z : xs.contains 0 with
      | false => rfl
      | true => exact ListTests.or_right _ (ListTests.all_mem h (ListTests.contains_true_iff.mp z))
    · exact ListTests.all_true_iff.mpr fun _ m => ListTests.all_mem h (mem_shift.mp m)
  · intro h
    obtain ⟨gate, rest⟩ := bool_of_and_true h
    apply ListTests.all_true_iff.mpr
    intro i m
    cases i with
    | zero =>
      rw [ListTests.contains_true_iff.mpr m] at gate
      exact gate
    | succ i => exact ListTests.all_mem rest (mem_shift.mpr m)

/-- Pointwise equal Boolean events have equal mass on courses of length `N` with weights `p, q`. -/
theorem event_mass_congr (p q N : Nat) {e f : List Bool → Bool}
    (h : ∀ w, e w = f w) :
    mass (Typicality.courses N) (weight p q) e = mass (Typicality.courses N) (weight p q) f :=
  ConditionalWeights.mass_congr (fun w => congrArg (fun v => if v = true then weight p q w else 0)
    (h w)) _

/-- For `k` distinct positions below `N`, their all-kept mass times `(p+q)^k` equals
`p^k * (p+q)^N`. At `N = 1` with positions `[0]`, this is `Correlation.mass_entry_zero`
multiplied on both sides by `p+q`, for any natural `p, q`. The connection is by statement.
No proof in this module calls the stock one-step law. -/
theorem cylinder_eq (p q N : Nat) (xs : List Nat) (distinct : Distinct xs)
    (bound : ∀ i, i ∈ xs → i < N) :
    mass (Typicality.courses N) (weight p q) (fun w => xs.all (entry w)) * (p + q) ^ xs.length =
      p ^ xs.length * (p + q) ^ N := by
  induction N generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons i xs => exact absurd (bound i (.head _)) (Nat.not_lt_zero _)
  | succ N inductionHyp =>
    let m := mass (Typicality.courses N) (weight p q) (fun w => (shift xs).all (entry w))
    have ih := inductionHyp (shift xs) (shift_distinct distinct)
      (fun i h => Nat.lt_of_succ_lt_succ (bound (i + 1) (mem_shift.mp h)))
    change m * _ = _ at ih
    have yes : mass (Typicality.courses N) (weight p q) (fun w => xs.all (entry (true :: w))) = m :=
      event_mass_congr _ _ _ fun w => (shift_event true w xs).trans (by cases xs.contains 0 <;> rfl)
    have len := shift_length xs distinct
    rw [Correlation.mass_succ p q N, yes]
    cases z : xs.contains 0 with
    | false =>
      rw [z] at len
      have no : mass (Typicality.courses N) (weight p q) (fun w => xs.all (entry (false :: w))) = m :=
        event_mass_congr _ _ _ fun w => (shift_event false w xs).trans (by rw [z]; rfl)
      change xs.length = (shift xs).length at len
      rw [no, ← add_mul_split, len, mul_assoc_nat, ih, Nat.pow_succ]
      exact (Nat.mul_comm _ _).trans (mul_assoc_nat _ _ _)
    | true =>
      rw [z] at len
      have no : mass (Typicality.courses N) (weight p q) (fun w => xs.all (entry (false :: w))) = 0 :=
        (event_mass_congr _ _ _ (f := fun _ => false) fun w =>
          (shift_event false w xs).trans (by rw [z]; rfl)).trans (mass_none _ _)
      change xs.length = (shift xs).length + 1 at len
      rw [no, Nat.mul_zero, Nat.add_zero, len, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
      calc
        _ = (m * (p + q) ^ (shift xs).length) * (p * (p + q)) :=
          (congrArg (· * _) (Nat.mul_comm p m)).trans (Naturals.mul_mul_mul_comm _ _ _ _)
        _ = _ := by rw [ih]; exact Naturals.mul_mul_mul_comm _ _ _ _

/-- A position read as true lies strictly below the length of the course. -/
theorem entry_lt : ∀ {w : List Bool} {i}, entry w i = true → i < w.length
  | [], _, h => nomatch h
  | _ :: _, 0, _ => Nat.succ_pos _
  | _ :: _, _ + 1, h => Nat.succ_lt_succ (entry_lt h)

/-- For distinct requested positions the cylinder satisfies the product upper bound,
including positions beyond the end of the course. -/
theorem cylinder_le (p q N : Nat) (xs : List Nat) (distinct : Distinct xs) :
    mass (Typicality.courses N) (weight p q) (fun w => xs.all (entry w)) * (p + q) ^ xs.length ≤
      p ^ xs.length * (p + q) ^ N := by
  cases h : xs.all (fun i => decide (i < N)) with
  | true => exact Nat.le_of_eq (cylinder_eq _ _ _ _ distinct
      (fun _ m => of_decide_eq_true (ListTests.all_mem h m)))
  | false =>
    have zero : mass (Typicality.courses N) (weight p q) (fun w => xs.all (entry w)) =
        mass (Typicality.courses N) (weight p q) (fun _ => false) := by
      apply ConditionalWeights.mass_congr_mem
      intro w mw
      have miss := (ListTests.false_iff_not (b := xs.all (entry w))).mpr fun hit =>
        Bool.noConfusion (h.symm.trans (ListTests.all_true_iff.mpr fun i mi =>
          decide_eq_true (show i < N from Typicality.mem_courses_iff.mp mw ▸
            entry_lt (ListTests.all_mem hit mi))))
      rw [miss]
    rw [zero, mass_none, Nat.zero_mul]
    exact Nat.zero_le _

/-- A web lists each formation's incoming links as pairs of a predecessor and a course position. -/
abbrev Web (α : Type) := α → List (α × Nat)

/-- A position names a single link, with either orientation allowed. -/
def OneLink (ups : Web α) : Prop :=
  ∀ a b a' b' i, (a, i) ∈ ups b → (a', i) ∈ ups b' →
    (a = a' ∧ b = b') ∨ (a = b' ∧ b = a')

/-- The threshold-one orbit on links kept by course `w`, from starting configuration `s₀`. -/
abbrev reached (ups : Web α) (w : List Bool) (s₀ : α → Bool) :=
  Law.orbit (keptThreshold (fun _ => 1) ups w) s₀

/-- First arrival, including the starting formations at distance zero. -/
def exactly (ups : Web α) (w : List Bool) (s₀ : α → Bool) : Nat → α → Bool
  | 0, b => s₀ b
  | n + 1, b => reached ups w s₀ (n + 1) b && !reached ups w s₀ n b

variable {ups : Web α} {w : List Bool} {s₀ : α → Bool}

/-- If `a` is reached by `n`, a listed link from `a` to `b` is kept, and `b` is unreached
at `n`, then the first arrival at `a` is at `n`. -/
theorem exact_of_link {n a b i} (r : KeptReach ups w s₀ n a)
    (link : (a, i) ∈ ups b) (kept : entry w i = true)
    (early : reached ups w s₀ n b = false) : exactly ups w s₀ n a = true := by
  cases n with
  | zero => exact reach_gives r
  | succ k =>
    apply bool_and_true (reach_gives r)
    apply ListTests.not_true_iff.mpr
    apply ListTests.false_iff_not.mpr
    intro h
    exact Bool.noConfusion (early.symm.trans (reach_gives
      (.link ((kept_reach _ _ _ _ _).mp h) link kept)))

/-- A kept chain listed from endpoint to start. The start constructor records distance zero.
Each step records the new vertex's exact distance and the kept position of a listed link from
the preceding vertex. -/
inductive Shortest (ups : Web α) (w : List Bool) (s₀ : α → Bool) :
    Nat → α → List α → List Nat → Prop
  | start {a} : s₀ a = true → Shortest ups w s₀ 0 a [a] []
  | step {n a b vs js i} : Shortest ups w s₀ n a vs js → (a, i) ∈ ups b →
      entry w i = true → exactly ups w s₀ (n + 1) b = true →
      Shortest ups w s₀ (n + 1) b (b :: vs) (i :: js)

/-- First arrival at `b` at distance `n` gives a kept chain ending there whose vertices
record first arrivals at successive distances. -/
theorem chain_exists {n b} (h : exactly ups w s₀ n b = true) :
    ∃ vs js, Shortest ups w s₀ n b vs js := by
  induction n generalizing b with
  | zero => exact ⟨[b], [], .start h⟩
  | succ n ih =>
    obtain ⟨arrived, prev⟩ := bool_of_and_true h
    have early := ListTests.not_true_iff.mp prev
    match ListTests.or_cases arrived with
    | .inl old => exact Bool.noConfusion (early.symm.trans old)
    | .inr enough =>
      obtain ⟨e, link, passing⟩ := WebEnsembles.exists_of_countTrue (Nat.le_of_ble_eq_true enough)
      obtain ⟨kept, previous⟩ := bool_of_and_true passing
      obtain ⟨vs, js, trail⟩ := ih (exact_of_link ((kept_reach _ _ _ _ _).mp previous)
        link kept early)
      exact ⟨b :: vs, e.2 :: js, .step trail link kept h⟩

/-- The endpoint of a `Shortest` chain occurs in its vertex list. -/
theorem chain_end_mem {n b vs js} (h : Shortest ups w s₀ n b vs js) : b ∈ vs := by
  cases h <;> exact .head _

/-- Every vertex of a `Shortest` chain of length `n` is reached by time `n`. -/
theorem chain_reached {n b vs js} (h : Shortest ups w s₀ n b vs js) :
    ∀ a, a ∈ vs → KeptReach ups w s₀ n a := by
  induction h with
  | start seed =>
    intro a m
    exact (ListTests.mem_singleton_iff.mp m) ▸ .start seed
  | step _ _ _ hit ih =>
    intro a m
    exact (mem_cons_cases m).elim (fun e => e ▸ (kept_reach _ _ _ _ _).mp
      (bool_of_and_true hit).1) (fun tail => .stay (ih a tail))

/-- Each recorded position of a `Shortest` chain labels a listed link between two of its vertices. -/
theorem chain_edge {n b vs js} (h : Shortest ups w s₀ n b vs js) :
    ∀ i, i ∈ js → ∃ a c, a ∈ vs ∧ c ∈ vs ∧ (a, i) ∈ ups c := by
  induction h with
  | start => intro _ m; cases m
  | step prev link _ _ ih =>
    intro i m
    cases mem_cons_cases m with
    | inl e => exact ⟨_, _, .tail _ (chain_end_mem prev), .head _, e ▸ link⟩
    | inr tail =>
      obtain ⟨a, c, ma, mc, l⟩ := ih i tail
      exact ⟨a, c, .tail _ ma, .tail _ mc, l⟩

/-- A `Shortest` chain of length `n` has `n` kept positions and `n+1` distinct vertices.
Under `OneLink ups`, its positions are distinct as well. -/
theorem chain_facts {n b vs js} (h : Shortest ups w s₀ n b vs js) :
    js.length = n ∧ vs.length = n + 1 ∧ js.all (entry w) = true ∧ Distinct vs ∧
      (OneLink ups → Distinct js) := by
  induction h with
  | start => exact ⟨rfl, rfl, rfl, ⟨ListTests.not_mem_nil, trivial⟩, fun _ => trivial⟩
  | @step n a b vs js i prev link kept hit ih =>
    obtain ⟨lj, lv, ok, dv, dj⟩ := ih
    have fresh : b ∉ vs := fun m => Bool.noConfusion
      ((ListTests.not_true_iff.mp (bool_of_and_true hit).2).symm.trans
        (reach_gives (chain_reached prev b m)))
    refine ⟨congrArg Nat.succ lj, congrArg Nat.succ lv, bool_and_true kept ok,
      ⟨fresh, dv⟩, fun one => ⟨?_, dj one⟩⟩
    intro m
    obtain ⟨x, y, mx, my, old⟩ := chain_edge prev i m
    exact (one a b x y i link old).elim (fun e => fresh (e.2 ▸ my))
      (fun e => fresh (e.2 ▸ mx))

/-- On a `Shortest` chain of length `n`, the vertex at offset `j ≤ n` from the endpoint
has exact distance `n-j` from the starting set. -/
theorem chain_vertex_at {n b vs js} (path : Shortest ups w s₀ n b vs js) :
    ∀ j, j ≤ n → ∃ a, CoreHelpers.nth vs j = some a ∧ exactly ups w s₀ (n - j) a = true := by
  induction path with
  | start seed =>
    intro j hj
    cases j with
    | zero => exact ⟨_, rfl, seed⟩
    | succ j => exact absurd hj (Nat.not_succ_le_zero j)
  | step _ _ _ hit ih =>
    intro j hj
    cases j with
    | zero => exact ⟨_, rfl, hit⟩
    | succ j =>
      rw [Nat.succ_sub_succ]
      exact ih j (Nat.le_of_succ_le_succ hj)

/-- On a `Shortest` chain of length `n`, every offset `j < n` from the endpoint records
a kept link from vertex `j+1` to vertex `j` on the position at offset `j`. -/
theorem chain_link_at {n b vs js} (path : Shortest ups w s₀ n b vs js) :
    ∀ j, j < n → ∃ a b' i, CoreHelpers.nth vs (j + 1) = some a ∧ CoreHelpers.nth vs j = some b' ∧
      CoreHelpers.nth js j = some i ∧ (a, i) ∈ ups b' ∧ entry w i = true := by
  induction path with
  | start => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | step prev link kept _ ih =>
    intro j hj
    cases j with
    | zero => exact ⟨_, _, _, by cases prev <;> rfl, rfl, rfl, link, kept⟩
    | succ j => exact ih j (Nat.lt_of_succ_lt_succ hj)

/-- First arrival gives a kept chain with each vertex at its own exact distance.
Its vertices are distinct, and under the single-link condition its positions are distinct. -/
theorem shortest_chain {n b} (h : exactly ups w s₀ n b = true) :
    ∃ vs js, Shortest ups w s₀ n b vs js ∧ js.length = n ∧ vs.length = n + 1 ∧
      js.all (entry w) = true ∧ Distinct vs ∧ (OneLink ups → Distinct js) := by
  obtain ⟨vs, js, path⟩ := chain_exists h
  exact ⟨vs, js, path, chain_facts path⟩

/-- A backward walk ending at a fixed formation is recorded by its positions, last link first. -/
def backward (ups : Web α) : Nat → α → List (List Nat)
  | 0, _ => [[]]
  | n + 1, b => joinMap (fun e => (backward ups n e.1).map (e.2 :: ·)) (ups b)

/-- A forward walk records its endpoint and its positions, last link first. -/
def forward (downs : Web α) (srcs : List α) : Nat → List (α × List Nat)
  | 0 => srcs.map fun a => (a, [])
  | n + 1 => joinMap (fun r => (downs r.1).map fun e => (e.1, e.2 :: r.2)) (forward downs srcs n)

/-- If each listed entry expands to at most `k` entries, concatenating the expansions
gives at most `xs.length * k` entries. -/
theorem joined_length_le {g : α → List β} (k : Nat) :
    ∀ xs : List α, (∀ x, x ∈ xs → (g x).length ≤ k) → (joinMap g xs).length ≤ xs.length * k
  | [], _ => Nat.le_of_eq (Nat.zero_mul _).symm
  | x :: xs, bound => by
    change (g x ++ joinMap g xs).length ≤ (xs.length + 1) * k
    rw [ListTests.length_append, Nat.succ_mul, Nat.add_comm (xs.length * k)]
    exact Nat.add_le_add (bound x (.head _)) (joined_length_le k xs fun y m => bound y (.tail _ m))

/-- If every in-list has length at most `Δ`, at most `Δ^n` backward walks of length `n`
are listed at any given endpoint. -/
theorem backward_length {Δ : Nat} (deg : ∀ a, (ups a).length ≤ Δ) :
    ∀ n b, (backward ups n b).length ≤ Δ ^ n
  | 0, _ => Nat.le_refl _
  | n + 1, b => calc
      _ ≤ (ups b).length * Δ ^ n := joined_length_le _ _ fun e _ =>
        (length_map _ _).symm ▸ backward_length deg n e.1
      _ ≤ Δ * Δ ^ n := Nat.mul_le_mul_right _ (deg b)
      _ = _ := Nat.mul_comm _ _

/-- If every out-list has length at most `Δ`, the forward listing from `srcs` contains
at most `srcs.length * Δ^n` walks of length `n`. -/
theorem forward_length {downs : Web α} {Δ : Nat} (srcs : List α) (deg : ∀ a, (downs a).length ≤ Δ) :
    ∀ n, (forward downs srcs n).length ≤ srcs.length * Δ ^ n
  | 0 => by rw [forward, length_map, Nat.pow_zero, Nat.mul_one]; exact Nat.le_refl _
  | n + 1 => calc
      _ ≤ (forward downs srcs n).length * Δ := joined_length_le _ _ fun r _ =>
        (length_map _ _).symm ▸ deg r.1
      _ ≤ srcs.length * Δ ^ n * Δ := Nat.mul_le_mul_right _ (forward_length srcs deg n)
      _ = _ := mul_assoc_nat _ _ _

/-- The positions of a `Shortest` chain occur in the backward listing for its length and endpoint. -/
theorem backward_mem {n b vs js} (trail : Shortest ups w s₀ n b vs js) :
    js ∈ backward ups n b := by
  induction trail with
  | start => exact .head _
  | @step n a b vs js i _ link _ _ ih =>
    exact mem_joinMap (fun e : α × Nat => (backward ups n e.1).map (e.2 :: ·))
      (ListTests.mem_map_of (f := (i :: ·)) ih) link

/-- Every link listed into `b` from `a` also appears in the out-list of `a` with the same position. -/
def Covers (ups downs : Web α) : Prop :=
  ∀ a b i, (a, i) ∈ ups b → (b, i) ∈ downs a

/-- If the out-lists cover the in-links and `srcs` lists every start, the endpoint and
positions of any `Shortest` chain appear together in the forward listing for its length. -/
theorem forward_mem {downs : Web α} {srcs : List α} (covers : Covers ups downs)
    (starts : ∀ a, s₀ a = true → a ∈ srcs) {n b vs js} (trail : Shortest ups w s₀ n b vs js) :
    (b, js) ∈ forward downs srcs n := by
  induction trail with
  | start seed => exact ListTests.mem_map_of (starts _ seed)
  | step _ link _ _ ih =>
    exact mem_joinMap (fun r : α × List Nat => (downs r.1).map fun e => (e.1, e.2 :: r.2))
      (ListTests.mem_map_of (covers _ _ _ link)) ih

/-- Test whether a list of course positions has no repetitions. -/
def different : List Nat → Bool
  | [] => true
  | i :: xs => !xs.contains i && different xs

/-- The position test returns true exactly for lists satisfying `Distinct`. -/
theorem different_iff : ∀ xs, different xs = true ↔ Distinct xs
  | [] => ⟨fun _ => trivial, fun _ => rfl⟩
  | _ :: xs =>
    ⟨fun ok => ⟨ListTests.contains_false_iff.mp (ListTests.not_true_iff.mp (bool_of_and_true ok).1),
      (different_iff xs).mp (bool_of_and_true ok).2⟩, fun d =>
      bool_and_true (ListTests.not_true_iff.mpr (ListTests.contains_false_iff.mpr d.1))
        ((different_iff xs).mpr d.2)⟩

/-- Test whether the list has length `n`, its positions are distinct, and the course keeps them all. -/
def keptAt (n : Nat) (js : List Nat) (w : List Bool) :=
  ((js.length == n) && different js) && js.all (entry w)

/-- Under `OneLink ups`, the positions of a `Shortest` chain of length `n` pass `keptAt n`. -/
theorem keptAt_of_chain {n b vs js} (one : OneLink ups) (h : Shortest ups w s₀ n b vs js) :
    keptAt n js w = true :=
  let ⟨len, _, kept, _, d⟩ := chain_facts h
  bool_and_true (bool_and_true (ListTests.decide_true_iff.mpr len) ((different_iff _).mpr (d one))) kept

local notation "μ(" p "," q "," N ")" => mass (Typicality.courses N) (weight p q)

/-- For any list of positions, the mass of courses passing `keptAt n`, multiplied by
`(p+q)^n`, is at most `p^n * (p+q)^N`. -/
theorem keptAt_mass_le (p q N n : Nat) (js : List Nat) :
    μ(p,q,N) (keptAt n js) * (p + q) ^ n ≤ p ^ n * (p + q) ^ N := by
  cases h : ((js.length == n) && different js) with
  | false =>
    have eq := event_mass_congr p q N (e := keptAt n js) (f := fun _ => false)
      fun _ => by unfold keptAt; rw [h]; rfl
    rw [eq, mass_none, Nat.zero_mul]
    exact Nat.zero_le _
  | true =>
    obtain ⟨len, d⟩ := bool_of_and_true h
    have eq := event_mass_congr p q N (e := keptAt n js) (f := fun w => js.all (entry w))
      fun _ => by unfold keptAt; rw [h]; rfl
    rw [eq, ← (ListTests.decide_true_iff.mp len : js.length = n)]
    exact cylinder_le _ _ _ _ ((different_iff _).mp d)

/-- For any list of candidates with assigned positions, the sum of their `keptAt n` masses,
multiplied by `(p+q)^n`, is at most `cs.length * (p^n * (p+q)^N)`. -/
theorem listed_mass_le (p q N n : Nat) (cs : List β) (positions : β → List Nat) :
    total cs (fun c => μ(p,q,N) (keptAt n (positions c))) * (p + q) ^ n ≤
      cs.length * (p ^ n * (p + q) ^ N) := by
  rw [← Loops.total_mul_const, ← total_const]
  exact total_le cs fun c _ => keptAt_mass_le _ _ _ _ (positions c)

/-- If every course satisfying the event has a listed candidate passing `keptAt n`, the event's
mass times `(p+q)^n` is at most `cs.length * (p^n * (p+q)^N)`. -/
theorem covered_mass_le (p q N n : Nat) (cs : List β) (positions : β → List Nat)
    (event : List Bool → Bool) (cover : ∀ w, event w = true →
      ∃ c, c ∈ cs ∧ keptAt n (positions c) w = true) :
    μ(p,q,N) event * (p + q) ^ n ≤ cs.length * (p ^ n * (p + q) ^ N) := by
  have incl := mass_mono (domain := Typicality.courses N) (weight p q)
    (after := fun w => cs.any fun c => keptAt n (positions c) w)
    (fun w _ h => ListTests.any_true_iff.mpr (cover w h))
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans incl
    (SurvivingDraws.mass_any_le _ _ cs fun c => keptAt n (positions c)))) (listed_mass_le _ _ _ _ cs positions)

/-- With at most Δ in-links per formation and one link up to reversal per position,
the mass of first arrival at a fixed formation satisfies the degree bound. -/
theorem target_bound (p q N n Δ : Nat) (b : α) (deg : ∀ a, (ups a).length ≤ Δ)
    (one : OneLink ups) (s₀ : α → Bool) :
    μ(p,q,N) (fun w => exactly ups w s₀ n b) * (p + q) ^ n ≤ (Δ * p) ^ n * (p + q) ^ N := by
  calc
    _ ≤ (backward ups n b).length * (p ^ n * (p + q) ^ N) :=
      covered_mass_le _ _ _ _ _ id _ fun _ h => by
        obtain ⟨vs, js, path⟩ := chain_exists h
        exact ⟨js, backward_mem path, keptAt_of_chain one path⟩
    _ ≤ Δ ^ n * (p ^ n * (p + q) ^ N) := Nat.mul_le_mul_right _ (backward_length deg n b)
    _ = _ := by rw [Naturals.mul_pow_eq, mul_assoc_nat]

/-- Read first arrival on endpoints of forward walks of length n from the listed starts. -/
def sourceEvent (ups downs : Web α) (s₀ : α → Bool) (srcs : List α) (n : Nat) (w : List Bool) :=
  (forward downs srcs n).any fun r => exactly ups w s₀ n r.1

/-- A true source event exhibits a formation first reached at distance `n`, for arbitrary
out-lists and any list of candidate starts. -/
theorem exists_exactly_of_sourceEvent {downs : Web α} {srcs : List α} {n : Nat}
    (yes : sourceEvent ups downs s₀ srcs n w = true) : ∃ b, exactly ups w s₀ n b = true := by
  obtain ⟨r, _, h⟩ := ListTests.any_true_iff.mp yes
  exact ⟨r.1, h⟩

/-- If the out-lists cover the in-links and `srcs` lists every start, the source event
holds exactly when some formation first arrives at distance `n`. -/
theorem sourceEvent_iff {downs : Web α} {srcs : List α} (covers : Covers ups downs)
    (starts : ∀ a, s₀ a = true → a ∈ srcs) (n : Nat) :
    sourceEvent ups downs s₀ srcs n w = true ↔ ∃ b, exactly ups w s₀ n b = true := by
  constructor
  · exact exists_exactly_of_sourceEvent
  · intro ⟨b, h⟩
    obtain ⟨vs, js, path⟩ := chain_exists h
    exact ListTests.any_true_iff.mpr ⟨(b, js), forward_mem covers starts path, h⟩

/-- For covering out-lists of degree at most Δ, listed starts, and one link up to reversal
per position, the mass of some first arrival at distance n satisfies the source bound. -/
theorem source_bound (p q N n Δ : Nat) {downs : Web α} {srcs : List α}
    (covers : Covers ups downs) (deg : ∀ a, (downs a).length ≤ Δ) (one : OneLink ups)
    (starts : ∀ a, s₀ a = true → a ∈ srcs) :
    μ(p,q,N) (sourceEvent ups downs s₀ srcs n) * (p + q) ^ n ≤
      srcs.length * (Δ * p) ^ n * (p + q) ^ N := by
  calc
    _ ≤ (forward downs srcs n).length * (p ^ n * (p + q) ^ N) :=
      covered_mass_le _ _ _ _ _ Prod.snd _ fun _ h => by
        obtain ⟨b, hit⟩ := exists_exactly_of_sourceEvent h
        obtain ⟨vs, js, path⟩ := chain_exists hit
        exact ⟨(b, js), forward_mem covers starts path, keptAt_of_chain one path⟩
    _ ≤ (srcs.length * Δ ^ n) * (p ^ n * (p + q) ^ N) :=
      Nat.mul_le_mul_right _ (forward_length srcs deg n)
    _ = _ := by rw [Naturals.mul_pow_eq, ← mul_assoc_nat srcs.length, mul_assoc_nat _ (p ^ n)]

namespace Walls

/-- Three leaves point into one hub, each on its own position. -/
def spokes : Web Nat
  | 0 => [0, 1, 2].map fun i => (i + 1, i)
  | _ + 1 => []

/-- For every listed spoke at position `i`, the target is zero and the source is `i+1`. -/
theorem spoke_endpoints {a b i} (h : (a, i) ∈ spokes b) : b = 0 ∧ a = i + 1 := by
  cases b with
  | zero =>
    obtain ⟨j, _, eq⟩ := ListTests.mem_map_iff.mp h
    have src := congrArg Prod.fst eq
    have pos := congrArg Prod.snd eq
    exact ⟨rfl, src.symm.trans (congrArg Nat.succ pos)⟩
  | succ _ => cases h

/-- The three-spoke hub has unique links per position, exceeds degree one,
and violates the degree-one target estimate on three unit-weight positions. -/
theorem degree_wall : OneLink spokes ∧ (spokes 0).length > 1 ∧
    μ(1,1,3) (fun w => exactly spokes w (fun a => [1, 2, 3].contains a) 1 0) = 7 ∧
    μ(1,1,3) (fun w => exactly spokes w (fun a => [1, 2, 3].contains a) 1 0) * (1 + 1) ^ 1 >
      (1 * 1) ^ 1 * (1 + 1) ^ 3 := by
  refine ⟨fun _ _ _ _ _ h h' => .inl ⟨(spoke_endpoints h).2.trans (spoke_endpoints h').2.symm,
    (spoke_endpoints h).1.trans (spoke_endpoints h').1.symm⟩, ?_⟩
  decide

/-- Both links on the two-link path read position zero. -/
def shared : Web Nat
  | 1 => [(0, 0)]
  | 2 => [(1, 0)]
  | _ => []

/-- On the two-link path with a shared position, every in-list has length at most one
and `OneLink` fails. From vertex zero on one unit-weight position, first arrival at vertex two
at distance two has mass one and violates the degree-one bound. -/
theorem shared_wall : (∀ a, (shared a).length ≤ 1) ∧ ¬ OneLink shared ∧
    μ(1,1,1) (fun w => exactly shared w (fun a => a == 0) 2 2) = 1 ∧
    μ(1,1,1) (fun w => exactly shared w (fun a => a == 0) 2 2) * (1 + 1) ^ 2 >
      (1 * 1) ^ 2 * (1 + 1) ^ 1 := by
  constructor
  · intro a
    cases a with
    | zero => decide
    | succ a =>
      cases a with
      | zero => decide
      | succ a => cases a <;> exact Nat.le_of_ble_eq_true rfl
  · refine ⟨fun one => ?_, by decide⟩
    have bad := one 0 1 1 2 0 (.head _) (.head _)
    exact (by decide : ¬ ((0 = 1 ∧ 1 = 2) ∨ (0 = 2 ∧ 1 = 1))) bad

end Walls

/-- A constant times the number of listed entries passing a Boolean test equals the total
that counts the constant at each passing occurrence and zero elsewhere. -/
theorem weighted_count (k : Nat) (e : α → Bool) : ∀ xs : List α,
    k * (GrammarLaws.keep e xs).length = total xs (fun x => if e x = true then k else 0)
  | [] => rfl
  | x :: xs => by
    change k * (cond (e x) (x :: GrammarLaws.keep e xs) (GrammarLaws.keep e xs)).length =
      (if e x = true then k else 0) + _
    cases e x with
    | false => exact (weighted_count k e xs).trans (Nat.zero_add _).symm
    | true => exact (Nat.mul_succ _ _).trans ((Nat.add_comm _ _).trans
        (congrArg (k + ·) (weighted_count k e xs)))

/-- For finite lists of outcomes and candidates, natural outcome weights, and a Boolean test,
the weighted count of passing candidates equals the sum of their individual passing masses.
This is the general form of the swap in `VotedElimination.survivors_first_moment` for independent
draws. Here an indicator counts each passing occurrence, `total_swap` from `Flow` exchanges the
sums, and `mass_eq_total` identifies each inner sum with a mass. Neither theorem calls the other. -/
theorem first_moment (domain : List α) (wt : α → Nat) (cs : List β) (test : β → α → Bool) :
    total domain (fun x => wt x * (GrammarLaws.keep (fun c => test c x) cs).length) =
      total cs (fun c => mass domain wt (test c)) :=
  (total_congr (fun x => weighted_count (wt x) (fun c => test c x) cs) domain).trans
    ((total_swap (fun x c => if test c x = true then wt x else 0) cs domain).trans
      (total_congr (fun c => (mass_eq_total wt (test c) domain).symm) cs))

/-- If every chain in `cs` has `n` distinct positions below `N`, count each listed occurrence
whose positions a course keeps and sum that count with course weights `p, q`. This weighted count
multiplied by `(p+q)^n` equals `cs.length * p^n * (p+q)^N`. -/
theorem kept_chains_moment (p q N n : Nat) (cs : List β) (pos : β → List Nat)
    (valid : ∀ c, c ∈ cs → (pos c).length = n ∧ Distinct (pos c) ∧ ∀ i, i ∈ pos c → i < N) :
    total (Typicality.courses N) (fun w => weight p q w *
      (GrammarLaws.keep (fun c => (pos c).all (entry w)) cs).length) * (p + q) ^ n =
      cs.length * p ^ n * (p + q) ^ N := by
  rw [first_moment (Typicality.courses N) (weight p q) cs (fun c w => (pos c).all (entry w)),
    ← Loops.total_mul_const, mul_assoc_nat, ← total_const]
  have each (c) (m : c ∈ cs) :
      μ(p,q,N) (fun w => (pos c).all (entry w)) * (p + q) ^ n = p ^ n * (p + q) ^ N := by
    obtain ⟨len, d, inside⟩ := valid c m
    rw [← len]
    exact cylinder_eq _ _ _ _ d inside
  exact Nat.le_antisymm (total_le _ fun c m => Nat.le_of_eq (each c m))
    (total_le _ fun c m => Nat.le_of_eq (each c m).symm)

/-- Count arrivals at distinct listed formations by matching each to a kept forward walk
ending there. Out-lists cover in-links, all starts are listed, and each position names
one link up to reversal. -/
theorem shell_count_le {downs : Web α} {srcs all : List α} (covers : Covers ups downs)
    (one : OneLink ups) (starts : ∀ a, s₀ a = true → a ∈ srcs) (once : Distinct all) (n : Nat) :
    (GrammarLaws.keep (exactly ups w s₀ n) all).length ≤
      (GrammarLaws.keep (fun r => keptAt n r.2 w) (forward downs srcs n)).length := by
  apply length_le_of_matched (S := fun b r => b = r.1) (GrammarLaws.distinct_keep _ once)
  · intro b m
    obtain ⟨vs, js, path⟩ := chain_exists (GrammarLaws.mem_keep.mp m).2
    exact ⟨(b, js), GrammarLaws.mem_keep.mpr ⟨forward_mem covers starts path,
      keptAt_of_chain one path⟩, rfl⟩
  · exact fun _ _ _ _ _ a b => a.trans b.symm

/-- Under the out-list degree bound, coverage, listed starts and single-link condition,
the scaled sum of first-arrival masses over distinct listed formations has the same
upper bound as the source event. -/
theorem shell_mass_le (p q N n Δ : Nat) {downs : Web α} {srcs all : List α}
    (covers : Covers ups downs) (deg : ∀ a, (downs a).length ≤ Δ) (one : OneLink ups)
    (starts : ∀ a, s₀ a = true → a ∈ srcs) (once : Distinct all) :
    total all (fun b => μ(p,q,N) (fun w => exactly ups w s₀ n b)) * (p + q) ^ n ≤
      srcs.length * (Δ * p) ^ n * (p + q) ^ N := by
  let cs := forward downs srcs n
  have compare : total all (fun b => μ(p,q,N) (fun w => exactly ups w s₀ n b)) ≤
      total cs (fun r => μ(p,q,N) (keptAt n r.2)) := by
    rw [← first_moment, ← first_moment]
    exact total_le _ fun _ _ => Nat.mul_le_mul_left _ (shell_count_le covers one starts once n)
  calc
    _ ≤ total cs (fun r => μ(p,q,N) (keptAt n r.2)) * (p + q) ^ n := Nat.mul_le_mul_right _ compare
    _ ≤ cs.length * (p ^ n * (p + q) ^ N) := listed_mass_le _ _ _ _ cs Prod.snd
    _ ≤ (srcs.length * Δ ^ n) * (p ^ n * (p + q) ^ N) :=
      Nat.mul_le_mul_right _ (forward_length srcs deg n)
    _ = _ := by rw [Naturals.mul_pow_eq, ← mul_assoc_nat srcs.length, mul_assoc_nat _ (p ^ n)]

/-- At the next step, reached mass splits into earlier reach and first arrivals. -/
theorem reached_mass_step (p q N t : Nat) (ups : Web α) (s₀ : α → Bool) (b : α) :
    μ(p,q,N) (fun w => reached ups w s₀ (t + 1) b) =
      μ(p,q,N) (fun w => reached ups w s₀ t b) + μ(p,q,N) (fun w => exactly ups w s₀ (t + 1) b) := by
  let old := fun w => reached ups w s₀ t b
  let next := fun w => reached ups w s₀ (t + 1) b
  have first : μ(p,q,N) (fun w => next w && old w) = μ(p,q,N) old := by
    apply event_mass_congr
    intro w
    cases h : old w with
    | false => cases next w <;> rfl
    | true =>
      have later : next w = true := reach_gives (.stay ((kept_reach _ _ _ _ _).mp h))
      rw [later]
      rfl
  exact (ConditionalWeights.mass_split old (weight p q) next _).trans (congrArg (· + _) first)

/-- If c+r=D, the initial quantity is at most K, its successive increments are E,
and E(k) D^k ≤ K r^k for positive k, the scaled cumulative bound retains a remainder
of K r^(t+1). -/
theorem geometric_remainder {A E : Nat → Nat} {K c r D : Nat}
    (gap : c + r = D) (initial : A 0 ≤ K) (step : ∀ t, A (t + 1) = A t + E (t + 1))
    (shell : ∀ t, E (t + 1) * D ^ (t + 1) ≤ K * r ^ (t + 1)) :
    ∀ t, c * A t * D ^ t + K * r ^ (t + 1) ≤ K * D * D ^ t
  | 0 => by
    change c * A 0 * 1 + K * r ^ 1 ≤ K * D * 1
    rw [Nat.mul_one, Nat.mul_one, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    calc
      _ ≤ c * K + K * r := Nat.add_le_add_right (Nat.mul_le_mul_left _ initial) _
      _ = _ := by rw [Nat.mul_comm c K, ← Nat.mul_add, gap]
  | t + 1 => by
    let u := D ^ t
    let v := r ^ (t + 1)
    have increment : c * E (t + 1) * (u * D) ≤ c * (K * v) := by
      rw [mul_assoc_nat]
      exact Nat.mul_le_mul_left _ (shell t)
    have spend : c * E (t + 1) * (u * D) + K * (v * r) ≤ K * v * D := calc
      _ ≤ c * (K * v) + K * (v * r) := Nat.add_le_add_right increment _
      _ = _ := by rw [Nat.mul_comm c (K * v), ← mul_assoc_nat K v, ← Nat.mul_add, gap]
    have previous := geometric_remainder gap initial step shell t
    change c * A (t + 1) * (u * D) + K * (v * r) ≤ K * D * (u * D)
    rw [step t, Nat.mul_add, add_mul_split, Nat.add_assoc]
    calc
      _ ≤ c * A t * (u * D) + K * v * D := Nat.add_le_add_left spend _
      _ = (c * A t * u + K * v) * D := by rw [add_mul_split, mul_assoc_nat (c * A t)]
      _ ≤ K * D * u * D := Nat.mul_le_mul_right _ previous
      _ = _ := mul_assoc_nat _ _ _

/-- If the out-lists cover all in-links and have degree at most `Δ`, every start is listed in
`srcs`, `OneLink ups` holds, `all` is without repetition, and `c + Δ*p = p+q`, the reached mass
summed over `all` at any finite time, times `c`, is at most `srcs.length * (p+q) * (p+q)^N`.
The estimate bounds reached mass only where `Δ*p < p+q`, equivalently `c > 0` under the gap
equation. At `c = 0` it reads `0 ≤ srcs.length * (p+q) * (p+q)^N`. -/
theorem reached_total_bound (p q N t Δ c : Nat) {downs : Web α} {srcs all : List α}
    (gap : c + Δ * p = p + q) (covers : Covers ups downs) (deg : ∀ a, (downs a).length ≤ Δ)
    (one : OneLink ups) (starts : ∀ a, s₀ a = true → a ∈ srcs) (once : Distinct all) :
    c * total all (fun b => μ(p,q,N) (fun w => reached ups w s₀ t b)) ≤
      srcs.length * (p + q) * (p + q) ^ N := by
  let A := fun k => total all (fun b => μ(p,q,N) (fun w => reached ups w s₀ k b))
  let E := fun k => total all (fun b => μ(p,q,N) (fun w => exactly ups w s₀ k b))
  let K := srcs.length * (p + q) ^ N
  have shell (k) : E k * (p + q) ^ k ≤ K * (Δ * p) ^ k :=
    Nat.le_trans (shell_mass_le _ _ _ _ _ covers deg one starts once)
      (Nat.le_of_eq (Naturals.mul_right_comm _ _ _))
  have initial : A 0 ≤ K := by
    have h := shell 0
    change A 0 * 1 ≤ K * 1 at h
    rw [Nat.mul_one, Nat.mul_one] at h
    exact h
  have step (k) : A (k + 1) = A k + E (k + 1) :=
    (total_congr (fun b => reached_mass_step p q N k ups s₀ b) all).trans (total_add _ _ _)
  cases c with
  | zero => rw [Nat.zero_mul]; exact Nat.zero_le _
  | succ c =>
    have pos : 0 < p + q := gap ▸ Nat.lt_of_lt_of_le (Nat.succ_pos c) (Nat.le_add_right _ _)
    have power : 0 < (p + q) ^ t := Loops.pow_le_pow_exp pos (Nat.zero_le t)
    have h := geometric_remainder gap initial step (fun k => shell (k + 1)) t
    have scale := Nat.le_trans (Nat.le_add_right _ _) h
    have unscale : (c + 1) * A t ≤ K * (p + q) := by
      apply Nat.le_of_mul_le_mul_left (c := (p + q) ^ t) _ power
      rw [Nat.mul_comm _ ((c + 1) * A t), Nat.mul_comm _ (K * (p + q))]
      exact scale
    exact Nat.le_trans unscale (Nat.le_of_eq (Naturals.mul_right_comm _ _ _))

/-- If `all` lists every formation, `WebEnsembles.kept_connected` identifies reach at time
`all.length` with connection by a kept chain of some finite length. Completeness alone suffices
for this characterization. If `OneLink ups` holds, the out-lists cover every in-link and have
length at most `Δ`, `srcs` lists every start, `Distinct all` holds, and `c + Δ*p = p+q`, then
the reach mass at that time, summed over `all` and multiplied by `c`, is at most
`srcs.length * (p+q) * (p+q)^N`. -/
theorem connected_total_bound (p q N Δ c : Nat) {downs : Web α} {srcs all : List α}
    (gap : c + Δ * p = p + q) (covers : Covers ups downs) (deg : ∀ a, (downs a).length ≤ Δ)
    (one : OneLink ups) (starts : ∀ a, s₀ a = true → a ∈ srcs) (once : Distinct all)
    (every : ∀ a, a ∈ all) :
    (∀ w b, reached ups w s₀ all.length b = true ↔ ∃ t, KeptReach ups w s₀ t b) ∧
      c * total all (fun b => μ(p,q,N) (fun w => reached ups w s₀ all.length b)) ≤
        srcs.length * (p + q) * (p + q) ^ N :=
  ⟨fun w b => (WebEnsembles.kept_connected ups w s₀ every b).symm,
    reached_total_bound _ _ _ _ _ _ gap covers deg one starts once⟩

end Becoming.WebSubcritical
