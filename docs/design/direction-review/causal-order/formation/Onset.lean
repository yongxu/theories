import Stock
import Offers

/-!
# Onset: First Self-Contained Depth of Intrinsic Distinction

Whereas `Stock.lean` fixes a pair `(x, y)` and uses `Stock L n` as a side-material pool
(`SameWith L (Stock L n)`), this module presupposes no pair, distinction, query, initial
state, or reference task. Instead, `SplitAt L n` asks when a single local formation
succeeds on one input tuple and fails on another while *all* inputs—both background
siblings and exchanged alternatives—already lie inside the same formation-depth bound
`Stock L n`.

- `stock_seed`: any tree in `Stock L n` witnesses a zero-input seed in `Stock L 0`.
- `splitAt_iff_frame`: under `FinitePorts P`, `SplitAt L n` holds if and only if some
  frame ready in `Stock L n` separates two histories `x, y` also in `Stock L n`.
- `FirstSplit L n` is the least depth bound `n` with `SplitAt L n`, and is unique
  (`firstSplit_unique`). Here "first" measures only the maximum prior formation depth
  required across all participating inputs; it does not presuppose a physical clock or
  guarantee that this split occurs along every temporal trajectory.
- `distinction_iff_firstSplit` and `incompatible_iff_firstSplit`: under `FinitePorts P`,
  intrinsic contextual distinction for a hereditary `L`—and hence offer-level
  incompatibility `Incompatible R` for a local relational law `R`—holds if and only if
  `FirstSplit` occurs at some finite depth `n`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

section

variable {S : Type u} {P : S → Type u} {V : Type u}

/-- At formation-depth bound `n`, some constructor `a` succeeds on an input tuple `f` and
fails on an input tuple `g`, with every input of both tuples already in `Stock L n`. -/
def SplitAt (L : Tree P → Prop) (n : Nat) : Prop :=
  ∃ (a : S) (f g : P a → Tree P), (∀ i, Stock L n (f i)) ∧ (∀ i, Stock L n (g i)) ∧ L (.node a f) ∧ ¬ L (.node a g)

/-- The least formation-depth bound `n` at which a self-contained local split occurs.
"First" refers solely to the maximum prior formation depth required across all inputs of
the splitting combination, not physical time, and does not guarantee occurrence along
every temporal trajectory. -/
def FirstSplit (L : Tree P → Prop) (n : Nat) : Prop :=
  SplitAt L n ∧ ∀ m, m < n → ¬ SplitAt L m

/-- Any tree in `Stock L n` contains a zero-input formation in `Stock L 0`. -/
theorem stock_seed {L : Tree P → Prop} {n : Nat} {t : Tree P} (ht : Stock L n t) :
    ∃ z, Stock L 0 z := by
  induction n generalizing t with
  | zero => exact ⟨t, ht⟩
  | succ k ih =>
    cases t with
    | node a f =>
      rcases (stock_succ L k a f).mp ht with ⟨hL, hkids⟩
      by_cases hemp : P a → False
      · exact ⟨.node a f, (stock_zero L a f).mpr ⟨hL, hemp⟩⟩
      · exact Classical.byContradiction fun hno =>
          hemp fun i => hno (ih (hkids i))

/-- `SplitAt L` is monotone in the formation-depth bound `n`. -/
theorem splitAt_mono {L : Tree P → Prop} {m n : Nat} (hmn : m ≤ n) (h : SplitAt L m) :
    SplitAt L n := by
  rcases h with ⟨a, f, g, hsf, hsg, hlive, hdead⟩
  exact ⟨a, f, g, fun i => stock_mono hmn (hsf i), fun i => stock_mono hmn (hsg i), hlive, hdead⟩

/-- Under `FinitePorts P`, a tuple-level split within `Stock L n` is equivalent to a
single-port frame split whose side-materials and both exchanged focal inputs all belong
to `Stock L n`. No `Hereditary` assumption on `L` is needed. -/
theorem splitAt_iff_frame {L : Tree P → Prop} (hf : FinitePorts P) (n : Nat) :
    SplitAt L n ↔
      ∃ (e : Frame P) (x y : Tree P),
        Ready (Stock L n) e ∧ Stock L n x ∧ Stock L n y ∧ L (e.put x) ∧ ¬ L (e.put y) := by
  constructor
  · intro ⟨a, f, g, hsf, hsg, hlive, hdead⟩
    rcases hf a with ⟨l, hl⟩
    rcases pivotal_of_finite_diff ⟨l, fun i hi => False.elim (hi (hl i))⟩ hlive hdead with
      ⟨k, m, hmix, hputf, hputg⟩
    refine ⟨⟨a, k, m⟩, f k, g k, ?_, hsf k, hsg k, hputf, hputg⟩
    intro j _
    change Stock L n (m j)
    cases hmix j with
    | inl h1 =>
      rw [h1]
      exact hsf j
    | inr h2 =>
      rw [h2]
      exact hsg j
  · intro ⟨e, x, y, he, hx, hy, hputx, hputy⟩
    refine ⟨e.op, replace e.rest e.port x, replace e.rest e.port y, ?_, ?_, hputx, hputy⟩
    · intro i
      by_cases hi : i = e.port
      · rw [hi, replace_self]
        exact hx
      · rw [replace_other e.rest x hi]
        exact he i hi
    · intro i
      by_cases hi : i = e.port
      · rw [hi, replace_self]
        exact hy
      · rw [replace_other e.rest y hi]
        exact he i hi

/-- The least formation-depth bound `n` of a self-contained split is unique. -/
theorem firstSplit_unique {L : Tree P → Prop} {m n : Nat}
    (hm : FirstSplit L m) (hn : FirstSplit L n) : m = n := by
  apply Nat.le_antisymm
  · apply Nat.le_of_not_lt
    intro hlt
    exact hm.2 n hlt hn.1
  · apply Nat.le_of_not_lt
    intro hlt
    exact hn.2 m hlt hm.1

private theorem nat_le_add_right (a b : Nat) : a ≤ a + b := by
  induction b with
  | zero => exact Nat.le.refl
  | succ _ ih => exact Nat.le.step ih

private theorem nat_le_add_left (a b : Nat) : b ≤ a + b := by
  induction a with
  | zero =>
    rw [Nat.zero_add]
    exact Nat.le.refl
  | succ _ ih =>
    rw [Nat.succ_add]
    exact Nat.le.step ih

private theorem false_of_lt_zero {m : Nat} (h : m < 0) : False := by
  have h' : Nat.le (Nat.succ m) 0 := h
  cases h'

private theorem le_of_lt_succ {m k : Nat} (h : m < k + 1) : m ≤ k := by
  exact Nat.le_of_succ_le_succ h

private theorem exists_transition_of_nat {Q : Nat → Prop} (h0 : Q 0) :
    ∀ {N : Nat}, ¬ Q N → ∃ k : Nat, Q k ∧ ¬ Q (k + 1) := by
  intro N
  induction N with
  | zero =>
    intro h
    exact False.elim (h h0)
  | succ k ih =>
    intro hsucc
    by_cases hk : Q k
    · exact ⟨k, hk, hsucc⟩
    · exact ih hk

private theorem exists_firstSplit_of_splitAt {L : Tree P → Prop} {N : Nat}
    (hN : SplitAt L N) : ∃ n, FirstSplit L n := by
  by_cases h0 : SplitAt L 0
  · exact ⟨0, h0, fun _ hm => False.elim (false_of_lt_zero hm)⟩
  · rcases exists_transition_of_nat (Q := fun k => ¬ SplitAt L k) h0 (fun h => h hN) with
      ⟨k, hk, hk1⟩
    refine ⟨k + 1, Classical.byContradiction hk1, fun m hm hsm => ?_⟩
    exact hk (splitAt_mono (le_of_lt_succ hm) hsm)

/-- Under `Hereditary L` and `FinitePorts P`, an intrinsic contextual distinction exists
if and only if a self-contained local split first occurs at some finite depth bound `n`. -/
theorem distinction_iff_firstSplit {L : Tree P → Prop} (hL : Hereditary L)
    (hf : FinitePorts P) :
    (∃ x y, L x ∧ L y ∧ ¬ Equiv L x y) ↔ ∃ n, FirstSplit L n := by
  constructor
  · intro h
    rcases (exists_not_equiv_iff_exists_single_frame_sep hL).mp h with
      ⟨e, x, y, hx, hy, hputx, hputy⟩
    rcases exists_stock_ready hL hf (ready_live_of_live_put hL hputx) with ⟨ne, hne⟩
    rcases exists_stock_of_live hL hf hx with ⟨nx, hnx⟩
    rcases exists_stock_of_live hL hf hy with ⟨ny, hny⟩
    have hne' : Ready (Stock L (ne + nx + ny)) e :=
      (hne.mono (fun _ ht => stock_mono (nat_le_add_right ne nx) ht)).mono
        (fun _ ht => stock_mono (nat_le_add_right (ne + nx) ny) ht)
    have hnx' : Stock L (ne + nx + ny) x :=
      stock_mono (nat_le_add_right (ne + nx) ny) (stock_mono (nat_le_add_left ne nx) hnx)
    have hny' : Stock L (ne + nx + ny) y :=
      stock_mono (nat_le_add_left (ne + nx) ny) hny
    exact exists_firstSplit_of_splitAt
      ((splitAt_iff_frame hf (ne + nx + ny)).mpr ⟨e, x, y, hne', hnx', hny', hputx, hputy⟩)
  · intro ⟨n, hfirst⟩
    rcases (splitAt_iff_frame hf n).mp hfirst.1 with ⟨e, x, y, _, hx, hy, hputx, hputy⟩
    exact ⟨x, y, stock_live hx, stock_live hy, fun heq => hputy ((heq [e]).mp hputx)⟩

/-- Purely law-level onset: under `FinitePorts P`, a local relational law `R` is
offer-incompatible if and only if `Possible R` has a unique earliest self-contained
split depth `n`. -/
theorem incompatible_iff_firstSplit (R : Law P V) (hf : FinitePorts P) :
    Incompatible R ↔ ∃ n, FirstSplit (Possible R) n :=
  (incompatible_iff_distinction_of_finitePorts R hf).trans
    (distinction_iff_firstSplit (hereditary_possible R) hf)

end

end Intrinsic.Formation
