import Onset

/-!
# Propagation: Bridging Staged Path Separation and First Self-Contained Split

`Stock.lean` fixes a pair `(x, y)` and asks for the earliest side-material pool `Stock L n`
separating them along *some* path `c` (`Uses (Stock L n) c`), without bounding path length.
`Onset.lean` asks for the earliest depth bound `d` at which one local combination splits two
inputs already in `Stock L d` (`FirstSplit L d`).

We bridge both via `Staged L b c` (starting from `Stock L b`, each frame draws siblings from
one deeper layer). Under `Hereditary L` and `FinitePorts P`, `SplitAt L d` holds iff some
staged path separates two `Stock L b` histories within `b + c.length ≤ d + 1` (the reverse
direction needs only `Hereditary L`). Hence `FirstSplit L d` sets the exact global lower bound
`d + 1 ≤ b + c.length` (attained at `b = d, c.length = 1`), and for a fixed pool
`Uses (Stock L n) c` with `x, y ∈ Stock L m` gives `d + 1 ≤ max m n + c.length`. Shallow
histories under a shallow pool (`max m n < d`) may still need a long continuation `c`, so
the two notions of "first" cannot in general be equated. Depth and length here are formation
budgets only, not physical time, occurrence in time, or shortest length for a fixed `(x, y)`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

section

variable {S : Type u} {P : S → Type u}

/-- A single-hole path `c` staged from depth `b`: each frame is ready in `Stock L b` and
the remainder is staged from `b + 1`, matching the one-layer depth increment per step. -/
def Staged (L : Tree P → Prop) : Nat → List (Frame P) → Prop
  | _, [] => True
  | b, e :: c => Ready (Stock L b) e ∧ Staged L (b + 1) c

/-- Any path drawing all siblings from a fixed pool `Stock L n` is staged from any `b ≥ n`. -/
theorem staged_of_uses {L : Tree P → Prop} {n b : Nat} (hnb : n ≤ b) {c : List (Frame P)}
    (hc : Uses (Stock L n) c) : Staged L b c := by
  induction c generalizing b with
  | nil => trivial
  | cons e rest ih =>
    rcases uses_cons.mp hc with ⟨he, hrest⟩
    exact ⟨he.mono (fun _ ht => stock_mono hnb ht), ih (Nat.le.step hnb) hrest⟩

private theorem stock_replace {L : Tree P → Prop} {b : Nat} {e : Frame P} {t : Tree P}
    (he : Ready (Stock L b) e) (ht : Stock L b t) :
    ∀ i, Stock L b (replace e.rest e.port t i) := by
  intro i
  by_cases hi : i = e.port
  · rw [hi, replace_self]; exact ht
  · rw [replace_other e.rest t hi]; exact he i hi

private theorem stock_put {L : Tree P → Prop} {b : Nat} {e : Frame P} {t : Tree P}
    (he : Ready (Stock L b) e) (ht : Stock L b t) (hlive : L (e.put t)) :
    Stock L (b + 1) (e.put t) :=
  (stock_succ L b e.op (replace e.rest e.port t)).mpr ⟨hlive, stock_replace he ht⟩

private theorem splitAt_of_frame {L : Tree P → Prop} {b : Nat} {e : Frame P} {x y : Tree P}
    (he : Ready (Stock L b) e) (hx : Stock L b x) (hy : Stock L b y)
    (hlive : L (e.put x)) (hdead : ¬ L (e.put y)) : SplitAt L b :=
  ⟨e.op, replace e.rest e.port x, replace e.rest e.port y,
    stock_replace he hx, stock_replace he hy, hlive, hdead⟩

private theorem staged_of_splitAt {L : Tree P → Prop} (hf : FinitePorts P) {d : Nat}
    (h : SplitAt L d) :
    ∃ (b : Nat) (x y : Tree P) (c : List (Frame P)),
      Stock L b x ∧ Stock L b y ∧ Staged L b c ∧
      b + c.length = d + 1 ∧ ¬ (L (plug c x) ↔ L (plug c y)) := by
  rcases (splitAt_iff_frame hf d).mp h with ⟨e, x, y, he, hx, hy, hputx, hputy⟩
  refine ⟨d, x, y, [e], hx, hy, ⟨he, trivial⟩, ?_, fun hiff => hputy (hiff.mp hputx)⟩
  simp only [List.length_cons, List.length_nil]

/-- Reverse direction without `FinitePorts P`: under `Hereditary L`, any staged path
separating `x, y ∈ Stock L b` within budget `b + c.length ≤ d + 1` yields `SplitAt L d`. -/
theorem splitAt_of_staged {L : Tree P → Prop} (hL : Hereditary L)
    {b d : Nat} {x y : Tree P} {c : List (Frame P)}
    (hx : Stock L b x) (hy : Stock L b y) (hc : Staged L b c)
    (hbd : b + c.length ≤ d + 1)
    (hsep : ¬ (L (plug c x) ↔ L (plug c y))) :
    SplitAt L d := by
  induction c generalizing b x y with
  | nil =>
    exact False.elim (hsep ⟨fun _ => stock_live hy, fun _ => stock_live hx⟩)
  | cons e rest ih =>
    rcases (hc : Ready (Stock L b) e ∧ Staged L (b + 1) rest) with ⟨he, hrest⟩
    simp only [List.length_cons] at hbd
    have hle : b ≤ d := by omega
    have hnext : (b + 1) + rest.length ≤ d + 1 := by omega
    by_cases hpx : L (e.put x)
    · by_cases hpy : L (e.put y)
      · exact ih (stock_put he hx hpx) (stock_put he hy hpy) hrest hnext hsep
      · exact splitAt_mono hle (splitAt_of_frame he hx hy hpx hpy)
    · by_cases hpy : L (e.put y)
      · exact splitAt_mono hle (splitAt_of_frame he hy hx hpy hpx)
      · exact False.elim (hsep (equiv_of_not_live hL hpx hpy rest))

/-- Under `Hereditary L` and `FinitePorts P`, `SplitAt L d` is equivalent to staged
single-hole separation from some `Stock L b` within depth budget `b + c.length ≤ d + 1`. -/
theorem splitAt_iff_staged {L : Tree P → Prop} (hL : Hereditary L) (hf : FinitePorts P) (d : Nat) :
    SplitAt L d ↔
      ∃ (b : Nat) (x y : Tree P) (c : List (Frame P)),
        Stock L b x ∧ Stock L b y ∧ Staged L b c ∧
        b + c.length ≤ d + 1 ∧ ¬ (L (plug c x) ↔ L (plug c y)) := by
  constructor
  · intro h
    rcases staged_of_splitAt hf h with ⟨b, x, y, c, hx, hy, hc, heq, hsep⟩
    exact ⟨b, x, y, c, hx, hy, hc, by omega, hsep⟩
  · rintro ⟨b, x, y, c, hx, hy, hc, hbd, hsep⟩
    exact splitAt_of_staged hL hx hy hc hbd hsep

/-- Global depth-budget lower bound (needs only `Hereditary L`, not `FinitePorts P`):
if `FirstSplit L d`, then every staged separating path from `Stock L b` satisfies
`d + 1 ≤ b + c.length`. Does not assert shortest length for a fixed `(x, y)` or
occurrence in physical time. -/
theorem firstSplit_le_budget {L : Tree P → Prop} (hL : Hereditary L) {d : Nat}
    (h : FirstSplit L d) {b : Nat} {x y : Tree P} {c : List (Frame P)}
    (hx : Stock L b x) (hy : Stock L b y) (hc : Staged L b c)
    (hsep : ¬ (L (plug c x) ↔ L (plug c y))) :
    d + 1 ≤ b + c.length := by
  have hpos : 0 < c.length := by
    cases c with
    | nil => exact False.elim (hsep ⟨fun _ => stock_live hy, fun _ => stock_live hx⟩)
    | cons _ _ => simp only [List.length_cons]; omega
  apply Nat.le_of_not_lt
  intro hlt
  have hkd : b + c.length - 1 < d := by omega
  have hbk : b + c.length ≤ (b + c.length - 1) + 1 := by omega
  exact h.2 (b + c.length - 1) hkd (splitAt_of_staged hL hx hy hc hbk hsep)

/-- Under `FinitePorts P`, the lower bound `d + 1` in `firstSplit_le_budget` is attained
(at `b = d`, `c.length = 1`). No `Hereditary` assumption is needed. -/
theorem firstSplit_budget_attained {L : Tree P → Prop} (hf : FinitePorts P) {d : Nat}
    (h : FirstSplit L d) :
    ∃ (b : Nat) (x y : Tree P) (c : List (Frame P)),
      Stock L b x ∧ Stock L b y ∧ Staged L b c ∧
      b + c.length = d + 1 ∧ ¬ (L (plug c x) ↔ L (plug c y)) :=
  staged_of_splitAt hf h.1

/-- Fixed side-material pool corollary (needs only `Hereditary L`): if `x, y ∈ Stock L m`
are separated using only siblings from `Stock L n`, then `d + 1 ≤ max m n + c.length`.
Shallow materials under a shallow pool (`max m n < d`) still reconcile with `FirstSplit L d`
via a long continuation `c`, preventing the two notions of "first" from being equated. -/
theorem firstSplit_le_fixed_pool {L : Tree P → Prop} (hL : Hereditary L) {d m n : Nat}
    (h : FirstSplit L d) {x y : Tree P} {c : List (Frame P)}
    (hx : Stock L m x) (hy : Stock L m y) (hc : Uses (Stock L n) c)
    (hsep : ¬ (L (plug c x) ↔ L (plug c y))) :
    d + 1 ≤ max m n + c.length := by
  have hm : m ≤ max m n := by omega
  have hn : n ≤ max m n := by omega
  exact firstSplit_le_budget hL h
    (stock_mono hm hx) (stock_mono hm hy) (staged_of_uses hn hc) hsep

end

end Intrinsic.Formation
