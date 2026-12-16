import Stock
import Novelty

/-!
# Depth: Irreducible Dependency Spines at Earliest Formation Layers

Given a formation feasibility predicate `L : Tree P → Prop`, this module analyzes
any predicate `G : Tree P → Prop` that implies feasibility (`∀ w, G w → L w`) and
first becomes realizable at formation layer `n` (`∃ t, Stock L n t ∧ G t`, while
failing on all strictly earlier layers `EarlierStock L n`).

Here `G` is purely an internal structural predicate—not a presupposed reader,
query, clock, or distinction; downstream modules instantiate `G` with genuine
separation conditions between formation histories.

- `EarlierStock L n t` holds when `t` already belongs to some strictly earlier
  layer `m < n` (empty at `n = 0`, equivalent to `Stock L n` at `n + 1` by
  `earlierStock_succ`).
- `Spine L n G t` witnesses an actual `n`-step dependency chain from a zero-input
  tree (`Stock L 0`) to `t` satisfying `G`, such that at every step `k + 1` the
  context frame `e` is ready in `Stock L k` while no whole tree in `Stock L k`
  satisfies the cumulative downstream requirement at that cut.
- `Spine.holds` and `Spine.stock` verify that any spine yields a `Stock L n` tree
  satisfying `G` (the latter under `Hereditary L` and `∀ w, G w → L w`).
- `exists_spine` proves, under `Hereditary L` and `FinitePorts P`, that any
  earliest layer `n` realizing `G` admits some witness `t` carrying a `Spine L n G t`
  (possibly adjusting sibling subtrees rather than claiming the original witness
  itself forms a spine).
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

section

variable {S : Type u} {P : S → Type u}

/-- Trees already available at some formation layer strictly below `n`. -/
def EarlierStock (L : Tree P → Prop) (n : Nat) (t : Tree P) : Prop :=
  ∃ m, m < n ∧ Stock L m t

/-- Because `Stock` is cumulative, `EarlierStock L (n + 1)` coincides with `Stock L n`. -/
theorem earlierStock_succ (L : Tree P → Prop) (n : Nat) (t : Tree P) :
    EarlierStock L (n + 1) t ↔ Stock L n t := by
  constructor
  · rintro ⟨m, hlt, hm⟩
    exact stock_mono (Nat.le_of_succ_le_succ hlt) hm
  · intro h
    exact ⟨n, Nat.lt_succ_self n, h⟩

private theorem earlierStock_stock {L : Tree P → Prop} {n : Nat} {t : Tree P}
    (h : EarlierStock L n t) : Stock L n t := by
  rcases h with ⟨m, hlt, hm⟩
  exact stock_mono (Nat.le_trans (Nat.le.step (Nat.le_refl m)) hlt) hm

/-- An `n`-layer dependency spine realizing `G` from a zero-input tree (`Stock L 0`).
At each step `k → k + 1`, no tree in `Stock L k` satisfies the target requirement `G`,
every non-focal sibling of frame `e` lies in `Stock L k`, and the focal input `z`
carries a `k`-layer spine for the pulled-back requirement `fun w => G (e.put w)`. -/
inductive Spine (L : Tree P → Prop) : Nat → (Tree P → Prop) → Tree P → Prop where
  | zero {G : Tree P → Prop} {t : Tree P} :
      Stock L 0 t → G t → Spine L 0 G t
  | next {G : Tree P → Prop} {n : Nat} {e : Frame P} {z : Tree P} :
      (∀ w, Stock L n w → ¬ G w) →
      Ready (Stock L n) e →
      Spine L n (fun w => G (e.put w)) z →
      Spine L (n + 1) G (e.put z)

/-- Every spine realizes its target predicate `G` at its root tree `t`. -/
theorem Spine.holds {L G : Tree P → Prop} {n : Nat} {t : Tree P}
    (h : Spine L n G t) : G t := by
  induction h with
  | zero _ hG => exact hG
  | next _ _ _ ih => exact ih

private theorem live_put_of_imp {L G : Tree P → Prop} (hL : Hereditary L)
    (e : Frame P) (hl : ∀ w, G w → L w) :
    ∀ w, G (e.put w) → L w :=
  fun w hw => live_put hL e (hl (e.put w) hw)

private theorem stock_put {L : Tree P → Prop} {n : Nat} {e : Frame P} {z : Tree P}
    (hready : Ready (Stock L n) e) (hz : Stock L n z) (hlive : L (e.put z)) :
    Stock L (n + 1) (e.put z) := by
  refine (stock_succ L n e.op (replace e.rest e.port z)).mpr ⟨hlive, fun i => ?_⟩
  by_cases hi : i = e.port
  · rw [hi, replace_self]
    exact hz
  · rw [replace_other e.rest z hi]
    exact hready i hi

/-- Under `Hereditary L` and `∀ w, G w → L w`, any `n`-layer spine builds a tree
in `Stock L n`. -/
theorem Spine.stock {L G : Tree P → Prop} {n : Nat} {t : Tree P}
    (h : Spine L n G t) (hL : Hereditary L) (hl : ∀ w, G w → L w) : Stock L n t := by
  revert hl
  induction h with
  | zero h0 _ =>
    intro _
    exact h0
  | next _ hready hsub ih =>
    intro hl
    have hformed := Spine.holds hsub
    exact stock_put hready (ih (live_put_of_imp hL _ hl)) (hl _ hformed)

private theorem exists_focal_frame {L G : Tree P → Prop} {n : Nat} {a : S}
    (hl : ∀ w, G w → L w)
    (hno : ∀ w, Stock L n w → ¬ G w)
    (hfin : ∃ l : List (P a), ∀ i, i ∈ l)
    {f : P a → Tree P}
    (hstock : ∀ i, Stock L n (f i))
    (hGf : G (.node a f)) :
    ∃ e : Frame P,
      Ready (Stock L n) e ∧
      (∃ z, Stock L n z ∧ G (e.put z)) ∧
      (∀ w, EarlierStock L n w → ¬ G (e.put w)) := by
  have hnoEar : ∀ g : P a → Tree P, (∀ i, EarlierStock L n (g i)) → ¬ G (.node a g) := by
    intro g hall hGg
    have hsn : Stock L n (.node a g) := by
      cases n with
      | zero =>
        refine (stock_zero L a g).mpr ⟨hl (.node a g) hGg, fun i => ?_⟩
        rcases hall i with ⟨m, hlt, _⟩
        exact Nat.not_succ_le_zero m hlt
      | succ m =>
        exact (stock_succ L m a g).mpr
          ⟨hl (.node a g) hGg, fun i => (earlierStock_succ L m (g i)).mp (hall i)⟩
    exact hno (.node a g) hsn hGg
  rcases critical_coordinate
      (A := EarlierStock L n) (B := Stock L n) (Q := fun g => G (.node a g))
      (fun _ hw => earlierStock_stock hw) hfin ⟨f, hstock, hGf⟩ hnoEar with
    ⟨k, g, hgStock, hGg, hm, hkNotEar⟩
  refine ⟨⟨a, k, g⟩, fun j _ => hgStock j, ⟨g k, hgStock k, ?_⟩, ?_⟩
  · change G (.node a (replace g k (g k)))
    rw [replace_noop]
    exact hGg
  · intro w hwEar
    exact hm.single hkNotEar hwEar

/-- Under `Hereditary L` and `FinitePorts P`, if `G` implies `L`, is realizable at
formation layer `n`, and fails on every strictly earlier layer `EarlierStock L n`,
then some `Stock L n` tree realizing `G` admits an `n`-layer dependency spine
`Spine L n G t`. -/
theorem exists_spine {L : Tree P → Prop} (hL : Hereditary L) (hf : FinitePorts P)
    {n : Nat} {G : Tree P → Prop}
    (hl : ∀ w, G w → L w)
    (hex : ∃ t, Stock L n t ∧ G t)
    (hear : ∀ w, EarlierStock L n w → ¬ G w) :
    ∃ t, Spine L n G t := by
  induction n generalizing G with
  | zero =>
    rcases hex with ⟨t, ht0, hGt⟩
    exact ⟨t, Spine.zero ht0 hGt⟩
  | succ n ih =>
    have hnotn : ∀ w, Stock L n w → ¬ G w :=
      fun w hw => hear w ((earlierStock_succ L n w).mpr hw)
    rcases hex with ⟨t, ht, hGt⟩
    cases t with
    | node a f =>
      have hkids : ∀ i, Stock L n (f i) := ((stock_succ L n a f).mp ht).2
      rcases exists_focal_frame hl hnotn (hf a) hkids hGt with
        ⟨e, hready, hex', hear'⟩
      have hsub : ∃ z, Spine L n (fun w => G (e.put w)) z :=
        ih (live_put_of_imp hL e hl) hex' hear'
      rcases hsub with ⟨z, hz⟩
      exact ⟨e.put z, Spine.next hnotn hready hz⟩

end

end Intrinsic.Formation
