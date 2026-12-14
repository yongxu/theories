import Onset
import Origin

/-!
# Impact: Tracing the First Split to a Single Focal Material and Its Origin Path

At the first formation layer where a law stops recombining freely (`FirstSplit L n`),
this module pins down a single focal slot and traces its prerequisite lineage to layer `0`,
without presupposing readers, queries, rewards, clocks, or fixed beneficiaries:

- For `n = 0`, `splitAt_iff_frame` already gives a `Stock L 0`-ready frame swapping two
  zero-input seeds in one slot.
- For `n + 1`, `critical_frame_of_split` (needing only `FinitePorts P`, via
  `critical_coordinate`) extracts a `Stock L (n + 1)`-ready frame `e` at the same
  constructor `a` and a newly formed focal material `t ∈ Stock L (n + 1)` outside
  `Stock L n` such that `Stock L n` is nonempty and *every* earlier material
  `w ∈ Stock L n` flips `L (e.put ·)` relative to `t`.
- Under `Hereditary L`, instantiating `exists_spine` and `exists_originPath_of_spine`
  with `Outcome L e b x := L x ∧ (L (e.put x) ↔ b)` yields a `FirstImpact` witness
  whose focal material `t = f (n + 1)` is traced all the way back to `Stock L 0`.
  Replacing any level `f k` (`k ≤ n + 1`) at its `StepChain` cut `c` by an earlier
  material `w ∈ EarlierStock L k` either fails to form `plug c w` or flips `L (e.put ·)`
  relative to `t` (`FirstImpact.cutFlips`). Under `Hereditary L` and
  `FirstSplit L (n + 1)`, `FirstImpact.sharp_cut` in `SharpCut.lean` derives
  `L (plug c w)` as well, yielding the stronger unconditional flip.
- Finally, `incompatible_iff_firstImpact` connects tree-free `Incompatible R` directly to
  this dichotomy (`n = 0` seed swap or `n = m + 1` `FirstImpact`).
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

private theorem nat_zero_le : ∀ n : Nat, 0 ≤ n
  | 0 => Nat.le.refl
  | n + 1 => Nat.le.step (nat_zero_le n)

section

variable {S : Type u} {P : S → Type u}

/-! ## 1. Critical Frame Flipping All Earlier-Layer Materials -/

/-- Given a constructor `a` that splits on two `Stock L (n + 1)` input tuples `f, g`
while no split occurs at layer `n`, there exist a `Stock L (n + 1)`-ready frame `e`
at `a` and a newly formed material `t ∈ Stock L (n + 1) \ Stock L n` such that
`Stock L n` is nonempty and every `w ∈ Stock L n` flips `L (e.put ·)` relative to `t`.
Requires only `FinitePorts P` (no `Hereditary L`). -/
theorem critical_frame_of_split
    {L : Tree P → Prop} (hf : FinitePorts P) {n : Nat}
    (hno : ¬ SplitAt L n)
    {a : S} {f g : P a → Tree P}
    (hfStock : ∀ i, Stock L (n + 1) (f i))
    (hgStock : ∀ i, Stock L (n + 1) (g i))
    (hfLive : L (.node a f))
    (hgDead : ¬ L (.node a g)) :
    ∃ (e : Frame P) (t : Tree P),
      e.op = a ∧
      Ready (Stock L (n + 1)) e ∧
      Stock L (n + 1) t ∧
      ¬ Stock L n t ∧
      (∃ w, Stock L n w) ∧
      ∀ w, Stock L n w → ¬ (L (e.put w) ↔ L (e.put t)) := by
  let b : Prop := ¬ ∃ m : P a → Tree P, (∀ i, Stock L n (m i)) ∧ L (.node a m)
  let Q : (P a → Tree P) → Prop := fun m => L (.node a m) ↔ b
  have hex : ∃ m : P a → Tree P, (∀ i, Stock L (n + 1) (m i)) ∧ Q m := by
    by_cases hb : b
    · exact ⟨f, hfStock, ⟨fun _ => hb, fun _ => hfLive⟩⟩
    · exact ⟨g, hgStock, ⟨fun h => False.elim (hgDead h), fun h => False.elim (hb h)⟩⟩
  have hnoOld : ∀ m : P a → Tree P, (∀ i, Stock L n (m i)) → ¬ Q m := by
    intro m hmStock hQm
    by_cases hb : b
    · exact hb ⟨m, hmStock, hQm.mpr hb⟩
    · have hexOld : ∃ m₀ : P a → Tree P, (∀ i, Stock L n (m₀ i)) ∧ L (.node a m₀) :=
        Classical.byContradiction hb
      rcases hexOld with ⟨m₀, hm₀Stock, hm₀Live⟩
      exact hno ⟨a, m₀, m, hm₀Stock, hmStock, hm₀Live, fun h => hb (hQm.mp h)⟩
  have hAB : ∀ w, Stock L n w → Stock L (n + 1) w := fun _ hw => stock_step hw
  rcases critical_coordinate hAB (hf a) hex hnoOld with
    ⟨k, m, hmStock, hQm, hmMin, hkNew⟩
  let e : Frame P := ⟨a, k, m⟩
  have hEt : L (e.put (m k)) ↔ b := by
    change L (.node a (replace m k (m k))) ↔ b
    rw [replace_noop]
    exact hQm
  rcases stock_seed (hmStock k) with ⟨z, hz⟩
  refine ⟨e, m k, rfl, fun j _ => hmStock j, hmStock k, hkNew,
    ⟨z, stock_mono (nat_zero_le n) hz⟩, ?_⟩
  intro w hw hiff
  exact hmMin.single hkNew hw (hiff.trans hEt)

/-- `FirstSplit L (n + 1)` corollary of `critical_frame_of_split` (no `Hereditary L`). -/
theorem critical_frame_of_firstSplit
    {L : Tree P → Prop} (hf : FinitePorts P) {n : Nat}
    (h : FirstSplit L (n + 1)) :
    ∃ (e : Frame P) (t : Tree P),
      Ready (Stock L (n + 1)) e ∧
      Stock L (n + 1) t ∧
      ¬ Stock L n t ∧
      (∃ w, Stock L n w) ∧
      ∀ w, Stock L n w → ¬ (L (e.put w) ↔ L (e.put t)) := by
  rcases h.1 with ⟨a, f, g, hfStock, hgStock, hfLive, hgDead⟩
  rcases critical_frame_of_split hf (h.2 n (Nat.lt_succ_self n))
      hfStock hgStock hfLive hgDead with
    ⟨e, t, _, he, ht, htNew, hold, hflip⟩
  exact ⟨e, t, he, ht, htNew, hold, hflip⟩

/-! ## 2. Outcome Realization, Origin Path, and Cut Flips -/

/-- Feasibility of `x` together with matching outcome `b` upon plugging `x` into `e`. -/
def Outcome (L : Tree P → Prop) (e : Frame P) (b : Prop) (x : Tree P) : Prop :=
  L x ∧ (L (e.put x) ↔ b)

theorem outcome_live {L : Tree P → Prop} {e : Frame P} {b : Prop} {x : Tree P}
    (h : Outcome L e b x) : L x :=
  h.1

theorem outcome_respects_equiv {L : Tree P → Prop} {e : Frame P} {b : Prop}
    {x y : Tree P} (heq : Equiv L x y) (hx : Outcome L e b x) :
    Outcome L e b y :=
  ⟨(equiv_now heq).mp hx.1, (equiv_now (equiv_put heq e)).symm.trans hx.2⟩

/-- Full witness for a first-split focal impact at layer `n + 1`:
`e` is ready in `Stock L (n + 1)`, `t = f (n + 1)` is feasible in `Stock L (n + 1)`,
`Stock L n` is nonempty with every `w ∈ Stock L n` flipping `L (e.put ·)` relative to `t`,
and `spine` / `path` trace `Outcome L e (L (e.put t))` back to `Stock L 0`. -/
structure FirstImpact (L : Tree P → Prop) (n : Nat)
    (e : Frame P) (t : Tree P) (f : Nat → Tree P) : Prop where
  ready : Ready (Stock L (n + 1)) e
  stock : Stock L (n + 1) t
  live : L t
  hasEarlier : ∃ w, Stock L n w
  flipsAllEarlier : ∀ w, Stock L n w → ¬ (L (e.put w) ↔ L (e.put t))
  spine : Spine L (n + 1) (Outcome L e (L (e.put t))) t
  path : OriginPath L (Outcome L e (L (e.put t))) (n + 1) t f

/-- Along the `OriginPath` of a `FirstImpact`, replacing any level `f k` (`k ≤ n + 1`)
at its `StepChain` cut `c` by an earlier-layer material `w ∈ EarlierStock L k` either
prevents `plug c w` from forming or flips `L (e.put ·)` relative to `t`.
This local proof takes `L (plug c w)` as a hypothesis because it does not yet use global
firstness. Under `Hereditary L` and `FirstSplit L (n + 1)`, `FirstImpact.sharp_cut` in
`SharpCut.lean` proves `L (plug c w)` directly. -/
theorem FirstImpact.cutFlips {L : Tree P → Prop} {n : Nat}
    {e : Frame P} {t : Tree P} {f : Nat → Tree P}
    (h : FirstImpact L n e t f) {k : Nat} (hk : k ≤ n + 1) :
    ∃ c : List (Frame P),
      StepChain L f k (n + 1) c ∧
      plug c (f k) = t ∧
      ∀ w, EarlierStock L k w → L (plug c w) →
        ¬ (L (e.put (plug c w)) ↔ L (e.put t)) := by
  rcases h.path.cutAt k hk with ⟨c, hc, hcut⟩
  exact ⟨c, hc, hc.plug_eq.trans h.path.top, fun w hw hlive hiff =>
    hcut w hw ⟨hlive, hiff⟩⟩

/-- Under `Hereditary L` and `FinitePorts P`, any split at constructor `a` in layer `n + 1`
with no split at layer `n` lifts to a `FirstImpact` at `e.op = a` (possibly re-selecting
the focal material `t` within `Stock L (n + 1)` to support a `Spine` and `OriginPath`). -/
theorem firstImpact_of_split
    {L : Tree P → Prop} (hL : Hereditary L) (hf : FinitePorts P) {n : Nat}
    (hno : ¬ SplitAt L n)
    {a : S} {f₀ g₀ : P a → Tree P}
    (hfStock : ∀ i, Stock L (n + 1) (f₀ i))
    (hgStock : ∀ i, Stock L (n + 1) (g₀ i))
    (hfLive : L (.node a f₀))
    (hgDead : ¬ L (.node a g₀)) :
    ∃ (e : Frame P) (t : Tree P) (f : Nat → Tree P),
      e.op = a ∧ FirstImpact L n e t f := by
  rcases critical_frame_of_split hf hno hfStock hgStock hfLive hgDead with
    ⟨e, t₀, hop, he, ht₀, _, hold, hflip₀⟩
  have hl : ∀ x, Outcome L e (L (e.put t₀)) x → L x :=
    fun _ hx => outcome_live hx
  have hs : ∀ x y, Equiv L x y →
      Outcome L e (L (e.put t₀)) x → Outcome L e (L (e.put t₀)) y :=
    fun _ _ heq hx => outcome_respects_equiv heq hx
  have hex : ∃ x, Stock L (n + 1) x ∧ Outcome L e (L (e.put t₀)) x :=
    ⟨t₀, ht₀, ⟨stock_live ht₀, Iff.rfl⟩⟩
  have hear : ∀ w, EarlierStock L (n + 1) w → ¬ Outcome L e (L (e.put t₀)) w :=
    fun w hw hG => hflip₀ w ((earlierStock_succ L n w).mp hw) hG.2
  rcases exists_spine hL hf hl hex hear with ⟨t, hspine⟩
  rcases exists_originPath_of_spine hspine hL hl hs with ⟨f, hpath⟩
  have htLive : L t := hpath.holds.1
  have hbt : L (e.put t) ↔ L (e.put t₀) := hpath.holds.2
  have hEq : L (e.put t₀) = L (e.put t) := propext hbt.symm
  have hflip : ∀ w, Stock L n w → ¬ (L (e.put w) ↔ L (e.put t)) :=
    fun w hw hiff => hflip₀ w hw (hiff.trans hbt)
  rw [hEq] at hspine hpath
  exact ⟨e, t, f, hop,
    { ready := he
      stock := hspine.stock hL (fun _ hx => outcome_live hx)
      live := htLive
      hasEarlier := hold
      flipsAllEarlier := hflip
      spine := hspine
      path := hpath }⟩

/-- Under `Hereditary L` and `FinitePorts P`, every `FirstSplit L (n + 1)` yields a
`FirstImpact` whose focal material is traced back to `Stock L 0`. -/
theorem firstImpact_of_firstSplit
    {L : Tree P → Prop} (hL : Hereditary L) (hf : FinitePorts P) {n : Nat}
    (h : FirstSplit L (n + 1)) :
    ∃ (e : Frame P) (t : Tree P) (f : Nat → Tree P),
      FirstImpact L n e t f := by
  rcases h.1 with ⟨a, f₀, g₀, hfStock, hgStock, hfLive, hgDead⟩
  rcases firstImpact_of_split hL hf (h.2 n (Nat.lt_succ_self n))
      hfStock hgStock hfLive hgDead with ⟨e, t, f, _, himp⟩
  exact ⟨e, t, f, himp⟩

/-! ## 3. Law-Level Incompatibility and the First-Split Dichotomy -/

/-- Structural witness for `FirstSplit L n`:
- `seed` (`n = 0`): a `Stock L 0`-ready frame swaps two zero-input seeds in one slot;
- `impact` (`n + 1`): a `FirstImpact` traces a focal material back to `Stock L 0`. -/
inductive FirstSplitWitness (L : Tree P → Prop) : Nat → Prop where
  | seed {e : Frame P} {x y : Tree P} :
      Ready (Stock L 0) e →
      Stock L 0 x → Stock L 0 y →
      L (e.put x) → ¬ L (e.put y) →
      FirstSplitWitness L 0
  | impact {n : Nat} {e : Frame P} {t : Tree P} {f : Nat → Tree P} :
      FirstImpact L n e t f →
      FirstSplitWitness L (n + 1)

/-- Under `Hereditary L` and `FinitePorts P`, every `FirstSplit L n` admits a concrete
`FirstSplitWitness L n` (either a layer-`0` seed swap or a `FirstImpact` at `m + 1`). -/
theorem firstSplitWitness_of_firstSplit
    {L : Tree P → Prop} (hL : Hereditary L) (hf : FinitePorts P) {n : Nat}
    (h : FirstSplit L n) : FirstSplitWitness L n := by
  cases n with
  | zero =>
    rcases (splitAt_iff_frame hf 0).mp h.1 with ⟨e, x, y, he, hx, hy, h1, h2⟩
    exact FirstSplitWitness.seed he hx hy h1 h2
  | succ m =>
    rcases firstImpact_of_firstSplit hL hf h with ⟨_, _, _, himp⟩
    exact FirstSplitWitness.impact himp

/-- Under `FinitePorts P`, tree-free `Incompatible R` holds if and only if `Possible R`
has a (unique, by `firstSplit_unique`) first split layer `n` witnessed either by a
layer-`0` seed swap (`n = 0`) or by a `FirstImpact` back to `Stock (Possible R) 0`
(`n = m + 1`). -/
theorem incompatible_iff_firstImpact {V : Type u} (R : Law P V) (hf : FinitePorts P) :
    Incompatible R ↔
      ∃ n, FirstSplit (Possible R) n ∧ FirstSplitWitness (Possible R) n := by
  constructor
  · intro hinc
    rcases (incompatible_iff_firstSplit R hf).mp hinc with ⟨n, hn⟩
    exact ⟨n, hn, firstSplitWitness_of_firstSplit (hereditary_possible R) hf hn⟩
  · rintro ⟨n, hn, _⟩
    exact (incompatible_iff_firstSplit R hf).mpr ⟨n, hn⟩

end

end Intrinsic.Formation
