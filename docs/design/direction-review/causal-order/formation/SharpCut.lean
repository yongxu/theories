import Impact
import Propagation
import TreeDiagram
import FiniteImpact

/-!
# SharpCut: Exact Shortest Staged Cuts and Open Diagrams at the First Split

When a hereditary law `L` first splits at formation depth `d = n + 1` (`FirstSplit L (n + 1)`),
earliest-split minimality sharpens `FirstImpact.cutFlips` along every cut layer `k ≤ n + 1`
of a `FirstImpact L n e t f` lineage:

1. Every `StepChain L f k d c` satisfies `k + c.length = d` and `Staged L k c`
   (`StepChain.length_and_staged`, via `staged_snoc`).
2. Below or at the first split depth `d`, no `Staged L k` continuation with `k + c.length ≤ d`
   can separate two histories in `Stock L k` (`staged_agree_le_firstSplit`, directly from
   `firstSplit_le_budget`).
3. Consequently, for each `k ≤ n + 1`, any cut path `c` to `t = f (n + 1)` meeting the
   `cutFlips` conditions satisfies `SharpCut` (`FirstImpact.sharpCut_of_cut`, projected in
   `FirstImpact.sharp_cut`): `c ++ [e]` is `Staged L k` with `k + (c ++ [e]).length = (n + 1) + 1`,
   - `L (plug c x)` holds for every `x ∈ Stock L k` (non-vacuous at `k = 0`),
   - for every earlier-layer history `w ∈ EarlierStock L k` (vacuous at `k = 0`),
     `c ++ [e]` flips feasibility between `f k` and `w`, and
   - every strictly shorter `Staged L k` single-hole continuation agrees on `f k` and `w`.
4. For `L = Possible R` under `FinitePorts P`, `context_diagram_last` and
   `Diagram.covered_of_rooted` realize `c ++ [e]` as one `w`-independent finite, rooted,
   well-founded, sharing-free open diagram `D` satisfying `CutTest` (`FirstImpact.cut_diagram`):
   the pre-root nodes `fun m => m ≠ D.root` characterize `Ready (Possible R) e ∧ Possible R (plug c ·)`
   and stay feasible for all `x ∈ Stock (Possible R) k`, while full `MayUse R (Builds R ·) D`
   tests `Possible R (plug (c ++ [e]) ·)`, distinguishes `f k` from every
   `w ∈ EarlierStock (Possible R) k`, and—by `firstLoss_univ_of_root`—makes the entire rooted
   diagram `fun _ => True` a `FirstLoss` (oriented by `Possible R (e.put t)`) for each individual `w`.
   Combining `firstImpact_of_firstSplit` with `exists_originPath_with_cuts_of_spine` yields one
   fixed lineage `(e, t, f)` and one fixed main cut chain `C` of length `n + 1` whose genuine
   suffixes `C.drop k` carry both `SharpCut` and `CutTest` at every layer `k ≤ n + 1`
   (`sharp_cut_diagrams_of_firstSplit`).

Minimality in `SharpCut.shortestStaged` applies strictly to `Staged` single-hole continuations
starting from layer `k`, and minimality in `FirstLoss` is inclusion-minimality among
prerequisite-closed node subsets of `D`, not minimum node count across all diagrams,
unrestricted contexts, or physical time.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

section

variable {S : Type u} {P : S → Type u}

/-! ## 1. StepChain Length and Staged Preservation -/

/-- Appending a frame ready at layer `b + c.length` preserves `Staged L b`. -/
theorem staged_snoc {L : Tree P → Prop} {b : Nat} {c : List (Frame P)} {e : Frame P}
    (hc : Staged L b c) (he : Ready (Stock L (b + c.length)) e) :
    Staged L b (c ++ [e]) := by
  induction c generalizing b with
  | nil =>
    have h0 : b + ([] : List (Frame P)).length = b := by
      simp only [List.length_nil]
      omega
    rw [h0] at he
    exact ⟨he, trivial⟩
  | cons a rest ih =>
    rcases (hc : Ready (Stock L b) a ∧ Staged L (b + 1) rest) with ⟨ha, hrest⟩
    have hlen : b + (a :: rest).length = (b + 1) + rest.length := by
      simp only [List.length_cons]
      omega
    rw [hlen] at he
    exact ⟨ha, ih hrest he⟩

/-- Every `StepChain` from layer `k` to layer `d` satisfies `k + c.length = d`
and is staged from layer `k` (`Staged L k c`). -/
theorem StepChain.length_and_staged {L : Tree P → Prop} {f : Nat → Tree P} {k d : Nat}
    {c : List (Frame P)} (h : StepChain L f k d c) :
    k + c.length = d ∧ Staged L k c := by
  induction h with
  | nil =>
    refine ⟨?_, trivial⟩
    simp only [List.length_nil]
    omega
  | snoc _ he _ ih =>
    rcases ih with ⟨hlen, hstaged⟩
    refine ⟨?_, staged_snoc hstaged ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · rw [hlen]
      exact he

/-! ## 2. Staged Agreement Up to the First Split Depth -/

/-- Below or at the first split depth `d`, no `Staged L k` continuation with
`k + c.length ≤ d` can separate two histories in `Stock L k`. -/
theorem staged_agree_le_firstSplit {L : Tree P → Prop} (hL : Hereditary L) {d : Nat}
    (hfirst : FirstSplit L d) {k : Nat} {x y : Tree P} {c : List (Frame P)}
    (hx : Stock L k x) (hy : Stock L k y) (hc : Staged L k c)
    (hbd : k + c.length ≤ d) :
    L (plug c x) ↔ L (plug c y) :=
  Classical.byContradiction fun hsep => by
    have hle := firstSplit_le_budget hL hfirst hx hy hc hsep
    omega

/-! ## 3. Exact Sharp Cut Along a First-Impact Lineage -/

private theorem stock_of_earlierStock {L : Tree P → Prop} {k : Nat} {w : Tree P}
    (hw : EarlierStock L k w) : Stock L k w := by
  rcases hw with ⟨m, hlt, hm⟩
  exact stock_mono (by omega) hm

/-- Sharp-cut properties for a cut path `c` at layer `k` along a first-split
`FirstImpact L n e t f` lineage (first split depth `d = n + 1`):
- `c` is a `StepChain` from `f k` to `t`, staged from `k` with `k + c.length = n + 1`;
- `c ++ [e]` is staged from `k` with `k + (c ++ [e]).length = (n + 1) + 1`;
- `plug c x` stays feasible under `L` for every `x ∈ Stock L k` (non-vacuous at `k = 0`);
- uniformly over all `w ∈ EarlierStock L k` (vacuous at `k = 0`), `c ++ [e]` separates
  `f k` from `w`, and every strictly shorter `Staged L k` single-hole continuation agrees
  on `f k` and `w`.

Minimality in `shortestStaged` is restricted strictly to `Staged L k` single-hole
continuations, not diagram size, unrestricted contexts, or physical time. -/
structure SharpCut (L : Tree P → Prop) (n : Nat) (e : Frame P) (t : Tree P)
    (f : Nat → Tree P) (k : Nat) (c : List (Frame P)) : Prop where
  chain : StepChain L f k (n + 1) c
  plugTop : plug c (f k) = t
  stagedCut : Staged L k c
  cutLength : k + c.length = n + 1
  stagedFull : Staged L k (c ++ [e])
  fullLength : k + (c ++ [e]).length = (n + 1) + 1
  cutLive : ∀ x, Stock L k x → L (plug c x)
  flips : ∀ w, EarlierStock L k w →
    ¬ (L (plug (c ++ [e]) (f k)) ↔ L (plug (c ++ [e]) w))
  shortestStaged : ∀ w, EarlierStock L k w →
    ∀ b : List (Frame P), Staged L k b → b.length < (c ++ [e]).length →
      (L (plug b (f k)) ↔ L (plug b w))

/-- Upgrade any specific cut path `c` satisfying the `cutFlips` conditions at layer `k ≤ n + 1`
along `h : FirstImpact L n e t f` to a full `SharpCut` witness under `Hereditary L` and
`FirstSplit L (n + 1)`. -/
theorem FirstImpact.sharpCut_of_cut {L : Tree P → Prop} {n : Nat}
    {e : Frame P} {t : Tree P} {f : Nat → Tree P}
    (h : FirstImpact L n e t f) (hL : Hereditary L)
    (hfirst : FirstSplit L (n + 1)) {k : Nat} (hk : k ≤ n + 1)
    {c : List (Frame P)}
    (hchain : StepChain L f k (n + 1) c)
    (hplug : plug c (f k) = t)
    (hflip0 : ∀ w, EarlierStock L k w → L (plug c w) →
      ¬ (L (e.put (plug c w)) ↔ L (e.put t))) :
    SharpCut L n e t f k c := by
  rcases hchain.length_and_staged with ⟨hlen, hstaged⟩
  have heReady : Ready (Stock L (k + c.length)) e := by
    rw [hlen]
    exact h.ready
  have hstagedFull : Staged L k (c ++ [e]) := staged_snoc hstaged heReady
  have hfullLen : k + (c ++ [e]).length = (n + 1) + 1 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hfk : Stock L k (f k) := h.path.stockAt k hk
  have hcutLive : ∀ x, Stock L k x → L (plug c x) := by
    intro x hx
    have hagree : L (plug c (f k)) ↔ L (plug c x) :=
      staged_agree_le_firstSplit hL hfirst hfk hx hstaged (by omega)
    have hlive_fk : L (plug c (f k)) := by
      rw [hplug]
      exact h.live
    exact hagree.mp hlive_fk
  have hflips : ∀ w, EarlierStock L k w →
      ¬ (L (plug (c ++ [e]) (f k)) ↔ L (plug (c ++ [e]) w)) := by
    intro w hw hiff
    rw [plug_append c [e] (f k), plug_append c [e] w, hplug] at hiff
    exact hflip0 w hw (hcutLive w (stock_of_earlierStock hw)) hiff.symm
  have hshortest : ∀ w, EarlierStock L k w →
      ∀ b : List (Frame P), Staged L k b → b.length < (c ++ [e]).length →
        (L (plug b (f k)) ↔ L (plug b w)) := by
    intro w hw b hb hlt
    exact staged_agree_le_firstSplit hL hfirst hfk (stock_of_earlierStock hw) hb (by omega)
  exact
    { chain := hchain
      plugTop := hplug
      stagedCut := hstaged
      cutLength := hlen
      stagedFull := hstagedFull
      fullLength := hfullLen
      cutLive := hcutLive
      flips := hflips
      shortestStaged := hshortest }

/-- Under `Hereditary L` and `FirstSplit L (n + 1)`, every cut layer `k ≤ n + 1` along
`h : FirstImpact L n e t f` admits a cut path `c` satisfying `SharpCut` (with `cutLive`
over all `Stock L k`, and `flips` / `shortestStaged` over `EarlierStock L k`, vacuous at
`k = 0`). -/
theorem FirstImpact.sharp_cut {L : Tree P → Prop} {n : Nat}
    {e : Frame P} {t : Tree P} {f : Nat → Tree P}
    (h : FirstImpact L n e t f) (hL : Hereditary L)
    (hfirst : FirstSplit L (n + 1)) {k : Nat} (hk : k ≤ n + 1) :
    ∃ c : List (Frame P), SharpCut L n e t f k c := by
  rcases h.cutFlips hk with ⟨c, hchain, hplug, hflip0⟩
  exact ⟨c, h.sharpCut_of_cut hL hfirst hk hchain hplug hflip0⟩

end

/-! ## 4. Finite Open Dependency Diagrams at Every Cut Layer -/

section

variable {S : Type u} {P : S → Type u} {V : Type u}

/-- Bundled open-diagram realization for a cut `c` and final step `e` at layer `k`:
one `w`-independent finite, rooted, well-founded, sharing-free open diagram `D` whose
non-root nodes separate the prefix `c` (succeeding for all `x ∈ Stock (Possible R) k`)
from the final step `e` (testing `Possible R (plug (c ++ [e]) x)` via `MayUse`), such
that for every individual `w ∈ EarlierStock (Possible R) k`, `D` separates `f k` from `w`
and the entire rooted diagram `fun _ => True` is a `FirstLoss` oriented by
`Possible R (e.put t)`.

Minimality in `FirstLoss` is inclusion-minimality among prerequisite-closed node subsets
of `D`, not minimum node count across all diagrams. -/
structure CutTest (R : Law P V) (e : Frame P) (t : Tree P) (f : Nat → Tree P)
    (k : Nat) (c : List (Frame P)) {N : Type u} (D : Diagram (OpenPorts P) N) : Prop where
  rooted : D.Rooted
  wf : WellFounded D.Earlier
  noSharing : D.NoSharing
  covered : Covered (fun _ : N => True)
  mayOnPre : ∀ x : Tree P,
    (Ready (Possible R) e ∧ Possible R (plug c x)) ↔
      MayOn R (Builds R x) D (fun m => m ≠ D.root)
  mayUse : ∀ x : Tree P,
    Possible R (plug (c ++ [e]) x) ↔ MayUse R (Builds R x) D
  preRoot : ∀ x : Tree P, Stock (Possible R) k x →
    MayOn R (Builds R x) D (fun m => m ≠ D.root)
  flips : ∀ w : Tree P, EarlierStock (Possible R) k w →
    ¬ (MayUse R (Builds R (f k)) D ↔ MayUse R (Builds R w) D)
  firstLossPos : ∀ w : Tree P, EarlierStock (Possible R) k w →
    Possible R (e.put t) →
    FirstLoss R (Builds R (f k)) (Builds R w) D (fun _ => True)
  firstLossNeg : ∀ w : Tree P, EarlierStock (Possible R) k w →
    ¬ Possible R (e.put t) →
    FirstLoss R (Builds R w) (Builds R (f k)) D (fun _ => True)

private theorem cutTest_firstLoss {R : Law P V}
    {e : Frame P} {t : Tree P} {f : Nat → Tree P} {k : Nat} {c : List (Frame P)}
    {N : Type u} {D : Diagram (OpenPorts P) N}
    (hroot : D.Rooted) (hcov : Covered (fun _ : N => True))
    (htest : ∀ x : Tree P, Possible R (plug (c ++ [e]) x) ↔ MayUse R (Builds R x) D)
    (hplug_fk : plug (c ++ [e]) (f k) = e.put t)
    (hprefk : MayOn R (Builds R (f k)) D (fun m => m ≠ D.root))
    {w : Tree P}
    (hprew : MayOn R (Builds R w) D (fun m => m ≠ D.root))
    (hsep : ¬ (MayUse R (Builds R (f k)) D ↔ MayUse R (Builds R w) D)) :
    (Possible R (e.put t) →
      FirstLoss R (Builds R (f k)) (Builds R w) D (fun _ => True)) ∧
    (¬ Possible R (e.put t) →
      FirstLoss R (Builds R w) (Builds R (f k)) D (fun _ => True)) := by
  constructor
  · intro ht
    have hpfk : Possible R (plug (c ++ [e]) (f k)) := by
      rw [hplug_fk]
      exact ht
    have hmfk : MayUse R (Builds R (f k)) D := (htest (f k)).mp hpfk
    have hnw : ¬ MayUse R (Builds R w) D := fun hmw =>
      hsep ⟨fun _ => hmw, fun _ => hmfk⟩
    exact firstLoss_univ_of_root hroot hcov hmfk hnw hprew
  · intro hnt
    have hnfk : ¬ MayUse R (Builds R (f k)) D := by
      intro hmfk
      have hpfk : Possible R (plug (c ++ [e]) (f k)) := (htest (f k)).mpr hmfk
      rw [hplug_fk] at hpfk
      exact hnt hpfk
    have hmw : MayUse R (Builds R w) D := Classical.byContradiction fun hnw =>
      hsep ⟨fun h1 => False.elim (hnfk h1), fun h2 => False.elim (hnw h2)⟩
    exact firstLoss_univ_of_root hroot hcov hmw hnfk hprefk

/-- Realizing a given `SharpCut` witness under `FinitePorts P` via `context_diagram_last`
and `Diagram.covered_of_rooted`: builds one `w`-independent finite, rooted, well-founded,
sharing-free open diagram `D` satisfying `CutTest`, where all `x ∈ Stock (Possible R) k`
succeed on `fun m => m ≠ D.root` and the whole diagram `fun _ => True` is a `FirstLoss`
(inclusion-minimal among prerequisite-closed subsets of `D`) for every individual
`w ∈ EarlierStock (Possible R) k`. -/
theorem FirstImpact.cut_diagram {R : Law P V} {n : Nat}
    {e : Frame P} {t : Tree P} {f : Nat → Tree P}
    (h : FirstImpact (Possible R) n e t f) (hp : FinitePorts P)
    {k : Nat} {c : List (Frame P)}
    (hcut : SharpCut (Possible R) n e t f k c) :
    ∃ (N : Type u) (D : Diagram (OpenPorts P) N),
      CutTest R e t f k c D := by
  rcases context_diagram_last c e with ⟨N, D, hroot, hwf, hns, hspec⟩
  have hcov : Covered (fun _ : N => True) :=
    D.covered_of_rooted (finitePorts_open hp) hroot hwf
  have hpre_iff : ∀ x : Tree P,
      (Ready (Possible R) e ∧ Possible R (plug c x)) ↔
        MayOn R (Builds R x) D (fun m => m ≠ D.root) :=
    fun x => (hspec V R x).1.symm
  have htest : ∀ x : Tree P,
      Possible R (plug (c ++ [e]) x) ↔ MayUse R (Builds R x) D :=
    fun x => (hspec V R x).2.symm
  have hready : Ready (Possible R) e :=
    h.ready.mono (fun _ hx => stock_live hx)
  have hpre : ∀ x : Tree P, Stock (Possible R) k x →
      MayOn R (Builds R x) D (fun m => m ≠ D.root) :=
    fun x hx => (hpre_iff x).mp ⟨hready, hcut.cutLive x hx⟩
  have hsep : ∀ w : Tree P, EarlierStock (Possible R) k w →
      ¬ (MayUse R (Builds R (f k)) D ↔ MayUse R (Builds R w) D) := by
    intro w hw hiff
    exact hcut.flips w hw ((htest (f k)).trans (hiff.trans (htest w).symm))
  have hplug_fk : plug (c ++ [e]) (f k) = e.put t := by
    rw [plug_append c [e] (f k), hcut.plugTop]
    rfl
  have hprefk : MayOn R (Builds R (f k)) D (fun m => m ≠ D.root) :=
    (hpre_iff (f k)).mp ⟨hready, by rw [hcut.plugTop]; exact h.live⟩
  have hfl : ∀ w : Tree P, EarlierStock (Possible R) k w →
      (Possible R (e.put t) →
        FirstLoss R (Builds R (f k)) (Builds R w) D (fun _ => True)) ∧
      (¬ Possible R (e.put t) →
        FirstLoss R (Builds R w) (Builds R (f k)) D (fun _ => True)) :=
    fun w hw => cutTest_firstLoss hroot hcov htest hplug_fk hprefk
      (hpre w (stock_of_earlierStock hw)) (hsep w hw)
  exact ⟨N, D,
    { rooted := hroot
      wf := hwf
      noSharing := hns
      covered := hcov
      mayOnPre := hpre_iff
      mayUse := htest
      preRoot := hpre
      flips := hsep
      firstLossPos := fun w hw => (hfl w hw).1
      firstLossNeg := fun w hw => (hfl w hw).2 }⟩

/-- Main corollary from `FirstSplit (Possible R) (n + 1)` under `FinitePorts P`:
produces one fixed lineage `(e, t, f)` back to layer `0` together with one fixed main cut
chain `C` of length `n + 1` such that at *every* cut layer `k ≤ n + 1`, the genuine suffix
`C.drop k` satisfies `SharpCut` and admits a `w`-independent finite, rooted, well-founded,
sharing-free open diagram `D` satisfying `CutTest` (with `EarlierStock` vacuous at `k = 0`).

Shortest-length minimality in `SharpCut.shortestStaged` applies strictly to `Staged`
single-hole continuations; minimality in `FirstLoss` is inclusion-minimality among
prerequisite-closed node subsets of `D`, not minimum node count across all diagrams. -/
theorem sharp_cut_diagrams_of_firstSplit {R : Law P V} (hp : FinitePorts P) {n : Nat}
    (hfirst : FirstSplit (Possible R) (n + 1)) :
    ∃ (e : Frame P) (t : Tree P) (f : Nat → Tree P) (C : List (Frame P)),
      FirstImpact (Possible R) n e t f ∧
      C.length = n + 1 ∧
      ∀ k, k ≤ n + 1 →
        SharpCut (Possible R) n e t f k (C.drop k) ∧
        ∃ (N : Type u) (D : Diagram (OpenPorts P) N),
          CutTest R e t f k (C.drop k) D := by
  rcases firstImpact_of_firstSplit (hereditary_possible R) hp hfirst with ⟨e, t, _, himp₀⟩
  rcases exists_originPath_with_cuts_of_spine himp₀.spine (hereditary_possible R)
      (fun _ hx => outcome_live hx) (fun _ _ heq hx => outcome_respects_equiv heq hx) with
    ⟨f, C, hpath, hlen, hcuts⟩
  have himp : FirstImpact (Possible R) n e t f :=
    { ready := himp₀.ready
      stock := himp₀.stock
      live := himp₀.live
      hasEarlier := himp₀.hasEarlier
      flipsAllEarlier := himp₀.flipsAllEarlier
      spine := himp₀.spine
      path := hpath }
  refine ⟨e, t, f, C, himp, hlen, fun k hk => ?_⟩
  rcases hcuts k hk with ⟨hchain, hnoOut⟩
  have hplug : plug (C.drop k) (f k) = t := hchain.plug_eq.trans hpath.top
  have hflip0 : ∀ w, EarlierStock (Possible R) k w → Possible R (plug (C.drop k) w) →
      ¬ (Possible R (e.put (plug (C.drop k) w)) ↔ Possible R (e.put t)) :=
    fun w hw hlive hiff => hnoOut w hw ⟨hlive, hiff⟩
  have hcut : SharpCut (Possible R) n e t f k (C.drop k) :=
    himp.sharpCut_of_cut (hereditary_possible R) hfirst hk hchain hplug hflip0
  exact ⟨hcut, himp.cut_diagram hp hcut⟩

end

end Intrinsic.Formation
