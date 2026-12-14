import TreeDiagram
import Impact
import FirstLoss

/-!
# FiniteImpact: Connecting First-Split Impact to Minimal Failure on Finite Diagrams

This module bridges single-hole contextual equivalence and first-split `FirstImpact`
witnesses (`Impact`) to finite shared-diagram substitutability (`FiniteTransfer`) and
minimal prerequisite-closed failure sets (`FirstLoss`) via `TreeDiagram`:

- Under `FinitePorts P`, mutual `FiniteTransfer` between `Builds R t` and `Builds R u`
  implies `Equiv (Possible R) t u` by testing directly on `context_diagram hp c`
  (`equiv_of_finiteTransfer`). Combined with `equiv_iff_mayUse_of_determinate_finitePorts`,
  under `Determinate R` and `FinitePorts P` (with no finiteness assumption on `V`),
  single-hole equivalence coincides with two-way `FiniteTransfer`
  (`equiv_iff_finiteTransfer_of_determinate_finitePorts`).
- `stockOutputs R n` collects values individually buildable from some history in
  `Stock (Possible R) n`, without combining multiple histories simultaneously.
- `firstLoss_univ_of_root` shows that on any rooted, finitely covered open diagram `D`,
  if `X` succeeds on `D`, `Y` fails on `D`, and `Y` succeeds on the root-deleted subset
  `fun m => m ≠ D.root`, then the entire diagram `fun _ => True` is itself a `FirstLoss`
  (without assuming well-foundedness). Under `WellFounded D.Earlier`,
  `firstLoss_univ_iff_root` upgrades this to an exact biconditional via
  `last_univ_iff_root`.
- For any `h : FirstImpact (Possible R) n e t f` under `FinitePorts P`,
  `FirstImpact.finite_loss` builds via `context_diagram_last [] e` and
  `Diagram.covered_of_rooted` a single finite, rooted, well-founded, sharing-free open
  diagram `D` realizing `e.put` (`MayUse R (Builds R u) D ↔ Possible R (e.put u)`):
  every earlier-layer history `w ∈ Stock (Possible R) n` flips `MayUse` on this same `D`
  relative to `t`, and the entire diagram `fun _ => True` is itself a `FirstLoss`
  oriented by whether `Possible R (e.put t)` holds (whether `t` enables `D` or switching
  to `t` makes this context infeasible), both against the aggregate `stockOutputs R n`
  and individually against every `w ∈ Stock (Possible R) n` (requiring no `FiniteOutputs`).
- Via `tree_diagram`, `Diagram.feasible_splice`, and `Diagram.covered_splice`,
  `exists_splice_of_tree` and `context_diagram_splice` lift every tree `u` to a rooted,
  well-founded, sharing-free upstream diagram `U` whose well-founded splice `U.splice D`
  has feasibility agreeing with `MayUse R (Builds R u) D` (and, under `FinitePorts P`,
  both `U` and `U.splice D` remain finitely covered while testing `Possible R (plug c u)`
  for arbitrary `c`).
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

private theorem mayOn_univ_iff {S : Type u} {P : S → Type u} {V N : Type u}
    (R : Law P V) (X : V → Prop) (D : Diagram (OpenPorts P) N) :
    MayOn R X D (fun _ => True) ↔ MayUse R X D :=
  ⟨fun ⟨v, hv, g, hg⟩ => ⟨v, hv, g, fun n => hg n True.intro⟩,
   fun ⟨v, hv, g, hg⟩ => ⟨v, hv, g, fun n _ => hg n⟩⟩

private theorem mayUse_congr {S : Type u} {P : S → Type u} {V N : Type u}
    {R : Law P V} {X Y : V → Prop} (D : Diagram (OpenPorts P) N)
    (h : ∀ v, X v ↔ Y v) : MayUse R X D ↔ MayUse R Y D :=
  ⟨fun ⟨v, hv, hf⟩ => ⟨v, (h v).mp hv, hf⟩,
   fun ⟨v, hv, hf⟩ => ⟨v, (h v).mpr hv, hf⟩⟩

section

variable {S : Type u} {P : S → Type u} {V : Type u}

/-! ## 1. Finite-Diagram Substitution and Single-Hole Equivalence -/

/-- Under `FinitePorts P`, mutual `FiniteTransfer` between `Builds R t` and `Builds R u`
implies single-hole contextual equivalence `Equiv (Possible R) t u`, by testing directly
on `context_diagram hp c` for each context `c`. -/
theorem equiv_of_finiteTransfer (R : Law P V) (hp : FinitePorts P) {t u : Tree P}
    (htu : FiniteTransfer R (Builds R t) (Builds R u))
    (hut : FiniteTransfer R (Builds R u) (Builds R t)) :
    Equiv (Possible R) t u := by
  intro c
  rcases context_diagram hp c with ⟨N, D, _, hwf, _, hcov, hmay⟩
  exact ⟨fun ht => (hmay V R u).mp (htu N D hwf hcov ((hmay V R t).mpr ht)),
         fun hu => (hmay V R t).mp (hut N D hwf hcov ((hmay V R u).mpr hu))⟩

/-- Under a determinate law `R` and `FinitePorts P` (without assuming `V` finite),
single-hole contextual equivalence `Equiv (Possible R) t u` coincides with two-way
finite-diagram substitutability `FiniteTransfer`. -/
theorem equiv_iff_finiteTransfer_of_determinate_finitePorts {R : Law P V}
    (hd : Determinate R) (hp : FinitePorts P) (t u : Tree P) :
    Equiv (Possible R) t u ↔
      FiniteTransfer R (Builds R t) (Builds R u) ∧
      FiniteTransfer R (Builds R u) (Builds R t) := by
  constructor
  · intro heq
    have hmay := (equiv_iff_mayUse_of_determinate_finitePorts hd hp t u).mp heq
    exact ⟨fun N D hwf _ => (hmay N D hwf).mp,
           fun N D hwf _ => (hmay N D hwf).mpr⟩
  · rintro ⟨htu, hut⟩
    exact equiv_of_finiteTransfer R hp htu hut

/-! ## 2. First-Split Impact as `FirstLoss` on a Single Finite Open Diagram -/

/-- Values individually buildable from some history in `Stock (Possible R) n`.
Different histories are collected as alternatives rather than combined into a single
multi-value source. -/
def stockOutputs (R : Law P V) (n : Nat) (v : V) : Prop :=
  ∃ w, Stock (Possible R) n w ∧ Builds R w v

theorem mayUse_stockOutputs_iff {N : Type u} (R : Law P V) (n : Nat)
    (D : Diagram (OpenPorts P) N) :
    MayUse R (stockOutputs R n) D ↔
      ∃ w, Stock (Possible R) n w ∧ MayUse R (Builds R w) D := by
  constructor
  · rintro ⟨v, ⟨w, hw, hbv⟩, hfeas⟩
    exact ⟨w, hw, v, hbv, hfeas⟩
  · rintro ⟨w, hw, v, hbv, hfeas⟩
    exact ⟨v, ⟨w, hw, hbv⟩, hfeas⟩

/-- On a rooted, finitely covered open diagram `D`, if `X` succeeds on `D`, `Y` fails on
`D`, and `Y` already succeeds on all non-root nodes `fun m => m ≠ D.root`, then the
entire node set `fun _ => True` is itself a `FirstLoss` from `X` to `Y` (without requiring
well-foundedness of `D.Earlier`). -/
theorem firstLoss_univ_of_root {N : Type u} {R : Law P V} {X Y : V → Prop}
    {D : Diagram (OpenPorts P) N} (hroot : D.Rooted) (hc : Covered (fun _ : N => True))
    (hx : MayUse R X D) (hy : ¬ MayUse R Y D)
    (hpre : MayOn R Y D (fun m => m ≠ D.root)) :
    FirstLoss R X Y D (fun _ => True) := by
  refine
    { closed := fun _ _ _ => True.intro
      finite := hc
      before := (mayOn_univ_iff R X D).mpr hx
      lost := fun h => hy ((mayOn_univ_iff R Y D).mp h)
      minimal := ?_ }
  rintro B hB _ ⟨n₀, _, hn₀⟩
  have hnoRoot : ¬ B D.root := by
    intro hBr
    have hAt : ∀ {m : N} {p : Addr (OpenPorts P)}, D.At m p → B m := by
      intro m p h
      induction h with
      | root => exact hBr
      | @down m _ _ i ih => exact hB m ih i
    rcases hroot n₀ with ⟨p, hp⟩
    exact hn₀ (hAt hp)
  refine mayOn_subset (fun m hm hEq => ?_) hpre
  rw [hEq] at hm
  exact hnoRoot hm

/-- On a rooted, well-founded, finitely covered open diagram `D`, the entire node set
`fun _ => True` is a `FirstLoss` from `X` to `Y` if and only if `X` succeeds on `D`,
`Y` fails on `D`, and `Y` succeeds on all non-root nodes `fun m => m ≠ D.root`.
Inclusion-minimality among prerequisite-closed node subsets does not assert that the
values at every side branch are irreplaceable. -/
theorem firstLoss_univ_iff_root {N : Type u} {R : Law P V} {X Y : V → Prop}
    {D : Diagram (OpenPorts P) N} (hroot : D.Rooted) (hw : WellFounded D.Earlier)
    (hc : Covered (fun _ : N => True)) :
    FirstLoss R X Y D (fun _ => True) ↔
      MayUse R X D ∧ ¬ MayUse R Y D ∧ MayOn R Y D (fun m => m ≠ D.root) := by
  constructor
  · intro h
    refine ⟨(mayOn_univ_iff R X D).mp h.before,
      fun hy => h.lost ((mayOn_univ_iff R Y D).mpr hy), ?_⟩
    exact mayOn_subset (fun _ hm => ⟨True.intro, hm⟩)
      (h.after_without_last ((last_univ_iff_root hroot hw D.root).mpr rfl))
  · rintro ⟨hx, hy, hpre⟩
    exact firstLoss_univ_of_root hroot hc hx hy hpre

/-- Given a `FirstImpact` witness at layer `n + 1` under `FinitePorts P`, there exists a
single finite, rooted, well-founded, sharing-free open diagram `D` realizing `e.put` such
that:
- every earlier-layer history `w ∈ Stock (Possible R) n` has opposite `MayUse` outcome
  to `t` on this same diagram `D`;
- the entire diagram `fun _ => True` is itself a `FirstLoss` oriented according to whether
  `Possible R (e.put t)` holds (whether `t` enables `D` or switching to `t` makes this
  context infeasible), both against the aggregate `stockOutputs R n` and individually
  against every `w ∈ Stock (Possible R) n`.

No finiteness assumption on `V` or outputs is required. -/
theorem FirstImpact.finite_loss {R : Law P V} {n : Nat}
    {e : Frame P} {t : Tree P} {f : Nat → Tree P}
    (h : FirstImpact (Possible R) n e t f) (hp : FinitePorts P) :
    ∃ (N : Type u) (D : Diagram (OpenPorts P) N),
      D.Rooted ∧ WellFounded D.Earlier ∧ D.NoSharing ∧
      Covered (fun _ : N => True) ∧
      (∀ u : Tree P, MayUse R (Builds R u) D ↔ Possible R (e.put u)) ∧
      (∀ w : Tree P, Stock (Possible R) n w →
        ¬ (MayUse R (Builds R w) D ↔ MayUse R (Builds R t) D)) ∧
      (Possible R (e.put t) →
        FirstLoss R (Builds R t) (stockOutputs R n) D (fun _ => True)) ∧
      (¬ Possible R (e.put t) →
        FirstLoss R (stockOutputs R n) (Builds R t) D (fun _ => True)) ∧
      (∀ w : Tree P, Stock (Possible R) n w →
        (Possible R (e.put t) →
          FirstLoss R (Builds R t) (Builds R w) D (fun _ => True)) ∧
        (¬ Possible R (e.put t) →
          FirstLoss R (Builds R w) (Builds R t) D (fun _ => True))) := by
  rcases context_diagram_last [] e with ⟨N, D, hroot, hwf, hns, hspec⟩
  have hcov : Covered (fun _ : N => True) :=
    D.covered_of_rooted (finitePorts_open hp) hroot hwf
  have hpreE : ∀ u : Tree P,
      MayOn R (Builds R u) D (fun m => m ≠ D.root) ↔
        Ready (Possible R) e ∧ Possible R u :=
    fun u => (hspec V R u).1
  have hmayE : ∀ u : Tree P, MayUse R (Builds R u) D ↔ Possible R (e.put u) :=
    fun u => (hspec V R u).2
  have hflipD : ∀ w : Tree P, Stock (Possible R) n w →
      ¬ (MayUse R (Builds R w) D ↔ MayUse R (Builds R t) D) :=
    fun w hw hiff =>
      h.flipsAllEarlier w hw ((hmayE w).symm.trans (hiff.trans (hmayE t)))
  have hready : Ready (Possible R) e :=
    h.ready.mono (fun _ hx => stock_live hx)
  have hpreT : MayOn R (Builds R t) D (fun m => m ≠ D.root) :=
    (hpreE t).mpr ⟨hready, h.live⟩
  have hpreW : ∀ w : Tree P, Stock (Possible R) n w →
      MayOn R (Builds R w) D (fun m => m ≠ D.root) :=
    fun w hw => (hpreE w).mpr ⟨hready, stock_live hw⟩
  have hpreStock : MayOn R (stockOutputs R n) D (fun m => m ≠ D.root) := by
    rcases h.hasEarlier with ⟨w₀, hw₀⟩
    rcases hpreW w₀ hw₀ with ⟨v, hv, g, hg⟩
    exact ⟨v, ⟨w₀, hw₀, hv⟩, g, hg⟩
  have hnotW : Possible R (e.put t) →
      ∀ w : Tree P, Stock (Possible R) n w → ¬ MayUse R (Builds R w) D :=
    fun ht w hw hmw => hflipD w hw ⟨fun _ => (hmayE t).mpr ht, fun _ => hmw⟩
  have hmayW : ¬ Possible R (e.put t) →
      ∀ w : Tree P, Stock (Possible R) n w → MayUse R (Builds R w) D :=
    fun hnt w hw =>
      Classical.byContradiction fun hnw =>
        hflipD w hw
          ⟨fun h1 => False.elim (hnw h1), fun h2 => False.elim (hnt ((hmayE t).mp h2))⟩
  refine ⟨N, D, hroot, hwf, hns, hcov, hmayE, hflipD, ?_, ?_, ?_⟩
  · intro ht
    refine firstLoss_univ_of_root hroot hcov ((hmayE t).mpr ht) ?_ hpreStock
    intro hstock
    rcases (mayUse_stockOutputs_iff R n D).mp hstock with ⟨w, hw, hmw⟩
    exact hnotW ht w hw hmw
  · intro hnt
    rcases h.hasEarlier with ⟨w₀, hw₀⟩
    exact firstLoss_univ_of_root hroot hcov
      ((mayUse_stockOutputs_iff R n D).mpr ⟨w₀, hw₀, hmayW hnt w₀ hw₀⟩)
      (fun hmt => hnt ((hmayE t).mp hmt)) hpreT
  · intro w hw
    exact ⟨fun ht => firstLoss_univ_of_root hroot hcov ((hmayE t).mpr ht)
             (hnotW ht w hw) (hpreW w hw),
           fun hnt => firstLoss_univ_of_root hroot hcov (hmayW hnt w hw)
             (fun hmt => hnt ((hmayE t).mp hmt)) hpreT⟩

end

/-! ## 3. Splicing Real Upstream Tree Diagrams into Open Context Diagrams -/

section

variable {S : Type u} {P : S → Type u}

/-- Realize any formation tree `u` as a rooted, well-founded, sharing-free upstream
diagram `U` whose splice `U.splice D` into a well-founded open diagram `D` remains
well-founded and has feasibility agreeing with `MayUse R (Builds R u) D` uniformly
over all laws `R`. -/
theorem exists_splice_of_tree {N : Type u} (D : Diagram (OpenPorts P) N)
    (hwf : WellFounded D.Earlier) (u : Tree P) :
    ∃ (M : Type u) (U : Diagram P M),
      U.Rooted ∧ WellFounded U.Earlier ∧ U.NoSharing ∧
      WellFounded (U.splice D).Earlier ∧
      ∀ (V : Type u) (R : Law P V),
        (U.splice D).Feasible R ↔ MayUse R (Builds R u) D := by
  rcases tree_diagram u with ⟨M, U, hUroot, hUwf, hUns, hUout⟩
  refine ⟨M, U, hUroot, hUwf, hUns, U.earlier_wf_splice D hUwf hwf, fun V R => ?_⟩
  exact (U.feasible_splice D R).trans (mayUse_congr D (hUout V R))

/-- Splicing two finitely covered diagrams yields a finitely covered node set
`Sum M (Diagram.Body D)` (without assuming `M` or `N` nonempty, nor asserting `Rooted`
or `NoSharing` for the splice). -/
theorem Diagram.covered_splice {M N : Type u} (U : Diagram P M) (D : Diagram (OpenPorts P) N)
    (hU : Covered (fun _ : M => True)) (hD : Covered (fun _ : N => True)) :
    Covered (fun _ : Sum M (Diagram.Body D) => True) := by
  rcases hU with ⟨lU, hlU⟩
  rcases hD with ⟨lD, hlD⟩
  refine ⟨lU.map Sum.inl ++ lD.map (U.attach D), fun x _ => ?_⟩
  cases x with
  | inl m =>
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨m, hlU m True.intro, rfl⟩))
  | inr b =>
    rcases b with ⟨a, ⟨n, h⟩⟩
    exact List.mem_append.mpr
      (Or.inr (List.mem_map.mpr ⟨n, hlD n True.intro, U.attach_some D h⟩))

/-- Under `FinitePorts P`, every single-hole context `c` is realized by a finite,
rooted, well-founded, sharing-free open diagram `D` such that every formation tree `u`
lifts to a finite, rooted, well-founded, sharing-free upstream diagram `U` whose
finitely covered, well-founded splice `U.splice D` is feasible under `R` if and only if
`Possible R (plug c u)`. -/
theorem context_diagram_splice (hp : FinitePorts P) (c : List (Frame P)) :
    ∃ (N : Type u) (D : Diagram (OpenPorts P) N),
      D.Rooted ∧ WellFounded D.Earlier ∧ D.NoSharing ∧
      Covered (fun _ : N => True) ∧
      ∀ u : Tree P,
        ∃ (M : Type u) (U : Diagram P M),
          U.Rooted ∧ WellFounded U.Earlier ∧ U.NoSharing ∧
          Covered (fun _ : M => True) ∧
          Covered (fun _ : Sum M (Diagram.Body D) => True) ∧
          WellFounded (U.splice D).Earlier ∧
          ∀ (V : Type u) (R : Law P V),
            (U.splice D).Feasible R ↔ Possible R (plug c u) := by
  rcases context_diagram hp c with ⟨N, D, hroot, hwf, hns, hcov, hmay⟩
  refine ⟨N, D, hroot, hwf, hns, hcov, fun u => ?_⟩
  rcases exists_splice_of_tree D hwf u with ⟨M, U, hUroot, hUwf, hUns, hSwf, hSfeas⟩
  have hUcov : Covered (fun _ : M => True) := U.covered_of_rooted hp hUroot hUwf
  exact ⟨M, U, hUroot, hUwf, hUns, hUcov, U.covered_splice D hUcov hcov, hSwf,
    fun V R => (hSfeas V R).trans (hmay V R u)⟩

end

end Intrinsic.Formation
