import Material

/-!
# Novelty: Irreplaceable New Materials in First Separation

`first_material_separation` shows that when expanding side-materials from `A` to `B`
creates a new distinction under a hereditary law `L`, some `B`-ready frame has a
non-focal sibling outside `A`, which could still be an irrelevant bystander.

Without presupposing readers, queries, rewards, clocks, or `Compositional`:
- For any index type `I`, carrier `X`, old predicate `A : X → Prop`, and family
  predicate `Q : (I → X) → Prop`, `minimize_uses` reduces any `f` satisfying `Q`
  (with finitely covered non-`A` coordinates) via `OlderOnly A` to a family `g`
  satisfying `Q` and `MinimalUses A Q g` (existence only; uniqueness is not claimed):
  simultaneously replacing any non-empty set of remaining non-`A` coordinates by
  elements of `A` (even while replacing other coordinates by elements of `A`) destroys
  `Q`. `critical_coordinate` specializes this when `A ⊆ B`, `I` is finitely covered,
  and `Q` fails on all `A`-valued families.
- `Reveals L A u v a k g` asserts that `⟨a, k, g⟩` separates `u` and `v` via some
  `A`-only suffix.
- `exists_irreplaceable_siblings` (under finite coverage of non-focal non-`A` ports,
  without `Hereditary L`) applies `minimize_uses` to yield a `B`-ready variant `g`
  satisfying `MinimalUses A (Reveals L A u v a k) g` (so replacing any non-empty set of
  remaining non-focal new siblings—possibly alongside other `A`-replacements—collapses
  separation, without claiming uniqueness), with at least one non-focal new sibling.
- `not_equiv_of_irreplaceable` proves via single-hole `equiv_put` and `replace_comm`
  that any such irreplaceable sibling cannot be `Equiv L` to any old material in `A`.
- `first_irreplaceable_separation` combines these with `first_material_separation`
  under `Hereditary L`, `FinitePorts P`, and `A ⊆ B`, propagating `MinimalUses` into
  `EssentialSeparation.joint`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

theorem replace_noop {α β : Type u} (f : α → β) (i : α) :
    replace f i (f i) = f := by
  funext m
  by_cases h : m = i
  · rw [h, replace_self]
  · exact replace_other f (f i) h

theorem replace_comm {α β : Type u} (f : α → β) {i j : α} (x y : β) (h : i ≠ j) :
    replace (replace f i x) j y = replace (replace f j y) i x := by
  funext m
  by_cases hmj : m = j
  · rw [hmj, replace_self, replace_other (replace f j y) x h.symm, replace_self]
  · rw [replace_other (replace f i x) y hmj]
    by_cases hmi : m = i
    · rw [hmi, replace_self, replace_self]
    · rw [replace_other f x hmi, replace_other (replace f j y) x hmi, replace_other f y hmj]

private theorem exists_shorter_without {α : Type u} (l : List α) {x : α} (hx : x ∈ l) :
    ∃ l' : List α, l'.length < l.length ∧ ∀ y, y ∈ l → y ≠ x → y ∈ l' := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    by_cases hax : a = x
    · refine ⟨as, Nat.lt_succ_self as.length, fun y hy hne => ?_⟩
      cases hy with
      | head => exact False.elim (hne hax)
      | tail _ hmem => exact hmem
    · have hxas : x ∈ as := by
        cases hx with
        | head => exact False.elim (hax rfl)
        | tail _ hmem => exact hmem
      rcases ih hxas with ⟨as', hlen, hsub⟩
      refine ⟨a :: as', Nat.succ_lt_succ hlen, fun y hy hne => ?_⟩
      cases hy with
      | head => exact List.Mem.head as'
      | tail _ hmem => exact List.Mem.tail a (hsub y hmem hne)

section

variable {I X : Type u}

/-- `g` agrees with `f` at every coordinate except possibly where `g` draws from `A`. -/
def OlderOnly (A : X → Prop) (f g : I → X) : Prop :=
  ∀ i, g i = f i ∨ A (g i)

/-- No `OlderOnly A`-replacement of `g` preserving `Q` can move any remaining non-`A`
coordinate into `A`: simultaneously replacing any non-empty set of remaining non-`A`
coordinates by elements of `A` (even while replacing other coordinates by elements of `A`)
destroys `Q`. -/
def MinimalUses (A : X → Prop) (Q : (I → X) → Prop) (g : I → X) : Prop :=
  ∀ h, OlderOnly A g h → Q h → ∀ i, A (h i) → A (g i)

private theorem olderOnly_trans {A : X → Prop} {f g h : I → X}
    (hfg : OlderOnly A f g) (hgh : OlderOnly A g h) : OlderOnly A f h := by
  intro i
  cases hgh i with
  | inl heq =>
    rw [heq]
    exact hfg i
  | inr hA =>
    exact Or.inr hA

private theorem minimize_uses_aux {A : X → Prop} {Q : (I → X) → Prop} :
    ∀ (n : Nat) (f : I → X) (l : List I),
      l.length ≤ n →
      Q f →
      (∀ i, ¬ A (f i) → i ∈ l) →
      ∃ g, OlderOnly A f g ∧ Q g ∧ MinimalUses A Q g := by
  intro n
  induction n with
  | zero =>
    intro f l hlen hf hcov
    refine ⟨f, fun _ => Or.inl rfl, hf, ?_⟩
    intro _ _ _ i _
    exact Classical.byContradiction fun hnotA => by
      have hmem : i ∈ l := hcov i hnotA
      cases l with
      | nil => cases hmem
      | cons _ _ => exact Nat.not_succ_le_zero _ hlen
  | succ n ih =>
    intro f l hlen hf hcov
    by_cases hstep : ∃ h, OlderOnly A f h ∧ Q h ∧ ∃ i, A (h i) ∧ ¬ A (f i)
    · rcases hstep with ⟨h, hfh, hQh, i, hAhi, hnotAfi⟩
      rcases exists_shorter_without l (hcov i hnotAfi) with ⟨l', hlt, hsub⟩
      have hcov' : ∀ j, ¬ A (h j) → j ∈ l' := by
        intro j hjNotA
        have hne : j ≠ i := fun heq => by
          rw [heq] at hjNotA
          exact hjNotA hAhi
        have hjNotAf : ¬ A (f j) := by
          cases hfh j with
          | inl heq =>
            rw [← heq]
            exact hjNotA
          | inr hAhj =>
            exact False.elim (hjNotA hAhj)
        exact hsub j (hcov j hjNotAf) hne
      rcases ih h l' (Nat.le_of_succ_le_succ (Nat.le_trans hlt hlen)) hQh hcov' with
        ⟨g, hhg, hQg, hmin⟩
      exact ⟨g, olderOnly_trans hfh hhg, hQg, hmin⟩
    · refine ⟨f, fun _ => Or.inl rfl, hf, ?_⟩
      intro h hfh hQh i hAhi
      exact Classical.byContradiction fun hnotAfi =>
        hstep ⟨h, hfh, hQh, i, hAhi, hnotAfi⟩

/-- Under finite coverage of the non-`A` coordinates of `f` (without assuming `I` is finite
or `X` is inhabited), any `f` satisfying `Q` reduces via `OlderOnly A` to some `g`
satisfying `Q` and `MinimalUses A Q g`. Existence only; uniqueness is not guaranteed. -/
theorem minimize_uses {A : X → Prop} {Q : (I → X) → Prop} {f : I → X}
    (hf : Q f) (hfin : ∃ l : List I, ∀ i, ¬ A (f i) → i ∈ l) :
    ∃ g, OlderOnly A f g ∧ Q g ∧ MinimalUses A Q g := by
  rcases hfin with ⟨l, hl⟩
  exact minimize_uses_aux l.length f l (Nat.le_refl l.length) hf hl

/-- Single-coordinate specialization of `MinimalUses`: replacing any single non-`A`
coordinate of `g` by an element of `A` destroys `Q`. -/
theorem MinimalUses.single {A : X → Prop} {Q : (I → X) → Prop} {g : I → X}
    (hm : MinimalUses A Q g) {i : I} (hi : ¬ A (g i)) {w : X} (hw : A w) :
    ¬ Q (replace g i w) := by
  intro hQ
  have hold : OlderOnly A g (replace g i w) := by
    intro j
    by_cases hji : j = i
    · rw [hji, replace_self]
      exact Or.inr hw
    · rw [replace_other g w hji]
      exact Or.inl rfl
  have hAi : A (replace g i w i) := by
    rw [replace_self]
    exact hw
  exact hi (hm (replace g i w) hold hQ i hAi)

/-- Whenever `A ⊆ B`, `I` is finitely covered, `Q` holds for some `B`-valued family, and
`Q` fails for every `A`-valued family, there exist a `B`-valued family `g` satisfying `Q`
and `MinimalUses A Q g` together with a coordinate `j` outside `A`. -/
theorem critical_coordinate {A B : X → Prop} (hAB : ∀ w, A w → B w)
    {Q : (I → X) → Prop} (hfin : ∃ l : List I, ∀ i, i ∈ l)
    (hex : ∃ f, (∀ i, B (f i)) ∧ Q f)
    (hno : ∀ f, (∀ i, A (f i)) → ¬ Q f) :
    ∃ (j : I) (g : I → X), (∀ i, B (g i)) ∧ Q g ∧ MinimalUses A Q g ∧ ¬ A (g j) := by
  rcases hfin with ⟨l, hl⟩
  rcases hex with ⟨f, hfB, hQf⟩
  rcases minimize_uses (A := A) hQf ⟨l, fun i _ => hl i⟩ with ⟨g, hfg, hQg, hmin⟩
  have hgB : ∀ i, B (g i) := by
    intro i
    cases hfg i with
    | inl heq =>
      rw [heq]
      exact hfB i
    | inr hA =>
      exact hAB (g i) hA
  have hj : ∃ j : I, ¬ A (g j) :=
    Classical.byContradiction fun hnone =>
      hno g (fun i => Classical.byContradiction fun hnotA => hnone ⟨i, hnotA⟩) hQg
  rcases hj with ⟨j, hjNotA⟩
  exact ⟨j, g, hgB, hQg, hmin, hjNotA⟩

end

section

variable {S : Type u} {P : S → Type u}

/-- Frame `⟨a, k, g⟩` separates `u` and `v` under `L` via some `A`-only suffix. -/
def Reveals (L A : Tree P → Prop) (u v : Tree P)
    (a : S) (k : P a) (g : P a → Tree P) : Prop :=
  ¬ SameWith L A (.node a (replace g k u)) (.node a (replace g k v))

theorem sameWith_of_not_reveals {L A : Tree P → Prop} {u v : Tree P}
    {a : S} {k : P a} {g : P a → Tree P}
    (h : ¬ Reveals L A u v a k g) :
    SameWith L A (.node a (replace g k u)) (.node a (replace g k v)) :=
  Classical.byContradiction h

theorem exists_suffix_of_reveals {L A : Tree P → Prop} {u v : Tree P}
    {a : S} {k : P a} {g : P a → Tree P}
    (hrev : Reveals L A u v a k g) :
    ∃ d : List (Frame P), Uses A d ∧
      ¬ (L (plug d (.node a (replace g k u))) ↔ L (plug d (.node a (replace g k v)))) :=
  Classical.byContradiction fun hno =>
    hrev fun d hd =>
      Classical.byContradiction fun hdiff =>
        hno ⟨d, hd, hdiff⟩

theorem exists_new_port_of_reveals {L A : Tree P → Prop} {u v : Tree P}
    (huv : SameWith L A u v) {a : S} {k : P a} {g : P a → Tree P}
    (hrev : Reveals L A u v a k g) :
    ∃ j, j ≠ k ∧ ¬ A (g j) :=
  Classical.byContradiction fun hno =>
    hrev (sameWith_put huv (e := ⟨a, k, g⟩) fun j hjne =>
      Classical.byContradiction fun hjNotA => hno ⟨j, hjne, hjNotA⟩)

theorem ready_live_of_reveals {L A : Tree P → Prop} (hL : Hereditary L)
    {u v : Tree P} {e : Frame P}
    (hrev : Reveals L A u v e.op e.port e.rest) : Ready L e := by
  rcases exists_suffix_of_reveals hrev with ⟨d, _, hdiff⟩
  exact (uses_cons.mp (uses_live_of_not_iff hL (c := e :: d) (x := u) (y := v) hdiff)).1

/-- Reduces a `B`-ready revealing frame `⟨a, k, f⟩` (with finitely covered non-focal
new ports, no `Hereditary L` needed) to a `B`-ready variant `g` at the same `(a, k)`
and `(u, v)` satisfying `MinimalUses A (Reveals L A u v a k) g`: simultaneously replacing
any non-empty set of remaining new siblings by materials in `A` (even while replacing
other coordinates by materials in `A`) collapses separation. Existence only; uniqueness
is not guaranteed. -/
theorem exists_irreplaceable_siblings
    {L A B : Tree P → Prop} (hAB : ∀ t, A t → B t)
    {u v : Tree P} (huv : SameWith L A u v)
    {a : S} {k : P a} {f : P a → Tree P}
    (hfB : Ready B ⟨a, k, f⟩)
    (hrev : Reveals L A u v a k f)
    (hfin : ∃ l : List (P a), ∀ j, j ≠ k → ¬ A (f j) → j ∈ l) :
    ∃ g : P a → Tree P,
      (∀ i, g i = f i ∨ A (g i)) ∧
      Ready B ⟨a, k, g⟩ ∧
      Reveals L A u v a k g ∧
      (∃ j, j ≠ k ∧ ¬ A (g j)) ∧
      MinimalUses A (Reveals L A u v a k) g ∧
      (∀ j, j ≠ k → ¬ A (g j) → ∀ w, A w → ¬ Reveals L A u v a k (replace g j w)) := by
  rcases hfin with ⟨l, hl⟩
  have hcov : ∀ j, ¬ A (f j) → j ∈ k :: l := by
    intro j hjNotA
    by_cases hjk : j = k
    · rw [hjk]
      exact List.Mem.head l
    · exact List.Mem.tail k (hl j hjk hjNotA)
  rcases minimize_uses (A := A) (Q := Reveals L A u v a k) hrev ⟨k :: l, hcov⟩ with
    ⟨g, hfg, hrev', hmin⟩
  have hgB : Ready B ⟨a, k, g⟩ := by
    intro j hjne
    change B (g j)
    cases hfg j with
    | inl heq =>
      rw [heq]
      exact hfB j hjne
    | inr hA =>
      exact hAB (g j) hA
  exact ⟨g, hfg, hgB, hrev', exists_new_port_of_reveals huv hrev', hmin,
    fun j _ hjNotA w hwA => hmin.single hjNotA hwA⟩

/-- `FinitePorts` specialization of `exists_irreplaceable_siblings`. -/
theorem exists_irreplaceable_siblings_of_finitePorts
    {L A B : Tree P → Prop} (hf : FinitePorts P) (hAB : ∀ t, A t → B t)
    {u v : Tree P} (huv : SameWith L A u v)
    {a : S} {k : P a} {f : P a → Tree P}
    (hfB : Ready B ⟨a, k, f⟩)
    (hrev : Reveals L A u v a k f) :
    ∃ g : P a → Tree P,
      (∀ i, g i = f i ∨ A (g i)) ∧
      Ready B ⟨a, k, g⟩ ∧
      Reveals L A u v a k g ∧
      (∃ j, j ≠ k ∧ ¬ A (g j)) ∧
      MinimalUses A (Reveals L A u v a k) g ∧
      (∀ j, j ≠ k → ¬ A (g j) → ∀ w, A w → ¬ Reveals L A u v a k (replace g j w)) := by
  rcases hf a with ⟨l, hl⟩
  exact exists_irreplaceable_siblings hAB huv hfB hrev ⟨l, fun j _ _ => hl j⟩

/-- Single-hole substitution at `j ≠ k` commutes with filling focal port `k`
(uses only `equiv_put`, never `Compositional`). -/
theorem equiv_replace_other_port
    {L : Tree P → Prop} {a : S} {k j : P a} {g : P a → Tree P} {t w : Tree P}
    (hjne : j ≠ k) (heq : Equiv L (g j) w) :
    Equiv L (.node a (replace g k t)) (.node a (replace (replace g j w) k t)) := by
  have hput : Equiv L ((⟨a, j, replace g k t⟩ : Frame P).put (g j))
      ((⟨a, j, replace g k t⟩ : Frame P).put w) :=
    equiv_put heq ⟨a, j, replace g k t⟩
  have hlhs : ((⟨a, j, replace g k t⟩ : Frame P).put (g j)) = .node a (replace g k t) := by
    change Tree.node a (replace (replace g k t) j (g j)) = Tree.node a (replace g k t)
    have hgj : g j = replace g k t j := (replace_other g t hjne).symm
    rw [hgj, replace_noop]
  have hrhs : ((⟨a, j, replace g k t⟩ : Frame P).put w) =
      .node a (replace (replace g j w) k t) := by
    change Tree.node a (replace (replace g k t) j w) = Tree.node a (replace (replace g j w) k t)
    rw [replace_comm g t w hjne.symm]
  rw [hlhs, hrhs] at hput
  exact hput

/-- If replacing non-focal sibling `g j` by `w` destroys `Reveals`, then `g j` is not
contextually equivalent to `w` under `L`. Holds for arbitrary `L` and port types `P`. -/
theorem not_equiv_of_irreplaceable
    {L A : Tree P → Prop} {u v w : Tree P}
    {a : S} {k j : P a} {g : P a → Tree P}
    (hjne : j ≠ k)
    (hrev : Reveals L A u v a k g)
    (hdrop : ¬ Reveals L A u v a k (replace g j w)) :
    ¬ Equiv L (g j) w := by
  intro heq
  have hu : SameWith L A (.node a (replace g k u))
      (.node a (replace (replace g j w) k u)) :=
    sameWith_of_equiv (equiv_replace_other_port (t := u) hjne heq)
  have hmid : SameWith L A (.node a (replace (replace g j w) k u))
      (.node a (replace (replace g j w) k v)) :=
    sameWith_of_not_reveals hdrop
  have hv : SameWith L A (.node a (replace (replace g j w) k v))
      (.node a (replace g k v)) :=
    (sameWith_eqv L A).symm (sameWith_of_equiv (equiv_replace_other_port (t := v) hjne heq))
  exact hrev ((sameWith_eqv L A).trans hu ((sameWith_eqv L A).trans hmid hv))

theorem not_equiv_old_of_irreplaceable
    {L A : Tree P → Prop} {u v : Tree P}
    {a : S} {k j : P a} {g : P a → Tree P}
    (hjne : j ≠ k)
    (hrev : Reveals L A u v a k g)
    (hirrep : ∀ w, A w → ¬ Reveals L A u v a k (replace g j w)) :
    ∀ w, A w → ¬ Equiv L (g j) w :=
  fun w hw => not_equiv_of_irreplaceable hjne hrev (hirrep w hw)

/-- Witness that `(c, e, j)` realizes an irreplaceable new-material separation from
`A` to `B`: `plug c x` and `plug c y` are feasible and `SameWith L A`, `e` reveals a
difference via `A`-suffixes, `joint` ensures that simultaneously replacing any non-empty
set of remaining new siblings by materials in `A` (even while replacing other coordinates
by materials in `A`) collapses separation, and every non-focal new sibling of `e`
(including `j`) is individually irreplaceable by `A` and not `Equiv L` to any material in `A`.
Existence of such a witness does not guarantee uniqueness. -/
structure EssentialSeparation (L A B : Tree P → Prop) (x y : Tree P)
    (c : List (Frame P)) (e : Frame P) (j : P e.op) : Prop where
  prefixUsesB : Uses B c
  liveLeft : L (plug c x)
  liveRight : L (plug c y)
  sameBefore : SameWith L A (plug c x) (plug c y)
  frameReadyB : Ready B e
  frameReadyL : Ready L e
  reveals : Reveals L A (plug c x) (plug c y) e.op e.port e.rest
  portNe : j ≠ e.port
  portNew : ¬ A (e.rest j)
  joint : MinimalUses A (Reveals L A (plug c x) (plug c y) e.op e.port) e.rest
  allNewIrreplaceable :
    ∀ i, i ≠ e.port → ¬ A (e.rest i) →
      ∀ w, A w → ¬ Reveals L A (plug c x) (plug c y) e.op e.port (replace e.rest i w)
  allNewNotEquiv :
    ∀ i, i ≠ e.port → ¬ A (e.rest i) →
      ∀ w, A w → ¬ Equiv L (e.rest i) w

theorem EssentialSeparation.portInB {L A B : Tree P → Prop} {x y : Tree P}
    {c : List (Frame P)} {e : Frame P} {j : P e.op}
    (h : EssentialSeparation L A B x y c e j) : B (e.rest j) :=
  h.frameReadyB j h.portNe

theorem EssentialSeparation.portLive {L A B : Tree P → Prop} {x y : Tree P}
    {c : List (Frame P)} {e : Frame P} {j : P e.op}
    (h : EssentialSeparation L A B x y c e j) : L (e.rest j) :=
  h.frameReadyL j h.portNe

theorem EssentialSeparation.portIrreplaceable {L A B : Tree P → Prop} {x y : Tree P}
    {c : List (Frame P)} {e : Frame P} {j : P e.op}
    (h : EssentialSeparation L A B x y c e j) :
    ∀ w, A w → ¬ Reveals L A (plug c x) (plug c y) e.op e.port (replace e.rest j w) :=
  h.allNewIrreplaceable j h.portNe h.portNew

theorem EssentialSeparation.portSameAfterReplace {L A B : Tree P → Prop} {x y : Tree P}
    {c : List (Frame P)} {e : Frame P} {j : P e.op}
    (h : EssentialSeparation L A B x y c e j) {w : Tree P} (hw : A w) :
    SameWith L A
      (.node e.op (replace (replace e.rest j w) e.port (plug c x)))
      (.node e.op (replace (replace e.rest j w) e.port (plug c y))) :=
  sameWith_of_not_reveals (h.portIrreplaceable w hw)

theorem EssentialSeparation.portNotEquiv {L A B : Tree P → Prop} {x y : Tree P}
    {c : List (Frame P)} {e : Frame P} {j : P e.op}
    (h : EssentialSeparation L A B x y c e j) :
    ∀ w, A w → ¬ Equiv L (e.rest j) w :=
  h.allNewNotEquiv j h.portNe h.portNew

/-- Main corollary: under `Hereditary L`, `FinitePorts P`, and `A ⊆ B`, any separation
gained from `A` to `B` admits a `B`-prefix `c`, a revealing frame `e`, and a non-focal
new port `j` such that `plug c x` and `plug c y` are feasible and `SameWith L A`,
simultaneously replacing any non-empty set of remaining new siblings of `e` by materials
in `A` (even alongside other `A`-replacements) collapses separation (`joint`), and every
non-focal new sibling (in particular `e.rest j`) is individually irreplaceable by `A` and
contextually inequivalent (`¬ Equiv L`) to every material in `A`. Existence only;
uniqueness is not guaranteed. -/
theorem first_irreplaceable_separation
    {L A B : Tree P → Prop} (hL : Hereditary L) (hf : FinitePorts P)
    (hAB : ∀ t, A t → B t) {x y : Tree P}
    (hA : SameWith L A x y) (hnotB : ¬ SameWith L B x y) :
    ∃ (c : List (Frame P)) (e : Frame P) (j : P e.op),
      EssentialSeparation L A B x y c e j := by
  rcases first_material_separation hL hA hnotB with
    ⟨c, e0, d0, hcB, he0B, _, _, hd0A, hx', hy', hxy'A, hdiff0⟩
  have hrev0 : Reveals L A (plug c x) (plug c y) e0.op e0.port e0.rest :=
    fun hsame => hdiff0 (hsame d0 hd0A)
  rcases exists_irreplaceable_siblings_of_finitePorts hf hAB hxy'A he0B hrev0 with
    ⟨g, _, hgB, hrev, ⟨j, hjne, hjNotA⟩, hmin, hirrep⟩
  let e : Frame P := ⟨e0.op, e0.port, g⟩
  refine ⟨c, e, j, ?_⟩
  exact
    { prefixUsesB := hcB
      liveLeft := hx'
      liveRight := hy'
      sameBefore := hxy'A
      frameReadyB := hgB
      frameReadyL := ready_live_of_reveals hL (e := e) hrev
      reveals := hrev
      portNe := hjne
      portNew := hjNotA
      joint := hmin
      allNewIrreplaceable := hirrep
      allNewNotEquiv := fun i hine hiNotA =>
        not_equiv_old_of_irreplaceable hine hrev (hirrep i hine hiNotA) }

end

end Intrinsic.Formation
