import Substitution

/-!
# FirstUse: Local Separation and Intrinsic Distinction
Without observers, queries, rewards, or clocks, for `L : Tree P → Prop`:
- `Hereditary L`: distinction localizes to one frame (`first_separation_split`); live triviality ↔ `SinglePortClosed L`.
- `+ Compositional L` (e.g. `FinitePorts P`): live triviality ↔ `FreeRecombination L` ↔ `AllEnabled L`
  (all trees when every operator is `Enabled`), and recombination failure ↔ some separating frame.
- Given `a, f, g` with finite diff (no `Hereditary`/`Compositional`): `pivotal_of_finite_diff` and
  `pivotal_of_finitePorts` isolate a pivotal port `k` and mixed background `m` at the same `a`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

private theorem replace_idem {A B : Type u} (f : A → B) (i : A) :
    replace f i (f i) = f := by
  funext j
  by_cases h : j = i
  · rw [h, replace_self]
  · exact replace_other f (f i) h

private theorem replace_overwrite {A B : Type u} (f : A → B) (i : A) (x y : B) :
    replace (replace f i x) i y = replace f i y := by
  funext j
  by_cases h : j = i
  · rw [h, replace_self, replace_self]
  · rw [replace_other (replace f i x) y h, replace_other f x h, replace_other f y h]

section

variable {S : Type u} {P : S → Type u}

/-! ## 1. Local Separation -/

/-- Whenever a single-hole frame succeeds, every sibling port already holds a possible tree. -/
theorem live_rest_of_put {L : Tree P → Prop} (hL : Hereditary L) {e : Frame P} {t : Tree P}
    (ht : L (e.put t)) {i : P e.op} (hi : i ≠ e.port) : L (e.rest i) := by
  have h := hL ht i
  rw [replace_other e.rest t hi] at h
  exact h

/-- Whenever a single frame separates two trees under a hereditary predicate, every sibling
    port of that frame already holds a possible tree. -/
theorem live_rest_of_sep {L : Tree P → Prop} (hL : Hereditary L) {e : Frame P} {u v : Tree P}
    (hsep : ¬ (L (e.put u) ↔ L (e.put v))) {i : P e.op} (hi : i ≠ e.port) : L (e.rest i) := by
  by_cases hu : L (e.put u)
  · exact live_rest_of_put hL hu hi
  · by_cases hv : L (e.put v)
    · exact live_rest_of_put hL hv hi
    · exact False.elim (hsep ⟨fun h => False.elim (hu h), fun h => False.elim (hv h)⟩)

/-- Any separating context path between two possible trees splits as `pre ++ e :: post`,
    where both branches remain possible throughout `pre` (and hence at every prefix of `pre`,
    by `live_plug`) and first separate at the single combination `e`: one forms, the other
    cannot. -/
theorem first_separation_split {L : Tree P → Prop} (hL : Hereditary L)
    {x y : Tree P} (hx : L x) (hy : L y)
    (c : List (Frame P)) (hsep : ¬ (L (plug c x) ↔ L (plug c y))) :
    ∃ (pre : List (Frame P)) (e : Frame P) (post : List (Frame P)),
      c = pre ++ e :: post ∧
      L (plug pre x) ∧ L (plug pre y) ∧
      ¬ (L (e.put (plug pre x)) ↔ L (e.put (plug pre y))) := by
  induction c generalizing x y with
  | nil =>
    exact False.elim (hsep ⟨fun _ => hy, fun _ => hx⟩)
  | cons e rest ih =>
    by_cases hstep : L (e.put x) ↔ L (e.put y)
    · have hex : L (e.put x) := Classical.byContradiction fun hnx => by
        have hny : ¬ L (e.put y) := fun hy' => hnx (hstep.mpr hy')
        exact hsep ⟨fun h => False.elim (hnx (live_plug hL rest h)),
                    fun h => False.elim (hny (live_plug hL rest h))⟩
      have hey : L (e.put y) := hstep.mp hex
      rcases ih hex hey hsep with ⟨pre, e', post, hrest, hpx, hpy, hdiff⟩
      exact ⟨e :: pre, e', post, congrArg (e :: ·) hrest, hpx, hpy, hdiff⟩
    · exact ⟨[], e, rest, rfl, hx, hy, hstep⟩

/-- Under a hereditary formation predicate, two possible histories are contextually distinct
    if and only if some shared prefix context keeps both possible and a single subsequent
    frame accepts one while rejecting the other. -/
theorem not_equiv_iff_local_separation {L : Tree P → Prop} (hL : Hereditary L)
    {x y : Tree P} (hx : L x) (hy : L y) :
    ¬ Equiv L x y ↔
      ∃ (c : List (Frame P)) (e : Frame P),
        L (plug c x) ∧ L (plug c y) ∧
        ¬ (L (e.put (plug c x)) ↔ L (e.put (plug c y))) := by
  constructor
  · intro hne
    have hce : ∃ c : List (Frame P), ¬ (L (plug c x) ↔ L (plug c y)) :=
      Classical.byContradiction fun hall =>
        hne fun c => Classical.byContradiction fun hdiff => hall ⟨c, hdiff⟩
    rcases hce with ⟨c, hsep⟩
    rcases first_separation_split hL hx hy c hsep with ⟨pre, e, _, _, hpx, hpy, hdiff⟩
    exact ⟨pre, e, hpx, hpy, hdiff⟩
  · intro ⟨c, e, _, _, hdiff⟩ heq
    have h := heq (c ++ [e])
    rw [plug_append, plug_append] at h
    exact hdiff h

/-- Under a hereditary predicate, some two possible histories are contextually distinct
    if and only if some single frame accepts one possible history and rejects another. -/
theorem exists_not_equiv_iff_exists_single_frame_sep {L : Tree P → Prop} (hL : Hereditary L) :
    (∃ x y, L x ∧ L y ∧ ¬ Equiv L x y) ↔
      ∃ (e : Frame P) (x y : Tree P), L x ∧ L y ∧ L (e.put x) ∧ ¬ L (e.put y) := by
  constructor
  · intro ⟨x, y, hx, hy, hne⟩
    rcases (not_equiv_iff_local_separation hL hx hy).mp hne with ⟨c, e, hcx, hcy, hdiff⟩
    by_cases h1 : L (e.put (plug c x))
    · exact ⟨e, plug c x, plug c y, hcx, hcy, h1, fun h2 => hdiff ⟨fun _ => h2, fun _ => h1⟩⟩
    · have h2 : L (e.put (plug c y)) := Classical.byContradiction fun hn2 =>
        hdiff ⟨fun h => False.elim (h1 h), fun h => False.elim (hn2 h)⟩
      exact ⟨e, plug c y, plug c x, hcy, hcx, h2, h1⟩
  · intro ⟨e, x, y, hx, hy, h1, h2⟩
    exact ⟨x, y, hx, hy, fun heq => h2 ((heq [e]).mp h1)⟩

/-! ## 2. Single-Port Closure, Free Recombination, and Enabled Operators -/

/-- An operator `a` is enabled when at least one tuple of inputs forms a possible `a`-node. -/
def Enabled (L : Tree P → Prop) (a : S) : Prop :=
  ∃ f : P a → Tree P, L (.node a f)

/-- Every operator occurring in a formation tree is enabled. -/
def AllEnabled (L : Tree P → Prop) : Tree P → Prop
  | .node a f => Enabled L a ∧ ∀ i, AllEnabled L (f i)

@[simp] theorem allEnabled_node (L : Tree P → Prop) (a : S) (f : P a → Tree P) :
    AllEnabled L (.node a f) ↔ Enabled L a ∧ ∀ i, AllEnabled L (f i) :=
  Iff.rfl

/-- Single-port closure: replacing any single input of a possible node with any possible
    history preserves possibility. -/
def SinglePortClosed (L : Tree P → Prop) : Prop :=
  ∀ (a : S) (f : P a → Tree P) (i : P a) (y : Tree P),
    L (.node a f) → L y → L (.node a (replace f i y))

/-- Free recombination: every enabled operator succeeds on every tuple of possible inputs. -/
def FreeRecombination (L : Tree P → Prop) : Prop :=
  ∀ (a : S), Enabled L a → ∀ f : P a → Tree P, (∀ i, L (f i)) → L (.node a f)

theorem singlePortClosed_put {L : Tree P → Prop} (hs : SinglePortClosed L)
    (e : Frame P) {x y : Tree P} (hx : L (e.put x)) (hy : L y) : L (e.put y) := by
  have h := hs e.op (replace e.rest e.port x) e.port y hx hy
  rw [replace_overwrite] at h
  exact h

/-- Under a hereditary predicate, all possible histories are contextually equivalent
    if and only if every operator preserves possibility when replacing any single input
    with any possible history. Neither finiteness nor `Compositional` is needed. -/
theorem allLiveEquiv_iff_singlePortClosed {L : Tree P → Prop} (hL : Hereditary L) :
    (∀ x y, L x → L y → Equiv L x y) ↔ SinglePortClosed L := by
  constructor
  · intro hall a f i y haf hy
    let e : Frame P := ⟨a, i, f⟩
    have hframe : L (e.put (f i)) ↔ L (e.put y) := hall (f i) y (hL haf i) hy [e]
    apply hframe.mp
    show L (.node a (replace f i (f i)))
    rw [replace_idem]
    exact haf
  · intro hs
    have hstep :
        ∀ (c : List (Frame P)) (x y : Tree P), L y → L (plug c x) → L (plug c y) := by
      intro c
      induction c with
      | nil => intro _ _ hy _; exact hy
      | cons e rest ih =>
        intro x y hy hplug
        exact ih (e.put x) (e.put y)
          (singlePortClosed_put hs e (live_plug hL rest hplug) hy) hplug
    intro x y hx hy c
    exact ⟨hstep c x y hy, hstep c y x hx⟩

/-- Every possible tree under a hereditary predicate uses only enabled operators. -/
theorem allEnabled_of_live {L : Tree P → Prop} (hL : Hereditary L) {t : Tree P} (ht : L t) :
    AllEnabled L t := by
  induction t with
  | node a f ih =>
    rw [AllEnabled]
    exact ⟨⟨f, ht⟩, fun i => ih i (hL ht i)⟩

/-- Under free recombination, every tree built solely from enabled operators is possible.
    Neither `Hereditary` nor `Compositional` is needed. -/
theorem live_of_allEnabled {L : Tree P → Prop} (hfree : FreeRecombination L)
    {t : Tree P} (ht : AllEnabled L t) : L t := by
  induction t with
  | node a f ih =>
    rw [AllEnabled] at ht
    exact hfree a ht.1 f (fun i => ih i (ht.2 i))

/-- If possibility coincides with `AllEnabled L`, then free recombination holds.
    Neither `Hereditary` nor `Compositional` is needed. -/
theorem freeRecombination_of_iff_allEnabled {L : Tree P → Prop}
    (hiff : ∀ t, L t ↔ AllEnabled L t) : FreeRecombination L := by
  intro a ha f hf
  apply (hiff (.node a f)).mpr
  rw [AllEnabled]
  exact ⟨ha, fun i => (hiff (f i)).mp (hf i)⟩

/-- Under a hereditary predicate, free recombination holds if and only if the possible
    trees are precisely those whose operators are all enabled. No `Compositional` is needed. -/
theorem freeRecombination_iff_allEnabled {L : Tree P → Prop} (hL : Hereditary L) :
    FreeRecombination L ↔ ∀ t, L t ↔ AllEnabled L t :=
  ⟨fun hfree _ => ⟨allEnabled_of_live hL, live_of_allEnabled hfree⟩,
   freeRecombination_of_iff_allEnabled⟩

/-- Free recombination implies single-port closure for any hereditary predicate. -/
theorem singlePortClosed_of_freeRecombination {L : Tree P → Prop} (hL : Hereditary L)
    (hfree : FreeRecombination L) : SinglePortClosed L := by
  intro a f i y haf hy
  apply hfree a ⟨f, haf⟩ (replace f i y)
  intro j
  by_cases hji : j = i
  · rw [hji, replace_self]
    exact hy
  · rw [replace_other f y hji]
    exact hL haf j

/-- Under a hereditary predicate, free recombination implies that all possible histories
    are contextually equivalent. No `Compositional` assumption is needed. -/
theorem allLiveEquiv_of_freeRecombination {L : Tree P → Prop} (hL : Hereditary L)
    (hfree : FreeRecombination L) : ∀ x y, L x → L y → Equiv L x y :=
  (allLiveEquiv_iff_singlePortClosed hL).mpr (singlePortClosed_of_freeRecombination hL hfree)

/-- Under a hereditary and compositional predicate, contextual equivalence of all possible
    histories forces free recombination across all ports simultaneously. -/
theorem freeRecombination_of_allLiveEquiv {L : Tree P → Prop} (hL : Hereditary L)
    (hC : Compositional L) (hall : ∀ x y, L x → L y → Equiv L x y) :
    FreeRecombination L := by
  intro a ⟨g, hg⟩ f hf
  have heq : Equiv L (.node a g) (.node a f) :=
    hC a g f (fun i => hall (g i) (f i) (hL hg i) (hf i))
  exact (equiv_now heq).mp hg

/-- Under a hereditary and compositional predicate, all possible histories are contextually
    equivalent if and only if free recombination holds. -/
theorem allLiveEquiv_iff_freeRecombination {L : Tree P → Prop} (hL : Hereditary L)
    (hC : Compositional L) :
    (∀ x y, L x → L y → Equiv L x y) ↔ FreeRecombination L :=
  ⟨freeRecombination_of_allLiveEquiv hL hC, allLiveEquiv_of_freeRecombination hL⟩

/-- Under a hereditary and compositional predicate, all possible histories are contextually
    equivalent if and only if possibility coincides with having only enabled operators. -/
theorem allLiveEquiv_iff_allEnabled {L : Tree P → Prop} (hL : Hereditary L)
    (hC : Compositional L) :
    (∀ x y, L x → L y → Equiv L x y) ↔ ∀ t, L t ↔ AllEnabled L t :=
  (allLiveEquiv_iff_freeRecombination hL hC).trans (freeRecombination_iff_allEnabled hL)

/-- Under a hereditary and compositional predicate, an enabled operator fails on some tuple
    of possible inputs if and only if some single frame separates two possible histories by
    changing that one port alone. -/
theorem recombination_failure_iff_single_frame_sep {L : Tree P → Prop} (hL : Hereditary L)
    (hC : Compositional L) :
    (∃ (a : S) (f : P a → Tree P), Enabled L a ∧ (∀ i, L (f i)) ∧ ¬ L (.node a f)) ↔
      ∃ (e : Frame P) (x y : Tree P), L x ∧ L y ∧ L (e.put x) ∧ ¬ L (e.put y) := by
  constructor
  · intro ⟨a, f, ha, hf, hfail⟩
    have hnot : ¬ ∀ x y, L x → L y → Equiv L x y := fun hall =>
      hfail (freeRecombination_of_allLiveEquiv hL hC hall a ha f hf)
    have hex : ∃ x y, L x ∧ L y ∧ ¬ Equiv L x y :=
      Classical.byContradiction fun hno =>
        hnot fun x y hx hy => Classical.byContradiction fun hne => hno ⟨x, y, hx, hy, hne⟩
    exact (exists_not_equiv_iff_exists_single_frame_sep hL).mp hex
  · intro ⟨e, x, y, _, hy, h1, h2⟩
    refine ⟨e.op, replace e.rest e.port y, ⟨replace e.rest e.port x, h1⟩, ?_, h2⟩
    intro i
    by_cases hi : i = e.port
    · rw [hi, replace_self]
      exact hy
    · rw [replace_other e.rest y hi]
      exact live_rest_of_put hL h1 hi

/-- Finite-port corollary: when every operator has finitely many ports, an enabled operator
    has a failing combination of possible inputs if and only if some single frame separates
    two possible histories by changing that one port alone. -/
theorem recombination_failure_iff_single_frame_sep_of_finitePorts {L : Tree P → Prop}
    (hL : Hereditary L) (hf : FinitePorts P) :
    (∃ (a : S) (f : P a → Tree P), Enabled L a ∧ (∀ i, L (f i)) ∧ ¬ L (.node a f)) ↔
      ∃ (e : Frame P) (x y : Tree P), L x ∧ L y ∧ L (e.put x) ∧ ¬ L (e.put y) :=
  recombination_failure_iff_single_frame_sep hL (compositional_of_finitePorts hf)

/-- Given a specific constructor `a` and two input tuples `f, g` differing on only finitely many
    ports, if `.node a f` is possible while `.node a g` fails, there is a pivotal port `k` and a
    mixed background `m` drawn pointwise from `f` and `g` such that swapping `f k` for `g k` at
    `k` flips possibility at the same constructor `a`. Unlike the existential separation in
    `recombination_failure_iff_single_frame_sep_of_finitePorts` (which may witness another
    operator), this pins down the separation at `a` itself and needs no monotonicity,
    `Hereditary`, or `Compositional` assumption. -/
theorem pivotal_of_finite_diff {L : Tree P → Prop} {a : S} {f g : P a → Tree P}
    (hfin : ∃ l : List (P a), ∀ i, i ∉ l → f i = g i)
    (hf : L (.node a f)) (hg : ¬ L (.node a g)) :
    ∃ (k : P a) (m : P a → Tree P),
      (∀ i, m i = f i ∨ m i = g i) ∧
      L (.node a (replace m k (f k))) ∧
      ¬ L (.node a (replace m k (g k))) := by
  rcases hfin with ⟨l, hdiff⟩
  induction l generalizing f with
  | nil =>
    have hfg : f = g := funext fun i => hdiff i (fun h => by cases h)
    rw [hfg] at hf
    exact False.elim (hg hf)
  | cons k ks ih =>
    by_cases hstep : L (.node a (replace f k (g k)))
    · have hdiff' : ∀ i, i ∉ ks → replace f k (g k) i = g i := by
        intro i hi
        by_cases hik : i = k
        · rw [hik, replace_self]
        · rw [replace_other f (g k) hik]
          exact hdiff i (fun hmem => by
            cases hmem with
            | head => exact hik rfl
            | tail _ hks => exact hi hks)
      rcases ih hstep hdiff' with ⟨j, m, hmix, hlive, hdead⟩
      have hjk : j ≠ k := by
        intro hEq
        rw [hEq, replace_self] at hlive
        rw [hEq] at hdead
        exact hdead hlive
      rw [replace_other f (g k) hjk] at hlive
      refine ⟨j, m, ?_, hlive, hdead⟩
      intro i
      cases hmix i with
      | inl h1 =>
        by_cases hik : i = k
        · rw [hik, replace_self] at h1
          rw [hik]
          exact Or.inr h1
        · rw [replace_other f (g k) hik] at h1
          exact Or.inl h1
      | inr h2 =>
        exact Or.inr h2
    · refine ⟨k, f, fun _ => Or.inl rfl, ?_, hstep⟩
      rw [replace_idem]
      exact hf

/-- Finite-port hereditary corollary for a given constructor `a` and two input tuples `f, g`:
    if `.node a f` is possible, every `g i` is individually possible, and `.node a g` fails,
    then some port `k` and mixed background `m` (pointwise from `f` and `g`) separate the two
    possible histories `f k` and `g k` at `a` itself, with all non-focal premises live and
    `¬ Equiv L (f k) (g k)`. -/
theorem pivotal_of_finitePorts {L : Tree P → Prop} (hL : Hereditary L) (hfp : FinitePorts P)
    {a : S} {f g : P a → Tree P}
    (hf : L (.node a f)) (hg_live : ∀ i, L (g i)) (hg : ¬ L (.node a g)) :
    ∃ (k : P a) (m : P a → Tree P),
      (∀ i, m i = f i ∨ m i = g i) ∧
      L (f k) ∧ L (g k) ∧
      (∀ i, i ≠ k → L (m i)) ∧
      L (.node a (replace m k (f k))) ∧
      ¬ L (.node a (replace m k (g k))) ∧
      ¬ Equiv L (f k) (g k) := by
  rcases hfp a with ⟨l, hl⟩
  rcases pivotal_of_finite_diff ⟨l, fun i hi => False.elim (hi (hl i))⟩ hf hg with
    ⟨k, m, hmix, hlive, hdead⟩
  let e : Frame P := ⟨a, k, m⟩
  refine ⟨k, m, hmix, hL hf k, hg_live k, ?_, hlive, hdead, ?_⟩
  · intro i hik
    exact live_rest_of_put hL (e := e) (t := f k) hlive hik
  · intro heq
    exact hdead ((heq [e]).mp hlive)

/-! ## 3. Full Enablement -/

/-- If every operator is enabled, then every formation tree satisfies `AllEnabled L`. -/
theorem allEnabled_of_all_ops_enabled {L : Tree P → Prop}
    (hen : ∀ a : S, Enabled L a) (t : Tree P) : AllEnabled L t := by
  induction t with
  | node a f ih =>
    rw [AllEnabled]
    exact ⟨hen a, ih⟩

/-- When every operator is enabled, free recombination is equivalent to every formation tree
    being possible (without needing `Hereditary` or `Compositional`). -/
theorem freeRecombination_iff_all_possible {L : Tree P → Prop}
    (hen : ∀ a : S, Enabled L a) :
    FreeRecombination L ↔ ∀ t : Tree P, L t :=
  ⟨fun hfree t => live_of_allEnabled hfree (allEnabled_of_all_ops_enabled hen t),
   fun hall a _ f _ => hall (.node a f)⟩

/-- When a hereditary predicate is compositional and every operator is enabled, all possible
    histories are contextually equivalent if and only if every formation tree is possible. -/
theorem allLiveEquiv_iff_all_possible {L : Tree P → Prop} (hL : Hereditary L)
    (hC : Compositional L) (hen : ∀ a : S, Enabled L a) :
    (∀ x y, L x → L y → Equiv L x y) ↔ ∀ t : Tree P, L t :=
  (allLiveEquiv_iff_freeRecombination hL hC).trans (freeRecombination_iff_all_possible hen)

/-- Finite-port corollary: when every operator has finitely many ports and is enabled,
    all possible histories are contextually equivalent if and only if every tree is possible. -/
theorem allLiveEquiv_iff_all_possible_of_finitePorts {L : Tree P → Prop}
    (hL : Hereditary L) (hf : FinitePorts P) (hen : ∀ a : S, Enabled L a) :
    (∀ x y, L x → L y → Equiv L x y) ↔ ∀ t : Tree P, L t :=
  allLiveEquiv_iff_all_possible hL (compositional_of_finitePorts hf) hen

end

end Intrinsic.Formation
