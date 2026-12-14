import Depth

/-!
# Origin: Necessary Material Lineage from First Separation Back to Layer `0`

This module eliminates the free auxiliary predicate `G` in `Depth`:
1. Given any `Spine L n G t` for a live, `Equiv L`-respecting predicate `G` under a
   hereditary law `L`, `exists_originPath_of_spine` constructs an `(n + 1)`-level
   `OriginPath` `f 0, f 1, ..., f n = t` connected by `StepChain` frames such that every
   level `f k` lies in `Stock L k`, is not `Equiv L` to any earlier-layer material
   (`EarlierStock L k`), and sits at a cut `c` inside `t` where replacing `f k` by any
   `EarlierStock L k` material destroys `G`.
2. Instantiating `G` with `Partner L (Stock L n) (plug c x) (plug c y) e j` from the
   earliest layer separation (`earliest_layer_transition` + `first_irreplaceable_separation`),
   `earliest_separation_origin` yields an existentially chosen separating partner
   `t = f (n + 1)` at port `j` (not necessarily equal to `e.rest j`) together with a
   `Spine` and an `(n + 2)`-level `OriginPath` back to zero-input stock `Stock L 0`.
   Replacing `f k` at its cut by any earlier-layer material collapses all `Stock L n`-only
   continuations of `plug c x` and `plug c y` back to agreement (`SeparationOrigin.cutCollapses`).
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

private theorem nat_not_succ_le_self : ∀ n : Nat, ¬ (n + 1 ≤ n)
  | 0, h => Nat.not_succ_le_zero 0 h
  | n + 1, h => nat_not_succ_le_self n (Nat.le_of_succ_le_succ h)

private theorem nat_zero_le : ∀ n : Nat, 0 ≤ n
  | 0 => Nat.le.refl
  | n + 1 => Nat.le.step (nat_zero_le n)

private theorem nat_succ_le_succ {a b : Nat} (h : a ≤ b) : a + 1 ≤ b + 1 := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih

private theorem replace_overwrite {α β : Type u} (f : α → β) (i : α) (x y : β) :
    replace (replace f i x) i y = replace f i y := by
  funext m
  by_cases h : m = i
  · rw [h, replace_self, replace_self]
  · rw [replace_other (replace f i x) y h, replace_other f x h, replace_other f y h]

section

variable {S : Type u} {P : S → Type u}

/-- A chain `c` of single-hole frames connecting layer `k` to layer `n` along `f`:
each step `m → m + 1` (`k ≤ m < n`) applies a `Stock L m`-ready frame `e` with
`e.put (f m) = f (m + 1)`. -/
inductive StepChain (L : Tree P → Prop) (f : Nat → Tree P) :
    Nat → Nat → List (Frame P) → Prop where
  | nil (k : Nat) : StepChain L f k k []
  | snoc {k m : Nat} {c : List (Frame P)} {e : Frame P} :
      StepChain L f k m c →
      Ready (Stock L m) e →
      e.put (f m) = f (m + 1) →
      StepChain L f k (m + 1) (c ++ [e])

theorem StepChain.plug_eq {L : Tree P → Prop} {f : Nat → Tree P} {k n : Nat}
    {c : List (Frame P)} (h : StepChain L f k n c) :
    plug c (f k) = f n := by
  induction h with
  | nil => rfl
  | snoc _ _ hput ih =>
    rw [plug_append, ih]
    exact hput

private theorem stepChain_congr_snoc {L : Tree P → Prop} {f g : Nat → Tree P}
    {k m : Nat} {c : List (Frame P)} {e : Frame P}
    (hc : StepChain L g k m c) (he : Ready (Stock L m) e)
    (hput : e.put (f m) = f (m + 1))
    (hm : f m = g m) (hm1 : f (m + 1) = g (m + 1)) :
    StepChain L g k (m + 1) (c ++ [e]) := by
  rw [hm, hm1] at hput
  exact StepChain.snoc hc he hput

theorem StepChain.congr {L : Tree P → Prop} {f g : Nat → Tree P} {k n : Nat}
    {c : List (Frame P)} (h : StepChain L f k n c)
    (hfg : ∀ m, m ≤ n → f m = g m) : StepChain L g k n c := by
  induction h with
  | nil => exact StepChain.nil _
  | snoc _ he hput ih =>
    exact stepChain_congr_snoc (ih fun j hj => hfg j (Nat.le.step hj)) he hput
      (hfg _ (Nat.le.step Nat.le.refl)) (hfg _ Nat.le.refl)

theorem StepChain.step {L : Tree P → Prop} {f : Nat → Tree P} {k n : Nat}
    {c : List (Frame P)} (h : StepChain L f k n c) :
    ∀ j, k ≤ j → j < n → ∃ e : Frame P, Ready (Stock L j) e ∧ e.put (f j) = f (j + 1) := by
  induction h with
  | nil =>
    intro j hkj hlt
    exact False.elim (nat_not_succ_le_self _ (Nat.le_trans hlt hkj))
  | snoc _ he hput ih =>
    intro j hkj hlt
    have hle := Nat.le_of_succ_le_succ hlt
    cases hle with
    | refl => exact ⟨_, he, hput⟩
    | step hjm => exact ih j hkj (nat_succ_le_succ hjm)

theorem StepChain.uses {L : Tree P → Prop} {f : Nat → Tree P} {k n : Nat}
    {c : List (Frame P)} (h : StepChain L f k n c) :
    Uses (Stock L n) c := by
  induction h with
  | nil => exact uses_nil _
  | snoc _ he _ ih =>
    exact uses_append.mpr
      ⟨ih.mono (fun _ ht => stock_step ht),
       uses_cons.mpr ⟨he.mono (fun _ ht => stock_step ht), uses_nil _⟩⟩

/-- A necessary material path `f 0, f 1, ..., f n = t` witnessing `G t`:
- `f n = t` and `G t` holds;
- every level `k ≤ n` lies in `Stock L k` and is not `Equiv L` to any earlier-layer
  material (`EarlierStock L k`);
- every level `k ≤ n` connects to `f n = t` via a `StepChain` cut `c` whose replacement
  by any `EarlierStock L k` material destroys `G`. -/
structure OriginPath (L G : Tree P → Prop) (n : Nat) (t : Tree P) (f : Nat → Tree P) : Prop where
  top : f n = t
  holds : G t
  stockAt : ∀ k, k ≤ n → Stock L k (f k)
  novelAt : ∀ k, k ≤ n → ∀ w, EarlierStock L k w → ¬ Equiv L (f k) w
  cutAt : ∀ k, k ≤ n →
    ∃ c : List (Frame P),
      StepChain L f k n c ∧
      ∀ w, EarlierStock L k w → ¬ G (plug c w)

theorem OriginPath.step {L G : Tree P → Prop} {n : Nat} {t : Tree P} {f : Nat → Tree P}
    (h : OriginPath L G n t f) {k : Nat} (hk : k < n) :
    ∃ e : Frame P, Ready (Stock L k) e ∧ e.put (f k) = f (k + 1) := by
  rcases h.cutAt 0 (nat_zero_le n) with ⟨c, hc, _⟩
  exact hc.step k (nat_zero_le k) hk

theorem OriginPath.cutPlug {L G : Tree P → Prop} {n : Nat} {t : Tree P} {f : Nat → Tree P}
    (h : OriginPath L G n t f) {k : Nat} (hk : k ≤ n) :
    ∃ c : List (Frame P),
      plug c (f k) = t ∧ ∀ w, EarlierStock L k w → ¬ G (plug c w) := by
  rcases h.cutAt k hk with ⟨c, hc, hcut⟩
  exact ⟨c, hc.plug_eq.trans h.top, hcut⟩

private theorem originPath_zero
    {L G : Tree P → Prop} {t : Tree P}
    (h0 : Stock L 0 t) (hG : G t) :
    ∃ (f : Nat → Tree P) (C : List (Frame P)),
      OriginPath L G 0 t f ∧ C.length = 0 ∧
      ∀ k, k ≤ 0 → StepChain L f k 0 (C.drop k) ∧
        ∀ w, EarlierStock L k w → ¬ G (plug (C.drop k) w) := by
  let f : Nat → Tree P := fun _ => t
  have hcuts : ∀ k, k ≤ 0 → StepChain L f k 0 (([] : List (Frame P)).drop k) ∧
      ∀ w, EarlierStock L k w → ¬ G (plug (([] : List (Frame P)).drop k) w) := by
    intro k hk
    cases hk
    refine ⟨StepChain.nil 0, fun w hw => ?_⟩
    rcases hw with ⟨m, hm, _⟩
    exact False.elim (Nat.not_succ_le_zero m hm)
  refine ⟨f, [], ?_, rfl, hcuts⟩
  exact
    { top := rfl
      holds := hG
      stockAt := fun k hk => by
        cases hk
        exact h0
      novelAt := fun k hk w hw => by
        cases hk
        rcases hw with ⟨m, hm, _⟩
        exact False.elim (Nat.not_succ_le_zero m hm)
      cutAt := fun k hk => ⟨_, hcuts k hk⟩ }

private theorem originPath_next
    {L G : Tree P → Prop} {n : Nat} {e : Frame P} {z : Tree P}
    (hnot : ∀ w, Stock L n w → ¬ G w)
    (he : Ready (Stock L n) e)
    (ih : (∀ v, G (e.put v) → L v) →
      (∀ v w, Equiv L v w → G (e.put v) → G (e.put w)) →
      ∃ (f : Nat → Tree P) (C : List (Frame P)),
        OriginPath L (fun w => G (e.put w)) n z f ∧ C.length = n ∧
        ∀ k, k ≤ n → StepChain L f k n (C.drop k) ∧
          ∀ w, EarlierStock L k w → ¬ G (e.put (plug (C.drop k) w)))
    (hL : Hereditary L)
    (hl : ∀ v, G v → L v)
    (hs : ∀ v w, Equiv L v w → G v → G w) :
    ∃ (f : Nat → Tree P) (C : List (Frame P)),
      OriginPath L G (n + 1) (e.put z) f ∧ C.length = n + 1 ∧
      ∀ k, k ≤ n + 1 → StepChain L f k (n + 1) (C.drop k) ∧
        ∀ w, EarlierStock L k w → ¬ G (plug (C.drop k) w) := by
  have hl' : ∀ v, G (e.put v) → L v :=
    fun v hv => live_put hL e (hl (e.put v) hv)
  have hs' : ∀ v w, Equiv L v w → G (e.put v) → G (e.put w) :=
    fun v w heq hv => hs (e.put v) (e.put w) (equiv_put heq e) hv
  rcases ih hl' hs' with ⟨f₀, C₀, hp, hlen, hcuts⟩
  let f : Nat → Tree P := fun k => if k = n + 1 then e.put z else f₀ k
  have hf_top : f (n + 1) = e.put z := by
    change (if n + 1 = n + 1 then e.put z else f₀ (n + 1)) = e.put z
    exact if_pos rfl
  have hagree : ∀ m, m ≤ n → f₀ m = f m := by
    intro m hm
    have hne : m ≠ n + 1 := fun h => by
      rw [h] at hm
      exact nat_not_succ_le_self n hm
    change f₀ m = if m = n + 1 then e.put z else f₀ m
    exact (if_neg hne).symm
  have htopStock : Stock L (n + 1) (e.put z) := by
    refine (stock_succ L n e.op (replace e.rest e.port z)).mpr ⟨hl (e.put z) hp.holds, ?_⟩
    intro i
    by_cases hi : i = e.port
    · rw [hi, replace_self]
      have hz : Stock L n (f₀ n) := hp.stockAt n Nat.le.refl
      rw [hp.top] at hz
      exact hz
    · rw [replace_other e.rest z hi]
      exact he i hi
  have hlen' : (C₀ ++ [e]).length = n + 1 := by
    calc
      (C₀ ++ [e]).length = C₀.length + [e].length := by rw [List.length_append]
      _ = n + 1 := congrArg (· + 1) hlen
  have hcuts' : ∀ k, k ≤ n + 1 →
      StepChain L f k (n + 1) ((C₀ ++ [e]).drop k) ∧
      ∀ w, EarlierStock L k w → ¬ G (plug ((C₀ ++ [e]).drop k) w) := by
    intro k hk
    cases hk with
    | refl =>
      have hdrop : (C₀ ++ [e]).drop (n + 1) = [] :=
        List.drop_eq_nil_of_le (Nat.le_of_eq hlen')
      rw [hdrop]
      refine ⟨StepChain.nil (n + 1), fun w hw => ?_⟩
      exact hnot w ((earlierStock_succ L n w).mp hw)
    | step hkn =>
      have hkle : k ≤ C₀.length := by
        rw [hlen]
        exact hkn
      have hdrop : (C₀ ++ [e]).drop k = C₀.drop k ++ [e] :=
        List.drop_append_of_le_length hkle
      rw [hdrop]
      rcases hcuts k hkn with ⟨hc, hcut⟩
      refine ⟨?_, ?_⟩
      · have hc' : StepChain L f k n (C₀.drop k) := hc.congr hagree
        have hput : e.put (f n) = f (n + 1) := by
          rw [← hagree n Nat.le.refl, hp.top, hf_top]
        exact StepChain.snoc hc' he hput
      · intro w hw
        rw [plug_append]
        exact hcut w hw
  refine ⟨f, C₀ ++ [e], ?_, hlen', hcuts'⟩
  exact
    { top := hf_top
      holds := hp.holds
      stockAt := fun k hk => by
        cases hk with
        | refl =>
          rw [hf_top]
          exact htopStock
        | step hkn =>
          rw [← hagree k hkn]
          exact hp.stockAt k hkn
      novelAt := fun k hk w hw heq => by
        cases hk with
        | refl =>
          rw [hf_top] at heq
          exact hnot w ((earlierStock_succ L n w).mp hw) (hs (e.put z) w heq hp.holds)
        | step hkn =>
          rw [← hagree k hkn] at heq
          exact hp.novelAt k hkn w hw heq
      cutAt := fun k hk => ⟨_, hcuts' k hk⟩ }

/-- Every `Spine L n G t` for a live, `Equiv L`-respecting predicate `G` under a
hereditary law `L` yields an `OriginPath` from layer `0` to `t` together with a single
`n`-frame chain `C` whose suffixes `C.drop k` witness every level cut `k ≤ n`. -/
theorem exists_originPath_with_cuts_of_spine
    {L G : Tree P → Prop} {n : Nat} {t : Tree P}
    (h : Spine L n G t) (hL : Hereditary L)
    (hl : ∀ v, G v → L v)
    (hs : ∀ v w, Equiv L v w → G v → G w) :
    ∃ (f : Nat → Tree P) (C : List (Frame P)),
      OriginPath L G n t f ∧ C.length = n ∧
      ∀ k, k ≤ n → StepChain L f k n (C.drop k) ∧
        ∀ w, EarlierStock L k w → ¬ G (plug (C.drop k) w) := by
  revert hl hs
  induction h with
  | zero h0 hG =>
    intro _ _
    exact originPath_zero h0 hG
  | next hnot he _ ih =>
    intro hl hs
    exact originPath_next hnot he ih hL hl hs

/-- Every `Spine L n G t` for a live, `Equiv L`-respecting predicate `G` under a
hereditary law `L` yields an `OriginPath` from layer `0` to `t` along which every cut
is contextually novel and irreplaceable by earlier layers. -/
theorem exists_originPath_of_spine
    {L G : Tree P → Prop} {n : Nat} {t : Tree P}
    (h : Spine L n G t) (hL : Hereditary L)
    (hl : ∀ v, G v → L v)
    (hs : ∀ v w, Equiv L v w → G v → G w) :
    ∃ f : Nat → Tree P, OriginPath L G n t f := by
  rcases exists_originPath_with_cuts_of_spine h hL hl hs with ⟨f, _, hp, _, _⟩
  exact ⟨f, hp⟩

/-- `Partner L A u v e j w` asserts that placing `w` at port `j` of frame `e` still
separates `u` and `v` via some `A`-only suffix under `L`. -/
def Partner (L A : Tree P → Prop) (u v : Tree P) (e : Frame P) (j : P e.op)
    (w : Tree P) : Prop :=
  Reveals L A u v e.op e.port (replace e.rest j w)

/-- Failure of `Partner` means all `A`-only continuations of `u` and `v` through `e`
(with `w` at port `j`) collapse back to agreement. -/
theorem sameWith_of_not_partner {L A : Tree P → Prop} {u v : Tree P}
    {e : Frame P} {j : P e.op} {w : Tree P}
    (h : ¬ Partner L A u v e j w) :
    SameWith L A
      (.node e.op (replace (replace e.rest j w) e.port u))
      (.node e.op (replace (replace e.rest j w) e.port v)) :=
  sameWith_of_not_reveals h

theorem partner_live {L A : Tree P → Prop} (hL : Hereditary L)
    {u v : Tree P} {e : Frame P} {j : P e.op} (hjne : j ≠ e.port)
    {w : Tree P} (hw : Partner L A u v e j w) : L w := by
  have hready : Ready L ⟨e.op, e.port, replace e.rest j w⟩ :=
    ready_live_of_reveals hL (e := ⟨e.op, e.port, replace e.rest j w⟩) hw
  have hlw : L (replace e.rest j w j) := hready j hjne
  rw [replace_self] at hlw
  exact hlw

theorem partner_respects_equiv {L A : Tree P → Prop}
    {u v : Tree P} {e : Frame P} {j : P e.op} (hjne : j ≠ e.port)
    {w₁ w₂ : Tree P} (heq : Equiv L w₁ w₂)
    (hw₁ : Partner L A u v e j w₁) : Partner L A u v e j w₂ :=
  Classical.byContradiction fun hnot => by
    have hdrop : ¬ Reveals L A u v e.op e.port (replace (replace e.rest j w₁) j w₂) := by
      rw [replace_overwrite]
      exact hnot
    have hne : ¬ Equiv L (replace e.rest j w₁ j) w₂ :=
      not_equiv_of_irreplaceable hjne hw₁ hdrop
    rw [replace_self] at hne
    exact hne heq

/-- Any `EssentialSeparation` at layer `n → n + 1` yields an existentially chosen
separating partner `t` at port `j` (not necessarily identical to `e.rest j`), witnessed
by a `Spine` at layer `n + 1` and an `(n + 2)`-level `OriginPath` back to `Stock L 0`. -/
theorem essentialSeparation_originPath
    {L : Tree P → Prop} (hL : Hereditary L) (hf : FinitePorts P)
    {n : Nat} {x y : Tree P} {c : List (Frame P)} {e : Frame P} {j : P e.op}
    (hsep : EssentialSeparation L (Stock L n) (Stock L (n + 1)) x y c e j) :
    ∃ (t : Tree P) (f : Nat → Tree P),
      Spine L (n + 1) (Partner L (Stock L n) (plug c x) (plug c y) e j) t ∧
      OriginPath L (Partner L (Stock L n) (plug c x) (plug c y) e j) (n + 1) t f := by
  let G : Tree P → Prop := Partner L (Stock L n) (plug c x) (plug c y) e j
  have hl : ∀ w, G w → L w :=
    fun _ hw => partner_live hL hsep.portNe hw
  have hs : ∀ v w, Equiv L v w → G v → G w :=
    fun _ _ heq hv => partner_respects_equiv hsep.portNe heq hv
  have hex : ∃ t, Stock L (n + 1) t ∧ G t := by
    refine ⟨e.rest j, hsep.portInB, ?_⟩
    change Reveals L (Stock L n) (plug c x) (plug c y) e.op e.port (replace e.rest j (e.rest j))
    rw [replace_noop]
    exact hsep.reveals
  have hear : ∀ w, EarlierStock L (n + 1) w → ¬ G w :=
    fun w hw => hsep.portIrreplaceable w ((earlierStock_succ L n w).mp hw)
  rcases exists_spine hL hf hl hex hear with ⟨t, hspine⟩
  rcases exists_originPath_of_spine hspine hL hl hs with ⟨f, hpath⟩
  exact ⟨t, f, hspine, hpath⟩

/-- Full witness tracing the earliest layer separation of `x` and `y` back to `Stock L 0`:
`n → n + 1` is the earliest separating layer transition, `(c, e, j)` is an
`EssentialSeparation`, and `t = f (n + 1)` is an existentially chosen separating partner
at port `j` (not necessarily equal to `e.rest j`) backed by a `Spine` and an `(n + 2)`-level
`OriginPath` for `Partner L (Stock L n) (plug c x) (plug c y) e j`. -/
structure SeparationOrigin (L : Tree P → Prop) (x y : Tree P)
    (n : Nat) (c : List (Frame P)) (e : Frame P) (j : P e.op)
    (t : Tree P) (f : Nat → Tree P) : Prop where
  sameUpTo : ∀ m, m ≤ n → SameWith L (Stock L m) x y
  sepAtNext : ¬ SameWith L (Stock L (n + 1)) x y
  essential : EssentialSeparation L (Stock L n) (Stock L (n + 1)) x y c e j
  spine : Spine L (n + 1) (Partner L (Stock L n) (plug c x) (plug c y) e j) t
  path : OriginPath L (Partner L (Stock L n) (plug c x) (plug c y) e j) (n + 1) t f

theorem SeparationOrigin.partnerAtTop {L : Tree P → Prop} {x y : Tree P}
    {n : Nat} {c : List (Frame P)} {e : Frame P} {j : P e.op}
    {t : Tree P} {f : Nat → Tree P}
    (h : SeparationOrigin L x y n c e j t f) :
    Partner L (Stock L n) (plug c x) (plug c y) e j (f (n + 1)) := by
  rw [h.path.top]
  exact h.path.holds

/-- Replacing any level `f k` (`k ≤ n + 1`) along the `OriginPath` at its `StepChain`
cut `d` inside `t` by any earlier-layer material causes all `Stock L n`-only continuations
of `plug c x` and `plug c y` through `e` (with `plug d w` at port `j`) to collapse back
to agreement. -/
theorem SeparationOrigin.cutCollapses {L : Tree P → Prop} {x y : Tree P}
    {n : Nat} {c : List (Frame P)} {e : Frame P} {j : P e.op}
    {t : Tree P} {f : Nat → Tree P}
    (h : SeparationOrigin L x y n c e j t f) {k : Nat} (hk : k ≤ n + 1) :
    ∃ d : List (Frame P),
      StepChain L f k (n + 1) d ∧
      plug d (f k) = t ∧
      ∀ w, EarlierStock L k w →
        SameWith L (Stock L n)
          (.node e.op (replace (replace e.rest j (plug d w)) e.port (plug c x)))
          (.node e.op (replace (replace e.rest j (plug d w)) e.port (plug c y))) := by
  rcases h.path.cutAt k hk with ⟨d, hd, hcut⟩
  exact ⟨d, hd, hd.plug_eq.trans h.path.top, fun w hw =>
    sameWith_of_not_partner (hcut w hw)⟩

/-- Main corollary: under `Hereditary L` and `FinitePorts P`, whenever `x` and `y` agree
on zero-input stock (`Stock L 0`) yet are not contextually equivalent, the earliest
separating layer transition `n → n + 1` admits an `EssentialSeparation` `(c, e, j)` and
an existentially chosen separating partner `t = f (n + 1)` at port `j` traced all the way
back to `Stock L 0` via a `Spine` and an `(n + 2)`-level `OriginPath`. -/
theorem earliest_separation_origin
    {L : Tree P → Prop} (hL : Hereditary L) (hf : FinitePorts P)
    {x y : Tree P} (h0 : SameWith L (Stock L 0) x y) (hne : ¬ Equiv L x y) :
    ∃ (n : Nat) (c : List (Frame P)) (e : Frame P) (j : P e.op)
      (t : Tree P) (f : Nat → Tree P),
      SeparationOrigin L x y n c e j t f := by
  rcases earliest_layer_transition hL hf h0 hne with ⟨n, hle, hn1⟩
  rcases first_irreplaceable_separation hL hf (fun _ ht => stock_step ht)
      (hle n Nat.le.refl) hn1 with ⟨c, e, j, hsep⟩
  rcases essentialSeparation_originPath hL hf hsep with ⟨t, f, hspine, hpath⟩
  exact ⟨n, c, e, j, t, f,
    { sameUpTo := hle
      sepAtNext := hn1
      essential := hsep
      spine := hspine
      path := hpath }⟩

end

end Intrinsic.Formation
