import LaterChoice
import Dao.Core.Continuation
import Mathlib.Data.Set.Finite.Basic

/-!
A practice is feasible when its mark matches the reference. Allow every
profile of marks, arbitrary later restrictions on practices and arbitrary
alphabets. Each field, including the reference, has its own fixed encoder.
What must the resulting record distinguish for a choice, an accurate report
or a direct comparison? Which distinctions matter again after new readings?
-/
namespace Reference

open LaterChoice

variable {A X Y : Type}

def read (f : A → X → Y) (g : X → Y) (s : (A → X) × X) : (A → Y) × Y :=
  (fun a => f a (s.1 a), g s.2)

def ok (s : (A → X) × X) (a : A) : Prop := s.1 a = s.2

def confused (f : A → X → Y) (r : X) (a : A) : Prop := ∃ x, x ≠ r ∧ f a x = f a r

/-- Two states sharing a reading cannot each make one of `{a, b}` feasible while
disallowing the other under `CanAdapt`. Permitting just `a` and `b` forces
a single chosen action to work in both states. -/
private theorem noCross {f : A → X → Y} {g : X → Y}
    (h : CanAdapt (read f g) ok) {s t : (A → X) × X} {a b : A}
    (hst : read f g s = read f g t)
    (hsa : ok s a) (hta : ¬ ok t a) (htb : ok t b) (hsb : ¬ ok s b) : False := by
  obtain ⟨ρ, hρ⟩ := h (fun c => c = a ∨ c = b)
  have hs := hρ s ⟨a, Or.inl rfl, hsa⟩
  have ht := hρ t ⟨b, Or.inr rfl, htb⟩
  rw [← hst] at ht
  rcases hs.1 with hc | hc
  · exact hta (hc ▸ ht.2)
  · exact hsb (hc ▸ hs.2)

/-- For a nontrivial action type, adapting to arbitrary action withdrawals holds
iff `g` is injective and at most one field is confused at any reference `r`. -/
theorem adaptIff [Nontrivial A] (f : A → X → Y) (g : X → Y) :
    CanAdapt (read f g) ok ↔ Function.Injective g ∧
      ∀ r a b, confused f r a → confused f r b → a = b := by
  constructor
  · intro h
    classical
    refine ⟨?_, ?_⟩
    · -- Any `g`-collision yields crossed witnesses on a two-value profile.
      intro x y hxy
      by_contra hne
      obtain ⟨a, b, hab⟩ := exists_pair_ne A
      let p : A → X := fun c => if c = a then x else y
      refine noCross h (s := (p, x)) (t := (p, y)) (a := a) (b := b)
        (Prod.ext rfl hxy) ?_ ?_ ?_ ?_
      · simp [ok, p]
      · simp [ok, p, hne]
      · simp [ok, p, hab.symm]
      · simp [ok, p, hab.symm, Ne.symm hne]
    · -- Two distinct fields confused at `r` yield crossed witnesses differing
      -- only at those two fields.
      intro r a b ⟨x, hxr, hfx⟩ ⟨y, hyr, hfy⟩
      by_contra hab
      let p : A → X := fun c => if c = b then y else r
      let q : A → X := fun c => if c = a then x else r
      have hRead : read f g (p, r) = read f g (q, r) := by
        refine Prod.ext (funext fun c => ?_) rfl
        by_cases hca : c = a
        · subst hca
          simp [read, p, q, hab, hfx.symm]
        · by_cases hcb : c = b
          · subst hcb
            simp [read, p, q, hca, hfy]
          · simp [read, p, q, hca, hcb]
      refine noCross h (s := (p, r)) (t := (q, r)) (a := a) (b := b) hRead ?_ ?_ ?_ ?_
      · simp [ok, p, hab]
      · simp [ok, q, hxr]
      · simp [ok, q, Ne.symm hab]
      · simp [ok, p, hyr]
  · rintro ⟨hg, hConf⟩
    refine (adaptIffLeast (read f g) ok).mpr fun m U ⟨s₀, hs₀⟩ hSame => ?_
    -- By injectivity of `g`, every state in `U` has the same reference `s₀.2`.
    have hRef : ∀ s, U s → s.2 = s₀.2 := fun s hs =>
      hg (congrArg Prod.snd ((hSame s hs).trans (hSame s₀ hs₀).symm))
    -- Any action feasible in one state of `U` and lost in another is confused at `s₀.2`.
    have hLost : ∀ {s t a}, U s → U t → ok s a → ¬ ok t a → confused f s₀.2 a := by
      intro s t a hs ht hsa hta
      have hsr : s.2 = s₀.2 := hRef s hs
      have htr : t.2 = s₀.2 := hRef t ht
      refine ⟨t.1 a, htr ▸ hta, ?_⟩
      have hEq : f a (t.1 a) = f a (s.1 a) :=
        congrFun (congrArg Prod.fst ((hSame t ht).trans (hSame s hs).symm)) a
      exact hEq.trans (congrArg (f a) (Eq.trans hsa hsr))
    by_cases hLoss : ∃ t, U t ∧ ∃ a, ok s₀ a ∧ ¬ ok t a
    · -- If some action `a` of `s₀` is lost at `t`, then `a` is the unique field
      -- confused at `s₀.2`, so no action feasible at `t` can be lost anywhere in `U`.
      obtain ⟨t, ht, a, hs₀a, hta⟩ := hLoss
      have hca : confused f s₀.2 a := hLost hs₀ ht hs₀a hta
      refine ⟨t, ht, fun u hu b htb => Classical.byContradiction fun hub => ?_⟩
      have hcb : confused f s₀.2 b := hLost ht hu htb hub
      exact hta (hConf s₀.2 a b hca hcb ▸ htb)
    · -- Otherwise every action feasible at `s₀` remains feasible across `U`.
      refine ⟨s₀, hs₀, fun t ht a hs₀a => Classical.byContradiction fun hta => ?_⟩
      exact hLoss ⟨t, ht, a, hs₀a, hta⟩

/-- For a nonempty action type, reporting either a permitted feasible action or
impossibility holds iff `g` and every field encoder `f a` are injective. -/
theorem reportIff [Nonempty A] (f : A → X → Y) (g : X → Y) :
    CanReport (read f g) ok ↔ Function.Injective g ∧ ∀ a, Function.Injective (f a) := by
  refine (reportIffEqual (read f g) ok).trans ⟨?_, ?_⟩
  · intro h
    refine ⟨?_, ?_⟩
    · intro x y hxy
      obtain ⟨a⟩ := ‹Nonempty A›
      exact (h (fun _ => x, x) (fun _ => x, y) (Prod.ext rfl hxy) a).mp rfl
    · classical
      intro a x y hxy
      let p : A → X := fun c => if c = a then x else y
      have hRead : read f g (p, y) = read f g (fun _ => y, y) := by
        refine Prod.ext (funext fun c => ?_) rfl
        by_cases hca : c = a
        · subst hca
          simp [read, p, hxy]
        · simp [read, p, hca]
      have hok : ok (p, y) a := (h (p, y) (fun _ => y, y) hRead a).mpr rfl
      simpa [ok, p] using hok
  · rintro ⟨hg, hf⟩ s t hst a
    have hRef : s.2 = t.2 := hg (congrArg Prod.snd hst)
    have hVal : s.1 a = t.1 a := hf a (congrFun (congrArg Prod.fst hst) a)
    rw [ok, ok, hVal, hRef]

/-- For a nonempty action type, literal equality of observed field and reference
readings matches `ok` iff `g` is injective and every field encoder equals `g`. -/
theorem literalIff [Nonempty A] (f : A → X → Y) (g : X → Y) :
    (∀ s a, (read f g s).1 a = (read f g s).2 ↔ ok s a) ↔
      Function.Injective g ∧ ∀ a, f a = g := by
  constructor
  · intro h
    have hfg : ∀ a, f a = g := fun a => funext fun x => (h (fun _ => x, x) a).mpr rfl
    refine ⟨?_, hfg⟩
    intro x y hxy
    obtain ⟨a⟩ := ‹Nonempty A›
    exact (h (fun _ => x, y) a).mp ((congrFun (hfg a) x).trans hxy)
  · rintro ⟨hg, hfg⟩ s a
    dsimp only [read, ok]
    rw [hfg a]
    exact ⟨fun h => hg h, congrArg g⟩

/-! ### What must survive independent updates? -/

open Dao.Core.Continuation

def answers (a : A) (s : (A → X) × X) : Prop := ok s a

def step [DecidableEq A] (raw : A → X → Prop) (ref : X → Prop) (s : (A → X) × X) :
    {ax : A × X // raw ax.1 ax.2} ⊕ {x : X // ref x} → (A → X) × X
  | .inl p => ((fun a => if a = p.val.1 then p.val.2 else s.1 a), s.2)
  | .inr p => (s.1,p.val)

/-- Two states agree after every sequence of allowed overwrites iff they agree on
current answers, on testing allowed field values against the reference, and on
testing current field values against allowed reference values. -/
theorem sameIff [DecidableEq A] (raw : A → X → Prop) (ref : X → Prop) (s t : (A → X) × X) :
    Same (step raw ref) answers s t ↔
    (∀ a, answers a s ↔ answers a t) ∧
    (∀ a x, raw a x → (x = s.2 ↔ x = t.2)) ∧
    (∀ a x, ref x → (s.1 a = x ↔ t.1 a = x)) := by
  constructor
  · intro h
    refine ⟨sameNow h, ?_, ?_⟩
    · intro a x hax
      simpa [answers, ok, step] using sameNow (sameStep h (.inl ⟨(a, x), hax⟩)) a
    · intro a x hx
      exact sameNow (sameStep h (.inr ⟨x, hx⟩)) a
  · refine sameOfClosed
      (fun u v =>
        (∀ a, answers a u ↔ answers a v) ∧
        (∀ a x, raw a x → (x = u.2 ↔ x = v.2)) ∧
        (∀ a x, ref x → (u.1 a = x ↔ v.1 a = x)))
      (fun _ _ h => h.1) ?_ s t
    rintro u v ⟨hNow, hRaw, hRef⟩ (⟨⟨b, y⟩, hby⟩ | ⟨y, hy⟩)
    · refine ⟨?_, hRaw, ?_⟩
      · intro a
        by_cases hab : a = b
        · subst hab
          simpa [answers, ok, step] using hRaw a y hby
        · simpa [answers, ok, step, hab] using hNow a
      · intro a x hx
        by_cases hab : a = b
        · subst hab
          simp [step]
        · simpa [step, hab] using hRef a x hx
    · refine ⟨?_, ?_, hRef⟩
      · intro a
        exact hRef a y hy
      · intro _ _ _
        exact Iff.rfl

/-- Allowing every field overwrite while forbidding reference overwrites preserves
continuation equivalence iff current answers match and the references coincide. -/
theorem newSamples [DecidableEq A] [Nonempty A] (s t : (A → X) × X) :
    Same (step (fun _ _ => True) (fun _ => False)) answers s t ↔
    (∀ a, answers a s ↔ answers a t) ∧ s.2 = t.2 := by
  refine (sameIff (fun _ _ => True) (fun _ => False) s t).trans ⟨?_, ?_⟩
  · rintro ⟨hNow, hRaw, _⟩
    obtain ⟨a⟩ := ‹Nonempty A›
    exact ⟨hNow, (hRaw a s.2 trivial).mp rfl⟩
  · rintro ⟨hNow, hRef⟩
    refine ⟨hNow, ?_, fun _ _ h => False.elim h⟩
    intro _ x _
    rw [hRef]

/-- Allowing every field overwrite and every reference overwrite makes continuation
equivalence coincide with state equality. -/
theorem replaceBoth [DecidableEq A] [Nonempty A] (s t : (A → X) × X) :
    Same (step (fun _ _ => True) (fun _ => True)) answers s t ↔ s = t := by
  refine (sameIff (fun _ _ => True) (fun _ => True) s t).trans ⟨?_, ?_⟩
  · rintro ⟨_, hRaw, hRef⟩
    obtain ⟨a₀⟩ := ‹Nonempty A›
    exact Prod.ext
      (funext fun a => (hRef a (t.1 a) trivial).mpr rfl)
      ((hRaw a₀ s.2 trivial).mp rfl)
  · rintro rfl
    exact ⟨fun _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

/-! ### What do actual comparisons establish about unseen marks? -/

/-- Candidate references `r` and `s` agree on a set of marks `xs` when they yield
the same equality answers on every mark in `xs`. -/
def agree (xs : Set X) (r s : X) : Prop := ∀ x ∈ xs, (x = r ↔ x = s)

/-- Answers on `seen` settle answers on `ask` at actual reference `r` when every
candidate reference agreeing with `r` on `seen` also agrees with `r` on `ask`. -/
def settled (seen ask : Set X) (r : X) : Prop := ∀ s, agree seen r s → agree ask r s

private theorem unseenAgree {seen : Set X} {r s : X} (hr : r ∉ seen) (hs : s ∉ seen) :
    agree seen r s := fun _ hx =>
  ⟨fun h => False.elim (hr (h ▸ hx)), fun h => False.elim (hs (h ▸ hx))⟩

/-- Answers on `seen` settle `ask` at `r` iff `r` itself has been seen, `ask` is
already contained in `seen`, or `r` is the unique unseen element of `X`. -/
theorem settledIff (seen ask : Set X) (r : X) :
    settled seen ask r ↔ r ∈ seen ∨ ask ⊆ seen ∨ ∀ x, x ∉ seen → x = r := by
  constructor
  · intro h
    by_cases hr : r ∈ seen
    · exact Or.inl hr
    · by_cases hsub : ask ⊆ seen
      · exact Or.inr (Or.inl hsub)
      · refine Or.inr (Or.inr fun x hx => ?_)
        obtain ⟨y, hyAsk, hySeen⟩ := Set.not_subset.mp hsub
        have hyr : y = r := (h y (unseenAgree hr hySeen) y hyAsk).mpr rfl
        have hyx : y = x := (h x (unseenAgree hr hx) y hyAsk).mp hyr
        exact hyx.symm.trans hyr
  · rintro (hr | hsub | huniq) s hs
    · have hrs : r = s := (hs r hr).mp rfl
      subst hrs
      exact fun _ _ => Iff.rfl
    · exact fun x hx => hs x (hsub hx)
    · have hrs : r = s := by
        by_cases hsm : s ∈ seen
        · exact ((hs s hsm).mpr rfl).symm
        · exact (huniq s hsm).symm
      subst hrs
      exact fun _ _ => Iff.rfl

/-- Over an infinite alphabet, finitely many seen marks settle all future queries
iff the actual reference `r` is already among the seen marks. -/
theorem finiteOnInfinite [Infinite X] {seen : Set X} (h : seen.Finite) (r : X) :
    settled seen Set.univ r ↔ r ∈ seen := by
  refine (settledIff seen Set.univ r).trans ⟨?_, Or.inl⟩
  rintro (hr | hrest)
  · exact hr
  · obtain ⟨x, hx⟩ := (h.insert r).exists_notMem
    have hxr : x ≠ r := fun hEq => hx (Set.mem_insert_iff.mpr (Or.inl hEq))
    have hxs : x ∉ seen := fun hMem => hx (Set.mem_insert_of_mem r hMem)
    rcases hrest with hsub | huniq
    · exact False.elim (hxs (hsub (Set.mem_univ x)))
    · exact False.elim (hxr (huniq x hxs))

/-- For a two-element (`Bool`) alphabet, seeing a single mark always settles the
entire alphabet. -/
theorem oneBit (x r : Bool) : settled {x} Set.univ r := by
  intro s hs
  have hrs : r = s := by
    have hx := hs x (Set.mem_singleton x)
    cases x <;> cases r <;> cases s
    all_goals first | rfl | exact hx.mp rfl | exact (hx.mpr rfl).symm
  subst hrs
  exact fun _ _ => Iff.rfl

/-- When every current field value `v a` lies in `seen`, `settled seen ask r` is
equivalent to continuation equivalence under field overwrites drawn from `ask`
(with no reference overwrites) for every candidate reference agreeing on `seen`. -/
theorem toLater [Nonempty A] [DecidableEq A] (seen ask : Set X) (r : X) (v : A → X)
    (hv : ∀ a, v a ∈ seen) :
    settled seen ask r ↔ ∀ s, agree seen r s →
      Same (step (fun _ x => x ∈ ask) (fun _ => False)) answers (v, r) (v, s) := by
  constructor
  · intro h s hs
    exact (sameIff (fun _ x => x ∈ ask) (fun _ => False) (v, r) (v, s)).mpr
      ⟨fun a => hs (v a) (hv a), fun _ x hx => h s hs x hx, fun _ _ hf => False.elim hf⟩
  · intro h s hs x hx
    obtain ⟨a₀⟩ := ‹Nonempty A›
    exact ((sameIff (fun _ x => x ∈ ask) (fun _ => False) (v, r) (v, s)).mp (h s hs)).2.1
      a₀ x hx

/-! ### Reading a finite log without enumerating the alphabet -/

variable [DecidableEq X]

/-- Pair each mark in `xs` with its equality check against the reference `r`. -/
def records (r : X) (xs : List X) := xs.map fun x => (x, decide (x = r))

/-- Answer a query `y` from a log of `(mark, equalsReference)` pairs without
access to the reference or enumeration of `X`. -/
def answer (y : X) : List (X × Bool) → Option Bool
  | [] => none
  | (x, yes) :: tail => if yes then some (decide (y = x)) else if y = x then some false else answer y tail

/-- On the recorded log for reference `r`, `answer` returns `some (decide (y = r))`
precisely when either the reference `r` or the query `y` occurred in `xs`, and
`none` otherwise. -/
theorem learned (xs : List X) (r y : X) :
    answer y (records r xs) = if r ∈ xs ∨ y ∈ xs then some (decide (y = r)) else none := by
  induction xs with
  | nil =>
    simp [records, answer]
  | cons x tail ih =>
    change (if decide (x = r) then some (decide (y = x))
      else if y = x then some false else answer y (records r tail)) = _
    by_cases hxr : x = r
    · subst hxr
      simp
    · by_cases hyx : y = x
      · subst hyx
        simp [hxr]
      · simp [hxr, Ne.symm hxr, hyx, ih]

/-- Adjoining a fresh possible reference `none` via `Option.some : X → Option X`,
the executable rule produces an answer on `y` iff the recorded marks settle the
query `{some y}` at `some r` in `Option X`. -/
theorem survivesNewMark (xs : List X) (r y : X) :
    (answer y (records r xs)).isSome = true ↔
      settled (some '' {x : X | x ∈ xs}) {some y} (some r) := by
  rw [learned, settledIff]
  have hnone : (none : Option X) ∉ some '' {x : X | x ∈ xs} := by
    rintro ⟨_, _, h⟩
    cases h
  constructor
  · intro h
    by_cases hmem : r ∈ xs ∨ y ∈ xs
    · rcases hmem with hr | hy
      · exact Or.inl ⟨r, hr, rfl⟩
      · exact Or.inr (Or.inl (Set.singleton_subset_iff.mpr ⟨y, hy, rfl⟩))
    · simp [hmem] at h
  · rintro (⟨x, hx, hxr⟩ | hsub | huniq)
    · cases hxr
      have hr : r ∈ xs := hx
      simp [hr]
    · obtain ⟨x, hx, hxy⟩ := Set.singleton_subset_iff.mp hsub
      cases hxy
      have hy : y ∈ xs := hx
      simp [hy]
    · cases huniq none hnone

#print axioms adaptIff
#print axioms reportIff
#print axioms literalIff
#print axioms sameIff
#print axioms newSamples
#print axioms replaceBoth
#print axioms settledIff
#print axioms finiteOnInfinite
#print axioms oneBit
#print axioms toLater
#print axioms learned
#print axioms survivesNewMark

end Reference
