set_option autoImplicit false

namespace Intrinsic

universe u

/-- A predicate with a finite witness list (used solely as a finite-set witness, not an execution trace). -/
def FinitePred {α : Type u} (p : α → Prop) : Prop :=
  ∃ xs : List α, ∀ x, p x → x ∈ xs

theorem FinitePred.subset {α : Type u} {p q : α → Prop}
    (hq : FinitePred q) (hpq : ∀ x, p x → q x) : FinitePred p :=
  let ⟨xs, hxs⟩ := hq
  ⟨xs, fun x hx => hxs x (hpq x hx)⟩

private theorem exists_minimal_in_list {α : Type u} {p : α → Prop} (lt : α → α → Prop)
    (hirr : ∀ a, ¬ lt a a) (htrans : ∀ {a b c}, lt a b → lt b c → lt a c) :
    ∀ xs : List α, (∃ a, p a ∧ a ∈ xs) →
      ∃ m, p m ∧ m ∈ xs ∧ ∀ y, p y → y ∈ xs → ¬ lt y m
  | [], ⟨_, _, ha⟩ => nomatch ha
  | x :: tl, ⟨a, hpa, ha⟩ => by
    by_cases htl : ∃ b, p b ∧ b ∈ tl
    · rcases exists_minimal_in_list lt hirr htrans tl htl with ⟨m, hpm, hmtl, hmin⟩
      by_cases hxm : p x ∧ lt x m
      · refine ⟨x, hxm.1, List.Mem.head tl, fun y hpy hy => ?_⟩
        cases hy with
        | head => exact hirr x
        | tail _ hytl => exact fun hyx => hmin y hpy hytl (htrans hyx hxm.2)
      · refine ⟨m, hpm, List.Mem.tail x hmtl, fun y hpy hy => ?_⟩
        cases hy with
        | head => exact fun hlt => hxm ⟨hpy, hlt⟩
        | tail _ hytl => exact hmin y hpy hytl
    · cases ha with
      | head =>
        refine ⟨x, hpa, List.Mem.head tl, fun y hpy hy => ?_⟩
        cases hy with
        | head => exact hirr x
        | tail _ hytl => exact absurd ⟨y, hpy, hytl⟩ htl
      | tail _ hatl => exact absurd ⟨a, hpa, hatl⟩ htl

/-- Every nonempty finite predicate admits a minimal element under any strict partial order. -/
theorem FinitePred.exists_minimal {α : Type u} {p : α → Prop}
    (hfin : FinitePred p) (lt : α → α → Prop) (hne : ∃ a, p a)
    (hirr : ∀ a, ¬ lt a a) (htrans : ∀ {a b c}, lt a b → lt b c → lt a c) :
    ∃ m, p m ∧ ∀ y, p y → ¬ lt y m := by
  rcases hfin with ⟨xs, hxs⟩
  rcases hne with ⟨a, hpa⟩
  rcases exists_minimal_in_list lt hirr htrans xs ⟨a, hpa, hxs a hpa⟩ with ⟨m, hpm, _, hmin⟩
  exact ⟨m, hpm, fun y hpy => hmin y hpy (hxs y hpy)⟩

/-- Every nonempty finite predicate admits a maximal element under any strict partial order. -/
theorem FinitePred.exists_maximal {α : Type u} {p : α → Prop}
    (hfin : FinitePred p) (lt : α → α → Prop) (hne : ∃ a, p a)
    (hirr : ∀ a, ¬ lt a a) (htrans : ∀ {a b c}, lt a b → lt b c → lt a c) :
    ∃ m, p m ∧ ∀ y, p y → ¬ lt m y :=
  hfin.exists_minimal (fun a b => lt b a) hne hirr (fun h1 h2 => htrans h2 h1)

private theorem finitePred_of_separating {ι α : Type u} {p : α → Prop}
    (xs : List ι) (f : ι → α → Prop)
    (hsep : ∀ u v, p u → p v → (∀ i, i ∈ xs → (f i u ↔ f i v)) → u = v) :
    FinitePred p := by
  induction xs generalizing p with
  | nil =>
    by_cases hne : ∃ a, p a
    · rcases hne with ⟨a, hpa⟩
      exact ⟨[a], fun x hpx => hsep x a hpx hpa (fun _ h => nomatch h) ▸ List.Mem.head []⟩
    · exact ⟨[], fun x hpx => absurd ⟨x, hpx⟩ hne⟩
  | cons i tl ih =>
    have h1 : FinitePred (fun a => p a ∧ f i a) := by
      apply ih
      intro u v hu hv htl
      refine hsep u v hu.1 hv.1 fun k hk => ?_
      cases hk with
      | head => exact ⟨fun _ => hv.2, fun _ => hu.2⟩
      | tail _ hktl => exact htl k hktl
    have h2 : FinitePred (fun a => p a ∧ ¬ f i a) := by
      apply ih
      intro u v hu hv htl
      refine hsep u v hu.1 hv.1 fun k hk => ?_
      cases hk with
      | head => exact ⟨fun h => absurd h hu.2, fun h => absurd h hv.2⟩
      | tail _ hktl => exact htl k hktl
    rcases h1 with ⟨ys₁, hys₁⟩
    rcases h2 with ⟨ys₂, hys₂⟩
    refine ⟨ys₁ ++ ys₂, fun a hpa => ?_⟩
    by_cases hfa : f i a
    · exact List.mem_append.mpr (Or.inl (hys₁ a ⟨hpa, hfa⟩))
    · exact List.mem_append.mpr (Or.inr (hys₂ a ⟨hpa, hfa⟩))

/-- An unlabeled one-step transition system with a designated root state. -/
structure System (S : Type u) where
  root : S
  step : S → S → Prop

namespace System

/-- Reflexive-transitive closure of the one-step relation `D.step`. -/
inductive Reach {S : Type u} (D : System S) : S → S → Prop where
  | refl (x : S) : Reach D x x
  | tail {x y z : S} : Reach D x y → D.step y z → Reach D x z

theorem Reach.trans {S : Type u} {D : System S} {x y z : S}
    (hxy : D.Reach x y) (hyz : D.Reach y z) : D.Reach x z := by
  induction hyz with
  | refl => exact hxy
  | tail _ hstep ih => exact Reach.tail ih hstep

theorem Reach.ofStep {S : Type u} {D : System S} {x y : S}
    (h : D.step x y) : D.Reach x y :=
  Reach.tail (Reach.refl x) h

/-- Two states admit a common reachable upper bound. -/
def Bounded {S : Type u} (D : System S) (x y : S) : Prop :=
  ∃ z, D.Reach x z ∧ D.Reach y z

/-- `z` is the least upper bound of `x` and `y` under `D.Reach`. -/
def Join {S : Type u} (D : System S) (x y z : S) : Prop :=
  D.Reach x z ∧ D.Reach y z ∧ ∀ u, D.Reach x u → D.Reach y u → D.Reach z u

/-- Symmetry of the least upper bound relation. -/
theorem Join.symm {S : Type u} {D : System S} {x y z : S}
    (hj : D.Join x y z) : D.Join y x z :=
  ⟨hj.2.1, hj.1, fun u hyu hxu => hj.2.2 u hxu hyu⟩

/-- `y` strictly covers `x` under `D.Reach`. -/
def Cover {S : Type u} (D : System S) (x y : S) : Prop :=
  D.Reach x y ∧ x ≠ y ∧ ∀ z, D.Reach x z → D.Reach z y → z = x ∨ z = y

/-- Every cover relation is realized by an actual one-step transition (without requiring `Laws`). -/
theorem Cover.step {S : Type u} {D : System S} {x y : S} (h : D.Cover x y) : D.step x y := by
  rcases h with ⟨hxy, hne, hmid⟩
  induction hxy with
  | refl => exact absurd rfl hne
  | tail hxz hzy ih =>
    rcases hmid _ hxz (Reach.ofStep hzy) with rfl | rfl
    · exact hzy
    · exact ih hne hmid

/-- Every pair of states has a common upper bound. -/
def Directed {S : Type u} (D : System S) : Prop :=
  ∀ x y, D.Bounded x y

/-- Intrinsic order-theoretic laws characterizing finite-configuration single-event systems. -/
structure Laws {S : Type u} (D : System S) : Prop where
  rooted : ∀ x, D.Reach D.root x
  antisymm : ∀ {x y}, D.Reach x y → D.Reach y x → x = y
  joins : ∀ {x y}, D.Bounded x y → ∃ z, D.Join x y z
  refine : ∀ {x y z w}, D.Join x y z → D.Reach w z →
    ∃ a b, D.Reach a x ∧ D.Reach b y ∧ D.Join a b w
  atomic : ∀ {x y}, D.step x y → D.Cover x y

/-- Join-irreducible non-root state: intrinsic candidate for an event. -/
def Irr {S : Type u} (D : System S) (p : S) : Prop :=
  p ≠ D.root ∧ ∀ a b, D.Join a b p → p = a ∨ p = b

/-- Intrinsic events recovered as join-irreducible non-root states. -/
def Event {S : Type u} (D : System S) : Type u :=
  { p : S // D.Irr p }

/-- Event `e` has occurred by (is present at) state `x`. -/
def Present {S : Type u} (D : System S) (x : S) (e : D.Event) : Prop :=
  D.Reach e.val x

namespace Laws

/-- No one-step transition can return to its source by any finite sequence of steps. -/
theorem no_return {S : Type u} {D : System S} (h : D.Laws)
    {x y : S} (hxy : D.step x y) : ¬ D.Reach y x :=
  fun hyx => (h.atomic hxy).2.1 (h.antisymm (Reach.ofStep hxy) hyx)

/-- If `y ≰ z`, any one-step successor `u` of `z` lying above `y` is necessarily `y ∨ z`. -/
theorem join_of_step {S : Type u} {D : System S} (h : D.Laws)
    {y z u : S} (hnyz : ¬ D.Reach y z) (hyu : D.Reach y u) (hzu : D.step z u) :
    D.Join y z u := by
  rcases h.joins ⟨u, hyu, Reach.ofStep hzu⟩ with ⟨j, hj⟩
  rcases (h.atomic hzu).2.2 j hj.2.1 (hj.2.2 u hyu (Reach.ofStep hzu)) with rfl | rfl
  · exact absurd hj.1 hnyz
  · exact hj

/-- Every state has a finite past, derived from the intrinsic laws by induction from `D.root`. -/
theorem past {S : Type u} {D : System S} (h : D.Laws) (x : S) :
    FinitePred (fun y => D.Reach y x) := by
  induction h.rooted x with
  | refl =>
    exact ⟨[D.root], fun y hy => h.antisymm hy (h.rooted y) ▸ List.Mem.head []⟩
  | @tail a b _ hstep ih =>
    rcases ih with ⟨xs, hxs⟩
    have hle : ∀ u v, D.Reach u b → D.Reach v b → ¬ D.Reach v a →
        (∀ c, D.Reach c a → D.Reach c u → D.Reach c v) → D.Reach u v := by
      intro u v hub hvb hnva hsub
      rcases h.refine (h.join_of_step hnva hvb hstep).symm hub with ⟨c, d, hca, hdv, hcdu⟩
      exact hcdu.2.2 v (hsub c hca hcdu.1) hdv
    have hnew : FinitePred (fun u => D.Reach u b ∧ ¬ D.Reach u a) := by
      apply finitePred_of_separating xs (fun c u => D.Reach c u)
      intro u v hu hv heq
      exact h.antisymm
        (hle u v hu.1 hv.1 hv.2 fun c hca hcu => (heq c (hxs c hca)).mp hcu)
        (hle v u hv.1 hu.1 hu.2 fun c hca hcv => (heq c (hxs c hca)).mpr hcv)
    rcases hnew with ⟨ys, hys⟩
    refine ⟨xs ++ ys, fun u hub => ?_⟩
    by_cases hua : D.Reach u a
    · exact List.mem_append.mpr (Or.inl (hxs u hua))
    · exact List.mem_append.mpr (Or.inr (hys u ⟨hub, hua⟩))

/-- Strict reachability is transitive under `D.Laws`. -/
theorem strictTrans {S : Type u} {D : System S} (h : D.Laws) {a b c : S}
    (hab : D.Reach a b ∧ a ≠ b) (hbc : D.Reach b c ∧ b ≠ c) : D.Reach a c ∧ a ≠ c :=
  ⟨hab.1.trans hbc.1, fun hac => hab.2 (h.antisymm hab.1 (hac ▸ hbc.1))⟩

/-- Join-irreducibles are join-prime under `refine`. -/
theorem irr_join_iff {S : Type u} {D : System S} (h : D.Laws)
    {p x y z : S} (hp : D.Irr p) (hj : D.Join x y z) :
    D.Reach p z ↔ D.Reach p x ∨ D.Reach p y := by
  constructor
  · intro hpz
    rcases h.refine hj hpz with ⟨a, b, hax, hby, habp⟩
    rcases hp.2 a b habp with rfl | rfl
    · exact Or.inl hax
    · exact Or.inr hby
  · rintro (hpx | hpy)
    · exact hpx.trans hj.1
    · exact hpy.trans hj.2.1

/-- Reachability is completely determined by inclusion of present intrinsic events. -/
theorem reach_iff_present {S : Type u} {D : System S} (h : D.Laws) (x y : S) :
    D.Reach x y ↔ ∀ e : D.Event, D.Present x e → D.Present y e := by
  constructor
  · intro hxy e hex
    exact hex.trans hxy
  · intro hpres
    apply Classical.byContradiction
    intro hnxy
    have hfin : FinitePred (fun q => D.Reach q x ∧ ¬ D.Reach q y) :=
      (h.past x).subset (fun _ hq => hq.1)
    rcases hfin.exists_minimal (fun a b => D.Reach a b ∧ a ≠ b)
        ⟨x, Reach.refl x, hnxy⟩ (fun _ ha => ha.2 rfl) (fun hab hbc => h.strictTrans hab hbc) with
      ⟨p, ⟨hpx, hnpy⟩, hmin⟩
    have hpIrr : D.Irr p := by
      refine ⟨fun hpRoot => hnpy (hpRoot ▸ h.rooted y), fun a b habp => ?_⟩
      by_cases hpa : p = a
      · exact Or.inl hpa
      · by_cases hpb : p = b
        · exact Or.inr hpb
        · have hay : D.Reach a y := Classical.byContradiction fun hnay =>
            hmin a ⟨habp.1.trans hpx, hnay⟩ ⟨habp.1, fun hEq => hpa hEq.symm⟩
          have hby : D.Reach b y := Classical.byContradiction fun hnby =>
            hmin b ⟨habp.2.1.trans hpx, hnby⟩ ⟨habp.2.1, fun hEq => hpb hEq.symm⟩
          exact False.elim (hnpy (habp.2.2 y hay hby))
    exact hnpy (hpres ⟨p, hpIrr⟩ hpx)

/-- A state is join-irreducible iff it has a unique greatest strict predecessor. -/
theorem irr_iff_greatest_prior {S : Type u} {D : System S} (h : D.Laws) (p : S) :
    D.Irr p ↔ ∃ m, D.Reach m p ∧ m ≠ p ∧ ∀ t, D.Reach t p → t ≠ p → D.Reach t m := by
  constructor
  · intro hp
    have hfin : FinitePred (fun t => D.Reach t p ∧ t ≠ p) :=
      (h.past p).subset (fun _ ht => ht.1)
    have hne : ∃ t, D.Reach t p ∧ t ≠ p :=
      ⟨D.root, h.rooted p, fun hEq => hp.1 hEq.symm⟩
    rcases hfin.exists_maximal (fun a b => D.Reach a b ∧ a ≠ b)
        hne (fun _ ha => ha.2 rfl) (fun hab hbc => h.strictTrans hab hbc) with
      ⟨m, ⟨hmp, hmne⟩, hmax⟩
    refine ⟨m, hmp, hmne, fun t htp htne => ?_⟩
    rcases h.joins ⟨p, hmp, htp⟩ with ⟨z, hj⟩
    have hzp : D.Reach z p := hj.2.2 p hmp htp
    by_cases hzpEq : z = p
    · rcases hp.2 m t (hzpEq ▸ hj) with hEq | hEq
      · exact absurd hEq.symm hmne
      · exact absurd hEq.symm htne
    · have hmz : m = z := Classical.byContradiction fun hmzNe =>
        hmax z ⟨hzp, hzpEq⟩ ⟨hj.1, hmzNe⟩
      exact hmz ▸ hj.2.1
  · rintro ⟨m, hmp, hmne, hgreat⟩
    refine ⟨fun hpRoot => hmne (h.antisymm hmp (hpRoot ▸ h.rooted m)), fun a b habp => ?_⟩
    by_cases hpa : p = a
    · exact Or.inl hpa
    · by_cases hpb : p = b
      · exact Or.inr hpb
      · have ham : D.Reach a m := hgreat a habp.1 (fun hEq => hpa hEq.symm)
        have hbm : D.Reach b m := hgreat b habp.2.1 (fun hEq => hpb hEq.symm)
        exact absurd (h.antisymm hmp (habp.2.2 m ham hbm)) hmne

/-- Every intrinsic event has a greatest strict predecessor, reaching it by a single step. -/
theorem event_prior {S : Type u} {D : System S} (h : D.Laws) (e : D.Event) :
    ∃ m : S, D.step m e.val ∧ ∀ t, D.Reach t e.val → t ≠ e.val → D.Reach t m := by
  rcases (h.irr_iff_greatest_prior e.val).mp e.property with ⟨m, hme, hmne, hgreat⟩
  have hcov : D.Cover m e.val := by
    refine ⟨hme, hmne, fun z hmz hze => ?_⟩
    by_cases hEq : z = e.val
    · exact Or.inr hEq
    · exact Or.inl (h.antisymm (hgreat z hze hEq) hmz)
  exact ⟨m, hcov.step, hgreat⟩

end Laws

end System

end Intrinsic
