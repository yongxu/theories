import Assembly

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

/-- Pointwise single-coordinate update using classical equality on the index type. -/
noncomputable def replace {A B : Type u} (f : A → B) (i : A) (x : B) (j : A) : B :=
  open Classical in
  if j = i then x else f j

@[simp] theorem replace_self {A B : Type u} (f : A → B) (i : A) (x : B) :
    replace f i x i = x := by
  unfold replace
  exact if_pos rfl

theorem replace_other {A B : Type u} (f : A → B) {i j : A} (x : B) (h : j ≠ i) :
    replace f i x j = f j := by
  unfold replace
  exact if_neg h

/-- A single-hole tree context: a node `op`, a designated hole at `port`, and sibling
    subtrees given by `rest`. The entry `rest port` is always overwritten by `Frame.put`
    and never participates in the resulting tree. -/
structure Frame {S : Type u} (P : S → Type u) where
  op : S
  port : P op
  rest : P op → Tree P

section

variable {S : Type u} {P : S → Type u}

/-- Plug a subtree into the hole of a single frame, replacing `e.rest e.port`. -/
noncomputable def Frame.put (e : Frame P) (t : Tree P) : Tree P :=
  .node e.op (replace e.rest e.port t)

/-- Fill a path of single-hole frames from the hole outward to the root.
    The list records only the path from one hole to the root; each frame's `rest`
    may branch arbitrarily, so this does not presuppose any global linear time. -/
noncomputable def plug : List (Frame P) → Tree P → Tree P
  | [], t => t
  | e :: c, t => plug c (e.put t)

/-- Contextual equivalence: two trees agree on `L` in every single-hole path context. -/
def Equiv (L : Tree P → Prop) (x y : Tree P) : Prop :=
  ∀ c : List (Frame P), L (plug c x) ↔ L (plug c y)

/-- Congruence of `Equiv L` across all ports of every node simultaneously. -/
def Compositional (L : Tree P → Prop) : Prop :=
  ∀ (a : S) (f g : P a → Tree P),
    (∀ i, Equiv L (f i) (g i)) → Equiv L (.node a f) (.node a g)

theorem equiv_eqv (L : Tree P → Prop) : Equivalence (Equiv L) :=
  ⟨fun _ _ => Iff.rfl,
   fun h c => (h c).symm,
   fun hxy hyz c => (hxy c).trans (hyz c)⟩

theorem equiv_now {L : Tree P → Prop} {x y : Tree P} (h : Equiv L x y) : L x ↔ L y :=
  h []

theorem equiv_put {L : Tree P → Prop} {x y : Tree P} (h : Equiv L x y) (e : Frame P) :
    Equiv L (e.put x) (e.put y) :=
  fun c => h (e :: c)

theorem live_put {L : Tree P → Prop} (hL : Hereditary L) (e : Frame P) {x : Tree P}
    (hx : L (e.put x)) : L x :=
  replace_self e.rest e.port x ▸ hL hx e.port

theorem live_plug {L : Tree P → Prop} (hL : Hereditary L) (c : List (Frame P)) {x : Tree P}
    (hx : L (plug c x)) : L x := by
  induction c generalizing x with
  | nil => exact hx
  | cons e c ih => exact live_put hL e (ih hx)

theorem plug_append (b c : List (Frame P)) (x : Tree P) :
    plug (b ++ c) x = plug c (plug b x) := by
  induction b generalizing x with
  | nil => rfl
  | cons e b ih => exact ih (e.put x)

/-- Under a hereditary formation predicate, any two impossible trees are contextually
    equivalent, since no surrounding context can make an impossible subtree possible. -/
theorem equiv_of_not_live {L : Tree P → Prop} (hL : Hereditary L) {x y : Tree P}
    (hx : ¬ L x) (hy : ¬ L y) : Equiv L x y :=
  fun c =>
    ⟨fun h => False.elim (hx (live_plug hL c h)),
     fun h => False.elim (hy (live_plug hL c h))⟩

/-- Lift single-frame congruence of any reflexive, transitive relation `T` to simultaneous
    replacement over a finite list of ports covering every index where `f` and `g` differ. -/
theorem node_of_diff_list {T : Tree P → Tree P → Prop} (hr : ∀ t, T t t)
    (ht : ∀ x y z, T x y → T y z → T x z)
    (hp : ∀ x y, T x y → ∀ e : Frame P, T (e.put x) (e.put y))
    {a : S} {f g : P a → Tree P} (l : List (P a))
    (hdiff : ∀ i, i ∉ l → f i = g i) (heq : ∀ i, i ∈ l → T (f i) (g i)) :
    T (.node a f) (.node a g) := by
  induction l generalizing f with
  | nil =>
    have hfg : f = g := funext fun i => hdiff i (fun h => by cases h)
    rw [hfg]
    exact hr _
  | cons k ks ih =>
    have hnoop : replace f k (f k) = f := by
      funext i
      by_cases hi : i = k
      · rw [hi]
        exact replace_self f k (f k)
      · exact replace_other f (f k) hi
    have hstep : T (.node a f) (.node a (replace f k (g k))) := by
      have hput : T (.node a (replace f k (f k))) (.node a (replace f k (g k))) :=
        hp (f k) (g k) (heq k (List.Mem.head ks)) ⟨a, k, f⟩
      rw [hnoop] at hput
      exact hput
    have hrest : T (.node a (replace f k (g k))) (.node a g) := by
      apply ih
      · intro i hi
        by_cases hik : i = k
        · rw [hik]
          exact replace_self f k (g k)
        · rw [replace_other f (g k) hik]
          exact hdiff i (fun hmem => by
            cases hmem with
            | head => exact hik rfl
            | tail _ hks => exact hi hks)
      · intro i hi
        by_cases hik : i = k
        · rw [hik, replace_self]
          exact hr (g k)
        · rw [replace_other f (g k) hik]
          exact heq i (List.Mem.tail k hi)
    exact ht _ _ _ hstep hrest

/-- Lift single-port substitution to simultaneous substitution over a finite list of ports
    covering every index where `f` and `g` differ. No `Hereditary` assumption on `L` is needed. -/
theorem equiv_node_of_diff_list {L : Tree P → Prop} {a : S} {f g : P a → Tree P}
    (l : List (P a))
    (hdiff : ∀ i, i ∉ l → f i = g i)
    (heq : ∀ i, i ∈ l → Equiv L (f i) (g i)) :
    Equiv L (.node a f) (.node a g) :=
  node_of_diff_list ((equiv_eqv L).refl) (fun _ _ _ hxy hyz => (equiv_eqv L).trans hxy hyz)
    (fun _ _ h => equiv_put h) l hdiff heq

/-- If two input families differ on only finitely many ports and are equivalent at each port,
    then their nodes are equivalent. No `Hereditary` assumption on `L` is needed. -/
theorem equiv_node_of_finite_diff {L : Tree P → Prop} {a : S} {f g : P a → Tree P}
    (hfin : ∃ l : List (P a), ∀ i, i ∉ l → f i = g i)
    (heq : ∀ i, Equiv L (f i) (g i)) :
    Equiv L (.node a f) (.node a g) :=
  let ⟨l, hl⟩ := hfin
  equiv_node_of_diff_list l hl (fun i _ => heq i)

end

/-- Every node operator has a finite port list. -/
def FinitePorts {S : Type u} (P : S → Type u) : Prop :=
  ∀ a, ∃ l : List (P a), ∀ i : P a, i ∈ l

theorem compositional_of_finitePorts {S : Type u} {P : S → Type u} {L : Tree P → Prop}
    (hf : FinitePorts P) : Compositional L := by
  intro a f g heq
  rcases hf a with ⟨l, hl⟩
  exact equiv_node_of_finite_diff ⟨l, fun i hi => False.elim (hi (hl i))⟩ heq

end Intrinsic.Formation
