import Exchange

set_option autoImplicit false

namespace Intrinsic

universe u

namespace System

/-- Finite execution path in `D` witnessing step-by-step transitions from `x` to `t`. -/
inductive Path {S : Type u} (D : System S) : S → S → Type u where
  | nil (x : S) : Path D x x
  | cons {x z t : S} (hs : D.step x z) (tail : Path D z t) : Path D x t

/-- Number of one-step transitions in a finite path. -/
def Path.length {S : Type u} {D : System S} {x t : S} : D.Path x t → Nat
  | .nil _ => 0
  | .cons _ tail => tail.length + 1

/-- Concatenation of composable finite paths. -/
def Path.append {S : Type u} {D : System S} {x y t : S} :
    D.Path x y → D.Path y t → D.Path x t
  | .nil _, q => q
  | .cons hs tail, q => .cons hs (tail.append q)

/-- Concatenation adds path lengths. -/
theorem Path.length_append {S : Type u} {D : System S} {x y t : S}
    (p : D.Path x y) (q : D.Path y t) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil _ => exact (Nat.zero_add q.length).symm
  | cons _ tail ih =>
    change (tail.append q).length + 1 = (tail.length + 1) + q.length
    rw [ih]
    exact (Nat.succ_add tail.length q.length).symm

/-- Every finite path witnesses reachability between its endpoints. -/
theorem Path.reach {S : Type u} {D : System S} {x t : S} :
    D.Path x t → D.Reach x t
  | .nil x => Reach.refl x
  | .cons hs tail => (Reach.ofStep hs).trans tail.reach

/-- Reachability between two states is witnessed by the existence of a finite path. -/
theorem Reach.hasPath {S : Type u} {D : System S} {x t : S}
    (hxt : D.Reach x t) : Nonempty (D.Path x t) := by
  induction hxt with
  | refl => exact ⟨.nil _⟩
  | tail _ hstep ih =>
    rcases ih with ⟨p⟩
    exact ⟨p.append (.cons hstep (.nil _))⟩

/-- Reachability is equivalent to the existence of a finite path between the endpoints. -/
theorem reach_iff_hasPath {S : Type u} {D : System S} {x t : S} :
    D.Reach x t ↔ Nonempty (D.Path x t) :=
  ⟨Reach.hasPath, fun ⟨p⟩ => p.reach⟩

/-- Equivalence relation on co-terminal finite paths generated solely by adjacent legal square
swaps: replacing a two-step segment `x → y → u` by `x → z → u` (with `y ≠ z`) before a shared
suffix, closed under shared prefixes and reflexivity/symmetry/transitivity. -/
inductive Swaps {S : Type u} {D : System S} : ∀ {x t : S}, D.Path x t → D.Path x t → Prop where
  | refl {x t : S} (p : D.Path x t) : Swaps p p
  | symm {x t : S} {p q : D.Path x t} : Swaps p q → Swaps q p
  | trans {x t : S} {p q r : D.Path x t} : Swaps p q → Swaps q r → Swaps p r
  | cons {x z t : S} (hs : D.step x z) {p q : D.Path z t} :
      Swaps p q → Swaps (.cons hs p) (.cons hs q)
  | square {x y z u t : S}
      (hxy : D.step x y) (hxz : D.step x z) (hne : y ≠ z)
      (hyu : D.step y u) (hzu : D.step z u) (r : D.Path u t) :
      Swaps (.cons hxy (.cons hyu r)) (.cons hxz (.cons hzu r))

/-- Adjacent legal square swaps preserve path length (without assuming `Laws`). -/
theorem Swaps.length_eq {S : Type u} {D : System S} {x t : S} {p q : D.Path x t}
    (hsw : Swaps p q) : p.length = q.length := by
  induction hsw with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cons _ _ ih => exact congrArg (· + 1) ih
  | square _ _ _ _ _ _ => rfl

/-- Swap equivalence is preserved by prepending any common prefix path. -/
theorem Swaps.append_left {S : Type u} {D : System S} {w x t : S}
    (r : D.Path w x) {p q : D.Path x t} (hsw : Swaps p q) :
    Swaps (r.append p) (r.append q) := by
  induction r with
  | nil _ => exact hsw
  | cons hs _ ih => exact Swaps.cons hs (ih hsw)

/-- Swap equivalence is preserved by appending any common suffix path. -/
theorem Swaps.append_right {S : Type u} {D : System S} {x t v : S}
    {p q : D.Path x t} (hsw : Swaps p q) (s : D.Path t v) :
    Swaps (p.append s) (q.append s) := by
  induction hsw with
  | refl _ => exact Swaps.refl _
  | symm _ ih => exact (ih s).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ s).trans (ih₂ s)
  | cons hs _ ih => exact Swaps.cons hs (ih s)
  | square hxy hxz hne hyu hzu r => exact Swaps.square hxy hxz hne hyu hzu (r.append s)

namespace Laws

/-- Under `D.Laws`, any enabled one-step transition `x → y` whose target lies below the endpoint
`t` of a path `p : D.Path x t` can be pulled to the front of `p` using only adjacent legal square
swaps. -/
theorem pull_step {S : Type u} {D : System S} (h : D.Laws) :
    ∀ {x y t : S} (p : D.Path x t) (hxy : D.step x y), D.Reach y t →
      ∃ r : D.Path y t, Swaps p (.cons hxy r)
  | _, _, _, .nil _, hxy, hyx =>
    False.elim ((h.atomic hxy).2.1 (h.antisymm (Reach.ofStep hxy) hyx))
  | _, y, t, .cons (z := z) hxz tail, hxy, hyt => by
    by_cases hyz : y = z
    · subst hyz
      exact ⟨tail, Swaps.refl _⟩
    · rcases (h.square_iff hxy hxz hyz).mp ⟨t, hyt, tail.reach⟩ with ⟨u, hyu, hzu⟩
      have hut : D.Reach u t := (h.square_join hxy hxz hyz hyu hzu).2.2 t hyt tail.reach
      rcases h.pull_step tail hzu hut with ⟨r, hsw⟩
      exact ⟨.cons hyu r, (Swaps.cons hxz hsw).trans (Swaps.square hxz hxy (Ne.symm hyz) hzu hyu r)⟩

/-- Under `D.Laws`, any two finite paths with the same start and end states are connected by
adjacent legal square swaps, without assuming `D.Diamond`, `D.Directed`, termination, finiteness,
or root start. -/
theorem paths_connected {S : Type u} {D : System S} (h : D.Laws) :
    ∀ {x t : S} (p q : D.Path x t), Swaps p q
  | _, _, .nil _, .nil _ => Swaps.refl _
  | _, _, .nil _, .cons hxy tail =>
    False.elim ((h.atomic hxy).2.1 (h.antisymm (Reach.ofStep hxy) tail.reach))
  | _, _, .cons hxy tail, q =>
    let ⟨r, hqr⟩ := h.pull_step q hxy tail.reach
    (Swaps.cons hxy (h.paths_connected tail r)).trans hqr.symm

/-- Under `D.Laws`, any two finite paths with the same start and end states have equal length. -/
theorem paths_length_eq {S : Type u} {D : System S} (h : D.Laws)
    {x t : S} (p q : D.Path x t) : p.length = q.length :=
  (h.paths_connected p q).length_eq

end Laws

end System

end Intrinsic
