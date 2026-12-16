import Paths
import EventMap

set_option autoImplicit false

namespace Intrinsic.System

universe u v

/-!
## Square preservation and square lifting between arbitrary transition systems

When a state map `g : S → U` relates arbitrary transition systems `D : System S` and
`T : System U` (with no `Laws`, termination, or finiteness assumptions), one-step transport
(`Sends`, `Lifts`) alone does not control commuting squares: squares can collapse under `g`,
or target squares can fail to lift with exact endpoints. Here we formulate the purely internal
kernel conditions `Protects` and `Restores` and tie them to square lifting without order laws.
-/

section

variable {S : Type u} {U : Type v} (D : System S) (T : System U) (g : S → U)

/-- Every one-step transition in `D` is sent by `g` to a one-step transition in `T`. -/
def Sends : Prop :=
  ∀ ⦃x y⦄, D.step x y → T.step (g x) (g y)

/-- Every one-step transition in `T` out of `g x` lifts to a one-step transition in `D` out of `x`. -/
def Lifts : Prop :=
  ∀ ⦃x v⦄, T.step (g x) v → ∃ y, D.step x y ∧ g y = v

/-- Relation `R` keeps the two middle corners of every non-degenerate commuting square in `D`
apart. When `R` is `fun a b => g a = g b`, this says precisely that `g` does not collapse the
middle corners of any original commuting square. -/
def Protects (R : S → S → Prop) : Prop :=
  ∀ ⦃x a b z⦄, D.step x a → D.step a z → D.step x b → D.step b z → a ≠ b → ¬ R a b

/-- Whenever two two-step paths `x → a → z` and `x → b → w` in `D` have `R`-related endpoints
`R z w` and `R`-separated middle corners `¬ R a b`, there is an alternative path `x → c → z`
landing at the exact endpoint `z` with `R c b`. -/
def Restores (R : S → S → Prop) : Prop :=
  ∀ ⦃x a b z w⦄, D.step x a → D.step a z → D.step x b → D.step b w → R z w → ¬ R a b →
    ∃ c, D.step x c ∧ D.step c z ∧ R c b

/-- Any non-degenerate commuting square in `T` opposite the image of an actual two-step path
`x → a → z` in `D` lifts to an actual two-step path `x → c → z` with the exact same endpoints
`x, z` and `g c = b`. -/
def SquareLift : Prop :=
  ∀ ⦃x a z b⦄, D.step x a → D.step a z → T.step (g x) b → T.step b (g z) → g a ≠ b →
    ∃ c, D.step x c ∧ D.step c z ∧ g c = b

/-- Forward half of `squareLift_iff`: `SquareLift` implies `Restores` for the kernel of `g`,
assuming only `Sends` (without `Lifts`, `Laws`, or finiteness). -/
theorem restores_of_squareLift (send : D.Sends T g) (hlift : D.SquareLift T g) :
    D.Restores (fun a b => g a = g b) := by
  intro x a b z w hxa haz hxb hbw hzw hnab
  exact hlift hxa haz (send hxb) (hzw ▸ send hbw) hnab

/-- Backward half of `squareLift_iff`: `Restores` for the kernel of `g` implies `SquareLift`,
assuming only `Lifts` (without `Sends`, `Laws`, or finiteness). -/
theorem squareLift_of_restores (lift : D.Lifts T g) (hrest : D.Restores (fun a b => g a = g b)) :
    D.SquareLift T g := by
  intro x a z b hxa haz hgxb hbgz hnab
  rcases lift hgxb with ⟨b', hxb', hgb'⟩
  rcases lift (hgb'.symm ▸ hbgz) with ⟨w, hb'w, hgw⟩
  have hnab' : g a ≠ g b' := fun hEq => hnab (hEq.trans hgb')
  rcases hrest hxa haz hxb' hb'w hgw.symm hnab' with ⟨c, hxc, hcz, hgc⟩
  exact ⟨c, hxc, hcz, hgc.trans hgb'⟩

/-- Under `Sends` and `Lifts` (without `Laws` or finiteness), `D.SquareLift T g` is equivalent to
the purely internal relation condition `D.Restores (fun a b => g a = g b)`. -/
theorem squareLift_iff (send : D.Sends T g) (lift : D.Lifts T g) :
    D.SquareLift T g ↔ D.Restores (fun a b => g a = g b) :=
  ⟨D.restores_of_squareLift T g send, D.squareLift_of_restores T g lift⟩

/-- Without assuming `Laws`, separating all bounded one-step forks (`CornersSeparated`) implies
protecting every one-step commuting square (`Protects`). -/
theorem protects_of_cornersSeparated (hsep : D.CornersSeparated g) :
    D.Protects (fun a b => g a = g b) :=
  fun {_ _ _ z} hxa haz hxb hbz hne => hsep hxa hxb hne ⟨z, Reach.ofStep haz, Reach.ofStep hbz⟩

/-- Under `D.Laws` (without referencing any target system `T`), protecting the middle corners of
every one-step commuting square coincides with `D.CornersSeparated g`, because `Laws.square_iff`
collapses arbitrary bounded one-step forks to one-step commuting squares. -/
theorem protects_iff_corners (law : D.Laws) :
    D.Protects (fun a b => g a = g b) ↔ D.CornersSeparated g := by
  constructor
  · intro hprot x a b hxa hxb hne hb
    rcases (law.square_iff hxa hxb hne).mp hb with ⟨z, haz, hbz⟩
    exact hprot hxa haz hxb hbz hne
  · exact D.protects_of_cornersSeparated g

end

/-!
## Path projection and exact-endpoint swap lifting

To lift `Swaps` equivalences back along `g` without dependent endpoint casts or `Sends`, we
track path projection through the structural relation `Path.Projects`, whose cons-inversion
feeds directly into a simultaneous bidirectional induction on `Swaps`. Forward swap transfer
already holds under `Sends` alone (with `Protects` marking non-collapse of elementary squares),
while exact-endpoint backward swap lifting is characterized by `SquareLift`.
-/

/-- Image of a finite path in `D` along a step-preserving state map `send : D.Sends T g`. -/
def Path.map {S : Type u} {U : Type v} {D : System S} {T : System U} {g : S → U}
    (send : D.Sends T g) : ∀ {x y : S}, D.Path x y → T.Path (g x) (g y)
  | _, _, .nil x => .nil (g x)
  | _, _, .cons hxz tail => .cons (send hxz) (tail.map send)

/-- Path projection preserves path length. -/
theorem Path.length_map {S : Type u} {U : Type v} {D : System S} {T : System U} {g : S → U}
    (send : D.Sends T g) {x y : S} (p : D.Path x y) :
    (p.map send).length = p.length := by
  induction p with
  | nil _ => rfl
  | cons _ _ ih => exact congrArg (· + 1) ih

/-- Pointwise vertex-by-vertex projection relation between `p : D.Path x y` and `q : T.Path u v`
along `g`. Defined structurally on both paths so that `Swaps` induction and cons inversion work
without dependent endpoint casts or `Sends`. -/
def Path.Projects {S : Type u} {U : Type v} {D : System S} {T : System U}
    (g : S → U) : ∀ {x y : S} {u v : U}, D.Path x y → T.Path u v → Prop
  | x, _, u, _, .nil _, .nil _ => g x = u
  | x, _, u, _, .cons _ p, .cons _ q => g x = u ∧ Path.Projects g p q
  | _, _, _, _, .nil _, .cons _ _ => False
  | _, _, _, _, .cons _ _, .nil _ => False

/-- A pointwise projection matches the start vertices. -/
theorem Path.Projects.start_eq {S : Type u} {U : Type v} {D : System S} {T : System U}
    {g : S → U} : ∀ {x y : S} {u v : U} {p : D.Path x y} {q : T.Path u v},
      Path.Projects g p q → g x = u
  | _, _, _, _, .nil _, .nil _, h => h
  | _, _, _, _, .cons _ _, .cons _ _, h => h.1
  | _, _, _, _, .nil _, .cons _ _, h => False.elim h
  | _, _, _, _, .cons _ _, .nil _, h => False.elim h

/-- A pointwise projection matches the end vertices. -/
theorem Path.Projects.end_eq {S : Type u} {U : Type v} {D : System S} {T : System U}
    {g : S → U} : ∀ {x y : S} {u v : U} {p : D.Path x y} {q : T.Path u v},
      Path.Projects g p q → g y = v
  | _, _, _, _, .nil _, .nil _, h => h
  | _, _, _, _, .cons _ _, .cons _ _, h => h.2.end_eq
  | _, _, _, _, .nil _, .cons _ _, h => False.elim h
  | _, _, _, _, .cons _ _, .nil _, h => False.elim h

/-- Cons-inversion for `Path.Projects`: any path projecting pointwise onto `Path.cons huw q`
must itself begin with a step `x → z` whose tail projects pointwise onto `q`. -/
theorem Path.Projects.inv_cons {S : Type u} {U : Type v} {D : System S} {T : System U}
    {g : S → U} {x y : S} {u w v : U}
    {p : D.Path x y} {huw : T.step u w} {q : T.Path w v} :
    Path.Projects g p (.cons huw q) →
      ∃ (z : S) (hxz : D.step x z) (tail : D.Path z y),
        p = .cons hxz tail ∧ g x = u ∧ Path.Projects g tail q := by
  cases p with
  | nil _ =>
    intro h
    exact False.elim h
  | cons hxz tail =>
    intro h
    exact ⟨_, hxz, tail, rfl, h.1, h.2⟩

/-- Every path `p` projects pointwise onto `p.map send`. -/
theorem Path.projects_map {S : Type u} {U : Type v} {D : System S} {T : System U} {g : S → U}
    (send : D.Sends T g) : ∀ {x y : S} (p : D.Path x y), Path.Projects g p (p.map send)
  | _, _, .nil _ => rfl
  | _, _, .cons _ tail => ⟨rfl, Path.projects_map send tail⟩

private theorem Path.projects_heq_map {S : Type u} {U : Type v} {D : System S} {T : System U}
    {g : S → U} (send : D.Sends T g) :
    ∀ {x y : S} {u v : U} {p : D.Path x y} {q : T.Path u v},
      Path.Projects g p q → HEq (p.map send) q
  | _, _, _, _, .nil _, .nil _, hx => by
    subst hx
    exact HEq.rfl
  | _, _, _, _, .cons _ p, .cons _ q, h => by
    rcases h with ⟨hx, htail⟩
    have hz := htail.start_eq
    have hy := htail.end_eq
    subst hx hz hy
    have hEq : p.map send = q := eq_of_heq (Path.projects_heq_map send htail)
    exact heq_of_eq (congrArg (Path.cons _) hEq)
  | _, _, _, _, .nil _, .cons _ _, h => False.elim h
  | _, _, _, _, .cons _ _, .nil _, h => False.elim h

/-- On fixed projected endpoints `g x` and `g y`, pointwise projection uniquely determines `q` as
`p.map send`. -/
theorem Path.map_eq_of_projects {S : Type u} {U : Type v} {D : System S} {T : System U} {g : S → U}
    (send : D.Sends T g) {x y : S} {p : D.Path x y} {q : T.Path (g x) (g y)}
    (h : Path.Projects g p q) : p.map send = q :=
  eq_of_heq (Path.projects_heq_map send h)

/-- On fixed projected endpoints `g x` and `g y`, `Path.Projects g p q` is equivalent to
`p.map send = q`. -/
theorem Path.projects_iff_map_eq {S : Type u} {U : Type v} {D : System S} {T : System U} {g : S → U}
    (send : D.Sends T g) {x y : S} (p : D.Path x y) (q : T.Path (g x) (g y)) :
    Path.Projects g p q ↔ p.map send = q :=
  ⟨Path.map_eq_of_projects send, fun hEq => hEq ▸ Path.projects_map send p⟩

private theorem path_cons_cons_eq {U : Type v} {T : System U} {x y₁ y₂ u t : U}
    (h₁ : T.step x y₁) (h₁' : T.step y₁ u)
    (h₂ : T.step x y₂) (h₂' : T.step y₂ u)
    (r : T.Path u t) (hy : y₁ = y₂) :
    Path.cons h₁ (Path.cons h₁' r) = Path.cons h₂ (Path.cons h₂' r) := by
  subst hy
  rfl

/-- Under `send : D.Sends T g`, `D.Protects (fun a b => g a = g b)` is the exact condition
preventing any elementary commuting square in `D` from collapsing its two sides to the same
projected path in `T`. -/
theorem protects_iff_square_paths_ne {S : Type u} {U : Type v} {D : System S} {T : System U}
    {g : S → U} (send : D.Sends T g) :
    D.Protects (fun a b => g a = g b) ↔
      ∀ ⦃x a b z t : S⦄ (hxa : D.step x a) (haz : D.step a z)
        (hxb : D.step x b) (hbz : D.step b z), a ≠ b → ∀ (r : D.Path z t),
          (Path.cons hxa (Path.cons haz r)).map send ≠
            (Path.cons hxb (Path.cons hbz r)).map send := by
  constructor
  · intro hprot x a b z t hxa haz hxb hbz hne r hEq
    have hproj :
        Path.Projects g (Path.cons hxa (Path.cons haz r))
          ((Path.cons hxb (Path.cons hbz r)).map send) :=
      hEq ▸ Path.projects_map send (Path.cons hxa (Path.cons haz r))
    exact hprot hxa haz hxb hbz hne hproj.2.1
  · intro hne x a b z hxa haz hxb hbz hab hga
    exact hne hxa haz hxb hbz hab (.nil z)
      (path_cons_cons_eq (send hxa) (send haz) (send hxb) (send hbz) (.nil (g z)) hga)

/-- Without assuming `Protects`, `Laws`, or finiteness, any step-preserving map sends `Swaps` in
`D` to `Swaps` in `T`: non-collapsing squares map to square swaps, while squares with `g y = g z`
collapse to equal projected paths (`Swaps.refl`). -/
theorem swaps_map {S : Type u} {U : Type v} {D : System S} {T : System U} {g : S → U}
    (send : D.Sends T g)
    {x t : S} {p q : D.Path x t} (hsw : Swaps p q) :
    Swaps (p.map send) (q.map send) := by
  induction hsw with
  | refl p => exact Swaps.refl (p.map send)
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cons hs _ ih => exact Swaps.cons (send hs) ih
  | @square _ y z _ _ hxy hxz _ hyu hzu r =>
    by_cases hgy : g y = g z
    · have hEq :
          (Path.cons hxy (Path.cons hyu r)).map send =
            (Path.cons hxz (Path.cons hzu r)).map send :=
        path_cons_cons_eq (send hxy) (send hyu) (send hxz) (send hzu) (r.map send) hgy
      exact hEq ▸ Swaps.refl _
    · exact Swaps.square (send hxy) (send hxz) hgy (send hyu) (send hzu) (r.map send)

private theorem swaps_lift_projects_both {S : Type u} {U : Type v} {D : System S} {T : System U}
    {g : S → U} (hlift : D.SquareLift T g) :
    ∀ {u v : U} {q₁ q₂ : T.Path u v}, Swaps q₁ q₂ →
      (∀ {x y : S} (p : D.Path x y), Path.Projects g p q₁ →
        ∃ p' : D.Path x y, Swaps p p' ∧ Path.Projects g p' q₂) ∧
      (∀ {x y : S} (p : D.Path x y), Path.Projects g p q₂ →
        ∃ p' : D.Path x y, Swaps p p' ∧ Path.Projects g p' q₁) := by
  intro u v q₁ q₂ hsw
  induction hsw with
  | refl _ =>
    exact ⟨fun p hp => ⟨p, Swaps.refl p, hp⟩, fun p hp => ⟨p, Swaps.refl p, hp⟩⟩
  | symm _ ih =>
    exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ =>
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · rcases ih₁.1 p hp with ⟨p₁, h₁, hp₁⟩
      rcases ih₂.1 p₁ hp₁ with ⟨p₂, h₂, hp₂⟩
      exact ⟨p₂, h₁.trans h₂, hp₂⟩
    · rcases ih₂.2 p hp with ⟨p₁, h₁, hp₁⟩
      rcases ih₁.2 p₁ hp₁ with ⟨p₂, h₂, hp₂⟩
      exact ⟨p₂, h₁.trans h₂, hp₂⟩
  | cons _ _ ih =>
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · rcases hp.inv_cons with ⟨z, hxz, tail, rfl, hx, htail⟩
      rcases ih.1 tail htail with ⟨tail', hsw', htail'⟩
      exact ⟨.cons hxz tail', Swaps.cons hxz hsw', hx, htail'⟩
    · rcases hp.inv_cons with ⟨z, hxz, tail, rfl, hx, htail⟩
      rcases ih.2 tail htail with ⟨tail', hsw', htail'⟩
      exact ⟨.cons hxz tail', Swaps.cons hxz hsw', hx, htail'⟩
  | square hu₁ hu₂ hne hv₁ hv₂ r =>
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · rcases hp.inv_cons with ⟨a, hxa, p₁, rfl, hx, h₁⟩
      rcases h₁.inv_cons with ⟨z, haz, tail, rfl, ha, htail⟩
      have hz := htail.start_eq
      rcases hlift hxa haz (hx.symm ▸ hu₂) (hz.symm ▸ hv₂) (ha.symm ▸ hne) with
        ⟨c, hxc, hcz, hgc⟩
      have hac : a ≠ c := fun hEq => hne (ha.symm.trans ((congrArg g hEq).trans hgc))
      exact ⟨.cons hxc (.cons hcz tail), Swaps.square hxa hxc hac haz hcz tail, hx, hgc, htail⟩
    · rcases hp.inv_cons with ⟨a, hxa, p₁, rfl, hx, h₁⟩
      rcases h₁.inv_cons with ⟨z, haz, tail, rfl, ha, htail⟩
      have hz := htail.start_eq
      rcases hlift hxa haz (hx.symm ▸ hu₁) (hz.symm ▸ hv₁) (ha.symm ▸ hne.symm) with
        ⟨c, hxc, hcz, hgc⟩
      have hac : a ≠ c := fun hEq => hne.symm (ha.symm.trans ((congrArg g hEq).trans hgc))
      exact ⟨.cons hxc (.cons hcz tail), Swaps.square hxa hxc hac haz hcz tail, hx, hgc, htail⟩

/-- Under `D.SquareLift T g` alone (without `Sends`, `Lifts`, `Protects`, `Laws`, or finiteness),
any swap equivalence `Swaps q₁ q₂` in `T` lifts along any path `p : D.Path x y` projecting
pointwise onto `q₁` to a swap-equivalent path `p' : D.Path x y` with the exact same endpoints
`x, y` projecting pointwise onto `q₂`. -/
theorem swaps_lift_projects {S : Type u} {U : Type v} {D : System S} {T : System U} {g : S → U}
    (hlift : D.SquareLift T g)
    {x y : S} {u v : U} {p : D.Path x y} {q₁ q₂ : T.Path u v}
    (hp : Path.Projects g p q₁) (hsw : Swaps q₁ q₂) :
    ∃ p' : D.Path x y, Swaps p p' ∧ Path.Projects g p' q₂ :=
  (swaps_lift_projects_both hlift hsw).1 p hp

/-- Exact-endpoint swap lifting along `Path.map send`: given `p : D.Path x y`,
`q : T.Path (g x) (g y)`, `Swaps (p.map send) q`, and `D.SquareLift T g` (without `Laws`,
`Lifts`, `Protects`, or finiteness), there exists `p' : D.Path x y` with the exact same
endpoints `x, y` such that `Swaps p p'` and `p'.map send = q`. -/
theorem swaps_lift {S : Type u} {U : Type v} {D : System S} {T : System U} {g : S → U}
    (send : D.Sends T g) (hlift : D.SquareLift T g)
    {x y : S} (p : D.Path x y) (q : T.Path (g x) (g y))
    (hsw : Swaps (p.map send) q) :
    ∃ p' : D.Path x y, Swaps p p' ∧ p'.map send = q := by
  rcases swaps_lift_projects hlift (Path.projects_map send p) hsw with ⟨p', hpp', hp'q⟩
  exact ⟨p', hpp', Path.map_eq_of_projects send hp'q⟩

/-- Necessity boundary for `SquareLift`: even requiring only that every `Swaps`-equivalent target
path `q : T.Path (g x) (g y)` lift to *some* co-terminal path `p' : D.Path x y` with
`p'.map send = q` (without requiring `Swaps p p'`) forces `D.SquareLift T g`. -/
theorem squareLift_of_path_lift {S : Type u} {U : Type v} {D : System S} {T : System U} {g : S → U}
    (send : D.Sends T g)
    (h : ∀ ⦃x y : S⦄ (p : D.Path x y) (q : T.Path (g x) (g y)),
      Swaps (p.map send) q → ∃ p' : D.Path x y, p'.map send = q) :
    D.SquareLift T g := by
  intro x a z b hxa haz hgxb hbgz hne
  let p : D.Path x z := .cons hxa (.cons haz (.nil z))
  let q : T.Path (g x) (g z) := .cons hgxb (.cons hbgz (.nil (g z)))
  have hsw : Swaps (p.map send) q :=
    Swaps.square (send hxa) hgxb hne (send haz) hbgz (.nil (g z))
  rcases h p q hsw with ⟨p', hp'⟩
  have hproj : Path.Projects g p' q := hp' ▸ Path.projects_map send p'
  rcases hproj.inv_cons with ⟨c, hxc, p₁, rfl, _, h₁⟩
  rcases h₁.inv_cons with ⟨z', hcz', p₂, rfl, hgc, h₂⟩
  cases p₂ with
  | nil _ => exact ⟨c, hxc, hcz', hgc⟩
  | cons _ _ => exact False.elim h₂

/-- Exact characterization of `D.SquareLift T g` at the path layer (assuming only `send`, with no
`Laws`, `Lifts`, `Protects`, or finiteness): `SquareLift` holds iff every swap-equivalent target
path `q : T.Path (g x) (g y)` lifts back to a swap-equivalent path `p' : D.Path x y` with the
exact same endpoints and `p'.map send = q`. -/
theorem squareLift_iff_swaps_lift {S : Type u} {U : Type v} {D : System S} {T : System U}
    {g : S → U} (send : D.Sends T g) :
    D.SquareLift T g ↔
      ∀ ⦃x y : S⦄ (p : D.Path x y) (q : T.Path (g x) (g y)),
        Swaps (p.map send) q → ∃ p' : D.Path x y, Swaps p p' ∧ p'.map send = q :=
  ⟨fun hlift {_ _} p q hsw => swaps_lift send hlift p q hsw,
   fun h => squareLift_of_path_lift send fun {_ _} p q hsw =>
     let ⟨p', _, hp'⟩ := h p q hsw
     ⟨p', hp'⟩⟩

/-- Under `Sends` and `Lifts` (without `Laws`, `Protects`, or finiteness), the internal kernel
restoration condition `D.Restores (fun a b => g a = g b)` holds iff every swap-equivalent
projected path lifts back to a swap-equivalent path with the exact same endpoints. -/
theorem restores_iff_swaps_lift {S : Type u} {U : Type v} {D : System S} {T : System U} {g : S → U}
    (send : D.Sends T g) (lift : D.Lifts T g) :
    D.Restores (fun a b => g a = g b) ↔
      ∀ ⦃x y : S⦄ (p : D.Path x y) (q : T.Path (g x) (g y)),
        Swaps (p.map send) q → ∃ p' : D.Path x y, Swaps p p' ∧ p'.map send = q :=
  (D.squareLift_iff T g send lift).symm.trans (squareLift_iff_swaps_lift send)

end Intrinsic.System
