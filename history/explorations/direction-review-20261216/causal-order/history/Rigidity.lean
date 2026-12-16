import Detour
import BackwardSquare

set_option autoImplicit false

namespace Intrinsic.System

universe u v

variable {S : Type u} {U : Type v} {D : System S} {T : System U} {g : S → U}

/-- A state map `g` is a local order embedding when it reflects reachability on every pair of
states that admit a common future in `D`. -/
def LocalEmbedding (D : System S) (T : System U) (g : S → U) : Prop :=
  ∀ ⦃x y⦄, D.Bounded x y → T.Reach (g x) (g y) → D.Reach x y

/-- Under `D.Laws`, if `g` preserves steps and carries an event map `φ`, then every event present
at `x` has its image `φ e` present at `g x` (without assuming `T.Laws` or root preservation). -/
theorem present_image_of_present
    (h : D.Laws) (hg : D.Sends T g)
    {φ : D.Event → T.Event} (hφ : D.Carries T g φ)
    {x : S} {e : D.Event} (hxe : D.Present x e) :
    T.Present (g x) (φ e) := by
  rcases h.exists_origin_step e with ⟨m, hmstep, hmfresh, _⟩
  exact (hφ hmstep e hmfresh).2.trans (hg.reach hxe)

/-- If `g` preserves steps and carries `φ`, then once `φ e` is already present at `g y` while `e`
is absent at `y`, `e` cannot appear at any future state `t` reachable from `y` (requiring neither
`D.Laws` nor `T.Laws`, since the first transition introducing `e` along `y ≤ t` would freshly add
`φ e` at an image where `φ e` is already present). -/
theorem not_present_future_of_present_image
    (hg : D.Sends T g)
    {φ : D.Event → T.Event} (hφ : D.Carries T g φ)
    {y t : S} {e : D.Event}
    (hyt : D.Reach y t) (hgye : T.Present (g y) (φ e)) (hnye : ¬ D.Present y e) :
    ¬ D.Present t e := by
  induction hyt with
  | refl => exact hnye
  | @tail a b hya hab ih =>
    intro hbe
    exact (hφ hab e ⟨ih, hbe⟩).1 (hgye.trans (hg.reach hya))

/-- Under `D.Laws`, any step-preserving map carrying an event map `φ` is a `LocalEmbedding`
(without assuming `T.Laws`, root preservation, global directedness, or step reflection). -/
theorem localEmbedding_of_carries
    (h : D.Laws) (hg : D.Sends T g)
    {φ : D.Event → T.Event} (hφ : D.Carries T g φ) :
    D.LocalEmbedding T g := by
  intro x y hb hgxy
  rcases hb with ⟨t, hxt, hyt⟩
  refine (h.reach_iff_present x y).mpr fun e hxe => ?_
  have hgye : T.Present (g y) (φ e) :=
    (present_image_of_present h hg hφ hxe).trans hgxy
  exact Classical.byContradiction fun hnye =>
    not_present_future_of_present_image hg hφ hyt hgye hnye (hxe.trans hxt)

/-- Under `D.Laws`, any `LocalEmbedding` separates distinct states that admit a common future
(without assuming `T.Laws` or step preservation). -/
theorem bounded_injective_of_localEmbedding
    (h : D.Laws) (hloc : D.LocalEmbedding T g)
    {x y : S} (hb : D.Bounded x y) (hEq : g x = g y) :
    x = y :=
  h.antisymm
    (hloc hb (hEq ▸ Reach.refl (g x)))
    (hloc hb.symm (hEq.symm ▸ Reach.refl (g y)))

/-- Any state map that is injective on pairs admitting a common future separates bounded one-step
forks (without assuming `Laws` or step preservation). -/
theorem cornersSeparated_of_bounded_injective
    (hinj : ∀ ⦃x y : S⦄, D.Bounded x y → g x = g y → x = y) :
    D.CornersSeparated g :=
  fun _ _ _ _ _ hne hb hgy => hne (hinj hb hgy)

/-- Under `D.Laws`, if `g` preserves steps and carries `φ`, then distinct events that co-occur at
some state `t` cannot be mapped to the same event in `T` (without assuming `T.Laws`). -/
theorem copresent_event_injective_of_carries
    (h : D.Laws) (hg : D.Sends T g)
    {φ : D.Event → T.Event} (hφ : D.Carries T g φ)
    {t : S} {e₁ e₂ : D.Event}
    (h1 : D.Present t e₁) (h2 : D.Present t e₂) (hEq : φ e₁ = φ e₂) :
    e₁ = e₂ := by
  have hle : ∀ {a b : D.Event}, D.Present t a → D.Present t b → φ a = φ b →
      D.Reach b.val a.val := by
    intro a b ha hb hab
    have hga : T.Present (g a.val) (φ b) :=
      hab ▸ present_image_of_present h hg hφ (Reach.refl a.val)
    exact Classical.byContradiction fun hn =>
      not_present_future_of_present_image hg hφ ha hga hn hb
  exact Subtype.ext (h.antisymm (hle h2 h1 hEq.symm) (hle h1 h2 hEq))

/-- Between lawful systems, a step-preserving map separates bounded one-step forks iff it is a
`LocalEmbedding`. -/
theorem cornersSeparated_iff_localEmbedding
    (h : D.Laws) (k : T.Laws) (hg : D.Sends T g) :
    D.CornersSeparated g ↔ D.LocalEmbedding T g := by
  constructor
  · intro hsep
    rcases (cornersSeparated_iff_exists_unique_carries h k (fun {_ _} hxy => hg hxy)).mp hsep with
      ⟨_, hφ, _⟩
    exact localEmbedding_of_carries h hg hφ
  · intro hloc
    exact cornersSeparated_of_bounded_injective
      (fun {_ _} => bounded_injective_of_localEmbedding h hloc)

/-- Between lawful systems, a step-preserving map is a `LocalEmbedding` iff it is injective on
all state pairs admitting a common future. -/
theorem localEmbedding_iff_bounded_injective
    (h : D.Laws) (k : T.Laws) (hg : D.Sends T g) :
    D.LocalEmbedding T g ↔ ∀ ⦃x y : S⦄, D.Bounded x y → g x = g y → x = y :=
  ⟨fun hloc {_ _} => bounded_injective_of_localEmbedding h hloc,
   fun hinj => (cornersSeparated_iff_localEmbedding h k hg).mp
     (cornersSeparated_of_bounded_injective hinj)⟩

/-- Between lawful systems, a step-preserving map separates bounded one-step forks iff it is
injective on all state pairs admitting a common future. -/
theorem cornersSeparated_iff_bounded_injective
    (h : D.Laws) (k : T.Laws) (hg : D.Sends T g) :
    D.CornersSeparated g ↔ ∀ ⦃x y : S⦄, D.Bounded x y → g x = g y → x = y :=
  (cornersSeparated_iff_localEmbedding h k hg).trans
    (localEmbedding_iff_bounded_injective h k hg)

/-- Between lawful systems, a step-preserving `LocalEmbedding` reflects one-step transitions
between states that admit a common future in `D`. -/
theorem step_reflect_of_bounded
    (h : D.Laws) (k : T.Laws) (hg : D.Sends T g) (hloc : D.LocalEmbedding T g)
    {x y : S} (hb : D.Bounded x y) (hgxy : T.step (g x) (g y)) :
    D.step x y := by
  have hxy : D.Reach x y := hloc hb (Reach.ofStep hgxy)
  refine Cover.step ⟨hxy, fun hEq => (k.atomic hgxy).2.1 (congrArg g hEq), fun z hxz hzy => ?_⟩
  rcases (k.atomic hgxy).2.2 (g z) (hg.reach hxz) (hg.reach hzy) with hgzx | hgzy
  · exact Or.inl (bounded_injective_of_localEmbedding h hloc ⟨z, Reach.refl z, hxz⟩ hgzx)
  · exact Or.inr (bounded_injective_of_localEmbedding h hloc ⟨y, hzy, Reach.refl y⟩ hgzy)

/-- Between lawful systems with weak local confluence `D.ForkBounded`, any step-preserving map
with `D.CornersSeparated g` is globally injective and reflects both reachability and one-step
transitions (upgrading `D.ForkBounded` to `D.Directed` via `Laws.directed_iff_forkBounded`). -/
theorem global_embedding_of_forkBounded
    (h : D.Laws) (k : T.Laws) (hfb : D.ForkBounded)
    (hg : D.Sends T g) (hsep : D.CornersSeparated g) :
    (∀ ⦃x y : S⦄, g x = g y → x = y) ∧
    (∀ ⦃x y : S⦄, T.Reach (g x) (g y) ↔ D.Reach x y) ∧
    (∀ ⦃x y : S⦄, T.step (g x) (g y) ↔ D.step x y) := by
  have hdir : D.Directed := h.directed_iff_forkBounded.mpr hfb
  have hloc : D.LocalEmbedding T g := (cornersSeparated_iff_localEmbedding h k hg).mp hsep
  exact ⟨fun {x y} hEq => bounded_injective_of_localEmbedding h hloc (hdir x y) hEq,
    fun {x y} => ⟨fun hgxy => hloc (hdir x y) hgxy, hg.reach⟩,
    fun {x y} => ⟨fun hgxy => step_reflect_of_bounded h k hg hloc (hdir x y) hgxy,
      fun hxy => hg hxy⟩⟩

/-- Under `D.Laws` and `D.ForkBounded`, any event map carried by a step-preserving `g` is
globally injective (without assuming `T.Laws`). -/
theorem event_injective_of_forkBounded
    (h : D.Laws) (hfb : D.ForkBounded) (hg : D.Sends T g)
    {φ : D.Event → T.Event} (hφ : D.Carries T g φ)
    {e₁ e₂ : D.Event} (hEq : φ e₁ = φ e₂) :
    e₁ = e₂ :=
  let ⟨_, h1, h2⟩ := h.directed_iff_forkBounded.mpr hfb e₁.val e₂.val
  copresent_event_injective_of_carries h hg hφ h1 h2 hEq

/-- For every state `y`, every point below `g y` has exactly one preimage below `y`, which yields
a bijection on principal pasts under `D.Sends T g`. -/
def PastBijection (D : System S) (T : System U) (g : S → U) : Prop :=
  ∀ (y : S) (t : U), T.Reach t (g y) →
    ∃ x, D.Reach x y ∧ g x = t ∧ ∀ x', D.Reach x' y → g x' = t → x' = x

/-- Assuming only that `D` is rooted (`∀ y, D.Reach D.root y`), `T.Laws`, root preservation,
step preservation, and `D.SquareLift T g` (without assuming `D.Laws`, `Protects`, surjectivity,
or forward `Lifts`), every incoming one-step transition `t → g y` in `T` lifts to an incoming
one-step transition `x → y` in `D` with `g x = t`. -/
theorem backward_step_lift
    (hrooted : ∀ y : S, D.Reach D.root y) (k : T.Laws)
    (hroot : g D.root = T.root) (hg : D.Sends T g) (hlift : D.SquareLift T g) :
    ∀ (y : S) (t : U), T.step t (g y) → ∃ x, D.step x y ∧ g x = t := by
  intro y
  induction hrooted y with
  | refl =>
    intro t ht
    exact False.elim (k.no_return (hroot ▸ ht) (k.rooted t))
  | @tail b y _ hby ih =>
    intro t ht
    by_cases htb : t = g b
    · exact ⟨b, hby, htb.symm⟩
    · rcases k.predecessor_square (hg hby) ht (Ne.symm htb) with ⟨a, hab, hat⟩
      rcases ih a hab with ⟨c, hcb, hgc⟩
      rcases hlift hcb hby (hgc.symm ▸ hat) ht (Ne.symm htb) with ⟨x, _, hxy, hgx⟩
      exact ⟨x, hxy, hgx⟩

/-- Under `D` rooted, `T.Laws`, root preservation, step preservation, and `D.SquareLift T g`,
every state `t` in the past of `g y` lifts to a state `x` in the past of `y` with `g x = t`. -/
theorem backward_reach_lift
    (hrooted : ∀ y : S, D.Reach D.root y) (k : T.Laws)
    (hroot : g D.root = T.root) (hg : D.Sends T g) (hlift : D.SquareLift T g)
    {y : S} {t : U} (hty : T.Reach t (g y)) :
    ∃ x, D.Reach x y ∧ g x = t := by
  generalize hv : g y = v at hty
  induction hty generalizing y with
  | refl => exact ⟨y, Reach.refl y, hv⟩
  | @tail u _ _ huv ih =>
    subst hv
    rcases backward_step_lift hrooted k hroot hg hlift y u huv with ⟨z, hzy, hgz⟩
    rcases ih hgz with ⟨x, hxz, hgx⟩
    exact ⟨x, Reach.tail hxz hzy, hgx⟩

/-- Any step-preserving `PastBijection` is injective on state pairs admitting a common future
(without assuming `Laws` or root preservation). -/
theorem bounded_injective_of_pastBijection
    (hg : D.Sends T g) (hpb : D.PastBijection T g)
    {x y : S} (hb : D.Bounded x y) (hEq : g x = g y) :
    x = y := by
  rcases hb with ⟨z, hxz, hyz⟩
  rcases hpb z (g y) (hg.reach hyz) with ⟨_, _, _, huniq⟩
  exact (huniq x hxz hEq).trans (huniq y hyz rfl).symm

/-- Between lawful systems, any step-preserving `PastBijection` satisfies `SquareLift`
(without separately assuming root preservation, surjectivity, or forward `Lifts`). -/
theorem squareLift_of_pastBijection
    (h : D.Laws) (k : T.Laws) (hg : D.Sends T g) (hpb : D.PastBijection T g) :
    D.SquareLift T g := by
  have hloc : D.LocalEmbedding T g :=
    (localEmbedding_iff_bounded_injective h k hg).mpr
      (fun {_ _} => bounded_injective_of_pastBijection hg hpb)
  intro x a z b hxa haz hgxb hbgz _
  rcases hpb z b (Reach.ofStep hbgz) with ⟨c, hcz_reach, hgc, _⟩
  have hxc : D.step x c :=
    step_reflect_of_bounded h k hg hloc
      ⟨z, Reach.tail (Reach.ofStep hxa) haz, hcz_reach⟩ (hgc.symm ▸ hgxb)
  have hcz : D.step c z :=
    step_reflect_of_bounded h k hg hloc
      ⟨z, hcz_reach, Reach.refl z⟩ (hgc.symm ▸ hbgz)
  exact ⟨c, hxc, hcz, hgc⟩

/-- Between lawful systems, a root- and step-preserving map preserves original commuting squares
and creates no new commuting squares (`Protects ∧ SquareLift`) iff it maps the past of every
state `y` bijectively onto the full past of `g y` (and hence, together with `LocalEmbedding`,
induces an order isomorphism on each principal past, without assuming surjectivity or forward
`Lifts`). -/
theorem squares_iff_past_bijection
    (h : D.Laws) (k : T.Laws) (hroot : g D.root = T.root) (hg : D.Sends T g) :
    (D.Protects (fun a b => g a = g b) ∧ D.SquareLift T g) ↔ D.PastBijection T g := by
  constructor
  · rintro ⟨hprot, hlift⟩ y t hty
    have hinj : ∀ ⦃a b : S⦄, D.Bounded a b → g a = g b → a = b :=
      (cornersSeparated_iff_bounded_injective h k hg).mp ((D.protects_iff_corners g h).mp hprot)
    rcases backward_reach_lift h.rooted k hroot hg hlift hty with ⟨x, hxy, hgx⟩
    exact ⟨x, hxy, hgx, fun x' hx'y hgx' =>
      hinj ⟨y, hx'y, hxy⟩ (hgx'.trans hgx.symm)⟩
  · intro hpb
    have hsep : D.CornersSeparated g :=
      cornersSeparated_of_bounded_injective (fun {_ _} => bounded_injective_of_pastBijection hg hpb)
    exact ⟨D.protects_of_cornersSeparated g hsep, squareLift_of_pastBijection h k hg hpb⟩

end Intrinsic.System
