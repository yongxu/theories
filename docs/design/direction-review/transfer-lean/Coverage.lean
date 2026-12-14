import EvidenceClosure

/-!
# Which distinctions change what can be inferred from choices?

No proposed preference is an input. Cover tests yield an exact comparison
of two accounts of which outcomes an option can realize. One common
pick against a menu (possibly infinite) suffices for necessity.
-/
set_option autoImplicit false
namespace Coverage

open EvidenceClosure

universe u v w g h
variable {X : Type u} {T : Type v} {K : Type w}
  {M : X → T → Prop} {B : X → K → Prop} {E : X → X → Prop}
  {U V : X → Prop} {x y : X}

theorem included (h : U x) : Covers M U x := fun _ xt => ⟨x,h,xt⟩

theorem compose (h : Covers M U x) (more : ∀ y, U y → Covers M V y) :
    Covers M V x := by
  intro t xt
  obtain ⟨y,u,yt⟩ := h t xt
  exact more y u t yt

/-- All positive comparisons supplied by a single winner. Adding the
reflexive comparison does not matter. -/
def Win (x : X) (U : X → Prop) (a b : X) := a = x ∧ U b

theorem menu (hx : U x) : Forced M (Win x U) x y ↔ Covers M U y := by
  constructor
  · intro forced
    exact forced (Covers M U)
      ⟨fun _ _ e _ => included e.2,fun _ h => compose h (fun _ c => c)⟩ (included hx)
  · intro cov V c start
    exact c.cover y (compose cov fun _ m => included (c.follow _ _ ⟨rfl,m⟩ start))

def Transfers (M : X → T → Prop) (B : X → K → Prop) :=
  ∀ (E : X → X → Prop) (x y : X), Forced M E x y → Forced B E x y

theorem coverIff :
    Transfers M B ↔ ∀ U : X → Prop, (∃ a, U a) → ∀ y, Covers M U y → Covers B U y := by
  constructor
  · rintro h U ⟨a,mem⟩ y cov
    exact (menu mem).mp (h (Win a U) a y ((menu mem).mpr cov))
  · intro h E x y xy V c vx
    exact xy V ⟨c.follow,fun z cv => c.cover z (h V ⟨x,vx⟩ z cv)⟩ vx

/-- Each nonconstant B-outcome attainable here has a local M-witness.
Options that can realize the witness must also have the B-outcome. The
witness can depend on the option as well as on the outcome. -/
def Refines (M : X → T → Prop) (B : X → K → Prop) :=
  ∀ x b, B x b → (∃ y, ¬ B y b) → ∃ t, M x t ∧ ∀ z, M z t → B z b

theorem transferIff : Transfers M B ↔ Refines M B := by
  rw [coverIff]
  constructor
  · intro all x b hit absent
    apply Classical.byContradiction
    intro no
    obtain ⟨_,miss,yes⟩ := all (fun z => ¬ B z b) absent x
      (fun t xt => Classical.byContradiction fun fail =>
        no ⟨t,xt,fun z zt => Classical.byContradiction fun lack =>
          fail ⟨z,lack,zt⟩⟩) b hit
    exact miss yes
  · rintro h U ⟨y,uy⟩ x cov b xb
    by_cases yes : B y b
    · exact ⟨y,uy,yes⟩
    · obtain ⟨t,xt,implies⟩ := h x b xb ⟨y,yes⟩
      obtain ⟨z,uz,zt⟩ := cov t xt
      exact ⟨z,uz,implies z zt⟩

variable {G : Type g} {H : Type h} {ok : G → Prop} {ok' : H → Prop}
  {get : X → G → Prop} {get' : X → H → Prop}

theorem explanationsIff (first : Generates M ok get) (second : Generates B ok' get') :
    (∀ E N, Fits ok' get' E N → Fits ok get E N) ↔ Refines M B := by
  rw [← transferIff]
  constructor
  · intro all E x y yes
    apply Classical.byContradiction
    intro no
    let N := fun a b => a = x ∧ b = y
    have fits : Fits ok' get' E N := (fitsIff second).mpr (by
      rintro a b ⟨rfl,rfl⟩
      exact no)
    exact (fitsIff first).mp (all E N fits) x y ⟨rfl,rfl⟩ yes
  · intro send E N fits
    exact (fitsIff first).mpr fun x y n forced =>
      (fitsIff second).mp fits x y n (send E x y forced)

/-- x verified best among U. In a second menu {x,y}, y is picked and
x is verified not best. No unobserved rejection in U is required. -/
def Replay (ok : G → Prop) (get : X → G → Prop) (U : X → Prop) (x y : X) :=
  ∃ f, (∀ g, f g → ok g) ∧ (∀ z, U z → Preserves get f x z) ∧
    Preserves get f y x ∧ ¬ Preserves get f x y

private def secondMenu (U : X → Prop) (x y : X) (a b : X) :=
  Win x U a b ∨ (a = y ∧ b = x)

theorem replayIff (first : Generates M ok get) (hx : U x) :
    Replay ok get U x y ↔ ¬ Covers M U y := by
  have fit : Replay ok get U x y ↔
      Fits ok get (secondMenu U x y) (fun a b => a = x ∧ b = y) := by
    constructor
    · rintro ⟨f,valid,win,other,no⟩
      refine ⟨f,valid,?_,?_⟩
      · rintro a b (⟨rfl,hb⟩ | ⟨rfl,rfl⟩)
        · exact win b hb
        · exact other
      · rintro a b ⟨rfl,rfl⟩
        exact no
    · rintro ⟨f,valid,yes,no⟩
      exact ⟨f,valid,fun z hz => yes _ _ (.inl ⟨rfl,hz⟩),yes _ _ (.inr ⟨rfl,rfl⟩),
        no _ _ ⟨rfl,rfl⟩⟩
  rw [fit,fitsIff first]
  constructor
  · intro no cov
    exact no x y ⟨rfl,rfl⟩ (mono (fun _ _ h => .inl h) ((menu hx).mpr cov))
  · rintro no a b ⟨rfl,rfl⟩ forced
    apply no
    refine forced (Covers M U) ⟨?_,fun _ h => compose h (fun _ c => c)⟩ (included hx)
    rintro a b (e | ⟨_,rfl⟩) _
    · exact included e.2
    · exact included hx

/-- Whenever richer opportunities change what *any* evidence can refute,
two menus already distinguish the accounts. The first may be infinite. -/
theorem twoMenus (first : Generates M ok get) (second : Generates B ok' get') :
    (∀ E N, Fits ok' get' E N → Fits ok get E N) ↔
      ∀ (U : X → Prop) x y, U x → ¬ U y →
        Replay ok' get' U x y → Replay ok get U x y := by
  rw [explanationsIff first second,← transferIff,coverIff]
  constructor
  · intro send U a b mem _ previous
    exact (replayIff first mem).mpr fun c =>
      (replayIff second mem).mp previous (send U ⟨a,mem⟩ b c)
  · rintro test U ⟨a,mem⟩ b cov
    apply Classical.byContradiction
    intro no
    exact (replayIff first mem).mp (test U a b mem (fun m => no (included m))
      ((replayIff second mem).mpr no)) cov

/-- Compared with arbitrary identities, only private outcomes matter.
The premise concerning a different option handles the empty and
singleton universes exactly. -/
theorem privateIff (M : X → T → Prop) : Refines M Eq ↔
    ∀ x y : X, y ≠ x → ∃ t, M x t ∧ ∀ z, M z t → z = x :=
  ⟨fun h x y ne => h x x rfl ⟨y,ne⟩,
    fun h x _ e ⟨y,ne⟩ => by cases e; exact h x y ne⟩

#print axioms included
#print axioms compose
#print axioms menu
#print axioms coverIff
#print axioms transferIff
#print axioms explanationsIff
#print axioms replayIff
#print axioms twoMenus
#print axioms privateIff

end Coverage
