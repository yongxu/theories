import Coverage
import OrderBasis

/-!
# When does failure of a fixed-goal explanation have finite evidence?

The comparison record can be infinite. A finite fragment consists of
individual signed comparisons, not entire menus of unbounded size.
-/
set_option autoImplicit false
namespace FiniteEvidence

open EvidenceClosure Coverage

universe u v w
variable {X : Type u} {T : Type v} {G : Type w} {M : X → T → Prop}
  {E N : X → X → Prop} {x y : X}

/-- Compactness of the specified family of covers, not finiteness
of the entire outcome space. -/
def FiniteCovers (M : X → T → Prop) :=
  ∀ (U : X → Prop) y, Covers M U y →
    ∃ us : List X, (∀ a ∈ us, U a) ∧ Covers M (fun z => z ∈ us) y

def Listed (l : List (X × X)) (a b : X) := (a,b) ∈ l

def Part (l : List (X × X)) (E : X → X → Prop) :=
  ∀ a b, Listed l a b → E a b

def Supported (M : X → T → Prop) (E : X → X → Prop) (x y : X) :=
  ∃ l, Part l E ∧ Forced M (Listed l) x y

private theorem combine {a b : List (X × X)} (p : Part a E) (q : Part b E) :
    Part (a ++ b) E :=
  fun u v m => (List.mem_append.mp m).elim (p u v) (q u v)

private theorem one (h : E x y) : Part [(x,y)] E := by
  intro u v m
  have eq := List.mem_singleton.mp m
  cases eq
  exact h

private theorem together (ys : List X) (each : ∀ z ∈ ys, Supported M E x z) :
    ∃ l, Part l E ∧ ∀ z ∈ ys, Forced M (Listed l) x z := by
  induction ys with
  | nil => exact ⟨[],(fun _ _ h => nomatch h),fun _ h => nomatch h⟩
  | cons z ys ih =>
    obtain ⟨a,pa,ha⟩ := each z (.head _)
    obtain ⟨b,pb,hb⟩ := ih fun _ m => each _ (.tail _ m)
    refine ⟨a ++ b,combine pa pb,?_⟩
    intro w m
    cases m with
    | head => exact mono (fun _ _ h => List.mem_append.mpr (.inl h)) ha
    | tail _ k => exact mono (fun _ _ h => List.mem_append.mpr (.inr h)) (hb _ k)

theorem supported (finite : FiniteCovers M) (h : Forced M E x y) : Supported M E x y := by
  refine h (Supported M E x) ⟨?_,?_⟩ ⟨[],(fun _ _ m => nomatch m),refl _ _ _⟩
  · rintro a b ab ⟨l,p,yes⟩
    refine ⟨l ++ [(a,b)],combine p (one ab),?_⟩
    exact trans (mono (fun _ _ m => List.mem_append.mpr (.inl m)) yes)
      (edge _ (List.mem_append.mpr (.inr (.head _))))
  · intro b cov
    obtain ⟨us,each,small⟩ := finite _ _ cov
    obtain ⟨l,p,yes⟩ := together us each
    exact ⟨l,p,(closed _ _ _).cover b (compose small fun z m => included (yes z m))⟩

theorem supportIff :
    (∀ (E : X → X → Prop) x y, Forced M E x y → Supported M E x y) ↔ FiniteCovers M := by
  refine ⟨?_,fun finite _ _ _ => supported finite⟩
  intro all U b cov
  by_cases some : ∃ x, U x
  · obtain ⟨x,hx⟩ := some
    obtain ⟨l,p,yes⟩ := all _ _ _ ((menu hx).mpr cov)
    let us := x :: l.map Prod.snd
    have part : ∀ z ∈ us, U z := by
      intro z m
      rcases List.mem_cons.mp m with rfl | more
      · exact hx
      obtain ⟨⟨a,y⟩,mem,rfl⟩ := List.mem_map.mp more
      exact (p a y mem).2
    refine ⟨us,part,(menu (U := fun z => z ∈ us) (x := x) (.head _)).mp ?_⟩
    exact mono (fun a z m => ⟨(p _ _ m).1,.tail _ (List.mem_map.mpr ⟨(a,z),m,rfl⟩)⟩) yes
  · refine ⟨[],(fun _ m => nomatch m),?_⟩
    intro t bt
    obtain ⟨z,m,_⟩ := cov t bt
    exact (some ⟨z,m⟩).elim

variable {ok : G → Prop} {get : X → G → Prop}

def EveryFragment (ok : G → Prop) (get : X → G → Prop) (E N : X → X → Prop) :=
  ∀ a b : List (X × X), Part a E → Part b N → Fits ok get (Listed a) (Listed b)

theorem allFragments (fit : Fits ok get E N) : EveryFragment ok get E N := by
  obtain ⟨f,goals,yes,no⟩ := fit
  exact fun _ _ first second => ⟨f,goals,
    fun a b h => yes a b (first a b h),fun a b h => no a b (second a b h)⟩

theorem compactIff (basis : Generates M ok get) :
    (∀ E N, EveryFragment ok get E N → Fits ok get E N) ↔ FiniteCovers M := by
  constructor
  · intro all
    apply supportIff.mp
    intro E x y forced
    apply Classical.byContradiction
    intro no
    let deny := fun a b => a = x ∧ b = y
    have pieces : EveryFragment ok get E deny := by
      intro a b pa pb
      apply (fitsIff basis).mpr
      intro c d n f
      obtain ⟨rfl,rfl⟩ := pb c d n
      exact no ⟨a,pa,f⟩
    exact (fitsIff basis).mp (all E deny pieces) x y ⟨rfl,rfl⟩ forced
  · intro finite E N pieces
    apply (fitsIff basis).mpr
    intro x y n f
    obtain ⟨l,p,proof⟩ := supported finite f
    exact (fitsIff basis).mp (pieces l [(x,y)] p (one n)) x y (.head _) proof

/-- One negative comparison suffices in every finite refutation. -/
theorem finiteObstruction (basis : Generates M ok get) (finite : FiniteCovers M) :
    ¬ Fits ok get E N ↔ ∃ x y, N x y ∧ Supported M E x y := by
  constructor
  · intro no
    apply Classical.byContradiction
    intro absent
    exact no ((fitsIff basis).mpr fun x y n f => absent ⟨x,y,n,supported finite f⟩)
  · rintro ⟨x,y,n,l,p,f⟩ fit
    exact (fitsIff basis).mp fit x y n (mono p f)

theorem pickList {U : X → Prop} (y : X) (h : Covers M U y)
    (ts : List T) : ∃ us : List X, (∀ a ∈ us, U a) ∧
      ∀ t ∈ ts, M y t → ∃ a ∈ us, M a t := by
  induction ts with
  | nil => exact ⟨[],(fun _ m => nomatch m),fun _ m => nomatch m⟩
  | cons t ts ih =>
    obtain ⟨us,p,yes⟩ := ih
    by_cases yt : M y t
    · obtain ⟨a,ua,at'⟩ := h _ yt
      refine ⟨a::us,?_,?_⟩
      · intro b m
        cases m with
        | head => exact ua
        | tail _ more => exact p b more
      · intro s m hit
        cases m with
        | head => exact ⟨a,.head _,at'⟩
        | tail _ more =>
          obtain ⟨z,mem,ok⟩ := yes s more hit
          exact ⟨z,.tail _ mem,ok⟩
    · refine ⟨us,p,?_⟩
      intro s m hit
      cases m with
      | head => exact (yt hit).elim
      | tail _ more => exact yes s more hit

theorem finiteOutcomes (finite : ∀ x, Intrinsic.FinitePred (M x)) : FiniteCovers M := by
  intro U y h
  obtain ⟨ts,cover⟩ := finite y
  obtain ⟨us,part,hit⟩ := pickList y h ts
  exact ⟨us,part,fun t yt => hit t (cover t yt) yt⟩

#print axioms supported
#print axioms supportIff
#print axioms allFragments
#print axioms compactIff
#print axioms finiteObstruction
#print axioms pickList
#print axioms finiteOutcomes

end FiniteEvidence
