import TwoMoments

/- Charging the difference in *physical* harm at the current option's
   own rate. The rate can depend on the mode. No grouping into
   branches or selected response is needed when scoring one endpoint
   against the full menu. -/
set_option autoImplicit false
namespace Concern.Account

variable {I X : Type} (cash : X → Int) (harm rate : X → Nat) (can : I → X → Prop)

def pooled (y : X) := ∃ i, can i y

def priced (y : X) := rate y * harm y
def atRate (v : Nat) (y : X) := v * harm y

noncomputable def basedOnHarm (menu : X → Prop) (x : X) : Int :=
  standing cash (atRate harm (rate x)) menu x

def commonRate := ∀ i x y, can i x → can i y → rate x = rate y

/-- For any way of learning with positive rate every physical harm
    attainable elsewhere is attainable there at no smaller receipt. -/
def covers := ∀ i x, can i x → 0 < rate x →
  ∀ j y, can j y → ∃ z, can i z ∧ harm z = harm y ∧ cash y ≤ cash z

theorem extScore {f g : X → Nat} {menu : X → Prop} {x : X}
    (same : ∀ y, menu y → f y = g y) (hx : menu x) :
    standing cash f menu x = standing cash g menu x := by
  have cond : avoidable cash f menu x ↔ avoidable cash g menu x := by
    constructor <;> rintro ⟨y,hy,h,k⟩ <;> refine ⟨y,hy,?_,?_⟩
    · rwa [← same y hy,← same x hx]
    · rwa [← same y hy,← same x hx]
    · rwa [same y hy,same x hx]
    · rwa [same y hy,same x hx]
  unfold standing after
  by_cases h : avoidable cash f menu x
  · rw [if_pos h,if_pos (cond.mp h),same _ hx]
  · rw [if_neg h,if_neg (mt cond.mpr h)]

theorem localScore (same : commonRate rate can) {i : I} {x : X} (hx : can i x) :
    basedOnHarm cash harm rate (can i) x = standing cash (priced harm rate) (can i) x := by
  apply extScore cash _ hx
  exact fun y hy => congrArg (· * harm y) (same i x y hx hy)

theorem noNewWitness (access : covers cash harm rate can) {i : I} {x : X} (hx : can i x) :
    avoidable cash (atRate harm (rate x)) (pooled can) x ↔
      avoidable cash (atRate harm (rate x)) (can i) x := by
  constructor
  · rintro ⟨y,⟨j,hy⟩,lt,saving⟩
    have pos : 0 < rate x := by
      cases e : rate x with
      | zero => simp [atRate,e] at lt
      | succ => omega
    obtain ⟨z,hz,eq,ge⟩ := access i x hx pos j y hy
    have v : atRate harm (rate x) z = atRate harm (rate x) y :=
      congrArg (rate x * ·) eq
    refine ⟨z,hz,?_,?_⟩ <;> rw [v] <;> omega
  · rintro ⟨y,hy,less,h⟩
    exact ⟨y,⟨i,hy⟩,less,h⟩

theorem sameScore (same : commonRate rate can) (access : covers cash harm rate can)
    {i : I} {x : X} (hx : can i x) :
    basedOnHarm cash harm rate (pooled can) x = standing cash (priced harm rate) (can i) x := by
  rw [← localScore cash harm rate can same hx]
  unfold basedOnHarm standing
  have cond := noNewWitness cash harm rate can access hx
  by_cases h : avoidable cash (atRate harm (rate x)) (pooled can) x
  · rw [if_pos h,if_pos (cond.mp h)]
  · rw [if_neg h,if_neg (mt cond.mpr h)]

/-- One scoring function on the full choice set in the first comparison
    and the remaining options in the second. No chosen path is supplied
    to either evaluation. In particular the first comparison needs no
    access to the grouping of endpoints into second-stage menus. -/
def oneRule (reply : I → X) (i : I) :=
  allowed can reply ∧
  (∀ j, best (basedOnHarm cash harm rate (can j)) (can j) (reply j)) ∧
  best (basedOnHarm cash harm rate (pooled can)) (pooled can) (reply i)

theorem atEitherTime (same : commonRate rate can) (access : covers cash harm rate can)
    (reply : I → X) (i : I) :
    dated cash (priced harm rate) can reply i ↔ oneRule cash harm rate can reply i := by
  constructor
  · intro ok
    have ⟨feasible,inside,_⟩ := (bothDecisions _ _ _ _ _).mp ok
    refine ⟨feasible,?_,?_⟩
    · intro j y hy
      rw [localScore cash harm rate can same hy,localScore cash harm rate can same (feasible j)]
      exact inside j y hy
    · rintro y ⟨j,hy⟩
      rw [sameScore cash harm rate can same access hy,
        sameScore cash harm rate can same access (feasible i)]
      exact whole _ _ _ _ ok hy
  · rintro ⟨feasible,inside,outer⟩
    apply (bothDecisions _ _ _ _ _).mpr
    refine ⟨feasible,?_,?_⟩
    · intro j y hy
      rw [← localScore cash harm rate can same hy,
        ← localScore cash harm rate can same (feasible j)]
      exact inside j y hy
    · intro j
      rw [← sameScore cash harm rate can same access (feasible j),
        ← sameScore cash harm rate can same access (feasible i)]
      exact outer _ ⟨j,feasible j⟩

#print axioms noNewWitness
#print axioms sameScore
#print axioms atEitherTime
end Concern.Account
