import DistinguishingParticipants

/-! From joint, all-prefix observations on the same anonymous
contact channels. Incomplete samples need not have the right
maxima, even if every plan in the sample is a genuine reunion. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Blind
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s : State G}
    {d : Scene s} {K : Plan G → Prop}

def covers (d : Scene s) (K : Plan G → Prop) :=
  ∀ x : Partner d, ∃ p, K p ∧ kept d p = rest x

theorem observedIff (cost : costly d) (ok : ∀ p, K p → succeeds d p) :
    covers d K ↔ ∀ q, frontier d K q ↔ frontier d (succeeds d) q := by
  have all := fun q => sharp cost (r := q) (K := succeeds d)
    (fun _ h => h.succeeds) (fun _ h => h)
  constructor
  · intro yes q
    rw [all]
    constructor
    · rintro ⟨⟨p,h,rfl⟩,best⟩
      obtain ⟨x,sub⟩ := (classification cost _).mp (attained (ok p h))
      obtain ⟨r,w,eq⟩ := yes x
      exact ⟨x,(best r w (by rw [eq];exact sub)).symm.trans eq⟩
    rintro ⟨x,rfl⟩
    exact ⟨yes x,fun p h => maximal cost x (ok p h)⟩
  intro same x
  exact ((same _).mpr ((all _).mpr ⟨x,rfl⟩)).1

abbrev Profile (d : Scene s) (K : Plan G → Prop) :=
  {a : Link s → Prop // frontier d K a}

theorem decode (cost : costly d) (ok : ∀ p, K p → succeeds d p) (yes : covers d K) :
    ∃ f : Partner d ≃ Profile d K,
      (∀ x i, ¬(f x).val i ↔ touches i x.val.val) ∧
      (∀ x y, overlap (f x).val (f y).val ↔ enabled s x.val.val y.val.val) := by
  let read : Partner d → Profile d K := fun x =>
    ⟨rest x,yes x,fun p h => maximal cost x (ok p h)⟩
  have inj : Function.Injective read :=
    fun _ _ eq => sameIdentity cost (congrArg Subtype.val eq)
  have onto : Function.Surjective read := by
    intro q
    have full := ((observedIff cost ok).mp yes q.val).mp q.property
    obtain ⟨x,h⟩ := (sharp cost (fun _ r => r.succeeds) (fun _ h => h)).mp full
    exact ⟨x,Subtype.ext h.symm⟩
  exact ⟨Equiv.ofBijective read ⟨inj,onto⟩,fun _ _ => not_not,concur cost⟩

/-- Take just one exact reunion. It gives one maximal profile
although it misses the maximum corresponding to every other partner. -/
theorem tooFew (cost : costly d) (x : Partner d) :
    ∃ p, reunited d p ∧
      (∀ q, frontier d (· = p) q ↔ q = rest x) ∧ ¬covers d (· = p) := by
  obtain ⟨p,h,eq⟩ := physically cost x
  refine ⟨p,h,fun q => ⟨?_,?_⟩,?_⟩
  · rintro ⟨⟨r,rfl,rfl⟩,_⟩;exact eq
  · rintro rfl
    exact ⟨⟨p,rfl,eq⟩,fun r e _ => e.symm ▸ eq⟩
  intro all
  obtain ⟨closed,_,_⟩ := (lossExactly (Subset.refl _) d.absent d.attainable).mp cost
  have act : x.val.val*d.goal ≠ d.goal*x.val.val := x.property
  let y : Partner d := ⟨⟨_,(closed _ x.val.property act).1⟩,(stillActive act).1⟩
  obtain ⟨r,rfl,e⟩ := all y
  have ne := (different act).1
  exact ne (congrArg (fun a : Partner d => a.val.val) (sameIdentity cost (eq.symm.trans e)))

/-- Outside the conflict there is one maximal row, even with access
to all successful plans. -/
theorem uninformative (free : ¬costly d) (r : Link s → Prop) :
    frontier d (succeeds d) r ↔ r = (fun _ => True) := by
  obtain ⟨p,⟨a,l⟩,b,t⟩ := Classical.byContradiction free
  have success : succeeds d p := ⟨a,b⟩
  obtain ⟨left,right⟩ := (bothStarts d p p).mp ⟨l,t⟩
  have full : ∀ i, kept d p i := fun i k h => ⟨left k h i,right k h i⟩
  have eq : kept d p = (fun _ => True) := funext fun i => eq_true (full i)
  constructor
  · rintro ⟨_,best⟩
    exact (best p success (fun i _ => full i)).symm.trans eq
  rintro rfl
  exact ⟨⟨p,success,eq⟩,fun _ _ sub => funext fun i => eq_true (sub i trivial)⟩

end JointDecision.Attempts.Futures.Handoff.Blind
