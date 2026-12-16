import SignedMemory
import FutureRegions
import SharedPolicy

/-!
# A finite record for every later request and revision

For all persistent goals in a bare process, a finite bound on the
number of incompatible futures is necessary and sufficient, even
without a common starting point. A bound for a single refutation
and a bound for the whole reusable record are different claims.
-/
set_option autoImplicit false
namespace RegionalMemory

open EvidenceClosure DisclosedEnds FiniteEvidence EvidenceSize FutureRegions
open RecordMemory SignedMemory Intrinsic

universe u v
variable {S : Type u} {D : System S} {us : List S}

/-- Meet in a region and then continue to a witness of the goal. -/
theorem incidence (ok : Complete D us) {p : S → Prop} (stable : Possibility.Persistent D p)
    (x : S) :
    future D x p ↔ ∃ t ∈ us, future D t p ∧ D.Bounded x t := by
  constructor
  · rintro ⟨s,xs,ps⟩
    obtain ⟨t,m,v,sv,tv⟩ := ok.2 s
    exact ⟨t,m,⟨v,tv,stable sv ps⟩,v,xs.trans sv,tv⟩
  · rintro ⟨t,m,⟨v,tv,pv⟩,z,xz,tz⟩
    obtain ⟨w,vw,zw⟩ := ok.1 t m v z tv tz
    exact ⟨w,xz.trans zw,stable vw pv⟩

theorem patterns (ok : Complete D us) :
    ∃ ps : List (S → Prop), ps.length = 2 ^ us.length ∧
      ∀ p, Possibility.Persistent D p → column (future D) p ∈ ps := by
  let test := fun t x => D.Bounded x t
  refine ⟨mix test us,SignedMemory.length _ _,?_⟩
  intro p v
  have eq : column (future D) p = (fun x => ∃ t ∈ us, future D t p ∧ D.Bounded x t) :=
    funext fun x => propext (incidence ok v x)
  rw [eq]
  exact mixed test us (fun t => future D t p)

theorem options (ok : Complete D us) :
    ∃ rs : List ((S → Prop) → Prop), rs.length = 2 ^ us.length ∧
      ∀ x, row (Possibility.Persistent D) (future D) x ∈ rs := by
  let test := fun t p => Possibility.Persistent D p ∧ future D t p
  refine ⟨mix test us,SignedMemory.length _ _,?_⟩
  intro x
  have eq : row (Possibility.Persistent D) (future D) x =
      (fun p => ∃ t ∈ us, D.Bounded x t ∧ test t p) := by
    funext p
    apply propext
    constructor
    · rintro ⟨v,h⟩
      obtain ⟨t,m,hit,b⟩ := (incidence ok v x).mp h
      exact ⟨t,m,b,v,hit⟩
    · rintro ⟨t,m,b,v,h⟩
      exact ⟨v,(incidence ok v x).mpr ⟨t,m,h,b⟩⟩
  rw [eq]
  exact mixed test us (D.Bounded x)

theorem patternsIff :
    Intrinsic.FinitePred (Realized (Possibility.Persistent D) (future D)) ↔
      ∃ k, Width D k := by
  constructor
  · rintro ⟨ps,all⟩
    refine ⟨ps.length+1,(EvidenceSize.exactIff D ps.length).mp ?_⟩
    intro E x y f
    obtain ⟨es,len,part,keep⟩ := bounded ps (fun g v => all _ ⟨g,v,rfl⟩) E
    exact ⟨es,len,part,(consequences (bare D) keep _ _).mpr f⟩
  · rintro ⟨k,w⟩
    obtain ⟨ts,_,ok⟩ := (sizeIff D k).mp w
    obtain ⟨ps,_,all⟩ := patterns ok
    refine ⟨ps,?_⟩
    rintro _ ⟨p,h,rfl⟩
    exact all _ h

theorem comparisonsIff :
    (∀ E, ∃ es, Part es E ∧ ∀ x y, Forced D.Bounded (Listed es) x y ↔ Forced D.Bounded E x y) ↔
      ∃ k, Width D k :=
  (comparisonIff (bare D)).trans patternsIff

theorem signedIff :
    Sufficient (Possibility.Persistent D) (future D) ↔ ∃ k, Width D k :=
  SignedMemory.exactIff.trans patternsIff

/-- A uniform upper bound, not claimed optimal. The selected records
reproduce the entire family of explanations, including at inconsistent
histories. Goal validity and attainability stay fixed on both sides. -/
theorem boundedRecord (ok : Complete D us) (E N : S → S → Prop) :
    ∃ es ns : List (S × S), es.length ≤ 2 ^ us.length ∧
      ns.length ≤ 2 ^ us.length * 2 ^ us.length ∧ Part es E ∧ Part ns N ∧
      ∀ f, Explains (Possibility.Persistent D) (future D) (Listed es) (Listed ns) f ↔
        Explains (Possibility.Persistent D) (future D) E N f := by
  obtain ⟨ps,lp,all⟩ := patterns ok
  obtain ⟨es,len,part,keep⟩ := bounded ps all E
  obtain ⟨rs,lr,every⟩ := options ok
  obtain ⟨ns,nlen,np,neg⟩ := representatives rs every N
  rw [lp] at len
  rw [lr] at nlen
  refine ⟨es,ns,len,nlen,part,np,?_⟩
  intro f
  constructor
  · rintro ⟨v,yes,no⟩
    refine ⟨v,?_,?_⟩
    · intro a b e g m
      have good : Eligible (Possibility.Persistent D) (future D) (Listed es) g :=
        ⟨v _ m,fun s t h => yes s t h g m⟩
      rw [keep] at good
      exact good.2 a b e
    · intro a b n h
      obtain ⟨x,y,q,l,r⟩ := neg a b n
      exact no x y q ((SignedMemory.same v l r).mpr h)
  · exact fun h => ⟨h.1,fun x y m => h.2.1 _ _ (part _ _ m),fun x y m => h.2.2 _ _ (np _ _ m)⟩

open Dao.Core.Handoff Responsible Horizon SharedPolicy

/-- Extract the record *before* the next comparisons, requests, channel
and policy problem are known. The right hand side checks the denials
as well as every interaction horizon, so an inconsistent record cannot
pass by vacuity. The menu is finite at each request and range. -/
theorem handoff (ok : Complete D us) (E N : S → S → Prop) :
    ∃ es ns : List (S × S), es.length ≤ 2 ^ us.length ∧
      ns.length ≤ 2 ^ us.length * 2 ^ us.length ∧ Part es E ∧ Part ns N ∧
      ∀ (P Q : S → S → Prop) {Y R A O : Type v}
        (L : Channel Y R A O) (due : Range Y → R → Prop)
        (care : R → Y → Y → S → S → Prop) (start : Range Y), Menu L due →
        let fits := Explains (Possibility.Persistent D) (future D)
          (fun x y => E x y ∨ P x y) (fun x y => N x y ∨ Q x y)
        let order := Forced D.Bounded (fun x y => Listed es x y ∨ P x y)
        ((∃ f, fits f) ∧ ∀ f, fits f →
          ∃ r, Serves L due (guard care (Preserves (future D) f)) start r) ↔
        ((∀ x y, Listed ns x y ∨ Q x y → ¬ order x y) ∧
          ∀ n, through L due (guard care order) n start) := by
  obtain ⟨es,ns,le,ln,pe,pn,same⟩ := boundedRecord ok E N
  refine ⟨es,ns,le,ln,pe,pn,?_⟩
  intro P Q Y R A O L due care start menu
  have eq := funext fun f => propext (extend same P Q f)
  dsimp only
  rw [← eq]
  let E' := fun x y => Listed es x y ∨ P x y
  let N' := fun x y => Listed ns x y ∨ Q x y
  have valid := fitsIff (E := E') (N := N') (bare D)
  constructor
  · rintro ⟨fit,each⟩
    exact ⟨valid.mp fit,(SharedPolicy.finiteIff L due care (bare D) fit menu).mp
      ((common L due care fit).mp each)⟩
  · rintro ⟨no,pass⟩
    have fit := valid.mpr no
    exact ⟨fit,(common L due care fit).mpr
      ((SharedPolicy.finiteIff L due care (bare D) fit menu).mpr pass)⟩

#print axioms incidence
#print axioms patterns
#print axioms options
#print axioms patternsIff
#print axioms comparisonsIff
#print axioms signedIff
#print axioms boundedRecord
#print axioms handoff

end RegionalMemory
