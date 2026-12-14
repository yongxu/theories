import RecordLimit

/-!
# The full tests complete finite evidence for disjunctive explanations

A single option may have infinitely many uses in arbitrarily large
diagrams. Its generated products can nevertheless give a finite bound
on the number of substitutes needed to cover all those uses.
-/
set_option autoImplicit false
namespace RecordCompletion

open ChoiceTests FiniteEvidence EvidenceClosure RecordLimit
open Intrinsic.Formation DiagramEvidence ContinuationChoice
universe u v w
variable {H : Type v} {T : Type w} {Y : H → T → Prop} {K : Concern.History H}
  {S : Type u} {P : S → Type u} {V : Type u} {R : Law P V} {X : H → V → Prop}

/-- A finite list of affirmative comparisons can be lifted to finite
records, carrying the original menus and any other signs with them. -/
theorem retain {es : List (H × H)} (p : Part es (yes K)) :
    ∃ os : List (Concern.Record H), (∀ o ∈ os, K o) ∧
      Part es (yes (fun o => o ∈ os)) := by
  induction es with
  | nil => exact ⟨[],(fun _ m => nomatch m),fun _ _ m => nomatch m⟩
  | cons e es ih =>
    obtain ⟨os,inK,all⟩ := ih (fun a b m => p a b (.tail _ m))
    rcases e with ⟨a,b⟩
    obtain ⟨⟨o,h⟩,ch,off⟩ := p a b (.head _)
    refine ⟨o::os,?_,?_⟩
    · intro j m
      cases m with
      | head => exact h
      | tail _ m => exact inK _ m
    · intro x y m
      cases m with
      | head => exact ⟨⟨o,.head _⟩,ch,off⟩
      | tail _ m =>
        obtain ⟨⟨i,k⟩,c,u⟩ := all x y m
        exact ⟨⟨i,.tail _ k⟩,c,u⟩

def Local (Y : H → T → Prop) (K : Concern.History H) :=
  ∀ J : Concern.History H, (∀ o, J o → K o) → Intrinsic.FinitePred J → Accounts Y J

theorem compact (finite : FiniteCovers Y) : Accounts Y K ↔ Local Y K := by
  constructor
  · exact fun fit _ sub _ => shrinks (Y := Hits Y) sub fit
  · intro localFit
    rw [signsIff]
    apply Classical.byContradiction
    intro bad
    obtain ⟨x,y,⟨⟨o,h⟩,r,c⟩,es,sub,force⟩ := (finiteObstruction (direct _) finite).mp bad
    obtain ⟨os,inK,yesJ⟩ := retain (K := K) sub
    have ok : Accounts Y (fun i => i ∈ o::os) := by
      apply localFit _ _ ⟨o::os,fun _ m => m⟩
      intro i m
      cases m with
      | head => exact h
      | tail _ m => exact inK _ m
    refine (fitsIff (direct _)).mp (signsIff.mp ok) x y ⟨⟨o,.head _⟩,r,c⟩ (mono ?_ force)
    intro a b e
    obtain ⟨⟨i,k⟩,p,m⟩ := yesJ a b e
    exact ⟨⟨i,.tail _ k⟩,p,m⟩

theorem fullCovers (base : ∀ y, Basis R (X y)) : FiniteCovers (usable R X) := by
  intro U y cov
  have send := (menuCover R X U y).mp cov
  have su : Covers (supplies R X) U y := by
    rintro v ⟨w,p,s⟩
    obtain ⟨a,m,z,q,t⟩ := send w p
    exact ⟨a,m,z,q,relabels_trans s t⟩
  obtain ⟨vs,all⟩ := base y
  obtain ⟨us,h,pick⟩ := pickList _ su vs
  refine ⟨us,h,(menuCover _ _ _ _).mpr ?_⟩
  intro v p
  obtain ⟨w,m,q,s⟩ := all v p
  obtain ⟨a,i,z,k,t⟩ := pick w m ⟨w,q,relabels_refl _ _⟩
  exact ⟨a,i,z,k,relabels_trans s t⟩

/-- No restriction on the total number or aggregate size of the menus. -/
theorem fromPieces (supply : ∀ y, Basis R (X y)) (localFit : Local (part R X) K) :
    Accounts (usable R X) K :=
  (compact (fullCovers supply)).mpr fun J sub fin => includeFinite J (localFit J sub fin)

theorem completion (ports : FinitePorts P) (out : FiniteOutputs R)
    (supply : ∀ a, Basis R (X a)) (menus : Menus K) :
    Accounts (usable R X) K ↔ Local (part R X) K := by
  constructor
  · intro all J sub fin
    obtain ⟨rs,onJ⟩ := options (fun o j => menus o (sub o j)) fin
    exact (ProbeBank.finiteOffers ports out (fun a _ => supply a) onJ).2.mp
      (shrinks (Y := Hits (usable R X)) sub all)
  · exact fromPieces supply

/-- Even an infinite menu works if a fragment means finitely many
comparisons rather than finitely many entire records. -/
theorem comparisons (ports : FinitePorts P) (out : FiniteOutputs R)
    (supply : ∀ a, Basis R (X a)) :
    Accounts (usable R X) K ↔ Local (part R X) (BinaryEvidence.split K) := by
  rw [← BinaryEvidence.mixed (H := K)]
  exact completion ports out supply (binaryMenus (BinaryEvidence.binary K))

theorem generated (R : Law P V) (ports : FinitePorts P) (out : FiniteOutputs R)
    {K : Concern.History (Tree P)} (menus : Menus K) :
    Accounts (usable R (Builds R)) K ↔ Local (part R (Builds R)) K :=
  completion ports out (fun a => basis R (builds_covered ports out a)) menus

/-- Exact obstruction to using only finite experiments even on infinite
histories. A counterexample, if any, already exists on binary menus. -/
theorem limitIff (ports : FinitePorts P) (out : FiniteOutputs R)
    (supply : ∀ a, Basis R (X a)) :
    (∀ K, Accounts (usable R X) K → Accounts (part R X) K) ↔
      ∀ K, BinaryEvidence.Binary K → Local (part R X) K → Accounts (part R X) K := by
  constructor
  · exact fun send K _ p => send K (fromPieces supply p)
  · intro all
    apply Classical.byContradiction
    intro loss
    obtain ⟨K,b,_,pieces,miss⟩ := (RecordLimit.exact ports out supply).mp loss
    exact miss (all K b fun J sub fin => CommonTest.expand (pieces J sub fin))

theorem coversIff (ports : FinitePorts P) (out : FiniteOutputs R)
    (supply : ∀ a, Basis R (X a)) :
    (∀ K, Accounts (usable R X) K → Accounts (part R X) K) ↔ FiniteCovers (part R X) := by
  constructor
  · rw [ChoiceTests.allIff,← Coverage.transferIff,Coverage.coverIff]
    intro send U y cov
    by_cases nonempty : ∃ a, U a
    · obtain ⟨us,kept,ok⟩ := fullCovers supply U y (send U nonempty y cov)
      exact ⟨us,kept,fun t p => ok ⟨_,t.diag,t.wf⟩ p⟩
    · refine ⟨[],(fun _ m => nomatch m),?_⟩
      intro t p
      obtain ⟨a,m,_⟩ := cov t p
      exact (nonempty ⟨a,m⟩).elim
  · rw [ChoiceTests.allIff,← Coverage.transferIff,Coverage.coverIff]
    intro c U _ y cov
    obtain ⟨us,kept,ok⟩ := c U y cov
    have full := (smallIff ports out ⟨us,fun _ m => m⟩ (fun a _ => supply a)).mp ok
    intro t m
    obtain ⟨a,p,q⟩ := full t m
    exact ⟨a,kept a p,q⟩

/-- Two records already detect any loss if the first menu can be
arbitrary. Thus the finite-menu qualification cannot simply be dropped. -/
theorem largeMenu :
    (∀ K, Accounts (usable R X) K → Accounts (part R X) K) ↔
      ∀ K, Accounts (usable R X) K → Local (part R X) K := by
  constructor
  · exact fun send K h _ sub _ => shrinks (Y := Hits (part R X)) sub (send K h)
  · intro all
    apply Classical.byContradiction
    intro loss
    obtain ⟨U,y,x,hy,h,m⟩ := obstruction.mp loss
    have ok : Accounts (usable R X) (two U hy x) :=
      (twoIff hy x).mpr ((SmallCover.starIff hy).mp (CommonTest.expand h))
    have fin : Intrinsic.FinitePred (two U hy x) := by
      refine ⟨[win U hy,pair x y],?_⟩
      rintro o (rfl|rfl)
      · exact .head _
      · exact .tail _ (.head _)
    exact m ((SmallCover.starIff hy).mpr ((twoIff hy x).mp (all _ ok _ (fun _ e => e) fin)))

#print axioms retain
#print axioms compact
#print axioms fullCovers
#print axioms fromPieces
#print axioms completion
#print axioms comparisons
#print axioms generated
#print axioms limitIff
#print axioms coversIff
#print axioms largeMenu

end RecordCompletion
