import ChoiceTests
import GoalLanguage

/-!
# Must different picks use exactly the same test?

A raw goal names one operation. A general goal can name a set of
operations, and succeeds as soon as one of them works. In either case
the same family is used for the entire record.
-/
set_option autoImplicit false
namespace CommonTest

open SignedChoices ConcernTransfer ChoiceTests EvidenceClosure
universe u v
variable {X : Type u} {T : Type v} {W : X → T → Prop} {H : Concern.History X}

def Raw (W : X → T → Prop) (H : Concern.History X) :=
  ByEnds (menu H) (pick H) (reject H) (fun _ => True) W

theorem rawIff :
    Raw W H ↔ ∀ y x, no H y x →
      ∃ t, W x t ∧ ¬ W y t ∧ ∀ a b, yes H a b → W b t → W a t := by
  unfold Raw
  rw [byEndsIff _ _ _ (anchors H),GoalLanguage.witnesses]
  constructor
  · intro h y x n
    obtain ⟨t,⟨_,ok⟩,hit,miss⟩ := h y x n
    exact ⟨t,hit,miss,ok⟩
  · intro h y x n
    obtain ⟨t,hit,miss,ok⟩ := h y x n
    exact ⟨t,⟨trivial,ok⟩,hit,miss⟩

theorem expand (raw : Raw W H) : Accounts W H := by
  rw [signsIff,GoalLanguage.witnesses]
  intro y x n
  obtain ⟨t,hit,miss,ok⟩ := rawIff.mp raw y x n
  refine ⟨fun u => u = t,⟨trivial,?_⟩,⟨t,hit,rfl⟩,?_⟩
  · rintro a b e ⟨_,v,rfl⟩
    exact ⟨_,ok a b e v,rfl⟩
  · rintro ⟨_,v,rfl⟩
    exact miss v

theorem oneRaw (o : Concern.Record X) :
    Raw W (only o) ↔ ∀ y, o.rejected y →
      ∃ t, (∀ x, o.picked x → W x t) ∧ ¬ W y t := by
  rw [rawIff]
  constructor
  · intro h y ry
    obtain ⟨x,p⟩ := o.somePick
    obtain ⟨t,v,m,ok⟩ := h y x ⟨⟨o,rfl⟩,ry,p⟩
    exact ⟨t,fun z h => ok z x ⟨⟨o,rfl⟩,h,o.pickOffered p⟩ v,m⟩
  · rintro h y x ⟨⟨_,rfl⟩,ry,p⟩
    obtain ⟨t,all,m⟩ := h y ry
    refine ⟨t,all _ p,m,?_⟩
    rintro a b ⟨⟨_,rfl⟩,pa,_⟩ _
    exact all _ pa

/-- Force one nonconstant success pattern P using two actual records.
One makes every member of P best and y explicitly not best. The other
has y best among all options outside P. -/
def pattern (P : X → Prop) {a y : X} (pa : P a) (ny : ¬ P y) : Concern.History X :=
  let first : Concern.Record X := ⟨fun _ => True,P,(· = y),⟨a,pa⟩,
    fun _ => trivial,fun _ => trivial⟩
  fun o => o = first ∨ o = win (fun z => ¬ P z) ny

theorem patternIff {P : X → Prop} {a y : X} (pa : P a) (ny : ¬ P y) :
    Raw W (pattern P pa ny) ↔ ∃ t, ∀ z, W z t ↔ P z := by
  rw [rawIff]
  constructor
  · intro h
    obtain ⟨t,hit,miss,ok⟩ := h y a ⟨⟨_,.inl rfl⟩,rfl,pa⟩
    refine ⟨t,fun z => ⟨?_,?_⟩⟩
    · exact fun v => Classical.byContradiction fun nz =>
        miss (ok y z ⟨⟨_,.inr rfl⟩,rfl,nz⟩ v)
    · exact fun p => ok z a ⟨⟨_,.inl rfl⟩,p,trivial⟩ hit
  · rintro ⟨t,same⟩ u v ⟨⟨o,ho⟩,ru,pv⟩
    rcases ho with rfl | rfl
    · have eq : u = y := ru
      refine ⟨t,(same _).mpr pv,fun hu => ny (eq ▸ (same _).mp hu),?_⟩
      rintro x z ⟨⟨j,hj⟩,px,mz⟩ vz
      rcases hj with rfl | rfl
      · exact (same _).mpr px
      · exact (mz ((same _).mp vz)).elim
    · exact False.elim ru

universe w
variable {G : Type w} {D : X → G → Prop}

/-- The criterion for arbitrary signed comparisons remains necessary even
if all evidence must be realizable by verified menus with a pick. -/
theorem transfer :
    (∀ H, Raw D H → Raw W H) ↔
      GoalLanguage.Replaces (fun _ => True) (fun _ => True) D (fun _ => True) W := by
  constructor
  · rintro send g _ ⟨a,_,hit⟩ ⟨y,_,miss⟩
    let P := fun z => D z g
    have src : Raw D (pattern P hit miss) :=
      (patternIff (P := P) hit miss).mpr ⟨g,fun _ => Iff.rfl⟩
    obtain ⟨t,same⟩ := (patternIff (P := P) hit miss).mp (send _ src)
    exact ⟨t,trivial,fun z _ => same z⟩
  · intro replace H
    unfold Raw
    rw [byEndsIff _ _ _ (anchors H),byEndsIff _ _ _ (anchors H)]
    exact GoalLanguage.globalIff.mpr replace _ _

/-- All unions of success sets which are neither empty nor universal
must already occur as single tests. -/
theorem unionIff :
    (∀ H, Accounts W H → Raw W H) ↔
      ∀ g, (∃ a, Hits W a g) → (∃ y, ¬ Hits W y g) →
        ∃ t, ∀ z, W z t ↔ Hits W z g := by
  rw [show Accounts W = Raw (Hits W) from rfl,transfer]
  constructor
  · rintro h g ⟨a,p⟩ ⟨y,m⟩
    obtain ⟨t,_,eq⟩ := h g trivial ⟨a,trivial,p⟩ ⟨y,trivial,m⟩
    exact ⟨t,fun z => eq z trivial⟩
  · rintro h g _ ⟨a,_,p⟩ ⟨y,_,m⟩
    obtain ⟨t,eq⟩ := h g ⟨a,p⟩ ⟨y,m⟩
    exact ⟨t,trivial,fun z _ => eq z⟩

#print axioms rawIff
#print axioms expand
#print axioms oneRaw
#print axioms patternIff
#print axioms transfer
#print axioms unionIff

end CommonTest
