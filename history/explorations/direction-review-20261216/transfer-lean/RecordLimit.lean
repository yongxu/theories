import IsolatingRun

/-!
# A lost explanation always has a witness with one exclusion

For an arbitrary alternative language the same star works. For locally
finite formation, every finite fragment still has an explanation in the
smaller language using only single finite experiments.
-/
set_option autoImplicit false
namespace RecordLimit

open ChoiceTests CommonTest BinaryEvidence EvidenceClosure SmallCover
open Intrinsic.Formation DiagramEvidence ContinuationChoice ProbeBank
universe u v w z
variable {H : Type v} {T : Type w} {G : Type z} {Y : H → T → Prop} {Z : H → G → Prop}
  {K J : Concern.History H}

theorem shrinks (sub : ∀ o, J o → K o) (fit : Raw Y K) : Raw Y J := by
  apply rawIff.mpr
  rintro a b ⟨⟨i,h⟩,ra,pb⟩
  obtain ⟨t,p,m,ok⟩ := rawIff.mp fit a b ⟨⟨i,sub i h⟩,ra,pb⟩
  refine ⟨t,p,m,?_⟩
  rintro x y ⟨⟨j,k⟩,px,my⟩
  exact ok x y ⟨⟨j,sub j k⟩,px,my⟩

def Menus (K : Concern.History H) :=
  ∀ o, K o → Intrinsic.FinitePred o.offered

theorem binaryMenus (bin : Binary K) : Menus K := by
  intro o h
  obtain ⟨x,y,rfl|rfl⟩ := bin _ h
  · exact ⟨[x,y],fun a e => by simpa using (show a = x ∨ a = y from e)⟩
  · exact ⟨[x,y],fun a e => by simpa using (show a = x ∨ a = y from e)⟩

theorem options (menus : Menus K) (fin : Intrinsic.FinitePred K) :
    ∃ rs : List H, On (fun a => a ∈ rs) K := by
  obtain ⟨ls,all⟩ := fin
  have cover (o : Concern.Record H) : ∃ xs : List H, K o → ∀ a, o.offered a → a ∈ xs := by
    by_cases h : K o
    · obtain ⟨xs,m⟩ := menus _ h
      exact ⟨xs,fun _ => m⟩
    · exact ⟨[],fun k => (h k).elim⟩
  exact ⟨ls.flatMap fun o => Classical.choose (cover o),fun o h a m =>
    List.mem_flatMap.mpr ⟨o,all _ h,Classical.choose_spec (cover o) h a m⟩⟩

theorem starBinary (U : H → Prop) (x y : H) : Binary (star U y x) := by
  rintro _ (rfl | ⟨b,_,_,rfl⟩)
  · exact ⟨_,_,.inr rfl⟩
  · exact ⟨_,_,.inl rfl⟩

theorem obstruction :
    ¬ (∀ K, Accounts Y K → Accounts Z K) ↔
      ∃ (U : H → Prop) (y x : H), U y ∧ Raw Y (star U y x) ∧ ¬ Accounts Z (star U y x) := by
  constructor
  · intro loss
    apply Classical.byContradiction
    intro none
    apply loss
    rw [ChoiceTests.allIff,← Coverage.transferIff,Coverage.coverIff]
    rintro U ⟨y,m⟩ x cov
    exact Classical.byContradiction fun miss =>
      none ⟨U,y,x,m,(rawStar m).mpr (uncovered.mp miss),
        fun p => (starIff m).mp p cov⟩
  · rintro ⟨U,y,x,_,haveOne,miss⟩ send
    exact miss (send _ (expand haveOne))

theorem lift (send : ∀ K, Raw Y K → Raw Z K) : ∀ K, Accounts Y K → Accounts Z K := by
  apply Classical.byContradiction
  intro loss
  obtain ⟨U,y,x,_,h,m⟩ := obstruction.mp loss
  exact m (expand (send _ h))

variable {S : Type u} {P : S → Type u} {V : Type u} {R : Law P V} {X : H → V → Prop}

def Fragments (Y : H → T → Prop) (K : Concern.History H) :=
  ∀ J : Concern.History H, (∀ o, J o → K o) → Intrinsic.FinitePred J → Raw Y J

theorem pieces (ports : FinitePorts P) (out : FiniteOutputs R)
    (supply : ∀ y, Basis R (X y)) (menus : Menus K) (haveOne : Raw (usable R X) K) :
    Fragments (part R X) K := by
  intro J sub fin
  obtain ⟨rs,onJ⟩ := options (fun o j => menus o (sub o j)) fin
  exact (finiteOffers ports out (fun a _ => supply a) onJ).1.mp (shrinks sub haveOne)

theorem exact (ports : FinitePorts P) (out : FiniteOutputs R)
    (supply : ∀ y, Basis R (X y)) :
    ¬ (∀ K, Accounts (usable R X) K → Accounts (part R X) K) ↔
      ∃ K, Binary K ∧ Raw (usable R X) K ∧ Fragments (part R X) K ∧ ¬ Accounts (part R X) K := by
  constructor
  · intro loss
    obtain ⟨U,y,x,_,h,m⟩ := obstruction.mp loss
    have b := starBinary U x y
    exact ⟨_,b,h,pieces ports out supply (binaryMenus b) h,m⟩
  · rintro ⟨K,_,h,_,m⟩ send
    exact m (send K (expand h))

#print axioms shrinks
#print axioms binaryMenus
#print axioms options
#print axioms starBinary
#print axioms obstruction
#print axioms lift
#print axioms pieces
#print axioms exact

end RecordLimit
