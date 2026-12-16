import OnlyAtTwo
import WhenAPromiseIsPossible

/-! An independent reading of the three commitments with no zero-
or one-attempt obligation. Two overlapping families of old uses
are specified only at time two. Both together cover every such use.
Any successful policy can be decoded without reading the requests. -/
set_option autoImplicit false
namespace InTime.Arrivals.Remainder
open DihedralGroup Composite JointDecision.Attempts.Futures Missing

/-- Each family includes all uses not calling for the opposite
direction. In particular neither requires a specific intermediate. -/
def family (i : Bool) (g : Uses) := direction (!i) ∉ g.val

theorem exhaustive (g : Uses) : family true g ∨ family false g := by
  by_cases a : direction false ∈ g.val
  · right
    change direction true ∉ g.val
    intro b
    exact neverBoth _ g.property
      ⟨b,fun h => (by decide : direction false ∉ larger true) (h a)⟩
      ⟨a,fun h => (by decide : direction true ∉ larger false) (h b)⟩
  exact .inl a

def backs (s t : State M) (i : Bool) := ∀ g : Uses, family i g → serves s t g.val 2

def delivers (r : Terms) (p : Decision) :=
  action (firstStock p) (secondStock p) p.take (if deadline r then 2 else 3) ∧
  ∀ i : Bool, r (some i) → backs (firstStock p) (secondStock p) i

theorem supplies {r : Terms} {m : Term} (no : ¬r m) : delivers r (offer m) := by
  have ok := works no
  refine ⟨ok.2.1,?_⟩
  intro i need g inSet
  cases m with
  | none =>
    have l : firstStock (offer none) = left := stage true
    have t : secondStock (offer none) = right := stage false
    rw [l,t];exact (samePowers _ _).mpr g.property
  | some j =>
    have ne : i ≠ j := fun eq => no (eq ▸ need)
    have value : (!i) = j := by cases i <;> cases j <;> simp_all
    rw [(givenSign j).1,(givenSign j).2,allUses j g.property]
    exact fun d => inSet (value.symm ▸ d.1)

open Classical in
noncomputable def missingFamily (s t : State M) : Term :=
  if h : ∃ i, ¬backs s t i then some h.choose else none

theorem necessary {r : Terms} {p : Decision} (ok : delivers r p) :
    ¬r (missingFamily (firstStock p) (secondStock p)) := by
  unfold missingFamily;split
  · next h => exact fun used => h.choose_spec (ok.2 h.choose used)
  next covers =>
    intro fast
    have f := ok.1
    have e : deadline r = true := by simp [deadline,fast]
    rw [e,if_pos rfl] at f
    have prepared : builds (firstStock p) (secondStock p) := ⟨p.give,rfl,rfl⟩
    apply stillImpossible prepared ⟨p.take true,p.take false,f⟩
    intro g
    have all := not_exists.mp covers
    rcases exhaustive g with l | t
    · exact (Classical.byContradiction (all true) : backs _ _ true) g l
    exact (Classical.byContradiction (all false) : backs _ _ false) g t

theorem allBundles (r : Terms) : (∃ p, delivers r p) ↔ termsPossible r := by
  rw [proper]
  exact ⟨fun ⟨_,h⟩ => ⟨_,necessary h⟩,fun ⟨_,h⟩ => ⟨_,supplies h⟩⟩

def accepted (r : Terms) (p : Decision) := termsPossible r → delivers r p
def reviewed (r : Terms) : Option Decision → Prop
  | none => ¬termsPossible r
  | some p => delivers r p

theorem receiving {I V : Type} (view : Terms → I → V) (lost : (I → Prop) → Prop) :
    possible view lost accepted ↔ possible view lost promised := by
  rw [promisedIff]
  constructor
  · rintro ⟨p,h⟩
    exact ⟨fun z => missingFamily (firstStock (p z)) (secondStock (p z)),
      fun r l e ok => necessary (h r l e ok)⟩
  rintro ⟨m,h⟩
  exact ⟨fun z => offer (m z),fun r l e ok => supplies (h r l e ok)⟩

theorem reviewing {I V : Type} (view : Terms → I → V) (lost : (I → Prop) → Prop) :
    possible view lost reviewed ↔ possible view lost checked := by
  rw [checkedIff]
  constructor
  · rintro ⟨p,h⟩
    refine ⟨fun z => (p z).map (fun d => missingFamily (firstStock d) (secondStock d)),?_⟩
    intro r l e
    have ok := h r l e
    dsimp only
    cases eq : p (erase l (view r)) with
    | none => rw [eq] at ok;exact (allThree r).mp ok
    | some act => rw [eq] at ok;exact necessary ok
  rintro ⟨m,h⟩
  refine ⟨fun z => (m z).map offer,?_⟩
  intro r l e
  have ok := h r l e
  dsimp only
  cases eq : m (erase l (view r)) with
  | none => rw [eq] at ok;exact (allThree r).mpr ok
  | some i => rw [eq] at ok;exact supplies ok

theorem inTime {I : Type} [DecidableEq I] (access : I → Terms) (pairs : List (I × I))
    (loss : (I → Prop) → Prop) :
    (selectable access pairs loss accepted ↔ atMostOneHidden pairs access loss) ∧
    (selectable access pairs loss reviewed ↔ Spread.survives pairs access loss) := by
  rw [← twoOfThree,← everyTerm]
  simp only [selectable,receiving,reviewing,and_self]

end InTime.Arrivals.Remainder
