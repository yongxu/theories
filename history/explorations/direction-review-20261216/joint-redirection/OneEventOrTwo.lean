import ByTheSameRule
import OnChanges

/-! Two further contacts in either case. The observer participates in neither. Only grouping marks which two losses occurred together. -/
set_option autoImplicit false
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset Composite.Ties.Returns
set_option maxRecDepth 4096

namespace Second

def splitFirst := Ties.act expanded (P,U)
def splitLast := Ties.act splitFirst (B,T)
def otherLast := Ties.act twoOpen (T,W)
def atK (s : Site) := Ties.view s {K}
def lostUK : Finset (Call G) := {(U,K),(K,U)}

theorem twoByTwo :
    Withdrawal expanded (T,X) ∧ enabled twoOpen.here T W ∧ Visible twoOpen (T,W) ∧
    Withdrawal expanded (P,U) ∧ Withdrawal splitFirst (B,T) ∧
    (∀ e ∈ ([(T,X),(T,W),(P,U),(B,T)] : List (Call G)), ¬touches K e) ∧
    U ∉ otherLast.here ∧ X ∈ otherLast.here ∧ W ∈ otherLast.here ∧
    U ∈ splitLast.here ∧ X ∉ splitLast.here ∧ W ∉ splitLast.here := by decide

def without (s : Site) (fs : Finset (Call G)) :=
  {s with parents := s.parents \ fs}

theorem twoLocalChanges :
    (∀ f ∈ lostUK, f ∈ (atK expanded).parents) ∧
    atK twoOpen = without (atK expanded) lostUK ∧
    atK otherLast = atK twoOpen ∧
    atK splitFirst = without (atK expanded) {(U,K)} ∧
    atK splitLast = without (atK splitFirst) {(K,U)} ∧
    atK splitLast = atK otherLast := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · decide
  all_goals simp only [scene_eq];decide

def grouped (b : Bool) : List (List (Call G)) :=
  if b then [[(U,K),(K,U)]] else [[(U,K)],[(K,U)]]

theorem nothingElse (b : Bool) :
    let s := if b then twoOpen else splitFirst
    let t := if b then otherLast else splitLast
    let batches := [(atK expanded).parents \ (atK s).parents,
      (atK s).parents \ (atK t).parents]
    batches.filter (· ≠ ∅) = (grouped b).map List.toFinset ∧
    (grouped b).flatten = [(U,K),(K,U)] ∧ (X ∈ t.here ↔ b = true) := by
  cases b <;> decide

theorem sameUngrouped {I : Type*} (m : I) (decideAtK : I → List (Call G) → Site → Bool) :
    ¬ ∀ b : Bool, let t := if b then otherLast else splitLast
                  decideAtK m (grouped b).flatten (atK t) = true ↔ X ∈ t.here := by
  intro ok
  have yes := (ok true).mpr ((nothingElse true).2.2.mpr rfl)
  have no := (ok false).mp
  change decideAtK m (grouped false).flatten (atK splitLast) = true → X ∈ splitLast.here at no
  rw [twoLocalChanges.2.2.2.2.2] at no
  exact Bool.false_ne_true ((nothingElse false).2.2.mp (no yes))

theorem recordAsItChanges :
    learn K expanded twoOpen = {X,W} ∧
    learn K expanded splitFirst = ∅ ∧ learn K splitFirst splitLast = ∅ ∧
    learn K expanded splitLast = {X,W} := by decide

theorem actualBook (u : Bool) (l : Script G) (go : (keptNet u).running l) (i : G) :
    let z := Net.blank root
    let p := incoming ++ firstAction u :: l
    Net.readNotices i (Ties.view root {i}) ∅ (Net.notices i z ∅ p) =
      Net.owned i (traceNotes onHand (retained u) l) := by
  have a : held root ∅ := by simp [held]
  have h := Net.localReading (z := Net.blank root) i a (incoming ++ firstAction u :: l)
  rw [Net.executeAsRead (sameReader u l go)] at h
  simpa only [Net.owned,filter_empty,image_empty] using h


/-- The first attempted padding step does not work. It alters a waiting end at K. -/
theorem failedAttempt :
    let t := Ties.act twoOpen (T,L)
    (atK t).parents = (atK twoOpen).parents ∧
    (L,true,K) ∈ (atK twoOpen).later ∧ (L,true,K) ∉ (atK t).later ∧
    (C,K) ∈ (atK t).calls ∧ (C,K) ∉ (atK twoOpen).calls := by decide

def alternatives (b : Bool) : Script G :=
  if b then [(T,X),(T,W)] else [(P,U),(B,T)]

theorem withdrawStep {z : Net G} {f : Call G} {b : Notes G} (h : Withdrawal z.site f) :
    (z.byReport b f).site = Ties.act z.site f := by
  have ok : Net.recognized z.site b f := Or.inl (h.2.2 h.1 h.2.1)
  rw [Net.byReport,if_pos h.1,if_pos ok,Ties.act,if_pos h.1,if_pos h.2.1]
  rfl

theorem twoReports (z : Net G) (f g : Call G) (b : Notes G) (s t : Site)
    (h : Withdrawal z.site f) (k : Withdrawal s g)
    (a : Ties.act z.site f = s) (c : Ties.act s g = t) :
    ((z.execute b [f,g]).1.site,(z.execute b [f,g]).2,Net.notices K z b [f,g]) =
      (t,revise (revise b z.site f s) s g t,
      Net.recordChange K z.site (Net.change K z.site f s) ++
      Net.recordChange K s (Net.change K s g t)) := by
  have site := (withdrawStep (b := b) h).trans a
  have k' : Withdrawal (z.byReport b f).site g := by rw [site];exact k
  have site' (d : Notes G) : ((z.byReport b f).byReport d g).site = t := by
    rw [withdrawStep k',site,c]
  simp only [Net.execute,Net.notices,List.append_nil,site',site,Net.track,
    if_pos h.1,if_pos k.1]

theorem localLen (s t : Site) (f : Call G) (away : ¬touches K f) :
    (Net.recordChange K s (Net.change K s f t)).length =
      if atK t = atK s then 0 else 1 := by
  unfold atK
  by_cases eq : Ties.view t {K} = Ties.view s {K} <;>
    simp [Net.recordChange,Net.change,away,eq]

theorem received (b : Bool) :
    let z := Net.blank expanded
    let path := alternatives b
    let t := z.execute oldNotes path
    t.1.site = (if b then otherLast else splitLast) ∧
      (Net.notices K z oldNotes path).length = (if b then 1 else 2) ∧
      (X ∈ Net.owned K t.2 ↔ b = true) ∧ (W ∈ Net.owned K t.2 ↔ b = true) := by
  let read := fun p : Site × Notes G × List (Net.Notice G) =>
    p.1 = (if b then otherLast else splitLast) ∧
      p.2.2.length = (if b then 1 else 2) ∧
      (X ∈ Net.owned K p.2.1 ↔ b = true) ∧ (W ∈ Net.owned K p.2.1 ↔ b = true)
  change read (((Net.blank expanded).execute oldNotes (alternatives b)).1.site,
    ((Net.blank expanded).execute oldNotes (alternatives b)).2,Net.notices K (Net.blank expanded) oldNotes (alternatives b))
  unfold read
  cases b
  · rw [show alternatives false = [(P,U),(B,T)] by rfl,
      twoReports (Net.blank expanded) (P,U) (B,T) oldNotes splitFirst splitLast twoByTwo.2.2.2.1 twoByTwo.2.2.2.2.1 rfl rfl]
    refine ⟨rfl,?_,?_,?_⟩
    · have a : atK splitFirst ≠ atK expanded := by simp only [ne_eq,scene_eq];decide
      have c : atK splitLast ≠ atK splitFirst := by simp only [ne_eq,scene_eq];decide
      change (Net.recordChange K expanded (Net.change K expanded (P,U) splitFirst) ++
        Net.recordChange K splitFirst (Net.change K splitFirst (B,T) splitLast)).length = 2
      rw [List.length_append,localLen _ _ _ (by decide),localLen _ _ _ (by decide),
        if_neg a,if_neg c]
    all_goals rw [Net.isMine,reviseHere,reviseHere,show (Net.blank expanded).site = expanded from rfl,
      recordAsItChanges.2.1,recordAsItChanges.2.2.1];decide
  rw [show alternatives true = [(T,X),(T,W)] by rfl,
    twoReports (Net.blank expanded) (T,X) (T,W) oldNotes twoOpen otherLast twoByTwo.1 (by decide) two_replies.2.1 rfl]
  refine ⟨rfl,?_,?_,?_⟩
  · have a : atK twoOpen ≠ atK expanded := by simp only [ne_eq,scene_eq];decide
    change (Net.recordChange K expanded (Net.change K expanded (T,X) twoOpen) ++
      Net.recordChange K twoOpen (Net.change K twoOpen (T,W) otherLast)).length = 1
    rw [List.length_append,localLen _ _ _ (by decide),localLen _ _ _ (by decide),
      if_neg a,if_pos twoLocalChanges.2.2.1]
  all_goals rw [Net.isMine,reviseHere,reviseHere,show (Net.blank expanded).site = expanded from rfl,
      recordAsItChanges.1];decide

end Second

end Composite.Possibility.Four.Echo.Linked.Crossing
