import ContactMemory
import BeforeAndAfterTheWithdrawal

/-! Use the very same history that generated the two alternative makers.
No phase information is written. The letters below describe the external
encounters whose effects are to be checked. They are not inputs to a reader. -/
set_option autoImplicit false
namespace ContinuationChoice.Encounter.Field
open Composite Finset
open JointDecision.Attempts.Futures.Handoff
open Four Shared

set_option maxRecDepth 4096

def seed := Scene.start source
def formed := evolves seed Shared.prior
def fixed : State M := {a,h,e,d,c,f}

structure Ready (s : Scene M) : Prop where
  present : fixed ⊆ s.stock
  spare : a*f ∉ s.stock
  tracks : (s.cell a).odd = false ↔ v ∈ s.stock
  speaker : (s.cell c).odd = true
  clear : (s.cell f).last = false
  noH : ((s.cell h).last && (s.cell a).odd) = false
  noD : ((s.cell d).last && (s.cell e).odd) = false

variable {s : Scene M}

theorem products : a*h = v ∧ c*f = v ∧ e*d = u :=
  ⟨Shared.identicalSteps.2.1,Shared.identicalSteps.2.2.1,by decide⟩

theorem possible {x y : M} (all : fixed ⊆ s.stock) (on : enabled fixed x y) :
    enabled s.stock x y := ⟨all on.1,all on.2.1,on.2.2⟩

set_option maxHeartbeats 3000000 in
theorem formation :
    Live source Shared.prior ∧ formed.stock = Absence.intact ∧
    silent seed Shared.prior = true ∧ Ready formed := by
  have real := (Shared.Absence.laterMaterial false false).1
  rw [Absence.occur,live_append,live_append] at real
  refine ⟨real.1.1,genuine seed _,by decide,?_⟩
  constructor <;> decide

inductive Change where
  | first
  | second
  deriving DecidableEq

def Change.call : Change → Call M
  | .first => (e,d)
  | .second => (a,h)

theorem fixedAfter {x y : M} (all : fixed ⊆ s.stock) (on : enabled s.stock x y)
    (outside : x*y ∉ fixed) : fixed ⊆ (touch s (x,y)).stock := by
  intro i old
  have diff : i ≠ x*y := fun eq => outside (eq ▸ old)
  change i ∈ step s.stock x y
  rw [step,if_pos on,other _ diff]
  exact all old

theorem invariant (p : Ready s) (j : Change) :
    enabled s.stock j.call.1 j.call.2 ∧ fires s j.call = false ∧ Ready (touch s j.call) := by
  cases j with
  | first =>
    have on := possible p.present (show enabled fixed e d by decide)
    have same (i : M) (k : i ≠ u) : i ∈ (touch s (e,d)).stock ↔ i ∈ s.stock := by
      change i ∈ step s.stock e d ↔ _
      rw [step,if_pos on,products.2.2,other _ k]
    have keep (i : M) (l : i ≠ e) (r : i ≠ d) (z : i ≠ e*d) :=
      away s i l r z
    refine ⟨on,?_,fixedAfter p.present on (by decide),?_,?_,?_,?_,?_,?_⟩
    · simp [fires,input,Change.call,on,p.noD]
    · exact fun h => p.spare ((same _ (by decide : a*f ≠ u)).mp h)
    · rw [Change.call,keep a (by decide) (by decide) (by decide),same v (by decide)]
      exact p.tracks
    · rw [Change.call,keep c (by decide) (by decide) (by decide)]
      exact p.speaker
    · rw [Change.call,keep f (by decide) (by decide) (by decide)]
      exact p.clear
    · rw [Change.call,keep h (by decide) (by decide) (by decide),
        keep a (by decide) (by decide) (by decide)]
      exact p.noH
    · rw [Change.call,received on,sent on]
      simp
  | second =>
    have on := possible p.present (show enabled fixed a h by decide)
    have keep (i : M) (l : i ≠ a) (r : i ≠ h) (z : i ≠ a*h) :=
      away s i l r z
    refine ⟨on,?_,fixedAfter p.present on (by decide),?_,?_,?_,?_,?_,?_⟩
    · simp [fires,input,Change.call,on,p.noH]
    · change a*f ∉ step s.stock a h
      rw [step,if_pos on,products.1,other _ (by decide : a*f ≠ v)]
      exact p.spare
    · rw [Change.call,sent on]
      change (!(s.cell a).odd) = false ↔ v ∈ step s.stock a h
      rw [step,if_pos on,products.1,target,← p.tracks]
      simp
    · rw [Change.call,keep c (by decide) (by decide) (by decide)]
      exact p.speaker
    · rw [Change.call,keep f (by decide) (by decide) (by decide)]
      exact p.clear
    · rw [Change.call,received on,sent on]
      simp
    · rw [Change.call,keep d (by decide) (by decide) (by decide),
        keep e (by decide) (by decide) (by decide)]
      exact p.noD

theorem during (p : Ready s) (L : List Change) :
    Live s.stock (L.map Change.call) ∧ silent s (L.map Change.call) = true ∧
    Ready (evolves s (L.map Change.call)) := by
  induction L generalizing s with
  | nil => exact ⟨trivial,rfl,p⟩
  | cons i L ih =>
    obtain ⟨on,off,ok⟩ := invariant p i
    obtain ⟨used,unheard,end'⟩ := ih ok
    rw [List.map_cons]
    refine ⟨?_,by simp [silent,off,unheard],end'⟩
    cases i <;> exact ⟨on,used⟩

def history (L : List Change) := Shared.prior ++ L.map Change.call
def arrive (L : List Change) := evolves seed (history L)

theorem fromStart (L : List Change) :
    Live source (history L) ∧ silent seed (history L) = true ∧ Ready (arrive L) := by
  obtain ⟨start,_,off,p⟩ := formation
  obtain ⟨used,quiet,last⟩ := during p L
  have join (t : Scene M) (A B : Script M) (h : silent t A = true) :
      silent t (A ++ B) = silent (evolves t A) B := by
    induction A generalizing t with
    | nil => rfl
    | cons i A ih =>
      simp only [silent,Bool.and_eq_true,Bool.not_eq_true'] at h
      simp only [List.cons_append,silent,h.1,Bool.not_false,Bool.true_and,ih _ h.2]
      rfl
  rw [history,live_append,join _ _ _ off]
  unfold arrive history evolves
  rw [List.foldl_append]
  rw [show run source Shared.prior = formed.stock from (genuine seed _).symm]
  exact ⟨⟨start,used⟩,quiet,last⟩

end ContinuationChoice.Encounter.Field
