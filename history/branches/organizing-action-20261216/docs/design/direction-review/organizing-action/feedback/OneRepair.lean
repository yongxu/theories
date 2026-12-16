import EmptyOrReturn
import UseAgain

set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

/-! Generate the whole interval of possible receiver states on
the earlier desk. The newcomers see neither this first visit nor
whether a correction has already taken place. -/

def oldPair (s openPair : Bool) := [s,if openPair then !s else s]

def oldDesk (w : Work) (s openPair : Bool) :=
  visits false (openDesk w.u) (oldPair s openPair)

def sooner (openPair early : Bool) : Nat := if openPair && early then 1 else 0

def beforeVisit (w : Work) (s openPair early : Bool) : Window w where
  desk := let t := oldDesk w s openPair
          {t with ear := drain t.ear (sooner openPair early)}
  prev := by
    obtain ⟨a,b,_⟩ := (opening w.positive).1
    exact (pages false _ _ a b (by have := w.odd; omega) (oldPair s openPair)
      (by simp [oldPair])).1
  next := by
    obtain ⟨a,b,_⟩ := (opening w.positive).1
    exact (pages false _ _ a b (by have := w.odd; omega) (oldPair s openPair)
      (by simp [oldPair])).2.1

def prepared (s openPair early : Bool) :=
  if openPair then if early then mark (!s) else edge s else []

theorem earlier_balance (w : Work) (s openPair early : Bool) :
    outside (beforeVisit w s openPair early).desk.ear = outside (prepared s openPair early) := by
  have eq : outside (openDesk w.u).ear = outside [] := (opening w.positive).1.2.2
  have word : outside (oldDesk w s openPair).ear = outside (walk [] (oldPair s openPair)) := by
    rw [oldDesk,(actual ..).1,eq_walk eq]
  change outside (drain (oldDesk w s openPair).ear (sooner openPair early)) = _
  cases openPair
  · change outside (oldDesk w s false).ear = _
    rw [word]; cases s <;> rfl
  cases early
  · change outside (oldDesk w s true).ear = _
    rw [word]; cases s <;> rfl
  change outside (spend (oldDesk w s true).ear) = _
  rw [spend,inject_outside,read_outside,word]
  cases s <;> rfl

theorem earlier_range (w : Work) (s openPair early : Bool) :
    size (beforeVisit w s openPair early).desk.ear + sooner openPair early =
      if openPair then 2 else 0 := by
  rw [size,earlier_balance]
  cases s <;> cases openPair <;> cases early <;> decide

theorem obtainable (w : Work) (h : H) (sm : size h ≤ 2) :
    ∃ s a e, outside h = outside (beforeVisit w s a e).desk.ear := by
  have eq (s a e : Bool) := (earlier_balance w s a e).symm
  rcases five h sm with z|z|z|z|z
  · exact ⟨false,false,false,z.trans (eq false false false)⟩
  · exact ⟨false,true,true,z.trans (eq false true true)⟩
  · exact ⟨true,true,true,z.trans (eq true true true)⟩
  · exact ⟨true,true,false,z.trans (eq true true false)⟩
  · exact ⟨false,true,false,z.trans (eq false true false)⟩

/-! Permit one early correction on a real previous visit.
At the old movement deadlines this single new possibility
breaks reliable restoration unless some extra evidence survives. -/

def AfterOld (w : Work) (allow : Bool) (p : Bool → Plan) (f : Choose) :=
  ∀ s a e, (e = false ∨ allow = true) → ∀ d : H,
    let t := (beforeVisit w s a e).desk
    let c := wire d
    let out := p (!c)
    Uses f t.ear (!c) out (surface c t (run t.ear out)) 2 3 4 5 6

theorem same_use {h g : H} (eq : outside h = outside g) (f : Choose)
    (b : Bool) (p : Plan) (z : Bool) :
    Uses f h b p z 2 3 4 5 6 ↔ Uses f g b p z 2 3 4 5 6 := by
  simp only [Uses,elapsed,BackAt,voices,read_outside,(same_plan eq _).1,(same_plan eq _).2,
    eq_walk eq,eq_path eq,eq]

theorem histories (w : Work) (p : Bool → Plan) :
    (∃ f, AfterOld w true p f) ↔ OnPage w 2 2 3 4 5 6 p := by
  constructor
  · rintro ⟨f,ok⟩
    refine ⟨f,?_⟩
    intro win sm d
    obtain ⟨s,a,e,eq⟩ := obtainable w _ sm
    have use := ok s a e (.inr rfl) d
    dsimp only at use ⊢
    rw [readable] at use
    rw [readable,same_use eq,(same_plan eq _).1]
    exact use
  · rintro ⟨f,ok⟩
    refine ⟨f,?_⟩
    intro s a e _ d
    have bound := earlier_range w s a e
    exact ok _ (by split at bound <;> omega) d

def visibleRepair (a e : Bool) : Choose := fun _ => glance (!(a && e))

theorem if_told (w : Work) (s a e b page : Bool) :
    Uses (visibleRepair a e) (beforeVisit w s a e).desk.ear b (briefPlan b) page 2 3 4 5 6 := by
  rw [same_use (earlier_balance w s a e)]
  have trial : Trial (visibleRepair a e) (prepared s a e) b (briefPlan b) 2 3 4 5 6 := by
    cases s <;> cases a <;> cases e <;> cases b <;> decide +kernel
  obtain ⟨cheap,early,before,live,x,y,back,short,paid⟩ := trial
  refine ⟨cheap,early,before,live,selected (visibleRepair a e) _,?_,back,short,paid⟩
  intro z
  cases z
  · exact confirmed x
  · exact confirmed y

theorem one_correction (w : Work) :
    (∃ f : Writer, AfterOld w false briefPlan (fun _ => f)) ∧
    (¬ ∃ p, ∃ f : Writer, AfterOld w true p (fun _ => f)) ∧
    ((∃ p f, AfterOld w true p f) ↔ 1 < size w.u) := by
  refine ⟨⟨glance true,?_⟩,?_,?_⟩
  · intro s a e known d
    have zero := known.resolve_right (by decide)
    subst e
    have eq : visibleRepair a false = fun _ => glance true := by cases a <;> rfl
    rw [← eq]
    exact if_told ..
  · rintro ⟨p,f,ok⟩
    have yes : Transfer 2 3 4 (perform p) := by
      refine ⟨f,?_⟩
      intro h sm b
      obtain ⟨s,a,e,eq⟩ := obtainable w h sm
      have result := ok s a e (.inr rfl) (route b)
      dsimp only at result
      rw [route_sign,← same_use eq] at result
      obtain ⟨_,early,_,live,u,go,back,len,_⟩ := result
      exact ⟨early,live,_,go _,back,len⟩
    have := two_obstruction (by decide : 2 ≤ 2) yes
    omega
  · simp only [histories,material_boundary]

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
