import OneWindow

/-!
Two local votes, neither of which can certify the global issue. Notices
can arrive in any order, include unqualified senders, restart or expire.
The same messages are used for all hidden delivery schedules.
-/
set_option autoImplicit false
namespace JointDecision.JointPoll
open RosterRevoke Hearing OneWindow
open OrganizationalRuleInheritance (voters)

variable {T M : Type}
abbrev Profile := Fin 2 → Prop
def all : Team Nat := fun _ => True

theorem two (w : List Notice) (C : Team Nat) :
    gate late 2 w C ↔ gate late 2 w all ∧ C 1 ∧ C 3 := by
  have voterBound (ids : List Nat) :
      voters late.org ids = [1,3].filter (fun i => ids.contains i) := by
    unfold voters
    have eq : [1,3] = late.org.roster.eraseDups.filter late.org.present.contains := by decide
    rw [eq,List.filter_filter]
    apply List.filter_congr
    exact fun _ _ => Bool.and_comm ..
  constructor
  · intro hit
    refine ⟨increases _ _ _ (fun _ _ => trivial) hit,?_⟩
    obtain ⟨ids,_,bound⟩ := (counts ..).mp hit
    rw [voterBound] at bound
    have size := Nat.le_trans bound (List.Sublist.filter (signs C)
      (show (List.filter (fun i => ids.contains i) [1,3]).Sublist [1,3] from
        List.filter_sublist)).length_le
    rw [← signsIff C 1,← signsIff C 3]
    simp only [List.filter_cons,List.filter_nil] at size
    cases e : signs C 1 <;> cases f : signs C 3 <;> simp [e,f] at size ⊢
  · rintro ⟨hit,u,v⟩
    obtain ⟨ids,eq,bound⟩ := (counts ..).mp hit
    refine (counts ..).mpr ⟨ids,eq,?_⟩
    have on : (voters late.org ids).filter (signs C) = voters late.org ids := by
      apply List.filter_eq_self.mpr
      intro i mem
      rw [voterBound] at mem
      have one := (List.mem_filter.mp mem).1
      simp only [List.mem_cons,List.not_mem_nil,or_false] at one
      rw [signsIff]
      rcases one with rfl | rfl
      · exact u
      · exact v
    rw [on]
    exact Nat.le_trans bound (List.length_filter_le _ _)

/-- For this actual roster we can factor the timing of usable slots from
the local information. This does not hold for general thresholds. -/
theorem both (w : List Notice) (j : Nat) (C : Team Nat) :
    poll late 2 w j C ↔ poll late 2 w j all ∧ C 1 ∧ C 3 := by
  unfold poll Window.lifted
  rw [Window.preIff,Window.preIff]
  constructor
  · rintro ⟨pre,post,eq,h⟩
    obtain ⟨hit,u,v⟩ := (two ..).mp h
    exact ⟨⟨pre,post,eq,hit⟩,u,v⟩
  · rintro ⟨⟨pre,post,eq,h⟩,u,v⟩
    exact ⟨pre,post,eq,(two ..).mpr ⟨h,u,v⟩⟩

def responds (w : T → List Notice) (observe : Nat → Profile → M)
    (vote : Nat → M → Prop) : Signal (Fin 2) T :=
  fun r t j => poll late 2 (w t) j (fun i => vote i (observe i r))

def enoughTime (w : T → List Notice) (cost due : Nat) :=
  ∀ t, ∃ j, j + cost ≤ due ∧ poll late 2 (w t) j all

def different (observe : Nat → Profile → M) :=
  ∀ r, ¬ full r → observe 1 r ≠ observe 1 (fun _ => True) ∨
    observe 3 r ≠ observe 3 (fun _ => True)

def localYes (observe : Nat → Profile → M) (i : Nat) (m : M) :=
  m = observe i (fun _ => True)

/-- Exact execution reduces to a test on live slots and a test on
local records. Neither test may compensate for failure of the other. -/
theorem construct (w : T → List Notice) (observe : Nat → Profile → M)
    (cost due : Nat) (time : enoughTime w cost due) (clear : different observe) :
    prompt cost due (responds w observe (localYes observe)) := by
  constructor
  · intro r t j _ hit
    obtain ⟨_,u,v⟩ := (both ..).mp hit
    exact Classical.byContradiction fun no => (clear r no).elim (fun n => n u) (fun n => n v)
  · intro r yes t
    have eq : r = fun _ => True :=
      funext fun e => propext ⟨fun _ => trivial,fun _ => yes e⟩
    subst r
    obtain ⟨j,le,hit⟩ := time t
    exact ⟨j,le,(both ..).mpr ⟨hit,rfl,rfl⟩⟩

theorem bounds [Nonempty T] (w : T → List Notice) (observe : Nat → Profile → M)
    (cost due : Nat) :
    (∃ vote, prompt cost due (responds w observe vote)) ↔
      enoughTime w cost due ∧ different observe := by
  constructor
  · rintro ⟨vote,ok⟩
    have on := ok.2 _ (fun _ => trivial)
    constructor
    · intro t
      obtain ⟨j,le,h⟩ := on t
      exact ⟨j,le,((both ..).mp h).1⟩
    · intro r no
      obtain ⟨t⟩ := ‹Nonempty T›
      obtain ⟨j,le,h⟩ := on t
      obtain ⟨hit,u,v⟩ := (both ..).mp h
      by_cases eq : observe 1 r = observe 1 (fun _ => True)
      · right
        intro same
        apply no
        apply ok.1 r t j (by omega)
        apply (both ..).mpr
        exact ⟨hit,by rw [eq];exact u,by rw [same];exact v⟩
      · exact .inl eq
  · exact fun h => ⟨_,construct w observe cost due h.1 h.2⟩

theorem liveStep :
    (JointLoss.sys 1).step (JointLoss.sys 1).root (JointLoss.first 1) :=
  ⟨0,id,fun _ => ⟨Or.inr,fun h => h.elim False.elim id⟩⟩

open Concern.Reaction Actuation

/-- A fixed backup selected before any observation, deadline or schedule.
This is precisely the authorization implemented by the actual two voters. -/
theorem coupled (n : Nat) (z : Pulses) (band : (diff z).natAbs < 2*n) (permission : Bool) :
    ∃ backup, ∀ (T M : Type) [Nonempty T] (w : T → List Notice) (observe : Nat → Profile → M)
      (due : Nat),
      let cost := duration n z permission
      let deploy := fun vote => delivers (JointLoss.sys 1) (others 1) (JointLoss.sys 1).root
        (JointLoss.first 1) (prior n) z (install n permission) backup due (responds w observe vote)
      (∃ vote, deploy vote) ↔ enoughTime w cost due ∧ different observe := by
  obtain ⟨backup,_,_,use⟩ := OneWindow.uniform (job := install n permission)
    (anySize 1) liveStep (priorClosed band) (moreTime n permission) (installation n z band permission)
  refine ⟨backup,?_⟩
  intro T M _ w observe due cost deploy
  rw [← bounds]
  exact ⟨fun ⟨vote,good⟩ => ⟨vote,(use T due _).2 ⟨backup,good⟩⟩,
    fun ⟨vote,good⟩ => ⟨vote,(use T due _).1 good⟩⟩

end JointDecision.JointPoll
