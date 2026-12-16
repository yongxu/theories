import PhaseReading
import HistoryTime

/-!
# Four questions about one unmodified history

Change only the information allowed in a goal. An endpoint may
fail to support any explanation. Exact elapsed time can force every
attainable goal to be met. An optimal online code forces two goals
which are never met. The joint reading admits both accounts.
-/
set_option autoImplicit false
namespace RouteViews

open Intrinsic Intrinsic.System Possibility FutureRegions Ongoing Fulfillment
open Beforehand Prospective ReadingRoute ReadingSize DelayTest Unfinished
open OnlineReading ForcedPhase PhaseEnds PhaseReading HistoryTime

universe u
variable {S : Type u} {D : System S} {s : Sequence D}
  {a : S} {time : S → Nat} {report : S → Bool}

theorem timeMatch (tick : Tick D time) (s : Sequence D)
    {t : S} (r : D.Reach (s.atTime 0) t) : ∃ n, time t = time (s.atTime n) := by
  induction r with
  | refl => exact ⟨0,rfl⟩
  | tail _ e ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n+1,(tick e).trans ((congrArg Nat.succ h).trans (tick (s.step n)).symm)⟩

theorem timeOnly (env : Supply D a time even) (obs : RecordsStops a s) :
    Possible s time ∧ ¬ SomeDelayed s time := by
  refine ⟨⟨_,(accounts env obs).1.1,?_⟩,?_⟩
  · rintro _ ⟨n,rfl⟩ x h y eq
    exact Nat.le_trans h (Nat.le_of_eq eq)
  · rintro ⟨f,h,p,m,r,no⟩
    obtain ⟨u,w,hit⟩ := r 0
    obtain ⟨n,z⟩ := timeMatch env.tick s w
    exact no ⟨n,h.2 _ m u hit _ z⟩

theorem joint (bit : Signal D report) (env : Supply D a time even)
    (obs : RecordsStops a s) :
    let q := fun x => (time x,report x)
    (∃ f, Fits s q f ∧ ∀ p, f p → Hit s p) ∧ AllDelayed s q := by
  obtain ⟨⟨fit,hit⟩,⟨other,never⟩⟩ := accounts env obs
  refine ⟨⟨_,⟨fit,?_⟩,hit⟩,⟨_,⟨other,?_⟩,⟨_,true,rfl⟩,?_⟩⟩
  · rintro _ ⟨n,rfl⟩ x h y eq
    exact Nat.le_trans h (Nat.le_of_eq (congrArg Prod.fst eq))
  · rintro _ ⟨b,rfl⟩ x ⟨d,m⟩ y e
    have er : report x = report y := congrArg Prod.snd e
    have et : time x = time y := congrArg Prod.fst e
    exact ⟨fun l => d ((bit x).mp (er.trans ((bit y).mpr l))),(congrArg even et.symm).trans m⟩
  · exact fun p m => ⟨fun n => (never p m n).1,fun ⟨n,h⟩ => (never p m n).2 h⟩

theorem finite (obs : RecordsStops a s) (offer : CanEnd s)
    {k : Nat} {q : S → Fin k} (ok : Possible s q) :
    AllDelayed s q ∧ ForcedDelay s q := by
  have many : Repeated s := by
    intro n
    obtain ⟨x,h,d⟩ := offer n
    exact ⟨n,Nat.le_refl _,x,(obs.2 n x).mpr ⟨h,d⟩⟩
  have force := RouteReadings.finite s q many
    ⟨List.finRange _,fun _ _ => List.mem_finRange _⟩
  obtain ⟨f,fit⟩ := ok
  exact ⟨(allIff s q).mpr ⟨f,fit,force f fit⟩,force⟩

variable {r : Sequence D.history}

theorem choices (br : Branches D) (obs : RecordsStops D.history.root r) : CanEnd r :=
  fun n => (HistoryTime.lift br (Prospective.active obs.1 n) (goes r n)).2

theorem endpointOnly (dir : DirectedAt D D.root) (obs : RecordsStops D.history.root r)
    (offer : CanEnd r) : ¬ Possible r endpoint := by
  rintro ⟨f,fit⟩
  obtain ⟨x,e,d⟩ := offer 0
  obtain ⟨p,k,no,later⟩ := lateSplit dir fit.1 ((obs.2 0 x).mpr ⟨e,d⟩) d
  obtain ⟨t,_,_,_,_,eq,yes⟩ := later 0
  exact no (fit.2 p k t yes x eq)

theorem clock (D : System S) : Flips D.history (fun x => even (age x)) := by
  intro x y e
  change even (age x) ≠ even (age y)
  rw [tick D e]
  exact Ne.symm (switch _)

/-- The minimal online account must use these two distinctions
at the reachable histories. Here the clock comes from the original
history construction, not a clock reading supplied to the updater. -/
theorem minimal {code : D.History → Fin 4} {signal : D.History → Bool}
    (bit : Signal D.history signal) (obs : RecordsStops D.history.root r) (offer : CanEnd r)
    (law : Updates D.history signal code) {f} (ok : Fits r code f) :
    IncludesBoth r (fun x => even (age x)) f := by
  have alt : Alternates D.history (r.atTime 0) (fun x => even (age x)) :=
    fun _ _ _ e => clock D e
  exact necessary r alt bit (exactFor r bit law obs offer ok alt) offer obs ok

/-- A single run witnesses the different conclusions at once. The
projections of the signed evidence and the step relation are fixed. -/
theorem sameRun (br : Branches D) (start : Live D D.root) (dir : DirectedAt D D.root)
    {signal : D.History → Bool} (bit : Signal D.history signal) :
    ∃ r : Sequence D.history, RecordsStops D.history.root r ∧ Repeated r ∧
      ¬ Possible r endpoint ∧
      (Possible r age ∧ ¬ SomeDelayed r age) ∧
      (∃ q : D.History → Fin 4, Updates D.history signal q ∧
        Possible r q ∧ ForcedDelay r q) ∧
      let both := fun x => (age x,signal x)
      (∃ f, Fits r both f ∧ ∀ p, f p → Hit r p) ∧ AllDelayed r both := by
  obtain ⟨s,h⟩ := existsRun (supply br) ((HistoryTime.available _).mpr start)
  have offer := choices br h
  obtain ⟨q,law,ok⟩ := fourEnough bit (clock D) h offer
  exact ⟨s,h,HistoryTime.repeated br h,endpointOnly dir h offer,timeOnly (supply br) h,
    ⟨q,law,ok,(finite h offer ok).2⟩,joint bit (supply br) h⟩

#print axioms timeMatch
#print axioms timeOnly
#print axioms joint
#print axioms finite
#print axioms choices
#print axioms endpointOnly
#print axioms clock
#print axioms minimal
#print axioms sameRun

end RouteViews
