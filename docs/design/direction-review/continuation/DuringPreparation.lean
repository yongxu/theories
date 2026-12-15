import WhenToPassBack

/-!
Does permission arrive too late if the next round has started?
An unmatched preparation may leave an extra product on the scene.
Check the actual old requests, changes and replacements with it present.
-/

set_option autoImplicit false
namespace ContinuationChoice.Encounter.Field.Renew.Together
open Composite Finset
open JointDecision.Attempts JointDecision.Attempts.Futures
open Handoff Handoff.Four Handoff.Four.Local Handoff.Several
set_option maxRecDepth 4096
namespace During

variable {z x y : M} {n : Fin 8} {T : State M} {μ : Shared.Field M}

/-- Sufficient for an extra item to affect neither participation nor the
product of this encounter. The same contact may be enabled or missed. -/
def untouched (z : M) (p : Call M) :=
  p.1 ≠ z ∧ p.2 ≠ z ∧ p.1*p.2 ≠ z

private theorem sameContact (h : untouched z (x,y)) (T : State M) :
    enabled (insert z T) x y ↔ enabled T x y := by simp [enabled,h.1,h.2.1]

private theorem changed (h : untouched z (x,y)) (T : State M) :
    step (insert z T) x y = insert z (step T x y) := by
  rw [step,step,if_congr (sameContact h T) rfl rfl]
  split
  · ext i
    by_cases e : i = x*y
    · subst i
      simp [h.2.2]
    rw [other _ e,mem_insert,mem_insert,other _ e]
  rfl

private theorem sameTrace (L : Script M) (clear : ∀ p ∈ L, untouched z p)
    (T : State M) (μ : Shared.Field M) :
    run (insert z T) L = insert z (run T L) ∧
    Shared.written (insert z T) μ L = Shared.written T μ L ∧
    (Shared.written T μ L z).sent = (μ z).sent ∧
    (Live T L → Live (insert z T) L) ∧
    (∀ P, keptDuring P T L → keptDuring (insert z P) (insert z T) L) := by
  induction L generalizing T μ with
  | nil => exact ⟨rfl,rfl,rfl,id,fun _ h => insert_subset_insert z h⟩
  | cons p L ih =>
    obtain ⟨x,y⟩ := p
    have h := clear (x,y) (List.mem_cons_self ..)
    have update : Shared.tick (insert z T) μ x y = Shared.tick T μ x y :=
      if_congr (sameContact h T) rfl rfl
    have stay : Shared.tick T μ x y z = μ z := by
      rw [Shared.tick]
      split
      · exact Shared.untouched μ z h.1.symm h.2.1.symm h.2.2.symm
      rfl
    obtain ⟨a,b,c,d,e⟩ := ih (fun _ m => clear _ (List.mem_cons_of_mem _ m))
      (step T x y) (Shared.tick T μ x y)
    simp only [run,Shared.written,Live,keptDuring,changed h,update,sameContact h]
    exact ⟨a,b,c.trans (congrArg Shared.Tag.sent stay),fun v => ⟨v.1,d v.2⟩,
      fun P v => ⟨insert_subset_insert z v.1,e P v.2⟩⟩

private theorem sameVoice (off : (μ z).sent = false) (T : State M) :
    Shared.active (insert z T) μ = Shared.active T μ := by
  funext i
  by_cases e : i = z
  · subst i; simp [Shared.active,Shared.live,off]
  simp [Shared.active,e]

/-- Check all the sites and products used by an old request, a change
or any of the replacement schedules, including intermediate products. -/
structure Aside (z : M) : Prop where
  question : ∀ n i, untouched z (key n,goal i)
  toggle : ∀ i, untouched z (pairOf i)
  leave : ∀ n, untouched z (startPair n)
  replace : ∀ n o, ∀ p ∈ Shared.prep n o, untouched z p

private theorem productAside : Aside (a*f) := by
  constructor <;> unfold untouched <;> decide

private theorem oldQuestion (h : Aside z) (n : Fin 8) (i : Bool) (T : State M) :
    firstRead (insert z T) (talk i (key n)) = firstRead T (talk i (key n)) ∧
    path (insert z T) 2 (talk i (key n)) = path T 2 (talk i (key n)) := by
  have eq := sameContact (h.question n i) T
  constructor
  · exact decide_eq_decide.mpr eq
  simp only [talk,Roles.attempt,Option.getD,probeThenMake,path,if_congr eq rfl rfl]
  split <;> rfl

/-- Run the old protocol in the enlarged stock. This includes questions
on both branches of the probe and a genuine change of speaker. -/
theorem keepExtra (h : Aside z) (off : (μ z).sent = false) (start : Shared.stays n T μ)
    (E : List Shared.Event) : Shared.handlesAll (insert z T) μ E := by
  induction E generalizing n T μ with
  | nil =>
    rw [Shared.handlesAll,sameVoice off]
    exact Shared.chosen start
  | cons ev E ih =>
    cases ev with
    | ask i =>
      rw [Shared.handlesAll,sameVoice off]
      refine ⟨Shared.chosen start,fun x now => ?_⟩
      obtain rfl := Shared.actualName start now
      let p := talk i (key n)
      let L := path T 2 p
      have skip : ∀ u ∈ L, untouched z u := by
        unfold L p
        rw [(receives start.1 i).2.1]
        intro u m
        simp only [List.mem_cons,List.not_mem_nil,or_false] at m
        rcases m with rfl|rfl
        · exact h.question n i
        split
        · exact h.question n i
        exact h.toggle i
      obtain ⟨back,record,still,_,kept⟩ := sameTrace L skip T μ
      obtain ⟨read,called⟩ := oldQuestion h n i T
      have endAt : finish (insert z T) 2 p = insert z (finish T 2 p) := by
        rw [finish,show path (insert z T) 2 p = L from called]
        exact back
      obtain ⟨result,done,ready⟩ := start.answer now i
      change (firstRead _ p = true ↔ _) ∧ endsAt _ _ _ _ p ∧
        Shared.handlesAll (finish _ _ p) (Shared.written _ _ (path _ _ p)) _
      unfold p at *
      rw [read,mem_insert,or_iff_right (h.question n i).2.1,endAt,called,record]
      refine ⟨result,⟨?_,?_⟩,ih (still.trans off) ready⟩
      · rw [called]
        exact kept _ done.1
      rw [endAt,done.2,insert_comm]
    | toggle i =>
      have use : ∀ p ∈ [pairOf i], untouched z p := by
        intro p m
        rw [List.mem_singleton.mp m];exact h.toggle i
      obtain ⟨back,record,still,live,_⟩ := sameTrace _ use T μ
      have on := enabledMore (oldWithin start.1) (oldPair i).1
      have goalNe := (h.question n i).2.1
      rw [Shared.handlesAll]
      rw [back,record,mem_insert,mem_insert,or_iff_right goalNe,or_iff_right goalNe]
      refine ⟨live ⟨on,trivial⟩,?_,ih (still.trans off) (start.change i)⟩
      rw [run,run,step,if_pos on,(oldPair i).2,target]
    | replace m o =>
      rw [Shared.handlesAll,sameVoice off]
      refine ⟨⟨n,⟨start.1.2.2,(Shared.solo start).1⟩,
        fun j active => Shared.distinctChoices (Shared.actualName start active)⟩,?_⟩
      intro j act
      have eq := Shared.distinctChoices (Shared.actualName start act)
      subst j
      have use : ∀ p ∈ startPair n :: Shared.prep m o, untouched z p := by
        intro p here
        rcases List.mem_cons.mp here with rfl|rest
        · exact h.leave n
        exact h.replace m o p rest
      have first : ∀ p ∈ [startPair n], untouched z p := by
        intro p here
        rw [List.mem_singleton.mp here];exact h.leave n
      obtain ⟨left,before,silent,_⟩ := sameTrace _ first T μ
      obtain ⟨back,record,still,live,_⟩ := sameTrace _ use T μ
      obtain ⟨lost,no⟩ := Shared.unmade start
      obtain ⟨all,endAt,ready⟩ := Shared.canReplace start m o
      have erase : (insert z T).erase (key n) = insert z (T.erase (key n)) := by
        ext i
        simp only [mem_erase,mem_insert]
        have ne := (h.question n true).1
        grind
      dsimp only
      rw [left,before,sameVoice (silent.trans off),back,record,sameVoice (still.trans off),erase]
      exact ⟨congrArg (insert z) lost,Shared.noAnswer no,live all,
        (congrArg (insert z) endAt).trans (insert_comm ..),
        ⟨ready.1.2.2,(Shared.solo ready).1⟩,ih (still.trans off) ready⟩

/-- A half-finished preparation can add a*f to the usual range. Track
its actual sending record instead of declaring it ineligible. -/
def inProgress (n : Fin 8) (T : State M) (μ : Shared.Field M) :=
  base n ⊆ T ∧ T ⊆ insert (a*f) (full n) ∧ (a*f ∈ T → (μ (a*f)).sent = false)

private theorem extra : ∀ n, a*f ∉ full n := by decide

private theorem startHere (b : within n T) (μ : Shared.Field M) : inProgress n T μ :=
  ⟨b.1,b.2.trans (subset_insert ..),fun m => False.elim (extra n (b.2 m))⟩

private theorem inStep (b : inProgress n T μ) (m : (x,y) ∈ allowed) :
    inProgress n (step T x y) (Shared.tick T μ x y) := by
  have products : ∀ n, ∀ p ∈ allowed, p.1*p.2 ∉ base n ∧
      p.1*p.2 ∈ insert (a*f) (full n) ∧ a*f ≠ p.1 ∧ a*f ≠ p.2 := by decide
  obtain ⟨out,here,l,r⟩ := products n (x,y) m
  by_cases on : enabled T x y
  · rw [step,if_pos on,Shared.tick,if_pos on]
    refine ⟨fun i mi => (other T (show i ≠ x*y from fun e => out (e ▸ mi))).mpr (b.1 mi),
      fun i mi => ?_,fun present => ?_⟩
    · by_cases e : i = x*y
      · exact e.symm ▸ here
      exact b.2.1 ((other T e).mp mi)
    by_cases e : a*f = x*y
    · rw [e,Shared.clearProduct _ on.2.2]
      rfl
    rw [Shared.untouched _ _ l r e]
    exact b.2.2 ((other T e).mp present)
  rwa [step,if_neg on,Shared.tick,if_neg on]

private theorem inSeries (b : inProgress n T μ) (L : Script M) (ok : ∀ p ∈ L, p ∈ allowed) :
    inProgress n (run T L) (Shared.written T μ L) := by
  induction L generalizing T μ with
  | nil => exact b
  | cons p L ih =>
    obtain ⟨x,y⟩ := p
    exact ih (inStep b (ok _ (List.mem_cons_self ..)))
      (fun _ m => ok _ (List.mem_cons_of_mem _ m))

private theorem canResume (b : inProgress n T μ) (w : waiting n μ) (E : List Shared.Event) :
    Shared.handlesAll T μ E := by
  have small : within n (T.erase (a*f)) := by
    constructor
    · intro i m
      have sub : base n ⊆ full n := subset_union_left
      exact mem_erase.mpr ⟨fun e => extra n (e ▸ sub m),b.1 m⟩
    intro i m
    obtain ⟨ne,inside⟩ := mem_erase.mp m
    exact (mem_insert.mp (b.2.1 inside)).resolve_left ne
  have start := available w small
  by_cases m : a*f ∈ T
  · have kept := keepExtra productAside (b.2.2 m) start E
    rwa [insert_erase m] at kept
  rw [erase_eq_of_notMem m] at start
  exact Shared.beyond start E

/-- Nothing in this result picks a stopping point or gives permission
to stop. It works for every physical prefix, including an odd number of
preparations and the gap between a request and its immediate repeat. -/
theorem anyCut (b : within n T) (w : waiting n μ) (L : Script M)
    (ok : ∀ p ∈ L, p ∈ allowed) (E : List Shared.Event) :
    Shared.handlesAll (run T L) (Shared.written T μ L) E :=
  canResume (inSeries (startHere b μ) L ok)
    ⟨stillStanding w.1 _ _ ok,notReset μ w.2 _ _ ok⟩ E

/-- At the end of beat t read the actual stock and old memory. No list
of completed rounds and no predicted endpoint is passed to the old rule. -/
def atBeat (r : Round) (R : List Round) (t : Nat) (E : List Shared.Event) :=
  let A := (performed origin (Shared.prior ++ (r::R).flatMap script)).take t
  Shared.handlesAll (run origin.scene.stock A) (Shared.bare origin.scene.stock A) E

theorem afterCompletion {r : Round} (no : Change.second ∉ r.1)
    (R : List Round) {t : Nat} (le : Receipt.finish r ≤ t) (E : List Shared.Event) :
    atBeat r R t E := by
  let s := Shared.prior.foldl act origin
  let μ := recordedAt origin (fun _ => Shared.fresh) Shared.prior
  let next := (script r).foldl act s
  let ν := recordedAt s μ (script r)
  obtain ⟨off,ok,_⟩ := originalOrder r []
  have start : performed origin Shared.prior = Shared.prior := by
    simpa only [List.append_nil,performed] using passQuiet origin Shared.prior [] off
  have here : within 3 s.scene.stock ∧ before false μ ∧ standing 3 μ := by
    unfold s μ recordedAt
    rw [start,born.1]
    exact firstConditions
  have b : within 3 next.scene.stock := by
    have endAt := inRange here.1 ok
    simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using endAt
  have live : ∀ p ∈ performed s (script r), p ∈ allowed := by
    intro p m
    apply allAllowed [r]
    simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using cameFrom s _ m
  have w : waiting 3 ν := by
    have endAt := endpoints ok here.2.1
    rw [(beforeFirst _).mpr no] at endAt
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at endAt
    exact ⟨stillStanding here.2.2 _ _ live,by rw [show ν f = _ from endAt.2.2];rfl⟩
  let priorCalls := performed origin (Shared.prior ++ script r)
  let tail := performed next (R.flatMap script)
  have cut : (performed origin (Shared.prior ++ (r::R).flatMap script)).take t =
      priorCalls ++ tail.take (t - priorCalls.length) := by
    have enough : priorCalls.length ≤ t := (Receipt.measured r no).trans_le le
    rw [List.flatMap_cons,← List.append_assoc,performedAppend,List.take_append,
      List.take_of_length_le enough,List.foldl_append]
  have field : Shared.bare origin.scene.stock priorCalls = ν := by
    unfold priorCalls Shared.bare
    rw [performedAppend,Shared.sequence,sameStock]
    rfl
  have actual : run origin.scene.stock priorCalls = next.scene.stock := by
    unfold priorCalls
    rw [sameStock,List.foldl_append]
  unfold atBeat
  rw [cut]
  dsimp only [Shared.bare]
  rw [Composite.append,Shared.sequence,actual]
  change Shared.handlesAll _ (Shared.written _ (Shared.bare _ priorCalls) _) _
  rw [field]
  refine anyCut b w _ ?_ E
  intro p mem
  exact allAllowed R p (cameFrom next _ (List.mem_of_mem_take mem))

open RosterRevoke JointDecision
open Receipt (passed byDeadline Voter)

/-- Conditional only on passing on this order: every subsequent
actual cut, including the first passage itself, admits the old tasks. -/
theorem atPassage {r : Round} {R : List Round} {i : Voter} {C : Team Nat}
    {k delay j : Nat} {b : Bool} (ok : passed r R i C k delay b j)
    {t : Nat} (after : k+j ≤ t) (E : List Shared.Event) : atBeat r R t E := by
  obtain ⟨no,bound⟩ := Receipt.afterMark ok
  exact afterCompletion no R (by omega) E

/-- Act on the first accepted prefix. The timestamp is for measuring
the outcome, not an instruction given to the voter or the old speaker. -/
def firstPassage (r : Round) (R : List Round) (i : Voter) (C : Team Nat)
    (k delay : Nat) (b : Bool) (j : Nat) :=
  passed r R i C k delay b j ∧ ∀ q, q < j → ¬passed r R i C k delay b q

def canPassBack (r : Round) (R : List Round) (i : Voter) (C : Team Nat)
    (k delay due : Nat) :=
  ∀ b, ∃ j, k+j ≤ due ∧ firstPassage r R i C k delay b j ∧
    ∀ E, atBeat r R (k+j) E

theorem firstWorks (r : Round) (R : List Round) (i : Voter) (C : Team Nat)
    (k delay due : Nat) :
    canPassBack r R i C k delay due ↔ byDeadline r R i C k delay due := by
  constructor
  · intro h b
    obtain ⟨j,le,entered,_⟩ := h b
    exact ⟨j,by omega,entered.1⟩
  intro h b
  obtain ⟨j,le,hit⟩ := h b
  have atEach := Receipt.firstSlot (show passed r R i C k delay b j from hit)
  have first := (atEach _).mpr le_rfl
  have bound := (atEach j).mp hit
  exact ⟨Receipt.lastNeeded b,by omega,
    ⟨first,fun q less later => Nat.not_le.mpr less ((atEach q).mp later)⟩,atPassage first le_rfl⟩

theorem actualSlot {r : Round} {R : List Round} {i : Voter} {C : Team Nat}
    {k delay j : Nat} {b : Bool} (first : firstPassage r R i C k delay b j) :
    j = Receipt.lastNeeded b := by
  have atEach := Receipt.firstSlot first.1
  exact le_antisymm (not_lt.mp fun lt => first.2 _ lt ((atEach _).mpr le_rfl))
    ((atEach j).mp first.1)

end During
end ContinuationChoice.Encounter.Field.Renew.Together
