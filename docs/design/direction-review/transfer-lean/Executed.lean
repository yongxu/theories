import Scheduled

/-!
# From a successful trial log to actions in the very same process

In this case each contact is itself a process action. The process
controls the entry, intervening contacts, attempted corrections and
deployment. It can branch internally, but permissions do not depend
on the values in the integer field. Each trial can start anew.
-/

namespace Executed

open Contact Remaining Scheduled Dao.Core.Unfolding
open JumpReading (modulus Event)

variable {V S : Type} [DecidableEq V] {G : V → V → Prop}
  (P : Process S (Edge G)) (s : S)

def coupled : Process (S × Field V) (Edge G) where
  step p b q := P.step p.1 b q.1 ∧ q.2 = hit p.2 b

theorem traceIff (w : Word G) (x y : Field V) (t : S) :
    Trace (coupled P) (s,x) w (t,y) ↔ Trace P s w t ∧ y = run w x := by
  induction w generalizing s x with
  | nil =>
    rw [traceNilIff,traceNilIff]
    exact ⟨fun h => ⟨congrArg Prod.fst h,(congrArg Prod.snd h).symm⟩,
      fun h => Prod.ext h.1 h.2.symm⟩
  | cons b w ih =>
    rw [traceConsIff,traceConsIff]
    constructor
    · rintro ⟨⟨u,z⟩,⟨step,rfl⟩,tail⟩
      obtain ⟨path,endEq⟩ := (ih _ _).mp tail
      exact ⟨⟨_,step,path⟩,endEq⟩
    · rintro ⟨⟨u,step,path⟩,endEq⟩
      exact ⟨(u,hit x b),⟨step,rfl⟩,(ih _ _).mpr ⟨path,endEq⟩⟩

theorem runAll (w : Word G) (x : Field V) (safe : Runs P s w) :
    Runs (coupled P) (s,x) w := by
  induction w generalizing s x with
  | nil => trivial
  | cons b w ih =>
    obtain ⟨⟨t,step⟩,tail⟩ := safe
    exact ⟨⟨(t,hit x b),step,rfl⟩,fun q h => ih _ _ (tail q.1 h.1)⟩

variable (m n : Nat) (e a : Edge G)

/-- A real enabled action, with the desired result on every successor.
Refusal is valid only if no such action exists. -/
def Succeeds (x y : Field V) (t : S) (b : Edge G) :=
  b.dst = e.dst ∧ Enabled (coupled P) (t,y) b ∧
    ∀ q, (coupled P).step (t,y) b q → q.2 e.dst % modulus m n = x e.dst % modulus m n

def Sound (x y : Field V) (t : S) (answer : Option (Edge G)) :=
  match answer with
  | some b => Succeeds P m n e x y t b
  | none => ∀ b, ¬ Succeeds P m n e x y t b

theorem rightIff (v pool : Word G) (entry : Event n e) (t : S)
    (menu : ∀ b, b ∈ pool ↔ Enabled P t b) (answer : Option (Edge G)) :
    Sound P m n e (entry.past.foldl hit entry.initial) (Correction.current n e entry v) t answer ↔
      Abstain.Right m n e v pool entry answer := by
  let y := Correction.current n e entry v
  have one (b : Edge G) :
      Succeeds P m n e (entry.past.foldl hit entry.initial) y t b ↔
        b ∈ pool ∧ Correction.restores m n e entry v b := by
    constructor
    · rintro ⟨dst,⟨q,h⟩,all⟩
      have ok := all (q.1,hit y b) ⟨h.1,rfl⟩
      exact ⟨(menu b).mpr ⟨q.1,h.1⟩,dst,ok⟩
    · rintro ⟨hb,dst,ok⟩
      obtain ⟨u,h⟩ := (menu b).mp hb
      refine ⟨dst,⟨(u,hit y b),h,rfl⟩,?_⟩
      intro q step
      rw [show q.2 = hit y b from step.2]
      exact ok
  cases answer with
  | some b => exact one b
  | none =>
    exact ⟨fun h b mem ok => h b ((one b).mpr ⟨mem,ok⟩),
      fun h b ok => h b ((one b).mp ok).1 ((one b).mp ok).2⟩

variable [DecidableEq (Edge G)]

def allow (w v : Word G) := Feasible P s (e :: v) ∧ v.Perm w

def Menu (w pool : Word G) := ∀ b, b ∈ pool ↔ Feasible P s ((e :: w) ++ [b])

/-- The list can be constructed from a finite action alphabet and a
feasibility decision. Its interpretation is checked at actual states. -/
def collect (w alphabet : Word G)
    [DecidablePred (fun b => Feasible P s ((e :: w) ++ [b]))] :=
  alphabet.filter fun b => decide (Feasible P s ((e :: w) ++ [b]))

omit [DecidableEq V] [DecidableEq (Edge G)] in
theorem collectMenu (w alphabet : Word G) (all : ∀ b, b ∈ alphabet)
    [DecidablePred (fun b => Feasible P s ((e :: w) ++ [b]))] :
    Menu P s e w (collect P s e w alphabet) := by
  intro b
  rw [collect,List.mem_filter,decide_eq_true_eq,and_iff_right (all b)]

omit [DecidableEq V] in
theorem actualMenu (stable : SameOptions P s) (w pool : Word G) (start : Feasible P s (e :: w))
    (menu : Menu P s e w pool) {v : Word G} {t : S}
    (order : v.Perm w) (path : Trace P s (e :: v) t) :
    ∀ b, b ∈ pool ↔ Enabled P t b := by
  intro b
  rw [menu b]
  constructor
  · intro poss
    exact (liftPlan stable poss _ t path (order.cons e).count_eq).1
  · intro ok
    obtain ⟨r,h⟩ := start
    obtain ⟨u,step⟩ := stable _ _ _ _ path h (order.symm.cons e).count_eq b ok
    exact ⟨u,traceAppendIff.mpr ⟨r,h,traceSingletonIff.mpr step⟩⟩

/-- Given a feasible order, every branch supports the whole trial.
In particular a promised bit cannot be obtained by attempting a
forbidden test. -/
theorem testRuns (stable : SameOptions P s) (w pool : Word G) (start : Feasible P s (e :: w))
    (menu : Menu P s e w pool) (ha : a ∈ pool)
    {v : Word G} (ok : allow P s e w v) (x : Field V) :
    Runs (coupled P) (s,x) ((e :: v) ++ [a]) := by
  obtain ⟨t,h⟩ := ok.1
  obtain ⟨r,step⟩ := (actualMenu P s e stable w pool start menu ok.2 h a).mp ha
  have possible : Feasible P s ([] ++ ((e :: v) ++ [a])) :=
    ⟨r,(traceAppendIff (xs := e :: v) (ys := [a])).mpr ⟨t,h,traceSingletonIff.mpr step⟩⟩
  exact runAll P s _ _ (liftPlan stable possible [] s (.nil _) (fun _ => rfl))

def Tested (v : Word G) (i : V) (bit : Bool) :=
  let x := Trial.prepare e i
  ∃ t y, Trace (coupled P) (s,x) ((e :: v) ++ [a]) (t,y) ∧
    bit = decide (y e.dst % 4 = x e.dst % 4)

omit [DecidableEq (Edge G)] in
theorem measured (v : Word G) (i : V) {bit : Bool} (actual : Tested P s e a v i bit) :
    bit = Trial.success e a v i := by
  obtain ⟨t,y,h,eq⟩ := actual
  have final := ((traceIff P s _ _ _ t).mp h).2
  rw [final,run,List.foldl_append] at eq
  exact eq

theorem availableTest (stable : SameOptions P s) (w pool : Word G) (start : Feasible P s (e :: w))
    (menu : Menu P s e w pool) (ha : a ∈ pool)
    {v : Word G} (ok : allow P s e w v) (i : V) : ∃ bit, Tested P s e a v i bit := by
  obtain ⟨⟨t,y⟩,path⟩ := Scheduled.feasible
    (testRuns P s e a stable w pool start menu ha ok (Trial.prepare e i))
  exact ⟨_,t,y,path,rfl⟩

def Deployed (w pool : Word G) (mask : V → Int) (f : Signal.Data G → Option (Edge G)) :=
  ∀ v, allow P s e w v → ∀ x, observed n e x →
    ∀ t y, Trace (coupled P) (s,x) (e :: v) (t,y) →
      Sound P m n e x y t (f (Signal.readout m pool mask y))

/-- The production rule is checked on every actual endpoint. No
unexecuted choice is counted as a possible decision. -/
theorem deploymentIff (stable : SameOptions P s) (w pool : Word G) (mask : V → Int)
    (start : Feasible P s (e :: w)) (menu : Menu P s e w pool)
    (sites : List V) (log : List (V × Bool)) :
    Deployed P s m n e w pool mask (Trial.choose e a m n sites log) ↔
      Trial.Works e a m n pool mask (allow P s e w) sites log := by
  constructor
  · intro ok v hv entry
    obtain ⟨t,h⟩ := hv.1
    let x := entry.past.foldl hit entry.initial
    let y := Correction.current n e entry v
    have step : Trace (coupled P) (s,x) (e :: v) (t,y) :=
      (traceIff P s _ _ _ _).mpr ⟨h,rfl⟩
    exact (rightIff P m n e v pool entry t
      (actualMenu P s e stable w pool start menu hv.2 h) _).mp
        (ok v hv x entry.changed t y step)
  · intro ok v hv x vis t y path
    obtain ⟨h,rfl⟩ := (traceIff P s _ _ _ _).mp path
    let entry : Event n e := ⟨x,[],vis⟩
    exact (rightIff P m n e v pool entry t
      (actualMenu P s e stable w pool start menu hv.2 h) _).mpr (ok v hv entry)

/-- Actual test outcomes suffice to build a deployed rule, exactly
up to the algebraic obstruction. The process need not be deterministic. -/
theorem fromTests (stable : SameOptions P s) (w pool : Word G) (mask : V → Int)
    (start : Feasible P s (e :: w)) (menu : Menu P s e w pool)
    (g : modulus m n = 4) (room : ¬ (n:Int) ∣ 4) (ne : e.src ≠ e.dst)
    (ha : a ∈ pool) (dst : a.dst = e.dst)
    (sites : List V) (covers : Trial.Covered m pool mask sites)
    (episode : V → Word G) (orders : ∀ i ∈ e.src :: sites, allow P s e w (episode i))
    (bits : V → Bool) (tested : ∀ i ∈ e.src :: sites, Tested P s e a (episode i) i (bits i)) :
    Deployed P s m n e w pool mask
      (Trial.choose e a m n sites ((e.src :: sites).map fun i => (i,bits i))) ↔
    Signal.Enough m n e w pool mask := by
  have logEq : (e.src :: sites).map (fun i => (i,bits i)) = Trial.book e a sites episode :=
    List.map_congr_left (fun i h => congrArg (fun b => (i,b)) (measured P s e a _ _ (tested i h)))
  have known : allow P s e w w := ⟨start,List.Perm.refl _⟩
  have same (v : Word G) (h : allow P s e w v) := h.2
  rw [logEq,deploymentIff P s m n e a stable w pool mask start menu,
    Trial.learnsIff e a m n g room ne w pool mask _ known same sites covers episode orders ha dst,
    Abstain.ordersIff m n e g room ne w pool mask _ known same]
  exact ⟨fun h => h ⟨a,ha,dst⟩,fun h _ => h⟩

#print axioms traceIff
#print axioms runAll
#print axioms rightIff
#print axioms collectMenu
#print axioms actualMenu
#print axioms testRuns
#print axioms measured
#print axioms availableTest
#print axioms deploymentIff
#print axioms fromTests

end Executed
