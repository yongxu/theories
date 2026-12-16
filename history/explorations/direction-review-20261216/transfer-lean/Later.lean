import Executed
import Revise

/-!
# Two successive decisions on actual process branches

The models share the same non-field state process, including after
the first correction. Only uniform availability after the two relevant
action words is needed. No permutation assumption on permissions.
-/

namespace Later

open Contact Remaining Executed Revise
open Dao.Core.Unfolding ProcessLanguage
open JumpReading (modulus Event)
open Signal (Data readout)

variable {V S : Type} [DecidableEq V] {G : V → V → Prop}
  (P : Process S (Edge G)) (s : S) (m n : Nat) (e a : Edge G)

/-- There is one common second decision rule. Demand that the first
selected action can really run, and test the second answer against
*all* actual transitions at every successor of that first action. -/
def CanUndo (first : Data G → Option (Edge G)) (pool : Word G) (mask : V → Int) :=
  ∃ second : Data G → Option (Edge G), ∀ x, observed n e x →
    ∀ t y, Trace (coupled P) (s,x) [e] (t,y) →
      first (readout m [a] (scope m e) y) = some a →
      Enabled (coupled P) (t,y) a ∧
        ∀ q, (coupled P).step (t,y) a q → observed n a y →
          Sound P m n a y q.2 q.1 (second (readout m pool mask q.2))

/-- The two menus are determined by extensions of the actual action
language. Only permissions at these two particular depths matter. -/
def Offers (pool : Word G) :=
  (∀ t, Trace P s [e] t → ∀ b, b ∈ [a] ↔ Enabled P t b) ∧
  (∀ t, Trace P s [e,a] t → ∀ b, b ∈ pool ↔ Enabled P t b)

omit [DecidableEq V] in
theorem menus (consistent : Uniform P s) (pool : Word G)
    (one : Menu P s e [] [a]) (two : Menu P s e [a] pool) :
    Offers P s e a pool :=
  ⟨fun _ h b => (one b).trans (feasible_snoc_iff_enabled_of_uniform consistent h b),
    fun _ h b => (two b).trans (feasible_snoc_iff_enabled_of_uniform consistent h b)⟩

omit [DecidableEq V] in
private theorem extended {t u : S} (p : Trace P s [e] t) (step : P.step t a u) :
    Trace P s [e,a] u := .cons (traceSingletonIff.mp p) (traceSingletonIff.mpr step)

theorem transfer (start : Feasible P s [e]) (first : Data G → Option (Edge G))
    (pool : Word G) (mask : V → Int) (actual : Offers P s e a pool) :
    CanUndo P s m n e a first pool mask ↔
      Revisable m n e a (applyFirst m n e a first) pool mask := by
  constructor
  · rintro ⟨second,h⟩
    refine ⟨second,?_⟩
    intro entry acted visible
    obtain ⟨t,p⟩ := start
    let x := entry.past.foldl hit entry.initial
    let y := now n e entry
    have tr : Trace (coupled P) (s,x) [e] (t,y) :=
      (traceIff P s _ _ _ _).mpr ⟨p,rfl⟩
    obtain ⟨⟨⟨u,z⟩,step⟩,ok⟩ := h x entry.changed t y tr acted
    have nextStep : P.step t a u := step.1
    have test := ok (u,hit y a) ⟨nextStep,rfl⟩ visible
    exact (rightIff P m n a [] pool (Next n e a entry visible) u
      (actual.2 u (extended P s e a p nextStep)) _).mp test
  · rintro ⟨second,h⟩
    refine ⟨second,?_⟩
    intro x vis t y tr acted
    obtain ⟨p,rfl⟩ := (traceIff P s _ _ _ _).mp tr
    obtain ⟨u,step⟩ := (actual.1 t p a).mp (.head _)
    refine ⟨⟨(u,hit (hit x e) a),step,rfl⟩,?_⟩
    rintro ⟨r,z⟩ ⟨effect,eq⟩ visible
    change z = hit (hit x e) a at eq
    subst z
    let entry : Event n e := ⟨x,[],vis⟩
    exact (rightIff P m n a [] pool (Next n e a entry visible) r
      (actual.2 r (extended P s e a p effect)) _).mpr (h entry acted visible)

theorem allResolutions (ne : e.src ≠ e.dst)
    (dst : a.dst = e.dst) (na : a.src ≠ e.dst)
    (start : Feasible P s [e]) (pool : Word G) (mask : V → Int)
    (actual : Offers P s e a pool) :
    CanUndo P s m n e a (Abstain.choose m n e []) pool mask ↔
      (Relevant m n a pool → Joint m n e a pool mask ∨
        ((n:Int) ∣ 4 ∧ (2:Int) ∣ Signal.available m pool mask e.dst)) := by
  rw [transfer P s m n e a start _ _ _ actual]
  exact Revise.allResolutions m n e a ne dst na (directFirst m n e a) pool mask

/-- General sensor resolutions. The first rule uses only the two
current reports. The second may have completely different sites. -/
theorem onSiteIff (room : ¬ (n:Int) ∣ 4) (ne : e.src ≠ e.dst)
    (dst : a.dst = e.dst) (na : a.src ≠ e.dst)
    (start : Feasible P s [e]) (pool : Word G) (mask : V → Int)
    (actual : Offers P s e a pool) :
    CanUndo P s m n e a (Abstain.choose m n e []) pool mask ↔
      (Relevant m n a pool → Joint m n e a pool mask) := by
  rw [transfer P s m n e a start _ _ _ actual]
  exact revisableIff m n e a room ne dst na (directFirst m n e a) pool mask

/-- The first decision itself is valid against actual transitions
at every endpoint of e. This includes first-round abstentions. -/
theorem firstSound (pool : Word G) (actual : Offers P s e a pool)
    (first : Data G → Option (Edge G))
    (correct : ExactFirst m n e a (applyFirst m n e a first))
    (x : Field V) (vis : observed n e x) (t : S) (y : Field V)
    (h : Trace (coupled P) (s,x) [e] (t,y)) :
    Sound P m n e x y t (first (readout m [a] (scope m e) y)) := by
  obtain ⟨path,rfl⟩ := (traceIff P s _ _ _ _).mp h
  let entry : Event n e := ⟨x,[],vis⟩
  exact (rightIff P m n e [] [a] entry t (actual.1 t path) _).mpr (correct entry)

/-- The trial here really consists of [e,a]. It is possible from the
reset state and can finish along every branch of the process. -/
theorem trials (start : Feasible P s [e]) (pool : Word G) (actual : Offers P s e a pool)
    (i : V) :
    Scheduled.Runs (coupled P) (s,Trial.prepare e i) [e,a] ∧
    ∃ bit, Tested P s e a [] i bit := by
  obtain ⟨t,path⟩ := start
  have safe : Scheduled.Runs P s [e,a] := by
    refine ⟨⟨t,traceSingletonIff.mp path⟩,?_⟩
    intro u step
    exact ⟨(actual.1 _ (traceSingletonIff.mpr step) a).mp (.head _),fun _ _ => trivial⟩
  have can := runAll P s _ (Trial.prepare e i) safe
  obtain ⟨⟨r,y⟩,h⟩ := Scheduled.feasible can
  exact ⟨can,_,r,y,h,rfl⟩

def learnedRule (bits : V → Bool) :=
  Trial.choose e a 2 n [a.src,e.src] ([e.src,a.src,e.src].map (fun i => (i,bits i)))

theorem learnedFirst (g : modulus 2 n = 4) (dst : a.dst = e.dst)
    (bits : V → Bool) (did : ∀ i ∈ [e.src,a.src,e.src], Tested P s e a [] i (bits i)) :
    ExactFirst 2 n e a (applyFirst 2 n e a (learnedRule n e a bits)) := by
  have log : [e.src,a.src,e.src].map (fun i => (i,bits i)) =
      Trial.book e a [a.src,e.src] (fun _ => []) :=
    List.map_congr_left (fun i h => congrArg (fun b => (i,b)) (measured P s e a _ _ (did i h)))
  rw [learnedRule,log]
  exact trainedFirst n e a g dst

/-- Decision by the trained first rule and possible revision of the
selected action are evaluated in one and the same branching process. -/
theorem learnedIff (g : modulus 2 n = 4) (room : ¬ (n:Int) ∣ 4) (ne : e.src ≠ e.dst)
    (dst : a.dst = e.dst) (na : a.src ≠ e.dst)
    (start : Feasible P s [e]) (pool : Word G) (mask : V → Int) (actual : Offers P s e a pool)
    (bits : V → Bool) (did : ∀ i ∈ [e.src,a.src,e.src], Tested P s e a [] i (bits i)) :
    CanUndo P s 2 n e a (learnedRule n e a bits) pool mask ↔
    (Abstain.HasOffer a pool →
      (2:Int) ∣ Signal.available 2 pool mask e.src ∨ (2:Int) ∣ Signal.available 2 pool mask a.src) := by
  rw [transfer P s 2 n e a start _ _ _ actual]
  exact Revise.binary n e a g room ne dst na (learnedFirst P s n e a g dst bits did) _ _

#print axioms menus
#print axioms transfer
#print axioms allResolutions
#print axioms onSiteIff
#print axioms firstSound
#print axioms trials
#print axioms learnedFirst
#print axioms learnedIff

end Later
