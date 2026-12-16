import FibreRepair
import WenBridges.ExactSummaryIffFibers

/-!
A record has to answer whether an arbitrary write at tick one restores
the whole field at tick n + 2. Both damage and transport may vary.
-/

namespace WenBridges.RepairFromRecord

open FibreRepair Dao.Core.Observation
open WenBridges.ExactSummaryIffFibers (daoFromWen)

variable {X : Type u} {K : Type} {Q : Type v}

def live (s : X → Shift K) (d : X → Lamps K) (p : Nat × (K → Bool)) (x : X) :=
  Restored (s x) (write (d x) p.2) p.1

/-- It suffices, and is necessary, to preserve the least writes for deadlines two and three. -/
theorem exactIff (s : X → Shift K) (d : X → Lamps K) (q : X → Q) :
    ExactSummary (live s d) q ↔ ∀ x y, q x = q y → ∀ k,
      need (s x) (d x) 0 k = need (s y) (d y) 0 k ∧
      need (s x) (d x) 1 k = need (s y) (d y) 1 k := by
  refine (daoFromWen _ _ _ (live s d) q).trans ⟨?_, ?_⟩
  · intro h x y same k
    have eq (n : Nat) : need (s x) (d x) n k = need (s y) (d y) n k := by
      let w := need (s x) (d x) n
      have least := (leastIff (s x) (d x) w n).mpr (fun _ => rfl)
      exact (leastIff (s y) (d y) w n).mp
        ⟨(h x y same (n, w)).mp least.1,
         fun v ok => least.2 v ((h x y same (n, v)).mpr ok)⟩ k
    exact ⟨eq 0, eq 1⟩
  · rintro h x y same ⟨n, w⟩
    have eq (k : K) : need (s x) (d x) n k = need (s y) (d y) n k := by
      cases n with
      | zero => exact (h x y same k).1
      | succ _ => exact (h x y same k).2
    refine (repairIff (s x) (d x) w n).trans (Iff.trans ?_ (repairIff (s y) (d y) w n).symm)
    exact ⟨fun ok k e => ok k ((eq k).trans e), fun ok k e => ok k ((eq k).symm.trans e)⟩

inductive Demand where
  | never | earlyOnly | always

def record (s : Shift K) (d : Lamps K) (k : K) : Demand :=
  bif need s d 1 k then .always else bif need s d 0 k then .earlyOnly else .never

def answers : Demand → Bool × Bool
  | .never => (false, false)
  | .earlyOnly => (true, false)
  | .always => (true, true)

/-- The pattern (false, true) cannot occur. -/
theorem decode (s : Shift K) (d : Lamps K) (k : K) :
    answers (record s d k) = (need s d 0 k, need s d 1 k) := by
  unfold record need support
  cases d.a k <;> cases leftAt s d k <;> cases rightAt s d k <;> rfl

theorem recordIff (s : X → Shift K) (d : X → Lamps K) (q : X → Q) :
    ExactSummary (live s d) q ↔ ∀ x y, q x = q y → ∀ k,
      record (s x) (d x) k = record (s y) (d y) k := by
  refine (exactIff s d q).trans ⟨?_, ?_⟩
  · intro h x y e k
    unfold record
    rw [(h x y e k).1, (h x y e k).2]
  · intro h x y e k
    have eq := (decode (s x) (d x) k).symm.trans
      ((congrArg answers (h x y e k)).trans (decode (s y) (d y) k))
    exact ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩

/-- Every assignment of the three demands can occur, even with transport fixed. -/
def realize (s : Shift K) (r : K → Demand) : Lamps K :=
  ⟨fun k => !(answers (r k)).1, fun _ => false, fun k => !(answers (r (s.down k))).2⟩

theorem realizeRecord (s : Shift K) (r : K → Demand) (k : K) :
    record s (realize s r) k = r k := by
  unfold record need support leftAt rightAt realize
  dsimp only
  rw [s.down_up]
  cases r k <;> rfl

/-- Already for one member, no bit handles all allowed damage and both deadlines. -/
theorem noBit (s : Shift K) (k : K) (q : Lamps K → Bool) :
    ¬ ExactSummary (live (fun _ => s) id) q := by
  intro h
  let f := fun a => realize s (fun _ => a)
  have inj (a b : Demand) (e : q (f a) = q (f b)) : a = b :=
    (realizeRecord s (fun _ => a) k).symm.trans
      ((((recordIff (fun _ => s) id q).mp h) (f a) (f b) e k).trans
        (realizeRecord s (fun _ => b) k))
  have two : ∀ a b c : Bool, a = b ∨ a = c ∨ b = c := by decide
  rcases two (q (f .never)) (q (f .earlyOnly)) (q (f .always)) with e | e | e
  · cases inj .never .earlyOnly e
  · cases inj .never .always e
  · cases inj .earlyOnly .always e

open Lean in
run_cmd do
  let env ← getEnv
  for n in [``exactIff, ``recordIff, ``noBit] do
    let deps := Guard.reach env n
    unless deps.contains ``WenCone.exact_summary_iff_fibers.DaoliKernelV2Export.exact_summary_iff_fibers do
      throwError "{n} does not use the exported Wen law"
    if deps.contains ``Dao.Core.Observation.exactSummaryIffFibers then
      throwError "{n} uses the Dao proof"

#print axioms exactIff
#print axioms recordIff
#print axioms realizeRecord
#print axioms noBit

end WenBridges.RepairFromRecord
