import TransferError

/-!
# The two choices of orientation and of sign

Exchanging R with P and complementing both bits preserves the reduced
menu, as well as the physical eight-column menu. A separate convention
complements only the second report after an originally lit first bit.
Changing this convention can be done in postprocessing. Transfer costs
therefore agree for all four versions of each missing experiment.
-/

namespace TurnRecord

open ProbeMenu LampOrder GapProbe Method NoisyTrials AdaptiveTrials
open Dao.Analysis.Probability TransferError ProbeReport LampRecords
noncomputable section

def exchange (s : Bool) : Method → Method
  | .reverse => left s
  | .pass => right s
  | .delay => .delay
  | .hold => .hold

def flip (b x : Bool) := if b then !x else x
def again (s tag x : Bool) := flip (tag && x) s
def words (s tag : Bool) : Word ≃ Word where
  toFun w := (flip s w.1,flip (again s tag w.1) w.2)
  invFun w := (flip s w.1,flip (again s tag (flip s w.1)) w.2)
  left_inv w := by
    rcases w with ⟨x,y⟩
    cases s <;> cases tag <;> cases x <;> cases y <;> rfl
  right_inv w := by
    rcases w with ⟨x,y⟩
    cases s <;> cases tag <;> cases x <;> cases y <;> rfl

def col (s b : Bool) (a : Four) : Four :=
  (flip b (get a (left s)), flip b (get a delay), flip b (get a hold), flip b (get a (right s)))

def change (s tag : Bool) (p : Plan) : Plan :=
  ⟨col s s p.first,fun x => col s (again s tag (flip s x)) (p.second (flip s x))⟩

private theorem bitEq (q : ℝ) (a b x : Bool) :
    bit q (flip a b) (flip a x) = bit q b x := by
  cases a <;> cases b <;> cases x <;> rfl

private theorem readCol (s b : Bool) (a : Four) (i : Method) :
    get (col s b a) (exchange s i) = flip b (get a i) := by
  cases s <;> cases i <;> rfl

theorem law (s tag : Bool) (q : ℝ) (p : Plan) (i : Method) (w : Word) :
    mass q (change s tag p) (exchange s i) (words s tag w) = mass q p i w := by
  have inv : flip s (flip s w.1) = w.1 := by cases s <;> simp [flip]
  simp only [mass,change,words,Equiv.coe_fn_mk,readCol,inv,bitEq]

private theorem admissible (s : Bool) {p : Plan} (k : permits minimal p) :
    permits minimal (change s false p) := by
  have ok {a : Four} (h : minimal a) : minimal (col s s a) := by
    rcases h with rfl|rfl|rfl|rfl <;> cases s <;> unfold minimal <;> decide
  exact ⟨ok k.1,fun x => ok (k.2 (flip s x))⟩

def lift (s tag : Bool) (v : Scheme) : Scheme :=
  letI := v.finite
  { seeds := v.seeds
    finite := v.finite
    coins := v.coins
    test := fun a => change s false (v.test a)
    allowed := fun a => admissible s (v.allowed a)
    post := fun a x => pushMap (words s tag) (v.post a ((words s false).symm x)) }

private theorem applyWord (e : Word ≃ Word) (μ : FinDist Word) (y : Word) :
    (pushMap e μ).w (e y) = μ.w y := by
  simp [pushMap]

variable {q : ℝ}

theorem out (h : Rate q) (s tag : Bool) (v : Scheme) (i : Method) (y : Word) :
    (output h (lift s tag v) (exchange s i)).w (words s tag y) = (output h v i).w y := by
  letI := v.finite
  simp only [output,lift,pushKernel,NoisyTrials.report]
  refine Finset.sum_congr rfl fun a _ => congrArg (v.coins.w a * ·) ?_
  rw [← (words s false).sum_comp]
  simp only [law,Equiv.symm_apply_apply,applyWord]

theorem costEq (h : Rate q) (s tag : Bool) (p : Plan) (v : Scheme) (i : Method) :
    cost h (change s tag p) (lift s tag v) (exchange s i) = cost h p v i := by
  unfold cost tvDist
  rw [← (words s tag).sum_comp]
  simp only [NoisyTrials.report,law,out]

theorem errorEq (h : Rate q) (s tag : Bool) (p : Plan) (v : Scheme) :
    error h (change s tag p) (lift s tag v) = error h p v := by
  have all (z : Plan) (a : Scheme) : error h z a = (cost h z a (exchange s reverse) +
      cost h z a (exchange s delay) + cost h z a (exchange s hold) +
      cost h z a (exchange s pass)) / 4 := by
    cases s
    · rfl
    · change (_ + _ + _ + _) / 4 =
        (cost h z a pass + cost h z a delay + cost h z a hold + cost h z a reverse)/4
      ring
  rw [all (change s tag p),costEq,costEq,costEq,costEq]
  rfl

def second (wide : Bool) : Four := if wide then V else B
def target (wide : Bool) := plan (A,second wide,otherU)

theorem violates (q : ℝ) (s tag wide : Bool) :
    witness (change s tag (target wide)) q s (words s tag (true,false)) := by
  have d (m : Method) := law s tag q (target wide) m (true,false)
  unfold witness
  change mass q _ (exchange s delay) _ = _ ∧ mass q _ (exchange s reverse) _ = _ ∧
    mass q _ (exchange s pass) _ = _
  rw [d,d,d]
  simp [mass,target,plan,A,otherU,AdaptiveTrials.get,bit,
    DelayDecision.high,DelayDecision.mid,DelayDecision.low,sq]
  exact mul_comm _ _

#print axioms law
#print axioms out
#print axioms costEq
#print axioms errorEq
#print axioms violates

end
end TurnRecord
