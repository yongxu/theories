import ContactReturn
import RoleOrigins

/-!
# Two sources of turn-taking, one matched first observation

Both start on the same three lines. Observe, at contact, whether each
inner work light is taken. A fixed wire uses actual phase coincidence.
A holder uses the two observed markers. For independent alignment with
probability 2/3 per side these observations have the very same joint law.
Only the first pair of inward withdrawals is compared.
-/

namespace MatchedOrigins

open FixedContact ContactReturn RoleCycle RoleGame RoleReading RoleChance
open RoleDetermination RoleOrigins Filter
open Dao.Core.LocalRegeneration
open scoped Topology
noncomputable section

/-- Match or miss in a preparation, leaving the work phase unchanged. -/
def phaseAt (b matched : Bool) := if matched then b else !b
def scene (b l k : Bool) := join true b (phaseAt b l) (phaseAt b k)
def asWorld (w : Body) : World := ⟨w.work,w.a,w.b⟩

theorem fixedRead (b l k : Bool) : activity (scene b l k) = (l,k) := by
  rw [scene,alignment]
  cases b <;> cases l <;> cases k <;> rfl

theorem identicalInput (b l k : Bool) :
    FitsWorld (asWorld (scene b l k)) (.ready true true) :=
  ⟨⟨b,fun _ => rfl⟩,⟨_,opened _⟩,⟨_,opened _⟩⟩

/-- All these phase preparations have identical answers after every
allowed old word of isolated hits and waits. -/
theorem oldRead (b l k l' k' : Bool) (u v : List Bool) :
    EncounterTrace.register (u.foldl EncounterRenewal.move (scene b l k).a) =
      EncounterTrace.register (u.foldl EncounterRenewal.move (scene b l' k').a) ∧
    EncounterTrace.register (v.foldl EncounterRenewal.move (scene b l k).b) =
      EncounterTrace.register (v.foldl EncounterRenewal.move (scene b l' k').b) :=
  ⟨hidden _ _ _,hidden _ _ _⟩

/-- Look before a holder consumes or invests the light. -/
def took (w : World) (f : Bool → Bool → Int) (x : Act) :=
  WorkReserve.inside (cut x) && RoleCycle.receipt w.work (f (w.work 7)) x

def holders (r : Stage → Mix) (w : World) (f : Port → ℝ) : ℝ :=
  let s := see w
  avg (r s) (fun x => avg (r (RoleCycle.flip s)) (fun y =>
    f (took w JointTrace.pickL x,took w JointTrace.pickR y)))

variable {r : Stage → Mix} {v : Stage → ℝ}

def independent (f : Port → ℝ) :=
  (f (false,false) + 2*f (true,false) + 2*f (false,true) + 4*f (true,true))/9

theorem voluntary (ok : Checks (3/4) (4/21) r v) (b l k : Bool) (f : Port → ℝ) :
    holders r (asWorld (scene b l k)) f = independent f := by
  have h := identicalInput b l k
  have couple (x y : Act) :
      (took (asWorld (scene b l k)) JointTrace.pickL x,
       took (asWorld (scene b l k)) JointTrace.pickR y) =
        (WorkReserve.inside (cut x), WorkReserve.inside (cut y)) := by
    obtain ⟨⟨p,j⟩,_,_⟩ := h
    have clock := (j 7).trans (WorkReserve.phase p false false).1
    have left := (j _).trans (WorkReserve.available p true true).1
    have right := (j _).trans (WorkReserve.available p true true).2.1
    unfold took
    rw [clock]
    apply Prod.ext
    · cases x <;> first | rfl | exact left
    · cases y <;> first | rfl | exact right
  unfold holders
  simp_rw [couple]
  have rule := (determined exampleRegion ok exampleLottery true).2
  simp [readable h,RoleCycle.flip,rule,avg,openMix,WorkReserve.inside,cut,independent]
  ring

/-- Holding both alignment marginals fixed leaves one scalar free.
p11,p10,p01,p00 name the four physical preparations. -/
structure Trial where
  p11 : ℝ
  p10 : ℝ
  p01 : ℝ
  p00 : ℝ
  nn : 0 ≤ p11 ∧ 0 ≤ p10 ∧ 0 ≤ p01 ∧ 0 ≤ p00
  total : p11+p10+p01+p00 = 1
  left : p11 + p10 = 2/3
  right : p11 + p01 = 2/3

def splitRate (t : Trial) := t.p10+t.p01

theorem interval (t : Trial) : 0 ≤ splitRate t ∧ splitRate t ≤ 2/3 := by
  unfold splitRate
  obtain ⟨_,l,r,d⟩ := t.nn
  constructor <;> linarith [t.total,t.left,t.right]

def separate : Trial := ⟨4/9,2/9,2/9,1/9,by norm_num,by norm_num,by norm_num,by norm_num⟩
def common : Trial := ⟨2/3,0,0,1/3,by norm_num,by norm_num,by norm_num,by norm_num⟩

def average (t : Trial) (g : Bool → Bool → ℝ) :=
  t.p11*g true true + t.p10*g true false + t.p01*g false true + t.p00*g false false

/-- All real scores of the two initial withdrawals, not only their sum. -/
theorem matched (ok : Checks (3/4) (4/21) r v) (b : Bool) (f : Port → ℝ) :
    average separate (fun l k => f (activity (scene b l k))) =
    average separate (fun l k => holders r (asWorld (scene b l k)) f) := by
  unfold average
  simp_rw [fixedRead,voluntary ok]
  unfold separate independent
  dsimp only
  ring

def different (z : Port) : ℝ := if z.1 == z.2 then 0 else 1

theorem changed (ok : Checks (3/4) (4/21) r v) (t : Trial) (b : Bool) :
    average t (fun l k => different (activity (scene b l k))) = splitRate t ∧
    average t (fun l k => holders r (asWorld (scene b l k)) different) = 4/9 := by
  unfold average
  simp_rw [fixedRead,voluntary ok]
  simp [different,splitRate,independent]
  linarith [t.total]

/-- A different question. A binary report of eventual formation alone
can also be matched, now by *fair* independent physical preparations. -/
theorem later (ok : Checks (3/4) (4/21) r v) (b l k : Bool) :
    (Returns crossed (scene b l k) ↔ l ≠ k) ∧
    Tendsto (fun n => onSites r true n (asWorld (scene b l k))) atTop (𝓝 (1/2)) := by
  constructor
  · unfold scene
    rw [fromContact]
    cases b <;> cases l <;> cases k <;> simp [phaseAt]
  · simp_rw [probability r true (identicalInput _ _ _)]
    exact half ok true true

#print axioms fixedRead
#print axioms identicalInput
#print axioms oldRead
#print axioms voluntary
#print axioms interval
#print axioms matched
#print axioms changed
#print axioms later

end
end MatchedOrigins
