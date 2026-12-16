import SignalPassing

/-!
An executable public rule and the quantifier reversal. The prior bit
is fixed when choosing a program. Nobody is given the true bit at run
time. On a working channel the program ignores its prior when writing.
-/
namespace Correction.Signal
open Correction.Paid Study

inductive Phase
  | read (guess : Bool)
  | edit (guess : Bool)
  | applyRule (guess : Bool)

def phase (prior : Bool) : Nat → Phase
  | 0 => .read prior
  | n+1 => match phase prior n with
    | .read i => .edit i
    | .edit i => .applyRule i
    | .applyRule i => .read (!i)

def latest : Sigma H → Bool
  | ⟨0,_⟩ => false
  | ⟨_+1,h⟩ => h 0

/-- Only public inputs. With no channel, commit to one of the
two possible initial requirements, then track its alternations. -/
def program (channel prior : Bool) (z : Sigma H) : Act :=
  match phase prior z.1 with
  | .read _ => .inspect
  | .edit i => .write (if channel then latest z else i)
  | .applyRule _ => .use

/-- A decision procedure for the full guarantee in this example. -/
def checkProgram (g : Setup) : Bool :=
  g.report && g.permit && decide (2 ≤ g.left) && decide (2 ≤ g.right)

#guard program true false ⟨0,Fin.elim0⟩ == .inspect
#guard program true false ⟨1,fun _ => true⟩ == .write true
#guard program false false ⟨1,fun _ => false⟩ == .write false
#guard program false true ⟨1,fun _ => false⟩ == .write true
#guard program true false ⟨2,fun _ => false⟩ == .use
#guard checkProgram ⟨true,true,2,2⟩
#guard !checkProgram ⟨false,true,2,2⟩
#guard !checkProgram ⟨true,false,2,2⟩
#guard !checkProgram ⟨true,true,1,3⟩
#guard !checkProgram ⟨true,true,3,1⟩

noncomputable section
variable (g : Setup) (prior : Bool)

def recordOf (u : Frame) : Sigma H := ⟨u.time,u.record⟩

def commonRecord (B : Cell) (z : Sigma H) :=
  (∃ u, B u) ∧ ∀ u, B u → recordOf u = z

/-- Embed the program in the old belief interface. On an empty or
incoherent input return a fixed action. Only a single public record,
never a hidden state, is passed to the executable function. -/
def rule (B : Cell) : Act := by
  classical
  exact if h : ∃ z, commonRecord B z then program g.report prior h.choose else .wait

def visible (B : Cell) (u : Frame) := B u ∧ ∀ v, B v → recordOf v = recordOf u

theorem publicAction {B : Cell} {u : Frame} (seen : visible B u) :
    rule g prior B = program g.report prior (recordOf u) := by
  have h : ∃ z, commonRecord B z := ⟨_, ⟨u,seen.1⟩, seen.2⟩
  rw [rule,dif_pos h,← h.choose_spec.2 u seen.1]

private theorem nextVisible {B : Cell} {u v : Frame} {a : Act}
    (seen : visible B u) (step : (machine g).move.step u a v) :
    visible ((machine g).update B a (notice u a v)) v :=
  ⟨⟨u, seen.1, step, rfl⟩, fun _ ⟨_, _, _, eq⟩ => eq⟩

/-- The guess must line up with the physical requirement only in
the absence of an informative channel. -/
def aligned (u : Frame) : Prop :=
  match phase prior u.time with
  | .read j => ∃ i, u.actual.body = .marked i ∧ funded u 2 2 ∧ (g.report = false → i = j)
  | .edit j => ∃ i, u.actual.body = .openForWrite i ∧ funded u 0 2 ∧
      (if g.report then latest (recordOf u) else j) = i
  | .applyRule j => ∃ i, u.actual.body = .installed i i ∧ funded u 0 1 ∧
      (g.report = false → i = j)

private theorem follows (permit : g.permit = true) {u : Frame} (h : aligned g prior u) :
    let a := program g.report prior (recordOf u)
    (machine g).allowed (fun _ => True) u a ∧
    ∀ v, (machine g).move.step u a v → aligned g prior v := by
  dsimp only [program,recordOf]
  unfold aligned at h
  cases clock : phase prior u.time with
  | read j =>
    rw [clock] at h
    obtain ⟨i,site,⟨l,r⟩,guess⟩ := h
    constructor
    · rw [enabled]
      refine ⟨bill (.openForWrite i) i [-2] [], by simp [offer,site], ?_⟩
      simp [paidFor,bill,Funded.clears]
      omega
    · intro v step
      obtain ⟨c,issue,_,rfl⟩ := (receipt g).mp step
      simp [offer,site] at issue
      subst c
      simp only [aligned,arrive,phase,clock]
      refine ⟨i,rfl,?_,?_⟩
      · simp [funded,post,bill]
        omega
      · cases channel : g.report with
        | false => exact (guess channel).symm
        | true => simp [latest,recordOf,bill]
  | edit j =>
    rw [clock] at h
    obtain ⟨i,site,⟨l,r⟩,write⟩ := h
    have guess (lost : g.report = false) : i = j := by simpa [lost] using write.symm
    unfold recordOf at write
    simp only [write]
    constructor
    · rw [enabled]
      refine ⟨bill (.installed i i) false [] [-1], by simp [offer,site,permit], ?_⟩
      simp [paidFor,bill,Funded.clears]
      omega
    · intro v step
      obtain ⟨c,issue,_,rfl⟩ := (receipt g).mp step
      simp [offer,site,permit] at issue
      subst c
      simp only [aligned,arrive,phase,clock]
      refine ⟨i,rfl,?_,guess⟩
      simp [funded,post,bill]
      omega
  | applyRule j =>
    rw [clock] at h
    obtain ⟨i,site,⟨l,r⟩,guess⟩ := h
    constructor
    · rw [enabled]
      refine ⟨bill (.marked (!i)) false [2] [-1,2], by simp [offer,site], ?_⟩
      simp [paidFor,bill,Funded.clears]
      omega
    · intro v step
      obtain ⟨c,issue,_,rfl⟩ := (receipt g).mp step
      simp [offer,site] at issue
      subst c
      simp only [aligned,arrive,phase,clock]
      refine ⟨!i,rfl,?_,fun lost => congrArg not (guess lost)⟩
      simp [funded,post,bill]
      omega

/-- Infinite guarantee for this program, from the original common
belief, evaluated at a particular actual start. -/
theorem works (permit : g.permit = true) (left : 2 ≤ g.left) (right : 2 ≤ g.right)
    (i : Bool) (guess : g.report = false → i = prior) :
    (work g).succeeds (rule g prior) (initialCell g, start g i) := by
  apply passingEverywhere.mpr
  apply ((machine g).safeIff (question g) _).mpr
  rintro _ rfl
  have go (n : ℕ) (B : Cell) (u : Frame) (obs : visible B u) (h : aligned g prior u) :
      (machine g).prefixOK (fun _ => True) (rule g prior) n B u := by
    induction n generalizing B u with
    | zero => trivial
    | succ n ih =>
      rw [prefixOK, publicAction g prior obs]
      have ok := follows g prior permit h
      exact ⟨ok.1, fun v step => ih _ v (nextVisible g obs step) (ok.2 v step)⟩
  intro n
  exact go n (initialCell g) (start g i) ⟨initial g i, by rintro _ ⟨_,_,rfl⟩; rfl⟩
    ⟨i,rfl,⟨left,right⟩,guess⟩

theorem allStarts (π : Cell → Act) :
    (work g).Produces (fromBelief (initialCell g)) π ↔
      ∀ i, (work g).succeeds π (initialCell g, start g i) := by
  rw [Course.pointwise]
  constructor
  · exact fun h i => h _ ⟨rfl, initial g i⟩
  · rintro h ⟨B,u⟩ ⟨eq,hu⟩
    change B = initialCell g at eq
    subst B
    change initialCell g u at hu
    obtain ⟨i,_,rfl⟩ := hu
    exact h i

/-- The computable test synthesizes a witness when true, and rejects
even every other public policy when false. -/
theorem verified :
    (checkProgram g = true ↔ (work g).Produces (fromBelief (initialCell g)) (rule g false)) ∧
    (checkProgram g = true ↔ ∃ π, (work g).Produces (fromBelief (initialCell g)) π) := by
  have iff : checkProgram g = true ↔ ∃ π, (work g).Produces (fromBelief (initialCell g)) π := by
    rw [fullBoundary]
    simp [checkProgram,and_assoc]
  refine ⟨⟨?_, fun h => iff.mpr ⟨_,h⟩⟩,iff⟩
  intro test
  obtain ⟨showBit,permit,l,r⟩ := (fullBoundary g).mp (iff.mp test)
  exact (allStarts ..).mpr (fun i => works g false permit l r i (by simp [showBit]))

/-- Same common belief on both sides, even with unlimited memory.
The negative statement quantifies over all public controllers. -/
theorem noCommon (masked : g.report = false) (permit : g.permit = true)
    (left : 2 ≤ g.left) (right : 2 ≤ g.right) :
    (∀ i, ∃ π, (work g).succeeds π (initialCell g, start g i)) ∧
    ¬ ∃ π, ∀ i, (work g).succeeds π (initialCell g, start g i) := by
  refine ⟨fun i => ⟨rule g i, works g i permit left right i (fun _ => rfl)⟩, ?_⟩
  rintro ⟨π, h⟩
  exact Bool.false_ne_true (masked.symm.trans ((fullBoundary g).mp ⟨π, (allStarts g π).mpr h⟩).1)

end
#print axioms publicAction
#print axioms works
#print axioms allStarts
#print axioms verified
#print axioms noCommon
end Correction.Signal
