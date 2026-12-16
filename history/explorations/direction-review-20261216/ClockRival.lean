import AfterLesson

/-!
An idle willingness can survive in B's private memory even when no
offer is requested. It can pass all the old tests. One ordinary
maintenance visit can provide evidence against it, if reported.
-/
namespace ClockRival
open VoiceOverlap LearnContact BillAction SoloClock OpeningReport ClockDesk ClockLesson
open ClockEyes (file)
open ClockQuestion AfterLesson
open Shift Ticket

-- Instead of remembering an intention, keep whether B actually made
-- the offer (early && willing), as used by BillAction.sign.
def offers (d : List Example) : List Example :=
  d.map fun e =>
    let t := e.1
    ((t.1,(t.1.1 && t.2.1.1,t.2.1.2),t.2.2),e.2)

def rival : Rule := [[(.oldRight,false)],[(.oldSide,true)]]

theorem twoFits :
    sheet rivalRows .a = sheet sixRows .a ∧ sheet rivalRows .c = sheet sixRows .c ∧
    fit (sheet rivalRows .b) = some rival ∧ fit (sheet rivalRows .c) = some either ∧
    offers rivalRows = offers sixRows ∧ fit (sheet (offers rivalRows) .b) = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Seventh: B unwilling, maintenance, C does not pay. Eighth: A
-- advances at the middle ticket, C comes last. Look before deciding.
def visit (p : Past) := play (start (seventh p false)) s3 mid true
def desk (p : Past) := file (seventh p false) s3 mid true
def guess (d : List Example) (p : Past) (s : Seat) :=
  respond (sheet d s) (fields (record (seventh p false)) s)

private theorem panel (p : Past) : (visit p).pre = KeepLook.q := by
  have i : eligible (seventh p false) = false :=
    congrArg (fun s : Score => s.2.2)
      (outcomes (seventh p false).ok (seventh p false).agree false).2
  unfold visit
  rw [capture (opens _),i]
  rfl

theorem split {x : Three} (h : Valid false x) (p : Past) :
    let d := (history h false false true).2
    (visit p).pre = KeepLook.q ∧
    request d (desk p) = .unknown ∧ request (offers d) (desk p) = .seek .c ∧
    guess d p .b = some true ∧ guess d p .c = some false ∧
    decide d (seventh p false) s3 mid true true (fun _ => true) = none := by
  have k := (switch h).2.2.2.2.2
  have u := panel p
  have a : ((desk p).proposal,(desk p).previousFees.1 == 2) = (false,false) := by
    have j := (newFile p false).2.1
    exact j
  have v : (desk p).present.1 = KeepLook.q := u
  have z : request rivalRows (desk p) = .unknown := by
    unfold request
    rw [a,v]
    rfl
  dsimp only
  rw [k]
  refine ⟨u,z,?_,?_,?_,?_⟩
  · unfold request
    rw [a,v]
    rfl
  · unfold guess
    rw [(records _).1]
    rfl
  · unfold guess
    rw [(records _).1]
    rfl
  · unfold ClockQuestion.decide
    unfold desk at z
    rw [z]
    rfl

-- Maintenance is independently authorized on the eighth job.
-- Record A's actual delayed look only when A may transmit it.
def amend (d : List Example) (p : Past) (allow : Bool) : List Example :=
  if allow then d ++ [(record (seventh p false),(visit p).pre,
    RememberLook.late (visit p).world)] else d

def corrected : List Example :=
  rivalRows ++ [(((false,false),(false,false),(false,false)),KeepLook.q,false)]

theorem evidence (p : Past) (pay allow : Bool) :
    let q := seventh (seventh p false) pay
    q.world = (visit p).world ∧
    act q.world q.early q.agree q.damage = (false,1 + pay.toNat,pay) ∧
    RememberLook.late (visit p).world = false ∧
    amend rivalRows p allow = if allow then corrected else rivalRows := by
  have u := panel p
  have l : RememberLook.late (visit p).world = false :=
    (paid (opens (seventh p false)) s3 mid true).1
  let q := seventh (seventh p false) pay
  refine ⟨rfl,(outcomes q.ok q.agree false).2,l,?_⟩
  unfold amend
  rw [u,l,(records _).1]
  rfl

-- Same Q, same A and B fields as the first row, opposite response.
-- Even their joint table cannot determine the answer from these inputs.
theorem separated :
    fit (sheet corrected .a) = none ∧ fit (sheet corrected .b) = none ∧
    fit (sheet corrected .c) = some either ∧
    ∀ f : Two → Two → Panel → Bool,
      ¬ (∀ e ∈ corrected, f e.1.1 e.1.2.1 e.2.1 = e.2.2) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro f good
  have i := good _ (.head _)
  have j := good _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  exact Bool.noConfusion (i.symm.trans j)

private theorem nextQuestion (p : Past) (pay heard : Bool) :
    request (amend rivalRows p heard) (eighth (seventh p false) pay) =
      if heard then .seek .c else .unknown := by
  have w := (newFile (seventh p false) pay).2
  unfold request
  rw [w.1,w.2.1,(evidence p pay heard).2.2.2]
  cases heard <;> rfl

private theorem answerAgain (p : Past) (pay heard check : Bool) (grant : Seat → Bool) :
    let q := seventh (seventh p false) pay
    decide (amend rivalRows p heard) q (matching false pay) mid false check grant =
      if heard && (check && grant .c) then some pay else none := by
  have u := nextQuestion p pay heard
  unfold eighth at u
  dsimp only
  unfold ClockQuestion.decide
  rw [u]
  cases heard
  · rfl
  · let q := seventh (seventh p false) pay
    change (if check && grant .c then
      respond (sheet (amend rivalRows p true) .c) (fields (record q) .c) else none) = _
    have k : amend rivalRows p true = corrected := (evidence p pay true).2.2.2
    unfold respond
    rw [k,separated.2.2.1,(records q).1]
    cases pay <;> rfl

-- Ninth job. It is a different mixed panel. There is no second
-- offer on the eighth. A can ask again only on a fresh booking.
theorem retry {x : Three} (h : Valid false x) (pay heard check : Bool)
    (grant : Seat → Bool) (release : Bool) (v : Consent) :
    let six := history h false false true
    let d := amend six.2 six.1 heard
    let q := seventh (seventh six.1 false) pay
    let c := matching false pay
    request d (file q c mid false) = (if heard then .seek .c else .unknown) ∧
    perform d q c mid false check grant release v false 0 =
      if release && (heard && (check && grant .c))
      then some (ClockAction.outcome pay v) else none := by
  let p := (history h false false true).1
  let q := seventh (seventh p false) pay
  dsimp only
  rw [(switch h).2.2.2.2.2]
  refine ⟨nextQuestion p pay heard,?_⟩
  unfold perform
  rw [answerAgain]
  cases release
  · rfl
  · cases heard && (check && grant .c)
    · rfl
    · have k := (ClockReply.defer q (matching false pay) mid false false v 0).2.1
      have e : label (matching false pay) mid false = pay := by cases pay <;> rfl
      rw [e] at k
      exact congrArg some k

-- Recording only offers actually made recovers the original policy,
-- without waiting for the extra eighth-job report. This even holds
-- on files that could never arise. The action uses a real history.
theorem sameRequest (r : ClockEyes.File) :
    request (offers rivalRows) r = request sixRows r := by
  unfold request consult
  rfl

theorem sameOutcome (p : Past) (c : Shift) (a : Ticket) (b check : Bool)
    (grant : Seat → Bool) (release : Bool) (v : Consent) (m : Bool) (n : Nat) :
    perform (offers rivalRows) p c a b check grant release v m n =
      perform sixRows p c a b check grant release v m n := by
  have eq : decide (offers rivalRows) p c a b check grant =
      decide sixRows p c a b check grant := by
    unfold ClockQuestion.decide
    rw [sameRequest,trigger]
    cases self (file p c a b) <;> rfl
  unfold perform
  rw [eq]

#print axioms twoFits
#print axioms split
#print axioms evidence
#print axioms separated
#print axioms retry
#print axioms sameRequest
#print axioms sameOutcome
end ClockRival
