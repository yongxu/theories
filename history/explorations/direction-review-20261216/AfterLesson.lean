import ClockQuestion

/-!
Two continuations of the same six jobs. A seventh job is booked for
maintenance. C alone chooses the extra payment. An eighth job then
tests a previously unobserved combination under the different policies.
-/
namespace AfterLesson
open VoiceOverlap LearnContact BillAction SoloClock OpeningReport ClockDesk ClockLesson
open ClockEyes (File file)
open ClockQuestion
open Shift Ticket

-- One older source, one fixed bit from its two fields, and the
-- current panel. No other prior information at the decoder.
def Fits (s : Seat) (enc : Two → Bool) (read : Panel → Bool → Bool) :=
  ∀ e ∈ sixRows, read e.2.1 (enc (fields e.1 s)) = e.2.2

private theorem other (a b c : Bool) (i : a ≠ c) (j : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;>
    first | rfl | exact False.elim (i rfl) | exact False.elim (j rfl)

-- Any such fit, even with the opposite bit convention, must send
-- the same report after joining and after a paid maintenance.
theorem oneBit (s : Seat) (enc : Two → Bool) (read : Panel → Bool → Bool)
    (ok : Fits s enc read) :
    s = .c ∧ enc (false,true) = enc (true,false) ∧
    read KeepLook.r (enc (false,true)) = true ∧
    read KeepLook.r (enc (false,false)) = false := by
  have u := ok _ (.head _)
  have v := ok _ (.tail _ (.head _))
  have w := ok _ (.tail _ (.tail _ (.tail _ (.head _))))
  have z := ok _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  cases s
  · exact False.elim (Bool.noConfusion (u.symm.trans w))
  · exact False.elim (Bool.noConfusion (u.symm.trans w))
  · have i : enc (false,true) ≠ enc (false,false) := fun e =>
      Bool.noConfusion (u.symm.trans ((congrArg (read KeepLook.q) e).trans w))
    have j : enc (true,false) ≠ enc (false,false) := fun e =>
      Bool.noConfusion (v.symm.trans ((congrArg (read KeepLook.r) e).trans z))
    have k := other _ _ _ i j
    exact ⟨rfl,k,(congrArg (read KeepLook.r) k).trans v,z⟩

-- The one-bit bound is attained. Give the decoder A's previous receipt
-- too and it can skip every R request and still pass all six.
def shortcut (own : Two) (now : Panel) (reply : Unit → Bool) :=
  if now == KeepLook.r then own.2 else
    match localAnswer now with
    | some y => y
    | none => reply ()

theorem fitsToo :
    Fits .c (fun t => t.1 || t.2) (fun now bit => usePrevious bit now) ∧
    (sixRows.all fun e => shortcut e.1.1 e.2.1 (fun _ => light e.1) == e.2.2) = true ∧
    (sixRows.any fun e => e.1.1 == (false,false) && e.2.1 == KeepLook.r) = false := by
  refine ⟨?_,rfl,rfl⟩
  intro e ok
  repeat
    cases ok
    · rfl
    rename_i ok
  cases ok

def offDuty : Consent := ⟨true,false,true⟩

def seventh (p : Past) (pay : Bool) : Past :=
  ClockEyes.maintenance (played (opens p) s3 mid true).1 offDuty false pay

def eighth (p : Past) (pay : Bool) :=
  file (seventh p pay) (matching false pay) mid false

private theorem prior (p : Past) (c : Shift) (a : Ticket) (b : Bool) :
    ((file p c a b).proposal,(file p c a b).previousFees.1 == 2) = (record p).1 := rfl

theorem newFile (p : Past) (pay : Bool) :
    eighth p true = eighth p false ∧
    ((eighth p pay).proposal,(eighth p pay).previousFees.1 == 2) = (false,false) ∧
    (eighth p pay).present.1 = KeepLook.r ∧
    answer (start (seventh p pay)) (matching false pay) mid false = pay := by
  have m := ClockEyes.privatePay (played (opens p) s3 mid true).1 offDuty false mid false
  have e : eligible (seventh p pay) = pay :=
    congrArg (fun s : Score => s.2.2)
      (outcomes (seventh p pay).ok (seventh p pay).agree false).2
  refine ⟨m.1.symm,ownFieldsAux p pay,?_,?_⟩
  · change (play (start (seventh p pay)) (matching false pay) mid false).pre = _
    rw [capture (opens _),e]
    cases pay <;> rfl
  · rw [(paid (opens _) _ _ _).1]
    cases pay <;> rfl
where
  ownFieldsAux (t : Past) (u : Bool) :
      ((eighth t u).proposal,(eighth t u).previousFees.1 == 2) = (false,false) := by
    unfold eighth
    rw [prior,(records _).1]
    rfl

def serve (d : List Example) (p : Past) (pay : Bool) :=
  perform d (seventh p pay) (matching false pay) mid false true (fun _ => true)
    true yes false 0

def cheaper (p : Past) :=
  let r := eighth p true
  let offer := shortcut (r.proposal,r.previousFees.1 == 2) r.present.1
    (fun _ => light (record (seventh p true)))
  act (play (start (seventh p true)) s3 mid false).world offer yes false

theorem choice {x : Three} (h : Valid false x) (p : Past) (pay : Bool) :
    let r := eighth p pay
    request (ClockLesson.school h false true) r = .seek .c ∧
    request (ClockLesson.school h false false) r = .known true ∧
    request (ClockLesson.school h true true) r = .known true := by
  have k := newFile p pay
  dsimp only
  unfold request
  rw [k.2.1,k.2.2.1,(course h).1,(course h).2.1,(course h).2.2]
  exact ⟨rfl,rfl,rfl⟩

private theorem right {x : Three} (h : Valid false x) (p : Past) (pay : Bool) :
    serve (ClockLesson.school h false true) p pay = some (ClockAction.outcome pay yes) := by
  unfold serve
  rw [acts]
  cases (self (file (seventh p pay) (matching false pay) mid false)).isSome <;>
    cases pay <;> rfl

-- Same physical course with or without the two late reports. On one
-- new job the latter keeps making a failed offer. On the other,
-- the cheaper six-for-six shortcut forgoes a possible entry.
theorem contrast {x : Three} (h : Valid false x) :
    let z := (series h false true).1
    let d := ClockLesson.school h false true
    z = (series h false false).1 ∧
    serve d z false = some (false,2,true) ∧
    serve (ClockLesson.school h false false) z false = some (false,1,false) ∧
    serve d z true = some (true,1,true) ∧ cheaper z = (false,2,true) := by
  let p := (series h false true).1
  refine ⟨(samePath _ _ _).symm,right h p false,?_,right h p true,?_⟩
  · have u := (choice h p false).2.1
    unfold eighth at u
    unfold serve perform ClockQuestion.decide
    rw [u]
    exact congrArg some (outcomes (played (opens (seventh p false)) s0 mid false).1 yes false).1
  · have k := newFile p true
    unfold cheaper
    dsimp only
    rw [k.2.1,k.2.2.1]
    exact (outcomes (played (opens (seventh p true)) s3 mid false).1 yes false).2

#print axioms oneBit
#print axioms fitsToo
#print axioms newFile
#print axioms choice
#print axioms contrast
end AfterLesson
