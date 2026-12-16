import ClockEyes

/-!
What can A already tell, before asking anyone else? The last proposal
is public. Neither C's choice nor its receipt is presumed public.
-/
namespace ClockDesk
open VoiceOverlap BillAction SoloClock ClockCost OpeningReport
open ClockEyes (File file maintenance privatePay)

def myBill (p : Past) := (raw p.world p.early p.agree p.damage).1 == 2
def extra (p : Past) := (raw p.world p.early p.agree p.damage).2.2 == 2

-- A's receipt suffices after an early proposal, even if no agreement
-- was reached. Only after upkeep is it C's payment that matters.
theorem bills (p : Past) : (if p.early then myBill p else extra p) = eligible p := by
  obtain ⟨x,d,h,e,v,m⟩ := p
  unfold myBill extra eligible
  dsimp only
  rw [(accounting h e v m).2]
  cases e
  · rw [(outcomes h v m).2]
    cases v.c <;> rfl
  · rw [(outcomes h v m).1]
    cases !d && v.b && v.a <;> rfl

-- Run before a request, without access to the other party's last bill.
def self (r : File) : Option Bool :=
  (localAnswer r.present.1).orElse fun _ =>
    if r.proposal then some (r.previousFees.1 == 2) else none

theorem answerShape (p : Past) (c : Shift) (a : Ticket) (b : Bool) :
    self (file p c a b) =
      if !p.early && (eligible p == label c a b) then none else some (label c a b) := by
  have w := bills p
  change (localAnswer (play (start p) c a b).pre).orElse
      (fun _ => if p.early then some (myBill p) else none) = _
  rw [capture (opens p)]
  revert w
  cases p.early
  · intro _
    cases eligible p <;> cases label c a b <;> cases b <;> rfl
  · intro eq
    change myBill p = _ at eq
    rw [eq]
    cases eligible p <;> cases label c a b <;> cases b <;> rfl

theorem knows (p : Past) (c : Shift) (a : Ticket) (b y : Bool)
    (h : self (file p c a b) = some y) :
    answer (start p) c a b = y := by
  rw [answerShape] at h
  rw [(paid (opens p) c a b).1]
  split at h
  · exact nomatch h
  · exact Option.some.inj h

-- A mixed panel can be reproduced at either end of the range of
-- possible C times. The raw windows agree as well as the public bits.
private theorem sameOrder (p : Past) (a : Ticket) (b : Bool) (c k : Shift)
    (ord : label c a b = label k a b) : file p c a b = file p k a b := by
  have u : (plan c a).cFirst = (plan k a).cFirst := by
    unfold label at ord
    revert ord
    cases (plan c a).cFirst <;> cases (plan k a).cFirst <;> cases b <;>
      intro bad <;> first | rfl | exact Bool.noConfusion bad
  have t := opens p
  obtain ⟨i,hi⟩ := t.1.1
  obtain ⟨j,hj⟩ := t.1.2.1
  obtain ⟨r,hr⟩ := t.2.1
  have z : ClockEyes.At (start p) (!(eligible p)) i j r := by
    refine ⟨hi,?_,hr⟩
    revert hj
    cases eligible p <;> exact fun s => s
  unfold file current
  dsimp only
  rw [ClockEyes.detail z,ClockEyes.detail z,u,capture t,capture t,ord,
    (played t c a b).2,(played t k a b).2]

def Settled (p : Past) (c : Shift) (a : Ticket) (b : Bool) :=
  ∀ q k, file p c a b = file q k a b →
    answer (start p) c a b = answer (start q) k a b

-- For EVERY reachable file where the local rule declines, changing
-- just C's preceding private payment and the later schedule can defeat
-- any policy on the file. Preserve the entire agreed history before C.
private theorem openCase (p : Past) (c : Shift) (a : Ticket) (b : Bool)
    (e : p.early = false) (k : eligible p = label c a b) :
    ¬ Settled p c a b := by
  obtain ⟨x,d,h,f,⟨j,l,pay⟩,m⟩ := p
  change f = false at e
  cases e
  let v : Consent := ⟨j,l,pay⟩
  let q := maintenance h v m
  have t : eligible (q pay) = pay := congrArg (fun s : Score => s.2.2) (outcomes h v m).2
  have eq : label c a b = label (matching b pay) a b := by
    have i : label (matching b pay) a b = pay := by
      cases pay <;> cases a <;> cases b <;> rfl
    exact k.symm.trans (t.trans i.symm)
  have u := sameOrder (q pay) a b c _ eq
  obtain ⟨w,left,right⟩ := privatePay h v m a b
  intro ok
  have same := (ok (q pay) (matching b pay) u).symm
  have bad : answer (start (q false)) (matching b false) a b =
      answer (start (q true)) (matching b true) a b := by
    have link : file (q pay) (matching b pay) a b = file (q (!pay)) (matching b (!pay)) a b := by
      revert w
      cases pay <;> intro r
      · exact r
      · exact r.symm
    have z := same.trans (ok _ _ (u.trans link))
    revert z
    cases pay <;> intro r
    · exact r
    · exact r.symm
  exact Bool.noConfusion (left.symm.trans (bad.trans right))

theorem settledIff (p : Past) (c : Shift) (a : Ticket) (b : Bool) :
    Settled p c a b ↔ self (file p c a b) ≠ none := by
  constructor
  · intro ok e
    rw [answerShape] at e
    split at e
    · rename_i g
      have q : p.early = false ∧ eligible p = label c a b := by
        revert g
        cases p.early <;> cases eligible p <;> cases label c a b <;>
          intro r <;> first | exact ⟨rfl,rfl⟩ | exact Bool.noConfusion r
      exact openCase p c a b q.1 q.2 ok
    · exact nomatch e
  · intro sure q k eq
    cases r : self (file p c a b) with
    | none => exact False.elim (sure r)
    | some y =>
      have one := knows p c a b y r
      rw [eq] at r
      exact one.trans (knows q k a b y r).symm

#print axioms bills
#print axioms answerShape
#print axioms knows
#print axioms settledIff
end ClockDesk
