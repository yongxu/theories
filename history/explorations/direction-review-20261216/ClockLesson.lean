import ClockReply

/-!
Six consecutive jobs on the same lines. Keep using the fitted rule,
withdraw one extra payment, then restore consent. Collect the three
parties' earlier evidence, the new early panel and the actual reply.
-/
namespace ClockLesson
open VoiceOverlap BillAction SoloClock OpeningReport ClockCost ClockDesk
open LearnContact KeepLook
open Shift Ticket

abbrev Two := Bool × Bool
abbrev Record := Two × Two × Two
abbrev Example := Record × Panel × Bool

-- In order: A's old proposal and extra own write, B's willingness and
-- actual participation, C's look and extra write. None is a label.
def record (p : Past) : Record :=
  let w := ClockCost.raw p.world p.early p.agree p.damage
  ((p.early,myBill p),(p.agree.b,w.2.1 == 1),(ClockReply.looked p,extra p))

-- A compact evaluation for proofs, not a source of training examples.
def profile (lit early : Bool) (v : Consent) : Record :=
  let yes := early && v.b && lit && v.a
  ((early,yes),(v.b,yes),(yes,!early && v.c))

def light (t : Record) := t.2.2.1 || t.2.2.2

theorem records (p : Past) :
    record p = profile (!p.dark) p.early p.agree ∧ light (record p) = eligible p := by
  refine ⟨?_,ClockReply.localBit p⟩
  unfold record myBill extra
  dsimp only
  rw [ClockReply.contact,lock,(accounting p.ok p.early p.agree p.damage).2]
  have t : AskAgain.desk p.world = !p.dark := by
    unfold AskAgain.desk VoicePause.ready
    dsimp only
    rw [p.ok.2.2]
    exact VoiceReturn.signal p.ok.1
  rw [t]
  obtain ⟨x,d,h,e,⟨a,b,c⟩,m⟩ := p
  dsimp only
  cases e
  · rw [(outcomes h _ m).2]
    cases c <;> rfl
  · rw [(outcomes h _ m).1]
    cases d <;> cases a <;> cases b <;> rfl

-- All six use the middle ticket. A job sets only the private clock,
-- payer of the advance and C's permission for the later maintenance.
abbrev Job := Shift × Bool × Bool
def permit (j : Job) : Consent := ⟨true,true,j.2.2⟩

def proceed (log : Log) (p : Past) (j : Job) : Past :=
  let z := play (start p) j.1 mid j.2.1
  ⟨z.world,!(label j.1 mid j.2.1),(played (opens p) j.1 mid j.2.1).1,
    decideWith log z,permit j,false⟩

-- Record a signature if B actually joined. Otherwise A must be
-- allowed to relay its solo look. With the old rule the two denied
-- proposals leave no example. No missing label is filled in.
def collect (log : Log) (afterDenial : Bool) (p : Past) : List Job → Past × List Example
  | [] => (p,[])
  | j :: js =>
    let q := proceed log p j
    let tail := collect log afterDenial q js
    let signed := sign q.world q.early q.agree
    (tail.1,if signed || !q.early || afterDenial then
      (record p,(play (start p) j.1 mid j.2.1).pre,
        if signed then true else RememberLook.late q.world) :: tail.2
    else tail.2)

theorem samePath (log : Log) (p : Past) (js : List Job) :
    (collect log false p js).1 = (collect log true p js).1 := by
  induction js generalizing p with
  | nil => rfl
  | cons j js ih => exact ih (proceed log p j)

private def table (allow : Bool) (t : Record) : List Job → List Example
  | [] => []
  | j :: js =>
    let b := label j.1 mid j.2.1
    let e := !light t || b
    let tail := table allow (profile b e (permit j)) js
    if b || !e || allow then (t,initialPanel (!light t) j.2.1 b,b) :: tail else tail

private theorem convert (allow : Bool) (p : Past) (js : List Job) :
    (collect three allow p js).2 = table allow (record p) js := by
  induction js generalizing p with
  | nil => rfl
  | cons j js ih =>
    let q := proceed three p j
    let b := label j.1 mid j.2.1
    have e : q.early = (!light (record p) || b) := by
      rw [(records p).2]
      exact NextOpening.forecast (opens p) _ _ _
    have w : sign q.world q.early q.agree = b := by
      have eq : AskAgain.desk q.world = b := by
        unfold AskAgain.desk VoicePause.ready
        dsimp only
        rw [q.ok.2.2]
        exact (VoiceReturn.signal q.ok.1).trans (Bool.not_not b)
      rw [lock,eq,e]
      change ((!light (record p) || b) && true && b && true) = b
      cases b <;> cases light (record p) <;> rfl
    have l : RememberLook.late q.world = b :=
      (RememberLook.report q.ok).1.trans (Bool.not_not b)
    have k : record q = profile b (!light (record p) || b) (permit j) := by
      rw [(records q).1,e]
      change profile (!!b) _ _ = _
      rw [Bool.not_not]
      rfl
    have f := capture (opens p) j.1 mid j.2.1
    rw [← (records p).2] at f
    rw [collect,table]
    dsimp only
    have aux := (ih q).trans (congrArg (fun z => table allow z js) k)
    unfold q at w l e aux
    rw [w,e,l,aux,f]
    have y : (if b then true else b) = b := by cases b <;> rfl
    rw [y]

def jobs (pay : Bool) : List Job :=
  [(s0,true,true),(s3,false,true),(s3,true,pay),
   (s3,true,true),(s0,false,true),(s0,true,true)]

-- B may privately have intended to offer even though no offer was
-- requested. Remembering that intention is an explicit extra right.
def initial {x : Three} (h : Valid false x) (willing : Bool) : Past :=
  { lastJob h true with agree := ⟨true,willing,true⟩ }

def history {x : Three} (h : Valid false x) (willing pay allow : Bool) :=
  collect (learnThird x ⟨true,willing,true⟩ true).log allow (initial h willing) (jobs pay)

def series {x : Three} (h : Valid false x) (pay allow : Bool) :=
  history h true pay allow

def school {x : Three} (h : Valid false x) (pay allow : Bool) :=
  (series h pay allow).2

-- Show that the new history actually follows the last miss, with the
-- learned log intact. The only use of the constant 'three' is in proofs.
theorem origin {x : Three} (h : Valid false x) (willing : Bool) :
    start (initial h willing) = (learnThird x ⟨true,willing,true⟩ true).world ∧
    (learnThird x ⟨true,willing,true⟩ true).log = three := by
  obtain ⟨u,k,_⟩ := collected h
  have no : decideWith pair (play (archive x).1 s3 mid false) = false := by
    unfold decideWith
    rw [(learnsWhen false).2.2.1,capture u]
    rfl
  refine ⟨?_,(correction h ⟨true,willing,true⟩ true).2.2.2.2⟩
  unfold learnThird move
  dsimp only
  rw [k,no]
  rfl

def mnt := profile true false yes
def joined := profile true true yes
def denied := profile false true yes
def unpaid := profile false false NextOpening.noExtra
def darkBoth := RememberLook.six RememberLook.off RememberLook.off

def sixRows : List Example :=
  [(mnt,q,true),(joined,r,true),(joined,p,false),
   (unpaid,q,false),(denied,r,false),(denied,darkBoth,true)]

theorem course {x : Three} (h : Valid false x) :
    school h false true = sixRows ∧
    school h false false = [(mnt,q,true),(joined,r,true),(joined,p,false),
      (denied,darkBoth,true)] ∧
    school h true true = [(mnt,q,true),(joined,r,true),(joined,p,false),
      (mnt,p,false),(mnt,p,false),(mnt,q,true)] := by
  have j : record (initial h true) = mnt := (records _).1
  unfold school series history
  rw [(origin h true).2,convert,convert,convert,j]
  exact ⟨rfl,rfl,rfl⟩

def quiet := profile true false ⟨true,false,true⟩
def rivalRows : List Example := (quiet,q,true) :: sixRows.tail

private theorem rest (i j : Past) (f g : Log) (k : Job) (js : List Job)
    (u : ∀ l job, proceed l i job = proceed l j job) (e : f = g) :
    (collect f true i (k :: js)).1 = (collect g true j (k :: js)).1 := by
  cases e
  exact congrArg (fun t => (collect f true t js).1) (u f k)

-- No B offer on maintenance. Every actual write, score and line state
-- is unchanged. Every job starting there is identical, as is the
-- final state. Only the first training row has a different private field.
theorem switch {x : Three} (h : Valid false x) :
    let i := initial h false
    let j := initial h true
    raw i.world i.early i.agree i.damage = raw j.world j.early j.agree j.damage ∧
    act i.world i.early i.agree i.damage = act j.world j.early j.agree j.damage ∧
    start i = start j ∧ (∀ l job, proceed l i job = proceed l j job) ∧
    (history h false false true).1 = (series h false true).1 ∧
    (history h false false true).2 = rivalRows := by
  have j : record (initial h false) = quiet := (records _).1
  refine ⟨rfl,rfl,rfl,fun _ _ => rfl,?_,?_⟩
  · exact rest (initial h false) (initial h true) _ _ (s0,true,true) (jobs false).tail
      (fun _ _ => rfl) ((origin h false).2.trans (origin h true).2.symm)
  · unfold history
    rw [(origin h false).2,convert,j]
    rfl

#print axioms records
#print axioms samePath
#print axioms origin
#print axioms course
#print axioms switch
end ClockLesson
