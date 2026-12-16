import GeneralInquiry
import EncounterEntry

/-!
# Computing an inquiry that leaves a second reader able to check

`GeneralInquiry.Plan` already permits adaptive stopping. Here we *find* a
plan from finite lists, including when the type of possible readings is
infinite. Only the readings of reachable transitions have to be checked.
Search runs on a declared model, not on privileged access to an actual state.
It optimises neither the expected price nor the runtime of planning.
-/
namespace Inquiry

open Generative Generative.InquirySufficiency GeneralInquiry Dao.Core.Observation
universe u v w x y
variable {S : Type u} {A : Type v} {R : Type w} {O : Type x}

/-- No need to enumerate the state space or the reading space. Credits,
time and any effect of asking belong in the transition and the checks. -/
structure Menu (S : Type u) (A : Type v) (R : Type w) (O : Type x) where
  probes : List A
  replies : List R
  step : S → A → List S
  read : S → A → S → O
  safe : S → A → S → Bool
  accept : S → R → Bool

namespace Menu
variable (X : Menu S A R O)

def covers : Prop := (∀ a, a ∈ X.probes) ∧ (∀ r, r ∈ X.replies)

def law : Process S A := ⟨fun s a t => t ∈ X.step s a⟩

def valid {n} (p : Plan A R O n) (s : S) : Prop :=
  Works X.law (fun s a t => X.safe s a t) X.read (fun s r => X.accept s r) p s

private def stop? (B : List S) : Option R :=
  X.replies.find? fun r => B.all fun s => X.accept s r

variable [DecidableEq O]

/-- A reading belongs to a transition, not necessarily to its endpoint. -/
def reached (B : List S) (a : A) (o : O) : List S :=
  B.flatMap fun s => (X.step s a).filter fun t => decide (X.read s a t = o)

private def fits (B : List S) (a : A) (ok : O → Bool) : Bool :=
  B.all fun s => !(X.step s a).isEmpty &&
    (X.step s a).all fun t => X.safe s a t && ok (X.read s a t)

private def tryProbe {n} (B : List S)
    (go : List S → Option (Plan A R O n)) (a : A) : Option (Plan A R O (n+1)) :=
  let k o := go (X.reached B a o)
  if X.fits B a (fun o => (k o).isSome) then
    some (.probe a (fun o => (k o).getD .unavailable))
  else none

/-- Prefer stopping, then the first successful question. An empty list of
initial possibilities never licenses a result. An impossible reading gets
an unavailable continuation, not an arbitrary valid-looking answer. -/
def solve : (n : Nat) → List S → Option (Plan A R O n)
  | 0, B =>
    if B.isEmpty then none else (X.stop? B).map Plan.stop
  | n+1, B =>
    if B.isEmpty then none else
    match X.stop? B with
    | some r => some (.stop r)
    | none => X.probes.findSome? (X.tryProbe B (solve n))

theorem reachedIff (B : List S) (a : A) (o : O) (t : S) :
    t ∈ X.reached B a o ↔ after X.law X.read (fun s => s ∈ B) a o t := by
  simp only [reached, List.mem_flatMap, List.mem_filter, decide_eq_true_eq, after, law]

private theorem occupied {B : List S} :
    B.isEmpty = false ↔ ∃ s, s ∈ B := by cases B <;> simp

omit [DecidableEq O] in
private theorem fitsIff (B : List S) (a : A) (ok : O → Bool) :
    X.fits B a ok ↔ ∀ s ∈ B, Enabled X.law s a ∧
      ∀ t ∈ X.step s a, X.safe s a t ∧ ok (X.read s a t) := by
  simp only [fits, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', occupied,
    Enabled, law]

omit [DecidableEq O] in
private theorem byStopping {B : List S} {r : R}
    (h : X.stop? B = some r) : ∀ s ∈ B, X.accept s r := by
  exact List.all_eq_true.mp (List.find?_some (p := fun r => B.all fun s => X.accept s r) h)

theorem sound {n} {B : List S} {p : Plan A R O n} (h : X.solve n B = some p) :
    (∃ s, s ∈ B) ∧ ∀ s ∈ B, X.valid p s := by
  induction n generalizing B with
  | zero =>
    rw [solve] at h
    split at h
    · contradiction
    · rename_i live
      cases e : X.stop? B with
      | none => simp [e] at h
      | some r =>
        simp only [e, Option.map_some, Option.some.injEq] at h
        subst p
        exact ⟨occupied.mp (Bool.eq_false_iff.mpr live), X.byStopping e⟩
  | succ n ih =>
    rw [solve] at h
    split at h
    · contradiction
    · rename_i live
      refine ⟨occupied.mp (Bool.eq_false_iff.mpr live), ?_⟩
      split at h
      · rename_i r e
        cases h
        exact X.byStopping e
      · obtain ⟨a,_,ha⟩ := List.exists_of_findSome?_eq_some h
        simp only [tryProbe] at ha
        split at ha
        · rename_i good
          cases ha
          intro s hs
          obtain ⟨enabled,all⟩ := (X.fitsIff _ _ _).mp good s hs
          refine ⟨enabled, fun t ht => ⟨(all t ht).1, ?_⟩⟩
          obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp (all t ht).2
          have m := (X.reachedIff B a (X.read s a t) t).mpr ⟨s,hs,ht,rfl⟩
          simp only [hk, Option.getD_some]
          exact (ih hk).2 t m
        · contradiction

omit [DecidableEq O] in
private theorem canStop (full : X.covers) {B : List S} {r : R}
    (works : ∀ s ∈ B, X.accept s r) : (X.stop? B).isSome :=
  List.find?_isSome.mpr ⟨r, full.2 r, List.all_eq_true.mpr works⟩

theorem complete (full : X.covers) {n} {B : List S} (live : ∃ s, s ∈ B)
    {p : Plan A R O n} (works : ∀ s ∈ B, X.valid p s) : (X.solve n B).isSome := by
  induction n generalizing B with
  | zero =>
    rw [solve, occupied.mpr live]
    cases p with
    | unavailable =>
      obtain ⟨s,h⟩ := live
      exact False.elim (works s h)
    | stop r =>
      obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp (X.canStop full (r := r) works)
      simp [hk]
  | succ n ih =>
    rw [solve, occupied.mpr live]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · rename_i no
      cases p with
      | unavailable =>
        obtain ⟨s,h⟩ := live
        exact False.elim (works s h)
      | stop r =>
        have h := X.canStop full (r := r) works
        simp [no] at h
      | probe a k =>
        refine List.findSome?_isSome_iff.mpr ⟨a, full.1 a, ?_⟩
        have good : X.fits B a (fun o => (X.solve n (X.reached B a o)).isSome) := by
          apply (X.fitsIff _ _ _).mpr
          intro s hs
          refine ⟨(works s hs).1,fun t ht => ⟨((works s hs).2 t ht).1, ?_⟩⟩
          have m := (X.reachedIff B a (X.read s a t) t).mpr ⟨s,hs,ht,rfl⟩
          apply ih (B := X.reached B a (X.read s a t)) ⟨t,m⟩ (p := k (X.read s a t))
          · intro u hu
            obtain ⟨v,hv,e,same⟩ := (X.reachedIff _ _ _ _).mp hu
            rw [← same]
            exact ((works v hv).2 u e).2
        simp only [tryProbe, good, ↓reduceIte, Option.isSome_some]

theorem exactSearch (full : X.covers) (n : Nat) (B : List S) :
    (X.solve n B).isSome ↔ (∃ s, s ∈ B) ∧
      ∃ p : Plan A R O n, ∀ s ∈ B, X.valid p s := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨live,ok⟩ := X.sound hp
    exact ⟨live,p,ok⟩
  · rintro ⟨live,p,ok⟩
    exact X.complete full live ok

variable {M : Type y} [DecidableEq M]

/-- The recipient gets the message only. All paths leading to that same
message are checked together. Do not pick a separate plan for each sender. -/
def mailbox (B : List S) (word : S → M) (m : M) : List S :=
  B.filter fun s => decide (word s = m)

def reader (n : Nat) (B : List S) (word : S → M) (m : M) : Plan A R O n :=
  (X.solve n (mailbox B word m)).getD .unavailable

def transfer (n : Nat) (B : List S) (word : S → M) : Bool :=
  !B.isEmpty && B.all fun s => (X.solve n (mailbox B word (word s))).isSome

theorem readerWorks {n} {B : List S} {word : S → M}
    (test : X.transfer n B word) :
    ∀ s ∈ B, X.valid (X.reader n B word (word s)) s := by
  intro s hs
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp test).2 s hs)
  have m : s ∈ mailbox B word (word s) := by simp [mailbox, hs]
  simp only [reader, hp, Option.getD_some]
  exact (X.sound hp).2 s m

/-- The same total-rule requirement as in the formal core. A nonempty
initial population is required separately. Unused words have no claim to
a successful plan, even if no terminal replies exist. -/
theorem transferIff (full : X.covers) (n : Nat) (B : List S) (word : S → M) :
    X.transfer n B word ↔ (∃ s, s ∈ B) ∧
      Response.Shared (fun s => s ∈ B) word (fun s p => X.valid (n := n) p s) := by
  constructor
  · intro h
    exact ⟨occupied.mp (by simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp h).1),
      X.reader n B word, X.readerWorks h⟩
  · rintro ⟨live,rule⟩
    obtain ⟨f,each⟩ := (Response.sharedIffCommon _ _ _).mp rule
    refine Bool.and_eq_true_iff.mpr ⟨by simpa only [Bool.not_eq_true'] using occupied.mpr live,
      List.all_eq_true.mpr fun s hs => ?_⟩
    have m : s ∈ mailbox B word (word s) := by simp [mailbox, hs]
    apply X.complete full ⟨s,m⟩ (p := f (word s))
    intro t ht
    obtain ⟨member,same⟩ := List.mem_filter.mp ht
    exact each _ t member (of_decide_eq_true same)

/-- Collect actual post-inquiry states together with what was delivered.
A reply itself can have an additional cost, charged in the handoff map. -/
def receipts : {n : Nat} → Plan A R O n → S → List (S × R)
  | _, .unavailable, _ => []
  | _, .stop r, s => [(s,r)]
  | _, .probe a k, s =>
    (X.step s a).flatMap fun t => receipts (k (X.read s a t)) t

omit [DecidableEq O] in
theorem receiptsValid {n} {p : Plan A R O n} {s : S} (ok : X.valid p s) :
    (∃ e, e ∈ X.receipts p s) ∧ ∀ e ∈ X.receipts p s, X.accept e.1 e.2 := by
  induction p generalizing s with
  | unavailable => exact False.elim ok
  | stop r =>
    refine ⟨⟨(s,r),by simp [receipts]⟩,?_⟩
    simpa only [receipts, List.mem_singleton, forall_eq] using
      (show X.accept s r = true from ok)
  | probe a k ih =>
    rw [receipts]
    constructor
    · obtain ⟨t,h⟩ := ok.1
      obtain ⟨e,m⟩ := (ih _ ((ok.2 t h).2)).1
      exact ⟨e,List.mem_flatMap.mpr ⟨t,h,m⟩⟩
    · intro e m
      obtain ⟨t,h,paid⟩ := List.mem_flatMap.mp m
      exact (ih _ ((ok.2 t h).2)).2 e paid

end Menu

/-! Extend the archive's two-slot experiment to three amplitudes and one
urgent state. Two probes are the *limit*, not a compulsory schedule.
Delivering costs one unit. The reader inherits the actual balance. -/
namespace Example
open EncounterEntry

abbrev Report := Option (Bool × Fin 3)
structure Cell where
  previous : Report
  current : Report
  credit : Nat

def reports : List Report :=
  [none, some (false,0), some (false,1), some (false,2),
         some (true,0), some (true,1), some (true,2)]

def see : Report → SlotProbe → Option Nat
  | none, .probeWhere => none
  | some (b,_), .probeWhere => some b.toNat
  | some (false,v), .readL => some v.val
  | some (true,v), .readR => some v.val
  | _, _ => some 0

def desk (reserve : Nat) : Menu Cell SlotProbe Report (Option Nat) where
  probes := [.readL,.readR,.probeWhere]
  replies := reports
  step s _ := if s.credit = 0 then [] else [{s with credit := s.credit - 1}]
  safe _ _ _ := true
  read s a _ := see s.current a
  accept s r := decide (s.current = r ∧ 1 + reserve ≤ s.credit)

private theorem listed (r : Report) : r ∈ reports := by
  rcases r with _ | ⟨b,v⟩
  · exact .head _
  · cases b <;> decide +revert

theorem fullDesk (reserve : Nat) : (desk reserve).covers := by
  constructor
  · intro a
    cases a <;> simp [desk]
  · exact listed

/-- With c to pass on, the empty site can afford just one question,
the rest two. The hidden balance is not a reading. -/
def start (c : Nat) := reports.map fun r =>
  Cell.mk none r (c + if r.isSome then 3 else 2)

abbrev Study := Plan SlotProbe Report (Option Nat)

def first (c : Nat) : Study 2 :=
  ((desk c).solve 2 (start c)).getD .unavailable

theorem solved : ∀ s ∈ start 3, (desk 3).valid (first 3) s := by
  have h : ((desk 3).solve 2 (start 3)).isSome := by rfl
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp h
  simp only [first, hp, Option.getD_some]
  exact ((desk 3).sound hp).2

/-- Retain the actual sender output and deduct the delivery cost. -/
def paid (c : Nat) : List (Report × Nat) :=
  (start c).flatMap fun s =>
    ((desk c).receipts (first c) s).map fun e => (e.2,e.1.credit - 1)

theorem balances :
    paid 3 = reports.map (fun r => (r,3)) ∧
    paid 2 = reports.map (fun r => (r,2)) := ⟨rfl,rfl⟩

theorem shortfall :
    ¬ ∃ p : Study 2, ∀ s ∈ start 2, (desk 3).valid p s := by
  rintro ⟨p,works⟩
  have live : ∃ s, s ∈ start 2 := ⟨⟨none,none,4⟩, .head _⟩
  have ok := (desk 3).complete (fullDesk 3) live works
  have no : ((desk 3).solve 2 (start 2)).isSome = false := rfl
  exact Bool.noConfusion (ok.symm.trans no)

private def embed (s : SlotState) : Report := some (s.slotLoc, if s.slotVal then 1 else 0)

private theorem oldRead (s : SlotState) (p : SlotProbe) :
    see (embed s) p = some (slotOracle s p).toNat := by
  rcases s with ⟨l,v⟩
  cases l <;> cases v <;> cases p <;> rfl

/-- Even a decoder told *both* readings, free of charge, cannot succeed for
a fixed pair of probes. Its output may ignore either or both observations. -/
theorem noFixed (a b : SlotProbe) :
    ¬ Response.Shared (fun s => s ∈ start 3)
      (fun s => (see s.current a, see s.current b)) (fun s r => s.current = r) := by
  obtain ⟨s,t,ne,h₁,h₂⟩ := fixed_two_step_oracle_collision a b
  let cell (r : Report) := Cell.mk none r (3 + if r.isSome then 3 else 2)
  have mem (u : SlotState) : cell (embed u) ∈ start 3 :=
    List.mem_map.mpr ⟨_,listed (embed u),rfl⟩
  apply Response.conflict (mem s) (mem t)
  · show (see (embed s) a, see (embed s) b) = (see (embed t) a, see (embed t) b)
    simp only [oldRead, h₁, h₂]
  · intro r u v
    have eq : embed s = embed t := u.trans v.symm
    rcases s with ⟨l,k⟩
    rcases t with ⟨m,j⟩
    cases l <;> cases k <;> cases m <;> cases j <;>
      first | exact ne rfl | contradiction

/-- After delivery, an empty slot can receive a low left signal. An
occupied slot keeps its location but its amplitude can change arbitrarily.
The receiver cannot observe whether a change occurred for free. -/
def futures (c : Nat) (old : Report) : List Cell :=
  let variants : List Report := match old with
    | none => [none,some (false,0)]
    | some (l,_) => [some (l,0),some (l,1),some (l,2)]
  variants.map fun r => ⟨old,r,c⟩

def later (c : Nat) : List Cell :=
  (paid c).flatMap fun e => futures e.2 e.1

def site (r : Report) := r.map Prod.fst
def level (r : Report) := r.map Prod.snd

/-- With three units, one further probe, a new delivery, and one more
inspection are affordable. With two, even the full old record fails. -/
theorem paidContrast :
    (desk 1).transfer 1 (later 3) (fun s => site s.previous) = true ∧
    (desk 1).transfer 1 (later 3) (fun s => level s.previous) = false ∧
    (desk 1).transfer 1 (later 2) Cell.previous = false := by
  unfold later
  rw [balances.1, balances.2]
  exact ⟨rfl,rfl,rfl⟩

private def tag : SlotProbe → Option Bool
  | .probeWhere => none
  | .readL => some false
  | .readR => some true

def question : Study 1 → Option Bool
  | .unavailable | .stop _ => none
  | .probe a _ => tag a

/-- Use the request selected under the *full* previous report as the word.
This is a candidate compression, not a rule that succeeds in all models. -/
def learned (r : Report) :=
  question ((desk 1).reader 1 (later 3) Cell.previous r)

abbrev Lens := Option Nat → Option Nat → Option Nat

def absolute : Lens := fun _ now => now

/-- Equal numeric readings leave code 2. Changes in the range −2 to 2
get the five codes 0 to 4. Crossing absence/presence is a separate code.
The instrument has a baseline, but the recipient only gets its output. -/
def change : Lens
  | none, none => some 2
  | some old, some now => some (2 + now - old)
  | _, _ => none

def viewer (sense : Lens) : Menu Cell SlotProbe Report (Option Nat) :=
  {desk 1 with read := fun s a _ => sense (see s.previous a) (see s.current a)}

private def checks (sense : Lens) (r : Report) (p : Study 1) :=
  ∀ s ∈ futures 3 r, (viewer sense).valid p s

private def low (r : Report) : Cell :=
  ⟨r,r.map (fun z => (z.1,0)),3⟩

private def high (r : Report) : Cell :=
  ⟨r,match r with
     | none => some (false,0)
     | some (l,_) => some (l,1),3⟩

private theorem needDifferent (r : Report) :
    low r ∈ futures 3 r ∧ high r ∈ futures 3 r ∧
    (low r).current ≠ (high r).current := by
  rcases r with _ | ⟨l,v⟩ <;> simp [low,high,futures]

private theorem forcedProbe (r : Report) (a : SlotProbe)
    (different : see (low r).current a ≠ see (high r).current a) : tag a = site r := by
  rcases r with _ | ⟨l,v⟩
  · cases a <;> first | rfl | exact False.elim (different rfl)
  · cases l <;> cases a <;> first | rfl | exact False.elim (different rfl)

private theorem cannotStop {s t : Cell} {r : Report}
    (p : (desk 1).accept s r) (q : (desk 1).accept t r) : s.current = t.current :=
  (of_decide_eq_true p).1.trans (of_decide_eq_true q).1.symm

private theorem required (sense : Lens) (r : Report) (p : Study 1) (ok : checks sense r p) :
    question p = site r := by
  obtain ⟨l,h,different⟩ := needDifferent r
  have u := ok _ l
  have v := ok _ h
  cases p with
  | unavailable => exact False.elim u
  | stop b => exact False.elim (different (cannotStop (r := b) u v))
  | probe a k =>
    apply forcedProbe
    intro same
    let afterLow := {low r with credit := 2}
    let afterHigh := {high r with credit := 2}
    have left : (viewer sense).valid (k (sense (see r a) (see (low r).current a))) afterLow :=
      ((u.2 afterLow (.head _)).2)
    have right : (viewer sense).valid (k (sense (see r a) (see (high r).current a))) afterHigh :=
      ((v.2 afterHigh (.head _)).2)
    rw [same] at left
    cases hplan : k (sense (see r a) (see (high r).current a)) with
    | unavailable =>
      rw [hplan] at left
      exact left
    | stop b =>
      rw [hplan] at left right
      exact different (cannotStop (s := afterLow) (t := afterHigh) (r := b) left right)

private theorem fromReport {r : Report} {s : Cell} (m : s ∈ futures 3 r) :
    s.previous = r ∧ s ∈ later 3 := by
  constructor
  · obtain ⟨_,_,e⟩ := List.mem_map.mp m
    exact congrArg Cell.previous e.symm
  · unfold later
    rw [balances.1]
    exact List.mem_flatMap.mpr ⟨(r,3),List.mem_map.mpr ⟨r,listed r,rfl⟩,m⟩

private theorem eachReport {M : Type} (sense : Lens) (word : Report → M) (f : M → Study 1) :
    (∀ s ∈ later 3, (viewer sense).valid (f (word s.previous)) s) ↔
    ∀ r, checks sense r (f (word r)) := by
  constructor
  · intro all r s m
    obtain ⟨eq,inAll⟩ := fromReport m
    have ok := all s inAll
    rw [eq] at ok
    exact ok
  · intro each s m
    unfold later at m
    rw [balances.1] at m
    obtain ⟨e,h,m⟩ := List.mem_flatMap.mp m
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
    have eq := (fromReport (r := r) m).1
    rw [eq]
    exact each r s m

private theorem criterion {K M : Type} [DecidableEq M] (sense : Lens)
    (need : Report → K) (tell : Study 1 → K) (act : K → Study 1)
    (forced : ∀ r p, checks sense r p → tell p = need r)
    (enough : ∀ r, checks sense r (act (need r))) (word : Report → M) :
    (viewer sense).transfer 1 (later 3) (fun s => word s.previous) ↔
      ∃ d : M → K, ∀ r, d (word r) = need r := by
  have pick := Response.sharedIffDecode (fun _ => True) word (checks sense) need tell act
    (fun r _ => forced r) (fun r _ => enough r)
  have full : (viewer sense).covers := fullDesk 1
  rw [(viewer sense).transferIff full, ← show
      Response.Shared (fun _ => True) word (checks sense) ↔
        ∃ d : M → K, ∀ r, d (word r) = need r from by
          simpa only [true_implies] using pick]
  constructor
  · rintro ⟨_,f,h⟩
    exact ⟨f,fun r _ => (eachReport sense word f).mp h r⟩
  · rintro ⟨f,h⟩
    have live := (fromReport (needDifferent none).1).2
    exact ⟨⟨_,live⟩,f,(eachReport sense word f).mpr (fun r => h r trivial)⟩

private theorem direct : viewer absolute = desk 1 := rfl

private theorem groupedReader {M : Type} [DecidableEq M] (sense : Lens) (word : Report → M)
    (test : (viewer sense).transfer 1 (later 3) (fun s => word s.previous)) :
    ∀ r, checks sense r ((viewer sense).reader 1 (later 3)
      (fun s => word s.previous) (word r)) :=
  (eachReport sense word _).mp ((viewer sense).readerWorks test)

private def bySite := (viewer absolute).reader 1 (later 3) (fun s => site s.previous)

private theorem goodAbsolute (r : Report) : checks absolute r (bySite (site r)) := by
  have good : (viewer absolute).transfer 1 (later 3) (fun s => site s.previous) := by
    rw [direct]
    exact paidContrast.1
  exact groupedReader absolute site good r

private theorem decodes {M : Type} [DecidableEq M] (word : Report → M) :
    (desk 1).transfer 1 (later 3) (fun s => word s.previous) ↔
      ∃ d : M → Option Bool, ∀ r, d (word r) = site r := by
  rw [← direct]
  exact criterion absolute site question bySite (required absolute) goodAbsolute word

theorem discovered (r : Report) : learned r = site r := by
  have whole : (desk 1).transfer 1 (later 3) Cell.previous :=
    (decodes id).mpr ⟨site,fun _ => rfl⟩
  unfold learned
  rw [← direct] at whole ⊢
  exact required absolute r _ (groupedReader absolute id whole r)

/-- A word works exactly when it lets the recipient recover the selected
question. Here even the *old amplitude* may disappear. -/
theorem exactWord {M : Type} [DecidableEq M] (word : Report → M) :
    (desk 1).transfer 1 (later 3) (fun s => word s.previous) ↔
      ∃ d : M → Option Bool, ∀ r, d (word r) = learned r := by
  simp only [discovered]
  exact decodes word

theorem learnedWorks : (desk 1).transfer 1 (later 3) (fun s => learned s.previous) :=
  (exactWord learned).mpr ⟨id,fun _ => rfl⟩

private theorem unchanged (r : Report) : Cell.mk r r 3 ∈ futures 3 r := by
  rcases r with _ | ⟨l,v⟩
  · exact .head _
  · have h : v = 0 ∨ v = 1 ∨ v = 2 := by decide +revert
    rcases h with rfl|rfl|rfl <;> simp [futures]

private theorem quiet (o : Option Nat) : change o o = some 2 := by
  cases o <;> simp [change]

/-- Read off what the recipient would do if the device indicated zero change. -/
private def atRest : Study 1 → Report
  | .unavailable => none
  | .stop r => r
  | .probe _ k => match k (some 2) with
    | .stop r => r
    | .unavailable => none

private theorem mustKnow (r : Report) (p : Study 1) (ok : checks change r p) :
    atRest p = r := by
  have h := ok _ (unchanged r)
  cases p with
  | unavailable => exact False.elim h
  | stop b =>
    have bOk : (desk 1).accept ⟨r,r,3⟩ b := h
    exact (of_decide_eq_true bOk).1.symm
  | probe a k =>
    have after : (viewer change).valid (k (change (see r a) (see r a))) ⟨r,r,2⟩ :=
      (h.2 _ (.head _)).2
    rw [quiet] at after
    simp only [atRest]
    cases e : k (some 2) with
    | unavailable =>
      rw [e] at after
      exact False.elim after
    | stop b =>
      rw [e] at after
      have bOk : (desk 1).accept ⟨r,r,2⟩ b := after
      exact (of_decide_eq_true bOk).1.symm

def calibrated : Report → Study 1 := (viewer change).reader 1 (later 3) Cell.previous

private theorem calibratedWorks (r : Report) : checks change r (calibrated r) := by
  have h : (viewer change).transfer 1 (later 3) Cell.previous := by
    unfold later
    rw [balances.1]
    rfl
  exact groupedReader change id h r

/-- Same probes and prices, same chosen questions under full information. -/
theorem unchangedQuestion (r : Report) :
    question (calibrated r) = learned r :=
  (required change r _ (calibratedWorks r)).trans (discovered r).symm

/-- With a change instrument, all seven old reports have to be recoverable.
The original three-way compression is now unsound. -/
theorem exactChange {M : Type} [DecidableEq M] (word : Report → M) :
    (viewer change).transfer 1 (later 3) (fun s => word s.previous) ↔
      ∃ d : M → Report, ∀ r, d (word r) = r :=
  criterion change id atRest calibrated mustKnow calibratedWorks word

theorem lostBaseline :
    ¬ (viewer change).transfer 1 (later 3) (fun s => learned s.previous) := by
  intro h
  obtain ⟨d,decode⟩ := (exactChange learned).mp h
  have same : learned (some (false,0)) = learned (some (false,1)) := by
    rw [discovered,discovered]
    rfl
  have bad := (decode _).symm.trans ((congrArg d same).trans (decode _))
  contradiction

/-- Test whether two reports can use the *same entire reader*, including
its answers. No partition into site or level classes is supplied to this test. -/
def pairOK (sense : Lens) (r t : Report) :=
  ((viewer sense).solve 1 (futures 3 r ++ futures 3 t)).isSome

/-- Name a class by the first compatible entry. Pairwise feasibility on
its own need not give valid classes (`GeneralInquiry.pairsDoNotSuffice`).
Only use the result after checking all members at once. -/
def name (sense : Lens) (r : Report) :=
  (reports.find? (pairOK sense r)).getD r

private theorem groups {K : Type} (sense : Lens) (need : Report → K)
    (tell : Study 1 → K) (act : K → Study 1)
    (forced : ∀ r p, checks sense r p → tell p = need r)
    (enough : ∀ r, checks sense r (act (need r))) :
    (∀ r, need (name sense r) = need r) ∧
    (∀ r t, name sense r = name sense t ↔ need r = need t) := by
  have eq (r t) : pairOK sense r t ↔ need r = need t := by
    unfold pairOK
    have full : (viewer sense).covers := fullDesk 1
    rw [(viewer sense).exactSearch full]
    constructor
    · rintro ⟨_,p,h⟩
      have f := forced r p (fun s m => h s (List.mem_append_left _ m))
      exact f.symm.trans (forced t p (fun s m => h s (List.mem_append_right _ m)))
    · intro same
      refine ⟨⟨_,List.mem_append_left _ (needDifferent r).1⟩,act (need r),?_⟩
      intro s m
      rcases List.mem_append.mp m with hr|ht
      · exact enough r s hr
      · rw [same]
        exact enough t s ht
  have hit (r) : (reports.find? (pairOK sense r)).isSome :=
    List.find?_isSome.mpr ⟨r,listed r,(eq r r).mpr rfl⟩
  have keeps (r) : need (name sense r) = need r := by
    obtain ⟨t,h⟩ := Option.isSome_iff_exists.mp (hit r)
    simp only [name, h, Option.getD_some]
    exact ((eq r t).mp (List.find?_some h)).symm
  refine ⟨keeps,fun r t => ⟨fun h => (keeps r).symm.trans
    ((congrArg need h).trans (keeps t)),fun h => ?_⟩⟩
  have same : pairOK sense r = pairOK sense t := by
    funext z
    apply Bool.eq_iff_iff.mpr
    rw [eq,eq,h]
  obtain ⟨z,found⟩ := Option.isSome_iff_exists.mp (hit t)
  simp only [name, same, found, Option.getD_some]

/-- Same procedure and prices. Its output partitions seven old reports
into three classes on an absolute meter and seven on a change meter.
Both outputs pass the *whole* mailbox test. -/
theorem reclassify :
    (∀ r t, name absolute r = name absolute t ↔ site r = site t) ∧
    (∀ r, name change r = r) ∧
    (viewer absolute).transfer 1 (later 3) (fun s => name absolute s.previous) ∧
    (viewer change).transfer 1 (later 3) (fun s => name change s.previous) := by
  have abs := groups absolute site question bySite (required absolute) goodAbsolute
  have rel := groups change id atRest calibrated mustKnow calibratedWorks
  refine ⟨abs.2,rel.1,?_,(exactChange _).mpr ⟨id,rel.1⟩⟩
  rw [direct]
  exact (decodes _).mpr ⟨site,abs.1⟩

/-- Every actual reader outcome revises to the current report and permits
another inspection after paying for delivery. This does not promise an
unbounded sequence of further revisions. -/
theorem canInspect {M : Type} [DecidableEq M] {sense : Lens} {word : Report → M}
    (ok : (viewer sense).transfer 1 (later 3) (fun s => word s.previous))
    {s : Cell} (member : s ∈ later 3) :
    let p := (viewer sense).reader 1 (later 3) (fun t => word t.previous) (word s.previous)
    let outcomes := (viewer sense).receipts p s
    (∃ e, e ∈ outcomes) ∧ ∀ e ∈ outcomes, e.2 = s.current ∧
      ∀ a, Enabled (viewer sense).law
        {e.1 with previous := e.2, credit := e.1.credit - 1} a := by
  have keep {n} (p : Study n) {s : Cell} {e : Cell × Report}
      (m : e ∈ (viewer sense).receipts p s) : e.1.current = s.current := by
    induction p generalizing s with
    | unavailable => contradiction
    | stop r =>
      have eq := List.mem_singleton.mp m
      exact congrArg (fun z : Cell × Report => z.1.current) eq
    | probe a k ih =>
      rw [Menu.receipts] at m
      obtain ⟨t,h,past⟩ := List.mem_flatMap.mp m
      change t ∈ (if s.credit = 0 then [] else [{s with credit := s.credit - 1}]) at h
      split at h
      · contradiction
      · have eq := congrArg Cell.current (List.mem_singleton.mp h)
        exact (ih _ past).trans eq
  obtain ⟨live,all⟩ := (viewer sense).receiptsValid ((viewer sense).readerWorks ok s member)
  refine ⟨live,fun e m => ?_⟩
  have accepted : e.1.current = e.2 ∧ 1 + 1 ≤ e.1.credit := of_decide_eq_true (all e m)
  refine ⟨accepted.1.symm.trans (keep _ m),fun a => ?_⟩
  have room : e.1.credit - 1 ≠ 0 := Nat.sub_ne_zero_of_lt accepted.2
  simp [Enabled, Menu.law, viewer, desk, room]

end Example

#print axioms Menu.reachedIff
#print axioms Menu.sound
#print axioms Menu.complete
#print axioms Menu.exactSearch
#print axioms Menu.readerWorks
#print axioms Menu.transferIff
#print axioms Menu.receiptsValid
#print axioms Example.fullDesk
#print axioms Example.solved
#print axioms Example.balances
#print axioms Example.shortfall
#print axioms Example.noFixed
#print axioms Example.paidContrast
#print axioms Example.discovered
#print axioms Example.exactWord
#print axioms Example.learnedWorks
#print axioms Example.unchangedQuestion
#print axioms Example.exactChange
#print axioms Example.lostBaseline
#print axioms Example.reclassify
#print axioms Example.canInspect
end Inquiry
