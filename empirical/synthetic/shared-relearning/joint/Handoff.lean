import Price
import WenBridges.ExactSummaryIffFibers

/-!
A choice at the last turnover. The old history, balance and pair of packets
are fixed. The next job may have changed. One may commit immediately, or
buy an observation before choosing one of the same two packets. The latter
branch has its own performance bills as well as the cost of observing.

The eight tapes are recorded integers. A failed tape may stop at the first
unaffordable batch. No successful tape may be truncated. There is no claim
that the floating point learner has been formalized.
-/
namespace PaidConcepts.Handoff

open Dao.Core.Kernel.Observation
open WenBridges.ExactSummaryIffFibers (daoFromWen)

structure Desk where
  cash : Nat
  /-- Paid preview? Changed job? Other packet? -/
  bills : Bool → Bool → Bool → List Bill

def fee (read : Bool) : Nat := if read then 792000 else 756000

def Finish (d : Desk) (read s a : Bool) : Prop :=
  fee read ≤ d.cash ∧ (d.bills read s a).length = 30 ∧
  survives 3300000 0 (d.bills read s a) (↑(d.cash - fee read))

def affordable (cash : Nat) (rows : List Bill) : Bool :=
  match required 3300000 0 rows with
  | none => false
  | some x => decide (x ≤ (cash : Int))

theorem paid (cash : Nat) (rows : List Bill) :
    survives 3300000 0 rows cash ↔ affordable cash rows = true := by
  rw [PaidConcepts.exact _ _ _ _ (by omega)]
  unfold affordable
  cases h : required 3300000 0 rows <;> simp

/-- A failure on the recorded prefix cannot be repaired by inventing a tail. -/
theorem staysShort {cash : Nat} {rows : List Bill} (h : affordable cash rows = false)
    (more : List Bill) : ¬ survives 3300000 0 (rows ++ more) cash := by
  have initial (xs : List Bill) (n : Int)
      (ok : survives 3300000 0 (xs ++ more) n) : survives 3300000 0 xs n := by
    induction xs generalizing n with
    | nil => trivial
    | cons x xs ih =>
      rw [List.cons_append, survives] at ok
      exact ⟨ok.1, ih _ ok.2⟩
  intro ok
  exact Bool.noConfusion (h.symm.trans ((paid ..).mp (initial rows _ ok)))

def quote (d : Desk) (read s a : Bool) : Bool :=
  decide (fee read ≤ d.cash) && affordable (d.cash - fee read) (d.bills read s a)

/-- Check every quote. A positive quote has the full 30 rows. Direct
execution succeeds exactly on the matching packet. After reading, only
that packet can succeed, but even it may now be out of reach. -/
def valid (d : Desk) : Bool :=
  [false,true].all fun r => [false,true].all fun s => [false,true].all fun a =>
    let good := quote d r s a
    (!good || decide ((d.bills r s a).length = 30)) &&
    (if r then !good || a == s else good == (a == s))

private theorem both {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := by simp

private theorem consequence {d : Desk} (h : valid d = true) (r s a : Bool) :
    (Finish d r s a ↔ quote d r s a = true) ∧
    (Finish d r s a → a = s) ∧ (r = false → a = s → Finish d r s a) := by
  have mem (b : Bool) : b ∈ [false,true] := by cases b <;> simp
  have z := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h r (mem r)) s
    (mem s)) a (mem a)
  have iff : Finish d r s a ↔ quote d r s a = true := by
    unfold Finish
    rw [paid]
    constructor
    · exact fun ⟨f,_,k⟩ => both.mpr ⟨decide_eq_true f,k⟩
    · intro k
      have u := (both.mp z).1
      simp [k] at u
      exact ⟨of_decide_eq_true (both.mp k).1, u, (both.mp k).2⟩
  refine ⟨iff, ?_⟩
  rw [iff]
  have p := (both.mp z).2
  cases r <;> cases s <;> cases a <;> simp_all [Bool.or_eq_true]

def Possible {Q : Type} (d : Desk) (q : Bool → Q) :=
  (∃ a, ∀ s, Finish d false s a) ∨
    Response.Shared (fun _ => True) q (Finish d true)

def funded (d : Desk) := quote d true false false && quote d true true true

private theorem recordIff {Q : Type} {d : Desk} (h : valid d = true) (q : Bool → Q) :
    ExactSummary (fun a s => Finish d false s a) q ↔ ∀ s t, q s = q t → s = t := by
  have good (s : Bool) : Finish d false s s := (consequence h _ _ _).2.2 rfl rfl
  refine (daoFromWen _ _ _ (fun a s => Finish d false s a) q).trans ?_
  constructor
  · intro reflect s t eq
    exact (consequence h false t s).2.1 ((reflect s t eq s).mp (good s))
  · intro inj s t eq
    rw [inj s t eq]
    exact fun _ => Iff.rfl

/-- What has to be left to the next person? Paying for a question must
leave both answers actionable. Its record must preserve which *direct*
commitments would have worked, even though the paid bills differ. -/
theorem possibleIff {Q : Type} [DecidableEq Q] {d : Desk} (h : valid d = true)
    (q : Bool → Q) :
    Possible d q ↔ funded d = true ∧ ExactSummary (fun a s => Finish d false s a) q := by
  have force (s : Bool) (_ : True) (a : Bool) (ok : Finish d true s a) : id a = s :=
    (consequence h true s a).2.1 ok
  rw [recordIff h q]
  constructor
  · rintro (⟨a,ha⟩ | shared)
    · have k (s : Bool) := (consequence h false s a).2.1 (ha s)
      exact Bool.noConfusion ((k false).symm.trans (k true))
    · obtain ⟨f,hf⟩ := shared
      have eq (s : Bool) : f (q s) = s := force s trivial _ (hf s trivial)
      have fits (s : Bool) : quote d true s s = true := by
        have ok := hf s trivial
        rw [eq] at ok
        exact (consequence h _ _ _).1.mp ok
      exact ⟨both.mpr ⟨fits false, fits true⟩,
        fun s t e => (eq s).symm.trans ((congrArg f e).trans (eq t))⟩
  · rintro ⟨fund,inj⟩
    have enough (s : Bool) (_ : True) : Finish d true s (id s) := by
      apply (consequence h _ _ _).1.mpr
      cases s
      · exact (both.mp fund).1
      · exact (both.mp fund).2
    right
    apply (Response.sharedIffDecode _ _ _ id id id force enough).mpr
    refine ⟨fun z => decide (z = q true), ?_⟩
    intro s _
    cases s
    · exact decide_eq_false (fun e => Bool.noConfusion (inj _ _ e))
    · exact decide_eq_true rfl

theorem boundaryIff {Q : Type} [DecidableEq Q] {d : Desk} (h : valid d = true)
    (q : Bool → Q) :
    Possible d q ↔ funded d = true ∧ q false ≠ q true := by
  rw [possibleIff h q, recordIff h q]
  constructor
  · rintro ⟨ok,inj⟩
    exact ⟨ok,fun e => Bool.noConfusion (inj _ _ e)⟩
  · rintro ⟨ok,sep⟩
    refine ⟨ok, ?_⟩
    intro s t eq
    cases s <;> cases t
    · rfl
    · exact absurd eq sep
    · exact absurd eq.symm sep
    · rfl

abbrev Line := Int × Int × Int

/-- Decision from the published observations rounded to millionths.
The agreement with each unrounded comparison is checked at export. -/
def consult (rows : List Line) : Bool :=
  let err (k : Line → Int) := (rows.map fun x => (x.1 - k x)^2).sum
  decide (err (fun x => x.2.2) < err (fun x => x.2.1))

structure Record where
  desk : Desk
  sample : Bool → List Line

def report (r : Record) (s : Bool) := consult (r.sample s)

/-- The flags say whether the correct responses remain affordable and
whether the actual recorded advice distinguishes the two futures. -/
def certify (r : Record) (money info : Bool) :=
  valid r.desk && (funded r.desk == money) &&
    ((report r false != report r true) == info) &&
    (!info || (!report r false && report r true)) &&
    (r.sample false).length == 8 && (r.sample true).length == 8

def Result (r : Record) (money info : Bool) : Prop :=
  funded r.desk = money ∧
  (report r false != report r true) = info ∧
  (Possible r.desk (report r) ↔ money = true ∧ info = true) ∧
  ((∀ s, Finish r.desk true s (report r s)) ↔ money = true ∧ info = true) ∧
  ¬ Possible r.desk (fun _ => ())

theorem ofCertificate {r : Record} {m i : Bool} (h : certify r m i = true) : Result r m i := by
  simp only [certify, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨good,cash⟩,reading⟩,aligned⟩,_⟩,_⟩ := h
  have can : Possible r.desk (report r) ↔ m = true ∧ i = true := by
    rw [boundaryIff good, cash, ← reading]
    simp
  refine ⟨cash,reading,can,?_,?_⟩
  · constructor
    · intro succeeds
      exact can.mp (.inr ⟨id, fun s _ => succeeds s⟩)
    · rintro ⟨rfl,rfl⟩ s
      simp at aligned
      apply (consequence good _ _ _).1.mpr
      cases s
      · rw [aligned.1]; exact (both.mp cash).1
      · rw [aligned.2]; exact (both.mp cash).2
  · exact fun p => ((boundaryIff good _).mp p).2 rfl

/-- Data rows in the export are strictly positive batch floors with
already-paid entry fees. -/
def charge (n : Nat) (flow : Int) : Bill := ⟨n+1, by omega, flow, false, false⟩

open Lean in
run_cmd do
  let deps := WenBridges.Guard.reach (← getEnv) ``ofCertificate
  for n in [``PaidConcepts.exact, ``Response.sharedIffDecode,
            ``WenCone.exact_summary_iff_fibers.DaoliKernelV2Export.exact_summary_iff_fibers] do
    unless deps.contains n do
      throwError "missing proof dependency: {n}"
  if deps.contains ``Dao.Core.Kernel.Observation.exactSummaryIffFibers then
    throwError "the exported Wen proof has been bypassed"

#print axioms paid
#print axioms staysShort
#print axioms possibleIff
#print axioms boundaryIff
#print axioms ofCertificate

end PaidConcepts.Handoff
