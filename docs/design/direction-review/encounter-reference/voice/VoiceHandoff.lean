import VoiceReturn

/-! First heavy job, zero price for A's optional last light. The last
column is a continuation IF a new ordinary invitation is accepted.
It is unavailable at the earlier scheduling decision. -/

namespace VoiceHandoff

open EncounterStart EncounterSuccession VoiceReturn

def afterB (x : Pair) := hand x (false,false)
def close (x : Pair) (keep : Bool) := hand (afterB x) (true,keep)

private def bit (v : Bool) := if v then '1' else '0'

/-- Clock order: early lamp, heavy report, restored job, B can advance,
A has the full invitation budget, closing lamp, lamp after a later F. -/
def receipt (x : Pair) (keep : Bool) :=
  let r := trial x keep false
  let z := close x keep
  [bit (lit (afterB x)), bit (r.news == some false), bit (result .invite (fault false) 0),
   bit (decide (1 ≤ r.reader)), bit (decide (14 ≤ 14 + r.owner)),
   bit (lit z), bit (lit (shift z .invite).lines), '\n']

private theorem facts {x : Pair} (h : Named false false x) (keep : Bool) :
    receipt x keep = ['1','1','1','1','1',bit keep,'1','\n'] := by
  have mid : lit (afterB x) = true := signal (bVisit h).1
  have last : lit (close x keep) = keep := (aVisit (bVisit h).1 keep).2.1
  have done : Named false (!keep) (close x keep) := (isolate h keep false).1
  have invited : lit (shift (close x keep) .invite).lines = true :=
    signal (handoff done .invite).1
  unfold receipt
  dsimp only
  rw [mid,last,invited,(isolate h keep false).2.2]
  rfl

/-- Exact data read by the Wen example. Both paths start in the same
reachable state. Only the last write of the first shift differs. -/
theorem receipts (p q : Bool) :
    let x := opening p q
    String.ofList (receipt x false ++ receipt x true) = (include_str "receipts.txt") := by
  dsimp only
  rw [facts (opened p q),facts (opened p q)]
  rfl

/-- Before scheduling: B's proposal depends on the last write. Both
invitations are funded even for the most expensive next job. After a
completed F, B is eligible in either case. No claim of consent. -/
theorem options (p q keep : Bool) :
    let x := opening p q
    let r := trial x keep false
    let z := close x keep
    (CanOffer z r.reader ↔ keep = true) ∧
      ∀ mild, spent .invite (fault mild) (shift z .invite).a ≤ 14 + r.owner ∧
        CanOffer (shift z .invite).lines (r.reader + (play z .invite mild).reader) := by
  have h := opened p q
  obtain ⟨done,_,rowEq⟩ := isolate h keep false
  have last : lit (close (opening p q) keep) = keep := (aVisit (bVisit h).1 keep).2.1
  dsimp only
  rw [rowEq]
  constructor
  · unfold CanOffer
    rw [last]
    exact ⟨And.left, fun e => ⟨e,Nat.le_refl 1⟩⟩
  · intro mild
    refine ⟨Nat.le_trans (balanced done .invite mild).2.1 (Nat.le_add_right _ _), ?_⟩
    exact (nextOffer done .invite 1 mild).mpr ⟨rfl,Or.inr rfl⟩

#print axioms receipts
#print axioms options

end VoiceHandoff
