import VoiceOverlap

/-! Two receipts filed by owner. In each order A works alone on a job
of unknown severity. C and B work together on a mild job. -/
namespace OverlapReading

open Dao.Core.LocalRegeneration EncounterStart EncounterSuccession
open VoiceReturn VoicePause VoiceOverlap

abbrev Bill := Row × Nat × Nat
def desk : Bill × Bill := ((⟨10,0,none,false⟩,1,0),(⟨18,0,some true,true⟩,2,1))

private theorem bills {x y : Three} {d e : Bool} (hx : Valid d x) (hy : Valid e y)
    (m : Bool) : (log x false m,log y true true) = desk := by
  unfold log
  dsimp only
  have a := handoff hx.1 (kind false)
  have c := handoff hy.1 (kind true)
  rw [reduce hx.1,reduce hy.1,a.2.1,a.2.2,c.2.1,c.2.2]
  cases m <;> rfl

def filed (x : Three) (cLast m : Bool) : Bill × Bill :=
  if cLast then VoiceOverlap.receipts x false true m true
  else (VoiceOverlap.receipts (swap x) true false true m).swap

/-- B's line and balance for a possible proposal to A after settlement. -/
def finalA (x : Three) (cLast : Bool) : Place :=
  let y := if cLast then finish x false true else swap (finish (swap x) true false)
  ⟨y.pair,y.cash⟩

private theorem settled {x : Three} {d : Bool} (h : Valid d x) :
    x.cash = 1 ∧ lit x.pair = !d ∧ ready true ⟨x.pair,x.cash⟩ = !d := by
  refine ⟨h.2.2,signal h.1,?_⟩
  unfold ready
  dsimp only
  rw [h.2.2]
  exact signal h.1

/-- Net receipts above the ordinary endowment certify recovery even
if A has no information about the damage. -/
theorem recovered {x : Pair} {o : VoiceReturn.Order} {m : Bool}
    (gain : 1 < (play x o m).owner) :
    Same (result o (fault m)) (Dao.Core.LocalRegeneration.run .six 2) := by
  apply (score ..).mpr
  have pos : 1 < VoiceReturn.receipts o (fault m) :=
    Nat.lt_of_lt_of_le gain (Nat.sub_le _ _)
  unfold VoiceReturn.receipts at pos
  cases e : result o (fault m) 0
  · rw [e] at pos
    exact (Nat.lt_irrefl 1 pos).elim
  · rfl

/-- Same opening, actual visit bills, restoration of both jobs, and
eligibility before any new offer or reply. -/
theorem shared {x : Three} (h : Valid false x) (cLast m : Bool) :
    filed x cLast m = desk ∧
    Same (result .solo (fault m)) (Dao.Core.LocalRegeneration.run .six 2) ∧
    Same (result .early (fault true)) (Dao.Core.LocalRegeneration.run .six 2) ∧
    (finalA x cLast).cash = 1 ∧ lit (finalA x cLast).lines = cLast ∧
    ready true (finalA x cLast) = cLast := by
  have same : filed x cLast m = desk := by
    cases cLast
    · exact bills (swapped (worked (swapped h) true).1) (swapped h) m
    · exact bills h (swapped (worked h false).1) m
  have gain : 1 < (filed x cLast m).1.1.owner ∧ 1 < (filed x cLast m).2.1.owner := by
    rw [same]
    decide
  refine ⟨same,?_,?_,?_⟩
  · cases cLast <;> exact recovered gain.1
  · cases cLast <;> exact recovered gain.2
  · cases cLast
    · exact settled (swapped (closed (swapped h) (options (swapped h)).1))
    · exact settled (closed h (options h).2.1)

/-- A record can depend on both order and A's unobserved severity.
All histories with the same record agree exactly when the two orders'
images are disjoint. No particular field or discovery procedure is assumed. -/
theorem sufficient {x : Three} (h : Valid false x) {α : Type} (read : Bool → Bool → α) :
    (∀ i j m n, read i m = read j n →
      ready true (finalA x i) = ready true (finalA x j)) ↔
    (∀ m n, read false m ≠ read true n) := by
  have answer (i : Bool) := (shared h i false).2.2.2.2.2
  constructor
  · intro agree m n eq
    exact Bool.noConfusion ((answer false).symm.trans ((agree _ _ _ _ eq).trans (answer true)))
  · intro sep i j m n eq
    cases i <;> cases j
    · rfl
    · exact (sep m n eq).elim
    · exact (sep n m eq.symm).elim
    · rfl

/-- Same local bills on two independent lines. C's lamp no longer
reports A's eligibility, even when C finishes last. -/
theorem split {x y : Three} (hx : Valid false x) (hy : Valid false y) (m : Bool) :
    let a := advance true false ⟨x.pair,x.cash⟩ ⟨false,true,m⟩
    let c := advance true false ⟨y.pair,y.cash⟩ ⟨true,true,true⟩
    (log x false m,log y true true) = desk ∧
    lit a.lines = false ∧ ready true a = false ∧
    lit c.lines = true ∧ ready true c = true := by
  have ra := (settled hx).2.2
  have rc := (settled hy).2.2
  have t := separate ⟨_,hx.1⟩ ⟨_,hy.1⟩ hx.2.2 hy.2.2 ra rc false true m true
  dsimp only
  refine ⟨bills hx hy m,?_,t.1,?_,t.2⟩
  · unfold advance meet
    rw [ra]
    exact (aVisit hx.1 false).2.1
  · unfold advance meet
    rw [rc]
    exact signal (handoff hy.1 .early).1

/-- Outside the fixed receipts. If A pays for one extra light, B can
propose even on the separate A line. This changes A's bill. -/
theorem relit {x : Three} (h : Valid false x) :
    let s : Place := ⟨x.pair,x.cash⟩
    (visit s.lines (true,true)).bill.length = 2 ∧
    lit (apart s true).lines = true ∧ ready true (apart s true) = true := by
  have live : Live ⟨x.pair,x.cash⟩ := ⟨_,h.1⟩
  have t := apartBill live true
  refine ⟨t.2.2.2,t.2.2.1,?_⟩
  dsimp only
  unfold ready
  rw [t.2.1,h.2.2]
  exact t.2.2.1

#print axioms recovered
#print axioms shared
#print axioms sufficient
#print axioms split
#print axioms relit

end OverlapReading
