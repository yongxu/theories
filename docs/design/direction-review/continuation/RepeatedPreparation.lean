import RepeatedAnswer

/-!
The new rule admits additional plans if tested on too few histories.
Recheck necessity with the actual rule, including earlier false replies.
-/
set_option autoImplicit false
namespace ContinuationChoice.Encounter.Field.Renew
open Composite Finset
open JointDecision.Attempts.Futures.Handoff
open Four
set_option maxRecDepth 4096

def tested (s : Net) (p : Call M) (q : Bool → Call M) :=
  let r := q (decide (enabled s.scene.stock p.1 p.2))
  let t := write s p
  let b := write t r
  quiet s [p,r] = true ∧ s.scene.stock ⊆ t.scene.stock ∧
    b.scene.stock = s.scene.stock ∧ both 1 s.scene.stock c f (answer b (c,f))

def checkHit (s : Net) (p r : Call M) :=
  if enabled s.scene.stock p.1 p.2 then
    quiet s [p,r] &&
    (answer (write (write s p) r) (c,f) == decide (v ∈ s.scene.stock))
  else true

theorem hit {s : Net} {p : Call M} {q : Bool → Call M} (b : Rest s) (ok : tested s p q) :
    checkHit s p (q true) = true := by
  rw [checkHit]
  split
  next on =>
    have need := (criterion (possible b.present (by decide : enabled fixed c f)) _).mp ok.2.2.2
    have off := ok.1
    simp only [decide_eq_true on,products.2.1] at need off
    rw [off,Bool.true_and,beq_iff_eq]
    exact Bool.eq_iff_iff.mpr (by simpa using need)
  rfl

def once := write initial (a,h)
def twiceHere := write once (a,h)

set_option maxHeartbeats 7000000 in
/-- The common product determines the second right operand from
the other three. Test only original participants of the first scene. -/
theorem filterThree :
    ∀ x ∈ formed.stock, ∀ y ∈ formed.stock,
      x*y ≠ y*x → x*y ∉ formed.stock → ∀ z ∈ formed.stock,
        let w := z⁻¹ * (x*y)
        w ∈ formed.stock → z*w ≠ w*z →
        checkHit initial (x,y) (z,w) = true →
        checkHit once (x,y) (z,w) = true →
        checkHit twiceHere (x,y) (z,w) = true →
        (x,y) = (a,f) ∧ (z,w) = (a,f) := by
  decide

set_option maxHeartbeats 2500000 in
theorem uniqueAgain (p : Call M) (q : Bool → Call M) :
    (∀ L : List Change, tested ((L.map Change.call).foldl act initial) p q) ↔
      p = (a,f) ∧ q true = (a,f) := by
  constructor
  · intro all
    have b0 := born.2
    have h0 : tested initial p q := by simpa only [List.map_nil,List.foldl_nil] using all []
    obtain ⟨_,no1,b1⟩ := hiddenChange b0 .second
    obtain ⟨_,no2,b2⟩ := hiddenChange b1 .second
    have h1 : tested once p q := by
      have h := all [.second]
      simp only [List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,
        act,no1,Bool.false_eq_true,if_false] at h
      exact h
    have h2 : tested twiceHere p q := by
      have h := all [.second,.second]
      simp only [List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,
        act,no1,no2,Bool.false_eq_true,if_false] at h
      exact h
    obtain ⟨x,y⟩ := p
    let r := q (decide (enabled formed.stock x y))
    have eq : initial.scene = formed := rfl
    have back : (touch (touch formed (x,y)) (r.1,r.2)).stock = formed.stock := h0.2.2.1
    have changed : touch (touch formed (x,y)) (r.1,r.2) ≠ formed := by
      intro same
      let t := write (write initial (x,y)) r
      have diff : t.scene = formed := same
      have applies : answer t (c,f) = true :=
        ((criterion (possible b0.present (by decide : enabled fixed c f)) _).mp h0.2.2.2).mpr
          (by rw [products.2.1,eq,formation.2.1];exact Shared.identicalSteps.1)
      simp [answer,accepts,read,diff,formation.2.2.2.clear,formation.2.2.2.speaker] at applies
    obtain ⟨on,fresh,second,same,left⟩ := sameProduct (s := formed) h0.2.1 back changed
    have right := second.2.1
    have ne : r.2 ≠ x*y := same ▸ (different second.2.2).2
    change r.2 ∈ step formed.stock x y at right
    rw [step,if_pos on,other _ ne] at right
    have end' := filterThree x on.1 y on.2.1 on.2.2 fresh r.1 left
    have value : r.1⁻¹ * (x*y) = r.2 := by rw [← same,inv_mul_cancel_left]
    have rr : r = q true := by simp [r,on]
    dsimp only at end'
    rw [value] at end'
    have force := end' right second.2.2
    rw [rr] at force
    exact force (hit b0 h0) (hit b1 h1) (hit b2 h2)
  · rintro ⟨rfl,hq⟩ L
    have ready := (changes born.2 L).2.2
    obtain ⟨live,off,keep,back,got⟩ := deliveredAgain ready 0
    have ok := (sameMachine got).2.1
    rw [back] at ok
    rw [withoutReply off] at back ok
    have on := possible ready.present (by decide : enabled fixed a f)
    simp only [tested,decide_eq_true on,hq]
    exact ⟨off,keep.2.1,back,ok⟩

end ContinuationChoice.Encounter.Field.Renew
