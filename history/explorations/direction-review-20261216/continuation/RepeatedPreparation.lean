import RepeatedAnswer
import AfterTheSameHistory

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

open Concern.Arrangements

/-- Given a fixed way of classifying duplicate products, when does the
evidence force the two contacts to restore the stock? Test this at any
entry state. The records start at source and show the entire stock after
every attempt. The procedure selecting the two contacts is unchanged. -/
theorem evidenceForReturn {C : Type*} [DecidableEq C]
    (label : State M → Call M → C) (data : Script M → Prop)
    {s : Net} (r : Rest s) (p : Call M) (q : Bool → Call M)
    (ok : ∀ L : List Change, tested ((L.map Change.call).foldl act initial) p q) :
    let t := s.scene.stock
    (∀ rule : C → Bool, (∀ l, data l → film (table label rule) source l = film old source l) →
       follow (applyRule (table label rule)) t [p,q true] = t) ↔
      ∃ l, data l ∧ seen label source l (label (step t a f) (a,f)) := by
  obtain ⟨rfl,second⟩ := (uniqueAgain p q).mp ok
  have on := possible r.present (show enabled fixed a f by decide)
  have dup : repeats (step s.scene.stock a f) (a,f) := by
    refine ⟨stay on,?_⟩
    change a*f ∈ step s.scene.stock a f
    rw [step,if_pos on,target]
    exact r.spare
  dsimp only
  rw [second,← identified_iff label source data _ _ dup]
  apply forall_congr'
  intro rule
  have first : applyRule (table label rule) s.scene.stock (a,f) = step s.scene.stock a f :=
    (sameStep _ _ _).mpr (fun h => (r.spare h.2).elim)
  rw [follow,first,follow,follow,Composite.undo]

/-- If the decision depends only on the product, the ninth contact
already settles the question. A rule using the left participant instead
fits the same seventeen observations and both hits, but leaves a*f.
A further contact distinguishes the two laws by success alone without
changing either stock. No claim is made about preserving memories. -/
theorem samePast (p : Call M) (q : Bool → Call M)
    (ok : ∀ L : List Change, tested ((L.map Change.call).foldl act initial) p q) :
    let t := initial.scene.stock
    let z := applyRule involutiveLeft t p
    let more := insert (a*f) t
    let byItem := fun (_ : State M) (r : Call M) => r.1*r.2
    (∀ rule : M → Bool,
      film (table byItem rule) source Shared.prior = film old source Shared.prior →
      follow (applyRule (table byItem rule)) t [p,q true] = t) ∧
    film involutiveLeft source Shared.prior = film old source Shared.prior ∧
    follow (applyRule involutiveLeft) source Shared.prior = t ∧
    enabled t p.1 p.2 ∧ enabled z (q true).1 (q true).2 ∧
    a*f ∉ t ∧ follow (applyRule involutiveLeft) t [p,q true] = more ∧
    ¬enabled t a (a*f) ∧ applyRule old t (a,a*f) = t ∧
    enabled more a (a*f) ∧ applyRule involutiveLeft more (a,a*f) = more := by
  let byItem := fun (_ : State M) (r : Call M) => r.1*r.2
  have ninth : seen byItem source Shared.prior (a*f) := by
    iterate 8 right
    left
    exact ⟨by unfold repeats; decide,by decide⟩
  have fixedItem := (evidenceForReturn byItem (· = Shared.prior) born.2 p q ok).mpr
    ⟨Shared.prior,rfl,ninth⟩
  dsimp only
  refine ⟨fun rule matchPrior => fixedItem rule (by rintro _ rfl; exact matchPrior),?_⟩
  obtain ⟨rfl,second⟩ := (uniqueAgain p q).mp ok
  have past : film involutiveLeft source Shared.prior = film old source Shared.prior := by decide
  have on := possible born.2.present (show enabled fixed a f by decide)
  have first : applyRule involutiveLeft initial.scene.stock (a,f) =
      step initial.scene.stock a f :=
    (sameStep _ _ _).mpr (fun h => (born.2.spare h.2).elim)
  rw [second,first]
  refine ⟨past,(sameEnd _ past).trans formation.2.1.symm,on,stay on,born.2.spare,?_,?_⟩
  · rw [follow,first,follow,follow]
    have grew : step initial.scene.stock a f = insert (a*f) initial.scene.stock := by
      rw [step,if_pos on,Composite.flip,if_neg born.2.spare]
    have there : a*f ∈ step initial.scene.stock a f := by rw [grew];exact mem_insert_self ..
    rw [applyRule,if_pos ⟨stay on,there,by decide⟩]
    exact grew
  · have off := (starts on born.2.spare).1
    have live : enabled (insert (a*f) initial.scene.stock) a (a*f) :=
      ⟨mem_insert_of_mem on.1,mem_insert_self ..,(new_partners on.2.2).1⟩
    have back : a*(a*f) ∈ insert (a*f) initial.scene.stock := by
      rw [← mul_assoc,show a*a = 1 by decide,one_mul]
      exact mem_insert_of_mem on.2.1
    refine ⟨off,?_,live,?_⟩
    · simp [applyRule,step,off]
    · rw [applyRule,if_pos ⟨live,back,by decide⟩]

end ContinuationChoice.Encounter.Field.Renew
