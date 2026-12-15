import Questions

/-! What must a reply preserve to decide whether changing an upstream choice helps?
The parties, comparison class, and permission to repeat are specified in the protocol.
The last result forgets the threshold model deliberately: it checks what receipts alone imply. -/
set_option autoImplicit false
namespace Asked.Reopen

variable {World X : Type}

/-- The receiver can only keep the old item or use the other one. -/
def benefit (before moved other : Bool) : Bool :=
  !before && (if moved then other else before)

theorem splitEffect (before moved other : Bool) :
    benefit before moved other = (!before && moved && other) := by
  cases before <;> cases moved <;> cases other <;> rfl

/-- Changing a previous success loses it exactly when C moves *and* the other
item fails. In that stratum, movement and success together count retention. -/
theorem lossOfSuccess (before moved other : Bool) :
    let after := if moved then other else before
    (before && !after) = (before && moved && !other) ∧
    (before && moved && after) = (before && moved && other) := by
  cases before <;> cases moved <;> cases other <;> decide

/-- If a change carries no cost, following it blindly after a zero already maximizes
the receiver's outcome, without identifying whether it helped. -/
theorem afterZero (moved other : Bool) :
    let after := if moved then other else false
    max false after = after ∧ after = benefit false moved other := by
  cases moved <;> cases other <;> decide

/-- With a nonconstant target, one binary reply suffices exactly when it agrees
with that target throughout the allowed class, up to one common reversal. -/
theorem oneReply (target bit : World → Bool)
    (varies : ∃ u v, target u ≠ target v) :
    (∃ use : Bool → Bool, ∀ w, use (bit w) = target w) ↔
      ∃ reverse : Bool, ∀ w, (bit w ^^ reverse) = target w := by
  constructor
  · rintro ⟨use,h⟩
    have ne : use false ≠ use true := by
      intro eq
      obtain ⟨u,v,different⟩ := varies
      apply different
      rw [← h u, ← h v]
      cases bit u <;> cases bit v <;> simp [eq]
    refine ⟨use false, fun w => ?_⟩
    rw [← h w]
    cases bit w
    · simp
    · revert ne
      cases use false <;> cases use true <;> decide
  · exact fun ⟨r,hr⟩ => ⟨fun x => x ^^ r, hr⟩

/-- A parity of two favourable conditions separates joint success if and only if
simultaneous failure is ruled out. This orientation expects equality for success. -/
theorem compatible (moved other : Bool) :
    (!(moved ^^ other) = benefit false moved other) ↔
      (moved = true ∨ other = true) := by
  cases moved <;> cases other <;> decide

/-- A bit that decides joint success cannot also identify which of two
distinct failures occurred, even if the observer can use separate decoders. -/
theorem sharedFailure (p d bit : World → Bool)
    (reads : ∃ use : Bool → Bool, ∀ w, use (bit w) = benefit false (p w) (d w))
    (good left right : World) (yes : p good = true ∧ d good = true)
    (a : p left = true ∧ d left = false) (b : p right = false ∧ d right = true) :
    bit left = bit right ∧ ¬ ∃ decode : Bool → Bool, ∀ w, decode (bit w) = p w := by
  have diff : ∃ u v, benefit false (p u) (d u) ≠ benefit false (p v) (d v) := by
    exact ⟨good,left,by simp [yes.1,yes.2,a.1,a.2,benefit]⟩
  obtain ⟨r,h⟩ := (oneReply (fun w => benefit false (p w) (d w)) bit diff).mp reads
  have paired : (bit left ^^ r) = (bit right ^^ r) := by
    rw [h left,h right,a.1,a.2,b.1,b.2]
    rfl
  have same : bit left = bit right := by
    revert paired
    cases bit left <;> cases bit right <;> cases r <;> decide
  refine ⟨same,?_⟩
  rintro ⟨decoder,readsP⟩
  have impossible := congrArg decoder same
  rw [readsP,readsP,a.1,b.1] at impossible
  contradiction

/-- A novel comparison needs actual evidence at every place where absolute bits
can still vary freely. If the new input was never compared here, flipping it
preserves even the questions that were chosen adaptively from earlier answers. -/
theorem needVisit (r : Rule X) (f : X → Bool) (n : Nat) (x y : X) (xy : x ≠ y)
    (fresh : ∀ q b, (q,b) ∈ log r f n → q.1 ≠ some x ∧ q.2 ≠ some x) :
    ∃ g, log r f n = log r g n ∧ answer f (some x,some y) ≠ answer g (some x,some y) := by
  classical
  let g : X → Bool := fun z => if z = x then !(f z) else f z
  have stable : ∀ u : Item X, u ≠ some x → mark f u = mark g u := by
    rintro (_|z) h
    · rfl
    · have hx : z ≠ x := fun e => h (congrArg some e)
      simp [mark,g,hx]
  refine ⟨g,(sameLog r f g n).mpr ?_,?_⟩
  · intro q b mem
    obtain ⟨l,h⟩ := fresh q b mem
    unfold answer
    rw [stable q.1 l, stable q.2 h]
  · simp only [answer, mark, g, if_pos rfl, if_neg (Ne.symm xy)]
    cases f x <;> cases f y <;> decide

end Asked.Reopen
