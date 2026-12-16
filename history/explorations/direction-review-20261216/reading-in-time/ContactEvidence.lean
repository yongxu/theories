import BeforeLoss

/-! An opportunity to interact is not itself delivery. First bound
what ANY deterministic pair update could carry. Then attain this bound
for one question using the same Boolean operation at every contact. -/
set_option autoImplicit false
namespace InTime.Spread

variable {I V : Type} {E : Type*} [DecidableEq I]

def joinAt (p : I × I) (v : I → E → Prop) (i : I) (e : E) :=
  if i = p.1 ∨ i = p.2 then v p.1 e ∨ v p.2 e else v i e

def toDate (L : List (I × I)) (v : I → E → Prop) :=
  L.foldl (fun a p => joinAt p a) v

def orderOf (L : List (Contact I V)) := L.map fun p => (p.left,p.right)

def respects (v : I → E → Prop) (input : (E → Prop) → I → V) :=
  ∀ (q r : E → Prop) i, (∀ e, v i e → (q e ↔ r e)) → input q i = input r i

theorem oneStep (p : Contact I V) {v : I → E → Prop} {input : (E → Prop) → I → V}
    (localInput : respects v input) :
    respects (joinAt (p.left,p.right) v) (fun q => p.apply (input q)) := by
  intro q r i agree
  by_cases touched : i = p.left ∨ i = p.right
  · have both : ∀ e, v p.left e ∨ v p.right e → (q e ↔ r e) := by
      simpa only [joinAt, if_pos touched] using agree
    have eq := p.localPair (input q) (input r)
      (localInput q r _ (fun e h => both e (.inl h)))
      (localInput q r _ (fun e h => both e (.inr h)))
    rcases touched with rfl | rfl
    · exact eq.1
    · exact eq.2
  · dsimp only
    rw [p.outside _ _ (fun h => touched (.inl h)) (fun h => touched (.inr h)),
        p.outside _ _ (fun h => touched (.inl h)) (fun h => touched (.inr h))]
    exact localInput q r i (by simpa only [joinAt, if_neg touched] using agree)

theorem stillLocal (L : List (Contact I V)) {v : I → E → Prop} {input : (E → Prop) → I → V}
    (localInput : respects v input) :
    respects (toDate (orderOf L) v) (fun q => run L (input q)) := by
  induction L generalizing v input with
  | nil => exact localInput
  | cons p L ih => exact ih (oneStep p localInput)

/- True means no missing member of the tested group has been seen. -/
open Classical in
noncomputable def allHere (v : I → E → Prop) (q : E → Prop) (i : I) :=
  decide (∀ e, v i e → q e)

omit [DecidableEq I] in
theorem here (v : I → E → Prop) (q : E → Prop) (i : I) :
    allHere v q i = true ↔ ∀ e, v i e → q e := by simp [allHere]

omit [DecidableEq I] in
theorem localBit (v : I → E → Prop) : respects v (allHere v) := by
  intro q r i h
  exact Bool.eq_iff_iff.mpr ((here ..).trans (Iff.trans
    ⟨fun a e m => (h e m).mp (a e m), fun a e m => (h e m).mpr (a e m)⟩ (here ..).symm))

def compareAt (p : I × I) : Contact I Bool where
  left := p.1
  right := p.2
  apply x k := if k = p.1 ∨ k = p.2 then x p.1 && x p.2 else x k
  outside x k l r := if_neg (fun h => h.elim l r)
  localPair x y a b := by simp [a,b]

theorem carries (p : I × I) (v : I → E → Prop) (q : E → Prop) :
    (compareAt p).apply (allHere v q) = allHere (joinAt p v) q := by
  funext i
  apply Bool.eq_iff_iff.mpr
  by_cases touch : i = p.1 ∨ i = p.2
  · simp only [compareAt, if_pos touch, Bool.and_eq_true, here, joinAt]
    exact ⟨fun ⟨a,b⟩ e h => h.elim (a e) (b e),
      fun h => ⟨fun e m => h e (.inl m),fun e m => h e (.inr m)⟩⟩
  · simp only [compareAt, if_neg touch, here, joinAt]

theorem gathered (L : List (I × I)) (v : I → E → Prop) (q : E → Prop) :
    run (L.map compareAt) (allHere v q) = allHere (toDate L v) q := by
  induction L generalizing v with
  | nil => rfl
  | cons p L ih =>
    change run (L.map compareAt) ((compareAt p).apply (allHere v q)) = _
    rw [carries]
    exact ih _

end InTime.Spread
