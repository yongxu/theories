import ProofAudit
import Trade
import Agreement
import Signal

open CommonPrice CommonPrice.Trip

-- Two A tie three B. One A and two B then strictly beat two A.
example {R : Trade.Bundle → Trade.Bundle → Prop}
    (s : Trade.Stable R) (tie : Trade.Tie R 2 3) :
    R (2,0) (1,2) ∧ ¬ R (1,2) (2,0) := by
  have h := (Trade.calibrated (by decide : 0 < 2)).mp ⟨s,tie⟩
  rw [h,h]
  decide

-- Even allowing arbitrary integer scores for each count will not work.
example (f g : Nat → Int)
    (fit : ∀ a b c d, Trade.joint (a,b) < Trade.joint (c,d) →
       f a + g b < f c + g d) : False := by
  obtain ⟨first, second, both⟩ := Trade.jointComparisons
  exact Trade.conflict (· + ·) (· < ·) Int.add_assoc Int.add_comm
    (by intro a b c d h i; change a + c < b + d; omega)
    (by intros; omega) f g
    (fit _ _ _ _ first) (fit _ _ _ _ second) (fit _ _ _ _ both)
    (by intro a b c h; change a + c < b + c at h; omega)

private def early (d : Bool) := d
private def late (_ : Bool) := ()

-- Keeping fares fixed, admit half-unit wallets and reserves.
example : Rankable (cost late 80 81) ∧ ¬ Common (cost late 80 81) ∧
    ¬ Rankable (fun x c => 2 * cost late 80 81 x c) := by
  haveI : Nonempty (Request Bool) := ⟨known false⟩
  have no : ¬ Common (cost late 80 81) := by
    rw [priceIff]
    rintro (injective | impossible)
    · exact Bool.false_ne_true (injective false true rfl)
    · contradiction
  refine ⟨(rankableIff _).mpr ?_, no, fun h => no ((halfUnit _).mp h)⟩
  intro x y c d
  cases x <;> cases y <;> by_cases hc : Separates late c <;>
    by_cases hd : Separates late d <;> simp [cost, hc, hd]

example : Common (cost early 80 500) ∧ ¬ Common (cost late 80 500) := by
  rw [priceIff, priceIff]
  exact ⟨Or.inl (fun _ _ h => h), fun h =>
    Bool.false_ne_true ((h.resolve_right (by decide)) false true rfl)⟩

example (d : Bool) :
    cost early 80 500 true (known d) = cost late 80 500 true (known d) := by
  rw [quoted, quoted]

-- Start with 500, earn 300 if working. The two late-signal options
-- each meet a real requirement the other fails.
example :
    let k := cost late 80 500
    let a := (false,500)
    let b := (true,800)
    let t := (known false,720)
    let u := (anyDest Bool,500)
    keeps k t b ∧ ¬ keeps k t a ∧ keeps k u a ∧ ¬ keeps k u b := by
  have indist : ¬ Separates late (anyDest Bool) :=
    fun h => Bool.false_ne_true (h false true trivial trivial rfl)
  dsimp only [keeps]
  rw [quoted]
  simp [cost, indist]

example : Can early 80 500 true (anyDest Bool) 300 ∧
    ¬ Can late 80 500 true (anyDest Bool) 300 := by
  rw [(workIff early 80 500 300 (by decide) (by decide) _).1,
      (workIff late 80 500 300 (by decide) (by decide) _).1]
  exact ⟨fun _ _ _ _ e => e, fun h => Bool.false_ne_true (h false true trivial trivial rfl)⟩

example {D S S' : Type} (q : D → S) (q' : D → S') :
    (∀ t, Can q 80 500 true t 300 → Can q' 80 500 true t 300) ↔
    (∀ a b, q' a = q' b → q a = q b) := by
  obtain ⟨whole, pairs⟩ := transfer (low := 80) (w := 300) (high := 500)
    q q' (by decide) (by decide)
  exact whole.trans pairs

run_cmd Audit.auditModules [`Trade, `Agreement, `Price, `Signal]
