import LastRead

/-!
# Moving the extra read strictly before the last round
-/
set_option autoImplicit false
namespace EarlierRead

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize MovingAssay
open ReadAssay (sign signs)
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j b : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}

open AssayScale ThinReply LastRead ShortScript MarkReply TwoReplies SpareFlight RemainingTests

/-- All counts, including those on unused branches, are before the
last available slot. The number of rounds is an upper bound. -/
def early : {j b : Nat} → Trial R j b → Prop
  | _,_,.done _ => True
  | _,_,.see _ k => ∀ z, early (k z)
  | n+1,_,.count _ _ k => 0 < n ∧ ∀ z v, early (k z v)

omit [DecidableEq S] in
theorem cons {u v : List (Reply S)} {a c : Reply S}
    (e : through (j+2) (a::u) (c::v)) : a = c ∧ through (j+1) u v := by
  have h : a :: u.take j = c :: v.take j := e.1
  exact ⟨(List.cons.inj h).1,(List.cons.inj h).2,(List.cons.inj e.2).2⟩

omit [DecidableEq S] in
theorem noCount (T : Trial R j 0) : early T := by
  induction j with
  | zero => cases T; trivial
  | succ j ih =>
    cases T with
    | done => trivial
    | see _ k => exact fun z => ih (k z)

theorem equal (T : Trial R j b) (bound : early T)
    (e : through j (log N lag o life w f (full T s) s) (log N lag o life w g (full T s) s)) :
    run (real R N lag o life w f) T s = run (real R N lag o life w g) T s := by
  induction T generalizing s with
  | done => rfl
  | @see j b a next ih =>
    simp only [full,log] at e
    simp only [run,real]
    cases j with
    | zero =>
      have z := (List.cons.inj e.2).1
      rw [z]
      cases next (shot N lag o life w s g a.1.val a.2).1
      rfl
    | succ j =>
      obtain ⟨h,u⟩ := cons e
      rw [h] at u ⊢
      exact ih _ (bound _) u
  | @count j b a k next ih =>
    cases j with
    | zero => exact (Nat.lt_irrefl _ bound.1).elim
    | succ j =>
      simp only [full,log] at e
      simp only [run,real]
      obtain ⟨h,u⟩ := cons e
      rw [h] at u ⊢
      exact ih _ _ (bound.2 _ _) u

theorem covers {T : Trial R j b} (bound : early T) (ok : solvesWith N lag o life w s T) :
    possible R N lag o life w s j := by
  refine ⟨full T s,fun f g e => ?_⟩
  have hf := ok f
  rw [equal T bound e] at hf
  exact ⟨hf.1.symm.trans (ok g).1,hf.2.symm.trans (ok g).2⟩

theorem ordinary (yes : readyBefore R N lag o life w j s) :
    ready R N lag o life w j s := by
  induction j generalizing s with
  | zero => exact False.elim yes
  | succ j ih =>
    cases j with
    | zero => exact .inl yes
    | succ k =>
      rw [ready]
      rw [readyBefore] at yes
      exact yes.imp_right fun a => a.imp_right fun b => b.imp_right fun c => ⟨c.1,ih c.2⟩

omit [DecidableEq S] in
theorem delayed {l : Leg R} {T : Trial R j b} (past : early T) : early (postpone l T) := by
  rw [postpone,early]
  intro z
  split
  · exact past
  · trivial

omit [DecidableEq S] in
theorem acrossEarly (i l : Leg R) : early (across (j := j) i l) := by
  rw [across,early]
  exact ⟨Nat.zero_lt_succ _,fun _ _ => noCount _⟩

theorem built {p : Menu R} (m : Valid o life p) (yes : readyBefore R N lag o life w j s) :
    early (build p N lag o w j s) := by
  induction j generalizing s with
  | zero => exact False.elim yes
  | succ j ih =>
    cases j with
    | zero =>
      rw [readyBefore,Narrow] at yes
      rw [ShortScript.build,quick,if_pos yes,center,early]
      exact fun _ => trivial
    | succ k =>
      rw [ShortScript.build]
      split
      · unfold quick
        split
        · exact fun _ => trivial
        split <;> exact ⟨Nat.zero_lt_succ _,fun _ _ => trivial⟩
      · rename_i slow
        cases e : p.extra with
        | some a =>
          dsimp only [TwoReplies.skip,early]
          intro z
          split
          · exact fun _ => trivial
          split
          · exact fun _ => trivial
          · trivial
        | none =>
          dsimp only
          split
          · exact acrossEarly _ _
          split
          · exact delayed (fun _ => trivial)
          · rename_i t z
            have no : ¬ easy x y w s.book (free N lag s.busy) := by
              simpa only [TrialBudget.direct,decide_eq_true_eq,easy,Narrow,or_assoc] using slow
            rw [readyBefore] at yes
            rcases yes.resolve_left no with extra|enough|⟨_,next⟩
            · have un := m.more
              rw [e] at un
              exact (un extra).elim
            · rw [low,if_neg z] at enough
              exact (t enough).elim
            · exact delayed (ih next)

#print axioms cons
#print axioms noCount
#print axioms equal
#print axioms covers
#print axioms ordinary
#print axioms delayed
#print axioms acrossEarly
#print axioms built

end EarlierRead
