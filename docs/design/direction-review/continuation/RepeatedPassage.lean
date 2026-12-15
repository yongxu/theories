import ReturningReceiver

/-! Arbitrarily many complete returns of the temporary product. No site
is told how many there will be or which one is the last. -/
set_option autoImplicit false
namespace ContinuationChoice.Encounter.Field.Renew
open Composite Finset
open JointDecision.Attempts.Futures
open Handoff.Four
set_option maxRecDepth 4096

variable {s : Net} {x : M}

def double (s : Net) (x : M) := write (write s (x,f)) (x,f)

theorem oldStock (s : Net) (x : M) : (double s x).scene.stock = s.scene.stock :=
  Composite.undo _ x f

theorem twiceRight (on : enabled s.scene.stock x f) :
    read (double s x) f =
      ⟨(read s f).out,!(read s x).out,(read s f).parity⟩ := by
  have again : enabled (write s (x,f)).scene.stock x f := stay on
  rw [double,atRight again,atLeft on,atRight on]
  simp

theorem twiceOther (on : enabled s.scene.stock x f) (i : M)
    (r : i ≠ f) (k : i ≠ x*f) : read (double s x) i = read s i := by
  by_cases l : i = x
  · subst i
    have again : enabled (write s (x,f)).scene.stock x f := stay on
    rw [double,atLeft again,atLeft on]
    simp
  exact (remote _ i l r k).trans (remote _ i l r k)

theorem preserved (b : Coherent s) (on : enabled s.scene.stock x f) (out : x*f ∉ fixed) :
    Coherent (double s x) := by
  have kept (i : M) (m : i ∈ fixed) (diff : i ≠ f) :=
    twiceOther on i diff (fun e => out (e ▸ m))
  have aa := kept a (by decide) (by decide)
  have cc := kept c (by decide) (by decide)
  constructor
  · rw [oldStock];exact b.present
  · rw [oldStock];exact b.spare
  · rw [oldStock,aa,cc];exact b.track
  · rw [twiceRight on,cc];exact b.sync
  · rw [twiceRight on];exact b.here
  · rw [kept h (by decide) (by decide),aa]; exact b.noH
  · rw [kept d (by decide) (by decide),kept e (by decide) (by decide)];exact b.noD

def copies : Nat → Script M
  | 0 => [(a,f),(a,f)]
  | n+1 => (a,f)::(a,f)::copies n

theorem repeated (b : Coherent s) (off : answer s (a,f) = false) (n : Nat) :
    let L := copies n
    let t := L.foldl act s
    Live s.scene.stock L ∧ quiet s L = true ∧ keptDuring s.scene.stock s.scene.stock L ∧
    t.scene.stock = s.scene.stock ∧ Told t := by
  induction n generalizing s
  all_goals
    have on := possible b.present (show enabled fixed a f by decide)
    have again := stay on
    have silent2 := secondQuiet (s := s) on
    have extra : s.scene.stock ⊆ step s.scene.stock a f := by
      rw [step,if_pos on,Composite.flip,if_neg b.spare]
      exact subset_insert ..
    have sent : Told (double s a) := by
      refine ⟨preserved b on (by decide),?_⟩
      rw [twiceRight on,twiceOther on a (by decide) (by decide)]
    have done (L : Script M) :
        ((a,f)::(a,f)::L).foldl act s = L.foldl act (double s a) := by
      rw [List.foldl_cons,act,if_neg (by simp [off]),List.foldl_cons,
        act,if_neg (by simp [silent2])]
      rfl
  case zero =>
    dsimp only
    refine ⟨⟨on,again,trivial⟩,by simp [copies,quiet,off,silent2],
      ⟨Subset.refl _,extra,?_⟩,?_⟩
    · change s.scene.stock ⊆ step (step s.scene.stock a f) a f
      rw [Composite.undo]
    · rw [copies,done]
      exact ⟨oldStock s a,sent⟩
  case succ n ih =>
    have no : answer (double s a) (a,f) = false := by
      rw [answer,accepts,sent.message]
      cases (read (double s a) a).out <;> simp
    obtain ⟨live,none,hold,back,end'⟩ := ih sent.toCoherent no
    rw [oldStock] at live hold back
    have path : Live s.scene.stock (copies (n+1)) := by
      rw [copies,Live,Live,Composite.undo]
      exact ⟨on,again,live⟩
    have keep : keptDuring s.scene.stock s.scene.stock (copies (n+1)) := by
      rw [copies,keptDuring,keptDuring,Composite.undo]
      exact ⟨Subset.refl _,extra,hold⟩
    dsimp only
    refine ⟨path,?_,keep,?_⟩
    · simp only [copies,quiet,off,silent2,Bool.not_false,Bool.true_and]
      exact none
    · rw [copies,done]
      exact ⟨back,end'⟩

theorem deliveredAgain (p : Rest s) (n : Nat) :
    let L := copies n
    let t := L.foldl act s
    Live s.scene.stock L ∧ quiet s L = true ∧ keptDuring s.scene.stock s.scene.stock L ∧
    t.scene.stock = s.scene.stock ∧ Told t := by
  apply repeated p.toCoherent
  rw [answer,accepts,p.idle]
  cases (read s f).parity <;> cases (read s a).out <;> simp

end ContinuationChoice.Encounter.Field.Renew
