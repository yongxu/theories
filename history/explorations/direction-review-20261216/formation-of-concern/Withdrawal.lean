import AfterOneUse

/- Connect the new transcript to the previous two-sided process. Keep the
    withdrawal separate from the comparison bits in each Stock.Entry. -/
set_option autoImplicit false
namespace OrbitAudit.Stock.Inquiry

variable {D X : Type} [DecidableEq X]

def stock (A B : List D) : Test (List (D → X)) X where
  offer
    | [] => []
    | m::_ => (A ++ B).map m
  advance ds _ := ds.tail

theorem readsPlay (A B : List D) (w : X → Nat) (used : List X)
    (d : List (D → X)) :
    (run (stock A B) (fixed w) d.length d used).map (fun r => r.2.2) =
    (play A B w used d).map (fun e => e.1) := by
  induction d generalizing used with
  | nil => rfl
  | cons m ms ih =>
    rw [List.length_cons,run,play,List.map_cons,List.map_cons]
    have h : free used ((A ++ B).map m) = openTo A m used ++ openTo B m used := by
      simp [free,openTo,List.filter_append]
    simp only [stock,List.tail_cons,h]
    exact congrArg (List.cons _) (ih _)

/-- The actual stock routine, with no time-varying preference, can replay
    any legal sequence of withdrawals given the same supply rows. -/
theorem byPlay (A B : List D) (d : List (D → X)) (used : List X)
    (p : Pick (List (D → X)) X) (ok : full p) :
    let r := run (stock A B) p d.length d used
    ∃ w, (∀ z, 0 < w z) ∧ leads w r ∧
      (play A B w used d).map (fun e => e.1) = r.map (fun e => e.2.2) := by
  dsimp only
  obtain ⟨pos,eq,hi⟩ := replay ok (stock A B) d.length d used
  refine ⟨_,pos,hi,?_⟩
  rw [← readsPlay,eq]

/- Two additional readings of the same transactions. The first row's
   left menu contains both x and y. The right menu contains z alone.
   No physical outcome that was taken can be taken twice. -/
namespace Extra

inductive Thing | x | y | z deriving DecidableEq
open Thing
def table : List (Thing → Thing) := [id,id]
def before : Thing → Nat | x => 2 | y => 1 | z => 2
def after : Thing → Nat | x => 1 | y => 2 | z => 1

def changed : List (Entry Thing) :=
  let a := event before [x,y] [z]
  a :: play [x,y] [z] after a.1.toList [id]

theorem seen : changed = [(some x,false,false), leftWin y] := by decide

theorem sameWithdrawals :
    (play [x,y] [z] (priority [x,y]) [] table).map Prod.fst = changed.map Prod.fst := by
  decide

theorem noFixed : ¬ ∃ w, play [x,y] [z] w [] table = changed := by
  rintro ⟨w,e⟩
  rw [seen] at e
  have start : event w [x,y] [z] = (some x,false,false) := (List.cons.inj e).1
  have next := (List.cons.inj e).2
  rw [List.append_nil] at next
  change play [x,y] [z] w (event w [x,y] [z]).1.toList [id] = [leftWin y] at next
  rw [start] at next
  have end' : event w [y] [z] = leftWin y := (List.cons.inj next).1
  have first : ¬evalSet w [z] < evalSet w [x,y] := by
    rw [← Nat.blt_eq]
    have h : Nat.blt (evalSet w [z]) (evalSet w [x,y]) = false :=
      congrArg (fun e => e.2.1) start
    simp [h]
  have last : evalSet w [z] < evalSet w [y] := Nat.blt_eq.mp
    (congrArg (fun e => e.2.1) end')
  have le := (belowAll w [x,y] _).mp (Nat.le_of_not_gt first) y (by simp)
  exact Nat.not_le_of_gt last ((belowAll w [y] _).mpr (by simpa using le))

end Extra
#print axioms byPlay
#print axioms Extra.noFixed
end OrbitAudit.Stock.Inquiry
