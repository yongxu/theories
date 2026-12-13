import OpenAgain
import RenewalLedger

/-!
# The carrier histories in the archived accounting system

C records a usable carrier anywhere, D a retired one. On contact C
captures a pulse, making CF. One D with that CF gives back C and a
resource R. Assembling R returns one more C. These are the original
events and enabling conditions. Only counts are projected. The line
that supplies the pulse is outside this material ledger.
-/
namespace ReturnFuel.Book

open RenewalLedger

def level (n d : Nat) : State := {c := n, d := d}
def book (f : Frame) := level f.active f.d

def cycle : List Event := [.capture,.accessRepair,.assemble]
def events (f : Frame) (p : Bool) :=
  (if f.spend p then cycle else []) ++ List.replicate f.wear Event.cWear

private theorem use (n d : Nat) :
    Trace (fun _ => True) (level (n+1) (d+1)) cycle (level (n+2) d) := by
  have eq : step .assemble (step .accessRepair (step .capture (level (n+1) (d+1)))) =
      level (n+2) d := by
    simp [level,step,input,output]; omega
  refine .cons trivial ?_ (.cons trivial ?_ (.cons trivial ?_ ?_))
  · simp [Enabled,Nonnegative,AtLeast,level,input] <;> omega
  · simp [Enabled,Nonnegative,AtLeast,level,step,input,output] <;> omega
  · simp [Enabled,Nonnegative,AtLeast,level,step,input,output] <;> omega
  · rw [eq]; exact .nil _

private theorem age (n d m : Nat) (le : m ≤ n) :
    Trace (fun _ => True) (level n d) (List.replicate m Event.cWear)
      (level (n-m) (d+m)) := by
  induction m generalizing n d with
  | zero => exact .nil _
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      have eq : step .cWear (level (n+1) d) = level n (d+1) := by
        simp [level,step,input,output] <;> omega
      rw [List.replicate_succ]
      refine .cons trivial ?_ ?_
      · simp [Enabled,Nonnegative,AtLeast,level,input] <;> omega
      · rw [eq,show d + (m+1) = d+1 + m by omega, Nat.succ_sub_succ_eq_sub]
        exact ih _ _ (by omega)

private theorem join {x y z : State} {xs ys : List Event}
    (a : Trace (fun _ => True) x xs y) (b : Trace (fun _ => True) y ys z) :
    Trace (fun _ => True) x (xs ++ ys) z := by
  induction a with
  | nil => exact b
  | cons allow enabled _ ih => exact .cons allow enabled (ih b)

private theorem genuine {f : Frame} {p : Bool} (yes : f.spend p = true) :
    0 < f.active ∧ 0 < f.d := by
  simp [Frame.spend,Frame.returns] at yes
  unfold Frame.active
  omega

private theorem ready (f : Frame) (p : Bool) :
    Trace (fun _ => True) (book f) (if f.spend p then cycle else [])
      (level (f.active + (f.spend p).toNat) (f.d - (f.spend p).toNat)) := by
  unfold book
  cases h : f.spend p with
  | false => exact .nil _
  | true =>
    obtain ⟨a,b⟩ := genuine h
    obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt a)
    obtain ⟨d,k⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt b)
    rw [e,k]; exact use n d

private theorem aged (n : Nat) :
    (n-1 != 0).toNat + (n == 1).toNat = (n != 0).toNat := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

/-- No assumption on the timing, the incoming cells, or the choice
of route. In particular a failed test is charged at its expiration. -/
theorem tallyStep (f : Frame) (p w b : Bool) :
    (f.next p w b).active + f.wear = f.active + (f.spend p).toNat ∧
    (f.next p w b).d = f.d - (f.spend p).toNat + f.wear := by
  rcases f with ⟨q,r,l,t,d⟩
  have a := aged l
  have c := aged t
  cases q with
  | zero =>
    have no (x y : Bool) : (Frame.mk 0 x l t d).spend y = false := by cases y <;> cases x <;> rfl
    simp only [Frame.next,Frame.active,Frame.wear,no,beq_self_eq_true,↓reduceIte,Bool.toNat_false]
    omega
  | succ n =>
    cases r <;> cases w <;>
      simp [Frame.next,Frame.active,Frame.wear,Frame.returns] <;> omega

theorem account (f : Frame) (p w b : Bool) :
    Trace (fun _ => True) (book f) (events f p) (book (f.next p w b)) := by
  obtain ⟨ac,dc⟩ := tallyStep f p w b
  unfold book
  rw [dc,show (f.next p w b).active = f.active + (f.spend p).toNat - f.wear by omega]
  exact join (ready f p) (age _ _ _ (by omega))


variable {M : Type}

def history (rule : Control M) (m : M) (d : ReturnPass.Piece) (p w : Stream) :
    Nat → List Event
  | 0 => []
  | n+1 =>
    let s := play rule m d p w n
    history rule m d p w n ++ events (view s.2) (p n)

/-- Every prefix is an enabled history in the old model. -/
theorem executed (rule : Control M) (m : M) (d : ReturnPass.Piece) (p w : Stream) (n : Nat) :
    Trace (fun _ => True) (level 2 2) (history rule m d p w n)
      (book (view (play rule m d p w n).2)) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    simp only [history,play,project]
    exact join ih (account _ _ _ _)

/-- Material is exactly the original four carriers. The increase in
usable carriers is what was actually captured less what actually expired. -/
theorem balance (rule : Control M) (m : M) (d : ReturnPass.Piece) (p w : Stream) (n : Nat) :
    let f := view (play rule m d p w n).2
    let es := history rule m d p w n
    f.active + f.d = 4 ∧ (f.active : Int) = 2 + tally capture es - tally loss es := by
  intro f es
  have ht : Trace (fun _ => True) (level 2 2) es (book f) := executed rule m d p w n
  have mat := trace_material ht
  have eq := trace_change work (fun e => capture e - loss e)
    (fun e x => by dsimp only; have := work_step e x; omega) ht
  rw [tally_sub] at eq
  simp [work,packets,material,book,level] at mat eq
  omega

/-- If we keep only the archived bare reactions, even *arbitrary*
many enabled events cannot bring us to the counts of a right report
while retaining a live queue and a live left cell. -/
theorem bareCannot {s : Frame} {es : List Event} (h : Trace bare (level 2 2) es (book s))
    (ok : viable s) : s.evidence = false := by
  have small := trace_available h
  simp [available,book,level] at small
  apply Bool.eq_false_iff.mpr
  intro hit
  have r : s.r ≠ 0 := by
    simp [Frame.evidence,Frame.returns] at hit
    simpa [hit.1] using hit.2.2
  have l := Nat.ne_of_gt ok.2
  have q := ok.1
  simp [Frame.active, bne_iff_ne.mpr r, bne_iff_ne.mpr l] at small
  omega

#print axioms account
#print axioms executed
#print axioms balance
#print axioms bareCannot
end ReturnFuel.Book
