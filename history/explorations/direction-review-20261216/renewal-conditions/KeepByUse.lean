import Takers

/-!
# An exact finite-prefix condition for handing on the old answer

Every draw at 9 is an actual payment in one of the two alternately
supplied machines. A successful right landing there first changes
the old answer three ticks after that landing. Widths at all other
times and every width of the third machine are arbitrary.
-/
namespace ReturnFuel.Rebuild.Fault.Front.Touch.Crew

open Relay (Stage)

variable {p : Input} {here : Bool} {n : Nat}

private theorem projects {z : Device} {u : Stage} (eq : view z = u.frame) (a w : Bool) :
    view (attend z a w) = (u.next a true w).frame :=
  (Stage.agrees eq a true w).2.2

private theorem roles (p : Input) (n : Nat) :
    ((nextAt n).next false true (p.widths (2*n))).next false true (p.widths (2*n+1)) =
      dueAt p (n+1) := by
  by_cases z : n = 0
  · subst n; rfl
  rw [nextAt,if_neg z,dueAt,if_neg (by omega),show 2*(n+1)-1 = 2*n+1 by omega]
  rfl

private theorem bills (p : Input) (n : Nat) :
    ((dueAt p n).next false true (p.widths (2*n))).charge = requested p n := by
  unfold dueAt requested
  split
  · rfl
  cases p.widths (2*n-1) <;> rfl

theorem offered (s : InPlace p here n) : Offers here (mid p here n).field :=
  s.1.offers

theorem actualNeed (s : InPlace p here n) : take9 (mid p here n) = requested p n := by
  have e : view (mid p here n).due =
      ((dueAt p n).next false true (p.widths (2*n))).frame := projects s.2.1 _ _
  rw [take9, (offered s).both.1]
  exact (Stage.agrees e true true true).2.1.trans (bills p n)

theorem nextRead (s : InPlace p here n) :
    register (run p here (n+1)).field 10 = (here && requested p n) := by
  change register (retire (mid p here n).field (take9 (mid p here n)) (take10 (mid p here n))) 10 = _
  rw [answerAfter (offered s),actualNeed s]

theorem nextPair (s : InPlace p here n) (need : requested p n = true) :
    InPlace p here (n+1) := by
  have on := (offered s).both.1
  refine ⟨?_,?_,?_⟩
  · change Stores here (retire _ (take9 (mid p here n)) _)
    rw [actualNeed s,need]
    exact renew (offered s) _
  · have eq := projects (projects s.2.2 false (p.widths (2*n))) false (p.widths (2*n+1))
    rw [roles] at eq
    exact eq
  · have eq : view (mid p here n).due =
        ((dueAt p n).next false true (p.widths (2*n))).frame := projects s.2.1 _ _
    have q := projects eq ((mid p here n).field 9) (p.widths (2*n+1))
    rw [on] at q
    have r : ((dueAt p n).next false true (p.widths (2*n))).charge = true :=
      (bills p n).trans need
    have full (z : Stage) (c : z.charge = true) (w : Bool) : z.next true true w = .ready := by
      cases z <;> first | rfl | contradiction
    rw [full _ r,← on] at q
    exact q

def Cover (p : Input) (n : Nat) := ∀ k, k < n → requested p k = true

def ShortLandings (p : Input) (n : Nat) := ∀ i, i+2 < n → p.widths (2*i+3) = false

theorem iffShort (p : Input) (n : Nat) : Cover p n ↔ ShortLandings p n := by
  constructor
  · intro c i li
    have u := c (i+2) li
    rw [requested,if_neg (by omega),show 2*(i+2)-1 = 2*i+3 by omega] at u
    exact Bool.not_eq_true' _ |>.mp u
  · intro miss k lk
    rw [requested]
    split
    · rfl
    have u := miss (k-2) (by omega)
    rw [show 2*(k-2)+3 = 2*k-1 by omega] at u
    rw [u]; rfl

theorem place (here : Bool) (h : Cover p n) : InPlace p here n := by
  induction n with
  | zero => exact initial p here
  | succ k ih =>
    exact nextPair (ih fun j l => h _ (by omega)) (h k (by omega))

def Retains (p : Input) (n : Nat) :=
  ∀ j, j ≤ n → ∀ here, register (run p here j).field 10 = here

theorem recordIff (p : Input) (n : Nat) : Retains p n ↔ Cover p n := by
  constructor
  · intro t
    induction n with
    | zero => exact fun _ l => False.elim (by omega)
    | succ k ih =>
      have earlier := ih (fun j l => t j (by omega))
      have here := t (k+1) (Nat.le_refl _) true
      rw [nextRead (place true earlier),Bool.true_and] at here
      intro j l
      rcases (show j < k ∨ j = k by omega) with lt|rfl
      · exact earlier _ lt
      · exact here
  · intro h j l a
    exact (place a (n:=j) (p:=p) fun i hi => h _ (by omega)).1.answer

theorem allRounds (p : Input) :
    (∀ n, Retains p n) ↔ ∀ i, p.widths (2*i+3) = false := by
  constructor
  · exact fun ok i => (iffShort p _).mp ((recordIff p _).mp (ok (i+3))) i (by omega)
  · exact fun bad n => (recordIff p _).mpr ((iffShort p _).mpr fun i _ => bad i)

theorem firstLong (p : Input) (i : Nat) (prior : ∀ j, j < i → p.widths (2*j+3) = false)
    (suc : p.widths (2*i+3) = true) :
    Retains p (i+2) ∧ ∀ here,
      (mid p here (i+2)).field 9 = true ∧ take9 (mid p here (i+2)) = false ∧
      register (run p here (i+3)).field 10 = false := by
  have h : Cover p (i+2) := (iffShort _ _).mpr fun j l => prior j (by omega)
  have off : requested p (i+2) = false := by
    rw [requested,if_neg (by omega),show 2*(i+2)-1 = 2*i+3 by omega,suc]
    rfl
  refine ⟨(recordIff _ _).mpr h,fun b => ⟨(offered (place b h)).both.1,
    (actualNeed (place b h)).trans off,?_⟩⟩
  rw [nextRead (place b h),off,Bool.and_false]

#print axioms actualNeed
#print axioms nextRead
#print axioms nextPair
#print axioms iffShort
#print axioms recordIff
#print axioms allRounds
#print axioms firstLong

end ReturnFuel.Rebuild.Fault.Front.Touch.Crew
