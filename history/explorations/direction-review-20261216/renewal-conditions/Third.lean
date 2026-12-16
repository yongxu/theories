import KeepByUse

/-!
# The third connection is an actual search for a later recovery

On every covered prefix it sees exactly the old alternating source.
The two users at 9 may keep landing short. The third need not.
-/
namespace ReturnFuel.Rebuild.Fault.Front.Touch.Crew

open Relay (Stage)

def client (p : Input) (here : Bool) (t : Nat) :=
  if t%2 = 0 then (run p here (t/2)).client else (mid p here (t/2)).client

def model (p : Input) := play remember false p.third (clock false) p.clientWidth

theorem odds (n : Nat) :
    clock false (2*n) = false ∧ clock false (2*n+1) = true := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega]
    exact ⟨by rw [clock,ih.2]; rfl,by rw [clock,clock,ih.2]; rfl⟩

theorem idleClient (p : Input) (n : Nat) :
    model p (2*n+1) = serve (model p (2*n)) false (p.clientWidth (2*n)) := by
  rw [model,play,(odds _).1]
  rfl

theorem feedClient (p : Input) (n : Nat) :
    model p (2*(n+1)) = serve (model p (2*n+1)) true (p.clientWidth (2*n+1)) := by
  rw [show 2*(n+1) = 2*n+1+1 by omega,model,play,(odds _).2]
  rfl

variable {p : Input} {n : Nat}

theorem rightLanding (here : Bool) (i : Nat) (h : Cover p (i+1)) :
    (mid p here (i+1)).next.live.right = true := by
  have s : view (run p here (i+1)).next = Stage.ready.frame := (place here h).2.2
  have q := (Stage.agrees s false true (p.widths (2*(i+1)))).2.2
  exact congrArg Frame.right q

theorem pairedClient (here : Bool) (h : Cover p n) :
    (run p here n).client = model p (2*n) ∧ (mid p here n).client = model p (2*n+1) := by
  have e : (run p here n).client = model p (2*n) := by
    induction n with
    | zero => rw [run,beginAt,reached]; rfl
    | succ i ih =>
      have prev : Cover p i := fun j l => h _ (by omega)
      have earlier : (mid p here i).client = model p (2*i+1) := by
        rw [idleClient,← ih prev]
        rfl
      change serve (mid p here i).client ((mid p here i).field 10) _ = _
      rw [earlier,(offered (place here prev)).both.2,feedClient]
  exact ⟨e,by rw [idleClient,← e]; rfl⟩

def Supplied (p : Input) (z : Nat → Bool × Device) :=
  (∀ i, viable (view (z i).2)) ∧
  (Lasting p.clientWidth → Succeeds (fun i => view (z i).2)) ∧
  ∀ i, RenewalLedger.Trace (fun _ => True) (Book.level 2 2)
      (Book.history remember false p.third (clock false) p.clientWidth i)
      (Book.book (view (z i).2)) ∧ (view (z i).2).active + (z i).2.worn.length = 4

theorem supplied (p : Input) : Supplied p (model p) :=
  ⟨safe _ _ _,enough p.third (pulses false) _,fun i =>
    ⟨Book.executed _ _ _ _ _ i,(Book.balance remember false p.third (clock false) p.clientWidth i).1⟩⟩

theorem third (here : Bool) (short : ∀ i, p.widths (2*i+3) = false) :
    Supplied p (client p here) := by
  have e : client p here = model p := by
    funext t
    have c := pairedClient here ((recordIff p (t/2)).mp ((allRounds p).mpr short _))
    rw [client]
    split
    · rw [c.1,show 2*(t/2) = t by omega]
    · rw [c.2,show 2*(t/2)+1 = t by omega]
  rw [e]
  exact supplied _

#print axioms rightLanding
#print axioms pairedClient
#print axioms supplied
#print axioms third

end ReturnFuel.Rebuild.Fault.Front.Touch.Crew
