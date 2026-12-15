import ThreeCommitments

/-! The action actually selected consists of a delivery procedure
and two later procedures. No priority ordering or action labels
are supplied. The time requirement itself is one of the requests. -/
set_option autoImplicit false
namespace InTime.Arrivals.Remainder
open DihedralGroup Composite JointDecision.Attempts JointDecision.Attempts.Futures Missing

structure Decision where
  give : Plan M
  take : Bool → Plan M

def firstStock (p : Decision) := finish (startWith true) 3 p.give
def secondStock (p : Decision) := finish (startWith false) 3 p.give

def action (s t : State M) (take : Bool → Plan M) (n : ℕ) :=
  differentEnds s t (sr 6) (sr 4) (take true) n ∧
  differentEnds s t (sr 4) (sr 6) (take false) n ∧
  sameHits (finish s n (take true)) (finish t n (take false)) ∧
  sameHits (finish t n (take true)) (finish s n (take false))

def meets (v : Requests) (fast : Bool) (p : Decision) :=
  let s := firstStock p
  let t := secondStock p
  retainsUpTo stock s t 1 ∧
  action s t p.take (if fast then 2 else 3) ∧ required v s t

def offer : Term → Decision
  | none => ⟨prepare,select⟩
  | some sign => ⟨send sign,useSign sign⟩

theorem givenSign (sign : Bool) :
    firstStock (offer (some sign)) = larger sign ∧
    secondStock (offer (some sign)) = enlarged :=
  ⟨stageSign sign true,stageSign sign false⟩

theorem outcomes {s t : State M} {take : Bool → Plan M} {n : ℕ}
    {l r : State M} (a : JointDecision.Attempts.Futures.drops (sr 6) (sr 4) l) (b : JointDecision.Attempts.Futures.drops (sr 4) (sr 6) r)
    (x : finish s n (take true) = l) (y : finish t n (take true) = r)
    (u : finish s n (take false) = r) (v : finish t n (take false) = l) :
    action s t take n := by
  rw [action,differentEnds,differentEnds,x,y,u,v]
  exact ⟨⟨a,b⟩,⟨b,a⟩,fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

theorem afterSign (sign fast : Bool) :
    action (larger sign) enlarged (useSign sign) (if fast then 2 else 3) := by
  apply outcomes (l := kept true) (r := kept false)
  · unfold JointDecision.Attempts.Futures.drops;decide
  · unfold JointDecision.Attempts.Futures.drops;decide
  all_goals cases sign <;> cases fast <;> decide

theorem implement {v : Requests} {fast : Bool} {m : Term}
    (missing : ¬asks v fast m) : meets v fast (offer m) := by
  cases m with
  | none =>
    cases fast with
    | true => exact (missing rfl).elim
    | false =>
      have l : firstStock (offer none) = left := stage true
      have r : secondStock (offer none) = right := stage false
      unfold meets;dsimp only
      rw [l,r]
      refine ⟨slow.1.2,?_,slow.2.2 v⟩
      exact outcomes (l := startWith true) (r := startWith false) (by unfold JointDecision.Attempts.Futures.drops;decide)
        (by unfold JointDecision.Attempts.Futures.drops;decide) (later true true) (later true false)
        (later false true) (later false false)
  | some sign =>
    unfold meets;dsimp only
    rw [(givenSign sign).1,(givenSign sign).2]
    exact ⟨oneStepSafe sign,afterSign sign fast,(sideMeaning
      (s := larger sign) (t := enlarged) (sign := sign) (.inr ⟨rfl,rfl⟩) v).mpr missing⟩

/- The decoder sees the proposed procedure alone. It knows
neither the deadline request nor which uses were asked for. -/
open Classical in
noncomputable def reads (p : Decision) : Term :=
  if h : ∃ sign, side (firstStock p) (secondStock p) (direction sign) then some h.choose
  else none

theorem requiredInformation {v : Requests} {fast : Bool} {p : Decision}
    (good : meets v fast p) : ¬asks v fast (reads p) := by
  unfold reads
  split
  · next h => exact (sideMeaning h.choose_spec v).mp good.2.2
  next no =>
    change ¬fast = true
    rintro rfl
    exact no (onlyTwo ⟨⟨p.give,rfl,rfl⟩,good.1⟩ ⟨p.take true,p.take false,good.2.1⟩)

theorem physical {v : Requests} {fast : Bool} :
    (∃ p, meets v fast p) ↔ admits v fast := by
  rw [exactlyWhen]
  exact ⟨fun ⟨p,ok⟩ => ⟨_,requiredInformation ok⟩,fun ⟨m,h⟩ => ⟨offer m,implement h⟩⟩

theorem sameInformation {W I V : Type} (view : W → I → V) (loss : (I → Prop) → Prop)
    (ask : W → Requests) (fast : W → Bool) :
    possible view loss (fun w p => meets (ask w) (fast w) p) ↔
    possible view loss (fun w m => ¬asks (ask w) (fast w) m) := by
  constructor
  · rintro ⟨act,h⟩; exact ⟨fun z => reads (act z),fun w l e => requiredInformation (h w l e)⟩
  rintro ⟨msg,h⟩;exact ⟨fun z => offer (msg z),fun w l e => implement (h w l e)⟩

end InTime.Arrivals.Remainder
