import TwoReports
import AfterDeparture

/-! Compare reasons at the actual authorized slots. The operator
is allowed to demand the same name on both signatures. A single
available name gives ordinary two-person unanimity. -/
set_option autoImplicit false
namespace JointDecision.Reports
open OneWindow JointPoll RosterRevoke Actuation Concern.Reaction

variable {V M K T : Type} {w : T → List Notice} {f : Maps V M}

structure Ballots (M K : Type) where
  first : Prop → M → K → Prop
  last : M → K → Prop

open Classical in
noncomputable def submitted (f : Maps V M) (vote : Ballots M K)
    (v : V) (r : Profile) (k : K) (i : Nat) :=
  if i = 1 then vote.first (r 0) (f false v (if r 1 then 1 else 0)) k else
    i = 3 ∧ vote.last (f true v (if r 1 then 1 else 0)) k

def call (w : T → List Notice) (f : Maps V M) (vote : Ballots M K) (v : V) :
    Signal (Fin 2) T := fun r t j =>
  ∃ k, poll late 2 (w t) j (submitted f vote v r k)

open Classical in
theorem atSlot (vote : Ballots M K) (v : V) (r : Profile) (t : T) (j : Nat) :
    call w f vote v r t j ↔ poll late 2 (w t) j all ∧
    ∃ k, vote.first (r 0) (f false v (if r 1 then 1 else 0)) k ∧
      vote.last (f true v (if r 1 then 1 else 0)) k := by
  constructor
  · rintro ⟨k,hit⟩
    obtain ⟨time,l,r'⟩ := (both ..).mp hit
    exact ⟨time,k,by simpa [submitted] using l,by simpa [submitted] using r'⟩
  · rintro ⟨time,k,l,r'⟩
    exact ⟨k,(both ..).mpr ⟨time,by simpa [submitted] using l,by simpa [submitted] using r'⟩⟩

def lift (support : Bool → M → K → Prop) : Ballots M K :=
  ⟨fun r m k => r ∧ support false m k,support true⟩

def restrict (vote : Ballots M K) (i : Bool) :=
  if i then vote.last else vote.first True

theorem ballot (support : Bool → M → K → Prop)
    (ok : ∀ h, (∃ k, ∀ i, support i (read f i h) k) ↔ yes h)
    (v : V) (r : Profile) (t : T) (j : Nat) :
    call w f (lift support) v r t j ↔ poll late 2 (w t) j all ∧ full r := by
  classical
  rw [atSlot]
  have pair : full r ↔ r 0 ∧ r 1 := by
    refine ⟨fun h => ⟨h _,h _⟩,fun h i => ?_⟩
    have eq : i = 0 ∨ i = 1 := by omega
    exact eq.elim (fun e => e.symm ▸ h.1) (fun e => e.symm ▸ h.2)
  have rule := ok (v,decide (r 1))
  simp only [read,yes,decide_eq_true_eq,Bool.forall_bool] at rule
  rw [pair]
  exact and_congr_right fun _ =>
    ⟨fun ⟨k,⟨h,a⟩,b⟩ => ⟨h,rule.mp ⟨k,a,b⟩⟩,fun ⟨h,u⟩ =>
      (rule.mpr u).elim fun k votes => ⟨k,⟨h,votes.1⟩,votes.2⟩⟩

open Classical in
theorem access [Nonempty V] [Nonempty T] (f : Maps V M) (w : T → List Notice)
    (cost due : Nat) :
    (∃ vote : Ballots M K, ∀ v, prompt cost due (call w f vote v)) ↔
      enoughTime w cost due ∧ coordinated (read f) yes K := by
  constructor
  · rintro ⟨vote,ok⟩
    have pos (v : V) (t : T) := (ok v).2 _ (fun _ => trivial) t
    have time : enoughTime w cost due := by
      obtain ⟨v⟩ := ‹Nonempty V›
      intro t
      obtain ⟨j,le,hit⟩ := pos v t
      exact ⟨j,le,((atSlot ..).mp hit).1⟩
    refine ⟨time,restrict vote,?_⟩
    obtain ⟨t⟩ := ‹Nonempty T›
    rintro ⟨v,b⟩
    cases b
    · refine ⟨fun ⟨k,h⟩ => ?_,fun h => (Bool.false_ne_true h).elim⟩
      obtain ⟨j,le,hit⟩ := time t
      have on : call w f vote v (fun i => i = 0) t j := by
        apply (atSlot ..).mpr
        exact ⟨hit,k,by simpa [restrict,read] using h false,by simpa [restrict,read] using h true⟩
      exact False.elim ((by decide : (1 : Fin 2) ≠ 0) ((ok v).1 _ _ _ (by omega) on 1))
    · refine ⟨fun _ => rfl,fun _ => ?_⟩
      obtain ⟨j,_,hit⟩ := pos v t
      obtain ⟨_,k,l,r⟩ := (atSlot ..).mp hit
      exact ⟨k,fun | false => by simpa [read,restrict] using l | true => by simpa [read,restrict] using r⟩
  · rintro ⟨time,support,ok⟩
    refine ⟨lift support,fun v => ⟨fun r t j _ hit => ((ballot support ok ..).mp hit).2,?_⟩⟩
    intro r full' t
    obtain ⟨j,le,hit⟩ := time t
    exact ⟨j,le,(ballot support ok ..).mpr ⟨hit,full'⟩⟩

end JointDecision.Reports
