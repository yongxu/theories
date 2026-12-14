import Dao.Core.CommonReading

/-!
# What did an actual return reveal?

Two operations are applied in turn. Keep exactly those triples for
which the intermediate result passes a test and the last reading
matches the initial one. Neither side retains the input. Ambiguity
steps compare possible histories, not successive physical moves.
-/

namespace ReturnReading

open Dao.Core.CommonReading Dao.Core.Unfolding

universe u
variable {X T Y Z : Type u}

/-- No selection on pairs yet. -/
theorem before (q : X × X × T → Z)
    (both : Independent Prod.fst (fun z => z.2.1) q) (s t : X × X × T) :
    q s = q t :=
  forced _ _ both (freePairing _ _ (fun a b => ⟨(a.1,b.2),rfl,rfl⟩) s t)

structure Test (X T Y : Type u) where
  act : X → T → T
  back : X → T → T
  read : T → Y
  accepts : T → Y → Prop

variable (E : Test X T Y)

def atInput (x : X) (t : T) := E.read (E.act x t)

/-- Only reversal on readings and preservation and reflection of
reading equality by the second operation are needed. -/
structure Faithful : Prop where
  self : ∀ x t, E.read (E.back x (E.act x t)) = E.read t
  reflect : ∀ x t u, E.read (E.back x t) = E.read (E.back x u) ↔ E.read t = E.read u

structure Returned where
  first : X
  second : X
  input : T
  seen : E.accepts input (atInput E first input)
  done : E.read (E.back second (E.act first input)) = E.read input

def overlap : Process X Unit :=
  ⟨fun x _ y => ∃ t, E.accepts t (atInput E x t) ∧ atInput E x t = atInput E y t⟩

variable {E}

theorem returnIff (h : Faithful E) (x y : X) (t : T) :
    E.read (E.back y (E.act x t)) = E.read t ↔ atInput E x t = atInput E y t :=
  (h.self y t) ▸ h.reflect y (E.act x t) (E.act y t)

theorem same (h : Faithful E) (s : Returned E) :
    atInput E s.first s.input = atInput E s.second s.input :=
  (returnIff h _ _ _).mp s.done

/-- Two returned histories have exactly the same independently
readable facts iff the first operations are connected by overlaps.
No enumeration, prior choice of a question or decidable equality. -/
theorem linkedIff (h : Faithful E) (s t : Returned E) :
    Linked (Returned.first (E := E)) (Returned.second (E := E)) s t ↔
      Reach (overlap E) s.first t.first := by
  constructor
  · have inv : Invariant (ambiguity (Returned.first (E := E)) (Returned.second (E := E)))
        (fun v => Reach (overlap E) s.first v.first) := by
      intro a _ b step reached
      rcases step with eq | eq
      · exact eq ▸ reached
      · have ab : Reach (overlap E) a.first a.second :=
          Reach.ofStep (a := ()) ⟨a.input,a.seen,same h a⟩
        have ba : Reach (overlap E) b.second b.first :=
          Reach.ofStep (a := ()) ⟨b.input,same h b ▸ b.seen,(same h b).symm⟩
        rw [eq] at ab
        exact reached.trans (ab.trans ba)
    exact fun path => inv.reach path (Reach.refl _ _)
  · have inv : Invariant (overlap E) (fun x => ∀ v : Returned E, v.first = x →
        Linked (Returned.first (E := E)) (Returned.second (E := E)) s v) := by
      intro x _ y step prev v eq
      obtain ⟨i,seen,coincide⟩ := step
      let a : Returned E := ⟨x,y,i,seen,(returnIff h x y i).mpr coincide⟩
      let b : Returned E := ⟨y,y,i,coincide ▸ seen,h.self y i⟩
      have along : Linked (Returned.first (E := E)) (Returned.second (E := E)) a b :=
        Reach.ofStep (a := ()) (.inr rfl)
      have last : Linked (Returned.first (E := E)) (Returned.second (E := E)) b v :=
        Reach.ofStep (a := ()) (.inl eq.symm)
      exact Reach.trans (prev a rfl) (Reach.trans along last)
    exact fun path => inv.reach path (fun _ e => Reach.ofStep (a := ()) (.inl e.symm)) t rfl

theorem independentIff (h : Faithful E) (q : X → Z) :
    Independent (Returned.first (E := E)) (Returned.second (E := E)) (fun s => q s.first) ↔
      ∀ x y, (overlap E).step x () y → q x = q y := by
  constructor
  · intro shared x y step
    obtain ⟨t,seen,eq⟩ := step
    let a : Returned E := ⟨x,y,t,seen,(returnIff h x y t).mpr eq⟩
    let b : Returned E := ⟨y,y,t,eq ▸ seen,h.self y t⟩
    exact forced _ _ shared (s := a) (t := b) (Reach.ofStep (a := ()) (.inr rfl))
  · intro agree
    exact ⟨⟨q,fun _ => rfl⟩,q,fun s => (agree _ _ ⟨s.input,s.seen,same h s⟩).symm⟩

/-- One successful return suffices to share every later response
precisely when agreement on any admitted input extends to all inputs. -/
theorem replayIff (h : Faithful E) :
    (∀ u, Independent (Returned.first (E := E)) (Returned.second (E := E)) (fun s => atInput E s.first u)) ↔
      ∀ x y, (overlap E).step x () y → ∀ u, atInput E x u = atInput E y u := by
  constructor
  · exact fun all x y step u => (independentIff h (fun x => atInput E x u)).mp (all u) x y step
  · exact fun extend u => (independentIff h (fun x => atInput E x u)).mpr fun x y step => extend x y step u

/-- A way to derive that extension from a common change of coordinates
between inputs. The decoder does not receive the original input. -/
theorem transferable (h : Faithful E)
    (move : ∀ t u, ∃ f : Y → Y, ∀ x, atInput E x u = f (atInput E x t)) :
    ∀ u, Independent (Returned.first (E := E)) Returned.second (fun s => atInput E s.first u) := by
  apply (replayIff h).mpr
  intro x y step u
  obtain ⟨t,_,eq⟩ := step
  obtain ⟨f,both⟩ := move t u
  exact (both x).trans ((congrArg f eq).trans (both y).symm)

theorem replay (h : Faithful E)
    (move : ∀ t u, ∃ f : Y → Y, ∀ x, atInput E x u = f (atInput E x t))
    (s : Returned E) (u : T) : atInput E s.first u = atInput E s.second u :=
  (replayIff h).mp (transferable h move) _ _ ⟨s.input,s.seen,same h s⟩ u

#print axioms before
#print axioms returnIff
#print axioms same
#print axioms linkedIff
#print axioms independentIff
#print axioms replayIff
#print axioms transferable
#print axioms replay

end ReturnReading
