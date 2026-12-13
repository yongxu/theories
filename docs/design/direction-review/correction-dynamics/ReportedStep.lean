import PaidStep
import Information

/-!
Both sides of a handoff use exactly the same reporting channel. The
operator may only branch on the new public record. A plan here promises
success on every possible outcome, including reliable transmission.
-/
namespace Correction.Paid
open Generative Generative.InquirySufficiency GeneralInquiry Dao.Analysis.Probability
noncomputable section

/-- A living record retains its previous public record. Only the receipt
actually issued can influence the channel at a given history and action. -/
structure Study (I X J O A : Type) (H : ℕ → Type) [∀ n, Fintype (H n)] where
  initial : I → FinDist (Option (H 0))
  start : I → H 0 → State X J
  law : Law X J O A
  act : ∀ n, H n → A
  prev : ∀ n, H (n+1) → H n
  send : ∀ n, H n → A → O → FinDist (Option (H (n+1)))
  extendsHistory : ∀ n z a o y, (send n z a o).w (some y) ≠ 0 → prev n y = z

structure Point (X J : Type) (H : ℕ → Type) where
  time : ℕ
  record : H time
  actual : State X J

abbrev Policy (A R : Type) (H : ℕ → Type) := Plan A R (Sigma H)

namespace Study
variable {I X J O A R : Type} {H : ℕ → Type} [∀ n, Fintype (H n)] [Fintype J]
  (s : Study I X J O A H)

def channel (n : ℕ) (z : H n) (x : State X J) (a : A) :=
  match run s.law x a with
  | none => diracDist none
  | some (o, _) => s.send n z a o

/-- Every actual living successor after overriding the prefix action. -/
def move : Process (Point X J H) A where
  step u a v := ∃ o x, run s.law u.actual a = some (o,x) ∧
    ∃ y, (s.send u.time u.record a o).w (some y) ≠ 0 ∧ v = ⟨u.time+1,y,x⟩

def certain (u : Point X J H) (a : A) (_ : Point X J H) :=
  (s.channel u.time u.record u.actual a).w none = 0

def notice (_ : Point X J H) (_ : A) (v : Point X J H) : Sigma H :=
  ⟨v.time,v.record⟩

theorem successor (u : Point X J H) (a : A) (y : H (u.time+1)) :
    (s.channel u.time u.record u.actual a).w (some y) ≠ 0 ↔
      ∃ x, s.move.step u a ⟨u.time+1,y,x⟩ := by
  constructor
  · intro h
    cases r : run s.law u.actual a with
    | none => simp [channel,r,diracDist] at h
    | some pair =>
      obtain ⟨o,x⟩ := pair
      exact ⟨x,o,x,r,y,by simpa only [channel,r] using h,rfl⟩
  · rintro ⟨x,o,v,r,w,h,eq⟩
    cases eq
    simpa only [channel,r] using h

private theorem lives {B : Type} [Fintype B] (p : FinDist (Option B))
    (h : p.w none = 0) : ∃ b, p.w (some b) ≠ 0 := by
  by_contra! empty
  have z : ∑ b, p.w b = 0 := by
    refine Finset.sum_eq_zero fun b _ => ?_
    cases b with
    | none => exact h
    | some b => exact empty b
  exact zero_ne_one (z.symm.trans p.sumEqOne)

/-- Exact condition on the physical state for an action that is
available and guarantees delivery. -/
theorem admissible (u : Point X J H) (a : A) :
    (Enabled s.move u a ∧ ∀ v, s.move.step u a v → s.certain u a v) ↔
    ∃ c, s.law u.actual a = some c ∧ paidFor u.actual c ∧
      (s.send u.time u.record a c.receipt).w none = 0 := by
  constructor
  · rintro ⟨⟨v,hv⟩,safe⟩
    have h := safe v hv
    obtain ⟨o,x,r,_⟩ := hv
    obtain ⟨c,l,p,e⟩ := (runIff ..).mp r
    cases e
    exact ⟨c,l,p,by simpa only [certain,channel,r] using h⟩
  · rintro ⟨c,l,p,safe⟩
    have r := (runIff ..).mpr ⟨c,l,p,rfl⟩
    obtain ⟨y,hy⟩ := lives _ safe
    exact ⟨⟨_, _, _, r,y,hy,rfl⟩, fun _ _ => by simpa only [certain,channel,r] using safe⟩

variable (word : R → List A) (goal : State X J → Prop)

def complete (u : Point X J H) (r : R) :=
  Completes s.move s.certain (fun v => goal v.actual) u (word r)

def executes {k : ℕ} (u : Point X J H) (p : Policy A R H k) :=
  Works s.move s.certain notice (s.complete word goal) p u

theorem endpoint {u : Point X J H} {r : R} (h : s.complete word goal u r) :
    ∃ v, Trace s.move u (word r) v ∧ goal v.actual :=
  completes_has_actual_endpoint h

def continues (u : Point X J H) (a : A) (f : Point X J H → Prop) :=
  Enabled s.move u a ∧ ∀ v, s.move.step u a v → s.certain u a v ∧ f v

theorem continuesIff (u : Point X J H) (a : A) (f : Point X J H → Prop) :
    s.continues u a f ↔
      ∃ c, s.law u.actual a = some c ∧ paidFor u.actual c ∧
        (s.send u.time u.record a c.receipt).w none = 0 ∧
        ∀ y, (s.send u.time u.record a c.receipt).w (some y) ≠ 0 →
          f ⟨u.time+1,y,post u.actual c⟩ := by
  constructor
  · rintro ⟨⟨v, hv⟩, more⟩
    have safe := (more v hv).1
    obtain ⟨o,x,e,_⟩ := hv
    obtain ⟨c,l,p,eq⟩ := (runIff ..).mp e
    cases eq
    refine ⟨c,l,p,by simpa only [certain,channel,e] using safe,?_⟩
    intro y hy
    exact (more _ ⟨_,_,e,y,hy,rfl⟩).2
  · rintro ⟨c,l,p,safe,more⟩
    have r := (runIff ..).mpr ⟨c,l,p,rfl⟩
    obtain ⟨y,hy⟩ := lives _ safe
    refine ⟨⟨_, _, _, r,y,hy,rfl⟩, ?_⟩
    rintro _ ⟨o,x,h,z,hz,rfl⟩
    cases Option.some.inj (h.symm.trans r)
    exact ⟨by simpa only [certain,channel,r] using safe, more z hz⟩

/-- No access to an unreported receipt, even after buying another
reading. A nonzero chance of losing the handoff fails this contract. -/
theorem ask {k : ℕ} (u : Point X J H) (a : A) (d : Sigma H → Policy A R H k) :
    s.executes word goal u (.probe a d) ↔
      ∃ c, s.law u.actual a = some c ∧ paidFor u.actual c ∧
        (s.send u.time u.record a c.receipt).w none = 0 ∧
        ∀ y, (s.send u.time u.record a c.receipt).w (some y) ≠ 0 →
          s.executes word goal ⟨u.time+1,y,post u.actual c⟩ (d ⟨u.time+1,y⟩) := by
  exact s.continuesIff u a (fun v => s.executes word goal v (d (notice u a v)))

theorem ready (k : ℕ) (b : Point X J H → Prop) :
    Ready s.move s.certain notice (s.complete word goal) k b ↔
    InhabitedBelief b ∧ ∃ p : Policy A R H k, ∀ u, b u → s.executes word goal u p :=
  readyIff ..

/-- All worlds first try the same operation. Only its public outcome
may select a new tree. A conflict group consists of reachable pairs of
world and received message, all with the same message. -/
theorem handoff [Fintype I] (n : ℕ) (z : H n) (x : I → State X J)
    (a : A) (k : ℕ) :
    (∃ d : Sigma H → Policy A R H k, ∀ i,
      s.executes word goal ⟨n,z,x i⟩ (.probe a d)) ↔
    ∃ c : I → Change X J O,
      (∀ i, s.law (x i) a = some (c i) ∧ paidFor (x i) (c i) ∧
        (s.send n z a (c i).receipt).w none = 0) ∧
      ¬ ∃ (m : Sigma H) (u : Finset (I × H (n+1))),
        (∀ e ∈ u, (s.send n z a (c e.1).receipt).w (some e.2) ≠ 0) ∧
        (∀ e ∈ u, (⟨n+1,e.2⟩ : Sigma H) = m) ∧
        Minimal (fun e (p : Policy A R H k) =>
          s.executes word goal ⟨n+1,e.2,post (x e.1) (c e.1)⟩ p) u := by
  classical
  let possible (c : I → Change X J O) (e : I × H (n+1)) :=
    (s.send n z a (c e.1).receipt).w (some e.2) ≠ 0
  let msg (e : I × H (n+1)) : Sigma H := ⟨n+1,e.2⟩
  let works' (c : I → Change X J O) (e : I × H (n+1)) (p : Policy A R H k) :=
    s.executes word goal ⟨n+1,e.2,post (x e.1) (c e.1)⟩ p
  have rule (c : I → Change X J O) :
      (∃ d : Sigma H → Policy A R H k, ∀ e, possible c e → works' c e (d (msg e))) ↔
      ¬ ∃ m u, (∀ e ∈ u, possible c e) ∧ (∀ e ∈ u, msg e = m) ∧ Minimal (works' c) u := by
    simpa only [Dao.Core.Observation.Response.Shared, Finset.subset_iff,
      Finset.mem_filter, Finset.mem_univ, true_and] using
      Correction.sharedIff (Finset.univ.filter (possible c)) msg (works' c)
  constructor
  · rintro ⟨d,h⟩
    choose c issued paid safe more using fun i => (s.ask word goal _ _ _).mp (h i)
    exact ⟨c,fun i => ⟨issued i,paid i,safe i⟩,(rule c).mp ⟨d,fun e => more e.1 e.2⟩⟩
  · rintro ⟨c,h,no⟩
    obtain ⟨d,more⟩ := (rule c).mpr no
    exact ⟨d,fun i => (s.ask word goal _ _ _).mpr
      ⟨c i,(h i).1,(h i).2.1,(h i).2.2,fun y => more (i,y)⟩⟩

end Study
end

#print axioms Study.successor
#print axioms Study.admissible
#print axioms Study.endpoint
#print axioms Study.continuesIff
#print axioms Study.ask
#print axioms Study.ready
#print axioms Study.handoff
end Correction.Paid
