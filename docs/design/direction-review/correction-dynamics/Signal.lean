import Renewal

/-! A readable mark, two accounts and a rewritable rule. Waiting once
erases the mark. A successful use pays for the next cycle, with a changed
requirement. Even the consequences of writing the wrong rule are steps. -/
namespace Correction.Signal
open Correction.Paid Study Dao.Analysis.Probability Dao.Core.Persistence
noncomputable section

inductive Site
  | marked (bit : Bool)
  | faded (bit : Bool)
  | openForWrite (bit : Bool)
  | installed (bit rule : Bool)
  | failed

inductive Act
  | wait
  | inspect
  | write (rule : Bool)
  | use
  deriving DecidableEq, Fintype

structure Setup where
  report : Bool
  permit : Bool
  left : Int
  right : Int

abbrev H (n : ℕ) := Fin n → Bool
abbrev Frame := Point Site Bool H
abbrev Cell := Belief Site Bool H
abbrev Bill := Change Site Bool Bool

def bill (site : Site) (o : Bool) (l r : List Int) : Bill :=
  ⟨site,o,fun _ => 0,fun j => if j then r else l⟩

def offer (g : Setup) : Law Site Bool Bool Act := fun x a =>
  match x.body, a with
  | .marked b, .wait => some (bill (.faded b) false [] [])
  | .marked b, .inspect => some (bill (.openForWrite b) b [-2] [])
  | .faded b, .inspect => some (bill (.openForWrite b) false [-2] [])
  | .openForWrite b, .write r =>
      if g.permit then some (bill (.installed b r) false [] [-1]) else none
  | .installed b r, .use =>
      if b = r then some (bill (.marked (!b)) false [2] [-1,2])
      else some (bill .failed false [] [-1])
  | _, _ => none

variable (g : Setup)

def machine : Study Bool Site Bool Bool Act H where
  initial _ := diracDist (some Fin.elim0)
  start i _ := ⟨.marked i,fun j => if j then g.right else g.left⟩
  law := offer g
  act _ _ := .wait
  prev _ := Fin.tail
  send _ z _ o := diracDist (some (Fin.cons (g.report && o) z))
  extendsHistory := by
    intro n z a o y h
    simp [diracDist] at h
    subst y
    simp

def start (i : Bool) : Frame := ⟨0,Fin.elim0,(machine g).start i Fin.elim0⟩

def arrive (u : Frame) (c : Bill) : Frame :=
  ⟨u.time+1,Fin.cons (g.report && c.receipt) u.record,post u.actual c⟩

def seen (u : Frame) (c : Bill) : Sigma H :=
  ⟨u.time+1,Fin.cons (g.report && c.receipt) u.record⟩

def first : Sigma H → Bool
  | ⟨0,_⟩ => false
  | ⟨_+1,h⟩ => h 0

abbrev ok := (machine g).viable (fun _ => True)

theorem enabled (u : Frame) (a : Act) :
    (machine g).allowed (fun _ => True) u a ↔
      ∃ c, offer g u.actual a = some c ∧ paidFor u.actual c := by
  simp [allowed, machine, diracDist]

/-- Compute exactly the successor cell, including the observed message. -/
theorem updateIff (B : Cell) (a : Act) (m : Sigma H) (v : Frame) :
    (machine g).update B a m v ↔
    ∃ u, B u ∧ ∃ c, offer g u.actual a = some c ∧ paidFor u.actual c ∧
      v = arrive g u c ∧ seen g u c = m := by
  constructor
  · rintro ⟨u,h,⟨o,x,r,y,hy,rfl⟩,eq⟩
    obtain ⟨c,l,p,e⟩ := (runIff ..).mp r
    cases e
    simp [machine,diracDist] at hy
    subst y
    exact ⟨u,h,c,l,p,rfl,eq⟩
  · rintro ⟨u,h,c,l,p,rfl,rfl⟩
    have r := (runIff ..).mpr ⟨c,l,p,rfl⟩
    exact ⟨u,h,⟨_,_,r,_,by simp [machine,diracDist],rfl⟩,rfl⟩

theorem advance {B : Cell} (v : ok g B) :
    ∃ a, (∀ u, B u → ∃ c, offer g u.actual a = some c ∧ paidFor u.actual c) ∧
      ∀ m, ok g ((machine g).update B a m) := by
  obtain ⟨a,h,k⟩ := ((machine g).renewIff _ _).mp v
  exact ⟨a,fun u b => (enabled g u a).mp (h u b), k⟩

def funded (u : Frame) (l r : Int) :=
  l ≤ u.actual.cash false ∧ r ≤ u.actual.cash true

/-- A new mark, a known requirement after reading, or a correct installed rule.
The minimum needed moves between the parties during the cycle. -/
def invariant (B : Cell) :=
  (∀ u, B u → (∃ i, u.actual.body = .marked i) ∧ funded u 2 2) ∨
  (∃ i, ∀ u, B u → u.actual.body = .openForWrite i ∧ funded u 0 2) ∨
  (∀ u, B u → (∃ i, u.actual.body = .installed i i) ∧ funded u 0 1)

theorem activeChoice (showBit : g.report = true) (right : g.permit = true) :
    ∀ B, invariant B → ∃ a, a ≠ .wait ∧ (machine g).one (fun _ => True) invariant B a := by
  rintro B (marked | ⟨i,pending⟩ | installed)
  · refine ⟨.inspect,by decide,?_,?_⟩
    · intro u b
      obtain ⟨⟨i,e⟩,l,r⟩ := marked u b
      rw [enabled]
      refine ⟨bill (.openForWrite i) i [-2] [], by simp [offer,e], ?_⟩
      simp [paidFor,bill,Funded.clears]
      omega
    · intro m
      refine Or.inr (Or.inl ⟨first m,?_⟩)
      intro v hv
      obtain ⟨u,b,c,h,_,rfl,rfl⟩ := (updateIff ..).mp hv
      obtain ⟨⟨i,e⟩,l,r⟩ := marked u b
      simp [offer,e] at h
      subst c
      simp [arrive,post,bill,first,seen,showBit,funded]
      omega
  · refine ⟨.write i,by nofun,?_,?_⟩
    · intro u b
      obtain ⟨e,l,r⟩ := pending u b
      rw [enabled]
      refine ⟨bill (.installed i i) false [] [-1], by simp [offer,e,right], ?_⟩
      simp [paidFor,bill,Funded.clears]
      omega
    · intro m
      refine Or.inr (Or.inr ?_)
      intro v hv
      obtain ⟨u,b,c,h,_,rfl,rfl⟩ := (updateIff ..).mp hv
      obtain ⟨e,l,r⟩ := pending u b
      simp [offer,e,right] at h
      subst c
      refine ⟨⟨i,rfl⟩,?_⟩
      simp [arrive,post,bill,funded]
      omega
  · refine ⟨.use,by decide,?_,?_⟩
    · intro u b
      obtain ⟨⟨i,e⟩,l,r⟩ := installed u b
      rw [enabled]
      refine ⟨bill (.marked (!i)) false [2] [-1,2], by simp [offer,e], ?_⟩
      simp [paidFor,bill,Funded.clears]
      omega
    · intro m
      refine Or.inl ?_
      intro v hv
      obtain ⟨u,b,c,h,_,rfl,rfl⟩ := (updateIff ..).mp hv
      obtain ⟨⟨i,e⟩,l,r⟩ := installed u b
      simp [offer,e] at h
      subst c
      refine ⟨⟨!i,rfl⟩,?_⟩
      simp [arrive,post,bill,funded]
      omega

private theorem noFailure {B : Cell} (v : ok g B) (u : Frame) (h : B u)
    (bad : u.actual.body = .failed) : False := by
  obtain ⟨a,p,_⟩ := advance g v
  obtain ⟨c,l,_⟩ := p u h
  cases a <;> simp [offer,bad] at l

private theorem mustFit {B : Cell} (v : ok g B) (u : Frame) (h : B u) (i r : Bool)
    (e : u.actual.body = .installed i r) :
    i = r ∧ 1 ≤ u.actual.cash true := by
  obtain ⟨a,p,more⟩ := advance g v
  obtain ⟨c,l,paid⟩ := p u h
  cases a <;> try simp [offer,e] at l
  by_cases eq : i = r
  · simp [eq] at l
    subst c
    have h' := paid true
    simp [bill,Funded.clears] at h'
    exact ⟨eq,by omega⟩
  · have m := (updateIff g B .use (seen g u c) _).mpr
      ⟨u,h,c,by simpa only [offer,e] using l,paid,rfl,rfl⟩
    apply (noFailure g (more _) _ m ?_).elim
    simp [eq] at l
    subst c
    rfl

private theorem mustWrite {B : Cell} (v : ok g B) :
    ∃ a, ∀ u, B u → ∀ i, u.actual.body = .openForWrite i →
      g.permit = true ∧ a = Act.write i ∧ 2 ≤ u.actual.cash true := by
  obtain ⟨a,p,more⟩ := advance g v
  refine ⟨a,?_⟩
  intro u h i e
  obtain ⟨c,l,b⟩ := p u h
  have m := (updateIff g B a (seen g u c) _).mpr ⟨u,h,c,l,b,rfl,rfl⟩
  cases a with
  | write r =>
    cases can : g.permit with
    | false => simp [offer,e,can] at l
    | true =>
      simp [offer,e,can] at l
      subst c
      obtain ⟨eq,hr⟩ := mustFit g (more _) _ m i r rfl
      simp [arrive,post,bill] at hr
      exact ⟨rfl,congrArg Act.write eq.symm,by omega⟩
  | _ => simp [offer,e] at l

private theorem distinguish {B : Cell} (u : Bool → Frame) (raw : Bool → Bool)
    (both : ∀ i, B (u i))
    (issue : ∀ i, offer g (u i).actual .inspect =
      some (bill (.openForWrite i) (raw i) [-2] []))
    (enabled' : ∀ x, B x → ∃ c, offer g x.actual .inspect = some c ∧ paidFor x.actual c)
    (more : ∀ m, ok g ((machine g).update B .inspect m)) :
    let c := fun i => bill (.openForWrite i) (raw i) [-2] []
    seen g (u false) (c false) ≠ seen g (u true) (c true) ∧
      g.permit = true ∧ funded (u false) 2 2 := by
  let c := fun i => bill (.openForWrite i) (raw i) [-2] []
  have paid (i) : paidFor (u i).actual (c i) := by
    obtain ⟨d,h,k⟩ := enabled' _ (both i)
    cases Option.some.inj (h.symm.trans (issue i))
    exact k
  have arrive' (i) : (machine g).update B .inspect (seen g (u i) (c i))
      (arrive g (u i) (c i)) :=
    (updateIff ..).mpr ⟨_,both i,_,issue i,paid i,rfl,rfl⟩
  obtain ⟨a,rule⟩ := mustWrite g (more (seen g (u false) (c false)))
  obtain ⟨can,eq,r⟩ := rule _ (arrive' false) false rfl
  have l := paid false false
  simp [c,bill,Funded.clears] at l
  refine ⟨?_,can,by omega,?_⟩
  · intro same
    have other := arrive' true
    rw [← show seen g (u false) (c false) = seen g (u true) (c true) from same] at other
    have wrong := (rule _ other true rfl).2.1
    simp [eq] at wrong
  · simpa [arrive,post,c,bill] using r

def waited (i : Bool) := arrive g (start g i) (bill (.faded i) false [] [])

/-- Waiting is free. It changes only the mark, and no longer admits
a common recovery, regardless of the budgets or the transmit flag. -/
theorem tooLate {B : Cell} (both : ∀ i, B (waited g i)) : ¬ ok g B := by
  intro v
  obtain ⟨a,p,more⟩ := advance g v
  obtain ⟨c,l,_⟩ := p _ (both false)
  cases a with
  | inspect =>
    have must := distinguish g (waited g) (fun _ => false) both (fun _ => rfl) p more
    exact must.1 rfl
  | _ => simp [offer,waited,arrive,post,bill] at l

def initialCell := (machine g).belief 0 Fin.elim0

theorem initial (i : Bool) : initialCell g (start g i) :=
  ⟨i,by simp [Arrived,machine,diracDist],rfl⟩

/-- Exact, even against strategies with unlimited memory and time. -/
theorem boundary : ok g (initialCell g) ↔
    g.report = true ∧ g.permit = true ∧ 2 ≤ g.left ∧ 2 ≤ g.right := by
  constructor
  · intro v
    obtain ⟨a,p,more⟩ := advance g v
    obtain ⟨c,l,_⟩ := p _ (initial g false)
    cases a with
    | wait =>
      have both (i) : (machine g).update (initialCell g) .wait
          (seen g (start g false) (bill (.faded false) false [] [])) (waited g i) := by
        obtain ⟨d,h,b⟩ := p _ (initial g i)
        have eq : bill (.faded i) false [] [] = d := Option.some.inj h
        subst d
        exact (updateIff ..).mpr ⟨_,initial g i,_,rfl,b,rfl,rfl⟩
      exact (tooLate g both (more _)).elim
    | inspect =>
      obtain ⟨sep,can,h⟩ := distinguish g (start g) id (initial g) (fun _ => rfl) p more
      refine ⟨?_,can,h⟩
      cases e : g.report with
      | true => rfl
      | false => exact (sep (by simp [seen,bill,start,e])).elim
    | _ => simp [offer,start,machine] at l
  · rintro ⟨showBit,right,l,r⟩
    apply gfpGreatest (F := (machine g).renew (fun _ => True)) (K := invariant)
      (fun B h => (activeChoice g showBit right B h).imp (fun _ p => p.2))
    refine Or.inl ?_
    rintro _ ⟨i,_,rfl⟩
    exact ⟨⟨i,rfl⟩,l,r⟩

/-- The policy that actually waits hands off exactly these two possibilities.
There is no loss of money and no chance of early termination at this step. -/
theorem actualWait (l : 0 ≤ g.left) (r : 0 ≤ g.right) :
    let z : H 1 := Fin.cons false Fin.elim0
    (∀ i, ((machine g).experiment.records i 1).w (some z) = 1) ∧
    ¬ ok g ((machine g).belief 1 z) := by
  let z : H 1 := Fin.cons false Fin.elim0
  let c (i) := bill (.faded i) false [] []
  have paid (i) : paidFor ((start g i).actual) (c i) := by
    simp [paidFor,c,bill,Funded.clears,start,machine,l,r]
  have step (i) : run (machine g).law ((machine g).start i Fin.elim0) .wait =
      some (false,post ((start g i).actual) (c i)) :=
    (runIff ..).mpr ⟨c i,rfl,paid i,rfl⟩
  have weight (i) : ((machine g).experiment.records i 1).w (some z) = 1 := by
    rw [Experiment.records, Experiment.records]
    have init : (machine g).experiment.initial i = diracDist (some Fin.elim0) := rfl
    rw [init]
    simp only [pushKernel,diracDist,ite_mul,one_mul,zero_mul]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    change ((machine g).channel 0 Fin.elim0 ((machine g).start i Fin.elim0) .wait).w (some z) = 1
    rw [channel,step]
    simp [machine,diracDist,z]
  refine ⟨weight,tooLate g ?_⟩
  intro i
  refine ⟨i,((machine g).arrivedIff ..).mp (by rw [weight]; exact one_ne_zero),?_⟩
  have prev : (machine g).prev 0 z = Fin.elim0 := Subsingleton.elim _ _
  change Point.mk 1 z ((machine g).now i 1 z) = waited g i
  rw [now]
  simp only [prev,now]
  change Point.mk 1 z (((run (machine g).law ((machine g).start i Fin.elim0) .wait).map
    Prod.snd).getD ((machine g).start i Fin.elim0)) = waited g i
  rw [step]
  simp [waited,arrive,z,bill,c,start]

end

#print axioms activeChoice
#print axioms updateIff
#print axioms tooLate
#print axioms boundary
#print axioms actualWait
end Correction.Signal
