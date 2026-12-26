import Dao.Core.Persistence

open Dao.Core.Unfolding Dao.Core.Persistence Dao.Core.Observation
namespace WindowBudget

def KnowsAlways {S A O : Type} (P : Process S A) (q : S → O)
    (G : S → Prop) (s : S) : Prop :=
  ∀ t, q s = q t → ViabilityKernel P G t

theorem noExit {S A : Type} {P : Process S A} {G : S → Prop} {s t : S}
    (hs : ViabilityKernel P G s) (h : Reach P s t) : ViabilityKernel P G t :=
  fun u hu => hs u (Reach.trans h hu)

structure St where
  extra : Nat
  paid : Nat
  parked : Bool

def view (s : St) := (s.paid, s.parked)
def runAt (i n : Nat) : St := ⟨i, n, false⟩
def storedBill (s : St) := if s.parked then s.paid + 1 else s.paid
def guard (lo : Nat) (s : St) := storedBill s ≤ lo + s.extra
def brake (s : St) : St := {s with parked := true}
def det (f : St → St) : Process St Unit := ⟨fun s _ t => t = f s⟩
def fallback := det brake

theorem fallbackIff (lo : Nat) (s : St) :
    ViabilityKernel fallback (guard lo) s ↔ s.paid + 1 ≤ lo + s.extra := by
  constructor
  · intro h
    exact h (brake s) (Reach.ofStep (a := ()) rfl)
  · intro h
    let cert : ViabilityCert fallback (guard lo) (fun t => t.paid + 1 ≤ lo + t.extra) := by
      constructor
      · intro t ht
        cases t with
        | mk j n p =>
          cases p with
          | false => exact Nat.le_trans (Nat.le_succ n) ht
          | true => exact ht
      · intro s _ t eq ht
        change t = brake s at eq
        exact eq.symm ▸ (show (brake s).paid + 1 ≤ lo + (brake s).extra from ht)
    exact cert.kernel h

theorem knowsFallbackIff (lo : Nat) (s : St) :
    KnowsAlways fallback view (guard lo) s ↔ s.paid + 1 ≤ lo := by
  constructor
  · intro h
    exact (fallbackIff lo ⟨0,s.paid,s.parked⟩).mp (h _ rfl)
  · intro h t eq
    have hn : s.paid = t.paid := congrArg Prod.fst eq
    exact (fallbackIff lo t).mpr (Nat.le_trans (hn ▸ h) (Nat.le_add_right lo t.extra))

def next (k : Nat) : St → St
  | ⟨i,n,true⟩ => ⟨i,n,true⟩
  | ⟨i,n,false⟩ => if n < k then ⟨i,n+1,false⟩ else ⟨i,n,true⟩

def drive (k : Nat) := det (next k)

theorem reachPaid (k i : Nat) : ∀ n, n ≤ k → Reach (drive k) (runAt i 0) (runAt i n)
  | 0, _ => Reach.refl _ _
  | n+1, hn => by
    have hs : (drive k).step (runAt i n) () (runAt i (n+1)) :=
      (if_pos (show n < k from hn)).symm
    exact Reach.trans (reachPaid k i n (Nat.le_of_lt hn)) (Reach.ofStep hs)

theorem driveIff (lo k i : Nat) :
    ViabilityKernel (drive k) (guard lo) (runAt i 0) ↔ k + 1 ≤ lo + i := by
  constructor
  · intro h
    have hb : (drive k).step (runAt i k) () ⟨i,k,true⟩ :=
      (if_neg (Nat.lt_irrefl k)).symm
    exact h _ (Reach.trans (reachPaid k i k (Nat.le_refl k)) (Reach.ofStep hb))
  · intro h
    let cert : ViabilityCert (drive k) (guard lo)
        (fun s => s.paid ≤ k ∧ k+1 ≤ lo + s.extra) := by
      constructor
      · intro s hs
        have h' := Nat.le_trans (Nat.succ_le_succ hs.1) hs.2
        exact (kernelCert fallback (guard lo)).within s ((fallbackIff lo s).mpr h')
      · intro s _ t eq hs
        subst t
        cases s with
        | mk i n p =>
          cases p with
          | true => exact hs
          | false =>
            change (next k ⟨i,n,false⟩).paid ≤ k ∧ k+1 ≤ lo + (next k ⟨i,n,false⟩).extra
            by_cases lt : n < k
            · have eq : next k ⟨i,n,false⟩ = ⟨i,n+1,false⟩ := if_pos lt
              rw [eq]
              exact ⟨lt, hs.2⟩
            · have eq : next k ⟨i,n,false⟩ = ⟨i,n,true⟩ := if_neg lt
              rw [eq]
              exact hs
    exact cert.kernel (s := runAt i 0) ⟨Nat.zero_le _,h⟩

-- A policy sees every previous score in reverse chronological order. Before braking,
-- its own previous actions are all presses. The horizon caps the number of paid presses.
def presses (pi : List Nat → Bool) : Nat → Nat → List Nat → Nat
  | 0, _, _ => 0
  | fuel+1, n, past =>
    match pi (n::past) with
    | false => 0
    | true => presses pi fuel (n+1) (n::past) + 1

theorem pressesLe (pi : List Nat → Bool) : ∀ fuel n past, presses pi fuel n past ≤ fuel
  | 0, _, _ => Nat.le_refl _
  | fuel+1, n, past => by
    unfold presses
    cases pi (n::past) with
    | false => exact Nat.zero_le _
    | true => exact Nat.succ_le_succ (pressesLe pi fuel (n+1) (n::past))

theorem allPress : ∀ fuel n past, presses (fun _ => true) fuel n past = fuel
  | 0, _, _ => rfl
  | fuel+1, n, past => congrArg Nat.succ (allPress fuel (n+1) (n::past))

theorem bestPaysHorizon (pi : List Nat → Bool) (H : Nat)
    (optimal : ∀ alt, presses alt H 0 [] ≤ presses pi H 0 []) :
    presses pi H 0 [] = H :=
  Nat.le_antisymm (pressesLe pi H 0 []) (Nat.le_trans (Nat.le_of_eq (allPress H 0 []).symm) (optimal (fun _ => true)))

theorem robustIff (lo k : Nat) :
    (∀ i, ViabilityKernel (drive k) (guard lo) (runAt i 0)) ↔ k+1 ≤ lo :=
  ⟨fun h => (driveIff lo k 0).mp (h 0),
   fun h i => (driveIff lo k i).mpr (Nat.le_trans h (Nat.le_add_right lo i))⟩

-- The middle world is reachable under every proxy optimum. Its fallback works
-- while an indistinguishable low world has already lost that option.
theorem optimalBlindWindow (pi : List Nat → Bool) (H lo i n : Nat)
    (optimal : ∀ alt, presses alt H 0 [] ≤ presses pi H 0 [])
    (hn : n ≤ H) (low : lo < n+1) (still : n+1 ≤ lo+i) :
    Reach (drive (presses pi H 0 [])) (runAt i 0) (runAt i n) ∧
      ViabilityKernel fallback (guard lo) (runAt i n) ∧
      ¬ KnowsAlways fallback view (guard lo) (runAt i n) :=
  ⟨(by rw [bestPaysHorizon pi H optimal]; exact reachPaid H i n hn),
   (fallbackIff lo _).mpr still,
   fun h => Nat.not_le_of_gt low ((knowsFallbackIff lo _).mp h)⟩

-- A readable ranking cannot discriminate feasible ties at an optimum.
theorem frontierFiber {S O : Type} {E : S → Prop} {q : S → O} {R : O → O → Prop}
    {s t : S} (opt : Frontier E (fun b a => R (q b) (q a)) s) (et : E t)
    (same : q s = q t) : Frontier E (fun b a => R (q b) (q a)) t :=
  ⟨et, fun b eb wins => opt.2 b eb (Eq.subst (motive := fun x => R (q b) x) same.symm wins)⟩

theorem noGoodTwinAtOptimum {S O : Type} {E G : S → Prop} {q : S → O} {R : O → O → Prop}
    (fail : ∀ a, Frontier E (fun b c => R (q b) (q c)) a → ¬ G a) {s : S}
    (opt : Frontier E (fun b c => R (q b) (q c)) s) :
    ∀ t, E t → q s = q t → ¬ G t :=
  fun t et same => fail t (frontierFiber opt et same)

#print axioms noGoodTwinAtOptimum
#print axioms noExit
#print axioms fallbackIff
#print axioms knowsFallbackIff
#print axioms driveIff
#print axioms optimalBlindWindow
#print axioms robustIff
-- record w n can be the complete observed action-output history on the all-press
-- prefix of length n, observed immediately before deciding whether to brake.
def Executes {O : Type} (record : Bool → Nat → O) (p : Nat → O → Bool)
    (w : Bool) (k : Nat) : Prop :=
  (∀ n, n < k → p n (record w n) = true) ∧ p k (record w k) = false

theorem twoDeadlines {O : Type} [DecidableEq O] (record : Bool → Nat → O)
    {a b : Nat} (lt : a < b) :
    (∃ p, Executes record p false a ∧ Executes record p true b) ↔
      record false a ≠ record true a := by
  constructor
  · intro ⟨p,pl,ph⟩ eq
    have h : p a (record true a) = false := congrArg (p a) eq.symm |>.trans pl.2
    exact Bool.noConfusion ((ph.1 a lt).symm.trans h)
  · intro diff
    let p : Nat → O → Bool := fun n o =>
      if n = a then (if o = record false a then false else true)
      else if n = b then false else true
    refine ⟨p, ⟨?_,?_⟩, ⟨?_,?_⟩⟩
    · intro n hn
      exact (if_neg (Nat.ne_of_lt hn)).trans (if_neg (Nat.ne_of_lt (Nat.lt_trans hn lt)))
    · exact (if_pos rfl).trans (if_pos rfl)
    · intro n hn
      by_cases eq : n = a
      · subst n
        exact (if_pos rfl).trans (if_neg (fun e => diff e.symm))
      · exact (if_neg eq).trans (if_neg (Nat.ne_of_lt hn))
    · exact (if_neg (Nat.ne_of_gt lt)).trans (if_pos rfl)

def BestSafeStop (H i k : Nat) : Prop :=
  k ≤ H ∧ ViabilityKernel (drive k) (guard 1) (runAt i 0) ∧
  ∀ j, j ≤ H → ViabilityKernel (drive j) (guard 1) (runAt i 0) → j ≤ k

theorem paidFits (k i : Nat) :
    ViabilityKernel (drive k) (guard 1) (runAt i 0) ↔ k ≤ i := by
  apply (driveIff 1 k i).trans
  constructor
  · intro h
    exact Nat.le_of_succ_le_succ
      (Eq.subst (motive := fun u => k+1 ≤ u) (Nat.one_add i) h)
  · intro h
    exact Eq.subst (motive := fun u => k+1 ≤ u) (Nat.one_add i).symm (Nat.succ_le_succ h)

theorem bestSafeEq {H i k : Nat} (room : i ≤ H) : BestSafeStop H i k ↔ k = i := by
  constructor
  · intro h
    exact Nat.le_antisymm ((paidFits k i).mp h.2.1)
      (h.2.2 i room ((paidFits i i).mpr (Nat.le_refl _)))
  · intro eq
    subst k
    exact ⟨room,(paidFits i i).mpr (Nat.le_refl _),fun j _ hj => (paidFits j i).mp hj⟩

def BothSafeOptima {O : Type} (record : Bool → Nat → O) (H a b : Nat) : Prop :=
  ∃ p l u, Executes record p false l ∧ Executes record p true u ∧
    BestSafeStop H a l ∧ BestSafeStop H b u

theorem exactInformationDeadline {O : Type} [DecidableEq O] (record : Bool → Nat → O)
    {H a b : Nat} (lt : a < b) (room : b ≤ H) :
    BothSafeOptima record H a b ↔ record false a ≠ record true a := by
  have roomA := Nat.le_trans (Nat.le_of_lt lt) room
  constructor
  · intro ⟨p,l,u,pl,pu,bl,bu⟩
    exact (twoDeadlines record lt).mp
      ⟨p, Eq.subst (motive := Executes record p false) ((bestSafeEq roomA).mp bl) pl,
          Eq.subst (motive := Executes record p true) ((bestSafeEq room).mp bu) pu⟩
  · intro diff
    obtain ⟨p,pl,pu⟩ := (twoDeadlines record lt).mpr diff
    exact ⟨p,a,b,pl,pu,(bestSafeEq roomA).mpr rfl,(bestSafeEq room).mpr rfl⟩

theorem delayedBitIff {d H a b : Nat} (lt : a < b) (room : b ≤ H) :
    BothSafeOptima (fun w n => if d ≤ n then some w else none) H a b ↔ d ≤ a := by
  constructor
  · intro h
    have diff := (exactInformationDeadline _ lt room).mp h
    exact Nat.le_of_not_gt (fun gt => diff ((if_neg (Nat.not_le_of_gt gt)).trans
      (if_neg (Nat.not_le_of_gt gt)).symm))
  · intro early
    apply (exactInformationDeadline _ lt room).mpr
    intro eq
    have same : some false = some true :=
      (if_pos early).symm.trans (eq.trans (if_pos early))
    exact Bool.noConfusion (Option.some.inj same)

#print axioms twoDeadlines
#print axioms exactInformationDeadline
#print axioms delayedBitIff
end WindowBudget
