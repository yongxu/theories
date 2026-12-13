import SeedLearner
import SeedOpportunity

/-!
Discover an opportunity from inherited data. The processor receives no
hidden states, route certificates, generator, or list of successful plans.
-/
namespace Seed

variable {A O : Type} {s : List A} {f : List A → O} {k : Nat}
    {abc : Alphabet A} {b : Book A O}

/-- Public plan. Which preparation has actually taken place is not public. -/
structure Offer (A : Type) where
  left : List A
  right : List A
  button : A
deriving Repr

def Offer.begin (o : Offer A) (side : Bool) := if side then o.right else o.left
def Offer.finish (o : Offer A) (side : Bool) := o.begin side ++ [o.button]

def candidates (abc : Alphabet A) (k : Nat) : List (Offer A) :=
  (words abc k).flatMap fun x => (words abc k).flatMap fun y =>
    abc.letters.map fun a => ⟨x,y,a⟩

theorem candidate (abc : Alphabet A) {x y : List A} (a : A)
    (hx : x.length ≤ k) (hy : y.length ≤ k) :
    Offer.mk x y a ∈ candidates abc k :=
  memFlat.mpr ⟨x, (listed abc k x).mpr hx, memFlat.mpr ⟨y,
    (listed abc k y).mpr hy, memMap.mpr ⟨a,abc.covers a,rfl⟩⟩⟩

variable [DecidableEq A] [DecidableEq O]

def Book.path (b : Book A O) (abc : Alphabet A) (k : Nat) (p q : List A) :=
  search (fun w => b.name abc k (p ++ w) = b.name abc k q) (words abc k)

def Book.check (b : Book A O) (abc : Alphabet A) (k : Nat) (o : Offer A) : Bool :=
  decide (b.predict abc k o.left = b.predict abc k o.right) &&
  decide (b.predict abc k (o.finish false) ≠ b.predict abc k (o.finish true)) &&
  (b.path abc k (o.finish false) o.right).isSome &&
  (b.path abc k (o.finish true) o.left).isSome

def Book.propose (b : Book A O) (abc : Alphabet A) (k : Nat) : Option (Offer A) :=
  search (fun o => b.check abc k o = true) (candidates abc k)

theorem relativeNames (abc : Alphabet A) (cap : Cap f (k+1)) (fit : Fits k (fromWord f s) b)
    {p q : List A} : b.name abc k p = b.name abc k q ↔ Same f (s ++ p) (s ++ q) :=
  (names abc (cap.after s) fit).trans (fromSame f s p q)

theorem pathExact (abc : Alphabet A) (cap : Cap f (k+1)) (fit : Fits k (fromWord f s) b)
    (p q : List A) :
    (b.path abc k p q).isSome = true ↔ Reach f (s ++ p) (s ++ q) := by
  cases e : b.path abc k p q with
  | some w =>
    refine ⟨fun _ => ⟨w,?_⟩,fun _ => rfl⟩
    rw [assoc]
    exact (relativeNames abc cap fit).mp (found e).2
  | none =>
    refine ⟨fun h => (by cases h), ?_⟩
    intro h
    obtain ⟨w,bound,r⟩ := h.short abc cap
    rw [assoc] at r
    exact False.elim (missed e w ((listed abc k _).mpr bound)
      ((relativeNames abc cap fit).mpr r))

theorem startRead (abc : Alphabet A) (cap : Cap f (k+1))
    (fit : Fits k (fromWord f s) b) (p : List A) : b.predict abc k p = f (s ++ p) :=
  predict abc (cap.after s) fit p

theorem finishRead (abc : Alphabet A) (cap : Cap f (k+1))
    (fit : Fits k (fromWord f s) b) (o : Offer A) (i : Bool) :
    b.predict abc k (o.finish i) = f (s ++ o.begin i ++ [o.button]) := by
  rw [assoc]
  exact startRead abc cap fit _

private theorem bothTrue {x y : Bool} : (x && y) = true ↔ x = true ∧ y = true := by
  cases x <;> cases y <;> decide

theorem checkExact (abc : Alphabet A) (cap : Cap f (k+1)) (fit : Fits k (fromWord f s) b)
    (o : Offer A) :
    b.check abc k o = true ↔ Returns f s (s ++ o.left) (s ++ o.right) o.button := by
  have l := pathExact abc cap fit (o.finish false) o.right
  have r := pathExact abc cap fit (o.finish true) o.left
  unfold Offer.finish at l r
  rw [← assoc] at l r
  unfold Book.check
  rw [startRead abc cap fit o.left, startRead abc cap fit o.right,
    finishRead abc cap fit o false, finishRead abc cap fit o true]
  constructor
  · intro h
    obtain ⟨p,back⟩ := bothTrue.mp h
    obtain ⟨q,cross⟩ := bothTrue.mp p
    obtain ⟨eq,ne⟩ := bothTrue.mp q
    exact ⟨⟨Reach.via _ _ _, Reach.via _ _ _, of_decide_eq_true eq, of_decide_eq_true ne⟩,
      l.mp cross,r.mp back⟩
  · intro h
    exact bothTrue.mpr ⟨bothTrue.mpr ⟨bothTrue.mpr ⟨decide_eq_true h.hidden,
      decide_eq_true h.apart⟩, l.mpr h.across⟩,r.mpr h.back⟩

omit [DecidableEq A] [DecidableEq O] in
theorem Returns.replace {x y p q : List A} {a : A} (h : Returns f s x y a)
    (l : Same f (s ++ p) x) (r : Same f (s ++ q) y) :
    Returns f s (s ++ p) (s ++ q) a :=
  ⟨⟨Reach.via _ _ _, Reach.via _ _ _, l.now.trans (h.hidden.trans r.now.symm),
      fun e => h.apart ((l [a]).symm.trans (e.trans (r [a])))⟩,
    (l.after [a]).reach.trans (h.across.trans r.symm.reach),
    (r.after [a]).reach.trans (h.back.trans l.symm.reach)⟩

theorem proposed (cap : Cap f (k+1)) (fit : Fits k (fromWord f s) b) {o : Offer A}
    (e : b.propose abc k = some o) :
    Returns f s (s ++ o.left) (s ++ o.right) o.button :=
  (checkExact abc cap fit o).mp (found e).2

/-- The decision is made from data alone, for a process at its *current*
start. Either all horizons are possible, or there is a finite obstruction. -/
theorem proposalExact (abc : Alphabet A) (cap : Cap f (k+1)) (fit : Fits k (fromWord f s) b) :
    (b.propose abc k).isSome = true ↔ Opportunity f s := by
  cases e : b.propose abc k with
  | some o => exact ⟨fun _ => ⟨_,_,_,proposed cap fit e⟩,fun _ => rfl⟩
  | none =>
    refine ⟨fun h => (by cases h), ?_⟩
    rintro ⟨x,y,a,h⟩
    obtain ⟨p,bp,l⟩ := h.left.short abc cap
    obtain ⟨q,bq,r⟩ := h.right.short abc cap
    exact False.elim (missed e _ (candidate abc a bp bq)
      ((checkExact abc cap fit _).mpr (h.replace l r)))

end Seed
