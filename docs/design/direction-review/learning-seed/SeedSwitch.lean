import SeedInterval

/-!
Two local decisions at each observed pair of bits. Each copy may wait or
advance. Generate the tables automatically, without a preferred gate in
the run-time code. A joint flash is the only external reading.
-/
namespace Seed.Interval
open Counter Coupling

abbrev Move := Option Unit × Option Unit
abbrev Switch := (Move × Move) × (Move × Move)

def product {A : Type} (a : Alphabet A) : Alphabet (A × A) :=
  ⟨pairs a.letters a.letters,fun x => memFlat.mpr
    ⟨x.1,a.covers _,memMap.mpr ⟨x.2,a.covers _,rfl⟩⟩⟩

def commands : Alphabet (Option Unit) :=
  ⟨[none,some ()],fun
    | none => .head _
    | some () => .tail _ (.head _)⟩

def switches : Alphabet Switch := product (product (product commands))

theorem switchCount : switches.letters.length = 256 := by
  unfold switches product
  dsimp only
  rw [pairSize,pairSize,pairSize]
  rfl

def wire (t : Switch) : Wiring Unit Bool :=
  ⟨fun l r _ => let row := if l then t.2 else t.1
                if r then row.2 else row.1, fun l r => l && r⟩

/-- Every decision function on the two bits is represented. The output
rule and the absence of extra memory are fixed by the architecture. -/
theorem realizes (send : Bool → Bool → Unit → Move) :
    ∃ t, t ∈ switches.letters ∧ ∀ l r a, (wire t).send l r a = send l r a := by
  let t := ((send false false (),send false true ()),(send true false (),send true true ()))
  refine ⟨t,switches.covers t,?_⟩
  intro l r a
  cases l <;> cases r <;> cases a <;> rfl

variable {f : Signal} {k : Nat}

theorem commonMark (t : Switch) (mark : Marked f) : Marked ((wire t).join f) := by
  have both (x : List Unit) (h : (wire t).join f x = true) :
      f ((wire t).state f x).1 = true ∧ f ((wire t).state f x).2 = true := by
    let p := (wire t).state f x
    change (f p.1 && f p.2) = true at h
    cases l : f p.1 <;> cases r : f p.2 <;> rw [l,r] at h
    · cases h
    · cases h
    · cases h
    · exact ⟨rfl,rfl⟩
  intro x y l r
  exact (wire t).respects _ _ (mark _ _ (both x l).1 (both y r).1)
    (mark _ _ (both x l).2 (both y r).2)

theorem onStart (t : Switch) (on : f [] = true) : (wire t).join f [] = true := by
  change (f [] && f []) = true
  rw [on]; rfl

/-- A candidate is tested on the inherited predictor alone. The bound
is the product of the two inferred state counts. -/
def build (k : Nat) (t : Switch) : Signal := (wire t).join (pulse 0 k)
/-- Evaluate a switch incrementally. Positions are those of the two
*learned predictors*. No internal state of the source is queried. -/
abbrev PairState := Nat × Nat

def act (k x : Nat) : Option Unit → Nat
  | none => x
  | some _ => tick k x

def jump (k : Nat) (t : Switch) (p : PairState) : PairState :=
  let m := (wire t).send (lamp p.1) (lamp p.2) ()
  (act k p.1 m.1,act k p.2 m.2)

def visible (p : PairState) := lamp p.1 && lamp p.2

def predictPair (k : Nat) (t : Switch) (p : PairState) : Signal :=
  fun w => visible (w.foldl (fun z _ => jump k t z) p)

private theorem moves (k : Nat) (x : List Unit) (a : Option Unit) :
    walk k 0 (accept x a).length = act k (walk k 0 x.length) a := by
  cases a with
  | none => rfl
  | some u =>
    change walk k 0 (x ++ [u]).length = _
    rw [len]
    exact stepTime k 0 _

theorem pairExact (k : Nat) (t : Switch) (x : List Unit) :
    predictPair k t (0,0) x = build k t x := by
  let position (w : List Unit) := walk k 0 w.length
  let code (p : Paths Unit) := (position p.1,position p.2)
  have paths : x.foldl (fun z _ => jump k t z) (0,0) =
      code ((wire t).state (pulse 0 k) x) := by
    induction x using snocInduct with
    | start => rfl
    | step s a ih =>
      cases a
      unfold Wiring.state at *
      rw [fold,fold,ih]
      let u := s.foldl ((wire t).step (pulse 0 k)) ([],[])
      change jump k t (code u) = code ((wire t).step (pulse 0 k) u ())
      unfold Wiring.step code position
      dsimp only
      rw [moves,moves]
      rfl
  unfold predictPair
  rw [paths]
  rfl

def scan (k : Nat) (t : Switch) (p : PairState) : Nat → Bool
  | 0 => visible p
  | n+1 => !visible p && scan k t (jump k t p) n

theorem scanExact (k : Nat) (t : Switch) (p : PairState) (n : Nat) :
    scan k t p n = first (predictPair k t p) n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [scan,first,ih]
    rfl

def test (k : Nat) (t : Switch) := scan k t (jump k t (0,0)) (squareBound k)

theorem testExact (k : Nat) (t : Switch) :
    test k t = first (fromWord (build k t) [()]) (squareBound k) := by
  unfold test
  rw [scanExact]
  exact first_eq (fun w => pairExact k t ([()] ++ w)) _

def choose (order : List Switch) (k : Nat) :=
  search (fun t => test k t = true) order

theorem bestIff (t : Switch) (large : 2 ≤ k) :
    test k t = true ↔ ¬ Cap (build k t) (squareBound k) := by
  have q : Pattern (pulse 0 k) k := fun _ => rfl
  have enough : 2 ≤ squareBound k := Nat.le_trans large (Nat.le_add_left _ _)
  rw [testExact]
  exact full (commonMark t q.marked) (onStart t rfl) enough
    ((wire t).bound unary q.cyclic.exact.1)

/-- The trigger is a witness in the existence proof only. The search
inspects the generated tables in the order supplied. -/
theorem attainable (k : Nat) : ∃ t, test k t = true := by
  obtain ⟨t,_,h⟩ := realizes triggered.send
  have paths (w : List Unit) : (wire t).state (pulse 0 k) w =
      triggered.state (pulse 0 k) w := by
    induction w using snocInduct with
    | start => rfl
    | step w a ih =>
      unfold Wiring.state at *
      rw [fold,fold,ih]
      change (wire t).step _ _ _ = triggered.step _ _ _
      unfold Wiring.step
      rw [h]
  let src (i : Nat) := lamp (walk k 0 i)
  have proof : Pattern (build k t) (top k) := by
    intro w
    unfold build Wiring.join
    rw [paths]
    change triggered.join (answers src) w = _
    rw [triggeredLaw]
    exact coupledAt (f := src) (k := k) (d := 0) (fun _ => rfl) _
  exact ⟨t,(testExact k t).trans proof.next.2⟩

/-- This also specifies the refusal on an incomplete command set. -/
theorem optimal (order : List Switch) (large : 2 ≤ k) :
    (choose order k).isSome = true ↔
      ∃ t, t ∈ order ∧ ¬ Cap (build k t) (squareBound k) := by
  cases e : choose order k with
  | some t =>
    obtain ⟨m,q⟩ := found e
    exact ⟨fun _ => ⟨t,m,(bestIff t large).mp q⟩,fun _ => rfl⟩
  | none =>
    refine ⟨fun e => (by cases e),?_⟩
    rintro ⟨t,m,q⟩
    exact False.elim (missed e t m ((bestIff t large).mpr q))

theorem accepted {t : Switch} {order : List Switch} (selected : choose order k = some t) :
    Pattern (build k t) (top k) := by
  have q : Pattern (pulse 0 k) k := fun _ => rfl
  exact identify (commonMark t q.marked) (onStart t q.next.1)
    ((testExact k t).symm.trans (found selected).2)

theorem create (order : Alphabet Switch) (k : Nat) :
    ∃ t, choose order.letters k = some t ∧ Pattern (build k t) (top k) := by
  cases e : choose order.letters k with
  | some t => exact ⟨t,rfl,accepted e⟩
  | none =>
    obtain ⟨t,q⟩ := attainable k
    exact False.elim (missed e t (order.covers t) q)

/-- At the second real flash, this built device agrees with operating two
copies of the reached source. The source itself is not retained. -/
theorem matchesReached (mark : Marked f) (lit : f [] = true)
    (gap : first (fromWord f [()]) k = true) (t : Switch) (w : List Unit) :
    build k t w = (wire t).join (fromWord f (wait (k+1))) w := by
  have second : f (wait (k+1)) = true := atMark (f := fromWord f [()]) (d := k) gap
  have same := mark [] _ lit second
  exact (wire t).sameSource (fun x => (identify mark lit gap x).symm.trans (same x)) w

end Seed.Interval
