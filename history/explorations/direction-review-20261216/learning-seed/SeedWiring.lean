import SeedIndex

/-!
Two copies, each allowed to advance or wait. Their current outputs and the
public action determine the two local inputs. The proposed wiring is given,
not its consequences. Only one public output is observed.
-/
namespace Seed

variable {A O : Type} {f g : List A → O} {k : Nat}

structure Wiring (A O : Type) where
  send : O → O → A → Option A × Option A
  out : O → O → O

def accept (x : List A) : Option A → List A
  | none => x
  | some a => x ++ [a]

abbrev Paths (A : Type) := List A × List A

def Wiring.step (w : Wiring A O) (f : List A → O) (p : Paths A) (a : A) : Paths A :=
  let pair := w.send (f p.1) (f p.2) a
  (accept p.1 pair.1,accept p.2 pair.2)

def Wiring.state (w : Wiring A O) (f : List A → O) (x : List A) : Paths A :=
  x.foldl (w.step f) ([],[])

def Wiring.join (w : Wiring A O) (f : List A → O) (x : List A) : O :=
  w.out (f (w.state f x).1) (f (w.state f x).2)

theorem Wiring.sameSource (w : Wiring A O) (e : ∀ x, f x = g x) (x : List A) :
    w.join f x = w.join g x := by
  have paths (p : Paths A) : x.foldl (w.step f) p = x.foldl (w.step g) p := by
    induction x generalizing p with
    | nil => rfl
    | cons a x ih =>
      have step : w.step f p a = w.step g p a := by unfold Wiring.step; rw [e _,e p.2]
      rw [List.foldl_cons,List.foldl_cons,step]
      exact ih _
  have st : w.state f x = w.state g x := paths _
  unfold Wiring.join
  rw [st,e _,e _]

theorem Same.accepts {x y : List A} (e : Same f x y) (a : Option A) :
    Same f (accept x a) (accept y a) := by
  cases a with
  | none => exact e
  | some a => exact e.after [a]

private theorem synchronous (w : Wiring A O) (p q : Paths A) (u : List A)
    (l : Same f p.1 q.1) (r : Same f p.2 q.2) :
    Same f (u.foldl (w.step f) p).1 (u.foldl (w.step f) q).1 ∧
      Same f (u.foldl (w.step f) p).2 (u.foldl (w.step f) q).2 := by
  induction u generalizing p q with
  | nil => exact ⟨l,r⟩
  | cons a u ih =>
    rw [List.foldl_cons,List.foldl_cons]
    apply ih
    · unfold Wiring.step
      rw [l.now,r.now]
      exact l.accepts _
    · unfold Wiring.step
      rw [l.now,r.now]
      exact r.accepts _

theorem Wiring.respects (w : Wiring A O) (x y : List A)
    (l : Same f (w.state f x).1 (w.state f y).1)
    (r : Same f (w.state f x).2 (w.state f y).2) :
    Same (w.join f) x y := by
  intro u
  have q := synchronous w _ _ u l r
  have step (t : List A) : w.state f (t ++ u) = u.foldl (w.step f) (w.state f t) := fold ..
  unfold Wiring.join
  rw [step x, step y, q.1.now,q.2.now]

def pairs (l r : List A) := l.flatMap fun a => r.map fun b => (a,b)

theorem pairSize (l r : List A) : (pairs l r).length = l.length * r.length := by
  have maps (a : A) : (r.map (fun b => (a,b))).length = r.length := by
    induction r with
    | nil => rfl
    | cons _ _ ih => exact congrArg Nat.succ ih
  induction l with
  | nil => exact (Nat.zero_mul _).symm
  | cons a l ih =>
    change ((r.map (fun b => (a,b))) ++ pairs l r).length = (l.length+1)*r.length
    rw [len,maps,ih,Nat.succ_mul,Nat.add_comm]

def squareBound (k : Nat) := (k+1)*k + k

theorem squareSize (k : Nat) : squareBound k+1 = (k+1)*(k+1) :=
  (Nat.mul_succ (k+1) k).symm

/-- The n² bound follows from the two learned state spaces. Interactions
may make many pairs unreachable or unobservable. -/
theorem Wiring.bound [DecidableEq O] (w : Wiring A O) (abc : Alphabet A)
    (cap : Cap f (k+1)) : Cap (w.join f) (squareBound k+1) := by
  let key := representative abc k f
  let pool := basis abc k f
  let code (x : List A) := (key (w.state f x).1,key (w.state f x).2)
  have present (x : List A) : code x ∈ pairs pool pool :=
    memFlat.mpr ⟨_,(represents abc cap _).1,memMap.mpr ⟨_,(represents abc cap _).1,rfl⟩⟩
  have exactKey {x y : List A} (e : key x = key y) : Same f x y := by
    unfold key at e
    have left := (represents abc cap x).2
    rw [e] at left
    exact left.trans (represents abc cap y).2.symm
  have size := capBy (w.join f) code (pairs pool pool) present
    (fun x y e => w.respects x y (exactKey (congrArg Prod.fst e))
      (exactKey (congrArg Prod.snd e)))
  rw [pairSize] at size
  rw [squareSize]
  exact size.larger (Nat.mul_le_mul (sizeBound abc cap) (sizeBound abc cap))

end Seed
