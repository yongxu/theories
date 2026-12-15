import LeavingIt

/- A lower and upper charge for each item on each occasion.
   Joint feasibility within a row is rectangular. Costs may vary between
   occasions, even on repeated observations of a state. A fixed schedule
   is the special case where the endpoints agree. -/
set_option autoImplicit false
namespace OrbitAudit.Stock.Inquiry

variable {S X : Type}

structure Band (S X : Type) where
  low : S → X → Nat
  high : S → X → Nat
  ok : ∀ s y, low s y ≤ high s y

def exactCost (f : S → X → Nat) : Band S X := ⟨f, f, fun _ _ => Nat.le_refl _⟩

def within (b : Band S X) (s : S) (c : X → Nat) :=
  ∀ z, b.low s z ≤ c z ∧ c z ≤ b.high s z

def explains (b : Band S X) (u : X → Nat) (r : Log S X) : Prop :=
  ∀ s l a, (s,l,a) ∈ r → ∃ c, within b s c ∧ choose u c l = a

theorem exact_iff (f : S → X → Nat) (u : X → Nat) (r : Log S X) :
    explains (exactCost f) u r ↔ ∀ s l a, (s,l,a) ∈ r → choose u (f s) l = a := by
  constructor
  · intro ok s l a h
    obtain ⟨c,hc,e⟩ := ok s l a h
    have same : c = f s := funext fun z => Nat.le_antisymm (hc z).2 (hc z).1
    rwa [same] at e
  · intro ok s l a h
    exact ⟨f s,fun _ => ⟨Nat.le_refl _,Nat.le_refl _⟩,ok s l a h⟩

variable [DecidableEq X]

/-- The least positive net lead needed against the prices forced by later
    choices. Earlier items must be strictly beaten. -/
def floorNet (b : Band S X) (s : S) (l : List X) (x : X) (v : X → Nat) : Nat :=
  let alt := net v (b.high s)
  max (evalSet alt l) (evalSet alt (earlier x l) + 1)

def raise (b : Band S X) (s : S) (l : List X) (x : X) (v : X → Nat) (y : X) : Nat :=
  if y = x then max (v x) (b.low s x + floorNet b s l x v) else v y

theorem atLeast (b : Band S X) (s : S) (l : List X) (x : X) (v : X → Nat) (y : X) :
    v y ≤ raise b s l x v y := by
  unfold raise
  split
  · subst y; omega
  · exact Nat.le_refl _

private theorem belowActual {b : Band S X} {s : S} {l : List X} {x : X}
    {u v c : X → Nat} (le : ∀ z, v z ≤ u z) (hc : within b s c)
    (got : choose u c l = some x) : ∀ z, raise b s l x v z ≤ u z := by
  obtain ⟨_,pos,all,first⟩ := (take_iff ..).mp got
  have lower (z : X) : net v (b.high s) z ≤ net u c z := by
    have := le z; have := (hc z).2
    unfold net; omega
  have a := (belowAll (net v (b.high s)) l (net u c x)).mpr
    (fun z hz => Nat.le_trans (lower z) (all z hz))
  have b' : evalSet (net v (b.high s)) (earlier x l) ≤ net u c x - 1 := by
    apply (belowAll ..).mpr
    intro z hz
    have := first z hz
    have := lower z
    omega
  intro z
  rw [raise]
  split
  · subst z
    have := (hc x).1
    have := le x
    unfold floorNet
    simp only [net] at pos a b' ⊢
    omega
  · exact le z

/-- Pick the least charge for the successful item and the greatest for
    every other one. This is an existence witness, not a claim about costs
    actually incurred. -/
def favor (b : Band S X) (s : S) (x z : X) : Nat :=
  if z = x then b.low s z else b.high s z

theorem allowedPrice (b : Band S X) (s : S) (x : X) : within b s (favor b s x) := by
  intro z
  unfold favor
  split
  · exact ⟨Nat.le_refl _,b.ok s z⟩
  · exact ⟨b.ok s z,Nat.le_refl _⟩

theorem achieves (b : Band S X) (s : S) (l : List X) (x : X) (v : X → Nat)
    (here : x ∈ l) : choose (raise b s l x v) (favor b s x) l = some x := by
  let w := raise b s l x v
  let k := net w (favor b s x) x
  have high : floorNet b s l x v ≤ k := by
    simp only [k,net,w,raise,favor,if_true]
    omega
  dsimp only [floorNet] at high
  have early : evalSet (net v (b.high s)) (earlier x l) < k := by omega
  have all : evalSet (net v (b.high s)) l ≤ k := by omega
  have same (z : X) (ne : z ≠ x) :
      net w (favor b s x) z = net v (b.high s) z := by
    simp only [net,w,raise,favor,if_neg ne]
  apply (take_iff ..).mpr
  refine ⟨here,show 0 < k by omega,?_,?_⟩
  · intro z hz
    by_cases e : z = x
    · subst z; exact Nat.le_refl _
    exact Nat.le_trans (Nat.le_of_eq (same z e)) ((belowAll ..).mp all _ hz)
  · intro z hz
    have e : z ≠ x := fun h => not_earlier x l (h ▸ hz)
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_eq (same z e))
      ((belowAll _ _ _).mp (Nat.le_refl _) z hz)) early

def required (b : Band S X) : Log S X → X → Nat
  | [] => fun _ => 0
  | (_,_,none)::r => required b r
  | (s,l,some x)::r => raise b s l x (required b r)

theorem minimal {b : Band S X} {u : X → Nat} {r : Log S X}
    (fits : explains b u r) : ∀ z, required b r z ≤ u z := by
  induction r with
  | nil => exact fun _ => Nat.zero_le _
  | cons row r ih =>
    obtain ⟨s,l,a⟩ := row
    have le := ih fun _ _ _ h => fits _ _ _ (List.mem_cons_of_mem _ h)
    cases a with
    | none => exact le
    | some x =>
      obtain ⟨c,hc,h⟩ := fits _ _ _ (List.mem_cons_self ..)
      exact belowActual le hc h

#print axioms achieves
#print axioms minimal
end OrbitAudit.Stock.Inquiry
