import Square

/-!
Only transformations between neighboring sites enter the local constraint.
The field below is reconstructed, not part of the initial data.
Time layers are i+j and space coordinate i-j. These coordinates are assumed.
-/
namespace Contact.Square
variable {G : Type*} [Group G]
abbrev Grid (G : Type*) := Nat → Nat → G

/-- h i j and v i j live on the edges leaving (i,j). -/
structure Net (G : Type*) where
  h : Grid G
  v : Grid G

def Flat (w : Net G) := ∀ i j, w.v (i+1) j * w.h i j = w.h i (j+1) * w.v i j

/-- A vertex potential whose relative changes are the given edges. -/
def Realizes (w : Net G) (f : Grid G) :=
  (∀ i j, f (i+1) j = w.h i j * f i j) ∧
  (∀ i j, f i (j+1) = w.v i j * f i j)

def product (f : Nat → G) (base : G) : Nat → G
  | 0 => base
  | n+1 => f n * product f base n

def integrate (w : Net G) (base : G) (i j : Nat) :=
  product (fun k => w.h k j) (product (w.v 0) base j) i

variable {w : Net G} {f g : Grid G}

theorem necessary (h : Realizes w f) : Flat w := by
  intro i j
  rw [← mul_left_inj (f i j)]
  rw [mul_assoc, mul_assoc, ← h.1, ← h.2, ← h.2, ← h.1]

theorem sufficient (h : Flat w) (base : G) : Realizes w (integrate w base) := by
  have row (i j : Nat) : integrate w base (i+1) j = w.h i j * integrate w base i j := rfl
  refine ⟨row, fun i j => ?_⟩
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [row, ih, row, ← mul_assoc, ← mul_assoc, h]

theorem determined (p : Realizes w f) (q : Realizes w g) (eq : f 0 0 = g 0 0) :
    f = g := by
  funext i j
  induction i with
  | zero =>
    induction j with
    | zero => exact eq
    | succ j ih => rw [p.2, q.2, ih]
  | succ i ih => rw [p.1, q.1, ih]

theorem field_iff (w : Net G) (base : G) :
    Flat w ↔ ∃! f, Realizes w f ∧ f 0 0 = base := by
  constructor
  · intro h
    exact ⟨integrate w base, ⟨sufficient h base, rfl⟩,
      fun _ p => determined p.1 (sufficient h base) p.2⟩
  · rintro ⟨_, ⟨p, _⟩, _⟩
    exact necessary p

theorem gauge (p : Realizes w f) (q : Realizes w g) :
    ∃ k : G, ∀ i j, g i j = f i j * k := by
  let k := (f 0 0)⁻¹ * g 0 0
  have m : Realizes w (fun i j => f i j * k) := by
    constructor
    · intro i j; dsimp only; rw [p.1, mul_assoc]
    · intro i j; dsimp only; rw [p.2, mul_assoc]
  have e := determined q m (by simp [k])
  exact ⟨k, fun i j => congrFun (congrFun e i) j⟩

/-- Local transport along one row, given its horizontal labels and left edge. -/
def scan (op : G → G → G × G) (row : Nat → G) (left : G) : Nat → G
  | 0 => left
  | i+1 => (op (row i) (scan op row left i)).2

def rows (op : G → G → G × G) (south west : Nat → G) : Nat → Nat → G
  | 0 => south
  | j+1 => fun i =>
    (op (rows op south west j i) (scan op (rows op south west j) (west j) i)).1

def generate (op : G → G → G × G) (south west : Nat → G) : Net G :=
  ⟨fun i j => rows op south west j i,
   fun i j => scan op (rows op south west j) (west j) i⟩

def run (r : G → Nat) := generate (solve r)

structure Evolves (r : G → Nat) (south west : Nat → G) (w : Net G) : Prop where
  bottom : ∀ i, w.h i 0 = south i
  left : ∀ j, w.v 0 j = west j
  up : ∀ i j, w.h i (j+1) = (solve r (w.h i j) (w.v i j)).1
  across : ∀ i j, w.v (i+1) j = (solve r (w.h i j) (w.v i j)).2

theorem runs (r : G → Nat) (s t : Nat → G) : Evolves r s t (run r s t) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

variable {r : G → Nat} {s t : Nat → G}

theorem Evolves.flat (h : Evolves r s t w) : Flat w := by
  intro i j
  rw [h.up, h.across]
  exact compatible _ _ _

/-- Uniqueness on each past rectangle, even if the boundary differs elsewhere. -/
theorem locality {s' t' : Nat → G} {w' : Net G}
    (p : Evolves r s t w) (q : Evolves r s' t' w') (i j : Nat)
    (hs : ∀ k ≤ i, s k = s' k) (ht : ∀ k ≤ j, t k = t' k) :
    w.h i j = w'.h i j ∧ w.v i j = w'.v i j := by
  induction j generalizing i with
  | zero =>
    refine ⟨by rw [p.bottom, q.bottom, hs i le_rfl], ?_⟩
    induction i with
    | zero => rw [p.left, q.left, ht 0 le_rfl]
    | succ i ih =>
      rw [p.across, q.across, p.bottom, q.bottom, hs i (by omega),
        ih (fun k hk => hs k (by omega))]
  | succ j prev =>
    have col (k : Nat) (hk : k ≤ i) : w.h k (j+1) = w'.h k (j+1) := by
      have e := prev k (fun m hm => hs m (by omega)) (fun m hm => ht m (by omega))
      rw [p.up, q.up, e.1, e.2]
    refine ⟨col i le_rfl, ?_⟩
    clear hs prev
    induction i with
    | zero => rw [p.left, q.left, ht _ le_rfl]
    | succ i ih =>
      rw [p.across, q.across, col i (by omega), ih (fun k hk => col k (by omega))]

theorem unique (h : Evolves r s t w) : w = run r s t := by
  have e := fun i j => locality h (runs r s t) i j (fun _ _ => rfl) (fun _ _ => rfl)
  have hh : w.h = (run r s t).h := funext fun i => funext fun j => (e i j).1
  have vv : w.v = (run r s t).v := funext fun i => funext fun j => (e i j).2
  exact congrArg₂ Net.mk hh vv

end Contact.Square
