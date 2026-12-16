import Init

/-!
# Which sampling intervals let a reading update itself?

A single autonomous step and a fixed reading are used at every date. We quantify
over every pair of states, including those reached between sampling dates.
The result concerns the reading at the next sample. It makes no assertion
about a guard holding throughout the interval.

The possible sets of exact intervals are precisely the additive submonoids of
the naturals. Even finite systems realize all of them. The finite witness uses
a clock and one bit. The clock is always visible. Whether or not the bit is
hidden depends on the clock.
-/

namespace ExactStrides

universe u v
variable {S : Type u} {Q : Type v}

def advance (f : S → S) : Nat → S → S
  | 0, x => x
  | n+1, x => f (advance f n x)

theorem advanceAdd (f : S → S) (m n : Nat) (x : S) :
    advance f (m + n) x = advance f n (advance f m x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

/-- The current reading determines the reading after exactly n steps. -/
def Exact (f : S → S) (q : S → Q) (n : Nat) : Prop :=
  ∀ x y, q x = q y → q (advance f n x) = q (advance f n y)

def Additive (M : Nat → Prop) : Prop :=
  M 0 ∧ ∀ m n, M m → M n → M (m + n)

theorem exactAdditive (f : S → S) (q : S → Q) : Additive (Exact f q) := by
  refine ⟨fun _ _ h => h, ?_⟩
  intro m n hm hn x y h
  rw [advanceAdd, advanceAdd]
  exact hn _ _ (hm x y h)

theorem multiple {M : Nat → Prop} (hM : Additive M) {d : Nat} (hd : M d) (k : Nat) :
    M (d * k) := by
  induction k with
  | zero => exact hM.1
  | succ k ih => exact hM.2 _ _ ih hd

/-! ## A finite clock for any additive set -/

/-- Pick a bound large enough to include a witness for every inhabited row. -/
private theorem boundRows (P : Nat → Nat → Prop) (d : Nat) :
    ∃ b, ∀ r, r < d → (∃ t, P r t) → ∃ t, t ≤ b ∧ P r t := by
  induction d with
  | zero => exact ⟨0, fun r h => absurd h (Nat.not_lt_zero r)⟩
  | succ d ih =>
    obtain ⟨b, hb⟩ := ih
    have last : ∃ c, (∃ t, P d t) → ∃ t, t ≤ c ∧ P d t := by
      by_cases h : ∃ t, P d t
      · obtain ⟨t, ht⟩ := h
        exact ⟨t, fun _ => ⟨t, Nat.le_refl t, ht⟩⟩
      · exact ⟨0, fun e => absurd e h⟩
    obtain ⟨c, hc⟩ := last
    refine ⟨b + c, ?_⟩
    intro r hr e
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with
    | inl lt =>
      obtain ⟨t, le, ht⟩ := hb r lt e
      exact ⟨t, Nat.le_trans le (Nat.le_add_right b c), ht⟩
    | inr eq =>
      subst r
      obtain ⟨t, le, ht⟩ := hc e
      exact ⟨t, Nat.le_trans le (Nat.le_add_left c b), ht⟩

/-- Each occupied residue class contains a tail spaced by d. -/
private theorem residueTail {M : Nat → Prop} (hM : Additive M) {d i j : Nat}
    (hd : M d) (hj : M j) (le : j ≤ i) (same : j % d = i % d) : M i := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.div_le_div_right (c := d) le)
  have eq : i = j + d * k := by
    calc
      i = i % d + d * (i / d) := (Nat.mod_add_div i d).symm
      _ = j % d + d * (j / d) + d * k := by rw [← same, hk, Nat.mul_add, Nat.add_assoc]
      _ = j + d * k := by rw [Nat.mod_add_div]
  exact eq.symm ▸ hM.2 _ _ hj (multiple hM hd k)

/-- Every positive member is an eventual period. For {0}, use period one
starting at time one. Classical cases select witnesses for arbitrary predicates. -/
theorem periodic {M : Nat → Prop} (hM : Additive M) :
    ∃ b p : Nat, ∀ i, b ≤ i → (M (i + (p+1)) ↔ M i) := by
  by_cases pos : ∃ p, M (p+1)
  · obtain ⟨p, hp⟩ := pos
    obtain ⟨b, hb⟩ := boundRows (fun r t => M t ∧ t % (p+1) = r) (p+1)
    refine ⟨b, p, ?_⟩
    intro i hi
    refine ⟨?_, fun e => hM.2 _ _ e hp⟩
    intro e
    obtain ⟨j, hj, hmem, same⟩ := hb (i % (p+1)) (Nat.mod_lt i (Nat.succ_pos p))
      ⟨i + (p+1), e, Nat.add_mod_right i (p+1)⟩
    exact residueTail hM hp hmem (Nat.le_trans hj hi) same
  · refine ⟨1, 0, ?_⟩
    intro i hi
    cases i with
    | zero => exact absurd hi (Nat.not_succ_le_zero 0)
    | succ i =>
      exact ⟨fun h => absurd ⟨i+1, h⟩ pos, fun h => absurd ⟨i, h⟩ pos⟩

/-- Count through a prefix of length b, then loop with period p+1. -/
def tick (b p : Nat) (i : Fin (b+p+1)) : Fin (b+p+1) :=
  if h : i.val < b+p then ⟨i.val+1, Nat.succ_lt_succ h⟩
  else ⟨b, Nat.lt_succ_of_le (Nat.le_add_right b p)⟩

private theorem tickTail {M : Nat → Prop} {b p : Nat}
    (period : ∀ i, b ≤ i → (M (i + (p+1)) ↔ M i)) (i : Fin (b+p+1)) (k : Nat) :
    M ((tick b p i).val + k) ↔ M (i.val + 1 + k) := by
  unfold tick
  split
  · exact Iff.rfl
  · rename_i h
    have last := Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt h)
    change M (b + k) ↔ M (i.val + 1 + k)
    rw [last, Nat.add_assoc b p 1, Nat.add_right_comm b (p+1) k]
    exact (period _ (Nat.le_add_right b k)).symm

theorem clockReads {M : Nat → Prop} {b p : Nat}
    (period : ∀ i, b ≤ i → (M (i + (p+1)) ↔ M i)) (n : Nat) (i : Fin (b+p+1)) :
    M (advance (tick b p) n i).val ↔ M (i.val + n) := by
  induction n generalizing i with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [Nat.add_comm n 1, advanceAdd, ← Nat.add_assoc]
    exact (ih (tick b p i)).trans (tickTail period i n)

/-! ## One hidden bit -/

def carry (f : S → S) (x : S × Bool) : S × Bool := (f x.1, x.2)

def read (hidden : S → Prop) [DecidablePred hidden] (x : S × Bool) : S × Bool :=
  (x.1, if hidden x.1 then false else x.2)

private theorem carryAdvance (f : S → S) (n : Nat) (i : S) (a : Bool) :
    advance (carry f) n (i, a) = (advance f n i, a) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (carry f) ih

private theorem readEq (hidden : S → Prop) [DecidablePred hidden] (i : S) (a b : Bool) :
    read hidden (i, a) = read hidden (i, b) ↔ hidden i ∨ a = b := by
  change (i, if hidden i then false else a) = (i, if hidden i then false else b) ↔ _
  by_cases h : hidden i
  · rw [if_pos h, if_pos h]
    exact ⟨fun _ => .inl h, fun _ => rfl⟩
  · rw [if_neg h, if_neg h]
    exact ⟨fun e => .inr (congrArg Prod.snd e),
      fun e => congrArg (fun t => (i, t)) (e.resolve_left h)⟩

/-- Every failure has two witnesses with the same clock and opposite bits. -/
theorem exactCarryIff (f : S → S) (hidden : S → Prop) [DecidablePred hidden] (n : Nat) :
    Exact (carry f) (read hidden) n ↔ ∀ i, hidden i → hidden (advance f n i) := by
  constructor
  · intro exactRead i hi
    have pair := exactRead (i, false) (i, true) ((readEq _ _ _ _).mpr (.inl hi))
    rw [carryAdvance, carryAdvance] at pair
    exact ((readEq _ _ _ _).mp pair).resolve_right Bool.noConfusion
  · rintro keeps ⟨i, a⟩ ⟨j, b⟩ eq
    have same : i = j := congrArg Prod.fst eq
    subst j
    rw [carryAdvance, carryAdvance]
    exact (readEq _ _ _ _).mpr (((readEq _ _ _ _).mp eq).imp (keeps i) id)

/-- With the period and membership test in hand, the finite witness is explicit.
At clock zero every rejected stride is witnessed by the same two initial states. -/
theorem clockIff {M : Nat → Prop} [DecidablePred M] (hM : Additive M) {b p : Nat}
    (period : ∀ i, b ≤ i → (M (i + (p+1)) ↔ M i)) (n : Nat) :
    Exact (carry (tick b p)) (read (fun i : Fin (b+p+1) => M i.val)) n ↔ M n := by
  refine (exactCarryIff _ _ _).trans ?_
  constructor
  · intro keeps
    let zero : Fin (b+p+1) := ⟨0, Nat.succ_pos _⟩
    have h : M (0 + n) := (clockReads period n zero).mp (keeps zero hM.1)
    exact Nat.zero_add n ▸ h
  · intro hn i hi
    exact (clockReads period n i).mpr (hM.2 _ _ hi hn)

/-- Exactly the additive submonoids occur, already on finite worlds. -/
theorem finiteIff (M : Nat → Prop) :
    (∃ B : Nat, ∃ f q : Fin (B+1) × Bool → Fin (B+1) × Bool,
      ∀ n, Exact f q n ↔ M n) ↔ Additive M := by
  constructor
  · rintro ⟨_, f, q, iffM⟩
    have a := exactAdditive f q
    exact ⟨(iffM 0).mp a.1, fun m n hm hn =>
      (iffM _).mp (a.2 m n ((iffM m).mpr hm) ((iffM n).mpr hn))⟩
  · intro hM
    classical
    obtain ⟨b, p, period⟩ := periodic hM
    exact ⟨b+p, carry (tick b p), read (fun i => M i.val), clockIff hM period⟩

/-- This replaces a possibly infinite system only with respect to its exact
sampling intervals. Other observations and histories need not be preserved. -/
theorem finiteRepresentative (f : S → S) (q : S → Q) :
    ∃ B : Nat, ∃ g r : Fin (B+1) × Bool → Fin (B+1) × Bool,
      ∀ n, Exact g r n ↔ Exact f q n :=
  (finiteIff _).mpr (exactAdditive f q)

-- Direct induction keeps the explicit cycle construction independent of propext.
private theorem cancelTail {x y : Nat} (t : Nat) (e : x+t = y+t) : x = y := by
  induction t with
  | zero => exact e
  | succ t ih => exact ih (Nat.succ.inj e)

/-- One period, with the witness to divisibility carried explicitly. -/
private theorem shiftDvd (p i : Nat) : p+1 ∣ i + (p+1) ↔ p+1 ∣ i := by
  constructor
  · rintro ⟨k, e⟩
    cases k with
    | zero => exact Nat.noConfusion e
    | succ k => exact ⟨k, cancelTail (p+1) e⟩
  · rintro ⟨k, e⟩
    exact ⟨k+1, congrArg (· + (p+1)) e⟩

/-- A cyclic clock of size d hides its bit only at zero. For d = 0 the
clock visits zero once and then stays at one. -/
theorem multiplesClock (d : Nat) :
    ∃ B : Nat, ∃ f q : Fin (B+1) × Bool → Fin (B+1) × Bool,
      ∀ n, Exact f q n ↔ d ∣ n := by
  have per : ∃ b p : Nat, (∀ i : Fin (b+p+1), i.val = 0 ↔ d ∣ i.val) ∧
      ∀ i, b ≤ i → (d ∣ i + (p+1) ↔ d ∣ i) := by
    cases d with
    | zero =>
      refine ⟨1, 0, fun _ => ⟨fun e => ⟨0, e⟩, Nat.eq_zero_of_zero_dvd⟩, ?_⟩
      intro i hi
      exact ⟨fun h => Nat.noConfusion (Nat.eq_zero_of_zero_dvd h),
        fun h => absurd (Nat.eq_zero_of_zero_dvd h) (Nat.ne_of_gt hi)⟩
    | succ p =>
      refine ⟨0, p, ?_, fun i _ => shiftDvd p i⟩
      intro i
      refine ⟨fun e => ⟨0, e⟩, ?_⟩
      rintro ⟨k, e⟩
      cases k with
      | zero => exact e
      | succ k =>
        have lt := Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ (Nat.le_of_eq (Nat.zero_add p)))
        exact absurd (e ▸ lt : (p+1) * (k+1) < p+1) (Nat.not_lt_of_ge (Nat.le_add_left _ _))
  obtain ⟨b, p, small, period⟩ := per
  let z : Fin (b+p+1) := ⟨0, Nat.succ_pos _⟩
  refine ⟨b+p, carry (tick b p), read (fun i => i.val = 0), ?_⟩
  intro n
  have atZero : (advance (tick b p) n z).val = 0 ↔ d ∣ n :=
    (small _).trans ((clockReads (M := fun k => d ∣ k) period n z).trans
      (show d ∣ 0 + n ↔ d ∣ n by rw [Nat.zero_add]))
  refine (exactCarryIff _ _ _).trans ⟨fun h => atZero.mp (h z rfl), ?_⟩
  intro hd i hi
  have eq : i = z := Fin.ext hi
  exact eq.symm ▸ atZero.mpr hd

/-- Knowing one exact stride forces exactly its multiples. If divisibility
fails, the proof supplies a finite counterexample for that pair of strides. -/
theorem forcesIffDvd (d n : Nat) :
    (∀ (X Y : Type) (f : X → X) (q : X → Y), Exact f q d → Exact f q n) ↔ d ∣ n := by
  constructor
  · intro forces
    obtain ⟨_, f, q, h⟩ := multiplesClock d
    exact (h n).mp (forces _ _ f q ((h d).mpr ⟨1, (Nat.mul_one d).symm⟩))
  · rintro ⟨k, rfl⟩ _ _ f q hd
    exact multiple (exactAdditive f q) hd k

/-! ## A single question about all future samples

For one fixed guard, the sampling intervals permitting a verdict need not
be closed under addition. We use the same countable world, step, and reading
for every prescribed set of positive intervals. The set is a parameter of
the guard and need not be computable.
-/

/-- A proposition is constant on each class of equal readings. -/
def Readable (q : S → Q) (P : S → Prop) : Prop :=
  ∀ x y, q x = q y → (P x ↔ P y)

/-- The guard holds at every sampling date, including the present. -/
def Sampled (f : S → S) (g : S → Prop) (d : Nat) (x : S) : Prop :=
  ∀ k : Nat, g (advance f (d * k) x)

theorem sampledOfExact {f : S → S} {q : S → Q} {g : S → Prop} {d : Nat}
    (step : Exact f q d) (now : Readable q g) : Readable q (Sampled f g d) := by
  intro x y same
  have atSample (k : Nat) := now _ _ (multiple (exactAdditive f q) step k x y same)
  exact ⟨fun h k => (atSample k).mp (h k), fun h k => (atSample k).mpr (h k)⟩

/-- A pair of chains for each positive interval i+1. -/
abbrev Chains := (Nat × Nat) × Bool

def chainStep : Chains → Chains := carry (fun it => (it.1, it.2 + 1))

/-- The pair index and time are visible. Only at time zero is the bit hidden. -/
def chainRead : Chains → Chains := read (fun it => it.2 = 0)

/-- Both branches are safe at multiples of i+1, except that at time i+1
the true branch is safe exactly when the requested set contains i+1. -/
def chainGuard (A : Nat → Prop) (s : Chains) : Prop :=
  s.1.1+1 ∣ s.1.2 ∧ (s.1.2 = s.1.1+1 → s.2 = false ∨ A (s.1.1+1))

private theorem startIff (P : Chains → Prop) :
    Readable chainRead P ↔ ∀ i a b, P ((i, 0), a) ↔ P ((i, 0), b) := by
  constructor
  · exact fun h i a b => h ((i, 0), a) ((i, 0), b) rfl
  · rintro starts ⟨⟨i, t⟩, a⟩ ⟨j, b⟩ eq
    have same : (i, t) = j := congrArg Prod.fst eq
    subst j
    rcases (readEq (fun it : Nat × Nat => it.2 = 0) (i, t) a b).mp eq with ht | hab
    · change t = 0 at ht
      subst t
      exact starts i a b
    · subst b
      exact Iff.rfl

theorem chainGuardReadable (A : Nat → Prop) : Readable chainRead (chainGuard A) := by
  have safe (i : Nat) (a : Bool) : chainGuard A ((i, 0), a) :=
    ⟨⟨0, rfl⟩, fun e => Nat.noConfusion e⟩
  exact (startIff _).mpr fun i a b => ⟨fun _ => safe i b, fun _ => safe i a⟩

private theorem chainAt (i n : Nat) (a : Bool) :
    advance chainStep n ((i, 0), a) = ((i, n), a) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg chainStep ih

private theorem factorLe {a b : Nat} (h : a ∣ b) (pos : b ≠ 0) : a ≤ b := by
  obtain ⟨k, rfl⟩ := h
  cases k with
  | zero => exact absurd rfl pos
  | succ k => exact Nat.le_add_left a (a * k)

/-- From a safe first sample, the exceptional time can be hit only if the
stride itself equals that time. This is where the infinite question separates
the two branches. -/
private theorem transferSamples {A : Nat → Prop} {d : Nat} (good : d = 0 ∨ A d)
    (i : Nat) (a b : Bool) :
    Sampled chainStep (chainGuard A) d ((i, 0), a) →
    Sampled chainStep (chainGuard A) d ((i, 0), b) := by
  intro safe k
  have first := safe 1
  have here := safe k
  rw [Nat.mul_one, chainAt] at first
  rw [chainAt] at here ⊢
  refine ⟨here.1, fun hit => .inr ?_⟩
  change d * k = i+1 at hit
  have back : d ∣ i+1 := ⟨k, hit.symm⟩
  have nz : d ≠ 0 := fun e => Nat.noConfusion (Nat.eq_zero_of_zero_dvd (e ▸ back))
  have eq : i+1 = d := Nat.le_antisymm (factorLe first.1 nz)
    (factorLe back (fun h => Nat.noConfusion h))
  exact eq.symm ▸ good.resolve_left nz

/-- Any set of positive strides can occur. At stride zero the question
always reduces to the readable current guard. -/
theorem sampleSpectrum (A : Nat → Prop) (d : Nat) :
    Readable chainRead (Sampled chainStep (chainGuard A) d) ↔ d = 0 ∨ A d := by
  refine (startIff _).trans ?_
  constructor
  · intro agrees
    cases d with
    | zero => exact .inl rfl
    | succ i =>
      have left : Sampled chainStep (chainGuard A) (i+1) ((i, 0), false) := by
        intro k
        rw [chainAt]
        exact ⟨⟨k, rfl⟩, fun _ => .inl rfl⟩
      have right := ((agrees i false true).mp left) 1
      rw [Nat.mul_one, chainAt] at right
      exact .inr ((right.2 rfl).resolve_left Bool.noConfusion)
  · exact fun good i a b => ⟨transferSamples good i a b, transferSamples good i b a⟩

#print axioms exactAdditive
#print axioms periodic
#print axioms exactCarryIff
#print axioms clockIff
#print axioms finiteIff
#print axioms finiteRepresentative
#print axioms multiplesClock
#print axioms forcesIffDvd
#print axioms sampledOfExact
#print axioms chainGuardReadable
#print axioms sampleSpectrum

end ExactStrides
