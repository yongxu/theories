import Price

/-!
The fare depends on a route commitment made with signal q. A later request
can demand arrival at any one of a specified set of destinations. Only one
destination will be realised. Protection is simultaneous across scenarios;
we cannot choose separate policies for indistinguishable scenarios.
-/
namespace CommonPrice.Trip

variable {D S : Type} (q : D → S)

structure Request (D : Type) where
  wants : D → Prop
  witness : ∃ d, wants d

def known (d : D) : Request D := ⟨fun e => e = d, d, rfl⟩

def anyDest (D : Type) [Nonempty D] : Request D :=
  ⟨fun _ => True, Nonempty.elim ‹Nonempty D› fun d => ⟨d, trivial⟩⟩

def Separates (t : Request D) : Prop :=
  ∀ a b, t.wants a → t.wants b → q a = q b → a = b

/-- A single advance booking rule can hit every required destination
at the lower fare exactly when the pre-booking signal separates them. -/
theorem routeIff (t : Request D) :
    (∃ f : S → D, ∀ d, t.wants d → f (q d) = d) ↔ Separates q t := by
  constructor
  · rintro ⟨f,h⟩ a b ha hb eq
    exact (h a ha).symm.trans ((congrArg f eq).trans (h b hb))
  · intro h
    classical
    obtain ⟨fallback,_⟩ := t.witness
    refine ⟨fun s => if e : ∃ d, t.wants d ∧ q d = s then e.choose else fallback, ?_⟩
    intro d hd
    have e : ∃ a, t.wants a ∧ q a = q d := ⟨d,hd,rfl⟩
    simp only [dif_pos e]
    exact h _ _ e.choose_spec.1 hd e.choose_spec.2

variable (low high : Nat)

/-- Off shift there is time for the free route after the destination
is announced. On shift a wrong reservation incurs the higher total fare. -/
def Can (shift : Bool) (t : Request D) (budget : Nat) : Prop :=
  ∃ f : S → D, ∀ d, t.wants d →
    (shift = false ∨ (f (q d) = d ∧ low ≤ budget) ∨ high ≤ budget)

open Classical in
noncomputable def cost (shift : Bool) (t : Request D) : Nat :=
  if shift then (if Separates q t then low else high) else 0

/-- Derivation of the entire threshold table from admissible strategies. -/
theorem affordability (ordered : low ≤ high) (shift : Bool) (t : Request D) (m : Nat) :
    Can q low high shift t m ↔ cost q low high shift t ≤ m := by
  obtain ⟨a,ha⟩ := t.witness
  constructor
  · rintro ⟨f,h⟩
    cases shift with
    | false => exact Nat.zero_le m
    | true =>
      simp only [cost, if_true]
      split
      · rcases h a ha with no | hit | pay
        · contradiction
        · exact hit.2
        · exact Nat.le_trans ordered pay
      · rename_i lost
        by_cases pay : high ≤ m
        · exact pay
        · exfalso
          apply lost
          apply (routeIff q t).mp
          refine ⟨f, fun d hd => ?_⟩
          exact ((h d hd).resolve_left (by decide) |>.resolve_right pay).1
  · intro h
    cases shift with
    | false => exact ⟨fun _ => a, fun _ _ => Or.inl rfl⟩
    | true =>
      simp only [cost, if_true] at h
      split at h
      · rename_i sep
        obtain ⟨f,hf⟩ := (routeIff q t).mpr sep
        exact ⟨f, fun d hd => Or.inr (Or.inl ⟨hf d hd,h⟩)⟩
      · exact ⟨fun _ => a, fun _ _ => Or.inr (Or.inr h)⟩

theorem quoted (d : D) : cost q low high true (known d) = low := by
  have sep : Separates q (known d) := fun _ _ ha hb _ => ha.trans hb.symm
  simp [cost, sep]

/-- With all nonempty requests in scope, the quote for a known trip
extends to a common shift price exactly when every destination is
distinguishable in time or a mistake is free. -/
theorem priceIff [Nonempty D] :
    Common (cost q low high) ↔ (∀ a b, q a = q b → a = b) ∨ low = high := by
  constructor
  · rintro ⟨p,b,h⟩
    obtain ⟨d⟩ := ‹Nonempty D›
    by_cases sep : Separates q (anyDest D)
    · exact Or.inl (fun a b => sep a b trivial trivial)
    · right
      have h₁ := h true (known d)
      have h₂ := h false (known d)
      have h₃ := h true (anyDest D)
      have h₄ := h false (anyDest D)
      rw [quoted] at h₁
      simp only [cost, if_true, if_false, Bool.false_eq_true, sep] at h₂ h₃ h₄
      omega
  · intro h
    refine ⟨fun shift => if shift then low else 0, fun _ => 0, ?_⟩
    rintro (_ | _) t
    · simp [cost]
    · rcases h with sep | eq
      · have ok : Separates q t := fun a b _ _ => sep a b
        simp [cost, ok]
      · simp [cost, eq]

/-- Keep the promise first. At a strictly intermediate wage, extra work
can preserve the promise (and leave at least one unit) exactly when
a reservation can be made on the information available. -/
theorem workIff (w : Nat) (cheap : low < w) (dear : w < high) (t : Request D) :
    (Can q low high true t w ↔ Separates q t) ∧
    (keeps (cost q low high) (t,1) (true,w) ↔ Separates q t) := by
  rw [affordability q low high (by omega)]
  change _ ∧ (cost q low high true t + 1 ≤ w ↔ _)
  by_cases h : Separates q t
  · simp [cost, h, Nat.le_of_lt cheap, Nat.succ_le_of_lt cheap]
  · simp [cost, h, Nat.not_le_of_gt dear, Nat.not_le_of_gt (Nat.lt_succ_of_lt dear)]

end CommonPrice.Trip

namespace CommonPrice.Trip

def pair (x y : D) : Request D :=
  ⟨fun d => d = x ∨ d = y, x, Or.inl rfl⟩

variable {D S S' : Type} (q : D → S) (q' : D → S')

theorem separatePair (a b : D) :
    Separates q (pair a b) ↔ (q a = q b → a = b) := by
  constructor
  · exact fun h => h a b (Or.inl rfl) (Or.inr rfl)
  · intro h i j hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact fun _ => rfl
    · exact h
    · exact fun e => (h e.symm).symm
    · exact fun _ => rfl

/-- At one fixed intermediate wage the tests on pairs already determine
the signal ordering for all requests, even infinite ones. -/
theorem transfer {low w high : Nat} (cheap : low < w) (dear : w < high) :
    ((∀ t, Can q low high true t w → Can q' low high true t w) ↔
      (∀ a b, Can q low high true (pair a b) w →
        Can q' low high true (pair a b) w)) ∧
    ((∀ a b, Can q low high true (pair a b) w →
        Can q' low high true (pair a b) w) ↔
      (∀ a b, q' a = q' b → q a = q b)) := by
  have across : (∀ a b, Can q low high true (pair a b) w →
        Can q' low high true (pair a b) w) → (∀ a b, q' a = q' b → q a = q b) := by
    intro h a b e
    by_cases same : q a = q b
    · exact same
    · have hit := (workIff q low high w cheap dear (pair a b)).1.mpr
        ((separatePair q a b).mpr (fun eq => (same eq).elim))
      have sep := (workIff q' low high w cheap dear (pair a b)).1.mp (h a b hit)
      exact congrArg q ((separatePair q' a b).mp sep e)
  have liftAll : (∀ a b, q' a = q' b → q a = q b) →
      (∀ t, Can q low high true t w → Can q' low high true t w) := by
    intro refines t h
    have sep := (workIff q low high w cheap dear t).1.mp h
    apply (workIff q' low high w cheap dear t).1.mpr
    exact fun a b ha hb eq => sep a b ha hb (refines _ _ eq)
  exact ⟨⟨fun h a b => h (pair a b), fun h => liftAll (across h)⟩,
         ⟨across, fun h a b => liftAll h (pair a b)⟩⟩

end CommonPrice.Trip
