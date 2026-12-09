import Becoming.Optimum.Base

namespace Becoming

open Requirement

variable {F C : Type}

/-! ## Room from the exchange

Above, which outcomes are eligible and whether there is room are supplied. Here both are read off
one step of exchange. A part's members take from each condition at most their capacity there,
give only to a listed family and gain nothing on it, and the formations outside the part exchange
as they do; the outcomes open to the part are the levels after every such step that balances.
Room follows, and every optimum stands at each condition beyond at what the rest leaves there,
less the part's capacity there. -/

/-- A quantity one more at one member and the same elsewhere totals one more, over a list in
which that member stands once. -/
theorem total_raise_at {α : Type} {p q : α → Nat} {a : α} (at_a : p a = q a + 1)
    (off : ∀ x, ¬ x = a → p x = q x) :
    ∀ {l : List α}, Distinct l → a ∈ l → total l p = total l q + 1
  | b :: l, ⟨fresh, distinct⟩, mem =>
    match mem_cons_cases mem with
    | .inl same =>
      have rest : total l p = total l q :=
        total_congr_on fun x listed => off x fun xa =>
          fresh (Eq.subst (motive := fun y => y ∈ l) (xa.trans same) listed)
      (congrArg (· + total l p) (Eq.subst (motive := fun y => p y = q y + 1) same at_a)).trans
        ((congrArg (q b + 1 + ·) rest).trans (Nat.add_right_comm (q b) 1 (total l q)))
    | .inr later =>
      (congrArg (· + total l p)
          (off b fun ba => fresh (Eq.subst (motive := fun y => y ∈ l) ba.symm later))).trans
        ((congrArg (q b + ·) (total_raise_at at_a off distinct later)).trans
          (Nat.add_assoc _ _ _).symm)

/-- A total splits into the members outside a part and the members of it. -/
theorem total_split {α : Type} (part : α → Bool) (f : α → Nat) (l : List α) :
    total l f = total l (fun a => bif part a then 0 else f a) +
      total l (fun a => bif part a then f a else 0) :=
  (total_congr (fun a => Bool.casesOn
      (motive := fun b => f a = (bif b then 0 else f a) + (bif b then f a else 0)) (part a)
      (Nat.add_zero (f a)).symm (Nat.zero_add (f a)).symm) l).trans (total_add _ _ l)

/-- Less by some amount is less exactly where the amount and what it is taken from are
positive. -/
theorem sub_lt_self_iff (n k : Nat) : n - k < n ↔ 0 < k ∧ 0 < n :=
  ⟨fun lt => ⟨match k with
      | 0 => absurd lt (Nat.lt_irrefl n)
      | _ + 1 => Nat.succ_pos _,
     Nat.lt_of_le_of_lt (Nat.zero_le _) lt⟩,
   fun ⟨positive, from_⟩ => match n, k, positive, from_ with
     | n + 1, k + 1, _, _ => Nat.lt_of_le_of_lt
         (Nat.le_of_eq (Naturals.succ_sub_succ n k)) (Nat.lt_succ_of_le (Nat.sub_le n k))⟩

namespace Flow

variable (L : Flow F C) (part : F → Bool)

/-- What the formations outside a part take from a condition across the step from `t`. -/
def restTaken (t : Nat) (c : C) : Nat :=
  total (L.present t) fun h => bif part h then 0 else L.take t h c

/-- What the formations outside a part give to a condition across the step from `t`. -/
def restGiven (t : Nat) (c : C) : Nat :=
  total (L.present t) fun h => bif part h then 0 else L.give t h c

/-- A part's capacity at a condition: the most its members taking part may take from it across
the step from `t`. -/
def capacity (cap : F → C → Nat) (t : Nat) (c : C) : Nat :=
  total (L.present t) fun h => bif part h then cap h c else 0

/-- Across the step from `t`, `L'` exchanges as `L` does outside a part, with the same formations
taking part, and each member of the part takes from each condition at most its capacity there,
gives only to the family `cs`, and gives the family no more than it takes from it. -/
def ActsWithin (cap : F → C → Nat) (cs : List C) (t : Nat) (L' : Flow F C) : Prop :=
  L'.present t = L.present t ∧
    (∀ h c, part h = false → L'.take t h c = L.take t h c ∧ L'.give t h c = L.give t h c) ∧
    (∀ h c, part h = true → L'.take t h c ≤ cap h c) ∧
    (∀ h c, part h = true → ¬ c ∈ cs → L'.give t h c = 0) ∧
    ∀ h, part h = true → total cs (L'.give t h) ≤ total cs (L'.take t h)

/-- The outcomes open to a part: the levels after a step within its capacity that balances from
the levels `l`. -/
def Outcome (l : C → Nat) (cap : F → C → Nat) (cs : List C) (t : Nat) (o : C → Nat) : Prop :=
  ∃ L', L.ActsWithin part cap cs t L' ∧ L'.BalancesBetween l o t

variable {L part}

/-- **The step that happened is open.** Where the step balances and the part acts within its
capacity, the levels after it are an outcome open to the part. -/
theorem Outcome.of_balances {W : Web F C} {cap : F → C → Nat} {cs : List C} {t : Nat}
    (balances : L.Balances W) (acts : L.ActsWithin part cap cs t L) :
    L.Outcome part (W.level t) cap cs t (W.level (t + 1)) :=
  ⟨L, acts, balances t⟩

/-- Where no member taking part may take from a condition, the part's capacity there is
nothing. -/
theorem capacity_eq_zero {cap : F → C → Nat} {t : Nat} {c : C}
    (none : ∀ h, h ∈ L.present t → part h = true → cap h c = 0) :
    L.capacity part cap t c = 0 :=
  (total_congr_on fun h mem => by
    show (bif part h then cap h c else 0) = 0
    cases member : part h
    · rfl
    · exact none h mem member).trans (total_zero (L.present t))

variable {cap : F → C → Nat} {cs : List C} {t : Nat} {L' : Flow F C}

/-- What a step within the part's capacity takes from a condition: what the rest takes, with
what the part's members take. -/
theorem ActsWithin.taken_eq (acts : L.ActsWithin part cap cs t L') (c : C) :
    L'.taken t c = L.restTaken part t c +
      total (L.present t) fun h => bif part h then L'.take t h c else 0 :=
  (congrArg (fun ps => total ps fun h => L'.take t h c) acts.1).trans
    ((total_split part (fun h => L'.take t h c) (L.present t)).trans
      (congrArg (· + _) (total_congr (fun h => by
        show (bif part h then 0 else L'.take t h c) = (bif part h then 0 else L.take t h c)
        cases member : part h
        · exact (acts.2.1 h c member).1
        · rfl) _)))

/-- What a step within the part's capacity gives to a condition: what the rest gives, with what
the part's members give. -/
theorem ActsWithin.given_eq (acts : L.ActsWithin part cap cs t L') (c : C) :
    L'.given t c = L.restGiven part t c +
      total (L.present t) fun h => bif part h then L'.give t h c else 0 :=
  (congrArg (fun ps => total ps fun h => L'.give t h c) acts.1).trans
    ((total_split part (fun h => L'.give t h c) (L.present t)).trans
      (congrArg (· + _) (total_congr (fun h => by
        show (bif part h then 0 else L'.give t h c) = (bif part h then 0 else L.give t h c)
        cases member : part h
        · exact (acts.2.1 h c member).2
        · rfl) _)))

/-- The part's members take from a condition at most the part's capacity there. -/
theorem ActsWithin.part_taken_le (acts : L.ActsWithin part cap cs t L') (c : C) :
    (total (L.present t) fun h => bif part h then L'.take t h c else 0) ≤
      L.capacity part cap t c :=
  total_le _ fun h _ => by
    show (bif part h then L'.take t h c else 0) ≤ (bif part h then cap h c else 0)
    cases member : part h
    · exact Nat.le_refl 0
    · exact acts.2.2.1 h c member

/-- A member of the part is no formation outside it. -/
theorem other_of_out {h : F} (member : part h = true) {g : F} (out : part g = false) : ¬ g = h :=
  fun same => Bool.noConfusion
    ((Eq.subst (motive := fun y => part y = true) same.symm member).symm.trans out)

/-! ### Moving one unit -/

variable [DecidableEq F] [DecidableEq C]

/-- One more unit taken by `h` from `c` and given to `d` across the step from `t`. -/
def moveUnit (L : Flow F C) (t : Nat) (h : F) (c d : C) : Flow F C :=
  ⟨L.present, fun s g x => if s = t ∧ g = h ∧ x = c then L.take s g x + 1 else L.take s g x,
    fun s g x => if s = t ∧ g = h ∧ x = d then L.give s g x + 1 else L.give s g x⟩

/-- One unit `h` gave to `c` across the step from `t` given to `d` instead. -/
def redirect (L : Flow F C) (t : Nat) (h : F) (c d : C) : Flow F C :=
  ⟨L.present, L.take, fun s g x => if s = t ∧ g = h ∧ x = c then L.give s g x - 1
    else if s = t ∧ g = h ∧ x = d then L.give s g x + 1 else L.give s g x⟩

variable {h : F} {c d : C}

theorem moveUnit_take (g : F) (x : C) :
    (L'.moveUnit t h c d).take t g x =
      if g = h ∧ x = c then L'.take t g x + 1 else L'.take t g x := by
  show (if t = t ∧ g = h ∧ x = c then _ else _) = _
  by_cases at_ : g = h ∧ x = c
  · rw [if_pos ⟨rfl, at_⟩, if_pos at_]
  · rw [if_neg fun same => at_ same.2, if_neg at_]

theorem moveUnit_give (g : F) (x : C) :
    (L'.moveUnit t h c d).give t g x =
      if g = h ∧ x = d then L'.give t g x + 1 else L'.give t g x := by
  show (if t = t ∧ g = h ∧ x = d then _ else _) = _
  by_cases at_ : g = h ∧ x = d
  · rw [if_pos ⟨rfl, at_⟩, if_pos at_]
  · rw [if_neg fun same => at_ same.2, if_neg at_]

theorem redirect_give (g : F) (x : C) :
    (L'.redirect t h c d).give t g x =
      if g = h ∧ x = c then L'.give t g x - 1
      else if g = h ∧ x = d then L'.give t g x + 1 else L'.give t g x := by
  show (if t = t ∧ g = h ∧ x = c then _ else if t = t ∧ g = h ∧ x = d then _ else _) = _
  by_cases first : g = h ∧ x = c
  · rw [if_pos ⟨rfl, first⟩, if_pos first]
  · rw [if_neg fun same => first same.2, if_neg first]
    by_cases second : g = h ∧ x = d
    · rw [if_pos ⟨rfl, second⟩, if_pos second]
    · rw [if_neg fun same => second same.2, if_neg second]

/-- The moved unit raises what is taken from `c` by one. -/
theorem moveUnit_taken_at (distinct : Distinct (L'.present t)) (mem : h ∈ L'.present t) :
    (L'.moveUnit t h c d).taken t c = L'.taken t c + 1 :=
  total_raise_at (p := fun g => (L'.moveUnit t h c d).take t g c)
    (q := fun g => L'.take t g c) (a := h)
    ((moveUnit_take h c).trans (if_pos ⟨rfl, rfl⟩))
    (fun g gh => (moveUnit_take g c).trans (if_neg fun same => gh same.1)) distinct mem

theorem moveUnit_taken_off {x : C} (off : ¬ x = c) :
    (L'.moveUnit t h c d).taken t x = L'.taken t x :=
  total_congr (fun g => (moveUnit_take g x).trans (if_neg fun same => off same.2)) _

/-- The moved unit raises what is given to `d` by one. -/
theorem moveUnit_given_at (distinct : Distinct (L'.present t)) (mem : h ∈ L'.present t) :
    (L'.moveUnit t h c d).given t d = L'.given t d + 1 :=
  total_raise_at (p := fun g => (L'.moveUnit t h c d).give t g d)
    (q := fun g => L'.give t g d) (a := h)
    ((moveUnit_give h d).trans (if_pos ⟨rfl, rfl⟩))
    (fun g gh => (moveUnit_give g d).trans (if_neg fun same => gh same.1)) distinct mem

theorem moveUnit_given_off {x : C} (off : ¬ x = d) :
    (L'.moveUnit t h c d).given t x = L'.given t x :=
  total_congr (fun g => (moveUnit_give g x).trans (if_neg fun same => off same.2)) _

/-- The redirected unit lowers what is given to `c` by one. -/
theorem redirect_given_at (distinct : Distinct (L'.present t)) (mem : h ∈ L'.present t)
    (gave : 0 < L'.give t h c) :
    (L'.redirect t h c d).given t c + 1 = L'.given t c :=
  (total_raise_at (p := fun g => L'.give t g c)
    (q := fun g => (L'.redirect t h c d).give t g c) (a := h)
    ((Naturals.sub_add_cancel gave).symm.trans
      (congrArg (· + 1) ((if_pos ⟨rfl, rfl⟩).symm.trans (redirect_give h c).symm)))
    (fun g gh => ((if_neg fun same => gh same.1).trans
        (if_neg fun same => gh same.1)).symm.trans (redirect_give g c).symm)
    distinct mem).symm

/-- The redirected unit raises what is given to `d` by one. -/
theorem redirect_given_to (distinct : Distinct (L'.present t)) (mem : h ∈ L'.present t)
    (apart : ¬ c = d) :
    (L'.redirect t h c d).given t d = L'.given t d + 1 :=
  total_raise_at (p := fun g => (L'.redirect t h c d).give t g d)
    (q := fun g => L'.give t g d) (a := h)
    ((redirect_give h d).trans ((if_neg fun same => apart same.2.symm).trans (if_pos ⟨rfl, rfl⟩)))
    (fun g gh => (redirect_give g d).trans ((if_neg fun same => gh same.1).trans
      (if_neg fun same => gh same.1))) distinct mem

theorem redirect_given_off {x : C} (offC : ¬ x = c) (offD : ¬ x = d) :
    (L'.redirect t h c d).given t x = L'.given t x :=
  total_congr (fun g => (redirect_give g x).trans ((if_neg fun same => offC same.2).trans
    (if_neg fun same => offD same.2))) _

/-- **A moved unit balances into a transfer.** Where a step balances from `l` to `o` and `o`
holds a unit at `c`, the step with one more unit taken by a member taking part from `c` and given
to `d` balances from `l` to the transfer of that unit. -/
theorem moveUnit_balances {l o : C → Nat} (distinct : Distinct (L'.present t))
    (mem : h ∈ L'.present t) (apart : ¬ c = d) (positive : 0 < o c)
    (balances : ∀ x, o x + L'.taken t x = l x + L'.given t x) (x : C) :
    Optimum.transfer c d o x + (L'.moveUnit t h c d).taken t x =
      l x + (L'.moveUnit t h c d).given t x := by
  show (if x = c then o c - 1 else if x = d then o d + 1 else o x) + _ = _
  by_cases xc : x = c
  · subst xc
    rw [if_pos rfl, moveUnit_taken_at distinct mem, moveUnit_given_off apart, ← Nat.add_assoc,
      Nat.add_right_comm, Naturals.sub_add_cancel positive]
    exact balances x
  · rw [if_neg xc, moveUnit_taken_off xc]
    by_cases xd : x = d
    · subst xd
      rw [if_pos rfl, moveUnit_given_at distinct mem, Nat.add_right_comm, balances x,
        Nat.add_assoc]
    · rw [if_neg xd, moveUnit_given_off xd]
      exact balances x

/-- **A redirected unit balances into a transfer.** Where a step balances from `l` to `o`, `o`
holds a unit at `c` and a member taking part gave `c` a unit, the step giving that unit to `d`
instead balances from `l` to the transfer of that unit. -/
theorem redirect_balances {l o : C → Nat} (distinct : Distinct (L'.present t))
    (mem : h ∈ L'.present t) (apart : ¬ c = d) (positive : 0 < o c)
    (gave : 0 < L'.give t h c) (balances : ∀ x, o x + L'.taken t x = l x + L'.given t x)
    (x : C) :
    Optimum.transfer c d o x + (L'.redirect t h c d).taken t x =
      l x + (L'.redirect t h c d).given t x := by
  show (if x = c then o c - 1 else if x = d then o d + 1 else o x) + L'.taken t x = _
  by_cases xc : x = c
  · subst xc
    rw [if_pos rfl]
    apply add_right_cancel (1)
    rw [Nat.add_right_comm, Naturals.sub_add_cancel positive, Nat.add_assoc,
      redirect_given_at distinct mem gave]
    exact balances x
  · rw [if_neg xc]
    by_cases xd : x = d
    · subst xd
      rw [if_pos rfl, redirect_given_to distinct mem apart, Nat.add_right_comm, balances x,
        Nat.add_assoc]
    · rw [if_neg xd, redirect_given_off xc xd]
      exact balances x

/-- **A moved unit keeps the step within the part's capacity.** Where a member takes from `c`
less than its capacity, taking one more from `c` and giving it to `d`, both in the family, keeps
the step within the part's capacity. -/
theorem ActsWithin.moveUnit (acts : L.ActsWithin part cap cs t L') (member : part h = true)
    (room : L'.take t h c < cap h c) (distinct : Distinct cs) (inC : c ∈ cs) (inD : d ∈ cs) :
    L.ActsWithin part cap cs t (L'.moveUnit t h c d) := by
  refine ⟨acts.1, fun g x out => ?_, fun g x inside => ?_, fun g x inside outside => ?_,
    fun g inside => ?_⟩
  · rw [moveUnit_take, moveUnit_give, if_neg fun same => other_of_out member out same.1,
      if_neg fun same => other_of_out member out same.1]
    exact acts.2.1 g x out
  · rw [moveUnit_take]
    by_cases at_ : g = h ∧ x = c
    · rw [if_pos at_]
      rcases at_ with ⟨rfl, rfl⟩
      exact room
    · rw [if_neg at_]
      exact acts.2.2.1 g x inside
  · rw [moveUnit_give, if_neg fun same =>
      outside (Eq.subst (motive := fun y => y ∈ cs) same.2.symm inD)]
    exact acts.2.2.2.1 g x inside outside
  · by_cases gh : g = h
    · subst gh
      have gives : total cs (fun x => (L'.moveUnit t g c d).give t g x) =
          total cs (L'.give t g) + 1 :=
        total_raise_at (a := d) ((moveUnit_give g d).trans (if_pos ⟨rfl, rfl⟩))
          (fun x xd => (moveUnit_give g x).trans (if_neg fun same => xd same.2)) distinct inD
      have takes : total cs (fun x => (L'.moveUnit t g c d).take t g x) =
          total cs (L'.take t g) + 1 :=
        total_raise_at (a := c) ((moveUnit_take g c).trans (if_pos ⟨rfl, rfl⟩))
          (fun x xc => (moveUnit_take g x).trans (if_neg fun same => xc same.2)) distinct inC
      exact Nat.le_trans (Nat.le_of_eq gives) (Nat.le_trans
        (Nat.add_le_add_right (acts.2.2.2.2 g inside) 1) (Nat.le_of_eq takes.symm))
    · exact Nat.le_trans (Nat.le_of_eq (total_congr
          (fun x => (moveUnit_give g x).trans (if_neg fun same => gh same.1)) cs))
        (Nat.le_trans (acts.2.2.2.2 g inside) (Nat.le_of_eq (total_congr
          (fun x => (moveUnit_take g x).trans (if_neg fun same => gh same.1)) cs).symm))

/-- **A redirected unit keeps the step within the part's capacity.** Where a member gives `c` a
unit, giving it to `d` instead, both in the family, keeps the step within the part's
capacity. -/
theorem ActsWithin.redirect (acts : L.ActsWithin part cap cs t L') (member : part h = true)
    (distinct : Distinct cs) (inC : c ∈ cs) (inD : d ∈ cs) (apart : ¬ c = d)
    (gave : 0 < L'.give t h c) :
    L.ActsWithin part cap cs t (L'.redirect t h c d) := by
  refine ⟨acts.1, fun g x out => ?_, fun g x inside => acts.2.2.1 g x inside,
    fun g x inside outside => ?_, fun g inside => ?_⟩
  · refine ⟨(acts.2.1 g x out).1, ?_⟩
    rw [redirect_give, if_neg fun same => other_of_out member out same.1,
      if_neg fun same => other_of_out member out same.1]
    exact (acts.2.1 g x out).2
  · rw [redirect_give, if_neg fun same =>
        outside (Eq.subst (motive := fun y => y ∈ cs) same.2.symm inC),
      if_neg fun same => outside (Eq.subst (motive := fun y => y ∈ cs) same.2.symm inD)]
    exact acts.2.2.2.1 g x inside outside
  · show total cs (fun x => (L'.redirect t h c d).give t g x) ≤ total cs (L'.take t g)
    by_cases gh : g = h
    · subst gh
      have raised : total cs (fun x => if x = d then L'.give t g x + 1 else L'.give t g x) =
          total cs (L'.give t g) + 1 :=
        total_raise_at (a := d) (if_pos rfl) (fun x xd => if_neg xd) distinct inD
      have lowered : total cs (fun x => if x = d then L'.give t g x + 1 else L'.give t g x) =
          total cs (fun x => (L'.redirect t g c d).give t g x) + 1 :=
        total_raise_at (a := c)
          ((if_neg (c := c = d) apart).trans ((Naturals.sub_add_cancel gave).symm.trans
            (congrArg (· + 1) ((if_pos (c := g = g ∧ c = c) ⟨rfl, rfl⟩).symm.trans
              (redirect_give g c).symm))))
          (fun x xc => by
            rw [redirect_give, if_neg (c := g = g ∧ x = c) fun same => xc same.2]
            by_cases xd : x = d
            · rw [if_pos (c := x = d) xd, if_pos (c := g = g ∧ x = d) ⟨rfl, xd⟩]
            · rw [if_neg (c := x = d) xd, if_neg (c := g = g ∧ x = d) fun same => xd same.2])
          distinct inC
      exact Nat.le_trans (Nat.le_of_eq (add_right_cancel (1)
        (lowered.symm.trans raised))) (acts.2.2.2.2 g inside)
    · exact Nat.le_trans (Nat.le_of_eq (total_congr (fun x => (redirect_give g x).trans
          ((if_neg fun same => gh same.1).trans (if_neg fun same => gh same.1))) cs))
        (acts.2.2.2.2 g inside)

end Flow

namespace Optimum

open Flow

variable {L : Flow F C} {part : F → Bool} {cap : F → C → Nat} {t : Nat} {l : C → Nat}
  {ds rest : List C} {better : (C → Nat) → (C → Nat) → Prop}

/-- The outcomes open to a part standing at each condition beyond at least at its floor. -/
def Above (L : Flow F C) (part : F → Bool) (l : C → Nat) (cap : F → C → Nat) (ds rest : List C)
    (t : Nat) (floor : C → Nat) (o : C → Nat) : Prop :=
  L.Outcome part l cap (ds ++ rest) t o ∧ ∀ c, c ∈ rest → floor c ≤ o c

/-- A transfer from a condition beyond above its floor into the family keeps every floor
beyond. -/
theorem transfer_above [DecidableEq C] {floor o : C → Nat} {c d : C}
    (apart : ∀ c, c ∈ rest → ¬ c ∈ ds) (inside : d ∈ ds) (above : floor c < o c)
    (floors : ∀ x, x ∈ rest → floor x ≤ o x) : ∀ x, x ∈ rest → floor x ≤ transfer c d o x :=
  fun x mem => by
    show floor x ≤ if x = c then o c - 1 else if x = d then o d + 1 else o x
    by_cases xc : x = c
    · subst xc
      rw [if_pos rfl]
      exact Naturals.le_sub_of_add_le (a := 1)
        (Nat.le_trans (Nat.le_of_eq (Nat.add_comm 1 (floor x))) above)
    · rw [if_neg xc, if_neg fun same => apart x mem
        (Eq.subst (motive := fun y => y ∈ ds) same.symm inside)]
      exact floors x mem

/-- **A unit moved or redirected above the floor reaches an outcome exceeding on the family.**
Where an outcome open to the part stands above the floor at a condition beyond, and a member of
the part, taking part, either takes there less than its capacity or gives there something, the
transfer of one unit from that condition into the family is open to the part above every
floor. -/
theorem Above.transfer [DecidableEq F] [DecidableEq C] {floor o : C → Nat} {L' : Flow F C}
    (distinct : Distinct (L.present t)) (cdistinct : Distinct (ds ++ rest))
    (apart : ∀ c, c ∈ rest → ¬ c ∈ ds) {c d : C} (mem : c ∈ rest) (inside : d ∈ ds)
    (acts : L.ActsWithin part cap (ds ++ rest) t L')
    (balances : ∀ x, o x + L'.taken t x = l x + L'.given t x)
    (floors : ∀ x, x ∈ rest → floor x ≤ o x) (above : floor c < o c) {h : F}
    (present : h ∈ L.present t) (member : part h = true)
    (spare : L'.take t h c < cap h c ∨ 0 < L'.give t h c) :
    Above L part l cap ds rest t floor (transfer c d o) :=
  have cd : ¬ c = d := fun same =>
    apart c mem (Eq.subst (motive := fun y => y ∈ ds) same.symm inside)
  have inC : c ∈ ds ++ rest := ListTests.mem_append_iff.mpr (.inr mem)
  have inD : d ∈ ds ++ rest := ListTests.mem_append_iff.mpr (.inl inside)
  have distinct' : Distinct (L'.present t) := Eq.subst (motive := Distinct) acts.1.symm distinct
  have present' : h ∈ L'.present t := Eq.subst (motive := (h ∈ ·)) acts.1.symm present
  have positive : 0 < o c := Nat.lt_of_le_of_lt (Nat.zero_le _) above
  ⟨match spare with
    | .inl room => ⟨L'.moveUnit t h c d, acts.moveUnit member room cdistinct inC inD,
        moveUnit_balances distinct' present' cd positive balances⟩
    | .inr gave => ⟨L'.redirect t h c d, acts.redirect member cdistinct inC inD cd gave,
        redirect_balances distinct' present' cd positive gave balances⟩,
   transfer_above apart inside above floors⟩

/-- Under two steps within the part's capacity whose totals at a condition differ, some member
taking part differs the same way. -/
theorem member_below {L₁ L₂ : Flow F C} {cs : List C} (acts₁ : L.ActsWithin part cap cs t L₁)
    (acts₂ : L.ActsWithin part cap cs t L₂) {q₁ q₂ : F → Nat}
    (lt : total (L₁.present t) q₁ < total (L₂.present t) q₂)
    (outside : ∀ g, part g = false → q₁ g = q₂ g) :
    ∃ g, g ∈ L.present t ∧ part g = true ∧ q₁ g < q₂ g :=
  match exists_lt_of_total_lt (Nat.lt_of_le_of_lt (Nat.le_of_eq
      (congrArg (total · q₁) acts₁.1.symm)) (Nat.lt_of_lt_of_le lt
        (Nat.le_of_eq (congrArg (total · q₂) acts₂.1)))) with
  | ⟨g, listed, below⟩ => match member : part g with
    | true => ⟨g, listed, member, below⟩
    | false => absurd (Eq.subst (motive := fun y => q₁ g < y) (outside g member).symm below)
        (Nat.lt_irrefl _)

/-- **Room, read off the exchange.** Among the outcomes open to a part above any floors, an
outcome standing above another at a condition beyond is exceeded on the family by an outcome
open to the part: the other's step takes more there through some member, which this step can
also take and give to the family, or gives less there through some member, whose unit this step
can give to the family instead. -/
theorem Above.room [DecidableEq F] [DecidableEq C] (distinct : Distinct (L.present t))
    (cdistinct : Distinct (ds ++ rest)) (apart : ∀ c, c ∈ rest → ¬ c ∈ ds) {d : C}
    (inside : d ∈ ds) (floor : C → Nat) :
    Room ds rest (Above L part l cap ds rest t floor) :=
  fun o _ ⟨⟨L₁, acts₁, balances₁⟩, floors⟩ ⟨⟨L₂, acts₂, balances₂⟩, floors'⟩ c mem lower =>
    have above : floor c < o c := Nat.lt_of_le_of_lt (floors' c mem) lower
    ⟨Optimum.transfer c d o,
     match Nat.lt_or_ge (L₁.taken t c) (L₂.taken t c) with
     | .inl more =>
       match member_below acts₁ acts₂ (q₁ := fun g => L₁.take t g c)
           (q₂ := fun g => L₂.take t g c) more
           (fun g out => (acts₁.2.1 g c out).1.trans (acts₂.2.1 g c out).1.symm) with
       | ⟨_, listed, member, below⟩ =>
         Above.transfer distinct cdistinct apart mem inside acts₁ balances₁ floors above listed
           member (.inl (Nat.lt_of_lt_of_le below (acts₂.2.2.1 _ c member)))
     | .inr ge =>
       match member_below acts₂ acts₁ (q₁ := fun g => L₂.give t g c)
           (q₂ := fun g => L₁.give t g c)
           (Naturals.le_of_add_le_add_left (k := l c) (a := L₂.given t c + 1)
             (Nat.le_trans (Nat.le_of_eq (congrArg (· + 1) (balances₂ c).symm))
               (Nat.le_trans (Nat.add_lt_add_of_lt_of_le lower ge)
                 (Nat.le_of_eq (balances₁ c)))))
           (fun g out => (acts₂.2.1 g c out).2.trans (acts₁.2.1 g c out).2.symm) with
       | ⟨_, listed, member, below⟩ =>
         Above.transfer distinct cdistinct apart mem inside acts₁ balances₁ floors above listed
           member (.inr (Nat.lt_of_le_of_lt (Nat.zero_le _) below)),
     transfer_exceeds (apart c mem) inside o⟩

/-- **Above its floor, an optimum takes the whole capacity wherever a unit moved into the family
ranks above it.** Where an optimum among the outcomes open to the part above the floors stands
above the floor at a condition beyond, and its order ranks above it the outcome with one unit moved
from there into a condition of the family, every step reaching it has each member taking part take
its whole capacity there and give nothing there. `Above.full` is the case of an order rising with
the family, every such unit ranking above. -/
theorem Above.full_of_ranked [DecidableEq F] [DecidableEq C] {floor o : C → Nat} {L' : Flow F C}
    (distinct : Distinct (L.present t)) (cdistinct : Distinct (ds ++ rest))
    (apart : ∀ c, c ∈ rest → ¬ c ∈ ds) {d : C} (inside : d ∈ ds)
    (optimum : Frontier (Above L part l cap ds rest t floor) better o)
    (acts : L.ActsWithin part cap (ds ++ rest) t L')
    (balances : ∀ x, o x + L'.taken t x = l x + L'.given t x) {c : C} (mem : c ∈ rest)
    (ranked : better (Optimum.transfer c d o) o) (above : floor c < o c) {h : F}
    (present : h ∈ L.present t) (member : part h = true) :
    L'.take t h c = cap h c ∧ L'.give t h c = 0 :=
  have beaten : (L'.take t h c < cap h c ∨ 0 < L'.give t h c) → False := fun spare =>
    optimum.2 _ (Above.transfer distinct cdistinct apart mem inside acts balances optimum.1.2
      above present member spare) ranked
  ⟨Nat.le_antisymm (acts.2.2.1 h c member) (Nat.ge_of_not_lt fun lt => beaten (.inl lt)),
   match gave : L'.give t h c with
   | 0 => rfl
   | n + 1 => absurd (.inr (Nat.lt_of_lt_of_le (Nat.succ_pos n) (Nat.le_of_eq gave.symm)))
       beaten⟩

/-- **Above its floor, an optimum takes the part's whole capacity and gives nothing there.** Where an
optimum of an order rising with the family, among the outcomes open to the part above the
floors, stands above the floor at a condition beyond, every step reaching it has each member
taking part take its whole capacity there and give nothing there. -/
theorem Above.full [DecidableEq F] [DecidableEq C] {floor o : C → Nat} {L' : Flow F C}
    (distinct : Distinct (L.present t)) (cdistinct : Distinct (ds ++ rest))
    (apart : ∀ c, c ∈ rest → ¬ c ∈ ds) {d : C} (inside : d ∈ ds) (rising : Rising ds better)
    (optimum : Frontier (Above L part l cap ds rest t floor) better o)
    (acts : L.ActsWithin part cap (ds ++ rest) t L')
    (balances : ∀ x, o x + L'.taken t x = l x + L'.given t x) {c : C} (mem : c ∈ rest)
    (above : floor c < o c) {h : F} (present : h ∈ L.present t) (member : part h = true) :
    L'.take t h c = cap h c ∧ L'.give t h c = 0 :=
  Above.full_of_ranked distinct cdistinct apart inside optimum acts balances mem
    (rising _ _ (transfer_exceeds (apart c mem) inside o)) above present member

/-- **At its floor, or the whole capacity.** Where an optimum among the outcomes open to the part
above the floors stands at a condition beyond, and its order ranks above it the outcome with one
unit moved from there into a condition of the family, it stands at its floor there, or there the
part takes its whole capacity and gives nothing. `Above.floor_or_full` is the rising case. -/
theorem Above.floor_or_full_of_ranked [DecidableEq F] [DecidableEq C] {floor o : C → Nat}
    (distinct : Distinct (L.present t)) (cdistinct : Distinct (ds ++ rest))
    (apart : ∀ c, c ∈ rest → ¬ c ∈ ds) {d : C} (inside : d ∈ ds)
    (optimum : Frontier (Above L part l cap ds rest t floor) better o) {c : C} (mem : c ∈ rest)
    (ranked : better (Optimum.transfer c d o) o) :
    o c = floor c ∨
      o c + L.restTaken part t c + L.capacity part cap t c = l c + L.restGiven part t c :=
  match optimum.1, Nat.lt_or_ge (floor c) (o c) with
  | _, .inr atMost => Or.inl (Nat.le_antisymm atMost (optimum.1.2 c mem))
  | ⟨⟨L', acts, balances⟩, _⟩, .inl above => by
    have full := fun h (present : h ∈ L.present t) (member : part h = true) =>
      Above.full_of_ranked distinct cdistinct apart inside optimum acts balances mem ranked above
        present member
    have takes : (total (L.present t) fun h => bif part h then L'.take t h c else 0) =
        L.capacity part cap t c :=
      total_congr_on fun h present => by
        show (bif part h then L'.take t h c else 0) = (bif part h then cap h c else 0)
        cases member : part h
        · rfl
        · exact (full h present member).1
    have gives : (total (L.present t) fun h => bif part h then L'.give t h c else 0) = 0 :=
      (total_congr_on fun h present => by
        show (bif part h then L'.give t h c else 0) = 0
        cases member : part h
        · rfl
        · exact (full h present member).2).trans (total_zero (L.present t))
    have taken := acts.taken_eq c
    have given := acts.given_eq c
    rw [takes] at taken
    rw [gives, Nat.add_zero] at given
    refine Or.inr ?_
    rw [Nat.add_assoc, ← taken, ← given]
    exact balances c

/-- **Every optimum stands at its floor or takes the whole capacity.** Where an optimum of an order
rising with the family, among the outcomes open to the part above the floors, stands at a
condition beyond, it stands at its floor there, or there the part takes its whole capacity and
gives nothing: what it leaves, with what the rest takes and the capacity, is the level before
with what the rest gives. -/
theorem Above.floor_or_full [DecidableEq F] [DecidableEq C] {floor o : C → Nat}
    (distinct : Distinct (L.present t)) (cdistinct : Distinct (ds ++ rest))
    (apart : ∀ c, c ∈ rest → ¬ c ∈ ds) {d : C} (inside : d ∈ ds) (rising : Rising ds better)
    (optimum : Frontier (Above L part l cap ds rest t floor) better o) {c : C} (mem : c ∈ rest) :
    o c = floor c ∨
      o c + L.restTaken part t c + L.capacity part cap t c = l c + L.restGiven part t c :=
  Above.floor_or_full_of_ranked distinct cdistinct apart inside optimum mem
    (rising _ _ (transfer_exceeds (apart c mem) inside o))

/-- An optimum among the outcomes open to the part is an optimum above the floor nothing. -/
theorem above_nothing {o : C → Nat}
    (optimum : Frontier (L.Outcome part l cap (ds ++ rest) t) better o) :
    Frontier (Above L part l cap ds rest t fun _ => 0) better o :=
  ⟨⟨optimum.1, fun _ _ => Nat.zero_le _⟩, fun b eligible => optimum.2 b eligible.1⟩

/-- **Beyond, what the rest leaves less the capacity, wherever a unit moved in ranks above.** Among
the outcomes open to a part, an optimum whose order ranks above it the outcome with one unit moved
from a condition beyond into a condition of the family stands there at the level before, with what
the rest gives and less what it takes, less the part's whole capacity, or at nothing.
`optimum_beyond` is the rising case. -/
theorem beyond_of_ranked [DecidableEq F] [DecidableEq C] (distinct : Distinct (L.present t))
    (cdistinct : Distinct (ds ++ rest)) (apart : ∀ c, c ∈ rest → ¬ c ∈ ds) {d : C}
    (inside : d ∈ ds) {o : C → Nat}
    (optimum : Frontier (L.Outcome part l cap (ds ++ rest) t) better o) {c : C} (mem : c ∈ rest)
    (ranked : better (transfer c d o) o) :
    o c = l c + L.restGiven part t c - L.restTaken part t c - L.capacity part cap t c :=
  match Above.floor_or_full_of_ranked distinct cdistinct apart inside (above_nothing optimum) mem
      ranked with
  | .inr full => by
    rw [← full, Naturals.sub_sub, Nat.add_assoc, Naturals.add_sub_cancel]
  | .inl nothing => by
    have nothing : o c = 0 := nothing
    obtain ⟨L', acts, balances⟩ := optimum.1
    have reach : l c + L.restGiven part t c ≤ L.restTaken part t c + L.capacity part cap t c :=
      calc l c + L.restGiven part t c
          ≤ l c + L'.given t c := Nat.add_le_add_left (by
            rw [acts.given_eq c]
            exact Nat.le_add_right _ _) _
        _ = o c + L'.taken t c := (balances c).symm
        _ = L'.taken t c := by rw [nothing, Nat.zero_add]
        _ ≤ L.restTaken part t c + L.capacity part cap t c := by
            rw [acts.taken_eq c]
            exact Nat.add_le_add_left (acts.part_taken_le c) _
    rw [nothing, Naturals.sub_sub, sub_eq_zero_of_le reach]

/-- **Every optimum stands beyond at what the rest leaves less the part's capacity.** Among the
outcomes open to a part, every optimum of every order rising with the family stands at each
condition beyond at the level before, with what the rest gives and less what the rest takes,
less the part's whole capacity there, or at nothing. -/
theorem optimum_beyond [DecidableEq F] [DecidableEq C] (distinct : Distinct (L.present t))
    (cdistinct : Distinct (ds ++ rest)) (apart : ∀ c, c ∈ rest → ¬ c ∈ ds) {d : C}
    (inside : d ∈ ds) (rising : Rising ds better) {o : C → Nat}
    (optimum : Frontier (L.Outcome part l cap (ds ++ rest) t) better o) {c : C} (mem : c ∈ rest) :
    o c = l c + L.restGiven part t c - L.restTaken part t c - L.capacity part cap t c :=
  beyond_of_ranked distinct cdistinct apart inside optimum mem
    (rising _ _ (transfer_exceeds (apart c mem) inside o))

/-- **No drive where no units are shared.** At a condition beyond from which no member of the
part taking part may take, every optimum among the outcomes open to the part stands where the
rest leaves it. -/
theorem optimum_untouched [DecidableEq F] [DecidableEq C] (distinct : Distinct (L.present t))
    (cdistinct : Distinct (ds ++ rest)) (apart : ∀ c, c ∈ rest → ¬ c ∈ ds) {d : C}
    (inside : d ∈ ds) (rising : Rising ds better) {o : C → Nat}
    (optimum : Frontier (L.Outcome part l cap (ds ++ rest) t) better o) {c : C} (mem : c ∈ rest)
    (none : ∀ h, h ∈ L.present t → part h = true → cap h c = 0) :
    o c = l c + L.restGiven part t c - L.restTaken part t c :=
  (optimum_beyond distinct cdistinct apart inside rising optimum mem).trans
    (congrArg (_ - ·) (capacity_eq_zero none))

/-- **The drain, exactly where units are shared.** Every optimum among the outcomes open to a
part lowers a condition beyond below where the rest leaves it exactly where the part has some
capacity there and the rest leaves something there. -/
theorem optimum_lowers_iff [DecidableEq F] [DecidableEq C] (distinct : Distinct (L.present t))
    (cdistinct : Distinct (ds ++ rest)) (apart : ∀ c, c ∈ rest → ¬ c ∈ ds) {d : C}
    (inside : d ∈ ds) (rising : Rising ds better) {o : C → Nat}
    (optimum : Frontier (L.Outcome part l cap (ds ++ rest) t) better o) {c : C} (mem : c ∈ rest) :
    o c < l c + L.restGiven part t c - L.restTaken part t c ↔
      0 < L.capacity part cap t c ∧ 0 < l c + L.restGiven part t c - L.restTaken part t c :=
  Eq.subst (motive := fun y => y < l c + L.restGiven part t c - L.restTaken part t c ↔
      0 < L.capacity part cap t c ∧ 0 < l c + L.restGiven part t c - L.restTaken part t c)
    (optimum_beyond distinct cdistinct apart inside rising optimum mem).symm
    (sub_lt_self_iff _ _)

end Optimum

namespace Web

open Flow

variable {L : Flow F C} {part : F → Bool} {cap : F → C → Nat} {t : Nat} {ds rest : List C}
  {better : (C → Nat) → (C → Nat) → Prop}

/-- **An optimum breaks a dependence beyond exactly where its need exceeds what the rest leaves
less the part's capacity.** Where the levels after the step are an optimum, among the outcomes
open to a part, of an order rising with the family, and each condition beyond is depended on at a
need it meets, a dependence beyond is broken across the step exactly where its need exceeds the
level before, with what the rest gives and less what it takes, less the part's capacity there. -/
theorem optimum_broken_iff_capacity [DecidableEq F] [DecidableEq C] {W : Web F C} {dep : C → F}
    (distinct : Distinct (L.present t)) (cdistinct : Distinct (ds ++ rest))
    (apart : ∀ c, c ∈ rest → ¬ c ∈ ds) {d : C} (inside : d ∈ ds) (rising : Optimum.Rising ds better)
    (optimum : Frontier (L.Outcome part (W.level t) cap (ds ++ rest) t) better (W.level (t + 1)))
    (met : W.MetOn dep rest t) {c : C} (mem : c ∈ rest) :
    W.Broken t (dep c) c ↔
      W.level t c + L.restGiven part t c - L.restTaken part t c - L.capacity part cap t c <
        W.need t (dep c) c :=
  have at_ := Optimum.optimum_beyond distinct cdistinct apart inside rising optimum mem
  ⟨fun broken => Eq.subst (motive := fun y => y < W.need t (dep c) c) at_ broken.2.2,
   fun below => ⟨(met c mem).1, (met c mem).2,
     Eq.subst (motive := fun y => y < W.need t (dep c) c) at_.symm below⟩⟩

end Web

namespace Optimum

namespace Drain

open Diversion DrawnBeyond

/-- Equality of formations is decided. -/
instance instDecidableEqFormation : DecidableEq Formation
  | .taker, .taker => isTrue rfl
  | .dweller, .dweller => isTrue rfl
  | .taker, .dweller => isFalse fun same => nomatch same
  | .dweller, .taker => isFalse fun same => nomatch same

/-- The part: the taker. -/
def takerPart : Formation → Bool
  | .taker => true
  | .dweller => false

/-- The taker may take `k` from the source and nothing from the store. -/
def takerCap (k : Nat) : Formation → Place → Nat
  | .taker, .source => k
  | .taker, .store => 0
  | .dweller, _ => 0

/-- The taker takes `k` units of the source and gives them to the store; the dweller exchanges
nothing. -/
def drawing (k : Nat) : Flow Formation Place where
  present _ := [.taker, .dweller]
  take _ f c := match f, c with
    | .taker, .source => k
    | .taker, .store => 0
    | .dweller, _ => 0
  give _ f c := match f, c with
    | .taker, .store => k
    | .taker, .source => 0
    | .dweller, _ => 0

/-- Two units at the source and nothing in the store. -/
def before : Place → Nat
  | .source => 2
  | .store => 0

/-- The source less `k`, the store at `k`. -/
def drawnTo (k : Nat) : Place → Nat
  | .source => 2 - k
  | .store => k

/-- The levels: `before` at the start, `drawnTo k` after. -/
def drawnLevel (k : Nat) : Nat → Place → Nat
  | 0 => before
  | _ + 1 => drawnTo k

/-- The taker and the dweller, without repetition. -/
theorem formations_distinct : Distinct [Formation.taker, Formation.dweller] :=
  show ¬ Formation.taker ∈ [Formation.dweller] ∧ (¬ Formation.dweller ∈ ([] : List Formation) ∧ True)
    from ⟨fun mem => (match mem_cons_cases mem with
    | .inl same => nomatch same
    | .inr mem => nomatch mem), fun mem => (nomatch mem), trivial⟩

/-- The store and the source, without repetition. -/
theorem store_source_distinct : Distinct ([Place.store] ++ [Place.source]) :=
  show ¬ Place.store ∈ [Place.source] ∧ (¬ Place.source ∈ ([] : List Place) ∧ True) from
  ⟨fun mem => (match mem_cons_cases mem with
    | .inl same => nomatch same
    | .inr mem => nomatch mem), fun mem => (nomatch mem), trivial⟩

/-- The taker drawing `k` acts within its capacity `k`. -/
theorem drawing_within (k : Nat) :
    (drawing k).ActsWithin takerPart (takerCap k) ([Place.store] ++ [Place.source]) 0
      (drawing k) :=
  ⟨rfl, fun _ _ _ => ⟨rfl, rfl⟩,
   fun h c member => match h, c, member with
    | .taker, .source, _ => Nat.le_refl k
    | .taker, .store, _ => Nat.le_refl 0,
   fun h c _ outside => match h, c with
    | .taker, .store => absurd (.head _) outside
    | .taker, .source => rfl
    | .dweller, _ => rfl,
   fun h member => match h, member with
    | .taker, _ => Nat.le_of_eq ((Nat.add_zero (k + 0)).trans (Nat.add_comm k 0))⟩

/-- **Within capacity `k` of two, the taker's drawing is an optimum of the store's order.**
Every outcome open to the taker leaves the store at most `k`: the taker gives the family no
more than it takes, and takes at most `k`, from the source alone. -/
theorem drawing_optimum {k : Nat} (within : k ≤ 2) :
    Frontier ((drawing k).Outcome takerPart before (takerCap k) ([Place.store] ++ [Place.source]) 0)
      storeOrder (drawnTo k) :=
  ⟨⟨drawing k, drawing_within k, fun c => match c with
      | .source => Naturals.sub_add_cancel within
      | .store => (Nat.add_zero k).trans (Nat.zero_add k).symm⟩,
   fun o ⟨L', acts, balances⟩ above => by
    have store : o .store + L'.taken 0 .store = 0 + L'.given 0 .store := balances .store
    have gives : L'.given 0 .store = L'.give 0 .taker .store + (L'.give 0 .dweller .store + 0) :=
      congrArg (fun ps => total ps fun f => L'.give 0 f .store) acts.1
    have dweller : L'.give 0 .dweller .store = 0 := (acts.2.1 .dweller .store rfl).2
    have conserved : L'.give 0 .taker .store + (L'.give 0 .taker .source + 0) ≤
        L'.take 0 .taker .store + (L'.take 0 .taker .source + 0) := acts.2.2.2.2 .taker rfl
    have fromStore : L'.take 0 .taker .store ≤ 0 := acts.2.2.1 .taker .store rfl
    have fromSource : L'.take 0 .taker .source ≤ k := acts.2.2.1 .taker .source rfl
    have atMost : o .store ≤ k :=
      calc o .store ≤ o .store + L'.taken 0 .store := Nat.le_add_right _ _
        _ = L'.given 0 .store := store.trans (Nat.zero_add _)
        _ = L'.give 0 .taker .store := by rw [gives, dweller]; rfl
        _ ≤ L'.give 0 .taker .store + (L'.give 0 .taker .source + 0) := Nat.le_add_right _ _
        _ ≤ L'.take 0 .taker .store + (L'.take 0 .taker .source + 0) := conserved
        _ ≤ 0 + (k + 0) := Nat.add_le_add fromStore (Nat.add_le_add_right fromSource 0)
        _ = k := Nat.zero_add k
    exact Nat.not_le_of_gt above atMost⟩

/-- **The dweller's dependence breaks exactly where the taker shares units with the source.**
Within capacity `k` of two, at the store's optimum the dweller's dependence on the source, at
need two, is broken across the first step exactly where the taker may take something from the
source; derived from `Web.optimum_broken_iff_capacity`. -/
theorem drawing_broken_iff {k : Nat} (within : k ≤ 2) :
    (Diversion.web (drawnLevel k)).Broken 0 .dweller .source ↔ 0 < k :=
  (Web.optimum_broken_iff_capacity (W := Diversion.web (drawnLevel k)) (dep := dwellerOn)
    (ds := [Place.store]) (rest := [Place.source]) formations_distinct store_source_distinct
    source_apart (.head []) storeOrder_rising (drawing_optimum within)
    (met_source (drawnLevel k) 0 (Nat.le_refl 2)) (.head [])).trans
    ((sub_lt_self_iff 2 k).trans ⟨fun both => both.1, fun positive => ⟨positive, by decide⟩⟩)

end Drain

end Optimum

end Becoming
