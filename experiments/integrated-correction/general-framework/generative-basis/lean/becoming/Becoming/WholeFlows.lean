import Becoming.Interdependence

/-!
# Whole flows: a flow summed along a grouping into wholes

A grouping `q` puts each formation in a whole. The flow of the wholes lists the wholes as taking
part at every step and gives each whole, on each condition, what its members taking part take and
give, summed and not netted (`Flow.wholes`). The web of the wholes keeps the members' levels and
reads a whole as requiring, drawing on and active where one of its members is, and as needing the
summed need of a listed set of its members (`Web.wholes`); no law shown to pass uses need, drawing
or activity. This module states which of the members' laws pass
to the wholes' own flow and which do not.

* **Summing loses and adds nothing.** Over wholes listed without repeats that hold the whole of
  every formation taking part, the wholes' totals are the formations' totals (`total_regroup`, from
  `total_single`). So what the wholes take from and give to a condition is what the formations do
  (`Flow.wholes_taken`, `Flow.wholes_given`).
* **Balance passes, exactly.** The wholes' flow balances on a family across a step exactly where
  the members' flow does (`Flow.wholes_balancesOn_iff`); the levels are the same.
* **Feeding passes, as an image.** A whole is fed by another at a step exactly where some member of
  the first is fed by some member of the second (`Flow.wholes_fedBy_iff`): a sum of naturals is
  positive exactly where a summand is. The listed wholes are closed under feeding in their own flow,
  since every giver there is a listed whole (`Flow.wholes_fedClosed`).
* **What does not pass.** A whole can feed itself where no member feeds itself: two formations
  each giving to the other's condition and neither to its own make one whole that gives to a
  condition it requires (`exchange_feeds_whole_itself`), so a premise that no member gives to its
  own required condition does not pass to the whole. Support does not pass: two members sharing one
  condition that stands at one, each needing one unit, are each supported, and the whole they make
  is active and, needing two, is not supported (`support_does_not_pass`), so a premise that activity
  needs support does not pass either.

Netting each whole's takes against its gives would also balance but would hide feeding within a
whole; that flow is not built. `Becoming.WhatLasts` applies the loops-in-time theorem and its plural
form to the wholes' own flow (`WhatLasts.wholes_flow_loops_in_time`,
`WhatLasts.wholes_flow_plural_loops_in_time`) and shows each loop of wholes read off the members to be
a loop of that flow (`WhatLasts.WholeLoopInTime.flow`). Natural-number amounts, discrete steps, a decided
equality of wholes; no axiom.
-/

namespace Becoming

variable {F C D : Type}

/-! ## Sums along a grouping -/

section Sums

variable [DecidableEq D]

/-- **Over wholes listed without repeats, an amount that is `v` at one listed whole and nothing at
the others totals `v`.** -/
theorem total_single : ∀ {ds : List D}, Distinct ds → ∀ {d : D}, d ∈ ds → ∀ v : Nat,
    total ds (fun e => if d = e then v else 0) = v
  | [], _, _, member, _ => nomatch member
  | e :: ds, ⟨fresh, distinct⟩, d, member, v => by
    show (if d = e then v else 0) + total ds (fun e => if d = e then v else 0) = v
    match decEq d e with
    | isTrue same =>
      rw [if_pos same, total_eq_zero (fun e' listed => if_neg (fun again : d = e' =>
        fresh (Eq.subst (motive := fun x => x ∈ ds) (again.symm.trans same) listed)))]
      rfl
    | isFalse other =>
      have inner : d ∈ ds := match member with
        | .head _ => absurd rfl other
        | .tail _ listed => listed
      rw [if_neg other, Nat.zero_add]
      exact total_single distinct inner v

/-- **Summing along a grouping loses and adds nothing.** Over wholes listed without repeats that
hold the whole of every listed formation, the wholes' totals of their members' amounts are the
formations' total. -/
theorem total_regroup {q : F → D} {ds : List D} (distinct : Distinct ds) (g : F → Nat) :
    ∀ {xs : List F}, (∀ f, f ∈ xs → q f ∈ ds) →
      total ds (fun d => total xs (fun f => if q f = d then g f else 0)) = total xs g
  | [], _ => total_zero ds
  | x :: xs, into => by
    have split : total ds (fun d => total (x :: xs) (fun f => if q f = d then g f else 0)) =
        total ds (fun d => if q x = d then g x else 0) +
          total ds (fun d => total xs (fun f => if q f = d then g f else 0)) :=
      total_add (fun d => if q x = d then g x else 0)
        (fun d => total xs (fun f => if q f = d then g f else 0)) ds
    rw [split, total_single distinct (into x (.head _)) (g x),
      total_regroup distinct g (fun f listed => into f (.tail _ listed))]
    rfl

end Sums

/-! ## The flow and web of the wholes -/

/-- **The flow of the wholes.** Every listed whole takes part at every step, taking from and giving
to each condition what its members taking part then take and give: summed, not netted. -/
def Flow.wholes [DecidableEq D] (L : Flow F C) (q : F → D) (ws : List D) : Flow D C :=
  ⟨fun _ => ws, fun t d c => total (L.present t) (fun f => if q f = d then L.take t f c else 0),
    fun t d c => total (L.present t) (fun f => if q f = d then L.give t f c else 0)⟩

/-- **The web of the wholes.** The conditions stand at the members' levels; a whole requires,
draws on and is active where some formation grouped into it does; its need of a condition is the
summed `need` of the listed `fs` grouped into it, whether or not each requires the condition. No
passing law below uses `need`, `active` or `draws`; only `support_does_not_pass` reads `need`. -/
def Web.wholes [DecidableEq D] (W : Web F C) (q : F → D) (fs : List F) : Web D C :=
  ⟨W.level, fun t d => ∃ f, q f = d ∧ W.active t f, fun t d c => ∃ f, q f = d ∧ W.requires t f c,
    fun t d c => total fs (fun f => if q f = d then W.need t f c else 0),
    fun t d c => ∃ f, q f = d ∧ W.draws t f c⟩

section Passing

variable [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D} {ws : List D} {fs : List F}

/-- **What the wholes take is what the formations take.** -/
theorem Flow.wholes_taken (distinct : Distinct ws) {t : Nat}
    (into : ∀ f, f ∈ L.present t → q f ∈ ws) (c : C) : (L.wholes q ws).taken t c = L.taken t c :=
  total_regroup distinct (fun f => L.take t f c) into

/-- **What the wholes give is what the formations give.** -/
theorem Flow.wholes_given (distinct : Distinct ws) {t : Nat}
    (into : ∀ f, f ∈ L.present t → q f ∈ ws) (c : C) : (L.wholes q ws).given t c = L.given t c :=
  total_regroup distinct (fun f => L.give t f c) into

/-- **Balance passes, exactly.** Over wholes listed without repeats holding the whole of every
formation taking part across the step, the wholes' flow balances on a family exactly where the
members' flow does. -/
theorem Flow.wholes_balancesOn_iff (distinct : Distinct ws) {t : Nat}
    (into : ∀ f, f ∈ L.present t → q f ∈ ws) {cs : List C} :
    (L.wholes q ws).BalancesOn (W.wholes q fs) cs t ↔ L.BalancesOn W cs t := by
  constructor
  · intro balance c listed
    have kept := balance c listed
    rw [Flow.wholes_taken distinct into, Flow.wholes_given distinct into] at kept
    exact kept
  · intro balance c listed
    show W.level (t + 1) c + (L.wholes q ws).taken t c = W.level t c + (L.wholes q ws).given t c
    rw [Flow.wholes_taken distinct into, Flow.wholes_given distinct into]
    exact balance c listed

/-- **Feeding passes, as an image.** A whole is fed by another at a step exactly where some member
of the first is fed there by some member of the second, the giver's whole listed: a sum of naturals
is positive exactly where a summand is. -/
theorem Flow.wholes_fedBy_iff {t : Nat} (into : ∀ f, f ∈ L.present t → q f ∈ ws) {d d' : D} :
    (L.wholes q ws).FedBy (W.wholes q fs) (d, t) (d', t) ↔
      ∃ f g, q f = d ∧ q g = d' ∧ L.FedBy W (f, t) (g, t) := by
  constructor
  · intro ⟨_, c, ⟨f, named, required⟩, _, gives⟩
    obtain ⟨g, present, positive⟩ := total_pos _ gives
    match decEq (q g) d' with
    | isTrue same =>
      rw [if_pos same] at positive
      exact ⟨f, g, named, same, rfl, c, required, present, positive⟩
    | isFalse other =>
      rw [if_neg other] at positive
      exact absurd positive (Nat.lt_irrefl 0)
  · intro ⟨f, g, named, named', _, c, required, present, gives⟩
    refine ⟨rfl, c, ⟨f, named, required⟩, named' ▸ into g present, ?_⟩
    exact total_pos_of_mem (q := fun g => if q g = d' then L.give t g c else 0) present
      (by show 0 < (if q g = d' then L.give t g c else 0); rw [if_pos named']; exact gives)

/-- **The listed wholes are closed under feeding in their own flow**: every giver there is a
listed whole. -/
theorem Flow.wholes_fedClosed : (L.wholes q ws).FedClosed (W.wholes q fs) (fun d => d ∈ ws) :=
  fun _ _ _ ⟨_, _, _, _, listed, _⟩ => listed

end Passing

/-! ## What does not pass -/

namespace NotPassing

/-- Two formations, each present at every step, giving one unit to the other's condition at step
zero and nothing to its own. -/
def exchange : Flow Bool Bool :=
  ⟨fun _ => [true, false], fun _ _ _ => 0, fun t f c => if t = 0 ∧ f ≠ c then 1 else 0⟩

/-- Each formation requires its own condition, which stands at one and of which it needs one unit;
it needs nothing of the other's. -/
def web : Web Bool Bool :=
  ⟨fun _ _ => 1, fun _ _ => True, fun _ f c => c = f, fun _ f c => if c = f then 1 else 0,
    fun _ _ _ => True⟩

/-- Two formations sharing one condition, which stands at one: each requires it and needs one unit
of it, and each is active. -/
def shared : Web Bool Unit :=
  ⟨fun _ _ => 1, fun _ _ => True, fun _ _ _ => True, fun _ _ _ => 1, fun _ _ _ => True⟩

end NotPassing

open NotPassing in
/-- **A whole can feed itself where no member does.** Two formations each give to the other's
condition at step zero and neither to its own: neither is fed by itself at any step, and the whole
they make is fed by itself at step zero. So a premise that no member gives to its own condition
does not pass to the whole. -/
theorem exchange_feeds_whole_itself :
    (∀ f, ¬ exchange.FedFrom web f f) ∧
      (exchange.wholes (fun _ => ()) [()]).FedBy (web.wholes (fun _ => ()) [true, false])
        ((), 0) ((), 0) := by
  refine ⟨fun f ⟨t, _, c, required, _, gives⟩ => ?_, ?_⟩
  · change c = f at required
    subst required
    change 0 < (if t = 0 ∧ c ≠ c then 1 else 0) at gives
    rw [if_neg (fun both => both.2 rfl)] at gives
    exact Nat.lt_irrefl 0 gives
  · refine (Flow.wholes_fedBy_iff (fun _ _ => .head _)).mpr ⟨false, true, rfl, rfl, rfl, false, rfl,
      .head _, ?_⟩
    show 0 < (if 0 = 0 ∧ true ≠ false then 1 else 0)
    rw [if_pos ⟨rfl, fun same => Bool.noConfusion same⟩]
    exact Nat.zero_lt_one

open NotPassing in
/-- **Support does not pass.** Two formations share one condition standing at one, and each needs
one unit of it: each is supported. The whole they make is active and needs two units, so it is not
supported, and a premise that activity needs support (`Web.Dependent`) does not pass to the whole.
The whole's need is read as its listed members' summed need (`Web.wholes`). -/
theorem support_does_not_pass :
    (∀ t f, shared.Supported t f) ∧ (shared.wholes (fun _ => ()) [true, false]).active 0 () ∧
      ¬ (shared.wholes (fun _ => ()) [true, false]).Supported 0 () := by
  refine ⟨fun _ _ _ _ => Nat.le_refl 1, ⟨true, rfl, trivial⟩, fun supported => ?_⟩
  have needs := supported () ⟨true, rfl, trivial⟩
  change total [true, false] (fun f => if () = () then 1 else 0) ≤ 1 at needs
  rw [if_pos rfl] at needs
  exact Nat.lt_irrefl 1 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) needs)

end Becoming
