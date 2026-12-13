import LastSafeLanding

/-!
What survives a change of question after mooring?
A route lists the destination of each usable recruit delivered, at most once.
The encounter law at every site is the same `recruits` as in LandedCatch.
A list of sites specifies a question, never the domain on which deliveries act.
-/

namespace AfterLanding

open Dao.Core.Arithmetic Dao.Core.Unfolding Dao.Core.LandedCatch LastSafeLanding
open Dao.Core.LandedCatch.State Dao.Core.LandedCatch.Act

variable {I : Type} [DecidableEq I]

def arrivals (x : I) : List I → Nat
  | [] => 0
  | y :: ys => if x = y then arrivals x ys + 1 else arrivals x ys

def Meets (stock : I → Nat) (route sites : List I) : Prop :=
  ∀ x, x ∈ sites → recruits (stock x + arrivals x route) = 1

def Possible (stock : I → Nat) (available : Nat) (sites : List I) : Prop :=
  ∃ route, route.length ≤ available ∧ Meets stock route sites

private theorem addAtMostOne (x : I) (route : List I) :
    ∀ sites : List I, Distinct sites →
    total sites (fun i => arrivals i (x :: route)) ≤ total sites (fun i => arrivals i route) + 1
  | [], _ => Nat.zero_le _
  | i :: is, nd => by
    change arrivals i (x :: route) + _ ≤ arrivals i route + total is _ + 1
    by_cases e : i = x
    · subst i
      have rest : total is (fun j => arrivals j (x :: route)) = total is (fun j => arrivals j route) :=
        totalCongrOn fun j hj => if_neg (show j ≠ x from fun eq => nd.1 (eq ▸ hj))
      rw [rest, arrivals, if_pos rfl, Nat.succ_add]
      exact Nat.le_refl _
    · rw [arrivals, if_neg e]
      exact Nat.add_le_add_left (addAtMostOne x route is nd.2) _

private theorem countedOnce (sites : List I) (nd : Distinct sites) :
    ∀ route : List I, total sites (fun i => arrivals i route) ≤ route.length
  | [] => Nat.le_of_eq (totalZero sites)
  | x :: route => Nat.le_trans (addAtMostOne x route sites nd)
      (Nat.succ_le_succ (countedOnce sites nd route))

private theorem supply (x : I) (route : List I) :
    ∀ n : Nat, ∃ more : List I, more.length = n + route.length ∧
      n ≤ arrivals x more ∧ ∀ y, arrivals y route ≤ arrivals y more
  | 0 => ⟨route, (Nat.zero_add _).symm, Nat.zero_le _, fun _ => Nat.le_refl _⟩
  | n + 1 => by
    obtain ⟨more, len, here, keep⟩ := supply x route n
    refine ⟨x :: more, (congrArg Nat.succ len).trans (Nat.succ_add _ _).symm, ?_, ?_⟩
    · rw [arrivals, if_pos rfl]
      exact Nat.succ_le_succ here
    · intro y
      by_cases e : y = x
      · rw [arrivals, if_pos e]
        exact Nat.le_succ_of_le (keep y)
      · rw [arrivals, if_neg e]
        exact keep y

private theorem construct (stock : I → Nat) :
    ∀ sites : List I, ∃ route : List I,
      route.length = total sites (fun x => 2 - stock x) ∧ Meets stock route sites
  | [] => ⟨[], rfl, fun _ h => nomatch h⟩
  | x :: xs => by
    obtain ⟨route, len, ok⟩ := construct stock xs
    obtain ⟨more, size, here, keep⟩ := supply x route (2 - stock x)
    refine ⟨more, size.trans (congrArg (Nat.add _) len), ?_⟩
    intro i m
    apply (healthyIffRecruiting (fishing (stock i + arrivals i more) 0)).mp
    rcases memConsIff.mp m with rfl | left
    · exact Nat.le_trans (leAddSubSelfNat 2 _) (Nat.add_le_add_left here _)
    · have pair : 2 ≤ stock i + arrivals i route :=
        (healthyIffRecruiting (fishing _ 0)).mpr (ok i left)
      exact Nat.le_trans pair (Nat.add_le_add_left (keep i) _)

/-- Exact cost of simultaneous recruitment. Counting the same site twice would overcharge it. -/
theorem possibleIff (stock : I → Nat) (available : Nat) (sites : List I) (nd : Distinct sites) :
    Possible stock available sites ↔ total sites (fun x => 2 - stock x) ≤ available := by
  constructor
  · rintro ⟨route, cap, ok⟩
    refine Nat.le_trans (totalLe sites ?_) (Nat.le_trans (countedOnce sites nd route) cap)
    intro x m
    exact subLeOfLeAdd ((healthyIffRecruiting (fishing _ 0)).mpr (ok x m))
  · intro bound
    obtain ⟨route, len, ok⟩ := construct stock sites
    exact ⟨route, Nat.le_trans (Nat.le_of_eq len) bound, ok⟩

/-- Just after mooring, only the original location has stock in this special case. -/
def initial (home : I) (r : Nat) (x : I) := if x = home then r else 0

private theorem splitCost (r c k : Nat) :
    2 - r + c ≤ k ↔ c ≤ k ∧ c + 2 ≤ k + r := by
  constructor
  · intro enough
    refine ⟨leOfAddLeLeft enough, ?_⟩
    have a := Nat.add_le_add_left (leSubAddNat 2 r) c
    rw [← Nat.add_assoc, Nat.add_comm c (2 - r)] at a
    exact Nat.le_trans a (Nat.add_le_add_right enough r)
  · rintro ⟨room, full⟩
    have step : 2 ≤ r + (k - c) := by
      apply leOfAddLeAddLeft (k := c)
      rw [Nat.add_comm r, ← Nat.add_assoc, addSubOfLe room]
      exact full
    rw [Nat.add_comm (2 - r)]
    exact addLeOfLeSub room (subLeOfLeAdd step)

/-- With transport of any of the landed catch, simultaneously producing at the origin
and m distinct empty places requires two deliverable units per new place, and enough
initial stock to cover those pairs plus the three needed for closing and the first pair. -/
theorem windowIff {H B r k : Nat} (pos : 0 < B)
    (path : Reach (plant H) (fishing B 0) (moored r k))
    (home : I) (others : List I) (nd : Distinct (home :: others)) :
    Possible (initial home r) k (home :: others) ↔
    others.length + others.length ≤ k ∧ others.length + others.length + 3 ≤ B := by
  have ledgerEq : k + (r + 1) = B := (plantAudit pos path).1
  have empty : total others (fun i => 2 - initial home r i) = others.length + others.length := by
    have eq : total others (fun i => 2 - initial home r i) =
        total others (fun _ => 1 + 1) := by
      apply totalCongrOn
      intro x hx
      have ne : x ≠ home := fun e => nd.1 (e ▸ hx)
      rw [initial, if_neg ne]
    exact eq.trans ((totalAdd (fun _ => 1) (fun _ => 1) others).trans
      (addCongr (totalOnes others) (totalOnes others)))
  apply (possibleIff _ _ _ nd).trans
  change 2 - initial home r home + total others _ ≤ k ↔ _
  rw [empty, initial, if_pos rfl, ← ledgerEq]
  exact (splitCost _ _ _).trans
    ⟨fun h => ⟨h.1, Nat.succ_le_succ h.2⟩, fun h => ⟨h.1, Nat.le_of_succ_le_succ h.2⟩⟩

/-- If the question asks only for a new location, the final stock at the origin
does not enter the test. -/
theorem elsewhereIff {home next : I} (ne : next ≠ home) (r k : Nat) :
    Possible (initial home r) k [next] ↔ 2 ≤ k := by
  apply (possibleIff (initial home r) k [next] ⟨notMemNil, trivial⟩).trans
  change 2 - initial home r next + 0 ≤ k ↔ _
  rw [initial, if_neg ne]

/-- No choice of when to moor in the small lake can provide for both. -/
theorem neverBoth {home next : I} (ne : next ≠ home) {r k : Nat}
    (path : Reach (plant 4) (fishing 4 0) (moored r k)) :
    ¬ Possible (initial home r) k [home, next] := by
  have nd : Distinct [home, next] :=
    ⟨fun h => ne (memSingletonIff.mp h).symm, notMemNil, trivial⟩
  intro can
  exact Nat.not_succ_le_self 4 ((windowIff (by decide) path home [next] nd).mp can).2

/-- Two stops along the same haul history. The second haul closes the original
promise, and first makes a pair deliverable to a previously empty location. -/
theorem crossing {home next : I} (ne : next ≠ home) :
    Reach (plant 4) (fishing 4 0) (moored 2 1) ∧
    CanFinish 4 (fishing 3 1) ∧ ¬ Possible (initial home 2) 1 [next] ∧
    Reach (plant 4) (fishing 4 0) (moored 1 2) ∧
    ¬ CanFinish 4 (fishing 2 2) ∧ Possible (initial home 1) 2 [next] ∧
    Possible (initial home 1) 2 [home] ∧ ¬ Possible (initial home 1) 2 [home, next] := by
  obtain ⟨first, safe, edge, _, lost, _⟩ := beforePeak
  have atOne : Reach (plant 4) (fishing 4 0) (fishing 3 1) :=
    Reach.map (P := fleet 4 raw) (Q := plant 4) (f := id) (fun _ _ _ step => ⟨raw, step⟩) first
  have atTwo : Reach (plant 4) (fishing 4 0) (fishing 2 2) :=
    atOne.trans (Reach.ofStep (a := haul) ⟨raw, edge⟩)
  have second : Reach (plant 4) (fishing 4 0) (moored 1 2) :=
    atTwo.trans (Reach.ofStep (a := close) ⟨fun _ => false, .tieUp 1 2 (.inl rfl)⟩)
  refine ⟨atOne.trans (Reach.ofStep (a := close) ⟨fun _ => false, .tieUp 2 1 (.inl rfl)⟩),
    safe, fun p => Nat.not_succ_le_self 1 ((elsewhereIff ne 2 1).mp p), second, lost,
    (elsewhereIff ne 1 2).mpr (Nat.le_refl _), ?_, neverBoth ne second⟩
  apply (possibleIff (initial home 1) 2 [home] ⟨notMemNil, trivial⟩).mpr
  change 2 - initial home 1 home + 0 ≤ 2
  rw [initial, if_pos rfl]
  exact Nat.le_succ 1

/-- The first haul after delivery actually produces a recruit at its destination.
This is another application of the same local rule, with a fresh open season. -/
theorem canStartIff (stock : I → Nat) (route : List I) (x : I) :
    (∃ t, Step 1 raw (fishing (stock x + arrivals x route) 0) haul t ∧ catchCount t = 1) ↔
    recruits (stock x + arrivals x route) = 1 := by
  constructor
  · rintro ⟨t, step, _⟩
    exact (actualLanding step).2.1
  · intro birth
    have pair : 2 ≤ stock x + arrivals x route :=
      (healthyIffRecruiting (fishing _ 0)).mpr birth
    obtain ⟨s, eq⟩ := existsAddOfLe pair
    rw [eq]
    exact ⟨_, .land s 0 (Nat.le_refl 1) rfl, rfl⟩

/-- Both routes move two recruits out of site 0. One brings two together. The
other leaves one at each site. Even the truth of "any site produces" changes. -/
theorem sameExport {r : Nat} (path : Reach (plant 4) (fishing 4 0) (moored r 2)) :
    let stock := initial (0 : Nat) r
    (∃ t, Step 1 raw (fishing (stock 1 + arrivals 1 [1,1]) 0) haul t ∧ catchCount t = 1) ∧
    ∀ x, recruits (stock x + arrivals x [1,2]) = 0 := by
  have book : 2 + (r + 1) = 2 + (1 + 1) := (plantAudit (by decide) path).1
  have left : r = 1 := Nat.succ.inj (addLeftCancel book)
  subst r
  intro stock
  refine ⟨(canStartIff stock [1,1] 1).mpr rfl, ?_⟩
  intro x
  match x with
  | 0 | 1 | 2 | _+3 => rfl

/-- At the original site use the actual mooring stock. Other locations keep
their pre-delivery stock. The stopping rule must preserve a pair at every step. -/
def SafeDelivery (H B k : Nat) (stock : I → Nat) (home : I) (others : List I) : Prop :=
  ∃ ask, SafeYield H B ask k ∧ ∃ r, Reach (fleet H ask) (fishing B 0) (moored r k) ∧
    Possible (fun x => if x = home then r else stock x) k (home :: others)

/-- Exact range of catches. At the original site a pair must remain throughout.
At each other site the question is whether a pair is present on delivery. -/
theorem safeSupplyAtIff (H B k : Nat) (stock : I → Nat) (home : I) (others : List I)
    (nd : Distinct (home :: others)) :
    SafeDelivery H B k stock home others ↔
    total others (fun x => 2 - stock x) ≤ k ∧ k ≤ H ∧ k + 3 ≤ B := by
  have cost (r : Nat) (reserve : 2 ≤ r) :
      Possible (fun x => if x = home then r else stock x) k (home :: others) ↔
      total others (fun x => 2 - stock x) ≤ k := by
    apply (possibleIff _ _ _ nd).trans
    have rest : total others (fun x => 2 - (if x = home then r else stock x)) =
        total others (fun x => 2 - stock x) := by
      apply totalCongrOn
      intro x hx
      have ne : x ≠ home := fun e => nd.1 (e ▸ hx)
      rw [if_neg ne]
    rw [total, if_pos rfl, subEqZeroOfLe reserve, Nat.zero_add, rest]
  constructor
  · rintro ⟨ask, safe, r, path, ok⟩
    exact ⟨(cost r (safe.2 _ path)).mp ok, safeBound safe⟩
  · rintro ⟨need, season, room⟩
    obtain ⟨s, eq⟩ := existsAddOfLe room
    rw [← Nat.add_assoc, Nat.add_comm s k, Nat.add_assoc] at eq
    have safe : SafeYield H B (cutoff k) k := by
      rw [eq]
      exact safeStop (r := s+2) season (Nat.le_add_left 2 s) (fun _ h => if_pos h)
        (.inl (if_neg (Nat.lt_irrefl k)))
    obtain ⟨r, path⟩ := safe.1
    exact ⟨cutoff k, safe, r, path, (cost r (safe.2 _ path)).mpr need⟩

/-- Stopping at the exact shortage works whenever any stopping rule can. -/
theorem safeSupplyIff (H B : Nat) (stock : I → Nat) (home : I) (others : List I)
    (nd : Distinct (home :: others)) :
    (∃ k, SafeDelivery H B k stock home others) ↔
    let d := total others (fun x => 2 - stock x)
    d ≤ H ∧ d + 3 ≤ B := by
  let d := total others (fun x => 2 - stock x)
  constructor
  · rintro ⟨k, ok⟩
    obtain ⟨need, cap, room⟩ := (safeSupplyAtIff _ _ _ _ _ _ nd).mp ok
    exact ⟨Nat.le_trans need cap, Nat.le_trans (Nat.add_le_add_right need 3) room⟩
  · exact fun fits => ⟨d, (safeSupplyAtIff _ _ _ _ _ _ nd).mpr ⟨Nat.le_refl d, fits⟩⟩

/-- The small lake can meet both requirements exactly when the recipient already
has at least one breeder. If there are already two, no haul is needed. -/
theorem waitingIff (stock : I → Nat) {home x : I} (ne : x ≠ home) :
    (∃ k, SafeDelivery 4 4 k stock home [x]) ↔ 1 ≤ stock x := by
  have nd : Distinct [home, x] :=
    ⟨fun h => ne (memSingletonIff.mp h).symm, notMemNil, trivial⟩
  apply (safeSupplyIff 4 4 stock home [x] nd).trans
  change (2 - stock x ≤ 4 ∧ 2 - stock x + 3 ≤ 4) ↔ 1 ≤ stock x
  constructor
  · intro h
    have enough : 2 - stock x ≤ 1 := leOfAddLeAddRight 3 h.2
    have pair := Nat.le_trans (leAddSubSelfNat 2 (stock x)) (Nat.add_le_add_left enough _)
    exact Nat.le_of_succ_le_succ pair
  · intro h
    have enough : 2 - stock x ≤ 1 := subLeOfLeAdd (Nat.succ_le_succ h)
    exact ⟨Nat.le_trans enough (by decide), Nat.add_le_add_right enough 3⟩

#print axioms safeSupplyAtIff
#print axioms safeSupplyIff
#print axioms waitingIff
#print axioms possibleIff
#print axioms windowIff
#print axioms elsewhereIff
#print axioms neverBoth
#print axioms crossing
#print axioms canStartIff
#print axioms sameExport
end AfterLanding
