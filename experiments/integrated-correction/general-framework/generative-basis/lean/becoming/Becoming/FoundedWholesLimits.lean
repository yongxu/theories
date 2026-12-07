import Becoming.FoundedWholesEnding
import Becoming.FoundedWholesCases

/-!
# Which premises distinguish a feeding link, a founding and a shared ending?

* A resident can export and cover its own uptake without receiving a return
  (`OneWay.unreturned`). Even two-way feeding throughout a stretch can leave both residents covering
  themselves (`Linked.not_depending`). A new requirement alone can create a crossing with an
  unchanged donor and a still-closed opposite fibre (`MovedIn.one_link`).
* Parts can live as one on every positive window before a switch and then meet different ends.
  One of them resumes covering its own uptake (`FallsBack.outlasts`). With a pause and revival the
  course is active at its stock deadline 2 with stock 1, then reaches stock zero at 3
  (`Paused.quiet_needed`).
* In `Shrinking.founded_while_losing_stock` the pair lives as one on [1,3), with joint stocks
  6, 5 and 4. Only the true label is active at the later endpoint 3.
* `overshoot_ends_at_the_bound` applies the chain theorem to the core Overshoot course. From step
  one, its sole successor is still active and has stock one. Its deadline is step two.
* `seed_restoration_and_silence` applies the first-exit theorem to the core seed. Its first rise
  receives an outside gift when the seed is the insider. Taking the sole donor as insider violates
  the silence premise.

The attained deadline is for one link. The seed's rise concerns restoration of a level and supplies
no example of a new requirement. No axiom.
-/

namespace Becoming.FoundedWholes

local instance instDecidableMemFoundedWholesLimits [DecidableEq α] (a : α) (xs : List α) : Decidable (a ∈ xs) := decideMem a xs

variable {F C : Type}

abbrev soundCourse (L : Flow F C) (W : Web F C) : Prop :=
  L.Balances W ∧ L.Acting W ∧ L.Taking W ∧ W.Dependent

namespace OneWay
def flow : Flow Bool Bool :=
  ⟨fun _ => pairs, fun _ x z => if z = x then 1 else 0,
    fun _ x z => if x = true ∨ z = false then 1 else 0⟩
def web : Web Bool Bool :=
  ⟨fun t z => if z = false then 1 + t else 1, fun _ _ => True,
    fun _ x z => z = x, fun _ _ _ => 1, fun _ x z => z = x⟩

/-- On the balanced one-way course with acting, taking and dependence, the true part uses and
covers its own condition, exports one unit, receives zero back and meets the stock bound. There is
a forward feeding with no reverse reach and its two gifts exceed its own uptake. -/
theorem unreturned :
    soundCourse flow web ∧ flow.UsedBy web id true [true] 0 ∧
    web.stock [true] 0 < web.stock [true] 1 + 1 ∧
    (∀ t, flow.givenBy id true [false] t = 1 ∧ flow.givenAcross id true [true] t = 0 ∧
      flow.givenBy id true [true] t = flow.takenOwn id true [true] t) ∧
    flow.FedBy web (false, 0) (true, 0) ∧ ¬ flow.WithinFeeding web true false ∧
    ¬ (flow.givenBy id true [true] 0 + flow.givenBy id true [false] 0 ≤ flow.takenOwn id true [true] 0) := by
  refine ⟨⟨?_, fun _ _ _ _ _ => trivial, ?_, ?_⟩, ?_, Nat.lt_succ_self _, fun _ => ⟨rfl, rfl, rfl⟩,
    ⟨rfl, false, rfl, .head _, Nat.zero_lt_one⟩, ?_, by decide⟩
  · intro t z; cases z <;> rfl
  · intro t x z _ take
    cases x <;> cases z <;> first | exact ⟨trivial, rfl⟩ | exact (Nat.lt_irrefl 0 take).elim
  · intro t _ _ z _; cases z <;> first | exact Nat.le_refl 1 | exact Nat.le_add_right 1 t
  · exact ⟨fun z hz => ⟨true, rfl, trivial, ListTests.mem_singleton_iff.mp hz⟩, true, rfl, trivial, .head _, Nat.zero_lt_one⟩
  · intro path
    apply Bool.noConfusion (path (fun x => x = true) ?_ rfl)
    rintro x y rfl ⟨t, _, z, req, _, gift⟩
    change z = true at req
    subst z
    cases y with
    | false => exact (Nat.lt_irrefl 0 gift).elim
    | true => rfl
end OneWay

namespace Linked
def flow : Flow Bool Bool :=
  ⟨fun _ => pairs, fun _ x z => if z = x then 1 else 0, fun _ _ _ => 1⟩
def web : Web Bool Bool :=
  ⟨fun t _ => 1 + t, fun _ _ => True, fun _ x z => z = x, fun _ _ _ => 1,
    fun _ x z => z = x⟩

/-- The balanced two-label course with acting, taking and dependence is closed and connected in
every positive window, and each label receives from the other at every step. Neither label depends
across on any window because resident giving covers resident uptake. -/
theorem not_depending :
    soundCourse flow web ∧ (∀ t, flow.FedClosedAt web (fun x => x ∈ pairs) t) ∧
    (∀ T n, 0 < n → OneOn pairs (flow.PartFedByOn web id (fun t => t ∈ steps T n))) ∧
    (∀ t x, flow.FedBy web (x, t) (!x, t)) ∧
    (∀ T n x, ¬ flow.DependsAcross web id x [x] T n) := by
  have link (t : Nat) (x : Bool) : flow.FedBy web (x, t) (!x, t) :=
    ⟨rfl, x, rfl, ListTests.mem_bools _, Nat.zero_lt_one⟩
  refine ⟨⟨fun _ _ => ?_, fun _ _ _ _ _ => trivial, ?_, fun t _ _ _ _ => Nat.le_add_right 1 t⟩,
    fun _ _ g _ _ => ListTests.mem_bools g, ?_, link, ?_⟩
  · rename_i t z
    cases z <;> rfl
  · intro _ x z _ take
    cases x <;> cases z <;> first | exact ⟨trivial, rfl⟩ | exact (Nat.lt_irrefl 0 take).elim
  · intro T n pos x hx y hy
    have mem : T ∈ steps T n := steps_of_within (Nat.le_refl _) (Nat.lt_add_of_pos_right pos)
    cases x <;> cases y
    all_goals first | exact «所闭之自反» _ _ | exact «缘在所闭» ⟨hx, hy, _, _, rfl, ⟨T, mem, link T _⟩, rfl⟩
  · intro T n x dep
    cases n with
    | zero => exact Nat.lt_irrefl _ dep.beyond
    | succ k => have h := dep.short T (.head _); cases x <;> exact Nat.lt_irrefl 1 h
end Linked

namespace FallsBack
private def solo (x z : Bool) : Nat := if x = true ∧ z = true then 1 else 0

def flow (e : Nat) : Flow Bool Bool :=
  ⟨fun _ => pairs,
   fun t => if t < e then (fun x z => if z = x then 2 else 0)
     else solo,
   fun t => if t < e then (fun _ _ => 1) else solo⟩
def web (e : Nat) : Web Bool Bool :=
  ⟨fun _ _ => 2, fun t x => x = true ∨ t < e, fun _ x z => z = x,
    fun _ _ _ => 2, fun _ x z => z = x⟩

/-- Before a positive switch e, the balanced, acting, taking, dependent course lives as one on
every nonempty window ending by e. From e the false part is inactive and true remains active and
supported, taking and returning one unit with stock two. False was initially active. -/
theorem outlasts (e : Nat) (pos : 0 < e) :
    soundCourse (flow e) (web e) ∧
    (∀ T n, 0 < n → T + n ≤ e → (flow e).LiveAsOne (web e) id pairs oneCond T n) ∧
    (∀ t, e ≤ t → ¬ (web e).active t false ∧ (web e).active t true ∧
      true ∈ (flow e).present t ∧ (flow e).take t true true = 1 ∧ (web e).Supported t true ∧
      (web e).stock [true] t = 2 ∧
      (flow e).givenBy id true [true] t = (flow e).uptake [true] t) ∧
    (web e).active 0 false := by
  let preTake := fun x z : Bool => if z = x then 2 else 0
  have early t (h : t < e) : (flow e).take t = preTake ∧ (flow e).give t = (fun _ _ => 1) :=
    ⟨if_pos h, if_pos h⟩
  have late t (h : e ≤ t) : (flow e).take t = solo ∧ (flow e).give t = solo :=
    ⟨if_neg (Nat.not_lt_of_ge h), if_neg (Nat.not_lt_of_ge h)⟩
  have bal : (flow e).Balances (web e) := by
    intro t z
    change 2 + total pairs (fun x => (flow e).take t x z) = 2 + total pairs (fun x => (flow e).give t x z)
    rcases Nat.lt_or_ge t e with h | h
    · rw [(early t h).1, (early t h).2]; cases z <;> rfl
    · rw [(late t h).1, (late t h).2]
  refine ⟨⟨bal, ?_, ?_, fun _ _ _ _ _ => Nat.le_refl 2⟩, ?_, ?_, Or.inr pos⟩
  · intro t x z _ gift
    rcases Nat.lt_or_ge t e with h | h
    · exact .inr h
    · rw [(late t h).2] at gift
      cases x <;> cases z <;> first | exact .inl rfl | exact (Nat.lt_irrefl 0 gift).elim
  · intro t x z _ take
    rcases Nat.lt_or_ge t e with h | h
    · rw [(early t h).1] at take
      cases x <;> cases z <;> first | exact ⟨.inr h, rfl⟩ | exact (Nat.lt_irrefl 0 take).elim
    · rw [(late t h).1] at take
      cases x <;> cases z <;> first | exact ⟨.inl rfl, rfl⟩ | exact (Nat.lt_irrefl 0 take).elim
  · intro T n hn ends
    have dep (p : Bool) : (flow e).DependsAcross (web e) id p [p] T n := by
      refine ⟨?_, fun t _ => bal.on _ t, ?_, Nat.lt_add_of_pos_right hn⟩
      · intro t ht
        have h := Nat.lt_of_lt_of_le (between_of_mem_steps ht).2 ends
        refine ⟨fun z hz => ⟨p, rfl, .inr h, ListTests.mem_singleton_iff.mp hz⟩, p, rfl, .inr h, ListTests.mem_bools _, ?_⟩
        rw [(early t h).1]; cases p <;> exact Nat.succ_pos 1
      · intro t ht
        have h := Nat.lt_of_lt_of_le (between_of_mem_steps ht).2 ends
        unfold Flow.givenBy Flow.takenOwn
        rw [(early t h).1, (early t h).2]
        cases p <;> exact Nat.lt_succ_self 1
    exact liveAsOne_of_two (fun _ _ _ g _ _ => ListTests.mem_bools g) (dep true) (dep false)
  · intro t h
    refine ⟨fun active => active.elim (fun no => Bool.noConfusion no) (Nat.not_lt_of_ge h), .inl rfl,
      .head _, ?_, fun _ _ => Nat.le_refl 2, rfl, ?_⟩
    · rw [(late t h).1]; rfl
    · unfold Flow.givenBy Flow.uptake Flow.taken
      rw [(late t h).1, (late t h).2]
      rfl
end FallsBack

namespace Shrinking
private def unitAt (x z : Bool) : Nat := if z = x then 1 else 0
private def solo (x z : Bool) : Nat := if x = true then unitAt x z else 0

def flow : Flow Bool Bool :=
  ⟨fun _ => pairs,
    fun t => match t with | 0 | 1 | 2 => unitAt | _ + 3 => solo,
    fun t => match t with
      | 0 => unitAt
      | 1 => fun x z => if x = false ∧ z = true then 1 else 0
      | 2 => fun x z => if x = true ∧ z = false then 1 else 0
      | _ + 3 => solo⟩
def web : Web Bool Bool :=
  ⟨fun t z => match t with | 0 | 1 => 3 | 2 => if z then 3 else 2 | _ + 3 => 2,
    fun t x => match t with | 0 | 1 | 2 => True | _ + 3 => x = true,
    fun _ x z => z = x, fun _ _ _ => 1, fun _ x z => z = x⟩

/-- Separate self-renewal on [0,1) founds a pair on [1,3). The joint stock runs 6, 5, 4,
with a strict overall deficit at both later steps. Only true continues from time 3. -/
theorem founded_while_losing_stock :
    soundCourse flow web ∧ flow.FoundedAcross web id pairs oneCond 0 1 1 2 ∧
    web.stock pairs 1 = 6 ∧ web.stock pairs 2 = 5 ∧ web.stock pairs 3 = 4 ∧
    (∀ t, t ∈ steps 1 2 → flow.replenishment pairs t < flow.uptake pairs t) ∧
    (∀ t, 3 ≤ t → web.active t true ∧ ¬ web.active t false) := by
  have bal : flow.Balances web := by
    rintro (_ | _ | _ | t) z <;> cases z <;> rfl
  have useAt (t : Nat) (active : ∀ x, web.active t x) (unit : flow.take t = unitAt)
      (x : Bool) : flow.UsedBy web id x [x] t := by
    refine ⟨fun z hz => ⟨x, rfl, active _, ListTests.mem_singleton_iff.mp hz⟩,
      x, rfl, active _, ListTests.mem_bools x, ?_⟩
    rw [unit]; cases x <;> exact Nat.zero_lt_one
  have old : flow.LastsApart web id pairs oneCond 0 1 := by
    refine ⟨?_, ?_, fun _ _ t _ => bal.on _ t, fun x _ => by cases x <;> decide⟩
    · rintro p _ t ht x g hx ⟨_, z, req, _, gift⟩
      obtain rfl : t = 0 := ListTests.mem_singleton_iff.mp ht
      change z = x at req
      subst z
      cases x <;> cases g <;> first | exact hx | exact (Nat.lt_irrefl 0 gift).elim
    · intro x _ t ht
      obtain rfl : t = 0 := ListTests.mem_singleton_iff.mp ht
      exact useAt 0 (fun _ => trivial) rfl x
  have dates {t : Nat} (h : t ∈ steps 1 2) : t = 1 ∨ t = 2 :=
    (mem_cons_cases h).elim Or.inl (fun m => Or.inr (ListTests.mem_singleton_iff.mp m))
  have later (x : Bool) : flow.DependsAcross web id x [x] 1 2 := by
    refine ⟨?_, fun t _ => bal.on _ t, ?_, by cases x <;> decide⟩
    · intro t ht
      rcases dates ht with rfl | rfl
      · exact useAt 1 (fun _ => trivial) rfl x
      · exact useAt 2 (fun _ => trivial) rfl x
    · intro t ht
      rcases dates ht with rfl | rfl <;> cases x <;> exact Nat.zero_lt_one
  refine ⟨⟨bal, ?_, ?_, ?_⟩, ⟨Nat.le_refl _, old,
    liveAsOne_of_two (fun _ _ _ g _ _ => ListTests.mem_bools g) (later true) (later false)⟩,
    rfl, rfl, rfl, ?_, ?_⟩
  · rintro (_ | _ | _ | t) x z _ gift <;> cases x <;> cases z
    all_goals first | trivial | exact (Nat.lt_irrefl 0 gift).elim
  · rintro (_ | _ | _ | t) x z _ take <;> cases x <;> cases z
    all_goals first | exact ⟨trivial, rfl⟩ | exact ⟨rfl, rfl⟩ | exact (Nat.lt_irrefl 0 take).elim
  · rintro (_ | _ | _ | t) _ _ z _ <;> cases z <;> first | exact (by decide : 1 ≤ 3) | exact (by decide : 1 ≤ 2)
  · intro t ht
    rcases dates ht with rfl | rfl <;> exact Nat.lt_succ_self 1
  · intro t late
    obtain ⟨j, eq⟩ := le_dest late
    rw [eq, Nat.add_comm 3 j]
    exact ⟨rfl, Bool.noConfusion⟩
end Shrinking

namespace Paused
def level : Nat → Nat
  | 0 => 2
  | 1 => 1
  | 2 => 1
  | _ + 3 => 0
def flow : Flow Unit Unit :=
  ⟨fun _ => [()], fun t _ _ => match t with | 0 => 1 | 1 => 0 | 2 => 1 | _ + 3 => 0, fun _ _ _ => 0⟩
def web : Web Unit Unit :=
  ⟨fun t _ => level t, fun t _ => t = 0 ∨ t = 2, fun _ _ _ => True,
    fun _ _ _ => 1, fun _ _ _ => True⟩

/-- The balanced, acting, taking, dependent course has strict deficit whenever active and initial
stock two. It is inactive at one and active again at its stock deadline two. -/
theorem quiet_needed :
    soundCourse flow web ∧
    (∀ t, web.active t () → flow.replenishment [()] t < flow.uptake [()] t) ∧
    ¬ web.active 1 () ∧ web.active 2 () ∧ web.stock [()] 0 = 2 ∧
    ¬ (∀ t, 0 + web.stock [()] 0 ≤ t → ¬ web.active t ()) := by
  have act (t : Nat) (live : web.active t ()) : t = 0 ∨ t = 2 := live
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, (by decide : ¬ (1 = 0 ∨ 1 = 2)), Or.inr rfl, rfl, fun endAt => endAt 2 (Nat.le_refl _) (.inr rfl)⟩
  · rintro (_ | _ | _ | t) ⟨⟩ <;> rfl
  · intro _ _ _ _ pos
    exact (Nat.lt_irrefl 0 pos).elim
  · rintro (_ | _ | _ | t) ⟨⟩ ⟨⟩ _ pos
    all_goals first | exact ⟨.inl rfl, trivial⟩ | exact ⟨.inr rfl, trivial⟩ | exact (Nat.lt_irrefl 0 pos).elim
  · rintro t ⟨⟩ live ⟨⟩ _
    rcases act t live with rfl | rfl <;> first | exact Nat.le_refl 1 | exact (by decide : 1 ≤ 2)
  · intro t live
    rcases act t live with rfl | rfl <;> exact Nat.zero_lt_one
end Paused

/-- The core Overshoot course meets the chain premises from step one, when true is still active.
Its one-link deadline is two, and both parts are inactive from their respective deadlines. -/
theorem overshoot_ends_at_the_bound :
    let chain := fun k : Nat => if k = 0 then false else true
    let st := fun t x => Overshoot.web.stock (oneCond x) t
    soundCourse Overshoot.flow Overshoot.web ∧ Overshoot.web.active 1 true ∧
    Web.chainEnd st chain 1 1 = 2 ∧
    ∀ k, k ≤ 1 → ∀ t, Web.chainEnd st chain 1 k ≤ t → ¬ PartActive Overshoot.web id (chain k) t := by
  let chain := fun k : Nat => if k = 0 then false else true
  have ended (t : Nat) (ht : 1 ≤ t) : ¬ PartActive Overshoot.web id false t := by
    rintro ⟨x, eq, live⟩
    change x = false at eq
    subst x
    rcases t with _ | _ | t
    · exact Nat.not_succ_le_zero _ ht
    · exact live
    · exact live
  have gone (t : Nat) (ht : 2 ≤ t) : ¬ PartActive Overshoot.web id true t := by
    rintro ⟨x, eq, live⟩
    change x = true at eq
    subst x
    rcases t with _ | _ | t
    · exact Nat.not_succ_le_zero _ ht
    · exact Nat.not_succ_le_self 1 ht
    · exact live
  refine ⟨⟨Overshoot.balances, Overshoot.acting, Overshoot.taking, Overshoot.dependent⟩, trivial, rfl, ?_⟩
  apply ends_along_chain (chain := chain) (own := oneCond) Overshoot.acting
    (fun k t _ _ => Overshoot.balances.on _ t) _ _ _ ended
  · intro k t hk start live
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
    rcases Nat.lt_or_ge t 2 with early | late
    · obtain rfl : t = 1 := Nat.le_antisymm (Nat.le_of_lt_succ early) start
      exact Nat.zero_lt_one
    · exact (gone t late live).elim
  · intro k t g _ hk _ _ _ _
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
    cases g
    · exact .inr rfl
    · exact .inl rfl
  · intro k t hk start live
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
    exact (gone _ (Nat.succ_le_succ start) live).elim

namespace MovedIn
def web (S : Nat) : Web PairMember PairMember :=
  { Wd with requires := fun t x z => z = x ∨ (S < t ∧ x = a ∧ z = c) }

/-- Adding the true consumer’s requirement for c after S opens a feeding from the false pair. The
balanced, acting, taking, dependent course has both fibres closed through S and the false fibre
closed at every step. Its donor to c is present on both sides, and no present-gift ever begins. -/
theorem one_link (S : Nat) :
    soundCourse basePair (web S) ∧
    (∀ t, t ≤ S → ∀ p, basePair.FedClosedAt (web S) (fun x => sideOf x = p) t) ∧
    (web S).Forms S a c ∧ basePair.GivesAt d₀ c S ∧ basePair.GivesAt d₀ c (S + 1) ∧
    basePair.FedBy (web S) (a, S + 1) (d₀, S + 1) ∧
    (∀ t x z, ¬ ComesToBe (basePair.GivesAt x z) t) ∧
    (∀ t, basePair.FedClosedAt (web S) (fun x => sideOf x = false) t) := by
  have gift t : basePair.GivesAt d₀ c t := ⟨WhatLasts.TwoPairs.listed _, Nat.zero_lt_one⟩
  have formed : (web S).Forms S a c := ⟨fun h => h.elim (by decide : c ≠ a) (fun v => Nat.lt_irrefl S v.1),
    .inr ⟨Nat.lt_succ_self _, rfl, rfl⟩⟩
  refine ⟨⟨?_, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => ⟨trivial, trivial⟩, fun _ _ _ _ _ => Nat.le_refl 1⟩,
    ?_, formed, gift S, gift (S + 1), ⟨rfl, c, formed.2, gift _⟩, fun _ _ _ h => h.1 h.2, ?_⟩
  · intro t z
    change 1 + basePair.taken t z = 1 + basePair.given t z
    rw [(WhatLasts.TwoPairs.amounts t z).1, (WhatLasts.TwoPairs.amounts t z).2]
  · rintro t ht p x y hx ⟨_, z, req, mem, gives⟩
    rcases req with r | new
    · exact WhatLasts.TwoPairs.pair_closed p x y hx ⟨t, rfl, z, r, mem, gives⟩
    · exact (Nat.not_lt_of_ge ht new.1).elim
  · rintro t x y hx ⟨_, z, req, mem, gives⟩
    rcases req with r | ⟨_, eq, _⟩
    · exact WhatLasts.TwoPairs.pair_closed false x y hx ⟨t, rfl, z, r, mem, gives⟩
    · change x = a at eq
      subst x
      exact Bool.noConfusion hx
end MovedIn

/-- At the seed’s first rise from zero, balance and seed silence yield an outside-seed donor by the
restoration law. The source is the only present donor, so an outside-source donor does not exist. -/
theorem seed_restoration_and_silence :
    SourceSeed.flow.Balances SourceSeed.web ∧ SourceSeed.web.level 0 .seed = 0 ∧
    SourceSeed.web.Rises 0 .seed ∧
    (∃ f, f ∈ SourceSeed.flow.present 0 ∧ f ≠ .seed ∧ 0 < SourceSeed.flow.give 0 f .seed) ∧
    ¬ (∃ f, f ∈ SourceSeed.flow.present 0 ∧ f ≠ .source ∧ 0 < SourceSeed.flow.give 0 f .seed) := by
  let I := fun l : SourceSeed.Relatum → Nat => l .seed < 1
  have bal := SourceSeed.source_gives.1
  have exit := Flow.restored_from_beyond (L := SourceSeed.flow) (W := SourceSeed.web)
    (cs := [.seed]) I (fun f => f = .seed) (T := 0) (n := 1) Nat.zero_lt_one (Nat.lt_irrefl 1)
    (fun _ _ lowers h => Nat.lt_of_le_of_lt (lowers .seed (.head _)) h)
    (fun k _ => (Nat.lt_or_ge (SourceSeed.web.level (0 + k) .seed) 1).elim Or.inl (fun h => Or.inr (Nat.not_lt_of_ge h)))
    (fun k _ => bal.on _ (0 + k))
    (fun _ _ _ f mem eq _ _ => by
      have src : f = .source := ListTests.mem_singleton_iff.mp mem
      exact SourceSeed.Relatum.noConfusion (src.symm.trans eq))
  obtain ⟨k, hk, _, _, f, z, mem, out, inside, _, gives⟩ := exit
  obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
  have same : z = .seed := ListTests.mem_singleton_iff.mp inside
  exact ⟨bal, rfl, Nat.zero_lt_one, ⟨f, mem, out, same ▸ gives⟩,
    fun ⟨g, hg, ne, _⟩ => ne (ListTests.mem_singleton_iff.mp hg)⟩

end Becoming.FoundedWholes
