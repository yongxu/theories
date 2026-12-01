import Becoming.TimedResponse

/-!
# A bounded census and the reach of a withheld part

In a census of at most `B` active formations, `k` distinct lasting members leave at most
`B - k` active outsiders. If they fill the census at both ends of a step, nothing arises
across it. The count uses `length_le_of_sub` on the two disjoint lists.

Suppose a disjoint part is withheld from the same start in a balanced flow satisfying
`Taking` and `Acting`. If lasting members fill the census from `T` until the reading at
`D`, and no active member of the part from before `T` reaches the reader by `D`, every
readout through the reader's coupled history agrees. The proof applies
`TimedResponse.answer_alike_before` with `Flow.respondsThroughCoupling_withhold`.
Two one-unit gifts witness the roles of earlier reach and giving only while active.
-/

namespace Becoming
namespace Web

/-- At each of the specified times, suppose the census has at most `B` formations
and every member of the distinct list `lasting` is active. Then any distinct list
of active outsiders has length at most `B - lasting.length`. If the list fills
the bound, outsiders are inactive at each specified time, and no formation arises
across a step whose two endpoints are specified. -/
theorem Census.room_after_lasting {F C : Type} {W : Web F C} {alive : Nat → List F}
    (census : W.Census alive) {B : Nat} {during : Nat → Prop}
    (bounded : ∀ t, during t → (alive t).length ≤ B)
    {lasting : List F} (distinct : Distinct lasting)
    (persists : ∀ t, during t → ∀ f, f ∈ lasting → W.active t f) :
    (∀ t, during t → ∀ other : List F, Distinct other →
      (∀ f, f ∈ other → f ∉ lasting ∧ W.active t f) → other.length ≤ B - lasting.length) ∧
    (lasting.length = B → ∀ t, during t →
      (∀ f, f ∉ lasting → ¬ W.active t f) ∧ (during (t + 1) → ∀ f, ¬ W.Arises t f)) := by
  have room (t : Nat) (atTime : during t) (other : List F) (once : Distinct other)
      (members : ∀ f, f ∈ other → f ∉ lasting ∧ W.active t f) :
      other.length ≤ B - lasting.length := by
    have joined := distinct_append distinct once fun f kept mem => (members f mem).1 kept
    have counted := length_le_of_sub (m := alive t) joined fun f mem =>
      ((census t).2 f).mp ((ListTests.mem_append_iff.mp mem).elim
        (persists t atTime f) (fun h => (members f h).2))
    exact Naturals.le_sub_of_add_le (Nat.le_trans
      (ListTests.length_append lasting other ▸ counted) (bounded t atTime))
  refine ⟨room, ?_⟩
  intro full
  have excluded (t : Nat) (atTime : during t) (f : F) (outside : f ∉ lasting)
      (active : W.active t f) : False := by
    have one := room t atTime [f] ⟨List.not_mem_nil, trivial⟩ fun g mem => by
      cases ListTests.mem_singleton_iff.mp mem
      exact ⟨outside, active⟩
    exact Nat.not_succ_le_zero 0 (Nat.le_trans one
      (Nat.le_of_eq (sub_eq_zero_of_le (Nat.le_of_eq full.symm))))
  intro t atTime
  exact ⟨excluded t atTime, fun atNext f arises =>
    excluded (t + 1) atNext f (fun mem => arises.1 (persists t atTime f mem)) arises.2⟩

end Web
end Becoming

namespace Becoming.Flow

variable {F C A : Type} {L : Flow F C} {W : Web F C} {part : F → Bool}
    {l : Nat → C → Nat} {obs : F → C → Prop} {g : F} {D : Nat}

/-- In a balanced common-start withholding comparison with Taking and Acting, let the
declared source cover every present, active withheld member before D. If no route from this source
reaches the reader by D, every readout through that reader's coupled history agrees. -/
theorem Balances.read_alike_of_unreached_active {source : Nat → F → Prop}
    (balances : L.Balances W) (taking : L.Taking W) (acting : L.Acting W)
    (without : L.WithheldLevels part W l)
    (covers : ∀ s, s < D → ∀ f, f ∈ L.present s → part f = true → W.active s f → source s f)
    (unreached : ¬ TimedResponse.ReachedBy L (L.withhold part) W obs source g D)
    (read : (Nat → C → Nat) → A)
    (through : ∀ a b, W.AlikeThroughUpTo obs g a b D → read a = read b) :
    read W.level = read l := by
  -- A route from the entire part can start only at a present member's positive exchange.
  have restrict {t c} (route : TimedResponse.Spread L (L.withhold part) W obs
      (fun _ h => part h = true) t c) :
      t ≤ D → TimedResponse.Spread L (L.withhold part) W obs source t c := by
    induction route with
    | hold _ ih => exact fun within => .hold (ih (Nat.le_of_succ_le within))
    | input member touch =>
      intro within
      apply TimedResponse.Spread.input _ touch
      apply covers _ within _ touch.1 member
      obtain ⟨present, pos | pos | pos | pos⟩ := touch
      · exact (taking _ _ _ present pos).1
      · exact acting _ _ _ present pos
      · exact (taking _ _ _ present (pos_of_withheld_pos pos)).1
      · exact acting _ _ _ present (pos_of_withheld_pos pos)
    | response _ earlier coupled touch ih =>
      intro within
      exact .response (ih (Nat.le_trans earlier (Nat.le_of_succ_le within))) earlier coupled touch
  apply TimedResponse.answer_alike_before (W' := { W with level := l })
    (L' := L.withhold part) (source := fun _ h => part h = true)
    (fun s _ => balances s) (fun s _ => without.1 s) (fun _ _ => rfl)
    (fun c => (without.2 c).symm)
    (fun t _ h outside => respondsThroughCoupling_withhold (L := L) (W := W)
      (W' := { W with level := l }) (obs := obs) h (ListTests.false_of_not_true outside) t)
    read through
  exact fun ⟨s, c, within, coupled, route⟩ =>
    unreached ⟨s, c, within, coupled, restrict route within⟩

/-- Given balance, common-start withholding, Taking and Acting, a readout through the
reader's coupled history up to D agrees when every present withheld member is inactive before D. -/
theorem Balances.read_alike_of_inactive_before (balances : L.Balances W)
    (taking : L.Taking W) (acting : L.Acting W) (without : L.WithheldLevels part W l)
    (inactive : ∀ s, s < D → ∀ f, f ∈ L.present s → part f = true → ¬ W.active s f)
    (read : (Nat → C → Nat) → A)
    (through : ∀ a b, W.AlikeThroughUpTo obs g a b D → read a = read b) :
    read W.level = read l :=
  balances.read_alike_of_unreached_active (source := fun _ _ => False) taking acting without
    inactive (TimedResponse.not_reached_before_source fun _ _ _ => id) read through

end Becoming.Flow

namespace Becoming.Web

/-- Suppose a fixed distinct list fills the census at each time `T ≤ s < D`.
Withholding a disjoint part preserves a readout through D if no route from its active
members before T reaches the reader by D. The comparison assumes balance, common-start
withholding, Taking and Acting. -/
theorem Census.read_alike_of_full_after {F C A : Type} {W : Web F C} {L : Flow F C}
    {alive : Nat → List F} {lasting : List F} {part : F → Bool} {l : Nat → C → Nat}
    {g : F} {obs : F → C → Prop} {T D : Nat}
    (census : W.Census alive) (distinct : Distinct lasting)
    (bounded : ∀ s, T ≤ s → s < D → (alive s).length ≤ lasting.length)
    (persists : ∀ s, T ≤ s → s < D → ∀ f, f ∈ lasting → W.active s f)
    (outside : ∀ f, part f = true → f ∉ lasting)
    (balances : L.Balances W) (taking : L.Taking W) (acting : L.Acting W)
    (without : L.WithheldLevels part W l)
    (earlier : ¬ TimedResponse.ReachedBy L (L.withhold part) W obs
      (fun s f => s < T ∧ part f = true ∧ W.active s f) g D)
    (read : (Nat → C → Nat) → A)
    (through : ∀ a b, W.AlikeThroughUpTo obs g a b D → read a = read b) :
    read W.level = read l := by
  have full := (census.room_after_lasting (during := fun s => T ≤ s ∧ s < D)
    (fun s h => bounded s h.1 h.2) distinct (fun s h => persists s h.1 h.2)).2 rfl
  apply balances.read_alike_of_unreached_active taking acting without _ earlier read through
  intro s beforeD f _ member active
  cases Nat.lt_or_ge s T with
  | inl before => exact ⟨before, member, active⟩
  | inr later => exact False.elim ((full s ⟨later, beforeD⟩).1 f (outside f member) active)

end Becoming.Web

namespace Becoming.EarlierReadingFit

/-- The giver occupies the only place at step one; the reader occupies it at all other steps. -/
def resident : Nat → Bool
  | 0 => false
  | 1 => true
  | _ + 2 => false

/-- The levels, needs and draws of the stock one-unit gift with this singleton census. -/
def web : Web Bool Unit := { ArisingGiver.web with active := fun t f => f = resident t }

/-- A single lasting reader fills the census from step two. The giver acted only at step
one, when active. Its earlier gift reaches that reader and changes the step-three readout
even though balance, Taking, Acting and common-start withholding all hold. -/
theorem earlier_gift_remains :
    web.Census (fun t => [resident t]) ∧
    (∀ t, 2 ≤ t → t < 3 → [resident t].length ≤ 1) ∧
    Distinct [false] ∧ [false].length = 1 ∧
    (∀ t, 2 ≤ t → t < 3 → ∀ f, f ∈ [false] → web.active t f) ∧
    (∀ f, ArisingGiver.part f = true → f ∉ [false]) ∧
    ArisingGiver.flow.Balances web ∧ ArisingGiver.flow.Taking web ∧ ArisingGiver.flow.Acting web ∧
    ArisingGiver.flow.WithheldLevels ArisingGiver.part web (fun _ _ => 0) ∧
    (∀ a b, web.AlikeThroughUpTo (fun _ _ => True) false a b 3 → a 3 () = b 3 ()) ∧
    TimedResponse.ReachedBy ArisingGiver.flow (ArisingGiver.flow.withhold ArisingGiver.part) web
      (fun _ _ => True) (fun s f => s < 2 ∧ ArisingGiver.part f = true ∧ web.active s f) false 3 ∧
    web.level 3 () ≠ 0 := by
  have stock := ArisingGiver.arises_widens ArisingGiver.withheld
  have acts : ArisingGiver.flow.Acting web := by
    intro t f c present pos
    have atOne := stock.2.2.1 t f c present pos
    cases f with
    | false => exact False.elim atOne
    | true => change t = 1 at atOne; cases atOne; rfl
  refine ⟨fun t => ⟨⟨List.not_mem_nil, trivial⟩, fun _ => ListTests.mem_singleton_iff.symm⟩,
    fun _ _ _ => Nat.le_refl 1, ⟨List.not_mem_nil, trivial⟩, rfl, ?_,
    fun _ member listed => Bool.noConfusion ((ListTests.mem_singleton_iff.mp listed).symm.trans member),
    stock.1, (fun _ _ _ _ pos => absurd pos (Nat.lt_irrefl 0)), acts, ArisingGiver.withheld,
    fun _ _ alike => (alike 3 (Nat.le_refl 3)).2 () trivial, ?_, Nat.noConfusion⟩
  · intro t later beforeD f listed
    have atTwo := Nat.le_antisymm (Nat.le_of_lt_succ beforeD) later
    cases atTwo
    cases ListTests.mem_singleton_iff.mp listed
    rfl
  · exact ⟨2, (), Nat.le_succ 2, .inr trivial,
      .input (t := 1) (h := true) ⟨Nat.lt_succ_self 1, rfl, rfl⟩
        ⟨.head [], .inr (.inl Nat.zero_lt_one)⟩⟩

end Becoming.EarlierReadingFit

namespace Becoming.CensusReadingFit

/-- The stock giver's exchanges and levels, with the giver always inactive and its distinct reader always active. -/
def inactiveWeb : Web Bool Unit := { ArisingGiver.web with active := fun _ f => f = false }

/-- With only the giving-while-active premise removed, withholding the never-active giver
changes the level read at step two. Balance, Taking, common start and withholding still hold. -/
theorem inactive_giver : ArisingGiver.flow.Balances inactiveWeb ∧ ArisingGiver.flow.Taking inactiveWeb ∧
    ArisingGiver.flow.WithheldLevels ArisingGiver.part inactiveWeb (fun _ _ => 0) ∧
    (∀ t f, ArisingGiver.part f = true → ¬ inactiveWeb.active t f) ∧
    (∀ t, inactiveWeb.active t false) ∧
    (∀ a b, inactiveWeb.AlikeThroughUpTo (fun _ _ => True) false a b 2 → a 2 () = b 2 ()) ∧
    ¬ ArisingGiver.flow.Acting inactiveWeb ∧ inactiveWeb.level 2 () ≠ 0 :=
  ⟨(ArisingGiver.arises_widens ArisingGiver.withheld).1,
   fun _ _ _ _ take => absurd take (Nat.lt_irrefl 0), ArisingGiver.withheld,
   fun _ _ member active => Bool.noConfusion (member.symm.trans active), fun _ => rfl,
   fun _ _ alike => (alike 2 (Nat.le_refl 2)).2 () trivial,
   fun acts => Bool.noConfusion (acts 1 true () (.head []) Nat.zero_lt_one),
   Nat.noConfusion⟩

end Becoming.CensusReadingFit
