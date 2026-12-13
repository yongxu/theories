import Support

/-!
The old learner is paid to reconstruct amounts. A second use of its record
only asks, with certain inputs guaranteed, which masks still give a positive
response. The two processes may have different coefficients and supports.
All masks extending the guarantee are admitted. No observer identity, monetary
ordering or feedback to the original learner is assumed in this deduction.
-/
namespace OtherUse
open Support

abbrev Record := List Mask

/-- Leave the sets of coordinates, with no weights or sample history. -/
def keep (ts : List Term) : Record := ts.map Term.support

def responds (r : Record) (x : Mask) : Bool :=
  r.any (fun s => present s x)

theorem respondsIff (r : Record) (x : Mask) :
    responds r x = true ↔ ∃ s ∈ r, s ⊆ x := by
  simp only [responds, List.any_eq_true, presentIff]

theorem recorded (ts : List Term) (x : Mask) :
    responds (keep ts) x = true ↔ 0 < read ts x := by
  rw [respondsIff, positive]
  constructor
  · rintro ⟨s, mem, fits⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp mem
    exact ⟨t, ht, fits⟩
  · rintro ⟨t, ht, fits⟩
    exact ⟨_, List.mem_map.mpr ⟨t, ht, rfl⟩, fits⟩

/-- An executable comparison. A challenge to each old way only needs
    that way's coordinates together with the guaranteed ones. -/
def covers (c : Mask) (old new : Record) : Bool :=
  old.all fun s => responds new (s ++ c)

theorem coversIff (c : Mask) (old new : Record) :
    covers c old new = true ↔
      ∀ x : Mask, c ⊆ x → responds old x = true → responds new x = true := by
  rw [covers, List.all_eq_true]
  constructor
  · intro h x hc hit
    obtain ⟨s, hs, sx⟩ := (respondsIff _ _).mp hit
    obtain ⟨t, ht, sub⟩ := (respondsIff _ _).mp (h s hs)
    exact (respondsIff _ _).mpr ⟨t, ht, fun _ mem =>
      (List.mem_append.mp (sub mem)).elim (fun m => sx m) (fun m => hc m)⟩
  · intro h s hs
    exact h _ (fun _ m => List.mem_append.mpr (.inr m))
      ((respondsIff _ _).mpr ⟨s, hs, fun _ m => List.mem_append.mpr (.inl m)⟩)

/-- Compare records actually produced by the original learning algorithm.
    Both histories are needed to certify transfer. Only the first stripped
    record is needed to answer at use time once the criterion is established. -/
theorem transfer (c : Mask) (a b : List Term) (f g : Mask → Nat) (u v : Mask)
    (fa : ∀ x, f x = read a x) (ga : ∀ x, g x = read b x)
    (ha : ∀ t ∈ a, t.support ⊆ u) (hb : ∀ t ∈ b, t.support ⊆ v) :
    let r := keep (learn f u)
    let s := keep (learn g v)
    (covers c r s = true ∧ covers c s r = true) ↔
      ∀ x : Mask, c ⊆ x → (0 < read a x ↔ 0 < read b x) := by
  dsimp only
  have prior (x : Mask) :
      responds (keep (learn f u)) x = true ↔ 0 < read a x := by
    rw [recorded, (recover a f u fa ha).values]
  have later (x : Mask) :
      responds (keep (learn g v)) x = true ↔ 0 < read b x := by
    rw [recorded, (recover b g v ga hb).values]
  rw [coversIff, coversIff]
  constructor
  · rintro ⟨ab, ba⟩ x hx
    exact (prior x).symm.trans (Iff.trans ⟨ab x hx, ba x hx⟩ (later x))
  · intro eq
    exact ⟨fun x hx h => (later x).mpr ((eq x hx).mp ((prior x).mp h)),
           fun x hx h => (prior x).mpr ((eq x hx).mpr ((later x).mp h))⟩

/-- A single ordered balance cannot be a monotone measure of adequacy
    for two uses that make opposite strict distinctions. This does not
    rule out numeric encodings or a price for a specified use. -/
theorem noCommonScale {V : Type} (le : V → V → Prop) (total : ∀ a b, le a b ∨ le b a)
    (score : Mask → V) (r s : Record) (x y : Mask)
    (rx : responds r x = true) (ry : responds r y = false)
    (sx : responds s x = false) (sy : responds s y = true) :
    ¬ ((∀ a b, le (score a) (score b) → responds r a = true → responds r b = true) ∧
       (∀ a b, le (score a) (score b) → responds s a = true → responds s b = true)) := by
  rintro ⟨hr, hs⟩
  rcases total (score x) (score y) with h | h
  · exact Bool.noConfusion (ry.symm.trans (hr x y h rx))
  · exact Bool.noConfusion (sx.symm.trans (hs y x h sy))

#print axioms recorded
#print axioms coversIff
#print axioms transfer
#print axioms noCommonScale
end OtherUse
