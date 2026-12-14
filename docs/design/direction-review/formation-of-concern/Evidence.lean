import Joint

set_option autoImplicit false

namespace Concern

universe u v
variable {S : Type u} {Z : Type v} {x y : S} {early late : Record S}
open Contact

/-- With only one record, repeated uses cannot manufacture a comparison
    absent from both its first and its last edge. -/
theorem one_record_iff (o : Record S) (u v : S) :
    Path id (only o) u v ↔ u = v ∨ (o.picked u ∧ o.offered v) := by
  constructor
  · intro path
    induction path with
    | here => exact .inl rfl
    | @step a b t _ ht ha hb ih =>
      cases (show t = o from ht)
      rcases ih with h | ⟨first, _⟩
      · exact .inr ⟨h.symm ▸ ha, hb⟩
      · exact .inr ⟨first, hb⟩
  · rintro (rfl | ⟨hu, hv⟩)
    · exact .here _
    · exact .step (.here _) (o := o) rfl hu hv

/-- What is actually needed on a replay? No inference from earlier silence
    to a tie. The later pick is x. Only y can have been definitely ruled out.
    Either record may have many other available options. -/
theorem replay_iff (ne : x ≠ y) (openBefore : ∀ z, ¬ early.rejected z)
    (chosen : ∀ z, late.picked z → z = x) (lost : ∀ z, late.rejected z → z = y) :
    Fits id (add (only early) late) ↔
      ¬ (early.picked y ∧ early.offered x ∧ late.rejected y) := by
  have prior : Fits id (only early) := by
    apply picks_alone
    intro o ho
    cases (show o = early from ho)
    exact openBefore
  refine (next_iff prior late).trans ?_
  constructor
  · rintro ok ⟨hy, hx, ly⟩
    obtain ⟨z, hz⟩ := late.somePick
    have eq := chosen z hz
    subst z
    exact ok (.inl ⟨y, x, ly, hz, (one_record_iff ..).2 (.inr ⟨hy, hx⟩)⟩)
  · intro ok bad
    rcases bad with ⟨u, v, hu, hv, path⟩ | ⟨o, ho, u, v, _, hv, _⟩
    · have ueq := lost u hu
      have veq := chosen v hv
      subst u v
      obtain ⟨hy, hx⟩ := ((one_record_iff ..).1 path).resolve_left (Ne.symm ne)
      exact ok ⟨hy, hx, hu⟩
    · cases (show o = early from ho)
      exact openBefore v hv

/-- A stronger negative result about attributing the change. Every complete test,
    including every pair that defeated a fixed description, is explained by
    ONE common comparison of elicited responses. The readout changes with
    the history. The observations and the verified menus do not change. -/
theorem same_response_rule (S : Type u) :
    ∃ r : Prop → Prop → Prop, OrderLaw r ∧
      ∀ (f : S → Prop) (x y : S) (d : f x ∨ ¬ f x),
        Agrees f r (fullTrial f x y d) (fullTrial f x y d).offered := by
  refine ⟨fun a b => b → a, ⟨fun _ h => h, fun h k t => h (k t)⟩, ?_⟩
  exact fun _ _ _ _ => ⟨fun _ h => h.2, fun _ h => h.2⟩

/-- Independent test: if *any* two descriptions give the same values on the
    two relevant alternatives, a common transitive rule cannot explain the
    replay, even when its descriptions elsewhere and the menus differ. -/
theorem clamp_refutes {p q : S → Z} {r : Z → Z → Prop}
    (law : OrderLaw r) (px : p x = q x) (py : p y = q y)
    (hy : early.picked y) (hx : early.offered x)
    (lx : late.picked x) (ly : late.rejected y)
    (first : Agrees p r early early.offered) (last : Agrees q r late late.offered) :
    False := by
  have prev := first.1 y hy x hx
  rw [px, py] at prev
  exact last.2 y ly fun z hz => law.chain prev (last.1 x lx z hz)

end Concern
