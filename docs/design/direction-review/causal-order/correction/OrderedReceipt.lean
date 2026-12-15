import Init

set_option autoImplicit false

/-!
Generic set-and-idempotence characterization of distinguishing two receipt orders
that share the same initial message set `X` and final message set `F`.

No external clock, named event, counter, or template graph is assumed:
an observer carries arbitrary state `L`, observes the full set after each state
transition, and re-reading the same snapshot is idempotent.
-/

namespace Intrinsic.Repair.Receipt

universe u

variable {M : Type u}

/-- Insert message `a` into message set `X`. -/
def add (X : M → Prop) (a : M) : M → Prop := fun m => X m ∨ a = m

/-- Existence of an idempotent-read observer that separates trajectories
`X → U → F` and `X → V → F`. -/
def Detect (X U V F : M → Prop) : Prop :=
  ∃ (L : Type u) (step : L → (M → Prop) → L) (s : L),
    (∀ z W, step (step z W) W = step z W) ∧
      step (step (step s X) U) F ≠ step (step (step s X) V) F

/-- One-bit latching predicate: records whether `a` has been seen while `b` has not. -/
def bit (a b : M) (z : Prop) (W : M → Prop) : Prop := z ∨ W a ∧ ¬W b

/-- Re-reading the same snapshot leaves the one-bit latch unchanged. -/
theorem bit_repeat (a b : M) (z : Prop) (W : M → Prop) :
    bit a b (bit a b z W) W = bit a b z W :=
  propext ⟨fun h => match h with
    | Or.inl h' => h'
    | Or.inr h' => Or.inr h',
    Or.inl⟩

/-- When `a` and `b` are both fresh and distinct, the one-bit latch fires on
`X → add X a → add (add X a) b` and stays false on `X → add X b → add (add X a) b`. -/
theorem bit_distinguishes {X : M → Prop} {a b : M}
    (ha : ¬X a) (hb : ¬X b) (hne : a ≠ b) :
    let F := add (add X a) b
    bit a b (bit a b (bit a b False X) (add X a)) F ∧
    ¬bit a b (bit a b (bit a b False X) (add X b)) F :=
  ⟨Or.inl (Or.inr ⟨Or.inr rfl, fun h => match h with
      | Or.inl hxb => hb hxb
      | Or.inr hab => hne hab⟩),
   fun h => match h with
    | Or.inr ⟨_, hnb⟩ => hnb (Or.inr rfl)
    | Or.inl (Or.inr ⟨_, hnb⟩) => hnb (Or.inr rfl)
    | Or.inl (Or.inl (Or.inl hf)) => hf
    | Or.inl (Or.inl (Or.inr ⟨hxa, _⟩)) => ha hxa⟩

/-- An idempotent-read observer can separate receiving `a` then `b` from
receiving `b` then `a` iff both messages are fresh in `X` and distinct. -/
theorem detect_iff (X : M → Prop) (a b : M) :
    Detect X (add X a) (add X b) (add (add X a) b) ↔
      ¬X a ∧ ¬X b ∧ a ≠ b :=
  ⟨fun ⟨_, step, s, hidem, hne⟩ =>
    ⟨fun hxa => by
      have hUX : add X a = X := funext fun m => propext
        ⟨fun h => match h with
          | Or.inl hxm => hxm
          | Or.inr ham => Eq.subst ham hxa,
         Or.inl⟩
      apply hne
      rw [hUX, hidem s X, hidem (step s X) (add X b)],
     fun hxb => by
      have hVX : add X b = X := funext fun m => propext
        ⟨fun h => match h with
          | Or.inl hxm => hxm
          | Or.inr hbm => Eq.subst hbm hxb,
         Or.inl⟩
      have hFU : add (add X a) b = add X a := funext fun m => propext
        ⟨fun h => match h with
          | Or.inl h' => h'
          | Or.inr hbm => Or.inl (Eq.subst hbm hxb),
         Or.inl⟩
      apply hne
      rw [hVX, hFU, hidem (step s X) (add X a), hidem s X],
     fun hab => by
      apply hne
      rw [hab]⟩,
   fun ⟨ha, hb, hne⟩ =>
    ⟨ULift.{u, 0} Prop,
     fun z W => ULift.up (bit a b z.down W),
     ULift.up False,
     fun z W => congrArg ULift.up (bit_repeat a b z.down W),
     fun heq =>
      let h := bit_distinguishes ha hb hne
      h.2 (Eq.mp (congrArg ULift.down heq) h.1)⟩⟩

/-- Weaker observation guarantee where either branch may independently re-read `X`
instead of its intermediate state before observing `F`. -/
def CanSkip (X U V F : M → Prop) : Prop :=
  ∃ (L : Type u) (step : L → (M → Prop) → L) (s : L),
    ∀ U' V', (U' = X ∨ U' = U) → (V' = X ∨ V' = V) →
      step (step (step s X) U') F ≠ step (step (step s X) V') F

/-- If both branches can miss their intermediate snapshot and re-read `X`,
no observer can separate them. -/
theorem missed_middle (X U V F : M → Prop) : ¬ CanSkip X U V F :=
  fun ⟨_, _, _, h⟩ => h X X (Or.inl rfl) (Or.inl rfl) rfl

end Intrinsic.Repair.Receipt
