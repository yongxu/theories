import FourSignals

/-!
# FiveSignals: A Five-Signal Refinement Projecting Exactly onto `encode`

Refines the fixed four-signal rule `encode` from `FourSignals` by adding a single distinction
between `.two` and `.mixed`, without exposing event identities:
- `Letter` splits `Mark.marked` into `.two` and `.mixed`, and `forget` projects `Letter` back onto
  `Mark`.
- `update5` evaluates `encode (pushed n)` on the projected inbox `pushed n` and refines `.marked`
  to `.mixed` when `.plain` or `.marked` is present in `pushed n`, and to `.two` otherwise.
- `forget_signals` proves that any `Signals I update5 v` projects pointwise via `forget` to
  `Signals I encode (fun d => forget (v d))`.
- `bottom5` and `Background.five` fix the base signal `.root` and the four endpoint values
  (`first = .low`, `second = .two`, `report = .mixed`, `review = .plain`) on every
  `B : Background T`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.System EndPoint

universe u

/-- Five-element anonymous signal alphabet refining `Mark` by splitting `.marked` into `.two` and
`.mixed`. -/
inductive Letter : Type u where
  | root | low | plain | two | mixed

/-- Projection from `Letter` back to `Mark`, collapsing `.two` and `.mixed` to `.marked`. -/
def forget : Letter.{u} → Mark.{u}
  | .root => .root
  | .low => .low
  | .plain => .plain
  | .two => .marked
  | .mixed => .marked

/-- Projected incoming message set under `forget`. -/
def pushed (n : Letter.{u} → Prop) (m : Mark.{u}) : Prop :=
  ∃ e, n e ∧ forget e = m

/-- Fixed five-signal update rule refining `encode` on `.marked` via classical decidability on
`Prop`, without using event names. -/
noncomputable def update5 (n : Letter.{u} → Prop) : Letter.{u} :=
  match encode (pushed n) with
  | .root => .root
  | .low => .low
  | .plain => .plain
  | .marked =>
    @ite Letter.{u} (pushed n .plain ∨ pushed n .marked) (Classical.propDecidable _) .mixed .two

private theorem forget_update5 (n : Letter.{u} → Prop) :
    forget (update5 n) = encode (pushed n) := by
  unfold update5
  cases encode (pushed n) with
  | root => rfl
  | low => rfl
  | plain => rfl
  | marked =>
    change forget
        (@ite Letter.{u} (pushed n .plain ∨ pushed n .marked)
          (Classical.propDecidable _) .mixed .two) = .marked
    by_cases hp : pushed n .plain ∨ pushed n .marked
    · have h1 :
          @ite Letter.{u} (pushed n .plain ∨ pushed n .marked)
            (Classical.propDecidable _) .mixed .two = .mixed :=
        if_pos hp
      exact congrArg forget h1
    · have h1 :
          @ite Letter.{u} (pushed n .plain ∨ pushed n .marked)
            (Classical.propDecidable _) .mixed .two = .two :=
        if_neg hp
      exact congrArg forget h1

/-- Every causal signal assignment for `update5` projects pointwise via `forget` to a signal
assignment for `encode`. -/
theorem forget_signals {S E : Type u} {D : System S} {H : Presentation D E}
    {I : Feed H} {v : E → Letter.{u}}
    (hv : Signals I update5 v) :
    Signals I encode (fun d => forget (v d)) := by
  intro e
  change forget (v e) = encode (inbox I (fun d => forget (v d)) e)
  rw [hv e, forget_update5]
  apply congrArg encode
  funext m
  apply propext
  constructor
  · rintro ⟨_, ⟨d, hde, rfl⟩, rfl⟩
    exact ⟨d, hde, rfl⟩
  · rintro ⟨d, hde, rfl⟩
    exact ⟨v d, ⟨d, hde, rfl⟩, rfl⟩

private theorem update5_of_root {n : Letter.{u} → Prop}
    (h : encode (pushed n) = .root) :
    update5 n = .root := by
  unfold update5
  simp only [h]

private theorem update5_of_low {n : Letter.{u} → Prop}
    (h : encode (pushed n) = .low) :
    update5 n = .low := by
  unfold update5
  simp only [h]

private theorem update5_of_plain {n : Letter.{u} → Prop}
    (h : encode (pushed n) = .plain) :
    update5 n = .plain := by
  unfold update5
  simp only [h]

private theorem update5_of_marked_high {n : Letter.{u} → Prop}
    (h : encode (pushed n) = .marked)
    (hp : pushed n .plain ∨ pushed n .marked) :
    update5 n = .mixed := by
  unfold update5
  simp only [h]
  exact if_pos hp

private theorem update5_of_marked_low {n : Letter.{u} → Prop}
    (h : encode (pushed n) = .marked)
    (hnp : ¬ (pushed n .plain ∨ pushed n .marked)) :
    update5 n = .two := by
  unfold update5
  simp only [h]
  exact if_neg hnp

private theorem pushed_empty :
    pushed (fun _ : Letter.{u} => False) = (fun _ : Mark.{u} => False) := by
  funext m
  apply propext
  constructor
  · rintro ⟨_, hf, _⟩
    exact hf
  · intro hf
    exact False.elim hf

private theorem pushed_sing (x : Letter.{u}) :
    pushed (fun z => x = z) = (fun m => forget x = m) := by
  funext m
  apply propext
  constructor
  · rintro ⟨_, rfl, rfl⟩
    rfl
  · intro hm
    exact ⟨x, rfl, hm⟩

private theorem pushed_pair (x y : Letter.{u}) :
    pushed (fun z => x = z ∨ y = z) = (fun m => forget x = m ∨ forget y = m) := by
  funext m
  apply propext
  constructor
  · rintro ⟨_, hxy, rfl⟩
    rcases hxy with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (hm | hm)
    · exact ⟨x, Or.inl rfl, hm⟩
    · exact ⟨y, Or.inr rfl, hm⟩

private theorem pushed_triple (x y w : Letter.{u}) :
    pushed (fun z => x = z ∨ y = z ∨ w = z) =
      (fun m => forget x = m ∨ forget y = m ∨ forget w = m) := by
  funext m
  apply propext
  constructor
  · rintro ⟨_, hxyw, rfl⟩
    rcases hxyw with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (hm | hm | hm)
    · exact ⟨x, Or.inl rfl, hm⟩
    · exact ⟨y, Or.inr (Or.inl rfl), hm⟩
    · exact ⟨w, Or.inr (Or.inr rfl), hm⟩

/-- On the empty incoming message set, `update5` emits `.root`. -/
theorem bottom5 : bottom update5.{u} = .root := by
  unfold bottom
  apply update5_of_root
  rw [pushed_empty]
  exact encode_of_empty (fun h => h) (by rintro (h | h) <;> exact h) (fun h => h)

private theorem nextMsg5 : nextMsg update5.{u} = .low := by
  unfold nextMsg
  rw [bottom5]
  apply update5_of_low
  rw [pushed_sing]
  change encode (fun m => Mark.root = m) = .low
  exact encode_of_root (by intro h; cases h) (by rintro (h | h) <;> cases h) rfl

private theorem pair5_low : pair update5.{u} .low = .two := by
  unfold pair
  rw [bottom5]
  apply update5_of_marked_low
  · rw [pushed_pair]
    exact encode_of_low (Or.inr rfl)
  · rw [pushed_pair]
    change ¬ ((Mark.root = Mark.plain ∨ Mark.low = Mark.plain) ∨
      (Mark.root = Mark.marked ∨ Mark.low = Mark.marked))
    rintro ((h | h) | (h | h)) <;> cases h

private theorem triple5_high {x : Letter.{u}}
    (hx : forget x = .marked ∨ forget x = .plain) :
    triple update5.{u} x = .mixed := by
  unfold triple
  rw [bottom5, nextMsg5]
  apply update5_of_marked_high
  · rw [pushed_triple]
    exact encode_of_low (Or.inr (Or.inl rfl))
  · rw [pushed_triple]
    rcases hx with hm | hp
    · exact Or.inr (Or.inr (Or.inr hm))
    · exact Or.inl (Or.inr (Or.inr hp))

private theorem pair5_high {x : Letter.{u}}
    (hx : forget x = .marked ∨ forget x = .plain) :
    pair update5.{u} x = .plain := by
  unfold pair
  rw [bottom5]
  apply update5_of_plain
  rw [pushed_pair]
  rcases hx with hm | hp
  · apply encode_of_high
    · rintro (h | h)
      · change Mark.root = Mark.low at h
        cases h
      · rw [hm] at h
        cases h
    · exact Or.inr (Or.inr hm)
  · apply encode_of_high
    · rintro (h | h)
      · change Mark.root = Mark.low at h
        cases h
      · rw [hp] at h
        cases h
    · exact Or.inl (Or.inr hp)

/-- On every expanded history `B : Background T`, `update5` assigns the four distinct endpoint
signals `.low`, `.two`, `.mixed`, and `.plain` to `first`, `second`, `report`, and `review`. -/
theorem Background.five {T : Type u} (B : Background T) {v : Node T → Letter.{u}}
    (hv : Signals (immediate B.model) update5 v) :
    v (.inr first) = .low ∧ v (.inr second) = .two ∧
      v (.inr report) = .mixed ∧ v (.inr review) = .plain := by
  rcases B.wires hv with ⟨hfirst, hsecond, hreport, hreview⟩
  have hu : forget (v (.inl B.u)) = .marked ∨ forget (v (.inl B.u)) = .plain :=
    high_of_gt_one (forget_signals hv) B.levels.2.2
  refine ⟨hfirst.trans nextMsg5, ?_, hreport.trans (triple5_high hu), hreview.trans (pair5_high hu)⟩
  rw [hsecond, nextMsg5, pair5_low]

end Intrinsic.Repair.Expansion
