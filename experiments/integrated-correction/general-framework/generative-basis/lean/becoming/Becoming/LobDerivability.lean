import Becoming.Kernel.Diagonal
import Becoming.Kernel.Modal
import Becoming.CommonResponse

/-!
# Löb's theorem from the derivability conditions, and the obstacle to self-trust (`Becoming.LobDerivability`)

Row MP, lane lob (30 November 2026). `Init`-only, no axioms.

Take sentences `Sen` with an implication `imp`, a provability operator `box` and a set of proved
sentences `Prov`, meeting six conditions (`Derivability`): modus ponens, weakening, the
distribution of a premise (`share`, the S-axiom in rule form), necessitation (`nec`: what is proved
is proved to be provable), distribution of the box over implication (`dist`), and the 4-condition
(`four`: provable implies provably provable). `lob_of_fixed` proves Löb's theorem in this form:
if a sentence `ψ` is provably equivalent to `box ψ ⇒ P` (the Löb sentence for `P`, supplied as a
hypothesis) and `box P ⇒ P` is proved, then `P` is proved. That arithmetic meets these premises
(the Hilbert–Bernays–Löb derivability conditions and the diagonal lemma) is not proved here; it
stays a hypothesis, as Curry's fixed point does.

What follows, each with its premises:
* `trust_iff_proved`: where `P` has a Löb sentence, the theory proves "if `P` is provable then
  `P`" exactly where it already proves `P`. A reading, not a further theorem: the obstacle to
  trusting a successor is the same statement with the successor's provability `box'` in place of
  `box`. It applies where `box'` meets all six conditions relative to one's own `Prov` (among them
  `nec`, what one proves one proves the successor proves, and `four` for `box'`) and `P` has a Löb
  sentence relative to `box'`; then trust in the successor's proofs of `P` is had only for the `P`
  one has already proved. That a given successor meets these premises is a recognition.
* With `P := bot` and `box bot ⇒ bot` read as consistency, `lob_of_fixed` itself is the
  derivability-condition form of the second incompleteness theorem (not named as Gödel's theorem
  here): a theory with a Löb sentence for `bot` that proves its own consistency proves `bot`. It is
  not restated under another name.
* `lob_moves`, `diagonal_unrepresentable`: a theory that trusts an unproved `P` has no fixed point
  of `s ↦ box s ⇒ P` up to provable equivalence, so by the kernel's Lawvere gap
  (`Becoming.Kernel.Diagonal.gap_unsaid`) no substitution family represents its diagonal Löb
  formula. The join names the Löb sentence as the diagonal gap; `gap_unsaid` is one line, so this
  is a seating, not a deep reduction.
* `prop_derivability`, `curry_of_lob`: propositions with the identity box meet the conditions, and
  Curry's paradox, `(C ↔ (C → Q)) → Q`, is the term `lob_of_fixed prop_derivability h.mp h.mpr id`.
  Its statement is that of `Generative.ReflectiveIdentity.curry_fixed_point`
  (`deeper/ReflectiveIdentity.lean`), which the core cannot import; this is a recognition of that
  theorem as Löb's identity-box case, not a call. With the identity box, the step `share … four`
  of `lob_of_fixed` is the contraction by which Curry's argument uses its hypothesis twice.
* `frame_derivability_iff`: the kernel box `Becoming.Kernel.Modal.Box R`, with validity as
  provability, meets the conditions exactly where `R` is transitive. The backward proof uses
  transitivity only for `four` (the other five fields are built with no premise on `R`, which is
  not stated as its own theorem); `four` is the closure under `R` of every boxed region, so both
  directions are the stock's 4-correspondence: `«诸承闭当且仅当传递»` forward and `«传递则承闭»`
  backward (`CommonResponse`).
  It is an instance beside `Becoming.LobFrame`, not a call of it.
* `lob_needs_four`, `trust_without_necessitation`: the obstruction needs `four` and `nec`. On the
  successor frame every condition but `four` holds, `False` has a Löb sentence (parity), `box False
  ⇒ False` is valid, and `False` is not; so `four` fails there, by `lob_of_fixed`. With the box
  constantly `False`, every condition but `nec` holds, every `P` has a Löb sentence and is trusted,
  `False` is not proved, and `nec` fails.
-/

namespace Becoming.LobDerivability

universe u v

/-- The derivability conditions for a provability operator `box` over sentences with an
implication `imp` and proved sentences `Prov`. -/
structure Derivability {Sen : Type u} (imp : Sen → Sen → Sen) (box : Sen → Sen) (Prov : Sen → Prop) :
    Prop where
  mp : ∀ {a b}, Prov (imp a b) → Prov a → Prov b
  weaken : ∀ {a b}, Prov b → Prov (imp a b)
  share : ∀ {a b c}, Prov (imp a (imp b c)) → Prov (imp a b) → Prov (imp a c)
  nec : ∀ {a}, Prov a → Prov (box a)
  dist : ∀ {a b}, Prov (imp (box (imp a b)) (imp (box a) (box b)))
  four : ∀ {a}, Prov (imp (box a) (box (box a)))

/-- Provable equivalence. -/
def ProvEq {Sen : Type u} (imp : Sen → Sen → Sen) (Prov : Sen → Prop) (a b : Sen) : Prop :=
  Prov (imp a b) ∧ Prov (imp b a)

variable {Sen : Type u} {imp : Sen → Sen → Sen} {box : Sen → Sen} {Prov : Sen → Prop}

/-- Hypothetical syllogism from `weaken` and `share`. -/
theorem syl (D : Derivability imp box Prov) {a b c : Sen} (ab : Prov (imp a b))
    (bc : Prov (imp b c)) : Prov (imp a c) :=
  D.share (D.weaken bc) ab

/-- **Löb's theorem from the derivability conditions, with the Löb sentence supplied.** If `ψ` is
provably equivalent to `box ψ ⇒ P` and `box P ⇒ P` is proved, then `P` is proved. At `P := bot`,
with `box bot ⇒ bot` read as consistency, it is the derivability-condition form of the second
incompleteness theorem. -/
theorem lob_of_fixed (D : Derivability imp box Prov) {P ψ : Sen}
    (unfold : Prov (imp ψ (imp (box ψ) P))) (fold : Prov (imp (imp (box ψ) P) ψ))
    (trust : Prov (imp (box P) P)) : Prov P :=
  have boxed : Prov (imp (box ψ) (box P)) :=
    D.share (syl D (D.mp D.dist (D.nec unfold)) D.dist) D.four
  have toP : Prov (imp (box ψ) P) := syl D boxed trust
  D.mp toP (D.nec (D.mp fold toP))

/-- **Self-trust is had only for what is already proved.** Where `P` has a Löb sentence, `box P ⇒ P`
is proved exactly where `P` is. -/
theorem trust_iff_proved (D : Derivability imp box Prov) {P ψ : Sen}
    (unfold : Prov (imp ψ (imp (box ψ) P))) (fold : Prov (imp (imp (box ψ) P) ψ)) :
    Prov (imp (box P) P) ↔ Prov P :=
  ⟨lob_of_fixed D unfold fold, D.weaken⟩

/-- A theory that trusts an unproved `P` has no fixed point of `s ↦ box s ⇒ P` up to provable
equivalence (by `lob_of_fixed`). -/
theorem lob_moves (D : Derivability imp box Prov) {P : Sen} (trust : Prov (imp (box P) P))
    (unproved : ¬ Prov P) : Kernel.Diagonal.Moves (ProvEq imp Prov) (fun s => imp (box s) P) :=
  fun _ ⟨u, f⟩ => unproved (lob_of_fixed D u f trust)

/-- **The Löb formula as a Lawvere gap.** A theory that trusts an unproved `P` has no
substitution family `sub` saying the diagonal formula `x ↦ box (sub x x) ⇒ P` up to provable
equivalence (`Becoming.Kernel.Diagonal.gap_unsaid` applied to `lob_moves`). -/
theorem diagonal_unrepresentable (D : Derivability imp box Prov) {A : Type v} (sub : A → A → Sen)
    {P : Sen} (trust : Prov (imp (box P) P)) (unproved : ¬ Prov P) :
    ¬ Kernel.Diagonal.Says (ProvEq imp Prov) sub
      (Kernel.Diagonal.gap (fun s => imp (box s) P) sub) :=
  Kernel.Diagonal.gap_unsaid (lob_moves D trust unproved) sub

/-- Propositions, with implication, the identity box and truth as provability, meet the
derivability conditions. -/
theorem prop_derivability : Derivability (fun a b : Prop => a → b) id id :=
  { mp := fun h a => h a
    weaken := fun b _ => b
    share := fun h₁ h₂ a => h₁ a (h₂ a)
    nec := fun a => a
    dist := fun f a => f a
    four := fun a => a }

/-- **Curry's paradox as Löb's identity-box case**: `(C ↔ (C → Q)) → Q`, as the term
`lob_of_fixed prop_derivability h.mp h.mpr id`. The statement is that of
`Generative.ReflectiveIdentity.curry_fixed_point`, outside the core. -/
theorem curry_of_lob {C Q : Prop} (h : C ↔ (C → Q)) : Q :=
  lob_of_fixed (P := Q) (ψ := C) prop_derivability h.mp h.mpr id

/-- **The kernel box meets the derivability conditions exactly on transitive frames.** With validity
as provability, the backward proof uses transitivity only for `four`; `four` is the closure under
`R` of every boxed region, which is transitivity by the stock's 4-correspondence
(`«诸承闭当且仅当传递»` forward, `«传递则承闭»` backward). -/
theorem frame_derivability_iff {S : Type u} {R : S → S → Prop} :
    Derivability (fun (a b : S → Prop) x => a x → b x) (Kernel.Modal.Box R) (fun a => ∀ x, a x) ↔
      ∀ x y z, R x y → R y z → R x z :=
  ⟨fun D => («诸承闭当且仅当传递» R).mp fun P x y hx r => D.four (a := P) x hx y r,
   fun trans =>
    { mp := fun hab ha x => hab x (ha x)
      weaken := fun hb x _ => hb x
      share := fun h₁ h₂ x ha => h₁ x ha (h₂ x ha)
      nec := fun ha _ y _ => ha y
      dist := fun _ hab ha y r => hab y r (ha y r)
      four := fun {a} x ha y r => «传递则承闭» trans a x y ha r }⟩

/-! ## The premises do work -/

/-- The successor frame on the naturals. -/
def succ (n m : Nat) : Prop := m = n + 1

/-- Parity, from `0` even. -/
def par : Nat → Bool
  | 0 => true
  | n + 1 => !par n

theorem not_both : ∀ b : Bool, b = true → (!b) = true → False
  | true, _, h => Bool.noConfusion h
  | false, h, _ => Bool.noConfusion h

theorem of_not_next : ∀ b : Bool, ((!b) = true → False) → b = true
  | true, _ => rfl
  | false, h => False.elim (h rfl)

/-- **Without `four`, trust in `False` is consistent.** On the successor frame, with validity as
provability, modus ponens, weakening, `share`, necessitation and distribution hold; `False` has a
Löb sentence (even parity: `ψ n ↔ ¬ ψ (n + 1)`); `box False ⇒ False` is valid; `False` is not; and
so `four` fails, since with it `lob_of_fixed` would prove `False`. `four` carries part of Löb's
obstruction. -/
theorem lob_needs_four :
    let imp := fun (a b : Nat → Prop) n => a n → b n
    let Prov := fun a : Nat → Prop => ∀ n, a n
    let bx := Kernel.Modal.Box succ
    (∀ a b, Prov (imp a b) → Prov a → Prov b) ∧ (∀ a b, Prov b → Prov (imp a b)) ∧
    (∀ a b c, Prov (imp a (imp b c)) → Prov (imp a b) → Prov (imp a c)) ∧
    (∀ a, Prov a → Prov (bx a)) ∧ (∀ a b, Prov (imp (bx (imp a b)) (imp (bx a) (bx b)))) ∧
    (∃ ψ, Prov (imp ψ (imp (bx ψ) (fun _ => False))) ∧
      Prov (imp (imp (bx ψ) (fun _ => False)) ψ)) ∧
    Prov (imp (bx (fun _ => False)) (fun _ => False)) ∧ ¬ Prov (fun _ => False) ∧
    ¬ ∀ a, Prov (imp (bx a) (bx (bx a))) := by
  intro imp Prov bx
  have mp : ∀ a b, Prov (imp a b) → Prov a → Prov b := fun _ _ hab ha n => hab n (ha n)
  have weaken : ∀ a b, Prov b → Prov (imp a b) := fun _ _ hb n _ => hb n
  have share : ∀ a b c, Prov (imp a (imp b c)) → Prov (imp a b) → Prov (imp a c) :=
    fun _ _ _ h₁ h₂ n ha => h₁ n ha (h₂ n ha)
  have nec : ∀ a, Prov a → Prov (bx a) := fun _ ha _ m _ => ha m
  have dist : ∀ a b, Prov (imp (bx (imp a b)) (imp (bx a) (bx b))) :=
    fun _ _ _ hab ha m r => hab m r (ha m r)
  have unfold : Prov (imp (fun n => par n = true) (imp (bx (fun n => par n = true)) (fun _ => False))) :=
    fun n hp b => not_both (par n) hp (b (n + 1) rfl)
  have fold : Prov (imp (imp (bx (fun n => par n = true)) (fun _ => False)) (fun n => par n = true)) :=
    fun n nb => of_not_next (par n) fun h => nb fun m e => match m, e with | _, rfl => h
  have trust : Prov (imp (bx (fun _ => False)) (fun _ => False)) := fun n b => b (n + 1) rfl
  have unproved : ¬ Prov (fun _ => False) := fun h => h 0
  exact ⟨mp, weaken, share, nec, dist, ⟨fun n => par n = true, unfold, fold⟩, trust, unproved,
    fun four => unproved (lob_of_fixed (imp := imp) (box := bx) (Prov := Prov)
      { mp := fun h₁ h₂ => mp _ _ h₁ h₂
        weaken := fun h => weaken _ _ h
        share := fun h₁ h₂ => share _ _ _ h₁ h₂
        nec := fun h => nec _ h
        dist := dist _ _
        four := four _ } unfold fold trust)⟩

/-- **Without necessitation, trust in everything is consistent.** With the box constantly
`False` on propositions, modus ponens, weakening, `share`, distribution and `four` hold; every `P`
has a Löb sentence (`True`) and `box P ⇒ P` holds; `False` is not proved; and necessitation fails.
-/
theorem trust_without_necessitation :
    let imp := fun a b : Prop => a → b
    let bx := fun _ : Prop => False
    (∀ a b : Prop, imp a b → a → b) ∧ (∀ a b : Prop, b → imp a b) ∧
    (∀ a b c : Prop, imp a (imp b c) → imp a b → imp a c) ∧
    (∀ a b : Prop, imp (bx (imp a b)) (imp (bx a) (bx b))) ∧ (∀ a : Prop, imp (bx a) (bx (bx a))) ∧
    (∀ P : Prop, ∃ ψ : Prop, imp ψ (imp (bx ψ) P) ∧ imp (imp (bx ψ) P) ψ) ∧
    (∀ P : Prop, imp (bx P) P) ∧ ¬ False ∧ ¬ (∀ a : Prop, a → bx a) :=
  ⟨fun _ _ h ha => h ha,
   fun _ _ hb _ => hb,
   fun _ _ _ h₁ h₂ ha => h₁ ha (h₂ ha),
   fun _ _ f _ => f,
   fun _ f => f,
   fun _ => ⟨True, fun _ f => False.elim f, fun _ => trivial⟩,
   fun _ f => False.elim f,
   fun f => f,
   fun h => h True trivial⟩

end Becoming.LobDerivability
