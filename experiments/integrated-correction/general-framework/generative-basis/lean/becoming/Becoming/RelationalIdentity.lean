import Becoming.ContinuedClasses

/-!
# Identity from a relation: continuations within a symmetry orbit

`World.fixed_iff` reads identity across a step off conservation: in a balanced world every naming
keeping the world balanced continues `c` as `c` exactly where no other relatum stands after the step
as `c` does. This module reads identity off a structure on the relata: two step-indexed families of
two-place relations, one read before each step and one after it, a one-place quantity being the case
whose second place is unused. It makes `fixed_iff` and `continues_as_alike` cases.

* **Keeping a structure.** A naming keeps a structure (`Reidentify.Keeps σ before after`) where,
  across each step, the relations after it read through the names after it are the relations before
  it read through the names before it. Every naming is read so; no premise is needed to carry a
  relation through a naming.
* **The coset law (the law).** Where some naming `τ` keeps a structure, the maps that are the
  continuation across the step from `t` of a naming keeping it are exactly `τ`'s continuation
  followed by a symmetry of the relations after that step (`continuations_coset`). One relatum at a
  time: the relata a keeping naming can continue `c` as are the orbit, under the symmetries of the
  relations after the step, of `τ`'s continuation of `c` (`continues_as_coset`). Beyond `τ` keeping
  the structure at every step, no premise on the world's own naming or on equality of relata. The
  witness naming twists `τ`'s new names after `t` (`Reidentify.twistAfter`).
* **The orbit law (its case).** Where the world's own naming keeps the structure (`held`: after each
  step the relations are those before it), it is `τ`, and the relata a keeping naming can continue
  `c` as are the orbit of `c` itself (`continues_as_iff`); so `c` is continued as itself by every
  keeping naming exactly where no symmetry moves it (`fixed_iff_orbit`). `held` cannot be dropped
  from `fixed_iff_orbit` (`orbit_law_needs_held`). The coset law reaches where `held` fails: in
  `Flipping.beyond_held` the relatum marked after each step is not the one marked before it, the
  world's own naming does not keep the structure, another naming does, and the law determines what
  each relatum is continued as (each as the other).
* **Twins.** Two relata related alike to every relatum (`RelatedAlike`, symmetric by
  `RelatedAlike.symm`) are exchanged by a symmetry (`RelatedAlike.symmetryOrbit`); under `held` a
  keeping naming continues `c` as its twin (`twin_continues`), so having no twin other than itself
  is necessary for being fixed (`fixed_no_twin`).
* **The wall.** On a directed three-cycle no two relata are twins and yet every relatum is moved by
  a naming keeping the cycle (`DirectedTriangle.wall`): having no twin is not sufficient.
* **Conservation as a case.** Conservation is a structure (`World.conservedBefore`,
  `World.standsAfter`): a naming keeps it exactly where it keeps the world balanced
  (`World.keeps_conservation_iff`, no premise), the world's own naming keeps it exactly where the
  world balances (`World.conservation_held_iff`), and its symmetry orbits are the classes of standing
  after the step (`World.orbit_standing_iff`). `World.fixed_iff_as_case` and
  `World.continues_as_alike_as_case` have the same statements as `World.fixed_iff` and
  `World.continues_as_alike` (checked by `rfl`) and are short calls (5 and 3 proof lines). The three
  conservation bridges they need take 23 proof lines (14, 2 and 7), while the landed proofs of
  `World.fixed_iff` and `World.continues_as_alike` take 4 and 2:
  this is a join by proof that adds lines, not a shorter proof.

**What is not shown.** Only conservation is instantiated. No theorem reads identity off a relation of
`World` such as `requires`, `need`, `draws`, `Feeds`, `Affects` or a reading, and none shows that any
naming keeps one of them. A structure whose relations after a step are not those before it carried
across by some naming is kept by no naming (for one relation `R` read as `before s = R s` and `after s = R (s+1)`, `held`
says `R` never changes); then no continuation is admitted and "fixed" holds
vacuously. Only one-to-one continuations are covered (`Reidentify`): no splits or merges. The twins
results and `orbit_standing_iff` take decidable equality of relata, and no witness shows it is needed.
Nothing selects a continuation where a symmetry moves a relatum.

Every declaration has an empty axiom report. No ethical predicate, ranking or axiom occurs.
-/

namespace Becoming

variable {X X' Y I : Type}

/-! ## Keeping a structure, and its symmetries -/

/-- **A naming keeps a structure** across every step: after the step from `s`, the relations
`after s` read through the names after the step are the relations `before s` read through the names
before it. -/
def Reidentify.Keeps (σ : Reidentify X X') (before after : Nat → I → X → X → Prop) : Prop :=
  ∀ s i x y, after s i (σ.old (s + 1) x) (σ.old (s + 1) y) ↔ before s i (σ.old s x) (σ.old s y)

/-- `d` lies in `c`'s orbit under the symmetries of the relations `E`: a map of the relata onto
themselves, with an inverse, keeping every relation of `E`, carries `c` to `d`. -/
def SymmetryOrbit (E : I → X → X → Prop) (c d : X) : Prop :=
  ∃ p p' : X → X, (∀ a, p' (p a) = a) ∧ (∀ a, p (p' a) = a) ∧
    (∀ i a b, E i (p a) (p b) ↔ E i a b) ∧ p c = d

/-- Where a map `o'` is a symmetry `q` of `E` after a map `o`, `E` read through `o'` is `E` read
through `o`. -/
theorem keeps_through {E : I → X → X → Prop} {o o' : Y → X} {q : X → X}
    (step : ∀ x, o' x = q (o x)) (symmetry : ∀ i a b, E i (q a) (q b) ↔ E i a b) (i : I) (x y : Y) :
    E i (o' x) (o' y) ↔ E i (o x) (o y) :=
  Eq.mpr (congrArg (fun P => P ↔ E i (o x) (o y)) (congr (congrArg (E i) (step x)) (step y)))
    (symmetry i (o x) (o y))

theorem turn_inverse {p q : X → X} (inverse : ∀ a, p (q a) = a) : ∀ b a, turn p b (turn q b a) = a
  | true, a => inverse a
  | false, _ => rfl

/-- Across the step from `t`, a naming keeping a structure carries the relations before the step
onto those after it: its continuation is an isomorphism from `before t` to `after t`. -/
theorem Reidentify.Keeps.across {σ : Reidentify X X'} {before after : Nat → I → X → X → Prop}
    (keeps : σ.Keeps before after) (t : Nat) (i : I) (a b : X) :
    after t i (σ.old (t + 1) (σ.new t a)) (σ.old (t + 1) (σ.new t b)) ↔ before t i a b :=
  Eq.mp (congrArg (fun P => after t i (σ.old (t + 1) (σ.new t a)) (σ.old (t + 1) (σ.new t b)) ↔ P)
    (congr (congrArg (before t i) (σ.old_new t a)) (σ.old_new t b))) (keeps t i (σ.new t a) (σ.new t b))

/-- A naming's continuation across a step, undone by the continuation read backward. -/
theorem Reidentify.back_across (σ : Reidentify X X') (t : Nat) (a : X) :
    σ.old t (σ.new (t + 1) (σ.old (t + 1) (σ.new t a))) = a :=
  (congrArg (σ.old t) (σ.new_old (t + 1) (σ.new t a))).trans (σ.old_new t a)

/-- The continuation read backward, undone by the continuation. -/
theorem Reidentify.forth_across (σ : Reidentify X X') (t : Nat) (a : X) :
    σ.old (t + 1) (σ.new t (σ.old t (σ.new (t + 1) a))) = a :=
  (congrArg (σ.old (t + 1)) (σ.new_old t (σ.new (t + 1) a))).trans (σ.old_new (t + 1) a)

/-- `τ` with its new names twisted by `q` at every step after `t`: up to step `t` each name names
what it names under `τ`, and after it the name `x` names what `q x` names under `τ`. It generalises
`Reidentify.exchangeAfter`, which is the case where `τ` is the identity naming and `q` a
transposition (`Reidentify.exchangeAfter_eq_twistAfter`, by `rfl`). -/
def Reidentify.twistAfter (τ : Reidentify X X') (t : Nat) (q q' : X' → X')
    (back : ∀ x, q' (q x) = x) (forth : ∀ x, q (q' x) = x) : Reidentify X X' :=
  ⟨fun s x => τ.old s (turn q (stepBeyond t s) x), fun s f => turn q' (stepBeyond t s) (τ.new s f),
   fun s f => (congrArg (τ.old s) (turn_inverse forth (stepBeyond t s) (τ.new s f))).trans
     (τ.old_new s f),
   fun s x => (congrArg (turn q' (stepBeyond t s)) (τ.new_old s (turn q (stepBeyond t s) x))).trans
     (turn_inverse back (stepBeyond t s) x)⟩

/-- `Reidentify.exchangeAfter` is `twistAfter` of the identity naming by a transposition. -/
theorem Reidentify.exchangeAfter_eq_twistAfter [DecidableEq X] (t : Nat) (c d : X) :
    Reidentify.exchangeAfter t c d =
      (Reidentify.rename (fun x => x) (fun x => x) (fun _ => rfl) (fun _ => rfl)).twistAfter t
        (transpose c d) (transpose c d) (transpose_transpose c d) (transpose_transpose c d) :=
  rfl

/-- **The coset law.** Where a naming `τ` keeps a structure, a map `f` of the relata is the
continuation across the step from `t` of some naming keeping the structure exactly where `f` is
`τ`'s continuation across that step followed by a symmetry of the relations after the step. Beyond
`τ` keeping the structure at every step, no premise on the world's own naming or on equality of
relata. The witness naming twists `τ`'s new names after `t` (`Reidentify.twistAfter`). -/
theorem continuations_coset {before after : Nat → I → X → X → Prop} {τ : Reidentify X X'}
    (kept : τ.Keeps before after) (t : Nat) (f : X → X) :
    (∃ σ : Reidentify X X', σ.Keeps before after ∧ ∀ c, σ.old (t + 1) (σ.new t c) = f c) ↔
      ∃ p p' : X → X, (∀ a, p' (p a) = a) ∧ (∀ a, p (p' a) = a) ∧
        (∀ i a b, after t i (p a) (p b) ↔ after t i a b) ∧
        ∀ c, f c = p (τ.old (t + 1) (τ.new t c)) :=
  ⟨fun ⟨σ, keeps, carried⟩ =>
    ⟨fun a => σ.old (t + 1) (σ.new t (τ.old t (τ.new (t + 1) a))),
     fun a => τ.old (t + 1) (τ.new t (σ.old t (σ.new (t + 1) a))),
     fun a => (congrArg (fun u => τ.old (t + 1) (τ.new t u))
       (σ.back_across t (τ.old t (τ.new (t + 1) a)))).trans (τ.forth_across t a),
     fun a => (congrArg (fun u => σ.old (t + 1) (σ.new t u))
       (τ.back_across t (σ.old t (σ.new (t + 1) a)))).trans (σ.forth_across t a),
     fun i a b => (keeps.across t i _ _).trans (Eq.mp (congrArg
       (fun P => before t i (τ.old t (τ.new (t + 1) a)) (τ.old t (τ.new (t + 1) b)) ↔ P)
       (congr (congrArg (after t i) (τ.forth_across t a)) (τ.forth_across t b)))
       (kept.across t i _ _).symm),
     fun c => (carried c).symm.trans
       (congrArg (fun u => σ.old (t + 1) (σ.new t u)) (τ.back_across t c)).symm⟩,
   fun ⟨p, p', back, forth, symmetry, carried⟩ =>
    have q_back : ∀ x, τ.new (t + 1) (p' (τ.old (t + 1) (τ.new (t + 1) (p (τ.old (t + 1) x))))) = x :=
      fun x => (congrArg (fun u => τ.new (t + 1) (p' u)) (τ.old_new (t + 1) (p (τ.old (t + 1) x)))).trans
        ((congrArg (τ.new (t + 1)) (back (τ.old (t + 1) x))).trans (τ.new_old (t + 1) x))
    have q_forth : ∀ x, τ.new (t + 1) (p (τ.old (t + 1) (τ.new (t + 1) (p' (τ.old (t + 1) x))))) = x :=
      fun x => (congrArg (fun u => τ.new (t + 1) (p u)) (τ.old_new (t + 1) (p' (τ.old (t + 1) x)))).trans
        ((congrArg (τ.new (t + 1)) (forth (τ.old (t + 1) x))).trans (τ.new_old (t + 1) x))
    have step : ∀ x, τ.old (t + 1) (τ.new (t + 1) (p (τ.old (t + 1) x))) = p (τ.old (t + 1) x) :=
      fun x => τ.old_new (t + 1) (p (τ.old (t + 1) x))
    let q : X' → X' := fun x => τ.new (t + 1) (p (τ.old (t + 1) x))
    let q' : X' → X' := fun x => τ.new (t + 1) (p' (τ.old (t + 1) x))
    ⟨Reidentify.twistAfter τ t q q' q_back q_forth,
     fun s i x y => match Nat.decEq s t with
      | isTrue same => Eq.subst (motive := fun s =>
            after s i (τ.old (s + 1) (turn q (stepBeyond t (s + 1)) x))
              (τ.old (s + 1) (turn q (stepBeyond t (s + 1)) y)) ↔
            before s i (τ.old s (turn q (stepBeyond t s) x)) (τ.old s (turn q (stepBeyond t s) y)))
          same.symm
          (Eq.subst (motive := fun b => after t i (τ.old (t + 1) (turn q b x))
              (τ.old (t + 1) (turn q b y)) ↔
              before t i (τ.old t (turn q (stepBeyond t t) x)) (τ.old t (turn q (stepBeyond t t) y)))
            (stepBeyond_next t).symm
            (Eq.subst (motive := fun b => after t i (τ.old (t + 1) (q x)) (τ.old (t + 1) (q y)) ↔
                before t i (τ.old t (turn q b x)) (τ.old t (turn q b y)))
              (stepBeyond_self t).symm
              ((keeps_through (o := τ.old (t + 1)) (o' := fun x => τ.old (t + 1) (q x)) step
                symmetry i x y).trans (kept t i x y))))
      | isFalse other => Eq.subst (motive := fun b =>
            after s i (τ.old (s + 1) (turn q b x)) (τ.old (s + 1) (turn q b y)) ↔
            before s i (τ.old s (turn q (stepBeyond t s) x)) (τ.old s (turn q (stepBeyond t s) y)))
          (stepBeyond_step t s other).symm
          (kept s i (turn q (stepBeyond t s) x) (turn q (stepBeyond t s) y)),
     fun c => (congrArg (τ.old (t + 1)) (Eq.subst (motive := fun b =>
        turn q b (turn q' (stepBeyond t t) (τ.new t c)) = q (τ.new t c)) (stepBeyond_next t).symm
        (congrArg q (Eq.subst (motive := fun b => turn q' b (τ.new t c) = τ.new t c)
          (stepBeyond_self t).symm rfl)))).trans ((step (τ.new t c)).trans (carried c).symm)⟩⟩

/-- **The coset law, one relatum at a time** (a corollary of `continuations_coset`). Where a naming
`τ` keeps a structure, a naming keeping it continues `c` as `d` across the step from `t` exactly
where a symmetry of the relations after the step carries `τ`'s continuation of `c` to `d`. -/
theorem continues_as_coset {before after : Nat → I → X → X → Prop} {τ : Reidentify X X'}
    (kept : τ.Keeps before after) (t : Nat) (c d : X) :
    (∃ σ : Reidentify X X', σ.Keeps before after ∧ σ.old (t + 1) (σ.new t c) = d) ↔
      SymmetryOrbit (after t) (τ.old (t + 1) (τ.new t c)) d :=
  ⟨fun ⟨σ, keeps, carried⟩ =>
    match (continuations_coset kept t _).mp ⟨σ, keeps, fun _ => rfl⟩ with
    | ⟨p, p', back, forth, symmetry, through⟩ =>
      ⟨p, p', back, forth, symmetry, (through c).symm.trans carried⟩,
   fun ⟨p, p', back, forth, symmetry, carried⟩ =>
    match (continuations_coset kept t (fun a => p (τ.old (t + 1) (τ.new t a)))).mpr
        ⟨p, p', back, forth, symmetry, fun _ => rfl⟩ with
    | ⟨σ, keeps, through⟩ => ⟨σ, keeps, (through c).trans carried⟩⟩

/-! ## The orbit law: the coset through the world's own naming -/

section Orbit

variable {before after : Nat → I → X → X → Prop}

/-- **The orbit law**, the case of the coset law where `τ` is the world's own naming: where it keeps
a structure (`held`), a naming keeping the structure continues `c` as `d` across the step from `t`
exactly where a symmetry of the relations after the step carries `c` to `d`. -/
theorem continues_as_iff (held : ∀ s i a b, after s i a b ↔ before s i a b) (t : Nat) (c d : X) :
    (∃ σ : Reidentify X X, σ.Keeps before after ∧ σ.old (t + 1) (σ.new t c) = d) ↔
      SymmetryOrbit (after t) c d :=
  continues_as_coset (τ := Reidentify.rename (fun x => x) (fun x => x) (fun _ => rfl) (fun _ => rfl))
    held t c d

/-- **Identity from a structure.** Where the world's own naming keeps a structure, every naming
keeping it continues `c` as itself across the step from `t` exactly where no symmetry of the
relations after the step moves `c`. -/
theorem fixed_iff_orbit (held : ∀ s i a b, after s i a b ↔ before s i a b) (t : Nat) (c : X) :
    (∀ σ : Reidentify X X, σ.Keeps before after → σ.old (t + 1) (σ.new t c) = c) ↔
      ∀ d, SymmetryOrbit (after t) c d → d = c :=
  ⟨fun fixed d moved => match (continues_as_iff held t c d).mpr moved with
     | ⟨σ, keeps, carried⟩ => carried.symm.trans (fixed σ keeps),
   fun apart σ keeps => apart _ ((continues_as_iff held t c _).mp ⟨σ, keeps, rfl⟩)⟩

end Orbit

/-- **`held` cannot be dropped from `fixed_iff_orbit`.** In one instance, on `Bool`, where no naming
keeps a structure (so neither does the world's own), every relatum is continued as itself by every
naming keeping it, vacuously, although a symmetry of the relations after the step moves it. -/
theorem orbit_law_needs_held :
    (∀ σ : Reidentify Bool Bool,
      σ.Keeps (fun _ (_ : Unit) _ _ => False) (fun _ _ _ _ => True) → σ.old 1 (σ.new 0 true) = true) ∧
    SymmetryOrbit (fun (_ : Unit) (_ _ : Bool) => True) true false :=
  ⟨fun _ keeps => False.elim ((keeps 0 () true true).mp trivial),
   ⟨not, not, fun | true => rfl | false => rfl, fun | true => rfl | false => rfl,
    fun _ _ _ => Iff.rfl, rfl⟩⟩

/-! ## Beyond `held`: a structure the world's own naming does not keep -/

namespace Flipping

/-- Before each step, the relatum `true` is marked. -/
def before : Nat → Unit → Bool → Bool → Prop := fun _ _ a _ => a = true

/-- After each step, the relatum `false` is marked. -/
def after : Nat → Unit → Bool → Bool → Prop := fun _ _ a _ => a = false

/-- The naming that exchanges the two relata at every odd step. -/
def naming : Reidentify Bool Bool :=
  .exchanging odd not (fun | true => rfl | false => rfl)

theorem flip_keeps : ∀ b x, turn not (!b) x = false ↔ turn not b x = true
  | false, true => ⟨fun _ => rfl, fun _ => rfl⟩
  | false, false => ⟨fun same => Bool.noConfusion same, fun same => Bool.noConfusion same⟩
  | true, true => ⟨fun same => Bool.noConfusion same, fun same => Bool.noConfusion same⟩
  | true, false => ⟨fun _ => rfl, fun _ => rfl⟩

theorem flip_across : ∀ b x, turn not (!b) (turn not b x) = not x
  | true, _ => rfl
  | false, _ => rfl

/-- Every symmetry of the relation after a step is the identity. -/
theorem symmetry_still {p : Bool → Bool} (symmetry : ∀ a, p a = false ↔ a = false) : ∀ a, p a = a
  | false => (symmetry false).mpr rfl
  | true => match hp : p true with
    | true => rfl
    | false => Bool.noConfusion ((symmetry true).mp hp)

/-- **The coset law reaches beyond `held`.** On `Bool`, with `true` marked before every step and
`false` after it, the naming exchanging the relata at every odd step keeps the structure, the
world's own naming does not, and every naming keeping the structure continues each relatum as the
other across every step: the coset law fixes the continuation where the orbit law does not apply. -/
theorem beyond_held :
    naming.Keeps before after ∧
    ¬ (Reidentify.rename (fun x => x) (fun x => x) (fun _ => rfl) (fun _ => rfl)).Keeps before after ∧
    ∀ σ : Reidentify Bool Bool, σ.Keeps before after → ∀ t x, σ.old (t + 1) (σ.new t x) = not x :=
  have kept : naming.Keeps before after := fun s _ x _ => flip_keeps (odd s) x
  ⟨kept, fun keeps => Bool.noConfusion ((keeps 0 () true true).mpr rfl),
   fun σ keeps t x => match (continues_as_coset kept t x _).mp ⟨σ, keeps, rfl⟩ with
    | ⟨_, _, _, _, symmetry, carried⟩ =>
      carried.symm.trans ((symmetry_still (fun a => symmetry () a a) _).trans (flip_across (odd t) x))⟩

end Flipping

/-! ## Twins -/

/-- `c` and `d` are related alike to every relatum by the relations `E`: alike to themselves,
alike to each other in both directions, and alike to and from every other relatum. -/
def RelatedAlike (E : I → X → X → Prop) (c d : X) : Prop :=
  ∀ i, (E i c c ↔ E i d d) ∧ (E i c d ↔ E i d c) ∧
    ∀ x, ¬ x = c → ¬ x = d → (E i c x ↔ E i d x) ∧ (E i x c ↔ E i x d)

/-- Read through `q`, `E` is `E` at the images of `a` and `b`. -/
theorem iff_through {E : I → X → X → Prop} {q : X → X} {i : I} {a b a' b' : X}
    (ha : q a = a') (hb : q b = b') (same : E i a' b' ↔ E i a b) : E i (q a) (q b) ↔ E i a b :=
  Eq.mpr (congrArg (fun P => P ↔ E i a b) (congr (congrArg (E i) ha) hb)) same

/-- Being related alike is symmetric: where `c` is related alike to `d`, `d` is to `c`. -/
theorem RelatedAlike.symm {E : I → X → X → Prop} {c d : X} (alike : RelatedAlike E c d) :
    RelatedAlike E d c :=
  fun i => ⟨(alike i).1.symm, (alike i).2.1.symm,
    fun x not_d not_c => ⟨((alike i).2.2 x not_c not_d).1.symm, ((alike i).2.2 x not_c not_d).2.symm⟩⟩

section Twins

variable [DecidableEq X]

theorem transpose_cases (c d a : X) :
    (a = c ∧ transpose c d a = d) ∨ (a = d ∧ transpose c d a = c) ∨
      (¬ a = c ∧ ¬ a = d ∧ transpose c d a = a) :=
  match decEq a c with
  | isTrue same =>
    .inl ⟨same, Eq.subst (motive := fun u => transpose c d u = d) same.symm (transpose_left c d)⟩
  | isFalse not_c => match decEq a d with
    | isTrue same =>
      .inr (.inl ⟨same, Eq.subst (motive := fun u => transpose c d u = c) same.symm
        (transpose_right c d)⟩)
    | isFalse not_d => .inr (.inr ⟨not_c, not_d, transpose_other not_c not_d⟩)

/-- Exchanging two relata related alike to every relatum keeps every relation. -/
theorem RelatedAlike.symmetry {E : I → X → X → Prop} {c d : X} (alike : RelatedAlike E c d) :
    ∀ i a b, E i (transpose c d a) (transpose c d b) ↔ E i a b :=
  fun i a b => match a, b, transpose_cases c d a, transpose_cases c d b with
    | _, _, .inl ⟨rfl, ha⟩, .inl ⟨rfl, hb⟩ => iff_through ha hb (alike i).1.symm
    | _, _, .inl ⟨rfl, ha⟩, .inr (.inl ⟨rfl, hb⟩) => iff_through ha hb (alike i).2.1.symm
    | _, b, .inl ⟨rfl, ha⟩, .inr (.inr ⟨not_c, not_d, hb⟩) =>
      iff_through ha hb ((alike i).2.2 b not_c not_d).1.symm
    | _, _, .inr (.inl ⟨rfl, ha⟩), .inl ⟨rfl, hb⟩ => iff_through ha hb (alike i).2.1
    | _, _, .inr (.inl ⟨rfl, ha⟩), .inr (.inl ⟨rfl, hb⟩) => iff_through ha hb (alike i).1
    | _, b, .inr (.inl ⟨rfl, ha⟩), .inr (.inr ⟨not_c, not_d, hb⟩) =>
      iff_through ha hb ((alike i).2.2 b not_c not_d).1
    | a, _, .inr (.inr ⟨not_c, not_d, ha⟩), .inl ⟨rfl, hb⟩ =>
      iff_through ha hb ((alike i).2.2 a not_c not_d).2.symm
    | a, _, .inr (.inr ⟨not_c, not_d, ha⟩), .inr (.inl ⟨rfl, hb⟩) =>
      iff_through ha hb ((alike i).2.2 a not_c not_d).2
    | _, _, .inr (.inr ⟨_, _, ha⟩), .inr (.inr ⟨_, _, hb⟩) => iff_through ha hb Iff.rfl

/-- **Twins share an orbit.** Two relata related alike to every relatum are exchanged by a symmetry. -/
theorem RelatedAlike.symmetryOrbit {E : I → X → X → Prop} {c d : X} (alike : RelatedAlike E c d) :
    SymmetryOrbit E c d :=
  ⟨transpose c d, transpose c d, transpose_transpose c d, transpose_transpose c d, alike.symmetry,
   transpose_left c d⟩

/-- **A relatum with a twin other than itself is not fixed.** Where the world's own naming keeps a
structure and `c` and `d` are related alike by the relations after the step from `t`, a naming
keeping the structure continues `c` as `d` (and, by `RelatedAlike.symm`, one continues `d` as `c`).
Decidable equality of relata is taken. -/
theorem twin_continues {before after : Nat → I → X → X → Prop}
    (held : ∀ s i a b, after s i a b ↔ before s i a b) {t : Nat} {c d : X}
    (alike : RelatedAlike (after t) c d) :
    ∃ σ : Reidentify X X, σ.Keeps before after ∧ σ.old (t + 1) (σ.new t c) = d :=
  (continues_as_iff held t c d).mpr alike.symmetryOrbit

/-- **Having no twin is necessary for being fixed.** Where the world's own naming keeps a structure
and every naming keeping it continues `c` as itself across the step from `t`, every relatum related
alike to `c` by the relations after the step is `c`. Decidable equality of relata is taken. -/
theorem fixed_no_twin {before after : Nat → I → X → X → Prop}
    (held : ∀ s i a b, after s i a b ↔ before s i a b) {t : Nat} {c : X}
    (fixed : ∀ σ : Reidentify X X, σ.Keeps before after → σ.old (t + 1) (σ.new t c) = c) :
    ∀ d, RelatedAlike (after t) c d → d = c :=
  fun _ alike => match twin_continues held alike with
    | ⟨σ, keeps, carried⟩ => carried.symm.trans (fixed σ keeps)

end Twins

/-! ## The wall: no twins, and every relatum moved -/

namespace DirectedTriangle

/-- Three relata. -/
inductive Node | first | second | third

/-- Each points to the next, around a cycle. -/
def next : Node → Node
  | .first => .second
  | .second => .third
  | .third => .first

/-- The one relation: `x` points to `y`. -/
def points (_ : Unit) (x y : Node) : Prop := next x = y

/-- The cycle, the same before and after every step. -/
def steady : Nat → Unit → Node → Node → Prop := fun _ => points

theorem next_three : ∀ x, next (next (next x)) = x
  | .first => rfl
  | .second => rfl
  | .third => rfl

theorem next_moves : ∀ x, ¬ next x = x
  | .first => fun same => Node.noConfusion same
  | .second => fun same => Node.noConfusion same
  | .third => fun same => Node.noConfusion same

/-- Turning the cycle keeps it. -/
theorem next_symmetry (x y : Node) : points () (next x) (next y) ↔ points () x y :=
  ⟨fun same => (next_three (next x)).symm.trans
     ((congrArg (fun z => next (next z)) same).trans (next_three y)),
   congrArg next⟩

/-- No two relata of the cycle are related alike to every relatum: between two of them it runs one
way only. -/
theorem no_twins : ∀ x y, RelatedAlike points x y → x = y
  | .first, .first, _ => rfl
  | .second, .second, _ => rfl
  | .third, .third, _ => rfl
  | .first, .second, alike => Node.noConfusion ((alike ()).2.1.mp rfl)
  | .first, .third, alike => Node.noConfusion ((alike ()).2.1.mpr rfl)
  | .second, .first, alike => Node.noConfusion ((alike ()).2.1.mpr rfl)
  | .second, .third, alike => Node.noConfusion ((alike ()).2.1.mp rfl)
  | .third, .first, alike => Node.noConfusion ((alike ()).2.1.mp rfl)
  | .third, .second, alike => Node.noConfusion ((alike ()).2.1.mpr rfl)

/-- **The wall.** On a directed three-cycle, the same before and after every step, no two relata are
twins, and yet across every step every relatum is continued as another by a naming keeping the
cycle. So for relations having no twin is not sufficient for being fixed; that it is necessary is
`fixed_no_twin` (under `held` and decidable equality of relata). -/
theorem wall (t : Nat) :
    (∀ x y, RelatedAlike points x y → x = y) ∧
      ∀ x, ∃ σ : Reidentify Node Node, σ.Keeps steady steady ∧ ¬ σ.old (t + 1) (σ.new t x) = x :=
  ⟨no_twins, fun x =>
    match (continues_as_iff (before := steady) (after := steady) (fun _ _ _ _ => Iff.rfl) t x
        (next x)).mpr ⟨next, fun z => next (next z), next_three, next_three,
          fun _ a b => next_symmetry a b, rfl⟩ with
    | ⟨σ, keeps, carried⟩ => ⟨σ, keeps, fun same => next_moves x (carried.symm.trans same)⟩⟩

end DirectedTriangle

/-! ## Conservation as a case -/

namespace World

variable (w : World)

/-- Conservation before the step from `s`: `a`, with what is taken from it and given to it across
the step, comes to standing `n` after it. (The second place is unused.) This is not a relation of the
configuration at `s` alone: it holds what is taken and given across the step, so it reads the
standing that conservation predicts after the step. -/
def conservedBefore : Nat → Nat → w.Relatum → w.Relatum → Prop :=
  fun s n a _ => n + w.flow.taken s a = w.web.level s a + w.flow.given s a

/-- Standing after the step from `s`: `a` stands at `n` after it. (The second place is unused.) -/
def standsAfter : Nat → Nat → w.Relatum → w.Relatum → Prop :=
  fun s n a _ => w.web.level (s + 1) a = n

variable {w} {R' : Type}

/-- **A naming keeps conservation exactly where it keeps the world balanced.** No premise. -/
theorem keeps_conservation_iff (σ : Reidentify w.Relatum R') :
    σ.Keeps w.conservedBefore w.standsAfter ↔ (w.reidentify σ).Balanced :=
  have conserving : σ.Keeps w.conservedBefore w.standsAfter ↔
      ∀ t c, w.Conserves t c (σ.old (t + 1) (σ.new t c)) :=
    ⟨fun keeps t c => Eq.subst (motive := fun g => w.Conserves t g (σ.old (t + 1) (σ.new t c)))
       (σ.old_new t c) ((keeps t (w.web.level (t + 1) (σ.old (t + 1) (σ.new t c)))
         (σ.new t c) (σ.new t c)).mp rfl),
     fun conserves s _ x _ =>
       have here : w.Conserves s (σ.old s x) (σ.old (s + 1) x) :=
         Eq.subst (motive := fun y => w.Conserves s (σ.old s x) (σ.old (s + 1) y)) (σ.new_old s x)
           (conserves s (σ.old s x))
       ⟨fun stands => Eq.subst (motive := fun m =>
           m + w.flow.taken s (σ.old s x) = w.web.level s (σ.old s x) + w.flow.given s (σ.old s x))
           stands here,
        fun conserved => add_right_cancel (w.flow.taken s (σ.old s x)) (here.trans conserved.symm)⟩⟩
  conserving.trans (balanced_reidentify_iff σ).symm

/-- **The world's own naming keeps conservation exactly where the world balances**: for conservation,
the premise `held` of the orbit law is balance. -/
theorem conservation_held_iff :
    (∀ s n a b, w.standsAfter s n a b ↔ w.conservedBefore s n a b) ↔ w.Balanced :=
  (keeps_conservation_iff (Reidentify.rename (fun x => x) (fun x => x) (fun _ => rfl) (fun _ => rfl))).trans
    (balanced_reidentify_iff _)

/-- **For one place, the symmetry orbit is the class of standing**: a symmetry of standing after the step from
`t` carries `c` to `d` exactly where `d` stands after it as `c` does. -/
theorem orbit_standing_iff [DecidableEq w.Relatum] {t : Nat} {c d : w.Relatum} :
    SymmetryOrbit (w.standsAfter t) c d ↔ w.web.level (t + 1) d = w.web.level (t + 1) c :=
  ⟨fun ⟨_, _, _, _, symmetry, carried⟩ =>
     Eq.subst (motive := fun e => w.web.level (t + 1) e = w.web.level (t + 1) c) carried
       ((symmetry (w.web.level (t + 1) c) c c).mpr rfl),
   fun alike =>
     have same : ∀ n, w.web.level (t + 1) c = n ↔ w.web.level (t + 1) d = n :=
       fun _ => ⟨fun h => alike.trans h, fun h => alike.symm.trans h⟩
     RelatedAlike.symmetryOrbit fun n => ⟨same n, same n, fun _ _ _ => ⟨same n, Iff.rfl⟩⟩⟩

/-- **`World.fixed_iff`, as a case of the orbit law.** The same statement as `World.fixed_iff`
(checked by `rfl`, `fixed_iff_same_statement`): in a balanced world, every naming keeping it balanced
continues `c` as `c` across the step from `t` exactly where every relatum standing after the step as
`c` does is `c`. The call is 5 proof lines; with the three conservation bridges (23 proof lines) it is
longer than the landed proof (4 lines): a join by proof, not a shorter proof. -/
theorem fixed_iff_as_case [dec : DecidableEq w.Relatum] (balanced : w.Balanced) (t : Nat) (c : w.Relatum) :
    (∀ σ : Reidentify w.Relatum w.Relatum, (w.reidentify σ).Balanced →
      σ.old (t + 1) (σ.new t c) = c) ↔
      ∀ d, w.web.level (t + 1) d = w.web.level (t + 1) c → d = c :=
  have orbit := fixed_iff_orbit (conservation_held_iff.mpr balanced) t c
  ⟨fun fixed d alike => orbit.mp (fun σ keeps => fixed σ ((keeps_conservation_iff σ).mp keeps)) d
     (orbit_standing_iff.mpr alike),
   fun apart σ kept => orbit.mpr (fun d moved => apart d (orbit_standing_iff.mp moved)) σ
     ((keeps_conservation_iff σ).mpr kept)⟩

/-- The two statements are one. -/
theorem fixed_iff_same_statement : @fixed_iff = @fixed_iff_as_case := rfl

/-- **`World.continues_as_alike`, as a case of the orbit law.** The same statement as
`World.continues_as_alike` (checked by `rfl`, `continues_as_alike_same_statement`): in a balanced
world, where `d` stands after the step from `t` as `c` does, a naming keeping the world balanced
continues `c` as `d`. The call is 3 proof lines, on the same bridges; the landed proof is 2. -/
theorem continues_as_alike_as_case [DecidableEq w.Relatum] (balanced : w.Balanced) {t : Nat}
    {c d : w.Relatum} (alike : w.web.level (t + 1) d = w.web.level (t + 1) c) :
    ∃ σ : Reidentify w.Relatum w.Relatum, (w.reidentify σ).Balanced ∧ σ.old (t + 1) (σ.new t c) = d :=
  match (continues_as_iff (conservation_held_iff.mpr balanced) t c d).mpr
      (orbit_standing_iff.mpr alike) with
  | ⟨σ, keeps, carried⟩ => ⟨σ, (keeps_conservation_iff σ).mp keeps, carried⟩

/-- The two statements are one. -/
theorem continues_as_alike_same_statement : @continues_as_alike = @continues_as_alike_as_case := rfl

end World

end Becoming
