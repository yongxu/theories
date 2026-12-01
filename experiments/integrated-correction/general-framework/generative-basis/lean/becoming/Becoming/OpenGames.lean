import Becoming.HeldForReading
import Becoming.Kernel.Modal

/-!
# Open games: decisions wired in sequence and in parallel, and when a composite has an equilibrium

An open game from `X` to `Y` has strategies; a strategy plays an output in `Y` from an input in `X`
and passes back to the input side (`S`) what comes back on the output side (`R`), its coplay. It is
at equilibrium at an input `x` against a continuation `k : Y → R`, which says what comes back from
each output (`OpenGame`). Games compose in sequence (`seq`, the later game played on the earlier's
output and checked at the history played) and in parallel (`par`, each game checked against the
other's play). These are the deterministic forms of Ghani, Hedges, Winschel and Zahn. A decision
(`decision`) plays a move from a finite nonempty menu that may depend on the history it sees, and
is at equilibrium where its move is best there by a natural-number utility of what comes back: its
equilibrium is `HeldForReading.BestAt`.

* **Selections compose along sequential wiring (constructive).** A decision has a strategy at
  equilibrium at every history against every continuation, computed by `HeldForReading.bestOf`
  (`decision_uniform`, whose proof term is `HeldForReading.bestOf_best`). Where the later part has
  one strategy at equilibrium at every history (`UniformSelection`), a part solvable at every input
  placed before it gives a composite that is solvable: at every input in the perfect form
  (`seqPerfect_selection`, `seqPerfect_uniform`), whose later part is checked at every history, and
  so in the form checked at the history played (`seq_selection`). Hence every finite chain of
  decisions with finite nonempty history-dependent menus and natural-number utilities of one shared
  outcome has a profile at equilibrium at every history of every part, by backward induction
  (`PITerm.perfect_exists`). The perfect form checks the later part at every history of its input
  type, reached by some play or not. Given a selection of the earlier part, the perfect composite
  has an equilibrium at an input exactly where the later part has one strategy at equilibrium at
  every history (`seqPerfect_exists_iff`). These composition laws hold by unfolding the wiring;
  what they carry is the selection of a decision (`HeldForReading.bestOf_best`) and the witnesses
  below.
* **A threat at a history never reached (sharp).** In an entry game the profile "stay out; fight if
  entered" is at equilibrium in the form checked at the history played and not in the perfect form,
  and every perfect profile plays differently (`Entry.threat_nash`, `Entry.threat_not_perfect`,
  `Entry.perfect_iff`, `Entry.threat_play_unperfect`): the later mover's commitment at the history
  that does not occur is carried back by coplay and changes what the first selects. A credible
  off-path punishment, a perfect public equilibrium sustained by grim trigger, is the Mathlib-side
  counterpart (`ConstructiveSynthesis.APS.coop_grim_trigger_coalition2_step`,
  `coop_in_selfGenSet_of_threshold` in `ConstructiveSynthesis.APSSelfGeneration`, with its
  `one_shot_deviation_principle`).
* **No record of the play certifies equilibrium (the kernel's bus, recognized).** Two profiles with
  one play split on equilibrium, in both forms (`Entry.nash_not_read_off_play`,
  `Entry.perfect_not_read_off_play`). That meets the premises of `Kernel.Modal.agree_refutes_closed_cert`
  with the agreement "same play", so in the entry game no certificate closed under same play is
  sound and complete for equilibrium (`Entry.no_closed_cert`), and by
  `Kernel.Modal.exactSummary_iff_fibers` the play is no exact summary of equilibrium, in either form
  (`Entry.no_play_certificate`). Both are those kernel theorems instantiated, cases of the stock law
  and not new laws; what they add is that the entry game meets their premises. The general form for
  any open game is the kernel theorem instantiated and is not restated here.
* **Information decides existence (sharp).** Matching pennies, one move each from `{false, true}`,
  has no equilibrium in parallel (`Pennies.par_none`), though each part alone has a uniform
  selection, so parallel wiring does not keep solvability (`Pennies.par_does_not_keep_selection`).
  In sequence, where the second sees the first's move, backward induction solves it
  (`Pennies.wiring_decides_existence`). The uniformity premise of `seq_selection` binds: a later
  mover that does not read the history (`blindAfter`) has a strategy at equilibrium at each history
  but none at all of them (`Pennies.blind_not_uniform`), so in perfect sequence after the first the
  composite has no equilibrium (`Pennies.seqPerfect_blind_none`, by `seqPerfect_exists_iff`), and
  none in the form checked at the history played either (`Pennies.seq_blind_none`): selections of
  both parts do not give a sequential composite with an equilibrium (`Pennies.seq_needs_uniform`).

On menus that admit exactly the members of a finite nonempty list, the one-shot parallel composite
of two decisions is at equilibrium exactly at the stock's `EndogenousOrder.PureNash` (and, with
symmetric payoffs and one menu, `Weighting.MutualBest`); that bridge is in
`Becoming.OpenGamesOneShot`. Mixed equilibria, which need
the reals and a fixed-point theorem, are not stated here. No join by proof term with `RelSpan`,
`OplaxHistory`, `PolyComposition` or `OpenComposition` was found. In this encoding `seq` is
associative only up to re-bracketing of strategy types (`seq_assoc_iff`), so `OpenGame` is not given
as a `DoubleKernel.StrictDoubleCat` instance; no theorem here says it cannot be one.

The membership facts `false ∈ [false, true]` and `true ∈ [false, true]` are written with `List.Mem`'s
constructors; the stock's `PremiseRecognition.mem_false_true` states them for every `b`, and is not
imported here to keep this module's closure small.
-/

namespace Becoming.OpenGames

/-- **An open game** from `X` to `Y`: strategies, a play from each input, a coplay passing what comes
back on the output side (`R`) to the input side (`S`), and which strategies are at equilibrium at an
input against a continuation saying what comes back from each output. -/
structure OpenGame (X S Y R : Type) where
  Strat : Type
  play : Strat → X → Y
  coplay : Strat → X → R → S
  Equil : X → (Y → R) → Strat → Prop

section Wiring

variable {X S Y R Z Q X' S' Y' R' : Type}

/-- **Sequential wiring**: the later game is played on the earlier's output. The earlier is checked
against the continuation the later's play and coplay make, the later at the history played. -/
def seq (G : OpenGame X S Y R) (H : OpenGame Y R Z Q) : OpenGame X S Z Q where
  Strat := G.Strat × H.Strat
  play := fun p x => H.play p.2 (G.play p.1 x)
  coplay := fun p x q => G.coplay p.1 x (H.coplay p.2 (G.play p.1 x) q)
  Equil := fun x k p =>
    G.Equil x (fun y => H.coplay p.2 y (k (H.play p.2 y))) p.1 ∧ H.Equil (G.play p.1 x) k p.2

/-- **Perfect sequential wiring**: as `seq`, but the later game is checked at every history of its
input type, played or not. -/
def seqPerfect (G : OpenGame X S Y R) (H : OpenGame Y R Z Q) : OpenGame X S Z Q where
  Strat := G.Strat × H.Strat
  play := fun p x => H.play p.2 (G.play p.1 x)
  coplay := fun p x q => G.coplay p.1 x (H.coplay p.2 (G.play p.1 x) q)
  Equil := fun x k p =>
    G.Equil x (fun y => H.coplay p.2 y (k (H.play p.2 y))) p.1 ∧ ∀ y, H.Equil y k p.2

/-- **Parallel wiring**: both games are played side by side, each checked against the other's play. -/
def par (G : OpenGame X S Y R) (H : OpenGame X' S' Y' R') :
    OpenGame (X × X') (S × S') (Y × Y') (R × R') where
  Strat := G.Strat × H.Strat
  play := fun p x => (G.play p.1 x.1, H.play p.2 x.2)
  coplay := fun p x r => (G.coplay p.1 x.1 r.1, H.coplay p.2 x.2 r.2)
  Equil := fun x k p =>
    G.Equil x.1 (fun y => (k (y, H.play p.2 x.2)).1) p.1 ∧
      H.Equil x.2 (fun y' => (k (G.play p.1 x.1, y')).2) p.2

/-- **A decision** at a history `x` it sees: a move from the menu `first x :: more x`, recorded with
the history; what comes back passes through unchanged. It is at equilibrium at `x` where its move
is best there by the utility `u` of what comes back (`HeldForReading.BestAt`). -/
def decision {O : Type} (u : O → Nat) (first : X → Y) (more : X → List Y) :
    OpenGame X O (X × Y) O where
  Strat := X → Y
  play := fun σ x => (x, σ x)
  coplay := fun _ _ o => o
  Equil := fun x k σ => HeldForReading.BestAt (first x :: more x) (fun x' y => u (k (x', y))) σ x

/-- **A uniform selection**: for every continuation, one strategy at equilibrium at every input. -/
def UniformSelection (G : OpenGame X S Y R) : Type :=
  (k : Y → R) → { σ : G.Strat // ∀ x, G.Equil x k σ }

/-- **A selection**: for every input and continuation, a strategy at equilibrium there. -/
def Selection (G : OpenGame X S Y R) : Type :=
  (x : X) → (k : Y → R) → { σ : G.Strat // G.Equil x k σ }

/-- A uniform selection gives a selection. -/
def UniformSelection.pointwise {G : OpenGame X S Y R} (s : UniformSelection G) : Selection G :=
  fun x k => ⟨(s k).1, (s k).2 x⟩

/-- **A decision has a uniform selection**: at each history, the move valued highest on its finite
nonempty menu (`HeldForReading.bestOf`); its equilibrium is `HeldForReading.bestOf_best`. -/
def decision_uniform {O : Type} (u : O → Nat) (first : X → Y) (more : X → List Y) :
    UniformSelection (decision u first more) :=
  fun k => ⟨fun x => HeldForReading.bestOf (fun x' y => u (k (x', y))) x (first x) (more x),
    fun x => ⟨(HeldForReading.bestOf_best (fun x' y => u (k (x', y))) x (first x) (more x)).1,
      (HeldForReading.bestOf_best (fun x' y => u (k (x', y))) x (first x) (more x)).2⟩⟩

/-- **Uniform selections compose along perfect sequential wiring** (backward induction): the later
part's strategy is chosen first, then the earlier part's against the continuation it makes. -/
def seqPerfect_uniform {G : OpenGame X S Y R} {H : OpenGame Y R Z Q}
    (sG : UniformSelection G) (sH : UniformSelection H) : UniformSelection (seqPerfect G H) :=
  fun k =>
    let τ := sH k
    let σ := sG (fun y => H.coplay τ.1 y (k (H.play τ.1 y)))
    ⟨(σ.1, τ.1), fun x => ⟨σ.2 x, τ.2⟩⟩

/-- **A part solvable at each input, before one with a uniform selection, is solvable in the perfect
form.** -/
def seqPerfect_selection {G : OpenGame X S Y R} {H : OpenGame Y R Z Q}
    (sG : Selection G) (sH : UniformSelection H) : Selection (seqPerfect G H) :=
  fun x k =>
    let τ := sH k
    let σ := sG x (fun y => H.coplay τ.1 y (k (H.play τ.1 y)))
    ⟨(σ.1, τ.1), ⟨σ.2, τ.2⟩⟩

/-- A profile at equilibrium in the perfect form is at equilibrium in the form checked at the history
played. -/
theorem seqPerfect_equil_imp_seq {G : OpenGame X S Y R} {H : OpenGame Y R Z Q} {x : X} {k : Z → Q}
    {p : G.Strat × H.Strat} (h : (seqPerfect G H).Equil x k p) : (seq G H).Equil x k p :=
  ⟨h.1, h.2 (G.play p.1 x)⟩

/-- **A part solvable at each input, before one with a uniform selection, is solvable in sequence.** -/
def seq_selection {G : OpenGame X S Y R} {H : OpenGame Y R Z Q}
    (sG : Selection G) (sH : UniformSelection H) : Selection (seq G H) :=
  fun x k => ⟨(seqPerfect_selection sG sH x k).1, seqPerfect_equil_imp_seq (seqPerfect_selection sG sH x k).2⟩

/-- **A perfect sequential composite has an equilibrium exactly where the later part is solved at every
history by one strategy.** Given a selection of the earlier part, at an input `x` against `k` the
perfect composite has a profile at equilibrium iff the later part has one strategy at equilibrium at
every history of its input type against `k`. -/
theorem seqPerfect_exists_iff {G : OpenGame X S Y R} {H : OpenGame Y R Z Q} (sG : Selection G)
    {x : X} {k : Z → Q} : (∃ p, (seqPerfect G H).Equil x k p) ↔ ∃ τ, ∀ y, H.Equil y k τ :=
  ⟨fun ⟨p, h⟩ => ⟨p.2, h.2⟩,
   fun ⟨τ, hτ⟩ => ⟨((sG x fun y => H.coplay τ y (k (H.play τ y))).1, τ),
     (sG x fun y => H.coplay τ y (k (H.play τ y))).2, hτ⟩⟩

/-- Sequential wiring re-associates: the equilibrium of three games in sequence is the same however
they are bracketed. -/
theorem seq_assoc_iff {G : OpenGame X S Y R} {H : OpenGame Y R Z Q} {K : OpenGame Z Q X' S'}
    {x : X} {k : X' → S'} {σ : G.Strat} {τ : H.Strat} {ρ : K.Strat} :
    (seq (seq G H) K).Equil x k ((σ, τ), ρ) ↔ (seq G (seq H K)).Equil x k (σ, (τ, ρ)) :=
  ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

/-- Perfect sequential wiring re-associates; the history `G.play σ x` that is played inhabits the
middle type, so no other premise is needed. -/
theorem seqPerfect_assoc_iff {G : OpenGame X S Y R} {H : OpenGame Y R Z Q} {K : OpenGame Z Q X' S'}
    {x : X} {k : X' → S'} {σ : G.Strat} {τ : H.Strat} {ρ : K.Strat} :
    (seqPerfect (seqPerfect G H) K).Equil x k ((σ, τ), ρ) ↔
      (seqPerfect G (seqPerfect H K)).Equil x k (σ, (τ, ρ)) :=
  ⟨fun h => ⟨h.1.1, fun y => ⟨h.1.2 y, h.2⟩⟩,
   fun h => ⟨⟨h.1, fun y => (h.2 y).1⟩, (h.2 (G.play σ x)).2⟩⟩

/-- **A later mover that does not read the history**: one move from a fixed menu, recorded with the
history; at equilibrium at a history where that move is best there. -/
def blindAfter {O : Type} (u : O → Nat) (a : Y) (as : List Y) : OpenGame X O (X × Y) O where
  Strat := Y
  play := fun τ x => (x, τ)
  coplay := fun _ _ o => o
  Equil := fun x k τ =>
    HeldForReading.BestAt (a :: as) (fun (_ : Unit) y => u (k (x, y))) (fun _ => τ) ()

/-- A blind later mover has a selection at each history (by `HeldForReading.bestOf_best`). -/
def blindAfter_selection {O : Type} (u : O → Nat) (a : Y) (as : List Y) :
    Selection (blindAfter (X := X) u a as) :=
  fun x k => ⟨HeldForReading.bestOf (fun (_ : Unit) y => u (k (x, y))) () a as,
    ⟨(HeldForReading.bestOf_best (fun (_ : Unit) y => u (k (x, y))) () a as).1,
     (HeldForReading.bestOf_best (fun (_ : Unit) y => u (k (x, y))) () a as).2⟩⟩

/-- The first of two decisions played at once, from the menu `a :: as`, on a shared outcome pair. -/
def oneShotFirst {A : Type} (a : A) (as : List A) : OpenGame Unit (Nat × Nat) (Unit × A) (Nat × Nat) :=
  decision Prod.fst (fun _ => a) (fun _ => as)

/-- The second of two decisions played at once. -/
def oneShotSecond {A : Type} (a : A) (as : List A) : OpenGame Unit (Nat × Nat) (Unit × A) (Nat × Nat) :=
  decision Prod.snd (fun _ => a) (fun _ => as)

/-- **Two decisions at once**: the parallel composite of two decisions, the first from the menu
`a₁ :: as₁`, the second from `a₂ :: as₂`. -/
def oneShot {A : Type} (a₁ : A) (as₁ : List A) (a₂ : A) (as₂ : List A) :
    OpenGame (Unit × Unit) ((Nat × Nat) × (Nat × Nat)) ((Unit × A) × (Unit × A)) ((Nat × Nat) × (Nat × Nat)) :=
  par (oneShotFirst a₁ as₁) (oneShotSecond a₂ as₂)

/-- The continuation closing two decisions at once by payoffs `r₁`, `r₂` of both moves, the same pair
coming back to each. -/
def oneShotClose {A : Type} (r₁ r₂ : A → A → Nat) (h : (Unit × A) × (Unit × A)) :
    (Nat × Nat) × (Nat × Nat) :=
  ((r₁ h.1.2 h.2.2, r₂ h.1.2 h.2.2), (r₁ h.1.2 h.2.2, r₂ h.1.2 h.2.2))

end Wiring

/-! ## Finite chains of decisions -/

/-- **Finite chains of decisions**, wired in perfect sequence. -/
inductive PITerm : Type → Type → Type → Type → Type 1 where
  | dec {X Y O : Type} (u : O → Nat) (first : X → Y) (more : X → List Y) : PITerm X O (X × Y) O
  | andThen {X S Y R Z Q : Type} : PITerm X S Y R → PITerm Y R Z Q → PITerm X S Z Q

/-- The open game a chain of decisions denotes. -/
def PITerm.eval : {X S Y R : Type} → PITerm X S Y R → OpenGame X S Y R
  | _, _, _, _, .dec u first more => decision u first more
  | _, _, _, _, .andThen t₁ t₂ => seqPerfect t₁.eval t₂.eval

/-- Backward induction on a chain: a uniform selection, built from `decision_uniform` and
`seqPerfect_uniform`. -/
def PITerm.select : {X S Y R : Type} → (t : PITerm X S Y R) → UniformSelection t.eval
  | _, _, _, _, .dec u first more => decision_uniform u first more
  | _, _, _, _, .andThen t₁ t₂ => seqPerfect_uniform t₁.select t₂.select

/-- **Every finite chain of decisions has a perfect profile.** For finite nonempty menus that may
depend on the history and natural-number utilities of one shared outcome, against every
continuation, one profile is at equilibrium at every input, each later decision at every history of
its input type. -/
theorem PITerm.perfect_exists {X S Y R : Type} (t : PITerm X S Y R) (k : Y → R) :
    ∃ σ : t.eval.Strat, ∀ x, t.eval.Equil x k σ :=
  ⟨(t.select k).1, (t.select k).2⟩

/-! ## A threat at a history never reached -/

/-! **The entry game.** The first moves `false` (stay out) or `true` (enter); the second then moves
`false` (yield) or `true` (fight), also after "stay out". Utilities (first, second): stay out and yield
`(1, 3)`, stay out and fight `(1, 2)`, enter and yield `(2, 1)`, enter and fight `(0, 0)`. Unlike the
classic game, the second strictly prefers yielding after "stay out", `3` against `2`; that makes the
perfect profile unique (`perfect_iff`) and the perfect split of `perfect_not_read_off_play` possible. -/

namespace Entry

def utility : Bool → Bool → Nat × Nat
  | false, false => (1, 3)
  | false, true => (1, 2)
  | true, false => (2, 1)
  | true, true => (0, 0)

def first : OpenGame Unit (Nat × Nat) (Unit × Bool) (Nat × Nat) :=
  decision Prod.fst (fun _ => false) (fun _ => [true])

def second : OpenGame (Unit × Bool) (Nat × Nat) ((Unit × Bool) × Bool) (Nat × Nat) :=
  decision Prod.snd (fun _ => false) (fun _ => [true])

def close (h : (Unit × Bool) × Bool) : Nat × Nat := utility h.1.2 h.2

/-- Stay out; fight if entered, yield otherwise. -/
def threat : (Unit → Bool) × (Unit × Bool → Bool) := (fun _ => false, fun h => h.2)

/-- **The threat is at equilibrium where the later mover is checked at the history played**: staying
out is best for the first against "fight if entered", and yielding is best for the second after
"stay out". -/
theorem threat_nash : (seq first second).Equil () close threat :=
  ⟨⟨List.Mem.head _, fun a => match a with
      | false => fun _ => Nat.le_refl _
      | true => fun _ => by decide⟩,
   ⟨List.Mem.head _, fun b => match b with
      | false => fun _ => Nat.le_refl _
      | true => fun _ => by decide⟩⟩

/-- **The threat is not perfect**: after "enter", fighting gets the second `0` against `1` for
yielding. -/
theorem threat_not_perfect : ¬ (seqPerfect first second).Equil () close threat :=
  fun h => absurd ((h.2 ((), true)).2 false (List.Mem.head _)) (by decide)

theorem yield_after_entry : ∀ y : Bool,
    (∀ b, b ∈ [false, true] → (utility true b).2 ≤ (utility true y).2) → y = false
  | false, _ => rfl
  | true, m => absurd (m false (List.Mem.head _)) (by decide)

theorem yield_after_out : ∀ y : Bool,
    (∀ b, b ∈ [false, true] → (utility false b).2 ≤ (utility false y).2) → y = false
  | false, _ => rfl
  | true, m => absurd (m false (List.Mem.head _)) (by decide)

theorem enter_first (f : Bool → Bool) (ht : f true = false) (hf : f false = false) : ∀ s : Bool,
    (∀ a, a ∈ [false, true] → (utility a (f a)).1 ≤ (utility s (f s)).1) → s = true
  | true, _ => rfl
  | false, m => absurd (m true (List.Mem.tail _ (List.Mem.head _))) (by rw [ht, hf]; decide)

theorem enter_best (f : Bool → Bool) (ht : f true = false) (hf : f false = false) : ∀ s : Bool,
    s = true → ∀ a, a ∈ [false, true] → (utility a (f a)).1 ≤ (utility s (f s)).1
  | true, _, false, _ => by rw [ht, hf]; decide
  | true, _, true, _ => Nat.le_refl _
  | false, hs, _, _ => Bool.noConfusion hs

theorem yield_best : ∀ b y : Bool, y = false →
    ∀ b', b' ∈ [false, true] → (utility b b').2 ≤ (utility b y).2
  | _, true, hy, _, _ => Bool.noConfusion hy
  | false, false, _, false, _ => Nat.le_refl _
  | false, false, _, true, _ => by decide
  | true, false, _, false, _ => Nat.le_refl _
  | true, false, _, true, _ => by decide

/-- **The perfect profiles are exactly "enter; yield after either move".** -/
theorem perfect_iff (p : (Unit → Bool) × (Unit × Bool → Bool)) :
    (seqPerfect first second).Equil () close p ↔
      p.1 () = true ∧ p.2 ((), true) = false ∧ p.2 ((), false) = false :=
  ⟨fun h =>
    have ht := yield_after_entry (p.2 ((), true)) (h.2 ((), true)).2
    have hf := yield_after_out (p.2 ((), false)) (h.2 ((), false)).2
    ⟨enter_first (fun a => p.2 ((), a)) ht hf (p.1 ()) h.1.2, ht, hf⟩,
   fun ⟨h1, ht, hf⟩ =>
    ⟨⟨Eq.subst (motive := fun b => b ∈ [false, true]) h1.symm (List.Mem.tail _ (List.Mem.head _)),
      enter_best (fun a => p.2 ((), a)) ht hf (p.1 ()) h1⟩,
     fun y => match y with
      | ((), true) => ⟨Eq.subst (motive := fun b => b ∈ [false, true]) ht.symm (List.Mem.head _),
          yield_best true (p.2 ((), true)) ht⟩
      | ((), false) => ⟨Eq.subst (motive := fun b => b ∈ [false, true]) hf.symm (List.Mem.head _),
          yield_best false (p.2 ((), false)) hf⟩⟩⟩

/-- **No perfect profile plays what the threat plays**: the threat plays "stay out, yield", every
perfect profile enters. -/
theorem threat_play_unperfect : ∀ p, (seqPerfect first second).Equil () close p →
    (seqPerfect first second).play p () ≠ (seq first second).play threat () :=
  fun p h same => Bool.noConfusion (((perfect_iff p).mp h).1.symm.trans
    (congrArg (fun z : (Unit × Bool) × Bool => z.1.2) same : p.1 () = false))

/-- **Equilibrium is not read off the play, checked at the history played.** The threat and "stay out;
always yield" play alike, and only the threat is at equilibrium: against "always yield" the first
gains by entering, `2` against `1`. -/
theorem nash_not_read_off_play :
    (seq first second).play threat () = (seq first second).play (fun _ => false, fun _ => false) () ∧
      (seq first second).Equil () close threat ∧
      ¬ (seq first second).Equil () close (fun _ => false, fun _ => false) :=
  ⟨rfl, threat_nash, fun h => absurd (h.1.2 true (List.Mem.tail _ (List.Mem.head _))) (by decide)⟩

/-- **Perfection is not read off the play.** "Enter; always yield" and "enter; yield exactly after
entry" play alike, both are at equilibrium at the history played, and only the first is perfect:
the second fights after "stay out", where yielding gets `3` against `2`. -/
theorem perfect_not_read_off_play :
    (seqPerfect first second).play (fun _ => true, fun _ => false) () =
        (seqPerfect first second).play (fun _ => true, fun h => !h.2) () ∧
      (seqPerfect first second).Equil () close (fun _ => true, fun _ => false) ∧
      ¬ (seqPerfect first second).Equil () close (fun _ => true, fun h => !h.2) ∧
      (seq first second).Equil () close (fun _ => true, fun h => !h.2) :=
  ⟨rfl, (perfect_iff _).mpr ⟨rfl, rfl, rfl⟩,
   fun h => Bool.noConfusion ((perfect_iff _).mp h).2.2,
   ⟨⟨List.Mem.tail _ (List.Mem.head _), fun a => match a with
      | false => fun _ => by decide
      | true => fun _ => Nat.le_refl _⟩,
    ⟨List.Mem.head _, fun b => match b with
      | false => fun _ => Nat.le_refl _
      | true => fun _ => by decide⟩⟩⟩

/-- **In the entry game no certificate closed under same play is sound and complete for equilibrium**
at the history played. This is `Kernel.Modal.agree_refutes_closed_cert` instantiated, a case of the
kernel law; its premises are met by `nash_not_read_off_play`, which carries the content. -/
theorem no_closed_cert (cert : (seq first second).Strat → Prop)
    (closed : Kernel.Modal.Closed (fun p q => (seq first second).play p () = (seq first second).play q ()) cert) :
    ¬ ((∀ r, (seq first second).Equil () close r → cert r) ∧ (∀ r, cert r → (seq first second).Equil () close r)) :=
  (Kernel.Modal.agree_refutes_closed_cert
    (Agree := fun p q => (seq first second).play p () = (seq first second).play q ())
    (PropU := fun r => (seq first second).Equil () close r)
    (u₁ := threat) (u₂ := (fun _ => false, fun _ => false))
    nash_not_read_off_play.1 nash_not_read_off_play.2.1 nash_not_read_off_play.2.2 cert closed).2.2

/-- **In the entry game the play is no exact summary of equilibrium**, in either form. This is
`Kernel.Modal.exactSummary_iff_fibers` instantiated, a case of the kernel law: an exact summary would
make two profiles with one play agree on equilibrium, which `nash_not_read_off_play` and
`perfect_not_read_off_play` refute. -/
theorem no_play_certificate :
    (¬ Kernel.Modal.ExactSummary (fun (_ : Unit) r => (seq first second).Equil () close r)
        (fun r => (seq first second).play r ())) ∧
      (¬ Kernel.Modal.ExactSummary (fun (_ : Unit) r => (seqPerfect first second).Equil () close r)
        (fun r => (seqPerfect first second).play r ())) :=
  ⟨fun h => nash_not_read_off_play.2.2
      ((((Kernel.Modal.exactSummary_iff_fibers _ _).mp h) threat (fun _ => false, fun _ => false)
        nash_not_read_off_play.1 ()).mp nash_not_read_off_play.2.1),
   fun h => perfect_not_read_off_play.2.2.1
      ((((Kernel.Modal.exactSummary_iff_fibers _ _).mp h) (fun _ => true, fun _ => false)
        (fun _ => true, fun h => !h.2) perfect_not_read_off_play.1 ()).mp perfect_not_read_off_play.2.1)⟩

def firstSel : UniformSelection first :=
  decision_uniform (X := Unit) (O := Nat × Nat) Prod.fst (fun _ => false) (fun _ => [true])

def secondSel : UniformSelection second :=
  decision_uniform (X := Unit × Bool) (O := Nat × Nat) Prod.snd (fun _ => false) (fun _ => [true])

/-- **The profile backward induction builds enters and yields after either move**: the selection
composed from the two decisions' selections is perfect by its construction, so by `perfect_iff` it is
the one perfect profile. -/
theorem selected_enters :
    ((seqPerfect_uniform firstSel secondSel) close).1.1 () = true ∧
      ((seqPerfect_uniform firstSel secondSel) close).1.2 ((), true) = false ∧
      ((seqPerfect_uniform firstSel secondSel) close).1.2 ((), false) = false :=
  (perfect_iff _).mp (((seqPerfect_uniform firstSel secondSel) close).2 ())

end Entry

/-! ## Information decides existence -/

/-! **Matching pennies.** Each moves `false` or `true`; the first gets `1` where the moves match, the
second where they differ. -/

namespace Pennies

def utility : Bool → Bool → Nat × Nat
  | false, false => (1, 0)
  | true, true => (1, 0)
  | false, true => (0, 1)
  | true, false => (0, 1)

def first : OpenGame Unit (Nat × Nat) (Unit × Bool) (Nat × Nat) := oneShotFirst false [true]

/-- The second, moving without seeing the first. -/
def blind : OpenGame Unit (Nat × Nat) (Unit × Bool) (Nat × Nat) := oneShotSecond false [true]

/-- The second, moving after seeing the first. -/
def sees : OpenGame (Unit × Bool) (Nat × Nat) ((Unit × Bool) × Bool) (Nat × Nat) :=
  decision Prod.snd (fun _ => false) (fun _ => [true])

def closePar : (Unit × Bool) × (Unit × Bool) → (Nat × Nat) × (Nat × Nat) :=
  oneShotClose (fun a b => (utility a b).1) (fun a b => (utility a b).2)

def closeSeq (h : (Unit × Bool) × Bool) : Nat × Nat := utility h.1.2 h.2

def firstSel : UniformSelection first :=
  decision_uniform (X := Unit) (O := Nat × Nat) Prod.fst (fun _ => false) (fun _ => [true])

def blindSel : UniformSelection blind :=
  decision_uniform (X := Unit) (O := Nat × Nat) Prod.snd (fun _ => false) (fun _ => [true])

def seesSel : UniformSelection sees :=
  decision_uniform (X := Unit × Bool) (O := Nat × Nat) Prod.snd (fun _ => false) (fun _ => [true])

/-- No pair of moves has both at a best response: where they match the second gains by changing,
where they differ the first does. -/
theorem no_mutual_best (s t : Bool)
    (m1 : ∀ a, a ∈ [false, true] → (utility a t).1 ≤ (utility s t).1)
    (m2 : ∀ b, b ∈ [false, true] → (utility s b).2 ≤ (utility s t).2) : False :=
  match s, t, m1, m2 with
  | false, false, _, m2 => absurd (m2 true (List.Mem.tail _ (List.Mem.head _))) (by decide)
  | true, true, _, m2 => absurd (m2 false (List.Mem.head _)) (by decide)
  | false, true, m1, _ => absurd (m1 true (List.Mem.tail _ (List.Mem.head _))) (by decide)
  | true, false, m1, _ => absurd (m1 false (List.Mem.head _)) (by decide)

/-- **In parallel, matching pennies has no equilibrium.** -/
theorem par_none : ∀ p, ¬ (par first blind).Equil ((), ()) closePar p :=
  fun p h => no_mutual_best (p.1 ()) (p.2 ()) h.1.2 h.2.2

/-- **The wiring decides existence.** With the second seeing the first, backward induction gives a
perfect profile; with neither seeing the other, there is no equilibrium. -/
theorem wiring_decides_existence :
    (∀ x, (seqPerfect first sees).Equil x closeSeq ((seqPerfect_uniform firstSel seesSel) closeSeq).1) ∧
      (∀ p, ¬ (par first blind).Equil ((), ()) closePar p) :=
  ⟨((seqPerfect_uniform firstSel seesSel) closeSeq).2, par_none⟩

/-- **Parallel wiring does not keep solvability**: two games each with a uniform selection can have a
parallel composite with no equilibrium. -/
theorem par_does_not_keep_selection : ¬ (∀ (G H : OpenGame Unit (Nat × Nat) (Unit × Bool) (Nat × Nat)),
    UniformSelection G → UniformSelection H → ∀ x k, ∃ p, (par G H).Equil x k p) :=
  fun all => match all first blind firstSel blindSel ((), ()) closePar with
    | ⟨p, h⟩ => par_none p h

/-- **A blind later mover has no uniform selection**: after each move of the first, it is best to
differ from it, and one move cannot differ from both. -/
theorem blind_not_uniform :
    ¬ ∃ τ, ∀ y, (blindAfter (X := Unit × Bool) (O := Nat × Nat) Prod.snd false [true]).Equil y closeSeq τ :=
  fun ⟨τ, h⟩ => match τ, h with
    | false, h => absurd ((h ((), false)).2 true (List.Mem.tail _ (List.Mem.head _))) (by decide)
    | true, h => absurd ((h ((), true)).2 false (List.Mem.head _)) (by decide)

/-- **In perfect sequence after the first, a blind second leaves no equilibrium**: by
`seqPerfect_exists_iff` it would need one move best after both of the first's moves, which
`blind_not_uniform` refutes. -/
theorem seqPerfect_blind_none :
    ∀ p, ¬ (seqPerfect first (blindAfter (X := Unit × Bool) (O := Nat × Nat) Prod.snd false [true])).Equil
      () closeSeq p :=
  fun p h => blind_not_uniform ((seqPerfect_exists_iff firstSel.pointwise).mp ⟨p, h⟩)

/-- **In sequence after the first, a blind second leaves no equilibrium** at the history played either. -/
theorem seq_blind_none :
    ∀ p, ¬ (seq first (blindAfter (X := Unit × Bool) (O := Nat × Nat) Prod.snd false [true])).Equil () closeSeq p :=
  fun p h => no_mutual_best (p.1 ()) p.2 h.1.2 h.2.2

/-- **The uniformity premise of `seq_selection` binds**: parts each with a selection (at each input and
continuation, a strategy at equilibrium there, which may differ from input to input) can have a
sequential composite with no equilibrium. The witness is `first` followed by `blindAfter`. -/
theorem seq_needs_uniform : ¬ (∀ (G : OpenGame Unit (Nat × Nat) (Unit × Bool) (Nat × Nat))
    (H : OpenGame (Unit × Bool) (Nat × Nat) ((Unit × Bool) × Bool) (Nat × Nat)),
    Selection G → Selection H → ∀ x k, ∃ p, (seq G H).Equil x k p) :=
  fun all =>
    match all first (blindAfter (X := Unit × Bool) (O := Nat × Nat) Prod.snd false [true])
      firstSel.pointwise (blindAfter_selection (X := Unit × Bool) (O := Nat × Nat) Prod.snd false [true])
      () closeSeq with
    | ⟨p, h⟩ => seq_blind_none p h

end Pennies

end Becoming.OpenGames
