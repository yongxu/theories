import Dao.Core.Meta

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# What a thing that is made again can hold by itself, and what it cannot

A state says which kinds, or which kinds at which places, are present. `F S` says what can be made
when `S` is there. In a run a part that is present and can be made now is still there next; a part
that cannot be made now may be lost or stay, in any order; a part that is absent and can be made may
appear now, later or never. Nothing is marked as the body, its edge or its
repair.

**Main theorem.** `whatSurelyRemains`: when parts only help, there is a largest part of `S` that
holds itself up. Every run from `S` keeps it, and some run from `S` ends exactly at it.

**Main theorem.** `atOnceOrNever`: let `K` make nothing outside itself. When parts only help, one
part taken out of `K` can come back exactly when what is left can already make it. So nothing starts
because of the loss.

**Main theorem.** `lateReturn`: let `K` make nothing outside itself, under any making rule. If a part
taken out of `K` cannot be made at once and is there again later, then on the way something was made
that `K` neither has nor makes, or the part itself was made while another part was missing too.

**Main theorem.** `outlineNotRestored`: in an ordered world where more never leads to less and all
places are alike, take a pattern that repeats up to a shift. A state that contains the pattern and a
shifted copy of it never fits inside one copy again, unless the two copies were the same.

**Main theorem.** `fireForgetsItsStart`: once parts use something up, this can fail. Every solid
block becomes the same moving pair, whatever its length.

**Assumes.** Finitely many kinds where a list `all` is given; one fixed making rule; making keeps up
with loss, since a part that can be made at the moment is not lost at that moment. In the
outline theorem a size that shifts do not change and that grows strictly with the state. In the fire
example food is used up where a part stands and is back one step later, and fire spreads one way only; both
are written in.

**Does not show.** How any such thing arose. The kinds, the making rule, the supply and the first
accident are all given. A state says only present or absent, so thinning out, amounts and a wall
made by the thing are outside it. `lateReturn` does not say that the new thing leads to the missing
part, which `Dao.Core.SelfKeeping.ComingBack` takes up, nor how such a rule comes to be, and it is silent on a part that its own absence lets be made
at once; `alarmAlone` shows that a response to loss need not repair. The unbounded line is not built
as a `World` here; only finitely many places are. The largest part that holds itself up is a list of kinds, not an individual: two bodies of
the same make are not told apart. The facts used are close to known ones on order-preserving
systems, siphons and autocatalytic sets, and no novelty is claimed.
-/

namespace Dao.Core.SelfKeeping.SelfKeeping

universe u v

variable {V : Type u}

/-! ## 1. Losses in any order -/

/-- Everything present in `S` is present in `T`. -/
def Sub (S T : V → Bool) : Prop := ∀ z, S z = true → T z = true

theorem subRefl (S : V → Bool) : Sub S S := fun _ h => h

theorem subTrans {S T U : V → Bool} (h : Sub S T) (k : Sub T U) : Sub S U :=
  fun z hz => k z (h z hz)

/-- Parts only help: more present never means less that can be made. -/
def Helps (F : (V → Bool) → V → Bool) : Prop := ∀ S T, Sub S T → Sub (F S) (F T)

/-- One moment of a run. A part that is present and can be made is there next; a part that is there
next was present or could be made. A part that is present and cannot be made may be lost or stay. -/
def Turn (F : (V → Bool) → V → Bool) (S S' : V → Bool) : Prop :=
  (∀ z, S z = true → F S z = true → S' z = true) ∧
    (∀ z, S' z = true → S z = true ∨ F S z = true)

/-- Any number of moments. -/
inductive Run (F : (V → Bool) → V → Bool) (S : V → Bool) : (V → Bool) → Prop
  | here : Run F S S
  | next {T T' : V → Bool} : Run F S T → Turn F T T' → Run F S T'

theorem runTrans {F : (V → Bool) → V → Bool} {S T U : V → Bool}
    (h : Run F S T) (k : Run F T U) : Run F S U := by
  induction k with
  | here => exact h
  | next _ t ih => exact Run.next ih t

/-- When parts only help, what holds itself up is never lost, whatever the order of losses. -/
theorem kept {F : (V → Bool) → V → Bool} (hF : Helps F) {U S T : V → Bool}
    (hU : Sub U (F U)) (hS : Sub U S) (r : Run F S T) : Sub U T := by
  induction r with
  | here => exact hS
  | next _ t ih => exact fun z hz => t.1 z (ih z hz) (hF _ _ ih z (hU z hz))

/-- The hardest moment: everything that cannot be made is lost and nothing new is made. -/
def worst (F : (V → Bool) → V → Bool) (S : V → Bool) : V → Bool := fun z => S z && F S z

theorem andLeft {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact h

theorem andRight {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

theorem andBoth {a b : Bool} (h : a = true) (k : b = true) : (a && b) = true := by
  rw [h, k]; rfl

theorem orCases {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a with
  | true => exact Or.inl rfl
  | false => exact Or.inr h

theorem orLeft {a b : Bool} (h : a = true) : (a || b) = true := by rw [h]; rfl

theorem orRight {a b : Bool} (h : b = true) : (a || b) = true := by
  rw [h]; cases a <;> rfl

theorem worstTurn (F : (V → Bool) → V → Bool) (S : V → Bool) : Turn F S (worst F S) :=
  ⟨fun _ h k => andBoth h k, fun _ h => Or.inl (andLeft h)⟩

/-- When parts only help, a state outlasts every order of losses exactly when it can make all of
itself. -/
theorem lastsIff {F : (V → Bool) → V → Bool} (hF : Helps F) (K : V → Bool) :
    (∀ T, Run F K T → Sub K T) ↔ Sub K (F K) :=
  ⟨fun h z hz => andRight (h _ (Run.next Run.here (worstTurn F K)) z hz),
    fun h _ r => kept hF h (subRefl K) r⟩

/-! ## 2. What surely remains -/

/-- How many of the listed parts are present. -/
def count (S : V → Bool) : List V → Nat
  | [] => 0
  | v :: l => match S v with
    | true => count S l + 1
    | false => count S l

theorem countLe (S : V → Bool) : ∀ l : List V, count S l ≤ l.length
  | [] => Nat.le_refl 0
  | v :: l => by
      show (match S v with | true => count S l + 1 | false => count S l) ≤ l.length + 1
      cases S v with
      | true => exact Nat.succ_le_succ (countLe S l)
      | false => exact Nat.le_succ_of_le (countLe S l)

theorem countMono {S T : V → Bool} (h : Sub S T) : ∀ l : List V, count S l ≤ count T l
  | [] => Nat.le_refl 0
  | v :: l => by
      show (match S v with | true => count S l + 1 | false => count S l) ≤
        (match T v with | true => count T l + 1 | false => count T l)
      cases hs : S v with
      | true => rw [h v hs]; exact Nat.succ_le_succ (countMono h l)
      | false =>
          cases T v with
          | true => exact Nat.le_succ_of_le (countMono h l)
          | false => exact countMono h l

/-- Over a list, either everything in `S` is in `T` or some listed part is missing. -/
theorem subOrMissingOn (S T : V → Bool) : ∀ l : List V,
    (∀ z, z ∈ l → S z = true → T z = true) ∨ ∃ z, S z = true ∧ T z = false
  | [] => Or.inl (fun _ h => nomatch h)
  | v :: l => by
      cases subOrMissingOn S T l with
      | inr h => exact Or.inr h
      | inl h =>
          cases hs : S v with
          | false =>
              refine Or.inl (fun z hz hS => ?_)
              cases hz with
              | head => exact Bool.noConfusion (hs.symm.trans hS)
              | tail _ m => exact h z m hS
          | true =>
              cases ht : T v with
              | false => exact Or.inr ⟨v, hs, ht⟩
              | true =>
                  refine Or.inl (fun z hz hS => ?_)
                  cases hz with
                  | head => exact ht
                  | tail _ m => exact h z m hS

theorem subOrMissing {all : List V} (hall : ∀ z, z ∈ all) (S T : V → Bool) :
    Sub S T ∨ ∃ z, S z = true ∧ T z = false := by
  cases subOrMissingOn S T all with
  | inl h => exact Or.inl (fun z hz => h z (hall z) hz)
  | inr h => exact Or.inr h

theorem countStrict {S T : V → Bool} (h : Sub S T) {z : V} (hz : T z = true)
    (hn : S z = false) : ∀ l : List V, z ∈ l → count S l < count T l
  | [], m => nomatch m
  | v :: l, m => by
      show (match S v with | true => count S l + 1 | false => count S l) <
        (match T v with | true => count T l + 1 | false => count T l)
      cases m with
      | head => rw [hz, hn]; exact Nat.succ_le_succ (countMono h l)
      | tail _ m =>
          have ih := countStrict h hz hn l m
          cases hs : S v with
          | true => rw [h v hs]; exact Nat.succ_le_succ ih
          | false =>
              cases T v with
              | true => exact Nat.le_succ_of_le ih
              | false => exact ih

theorem emptyOfCount {S : V → Bool} : ∀ l : List V, count S l = 0 → ∀ z, z ∈ l → S z = false
  | [], _, _, m => nomatch m
  | v :: l, h, z, m => by
      have h' : (match S v with | true => count S l + 1 | false => count S l) = 0 := h
      cases hs : S v with
      | true => rw [hs] at h'; exact Nat.noConfusion h'
      | false =>
          rw [hs] at h'
          cases m with
          | head => exact hs
          | tail _ m => exact emptyOfCount l h' z m

/-- The hardest moment, `n` times over. -/
def stage (F : (V → Bool) → V → Bool) (S : V → Bool) : Nat → V → Bool
  | 0 => S
  | n + 1 => worst F (stage F S n)

theorem stageRun (F : (V → Bool) → V → Bool) (S : V → Bool) : ∀ n, Run F S (stage F S n)
  | 0 => Run.here
  | n + 1 => Run.next (stageRun F S n) (worstTurn F _)

theorem stageSub (F : (V → Bool) → V → Bool) (S : V → Bool) : ∀ n, Sub (stage F S n) S
  | 0 => subRefl S
  | n + 1 => fun z h => stageSub F S n z (andLeft h)

theorem stageSettles {F : (V → Bool) → V → Bool} (hF : Helps F) {all : List V}
    (hall : ∀ z, z ∈ all) (S : V → Bool) : ∀ n,
    Sub (stage F S n) (F (stage F S n)) ∨ count (stage F S n) all + n ≤ all.length
  | 0 => Or.inr (countLe S all)
  | n + 1 => by
      have settle : Sub (stage F S n) (F (stage F S n)) →
          Sub (stage F S (n + 1)) (F (stage F S (n + 1))) := fun h z hz =>
        hF _ _ (fun w hw => andBoth hw (h w hw)) z (andRight hz)
      cases stageSettles hF hall S n with
      | inl h => exact Or.inl (settle h)
      | inr h =>
          cases subOrMissing hall (stage F S n) (F (stage F S n)) with
          | inl k => exact Or.inl (settle k)
          | inr k =>
              cases k with
              | intro z hz =>
                  have lost : stage F S (n + 1) z = false := by
                    show (stage F S n z && F (stage F S n) z) = false
                    rw [hz.1, hz.2]; rfl
                  have lt := countStrict (S := stage F S (n + 1)) (T := stage F S n)
                    (fun w hw => andLeft hw) hz.1 lost all (hall z)
                  refine Or.inr (Nat.le_trans ?_ h)
                  show count (stage F S (n + 1)) all + n + 1 ≤ count (stage F S n) all + n
                  rw [Nat.add_right_comm]
                  exact Nat.add_le_add_right lt n

/-- What is left after as many hardest moments as there are kinds. -/
def core (F : (V → Bool) → V → Bool) (all : List V) (S : V → Bool) : V → Bool :=
  stage F S all.length

theorem addLeSelf : ∀ l c : Nat, c + l ≤ l → c = 0
  | 0, _, h => Nat.le_antisymm h (Nat.zero_le _)
  | l + 1, c, h => addLeSelf l c (Nat.le_of_succ_le_succ h)

theorem coreHolds {F : (V → Bool) → V → Bool} (hF : Helps F) {all : List V}
    (hall : ∀ z, z ∈ all) (S : V → Bool) : Sub (core F all S) (F (core F all S)) := by
  cases stageSettles hF hall S all.length with
  | inl h => exact h
  | inr h =>
      have h0 : count (core F all S) all = 0 := addLeSelf _ _ h
      exact fun z hz => Bool.noConfusion ((emptyOfCount all h0 z (hall z)).symm.trans hz)

/-- When parts only help, `core` is the largest part of `S` that holds itself up; every run from `S`
keeps it; and some run from `S` ends exactly at it. -/
theorem whatSurelyRemains {F : (V → Bool) → V → Bool} (hF : Helps F) {all : List V}
    (hall : ∀ z, z ∈ all) (S : V → Bool) :
    Sub (core F all S) S ∧ Sub (core F all S) (F (core F all S)) ∧
      (∀ U, Sub U S → Sub U (F U) → Sub U (core F all S)) ∧
      (∀ T, Run F S T → Sub (core F all S) T) ∧ Run F S (core F all S) :=
  ⟨stageSub F S _, coreHolds hF hall S, fun _ hS hU => kept hF hU hS (stageRun F S _),
    fun _ r => kept hF (coreHolds hF hall S) (stageSub F S _) r, stageRun F S _⟩

/-! ## 3. Coming back -/

/-- Keep everything and add all that can be made, `n` times over. -/
def grown (F : (V → Bool) → V → Bool) (S : V → Bool) : Nat → V → Bool
  | 0 => S
  | n + 1 => fun z => grown F S n z || F (grown F S n) z

theorem grownRun (F : (V → Bool) → V → Bool) (S : V → Bool) : ∀ n, Run F S (grown F S n)
  | 0 => Run.here
  | n + 1 => Run.next (grownRun F S n) ⟨fun _ h _ => orLeft h, fun _ h => orCases h⟩

theorem grownMono {F : (V → Bool) → V → Bool} (hF : Helps F) {S T : V → Bool} (h : Sub S T) :
    ∀ n, Sub (grown F S n) (grown F T n)
  | 0 => h
  | n + 1 => fun z hz => by
      cases orCases hz with
      | inl k => exact orLeft (grownMono hF h n z k)
      | inr k => exact orRight (hF _ _ (grownMono hF h n) z k)

theorem runInGrown {F : (V → Bool) → V → Bool} (hF : Helps F) {S T : V → Bool}
    (r : Run F S T) : ∃ n, Sub T (grown F S n) := by
  induction r with
  | here => exact ⟨0, subRefl S⟩
  | next _ t ih =>
      cases ih with
      | intro n hn =>
          refine ⟨n + 1, fun z hz => ?_⟩
          cases t.2 z hz with
          | inl k => exact orLeft (hn z k)
          | inr k => exact orRight (hF _ _ hn z k)

/-- When parts only help, `K` stays within reach whatever else is lost exactly when the part that
surely remains can make all of `K`. -/
theorem surelyHealsIff {F : (V → Bool) → V → Bool} (hF : Helps F) {all : List V}
    (hall : ∀ z, z ∈ all) (S K : V → Bool) :
    (∀ T, Run F S T → ∃ T', Run F T T' ∧ Sub K T') ↔
      ∃ n, Sub K (grown F (core F all S) n) := by
  constructor
  · intro h
    cases h _ (stageRun F S all.length) with
    | intro T' hT =>
        cases runInGrown hF hT.1 with
        | intro n hn => exact ⟨n, subTrans hT.2 hn⟩
  · intro h T r
    cases h with
    | intro n hn =>
        exact ⟨grown F T n, grownRun F T n,
          subTrans hn (grownMono hF ((whatSurelyRemains hF hall S).2.2.2.1 T r) n)⟩

/-- A smallest body is a fragile one. Let `B` be what lasts anyway and `K` a smallest state above it
that holds itself up. After any part of `K` outside `B` is lost, some run ends inside `B`. -/
theorem smallestIsFragile {F : (V → Bool) → V → Bool} (hF : Helps F) {all : List V}
    (hall : ∀ z, z ∈ all) {B K S : V → Bool} (hB : Sub B (F B)) (hBK : Sub B K)
    (small : ∀ U, Sub B U → Sub U K → Sub U (F U) → Sub K U ∨ Sub U B)
    {x : V} (hx : K x = true) (hxB : B x = false) (hSK : Sub S K) (hSx : S x = false) :
    ∃ T, Run F S T ∧ Sub T B := by
  refine ⟨core F all S, stageRun F S _, ?_⟩
  have hU := coreHolds hF hall S
  have joined := small (fun z => core F all S z || B z) (fun _ h => orRight h)
    (fun z h => (orCases h).elim (fun k => hSK z (stageSub F S _ z k)) (hBK z))
    (fun z h => (orCases h).elim
      (fun k => hF _ _ (fun _ h => orLeft h) z (hU z k))
      (fun k => hF _ _ (fun _ h => orRight h) z (hB z k)))
  cases joined with
  | inr h => exact fun z hz => h z (orLeft hz)
  | inl h =>
      cases orCases (h x hx) with
      | inl k => exact Bool.noConfusion (hSx.symm.trans (stageSub F S _ x k))
      | inr k => exact Bool.noConfusion (hxB.symm.trans k)

/-- When parts only help and `K` makes nothing outside itself: if nothing in the lost set `gone` can
be made at once from what is left, nothing in it ever comes back, in any order. -/
theorem neverBack {F : (V → Bool) → V → Bool} (hF : Helps F) {K D gone : V → Bool}
    (hK : Sub (F K) K) (hDK : Sub D K) (rest : ∀ z, K z = true → gone z = false → D z = true)
    (h : ∀ z, gone z = true → F D z = false) {T : V → Bool} (r : Run F D T) : Sub T D := by
  induction r with
  | here => exact subRefl D
  | next _ t ih =>
      intro z hz
      cases t.2 z hz with
      | inl k => exact ih z k
      | inr k =>
          have made := hF _ _ ih z k
          cases hg : gone z with
          | true => exact Bool.noConfusion ((h z hg).symm.trans made)
          | false => exact rest z (hK z (hF _ _ hDK z made)) hg

/-- Let parts only help and let `K` make nothing outside itself. A single part `x` taken out of `K`
can come back exactly when what is left can make it now. -/
theorem atOnceOrNever {F : (V → Bool) → V → Bool} (hF : Helps F) {K D : V → Bool} {x : V}
    (hK : Sub (F K) K) (hDK : Sub D K) (hx : D x = false)
    (rest : ∀ z, K z = true → D z = true ∨ z = x) :
    (∃ T, Run F D T ∧ T x = true) ↔ F D x = true := by
  constructor
  · intro h
    cases h with
    | intro T hT =>
        cases hfx : F D x with
        | true => rfl
        | false =>
            have inside : Sub T D := by
              have r := hT.1
              clear hT
              induction r with
              | here => exact subRefl D
              | next _ t ih =>
                  intro z hz
                  cases t.2 z hz with
                  | inl k => exact ih z k
                  | inr k =>
                      have made := hF _ _ ih z k
                      cases rest z (hK z (hF _ _ hDK z made)) with
                      | inl d => exact d
                      | inr e => rw [e] at made; exact Bool.noConfusion (hfx.symm.trans made)
            exact Bool.noConfusion (hx.symm.trans (inside x hT.2))
  · intro h
    exact ⟨grown F D 1, grownRun F D 1, orRight h⟩

/-- Whatever remakes a part when parts only help was already at work in the intact body. -/
theorem alreadyAtWork {F : (V → Bool) → V → Bool} (hF : Helps F) {K D : V → Bool} {x : V}
    (hDK : Sub D K) (h : F D x = true) : F K x = true := hF _ _ hDK x h

/-- For any making rule and a `K` that makes nothing outside itself. The part `x` is taken out of `K`,
cannot be made from what is left, and is there again at `T`. Then the run to `T` has a moment, from
`S` to `S'`, at which a part `y` was made: either `K` neither has nor makes `y`, or `y` is `x` and
yet another part was missing. -/
theorem lateReturn {F : (V → Bool) → V → Bool} {all : List V} (hall : ∀ z, z ∈ all)
    (same : ∀ S T, (∀ z, S z = T z) → ∀ z, F S z = F T z) {K D : V → Bool} {x : V}
    (hK : Sub (F K) K) (hx : D x = false) (rest : ∀ z, K z = true → D z = true ∨ z = x)
    (notNow : F D x = false) {T : V → Bool} (r : Run F D T) (back : T x = true) :
    ∃ S S' y, (Run F D S ∧ Turn F S S' ∧ Run F S' T) ∧ Sub S D ∧
      (S y = false ∧ F S y = true ∧ S' y = true) ∧
      ((K y = false ∧ F K y = false) ∨ (y = x ∧ ∃ z, D z = true ∧ S z = false)) := by
  have exit : Sub T D ∨ ∃ S S' y, (Run F D S ∧ Turn F S S' ∧ Run F S' T) ∧ Sub S D ∧
      (S y = false ∧ F S y = true ∧ S' y = true) ∧ D y = false := by
    clear back
    induction r with
    | here => exact Or.inl (subRefl D)
    | @next A A' q t ih =>
        cases ih with
        | inr h =>
            cases h with
            | intro S h => cases h with
              | intro S' h => cases h with
                | intro y h =>
                    exact Or.inr ⟨S, S', y, ⟨h.1.1, h.1.2.1, Run.next h.1.2.2 t⟩, h.2⟩
        | inl h =>
            cases subOrMissing hall A' D with
            | inl k => exact Or.inl k
            | inr k =>
                cases k with
                | intro y hy =>
                    have absent : A y = false := by
                      cases ha : A y with
                      | false => rfl
                      | true => exact Bool.noConfusion (hy.2.symm.trans (h y ha))
                    refine Or.inr ⟨A, A', y, ⟨q, t, Run.here⟩, h, ⟨absent, ?_, hy.1⟩, hy.2⟩
                    cases t.2 y hy.1 with
                    | inl a => exact Bool.noConfusion (absent.symm.trans a)
                    | inr m => exact m
  cases exit with
  | inl h => exact Bool.noConfusion (hx.symm.trans (h x back))
  | inr h =>
    cases h with
    | intro S h => cases h with
      | intro S' h => cases h with
        | intro y h =>
          refine ⟨S, S', y, h.1, h.2.1, h.2.2.1, ?_⟩
          cases hky : K y with
          | false =>
              refine Or.inl ⟨rfl, ?_⟩
              cases hf : F K y with
              | false => rfl
              | true => exact Bool.noConfusion (hky.symm.trans (hK y hf))
          | true =>
              cases rest y hky with
              | inl d => exact Bool.noConfusion (h.2.2.2.symm.trans d)
              | inr e =>
                  refine Or.inr ⟨e, ?_⟩
                  cases subOrMissing hall D S with
                  | inr m => exact m
                  | inl m =>
                      have eq : ∀ z, S z = D z := fun z => by
                        cases hd : D z with
                        | true => exact m z hd
                        | false =>
                            cases hs : S z with
                            | false => rfl
                            | true => exact Bool.noConfusion (hd.symm.trans (h.2.1 z hs))
                      have made := h.2.2.1.2.1
                      rw [e, same S D eq x, notNow] at made
                      exact Bool.noConfusion made

/-- Three kinds for a small example of a repair that a loss starts. -/
inductive Kind
  | part
  | alarm
  | base

/-- `base` keeps itself; `alarm` is made where there is `base` and no `part`; `part` is made from
itself or from `alarm`. -/
def mending (S : Kind → Bool) : Kind → Bool
  | .part => S .part || S .alarm
  | .alarm => S .base && !S .part
  | .base => S .base

/-- The same without the way from `alarm` to `part`. -/
def alarmOnly (S : Kind → Bool) : Kind → Bool
  | .part => S .part
  | .alarm => S .base && !S .part
  | .base => S .base

/-- The intact body: `part` and `base`, no `alarm`. -/
def intact : Kind → Bool
  | .part => true
  | .alarm => false
  | .base => true

/-- The body after `part` is lost. -/
def damaged : Kind → Bool
  | .part => false
  | .alarm => false
  | .base => true

theorem intactStays : ∀ z, mending intact z = intact z := by intro z; cases z <;> rfl

/-- `part` cannot be made at once from the damaged body, yet after any run from there the intact
body is within reach. -/
theorem mendsInAnyOrder : mending damaged .part = false ∧
    ∀ T, Run mending damaged T → ∃ T', Run mending T T' ∧ ∀ z, T' z = intact z := by
  refine ⟨rfl, fun T r => ?_⟩
  have hb : T .base = true := by
    induction r with
    | here => rfl
    | next _ t ih => exact t.1 .base ih ih
  have turn : ∀ S : Kind → Bool, Turn mending S (mending S) :=
    fun S => ⟨fun _ _ h => h, fun _ h => Or.inr h⟩
  refine ⟨mending (mending (mending T)),
    Run.next (Run.next (Run.next Run.here (turn _)) (turn _)) (turn _), fun z => ?_⟩
  cases z with
  | base => exact hb
  | part =>
      show (((T .part || T .alarm) || (T .base && !T .part)) ||
        (T .base && !(T .part || T .alarm))) = true
      rw [hb]; cases T .part <;> cases T .alarm <;> rfl
  | alarm =>
      show (T .base && !((T .part || T .alarm) || (T .base && !T .part))) = false
      rw [hb]; cases T .part <;> cases T .alarm <;> rfl

/-- With the alarm but no way from it to the part, the loss still brings on the alarm, and the part
never comes back. -/
theorem alarmAlone : alarmOnly intact .alarm = false ∧ alarmOnly damaged .alarm = true ∧
    ∀ T, Run alarmOnly damaged T → T .part = false := by
  refine ⟨rfl, rfl, fun T r => ?_⟩
  induction r with
  | here => rfl
  | @next A A' _ t ih =>
      cases h : A' .part with
      | false => rfl
      | true =>
          cases t.2 .part h with
          | inl k => exact Bool.noConfusion (ih.symm.trans k)
          | inr k => exact Bool.noConfusion (ih.symm.trans k)

/-! ## 4. How large the first event must be -/

/-- If each making needs at most one part beyond what lasts anyway, one part is enough to start a
smallest body: everything in `K` lies in any closed state that has `B` and the one part `x`. -/
theorem onePartStarts {F : (V → Bool) → V → Bool} (hF : Helps F) {B K R : V → Bool}
    (single : ∀ S y, F S y = true →
      F B y = true ∨ ∃ x, S x = true ∧ ∀ T, Sub B T → T x = true → F T y = true)
    (hB : Sub B (F B)) (hBK : Sub B K) (hK : Sub K (F K))
    (small : ∀ U, Sub B U → Sub U K → Sub U (F U) → Sub K U ∨ Sub U B)
    {x : V} (hx : K x = true) (hxB : B x = false)
    (hBR : Sub B R) (hxR : R x = true) (closed : Sub (F R) R) : Sub K R := by
  have key := small (fun z => (K z && !R z) || B z) (fun _ h => orRight h)
    (fun z h => (orCases h).elim andLeft (hBK z))
    (fun y h => by
      cases orCases h with
      | inr k => exact hF _ _ (fun _ h => orRight h) y (hB y k)
      | inl k =>
          have hyR : R y = false := by
            cases hr : R y with
            | false => rfl
            | true =>
                have n := andRight k
                rw [hr] at n; exact Bool.noConfusion n
          cases single K y (hK y (andLeft k)) with
          | inl b => exact Bool.noConfusion (hyR.symm.trans (closed y (hF _ _ hBR y b)))
          | inr w =>
              cases w with
              | intro z hz =>
                  cases hr : R z with
                  | true => exact Bool.noConfusion (hyR.symm.trans (closed y (hz.2 R hBR hr)))
                  | false =>
                      refine hz.2 _ (fun _ h => orRight h) (orLeft ?_)
                      show (K z && !R z) = true
                      rw [hz.1, hr]; rfl)
  intro y hy
  cases key with
  | inl h =>
      have hh : ((K x && !R x) || B x) = true := h x hx
      rw [hx, hxR, hxB] at hh; exact Bool.noConfusion hh
  | inr h =>
      cases hr : R y with
      | true => rfl
      | false =>
          have b : B y = true := h y (orLeft (by rw [hy, hr]; rfl))
          exact Bool.noConfusion (hr.symm.trans (hBR y b))

/-- Every kind is made when at least `t` of the listed kinds are present. -/
def together (t : Nat) (all : List V) (S : V → Bool) : V → Bool :=
  fun _ => Nat.ble t (count S all)

/-- Where making needs `t` parts at once, fewer than `t` start nothing and `t` start everything. -/
theorem togetherOrNothing (t : Nat) (all : List V) (S : V → Bool) :
    (count S all < t → ∀ y, together t all S y = false) ∧
      (t ≤ count S all → ∀ y, together t all S y = true) := by
  refine ⟨fun h y => ?_, fun h _ => Nat.ble_eq_true_of_le h⟩
  cases hb : together t all S y with
  | false => rfl
  | true => exact absurd (Nat.le_of_ble_eq_true hb) (Nat.not_le_of_gt h)

/-! ## 5. An outline that is not restored -/

/-- States in an order, with a size and a law of motion. `more` compares sizes. The order and the
comparison may be turned round together, so one theorem covers a widened and a worn pattern; and the
order may count less of some kind as more, as long as the law keeps the order. -/
structure World (X : Type u) where
  le : X → X → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  size : X → Nat
  more : Nat → Nat → Prop
  moreTrans : ∀ {a b c}, more a b → more b c → more a c
  moreRefl : ∀ a, more a a
  sizeMono : ∀ {a b}, le a b → more (size a) (size b)
  tight : ∀ {a b}, le a b → more (size b) (size a) → le b a
  step : X → X
  stepMono : ∀ {a b}, le a b → le (step a) (step b)

/-- The same world with the order turned round. -/
def World.turned {X : Type u} (w : World X) : World X where
  le a b := w.le b a
  refl := w.refl
  trans h k := w.trans k h
  size := w.size
  more a b := w.more b a
  moreTrans h k := w.moreTrans k h
  moreRefl := w.moreRefl
  sizeMono h := w.sizeMono h
  tight h k := w.tight h k
  step := w.step
  stepMono h := w.stepMono h

/-- `n` steps of the law. -/
def World.after {X : Type u} (w : World X) : Nat → X → X
  | 0, a => a
  | n + 1, a => w.step (w.after n a)

/-- A shift keeps and reflects the order, keeps size, and does not matter to the law. -/
structure World.Shift {X : Type u} (w : World X) (g : X → X) : Prop where
  mono : ∀ {a b}, w.le a b → w.le (g a) (g b)
  reflect : ∀ {a b}, w.le (g a) (g b) → w.le a b
  size : ∀ a, w.size (g a) = w.size a
  before : ∀ a, w.le (w.step (g a)) (g (w.step a))
  behind : ∀ a, w.le (g (w.step a)) (w.step (g a))

theorem World.Shift.turned {X : Type u} {w : World X} {g : X → X} (s : w.Shift g) :
    w.turned.Shift g where
  mono h := s.mono (w := w) h
  reflect h := s.reflect (w := w) h
  size := s.size
  before := s.behind
  behind := s.before

variable {X : Type u}

theorem World.afterMono (w : World X) {a b : X} (h : w.le a b) :
    ∀ n, w.le (w.after n a) (w.after n b)
  | 0 => h
  | n + 1 => w.stepMono (w.afterMono h n)

theorem World.afterAdd (w : World X) (a : X) (m : Nat) :
    ∀ n, w.after (m + n) a = w.after n (w.after m a)
  | 0 => rfl
  | n + 1 => congrArg w.step (w.afterAdd a m n)

theorem World.afterShift (w : World X) {g : X → X} (s : w.Shift g) (a : X) :
    ∀ n, w.le (w.after n (g a)) (g (w.after n a)) ∧ w.le (g (w.after n a)) (w.after n (g a))
  | 0 => ⟨w.refl _, w.refl _⟩
  | n + 1 =>
      ⟨w.trans (w.stepMono (w.afterShift s a n).1) (s.before _),
        w.trans (s.behind _) (w.stepMono (w.afterShift s a n).2)⟩

theorem World.sizeAgain (w : World X) {x : X} {p : Nat}
    (again : ∀ i, w.size (w.after (i + p) x) = w.size (w.after i x)) :
    ∀ k, w.size (w.after (k * p) x) = w.size x
  | 0 => by rw [Nat.zero_mul]; rfl
  | k + 1 => by rw [Nat.succ_mul, again]; exact w.sizeAgain again k

/-- Let the size of `x` repeat every `p + 1` steps, as it does when `x` is still, or moves or blinks
and comes back up to a shift. Let `y` contain `x` and its shifted copy `g x`. If `y` ever lies inside
a shifted copy `h x`, then `x` and `g x` were the same all along. The two shifts are taken
to commute (`swap`). On an unbounded line a finite pattern is never its own shift, since its first
part has moved; that reading, with the number of places that differ from the background as the size,
is made by hand and not built here. On a ring the two can be the same. -/
theorem outlineNotRestored (w : World X) {x y : X} {g h : X → X} (sg : w.Shift g)
    (sh : w.Shift h) (swap : w.le (g (h x)) (h (g x))) (p : Nat)
    (again : ∀ i, w.size (w.after (i + (p + 1)) x) = w.size (w.after i x))
    (hx : w.le x y) (hgx : w.le (g x) y) {m : Nat} (back : w.le (w.after m y) (h x)) :
    w.le x (g x) ∧ w.le (g x) x := by
  have a : w.le (w.after m x) (h x) := w.trans (w.afterMono hx m) back
  have shrink : ∀ j, w.more (w.size (w.after (m * j + m) x)) (w.size (w.after (m * j) x)) := by
    intro j
    rw [Nat.add_comm, w.afterAdd, ← sh.size (w.after (m * j) x)]
    exact w.sizeMono (w.trans (w.afterMono a _) (w.afterShift sh x _).1)
  have down : ∀ j, w.more (w.size (w.after (m * j + m) x)) (w.size (w.after m x)) := by
    intro j
    induction j with
    | zero => rw [Nat.mul_zero, Nat.zero_add]; exact w.moreRefl _
    | succ j ih => exact w.moreTrans (shrink (j + 1)) (by rw [Nat.mul_succ]; exact ih)
  have whole : w.more (w.size x) (w.size (w.after m x)) := by
    have e : w.size (w.after (m * p + m) x) = w.size x := by
      rw [← Nat.mul_succ]; exact w.sizeAgain again m
    rw [← e]; exact down p
  have b : w.le (h x) (w.after m x) := w.tight a (by rw [sh.size]; exact whole)
  have c : w.le (g (h x)) (h x) :=
    w.trans (sg.mono b)
      (w.trans (w.afterShift sg x m).2 (w.trans (w.afterMono hgx m) back))
  have d : w.le (h x) (g (h x)) := w.tight c (by rw [sg.size]; exact w.moreRefl _)
  have e : w.le x (g x) := sh.reflect (w.trans d swap)
  exact ⟨e, w.tight e (by rw [sg.size]; exact w.moreRefl _)⟩

/-- The same for a worn pattern: a state inside both `x` and `g x` never comes to contain a copy
of `x`, unless `x` and `g x` were the same. -/
theorem wornNotRestored (w : World X) {x y : X} {g h : X → X} (sg : w.Shift g)
    (sh : w.Shift h) (swap : w.le (h (g x)) (g (h x))) (p : Nat)
    (again : ∀ i, w.size (w.after (i + (p + 1)) x) = w.size (w.after i x))
    (hx : w.le y x) (hgx : w.le y (g x)) {m : Nat} (back : w.le (h x) (w.after m y)) :
    w.le x (g x) ∧ w.le (g x) x := by
  have turnedAfter : ∀ n a, w.turned.after n a = w.after n a := by
    intro n a
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg w.step ih
  have r := outlineNotRestored w.turned (y := y) sg.turned sh.turned swap p
    (fun i => by rw [turnedAfter, turnedAfter]; exact again i) hx hgx (m := m)
    (by rw [turnedAfter]; exact back)
  exact ⟨r.2, r.1⟩

/-- Every finite set of kinds, or of kinds at finitely many places such as a ring, with a law in
which parts only help is such a world. The shifts are for the user to give. An unbounded line is not
covered by this instance. -/
def helpingWorld (F : (V → Bool) → V → Bool) (hF : Helps F) (all : List V)
    (hall : ∀ z, z ∈ all) : World (V → Bool) where
  le := Sub
  refl := subRefl
  trans := subTrans
  size S := count S all
  more := Nat.le
  moreTrans := Nat.le_trans
  moreRefl := Nat.le_refl
  sizeMono h := countMono h all
  tight := by
    intro a b h k
    cases subOrMissing hall b a with
    | inl r => exact r
    | inr r =>
        cases r with
        | intro z hz => exact absurd k (Nat.not_le_of_gt (countStrict h hz.1 hz.2 all (hall z)))
  step := F
  stepMono h := hF _ _ h

/-! ## 6. A fire that forgets the size of its start -/

/-- Places are numbered from the left. A part appears where there was a part here or on the left,
unless the food here is missing. -/
def spread (a m : Nat → Bool) : Nat → Bool
  | 0 => a 0 && !m 0
  | z + 1 => (a z || a (z + 1)) && !m (z + 1)

/-- Parts and missing food. Food is missing for one step wherever a part stood. -/
def burn (s : (Nat → Bool) × (Nat → Bool)) : (Nat → Bool) × (Nat → Bool) := (spread s.1 s.2, s.1)

/-- Two states agree at every place. -/
def Alike (s t : (Nat → Bool) × (Nat → Bool)) : Prop := ∀ z, s.1 z = t.1 z ∧ s.2 z = t.2 z

/-- A solid block on the places `0` to `n`, with food everywhere. -/
def block (n : Nat) : (Nat → Bool) × (Nat → Bool) := (fun z => Nat.ble z n, fun _ => false)

/-- Parts at `n + 2` and `n + 3`; food missing at `n + 1` and `n + 2`. -/
def front (n : Nat) : (Nat → Bool) × (Nat → Bool) :=
  (fun z => Nat.ble z (n + 3) && !Nat.ble z (n + 1), fun z => Nat.ble z (n + 2) && !Nat.ble z n)

/-- The front laid over its next copy: one part wider. -/
def wideFront (n : Nat) : (Nat → Bool) × (Nat → Bool) :=
  (fun z => (front n).1 z || (front (n + 1)).1 z, fun z => (front n).2 z || (front (n + 1)).2 z)

/-- What the front and its next copy have in common: one part narrower. -/
def wornFront (n : Nat) : (Nat → Bool) × (Nat → Bool) :=
  (fun z => (front n).1 z && (front (n + 1)).1 z, fun z => (front n).2 z && (front (n + 1)).2 z)

theorem bleUp : ∀ z n, Nat.ble z n = true → Nat.ble z (n + 1) = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => Bool.noConfusion h
  | z + 1, n + 1, h => bleUp z n h

theorem bleDown : ∀ z n, Nat.ble (z + 1) n = true → Nat.ble z n = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => Bool.noConfusion h
  | z + 1, n + 1, h => bleDown z n h

theorem burnAlike {s t : (Nat → Bool) × (Nat → Bool)} (h : Alike s t) :
    Alike (burn s) (burn t) := by
  intro z
  refine ⟨?_, (h z).1⟩
  cases z with
  | zero =>
      show (s.1 0 && !s.2 0) = (t.1 0 && !t.2 0)
      rw [(h 0).1, (h 0).2]
  | succ z =>
      show ((s.1 z || s.1 (z + 1)) && !s.2 (z + 1)) = ((t.1 z || t.1 (z + 1)) && !t.2 (z + 1))
      rw [(h z).1, (h (z + 1)).1, (h (z + 1)).2]

theorem alikeTrans {s t r : (Nat → Bool) × (Nat → Bool)} (h : Alike s t) (k : Alike t r) :
    Alike s r := fun z => ⟨(h z).1.trans (k z).1, (h z).2.trans (k z).2⟩

/-- The block after one step. -/
def blockOne (n : Nat) : (Nat → Bool) × (Nat → Bool) :=
  (fun z => Nat.ble z (n + 1), fun z => Nat.ble z n)

/-- The block after two steps. -/
def blockTwo (n : Nat) : (Nat → Bool) × (Nat → Bool) :=
  (fun z => Nat.ble z (n + 2) && !Nat.ble z n, fun z => Nat.ble z (n + 1))

/-- The widened front after one step. -/
def wideOne (n : Nat) : (Nat → Bool) × (Nat → Bool) :=
  (fun z => Nat.ble z (n + 5) && !Nat.ble z (n + 3), fun z => Nat.ble z (n + 4) && !Nat.ble z (n + 1))

/-- The worn front after one step. -/
def wornOne (n : Nat) : (Nat → Bool) × (Nat → Bool) :=
  (fun z => Nat.ble z (n + 4) && !Nat.ble z (n + 2), fun z => Nat.ble z (n + 3) && !Nat.ble z (n + 2))

theorem blockStep (n : Nat) : Alike (burn (block n)) (blockOne n) := by
  intro z
  cases z with
  | zero => exact ⟨rfl, rfl⟩
  | succ z =>
      refine ⟨?_, ?_⟩
      · have h0 := bleDown z n
        show ((Nat.ble z n || Nat.ble (z + 1) n) && !false) =
          Nat.ble z n
        revert h0
        generalize Nat.ble (z + 1) n = c
        generalize Nat.ble z n = b0
        intro h0
        cases c <;> cases b0 <;>
          first | rfl | exact Bool.noConfusion (h0 rfl)
      · rfl

theorem blockStepTwo (n : Nat) : Alike (burn (blockOne n)) (blockTwo n) := by
  intro z
  cases z with
  | zero => exact ⟨rfl, rfl⟩
  | succ z =>
      refine ⟨?_, ?_⟩
      · have h0 := bleDown z n
        have h1 := bleUp z n
        show ((Nat.ble z (n + 1) || Nat.ble z n) && !Nat.ble (z + 1) n) =
          (Nat.ble z (n + 1) && !Nat.ble (z + 1) n)
        revert h0 h1
        generalize Nat.ble (z + 1) n = c
        generalize Nat.ble z n = b0
        generalize Nat.ble z (n + 1) = b1
        intro h0 h1
        cases c <;> cases b0 <;> cases b1 <;>
          first | rfl | exact Bool.noConfusion (h0 rfl) | exact Bool.noConfusion (h1 rfl)
      · rfl

theorem blockStepThree (n : Nat) : Alike (burn (blockTwo n)) (front n) := by
  intro z
  cases z with
  | zero => exact ⟨rfl, rfl⟩
  | succ z =>
      refine ⟨?_, ?_⟩
      · have h0 := bleDown z n
        have h1 := bleUp z n
        have h2 := bleUp z (n + 1)
        show (((Nat.ble z (n + 2) && !Nat.ble z n) || (Nat.ble z (n + 1) && !Nat.ble (z + 1) n)) && !Nat.ble z n) =
          (Nat.ble z (n + 2) && !Nat.ble z n)
        revert h0 h1 h2
        generalize Nat.ble (z + 1) n = c
        generalize Nat.ble z n = b0
        generalize Nat.ble z (n + 1) = b1
        generalize Nat.ble z (n + 2) = b2
        intro h0 h1 h2
        cases c <;> cases b0 <;> cases b1 <;> cases b2 <;>
          first | rfl | exact Bool.noConfusion (h0 rfl) | exact Bool.noConfusion (h1 rfl) | exact Bool.noConfusion (h2 rfl)
      · rfl

theorem frontStep (n : Nat) : Alike (burn (front n)) (front (n + 1)) := by
  intro z
  cases z with
  | zero => exact ⟨rfl, rfl⟩
  | succ z =>
      refine ⟨?_, ?_⟩
      · have h0 := bleDown z n
        have h1 := bleUp z n
        have h2 := bleUp z (n + 1)
        have h3 := bleUp z (n + 2)
        show (((Nat.ble z (n + 3) && !Nat.ble z (n + 1)) || (Nat.ble z (n + 2) && !Nat.ble z n)) && !(Nat.ble z (n + 1) && !Nat.ble (z + 1) n)) =
          (Nat.ble z (n + 3) && !Nat.ble z (n + 1))
        revert h0 h1 h2 h3
        generalize Nat.ble (z + 1) n = c
        generalize Nat.ble z n = b0
        generalize Nat.ble z (n + 1) = b1
        generalize Nat.ble z (n + 2) = b2
        generalize Nat.ble z (n + 3) = b3
        intro h0 h1 h2 h3
        cases c <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
          first | rfl | exact Bool.noConfusion (h0 rfl) | exact Bool.noConfusion (h1 rfl) | exact Bool.noConfusion (h2 rfl) | exact Bool.noConfusion (h3 rfl)
      · rfl

theorem wideStep (n : Nat) : Alike (burn (wideFront n)) (wideOne n) := by
  intro z
  cases z with
  | zero => exact ⟨rfl, rfl⟩
  | succ z =>
      refine ⟨?_, ?_⟩
      · have h0 := bleDown z n
        have h1 := bleUp z n
        have h2 := bleUp z (n + 1)
        have h3 := bleUp z (n + 2)
        have h4 := bleUp z (n + 3)
        show ((((Nat.ble z (n + 3) && !Nat.ble z (n + 1)) || (Nat.ble z (n + 4) && !Nat.ble z (n + 2))) || ((Nat.ble z (n + 2) && !Nat.ble z n) || (Nat.ble z (n + 3) && !Nat.ble z (n + 1)))) && !((Nat.ble z (n + 1) && !Nat.ble (z + 1) n) || (Nat.ble z (n + 2) && !Nat.ble z n))) =
          (Nat.ble z (n + 4) && !Nat.ble z (n + 2))
        revert h0 h1 h2 h3 h4
        generalize Nat.ble (z + 1) n = c
        generalize Nat.ble z n = b0
        generalize Nat.ble z (n + 1) = b1
        generalize Nat.ble z (n + 2) = b2
        generalize Nat.ble z (n + 3) = b3
        generalize Nat.ble z (n + 4) = b4
        intro h0 h1 h2 h3 h4
        cases c <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
          first | rfl | exact Bool.noConfusion (h0 rfl) | exact Bool.noConfusion (h1 rfl) | exact Bool.noConfusion (h2 rfl) | exact Bool.noConfusion (h3 rfl) | exact Bool.noConfusion (h4 rfl)
      · have h1 := bleUp z n
        have h2 := bleUp z (n + 1)
        have h3 := bleUp z (n + 2)
        show ((Nat.ble z (n + 2) && !Nat.ble z n) || (Nat.ble z (n + 3) && !Nat.ble z (n + 1))) =
          (Nat.ble z (n + 3) && !Nat.ble z n)
        revert h1 h2 h3
        generalize Nat.ble z n = b0
        generalize Nat.ble z (n + 1) = b1
        generalize Nat.ble z (n + 2) = b2
        generalize Nat.ble z (n + 3) = b3
        intro h1 h2 h3
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
          first | rfl | exact Bool.noConfusion (h1 rfl) | exact Bool.noConfusion (h2 rfl) | exact Bool.noConfusion (h3 rfl)

theorem wideStepTwo (n : Nat) : Alike (burn (wideOne n)) (front (n + 3)) := by
  intro z
  cases z with
  | zero => exact ⟨rfl, rfl⟩
  | succ z =>
      refine ⟨?_, ?_⟩
      · have h1 := bleUp z n
        have h2 := bleUp z (n + 1)
        have h3 := bleUp z (n + 2)
        have h4 := bleUp z (n + 3)
        have h5 := bleUp z (n + 4)
        show (((Nat.ble z (n + 5) && !Nat.ble z (n + 3)) || (Nat.ble z (n + 4) && !Nat.ble z (n + 2))) && !(Nat.ble z (n + 3) && !Nat.ble z n)) =
          (Nat.ble z (n + 5) && !Nat.ble z (n + 3))
        revert h1 h2 h3 h4 h5
        generalize Nat.ble z n = b0
        generalize Nat.ble z (n + 1) = b1
        generalize Nat.ble z (n + 2) = b2
        generalize Nat.ble z (n + 3) = b3
        generalize Nat.ble z (n + 4) = b4
        generalize Nat.ble z (n + 5) = b5
        intro h1 h2 h3 h4 h5
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
          first | rfl | exact Bool.noConfusion (h1 rfl) | exact Bool.noConfusion (h2 rfl) | exact Bool.noConfusion (h3 rfl) | exact Bool.noConfusion (h4 rfl) | exact Bool.noConfusion (h5 rfl)
      · rfl

theorem wornStep (n : Nat) : Alike (burn (wornFront n)) (wornOne n) := by
  intro z
  cases z with
  | zero => exact ⟨rfl, rfl⟩
  | succ z =>
      refine ⟨?_, ?_⟩
      · have h0 := bleDown z n
        have h1 := bleUp z n
        have h2 := bleUp z (n + 1)
        have h3 := bleUp z (n + 2)
        have h4 := bleUp z (n + 3)
        show ((((Nat.ble z (n + 3) && !Nat.ble z (n + 1)) && (Nat.ble z (n + 4) && !Nat.ble z (n + 2))) || ((Nat.ble z (n + 2) && !Nat.ble z n) && (Nat.ble z (n + 3) && !Nat.ble z (n + 1)))) && !((Nat.ble z (n + 1) && !Nat.ble (z + 1) n) && (Nat.ble z (n + 2) && !Nat.ble z n))) =
          (Nat.ble z (n + 3) && !Nat.ble z (n + 1))
        revert h0 h1 h2 h3 h4
        generalize Nat.ble (z + 1) n = c
        generalize Nat.ble z n = b0
        generalize Nat.ble z (n + 1) = b1
        generalize Nat.ble z (n + 2) = b2
        generalize Nat.ble z (n + 3) = b3
        generalize Nat.ble z (n + 4) = b4
        intro h0 h1 h2 h3 h4
        cases c <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
          first | rfl | exact Bool.noConfusion (h0 rfl) | exact Bool.noConfusion (h1 rfl) | exact Bool.noConfusion (h2 rfl) | exact Bool.noConfusion (h3 rfl) | exact Bool.noConfusion (h4 rfl)
      · have h1 := bleUp z n
        have h2 := bleUp z (n + 1)
        have h3 := bleUp z (n + 2)
        show ((Nat.ble z (n + 2) && !Nat.ble z n) && (Nat.ble z (n + 3) && !Nat.ble z (n + 1))) =
          (Nat.ble z (n + 2) && !Nat.ble z (n + 1))
        revert h1 h2 h3
        generalize Nat.ble z n = b0
        generalize Nat.ble z (n + 1) = b1
        generalize Nat.ble z (n + 2) = b2
        generalize Nat.ble z (n + 3) = b3
        intro h1 h2 h3
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
          first | rfl | exact Bool.noConfusion (h1 rfl) | exact Bool.noConfusion (h2 rfl) | exact Bool.noConfusion (h3 rfl)

theorem wornStepTwo (n : Nat) : Alike (burn (wornOne n)) (front (n + 2)) := by
  intro z
  cases z with
  | zero => exact ⟨rfl, rfl⟩
  | succ z =>
      refine ⟨?_, ?_⟩
      · have h2 := bleUp z (n + 1)
        have h3 := bleUp z (n + 2)
        have h4 := bleUp z (n + 3)
        show (((Nat.ble z (n + 4) && !Nat.ble z (n + 2)) || (Nat.ble z (n + 3) && !Nat.ble z (n + 1))) && !(Nat.ble z (n + 2) && !Nat.ble z (n + 1))) =
          (Nat.ble z (n + 4) && !Nat.ble z (n + 2))
        revert h2 h3 h4
        generalize Nat.ble z (n + 1) = b1
        generalize Nat.ble z (n + 2) = b2
        generalize Nat.ble z (n + 3) = b3
        generalize Nat.ble z (n + 4) = b4
        intro h2 h3 h4
        cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
          first | rfl | exact Bool.noConfusion (h2 rfl) | exact Bool.noConfusion (h3 rfl) | exact Bool.noConfusion (h4 rfl)
      · rfl

/-- Every solid block, whatever its length, is the moving pair after three steps. The pair then
moves one place at each step and keeps its width. Laid over its next copy, or cut down to what the
two have in common, it is the same pair again after two steps. -/
theorem fireForgetsItsStart (n : Nat) :
    Alike (burn (burn (burn (block n)))) (front n) ∧
      Alike (burn (front n)) (front (n + 1)) ∧
      Alike (burn (burn (wideFront n))) (front (n + 3)) ∧
      Alike (burn (burn (wornFront n))) (front (n + 2)) :=
  ⟨alikeTrans (burnAlike (alikeTrans (burnAlike (blockStep n)) (blockStepTwo n)))
      (blockStepThree n), frontStep n,
    alikeTrans (burnAlike (wideStep n)) (wideStepTwo n),
    alikeTrans (burnAlike (wornStep n)) (wornStepTwo n)⟩

/-- It is not a stone: with no food anywhere every part is gone after one step. -/
theorem noFoodNoFire (a : Nat → Bool) : ∀ z, spread a (fun _ => true) z = false
  | 0 => by show (a 0 && false) = false; cases a 0 <;> rfl
  | z + 1 => by show ((a z || a (z + 1)) && false) = false; cases (a z || a (z + 1)) <;> rfl

end Dao.Core.SelfKeeping.SelfKeeping
