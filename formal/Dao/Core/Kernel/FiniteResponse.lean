import Dao.Core.Kernel.Observation

/-!
# Choosing one action on the evidence available

**Main theorem.** `repairIff`: a new signal allows a common valid action on every observed reading of the table if and only if it separates at least two rows in every obstruction.

Several actions may work in each state. Pairwise agreement does not guarantee
a common choice. On one reading, `ask` returns an action with its guarantee,
a short list of rows ruling out every menu entry, or a proof the reading was
absent. The table and the menu set the scope.

A new signal repairs the table iff it separates at least two rows in *each*
such obstruction (`repairIff`). Only constructing a rule needs decidability.
Use `solve` for the entire table, or `onDemandIff` to decide where a
second signal is necessary. A report may include the original reading.
It is assumed available before the decision. Time, permission, cost and the
coverage of the model are separate obligations. Import
`Dao.Core.Kernel.ResponseDiagnosis` for a diagnosis of the whole table.
-/

set_option genInjectivity false
set_option backward.match.sparseCases false

namespace Dao.Core.Kernel.FiniteResponse

open Dao.Core.Kernel.Observation.Response (Common Shared)

universe u v w
variable {S : Type u} {A : Type v} {E : Type w}

/-- Compute a witness, or certify that no listed row passes the test.
This search works even when the entries cannot be compared for equality. -/
def findOrRefute (p : S → Prop) [∀ s, Decidable (p s)] :
    (xs : List S) → {s // s ∈ xs ∧ p s} ⊕ PLift (∀ s, s ∈ xs → ¬p s)
  | [] => .inr ⟨fun _ m => nomatch m⟩
  | s :: ss =>
    if h : p s then .inl ⟨s, .head _, h⟩ else
      match findOrRefute p ss with
      | .inl hit => .inl ⟨hit.val, .tail _ hit.property.1, hit.property.2⟩
      | .inr ⟨no⟩ => .inr ⟨by
          intro t m
          cases m with
          | head => exact h
          | tail _ mt => exact no _ mt⟩

/-- Decide list membership by the same witness search, inheriting only the
axioms of the supplied equality test. Opt in locally, e.g.
`attribute [local instance high] decideMember` inside a section. -/
@[implicit_reducible] def decideMember [DecidableEq S] (s : S) (xs : List S) : Decidable (s ∈ xs) :=
  match findOrRefute (fun t => t = s) xs with
  | .inl hit => .isTrue (hit.property.2 ▸ hit.property.1)
  | .inr miss => .isFalse (fun h => miss.down s h rfl)

variable {states : List S} {menu : List A} {ok : S → A → Prop} {see : S → E}

/-- A report actually represented in this table. -/
def Occupied (states : List S) (see : S → E) (z : E) : Prop :=
  ∃ s, s ∈ states ∧ see s = z

/-- Evidence that *these* actions cannot cover these rows with one choice.
Independent of the reading so it can be reused against a new proposal.
For an empty menu, zero rows suffice to reject it but the original problem
must still contain a state. Repeated witnesses are allowed. -/
structure Obstruction (states : List S) (menu : List A) (ok : S → A → Prop) where
  rows : List S
  listed : ∀ s, s ∈ rows → s ∈ states
  bound : rows.length ≤ menu.length
  rejects : ∀ a, a ∈ menu → ∃ s, s ∈ rows ∧ ¬ok s a
  occupied : ∃ s, s ∈ states

/-- A repair need not identify the state or separate every pair. -/
def Obstruction.Split (b : Obstruction states menu ok) (read : S → E) : Prop :=
  ∃ s ∈ b.rows, ∃ t ∈ b.rows, read s ≠ read t

/-- Even allowing a different common choice at each report forces a split.
No equality test on the proposed signal and no search through the table. -/
theorem Obstruction.mustSplit (b : Obstruction states menu ok)
    (choices : ∀ z, Occupied states see z →
      ∃ a ∈ menu, Common (· ∈ states) see ok z a) : b.Split see := by
  obtain ⟨s₀, m₀⟩ := b.occupied
  obtain ⟨a₀, ma₀, _⟩ := choices (see s₀) ⟨s₀, m₀, rfl⟩
  obtain ⟨s, ms, _⟩ := b.rejects a₀ ma₀
  obtain ⟨a, ma, good⟩ := choices (see s) ⟨s, b.listed s ms, rfl⟩
  obtain ⟨t, mt, no⟩ := b.rejects a ma
  exact ⟨s, ms, t, mt, fun e => no (good t (b.listed t mt) e.symm)⟩

/-- One unsplit obstruction suffices to rule out a proposal. -/
theorem Obstruction.notSplit (b : Obstruction states menu ok) {z : E}
    (same : ∀ s, s ∈ b.rows → see s = z) : ¬ b.Split see :=
  fun ⟨s, ms, t, mt, ne⟩ => ne ((same s ms).trans (same t mt).symm)

/-- A guarantee for one report. A blocked menu says nothing about omitted actions. -/
inductive Reply (states : List S) (menu : List A) (ok : S → A → Prop) (see : S → E) (z : E) where
  | unseen (missing : ¬ Occupied states see z)
  | pick (a : A) (present : Occupied states see z) (available : a ∈ menu)
      (good : Common (· ∈ states) see ok z a)
  | blocked (b : Obstruction states menu ok) (present : Occupied states see z)
      (same : ∀ s, s ∈ b.rows → see s = z)

/-- Extract the obstruction for reuse with another signal. Pattern-match
on the full reply when distinguishing `unseen` from `pick`. -/
def Reply.obstruction? {z : E} : Reply states menu ok see z → Option (Obstruction states menu ok)
  | .blocked b .. => some b
  | .pick .. | .unseen .. => none

section Query
variable (states : List S) (menu : List A) (ok : S → A → Prop) (see : S → E)

/-- A partial reader must answer exactly on the reports represented in the table. -/
def CorrectAt (z : E) : Option A → Prop
  | none => ¬ Occupied states see z
  | some a => Occupied states see z ∧ a ∈ menu ∧ Common (· ∈ states) see ok z a

/-- Test all obstructions, not just the first one returned by a failed query. -/
def SplitsAll : Prop := ∀ b : Obstruction states menu ok, b.Split see

variable [DecidableEq E] [∀ s a, Decidable (ok s a)]

private def onOccupied (z : E) (present : Occupied states see z) :
    (acts : List A) → Reply states acts ok see z
  | [] => .blocked ⟨[], (fun _ m => nomatch m), Nat.le_refl _, (fun _ m => nomatch m),
      (let ⟨s, m, _⟩ := present; ⟨s, m⟩)⟩ present (fun _ m => nomatch m)
  | a :: acts =>
    match findOrRefute (fun s => see s = z ∧ ¬ok s a) states with
    | .inr ⟨no⟩ => .pick a present (.head _) (by
        intro s m e
        if h : ok s a then exact h else exact (no s m ⟨e, h⟩).elim)
    | .inl hit =>
      match onOccupied z present acts with
      | .unseen miss => (miss present).elim
      | .pick b _ mb good => .pick b present (.tail _ mb) good
      | .blocked b _ same =>
        .blocked {
          rows := hit.val :: b.rows
          occupied := b.occupied
          listed := by
            intro t m
            cases m with
            | head => exact hit.property.1
            | tail _ mt => exact b.listed _ mt
          bound := Nat.succ_le_succ b.bound
          rejects := by
            intro a' ma
            cases ma with
            | head => exact ⟨hit.val, .head _, hit.property.2.2⟩
            | tail _ m =>
              obtain ⟨t, mt, h⟩ := b.rejects _ m
              exact ⟨t, .tail _ mt, h⟩
        } present (by
          intro t m
          cases m with
          | head => exact hit.property.2.1
          | tail _ mt => exact same _ mt)

/-- Query one report without supplying a fallback. No comparison on states or
actions is needed. The order of valid choices and witnesses is unspecified. -/
def ask (z : E) : Reply states menu ok see z :=
  match findOrRefute (fun s => see s = z) states with
  | .inl hit => onOccupied states ok see z ⟨hit.val, hit.property⟩ menu
  | .inr ⟨no⟩ => .unseen (fun ⟨s, m, e⟩ => no s m e)

/-- One counterexample to the proposed signal, or a verified reader for
every report, including the ones outside the table. -/
inductive Solution where
  | blocked (z : E) (b : Obstruction states menu ok) (present : Occupied states see z)
      (same : ∀ s, s ∈ b.rows → see s = z)
  | rule (f : E → Option A) (correct : ∀ z, CorrectAt states menu ok see z (f z))

/-- Check the whole table without enumerating obstructions. Test each
distinct report once. The resulting reader looks up the selected actions
and never reruns the acceptability test. -/
def solve : Solution states menu ok see :=
  visit states (fun _ m => m) (fun _ => none)
    (fun _ done => done.resolve_left (fun ne => ne rfl))
where
  -- Cached answers are valid immediately. A cache miss is definitive
  -- only when that reading is also absent from the remaining suffix.
  visit : (todo : List S) → (∀ s, s ∈ todo → s ∈ states) →
      (f : E → Option A) →
      (∀ z, f z ≠ none ∨ ¬ Occupied todo see z → CorrectAt states menu ok see z (f z)) →
      Solution states menu ok see
    | [], _, f, valid =>
      .rule f (fun z => valid z (.inr (fun ⟨_, m, _⟩ => nomatch m)))
    | s :: xs, sub, f, valid =>
      have tail : ∀ t, t ∈ xs → t ∈ states := fun t m => sub t (.tail _ m)
      have other : ∀ z, z ≠ see s → f z ≠ none ∨ ¬ Occupied xs see z →
          CorrectAt states menu ok see z (f z) := by
        intro z ne h
        apply valid
        refine h.imp_right ?_
        rintro absent ⟨t, m, eq⟩
        cases m with
        | head => exact ne eq.symm
        | tail _ mt => exact absent ⟨t, mt, eq⟩
      match hit : f (see s) with
      | some _ => visit xs tail f (by
          intro z h
          by_cases eq : z = see s
          · subst z
            exact valid _ (.inl (fun missing => nomatch hit.symm.trans missing))
          · exact other z eq h)
      | none =>
        match ask states menu ok see (see s) with
        | .unseen miss => (miss ⟨s, sub s (.head _), rfl⟩).elim
        | .blocked b present same => .blocked (see s) b present same
        | .pick a present mem good =>
          visit xs tail (fun z => if z = see s then some a else f z) (by
            intro z h
            dsimp only at h ⊢
            by_cases eq : z = see s
            · rw [if_pos eq, eq]
              exact ⟨present, mem, good⟩
            · rw [if_neg eq] at h ⊢
              exact other z eq h)

/-- Compile a successful proposal to a reader. The result retains its proof. -/
def rule (split : SplitsAll states menu ok see) (z : E) :
    {answer : Option A // CorrectAt states menu ok see z answer} :=
  match ask states menu ok see z with
  | .unseen miss => ⟨none, miss⟩
  | .pick a seen ma good => ⟨some a, seen, ma, good⟩
  | .blocked b _ same => (b.notSplit same (split b)).elim

/-- Exact scope of a repair, including the empty table and the empty menu. -/
theorem repairIff :
    (∃ f : E → Option A, ∀ z, CorrectAt states menu ok see z (f z)) ↔
      SplitsAll states menu ok see := by
  constructor
  · rintro ⟨f, hf⟩ b
    apply b.mustSplit
    intro z seen
    have h := hf z
    cases e : f z with
    | none => rw [e] at h; exact (h seen).elim
    | some a => rw [e] at h; exact ⟨a, h.2⟩
  · intro split
    exact ⟨fun z => (rule states menu ok see split z).val,
      fun z => (rule states menu ok see split z).property⟩

end Query

/-! ### When must the second reader be consulted? -/

universe x
variable {M : Type x}

/-- Request a message based only on the first reading. `none` records
that no request was made. Assumes the request does not change the state,
the available actions or their acceptability. -/
def onDemand (read : S → E) (message : S → M) (request : E → Bool) (s : S) :
    E × Option M :=
  (read s, if request (read s) then some (message s) else none)

/-- Even always requesting may be insufficient. When the complete record
works, querying exactly the blocked first reports is pointwise least among
schedules that split all obstructions. No equality test on the second
alphabet is needed here. Constructing a reader via `repairIff` uses one. -/
theorem onDemandIff (states : List S) (menu : List A) (ok : S → A → Prop)
    (read : S → E) (message : S → M) (request : E → Bool)
    [DecidableEq E] [∀ s a, Decidable (ok s a)] :
    SplitsAll states menu ok (onDemand read message request) ↔
      SplitsAll states menu ok (fun s => (read s, message s)) ∧
        ∀ z, (ask states menu ok read z).obstruction?.isSome = true → request z = true := by
  constructor
  · intro split
    constructor
    · intro b
      obtain ⟨s, ms, t, mt, apart⟩ := split b
      exact ⟨s, ms, t, mt, fun eq => apart (congrArg (fun p : E × M =>
        (p.1, if request p.1 then some p.2 else none)) eq)⟩
    · intro z
      cases ask states menu ok read z with
      | unseen | pick => intro h; cases h
      | blocked b _ same =>
        intro _
        cases h : request z with
        | true => rfl
        | false =>
          apply False.elim
          apply b.notSplit (z := (z, none)) _ (split b)
          intro s m
          unfold onDemand
          rw [same s m, h]
          rfl
  · rintro ⟨full, needed⟩ b
    obtain ⟨s, ms, t, mt, apart⟩ := full b
    cases h : ask states menu ok read (read s) with
    | unseen miss => exact (miss ⟨s, b.listed s ms, rfl⟩).elim
    | pick a _ mem good =>
      obtain ⟨u, mu, no⟩ := b.rejects a mem
      exact ⟨u, mu, s, ms, fun eq => no (good u (b.listed u mu) (congrArg Prod.fst eq))⟩
    | blocked =>
      have sent := needed (read s) (by rw [h]; rfl)
      refine ⟨s, ms, t, mt, fun eq => apart ?_⟩
      have first : read s = read t := congrArg Prod.fst eq
      have second := congrArg Prod.snd eq
      dsimp only [onDemand] at second
      rw [← first, sent] at second
      exact Prod.ext first (Option.some.inj second)

/-- Retain one common choice on each solvable, occupied report.
Recheck this condition when the signal or the acceptable actions change. -/
def KeepsAChoice (states : List S) (menu : List A) (ok : S → A → Prop) (see : S → E) : Prop :=
  ∀ z, Occupied states see z → (∃ a, Common (· ∈ states) see ok z a) →
    ∃ a ∈ menu, Common (· ∈ states) see ok z a

theorem fromFullMenu (full : ∀ s a, s ∈ states → ok s a → a ∈ menu) :
    KeepsAChoice states menu ok see := by
  rintro z ⟨s, ms, e⟩ ⟨a, good⟩
  exact ⟨a, full s a ms (good s ms e), good⟩

variable {B : S → Prop}

/-- To rule out a total rule it suffices that the table is in scope. -/
theorem splitsOfShared (inside : ∀ s, s ∈ states → B s) (keep : KeepsAChoice states menu ok see)
    (h : Shared B see ok) : SplitsAll states menu ok see := by
  obtain ⟨π, works⟩ := h
  intro b
  apply b.mustSplit
  intro z seen
  exact keep z seen ⟨π z, fun s m e => e ▸ works s (inside s m)⟩

variable [DecidableEq E] [∀ s a, Decidable (ok s a)]

/-- Building a rule requires coverage but no completeness of the menu. A
filler is used only on absent reports to meet the total type of `Shared`. -/
theorem sharedOfSplits (cover : ∀ s, B s → s ∈ states) (fill : E → A)
    (split : SplitsAll states menu ok see) : Shared B see ok := by
  let f := rule states menu ok see split
  refine ⟨fun z => (f z).val.getD (fill z), ?_⟩
  intro s inScope
  have m := cover s inScope
  have h := (f (see s)).property
  change ok s ((f (see s)).val.getD (fill (see s)))
  cases e : (f (see s)).val with
  | none => rw [e] at h; exact (h ⟨s, m, rfl⟩).elim
  | some a => rw [e] at h; exact h.2.2 s m rfl

/-- A total rule must also have a value on unused reports. Recording this
separately allows empty action and report types without a default action. -/
theorem sharedIff (cover : ∀ s, B s ↔ s ∈ states) (keep : KeepsAChoice states menu ok see) :
    Shared B see ok ↔ Nonempty (E → A) ∧ SplitsAll states menu ok see := by
  constructor
  · rintro h
    exact ⟨let ⟨π, _⟩ := h; ⟨π⟩, splitsOfShared (fun s => (cover s).mpr) keep h⟩
  · rintro ⟨⟨fill⟩, split⟩
    exact sharedOfSplits (fun s => (cover s).mp) fill split

/-- Sharp family. Row a forbids exactly a. Every omitted distinct action is
a solution, and a solution necessarily is an omitted action. -/
private theorem diagonal (acts sub : List A) :
    (∃ a, a ∈ acts ∧ ∀ s, s ∈ sub → s ≠ a) ↔ ∃ a, a ∈ acts ∧ a ∉ sub := by
  constructor
  · rintro ⟨a, ma, good⟩
    exact ⟨a, ma, fun m => good a m rfl⟩
  · rintro ⟨a, ma, absent⟩
    exact ⟨a, ma, fun s m e => absent (e ▸ m)⟩

/-- Remove one occurrence, retaining every different value. -/
private theorem removeOne {a : A} {ys : List A} (ha : a ∈ ys) :
    ∃ rest : List A, ys.length = rest.length + 1 ∧
      ∀ b, b ∈ ys → b ≠ a → b ∈ rest := by
  induction ha with
  | head tail =>
    refine ⟨tail, rfl, ?_⟩
    intro b m diff
    cases m with
    | head => exact (diff rfl).elim
    | tail _ h => exact h
  | tail x _ ih =>
    obtain ⟨rest, len, keep⟩ := ih
    refine ⟨x :: rest, congrArg Nat.succ len, ?_⟩
    intro b m diff
    cases m with
    | head => exact .head _
    | tail _ h => exact .tail _ (keep b h diff)

private theorem lengthOfCover {acts ys : List A} (distinct : acts.Nodup)
    (cover : ∀ a, a ∈ acts → a ∈ ys) : acts.length ≤ ys.length := by
  induction acts generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a acts ih =>
    cases distinct with
    | cons diff rest =>
      obtain ⟨tail, len, keep⟩ := removeOne (cover a (.head _))
      rw [len]
      exact Nat.succ_le_succ (ih (ys := tail) rest
        (fun b m => keep b (cover b (.tail _ m)) (fun h => diff b m h.symm)))

/-- The worst case needs n rows when n distinct actions are offered.
Put a row forbidding only a behind the same reading for each action a.
No action works on the full table, yet one works on any shorter list. -/
theorem sharp [DecidableEq A] (acts : List A) (distinct : acts.Nodup) :
    (¬ ∃ a, a ∈ acts ∧ ∀ s, s ∈ acts → s ≠ a) ∧
    ∀ sub : List A, sub.length < acts.length →
      ∃ a, a ∈ acts ∧ ∀ s, s ∈ sub → s ≠ a := by
  constructor
  · exact fun ⟨a, mem, h⟩ => h a mem rfl
  · intro sub shorter
    letI : ∀ a, Decidable (a ∈ sub) := fun a => decideMember a sub
    apply (diagonal acts sub).mpr
    cases findOrRefute (fun a => a ∉ sub) acts with
    | inl hit => exact ⟨hit.val, hit.property⟩
    | inr miss =>
      have cover : ∀ a, a ∈ acts → a ∈ sub := by
        intro a m
        if h : a ∈ sub then exact h else exact (miss.down a m h).elim
      exact (Nat.not_le_of_lt shorter (lengthOfCover distinct cover)).elim

end Dao.Core.Kernel.FiniteResponse
