import Dao.Core.Kernel.FiniteResponse

/-!
# What could change a failed decision?

**Main theorem.** `repairableIff`: a table has a pointwise valid action on every row if and only if some finite index message within `menu.length` splits every obstruction.

`diagnose` looks beyond the first conflict. If even one row has no
acceptable action on the menu, no signal suffices. Otherwise the index of
an acceptable action gives a finite repair, if someone can observe enough
to send it. A failed first reading then exposes an irreducible group on
which every successful supplement must say at least two different things.

None of this assumes a sensor, a budget or authority to collect the message.
-/

set_option genInjectivity false
set_option backward.match.sparseCases false

namespace Dao.Core.Kernel.ResponseDiagnosis

open Dao.Core.Kernel.FiniteResponse

universe u v w x y
variable {S : Type u} {A : Type v} {E : Type w} {M : Type x}

variable {see : S → E} {states : List S} {menu : List A} {ok : S → A → Prop}

/-- For each retained row some menu action fails on that row alone. -/
def Obstruction.Irreducible (c : Obstruction states menu ok) : Prop :=
  c.rows.Nodup ∧ ∀ s ∈ c.rows, ∃ a ∈ menu, ¬ ok s a ∧ ∀ t ∈ c.rows, t ≠ s → ok t a

/-- Delete dispensable rows in order. The result is inclusion-minimal.
Different orders can give different sizes. -/
def Obstruction.shrink (b : Obstruction states menu ok) [∀ s a, Decidable (ok s a)] :
    {c : Obstruction states menu ok // (∀ s, s ∈ c.rows → s ∈ b.rows) ∧ Obstruction.Irreducible c} := by
  let ⟨rows, h⟩ := go b.rows (fun _ => True) (by
    intro a ma _ good
    obtain ⟨s, ms, bad⟩ := b.rejects a ma
    exact bad (good s ms))
  refine ⟨⟨rows, fun s m => b.listed s (h.1.subset m), Nat.le_trans h.1.length_le b.bound,
    fun a m => h.2.1 a m trivial, b.occupied⟩, fun _ m => h.1.subset m, h.2.2.imp_right ?_⟩
  intro why s m
  obtain ⟨a, ma, _, alone⟩ := why s m
  exact ⟨a, ma, alone⟩
where
  -- An action is allowed if all previously retained rows accept it.
  go (todo : List S) (allowed : A → Prop) [∀ a, Decidable (allowed a)]
      (blocked : ∀ a ∈ menu, allowed a → ¬ ∀ s ∈ todo, ok s a) :
      {rows : List S // rows.Sublist todo ∧
        (∀ a ∈ menu, allowed a → ∃ s ∈ rows, ¬ ok s a) ∧ rows.Nodup ∧
        ∀ s ∈ rows, ∃ a ∈ menu, allowed a ∧ ¬ ok s a ∧ ∀ t ∈ rows, t ≠ s → ok t a} := by
    match todo with
    | [] => exact ⟨[], .refl _, fun a m h => (blocked a m h (fun _ e => nomatch e)).elim,
        .nil, fun _ m => nomatch m⟩
    | s :: xs =>
      -- Keep s exactly when deleting it would admit a common action.
      if hit : ∃ a ∈ menu, allowed a ∧ ∀ t ∈ xs, ok t a then
        let ⟨rows, proof⟩ := go xs (fun a => allowed a ∧ ok s a)
          (fun a m h good => blocked a m h.1 (List.forall_mem_cons.mpr ⟨h.2, good⟩))
        refine ⟨s :: rows, .cons_cons _ proof.1, ?_⟩
        obtain ⟨sub, veto, nd, why⟩ := proof
        obtain ⟨a, ma, ha, rest⟩ := hit
        have no : ¬ ok s a := fun h => blocked a ma ha (List.forall_mem_cons.mpr ⟨h, rest⟩)
        refine ⟨?_, .cons (fun t m eq => no (eq.symm ▸ rest t (sub.subset m))) nd,
          List.forall_mem_cons.mpr ⟨?_, ?_⟩⟩
        · intro d md hd
          if works : ok s d then
            obtain ⟨t, mt, bad⟩ := veto d md ⟨hd, works⟩
            exact ⟨t, .tail _ mt, bad⟩
          else exact ⟨s, .head _, works⟩
        · exact ⟨a, ma, ha, no, List.forall_mem_cons.mpr
            ⟨fun ne => (ne rfl).elim, fun t m _ => rest t (sub.subset m)⟩⟩
        · intro t m
          obtain ⟨d, md, ⟨hd, hs⟩, bad, good⟩ := why t m
          exact ⟨d, md, hd, bad, List.forall_mem_cons.mpr ⟨fun _ => hs, good⟩⟩
      else
        let ⟨rows, h⟩ := go xs allowed (fun a m ha good => hit ⟨a, m, ha, good⟩)
        exact ⟨rows, .cons _ h.1, h.2⟩

/-- It suffices to separate the inclusion-minimal conflicts. -/
theorem splitsIffIrreducible [∀ s a, Decidable (ok s a)] :
    SplitsAll states menu ok see ↔
      ∀ b : Obstruction states menu ok, Obstruction.Irreducible b → b.Split see := by
  constructor
  · exact fun split b _ => split b
  · intro split b
    obtain ⟨small, sub, minimal⟩ := Obstruction.shrink b
    obtain ⟨s, ms, t, mt, apart⟩ := split small minimal
    exact ⟨s, sub s ms, t, sub t mt, apart⟩

/-- A sufficient reading stays sufficient when refined on the listed rows. -/
theorem SplitsAll.refine (split : SplitsAll states menu ok see) {read : S → M}
    (finer : ∀ s ∈ states, ∀ t ∈ states, read s = read t → see s = see t) :
    SplitsAll states menu ok read := by
  intro b
  obtain ⟨s, ms, t, mt, ne⟩ := split b
  exact ⟨s, ms, t, mt, fun eq => ne (finer s (b.listed s ms) t (b.listed t mt) eq)⟩

/-- Keeping the first reading does not excuse the second reader from
making a distinction on every conflict hidden by that first reading. -/
theorem Obstruction.mustDistinguish (b : Obstruction states menu ok) {z : E}
    (same : ∀ s ∈ b.rows, see s = z) {msg : S → M}
    (split : SplitsAll states menu ok (fun s => (see s, msg s))) : b.Split msg := by
  obtain ⟨s, ms, t, mt, ne⟩ := split b
  exact ⟨s, ms, t, mt, fun eq => ne (Prod.ext ((same s ms).trans (same t mt).symm) eq)⟩

/-- Test precisely the minimal conflicts left intact by the first reading.
To respect a sender's information use `msg := send ∘ source`, where
`source` is what the sender actually observes. The message type is arbitrary. -/
theorem supplementIff [DecidableEq E] [∀ s a, Decidable (ok s a)] {msg : S → M} :
    SplitsAll states menu ok (fun s => (see s, msg s)) ↔
      ∀ b : Obstruction states menu ok, Obstruction.Irreducible b → ¬ b.Split see → b.Split msg := by
  refine splitsIffIrreducible.trans ?_
  constructor
  · intro split b minimal hidden
    obtain ⟨s, ms, t, mt, ne⟩ := split b minimal
    by_cases eq : see s = see t
    · exact ⟨s, ms, t, mt, fun e => ne (Prod.ext eq e)⟩
    · exact (hidden ⟨s, ms, t, mt, eq⟩).elim
  · intro separate b minimal
    if h : ∃ s ∈ b.rows, ∃ t ∈ b.rows, see s ≠ see t then
      obtain ⟨s, ms, t, mt, ne⟩ := h
      exact ⟨s, ms, t, mt, fun e => ne (congrArg Prod.fst e)⟩
    else
      obtain ⟨s, ms, t, mt, ne⟩ := separate b minimal h
      exact ⟨s, ms, t, mt, fun e => ne (congrArg Prod.snd e)⟩

/-- A flag computed from the retained reading can affect a particular
program, but cannot change whether *some* rule works. No equality tests. -/
theorem redundantIff {msg : S → M}
    (known : ∀ s ∈ states, ∀ t ∈ states, see s = see t → msg s = msg t) :
    SplitsAll states menu ok (fun s => (see s, msg s)) ↔ SplitsAll states menu ok see :=
  ⟨fun h => SplitsAll.refine h (fun s hs t ht e => Prod.ext e (known s hs t ht e)),
   fun h => SplitsAll.refine h (fun _ _ _ _ e => congrArg Prod.fst e)⟩

/-- A yes/no question is a special case of response. Its only conflicts
are witnessed by pairs. This equivalence requires no equality on readings. -/
theorem yesNoIff (states : List S) (question : S → Bool) (see : S → E) :
    SplitsAll states [false, true] (fun s a => question s = a) see ↔
      ∀ s ∈ states, ∀ t ∈ states, see s = see t → question s = question t := by
  constructor
  · intro split s ms t mt same
    if e : question s = question t then exact e else
      let pair : Obstruction states [false, true] (fun s a => question s = a) :=
        ⟨[s, t], List.forall_mem_cons.mpr ⟨ms, List.forall_mem_cons.mpr ⟨mt, fun _ h => nomatch h⟩⟩,
          Nat.le_refl _, fun a _ => by
            if h : question s = a then
              exact ⟨t, .tail _ (.head _), fun eq => e (h.trans eq.symm)⟩
            else exact ⟨s, .head _, h⟩, s, ms⟩
      exact (pair.notSplit (see := see) (z := see t) (List.forall_mem_cons.mpr
        ⟨same, List.forall_mem_cons.mpr ⟨rfl, fun _ h => nomatch h⟩⟩) (split pair)).elim
  · intro determined b
    apply b.mustSplit
    rintro _ ⟨s, ms, rfl⟩
    refine ⟨question s, ?_, fun t mt h => determined t mt s ms h⟩
    cases question s
    · exact .head _
    · exact .tail _ (.head _)

/-- A sender can only consult `source`, and the receiver only sees the
message and `receive`. For any proposed receiver, sending is itself a
finite choice. The sender abstains on unseen inputs. Neither a default
message nor equality on messages, receiver readings or actions is needed.

Acceptability may depend on the message (for instance, its cost). This
tests a fixed receiver. It does not enumerate possible receivers or
establish that the observations arrive in time. -/
theorem oneReplyIff {Q : Type y} [DecidableEq E]
    (states : List S) (messages : List M) (source : S → E) (receive : S → Q)
    (works : S → M → A → Prop) (act : M → Q → A)
    [∀ s m, Decidable (works s m (act m (receive s)))] :
    (∃ send : E → Option M,
      (∀ z, ¬ Occupied states source z → send z = none) ∧
      ∀ s ∈ states, ∃ m ∈ messages, send (source s) = some m ∧
        works s m (act m (receive s))) ↔
    SplitsAll states messages (fun s m => works s m (act m (receive s))) source := by
  constructor
  · rintro ⟨send, _, good⟩ b
    apply b.mustSplit
    rintro _ ⟨s, ms, rfl⟩
    obtain ⟨m, mm, sent, _⟩ := good s ms
    refine ⟨m, mm, ?_⟩
    intro t mt same
    obtain ⟨n, _, sent', ht⟩ := good t mt
    have e : n = m := Option.some.inj (sent'.symm.trans ((congrArg send same).trans sent))
    exact e ▸ ht
  · intro split
    obtain ⟨send, correct⟩ := (repairIff _ _ _ _).mpr split
    refine ⟨send, ?_, ?_⟩
    · intro z absent
      have h := correct z
      cases e : send z with
      | none => rfl
      | some m => rw [e] at h; exact (absent h.1).elim
    · intro s ms
      have h := correct (source s)
      cases e : send (source s) with
      | none => rw [e] at h; exact (h ⟨s, ms, rfl⟩).elim
      | some m => rw [e] at h; exact ⟨m, h.2.1, rfl, h.2.2 s ms rfl⟩

/-- Feasibility when a different action may be chosen for each row. -/
def Pointwise (states : List S) (menu : List A) (ok : S → A → Prop) : Prop :=
  ∀ s ∈ states, ∃ a ∈ menu, ok s a

/-- A row the menu never serves rules out *every* reading, even one
that identifies the state. For the empty menu it witnesses occupancy. -/
theorem noRepair {s : S} (listed : s ∈ states) (rejects : ∀ a ∈ menu, ¬ ok s a)
    (read : S → M) : ¬ SplitsAll states menu ok read := by
  intro split
  cases menu with
  | nil =>
    obtain ⟨_, m, _⟩ := split ⟨[], (fun _ m => nomatch m), Nat.le_refl _,
      (fun _ m => nomatch m), s, listed⟩
    cases m
  | cons a rest =>
    let b : Obstruction states (a :: rest) ok :=
      ⟨[s], List.forall_mem_cons.mpr ⟨listed, fun _ m => nomatch m⟩,
        Nat.succ_le_succ (Nat.zero_le _), fun t mt => ⟨s, .head _, rejects t mt⟩, s, listed⟩
    exact b.notSplit (z := read s) (List.forall_mem_cons.mpr ⟨rfl, fun _ m => nomatch m⟩)
      (split b)

variable [∀ s a, Decidable (ok s a)]

theorem SplitsAll.pointwise (split : SplitsAll states menu ok see) :
    Pointwise states menu ok := by
  intro s m
  if h : ∃ a ∈ menu, ok s a then exact h
  else exact (noRepair m (fun a ma ha => h ⟨a, ma, ha⟩) see split).elim

/-- Send an action index. Outside feasible rows, return the menu length.
This is a construction with access to the row, not a deployable sensor. -/
def recommendation (menu : List A) (ok : S → A → Prop) [∀ s a, Decidable (ok s a)]
    (s : S) : Nat :=
  match menu with
  | [] => 0
  | a :: as => if ok s a then 0 else (recommendation as ok s).succ

/-- One and the same menu action works for all rows sending this index. -/
theorem recommendation_spec {s : S} (feasible : ∃ a ∈ menu, ok s a) :
    recommendation menu ok s < menu.length ∧
      ∃ a ∈ menu, ∀ t, recommendation menu ok t = recommendation menu ok s → ok t a := by
  induction menu with
  | nil => obtain ⟨_, m, _⟩ := feasible; cases m
  | cons a as ih =>
    -- Reduce just this cons cell. No equality of decision procedures is needed.
    have step (t : S) : recommendation (a :: as) ok t =
        if ok t a then 0 else (recommendation as ok t).succ := rfl
    by_cases yes : ok s a
    · rw [step, if_pos yes]
      refine ⟨Nat.succ_pos _, a, .head _, ?_⟩
      intro t eq
      rw [step] at eq
      if h : ok t a then exact h else rw [if_neg h] at eq; cases eq
    · have tail : ∃ b ∈ as, ok s b := by
        obtain ⟨b, m, hb⟩ := feasible
        cases m with
        | head => exact (yes hb).elim
        | tail _ mem => exact ⟨b, mem, hb⟩
      obtain ⟨lt, b, m, works⟩ := ih tail
      rw [step, if_neg yes]
      refine ⟨Nat.succ_lt_succ lt, b, .tail _ m, ?_⟩
      intro t eq
      rw [step] at eq
      by_cases h : ok t a
      · rw [if_pos h] at eq; cases eq
      · rw [if_neg h] at eq; exact works t (Nat.succ.inj eq)

/-- A row-dependent recommendation suffices even on its own. -/
theorem Pointwise.recommends (each : Pointwise states menu ok) :
    SplitsAll states menu ok (recommendation menu ok) := by
  intro b
  apply b.mustSplit
  rintro z ⟨s, ms, rfl⟩
  obtain ⟨a, ma, good⟩ := (recommendation_spec (each s ms)).2
  exact ⟨a, ma, fun t _ e => good t e⟩

/-- Exactly when information alone could suffice. Only the acceptance
test is decidable. No equality is required on states, actions or readings. -/
theorem repairableIff (states : List S) (menu : List A) (ok : S → A → Prop) (see : S → E)
    [∀ s a, Decidable (ok s a)] :
    Pointwise states menu ok ↔
      ∃ msg : S → Nat, (∀ s ∈ states, msg s < menu.length) ∧
        SplitsAll states menu ok (fun s => (see s, msg s)) := by
  constructor
  · intro each
    exact ⟨recommendation menu ok, fun s m => (recommendation_spec (each s m)).1,
      SplitsAll.refine each.recommends (fun _ _ _ _ e => congrArg Prod.snd e)⟩
  · exact fun ⟨_, _, split⟩ => SplitsAll.pointwise split

/-- The three possibilities for a fixed table and menu. A failed menu
may also hide information problems. Repair it before diagnosing those. -/
inductive Diagnosis (states : List S) (menu : List A) (ok : S → A → Prop) (see : S → E) where
  | rule (f : E → Option A) (correct : ∀ z, CorrectAt states menu ok see z (f z))
  | noAction (s : S) (listed : s ∈ states) (rejects : ∀ a ∈ menu, ¬ ok s a)
  | needsSignal (z : E) (b : Obstruction states menu ok) (present : Occupied states see z)
      (same : ∀ s ∈ b.rows, see s = z) (minimal : Obstruction.Irreducible b) (each : Pointwise states menu ok)

/-- Retain the fast path of `solve`. On failure, check *all* rows before
blaming the reading. Only the returned conflict is minimized. -/
def diagnose (states : List S) (menu : List A) (ok : S → A → Prop) (see : S → E)
    [DecidableEq E] [∀ s a, Decidable (ok s a)] : Diagnosis states menu ok see :=
  match solve states menu ok see with
  | .rule f correct => .rule f correct
  | .blocked z b present same =>
    match findOrRefute (fun s => ∀ a ∈ menu, ¬ ok s a) states with
    | .inl hit => .noAction hit.val hit.property.1 hit.property.2
    | .inr no =>
      let small := Obstruction.shrink b
      .needsSignal z small.val present (fun s m => same s (small.property.1 s m))
        small.property.2 (by
          intro s m
          if h : ∃ a ∈ menu, ok s a then exact h
          else exact (no.down s m (fun a ma ha => h ⟨a, ma, ha⟩)).elim)

end Dao.Core.Kernel.ResponseDiagnosis
