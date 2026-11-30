import Becoming.FreeMass

/-!
# No free lunch for search
AI-written (row MP, lane nofreesearch, 30 November 2026), on row PL's `FreeMass`.

A black-box search asks the value of one key at a time and may choose its next key from the
values it has seen. Take the Boolean tables of `FreeMass.labelTables ks`: every listed key gets
an independent fair label, and, when `ks` has no repetition, each table on the listed keys is
counted once (the premise below forces that, by `fresh_distinct`). A deterministic
policy sees every sequence of values equally often exactly when, at the history of every
sequence of fewer than `|ks|` values, it asks a listed key it has not asked. So, summed over
all tables, no such policy scores better than another, whatever score of the values seen is
used. An advantage needs a world weighted otherwise than these tables; `dependence_wall` shows
one with dependent labels.

* `FreeMass.half_given_blind`, built by this lane and placed in `FreeMass`, is the conditional
  form of `FreeMass.unread_bit`, which is now proved by calling it twice. Let `k` be listed and
  let the event `E` take the same value on any two tables that agree off `k`. Then twice the
  number of tables with `E` and label `b` at `k` is the number of tables with `E`. Both
  premises are needed: at an unlisted key no table reads `true` (`unlisted_zero`), and an event
  that reads `k` breaks the count (`blind_needed`).
* `values_uniform`. Let `next` be `FreshOnRuns` for `ks`: at the history of every value
  sequence shorter than `ks`, it asks a listed key not yet asked. Then for `m ≤ |ks|`, each
  sequence `bs` of `m` values is seen on exactly `2 ^ (|ks| - m)` tables. The proof is an
  induction on `m` (`values_count`) whose step calls `FreeMass.half_given_blind`. Once the
  first values are fixed, the history is fixed (`run_history`), so the next key is fixed and
  fresh, and the event "the first values are `bs`" does not read it (`values_stay`).
* `values_uniform_iff`: the condition is exact. At the history of `bs`, a policy that asks an
  unlisted key shows `true` next on no table (`unlisted_unseen`), and one that asks a key again
  shows the other value next on no table (`asked_zero`). Each half is needed alone:
  `revisit_wall` is a policy that asks only listed keys and fails by asking one again, and
  `unlisted_wall` one that never asks a key twice and fails by asking an unlisted key first.
* `Fresh` asks the same at every listed history shorter than `ks`, whether or not it is the
  history of a value sequence. It gives
  `FreshOnRuns` (`fresh_on_runs`) and is strictly stronger (`reached_only`). For `ks` without
  repetition, every policy that asks the first unasked key of a history-dependent reordering of
  `ks` is `Fresh` (`ordered_fresh`), so adaptive policies meet the premise (`adaptive_fresh`).
* `performance_eq`: for any score `perf` of the values seen, the sum of the scores over the
  tables is `2 ^ (|ks| - m)` times the sum of `perf` over all Boolean courses of length `m`.
  Hence `same_performance`: two such policies score the same. `mixed_performance` is the same
  sum for a policy chosen by an independent coin, over the joint ensemble of tables and coins.
* `dependence_wall`: on the two dependent tables `(true, true, false)` and
  `(false, false, true)`, the adaptive policy "ask 0; then 1 if 0 showed true, else 2" finds a
  `true` within two queries on both, and the fixed order 0, 1 on one. Over all eight tables
  both total six, the value `performance_eq` gives.

This is the counting form of Wolpert and Macready (1997), Theorem 1, with these narrowings.
Values are Boolean. The labels are independent and fair: for `ks` without repetition, every
table on the listed keys is counted once. Policies are deterministic. A stochastic policy is a
mixture over an independent coin (`mixed_performance`). Wolpert and Macready allow any finite
value set. It is told beside `FreeMass.record_half` and `FreeMass.fair_unread_error`, the
off-training-set form for prediction (Wolpert 1996). `UnseenOnAverage.independent_coins` is the
prediction-side mixture law. Its statement concerns `missWeight` on sample–coin pairs and does
not have this form, so `mixed_performance` follows its pattern without calling it.

Two choices of statement are told here.
* Blindness at `k` is agreement off `k`: `∀ h h', (∀ i, i ≠ k → h i = h' i) → E h = E h'`,
  the premise of `FreeMass.unread_bit`. The form `∀ h b, E (setLabel h k b) = E h` follows
  from it (`FreeMass.unread_of_blind`). The reverse is proved here only from extensionality of
  `K → Bool` (`blind_of_unread`). Lean proves `funext` from `Quot.sound`, which this core
  excludes, and no proof without it was found. So `half_given_unread`, the statement in that
  form, takes extensionality as a premise. Where `k` is the first listed key, the setLabel form
  needs no extensionality (`FreeMass.half_given_unread_head`): the tables are `setLabel h k b`
  there, so the premise applies to them directly. At a later key the tables set `k` under the
  labels of the keys before it, and the premise says nothing about those functions without
  extensionality.
* No `Distinct ks` premise appears. It would add nothing: a policy fresh on its runs asks
  `|ks|` different listed keys in `|ks|` queries, so `ks` has no repetition
  (`fresh_distinct`).
-/

namespace Becoming.NoFreeSearch

open FreeMass

variable {K : Type}

/-! ## Runs of a deterministic policy -/

/-- The first `m` queries of the policy `next` on the table `h`, the latest first. Each query
is the key `next` chooses from the history so far, with its label in `h`. -/
def run (next : List (K × Bool) → K) (h : K → Bool) : Nat → List (K × Bool)
  | 0 => []
  | m + 1 => (next (run next h m), h (next (run next h m))) :: run next h m

/-- The history of `next` when the values it sees are `bs`, the latest first. Every run is the
history of the values it shows (`run_history`). -/
def history (next : List (K × Bool) → K) : List Bool → List (K × Bool)
  | [] => []
  | b :: bs => (next (history next bs), b) :: history next bs

/-- At every history shorter than `ks` whose keys are listed in `ks`, the policy asks a listed
key it has not asked. -/
def Fresh (ks : List K) (next : List (K × Bool) → K) : Prop :=
  ∀ past : List (K × Bool), past.length < ks.length → (∀ e, e ∈ past → e.1 ∈ ks) →
    next past ∈ ks ∧ ¬ next past ∈ past.map Prod.fst

/-- At the history of every value sequence shorter than `ks`, the policy asks a listed key it
has not asked. -/
def FreshOnRuns (ks : List K) (next : List (K × Bool) → K) : Prop :=
  ∀ bs : List Bool, bs.length < ks.length →
    next (history next bs) ∈ ks ∧ ¬ next (history next bs) ∈ (history next bs).map Prod.fst

/-- A run of `m` queries shows `m` values. -/
theorem values_length (next : List (K × Bool) → K) (h : K → Bool) :
    ∀ m, ((run next h m).map Prod.snd).length = m
  | 0 => rfl
  | m + 1 => congrArg (· + 1) (values_length next h m)

/-- The history of `bs` has one query for each value of `bs`. -/
theorem history_length (next : List (K × Bool) → K) :
    ∀ bs : List Bool, (history next bs).length = bs.length
  | [] => rfl
  | _ :: bs => congrArg (· + 1) (history_length next bs)

/-- A run is the history of the values it shows: what a deterministic policy asks is fixed by
the values it has seen. -/
theorem run_history (next : List (K × Bool) → K) (h : K → Bool) :
    ∀ m, run next h m = history next ((run next h m).map Prod.snd)
  | 0 => rfl
  | m + 1 => by
    show (next (run next h m), h (next (run next h m))) :: run next h m =
      (next (history next ((run next h m).map Prod.snd)), h (next (run next h m))) ::
        history next ((run next h m).map Prod.snd)
    rw [← run_history next h m]

/-- Every entry of a run is a key with its label in the table. -/
theorem run_reads (next : List (K × Bool) → K) (h : K → Bool) :
    ∀ m e, e ∈ run next h m → h e.1 = e.2
  | 0, _, mem => nomatch (mem : _ ∈ ([] : List (K × Bool)))
  | m + 1, e, mem =>
    match mem_cons_cases
        (mem : e ∈ (next (run next h m), h (next (run next h m))) :: run next h m) with
    | .inl eq => Eq.subst (motive := fun x : K × Bool => h x.1 = x.2) eq.symm rfl
    | .inr inside => run_reads next h m e inside

/-- Two tables that agree on every key a run asks give the same run. -/
theorem run_agree (next : List (K × Bool) → K) {h h' : K → Bool} :
    ∀ m, (∀ e, e ∈ run next h m → h' e.1 = h e.1) → run next h' m = run next h m
  | 0, _ => rfl
  | m + 1, agree => by
    have rest : run next h' m = run next h m :=
      run_agree next m fun e mem => agree e (.tail _ mem)
    have here : h' (next (run next h m)) = h (next (run next h m)) :=
      agree (next (run next h m), h (next (run next h m))) (.head (run next h m))
    show (next (run next h' m), h' (next (run next h' m))) :: run next h' m =
      (next (run next h m), h (next (run next h m))) :: run next h m
    rw [rest, here]

/-- Let `h` and `h'` agree off `k`, and let `k` not be asked on the history of `bs`. If the
run on `h` shows `bs`, so does the run on `h'`. -/
theorem values_stay (next : List (K × Bool) → K) {k : K} {bs : List Bool}
    (unasked : ¬ k ∈ (history next bs).map Prod.fst) {h h' : K → Bool}
    (agree : ∀ i, i ≠ k → h i = h' i) {m : Nat} (seen : (run next h m).map Prod.snd = bs) :
    (run next h' m).map Prod.snd = bs := by
  have path : run next h m = history next bs :=
    (run_history next h m).trans (congrArg (history next) seen)
  have same : run next h' m = run next h m := by
    apply run_agree next m
    intro e mem
    have listed : e ∈ history next bs := Eq.subst (motive := fun l => e ∈ l) path mem
    have ne : e.1 ≠ k := fun eq =>
      unasked (Eq.subst (motive := fun x => x ∈ (history next bs).map Prod.fst) eq
        (ListTests.mem_map_of (f := Prod.fst) listed))
    exact (agree e.1 ne).symm
  rw [same]
  exact seen

/-- The run of `m + 1` queries shows `b :: bs` exactly when the run of `m` shows `bs` and the
label is `b` at the key asked next on the history of `bs`. -/
theorem extend_indicator (next : List (K × Bool) → K) (h : K → Bool) (m : Nat) (b : Bool)
    (bs : List Bool) :
    (if (run next h (m + 1)).map Prod.snd = b :: bs then 1 else 0) =
      (decide ((run next h m).map Prod.snd = bs) && (h (next (history next bs)) == b)).toNat := by
  show (if h (next (run next h m)) :: (run next h m).map Prod.snd = b :: bs then 1 else 0) = _
  match decEq ((run next h m).map Prod.snd) bs with
  | isTrue seen =>
    have path : run next h m = history next bs :=
      (run_history next h m).trans (congrArg (history next) seen)
    rw [decide_eq_true seen, seen, path]
    cases h (next (history next bs)) <;> cases b
    · exact if_pos rfl
    · exact if_neg fun e => Bool.noConfusion (List.cons.inj e).1
    · exact if_neg fun e => Bool.noConfusion (List.cons.inj e).1
    · exact if_pos rfl
  | isFalse unseen =>
    rw [decide_eq_false unseen]
    exact if_neg fun e => unseen (List.cons.inj e).2

/-- Under `Fresh`, the keys of the history of at most `|ks|` values are listed. -/
theorem history_listed (ks : List K) (next : List (K × Bool) → K) (fresh : Fresh ks next) :
    ∀ bs : List Bool, bs.length ≤ ks.length → ∀ e, e ∈ history next bs → e.1 ∈ ks
  | [], _, _, mem => nomatch (mem : _ ∈ ([] : List (K × Bool)))
  | _ :: bs, le, e, mem =>
    have lt : bs.length < ks.length := le
    have short : (history next bs).length < ks.length :=
      Eq.subst (motive := fun n => n < ks.length) (history_length next bs).symm lt
    have earlier := history_listed ks next fresh bs (Nat.le_of_lt lt)
    match mem_cons_cases mem with
    | .inl eq => Eq.subst (motive := fun x : K × Bool => x.1 ∈ ks) eq.symm
        (fresh (history next bs) short earlier).1
    | .inr inside => earlier e inside

/-- Freshness at every listed history gives freshness at the history of every value sequence. -/
theorem fresh_on_runs {ks : List K} {next : List (K × Bool) → K} (fresh : Fresh ks next) :
    FreshOnRuns ks next :=
  fun bs short => fresh (history next bs)
    (Eq.subst (motive := fun n => n < ks.length) (history_length next bs).symm short)
    (history_listed ks next fresh bs (Nat.le_of_lt short))

/-- Under `FreshOnRuns`, the keys asked on the history of at most `|ks|` values are listed, and
none is asked twice. -/
theorem history_keys (ks : List K) (next : List (K × Bool) → K) (fresh : FreshOnRuns ks next) :
    ∀ bs : List Bool, bs.length ≤ ks.length →
      Distinct ((history next bs).map Prod.fst) ∧
        ∀ x, x ∈ (history next bs).map Prod.fst → x ∈ ks
  | [], _ => ⟨trivial, fun _ mem => nomatch (mem : _ ∈ ([] : List K))⟩
  | _ :: bs, le =>
    have earlier := history_keys ks next fresh bs (Nat.le_of_lt le)
    have now := fresh bs le
    ⟨⟨now.2, earlier.1⟩, fun x mem => match mem_cons_cases mem with
      | .inl eq => Eq.subst (motive := fun y => y ∈ ks) eq.symm now.1
      | .inr inside => earlier.2 x inside⟩

/-- A list without repetition, with at least `|pre| + |ks|` members, all in `pre ++ ks`, leaves
no repetition in `ks`. -/
theorem distinct_of_cover : ∀ (ks pre l : List K), Distinct l →
    (∀ x, x ∈ l → x ∈ pre ++ ks) → pre.length + ks.length ≤ l.length → Distinct ks
  | [], _, _, _, _, _ => trivial
  | a :: as, pre, l, distinct, cover, long =>
    ⟨fun again =>
      have sub : ∀ x, x ∈ l → x ∈ pre ++ as := fun x mem =>
        match ListTests.mem_append_iff.mp (cover x mem) with
        | .inl front => ListTests.mem_append_iff.mpr (.inl front)
        | .inr back => match mem_cons_cases back with
          | .inl here => ListTests.mem_append_iff.mpr
              (.inr (Eq.subst (motive := fun y => y ∈ as) here.symm again))
          | .inr later => ListTests.mem_append_iff.mpr (.inr later)
      have short : l.length ≤ pre.length + as.length :=
        Nat.le_trans (length_le_of_sub distinct sub) (Nat.le_of_eq (ListTests.length_append pre as))
      have over : pre.length + as.length < l.length := long
      Nat.lt_irrefl _ (Nat.lt_of_lt_of_le over short),
     distinct_of_cover as (pre ++ [a]) l distinct
      (fun x mem => Eq.subst (motive := fun y => x ∈ y) (ListTests.append_assoc pre [a] as).symm
        (cover x mem))
      (Nat.le_trans (Nat.le_of_eq
        ((congrArg (· + as.length) (ListTests.length_append pre [a])).trans
          (Nat.succ_add pre.length as.length))) long)⟩

/-- **A policy fresh on its runs needs a list without repetition.** Its first `|ks|` queries
ask `|ks|` different listed keys, so `ks` has no repetition. Adding `Distinct ks` to
`values_uniform` would therefore give an equivalent statement. -/
theorem fresh_distinct (ks : List K) (next : List (K × Bool) → K) (fresh : FreshOnRuns ks next) :
    Distinct ks :=
  have full : (ks.map fun _ => false).length = ks.length := length_map _ ks
  have keys := history_keys ks next fresh (ks.map fun _ => false) (Nat.le_of_eq full)
  distinct_of_cover ks [] _ keys.1 keys.2
    (Nat.le_of_eq ((Nat.zero_add _).trans (full.symm.trans ((history_length next _).symm.trans
      (length_map Prod.fst _).symm))))

section Tables

variable [DecidableEq K]

/-- Whether `k` is in the list, decided with `DecidableEq`. -/
def askedB (k : K) : List K → Bool
  | [] => false
  | a :: as => if a = k then true else askedB k as

theorem mem_of_askedB {k : K} : ∀ {l : List K}, askedB k l = true → k ∈ l
  | [], e => Bool.noConfusion e
  | a :: as, e =>
    match decEq a k with
    | isTrue same => Eq.subst (motive := fun y => k ∈ y :: as) same.symm (.head as)
    | isFalse other =>
      have e' : askedB k as = true := (if_neg other).symm.trans e
      .tail a (mem_of_askedB e')

theorem not_mem_of_askedB {k : K} : ∀ {l : List K}, askedB k l = false → ¬ k ∈ l
  | [], _, mem => nomatch mem
  | a :: as, e, mem =>
    match decEq a k with
    | isTrue same => Bool.noConfusion ((if_pos same).symm.trans e)
    | isFalse other =>
      have e' : askedB k as = false := (if_neg other).symm.trans e
      match mem_cons_cases mem with
      | .inl back => other back.symm
      | .inr inside => not_mem_of_askedB e' inside

/-! ## The two premises of `FreeMass.half_given_blind`, and its setLabel form

`FreeMass.half_given_blind`, with its helpers `FreeMass.unread_of_blind` and
`FreeMass.half_given_unread_head`, is in `FreeMass`, where `FreeMass.unread_bit` is proved as
its case. -/

/-- With extensionality of `K → Bool` as a premise, "setting the label at `k` does not change
`E`" gives blindness at `k`. -/
theorem blind_of_unread (ext : ∀ f g : K → Bool, (∀ i, f i = g i) → f = g) {k : K}
    {E : (K → Bool) → Bool} (unread : ∀ h b, E (setLabel h k b) = E h) :
    ∀ h h', (∀ i, i ≠ k → h i = h' i) → E h = E h' :=
  fun h h' agree =>
    have reset : setLabel h k (h' k) = h' := ext _ _ fun i =>
      match decEq i k with
      | isTrue same => (if_pos same).trans (congrArg h' same.symm)
      | isFalse other => (if_neg other).trans (agree i other)
    (unread h (h' k)).symm.trans (congrArg E reset)

/-- `FreeMass.half_given_blind` with "does not read `k`" stated as
`∀ h b, E (setLabel h k b) = E h`. It takes extensionality of `K → Bool` as a premise (Lean's
`funext` rests on `Quot.sound`). At the first listed key no such premise is needed
(`FreeMass.half_given_unread_head`). -/
theorem half_given_unread (ext : ∀ f g : K → Bool, (∀ i, f i = g i) → f = g) (ks : List K)
    (k : K) (listed : k ∈ ks) (E : (K → Bool) → Bool)
    (unread : ∀ h b, E (setLabel h k b) = E h) (b : Bool) :
    2 * total (labelTables ks) (fun h => (E h && (h k == b)).toNat) =
      total (labelTables ks) (fun h => (E h).toNat) :=
  half_given_blind ks k listed E (blind_of_unread ext unread) b

/-- **At an unlisted key no table reads `true`.** If `k` is not listed in `ks`, no table of
`FreeMass.labelTables ks` carries `true` at `k`, whatever event `E` goes with it. So the listed
premise of `FreeMass.half_given_blind` is needed: at an unlisted key its left side is `0`, while
the event `true` holds on `2 ^ |ks|` tables. -/
theorem unlisted_zero (ks : List K) (k : K) (unlisted : ¬ k ∈ ks) (E : (K → Bool) → Bool) :
    total (labelTables ks) (fun h => (E h && (h k == true)).toNat) = 0 := by
  induction ks generalizing E with
  | nil =>
    show (E (fun _ => false) && (false == true)).toNat + 0 = 0
    cases E (fun _ => false) <;> rfl
  | cons j js ih =>
    have ne : k ≠ j := fun eq =>
      unlisted (Eq.subst (motive := fun x => x ∈ j :: js) eq.symm (.head js))
    have rest : ¬ k ∈ js := fun mem => unlisted (.tail j mem)
    have child (c : Bool) : total (labelTables js)
        (fun h => (E (setLabel h j c) && (setLabel h j c k == true)).toNat) = 0 := by
      rw [total_congr (fun h => congrArg (fun v => (E (setLabel h j c) && (v == true)).toNat)
        (show setLabel h j c k = h k from if_neg ne)) (labelTables js)]
      exact ih rest _
    rw [tables_cons, total_add, child true, child false, Nat.add_zero]

/-- **The blindness premise of `FreeMass.half_given_blind` is needed.** At a listed key `k`, the
event "the label at `k` is `true`" reads `k`. All of its tables carry `true` at `k`, so twice
their number is not their number, which is `2 ^ (|ks| - 1) > 0`. -/
theorem blind_needed (ks : List K) (k : K) (listed : k ∈ ks) :
    2 * total (labelTables ks) (fun h => ((h k == true) && (h k == true)).toNat) ≠
      total (labelTables ks) (fun h => (h k == true).toNat) := by
  intro eq
  have self (h : K → Bool) : ((h k == true) && (h k == true)).toNat = (h k == true).toNat := by
    cases (h k == true) <;> rfl
  rw [total_congr self] at eq
  have whole : 2 * total (labelTables ks) (fun h => (h k == true).toNat) = 2 ^ ks.length :=
    (half_given_blind ks k listed (fun _ => true) (fun _ _ _ => rfl) true).trans
      ((total_ones _).trans (tables_length ks))
  rw [eq] at whole
  rw [whole] at eq
  have zero : 2 ^ ks.length = 0 :=
    add_right_cancel _ ((Nat.two_mul _).symm.trans (eq.trans (Nat.zero_add _).symm))
  exact Nat.lt_irrefl 0 (Eq.subst (motive := fun n => 0 < n) zero (Naturals.two_pow_pos _))

/-! ## Every sequence of values equally often, exactly for policies fresh on their runs -/

/-- The count behind `values_uniform`, stated with `m + r = |ks|`; its step calls
`half_given_blind`. -/
theorem values_count (ks : List K) (next : List (K × Bool) → K) (fresh : FreshOnRuns ks next) :
    ∀ m r, m + r = ks.length → ∀ bs : List Bool, bs.length = m →
      total (labelTables ks) (fun h => if (run next h m).map Prod.snd = bs then 1 else 0) =
        2 ^ r
  | 0, r, sum, bs, len => by
    rw [nil_of_length_zero len]
    show total (labelTables ks) (fun _ => 1) = 2 ^ r
    rw [total_ones, tables_length, ← sum, Nat.zero_add]
  | _ + 1, _, _, [], len => Nat.noConfusion len
  | m + 1, r, sum, b :: bs, len => by
    have len' : bs.length = m := Nat.succ.inj len
    have before : m < ks.length := Nat.le_trans (Nat.le_add_right (m + 1) r) (Nat.le_of_eq sum)
    have key := fresh bs (Eq.subst (motive := fun n => n < ks.length) len'.symm before)
    have blindA : ∀ h h', (∀ i, i ≠ next (history next bs) → h i = h' i) →
        decide ((run next h m).map Prod.snd = bs) = decide ((run next h' m).map Prod.snd = bs) :=
      fun h h' agree => match decEq ((run next h m).map Prod.snd) bs with
        | isTrue seen => (decide_eq_true seen).trans
            (decide_eq_true (values_stay next key.2 agree seen)).symm
        | isFalse unseen => (decide_eq_false unseen).trans (decide_eq_false fun seen' =>
            unseen (values_stay next key.2 (fun i ne => (agree i ne).symm) seen')).symm
    have indicator (h : K → Bool) : (decide ((run next h m).map Prod.snd = bs)).toNat =
        if (run next h m).map Prod.snd = bs then 1 else 0 :=
      match decEq ((run next h m).map Prod.snd) bs with
      | isTrue seen => (congrArg Bool.toNat (decide_eq_true seen)).trans (if_pos seen).symm
      | isFalse unseen =>
        (congrArg Bool.toNat (decide_eq_false unseen)).trans (if_neg unseen).symm
    have rest := values_count ks next fresh m (r + 1) ((Nat.succ_add m r).symm.trans sum) bs len'
    rw [total_congr (extend_indicator next · m b bs)]
    refine Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two ?_
    rw [half_given_blind ks _ key.1 (fun h => decide ((run next h m).map Prod.snd = bs)) blindA b,
      total_congr indicator, rest, Nat.pow_succ]
    exact Nat.mul_comm _ _

/-- **A policy fresh on its runs sees every sequence of values equally often.** Let `next` be
`FreshOnRuns` for `ks` and `m ≤ |ks|`. Each Boolean sequence `bs` of length `m` is the sequence
of values seen in the first `m` queries on exactly `2 ^ (|ks| - m)` of the tables of
`FreeMass.labelTables ks`. Counting form of Wolpert and Macready (1997), Theorem 1, for Boolean
values and deterministic policies. A `Fresh` policy meets the premise (`fresh_on_runs`). -/
theorem values_uniform (ks : List K) (next : List (K × Bool) → K) (fresh : FreshOnRuns ks next)
    (m : Nat) (le : m ≤ ks.length) (bs : List Bool) (len : bs.length = m) :
    total (labelTables ks) (fun h => if (run next h m).map Prod.snd = bs then 1 else 0) =
      2 ^ (ks.length - m) :=
  values_count ks next fresh m (ks.length - m) (add_sub_of_le le) bs len

/-- **A policy that asks an unlisted key shows `true` there on no table.** If, on the history of
`bs`, the policy asks a key not listed in `ks`, no table shows `true` after `bs`. -/
theorem unlisted_unseen (ks : List K) (next : List (K × Bool) → K) (bs : List Bool)
    (unlisted : ¬ next (history next bs) ∈ ks) :
    total (labelTables ks)
        (fun h => if (run next h (bs.length + 1)).map Prod.snd = true :: bs then 1 else 0) = 0 :=
  (total_congr (extend_indicator next · bs.length true bs) _).trans
    (unlisted_zero ks _ unlisted (fun h => decide ((run next h bs.length).map Prod.snd = bs)))

/-- **A policy that asks a key again sees nothing new.** Let the history of `bs` hold the entry
`e`, and let the policy ask `e.1` again on it. On every table that shows `bs`, the label at
`e.1` is `e.2`, so no table shows `!e.2` after `bs`. -/
theorem asked_zero (ks : List K) (next : List (K × Bool) → K) (bs : List Bool) {e : K × Bool}
    (mem : e ∈ history next bs) (again : next (history next bs) = e.1) :
    total (labelTables ks)
        (fun h => if (run next h (bs.length + 1)).map Prod.snd = (!e.2) :: bs then 1 else 0) =
      0 := by
  have flip (c : Bool) : (c == !c) = false := by cases c <;> rfl
  rw [total_congr (extend_indicator next · bs.length (!e.2) bs)]
  exact total_eq_zero fun h _ =>
    match decEq ((run next h bs.length).map Prod.snd) bs with
    | isTrue seen =>
      have path : run next h bs.length = history next bs :=
        (run_history next h bs.length).trans (congrArg (history next) seen)
      have reads : h e.1 = e.2 :=
        run_reads next h bs.length e (Eq.subst (motive := fun l => e ∈ l) path.symm mem)
      have hit : (h (next (history next bs)) == !e.2) = false :=
        (congrArg (fun k => h k == !e.2) again).trans
          ((congrArg (· == !e.2) reads).trans (flip e.2))
      (congrArg (fun x => (x && (h (next (history next bs)) == !e.2)).toNat)
        (decide_eq_true seen)).trans ((congrArg (fun y => (true && y).toNat) hit).trans rfl)
    | isFalse unseen =>
      (congrArg (fun x => (x && (h (next (history next bs)) == !e.2)).toNat)
        (decide_eq_false unseen)).trans rfl

/-- **The condition of `values_uniform` is exact.** For `next` and `ks`, every Boolean sequence
of length `m ≤ |ks|` is seen on exactly `2 ^ (|ks| - m)` tables of `FreeMass.labelTables ks`
if and only if `next` is `FreshOnRuns` for `ks`. Where it is not, `unlisted_unseen` or
`asked_zero` gives a sequence seen on no table. -/
theorem values_uniform_iff (ks : List K) (next : List (K × Bool) → K) :
    (∀ m, m ≤ ks.length → ∀ bs : List Bool, bs.length = m →
        total (labelTables ks) (fun h => if (run next h m).map Prod.snd = bs then 1 else 0) =
          2 ^ (ks.length - m)) ↔
      FreshOnRuns ks next :=
  ⟨fun uniform bs short =>
    have seen (b : Bool) : total (labelTables ks)
        (fun h => if (run next h (bs.length + 1)).map Prod.snd = b :: bs then 1 else 0) ≠ 0 :=
      Nat.ne_of_gt (Eq.subst (motive := fun n => 0 < n)
        (uniform (bs.length + 1) short (b :: bs) rfl).symm (Naturals.two_pow_pos _))
    ⟨match e : askedB (next (history next bs)) ks with
      | true => mem_of_askedB e
      | false => absurd (unlisted_unseen ks next bs (not_mem_of_askedB e)) (seen true),
     fun asked => match ListTests.mem_map_iff.mp asked with
      | ⟨_, mem, eq⟩ => seen _ (asked_zero ks next bs mem eq.symm)⟩,
   fun fresh m le bs len => values_uniform ks next fresh m le bs len⟩

/-- **The score summed over the tables does not depend on the policy.** For `next`
`FreshOnRuns` for `ks`, `m ≤ |ks|` and any score `perf` of the values seen, the sum over the
tables is `2 ^ (|ks| - m)` times the sum of `perf` over the Boolean courses of length `m`. -/
theorem performance_eq (ks : List K) (next : List (K × Bool) → K) (fresh : FreshOnRuns ks next)
    {m : Nat} (le : m ≤ ks.length) (perf : List Bool → Nat) :
    total (labelTables ks) (fun h => perf ((run next h m).map Prod.snd)) =
      2 ^ (ks.length - m) * total (Typicality.courses m) perf := by
  have single (h : K → Bool) : perf ((run next h m).map Prod.snd) =
      total (Typicality.courses m)
        (fun bs => if decide (bs = (run next h m).map Prod.snd) = true then perf bs else 0) :=
    (ConditionalWeights.mass_single perf _ (TypicalRuns.distinct_courses m)
      (Typicality.mem_courses_iff.mpr (values_length next h m))).symm.trans
      (ConditionalWeights.mass_eq_total _ _ _)
  have flip (bs : List Bool) (h : K → Bool) :
      (if decide (bs = (run next h m).map Prod.snd) = true then perf bs else 0) =
        perf bs * (if (run next h m).map Prod.snd = bs then 1 else 0) :=
    match decEq ((run next h m).map Prod.snd) bs with
    | isTrue seen => (if_pos (decide_eq_true seen.symm)).trans
        ((Nat.mul_one _).symm.trans (congrArg (perf bs * ·) (if_pos seen).symm))
    | isFalse unseen => (if_neg fun d => unseen (of_decide_eq_true d).symm).trans
        ((Nat.mul_zero _).symm.trans (congrArg (perf bs * ·) (if_neg unseen).symm))
  calc total (labelTables ks) (fun h => perf ((run next h m).map Prod.snd))
      = total (labelTables ks) (fun h => total (Typicality.courses m)
          (fun bs => if decide (bs = (run next h m).map Prod.snd) = true then perf bs else 0)) :=
        total_congr single _
    _ = total (Typicality.courses m) (fun bs => total (labelTables ks)
          (fun h => if decide (bs = (run next h m).map Prod.snd) = true then perf bs else 0)) :=
        total_swap _ _ _
    _ = total (Typicality.courses m) (fun bs => perf bs * total (labelTables ks)
          (fun h => if (run next h m).map Prod.snd = bs then 1 else 0)) :=
        total_congr (fun bs => (total_congr (flip bs) _).trans (total_mul _ _ _)) _
    _ = total (Typicality.courses m) (fun bs => 2 ^ (ks.length - m) * perf bs) :=
        total_congr_on fun bs mem => (congrArg (perf bs * ·) (values_uniform ks next fresh m le bs
          (Typicality.mem_courses_iff.mp mem))).trans (Nat.mul_comm _ _)
    _ = 2 ^ (ks.length - m) * total (Typicality.courses m) perf := total_mul _ _ _

/-- **No policy fresh on its runs outscores another, summed over the tables.** Two policies
`FreshOnRuns` for `ks` give every score of the first `m ≤ |ks|` values the same sum over
`FreeMass.labelTables ks`. -/
theorem same_performance (ks : List K) (next next' : List (K × Bool) → K)
    (fresh : FreshOnRuns ks next) (fresh' : FreshOnRuns ks next') {m : Nat}
    (le : m ≤ ks.length) (perf : List Bool → Nat) :
    total (labelTables ks) (fun h => perf ((run next h m).map Prod.snd)) =
      total (labelTables ks) (fun h => perf ((run next' h m).map Prod.snd)) :=
  (performance_eq ks next fresh le perf).trans (performance_eq ks next' fresh' le perf).symm

/-- **A policy chosen by an independent coin.** Pair every table of `FreeMass.labelTables ks`
with every coin `c` of `coins`, weighted `w c`, and let the coin choose the policy `next c`,
each `FreshOnRuns` for `ks`. Over this joint ensemble the weighted score is the total coin
weight times the uniform sum of `performance_eq`. The proof swaps the two sums and calls
`performance_eq` at each coin: it adds no count beyond `performance_eq`, and states its reading
for stochastic policies. -/
theorem mixed_performance {C : Type} (ks : List K) (coins : List C) (w : C → Nat)
    (next : C → List (K × Bool) → K) (fresh : ∀ c, c ∈ coins → FreshOnRuns ks (next c))
    {m : Nat} (le : m ≤ ks.length) (perf : List Bool → Nat) :
    total (openSteps (labelTables ks) coins)
        (fun z => w z.2 * perf ((run (next z.2) z.1 m).map Prod.snd)) =
      total coins w * (2 ^ (ks.length - m) * total (Typicality.courses m) perf) :=
  calc total (openSteps (labelTables ks) coins)
        (fun z => w z.2 * perf ((run (next z.2) z.1 m).map Prod.snd))
      = total (labelTables ks)
          (fun h => total coins (fun c => w c * perf ((run (next c) h m).map Prod.snd))) :=
        (Routes.total_joinMap _ _ _).trans (total_congr (fun h => total_map (fun c => (h, c))
          (fun z => w z.2 * perf ((run (next z.2) z.1 m).map Prod.snd)) coins) _)
    _ = total coins (fun c =>
          total (labelTables ks) (fun h => w c * perf ((run (next c) h m).map Prod.snd))) :=
        total_swap _ _ _
    _ = total coins (fun c =>
          w c * total (labelTables ks) (fun h => perf ((run (next c) h m).map Prod.snd))) :=
        total_congr (fun c => total_mul (w c) _ _) _
    _ = total coins w * (2 ^ (ks.length - m) * total (Typicality.courses m) perf) :=
        (total_congr_on fun c mem =>
          congrArg (w c * ·) (performance_eq ks (next c) (fresh c mem) le perf)).trans
          (Loops.total_mul_const w _ coins)

/-! ## Fresh policies exist, adaptive ones included -/

/-- The first key of `order` not in `asked`; `d` if there is none. -/
def firstNotIn (asked : List K) (d : K) : List K → K
  | [] => d
  | k :: rest => bif askedB k asked then firstNotIn asked d rest else k

/-- `firstNotIn` returns a key of `order` not in `asked`, unless every key of `order` is in
`asked`. -/
theorem firstNotIn_spec (asked : List K) (d : K) : ∀ order : List K,
    (firstNotIn asked d order ∈ order ∧ ¬ firstNotIn asked d order ∈ asked) ∨
      ∀ x, x ∈ order → x ∈ asked
  | [] => .inr fun _ mem => nomatch mem
  | k :: rest =>
    match e : askedB k asked with
    | true =>
      have step : firstNotIn asked d (k :: rest) = firstNotIn asked d rest :=
        congrArg (fun c => bif c then firstNotIn asked d rest else k) e
      match firstNotIn_spec asked d rest with
      | .inl got => .inl ⟨Eq.subst (motive := fun y => y ∈ k :: rest) step.symm (.tail k got.1),
          Eq.subst (motive := fun y => ¬ y ∈ asked) step.symm got.2⟩
      | .inr every => .inr fun x mem => match mem_cons_cases mem with
        | .inl here => Eq.subst (motive := fun y => y ∈ asked) here.symm (mem_of_askedB e)
        | .inr inside => every x inside
    | false =>
      have step : firstNotIn asked d (k :: rest) = k :=
        congrArg (fun c => bif c then firstNotIn asked d rest else k) e
      .inl ⟨Eq.subst (motive := fun y => y ∈ k :: rest) step.symm (.head rest),
        Eq.subst (motive := fun y => ¬ y ∈ asked) step.symm (not_mem_of_askedB e)⟩

/-- Ask the first key of `order past` not asked in `past`; `d` if every one was asked. -/
def ordered (order : List (K × Bool) → List K) (d : K) (past : List (K × Bool)) : K :=
  firstNotIn (past.map Prod.fst) d (order past)

/-- At every history shorter than a list `ks` without repetition, the ordered policy of a
reordering of `ks` asks a listed key not yet asked, whatever keys the history holds. -/
theorem ordered_fresh_at (ks : List K) (distinct : Distinct ks) (d : K)
    (order : List (K × Bool) → List K) (within : ∀ past k, k ∈ order past → k ∈ ks)
    (covers : ∀ past k, k ∈ ks → k ∈ order past) (past : List (K × Bool))
    (short : past.length < ks.length) :
    ordered order d past ∈ ks ∧ ¬ ordered order d past ∈ past.map Prod.fst :=
  match firstNotIn_spec (past.map Prod.fst) d (order past) with
  | .inl got => ⟨within past _ got.1, got.2⟩
  | .inr every =>
    have le : ks.length ≤ (past.map Prod.fst).length :=
      length_le_of_sub distinct fun k mem => every k (covers past k mem)
    absurd (Nat.lt_of_le_of_lt (Nat.le_trans le (Nat.le_of_eq (length_map Prod.fst past)))
      short) (Nat.lt_irrefl _)

/-- **Fresh policies exist, adaptive ones included.** Let `ks` have no repetition, and let
`order past` list only keys of `ks` and every key of `ks`, in an order that may depend on the
history `past`. Asking the first key of `order past` not yet asked is `Fresh` for `ks`. The
premise `Distinct ks` cannot be dropped: `Fresh` implies it (`fresh_on_runs`, `fresh_distinct`). -/
theorem ordered_fresh (ks : List K) (distinct : Distinct ks) (d : K)
    (order : List (K × Bool) → List K) (within : ∀ past k, k ∈ order past → k ∈ ks)
    (covers : ∀ past k, k ∈ ks → k ∈ order past) : Fresh ks (ordered order d) :=
  fun past short _ => ordered_fresh_at ks distinct d order within covers past short

/-! ## The two walls: one per half of the condition -/

/-- **Asking a listed key twice breaks the count.** Let `a` be listed and `|ks| ≥ 2`. The policy
that always asks `a` asks only listed keys, and it is not `FreshOnRuns`. It shows `true` after
`false` on no table (`asked_zero`), while a uniform count would be `2 ^ (|ks| - 2) > 0`. -/
theorem revisit_wall (ks : List K) (a : K) (listed : a ∈ ks) (two : 2 ≤ ks.length) :
    (∀ bs : List Bool, bs.length < ks.length →
        (fun _ : List (K × Bool) => a) (history (fun _ => a) bs) ∈ ks) ∧
      ¬ FreshOnRuns ks (fun _ => a) ∧
      total (labelTables ks)
          (fun h => if (run (fun _ => a) h 2).map Prod.snd = [true, false] then 1 else 0) = 0 ∧
      0 < 2 ^ (ks.length - 2) :=
  ⟨fun _ _ => listed,
   fun fresh => (fresh [false] two).2 (.head _),
   asked_zero ks (fun _ => a) [false] (e := (a, false)) (.head _) rfl,
   Naturals.two_pow_pos _⟩

/-- Ask the unlisted key `j` first; afterwards ask the first key of `ks` not yet asked. -/
def unlistedFirst (ks : List K) (j : K) : List (K × Bool) → K
  | [] => j
  | e :: rest => ordered (fun _ => ks) j (e :: rest)

/-- **Asking an unlisted key breaks the count, with no key asked twice.** Let `ks` have no
repetition, `j` be unlisted and `|ks| ≥ 1`. The policy `unlistedFirst ks j` asks no key twice
at the history of any value sequence shorter than `ks`, and asks a listed key at every such
history but the empty one. It is not `FreshOnRuns`: only the listed half fails, at the first
query. It shows `true` in its first query on no table (`unlisted_unseen`), while a uniform
count would be `2 ^ (|ks| - 1) > 0`. -/
theorem unlisted_wall (ks : List K) (distinct : Distinct ks) (j : K) (unlisted : ¬ j ∈ ks)
    (one : 1 ≤ ks.length) :
    (∀ bs : List Bool, bs.length < ks.length →
        ¬ unlistedFirst ks j (history (unlistedFirst ks j) bs) ∈
          (history (unlistedFirst ks j) bs).map Prod.fst) ∧
      (∀ bs : List Bool, 1 ≤ bs.length → bs.length < ks.length →
        unlistedFirst ks j (history (unlistedFirst ks j) bs) ∈ ks) ∧
      ¬ FreshOnRuns ks (unlistedFirst ks j) ∧
      total (labelTables ks)
          (fun h => if (run (unlistedFirst ks j) h 1).map Prod.snd = [true] then 1 else 0) = 0 ∧
      0 < 2 ^ (ks.length - 1) :=
  have later (b : Bool) (bs : List Bool) (short : (b :: bs).length < ks.length) :=
    ordered_fresh_at ks distinct j (fun _ => ks) (fun _ _ mem => mem) (fun _ _ mem => mem)
      (history (unlistedFirst ks j) (b :: bs))
      (Eq.subst (motive := fun n => n < ks.length)
        (history_length (unlistedFirst ks j) (b :: bs)).symm short)
  ⟨fun bs short => match bs, short with
    | [], _ => fun mem => nomatch (mem : _ ∈ ([] : List K))
    | b :: bs, short => (later b bs short).2,
   fun bs long short => match bs, long, short with
    | [], long, _ => absurd long (Nat.not_succ_le_zero 0)
    | b :: bs, _, short => (later b bs short).1,
   fun fresh => unlisted (fresh [] one).1,
   unlisted_unseen ks (unlistedFirst ks j) [] unlisted,
   Naturals.two_pow_pos _⟩

end Tables

/-! ## Small cases: the frozen tests -/

section Three

theorem three_distinct : Distinct [0, 1, 2] :=
  have zero : ¬ 0 ∈ [1, 2] := fun mem => match mem_cons_cases mem with
    | .inl e => Nat.noConfusion e
    | .inr inner => match mem_cons_cases inner with
      | .inl e => Nat.noConfusion e
      | .inr empty => nomatch empty
  have one : ¬ 1 ∈ [2] := fun mem => match mem_cons_cases mem with
    | .inl e => Nat.noConfusion (Nat.succ.inj e)
    | .inr empty => nomatch empty
  have two : ¬ 2 ∈ ([] : List Nat) := fun mem => nomatch mem
  ⟨zero, ⟨one, ⟨two, trivial⟩⟩⟩

theorem swap_last {α : Type} {a b c x : α} (mem : x ∈ [a, b, c]) : x ∈ [a, c, b] :=
  match mem_cons_cases mem with
  | .inl e => Eq.subst (motive := fun y => y ∈ [a, c, b]) e.symm (.head _)
  | .inr inner => match mem_cons_cases inner with
    | .inl e => Eq.subst (motive := fun y => y ∈ [a, c, b]) e.symm (.tail _ (.tail _ (.head _)))
    | .inr inner' => match mem_cons_cases inner' with
      | .inl e => Eq.subst (motive := fun y => y ∈ [a, c, b]) e.symm (.tail _ (.head _))
      | .inr empty => nomatch empty

/-- Whether the key `0` has shown `false`. -/
def zeroShowedFalse : List (Nat × Bool) → Bool
  | [] => false
  | e :: rest => (Nat.beq e.1 0 && !e.2) || zeroShowedFalse rest

/-- The fixed order 0, 1, 2. -/
def inOrder : List (Nat × Bool) → Nat := ordered (fun _ => [0, 1, 2]) 0

/-- Ask 0 first; then 1 if 0 showed true, else 2; then the rest. -/
def adaptiveOrder (past : List (Nat × Bool)) : List Nat :=
  bif zeroShowedFalse past then [0, 2, 1] else [0, 1, 2]

/-- The adaptive policy of `adaptiveOrder`. -/
def adaptive : List (Nat × Bool) → Nat := ordered adaptiveOrder 0

theorem inOrder_fresh : Fresh [0, 1, 2] inOrder :=
  ordered_fresh [0, 1, 2] three_distinct 0 (fun _ => [0, 1, 2]) (fun _ _ mem => mem)
    (fun _ _ mem => mem)

theorem adaptive_fresh : Fresh [0, 1, 2] adaptive :=
  ordered_fresh [0, 1, 2] three_distinct 0 adaptiveOrder
    (fun past k => by
      show k ∈ (bif zeroShowedFalse past then [0, 2, 1] else [0, 1, 2]) → k ∈ [0, 1, 2]
      cases zeroShowedFalse past
      · exact id
      · exact swap_last)
    (fun past k => by
      show k ∈ [0, 1, 2] → k ∈ (bif zeroShowedFalse past then [0, 2, 1] else [0, 1, 2])
      cases zeroShowedFalse past
      · exact id
      · exact swap_last)

/-- **Test (e), computed.** On the eight tables of keys 0, 1, 2, each of the eight value
sequences of length 3 is seen on exactly one table and each of length 2 on exactly two, for the
fixed order and for the adaptive policy (listed in the order of `Typicality.courses`). The
policy that asks 0 twice sees `true` then `false` on no table. Every count is computed from the
definitions by `rfl`. `values_uniform` with `inOrder_fresh`, `adaptive_fresh` and
`fresh_on_runs` implies them, so they check the definitions (that `labelTables` lists the eight
tables and `run` reads as described), not the theorem. -/
theorem uniform_on_three :
    (Typicality.courses 3).map (fun bs => total (labelTables [0, 1, 2])
        (fun h => if (run inOrder h 3).map Prod.snd = bs then 1 else 0)) =
      [1, 1, 1, 1, 1, 1, 1, 1] ∧
    (Typicality.courses 3).map (fun bs => total (labelTables [0, 1, 2])
        (fun h => if (run adaptive h 3).map Prod.snd = bs then 1 else 0)) =
      [1, 1, 1, 1, 1, 1, 1, 1] ∧
    (Typicality.courses 2).map (fun bs => total (labelTables [0, 1, 2])
        (fun h => if (run inOrder h 2).map Prod.snd = bs then 1 else 0)) = [2, 2, 2, 2] ∧
    (Typicality.courses 2).map (fun bs => total (labelTables [0, 1, 2])
        (fun h => if (run adaptive h 2).map Prod.snd = bs then 1 else 0)) = [2, 2, 2, 2] ∧
    total (labelTables [0, 1, 2])
        (fun h => if (run (fun _ => 0) h 2).map Prod.snd = [true, false] then 1 else 0) = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **`half_given_blind` on three keys, at the critic's event and at one that reads two other
keys.** At key 1, with label `true`: the critic's event "the label at 0 is true" holds on 4 of
the 8 tables, and on 2 of them with label `true` at 1. The event "the labels at 0 and 2 differ"
is blind at 1 too; it holds on 4 tables, and on 2 of them with label `true` at 1. The event
"the label at 1 is true" reads 1: it holds on 4 tables, all of them with label `true` at 1, so
twice 4 is not 4 (`blind_needed`). In the first two pairs the first conjunct is the call of
`half_given_blind`; every count, and both conjuncts of the last pair, are computed by `rfl`. -/
theorem half_on_three :
    (2 * total (labelTables [0, 1, 2]) (fun h => ((h 0 == true) && (h 1 == true)).toNat) =
        total (labelTables [0, 1, 2]) (fun h => (h 0 == true).toNat) ∧
      total (labelTables [0, 1, 2]) (fun h => (h 0 == true).toNat) = 4 ∧
      total (labelTables [0, 1, 2]) (fun h => ((h 0 == true) && (h 1 == true)).toNat) = 2) ∧
    (2 * total (labelTables [0, 1, 2]) (fun h => ((h 0 != h 2) && (h 1 == true)).toNat) =
        total (labelTables [0, 1, 2]) (fun h => (h 0 != h 2).toNat) ∧
      total (labelTables [0, 1, 2]) (fun h => (h 0 != h 2).toNat) = 4 ∧
      total (labelTables [0, 1, 2]) (fun h => ((h 0 != h 2) && (h 1 == true)).toNat) = 2) ∧
    total (labelTables [0, 1, 2]) (fun h => (h 1 == true).toNat) = 4 ∧
    total (labelTables [0, 1, 2]) (fun h => ((h 1 == true) && (h 1 == true)).toNat) = 4 :=
  ⟨⟨half_given_blind [0, 1, 2] 1 (.tail _ (.head _)) (fun h => h 0 == true)
      (fun _ _ agree => congrArg (· == true) (agree 0 fun e => Nat.noConfusion e)) true,
    rfl, rfl⟩,
   ⟨half_given_blind [0, 1, 2] 1 (.tail _ (.head _)) (fun h => h 0 != h 2)
      (fun h h' agree => (congrArg (· != h 2) (agree 0 fun e => Nat.noConfusion e)).trans
        (congrArg (h' 0 != ·) (agree 2 fun e => Nat.noConfusion (Nat.succ.inj e)))) true,
    rfl, rfl⟩,
   rfl, rfl⟩

/-- 1 if a `true` was seen, else 0. -/
def foundTrue : List Bool → Nat
  | [] => 0
  | b :: bs => bif b then 1 else foundTrue bs

/-- The tables `(true, true, false)` and `(false, false, true)` on the keys 0, 1, 2. -/
def dependentTables : List (Nat → Bool) := [fun i => Nat.blt i 2, fun i => Nat.beq i 2]

/-- **Dependence gives an advantage that the uniform tables remove.** On the two dependent
tables, the adaptive policy asks 2 after 0 showed false and finds a `true` within two queries on
both tables; the fixed order 0, 1 finds one on one table. Over the eight tables of
`labelTables [0, 1, 2]` both policies total six, and `2 ^ (3 - 2)` times the sum of `foundTrue`
over the courses of length 2 is six, the value `performance_eq` gives. Every conjunct is
computed by `rfl`, independently of the proofs. -/
theorem dependence_wall :
    (run adaptive (fun i => Nat.beq i 2) 2).map Prod.fst = [2, 0] ∧
    (run inOrder (fun i => Nat.beq i 2) 2).map Prod.fst = [1, 0] ∧
    total dependentTables (fun h => foundTrue ((run adaptive h 2).map Prod.snd)) = 2 ∧
    total dependentTables (fun h => foundTrue ((run inOrder h 2).map Prod.snd)) = 1 ∧
    total (labelTables [0, 1, 2]) (fun h => foundTrue ((run adaptive h 2).map Prod.snd)) = 6 ∧
    total (labelTables [0, 1, 2]) (fun h => foundTrue ((run inOrder h 2).map Prod.snd)) = 6 ∧
    2 ^ (3 - 2) * total (Typicality.courses 2) foundTrue = 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Ask 0 at the empty history and 1 at every other. -/
def reachedOnly : List (Nat × Bool) → Nat
  | [] => 0
  | _ :: _ => 1

/-- **`FreshOnRuns` is strictly weaker than `Fresh`.** On the keys 0, 1, `reachedOnly` asks 0
and then 1 on every run, so it is fresh on its runs. At the history `[(1, true)]`, which is
the history of no value sequence, it asks 1 again, so it is not `Fresh`. -/
theorem reached_only : FreshOnRuns [0, 1] reachedOnly ∧ ¬ Fresh [0, 1] reachedOnly :=
  ⟨fun bs short => match bs, short with
    | [], _ => ⟨.head _, fun mem => nomatch (mem : 0 ∈ ([] : List Nat))⟩
    | [_], _ => ⟨.tail _ (.head _), fun mem => match mem_cons_cases (mem : 1 ∈ [0]) with
        | .inl e => Nat.noConfusion e
        | .inr empty => nomatch empty⟩
    | _ :: _ :: _, short =>
      absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ short)) (Nat.not_succ_le_zero _),
   fun fresh => (fresh [(1, true)] (Nat.le_refl 2) (fun _ mem => match mem_cons_cases mem with
      | .inl eq => Eq.subst (motive := fun x : Nat × Bool => x.1 ∈ [0, 1]) eq.symm
          (.tail _ (.head _))
      | .inr empty => nomatch empty)).2 (.head _)⟩

end Three

end Becoming.NoFreeSearch
