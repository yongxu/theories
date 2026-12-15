import ProgramService

/-!
# CountToMark: Explicit Counter-to-Mark Settlement Program

Explicit controller on `SettlementTree` that counts incoming `Msg.load` arrivals while no
non-load message has been seen, and on the first non-load message locks onto a covering mark
index `cap N` and waits until the unique new receipt at `cap N` arrives:
- `Meter`, `receipt`, `update`, `ready`: explicit state machine and binary settlement decision.
- `reading`, `fuel`: invariant and lexicographic termination rank for `Program`.
- `Covers`: covering mark bound `cap : Nat → Nat` providing a fresh message at `cap N` and
  acceptance `P n (cap N + 1)` for all `n ≤ N`.
- `run_counter`: soundness and liveness (`Works`) via `Program.works`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Settlement

variable {c : Wire} {P : Nat → Nat → Prop}

/-- Controller memory: count `load` messages in `collect N`, wait for mark `j` in `seek j`,
or settle in `done`. -/
inductive Meter where
  | collect (N : Nat)
  | seek (j : Nat)
  | done

/-- Advance to `done` iff `m` matches the wire output at step `j`; otherwise remain at `seek j`. -/
def receipt (c : Wire) (j : Nat) (m : Msg) : Meter :=
  if c j = some m then .done else .seek j

/-- State transition on receiving message `m` under wire `c` and covering bound `cap`. -/
def update (c : Wire) (cap : Nat → Nat) (m : Msg) : Meter → Meter
  | .collect N => if m = Msg.load then .collect (N + 1) else receipt c (cap N) m
  | .seek j => receipt c j m
  | .done => .done

/-- Settle iff the controller has reached `done`. -/
def ready : Meter → Bool
  | .done => true
  | _ => false

/-- Active invariant relating `(n, k)` to the controller's `Meter` state. -/
def reading (c : Wire) (P : Nat → Nat → Prop) (n k : Nat) : Meter → Prop
  | .collect N => n ≤ N ∧ ∀ m, Heard c k m → m = .load
  | .seek j => k ≤ j ∧ P n (j + 1) ∧ ∃ m, NewAt c j m
  | .done => P n k

/-- Lexicographic termination rank for `Program`: phase `1` while collecting (bounded by `cap 0`),
phase `0` while seeking `j`, and `(0, 0)` once done. -/
def fuel (cap : Nat → Nat) (k : Nat) : Meter → Nat × Nat
  | .collect _ => (1, cap 0 + 1 - k)
  | .seek j => (0, j + 1 - k)
  | .done => (0, 0)

/-- Covering bound: for each `N`, step `cap N` emits a genuinely new message and `cap N + 1`
satisfies `P n` for every `n ≤ N`. -/
def Covers (c : Wire) (P : Nat → Nat → Prop) (cap : Nat → Nat) : Prop :=
  ∀ N, (∃ m, NewAt c (cap N) m) ∧ ∀ n, n ≤ N → P n (cap N + 1)

private theorem less_left {b₁ b₂ : Nat} : Less (0, b₁) (1, b₂) :=
  Prod.Lex.left _ _ (Nat.zero_lt_succ 0)

private theorem less_right {a b₁ b₂ : Nat} (h : b₁ < b₂) : Less (a, b₁) (a, b₂) :=
  Prod.Lex.right a h

private theorem receipt_eq {j : Nat} {m : Msg} (heq : c j = some m) :
    receipt c j m = .done := by
  rw [receipt, if_pos heq]

private theorem receipt_ne {j : Nat} {m : Msg} (hne : c j ≠ some m) :
    receipt c j m = .seek j := by
  rw [receipt, if_neg hne]

private theorem update_load_collect {cap : Nat → Nat} (N : Nat) :
    update c cap .load (.collect N) = .collect (N + 1) := by
  dsimp only [update]
  exact if_pos rfl

private theorem update_ne_load_collect {cap : Nat → Nat} {N : Nat} {m : Msg}
    (hne : m ≠ .load) :
    update c cap m (.collect N) = receipt c (cap N) m := by
  dsimp only [update]
  exact if_neg hne

private theorem heard_zero_eq_load {m : Msg} (hm : Heard c 0 m) : m = .load := by
  rcases hm with rfl | ⟨_, hi, _⟩
  · rfl
  · omega

private theorem heard_ne_new {j k : Nat} {m' : Msg}
    (hle : k ≤ j) (hnew : ∃ m, NewAt c j m) (hheard : Heard c k m') :
    c j ≠ some m' := by
  rcases hnew with ⟨m, hcj, hnot⟩
  intro heq
  have hm : m = m' := Option.some.inj (hcj.symm.trans heq)
  subst hm
  exact hnot (Heard.mono hheard hle)

private theorem le_of_all_load_new {j k : Nat}
    (hall : ∀ m, Heard c k m → m = .load) (hnew : ∃ m, NewAt c j m) :
    k ≤ j := by
  rcases hnew with ⟨m, hcj, hnot⟩
  if hle : k ≤ j then
    exact hle
  else
    have hgt : j < k := by omega
    exact False.elim (hnot (Or.inl (hall m (Or.inr ⟨j, hgt, hcj⟩))))

private theorem all_load_succ {k : Nat}
    (hall : ∀ m, Heard c k m → m = .load)
    (hstep : ∀ m, c k = some m → m = .load) :
    ∀ m, Heard c (k + 1) m → m = .load := by
  intro m hm
  rcases hm with rfl | ⟨i, hi, hci⟩
  · rfl
  · if hlt : i < k then
      exact hall m (Or.inr ⟨i, hlt, hci⟩)
    else
      have heq : i = k := by omega
      rw [heq] at hci
      exact hstep m hci

private theorem fuel_receipt_lt_collect {cap : Nat → Nat} {k j N : Nat} {m : Msg} :
    Less (fuel cap (k + 1) (receipt c j m)) (fuel cap k (.collect N)) := by
  if h : c j = some m then
    rw [receipt_eq h]
    dsimp only [fuel]
    exact less_left
  else
    rw [receipt_ne h]
    dsimp only [fuel]
    exact less_left

private theorem seek_step {cap : Nat → Nat} {n k j : Nat}
    (hle : k ≤ j) (hp : P n (j + 1)) (hnew : ∃ m, NewAt c j m) :
    reading c P n (k + 1) (nextMemory (update c cap) (c k) (.seek j)) ∧
      Less (fuel cap (k + 1) (nextMemory (update c cap) (c k) (.seek j)))
        (fuel cap k (.seek j)) := by
  if heq : k = j then
    cases heq
    rcases hnew with ⟨m, hck, _⟩
    rw [hck]
    have hupd : nextMemory (update c cap) (some m) (.seek k) = .done := receipt_eq hck
    rw [hupd]
    dsimp only [fuel]
    exact ⟨hp, less_right (by omega)⟩
  else
    have hlt : k < j := by omega
    cases hck : c k with
    | none =>
      dsimp only [nextMemory, fuel]
      exact ⟨⟨hlt, hp, hnew⟩, less_right (by omega)⟩
    | some m =>
      have hheard : Heard c j m := Or.inr ⟨k, hlt, hck⟩
      have hne : c j ≠ some m := heard_ne_new Nat.le.refl hnew hheard
      have hnext : nextMemory (update c cap) (some m) (.seek j) = .seek j := receipt_ne hne
      rw [hnext]
      dsimp only [fuel]
      exact ⟨⟨hlt, hp, hnew⟩, less_right (by omega)⟩

private def counterProgram {cap : Nat → Nat} (h : Covers c P cap) :
    Program c P (update c cap) (.collect 0) ready where
  loading := fun n v => ∃ N, v = .collect N ∧ n ≤ N
  live := reading c P
  rank := fuel cap
  startOK := ⟨1, update_load_collect 0, Nat.zero_le 1⟩
  growOK := by
    rintro _ _ ⟨N, rfl, hle⟩
    exact ⟨N + 1, update_load_collect N, Nat.succ_le_succ hle⟩
  again := by
    rintro _ _ ⟨N, rfl, hle⟩
    exact ⟨N + 1, update_load_collect N, Nat.le.step hle⟩
  engage := by
    rintro _ _ ⟨N, rfl, hle⟩
    exact ⟨hle, fun _ hm => heard_zero_eq_load hm⟩
  echo := by
    intro _ _ v m hlive hheard
    cases v with
    | collect N =>
      rcases hlive with ⟨hle, hall⟩
      have hm : m = .load := hall m hheard
      subst hm
      rw [update_load_collect N]
      exact ⟨⟨Nat.le.step hle, hall⟩, rfl⟩
    | seek j =>
      rcases hlive with ⟨hle, hp, hnew⟩
      have hne : c j ≠ some m := heard_ne_new hle hnew hheard
      have hupd : update c cap m (.seek j) = .seek j := receipt_ne hne
      rw [hupd]
      exact ⟨⟨hle, hp, hnew⟩, rfl⟩
    | done =>
      exact ⟨hlive, rfl⟩
  stop := by
    intro _ _ v hlive hsel
    cases v with
    | collect _ => cases hsel
    | seek _ => cases hsel
    | done => exact hlive
  work := by
    intro n k v hlive hsel
    cases v with
    | collect N =>
      rcases hlive with ⟨hn, hall⟩
      have hcap0 : k ≤ cap 0 := le_of_all_load_new hall (h 0).1
      cases hck : c k with
      | none =>
        have hall' : ∀ m, Heard c (k + 1) m → m = .load :=
          all_load_succ hall (fun _ hm => by rw [hck] at hm; cases hm)
        dsimp only [nextMemory, fuel]
        exact ⟨⟨hn, hall'⟩, less_right (by omega)⟩
      | some m =>
        if hm : m = .load then
          subst hm
          have hall' : ∀ m', Heard c (k + 1) m' → m' = .load :=
            all_load_succ hall (fun _ hsome => Option.some.inj (hsome.symm.trans hck))
          have hnext : nextMemory (update c cap) (some .load) (.collect N) = .collect (N + 1) :=
            update_load_collect (c := c) (cap := cap) N
          rw [hnext]
          dsimp only [fuel]
          exact ⟨⟨Nat.le.step hn, hall'⟩, less_right (by omega)⟩
        else
          have hnew : ∃ m', NewAt c (cap N) m' := (h N).1
          have hle : k ≤ cap N := le_of_all_load_new hall hnew
          have hp : P n (cap N + 1) := (h N).2 n hn
          have hstep := seek_step (cap := cap) hle hp hnew
          rw [hck] at hstep
          have hrec : nextMemory (update c cap) (some m) (.collect N) = receipt c (cap N) m :=
            update_ne_load_collect (c := c) (cap := cap) (N := N) hm
          rw [hrec]
          exact ⟨hstep.1, fuel_receipt_lt_collect⟩
    | seek j =>
      rcases hlive with ⟨hle, hp, hnew⟩
      exact seek_step hle hp hnew
    | done =>
      cases hsel

/-- Under a covering mark bound `cap`, the explicit counter-to-mark controller serves `task P`. -/
theorem run_counter {cap : Nat → Nat} (h : Covers c P cap) :
    Works c P (update c cap) (.collect 0) ready :=
  (counterProgram h).works

end Intrinsic.Repair.Receipt.Settlement
