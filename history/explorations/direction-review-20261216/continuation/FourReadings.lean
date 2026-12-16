import NecessaryReadings

/-! Three real histories force a distinction for every three-state
Mealy machine. Its starting state may be chosen arbitrarily. The lower
bound is only for this incoming bit, with no address, clock or other
observation. It does not apply to arbitrary alternative channels. -/
set_option autoImplicit false
namespace ContinuationChoice.Encounter.Field.Renew
open JointDecision.Attempts.Futures.Handoff
open Four
set_option maxRecDepth 4096

private abbrev O := false
private abbrev I := true
def need (b : Bool) : List Bool :=
  if b then [O,I] else [I,O,I,I,O]
def waitAt (b : Bool) : List (List Bool) :=
  if b then [[],[O],[I,O],[I,O,I]]
  else [[],[I],[I,O,I,I],[I,O,I,O,I,O]]

set_option maxHeartbeats 4000000 in
theorem threeRuns :
    listen [([],0)] = [(O,O),(I,O),(I,I),(O,O)] ∧
    listen [([.second],0),([],0)] =
      [(I,O),(O,O),(I,O),(I,O),(O,O),(O,I),(I,O)] ∧
    listen [([.second],0),([.second],0),([],0)] =
      [(I,O),(O,O),(I,O),(O,O),(I,O),(O,O),(O,O),(I,O),(I,I),(O,O)] := by
  decide

variable {Q : Type} {q : Q} {move : Q → Bool → Q} {reply : Q → Bool → Bool}

theorem forced (h : enough q move reply) (b : Bool) :
    reply ((need b).foldl move q) b = true ∧
    ∀ w ∈ waitAt b, reply (w.foldl move q) b = false := by
  have one := h [([],0)]
  have two := h [([.second],0),([],0)]
  have three := h [([.second],0),([.second],0),([],0)]
  rw [threeRuns.1] at one
  rw [threeRuns.2.1] at two
  rw [threeRuns.2.2] at three
  simp only [follows] at one two three
  cases b <;> constructor
  · exact two.2.2.2.2.2.1
  · intro w hw
    simp only [waitAt,Bool.false_eq_true,if_false,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl
    · exact one.1
    · exact two.2.1
    · exact two.2.2.2.2.1
    exact three.2.2.2.2.2.2.1
  · exact one.2.2.1
  intro w hw
  simp only [waitAt,if_true,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact two.1
  · exact one.2.1
  · exact two.2.2.1
  exact two.2.2.2.1

set_option maxHeartbeats 4000000 in
theorem collision (v : Fin 3) (step : Fin 3 → Bool → Fin 3) :
    ∃ b, ∃ w ∈ waitAt b, w.foldl step v = (need b).foldl step v := by
  have enumerate : ∀ v a b c d e f : Fin 3, ∃ k, ∃ w ∈ waitAt k,
      w.foldl (Local.table a b c d e f) v = (need k).foldl (Local.table a b c d e f) v := by
    decide
  have same : Local.table (step 0 O) (step 0 I) (step 1 O) (step 1 I)
      (step 2 O) (step 2 I) = step := by
    funext x y
    fin_cases x <;> cases y <;> rfl
  simpa only [same] using enumerate v (step 0 O) (step 0 I) (step 1 O) (step 1 I)
    (step 2 O) (step 2 I)

theorem fourNecessary (small : Q ↪ Fin 3) : ¬enough q move reply := by
  intro ok
  classical
  letI : Nonempty Q := ⟨q⟩
  let step (i : Fin 3) (b : Bool) := small (move (Function.invFun small i) b)
  have embed (L : List Bool) (x : Q) :
      L.foldl step (small x) = small (L.foldl move x) := by
    induction L generalizing x with
    | nil => rfl
    | cons b L ih =>
      have eq : step (small x) b = small (move x b) := by
        unfold step
        rw [Function.leftInverse_invFun small.injective x]
      rw [List.foldl_cons,List.foldl_cons,eq,ih]
  obtain ⟨b,w,m,e⟩ := collision (small q) step
  rw [embed,embed] at e
  have yes := (forced ok b).1
  rw [← small.injective e,(forced ok b).2 _ m] at yes
  exact Bool.false_ne_true yes

end ContinuationChoice.Encounter.Field.Renew
