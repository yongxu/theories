import TakingTurns

/- Change three conventions independently. Who goes first on a tie?
Must a zero-valued outcome be consumed? Is only one outcome taken? -/
set_option autoImplicit false
namespace OrbitAudit.Stock

variable {S X : Type}

section
variable {A B : List S} {d : List (S → X)}
variable [DecidableEq X]

theorem turnAround {xs : List X} {a b : Nat}
    (p : Allocation A B d xs a b) : Allocation B A d xs b a := by
  induction p with
  | done => exact .done
  | skip clear _ ih => exact .skip (fun y hy bad => clear y hy (Or.symm bad)) ih
  | take x here once _ ih => exact .take x (Or.symm here) once ih

/-- Compare guarantees over *every* common scoring, not the counts at
one scoring. A counterexample when A goes first can be realized even if
B goes first, potentially by changing the scoring. The converse fails. -/
theorem tiedFirst {k : Nat} (last : ∀ w : X → Nat,
    k * right (play B A w [] d) ≤ left (play B A w [] d)) :
    ∀ w : X → Nat, k * left (play A B w [] d) ≤ right (play A B w [] d) := by
  apply (dynamic_iff A B d k).mpr
  intro ys a b plan
  obtain ⟨l,r⟩ := enact (turnAround plan) [] (levels ys) (by simp) (fun _ _ => rfl)
  rw [← l,← r]
  exact last _

/-- Both sides now take a maximum on their own menu, from the same
pre-round stock. Applied below only where the sides have no item in common. -/
abbrev PairEntry (X : Type) := Option X × Option X × Bool × Bool

def takeBoth (A B : List S) (w : X → Nat) (spent : List X) :
    List (S → X) → List (PairEntry X)
  | [] => []
  | m::ms =>
    let a := openTo A m spent
    let b := openTo B m spent
    let p := collect w a
    let q := collect w b
    (p,q,strictlyPrefersB w b a,strictlyPrefersB w a b) ::
      takeBoth A B w (p.toList ++ q.toList ++ spent) ms

end

namespace Examples

/-- Removing the single-withdrawal convention defeats the original example. -/
theorem sameValues :
    takeBoth A B value [] rows =
      [(some 0,some 1,true,false),(some 4,some 2,false,true),(some 5,some 3,false,true)] ∧
    takeBoth A B value [] (shift rows) =
      [(some 1,some 0,false,true),(some 2,some 3,true,false),(none,some 4,false,true)] := by
  decide

def pairedValue (x : Nat) : Nat :=
  match x with
  | 0 => 6
  | 1 => 4
  | 2 => 2
  | 4 => 5
  | 5 => 3
  | _ => 1

/-- Keep the same design, change the valuation ONCE and hold it fixed
across both schedules. Each withdrawal pair has identical unordered content. -/
theorem otherValues :
    tally (scored rows pairedValue) A B = 1 ∧ tally (scored rows pairedValue) B A = 2 ∧
    takeBoth A B pairedValue [] rows =
      [(some 0,some 4,true,false),(some 1,some 5,true,false),(some 2,some 3,true,false)] ∧
    takeBoth A B pairedValue [] (shift rows) =
      [(some 4,some 0,false,true),(some 5,some 1,false,true),(some 3,some 2,false,true)] := by
  decide

end Examples


/-- The two executions will agree on every positive withdrawal and on both
strict-winner flags. A zero withdrawal and no withdrawal are still different. -/
def paid (w : X → Nat) (x : X) : Bool := decide (0 < w x)

def forgetZeros (w : X → Nat) (e : Entry X) : Entry X :=
  (e.1.filter (paid w), e.2)

private theorem zeroInvisible (w : X → Nat) (l : List X) :
    evalSet w (l.filter (paid w)) = evalSet w l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    split
    · change natMax (w x) (evalSet w (xs.filter (paid w))) =
        natMax (w x) (evalSet w xs)
      rw [ih]
    rename_i zero
    rw [paid,decide_eq_true_eq] at zero
    change evalSet w (xs.filter (paid w)) = natMax (w x) (evalSet w xs)
    rw [ih]
    unfold natMax
    split <;> omega

private theorem noneOfValue (w : X → Nat) (l : List X) (zero : evalSet w l = 0) :
    l.filter (paid w) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro z hz
  obtain ⟨mem,pos⟩ := List.mem_filter.mp hz
  rw [paid,decide_eq_true_eq] at pos
  exact Nat.not_le_of_gt pos ((belowAll w _ _).mp (Nat.le_of_eq zero) z mem)

private theorem keepMax (w : X → Nat) (l : List X) :
    (collect w l).filter (paid w) = collect w (l.filter (paid w)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons,collect]
    by_cases live : paid w x = true
    · rw [if_pos live,collect,zeroInvisible]
      split
      · simp [Option.filter,live]
      exact ih
    rw [if_neg live]
    split
    · rename_i small
      have zero : w x = 0 := by rw [paid,decide_eq_true_eq] at live; omega
      rw [noneOfValue w xs (by omega)]
      simp [Option.filter,live,collect]
    exact ih

private theorem sameEvent (w : X → Nat) (l r : List X) :
    forgetZeros w (event w l r) = event w (l.filter (paid w)) (r.filter (paid w)) := by
  simp only [forgetZeros,event,strictlyPrefersB,keepMax,List.filter_append,zeroInvisible]

variable [DecidableEq X]

def takePositive (A B : List S) (w : X → Nat) (spent : List X) :
    List (S → X) → List (Entry X)
  | [] => []
  | m::ms =>
    let e := event w ((openTo A m spent).filter (paid w)) ((openTo B m spent).filter (paid w))
    e :: takePositive A B w (e.1.toList ++ spent) ms

private theorem paidMenus (w : X → Nat) (l : List S) (m : S → X) {s t : List X}
    (same : ∀ x, paid w x = true → (x ∈ s ↔ x ∈ t)) :
    (openTo l m s).filter (paid w) = (openTo l m t).filter (paid w) := by
  unfold openTo
  rw [List.filter_filter,List.filter_filter]
  apply List.filter_congr
  intro x _
  by_cases keep : paid w x = true
  · simp [keep,same x keep]
  simp [Bool.eq_false_iff.mpr keep]

private theorem remember (w : X → Nat) (e : Entry X) {s t : List X}
    (same : ∀ x, paid w x = true → (x ∈ s ↔ x ∈ t)) :
    ∀ x, paid w x = true →
      (x ∈ e.1.toList ++ s ↔ x ∈ (forgetZeros w e).1.toList ++ t) := by
  intro x live
  rw [List.mem_append,List.mem_append,same x live]
  cases he : e.1 with
  | none => simp [forgetZeros,he]
  | some y =>
    by_cases eq : y = x
    · subst y; simp [forgetZeros,he,Option.filter,live]
    by_cases yes : paid w y = true
    · simp [forgetZeros,he,Option.filter,yes]
    simp [forgetZeros,he,Option.filter,yes,Ne.symm eq]

theorem noZeroNeeded (A B : List S) (d : List (S → X)) (w : X → Nat) (s t : List X)
    (same : ∀ x, paid w x = true → (x ∈ s ↔ x ∈ t)) :
    (play A B w s d).map (forgetZeros w) = takePositive A B w t d := by
  induction d generalizing s t with
  | nil => rfl
  | cons m ms ih =>
    have now : forgetZeros w (event w (openTo A m s) (openTo B m s)) =
        event w ((openTo A m t).filter (paid w)) ((openTo B m t).filter (paid w)) := by
      rw [sameEvent,paidMenus w A m same,paidMenus w B m same]
    simp only [play,takePositive,List.map_cons,← now]
    exact congrArg (_ :: ·) (ih _ _ (remember w _ same))

#print axioms turnAround
#print axioms tiedFirst
#print axioms Examples.sameValues
#print axioms Examples.otherValues
#print axioms noZeroNeeded
end OrbitAudit.Stock
