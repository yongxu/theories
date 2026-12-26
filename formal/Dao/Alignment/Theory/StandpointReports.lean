import Dao.Alignment.Theory.UnaskedResponse

set_option genInjectivity false
set_option autoImplicit false

/-!
# Can the missing participant be included again?

**Main theorem.** `regroupIff`: Exact condition for regrouping participants into two reports so that every existing answer is preserved and a new participant can be included.

Each participant's answers must travel together. A blank imposes no
constraint. Reports fill blanks arbitrarily, without attributing the filler
to the person. The first result is a colouring
criterion with arbitrary report labels. Then we distinguish
keeping today's grouping from changing it while preserving every answer.

In the two-report case, the input for UnaskedResponse is a complete list
of conflicts among those still present. Its bits describe report membership,
not anyone's belief. Neither the reason for an absence nor the accuracy of
an answer follows from representability.
-/

namespace Dao.Alignment.Theory.StandpointReports

open Dao.Core.Kernel.Unfolding Dao.Alignment.Theory.UnaskedResponse

variable {Q C : Type} {n : Nat}

abbrev Answers (Q : Type) := Q → Option Bool

def Clash (a b : Answers Q) : Prop :=
  ∃ q x y, a q = some x ∧ b q = some y ∧ x ≠ y

def Keeps (a : Answers Q) (r : Q → Bool) : Prop :=
  ∀ q x, a q = some x → r q = x

variable {a : Fin n → Answers Q} {b : Answers Q} {group : Fin n → C}

private theorem noClash {u v : Answers Q} {r : Q → Bool}
    (hu : Keeps u r) (hv : Keeps v r) : ¬ Clash u v := by
  rintro ⟨q, x, y, hx, hy, ne⟩
  exact ne ((hu q x hx).symm.trans (hv q y hy))

def Preserved (a : Fin n → Answers Q) (group : Fin n → C) : Prop :=
  ∃ report : C → Q → Bool, ∀ i, Keeps (a i) (report (group i))

def Proper (a : Fin n → Answers Q) (group : Fin n → C) : Prop :=
  ∀ i j, Clash (a i) (a j) → group i ≠ group j

/-- Each report answers yes precisely where a member recorded yes. No
enumeration of the question space or decidable test for a clash is needed. -/
theorem preservedIffProper [DecidableEq C] :
    Preserved a group ↔ Proper a group := by
  constructor
  · rintro ⟨r, keep⟩ i j clash eq
    have h := keep i
    rw [eq] at h
    exact noClash h (keep j) clash
  · intro proper
    refine ⟨fun c q => if ∀ j, group j = c → a j q ≠ some true then false else true, ?_⟩
    intro i q x hx
    cases x with
    | false =>
      apply if_pos
      intro j eq yes
      exact proper i j ⟨q, false, true, hx, yes, Bool.false_ne_true⟩ eq.symm
    | true => exact if_neg (fun no => no i rfl hx)

/-- Taking C = Fin k recovers the finite k-report criterion. -/
theorem reportingIffColourable (a : Fin n → Answers Q) (C : Type) [DecidableEq C] :
    (∃ group : Fin n → C, Preserved a group) ↔ ∃ group : Fin n → C, Proper a group :=
  ⟨fun ⟨g, h⟩ => ⟨g, preservedIffProper.mp h⟩, fun ⟨g, h⟩ => ⟨g, preservedIffProper.mpr h⟩⟩

/-- Keep all the assignments. Report entries unconstrained by them may
change. Even a silent returnee still needs a report label. -/
def Includes (a : Fin n → Answers Q) (group : Fin n → C) (b : Answers Q) : Prop :=
  ∃ (report : C → Q → Bool) (c : C),
    (∀ i, Keeps (a i) (report (group i))) ∧ Keeps b (report c)

theorem includesIff [DecidableEq C] (old : Preserved a group) :
    Includes a group b ↔ ∃ c, ∀ i, Clash (a i) b → group i ≠ c := by
  constructor
  · rintro ⟨r, c, keep, extra⟩
    refine ⟨c, fun i clash eq => ?_⟩
    have h := keep i
    rw [eq] at h
    exact noClash h extra clash
  · rintro ⟨c, free⟩
    obtain ⟨r, keep⟩ := old
    refine ⟨fun d q => if d = c then (b q).getD (r d q) else r d q, c, ?_, ?_⟩
    · intro i q x hx
      dsimp only
      split
      · rename_i eq
        cases hy : b q with
        | none => exact keep i q x hx
        | some y =>
          exact (show x = y from Decidable.byContradiction fun ne =>
            free i ⟨q, x, y, hx, hy, ne⟩ eq).symm
      · exact keep i q x hx
    · intro q x hx
      dsimp only
      rw [if_pos rfl, hx]
      rfl

/-- Every listed edge is a real disagreement. One orientation of each
disagreement suffices. Unobserved questions need not be enumerable. -/
structure Complete (a : Fin n → Answers Q) (log : List (Reply (Fin n))) : Prop where
  sound : ∀ e ∈ log, e.changed = true ∧ Clash (a e.left) (a e.right)
  cover : ∀ i j, Clash (a i) (a j) → ⟨i, j, true⟩ ∈ log ∨ ⟨j, i, true⟩ ∈ log

variable {log : List (Reply (Fin n))}

theorem twoIffFits (edges : Complete a log) (g : Fin n → Bool) :
    Preserved a g ↔ Fits log g := by
  refine preservedIffProper.trans ⟨?_, ?_⟩
  · intro proper e mem
    obtain ⟨bit, clash⟩ := edges.sound e mem
    rw [bit]
    exact (show ∀ x y : Bool, x ≠ y → (x ^^ y) = true by decide) _ _ (proper _ _ clash)
  · intro fit i j clash eq
    have impossible : ∀ x : Bool, (x ^^ x) ≠ true := by decide
    rcases edges.cover i j clash with h | h
    · have bad : (g i ^^ g j) = true := fit ⟨i, j, true⟩ h
      rw [eq] at bad
      exact impossible _ bad
    · have bad : (g j ^^ g i) = true := fit ⟨j, i, true⟩ h
      rw [eq] at bad
      exact impossible _ bad

/-- With two reports and freedom to regroup, the only obstruction is
a pair of opponents of the returnee forced apart by the old conflicts.
All opponents must fit *simultaneously* on the other report. -/
theorem regroupIff (edges : Complete a log) (old : ∃ g : Fin n → Bool, Preserved a g)
    [DecidablePred (fun i => Clash (a i) b)] :
    (∃ g : Fin n → Bool, Includes a g b) ↔
      ∀ i j, Clash (a i) b → Clash (a j) b → answer log i j ≠ some true := by
  constructor
  · rintro ⟨g, inc⟩ i j ci cj opposite
    have keep : Preserved a g := by
      obtain ⟨r, _, ok, _⟩ := inc
      exact ⟨r, ok⟩
    obtain ⟨c, avoids⟩ := (includesIff keep).mp inc
    have fit := (twoIffFits edges g).mp keep
    have diff := (answerIffAgreement ⟨g, fit⟩ i j true).mp opposite g fit
    exact (show ∀ x y z : Bool, x ≠ z → y ≠ z → (x ^^ y) ≠ true by decide)
      _ _ c (avoids i ci) (avoids j cj) diff
  · intro compatible
    obtain ⟨g, keep⟩ := old
    have fit := (twoIffFits edges g).mp keep
    -- Flip a component if some opponent there currently has the true label.
    let flip (r : Fin n) :=
      if ∀ j, Clash (a j) b → root log j = r → g j ≠ true then false else true
    let h (i : Fin n) := g i ^^ flip (root log i)
    have ok : Preserved a h := by
      apply (twoIffFits edges h).mpr
      intro e mem
      have eq := (rootIffPath log e.left e.right).mpr
        (Reach.ofStep (a := e.changed) (.inl mem))
      dsimp only [h]
      rw [eq, ← fit e mem]
      exact (show ∀ x y z : Bool, ((x ^^ z) ^^ (y ^^ z)) = (x ^^ y) by decide) _ _ _
    refine ⟨h, (includesIff ok).mpr ⟨true, ?_⟩⟩
    intro i ci
    have orient : flip (root log i) = g i := by
      unfold flip
      cases hi : g i with
      | true => exact if_neg (fun no => no i ci rfl hi)
      | false =>
        apply if_pos
        intro j cj same yes
        have diff := answerOfPath fit ((rootIffPath _ _ _).mp same)
        rw [hi, yes] at diff
        exact compatible j i cj ci diff
    dsimp only [h]
    rw [orient]
    cases g i <;> exact Bool.false_ne_true

/-! ## A strict loss of voices on a five-cycle -/

/-- Question q is answered yes at q and no at the next vertex of a ring.
Deleting a participant restricts this same table, preserving all other entries. -/
def ring (i q : Fin 5) : Option Bool :=
  if i = q then some true else if (q.val + 1) % 5 = i.val then some false else none

private def Adj (i j : Fin 5) : Prop :=
  (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val

private theorem ringClash : ∀ i j, Clash (ring i) (ring j) ↔ Adj i j := by
  have only : ∀ i j q x y, ring i q = some x → ring j q = some y → x ≠ y → Adj i j := by
    unfold Adj
    decide
  have next : ∀ i j : Fin 5, (i.val + 1) % 5 = j.val → ring j i = some false := by decide
  intro i j
  constructor
  · rintro ⟨q, x, y, hx, hy, ne⟩
    exact only i j q x y hx hy ne
  · rintro (h | h)
    · exact ⟨i, true, false, if_pos rfl, next i j h, Ne.symm Bool.false_ne_true⟩
    · exact ⟨j, false, true, next j i h, if_pos rfl, Bool.false_ne_true⟩

/-- Everyone together needs three reports. Any subfamily omitting a
participant fits two, with no change in any retained answer. -/
theorem omission :
    (∃ g : Fin 5 → Fin 3, Preserved ring g) ∧
    ¬ (∃ g : Fin 5 → Bool, Preserved ring g) ∧
    ∀ {n : Nat} (family : Fin n → Fin 5) (missing : Fin 5), (∀ i, family i ≠ missing) →
      ∃ g : Fin n → Bool, Preserved (fun i => ring (family i)) g := by
  refine ⟨?_, ?_, ?_⟩
  · let group (i : Fin 5) : Fin 3 :=
      if i.val = 4 then ⟨2, by decide⟩
      else if i.val = 1 ∨ i.val = 3 then ⟨1, by decide⟩ else ⟨0, by decide⟩
    have ok : ∀ i j, Adj i j → group i ≠ group j := by
      unfold Adj
      dsimp only [group]
      decide
    exact ⟨group, preservedIffProper.mpr fun i j h => ok i j ((ringClash i j).mp h)⟩
  · rintro ⟨g, keep⟩
    have step (i j : Fin 5) (h : Adj i j) :=
      preservedIffProper.mp keep i j ((ringClash i j).mpr h)
    let v (x : Nat) : Fin 5 := ⟨x % 5, Nat.mod_lt _ (by decide)⟩
    apply step (v 4) (v 0) (.inl (by dsimp only [v]))
    exact (show ∀ a b c d e : Bool, a ≠ b → b ≠ c → c ≠ d → d ≠ e → e = a by decide)
      (g (v 0)) (g (v 1)) (g (v 2)) (g (v 3)) (g (v 4))
      (step (v 0) (v 1) (.inl rfl)) (step (v 1) (v 2) (.inl rfl))
      (step (v 2) (v 3) (.inl rfl)) (step (v 3) (v 4) (.inl rfl))
  · intro n family missing absent
    let parity (v i : Fin 5) := decide (((i.val + 5 - v.val) % 5) % 2 = 0)
    have alt : ∀ v i j, i ≠ v → j ≠ v → Adj i j → parity v i ≠ parity v j := by
      unfold Adj
      dsimp only [parity]
      decide
    exact ⟨fun i => parity missing (family i), preservedIffProper.mpr fun i j h =>
      alt _ _ _ (absent i) (absent j) ((ringClash _ _).mp h)⟩

end Dao.Alignment.Theory.StandpointReports
