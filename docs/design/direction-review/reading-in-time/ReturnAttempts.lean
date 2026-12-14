import ReportClock

/-!
A new controller starts from a successful terminal state, not from the
old state with an extra sensor. Even arbitrary adaptive attempts to put
A back are limited by the number of remaining slots.
-/
set_option autoImplicit false
namespace JointDecision.Attempts
open Composite Hidden Finset
universe u v
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G}
  {P : Finset Nat} {O : Type v}

def departed (d : Two G) (P : Finset Nat) (h : P) :=
  (scene d P h).erase d.a

def returns (d : Two G) (P : Finset Nat) (m : Nat) (h : P) (plan : Plan G) :=
  let s := departed d P h
  run s (path s m plan) = scene d P h

/-- Reports are relational, and may have different remaining budgets.
The continuation gets no further information except its own feedback. -/
def canReturn (d : Two G) (P : Finset Nat) (tell : P → O → Prop) (slots : O → Nat) :=
  ∃ choose : O → Plan G, ∀ h o, tell h o → returns d P (slots o) h (choose o)

variable (fr : d.Free) (missing : ¬Residue.generated ((d.home P).erase d.a) d.a)
include fr missing

/-- The reference trajectory now starts without A. If a partner is not
touched, success would generate A from this reference stock alone. -/
theorem returnBound (m : Nat) (plan : Plan G) :
    width (fun h => returns d P m h plan) ≤ m := by
  classical
  let s := (d.home P).erase d.a
  let L := path s m plan
  let S := (univ : Finset P).filter (fun h => returns d P m h plan)
  let mark : P → G := fun h => partner d h
  have inj : Function.Injective mark := fun _ _ eq => Subtype.ext (distinct fr eq)
  have sub : S.image mark ⊆ (track s L).toFinset := by
    intro z mem
    obtain ⟨h, mh, rfl⟩ := mem_image.mp mem
    apply List.mem_toFinset.mpr
    by_contra miss
    have off : partner d h ∉ s := fun a => outside fr _ _ (mem_erase.mp a).2
    have ne : partner d h ≠ d.a := by simpa using notF fr h 0
    have start : Composite.flip (partner d h) s = departed d P h := by
      rw [Composite.flip, if_neg off, departed, scene, erase_insert_of_ne ne]
    have same := samePath plan m off miss
    have eq := untouched L off miss
    rw [start] at same eq
    have win := (mem_filter.mp mh).2
    change run (departed d P h) (path (departed d P h) m plan) = scene d P h at win
    rw [same] at win
    have a : d.a ∈ run s L := by
      apply (other _ ne.symm).mp
      rw [← eq, show run (departed d P h) L = scene d P h from win]
      exact mem_insert_of_mem (atHome d P)
    exact missing ((trim s L).keep (Residue.seed a))
  have b := card_le_card sub
  rw [card_image_of_injective _ inj] at b
  exact b.trans ((List.toFinset_card_le _).trans ((length s L).le.trans (size ..)))

/-- Reversing a *fixed* successful list suffices for the construction.
The converse above also covers new trees that branch on hits and misses. -/
theorem returnExactly (U : P → Prop) (m : Nat) :
    (∃ plan, ∀ h, returns d P m h plan ↔ U h) ↔ width U ≤ m := by
  constructor
  · rintro ⟨plan, ok⟩
    rw [← show (fun h => returns d P m h plan) = U from funext (fun h => propext (ok h))]
    exact returnBound fr missing m plan
  · intro bound
    obtain ⟨L, fits, ok⟩ := (exactly fr missing U m).mpr ((smallWidth _ _).mpr bound)
    refine ⟨fixed L.reverse, fun h => ?_⟩
    simp only [returns, fixedPath _ _ _ (show L.reverse.length ≤ m by simpa using fits)]
    rw [← ok, solvesAt, departed]
    constructor
    · intro eq
      have back := rewind ((scene d P h).erase d.a) L.reverse
      rw [List.reverse_reverse, eq] at back
      exact back
    · intro eq
      rw [← eq, rewind]

theorem returnIff (tell : P → O → Prop) (slots : O → Nat) :
    canReturn d P tell slots ↔ ∀ o, width (fun h => tell h o) ≤ slots o := by
  classical
  constructor
  · rintro ⟨act, ok⟩ o
    refine le_trans ?_ (returnBound fr missing (slots o) (act o))
    unfold width
    apply card_le_card
    intro h mem
    exact mem_filter.mpr ⟨mem_univ _, ok h o (mem_filter.mp mem).2⟩
  · intro b
    choose act ok using fun o => (returnExactly fr missing _ _).mpr (b o)
    exact ⟨act, fun h o t => (ok o h).mpr t⟩

end JointDecision.Attempts
