import HiddenPartner
import AnotherRoute

/-!
Every case admits a single live call removing exactly A. Distinct
cases share all the old readings. When the common stock cannot
regenerate A, even unlimited extra live calls cannot replace evidence
of which case obtained. This tests all scripts, not a supplied menu.
-/
set_option autoImplicit false
namespace JointDecision.Hidden
open Composite Finset
universe u v
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G}
  {P : Finset Nat} {i j : Nat} {O : Type v}

def clean (d : Two G) (s : State G) (L : Script G) :=
  Live s L ∧ run s L = s.erase d.a

def pair (d : Two G) (i : Nat) := (d.mark i,partner d i)
def request (d : Two G) (P : Finset Nat) (o : P → O) :=
  ∃ act : O → Script G, ∀ h : P, clean d (scene d P h) (act (o h))

theorem atHome (d : Two G) (P : Finset Nat) : d.a ∈ d.home P :=
  by simp [Two.home,Two.seed]

variable (fr : d.Free)
include fr

theorem present (mem : i ∈ P) : enabled (scene d P i) (d.mark i) (partner d i) := by
  have on := (contact fr mem).1
  exact ⟨mem_insert_of_mem on.2.1,mem_insert_self ..,(new_partners on.2.2).2.symm⟩

theorem solves (mem : i ∈ P) : clean d (scene d P i) [pair d i] := by
  have hit := present fr mem
  refine ⟨⟨hit,trivial⟩,?_⟩
  rw [pair,run,run,step,if_pos hit,undo,Composite.flip,if_pos (show d.a ∈ scene d P i from mem_insert_of_mem (atHome d P))]

theorem distinguishes (ne : i ≠ j) (L : Script G)
    (left : clean d (scene d P i) L) (right : clean d (scene d P j) L) :
    Residue.generated ((d.home P).erase d.a) d.a := by
  let w := fun b : Bool => if b then scene d P i else scene d P j
  have all : CommonAction.shared w d.a := by
    intro b
    dsimp [w]
    split <;> exact mem_insert_of_mem (atHome d P)
  have path : CommonAction.reaches w (CommonAction.drop d.a w) := by
    refine ⟨L,?_⟩
    rintro (_|_)
    · exact right
    · exact left
  have proof := (CommonAction.remove all).mp path
  intro Q seed op
  refine proof Q ?_ (fun x y a b n _ => op x y a b n)
  intro x both
  have m : x ∈ (scene d P i).erase d.a := both true
  have n : x ∈ (scene d P j).erase d.a := both false
  obtain ⟨nx,l⟩ := mem_erase.mp m
  obtain ⟨_,r⟩ := mem_erase.mp n
  apply seed
  refine mem_erase.mpr ⟨nx,?_⟩
  rcases mem_insert.mp l with a | ok
  · rcases mem_insert.mp r with b | ok
    · exact (ne (distinct fr (a.symm.trans b))).elim
    · exact ok
  · exact ok

theorem information (missing : ¬ Residue.generated ((d.home P).erase d.a) d.a) (o : P → O) :
    request d P o ↔ Function.Injective o := by
  constructor
  · rintro ⟨act,ok⟩ i j eq
    have left := ok i
    rw [eq] at left
    exact Subtype.ext (Classical.byContradiction fun n =>
      missing (distinguishes fr n _ left (ok j)))
  · intro inj
    classical
    let act := fun y => if h : ∃ i, o i = y then [pair d h.choose] else []
    refine ⟨act,fun i => ?_⟩
    have h : ∃ j, o j = o i := ⟨i,rfl⟩
    rw [show act (o i) = [pair d i] by simp only [act,dif_pos h,inj h.choose_spec]]
    exact solves fr i.property

theorem oldScan (missing : ¬ Residue.generated ((d.home P).erase d.a) d.a)
    (a : i ∈ P) (b : j ∈ P) (ne : i ≠ j) :
    ¬ request d P (fun k => d.reading (scene d P k)) := by
  intro works
  have inj := (information fr missing _).mp works
  have eq : (⟨i,a⟩ : P) = ⟨j,b⟩ := inj (funext fun k =>
    propext ((scan fr P i k).trans (scan fr P j k).symm))
  exact ne (congrArg Subtype.val eq)

/-- Restoring all other presences is significant. Dropping that demand
gives one fixed live script that leaves R behind in every case. -/
theorem leaveOne (P : Finset Nat) (i : Nat) :
    let s := scene d P i
    let L := [(d.b,d.a),(d.b,d.r)]
    Forked.achieves d s L ∧ run s L = insert d.r (s.erase d.a) ∧ d.r ∉ s := by
  intro s L
  have on : enabled s d.b d.a := by
    have h : enabled (d.home P) d.b d.a := (fr.ready P 0).1.1
    exact ⟨mem_insert_of_mem h.1,mem_insert_of_mem h.2.1,h.2.2⟩
  have off : d.r ∉ s := by
    have ne : d.r ≠ partner d i := by simpa using (notR fr i 1).symm
    simp [s,scene,fr.no_rotation P,ne]
  exact ⟨(Forked.common on off).1,(Forked.common on off).2,off⟩

end JointDecision.Hidden
