import TheTwoMeet

/-! A fresh participant can be unsure both about the origin and
about whether anyone has already acted. Reuse the very same probe
for both questions. -/
set_option autoImplicit false
namespace JointDecision.Attempts
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s z : State G}
    {c : Call G} {a : G} {tree : Plan G} {n : ℕ}

def once (c : Call G) : Plan G := .ask c.1 c.2 .stop .stop

def checkFirst (c : Call G) (onMiss : Plan G) : Plan G :=
  .ask c.1 c.2 (once c) onMiss

theorem checked (on : enabled z c.1 c.2) (new : c.1*c.2 ∉ z)
    (different : c.1*c.2 ≠ a) (abs : a ∉ z) (n : ℕ) (p : Plan G) :
    takesCare z z a (n+2) (checkFirst c p) := by
  have keep : z ⊆ step z c.1 c.2 ∧ a ∉ step z c.1 c.2 := by
    rw [step,if_pos on,Composite.flip,if_neg new]
    exact ⟨subset_insert ..,fun h => abs ((mem_insert.mp h).resolve_left different.symm)⟩
  have stop : path (step (step z c.1 c.2) c.1 c.2) n .stop = [] := by cases n <;> rfl
  have eq : path z (n+2) (checkFirst c p) = [c,c] := by
    rw [checkFirst,path,if_pos on,once,path,ite_self,stop]
  unfold takesCare finish
  rw [eq]
  exact ⟨by rw [run,run,run,undo],⟨⟨Subset.refl _,abs⟩,keep,by
    rw [retains,undo];exact ⟨Subset.refl _,abs⟩⟩⟩

theorem missing {x y : G} (off : ¬enabled s x y) (abs : a ∉ s)
    (next : takesCare s z a n tree) (p : Plan G) :
    takesCare s z a (n+1) (.ask x y p tree) := by
  unfold takesCare finish at *
  rw [path,if_neg off,run,retains,show step s x y = s from if_neg off]
  exact ⟨next.1,⟨Subset.refl _,abs⟩,next.2⟩

theorem added (start : a ∉ s) (last : a ∉ z) (more : s ⊆ z) (toZ : step s c.1 c.2 = z)
    (n : ℕ) : takesCare s z a (n+1) (once c) := by
  have eq : path s (n+1) (once c) = [c] := by cases n <;> simp [once,path]
  unfold takesCare finish
  rw [eq,run,run,retains,retains,toZ]
  exact ⟨rfl,⟨Subset.refl _,start⟩,more,last⟩

end JointDecision.Attempts

namespace JointDecision.Hidden
open Composite Finset Attempts
universe u
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G}
    {P : Finset ℕ} {i j : ℕ}

/-- The past identified the initially present partner, but says
nothing about arrival order or who came in the meantime. -/
def knowing (d : Two G) (i j : ℕ) :=
  checkFirst (testTogether d i j) (once (across d i j))

/-- Not even the original partner is known. -/
def either (d : Two G) (i j : ℕ) :=
  let c := across d i j
  checkFirst (testTogether d i j) (.ask c.1 c.2 .stop (once (across d j i)))

variable (fr : d.Free)
include fr

theorem knowingTwo (ne : i ≠ j) (g : gap P i j) (n : ℕ) :
    let z := both d P i j
    let p := knowing d i j
    takesCare (leftWith d P i) z d.a (n+2) p ∧ takesCare z z d.a (n+2) p := by
  obtain ⟨⟨on,new,diff⟩,off,_⟩ := whenTogether fr ne g
  exact ⟨missing off (absent fr _ _) (added (absent fr _ _) (stillAbsent fr _ _ _)
    (subset_insert ..) (makeOther fr ne g).2.2 n) _,
    checked on new diff (stillAbsent fr _ _ _) n _⟩

theorem eitherThree (ne : i ≠ j) (g : gap P i j) (n : ℕ) :
    let z := both d P i j
    let p := either d i j
    takesCare (leftWith d P i) z d.a (n+3) p ∧
    takesCare (leftWith d P j) z d.a (n+3) p ∧ takesCare z z d.a (n+3) p := by
  obtain ⟨⟨on,new,diff⟩,off,off'⟩ := whenTogether fr ne g
  obtain ⟨yes,no,done⟩ := makeOther fr ne g
  refine ⟨missing off (absent fr _ _) ?_ _,missing off' (absent fr _ _) ?_ _,
    checked on new diff (stillAbsent fr _ _ _) (n+1) _⟩
  · have eq : path (leftWith d P i) (n+2)
        (.ask (across d i j).1 (across d i j).2 .stop (once (across d j i))) =
        [across d i j] := by rw [path,if_pos yes,path]
    unfold takesCare finish
    rw [eq,run,run,retains,retains,done]
    exact ⟨rfl,⟨Subset.refl _,absent fr _ _⟩,subset_insert ..,stillAbsent fr _ _ _⟩
  rw [eitherOrder]
  exact missing no (absent fr _ _) (added (absent fr _ _) (stillAbsent fr _ _ _)
    (subset_insert ..) (makeOther fr (Ne.symm ne) g.symm).2.2 n) _

theorem moreThanOne (P : Finset ℕ) (ne : i ≠ j) :
    leftWith d P i ⊂ both d P i j := by
  exact ⟨subset_insert ..,fun h => missingPartner fr P ne (h (mem_insert_self ..))⟩

/-- The lower bound even permits the loss of original items
and the temporary return of A. -/
theorem repeatCost (ne : i ≠ j) {n : ℕ} {a : Plan G}
    (first : finish (leftWith d P i) n a = both d P i j)
    (again : finish (both d P i j) n a = both d P i j) :
    2 ≤ n ∧ ¬idle (both d P i j) (path (both d P i j) n a) ∧
      (finish (leftWith d P j) n a = both d P i j → 3 ≤ n) := by
  have sub := moreThanOne fr P ne
  have other := moreThanOne fr P (Ne.symm ne)
  rw [eitherOrder] at other
  exact ⟨notOne (ne_of_ssubset sub) (show sameEnd _ _ _ _ _ from ⟨first,again⟩),
    mustMove sub.1 (ne_of_ssubset sub) first,
    fun second => thirdStart (ne_of_ssubset sub) (ne_of_ssubset other)
      (twoOrigins fr P ne) first second again⟩

end JointDecision.Hidden
