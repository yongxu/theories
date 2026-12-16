import WithoutTheFirst
import BeforeTheyMeet

/-! If the same final stock must arise from either origin,
the price of not knowing the origin depends on which contacts
can actually separate them. -/
set_option autoImplicit false
namespace JointDecision.Hidden
open Composite Finset Attempts
universe u
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G}
    {P : Finset ℕ} {i j n : ℕ}

theorem gap.symm (h : gap P i j) : gap P j i := by
  obtain ⟨k,m,eq⟩ := h
  exact ⟨k,m,eq.symm⟩

/-- Enough time for the two origins without a clue supplied
beforehand. The tree sees only the responses to its own calls. -/
def enough (P : Finset ℕ) (i j n : ℕ) :=
  4 ≤ n ∨ (3 ≤ n ∧ (i+1 ∈ P ∨ j+1 ∈ P)) ∨ (2 ≤ n ∧ gap P i j)

def meets (d : Two G) (P : Finset ℕ) (i j n : ℕ) (a : Plan G) :=
  sameEnd (leftWith d P i) (leftWith d P j) (both d P i j) n a

def withoutReturn (d : Two G) (P : Finset ℕ) (i j n : ℕ) (a : Plan G) :=
  meets d P i j n a ∧
    away d.a (leftWith d P i) (path (leftWith d P i) n a) ∧
    away d.a (leftWith d P j) (path (leftWith d P j) n a)

theorem withoutReturn.symm {a : Plan G} (ok : withoutReturn d P i j n a) :
    withoutReturn d P j i n a := by
  unfold withoutReturn meets at *
  rw [eitherOrder]
  exact ⟨⟨ok.1.2,ok.1.1⟩,ok.2.2,ok.2.1⟩

variable (fr : d.Free)
include fr

theorem twoOrigins (P : Finset ℕ) (ne : i ≠ j) : leftWith d P i ≠ leftWith d P j := by
  intro e
  exact missingPartner fr P ne (e.symm ▸ mem_insert_self ..)

/-- B may make the desired product in one call. That call,
however, cannot discriminate the two origins. -/
theorem exclusive {x y : G} (ne : i ≠ j) (on : enabled (leftWith d P i) x y)
    (off : ¬enabled (leftWith d P j) x y) {L : Script G} (len : L.length ≤ 1)
    (final : run (step (leftWith d P i) x y) L = both d P i j) : gap P i j := by
  have miss := missingPartner fr P ne
  have e := firstActive miss on len final
  have mem : partner d j ∈ step (leftWith d P i) x y := e.symm ▸ mem_insert_self ..
  rw [step,if_pos on] at mem
  have same : x*y = partner d j := by
    by_contra h
    exact miss ((other _ (Ne.symm h)).mp mem)
  rcases sources fr on same with ⟨m,rfl,rfl⟩|h
  · have b : d.b ∈ (d.home P).erase d.a := by
      have diff : d.b ≠ d.a := by simpa using fr.diff (show 1 ≠ 0 by decide)
      exact mem_erase.mpr ⟨diff,by simp [Two.home,Two.seed]⟩
    exact (off ⟨mem_insert_of_mem b,mem_insert_of_mem (availableMark fr m),on.2.2⟩).elim
  exact h

theorem necessaryTime (ne : i ≠ j) {a : Plan G} (ok : meets d P i j n a) :
    enough P i j n := by
  have diff := twoOrigins fr P ne
  have atLeast := notOne diff ok
  by_cases four : 4 ≤ n
  · exact .inl four
  by_cases h : n = 2
  · subst n
    refine .inr (.inr ⟨atLeast,?_⟩)
    obtain ⟨x,y,(⟨on,off,L,l,e⟩|⟨on,off,L,l,e⟩)⟩ := mustSplit diff ok
    · exact exclusive fr ne on off l e
    rw [eitherOrder] at e
    exact (exclusive fr (Ne.symm ne) on off l e).symm
  have three : n = 3 := by omega
  have short := oneIsShorter diff ok
  rcases short with ⟨L,l,e⟩|⟨L,l,e⟩
  · rcases (firstStep fr ne).mp (atMostTwo (missingPartner fr P ne) (L := L) (by omega) e)
      with b|g
    · exact .inr (.inl ⟨three.ge,.inr b⟩)
    exact .inr (.inr ⟨atLeast,g⟩)
  rw [eitherOrder] at e
  rcases (firstStep fr (Ne.symm ne)).mp
    (atMostTwo (missingPartner fr P (Ne.symm ne)) (L := L) (by omega) e) with b|g
  · exact .inr (.inl ⟨three.ge,.inl b⟩)
  exact .inr (.inr ⟨atLeast,g.symm⟩)

end JointDecision.Hidden
