import SeedHistory

/-!
# Unchanged one-record tests and an unbounded two-record hierarchy

The invariance is over *all* input products. Strictness is witnessed
using only sources and finite menus. A sufficiently rich source type
is required for the converse, here supplied by the natural numbers.
-/
set_option autoImplicit false
namespace ScheduleBoundary

open SmallCover (smallList)
open Intrinsic.Formation DisjointAssembly DisjointContext ChoiceTests
  ScheduleChoice SeedHistory

universe v
variable {α : Type} {X : Type v} {ns ms : List Nat}
  {s : X → Term α} {x y : X}

theorem singleton :
    Apart (can ns s) x y ↔ Strikes s (fun z => z = y) x (capacity ns) := by
  rw [← strikesIff,uncovered]
  exact ⟨fun ⟨c,h,m⟩ => ⟨c,h,by rintro _ rfl; exact m⟩,
    fun ⟨c,h,m⟩ => ⟨c,h,m _ rfl⟩⟩

/-- Even an unlimited distinguishing path between two composites can
be replaced by the empty test or one single-constituent partner. -/
theorem short (pos : 0 < capacity ns) {c : List (Step α)}
    (ok : Possible law (plug c (s x))) (miss : ¬ Possible law (plug c (s y))) :
    Apart (can ns s) x y := by
  have w := (works c _).mp ok
  have nd := (List.nodup_append.mp w).2.1
  obtain ⟨px,d⟩ := (worksIff nd _).mp w
  apply singleton.mpr
  refine ⟨px,?_⟩
  by_cases py : Possible law (s y)
  · have common : ∃ a, a ∈ sides c ∧ a ∈ leaves (s y) :=
      Classical.byContradiction fun none =>
        miss ((works _ _).mpr ((worksIff nd _).mpr
          ⟨py,fun a u v => none ⟨a,u,v⟩⟩))
    obtain ⟨a,u,v⟩ := common
    refine ⟨[a],by simp,pos,?_,?_⟩
    · intro b m
      rw [List.mem_singleton] at m
      exact d b (m.symm ▸ u)
    · rintro _ rfl _
      exact ⟨a,.head _,v⟩
  · refine ⟨[],List.nodup_nil,Nat.zero_le _,fun _ h => (List.not_mem_nil h).elim,?_⟩
    rintro _ rfl h
    exact (py h).elim

theorem everySingle (pos : 0 < capacity ns) (s : X → Term α) (o : Concern.Record X) :
    Accounts (can ms s) (only o) → Accounts (can ns s) (only o) := by
  refine eachIff.mpr ?_ o
  rintro a b ⟨c,⟨p,h⟩,fail⟩
  exact short pos h fun ok => fail ⟨p,ok⟩

theorem stable (n : Nat) (t u : Term α) :
    SameWith (Possible law) (Stock (Possible law) n) t u ↔
      Intrinsic.Formation.Equiv (Possible law) t u := by
  refine ⟨?_,sameWith_of_equiv⟩
  intro old
  let M := can [n] (id : Term α → Term α)
  have never {a b : Term α} (h : SameWith (Possible law) (Stock (Possible law) n) a b) :
      ¬ Apart M a b := by
    rintro ⟨c,⟨p,hc⟩,m⟩
    exact m ⟨p,(h c ((fixed n 1 c).mp p).1).mp hc⟩
  have pos : 0 < capacity [n] := by
    rw [capacity,capacity,Nat.add_zero]
    exact Nat.pow_pos (by decide)
  intro c
  exact ⟨fun a => Classical.byContradiction fun b =>
    never old (short (s := id) pos a b),
    fun b => Classical.byContradiction fun a =>
    never (fun d h => (old d h).symm : SameWith _ _ u t) (short (s := id) pos b a)⟩

/-- k+1 ordinary alternatives, with 0 recorded best. The fresh option
k+1 then wins against 0 with an explicit rejection of 0. -/
def probe (k : Nat) : Concern.History Nat :=
  two (fun a => a ∈ List.range (k+1))
    (y := 0) (List.mem_range.mpr (Nat.zero_lt_succ k)) (k+1)

theorem threshold (k : Nat) :
    Accounts (can ns seed) (probe k) ↔ k < capacity ns := by
  unfold probe
  rw [group,smallList List.nodup_range,List.length_range,List.mem_range]
  exact ⟨And.right,fun h => ⟨Nat.lt_irrefl _,h⟩⟩

/-- The degree of improvement is unbounded, despite every single
menu and every pairwise equivalence agreeing from the first step on. -/
theorem total :
    (∀ H : Concern.History Nat, Accounts (can ms seed) H → Accounts (can ns seed) H)
      ↔ capacity ms ≤ capacity ns := by
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro lt
    exact Nat.lt_irrefl _ ((threshold _).mp (h _ ((threshold _).mpr lt)))
  · exact mono

/-- Strict separation at every successive partner layer. Both menus
use only sources. The test allows at most one more joining step. -/
theorem eachLayer (n : Nat) :
    let T := fun k => MaterialCut.tests (Possible law) (Stock (Possible law) k)
      (fun c => c.length ≤ 1) (seed : Nat → Term Nat)
    (∀ o, Accounts (T n) (only o) ↔ Accounts (T (n+1)) (only o)) ∧
    ¬ Accounts (T n) (probe (2^n)) ∧ Accounts (T (n+1)) (probe (2^n)) := by
  intro T
  have size (j : Nat) : capacity (List.replicate 1 j) = 2^j := by
    rw [fixedSize,Nat.one_mul]
  have pos (j : Nat) : 0 < capacity (List.replicate 1 j) := by
    rw [size]; exact Nat.pow_pos (by decide)
  have idT (j : Nat) : T j = can (List.replicate 1 j) seed := (atFixed j 1 _).symm
  rw [idT,idT,threshold,threshold,size,size,Nat.pow_succ]
  have p : 0 < 2^n := Nat.pow_pos (by decide)
  exact ⟨fun o => ⟨everySingle (pos _) _ o,everySingle (pos _) _ o⟩,
    Nat.lt_irrefl _,by omega⟩

#print axioms singleton
#print axioms short
#print axioms everySingle
#print axioms stable
#print axioms threshold
#print axioms total
#print axioms eachLayer

end ScheduleBoundary
