import Attempts
import SmallCover

/-!
When inert attempts are allowed, the system itself can select which
prescribed step happens. A list of k attempts can remove just A in
exactly the selected cases iff those cases can be listed in k places.
-/
set_option autoImplicit false
namespace JointDecision.Attempts
open Composite Hidden Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G} {P : Finset Nat}

def solvesAt (d : Two G) (P : Finset Nat) (h : P) (L : Script G) :=
  run (scene d P h) L = (scene d P h).erase d.a

def trials (d : Two G) (L : List P) := L.map (fun h : P => pair d h.val)
variable (fr : d.Free)
include fr

theorem inert (h : P) {s : State G} (sub : s ⊆ scene d P h)
    {L : List P} (none : h ∉ L) : run s (trials d L) = s := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.mem_cons,not_or] at none
    have missing : partner d i ∉ scene d P h := by
      intro m
      have same := (mem_insert.mp m).resolve_right (outside fr _ _)
      exact none.1 (Subtype.ext (distinct fr same.symm))
    have off : ¬enabled s (d.mark i) (partner d i) := fun hit => missing (sub hit.2.1)
    rw [trials,List.map_cons,pair,run,step,if_neg off]
    exact ih none.2

theorem selected {L : List P} (nd : L.Nodup) (h : P) :
    solvesAt d P h (trials d L) ↔ h ∈ L := by
  constructor
  · intro ok
    by_contra absent
    rw [solvesAt,inert fr h (Subset.refl _) absent] at ok
    have mem : d.a ∈ scene d P h := mem_insert_of_mem (atHome d P)
    exact (notMem_erase _ _) (ok ▸ mem)
  · intro m
    obtain ⟨before,after,rfl⟩ := List.mem_iff_append.mp m
    rw [List.nodup_append] at nd
    have no : h ∉ before := fun e => nd.2.2 h e h (.head _) rfl
    have once : h ∉ after := (List.nodup_cons.mp nd.2.1).1
    have eq : trials d (before ++ h :: after) =
        trials d before ++ ([pair d h] ++ trials d after) := by simp [trials]
    rw [solvesAt,eq,append,inert fr h (Subset.refl _) no,append,(solves fr h.property).2]
    exact inert fr h (erase_subset _ _) once

theorem tracked (L : Script G) (U : P → Prop)
    (ok : ∀ h : P, U h → partner d h ∈ track (d.home P) L) :
    SmallCover.Small L.length U := by
  classical
  let mark : P → G := fun h => partner d h
  have inj : Function.Injective mark :=
    fun _ _ eq => Subtype.ext (distinct fr eq)
  let N := (univ : Finset P).filter U
  have subset : N.image mark ⊆ (track (d.home P) L).toFinset := by
    intro z mem
    obtain ⟨h,m,rfl⟩ := mem_image.mp mem
    exact List.mem_toFinset.mpr (ok h (mem_filter.mp m).2)
  have b := card_le_card subset
  rw [card_image_of_injective _ inj] at b
  refine ⟨N.toList,?_,fun h m => mem_toList.mpr (mem_filter.mpr ⟨mem_univ _,m⟩)⟩
  rw [length_toList,← length (d.home P) L]
  exact b.trans (List.toFinset_card_le _)

theorem budget (missing : ¬Residue.generated ((d.home P).erase d.a) d.a)
    (L : Script G) (U : P → Prop) (ok : ∀ h, U h → solvesAt d P h L) :
    SmallCover.Small L.length U :=
  tracked fr L U fun h a => necessary fr missing (ok h a)

theorem exactly (missing : ¬Residue.generated ((d.home P).erase d.a) d.a)
    (U : P → Prop) (k : Nat) :
    (∃ L, L.length ≤ k ∧ ∀ h, solvesAt d P h L ↔ U h) ↔ SmallCover.Small k U := by
  constructor
  · rintro ⟨L,le,ok⟩
    obtain ⟨names,len,cov⟩ := budget fr missing L U (fun h => (ok h).mpr)
    exact ⟨names,len.trans le,cov⟩
  · rintro ⟨names,le,cov⟩
    obtain ⟨xs,nd,len,mem⟩ := SmallCover.thin cov
    exact ⟨trials d xs,by simpa [trials] using len.trans le,fun h =>
      (selected fr nd h).trans (mem h)⟩

end JointDecision.Attempts
