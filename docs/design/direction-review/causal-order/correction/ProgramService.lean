import SettlementProgram

/-!
# ProgramService: From a Settlement Program to Live Reactive Service

Proves that any `Program c P upd init sel` guarantees live reactive service `Works c P upd init sel`
(`Serves H (task P) menus (route c) upd init sel`), completing active recovery in finitely many
physical `pulse` steps under arbitrary finite replay bursts.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Settlement

open Intrinsic.System
open Site

variable {V : Type} {c : Wire} {P : Nat → Nat → Prop}
  {upd : Msg → V → V} {init : V} {sel : V → Bool}

/-- From any live memory state at `Site.active n k`, execution inevitably reaches a state not
needing recovery in finitely many active `pulse` steps, despite arbitrary finite replay bursts. -/
theorem Program.sure_active (p : Program c P upd init sel) :
    ∀ {n k : Nat} {v : V}, p.live n k v →
      Sure (pulse H (task P) menus (route c) upd init sel) (fun w => ¬(task P).need w.1)
        (Site.active n k, v) := by
  have wf : WellFounded Less := (inferInstance : WellFoundedRelation (Nat × Nat)).wf
  have aux : ∀ r : Nat × Nat, ∀ n k : Nat, ∀ v : V,
      p.rank k v = r → p.live n k v →
      Sure (pulse H (task P) menus (route c) upd init sel) (fun w => ¬(task P).need w.1)
        (Site.active n k, v) := by
    intro r
    refine wf.induction (C := fun r' => ∀ n k : Nat, ∀ v : V,
      p.rank k v = r' → p.live n k v →
      Sure (pulse H (task P) menus (route c) upd init sel) (fun w => ¬(task P).need w.1)
        (Site.active n k, v)) r ?_
    intro r ih n k v hr hlive
    refine Sure.more ?_ ?_
    · cases hsel : sel v with
      | true =>
        rcases available (Move.close n k) with ⟨d, hadd⟩
        have hd : d.val = Site.closed n k := dest hadd
        refine ⟨(Site.closed n k, pushAt (route c) upd d v), d, hadd, ?_, ?_,
          Burst.same H (route c) upd (Site.closed n k) (pushAt (route c) upd d v)⟩
        · simp only [menus, hd, admits, hsel]
        · intro hopt
          exact hopt (by rw [repair, hd]; trivial)
      | false =>
        rcases available (Move.work n k) with ⟨d, hadd⟩
        have hd : d.val = Site.active n (k + 1) := dest hadd
        refine ⟨(Site.active n (k + 1), pushAt (route c) upd d v), d, hadd, ?_, ?_,
          Burst.same H (route c) upd (Site.active n (k + 1)) (pushAt (route c) upd d v)⟩
        · simp only [menus, hd, admits, hsel]
        · intro hopt
          exact hopt (by rw [repair, hd]; trivial)
    · rintro ⟨y, w⟩ ⟨d, hadd, hallow, _, hburst⟩
      have hd : d.val = y := dest hadd
      have hmv : Move (Site.active n k) y := hadd.1
      cases hmv with
      | close =>
        have hsel : sel v = true := by
          simpa only [menus, hd, admits] using hallow
        have hp : P n k := p.stop n k v hlive hsel
        exact Sure.hit fun hneed => hneed hp
      | work =>
        have hsel : sel v = false := by
          simpa only [menus, hd, admits] using hallow
        rcases p.work n k v hlive hsel with ⟨hlive', hlt⟩
        have hpush : pushAt (route c) upd d v = nextMemory upd (c k) v := by
          have hrt : route c d = c k := by
            simp only [route, hd, send]
          cases hc : c k with
          | none => simp only [pushAt, nextMemory, hrt, hc]
          | some m => simp only [pushAt, nextMemory, hrt, hc]
        rw [hpush] at hburst
        rcases p.burst hlive' hburst with ⟨hw, hrank⟩
        have hlt' : Less (p.rank (k + 1) w) r := by
          rw [hrank, ← hr]
          exact hlt
        exact ih (p.rank (k + 1) w) hlt' n (k + 1) w rfl hw
  intro n k v hlive
  exact aux (p.rank k v) n k v rfl hlive

/-- Any settlement `Program` guarantees live reactive service `Works`. -/
theorem Program.works (p : Program c P upd init sel) : Works c P upd init sel :=
  { free := by
      rintro ⟨x, v⟩ _ d ⟨y, hadd⟩ hfree
      have hd : d.val = y := dest hadd
      have hmv : Move x y := hadd.1
      cases hmv with
      | beginRun | grow _ | breakAt _ =>
        rw [menus, hd]
        trivial
      | work _ _ | close _ _ =>
        exact False.elim (hfree (by rw [repair, hd]; trivial))
    safe := by
      rintro ⟨x, v⟩ _ d y hadd _ hrep
      have hd : d.val = y := dest hadd
      have hmv : Move x y := hadd.1
      cases hmv with
      | beginRun | grow _ | breakAt _ =>
        rw [repair, hd] at hrep
        exact False.elim hrep
      | work _ _ | close _ _ =>
        intro hgood
        exact hgood
    progress := by
      rintro ⟨x, v⟩ hv
      cases x with
      | start =>
        exact Sure.hit fun hneed => hneed trivial
      | prior _ =>
        exact Sure.hit fun hneed => hneed trivial
      | active _ _ =>
        exact p.sure_active (p.at_reach hv)
      | closed n k =>
        have hp : P n k := p.at_reach hv
        exact Sure.hit fun hneed => hneed hp }

end Intrinsic.Repair.Receipt.Settlement
