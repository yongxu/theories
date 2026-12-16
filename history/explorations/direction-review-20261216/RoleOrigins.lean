import RoleChance

/-!
# Starting the same rule on actual sites

Both trials start the job on exactly the same work line and with two
records built from fresh pairs. Only the damage to the source-attached
lines differs. No visit record, founder bit or choice of a priority
person is supplied to the holders.
-/

namespace RoleOrigins

open RoleCycle RoleOptions RoleGame RoleHorizon RoleReading RoleChance
open WorkReserve EncounterTrace EncounterStart EncounterSuccession
open DistributedReturn PlacementTable Dao.Core.LocalRegeneration Filter
open scoped Topology
noncomputable section

/-- Both new records are contacted together, once or twice. -/
def common (b u v p q lit : Bool) : World :=
  let x := virgin p q
  launch (six b u B v) (if lit then x else (hit x.1,hit x.2))

theorem unassigned (b u v p q lit : Bool) :
    FitsWorld (common b u v p q lit) (.ready lit lit) := by
  have two (j : Bool) : Same (hit (hit (fresh j))) (twice (!(!j))) :=
    ((strikes j).1.remove _).step.trans (strikes (!j)).2.1
  cases lit
  · exact ⟨⟨b,reached b u v⟩,⟨_,two p⟩,⟨_,two q⟩⟩
  · exact ⟨⟨b,reached b u v⟩,⟨_,(strikes p).1⟩,⟨_,(strikes q).1⟩⟩

/-- One extra early hit, then any wait, then one common hit. No writes
to the source lines at setup in this version. -/
def earlier (b u v p q r : Bool) (wait : Nat) :=
  launch (six b u B v) (before p (!r) wait,before q r wait)

private theorem prepared (p here : Bool) (wait : Nat) :
    Flag (hit (before p here wait)) (!here) := by
  refine ⟨!(EncounterTrace.advance (!p) wait),?_⟩
  apply ((beforeEq p here wait).remove _).step.trans
  cases here
  · exact (strikes _).1
  · exact (strikes _).2.1

theorem assigned (b u v p q r : Bool) (wait : Nat) :
    FitsWorld (earlier b u v p q r wait) (.ready r (!r)) := by
  have l := prepared p (!r) wait
  have k := prepared q r wait
  cases r <;> exact ⟨⟨b,reached b u v⟩,l,k⟩

def onSites (r : Stage → Mix) (win : Bool) : Nat → World → ℝ
  | 0, w => byRound r win 0 (see w)
  | n+1, w =>
    match see w with
    | .spent _ _ => if win then 0 else 1
    | .ready l k =>
      if l == k then avg (r (.ready l k)) (fun x =>
        avg (r (.ready k l)) (fun y => onSites r win n (moveWorld w x y)))
      else if win then 1 else 0

/-- This equality includes random choices at every future tie. -/
theorem probability (r : Stage → Mix) (win : Bool) {w : World} {s : Stage}
    (ok : FitsWorld w s) (n : Nat) : onSites r win n w = byRound r win n s := by
  induction n generalizing w s with
  | zero => rw [onSites,readable ok]
  | succ n ih =>
    rw [onSites,readable ok]
    cases s with
    | spent l k => rfl
    | ready l k =>
      have e (x y : Act) := ih (realizes ok x y).1
      simp_rw [e]
      rfl

/-- A record established by any previous series of maintained visits
or by a single early hit supplies the actual initial inequality. -/
theorem sure (r : Stage → Mix) {w : World} {l : Bool}
    (ok : FitsWorld w (.ready l (!l))) (n : Nat) :
    onSites r true n w = 1 ∧
    FitsWorld (runRounds w n) (.ready (EncounterTrace.advance l n) (!(EncounterTrace.advance l n))) := by
  refine ⟨?_,throughTurnover ok n⟩
  rw [probability _ _ ok]
  cases l <;> cases n <;> rfl

/-- The uncoordinated case on the actual integer lines has a genuine
probability of losing the inner resource before a convention forms. -/
theorem race {r : Stage → Mix} {v : Stage → ℝ} (ok : Checks (3/4) (4/21) r v)
    (b u w p q lit win : Bool) :
    Tendsto (fun n => onSites r win n (common b u w p q lit)) atTop (𝓝 (1/2)) := by
  simp_rw [probability r win (unassigned b u w p q lit)]
  exact half ok lit win

theorem existsExample : ∃ r v, Checks (3/4) (4/21) r v :=
  ⟨play (1/3) (2/3),value (3/4) (4/21) (32/21),
    lawful exampleLottery,⟨rfl,rfl⟩,defends exampleRegion.toTerms
      ⟨exampleRegion.strict.1.le,exampleRegion.strict.2.le⟩ exampleLottery⟩

#print axioms unassigned
#print axioms assigned
#print axioms probability
#print axioms sure
#print axioms race
#print axioms existsExample

end
end RoleOrigins
