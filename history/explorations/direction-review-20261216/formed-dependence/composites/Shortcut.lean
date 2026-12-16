import Interference

/-! A different continuation gains exactly what the relay loses:
R can now remove A in one live step, with no intermediate production. -/
namespace Composite.Two
variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {s : State G}

def direct (d : Two G) (s : State G) :=
  ∃ y, enabled s d.r y ∧ d.a ∉ step s d.r y

theorem direct_iff (old : enabled s d.b d.a) (m : d.r ∈ s) :
    d.direct s ↔ d.a*d.r ∈ s := by
  constructor
  · rintro ⟨y,on,off⟩
    have e : d.a = d.r*y := by
      by_contra ne
      rw [step,if_pos on,other _ ne] at off
      exact off old.2.1
    have eq : y = d.a*d.r := mul_left_cancel (a := d.r) (e.symm.trans d.return_a.symm)
    exact eq ▸ on.2.1
  · intro h
    have ne : d.a*d.r ≠ d.r*d.a := (new_partners old.2.2).2.symm
    have on : enabled s d.r (d.a*d.r) := ⟨m,h,(new_partners ne).2.symm⟩
    refine ⟨_,on,?_⟩
    rw [step,if_pos on,return_a]
    exact fun p => (target _ _).mp p old.2.1

theorem Free.shortcut (fr : d.Free) (P : Finset Nat) :
    ¬d.direct (d.stage P 0) ∧
    d.direct (step (run (d.home P) d.interfere) d.b d.a) := by
  have old := fr.presence P 0
  have rmem := (fr.ready P 0).2.1
  have init : enabled (d.home P) d.b d.a := (fr.ready P 0).1.1
  have a : d.a ≠ d.a*d.r := by simpa using (fr.outside 0).symm
  have b : d.b ≠ d.a*d.r := by simpa using (fr.outside 1).symm
  have r : d.r ≠ d.a*d.r := by simpa using (fr.not_power 1).symm
  refine ⟨mt (direct_iff old rmem).mp (fr.absent P 0),?_⟩
  rw [(intervene init (fr.no_rotation P)).2,disjoint_flip _ b a]
  change d.direct (flip (d.a*d.r) (d.stage P 0))
  have h : enabled (flip (d.a*d.r) (d.stage P 0)) d.b d.a :=
    ⟨(other _ b).mpr old.1,(other _ a).mpr old.2.1,fr.wake⟩
  exact (direct_iff h ((other _ r).mpr rmem)).mpr ((target _ _).mpr (fr.absent P 0))

end Composite.Two
