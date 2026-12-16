import Sequence

/-! Visible work, stock and the shared listener have distinct costs.
Preserving one delivered answer need not preserve the work it takes. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.Repair

variable {w : Work}

theorem length_of_draft (x : Encounter w) (r : H) :
    let c := proposal (wire r) (signs x.q x.i x.d x.e)
    (x.draft r).length = size w.u + (via c (x.writes r)).toNat := by
  have ok := Author.acts_on_offer x.q x.i x.d x.e (wire r)
  let h := x.draft r
  let c := proposal (wire r) (signs x.q x.i x.d x.e)
  have fixed : projection h = some c := (Author.from_both x.q x.i x.d x.e (wire r)).1
  have endSign : port h = some (!(x.writes r)) := ok.2.1
  rw [projection,endSign,Option.map_some,Option.some.injEq] at fixed
  change h.length = size w.u + (via c (x.writes r)).toNat
  rcases ok.2.2.1 with a|⟨_,a⟩
  · have len : h.length = size w.u := a
    rw [show wire h = true by simp [wire,len,w.odd]] at fixed
    rw [len,← fixed]; cases x.writes r <;> rfl
  · have len : h.length = size w.u + 1 := a
    have even : wire h = false := by simp only [wire,len]; have := w.odd; simp; omega
    rw [even] at fixed
    rw [len,← fixed]; cases x.writes r <;> rfl

theorem still (s : Witness) (b : Bool) (same : s.tick b = s) (n : Nat) :
    (List.replicate n b).foldl Witness.tick s = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.foldl_cons,same,ih]

namespace Field

def introSigns (late : Bool) := if late then [true,true] else [false,true,true]

theorem direction (s : Field w) (late change : Bool) :
    wire (s.lesson late change).e = !change := by
  cases change with
  | false => rfl
  | true =>
    change wire (inject visitor quiet) = false
    rw [wire_append _ visitor 1 rfl]
    rfl

theorem record (s : Field w) (late change : Bool) :
    let x := s.lesson late change
    signs x.q x.i x.d x.e = introSigns late ++ List.replicate (count w) (!change) := by
  have sig := direction s late change
  dsimp only
  rw [supply,sig]
  have eq : outside (s.beforeWriter late).desk.ear =
      outside (if late then [single false] else [single false,single false]) := by
    rw [prior_balance]; cases late <;> rfl
  simp only [lesson,live,Window.early,size,eq,same_signals (d:=visitor) (e:=visitor) eq rfl]
  cases late <;> rfl

theorem listener (s : Field w) (late change : Bool) (wide : 2 ≤ count w) :
    (Witness.connect (s.lesson late change)).spent = 3 - late.toNat + 2*change.toNat := by
  let x := s.lesson late change
  rw [Witness.connected,Witness.run,Witness.signals]
  change ((signs x.q x.i x.d x.e).foldl Witness.tick Witness.blank).spent = _
  rw [record s late change,show count w = (count w-2)+1+1 by omega,
    List.replicate_succ,List.replicate_succ,List.foldl_append,List.foldl_cons,List.foldl_cons]
  cases late <;> cases change <;> rw [still _ _ rfl] <;> rfl

theorem draft_cost (s : Field w) (late change : Bool) (r : H) (wide : 2 ≤ count w) :
    ((s.lesson late change).draft r).length =
      size w.u + (change || via (wire r) late).toNat := by
  let x := s.lesson late change
  have sig : wire x.e = !change := direction ..
  have a := x.local_error r wide
  rw [sig,show x.probes = change from when_changed ..,
    show x.initial = late from when_attached ..] at a
  rw [length_of_draft]
  rw [s.record late change,begins _ _ _ (by cases late <;> decide)]
  change size w.u + (via (proposal (wire r) (introSigns late)) (x.writes r)).toNat = _
  generalize wire r = u at a ⊢
  generalize x.writes r = j at a ⊢
  cases change <;> cases late <;> cases u <;> cases j <;> first | rfl | contradiction

end Field
end Organizing.Ports.Drafts.Feedback.Arrival.Repair
