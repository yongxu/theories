import Distinctions

/-! A difference in the set of possible *live* continuations.
No inspection of the record and no unsuccessful call in the witness.
The moving operation can recruit any present partner. Its product must
itself interact with r, cutting the original contact on that second step. -/
namespace Composite.Two
open Finset
variable {G : Type*} [Group G] [DecidableEq G] (d : Two G)

def relay (s : State G) (x y : G) :=
  let t := step s x y
  enabled s x y ∧ enabled t d.r (x*y) ∧ enabled t d.b d.a ∧
    ¬enabled (step t d.r (x*y)) d.b d.a

theorem support (P : Finset Nat) (k : Nat) (z : G) (h : z ∈ d.stage P k) :
    (∃ m : Nat, z = d.r^m) ∨ ∃ j, z = d.f j := by
  have before {s : State G} {x y : G} (p : z ∈ step s x y) (ne : z ≠ x*y) : z ∈ s := by
    rw [step] at p
    split at p
    · exact (other _ ne).mp p
    · exact p
  induction k with
  | zero =>
    by_cases e : z = d.r
    · exact Or.inl ⟨1,by rw [pow_one,e]⟩
    rw [stage,build,run,run] at h
    have mem := before h e
    simp only [home,seed,mem_union,mem_insert,mem_singleton] at mem
    rcases mem with (a|b)|m
    · exact Or.inr ⟨0,by rw [zero,a]⟩
    · exact Or.inr ⟨1,by rw [one,b]⟩
    · obtain ⟨j,_,q⟩ := mem_image.mp m
      exact Or.inl ⟨j+2,q.symm⟩
  | succ k ih =>
    rw [stage,build,append,run,run] at h
    by_cases e : z = d.r*d.f (k+1)
    · exact Or.inr ⟨k+2,e.trans (d.forward _)⟩
    · exact ih (before h e)

omit [DecidableEq G] in
theorem return_a : d.r * (d.a*d.r) = d.a := by
  rw [← mul_assoc,r,mul_assoc d.b,d.aa,mul_one,← mul_assoc,d.bb,one_mul]

omit [DecidableEq G] in
theorem join (i : Nat) : d.f (i+1) * d.mark i = d.a*d.r := by
  rw [mark,pow_succ,← mul_assoc,back]

variable {d} {s : State G} {x y : G}

theorem relay_fresh (h : d.relay s x y) : x*y ∉ s := by
  have m := h.2.1.2.1
  rw [step,if_pos h.1,target] at m
  exact m

/-- If the second step removed b, then the intermediate product was a,
which could not have been fresh. This constrains every relay. -/
theorem intermediate (start : d.a ∈ s) (h : d.relay s x y) : x*y = d.a*d.r := by
  let z := x*y
  obtain ⟨on,act,old,cut⟩ := h
  have ne : d.b ≠ d.r*z := by
    intro eq
    have e : d.a = z := mul_left_cancel (a := d.r) (by
      rw [r,mul_assoc,d.aa,mul_one]; exact eq)
    have pre : z ∈ s := e ▸ start
    exact relay_fresh (d := d) ⟨on,act,old,cut⟩ pre
  have eq : d.a = d.r*z := by
    by_contra q
    apply cut
    rw [step,if_pos act,enabled,other _ ne,other _ q]
    exact old
  exact mul_left_cancel (a := d.r) (eq.symm.trans d.return_a.symm)

theorem relay_unique (start : enabled s d.b d.a) {i : Nat}
    (h : d.relay s (d.f (i+1)) y) : y = d.mark i := by
  apply mul_left_cancel (a := d.f (i+1))
  rw [join]
  exact intermediate start.2.1 h

variable (fr : d.Free)
include fr

omit [DecidableEq G] in
theorem Free.outside (i : Nat) : d.a*d.r ≠ d.f i := by
  intro eq
  have h := d.return_a
  rw [eq,forward] at h
  exact fr.diff (by omega : i+1 ≠ 0) (h.trans d.zero.symm)

omit [DecidableEq G] in
theorem Free.not_power (i : Nat) : d.a*d.r ≠ d.r^i := by
  intro eq
  have h := d.return_a
  rw [eq,← pow_succ'] at h
  exact fr.separate 0 (i+1) (d.zero.trans h.symm)

theorem Free.absent (P : Finset Nat) (k : Nat) : d.a*d.r ∉ d.stage P k := by
  intro h
  rcases d.support P k _ h with ⟨i,e⟩|⟨j,e⟩
  · exact fr.not_power i e
  · exact fr.outside j e

theorem Free.presence (P : Finset Nat) (i : Nat) :
    enabled (d.stage P i) d.b d.a := by
  have h := (fr.ready P i).2.2.1
  exact ⟨d.one ▸ (h 1).mpr (by omega),d.zero ▸ (h 0).mpr (by omega),fr.wake⟩

theorem Free.transmit (P : Finset Nat) (i : Nat) :
    d.relay (d.stage P i) (d.f (i+1)) y ↔ y = d.mark i ∧ i ∈ P := by
  have b := fr.ready P i
  have start := fr.presence P i
  constructor
  · intro h
    have e := relay_unique start h
    exact ⟨e,(b.2.2.2 i).mp (e ▸ h.1.2.1)⟩
  rintro ⟨rfl,m⟩
  have nc : d.f (i+1) * d.mark i ≠ d.mark i * d.f (i+1) := by
    rw [join]
    exact fr.outside (i+2+(i+1)) ∘ fun e => by
      rw [e,mark,f,f,← mul_assoc,← pow_add]
  have on : enabled (d.stage P i) (d.f (i+1)) (d.mark i) :=
    ⟨(b.2.2.1 _).mpr le_rfl,(b.2.2.2 _).mpr m,nc⟩
  have nr : d.r ≠ d.a*d.r := by simpa using (fr.not_power 1).symm
  have na : d.a ≠ d.a*d.r := by simpa using (fr.outside 0).symm
  have nb : d.b ≠ d.a*d.r := by simpa using (fr.outside 1).symm
  have diff : d.r * (d.a*d.r) ≠ (d.a*d.r) * d.r := by
    intro e
    have h := mul_right_cancel (show d.r*d.a*d.r = d.a*d.r*d.r by
      rw [mul_assoc]; exact e)
    exact fr.clash 0 (by simpa using h)
  have first : step (d.stage P i) (d.f (i+1)) (d.mark i) = flip (d.a*d.r) (d.stage P i) := by
    rw [step,if_pos on,join]
  simp only [relay,first,join]
  have act : enabled (flip (d.a*d.r) (d.stage P i)) d.r (d.a*d.r) :=
    ⟨(other _ nr).mpr b.2.1,(target _ _).mpr (fr.absent P i),diff⟩
  have old : enabled (flip (d.a*d.r) (d.stage P i)) d.b d.a :=
    ⟨(other _ nb).mpr start.1,(other _ na).mpr start.2.1,fr.wake⟩
  refine ⟨on,act,old,?_⟩
  rw [step,if_pos act,return_a]
  exact fun e => (target _ _).mp e.2.1 old.2.1

end Composite.Two
