import Follow

/-! The same fixed scan can miss a change in which live continuations
are possible. The intervention itself consists of just three live calls. -/
namespace Composite.Two
open Finset
variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {s t : State G}

/-- Every step selected for growth after the first leaves all old items
in place. The first step can remove r, so exclude only that item. -/
theorem persists {z : G} (m : z ∈ s) (ne : z ≠ d.r) {i : Nat} (h : d.follow s i t) :
    z ∈ t := by
  induction i generalizing t with
  | zero =>
    rw [follow] at h
    rw [h.2,step,if_pos h.1,← r,other _ ne]
    exact m
  | succ i ih =>
    rw [follow] at h
    obtain ⟨u,x,p,g,rfl⟩ := h
    rw [step,if_pos g.1,flip,if_neg g.2]
    exact mem_insert_of_mem (ih p)

/-- This obstruction is independent of how the state was prepared. -/
theorem blocked (old : enabled s d.b d.a) (pre : d.a*d.r ∈ s) (i : Nat) :
    ¬d.can_cut s i := by
  rintro ⟨t,x,y,path,_,h⟩
  have a : d.a ∈ t := persists old.2.1 (different old.2.2).2 path
  have ne : d.a*d.r ≠ d.r := (different (new_partners old.2.2).2.symm).2.symm
  apply relay_fresh h
  rw [intermediate a h]
  exact persists pre ne path

def interfere (d : Two G) : Script G := [(d.b,d.a),(d.a,d.r),(d.b,d.a)]

theorem intervene (old : enabled s d.b d.a) (off : d.r ∉ s) :
    Live s d.interfere ∧ run s d.interfere = flip (d.a*d.r) s := by
  have on := stay old
  have act : enabled (step s d.b d.a) d.a d.r :=
    ⟨on.2.1,by rw [step,if_pos old,← r,target]; exact off,(new_partners old.2.2).2.symm⟩
  have b : d.b ≠ d.a*d.r := by
    intro eq
    have e : d.r = d.a*d.r*d.a := congrArg (· * d.a) eq
    apply act.2.2
    calc
      d.a*d.r = d.a*(d.a*d.r*d.a) := congrArg (d.a * ·) e
      _ = d.r*d.a := by rw [← mul_assoc,← mul_assoc,d.aa,one_mul]
  have a := (different act.2.2).1
  have mid : step (step s d.b d.a) d.a d.r = flip (d.a*d.r) (step s d.b d.a) := if_pos act
  simp only [interfere,Live,run,mid]
  refine ⟨⟨old,act,⟨(other _ b).mpr on.1,(other _ a).mpr on.2.1,old.2.2⟩,trivial⟩,?_⟩
  rw [disjoint_flip _ b a,undo]

variable (fr : d.Free)
include fr

theorem Free.hidden (s : State G) (k : Nat) :
    run (flip (d.a*d.r) s) (d.build k) = flip (d.a*d.r) (run s (d.build k)) := by
  have a : d.a ≠ d.a*d.r := by simpa using (fr.outside 0).symm
  have b : d.b ≠ d.a*d.r := by simpa using (fr.outside 1).symm
  have ne : d.r ≠ d.a*d.r := by simpa using (fr.not_power 1).symm
  induction k with
  | zero => exact disjoint_flip _ b a
  | succ k ih =>
    rw [build,append,append,ih]
    exact disjoint_flip _ ne (fr.outside _).symm

theorem Free.blind (P : Finset Nat) :
    Live (d.home P) d.interfere ∧
    let t := run (d.home P) d.interfere
    (∀ i, d.reading t i ↔ d.reading (d.home P) i) ∧
    (∀ i, ¬d.can_cut t i) := by
  have start : enabled (d.home P) d.b d.a := (fr.ready P 0).1.1
  obtain ⟨live,eq⟩ := intervene start (fr.no_rotation P)
  have a : d.a ≠ d.a*d.r := by simpa using (fr.outside 0).symm
  have b : d.b ≠ d.a*d.r := by simpa using (fr.outside 1).symm
  refine ⟨live,?_⟩
  rw [eq]
  constructor
  · intro i
    have st := fr.presence P (i+1)
    have old : enabled (flip (d.a*d.r) (d.stage P (i+1))) d.b d.a :=
      ⟨(other _ b).mpr st.1,(other _ a).mpr st.2.1,fr.wake⟩
    have on : enabled (flip (d.a*d.r) (d.stage P (i+1))) (d.f (i+2)) d.a :=
      ⟨(other _ (fr.outside _).symm).mpr (((fr.ready P (i+1)).2.2.1 _).mpr le_rfl),
      old.2.1,fr.odd (by omega)⟩
    rw [fr.scan,reading,position,fr.hidden]
    exact (echo on old (d.self _)).trans (by
      rw [extract,other _ (fr.not_power _).symm]
      exact (fr.ready P (i+1)).2.2.2 i)
  · apply blocked
    · exact ⟨(other _ b).mpr start.1,(other _ a).mpr start.2.1,fr.wake⟩
    rw [target]
    intro h
    apply fr.absent P 0
    rw [stage,build,run,run,step,if_pos start,← r]
    exact (other _ (by simpa using fr.not_power 1)).mpr h

/-- For every chosen length, even the whole sequence of fixed
readings is insufficient on the domain of live histories. -/
theorem Free.no_decoder (i : Nat) :
    ¬∃ D : (Nat → Prop) → Prop, ∀ L, Live d.seed L →
      (D (d.reading (run d.seed L)) ↔ d.can_cut (run d.seed L) i) := by
  rintro ⟨D,sound⟩
  obtain ⟨L,_,live,home⟩ := fr.write {i} (i+1) (by simp)
  obtain ⟨ok,same,off⟩ := fr.blind {i}
  have ext : Live d.seed (L ++ d.interfere) := by
    rw [live_append,home]
    exact ⟨live,ok⟩
  have a := sound L live
  have b := sound (L ++ d.interfere) ext
  have e : d.reading (run (d.home {i}) d.interfere) = d.reading (d.home {i}) :=
    funext fun j => propext (same j)
  rw [home,fr.intrinsic] at a
  rw [append,home,e] at b
  exact off i (b.mp (a.mpr (mem_singleton_self _)))

end Composite.Two
