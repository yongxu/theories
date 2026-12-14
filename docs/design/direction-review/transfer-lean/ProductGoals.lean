import ScheduleBoundary
import BinaryEvidence
import CommonTest

/-!
# Where disjunctions of successful continuations first matter

For individual sources any nonempty union can be implemented by one path.
On products, simultaneous success for all picks has a stronger quantifier
than success for each. The difference already occurs after one join.
-/
set_option autoImplicit false
namespace ProductGoals

open BinaryEvidence
open SmallCover (Small thin)
open Intrinsic.Formation DisjointAssembly DisjointContext ScheduleChoice
  ChoiceTests CommonTest EvidenceClosure SeedHistory

universe v
variable {α : Type} {X : Type v} {ns : List Nat}

theorem omitSet {U : α → Prop} (size : Small (capacity ns) U) :
    ∃ c, ∀ z, can ns seed z c ↔ ¬ U z := by
  obtain ⟨_,le,cover⟩ := size
  obtain ⟨ys,nd,lt,mem⟩ := thin cover
  obtain ⟨c,p,rfl⟩ := pack nd (Nat.le_trans lt le)
  refine ⟨c,fun z => ?_⟩
  rw [can,and_iff_right p,avoids,and_iff_left nd,mem z]

/-- Works even for an infinite union. One success bounds the whole
missing set. The replacing path preserves success on every source. -/
theorem collapse {g : List (Step α) → Prop} {x : α} (hit : Hits (can ns seed) x g) :
    ∃ c, ∀ z, can ns seed z c ↔ Hits (can ns seed) z g := by
  obtain ⟨d,⟨pd,h⟩,gd⟩ := hit
  have nd := ((avoids _ _).mp h).2
  have small : Small (capacity ns) (fun y => ¬ Hits (can ns seed) y g) :=
    ⟨sides d,bound pd,fun _ miss =>
      Classical.byContradiction fun absent =>
        miss ⟨d,⟨pd,(avoids _ _).mpr ⟨absent,nd⟩⟩,gd⟩⟩
  obtain ⟨c,eq⟩ := omitSet small
  exact ⟨c,fun z => (eq z).trans ⟨Classical.byContradiction,fun h n => n h⟩⟩

theorem sources (H : Concern.History α) :
    Raw (can ns seed) H ↔ Accounts (can ns seed) H :=
  ⟨expand,unionIff.mpr (by rintro _ ⟨_,h⟩ _; exact collapse h) H⟩

/-- Permitting one side constituent suffices whenever a single
common test is possible at all. -/
theorem simultaneous (pos : 0 < capacity ns) (s : X → Term α) (p : X → Prop) (y : X)
    (somePick : ∃ x, p x)
    (alive : ∀ x, p x → Possible law (s x)) (live : Possible law (s y)) :
    (∃ c, (∀ x, p x → can ns s x c) ∧ ¬ can ns s y c) ↔
      ∃ a, a ∈ leaves (s y) ∧ ∀ x, p x → a ∉ leaves (s x) := by
  constructor
  · rintro ⟨c,h,m⟩
    obtain ⟨x,px⟩ := somePick
    have pc := (h x px).1
    have nd := (List.nodup_append.mp ((works c _).mp (h x px).2)).2.1
    have shares : ∃ a, a ∈ sides c ∧ a ∈ leaves (s y) :=
      Classical.byContradiction fun no =>
        m ⟨pc,(works _ _).mpr ((worksIff nd _).mpr
          ⟨live,fun a b z => no ⟨a,b,z⟩⟩)⟩
    obtain ⟨a,sa,la⟩ := shares
    exact ⟨a,la,fun z pz => ((worksIff nd _).mp ((works c _).mp (h z pz).2)).2 a sa⟩
  · rintro ⟨a,la,clear⟩
    have nd : [a].Nodup := by simp
    obtain ⟨c,pc,eq⟩ := pack (ns := ns) nd pos
    have w (z : X) : can ns s z c ↔ Possible law (s z) ∧ a ∉ leaves (s z) := by
      rw [can,and_iff_right pc,works,eq,worksIff nd]
      simp
    exact ⟨c,fun z pz => (w z).mpr ⟨alive z pz,clear z pz⟩,
      fun h => ((w y).mp h).2 la⟩

variable {s : X → Term α} {o : Concern.Record X}

theorem onePath (pos : 0 < capacity ns)
    (live : ∀ x, o.offered x → Possible law (s x)) :
    Raw (can ns s) (only o) ↔
      ∀ y, o.rejected y → ∃ a, a ∈ leaves (s y) ∧
        ∀ x, o.picked x → a ∉ leaves (s x) := by
  rw [oneRaw]
  exact forall_congr' fun y => forall_congr' fun ry =>
    simultaneous pos s _ y o.somePick
      (fun _ h => live _ (o.pickOffered h)) (live _ (o.rejectOffered ry))

theorem alternatives (pos : 0 < capacity ns)
    (live : ∀ x, o.offered x → Possible law (s x)) :
    Accounts (can ns s) (only o) ↔
      ∀ y, o.rejected y → ∀ x, o.picked x →
        ∃ a, a ∈ leaves (s y) ∧ a ∉ leaves (s x) := by
  have ea (x : X) (p : o.picked x) (y : X) (r : o.rejected y) :
      Apart (can ns s) x y ↔ ∃ a, a ∈ leaves (s y) ∧ a ∉ leaves (s x) := by
    have e := simultaneous pos s (· = x) y ⟨_,rfl⟩
      (by rintro _ rfl; exact live _ (o.pickOffered p)) (live _ (o.rejectOffered r))
    simpa only [Apart,forall_eq] using e
  rw [one]
  exact ⟨fun h y r x p => (ea x p y r).mp (h x p y r),
    fun h x p y r => (ea x p y r).mpr (h y r x p)⟩

def assembled (a b : α) : Concern.Record (Term α) where
  offered := fun z => (z = seed a ∨ z = seed b) ∨ z = join (seed a) (seed b)
  picked := fun z => z = seed a ∨ z = seed b
  rejected := fun z => z = join (seed a) (seed b)
  somePick := ⟨_,.inl rfl⟩
  pickOffered := .inl
  rejectOffered := .inr

/-- The composite and both ingredients can all be formed. One
record separates the two languages, however large a schedule is. -/
theorem gap (pos : 0 < capacity ns) {a b : α} (ne : a ≠ b) :
    let W := can ns (id : Term α → Term α)
    let H := only (assembled a b)
    Accounts W H ∧ ¬ Raw W H := by
  have live : ∀ t, (assembled a b).offered t → Possible law (id t) := by
    rintro t ((rfl | rfl) | rfl)
    · exact stock_live (atZero _)
    · exact stock_live (atZero _)
    · exact (possible (join (seed a) (seed b))).mpr (by simp [combine,source,ne])
  intro W H
  refine ⟨(alternatives pos live).mpr ?_,?_⟩
  · rintro y rfl x (rfl | rfl)
    · exact ⟨b,by simp [combine,source],by simp [source,Ne.symm ne]⟩
    · exact ⟨a,by simp [combine,source],by simp [source,ne]⟩
  · intro h
    obtain ⟨z,m,d⟩ := (onePath pos live).mp h _ rfl
    rw [id,combine,List.mem_append] at m
    exact m.elim (d _ (.inl rfl)) (d _ (.inr rfl))

variable {a b : α}

theorem onProducts {T : Type v} {Z : Term α → T → Prop} :
    Raw Z (linked (seed a) (join (seed a) (seed b)) (seed b)) ↔
    Raw Z (only (assembled a b)) := by
  rw [linkedIff,oneRaw]
  constructor
  · rintro ⟨t,p,h,m⟩ _ rfl
    refine ⟨t,?_,m⟩
    rintro _ (rfl | rfl)
    · exact p
    · exact h
  · intro all
    obtain ⟨t,p,m⟩ := all _ rfl
    exact ⟨t,p _ (.inl rfl),p _ (.inr rfl),m⟩

theorem twoGap {ns : List Nat} (pos : 0 < capacity ns) (ne : a ≠ b) :
    let M := can ns (id : Term α → Term α)
    let K := linked (seed a) (join (seed a) (seed b)) (seed b)
    Accounts M K ∧ ¬ Raw M K :=
  ⟨onProducts.mpr (gap pos ne).1,fun h => (gap pos ne).2 (onProducts.mp h)⟩

#print axioms omitSet
#print axioms collapse
#print axioms sources
#print axioms simultaneous
#print axioms onePath
#print axioms alternatives
#print axioms gap
#print axioms onProducts
#print axioms twoGap

end ProductGoals
