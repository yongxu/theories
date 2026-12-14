import Scan
import Mathlib.Data.Fintype.BigOperators

/-! Indexing is only in the proof of capacity, not the update or reader.
One of two products per bit makes both cardinality and work identical. -/
namespace Composite
open Finset
abbrev Message (n : Nat) := Fin n → Bool

namespace Message
variable {n : Nat} (b : Message n)

def index (i : Fin n) : Nat := 2*i.val + if b i then 0 else 1
def code := univ.image (index b)

theorem unique : Function.Injective (index b) := by
  intro i j e
  apply Fin.ext
  unfold index at e
  split_ifs at e <;> omega

@[simp] theorem size : (code b).card = n := by
  rw [code,card_image_of_injective _ (unique b),card_univ,Fintype.card_fin]

theorem range (k : Nat) (m : k ∈ code b) : k < 2*n := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  unfold index
  split <;> omega

theorem decode (i : Fin n) : 2*i.val ∈ code b ↔ b i = true := by
  constructor
  · intro m
    obtain ⟨j,_,e⟩ := mem_image.mp m
    unfold index at e
    split at e
    · next h =>
      have eq : j = i := Fin.ext (by omega)
      rwa [← eq]
    · omega
  · intro h
    exact mem_image.mpr ⟨i,mem_univ _,by simp [index,h]⟩

end Message

namespace Two
variable {G : Type*} [Group G] [DecidableEq G] {d : Two G}

def Carries (d : Two G) (view : State G → Nat → Prop) (n : Nat) := ∀ b : Message n,
  ∃ L : Script G, L.length = 5*n+2 ∧ Live d.seed L ∧
    (run d.seed L).card = n+2 ∧
    ∀ i : Fin n, view (run d.seed L) (2*i.val) ↔ b i = true

theorem Free.store (fr : d.Free) {view : State G → Nat → Prop}
    (law : ∀ P i, view (d.home P) i ↔ i ∈ P) (n : Nat) : d.Carries view n := by
  intro b
  obtain ⟨L,len,ok,h⟩ := fr.write (Message.code b) (2*n) (Message.range b)
  refine ⟨L,by rw [Message.size] at len; omega,ok,?_,?_⟩
  · rw [h,fr.home_card,Message.size]
  · intro i; rw [h,law,Message.decode]

theorem Free.carries (fr : d.Free) (n : Nat) : d.Carries d.reading n :=
  fr.store fr.scan n

/-- Two different records require different simulator states even if
all it has to reproduce is the one sequence of yes/no readings. -/
theorem capacity {view : State G → Nat → Prop} {n : Nat} (h : d.Carries view n) {X : Type*} [Fintype X]
    (encode : Script G → X) (external : X → Nat → Prop)
    (faithful : ∀ L : Script G, L.length = 5*n+2 → Live d.seed L →
      (run d.seed L).card = n+2 → ∀ i : Fin n,
        external (encode L) (2*i.val) ↔ view (run d.seed L) (2*i.val)) :
    2^n ≤ Fintype.card X := by
  choose L g using h
  let f (b : Message n) := encode (L b)
  have a (b : Message n) (i : Fin n) :
      external (f b) (2*i.val) ↔ b i = true := by
    obtain ⟨len,ok,size,read⟩ := g b
    exact (faithful (L b) len ok size i).trans (read i)
  have inj : Function.Injective f := by
    intro b c e
    funext i
    have bi := a b i
    rw [e,a c i] at bi
    exact Bool.eq_iff_iff.mpr bi.symm
  simpa [Message,Fintype.card_fun] using Fintype.card_le_of_injective f inj

/-- The order of two different writes need not be wired in. Both
orders are live and have exactly the same continuation state. -/
theorem Free.square (fr : d.Free) {P : Finset Nat} {i j k : Nat}
    (hi : i ∉ P) (hj : j ∉ P) (ne : i ≠ j) (a : i < k) (b : j < k) :
    let t := d.stage P k
    let x := (d.f (i+2),d.a)
    let y := (d.f (j+2),d.a)
    Live t [x,y] ∧ Live t [y,x] ∧ run t [x,y] = run t [y,x] := by
  intro t x y
  obtain ⟨p,e⟩ := fr.place P hi a
  obtain ⟨q,f⟩ := fr.place P hj b
  obtain ⟨r,g⟩ := fr.place (insert i P) (by simp [ne.symm,hj]) b
  obtain ⟨u,h⟩ := fr.place (insert j P) (by simp [ne,hi]) a
  simp only [t,x,y,Live,run,e,f,p,q,r,u,g,h,insert_comm i j P,and_self]

end Two
end Composite
