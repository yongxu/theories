import ScheduleBoundary

/-!
# Binary evidence bounds for arbitrary products and for a finite pool

Restrict a successful separating test to at most one constituent per
rival. Then use the protocol-independent binary evidence theorem.
-/
set_option autoImplicit false
namespace BinaryWidth

open ChoiceTests BinaryEvidence DisjointAssembly DisjointContext ScheduleChoice
  EvidenceClosure SmallCover
universe v
variable {α : Type} {X : Type v} {k : Nat} {ms ns : List Nat}

private theorem chooseFew {U : X → Prop} (xs : List α) (need : X → Prop)
    (meets : X → α → Prop) (few : Small k U)
    (hit : ∀ y, U y → need y → ∃ a, a ∈ xs ∧ meets y a) :
    ∃ zs : List α, zs ⊆ xs ∧ zs.Nodup ∧ zs.length ≤ k ∧
      ∀ y, U y → need y → ∃ a, a ∈ zs ∧ meets y a := by
  obtain ⟨ys,le,seen⟩ := few
  suffices ∀ us : List X, ∃ zs : List α, zs ⊆ xs ∧ zs.Nodup ∧ zs.length ≤ us.length ∧
      ∀ y ∈ us, U y → need y → ∃ a, a ∈ zs ∧ meets y a by
    obtain ⟨zs,sub,nd,len,h⟩ := this ys
    exact ⟨zs,sub,nd,Nat.le_trans len le,fun y m => h y (seen y m) m⟩
  intro us
  induction us with
  | nil => exact ⟨[],List.nil_subset _,List.nodup_nil,Nat.le_refl _,
      fun _ h => (List.not_mem_nil h).elim⟩
  | cons y us ih =>
    obtain ⟨zs,sub,nd,len,h⟩ := ih
    by_cases extra : ∃ a, a ∈ xs ∧ meets y a ∧ a ∉ zs
    · obtain ⟨a,m,v,n⟩ := extra
      refine ⟨a :: zs,List.cons_subset.mpr ⟨m,sub⟩,List.nodup_cons.mpr ⟨n,nd⟩,
        Nat.succ_le_succ len,?_⟩
      intro z u mz nz
      rcases List.mem_cons.mp u with rfl | mem
      · exact ⟨a,.head _,v⟩
      · obtain ⟨b,mb,p⟩ := h _ mem mz nz
        exact ⟨b,.tail _ mb,p⟩
    · refine ⟨zs,sub,nd,Nat.le.step len,?_⟩
      intro z u mz nz
      rcases List.mem_cons.mp u with rfl | mem
      · obtain ⟨a,m,v⟩ := hit _ mz nz
        exact ⟨a,Classical.byContradiction fun absent => extra ⟨a,m,v,absent⟩,v⟩
      · exact h _ mem mz nz

theorem shrink {s : X → Term α} {U : X → Prop} {x : X} {m : Nat}
    (few : Small k U) (found : Strikes s U x m) :
    Strikes s U x (min k m) := by
  obtain ⟨px,xs,_,len,away,hit⟩ := found
  obtain ⟨zs,sub,unique,le,strike⟩ := chooseFew xs
    (fun y => Intrinsic.Formation.Possible law (s y)) (fun y a => a ∈ leaves (s y)) few hit
  exact ⟨px,zs,unique,Nat.le_min.mpr ⟨le,Nat.le_trans (count unique sub) len⟩,
    fun a m => away a (sub m),strike⟩

theorem limit {s : X → Term α} {H : Concern.History X}
    (bound : min k (capacity ms) ≤ capacity ns) (bin : Binary H) (few : Small k H) :
    Accounts (can ms s) H → Accounts (can ns s) H := by
  refine SmallCover.transfer ?_ bin few
  intro U _ size x cov
  apply Classical.byContradiction
  intro out
  obtain ⟨p,xs,n,l,d,meet⟩ := shrink size (strikesIff.mp out)
  exact strikesIff.mpr ⟨p,xs,n,Nat.le_trans l bound,d,meet⟩ cov

/-- A live input already uses at least one constituent. On a finite
source type even composite probes cannot exploit the last slot. -/
theorem finiteTransfer (pool : List α) (all : ∀ a, a ∈ pool)
    (le : min (pool.length-1) (capacity ms) ≤ capacity ns)
    {X : Type v} (s : X → Term α) (H : Concern.History X) :
    Accounts (can ms s) H → Accounts (can ns s) H := by
  refine ChoiceTests.allIff.mpr ?_ H
  rintro x c ⟨p,ok⟩ _
  have good := (works c _).mp ok
  have total := count (ys := pool) good fun {a} _ => all a
  rw [List.length_append] at total
  have pos := nonempty (s x)
  have size := bound p
  obtain ⟨d,pd,eq⟩ := pack (ns := ns) (List.nodup_append.mp good).2.1 (by omega)
  refine ⟨d,⟨pd,(works d _).mpr (by rw [eq]; exact good)⟩,?_⟩
  intro z h
  have success := (works d _).mp h.2
  rw [eq] at success
  exact ⟨p,(works c _).mpr success⟩


theorem witness {a : α} {xs : List α} (avoid : a ∉ xs) (nd : xs.Nodup)
    (len : xs.length = capacity ns + 1) (space : capacity ns < min k (capacity ms)) :
    ∃ H : Concern.History α, Binary H ∧ Small k H ∧
      Accounts (can ms seed) H ∧ ¬ Accounts (can ns seed) H := by
  obtain ⟨b,mb⟩ := List.exists_mem_of_ne_nil (l := xs)
    (by intro empty; rw [empty,List.length_nil] at len; omega)
  let U := fun z => z ∈ xs
  obtain ⟨bin,few⟩ := rows (x := a) (U := U) mb ((smallList nd).mpr (by omega : xs.length ≤ k))
  have read (r : List Nat) : Accounts (can r seed) (star U b a) ↔ xs.length ≤ capacity r := by
    rw [starIff mb,ScheduleChoice.strikesIff,SeedHistory.seedIff,and_iff_right avoid]
    exact smallList nd
  exact ⟨_,bin,few,(read _).mpr (by omega),fun h => by have := (read _).mp h; omega⟩

/-- With enough sources, a capacity of c cannot be distinguished
from a larger one by c binary observations. At c+1 there is a test. -/
theorem exactLimit :
    (∀ H : Concern.History Nat, Binary H → Small k H →
      Accounts (can ms seed) H → Accounts (can ns seed) H) ↔
    min k (capacity ms) ≤ capacity ns := by
  constructor
  · intro send
    apply Nat.le_of_not_lt
    intro small
    have ne : capacity ns + 1 ∉ List.range (capacity ns + 1) := by simp
    obtain ⟨_,b,n,m,out⟩ := witness ne List.nodup_range List.length_range small
    exact out (send _ b n m)
  · exact fun h _ => limit h

/-- A fixed product catalogue can require less. Uniformly over
all catalogues, however, the following guarantee cannot be improved. -/
theorem jointTransfer (pool : List α) (all : ∀ a, a ∈ pool)
    (le : min (pool.length - 1) (min k (capacity ms)) ≤ capacity ns)
    {s : X → Term α} {H : Concern.History X} (bin : Binary H) (few : Small k H) :
    Accounts (can ms s) H → Accounts (can ns s) H := by
  by_cases enough : min k (capacity ms) ≤ capacity ns
  · exact limit enough bin few
  · exact finiteTransfer pool all (by omega) _ H

/-- Joint sharp bound with both a finite source pool and a limited
number of binary records. Necessity already uses individual sources. -/
theorem jointIff (pool : List α) (nd : pool.Nodup) (all : ∀ a, a ∈ pool) :
    (∀ H : Concern.History α, Binary H → Small k H →
      Accounts (can ms seed) H → Accounts (can ns seed) H) ↔
    min (pool.length - 1) (min k (capacity ms)) ≤ capacity ns := by
  constructor
  · intro send
    apply Nat.le_of_not_lt
    intro lt
    cases pool with
    | nil => simp at lt
    | cons a xs =>
      obtain ⟨absent,unique⟩ := List.nodup_cons.mp nd
      rw [List.length_cons] at lt
      have sub : (xs.take (capacity ns + 1)).Sublist xs := List.take_sublist _ _
      obtain ⟨H,b,f,m,out⟩ := witness (a := a) (k := k) (ns := ns) (ms := ms)
        (fun h => absent (sub.subset h)) (unique.sublist sub)
        (by rw [List.length_take]; omega) (by omega)
      exact out (send H b f m)
  · exact fun le _ bin few => jointTransfer pool all le bin few

theorem finiteIff (pool : List α) (nd : pool.Nodup) (all : ∀ a, a ∈ pool) :
    (∀ H : Concern.History α, Accounts (can ms seed) H → Accounts (can ns seed) H) ↔
      min (pool.length-1) (capacity ms) ≤ capacity ns := by
  constructor
  · intro send
    have h := (jointIff (k := capacity ms) (ms := ms) (ns := ns) pool nd all).mp
      (fun H _ _ => send H)
    simpa only [Nat.min_self] using h
  · exact fun le => finiteTransfer pool all le seed

theorem allProductsIff (pool : List α) (nd : pool.Nodup) (all : ∀ a, a ∈ pool) :
    (∀ (Y : Type) (s : Y → Term α) (H : Concern.History Y), Binary H → Small k H →
      Accounts (can ms s) H → Accounts (can ns s) H) ↔
    min (pool.length - 1) (min k (capacity ms)) ≤ capacity ns :=
  ⟨fun h => (jointIff pool nd all).mp (h α seed),fun le _ _ _ => jointTransfer pool all le⟩

#print axioms shrink
#print axioms limit
#print axioms finiteTransfer
#print axioms witness
#print axioms exactLimit
#print axioms jointTransfer
#print axioms jointIff
#print axioms finiteIff
#print axioms allProductsIff

end BinaryWidth
