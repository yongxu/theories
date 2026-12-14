import Directions
import Mathlib.Data.Set.Finite.Lattice

/-! A finite number of independently writable registers per cell,
with finitely many neighbors each. If every direct dependence can
relay a bit in one step, an exactly round front in any plane is
impossible. No bound on the number of different programs is used. -/
namespace Relay
noncomputable section
open Set Radar
variable {G W O T : Type*} [AddCommGroup G] {S : Survey W (G × T) O} {L : Lab W}
  {P : G → T → Port S}

omit [AddCommGroup G] in
theorem one_link {i j : G × T} (h : S.Via L 1 i j) : i = j ∨ S.Direct L i j := by
  cases h with
  | wait p => cases p; exact .inl rfl
  | next p e => cases p; exact .inr e

structure Periodic (L : Lab W) (P : G → T → Port S) : Prop where
  sites : ∀ x i, (P x i).site = (x,i)
  explain : S.Explained L
  isolated : ∀ i, (P 0 i).isolated
  few : ∀ i, {z | S.Direct L (0,i) z}.Finite
  send : ∀ x i y j, S.Direct L (x,i) (y,j) → Delivers L 1 (P x i) (P y j)

def stepService (i : T) (z : G × T) : Service G T := ⟨i,z.2,z.1,1⟩

namespace Medium
variable (M : Medium L P) (E : Finset (Service G T))

theorem periodic_menu [Finite T] (h : Periodic L P) :
    ∃ A : Finset (Service G T), ∀ d i j,
      Delivers L 1 (P 0 i) (P d j) → stepService i (d,j) ∈ A := by
  classical
  let f := fun i => stepService i '' insert (0,i) {z | S.Direct L (0,i) z}
  have finite : (⋃ i, f i).Finite :=
    Set.finite_iUnion fun i => ((h.few i).insert _).image _
  refine ⟨finite.toFinset,fun d i j p => finite.mem_toFinset.mpr ?_⟩
  have q := p.via h.explain (h.isolated i)
  rw [h.sites,h.sites] at q
  exact mem_iUnion.mpr ⟨i,(d,j),Or.imp Eq.symm id (one_link q),rfl⟩

theorem follow_one {x y : G} {i j : T} {n : ℕ} (p : M.Chain E x i n)
    (edge : Delivers L 1 (P x i) (P y j))
    (menu : ∀ d u v, Delivers L 1 (P 0 u) (P d v) → stepService u (d,v) ∈ E) :
    M.Chain E y j (n+1) := by
  have t := M.translate edge (-x)
  rw [neg_add_cancel,add_comm (-x) y,← sub_eq_add_neg] at t
  have r := Chain.send (s := stepService i (y-x,j)) p (menu _ _ _ t) t
  change M.Chain E (x+(y-x)) j (n+1) at r
  rwa [add_comm x,sub_add_cancel] at r

theorem unwrap (h : Periodic L P)
    (menu : ∀ d u v, Delivers L 1 (P 0 u) (P d v) → stepService u (d,v) ∈ E)
    {n : ℕ} {z : G × T} (r : S.Via L n (0,M.ref) z) : M.Chain E z.1 z.2 n := by
  generalize q : ((0,M.ref) : G × T) = i at r
  induction r with
  | stay => rw [← q]; exact .start
  | wait _ ih => exact M.follow_one E (ih q) ((Delivers.stay _ _).mono (by decide)) menu
  | next _ p ih => exact M.follow_one E (ih q) (h.send _ _ _ _ p) menu

theorem periodic_sharp [Finite T] (h : Periodic L P) :
    ∃ A : Finset (Service G T), M.Sharp A := by
  obtain ⟨A,menu⟩ := periodic_menu h
  refine ⟨A,fun x ε pos => ?_⟩
  obtain ⟨n,p,b⟩ := (M.clock.boundary x _).mp le_rfl ε pos
  have u := (fastest (M.reach (n • x))).via h.explain (h.isolated _)
  rw [h.sites,h.sites] at u
  exact ⟨n,_,p,M.unwrap A h menu u,b⟩

theorem no_round_plane [Finite T] (h : Periodic L P) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (a : G →+ V) (g : Radar.Metric V)
    (full : Submodule.span ℝ (range a) = ⊤)
    (size : ∀ x, ‖a x‖ = M.clock.gauge.radar.time x)
    {x y : V} (xx : g.dot x x = 1) (yy : g.dot y y = 1) (xy : g.dot x y = 0) :
    False := by
  obtain ⟨A,sharp⟩ := M.periodic_sharp h
  obtain ⟨z,ε,pos,gap⟩ := M.slower (E := A) a g full size xx yy xy
  obtain ⟨n,k,p,t,b⟩ := sharp z ε pos
  exact (gap n k p t).not_ge b

end Medium
end
end Relay
