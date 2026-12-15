import UseFirstWorkingContact

/-! If the first pair cannot safely test both stocks, the second must test at least one. As it then involves the target, it misses on every stock still lacking the target. The last pair has to make the target for everyone. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.TwoWorlds
open Several Roles
variable {a b c d : G} {r u v : Plan G} {T : State G → Prop}

def probes (s : State G) (z : G) :=
  let t := insert z s
  (t ×ˢ t).filter fun p =>
    ¬enabled s p.1 p.2 ∧ enabled t p.1 p.2 ∧ p.1*p.2 ∉ s

def makers (s : State G) (z : G) :=
  (s ×ˢ s).filter fun p => enabled s p.1 p.2 ∧ p.1*p.2 = z

theorem tests : (x,y) ∈ probes s z ↔ commonTest s z x y :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr
    ⟨mem_product.mpr ⟨h.2.1.1,h.2.1.2.1⟩,h⟩⟩

theorem creates : (a,b) ∈ makers s z ↔ makes s z a b :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr
    ⟨mem_product.mpr ⟨h.1.1,h.1.2.1⟩,h⟩⟩

theorem cannotMake (out : z ∉ t) (test : commonTest s z a b) : ¬enabled t a b := by
  obtain ⟨off,⟨aa,bb,ne⟩,_⟩ := test
  intro on
  exact off ⟨(mem_insert.mp aa).resolve_left (fun e => out (e ▸ on.1)),
    (mem_insert.mp bb).resolve_left (fun e => out (e ▸ on.2.1)),ne⟩

theorem shared (missS : z ∉ s) (missT : z ∉ t) (one : exactBoth s z 3 p)
    (two : exactBoth t z 3 p) :
    ¬Disjoint (probes s z) (probes t z) ∨ ¬Disjoint (makers s z) (makers t z) := by
  obtain ⟨sx,sm,sh⟩ := required missS one
  obtain ⟨tx,tm,th⟩ := required missT two
  rcases sh with hitS|⟨_,testS⟩
  · rcases th with hitT|⟨_,testT⟩
    · exact .inl fun apart => disjoint_left.mp apart (tests.mpr ⟨sx,hitS⟩) (tests.mpr ⟨tx,hitT⟩)
    have left := (sm.resolve_left (fun yes => cannotMake missS testT yes.1)).2
    have right := (tm.resolve_left (fun yes => testT.1 yes.1)).2
    exact .inr fun apart => disjoint_left.mp apart (creates.mpr left) (creates.mpr right)
  have left := (sm.resolve_left (fun yes => testS.1 yes.1)).2
  have right := (tm.resolve_left (fun yes => cannotMake missT testS yes.1)).2
  exact .inr fun apart => disjoint_left.mp apart (creates.mpr left) (creates.mpr right)

end Handoff.TwoWorlds

end JointDecision.Attempts.Futures
