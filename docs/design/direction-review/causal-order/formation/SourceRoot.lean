import FixedDiagram

/-!
# SourceRoot: Rootedness and Source Identification under Root-Preserving Morphisms

Given a fixed rooted open diagram `E : Diagram (OpenPorts P) N` with at least one open input
(`∃ n, E.op n = none`), splicing any rooted upstream diagram `U` into `E` yields a rooted
closed diagram (`rooted_splice`, instantiated at `treeCopy x` as `rooted_fed`).

Moreover, under any diagram's canonical incidence law `D.incidence`, at most one formation
tree can be built at any node `n` (`tree_unique_at_node`), without assuming well-foundedness
or an unfolding of `D`. Consequently, on any open diagram `E` having at least one reachable
open input (`∃ n p, E.At n p ∧ E.op n = none`), any root-preserving wiring morphism
`(E.fed y).MapsRoot (E.fed x)` fixes every `E`-reachable node along `attach`, hence sends
the upstream root `.inl (treeCopy y).2.root` to `.inl (treeCopy x).2.root`; evaluating both
upstream copies under `(E.fed x).incidence` and applying `tree_unique_at_node` recovers
`x = y` (`eq_of_fed_mapsRoot`).
-/

set_option autoImplicit false

namespace Intrinsic.Formation.Diagram

universe u

variable {S M N : Type u} {P : S → Type u}

private theorem openPort_internalSrc (E : Diagram (OpenPorts P) N) (n : N)
    (i : OpenPorts P (E.op n)) :
    ∃ (a : S) (ha : E.op n = some a) (k : P a), internalSrc E ha k = E.src n i := by
  have aux : ∀ (o : Option S) (h : E.op n = o) (j : OpenPorts P o),
      ∃ (a : S) (ha : E.op n = some a) (k : P a),
        internalSrc E ha k = E.src n (cast (congrArg (OpenPorts P) h.symm) j) := by
    intro o h j
    cases o with
    | none => exact PEmpty.elim j
    | some a => exact ⟨a, h, j, rfl⟩
  exact aux (E.op n) rfl i

private theorem rooted_splice (U : Diagram P M) (E : Diagram (OpenPorts P) N)
    (hU : U.Rooted) (hE : E.Rooted) (ho : ∃ n, E.op n = none) :
    (U.splice E).Rooted := by
  have hattach : ∀ {n : N} {p : Addr (OpenPorts P)}, E.At n p →
      ∃ q, (U.splice E).At (U.attach E n) q := by
    intro n p h
    induction h with
    | root =>
      exact ⟨[], At.root⟩
    | @down m _ _ i ih =>
      rcases ih with ⟨q, hq⟩
      rcases openPort_internalSrc E m i with ⟨a, ha, k, hk⟩
      have hqm : (U.splice E).At (.inr ⟨a, ⟨m, ha⟩⟩) q := by
        rw [U.attach_some E ha] at hq
        exact hq
      have hstep : (U.splice E).At (U.attach E (internalSrc E ha k)) (⟨a, k⟩ :: q) :=
        hqm.down k
      rw [hk] at hstep
      exact ⟨⟨a, k⟩ :: q, hstep⟩
  have hUroot : ∃ q, (U.splice E).At (.inl U.root) q := by
    rcases ho with ⟨n₀, hn₀⟩
    rcases hE n₀ with ⟨p₀, hp₀⟩
    rcases hattach hp₀ with ⟨q₀, hq₀⟩
    rw [U.attach_none E hn₀] at hq₀
    exact ⟨q₀, hq₀⟩
  have hinl : ∀ {m : M} {p : Addr P}, U.At m p → ∃ q, (U.splice E).At (.inl m) q := by
    intro m p h
    induction h with
    | root => exact hUroot
    | @down m' _ _ i ih =>
      rcases ih with ⟨q, hq⟩
      exact ⟨⟨U.op m', i⟩ :: q, hq.down i⟩
  intro w
  cases w with
  | inl m =>
    rcases hU m with ⟨p, hp⟩
    exact hinl hp
  | inr b =>
    rcases b with ⟨a, ⟨n, ha⟩⟩
    rcases hE n with ⟨p, hp⟩
    rcases hattach hp with ⟨q, hq⟩
    rw [U.attach_some E ha] at hq
    exact ⟨q, hq⟩

/-- Splicing `treeCopy x` into a rooted open diagram `E` that has at least one open input
preserves rootedness. -/
theorem rooted_fed (E : Diagram (OpenPorts P) N) (hr : E.Rooted) (ho : ∃ n, E.op n = none)
    (x : Tree P) : (E.fed x).Rooted :=
  rooted_splice (treeCopy x).2 E (treeCopy_spec x).1 hr ho

private theorem splice_mapsRoot_attach {M₁ M₂ : Type u} (U₁ : Diagram P M₁) (U₂ : Diagram P M₂)
    (E : Diagram (OpenPorts P) N)
    {f : Sum M₁ (Body E) → Sum M₂ (Body E)}
    (hf : (U₁.splice E).Runs (U₂.splice E).incidence f)
    (hfr : f (U₁.splice E).root = (U₂.splice E).root)
    {n : N} {p : Addr (OpenPorts P)} (hat : E.At n p) :
    f (U₁.attach E n) = U₂.attach E n := by
  induction hat with
  | root => exact hfr
  | @down m _ _ i ih =>
    rcases openPort_internalSrc E m i with ⟨a, ha, k, hk⟩
    rw [← hk]
    have hfm : f (.inr ⟨a, ⟨m, ha⟩⟩) = .inr ⟨a, ⟨m, ha⟩⟩ :=
      (congrArg f (U₁.attach_some E ha).symm).trans (ih.trans (U₂.attach_some E ha))
    have hinc :
        (⟨a, fun j => f (U₁.attach E (internalSrc E ha j))⟩ : Σ c, P c → Sum M₂ (Body E)) =
        ⟨(U₂.splice E).op (f (.inr ⟨a, ⟨m, ha⟩⟩)), (U₂.splice E).src (f (.inr ⟨a, ⟨m, ha⟩⟩))⟩ :=
      hf (.inr ⟨a, ⟨m, ha⟩⟩)
    have hsig :
        (⟨a, fun j => f (U₁.attach E (internalSrc E ha j))⟩ : Σ c, P c → Sum M₂ (Body E)) =
        ⟨a, fun j => U₂.attach E (internalSrc E ha j)⟩ :=
      hinc.trans
        (congrArg
          (fun w : Sum M₂ (Body E) =>
            (⟨(U₂.splice E).op w, (U₂.splice E).src w⟩ : Σ c, P c → Sum M₂ (Body E)))
          hfm)
    have hfun :
        (fun j => f (U₁.attach E (internalSrc E ha j))) =
        (fun j => U₂.attach E (internalSrc E ha j)) :=
      eq_of_heq (Sigma.mk.inj hsig).2
    exact congrFun hfun k

/-- Under a diagram's own incidence law `D.incidence`, at most one formation tree
can be built at any node `n` (without assuming well-foundedness or an unfolding of `D`). -/
theorem tree_unique_at_node (D : Diagram P N) {t s : Tree P} {n : N}
    (ht : Builds D.incidence t n) (hs : Builds D.incidence s n) : t = s := by
  induction t generalizing s n with
  | node a f ih =>
    cases s with
    | node b g =>
      rw [Builds] at ht hs
      rcases ht with ⟨u, hu, hkids_t⟩
      rcases hs with ⟨v, hv, hkids_s⟩
      have hu' : (⟨a, u⟩ : Σ c, P c → N) = ⟨D.op n, D.src n⟩ := hu
      have hv' : (⟨b, v⟩ : Σ c, P c → N) = ⟨D.op n, D.src n⟩ := hv
      rcases Sigma.mk.inj (hu'.trans hv'.symm) with ⟨hab, huv⟩
      cases hab
      have hu_eq : u = v := eq_of_heq huv
      rw [hu_eq] at hkids_t
      exact congrArg (Tree.node a) (funext fun i => ih i (hkids_t i) (hkids_s i))

/-- On any open diagram `E` with at least one reachable open input
(`∃ n p, E.At n p ∧ E.op n = none`), a root-preserving wiring homomorphism
`(E.fed y).MapsRoot (E.fed x)` identifies the upstream trees `x = y`
(without assuming well-foundedness of `E.Earlier` or full rootedness of `E`). -/
theorem eq_of_fed_mapsRoot (E : Diagram (OpenPorts P) N)
    (hopen : ∃ n p, E.At n p ∧ E.op n = none) {x y : Tree P}
    (h : (E.fed y).MapsRoot (E.fed x)) : x = y := by
  rcases h with ⟨f, hf, hfr⟩
  rcases hopen with ⟨n₀, p₀, hp₀, hn₀⟩
  have hfat : f ((treeCopy y).2.attach E n₀) = (treeCopy x).2.attach E n₀ :=
    splice_mapsRoot_attach (treeCopy y).2 (treeCopy x).2 E hf hfr hp₀
  have hfroot : f (.inl (treeCopy y).2.root) = .inl (treeCopy x).2.root :=
    (congrArg f ((treeCopy y).2.attach_none E hn₀).symm).trans
      (hfat.trans ((treeCopy x).2.attach_none E hn₀))
  let R : Law P (E.FedNodes x) := (E.fed x).incidence
  have hg : (E.fed x).Runs R (fun w => w) := fun _ => rfl
  have hgy : (E.fed y).Runs R f := hf
  have hgxU : (treeCopy x).2.Runs R (fun m => .inl m) :=
    (((treeCopy x).2.runs_splice_iff E R (fun w => w)).mp hg).1
  have hgyU : (treeCopy y).2.Runs R (fun m => f (.inl m)) :=
    (((treeCopy y).2.runs_splice_iff E R f).mp hgy).1
  have hbx : Builds R x (.inl (treeCopy x).2.root) :=
    ((treeCopy_spec x).2.2.2 (E.FedNodes x) R (.inl (treeCopy x).2.root)).mp
      ⟨fun m => .inl m, hgxU, rfl⟩
  have hby : Builds R y (f (.inl (treeCopy y).2.root)) :=
    ((treeCopy_spec y).2.2.2 (E.FedNodes x) R (f (.inl (treeCopy y).2.root))).mp
      ⟨fun m => f (.inl m), hgyU, rfl⟩
  rw [hfroot] at hby
  exact tree_unique_at_node (E.fed x) hbx hby

end Intrinsic.Formation.Diagram
