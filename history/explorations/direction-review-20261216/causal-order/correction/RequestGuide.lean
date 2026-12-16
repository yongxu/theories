import RequestWork

/-!
# RequestGuide: First-Message Senders Along a Recovery Cut Chain

Along a comparable family of cuts `cuts` crossing every required event in `Work H q k`
(representing a realized multi-step recovery trajectory rather than causal order itself):
- `Earlier H cuts e d` orders events by separation across `cuts`, giving a strict linear order
  on `Work H q k` that extends `H.net.prec`.
- `Mark H q k cuts route pre d` selects `q` (if novel at `pre`) or any work event `d` whose
  message is novel at every cut in `cuts` that has not yet seen `d`.
- Along any `Guide`, `Mark` collapses to `Novel` on the crossing step (`Guide.novel`), implies
  novelty at `H.origin q` (`Guide.fresh`), emits a message (`Guide.signal`), is injective on
  messages (`Guide.injective`), and selects a marked first sender in `Work H q k` for every
  new message seen at a cut (`Guide.first_sender`).
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Request

open Intrinsic.System

universe u

variable {S E M : Type u} {D : System S}

/-- A comparable chain of cuts starting at `H.origin q` that stays within `H.origin q` plus
`Work H q k` and crosses every required work event by an exact single-event step. -/
structure Guide (H : Presentation D E) (q k : E) (cuts : S → Prop) : Prop where
  first : cuts (H.origin q)
  comparable : ∀ {x y}, cuts x → cuts y → D.Reach x y ∨ D.Reach y x
  initial : ∀ {x}, cuts x → D.Reach (H.origin q) x
  extra : ∀ {x d}, cuts x → H.seen x d → H.seen (H.origin q) d ∨ Work H q k d
  crosses : ∀ {d}, Work H q k d → ∃ x y, cuts x ∧ cuts y ∧ AddsOne H d x y

/-- Event `e` appears strictly before `d` along `cuts`. -/
def Earlier (H : Presentation D E) (cuts : S → Prop) (e d : E) : Prop :=
  ∃ x, cuts x ∧ H.seen x e ∧ ¬H.seen x d

/-- Candidate notification events along `cuts`: `q` if novel at `pre`, or a work event whose
message is novel at every cut not yet containing it. -/
def Mark (H : Presentation D E) (q k : E) (cuts : S → Prop) (route : E → Option M)
    (pre : S) (d : E) : Prop :=
  (d = q ∧ Novel H route pre d) ∨
  (Work H q k d ∧ ∀ x, cuts x → ¬H.seen x d → Novel H route x d)

variable {H : Presentation D E} {q k e d : E} {cuts : S → Prop} {route : E → Option M} {pre x y : S}

private theorem novel_ne_of_seen {z : S} {a b : E} {m : M}
    (hnov : Novel H route z b) (hza : H.seen z a)
    (ra : route a = some m) (rb : route b = some m) : False := by
  rcases hnov with ⟨m', hrm', hfresh⟩
  exact hfresh a hza (ra.trans (rb.symm.trans hrm'))

/-- `Earlier` is irreflexive. -/
theorem Earlier.irrefl (H : Presentation D E) (cuts : S → Prop) (d : E) :
    ¬Earlier H cuts d d := by
  rintro ⟨z, _, hzd, hnzd⟩
  exact hnzd hzd

/-- `Earlier` is transitive along any `Guide`. -/
theorem Guide.trans (g : Guide H q k cuts) {a b c : E}
    (h : Earlier H cuts a b) (l : Earlier H cuts b c) : Earlier H cuts a c := by
  rcases h with ⟨u, cu, hua, hnub⟩
  rcases l with ⟨v, cv, hvb, hnvc⟩
  rcases g.comparable cu cv with huv | hvu
  · exact ⟨v, cv, (H.reach_iff u v).mp huv a hua, hnvc⟩
  · exact False.elim (hnub ((H.reach_iff v u).mp hvu b hvb))

/-- Along a `Guide`, `Earlier` extends strict causal precedence on `Work H q k`. -/
theorem Guide.extendsPast (g : Guide H q k cuts) (we : Work H q k e) (wd : Work H q k d)
    (h : H.net.prec e d) : Earlier H cuts e d := by
  rcases we with ⟨_, _⟩
  rcases g.crosses wd with ⟨u, _, cu, _, ad⟩
  exact ⟨u, cu, ad.ready.2 e h, ad.2.1⟩

/-- Any two distinct work events are ordered by `Earlier` along a `Guide`. -/
theorem Guide.linear (g : Guide H q k cuts) (we : Work H q k e) (wd : Work H q k d)
    (ne : e ≠ d) : Earlier H cuts e d ∨ Earlier H cuts d e := by
  rcases g.crosses we with ⟨u₁, v₁, cu₁, cv₁, ae⟩
  rcases g.crosses wd with ⟨u₂, v₂, cu₂, cv₂, ad⟩
  rcases g.comparable cv₁ cv₂ with h12 | h21
  · have hv₂e : H.seen v₂ e := (H.reach_iff v₁ v₂).mp h12 e ae.2.2
    have hu₂e : H.seen u₂ e := ((ad.seen e).mp hv₂e).resolve_right ne
    exact Or.inl ⟨u₂, cu₂, hu₂e, ad.2.1⟩
  · have hv₁d : H.seen v₁ d := (H.reach_iff v₂ v₁).mp h21 d ad.2.2
    have hu₁d : H.seen u₁ d := ((ae.seen d).mp hv₁d).resolve_right ne.symm
    exact Or.inr ⟨u₁, cu₁, hu₁d, ae.2.1⟩

/-- On a crossing step `x → y` for a work event `d`, `Mark` reduces to `Novel` at `x`. -/
theorem Guide.novel (g : Guide H q k cuts) (wd : Work H q k d)
    (cx : cuts x) (cy : cuts y) (a : AddsOne H d x y) :
    Mark H q k cuts route pre d ↔ Novel H route x d := by
  constructor
  · rintro (⟨hdq, _⟩ | ⟨_, hnov⟩)
    · rw [hdq] at wd
      exact False.elim (wd.2 (H.seen_origin_self q))
    · exact hnov x cx a.2.1
  · intro hnov
    rcases hnov with ⟨m, hrm, hfresh⟩
    refine Or.inr ⟨wd, fun z cz hnzd => ⟨m, hrm, fun f hzf => ?_⟩⟩
    rcases g.comparable cz cy with hzy | hyz
    · rcases (a.seen f).mp ((H.reach_iff z y).mp hzy f hzf) with hxf | rfl
      · exact hfresh f hxf
      · exact False.elim (hnzd hzf)
    · exact False.elim (hnzd ((H.reach_iff y z).mp hyz d a.2.2))

/-- Every marked work event is novel already at `H.origin q`. -/
theorem Guide.fresh (g : Guide H q k cuts) (wd : Work H q k d)
    (m : Mark H q k cuts route pre d) : Novel H route (H.origin q) d := by
  rcases m with ⟨hdq, _⟩ | ⟨_, hnov⟩
  · rw [hdq] at wd
    exact False.elim (wd.2 (H.seen_origin_self q))
  · exact hnov (H.origin q) g.first wd.2

/-- Marked events along a `Guide` route distinct messages. -/
theorem Guide.injective (g : Guide H q k cuts) {m : M}
    (me : Mark H q k cuts route pre e) (md : Mark H q k cuts route pre d)
    (re : route e = some m) (rd : route d = some m) : e = d := by
  rcases me with ⟨heq, _⟩ | ⟨we, hnove⟩
  · rcases md with ⟨hdq, _⟩ | ⟨wd, hnovd⟩
    · exact heq.trans hdq.symm
    · have hqe : H.seen (H.origin q) e := by rw [heq]; exact H.seen_origin_self q
      exact False.elim (novel_ne_of_seen (hnovd (H.origin q) g.first wd.2) hqe re rd)
  · rcases md with ⟨hdq, _⟩ | ⟨wd, hnovd⟩
    · have hqd : H.seen (H.origin q) d := by rw [hdq]; exact H.seen_origin_self q
      exact False.elim (novel_ne_of_seen (hnove (H.origin q) g.first we.2) hqd rd re)
    · apply Classical.byContradiction
      intro hne
      rcases g.linear we wd hne with ⟨z, cz, hze, hnzd⟩ | ⟨z, cz, hzd, hnze⟩
      · exact novel_ne_of_seen (hnovd z cz hnzd) hze re rd
      · exact novel_ne_of_seen (hnove z cz hnze) hzd rd re

/-- Every marked event along a `Guide` emits some routed message. -/
theorem Guide.signal (g : Guide H q k cuts) (md : Mark H q k cuts route pre d) :
    ∃ m, route d = some m := by
  rcases md with ⟨_, hnov⟩ | ⟨wd, hnov⟩
  · rcases hnov with ⟨m, hrm, _⟩
    exact ⟨m, hrm⟩
  · rcases hnov (H.origin q) g.first wd.2 with ⟨m, hrm, _⟩
    exact ⟨m, hrm⟩

/-- Every message seen at a cut `x` and absent at `H.origin q` has a marked first sender
in `Work H q k` already seen at `x`. -/
theorem Guide.first_sender (g : Guide H q k cuts) (cx : cuts x) {m : M}
    (known : ∃ d, H.seen x d ∧ route d = some m)
    (newMsg : ∀ d, H.seen (H.origin q) d → route d ≠ some m) (base : S) :
    ∃ d, Work H q k d ∧ H.seen x d ∧ route d = some m ∧ Mark H q k cuts route base d := by
  have hfin : FinitePred (fun e => H.seen x e ∧ route e = some m) :=
    (H.finite x).subset fun _ he => he.1
  rcases hfin.exists_minimal (Earlier H cuts) known
      (Earlier.irrefl H cuts) (fun h l => g.trans h l) with
    ⟨d, ⟨hxd, hrd⟩, hmin⟩
  have wd : Work H q k d :=
    (g.extra cx hxd).resolve_left fun hqd => newMsg d hqd hrd
  refine ⟨d, wd, hxd, hrd, Or.inr ⟨wd, fun z cz hnzd => ⟨m, hrd, fun e hze hre => ?_⟩⟩⟩
  rcases g.comparable cz cx with hzx | hxz
  · exact hmin e ⟨(H.reach_iff z x).mp hzx e hze, hre⟩ ⟨z, cz, hze, hnzd⟩
  · exact hnzd ((H.reach_iff x z).mp hxz d hxd)

end Intrinsic.Repair.Receipt.Request
