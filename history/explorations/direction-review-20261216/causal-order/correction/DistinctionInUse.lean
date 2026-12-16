import HeightAndMessages
import FiniteStage
import Prevention

/-!
# DistinctionInUse: Static Screening from Anonymous View Distinctions

Tests whether an anonymous message-passing distinction `I.view e ≠ I.view f` between equal-height
events can be realized as a static screening / separation rule over `Lower H e`: all events
strictly below `height H e` are free, `g` is a strict predecessor state of `q`, both safety
predicates are `True`, `e` strictly follows `q`, and `f` may be causally unrelated. A witnessing
rule satisfies `Revisable` (reaching `g` while keeping `q` available, then reaching `H.origin e`
after `q`) and `Prevents` (excluding `H.origin f` from the root; no previously granted permission
is revoked):

- `Lower H e d`: event `d` has causal height strictly below `height H e`.
- `Screens I q g e f`: existence of an anonymous `I`-rule over `Lower H e` satisfying `Revisable`
  from `g` to `H.origin e` on `q` (with trivial safety predicates) and `Prevents` for `H.origin f`.
- `FiniteLayers H`: every causal-height initial segment `{d | height H d ≤ n}` is finite.
- `separates_layer_iff`: `Separates` on `Lower H e` is equivalent to `I.view e ≠ I.view f`.
- `screens_iff`: `Screens I q g e f` reduces to `Checks`, `Retains`, and `I.view e ≠ I.view f`
  for `PairPermit`.
- `screens_of_full_iff`: under `IncludesCovers I`, `H.Full`, and `FiniteLayers H`, `Checks` and
  `Retains` hold automatically, so `Screens I q g e f ↔ I.view e ≠ I.view f`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S}

/-- Events strictly below the causal height of `e`. -/
def Lower (H : Presentation D E) (e d : E) : Prop :=
  height H d < height H e

/-- Existence of a static anonymous `I`-rule over `Lower H e` that satisfies `Revisable` from `g`
to `H.origin e` on `q` (with both safety predicates `True`) and screens out `H.origin f` from the
root (no previously granted permission is revoked). -/
def Screens {H : Presentation D E} (I : Feed H) (q : E) (g : S) (e f : E) : Prop :=
  ∃ b, Anonymous I (Lower H e) b ∧
    Revisable H q g (H.origin e) (fun _ => True) (fun _ => True) b ∧
    Prevents H q b (fun t => t = H.origin f)

/-- Every causal-height initial segment `{d | height H d ≤ n}` is finite. -/
def FiniteLayers (H : Presentation D E) : Prop :=
  ∀ n : Nat, FinitePred (fun d => height H d ≤ n)

section

variable {H : Presentation D E} {I : Feed H} {q e f : E} {g : S}

private theorem reach_origin_of_prec {a b : E} (h : H.net.prec a b) :
    D.Reach (H.origin a) (H.origin b) :=
  (H.seen_iff_reach_origin (H.origin b) a).mp ((H.seen_origin_iff b a).mpr (Or.inr h))

private theorem outcomes_seen_origin (ha : AddsOne H q g (H.origin q)) (hp : H.net.prec q e)
    {w : S} (hw : Outcomes H q g (H.origin e) w) {d : E} (hd : H.seen w d) :
    H.seen (H.origin e) d := by
  have hqe : D.Reach (H.origin q) (H.origin e) := reach_origin_of_prec hp
  have hwe : D.Reach w (H.origin e) := by
    rcases hw with rfl | rfl | rfl
    · exact (Reach.ofStep ha.1).trans hqe
    · exact hqe
    · exact Reach.refl (H.origin e)
  exact (H.reach_iff w (H.origin e)).mp hwe d hd

private theorem eq_of_seen_origin_not_lower {x d : E} (heq : height H e = height H x)
    (hd : H.seen (H.origin x) d) (hnl : ¬ Lower H e d) : d = x := by
  rcases (H.seen_origin_iff x d).mp hd with rfl | hdx
  · rfl
  · have hlt : height H d < height H x := height_lt hdx
    rw [← heq] at hlt
    exact False.elim (hnl hlt)

private theorem not_reach_origin_of_prec_height (hp : H.net.prec q e)
    (heq : height H e = height H f) : ¬ D.Reach (H.origin f) (H.origin q) := by
  intro hfq
  have hlt : height H q < height H f := by
    rw [← heq]
    exact height_lt hp
  rcases (H.seen_origin_iff q f).mp ((H.seen_iff_reach_origin (H.origin q) f).mpr hfq) with
      rfl | hprec
  · exact Nat.lt_irrefl _ hlt
  · exact Nat.lt_irrefl _ (Nat.lt_trans (height_lt hprec) hlt)

/-- On the free layer `Lower H e`, `H.origin f` is separated from `Outcomes H q g (H.origin e)`
iff `e` and `f` have distinct anonymous-feed views. -/
theorem separates_layer_iff (ha : AddsOne H q g (H.origin q))
    (hp : H.net.prec q e) (heq : height H e = height H f) :
    Separates I.channel (Lower H e) q g (H.origin e) (H.origin f) ↔ I.view e ≠ I.view f := by
  constructor
  · rintro ⟨d, hfd, hnld, hne⟩
    rcases eq_of_seen_origin_not_lower heq hfd hnld with rfl
    exact hne (H.origin e) (Or.inr (Or.inr rfl)) e (H.seen_origin_self e)
      (Nat.lt_irrefl (height H e))
  · intro hne
    refine ⟨f, H.seen_origin_self f, ?_, ?_⟩
    · intro hlt
      change height H f < height H e at hlt
      rw [heq] at hlt
      exact Nat.lt_irrefl (height H f) hlt
    · intro w hw c hwc hnlc
      rcases eq_of_seen_origin_not_lower rfl (outcomes_seen_origin ha hp hw hwc) hnlc with rfl
      exact hne

/-- Exact characterization of `Screens I q g e f` via `PairPermit` side conditions and
anonymous view separation between `e` and `f`. -/
theorem screens_iff (ha : AddsOne H q g (H.origin q))
    (hp : H.net.prec q e) (heq : height H e = height H f) :
    Screens I q g e f ↔
      Checks H q g (H.origin e) (fun _ => True) (fun _ => True)
        (PairPermit I.channel (Lower H e) q g (H.origin e)) ∧
      Retains H q (PairPermit I.channel (Lower H e) q g (H.origin e)) ∧
      I.view e ≠ I.view f := by
  rw [Screens]
  change (∃ b, I.channel.can (Lower H e) b ∧
      Revisable H q g (H.origin e) (fun _ => True) (fun _ => True) b ∧
      Prevents H q b (fun t => t = H.origin f)) ↔ _
  rw [local_prevent_retaining_iff I.channel (Lower H e) q g (H.origin e)
    (fun _ => True) (fun _ => True) (fun t => t = H.origin f)]
  have hnr : ¬ D.Reach (H.origin f) (H.origin q) :=
    not_reach_origin_of_prec_height hp heq
  have hsep : Separates I.channel (Lower H e) q g (H.origin e) (H.origin f) ↔
      I.view e ≠ I.view f :=
    separates_layer_iff ha hp heq
  constructor
  · rintro ⟨hchk, hret, hall⟩
    exact ⟨hchk, hret, hsep.mp (hall (H.origin f) rfl hnr)⟩
  · rintro ⟨hchk, hret, hne⟩
    refine ⟨hchk, hret, ?_⟩
    rintro t rfl _
    exact hsep.mpr hne

private theorem pairPermit_height_le (hs : IncludesCovers I)
    (ha : AddsOne H q g (H.origin q)) (hp : H.net.prec q e)
    {d : E} (hd : PairPermit I.channel (Lower H e) q g (H.origin e) d) :
    height H d ≤ height H e := by
  rcases hd with hlow | ⟨c, ⟨⟨w, hw, hwc⟩, _⟩, hnlc, hview⟩
  · exact Nat.le_of_lt hlow
  · have hce : c = e :=
      eq_of_seen_origin_not_lower rfl (outcomes_seen_origin ha hp hw hwc) hnlc
    rw [hce] at hview
    have hheq : height H e = height H d := height_eq_of_view hs hview
    rw [hheq]
    exact Nat.le_refl (height H d)

/-- In a conflict-free presentation with finite height layers and a cover-including feed,
an equal-height view distinction is both necessary and sufficient for static screening `Screens`. -/
theorem screens_of_full_iff (hs : IncludesCovers I) (hf : H.Full)
    (fin : FiniteLayers H) (ha : AddsOne H q g (H.origin q))
    (hp : H.net.prec q e) (heq : height H e = height H f) :
    Screens I q g e f ↔ I.view e ≠ I.view f := by
  rw [screens_iff ha hp heq]
  let K := PairPermit I.channel (Lower H e) q g (H.origin e)
  have hdir : D.Directed := H.full_iff_directed.mp hf
  have hchk : Checks H q g (H.origin e) (fun _ => True) (fun _ => True) K := by
    refine ⟨ha.2.1, ⟨fun y _ => ⟨trivial, hdir y g⟩, ?_⟩,
      ⟨fun y _ => ⟨trivial, hdir y (H.origin e)⟩, ?_⟩⟩
    · exact no_endless_small (H := H) (fin (height H e)) fun y hy d hyd =>
        pairPermit_height_le hs ha hp (hy.1.2 d hyd (H.empty d)).1
    · refine no_endless_small (H := H) (fin (height H e)) fun y hy d hyd => ?_
      by_cases hqd : H.seen (H.origin q) d
      · rcases (H.seen_origin_iff q d).mp hqd with rfl | hdq
        · exact Nat.le_of_lt (height_lt hp)
        · exact Nat.le_of_lt (height_lt (H.net.precTrans hdq hp))
      · exact pairPermit_height_le hs ha hp (hy.1.2 d hyd hqd)
  have hret : Retains H q K := fun y _ => hdir y (H.origin q)
  exact ⟨fun h => h.2.2, fun hne => ⟨hchk, hret, hne⟩⟩

end

end Intrinsic.Repair
