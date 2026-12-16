import Streaming
import LiveStream
import AuditWindow
import MemoryLower

/-!
# StorageBound: General State-Separation Lower Bounds for Streaming Readers

Any streaming `Reader` realizing a `FullWindow` with controlled `a` and `r` must reach
at least four pairwise distinct internal summaries along the window transitions, and at
least seven pairwise distinct summaries whenever the reader also tolerates duplicate
delivery of `q` and `s` (`RepeatsOn H (fun d => d = q ∨ d = s)`) without assuming
idempotence.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E V : Type u} {D : System S} {H : Presentation D E}
  {gate : S → E → Prop} {a b q s r : E} {x y z j k i w v t : S}
  {ctl : E → Prop} {push : E → V → V} {ask : E → V → Prop} {fits : S → V → Prop}

private theorem ask_on (read : Reader H gate ctl push ask fits)
    {p : S} {m : V} {d : E} (hf : fits p m) (hc : ctl d) (hav : Available H d p)
    (hg : gate p d) : ask d m :=
  (read.answers p m hf d hc hav).mp hg

private theorem ask_off (read : Reader H gate ctl push ask fits)
    {p : S} {m : V} {d : E} (hf : fits p m) (hc : ctl d) (hav : Available H d p)
    (hg : ¬gate p d) : ¬ask d m :=
  fun h => hg ((read.answers p m hf d hc hav).mpr h)

/-- Any streaming reader over a `FullWindow` with controlled `a` and `r` distinguishes at
least four reachable summaries unconditionally, and at least seven reachable summaries
under duplicate-message tolerance on `q` and `s` (`RepeatsOn H (fun d => d = q ∨ d = s)`). -/
theorem FullWindow.storage (win : FullWindow H gate a b q s r x y z j k i w v t)
    (read : Reader H gate ctl push ask fits) (ha : ctl a) (hr : ctl r) :
    ∃ X, fits x X ∧
      [X, push q X, push b (push q X), push q (push a X)].Nodup ∧
      (RepeatsOn H (fun d => d = q ∨ d = s) push fits →
        [X, push q X, push s (push q X), push a X, push b (push q X), push q (push a X),
          push s (push b (push q X))].Nodup) := by
  rcases read.at_reach win.turn.initial with ⟨X, hX⟩
  rcases win.base.off with ⟨hnyr, hnzr, hnjr, hnir⟩
  rcases win.base.on with ⟨hkr, hwr⟩
  rcases win.still with ⟨hnxr, hnvr, hntr⟩
  rcases win.offers with ⟨hrx, hry, hrz, hrj, hrk, hri, hrw, hrv, hrt⟩
  rcases win.moves with ⟨hgjq, hgks, hgis⟩
  rcases win.turn.path with ⟨hgxq, hgys, hgxs, _⟩
  let Y : V := push q X
  let Z : V := push s Y
  let J : V := push a X
  let K : V := push q J
  let I : V := push b Y
  let W : V := push s I
  let V' : V := push s X
  let T' : V := push s K
  have hY : fits y Y := read.next x X hX q y win.base.report hgxq
  have hZ : fits z Z := read.next y Y hY s z win.base.review hgys
  have hJ : fits j J := read.next x X hX a j win.base.onlyA win.turn.original.1
  have hK : fits k K := read.next j J hJ q k win.base.afterA hgjq
  have hI : fits i I := read.next y Y hY b i win.base.withB win.turn.changed.2
  have hW : fits w W := read.next i I hI s w win.base.afterB hgis
  have hV' : fits v V' := read.next x X hX s v win.turn.backward.first hgxs
  have hT' : fits t T' := read.next k K hK s t win.sAfterA hgks
  have hXa : ask a X := ask_on read hX ha win.turn.forward.start.1 win.turn.original.1
  have hYa : ¬ask a Y := ask_off read hY ha win.turn.forward.middle.1 win.turn.changed.1
  have hXr : ¬ask r X := ask_off read hX hr hrx hnxr
  have hYr : ¬ask r Y := ask_off read hY hr hry hnyr
  have hZr : ¬ask r Z := ask_off read hZ hr hrz hnzr
  have hIr : ¬ask r I := ask_off read hI hr hri hnir
  have hKr : ask r K := ask_on read hK hr hrk hkr
  have hWr : ask r W := ask_on read hW hr hrw hwr
  refine ⟨X, hX, ?_, ?_⟩
  · exact four_words (ask a) (ask r) (push s) X Y I K
      ⟨hXa, hXr, ask_off read hV' hr hrv hnvr⟩
      ⟨hYa, hYr, hZr⟩
      ⟨hIr, hWr⟩
      hKr
  · intro rep
    have hYq : fits y (push q Y) := rep y Y hY q (Or.inl rfl) win.base.report.2.2
    have hYqS : fits z (push s (push q Y)) := read.next y (push q Y) hYq s z win.base.review hgys
    have hZq : fits z (push q Z) :=
      rep z Z hZ q (Or.inl rfl) ((win.base.review.seen q).mpr (Or.inl win.base.report.2.2))
    have hZqS : fits z (push s (push q Z)) :=
      rep z (push q Z) hZq s (Or.inr rfl) win.base.review.2.2
    have hIq : fits i (push q I) :=
      rep i I hI q (Or.inl rfl) ((win.base.withB.seen q).mpr (Or.inl win.base.report.2.2))
    have hIqS : fits w (push s (push q I)) := read.next i (push q I) hIq s w win.base.afterB hgis
    have hWs : fits w (push s W) := rep w W hW s (Or.inr rfl) win.base.afterB.2.2
    exact seven_words (ask a) (ask r) (push q) (push s) X Y Z J I K W
      ⟨hXr, hYr, hZr, hXa, hYa⟩
      ⟨hYr, ask_off read hYq hr hry hnyr, ask_off read hYqS hr hrz hnzr, hYa⟩
      ⟨hZr, ask_off read hZq hr hrz hnzr, ask_off read hZqS hr hrz hnzr,
        ask_on read hZ ha win.turn.forward.finish.1 win.turn.restored.1,
        ask_on read hZq ha win.turn.forward.finish.1 win.turn.restored.1⟩
      ⟨ask_off read hJ hr hrj hnjr, hKr⟩
      ⟨hIr, ask_off read hIq hr hri hnir, ask_on read hIqS hr hrw hwr⟩
      ⟨hKr, ask_off read hT' hr hrt hntr⟩
      ⟨hWr, ask_on read hWs hr hrw hwr⟩

end Intrinsic.Repair
