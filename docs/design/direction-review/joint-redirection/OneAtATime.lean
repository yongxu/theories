import BetweenTurns

/-! In the hub regime, the packet is at the most recent recipient.
Give it one attempted contact, without telling it who sent the packet.
Only a nonempty sample starts a paid action. No coefficient substitution,
auxiliary marking pulse or external norm test is involved.
-/
set_option autoImplicit false
namespace Division.Return
variable {I K : Type} [Fintype K]

/-- The old cancellation rule, used again at the new endpoint. -/
def recover (z : Row K) (p : Packet K) := resolve (total z p.w) p.w

theorem recover_eq {x y : Row K} (g : gain x y = 1) (one : size y = 1) :
    recover (forth x y) (during x y) = back x y := by
  funext k
  rw [recover,(trace x y).1,(returns one g).2,(compute x y k).1]
  change (if (x k + 2*y k) + 1*x k = 0 then x k else 0) = _
  split <;> split <;> omega

def undo (u : Row K) (p : Packet K) := (sample u)⁻¹ (push u p)

theorem restore (u : Row K) (p : Packet K) : undo u (prepare u p) = p := by
  have e : push u ((push u)⁻¹ (sample u p)) = sample u p := (push u).right_inv _
  rw [undo,prepare,e]
  exact (sample u).left_inv _

structure Relay (I K : Type) where
  stock : Stock I K
  holder : I
  packet : Packet K
  data : Values I

variable [DecidableEq I]

/-- A self proposal does nothing. The extra feedback switch reads the
post-sample register. On a miss reverse the preparation. On a hit use
the actual rows for both the transfer and the response rule. The packet
is handed to the very site that sampled it. The theorem below proves
admissibility on the reachable class, not on arbitrary records. -/
def Relay.offer (r : Relay I K) (i : I) : Relay I K :=
  let b := r.holder
  let s := r.stock
  if i = b then r else
  let u := recover (s b) r.packet
  let q := sample (s i) (prepare u r.packet)
  if q.y = 0 then ⟨s,b,undo u q,r.data⟩
  else ⟨step s b i,i,(push u)⁻¹ q,pass s r.data b i⟩

/-- Description of a handoff in terms of the old history for the proof. -/
def landed (s : Stock I K) (m b : I) (v : Values I) : Relay I K :=
  ⟨step s m b,b,during (s m) (s b),pass s v m b⟩

variable {s : Stock I K} {m b a : I}

theorem Hub.recovers (h : Hub s m) (bm : b ≠ m) :
    recover (step s m b b) (during (s m) (s b)) = step s m b m := by
  rw [target _ bm.symm,source]
  exact recover_eq (h.link _ bm) (h.unit _ bm)

theorem Hub.idleOffer (h : Hub s m) (bm : b ≠ m) (v : Values I) :
    (landed s m b v).offer m = landed s m b v := by
  have empty : (waiting s m b).y = 0 := by rw [h.pause bm]
  have quiet : sample (step s m b m) (waiting s m b) = waiting s m b := by
    by_contra bad
    exact (h.fresh bm |>.mp ((h.effectiveSample bm bm.symm).mp bad)).2.2 rfl
  unfold waiting at quiet empty
  simp only [Relay.offer,landed,if_neg bm.symm,h.recovers bm,quiet,empty,if_pos,restore]

theorem Hub.liveOffer (h : Hub s m) (bm : b ≠ m) (am : a ≠ m) (ab : a ≠ b)
    (v : Values I) :
    (landed s m b v).offer a = landed (step s m b) b a (pass s v m b) := by
  have filled : (sample (step s m b a) (waiting s m b)).y ≠ 0 := by
    change (waiting s m b).y + gain (waiting s m b).w (step s m b a) ≠ 0
    rw [h.response bm ab,if_neg am,h.pause bm]
    change (0:ℤ) + 1 ≠ 0
    decide
  have more := h.continueAt bm am ab
  dsimp only [waiting] at filled more
  simp only [Relay.offer,landed,if_neg ab,h.recovers bm,if_neg filled,more]

/-- Any number of leaves. A changed state entails both a new
possibility and an actual effective reaction on precisely that pair. -/
theorem Hub.becomes (h : Hub s m) (bm : b ≠ m) (v : Values I) (i : I) :
    let r := landed s m b v
    (r.offer i ≠ r ↔ New s r.stock b i) ∧
    (r.offer i ≠ r → React r.stock b i (r.offer i).stock ∧
      (r.offer i).stock ≠ r.stock ∧ (r.offer i).data = pass r.stock r.data b i) := by
  dsimp only [landed]
  rw [h.fresh bm]
  by_cases ib : i = b
  · subst i; simp [Relay.offer]
  change ((landed s m b v).offer i ≠ landed s m b v ↔ _) ∧
    ((landed s m b v).offer i ≠ landed s m b v → React _ _ _ ((landed s m b v).offer i).stock ∧
    ((landed s m b v).offer i).stock ≠ _ ∧ ((landed s m b v).offer i).data = _)
  by_cases im : i = m
  · subst i; rw [h.idleOffer bm];simp
  rw [h.liveOffer bm im ib]
  have diff := ((h.moves bm).changes ((h.moves bm).forward ib)).mpr rfl
  exact ⟨⟨fun _ => ⟨rfl,ib,im⟩,fun _ e => diff (congrArg Relay.stock e)⟩,
    fun _ => ⟨(h.moves bm).fire ib,diff,rfl⟩⟩

end Division.Return
