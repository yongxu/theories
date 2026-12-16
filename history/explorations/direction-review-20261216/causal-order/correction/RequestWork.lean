import SharedInputs
import InformationBoundary

/-!
# RequestWork: Required Causal Work Between an Arrival `q` and a Target `k`

Extracts the set of events needed after an arrival `q` for a target event `k` to become
available or seen, without global finiteness assumptions:
- `Work H q k d`: strict causal predecessors of `k` absent at `H.origin q`.
- `Met H q k x`: `q` has not occurred at `x`, or `k` is already seen or available at `x`.
- `due H q k`: the recovery mandate `recovery (Work H q k) (Met H q k)`.
- `Compatible H q k`: every state having seen `q` can still physically reach `k`.
- `Ordered H q k`: every event in `Work H q k` strictly follows `q`.
- `permit H q k`: canonical admission rule allowing non-work events freely and work events
  once `q` has been seen.
- `available_work`, `Compatible.move`, `sure_of_finite`, `reacts_of_move`, and
  `Compatible.reacts` establish safety, progress, and reactive realizability of `due H q k`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Request

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S}

/-- Strict causal predecessors of `k` that have not already occurred at `H.origin q`. -/
def Work (H : Presentation D E) (q k d : E) : Prop :=
  H.net.prec d k ∧ ¬H.seen (H.origin q) d

/-- The obligation from `q` toward `k` is met at `x` when `q` has not occurred or `k` is
already seen or available. -/
def Met (H : Presentation D E) (q k : E) (x : S) : Prop :=
  ¬H.seen x q ∨ H.seen x k ∨ Available H k x

/-- Recovery mandate requiring `Work H q k` until `Met H q k` holds. -/
abbrev due (H : Presentation D E) (q k : E) : Mandate S E :=
  recovery (Work H q k) (Met H q k)

/-- Every physical state where `q` has occurred still admits a future where `k` occurs. -/
def Compatible (H : Presentation D E) (q k : E) : Prop :=
  ∀ x, H.seen x q → ∃ z, D.Reach x z ∧ H.seen z k

/-- Every required work event for `k` after `q` lies strictly after `q`. -/
def Ordered (H : Presentation D E) (q k : E) : Prop :=
  ∀ d, Work H q k d → H.net.prec q d

/-- Canonical gate admitting non-work events freely and work events once `q` is seen. -/
def permit (H : Presentation D E) (q k : E) (x : S) (d : E) : Prop :=
  ¬Work H q k d ∨ H.seen x q

private theorem exists_shorter_without {α : Type u} :
    ∀ (xs : List α) {a : α}, a ∈ xs →
      ∃ ys : List α, ys.length < xs.length ∧ ∀ b, b ∈ xs → b ≠ a → b ∈ ys
  | [], _, ha => by cases ha
  | x :: tl, a, ha => by
    by_cases hxa : x = a
    · refine ⟨tl, Nat.lt_succ_self tl.length, ?_⟩
      intro b hb hba
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact False.elim (hba hxa)
      · exact hmem
    · have hatl : a ∈ tl := by
        rcases List.mem_cons.mp ha with hax | hmem
        · exact False.elim (hxa hax.symm)
        · exact hmem
      rcases exists_shorter_without tl hatl with ⟨ys, hlt, hys⟩
      refine ⟨x :: ys, Nat.succ_lt_succ hlt, ?_⟩
      intro b hb hba
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (hys b hmem hba))

section

variable {H : Presentation D E}

/-- While any required work event `d` for `k` is available at `x`, `k` is neither seen nor
available at `x`. -/
theorem available_work {x : S} {q k d : E}
    (hd : Work H q k d) (hav : Available H d x) :
    ¬(H.seen x k ∨ Available H k x) := by
  intro hk
  have hxd : H.seen x d := by
    rcases hk with hxk | havk
    · exact H.down x hd.1 hxk
    · exact ((H.next_iff x k).mp havk).1.2 d hd.1
  exact ((H.next_iff x d).mp hav).1.1 hxd

/-- Under `Compatible H q k`, every state where `Met H q k` fails has an available event in
`Work H q k`. -/
theorem Compatible.move {q k : E} (joint : Compatible H q k) {x : S}
    (need : ¬Met H q k x) : ∃ d, Work H q k d ∧ Available H d x := by
  have hxq : H.seen x q := Classical.byContradiction fun h => need (Or.inl h)
  have hnxk : ¬H.seen x k := fun h => need (Or.inr (Or.inl h))
  have hnavk : ¬Available H k x := fun h => need (Or.inr (Or.inr h))
  rcases joint x hxq with ⟨z, hxz, hzk⟩
  have hmiss : ∃ p, H.net.prec p k ∧ ¬H.seen x p := Classical.byContradiction fun hno =>
    hnavk ((H.next_iff x k).mpr
      ⟨⟨hnxk, fun p hpk => Classical.byContradiction fun hnxp => hno ⟨p, hpk, hnxp⟩⟩,
        z, hxz, hzk⟩)
  have hfin : FinitePred (fun p => H.net.prec p k ∧ ¬H.seen x p) :=
    (H.finite (H.origin k)).subset fun _ hp => H.down (H.origin k) hp.1 (H.seen_origin_self k)
  rcases hfin.exists_minimal H.net.prec hmiss H.net.precIrrefl H.net.precTrans with
    ⟨d, ⟨hdk, hnxd⟩, hmin⟩
  have hnqd : ¬H.seen (H.origin q) d := fun hqd =>
    hnxd ((H.reach_iff (H.origin q) x).mp ((H.seen_iff_reach_origin x q).mp hxq) d hqd)
  refine ⟨d, ⟨hdk, hnqd⟩, (H.next_iff x d).mpr ⟨⟨hnxd, fun p hpd => ?_⟩, z, hxz, H.down z hdk hzk⟩⟩
  exact Classical.byContradiction fun hnxp => hmin p ⟨H.net.precTrans hpd hdk, hnxp⟩ hpd

private theorem sure_of_finite_aux {R : System S} {P : E → Prop} {T : S → Prop}
    (hstep : ∀ x y, R.step x y → ∃ e, P e ∧ AddsOne H e x y)
    (hmove : ∀ x, ¬T x → ∃ y, R.step x y) :
    ∀ (n : Nat) (xs : List E) (x : S),
      xs.length ≤ n →
      (∀ e, P e → ¬H.seen x e → e ∈ xs) →
      Sure R T x
  | 0, xs, x, hlen, hcov => by
    by_cases ht : T x
    · exact Sure.hit ht
    · rcases hmove x ht with ⟨y, hxy⟩
      rcases hstep x y hxy with ⟨e, hPe, hadd⟩
      have hmem : e ∈ xs := hcov e hPe hadd.2.1
      cases xs with
      | nil => cases hmem
      | cons _ _ => exact False.elim (Nat.not_succ_le_zero _ hlen)
  | n + 1, xs, x, hlen, hcov => by
    by_cases ht : T x
    · exact Sure.hit ht
    · refine Sure.more (hmove x ht) fun y hxy => ?_
      rcases hstep x y hxy with ⟨e, hPe, hadd⟩
      rcases exists_shorter_without xs (hcov e hPe hadd.2.1) with ⟨xs', hlt, hxs'⟩
      refine sure_of_finite_aux hstep hmove n xs' y
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hlen)) fun f hPf hnyf => ?_
      apply hxs' f
      · exact hcov f hPf fun hxf => hnyf ((hadd.seen f).mpr (Or.inl hxf))
      · intro hfe
        exact hnyf ((hadd.seen f).mpr (Or.inr hfe))

/-- If every `R`-step adds a fresh event from a finite predicate `P`, and every state outside `T`
admits an `R`-step, then every state reaches `T` inevitably under `R`. -/
theorem sure_of_finite {R : System S} {P : E → Prop} {T : S → Prop}
    (hfin : FinitePred P)
    (hstep : ∀ x y, R.step x y → ∃ e, P e ∧ AddsOne H e x y)
    (hmove : ∀ x, ¬T x → ∃ y, R.step x y) (x : S) :
    Sure R T x := by
  rcases hfin with ⟨xs, hxs⟩
  exact sure_of_finite_aux hstep hmove xs.length xs x (Nat.le_refl xs.length)
    fun e hPe _ => hxs e hPe

/-- Any gate that respects `permit H q k` on available events and admits an available work event
whenever `Met H q k` fails reacts to `due H q k`. -/
theorem reacts_of_move {q k : E} {gate : S → E → Prop}
    (sound : ∀ x d, Available H d x → gate x d → permit H q k x d)
    (moves : ∀ x, ¬Met H q k x → ∃ d, Work H q k d ∧ Available H d x ∧ gate x d) :
    Reacts H (due H q k) gate where
  safe := by
    intro x _ d y hadd hgate hwork hmet
    have hav : Available H d x := ⟨y, hadd⟩
    have hxq : H.seen x q := by
      rcases sound x d hav hgate with hnwork | hxq
      · exact False.elim (hnwork hwork)
      · exact hxq
    rcases hmet with hnxq | hk
    · exact hnxq hxq
    · exact available_work hwork hav hk
  progress := fun x _ =>
    sure_of_finite
      (P := Work H q k)
      ((H.finite (H.origin k)).subset fun _ hd =>
        H.down (H.origin k) hd.1 (H.seen_origin_self k))
      (by
        rintro _ _ ⟨d, hadd, _, hno⟩
        exact ⟨d, Classical.byContradiction hno, hadd⟩)
      (by
        intro z hz
        rcases moves z (fun h => hz fun hnn => hnn h) with ⟨d, hwork, ⟨y, hadd⟩, hgate⟩
        exact ⟨y, d, hadd, hgate, fun hno => hno hwork⟩)
      x

/-- Under `Compatible H q k`, the canonical gate `permit H q k` reacts to `due H q k`. -/
theorem Compatible.reacts {q k : E} (joint : Compatible H q k) :
    Reacts H (due H q k) (permit H q k) :=
  reacts_of_move (fun _ _ _ h => h) fun _ need => by
    rcases joint.move need with ⟨d, hwork, hav⟩
    exact ⟨d, hwork, hav, Or.inr (Classical.byContradiction fun h => need (Or.inl h))⟩

end

end Intrinsic.Repair.Receipt.Request
