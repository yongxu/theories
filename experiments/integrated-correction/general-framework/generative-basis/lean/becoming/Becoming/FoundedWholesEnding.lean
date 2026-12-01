import Becoming.FoundedWholes

/-!
# When a part's ending reaches a whole, and when a family recovers

If activity survived to the stock deadline, backwards persistence would force a deficit on each
of the first stock-plus-one steps. The starting stock cannot pay for that many deficits.

* With balance and no revival, activity is impossible from the starting date plus the initial
  family stock (`Flow.ends_after_stock`). In a chain where activity brings a shortage and only the
  part or its predecessor can supply it, each link adds its stock **at the predecessor's deadline**
  (`ends_along_chain`). A chain covering the members of a whole makes it inactive
  from the final deadline inclusive (`whole_ends_by_last_deadline`).
* For a downward-closed property of family levels, balance and silence of insiders locate an
  outside gift to a rising condition at the first exit from the property, given decisions along the
  prefix (`Flow.restored_from_beyond`). If all positive gifts come from insiders and they stay silent
  while the property holds, it persists through the stretch (`Flow.shut_stays`).

Successor premises need hold only from the predecessor's deadline. A part that resumes covering
its own uptake can outlive its former partner. A first-exit gift identifies a donor to the rising
condition. Unique causation would require further evidence. No axiom.
-/

namespace Becoming

open FoundedWholes

variable {F C D : Type} {L : Flow F C} {W : Web F C} {q : F → D}

/-- With balance from T, strict family deficit whenever alive and no revival, every step at or
beyond T plus the initial stock is inactive. -/
theorem Flow.ends_after_stock {cs : List C} {T : Nat} {alive : Nat → Prop}
    (balances : ∀ t, T ≤ t → L.BalancesOn W cs t)
    (starved : ∀ t, T ≤ t → alive t → L.replenishment cs t < L.uptake cs t)
    (quiet : ∀ t, T ≤ t → alive (t + 1) → alive t) :
    ∀ t, T + W.stock cs T ≤ t → ¬ alive t := by
  intro t late live
  have back : ∀ u, T ≤ u → u ≤ t → alive u := by
    intro u hu le
    obtain ⟨k, rfl⟩ := le_dest le
    exact kept_onward (I := fun j => alive (u + j) → alive u)
      (fun j held next => held (quiet _ (Nat.le_trans hu (Nat.le_add_right u j)) next))
      id (Nat.zero_le k) live
  let s := W.stock cs T
  have loss := Flow.family_excess_bounded_at (s + 1) (fun k _ => balances _ (Nat.le_add_right _ _))
    (fun k hk => starved _ (Nat.le_add_right _ _) (back _ (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt_succ hk) T) late)))
  exact Nat.not_succ_le_self s (Nat.le_trans (Nat.le_add_left _ _) loss)

/-- Some formation with this label is active, the activity field of Web.wholesWith at any need reading. -/
abbrev FoundedWholes.PartActive (W : Web F C) (q : F → D) (d : D) (t : Nat) : Prop :=
  ∃ f, q f = d ∧ W.active t f

/-- After the first part ends, each successor is inactive by its predecessor’s deadline plus its
own stock then, given balance, shortage while active, no revival, acting and gifts confined to
itself and its predecessor. -/
theorem FoundedWholes.ends_along_chain [DecidableEq D] (acting : L.Acting W) {own : D → List C}
    {chain : Nat → D} {n T : Nat}
    (balances : ∀ k t, k < n → Web.chainEnd (fun u d => W.stock (own d) u) chain T k ≤ t → L.BalancesOn W (own (chain (k + 1))) t)
    (short : ∀ k t, k < n → Web.chainEnd (fun u d => W.stock (own d) u) chain T k ≤ t → PartActive W q (chain (k + 1)) t →
      L.givenBy q (chain (k + 1)) (own (chain (k + 1))) t < L.uptake (own (chain (k + 1))) t)
    (only : ∀ k t g c, k < n → Web.chainEnd (fun u d => W.stock (own d) u) chain T k ≤ t → g ∈ L.present t → c ∈ own (chain (k + 1)) →
      0 < L.give t g c → q g = chain (k + 1) ∨ q g = chain k)
    (quiet : ∀ k t, k < n → Web.chainEnd (fun u d => W.stock (own d) u) chain T k ≤ t → PartActive W q (chain (k + 1)) (t + 1) →
      PartActive W q (chain (k + 1)) t)
    (ended : ∀ t, T ≤ t → ¬ PartActive W q (chain 0) t) :
    ∀ k, k ≤ n → ∀ t, Web.chainEnd (fun u d => W.stock (own d) u) chain T k ≤ t →
      ¬ PartActive W q (chain k) t := by
  intro k hk
  induction k with
  | zero => exact ended
  | succ k ih =>
    let stock := fun u d => W.stock (own d) u
    let S := Web.chainEnd stock chain T k
    have prev := ih (Nat.le_of_succ_le hk)
    apply Flow.ends_after_stock (T := S) (L := L) (cs := own (chain (k + 1)))
      (fun t h => balances k t hk h) _ (fun t h => quiet k t hk h)
    intro t ht live
    have zero : L.givenAcross q (chain (k + 1)) (own (chain (k + 1))) t = 0 := by
      apply total_eq_zero
      intro g mem
      change (if q g = chain (k + 1) then 0 else _) = 0
      cases decEq (q g) (chain (k + 1)) with
      | isTrue same => exact if_pos same
      | isFalse other =>
        rw [if_neg other]
        apply total_eq_zero
        intro c hc
        apply Nat.eq_zero_of_not_pos
        intro gift
        exact (only k t g c hk ht mem hc gift).elim other
          (fun old => prev t ht ⟨g, old, acting t g c mem gift⟩)
    rw [(amounts_by_part (L := L) (q := q) (chain (k + 1)) _ t).1, zero]
    exact short k t hk ht live

/-- If every member of a whole lies on a finite chain and each chain part is inactive from its
deadline, the whole is inactive from the last deadline. -/
theorem FoundedWholes.whole_ends_by_last_deadline {E : Type} {r : D → E} {w : E}
    {stock : Nat → D → Nat} {nd : Nat → E → C → Nat} {chain : Nat → D} {T n : Nat}
    (ends : ∀ k, k ≤ n → ∀ t, Web.chainEnd stock chain T k ≤ t → ¬ PartActive W q (chain k) t)
    (covers : ∀ f, r (q f) = w → ∃ k, k ≤ n ∧ q f = chain k) :
    ∀ t, Web.chainEnd stock chain T n ≤ t → ¬ (W.wholesWith (fun f => r (q f)) nd).active t w := by
  intro t ht
  rintro ⟨f, hf, live⟩
  obtain ⟨k, hk, eq⟩ := covers f hf
  have mono : Web.chainEnd stock chain T k ≤ Web.chainEnd stock chain T n := by
    clear ends covers ht
    induction hk with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)
  exact ends k hk t (Nat.le_trans mono ht) ⟨f, eq, live⟩

/-- When insiders give zero to a rising balanced condition, a present outsider gives to it. -/
private theorem outside_donor_of_rise {M : F → Prop} {cs : List C} {t : Nat} {c : C}
    (bal : L.BalancesOn W cs t) (hc : c ∈ cs) (rise : W.Rises t c)
    (silent : ∀ f, f ∈ L.present t → M f → L.give t f c = 0) :
    ∃ f, f ∈ L.present t ∧ ¬ M f ∧ 0 < L.give t f c := by
  obtain ⟨f, hf, gift⟩ := total_pos _ (bal.rise_given hc rise)
  exact ⟨f, hf, fun insider => Nat.ne_of_gt gift (silent f hf insider), gift⟩

/-- If a downward-closed level property holds initially and fails at the end, with decisions on the
prefix, family balance and silent insiders while it holds, an outsider gives to a rising family
condition at its first exit. -/
theorem Flow.restored_from_beyond {cs : List C} (I : (C → Nat) → Prop) (M : F → Prop)
    {T n : Nat} (start : I (W.level T)) (finish : ¬ I (W.level (T + n)))
    (down : ∀ l l' : C → Nat, (∀ c, c ∈ cs → l' c ≤ l c) → I l → I l')
    (tested : ∀ k, k < n → Decided (I (W.level (T + k))))
    (bal : ∀ k, k < n → L.BalancesOn W cs (T + k))
    (silent : ∀ k, k < n → I (W.level (T + k)) → ∀ f, f ∈ L.present (T + k) → M f →
      ∀ c, c ∈ cs → L.give (T + k) f c = 0) :
    ∃ k, k < n ∧ (∀ j, j ≤ k → I (W.level (T + j))) ∧ ¬ I (W.level (T + k+1)) ∧
      ∃ f c, f ∈ L.present (T + k) ∧ ¬ M f ∧ c ∈ cs ∧ W.Rises (T + k) c ∧ 0 < L.give (T + k) f c := by
  let P := fun j => j ≤ n → I (W.level (T + j))
  have scan : ∀ j, Decided (P j) := by
    intro j
    rcases Nat.lt_or_ge j n with early | late
    · exact (tested j early).elim (fun yes => .inl (fun _ => yes)) (fun no => .inr (fun h => no (h (Nat.le_of_lt early))))
    · exact if h : j = n then .inr (by intro p; subst j; exact finish (p (Nat.le_refl _)))
        else .inl (fun le => (h (Nat.le_antisymm le late)).elim)
  rcases first_of_decided scan n with all | ⟨j, le, failed, prior⟩
  · exact (finish (all n (Nat.le_refl _) (Nat.le_refl _))).elim
  · cases j with
    | zero => exact (failed (fun _ => start)).elim
    | succ k =>
      have initial : ∀ j, j ≤ k → I (W.level (T + j)) := fun j hj =>
        prior j (Nat.lt_succ_of_le hj) (Nat.le_trans hj (Nat.le_of_succ_le le))
      have now := initial k (Nat.le_refl _)
      have next : ¬ I (W.level (T + k+1)) := fun h => failed (fun _ => h)
      refine ⟨k, le, initial, next, ?_⟩
      rcases W.rises_or_still (T + k) cs with ⟨c, hc, rise⟩ | still
      · obtain ⟨f, hf, outside, gift⟩ := outside_donor_of_rise (bal k le) hc rise
          (fun f hf insider => silent k le now f hf insider c hc)
        exact ⟨f, c, hf, outside, hc, rise, gift⟩
      · exact (next (down _ _ (fun c hc => Nat.le_of_not_gt (still c hc)) now)).elim

/-- A downward-closed property that holds initially persists across a balanced interval if all
positive family donors are insiders and insiders give nothing while it holds. -/
theorem Flow.shut_stays {cs : List C} (I : (C → Nat) → Prop) (M : F → Prop)
    {T n : Nat} (start : I (W.level T))
    (down : ∀ l l' : C → Nat, (∀ c, c ∈ cs → l' c ≤ l c) → I l → I l')
    (bal : ∀ k, k < n → L.BalancesOn W cs (T + k))
    (silent : ∀ k, k < n → I (W.level (T + k)) → ∀ f, f ∈ L.present (T + k) → M f →
      ∀ c, c ∈ cs → L.give (T + k) f c = 0)
    (only : ∀ k, k < n → ∀ f, f ∈ L.present (T + k) → ∀ c, c ∈ cs →
      0 < L.give (T + k) f c → M f) :
    I (W.level (T + n)) := by
  have keep : ∀ j, j ≤ n → I (W.level (T + j)) := by
    intro j
    induction j with
    | zero => exact fun _ => start
    | succ j ih =>
      intro hj
      have now := ih (Nat.le_of_succ_le hj)
      apply down _ _ _ now
      intro c hc
      apply Nat.le_of_not_gt
      intro rise
      obtain ⟨f, mem, outside, gift⟩ := outside_donor_of_rise (bal j hj) hc rise
        (fun f mem insider => silent j hj now f mem insider c hc)
      exact outside (only j hj f mem c hc gift)
  exact keep n (Nat.le_refl _)

end Becoming
