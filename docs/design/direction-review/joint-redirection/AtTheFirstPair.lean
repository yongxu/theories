import OnlyTheActualPartners

/-! At the first instant two present factors can form z, there is
also a question whose product would be new. Otherwise removing the
last addition would still leave a different pair producing z. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t : State G}
    {w x y z : G} {n : ℕ} {L : Script G}

theorem fromLeft (block : blockedBy s s z) :
    (actsWith s z).image (fun x => z*x) = actsWith s z := by
  have map : Function.Injective (fun x : G => z*x) := fun _ _ e => mul_left_cancel e
  apply eq_of_subset_of_card_le _ (by rw [card_image_of_injective _ map])
  intro w m
  obtain ⟨x,mx,rfl⟩ := mem_image.mp m
  obtain ⟨h,diff⟩ := mem_filter.mp mx
  exact mem_filter.mpr ⟨(block x h diff).2,(stillActive diff).2⟩

omit [DecidableEq G] in
theorem factorsAct (eq : x*y = z) (diff : x*z ≠ z*x) : x*y ≠ y*x := by
  intro e
  subst z
  exact diff (by rw [mul_assoc x y x,← e])

omit [Group G] in
theorem inOld (ne : x ≠ w) (m : x ∈ insert w s) : x ∈ s :=
  (mem_insert.mp m).resolve_left ne

/-- Two alternative factorizations. The two new first factors are
distinct and both differ from the original first factor. The same
holds for the second factors. Thus deleting one element never kills
all three possible productions. -/
theorem canStillMake (block : blockedBy (insert w s) (insert w s) z)
    (now : canMake (insert w s) z) : canMake s z := by
  obtain ⟨x,hx,y,hy,act,eq⟩ := now
  have partners := parentsAct act
  rw [eq] at partners
  have hits := block x hx partners.1
  have moves := stillActive partners.1
  have y0 : y ∈ actsWith (insert w s) z := mem_filter.mpr ⟨hy,partners.2⟩
  have l := y0
  rw [← fromLeft block] at l
  rw [← atRisk (Subset.refl _) block] at y0
  obtain ⟨a,ha,za⟩ := mem_image.mp l
  obtain ⟨b,hb,bz⟩ := mem_image.mp y0
  obtain ⟨ma,da⟩ := mem_filter.mp ha
  obtain ⟨mb,db⟩ := mem_filter.mp hb
  have e : (x*z)*a = z := by rw [mul_assoc,za,eq]
  have f : (z*x)*b = z := by
    have h : x*b = 1 := by
      apply mul_right_cancel (b := z)
      rw [mul_assoc,bz,eq,one_mul]
    rw [mul_assoc,h,mul_one]
  have ne : a ≠ b := fun g => da (by rw [g,bz,← g,za])
  have left (u : x*z ≠ w) (v : a ≠ w) : canMake s z :=
    ⟨_,inOld u hits.1,_,inOld v ma,factorsAct e moves.1,e⟩
  have right (u : z*x ≠ w) (v : b ≠ w) : canMake s z :=
    ⟨_,inOld u hits.2,_,inOld v mb,factorsAct f moves.2,f⟩
  by_cases fst : x = w
  · subst w
    have h := (different partners.1).1.symm
    have k := (different partners.1.symm).2.symm
    by_cases m : a = x
    · exact right k (fun g => ne (m.trans g.symm))
    exact left h m
  by_cases snd : y = w
  · subst w
    have h := (different da.symm).2.trans_eq za
    have k := (different db).1.trans_eq bz
    by_cases m : x*z = y
    · exact right (fun g => partners.1 (m.trans g.symm)) k
    exact left m h
  exact ⟨x,inOld fst hx,y,inOld snd hy,act,eq⟩

theorem outsideThen (sub : s ⊆ t) (old : blockedBy s t z) (fresh : w ∉ t)
    (safe : blockedBy (insert w t) (insert w t) z) : blockedBy s (insert w t) z := by
  intro x h d
  rcases mem_insert.mp h with rfl|m
  · have has := inOld (different d).1.symm (safe _ (mem_insert_self ..) d).1
    have m : x*z ∈ actsWith t z := mem_filter.mpr ⟨has,(stillActive d).1⟩
    rw [← atRisk sub old] at m
    obtain ⟨a,ma,eq⟩ := mem_image.mp m
    exact (fresh (mul_right_cancel eq ▸ (mem_filter.mp ma).1)).elim
  exact old _ m d

/-- Inspect the first prefix that simultaneously has a pair and can
test without losing an *original*. At this very prefix one can also
test without removing *anything then present*. -/
theorem firstTogether (sub : s ⊆ t) (grow : adding t L) (notZ : z ∉ run t L)
    (made : canMake (run t L) z) (ask : ¬blockedBy s (run t L) z)
    (initial : canMake t z → ¬blockedBy s t z → ¬blockedBy t t z) :
    ∃ K, adding t K ∧ K.length ≤ L.length ∧ z ∉ run t K ∧
      canMake (run t K) z ∧ ¬blockedBy (run t K) (run t K) z := by
  induction L generalizing t with
  | nil => exact ⟨[],trivial,le_rfl,notZ,made,initial made ask⟩
  | cons c L ih =>
    obtain ⟨a,b⟩ := c
    obtain ⟨on,new,rest⟩ := grow
    rw [run,inserted on new] at notZ made ask
    have here : z ∉ t := fun m => notZ ((sizeOf rest).2 (mem_insert_of_mem m))
    by_cases now : canMake t z ∧ ¬blockedBy s t z
    · exact ⟨[],trivial,Nat.zero_le _,here,now.1,initial now.1 now.2⟩
    have next (yes : canMake (insert (a*b) t) z) (h : ¬blockedBy s (insert (a*b) t) z)
        (closed : blockedBy (insert (a*b) t) (insert (a*b) t) z) : False :=
      now ⟨canStillMake closed yes,fun old => h (outsideThen sub old new closed)⟩
    obtain ⟨K,keep,cost,no,can,open'⟩ :=
      ih (sub.trans (subset_insert ..)) rest notZ made ask next
    refine ⟨(a,b)::K,⟨on,new,keep⟩,Nat.succ_le_succ cost,?_⟩
    rw [run,inserted on new]
    exact ⟨no,can,open'⟩

theorem freshQuestion (out : z ∉ s) (ok : possibleWhile s s z n) :
    ∃ K, adding s K ∧ K.length + 2 ≤ n ∧ z ∉ run s K ∧
      canMake (run s K) z ∧ ¬blockedBy (run s K) (run s K) z := by
  suffices ∃ L, adding s L ∧ L.length + 2 ≤ n ∧ z ∉ run s L ∧
      canMake (run s L) z ∧ ¬blockedBy s (run s L) z by
    obtain ⟨L,grow,b,no,m,a⟩ := this
    obtain ⟨K,h,le,rest⟩ := firstTogether (Subset.refl _) grow no m a (fun _ x => x)
    exact ⟨K,h,by omega,rest⟩
  obtain ⟨⟨L,k,done⟩,⟨B,b,absent,open'⟩⟩ := (bothNeeded (Subset.refl _) out).mp ok
  by_cases can : canMake s z
  · obtain ⟨x,hx,y,hy,on,eq⟩ := can
    obtain ⟨A,grow,cost,e⟩ := harvest (Subset.refl s) B
    rw [union_eq_right.mpr (startSub ..)] at e
    have h := (sizeOf grow).2
    exact ⟨A,grow,by omega,by rw [e];exact absent,⟨x,h hx,y,h hy,on,eq⟩,by rw [e];exact open'⟩
  obtain ⟨A,grow,cost,e⟩ := harvest (Subset.refl s) L
  have present : z ∈ run s A := by
    rw [e];exact mem_union.mpr (.inr (endSub _ _ (done (mem_singleton_self ..))))
  obtain ⟨K,h,le,no,able⟩ := untilMade out grow present
  exact ⟨K,h,by omega,no,able,opensBeforeProduct (Subset.refl _) (sizeOf h).2 can able⟩

end JointDecision.Attempts.Futures
