import RoleReading

/-!
# The price of starting without a distinction

No assumption here that the two equal readings induce the same response.
At either tie, every common stationary defense of the paid rotation must
risk a double inward draw. We first eliminate resting and investing the
inner light, using the full five-action menu.
-/

namespace RoleRisk

open RoleCycle RoleOptions RoleGame RoleHorizon RoleReading Filter
noncomputable section

variable {d a X Y c t i : ℝ} {r : Stage → Mix} {v : Stage → ℝ}

/-- Strict region. -/
structure Region (d a : ℝ) : Prop extends Terms d a where
  priced : 0 < a
  strict : Interior d a

theorem Region.date (h : Region d a) : 0 < d := by
  apply h.time.lt_of_ne
  intro e
  have := h.strict.1
  rw [← e,strip,second,zero_mul,zero_mul,add_zero] at this
  exact one_pos.not_gt this

theorem Region.slow (h : Region d a) : a + d*second d < second d := by
  have z := (div_lt_iff₀ (sub_pos.mpr h.finite)).mp h.strict.2
  linarith

theorem Region.min (h : Region d a) : 1 < strip d a :=
  lt_add_of_pos_right _ (mul_pos h.date h.priced)

theorem Region.less (h : Region d a) : a < 1 := by
  have b := h.slow
  linarith [h.toTerms.bounds.2.1,h.toTerms.renew]

private theorem support {p : Mix} {f : Act → ℝ} (m : Legal p) (up : ∀ x, f x ≤ c)
    (avgEq : avg p f = c) :
    (p.rest = 0 ∨ f .rest = c) ∧ (p.outer = 0 ∨ f .outer = c) ∧
    (p.inner = 0 ∨ f .inner = c) ∧ (p.saveOuter = 0 ∨ f .saveOuter = c) ∧
    (p.saveInner = 0 ∨ f .saveInner = c) := by
  have z := congrArg (· * c) m.total
  have g {b w : ℝ} (u : 0 ≤ b) (k : w ≤ c) : 0 ≤ b*(c-w) := mul_nonneg u (sub_nonneg.mpr k)
  have a₀ := g m.idle (up .rest)
  have a₁ := g m.slow (up .outer)
  have a₂ := g m.fast (up .inner)
  have a₃ := g m.fund (up .saveOuter)
  have a₄ := g m.spare (up .saveInner)
  unfold avg at avgEq
  have get {b w : ℝ} (e : b*(c-w) = 0) : b = 0 ∨ w = c :=
    (mul_eq_zero.mp e).imp id (fun j => (sub_eq_zero.mp j).symm)
  exact ⟨get (by linarith),get (by linarith),get (by linarith),
    get (by linarith),get (by linarith)⟩

theorem residualValue (h : Terms d a) (ok : Checks d a r v) : v (.spent true true) = a := by
  have high : v (.spent true true) ≤ a :=
    le_of_tendsto (ok.2.2 _ []).1 (Eventually.of_forall fun n => residual h ok.1 [] true true n)
  have low := (ok.2.2 (.spent true true) []).2 alwaysOut (fun _ _ => legalOuter) 1
  rw [returns] at low
  have eq : ∀ x : Act, returns d a r alwaysOut [(Act.outer,x)]
      (next (.spent true true) .outer x) 0 = 0 := fun _ => rfl
  change avg (choose .outer) _ ≤ _ at low
  rw [chooses] at low
  simp only [eq,mul_zero,add_zero] at low
  rw [(ok.1 _).constant] at low
  exact high.antisymm low

theorem collapseMix (h : Region d a) (ok : Checks d a r v) (b : Bool) :
    let p := r (.ready b b)
    p.rest = 0 ∧ p.saveInner = 0 := by
  let p := r (.ready b b)
  let q := reply d a r v (.ready b b)
  have law : Legal p := ok.1 _
  have opt := optimal ok (.ready b b)
  obtain ⟨rest,_,_,_,pay⟩ := support law opt.1 opt.2
  have first : q .outer = q .rest + a := by
    have m := congrArg (· * a) law.total
    unfold p at m
    unfold q
    simp [reply,avg,RoleCycle.flip,income,pocket,price,cut,pledge,next,WorkReserve.inside]
    linarith
  refine ⟨rest.resolve_right (fun k => ?_),?_⟩
  · have bound : q .outer ≤ v (.ready b b) := opt.1 _
    change q .rest = _ at k
    linarith [h.priced]
  rcases pay with none | paid
  · exact none
  have more : q .saveOuter - q .saveInner =
      p.inner*d*(RoleOptions.first d - a) + p.saveInner*d*(v (.ready true true) - a) := by
    have w := (rotationValue h.toTerms ok).1
    have last := residualValue h.toTerms ok
    unfold p q
    simp [reply,avg,RoleCycle.flip,income,pocket,price,cut,pledge,next,WorkReserve.inside,w,last]
    ring
  by_contra nonzero
  have large : a < v (.ready true true) :=
    (h.less.trans h.min).trans_le (outsideOptions h.toTerms ok.1 (ok.2.2 _)).1
  have plus := mul_pos (mul_pos (law.spare.lt_of_ne (Ne.symm nonzero)) h.date)
    (sub_pos.mpr large)
  have low := mul_nonneg (mul_nonneg law.fast h.time)
    (sub_nonneg.mpr (h.order.trans h.toTerms.bounds.2.2))
  have bound : q .saveOuter ≤ v (.ready b b) := opt.1 _
  change q .saveInner = _ at paid
  linarith

/-- c is the value of this tie, X and Y are the two possible tie
continuations. Only the response of the other holder is averaged. -/
structure Response (d a X Y c t i : ℝ) : Prop where
  paid : 0 ≤ t
  grab : 0 < i
  small : i < 1
  sum : i ≤ 1-t
  takes : againstInner d a X t i = c
  invests : againstSave d Y t ≤ c
  pays : t = 0 ∨ againstSave d Y t = c
  canKeep : againstOuter d a X t ≤ c
  keeps : i = 1-t ∨ againstOuter d a X t = c

private theorem table (h : Terms d a) (ok : Checks d a r v) (b : Bool)
    (mix : r (.ready b b) = openMix t i) :
    let q := reply d a r v (.ready b b)
    let X := v (.ready false false)
    q .inner = againstInner d a X t i ∧ q .outer = againstOuter d a X t ∧
    q .saveOuter = againstSave d (v (.ready true true)) t := by
  obtain ⟨w,l⟩ := rotationValue h ok
  have e := congrArg (t * ·) h.renew
  have f : (1-t-i)*d*first d = (1-t-i)*second d := by rw [second]; ring
  have g : i*d*first d = i*second d := by rw [second]; ring
  have last := residualValue h ok
  dsimp only
  simp [reply,avg,RoleCycle.flip,mix,openMix,price,income,pocket,cut,pledge,next,
    WorkReserve.inside,w,l,last,againstInner,againstOuter,againstSave,strip]
  constructor
  · linarith
  · constructor <;> linarith

theorem response (h : Region d a) (ok : Checks d a r v) (b : Bool) :
    ∃ t i, r (.ready b b) = openMix t i ∧
      Response d a (v (.ready false false)) (v (.ready true true)) (v (.ready b b)) t i := by
  let p := r (.ready b b)
  let c := v (.ready b b)
  let t := p.saveOuter
  let i := p.inner
  have law : Legal p := ok.1 _
  obtain ⟨idle,spare⟩ := collapseMix h ok b
  change p.rest = 0 at idle
  change p.saveInner = 0 at spare
  have mass : p.outer = 1-t-i := by unfold t i; linarith [law.total]
  have mix : r (.ready b b) = openMix t i := by
    change p = _
    have rebuild : p = Mix.mk p.rest p.outer i t p.saveInner := rfl
    exact rebuild.trans (by rw [idle,mass,spare]; rfl)
  obtain ⟨inner,outer,save⟩ := table h.toTerms ok b mix
  have opt := optimal ok (.ready b b)
  obtain ⟨_,O,I,P,_⟩ := support law opt.1 opt.2
  rw [outer,mass] at O
  rw [inner] at I
  rw [save] at P
  have keep : i = 1-t ∨ againstOuter d a (v (.ready false false)) t = c :=
    O.imp (fun e => (sub_eq_zero.mp e).symm) id
  have sum : i ≤ 1-t := sub_nonneg.mp (mass ▸ law.slow : 0 ≤ 1-t-i)
  have high := inner.ge.trans (opt.1 .inner)
  have lower : 0 < i := by
    apply law.fast.lt_of_ne
    intro no
    change 0 = i at no
    rcases keep with all | some
    · have one : t = 1 := by linarith
      exact equalFund h.toTerms ok h.priced b (mix.trans (by
        rw [one,← no]
        simp [openMix,fund]))
    · unfold c at some
      rw [← no] at high
      unfold againstInner at high
      unfold againstOuter at some
      have e := congrArg (t * ·) h.toTerms.renew
      linarith [h.less]
  have upper : i < 1 := by
    have paid : 0 ≤ t := law.fund
    apply (sum.trans (sub_le_self _ paid)).lt_of_ne
    intro no
    have none : t = 0 := by linarith
    exact equalTurn h.toTerms ok h.strict.1 b (mix.trans (by
      rw [none,no]
      simp [openMix,turn]))
  exact ⟨t,i,mix,law.fund,lower,upper,sum,I.resolve_left lower.ne',
    save.ge.trans (opt.1 _),P,outer.ge.trans (opt.1 _),keep⟩

#print axioms residualValue
#print axioms collapseMix
#print axioms response

end
end RoleRisk
