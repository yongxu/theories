import Init

set_option autoImplicit false

/-!
# 到期的必答与中途的误答

只从读数作答。时间或身份若未进入读数，就无法单独调用。这里允许沉默，只有到期才必须有人应答。
局部律是否产生了这种读数与胜任条件要在具体系统里另证。
定理判的是单次响应规则在数学上是否存在，未要求可计算、最省内存或能自行学会。
证明从每个到期情形选出一位实际响应者，只保留这些读数，撤掉其他响应不会增加冲突。反向就用这些读数触发。
-/

namespace Readiness

universe u v w w'

/-- 规则 `π` 可行，指在场响应者必胜任且至多一人，到期时至少一人响应。 -/
def Works {H : Type u} {I : Type v} {V : Type w}
    (here : H → I → Prop) (view : H → I → V) (ok : H → I → Prop) (due : H → Prop)
    (π : V → Prop) : Prop :=
  (∀ h i, here h i → π (view h i) → ok h i) ∧
  (∀ h i j, here h i → here h j → π (view h i) → π (view h j) → i = j) ∧
  (∀ h, due h → ∃ i, here h i ∧ π (view h i))

/-- 可行规则存在，当且仅当能为每个到期情形选定一位在场者，且其读数集 `T` 全局安全、至多一人命中。 -/
theorem exists_works_iff {H : Type u} {I : Type v} {V : Type w}
    (here : H → I → Prop) (view : H → I → V) (ok : H → I → Prop) (due : H → Prop) :
    (∃ π : V → Prop, Works here view ok due π) ↔
    ∃ f : {h : H // due h} → I,
      let T : V → Prop := fun v => ∃ d : {h : H // due h}, view d.1 (f d) = v
      (∀ d : {h : H // due h}, here d.1 (f d)) ∧
      (∀ h i, here h i → T (view h i) → ok h i) ∧
      (∀ h i j, here h i → here h j → T (view h i) → T (view h j) → i = j) := by
  constructor
  · intro ⟨π, hok, huniq, hdue⟩
    cases Classical.axiomOfChoice (fun d : {h : H // due h} => hdue d.1 d.2) with
    | intro f hf =>
      have hTπ : ∀ v, (∃ d : {h : H // due h}, view d.1 (f d) = v) → π v := by
        intro v ⟨d, hv⟩; rw [← hv]; exact (hf d).2
      refine ⟨f, ?_, ?_, ?_⟩
      · intro d; exact (hf d).1
      · intro h i hi hT; exact hok h i hi (hTπ (view h i) hT)
      · intro h i j hi hj hTi hTj
        exact huniq h i j hi hj (hTπ (view h i) hTi) (hTπ (view h j) hTj)
  · intro ⟨f, hf, hTok, hTuniq⟩
    refine ⟨fun v => ∃ d : {h : H // due h}, view d.1 (f d) = v, hTok, hTuniq, ?_⟩
    intro h hd
    exact ⟨f ⟨h, hd⟩, hf ⟨h, hd⟩, ⟨⟨h, hd⟩, rfl⟩⟩

/-- 若到期情形 `h` 在场合格者只能是 `i`，而另一时刻在场的 `j` 读数相同却不胜任，则无可行规则。 -/
theorem no_works_of_forced_clash {H : Type u} {I : Type v} {V : Type w}
    {here : H → I → Prop} {view : H → I → V} {ok : H → I → Prop} {due : H → Prop}
    {h h' : H} {i j : I} (hdue : due h) (honly : ∀ k, here h k → ok h k → k = i)
    (hj : here h' j) (hsame : view h' j = view h i) (hbad : ¬ ok h' j) :
    ¬ ∃ π : V → Prop, Works here view ok due π := by
  intro ⟨π, hok, _, hdueπ⟩
  cases hdueπ h hdue with
  | intro k hk =>
    have hki : k = i := honly k hk.1 (hok h k hk.1 hk.2)
    have hπj : π (view h' j) := by rw [hsame, ← hki]; exact hk.2
    exact hbad (hok h' j hj hπj)

/-- 若 `view` 可由更细读数 `view'` 经函数 `f` 得到，则 `view` 足够时 `view'` 也足够。 -/
theorem exists_works_of_refinement {H : Type u} {I : Type v} {V : Type w} {V' : Type w'}
    {here : H → I → Prop} {view : H → I → V} {view' : H → I → V'}
    {ok : H → I → Prop} {due : H → Prop} (f : V' → V)
    (hfactor : ∀ h i, view h i = f (view' h i))
    (hworks : ∃ π : V → Prop, Works here view ok due π) :
    ∃ π' : V' → Prop, Works here view' ok due π' := by
  cases hworks with
  | intro π hπ =>
    refine ⟨fun v' => π (f v'), ?_, ?_, ?_⟩
    · intro h i hi hact; rw [← hfactor h i] at hact; exact hπ.1 h i hi hact
    · intro h i j hi hj hacti hactj
      rw [← hfactor h i] at hacti; rw [← hfactor h j] at hactj
      exact hπ.2.1 h i j hi hj hacti hactj
    · intro h hd
      cases hπ.2.2 h hd with
      | intro i hi =>
        refine ⟨i, hi.1, ?_⟩
        change π (f (view' h i))
        rw [← hfactor h i]
        exact hi.2

end Readiness

#print axioms Readiness.exists_works_iff
#print axioms Readiness.no_works_of_forced_clash
#print axioms Readiness.exists_works_of_refinement
