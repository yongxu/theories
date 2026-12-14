# 一项只有一个描述时，是否与旧证明逐对同答？

2026-12-14 · [回到选择与关切](ENDS.zh.md#choices) · [从多种可达结果读比较](EvidenceClosure.lean#L127)

关切形成线独立提交 `bb3735131ac6e53457a65ceff76fbf076bca0d78` 的 `docs/design/direction-review/formation-of-concern/Choice.lean` 允许同一描述对应多个选项。每次观察至少确认一个入选项，另记哪些项确实可选、哪些遭到明确排除。描述上的比较只需自反和传递，入选者须至少与每个可选项一样好。

下证用该提交的原定义。先把每条记录的三个集合交给[菜单证明](SignedChoices.lean#L32)，证明两套“能解释”完全等价。再证明更强的一句，对任意两项，沿原记录的比较可达，恰好等于从单一描述出发按后果的覆盖规则能推出比较。这一步无须先假设整份记录一致。描述相同的多项可能互相替代。改成每项有多个可达结果，几项合起来才盖住另一项的情形就会出现，原来的单条路径不再够用。

在能读到上述本地对象的仓库，从根目录运行 `docs/design/direction-review/transfer-lean/check.sh --concern`。脚本只读出那一版的原件，在临时目录编译下面这段证明。常规检验和 `--ends` 均不依赖该独立分支。

```lean
import Choice
import SignedChoices

set_option autoImplicit false
namespace ConcernTransfer

open SignedChoices EvidenceClosure
universe u v
variable {X : Type u} {Z : Type v} (d : X → Z) (H : Concern.History X)

abbrev Seen := {o : Concern.Record X // H o}
def menu (i : Seen H) := i.val.offered
def pick (i : Seen H) := i.val.picked
def reject (i : Seen H) := i.val.rejected
def outcome (x : X) (z : Z) := d x = z

theorem anchors : Anchored (menu H) (pick H) (reject H) :=
  ⟨fun i _ h => i.val.pickOffered h,fun i _ _ => i.val.somePick⟩

theorem menus : Concern.Fits d H ↔ Ranked (menu H) (pick H) (reject H) d := by
  constructor
  · rintro ⟨r,law,h⟩
    exact ⟨r,law.refl,fun _ _ _ => law.chain,
      fun i => (h _ i.property).1,fun i => (h _ i.property).2⟩
  · rintro ⟨r,self,chain,yes,no⟩
    exact ⟨r,⟨self,fun {a b c} => chain a b c⟩,
      fun o h => ⟨yes ⟨o,h⟩,no ⟨o,h⟩⟩⟩

theorem fits : Concern.Fits d H ↔
    Fits (fun _ => True) (Hits (outcome d))
      (positive (menu H) (pick H)) (negative (pick H) (reject H)) := by
  have eq : Hits (outcome d) = fun x (p : Z → Prop) => p (d x) := by
    funext x p
    exact propext ⟨fun ⟨_,e,yes⟩ => (show d x = _ from e).symm ▸ yes,fun h => ⟨_,rfl,h⟩⟩
  rw [menus,rankedIff,byEndsIff _ _ _ (anchors H),eq]

theorem path (a b : X) :
    Forced (outcome d) (positive (menu H) (pick H)) a b ↔
      Concern.Path d H (d a) (d b) := by
  constructor
  · intro forced
    refine forced (fun x => Concern.Path d H (d a) (d x)) ⟨?_,?_⟩ (.here _)
    · rintro x y ⟨i,p,m⟩ h
      exact .step h i.property p m
    · intro y cov
      obtain ⟨x,h,e⟩ := cov (d y) rfl
      exact (show d x = d y from e) ▸ h
  · intro h V closed va
    have same {x y : X} (vx : V x) (eq : d x = d y) : V y :=
      closed.cover y fun _ p => ⟨x,vx,eq.trans p⟩
    have lift : ∀ z, Concern.Path d H (d a) z → ∀ y, d y = z → V y := by
      intro z hz
      induction hz with
      | here => exact fun _ e => same va e.symm
      | @step x y o _ ho px my ih =>
        exact fun _ e => same (closed.follow _ _ ⟨⟨o,ho⟩,px,my⟩ (ih _ rfl)) e.symm
    exact lift _ h b rfl

#print axioms anchors
#print axioms menus
#print axioms fits
#print axioms path
end ConcernTransfer
```
