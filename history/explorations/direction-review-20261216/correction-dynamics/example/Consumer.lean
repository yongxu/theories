import Results

/-!
在 correction-dynamics/ 调用 README.zh.md#check 的 check.py --keep 后，
下列命令单独编译这份下游证明。out 是已保留的输出目录的绝对路径。
如使用了 --mathlib-from，把 cd 一行改为进入那个同版 formal/ 目录。

    example="$PWD/example/Consumer.lean"
    cd ../../../../formal
    export LEAN_PATH="$out"
    for p in .lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$p"; done
    lean -j1 -DwarningAsError=true "$example"

这里的推理只用已导入的证明。最后一项把两个方向放在同一台保管机上，
接手前只作免费保管，接手后只读新到的公开消息。
-/

open Correction Correction.Paid Study Signal Becoming ConstructiveSynthesis.PartialObs

namespace Reuse

abbrev clear : Setup := ⟨true, true, 2, 2⟩
abbrev masked : Setup := ⟨false, true, 2, 2⟩

#guard checkProgram clear
#guard !checkProgram masked
#guard !checkProgram ⟨true, false, 2, 2⟩
#guard !checkProgram ⟨true, true, 3, 1⟩

/-- 同一个公开程序在两个起点都能走。每个起点至少有一条真实的无限经历。 -/
theorem starts (i : Bool) :
    ∃ p : Nat → Place, p 0 = (initialCell clear, start clear i) ∧
      (work clear).Path (rule clear false) p :=
  ((verified clear).1.mp (by decide +kernel)).1.extendsPath (.start ⟨rfl, initial clear i⟩)

/-- 从任何一拍出发，对该程序的每一条经历，
沿当下的线能找到同一处，那里旧事终了，使用的结果交给新的开端，
按原定义又有生生与不息。delivered 同时要求逐户到账和查验重新可做。 -/
theorem onThisLine (i : Bool) (p : Nat → Place)
    (atStart : p 0 = (initialCell clear, start clear i))
    (steps : (work clear).Path (rule clear false) p) (t : Nat) :
    ∃ n, t ≤ n ∧ «所及» Steps.next ((work clear).grain p) t n ∧
      «亡» Steps.next ((work clear).grain p) n ∧
      «生» Steps.next ((work clear).grain p) (n+1) ∧
      delivered clear (p n).2 (rule clear false (p n).1) (p (n+1)).2 ∧
      «生生» Steps.next ((work clear).grain p) n ∧ ¬ «息» Steps.next ((work clear).grain p) n := by
  have good := (verified clear).1.mp (by decide +kernel)
  exact good.handoff (by rw [atStart]; exact ⟨rfl, initial clear i⟩) steps t

/-- 标记可以免费保管，但查到的那一位被遮住。
所有日期都能找出安全程序，没有一天能靠同样的公开史保证交接。 -/
theorem canWait (n : Nat) :
    (∃ π : List (Sigma H) → Act,
      SafeFrom ((Storage.stored masked).game (fun _ => True)) (Storage.atDate masked n) π) ∧
    (¬ ∃ π : List (Sigma H) → Act,
      ((Storage.stored masked).byHistory (question masked) n).Produces
        (fromBelief (Storage.atDate masked n)) π) :=
  Storage.separation masked (by decide) (by decide) rfl n

/-- 四起点原菜单，先按起点选定工作。两个分别可达的最小损失不能合取。 -/
theorem twoLosses : ¬ ∃ w f, Tradeoff.fits (Tradeoff.score Tradeoff.data w f) (3,14) :=
  Tradeoff.jointImpossible

#print axioms starts
#print axioms onThisLine
#print axioms canWait
#print axioms twoLosses

open Correction.Signal.Storage
noncomputable section

/-- 选择程序时先押一位。执行时只用接手以后收到的公开消息数。 -/
def guess (i : Bool) (ys : List (Sigma H)) : Act :=
  program false i ⟨ys.length, fun _ => false⟩

private theorem awake (i : Bool) (ys : List (Sigma H)) : guess i ys ≠ .wait := by
  unfold guess program
  cases phase i ys.length <;> exact fun h => nomatch h

variable (g : Setup)

private theorem transported {x v y w : Frame} {a : Act}
    (e : x.actual = y.actual) (f : v.actual = w.actual) :
    (sameWork g x v ↔ sameWork g y w) ∧
    (delivered g x a v ↔ delivered g y a w) := by
  constructor
  · have l := sameActual g e
    have r := sameActual g f
    exact ⟨fun h j => (l j).symm.trans ((h j).trans (r j)),
      fun h j => (l j).trans ((h j).trans (r j).symm)⟩
  · simp only [delivered, funded, enabled, e, f]

variable (hidden : g.report = false) (permit : g.permit = true)
  (left : 2 ≤ g.left) (right : 2 ≤ g.right)
include hidden permit left right

/-- 免费保存任意多拍，再接手。两种程序用同一份公共记录和同一组可能起点。
若事先猜对了，非等待操作逐项重用旧程序的支付、读数和交付证明。 -/
theorem individually (n : Nat) (i : Bool) :
    ((stored g).byHistory (question g) n).succeeds (guess i)
      (atDate g n, kept g n i) := by
  let D : Place → Prop := (· = (initialCell g, start g i))
  let π := rule g i
  have good : (work g).Produces D π :=
    works g i permit left right i (fun _ => rfl)
  have old := Signal.covers good.1
  let ys := (stored g).publicList n
  let matchesOld (y : Place) := n ≤ y.2.time ∧ ∃ x : Place,
      (work g).Reached D π x ∧ visible x.1 x.2 ∧
      x.2.actual = y.2.actual ∧ x.2.time = (ys y).length
  let c := { proofFor g D π with domain := matchesOld }
  apply Course.Covers.sound (c := c)
  constructor
  · rintro _ rfl
    refine ⟨le_rfl, (initialCell g, start g i), .start rfl,
      ⟨initial g i, by rintro _ ⟨_,_,rfl⟩; rfl⟩, rfl, ?_⟩
    change 0 = ((stored g).history n n (blank n)).length
    rw [emptyHistory]; rfl
  intro y hy
  obtain ⟨le,x,hx,vis,e,t⟩ := hy
  let a := guess i (ys y)
  have active : a ≠ .wait := awake i (ys y)
  have choice : π x.1 = a := by
    rw [show π x.1 = _ from publicAction g i vis, hidden]
    simp only [a,guess,program,recordOf,t, Bool.false_eq_true, if_false]
  have previous : (work g).valid (proofFor g D π) x (π x.1) := old.2 x hx
  rw [choice] at previous
  constructor
  · apply (enabledHere g y.2 a).mpr
    rw [activeOffer g active, ← e]
    exact (enabled g x.2 a).mp previous.1
  intro w edge
  have step : (stored g).move.step y.2 a w.2 := edge.1
  obtain ⟨b,issue,pay,endAt⟩ := (actual g).mp step
  rw [activeOffer g active] at issue
  let v := arrive g x.2 b
  have before : (machine g).move.step x.2 a v :=
    (receipt g).mpr ⟨b, e.symm ▸ issue, e.symm ▸ pay, rfl⟩
  have f : v.actual = w.2.actual := by
    rw [endAt]
    exact congrArg (fun z => post z b) e
  let next := (machine g).advance x a v
  have keep := previous.2 next ⟨before, rfl⟩
  have time := (stored g).longer le step
  constructor
  · refine ⟨time.1, next, keep.1, ?_, f, ?_⟩
    · exact ⟨⟨x.2,vis.1,before,rfl⟩, fun _ ⟨_,_,_,eq⟩ => eq⟩
    · change x.2.time + 1 = ((stored g).history n w.2.time w.2.record).length
      rw [time.2,List.length_append,t]
      rfl
  · obtain ⟨same,paid⟩ := transported g (a := a) e f
    have h := keep.2
    change (¬ sameWork g x.2 v → delivered g x.2 a v ∧
      ¬ (∃ j, x.2.actual.body = .marked j) ∧ (∃ j, v.actual.body = .marked j)) ∧
      (sameWork g x.2 v → remaining v.actual.body < remaining x.2.actual.body) at h
    rw [same,paid,e,f] at h
    exact h

/-- 同一台保管机、同一日期与初始信息。每个真实起点各有可行的公开史程序，
但没有一个能同时保证两边交接。 -/
theorem noCommonHistory (n : Nat) :
    (∀ i, ∃ τ, ((stored g).byHistory (question g) n).succeeds τ
      (atDate g n, kept g n i)) ∧
    ¬ ∃ τ, ∀ i, ((stored g).byHistory (question g) n).succeeds τ
      (atDate g n, kept g n i) := by
  refine ⟨fun i => ⟨guess i, individually g hidden permit left right n i⟩, ?_⟩
  rintro ⟨τ,h⟩
  have l : 0 ≤ g.left := by omega
  have r : 0 ≤ g.right := by omega
  apply (Storage.separation g l r hidden n).2
  refine ⟨τ, Course.pointwise.mpr ?_⟩
  rw [Storage.starts g l r n]
  rintro _ ⟨i,rfl⟩
  exact h i

end
#print axioms noCommonHistory
end Reuse
