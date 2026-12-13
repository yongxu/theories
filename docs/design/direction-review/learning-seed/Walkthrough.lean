import SeedThree
import SeedTight
import SeedRetain
import SeedRing
import SeedPractice

/-! Small executable witnesses, kept separate from the kernel proofs. -/
namespace Seed.Example
open Counter Coupling

def trace {A O R : Type} (f : List A → O) (s : List A) :
    Session A O R → List (Nat × O)
  | .finish _ => []
  | .probe w next =>
    let t := s ++ w
    (t.length, f t) :: trace f t (next (f t))

def sequenceOf (f : List Unit → Bool) (count : Nat) :=
  (List.range count).map fun t => f (wait t)

def current (w : List Bool) := w.foldl (fun _ a => a) false

def ensure (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw (IO.userError what)

def handovers : IO Unit := do
  let order := Interval.switches.letters
  ensure (order.length == 256) "局部调度表枚举不全"
  let initial : Interval.Run := ⟨0,answers (clock 2),none⟩
  let mut r := initial
  let mut transitions : List Nat := []
  for i in List.range 98 do
    let next := Interval.step order r
    if next.number != r.number then
      ensure (r.source [] && next.source [] && next.memory.isNone) "交接处未对齐或记录未清空"
      transitions := transitions ++ [i+1]
    r := next
  ensure (transitions == [6,16,98] && r.number == 3) "多代交接时刻不符"
  IO.println s!"从空记录找接法。累计读数达到 {transitions} 时依次建成三代。"
  let valid := pulse 0 2
  let stuck := Interval.stuck 2
  let correct := Interval.run order ⟨0,valid,none⟩ 4
  let mistaken := Interval.run order ⟨0,stuck,none⟩ 4
  ensure (correct.number == 1 && mistaken.number == 1 &&
    sequenceOf correct.source 12 == sequenceOf mistaken.source 12 &&
    stuck (wait 4) && !(mistaken.source [()])) "未重现同样的后来与不同的来处"
  let altered := Interval.prepend (pulse 2 1)
  let check := Interval.retain order 2
  let (goodEnd,some child) := check.run valid [] | throw (IO.userError "正确来源未交接")
  let (badEnd,stop) := check.run altered []
  ensure (goodEnd.length == 6 && badEnd.length == 5 && stop.isNone &&
    (check.run stuck []).2.isNone && sequenceOf child 12 == sequenceOf correct.source 12)
    "检验、拒绝或再对齐错误"
  IO.println s!"第二次亮后核两步。正常来源在 {repr (trace valid [] check)} 交接。"
  IO.println s!"最后一拍才分开的来源在 {repr (trace altered [] check)} 停止。"
  let unsafeCheck := Interval.retain order 1
  ensure ((unsafeCheck.run altered []).2.isNone) "末端实际读数应推翻这个过小上界下的建议"

def traceRing : IO Unit := do
  let order := Interval.switches.letters
  let check := Interval.retain order 2
  let forward := Ring.light ReturnMap.across
  let backwards := Ring.light ReturnMap.reverseRing
  let (path,some child) := check.run forward [] | throw (IO.userError "四环未交接")
  let (other,some reverseChild) := check.run backwards [] | throw (IO.userError "反向环未交接")
  let lit := (List.range 33).filter fun n => child (wait n)
  let inherited := (List.range 9).filter fun n => Interval.sample 4 child (wait n)
  ensure (path.length == 8 && other == path && lit == [0,16,32] && inherited == [0,4,8])
    "跨尺度读回有误"
  ensure ((List.range 9).all fun n =>
    Interval.sample 4 child (wait n) == forward (path ++ wait n) &&
    Interval.sample 4 reverseChild (wait n) == backwards (other ++ wait n)) "旧节律错位"
  IO.println s!"正反四环均在第 {path.length} 拍交接。子机逐拍读在 {lit} 亮，每四拍读一次在 {inherited} 亮。"
  let erase := (Ring.observed none ReturnMap.across Ring.eraseTest,
    Ring.observed none ReturnMap.reverseRing Ring.eraseTest)
  let moved := (Ring.observed (some ReturnMap.a) ReturnMap.across Ring.moveTest,
    Ring.observed (some ReturnMap.a) ReturnMap.reverseRing Ring.moveTest)
  ensure (erase == (false,true) && moved == (true,false)) "变换许可后没有分开"
  IO.println s!"按正环、反环排列。擦除试验读到 {repr erase}，移回试验读到 {repr moved}。"

def demos : IO Unit := do
  let f := answers (clock 2)
  let session := learn unary Loss.bits 2
  let (s,b) := session.run f []
  IO.println s!"沿一条经历观察 (累计步数, 读数) {repr (trace f [] session)}"
  let pred := b.predict unary 2
  let names := index unary 2 pred
  let long := (List.range 25).all fun n => pred (wait n) == f (s ++ wait n)
  ensure (names == 3 && long) "离线预测未通过"
  IO.println s!"停在第 {s.length} 步。学得 {names} 类。撤掉来源后 0 至 24 步与来源逐一相符。"
  let some policy := Family.synth unary Loss.bits false 2 Three.casesOf [] |
    throw (IO.userError "没有合用的追问")
  for j in [0,1,2] do
    let candidate := Three.phase (wait j)
    let (p,recording) := policy.run candidate []
    ensure ((List.range 12).all fun n =>
      recording.predict unary 2 (wait n) == candidate (p ++ wait n)) "候选分支交付错误"
    IO.println s!"可能起相 {j}，同一程序实际问了 {repr (trace candidate [] policy)}"
  let mut live := s
  let mut book := b
  for side in [false,true,true,false] do
    let some offer := book.propose unary 2 | throw (IO.userError "未找到可交接的试探")
    let step := nextHistory live offer side
    let obs := f step
    let some (guessed,handed) := book.receive unary 2 offer obs |
      throw (IO.userError "拒收")
    ensure (guessed == side) "判错"
    ensure ((List.range 16).all fun t => handed.predict unary 2 (wait t) == f (step ++ wait t))
      "交接后预测错误"
    let label := if guessed then "右" else "左"
    let light := if obs then "亮" else "暗"
    IO.println s!"两条准备路径长 {offer.left.length}、{offer.right.length}。再走一步读到{light}，判为{label}支。"
    book := handed
    live := step
  let old := record Loss.bits 1 current
  let same := old.name Loss.bits 1 [] == old.name Loss.bits 1 [false]
  let fail := old.objection Loss.bits 1 [] [false]
  ensure (same && fail == some ([true],[])) "漏掉换前史的反例"
  IO.println s!"空操作与关灯从初态同名。程序给出的 (前史, 后续) 反例 {repr fail}"
  let left := sequenceOf (pulse 3 3) 7
  let right := sequenceOf (pulse 3 2) 7
  ensure (left.take 6 == right.take 6 && left != right) "缺少深度反例"
  IO.println s!"两只计数器在 0 至 6 步的读数 {left} 与 {right}"
  let d : Device Unit Bool := ⟨2,f⟩
  ensure ((d.replace unary Loss.bits [together]).isNone) "同走不该被选中"
  let some wire := b.select unary 2 [together,triggered] |
    throw (IO.userError "漏选接法")
  ensure ((wire.send false false ()).2.isNone && (wire.send true false ()).2.isSome)
    "接法有误"
  let some c := generationsOf unary Loss.bits (fun _ => [together,triggered]) d 1 |
    throw (IO.userError "接续中断")
  let next := c.law
  let num := index unary (squareBound 2) next
  let flashes := (List.range 20).filter fun t => next (wait t)
  ensure (num == 9 && flashes == [4,13]) "新一代读数有误"
  IO.println s!"只给同步接法时无方案。加入触发接法后，学得 {num} 类，前 20 拍在 {flashes} 亮。"
  handovers
  traceRing

end Seed.Example

def main : IO Unit := Seed.Example.demos
