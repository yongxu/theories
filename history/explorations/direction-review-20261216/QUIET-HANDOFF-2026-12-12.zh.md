# 我再看清一点，你还看得出刚才发生了什么吗？

2026-12-12　[从一次接手到共同创造未来](ROADMAP-2026-12-12.zh.md#whole) · [两次来访](encounter-reference/TIMING.zh.md) · [从四份回执学到的读法](LEARNING-FROM-CONTACT-2026-12-12.zh.md) · [逐步证明](QuietHandoff.lean)

两个人接班。先来的人要弄清，**这里再碰一下，右边还会亮吗？** 后来的人要知道，**刚才那一访和我这一访，主碰的是同一处吗？**

给前一访两拍时间交班。要让第一位每次都答对，按下文的读法和期限，就会使第二位无法只凭交班后留下的两条线查明上次主碰的来历。只要在等之前记下一格的亮暗，再把它交给第二位，两人就都能答对。

## 先站在后来者的位置

已建立参照，固定探头原来是暗的。你接班时它仍暗，读完这一访它亮了。上一位答过「这里再碰，右边会灭」。你能断定这次与上次同源吗？

<details>
<summary>两段符合这份交班记录的经历</summary>

固定东为参照，两次都在东线第 0 格读相位。你这一次的主碰在东。

| 上次主碰 | 上次办完时 | 交班前 | 交班时 | 你办完时 | 两次同源吗 |
|---|---|---|---|---|---|
| 东 | 亮 | 静候一拍 | 暗 | 亮 | 是 |
| 西 | 暗 | 直接交班 | 暗 | 亮 | 否 |

两次交班都发生在第 2 拍。交班时，连两条整线也逐点一样。知道上一位的判断也没用，两路那句「会灭」都对。若知道他**办完时**探头是亮是暗，或知道他曾否多等一拍，答案就分开了。

</details>

## 为什么非等不可？

沿用[同一套来访操作](EncounterStart.lean#L52)。两条线初相都取 0，先从东或西来一次，建立参照。此后足额维护。主碰到参照，一拍办完。主碰到另一处，还需查碰参照，两拍才办完。每次推进算一拍，查看、计算和补写在这一拍内完成。两拍的限期从建好参照后起算，只管前一访到交班为止。后一访照常办完即读。

第一位只在办完时看东线第 0 格、右窗（第 1、2 格至少一处亮）和第 3 格。可立即作答，也可让两线安静走一拍，再看一次。没有更早的照片、相碰记录或旧预测。所问的再碰是一次假设，只问碰后更新、尚未补写的右窗。这里没有真的多碰一次。

| 参照在哪 | 上次主碰 | 办完时的第 0 格、右窗、第 3 格 | 假如再碰东线，右窗会怎样 |
|---|---|---|---|
| 东 | 东 | 亮、亮、暗 | 灭 |
| 西 | 西 | 亮、亮、暗 | 亮 |
| 东 | 西 | 暗、亮、暗 | 灭 |
| 西 | 东 | 暗、亮、亮 | 亮 |

表中前两行是第一位分不清的经历。**任何凭这三项读数、要求每次答对的确定性办法，都必须在前两行等待。** 后两行已用完两拍，直接看第 3 格就能答。等过的两行可以用[先前拟合的读法](LearnContact.lean#L166)处理两张照片。这一拍没有补写或碰触，等待前后的问题答案相同。即使由人手写同样准确的读法，时间上的冲突也还在。

回到折叠表。那里固定了参照，改变上次主碰。这里的前两行则改变了参照。两对经历分别说明第一位为什么要等、第二位为什么会失去证据。[实际耗时](QuietHandoff.lean#L111)、[非等不可](QuietHandoff.lean#L169)和[等待后丢掉的区别](QuietHandoff.lean#L247)都从同一套动作得出。

## 你愿意改哪一处？

| 只改这一项 | 第一位怎么做 | 第二位怎么判断同源 |
|---|---|---|
| [多留一位](QuietHandoff.lean#L264) | 办完时先记下第 0 格，再按原来办法决定是否等 | 这一位等于自己办完时的第 0 格，就同源 |
| [限期放到三拍](QuietHandoff.lean#L276) | 一拍办完或两拍办完，都再静候一拍 | 自己办完时第 0 格亮，就同源 |
| [多看第 4 格](QuietHandoff.lean#L289) | 第 3、4 格有一处亮就答亮，两路都立即交班 | 自己办完时第 0 格暗，就同源 |

后两行说法相反，因为两路一律多等一拍会把灯的亮暗对调。可以自己试着推一次。若只把交班时的读数多抄一份，哪两条经历仍分不开？

第一位所需的取证，改变了第二位据以判断的世界。这里给定了两个人、各自的问题、读数范围和可用的动作。一位额外记录和多一拍时间分别足够。谁能要求留下它、怎样让人相信记录的来源、如何协商代价都还要另查。若读者可以改动写法、预先看清参照或看到访程本身的用时，须重算。另见[另一个人怎样让出安静的一拍](WHO-KEEPS-A-TICK-2026-12-12.zh.md)，那里第一次相碰后的安排不同。

## 怎样复核

[QuietHandoff.lean](QuietHandoff.lean) 的 `time` 沿实际分支数推进指令，`forced` 穷尽许可的确定性取证办法，`loss` 调用两访碰撞证明。只有用到第二张照片的分支调用学出的读法。九项查询均报告无公理依赖。数学结论和计时约定经独立跨模型只读审阅。未把此处的短题当作读者实测。

从仓库根目录运行。复用同版主干编译结果。若已有同版 `VisitTiming`、`LearnContact` 及其依赖，可令 `ENCOUNTER_LIB` 指向所在目录，跳过依赖重编。

```sh
(
  set -eu
  root=$PWD
  d=$root/docs/design/direction-review
  out=$(mktemp -d)
  trap 'rm -r -- "$out"' EXIT
  mkdir -p "$out/reports"
  cd formal
  export LEAN_PATH="$out:${ENCOUNTER_LIB:-$out}:$PWD/.lake/build/lib/lean"
  export WEN_BRIDGES_REPORT_DIR="$out/reports"
  if [ -z "${ENCOUNTER_LIB:-}" ]; then
    mkdir -p "$out/WenBridges/Export"
    cp "$root/wen/bridges/export/NativeCorpus.lean" "$out/WenBridges/Export/"
    for m in Common ExactSummaryIffFibers; do
      cp "$root/wen/bridges/$m.lean" "$out/WenBridges/"
    done
    for m in WenBridges/Export/NativeCorpus WenBridges/Common WenBridges/ExactSummaryIffFibers \
             EncounterTrace EncounterRenewal EncounterChoice EncounterStart EncounterSuccession \
             LearnContact encounter-reference/VisitTiming; do
      case "$m" in
        WenBridges/*) unit=$m ;;
        *) unit=${m##*/}; cp "$d/$m.lean" "$out/$unit.lean" ;;
      esac
      lean -j1 -DwarningAsError=true -R "$out" -o "$out/$unit.olean" "$out/$unit.lean"
    done
  fi
  lean -j1 -DwarningAsError=true -R "$d" "$d/QuietHandoff.lean"
)
```
