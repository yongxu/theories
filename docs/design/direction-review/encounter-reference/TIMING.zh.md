# 两访之间多等一拍，原话还推得出吗？

2026-12-12 · 接[首轮](README.zh.md) `12c524d39b`。本次只换一次交班规程。依据为 `main@346d660f3f` 的 `EncounterSuccession.lastVisit`，原文在同版 `ENCOUNTER-2026-12-12.zh.md#last`。

> 本次主碰和上次主碰同源吗？
>
> 若两访都办完即交，看同一排灯的第 0 格。上次来之前和这次交班时，首尾一样就同源，不一样就异源。
>
> 若上一访办得快时也要留到下一拍才能交班，首尾一样就不能这样签了。

参照已经成立，两边正常，两访都足额维护，无其他等待。每访先主碰，碰到参照就能办完，否则还要查碰另一条线。只改上一访的短路，本次始终办完即交。承接者知道规程，能在同一处读灯，手里有**上一访之前的旧相位**。不提供时钟、实际有没有补等、来源名字、来访者身份、查碰报告或日志。判定时刻在本次交班，不能据此倒签本次主碰前的决定。

## 同读的两段经历

从同一个起点出发。两线初相都取外相，首次主碰东并查西，立东为参照。固定探头此时读 0。下表的东、西和中间一列读数只供核验。前两行仅改上一访主碰，第三行把第一行的规程改回即交。

| 上一访规程 | 上次主碰 | 本次主碰 | 旧读 | 中间交班 | 末读 | 两次主碰同源吗 |
|---|---|---|---|---|---|---|
| 短路补等 | 东 | 西 | 0 | 0 | 0 | 否 |
| 短路补等 | 西 | 西 | 0 | 0 | 0 | 是 |
| 办完即交 | 东 | 西 | 0 | 1 | 1 | 否 |
| 办完即交 | 西 | 西 | 0 | 0 | 0 | 是 |

第一行上次主碰东之后等一拍。第二行上次主碰西之后查碰东。两行在中间交班时两条整线都逐点回到起点，本次又同样主碰西。即使补给中间读数仍然分不开。两行上次的**最后一次物理触碰都是东**。若用它代替上次主碰，第二行会答错。由于本次主碰西本来就走长路，即使两访都执行短路补等，这对反例也保留。

## 哪一份依据在起作用？

记上次和本次主碰是否命中参照为 `a,b`，只供证明。旧、中、末三次位置 0 读数为 `p,q,s`，上一访规定短路补等记作 `t=1`。[Lean 证明](VisitTiming.lean)中 `phases` 对同一探头连续应用两次 `lastVisit`，给出

$$
q=p\oplus(\neg t\land a),\qquad s=q\oplus b.
$$

- 两次都即交时，`s=p` 当且仅当 `a=b`。来源恰有两处，这就等于两次主碰同源。中间读数和参照名称一起消去了。见 `endpoints`。
- 上次短路补等时，`q=p`，首尾只能读回本次是否命中参照。固定起点和本次，换上次主碰便得到相反答案。见 `collision`。
- 仍然即交却失去旧读数，也会分开。把上表第三行的旧相位换成 1，就得到 `1,0,0`，与第四行的中、末读数相同。这里允许起点改变。若已知完整起点，旧读数仍可从中取得。两种旧相位都可从首次来访到达，见 `founded`。

这也限定了首轮的擦除结论。每访固定一拍时两段历史走了相同步数。这里按需查碰使主碰选择改变交班时的相位，补等又抹掉这个区别。

## 《文》移境

[原生《文》](timing.wenz)把同一个 `主同` 放进三个境。[读问例](../../../../wen/crates/daoli-wen-dong/examples/timing_ask.rs)对同一条 `判同` 用 `ask`，另从当场的 `Situation` 直接取出前提交给 `attest_que`。所问的「暗」均指第 0 格为 0。

| 给读者的依据 | 原推导 | 补上相反见证后的判断 |
|---|---|---|
| 旧暗、即交、末暗 | 定，同源 | 无需补证 |
| 旧暗、补等、末暗 | 未，缺即交前提 | 缺，见表中前两行 |
| 即交、末暗 | 未，缺旧暗前提 | 缺，见改变起点的两例 |

把原证明中的前提由「即交」换作「补等」，保留原证明项，核在 `判同` 报类型不符。读问层检出哪一项不匹配，反例由作者给出、核复查。Lean 证明任意首尾相位的判据。《文》只验表中三境，两个相位公式由人从 Lean 搬入。

## 复核

从仓库根目录运行。原生例不依赖其他分支。

```sh
cargo run --locked --manifest-path wen/Cargo.toml -p daoli-wen-dong --example timing_ask
cargo test --locked --manifest-path wen/Cargo.toml -p daoli-wen-dong --example timing_ask
```

Lean 复用固定版本的 `EncounterSuccession.olean` 与导入闭包。令 `ENCOUNTER_LIB` 指向已有模块目录，多处用冒号分隔。若没有，下面的命令会从指定版本只取所需文件到临时目录。两种方式都需已有的 Lean 主干依赖，本树没有时通过 `LEAN_PATH` 提供。

```sh
(
  set -eu
  cd formal
  d=../docs/design/direction-review/encounter-reference
  export LEAN_PATH="$PWD/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
  if [ -z "${ENCOUNTER_LIB:-}" ]; then
    ENCOUNTER_LIB=$(mktemp -d)
    export WEN_BRIDGES_REPORT_DIR="$ENCOUNTER_LIB/reports"
    mkdir -p "$ENCOUNTER_LIB/WenBridges/Export" "$WEN_BRIDGES_REPORT_DIR"
    export LEAN_PATH="$ENCOUNTER_LIB:$LEAN_PATH"
    for m in WenBridges/Export/NativeCorpus WenBridges/Common WenBridges/ExactSummaryIffFibers \
             EncounterTrace EncounterRenewal EncounterChoice EncounterStart EncounterSuccession; do
      case "$m" in
        WenBridges/Export/*) src=wen/bridges/export/NativeCorpus ;;
        WenBridges/*) src=wen/bridges/${m#*/} ;;
        *) src=docs/design/direction-review/$m ;;
      esac
      git show "346d660f3f:$src.lean" > "$ENCOUNTER_LIB/$m.lean"
      lean -j1 -DwarningAsError=true -R "$ENCOUNTER_LIB" -o "$ENCOUNTER_LIB/$m.olean" "$ENCOUNTER_LIB/$m.lean"
    done
  else
    export LEAN_PATH="$ENCOUNTER_LIB:$LEAN_PATH"
  fi
  lean -j1 -DwarningAsError=true -R "$d" "$d/VisitTiming.lean"
)
```
