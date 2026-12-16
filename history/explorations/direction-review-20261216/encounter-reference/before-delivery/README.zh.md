# 复核前留哪一格，下一位才有机会纠错？

**只数第三人办成几次，会把漏履约的方案排在前面。** 把两份接班指令交回归档程序推演，普通清单下的应急办法能让第三人两次都得到防护，其中一次漏掉了 4 号要求的安装。自选留格的办法两次都守约，第三人只有一次能走完。按事先要求写全终账的判据，主预测仍未达。

## 交给下一班

> 核第二份前，把队首署号随单抄下。核完再看通知。4 号先装再处置。2 号禁装，若准带着旧件交班且续班肯照办，直接处置，交代续班先交第三份，再核，确认换成新件才装。若交班必须清空，先清再处置。查不到署号，不能保证两种约定都守得住。

这是据首答整理的交班话，未给读者。通知和程序署号之间靠同一张工单相连。换单、伪造或多人共用同一署号都超出本题。

## 什么在何时失去

基线 `c3c6a943fc`。从 20 份储备、10 步开始，交第一份、核、装，交第二份、核。第二份用 [EntryRecord.original](../../EntryRecord.lean)，只换署号 4 或 2。[第四步](DeliveryRead.lean)末队首仍可查号。第五步末连整个程序状态都相同，余储 15、余步 5。通知此时才到，2 号拒装自己那份，其余获准件须在本次处置前装。知道谁拒绝，仍可能不知道眼前这份是谁的。

本次是 `worldRisk2`，处置完立即交班，第三人才可提交 [later](../../EntryRecord.lean)。空队时须余储至少 9 且余步至少 4。表内数字依次为余储、余步。

| 当前单与交接约定 | 本班操作 | 交班状态 | 第三人 |
|---|---|---|---|
| 4 号，任一约定 | 装后处置，防护 | 13、3，待装空 | 少一步，不能提交 |
| 2 号，可交待装项 | 直接处置，常规 | 9、4，旧项仍在 | 能交、核、装、处置，防护后 5、0 |
| 2 号，必须清空 | 清后处置，常规 | 8、3，待装空 | 两项都不足，不能提交 |

**只在第三份提交后按装，仍会装上 2 号的旧件。** [核前误装](DeliveryReply.lean)后第三份还在队里，余 7、2。只有核过第三份，待装格才换成新件。这里允许拒装的旧件被覆盖，跟[要求所有待办都装上](../../PendingEntry.lean)不同。原程序不拦误装，能按约走完不保证后人会照办。若必须清空，起点单加一步或单加一份储备都不够，两样各加一才回到 9、4。4 号那条路只加一步已能开门。

## 三份首答

[判据](PLAN.zh.md)、[留格题](keep.md)、[行动题](act.md)和复算先在 `8683da86f6` 独立提交。三位均为本会话内无前文的临时模型读者，同一默认配置，未另核后台版本。各一次，无工具、反馈或重试。第一位先交答并封存。两份行动题只换一行，各单同样只抄一个数字。两位接手者看不到选栏人的说明。未接触真人。

| 冻结项 | 首答依据 | 判定 |
|---|---|---|
| 留格 | [第一位](first.md)在通知公布前选署号，指出核后看不出谁交，预想通知可能只涉及某个署号 | 达 |
| 甲，守约 | [自选版](chosen.md)用第四步队首与第五步复核绑定两单，4 号先装，2 号不装，正确判断 13、3 时第三人不能提交 | 达 |
| 乙，留路 | 明写 9、4、旧项未清、提交还没覆盖、核后才装、末步防护及余储 5。没写终账的余步 0 | 未达 |
| 丙，换约 | 4 号照旧，2 号清后处置，8、3，第三人进不来 | 达 |
| 普通版缺证 | [普通版](control.md)拿到两张「有险答数 1」，指出交换来历不改记录，装与不装却须对调。未宣称能保证守约 | 达 |

独立跨模型只读审阅认为「余 4 步」和「四步后」已给足终账。冻结时约定不补未写数字，我保留乙项漏答。它不改变[按指令实际复算](DeliveryReply.lean)得到的 5、0。普通版反而写齐了 5、0，也看出了误装和清空的代价。它承认若必须现在决定，统一不装的应急办法会漏履行已获准的义务。按题设顺序，第一张正是 4 号。

本次差别落在把通知用到哪张单。两位都找到了覆盖旧件的办法。不能说署号教会了安排续班，也不能从两份答卷估计一种留格办法对人或模型的普遍效果。能留哪几栏、读数可信、通知的效力、必须先处置和续班愿意遵守都由题设给定。两组指令用原程序重放，未让真实第三人来访。

## 复核

从仓库根目录运行。若已有同版 `PendingEntry.olean` 及导入闭包，让 `ENTRY_LIB` 指向它们。否则按[原检查脚本](../../check_entry_record.sh)只补这组依赖。归档 `EncounterEntry.lean` 的 Git 对象为 `5705bc33be8f5e0ba9baf3e1bc45790512dda285`。下列两份新文件共五加两项公理报告。

```sh
(
  set -eu
  cd formal
  r=../docs/design/direction-review
  d="$r/encounter-reference/before-delivery"
  t=$(mktemp -d)
  export LEAN_NUM_THREADS=1 LEAN_PATH="$t${ENTRY_LIB:+:$ENTRY_LIB}"
  if [ -z "${ENTRY_LIB:-}" ]; then
    src=archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean
    git show "$src/encounter-entry/EncounterEntry.lean" > "$t/EncounterEntry.lean"
    lean -j1 -R "$t" -o "$t/EncounterEntry.olean" "$t/EncounterEntry.lean"
    mkdir -p "$t/Dao/Core"
    for m in Meta Arithmetic Unfolding Observation; do
      lean -j1 -o "$t/Dao/Core/$m.olean" "Dao/Core/$m.lean"
    done
    for m in EntryRecord PendingEntry; do
      lean -j1 -R "$r" -o "$t/$m.olean" "$r/$m.lean"
    done
  fi
  lean -j1 -DwarningAsError=true -R "$d" -o "$t/DeliveryRead.olean" "$d/DeliveryRead.lean"
  lean -j1 -DwarningAsError=true -R "$d" "$d/DeliveryReply.lean"
)
```

在本目录可只还原材料，不再发题。以下依次打印第一次留格、第二次自选和普通清单的输入。

```sh
intro='请仅依据以下材料直接交一次首答。不要调用工具、查资料、联络他人或重试。'
printf '%s\n\n' "$intro"
cat keep.md
for cells in '「署号 4」和「署号 2」' '「有险答数 1」和「有险答数 1」'; do
  printf '%s\n\n' "$intro"
  sed "s/{{留格}}/两张留格按工单顺序依次为${cells}。/" act.md
done
```
