# 上周大改以前，哪些东西去了哪里？

[按原问查](README.zh.md) · [怎样复核以下数字](README.zh.md#history) · [早先的查重记录](../CONTINUITY.zh.md#recover-index)

<a id="two"></a>
## 两次目录收缩，不能用同一个数解释

选取 2026 年 11 月下旬至 12 月 13 日能复查的树。日期按曼谷时间。它们是各时点的取样，表中相邻两行未必有直接父子关系。路径只计普通文件 `.lean` 和 `.lean.txt`。同一份字节在多个地方出现，只算一个版本。后两列从去重后的源码按旧扫描器读出 `theorem` 和 `lemma`。

| 日期 | 提交 | 路径 | 字节版本 | 声明出现次数 | 不同声明名 |
|---|---|---:|---:|---:|---:|
| 11 月 23 日 | `989b55870a` | 37,020 | 7,448 | 173,446 | 35,310 |
| 11 月 29 日，合并前 | `3d1f699886` | 45,150 | 8,394 | 190,360 | 39,792 |
| 11 月 29 日，合并后 | `b7f6c13d07` | 3,545 | 2,212 | 70,446 | 39,082 |
| 11 月 30 日 | `15a2d0bbfb` | 3,809 | 2,452 | 76,955 | 44,232 |
| 12 月 5 日 | `1b339d5ee5` | 4,291 | 2,937 | 86,848 | 53,418 |
| 12 月 8 日 | `281cf3859c` | 4,692 | 3,346 | 98,741 | 64,205 |
| 12 月 10 日，旧档 | `51a1415c67` | 4,933 | 3,587 | 105,245 | 68,979 |
| 12 月 10 日，切仓 | `018eed87c6` | 126 | 126 | 6,614 | 4,502 |
| 12 月 13 日，取样 | `2bcd07015b` | 664 | 664 | 18,247 | 9,447 |

**11 月 29 日。** 比较合并提交和第一父提交。41,615 个路径消失，10 个新出现。消失的路径中 41,480 个含 `-checks/` 或 `/checks/`。当中有旧尝试和不同版本，不能全当作重复件。也不能把路径数的骤减叫作同样多条定理失传。

**12 月 10 日。** 切仓后的 126 份全部在前一棵树有原样字节，96 份在 `wen/`，30 份在 `formal/`。到表末，在这 126 份中仍有 110 份能逐字节对上。664 份里 450 份在 `docs/`，126 份在 `wen/`，79 份在 `formal/`，9 份在 `empirical/`。只查今天的主干，会漏掉旧档和今天的工作稿。

**哪些东西真的需要找回来？** 同名有时换过前提，换名有时还在调用同一条理，原文件删除有时是因为证明已经退回更一般的一条。下面几处可以实际区分。

<a id="detached"></a>
## 摘要还在，完整回执去了哪里？

[联动以后能做哪些事](ORIGINS.zh.md#finite)的证明，险些因为查不到回执而重写。旧档的 `L/deeper/formation-profile-gap-verification.json` 指向一个已经不在这棵树里的运行目录。沿着这条路径在 `3d1f699886` 回查，源码、原命令要求打印的名字、输出和完整回执都在。另一份 `return-conditions-verification.json` 的运行也列了同一条。两份都能对上 `FormationProfileGap.lean` 的字节，都打印了第 48 行的全名，依赖为空。今天的[调用处](PreparedCheck.lean#L32)直接用这一条。

> `L/deeper/FormationProfileGap.lean` · `48 same_left_same_feasible` · `58 correlation_preserves_word_possibilities`

```sh
python3 -B "$P/recover.py" receipts 'same_left_same_feasible' --links
python3 -B "$P/recover.py" receipts 'RelationalContinuation|ExplanatoryInquiry' --json
```

`receipts` 只查这组目录。旧档的 61 份摘要与 11 月 29 日合并前逐字相同。58 份能找回当时另存的回执和日志，共 332 次模块记录。另三份的日志仍在原档，共 12 次。两次检查的运行目录只留了输出和指向源码的提交号，按 `74e2c9a697` 取出原文，核对了哈希。对没有留下副本的旧版 `GenerativeCore`，另以别次运行中的同哈希内容作对照。跨运行取回的只是相同字节。`snapshot_basis` 用 `run`、`source-commit`、`archive`、`cross-run-copy` 分别记录原运行副本、指定提交、归档原文和跨运行副本。

| 逐次与归档源码比较 | 次数 | 原件指明路径 | 据模块名推路径 | 当时记有通过 | 当时留有日志哈希 | 打印名出现次数 |
|---|---:|---:|---:|---:|---:|---:|
| 字节相同 | 290 | 274 | 16 | 286 | 112 | 4,766 |
| 首行导入后多了行内注释 | 8 | 7 | 1 | 8 | 1 | 134 |
| 底层 `GenerativeCore` 版本改变 | 46 | 40 | 6 | 45 | 20 | 868 |

对每一次，按当时的源码或专用检查文件逐名对照打印要求、日志和所留的依赖。共 5,768 次，1,872 个不同的打印名，含导入项和定义。三次没有要求打印任何名字，不能给出逐名证据。九次模块记录的逐名检查来自合用的 `Audit.lean`，按原声明表拆分。另三次用同一个合并日志，有各自的命令和输出哈希。没有原日志哈希的 211 次，只能核对找回的文本，不能补说它有哈希绑定。`deductive-necessity` 一次和 `relational-dynamics` 四次没有通过标记，保留为 `passed=null`。在不同运行里重复打印、源码相同而依赖版本不同、文字只差一行，都不把旧检查当成对后来版本的检查。

**原先没对上的那 29 份呢？** 按[同一归档的口径](README.zh.md#history)还有 261 个路径未对应，其中 29 个在 `L/deeper/`。跨版本回查，18 个有明确路径、同哈希与通过记录，其中六个还留有匹配的日志哈希。另五个按模块名找到同哈希内容，其中两个没有通过标记。还有六个只在首行导入后多出一段注释，其中一个路径据模块名推得。没有据此扣减原来的 261。改用归档源码实际[重编](README.zh.md#checks)，这 29 份都在其中。

<a id="reconsider"></a>
## 11 月 29 日，做过的工作也可能已被主动改判

**当时改了哪一句？** 在 `theories/becoming/results/` 下，`atlas/families/b.md` 第 1653 行仍把问题写成关切次序的内生涌现。`records/open-concern.json` 第 730、733 行已记下 11 月 29 日的改题理由。原题把关切的形成说得过满。原来的一个总命题把八项分别证明的结果接成合取，后来也已撤下。第 185、189、193 行保留了缩题后的限制。

**原证明做了什么？** 每一阶段先写明谁在圈内。守住该阶段约束时，圈内每个对象的储量都须达到它的底线。交接要求把原有对象单射地嵌到下一阶段，原来已关切的仍在圈内。拿新状态和它投回的旧状态相比，同一对象的底线不降、储量不增。如果旧状态有某个行动会伤害他，新状态也须有某个行动会伤害他。新阶段可以声明新的对象也在内。第 807 行用预设的第一级到第二级给出例子。另一个复制选择结果考察已经给出的两类在规定条件下怎样改变份额。

> `L/concern-emergence/OpenConcern/CoreTheory.lean` · `110 ConcernStage` · `150 ConcernPullback`
> `L/concern-emergence/OpenConcern/CoreWitnesses.lean` · `807 concernKeptNonSealingEntitiesGrow_towerStep`

**今天还取什么？** 要检查一群人换了一种组织以后谁被遗漏，这个传递条件很有用。要解释一个未被关心的人如何第一次使旁人改变目标，就不能用下一阶段已经把他算在内来作答案。可接着查[谁能让旧判断受到质疑](../SHENGSHENG-2026-12-13.zh.md#before-alarm)。此处改题由旧记录自己说明。未据此归因于 Ren 的某次个人取舍。

<a id="retired"></a>
## 11 月 30 日，有意放下的证明外壳

**有原话能核的一次转向。** `sources/15-codex-theory-conversations/2026-11-30-retire-the-cross-layer-conjunctions.md` 第 7 行记录 Ren 明确要求撤下跨层合取。第 9 行起，哪些只汇集已有定理、哪些另有跨层的一步而应留下，是当时 AI 的解释与逐项判断。稍后同目录 `2026-11-30-continue-and-finish-elegantly.md` 还记了后续整理。不能把执行者选出的每一项都当成 Ren 对该题的判词。

当时好几个专题各自写过「防火墙」。从 `839b493054` 的父提交取两例。它们分别把具体见证和多条不可推结论放到一起。11 月 30 日另一个分支的 `15a2d0bbfb` 也还能读到，不能据时钟先后以为前一项删除被撤销。

> `4f4d332258:L/concern-emergence/OpenConcern/Core.lean` · `1926 openConcern_evaluative_firewall`
> `4f4d332258:G/NonPossessiveSupport.lean` · `1157 nonPossessiveSupport_evaluative_firewall`

今天可直接调用的是以下一般关系。若换评价参数完全不改变一条规律是否成立，在这件事上又确有一个使某个评价落空的参数，那么规律即使在此成立，也无法单独推出那个评价。第 124 行允许所问的评价还依具体处境而定。它并不说评价不会影响行动，也不说行动不能改变评价。

> `B/Kernel/Modal.lean` · `347 ParamIndep` · `358 paramIndep_of_dynamics` · `363 ParamIndep.admits_rival` · `370 ParamIndep.not_entails` · `381 ParamIndep.not_entails_dep`
> `B/EvaluativeIndependence.lean` · `102 independent_of_dynamics` · `107 Independent.admits_rival` · `115 Independent.not_entails` · `124 Independent.not_entails_dep`

同一次整理还把测量交接从 `ReplicatorThresholds` 分出。具体的移动和拆分说明见旧档 `_process/research/2026-10-05-generative-foundation-review/root-foundation/development/np-names/NPF.md` 第 9–15 行。原理和例子可分取，毋须把每个合取命题重新立一次。参照[理、验与取舍](../LI-AND-YAN-2026-12-12.zh.md#firewall)和[换尺度时要追什么](TRANSFORM.zh.md#scale)。

<a id="narrow"></a>
## 12 月 2 日，名字比命题说得多

> `e2b8861148:B/OpenSiteCapDiscovery.lean` · `1331 unprobeable_or_overdraft_defeats_any_history_policy`

这个名字容易被读成「所有依历史行事的办法都不行」。旧陈述本来就只对给定读数下的证书或给定转手方式作结论。`bdf0b8d856` 把两件事分开并明写了策略。以下行号取切仓前的最后版本。

* 两种情形留下同一读数，是否可行却相反。只凭这份读数作二值判断，就不能既不误许、又不漏许。若把整个观察史给作读数，须先证明整段也相同。
* 此地储量低于底线、探测和改接三者之和，就不存在满足给定支出条件的即时交接。换处境、换时机或改变办法须另查。
* 另一条更直接回应[变动名单](../LI-AND-YAN-2026-12-12.zh.md#list)。对任一给出的有限探测表，能造出一对在所有表内探测上同答的配置。设表中最长的探测列表长 M（重复也计入），两配置对某个长度为 M + 1 的列表给出相反结论。配置随表而变。

> `B/OpenSiteCapDiscovery.lean` · `1392 unprobeable_coupling_refutes_exact_history_policy` · `1426 immediate_overdraft_blocks_handoff` · `1465 unprobeable_or_immediate_overdraft_wall` · `1720 finite_probe_catalog_escaped_by_shared_cap`

<a id="names"></a>
## 同一证明换过几种语言

第 290 行为第 172 行的「守信即有策」取了英文别名（`abbrev`，不计入表头的两类声明）。跟进证明体，第 175 行调用的是另一模块第 389 行的充要条件。三个入口保留了不同用法，不能据此说独立证明了三次。

> `L/daoli-l2/DaoliNativeSynthesis.lean` · `172 «守信即有策»` · `290 winningBelief_iff_exists_safe_obs_policy`
> `C/PartialObsSynthesisTheory.lean` · `389 winningBelief_iff_exists_safe_obs_policy`

同理，先看正文日期。旧档 `theories/becoming/history/` 下的 `THE-THEORY-OF-BECOMING-2026-12-07.zh.md` 自述依 11 月 29 日英文稿翻译，`KERNEL-2026-12-07.zh.md` 标作 11 月 30 日版。可与同目录 `CANONICAL-MAP-2026-12-07.zh.md` 对读。文件名里的保存日期不等于文内每句都跟到了当天。

<a id="receipt"></a>
## 12 月 9 日，源码先于回执，总登记又漏掉了它

在 `aa62f0f19e`，十点图的源码已经在，所在包的旧回执只列 8 个模块，还没有它。3 分 23 秒后，`89f98e6139` 的 10 模块回执和最后归档的 12 模块回执都列出了它，文件 SHA-256 同为 `339c54c7c18a…` 对应的版本，各列 49 个具名定理，`authored_union_axioms` 为空表。旧版的总登记表没有直接绑定它。

> `L/endogenous-order-escape/EndogenousOrderEscape/DeNovoVetoAndNucleation.lean` · `712 seed4` · `715 meltSeed4` · `722 dnv_c10_cascade_check` · `725 dnv_c10_heal_check` · `729 dnv_c10_melt_check` · `749 clustered_local_nucleation_escapes_blind_equilibrium` · `767 high_noise_melts_vigilant_basin_wall`

把指定的 0、1、2、3 四点从暗翻亮，在指定图上三步后全亮，此后保持。全亮时翻暗任意**一个**点下一步恢复。若把同一组**四个**点翻暗，三步后却全暗并保持。这里没有证明任意四点翻转都同效。此处只回到十点图的原证。[另一个二十四点的旧实验](../ROADMAP-2026-12-12.zh.md#formation)以及后来的穷举各有自己的证据。

回执在 `L/endogenous-order-escape/endogenous-order-escape-verification.json`。查命令见[从问题回到证据](README.zh.md#lookup)。一个文件未被某一版目录收进、另一份回执没有名为 `kernel_checked` 的字段、它有没有逐名依赖表，是三个不同问题。
