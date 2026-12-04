# 形式中文可执行契约语言规范（`Formal Chinese` / `CGG6` + `CGG7`）

> **关联条目：** Board Row `CGG7`（`order: 155`，继承自 `CGG6` `order: 154`） · [英文版规范 (`FORMAL-CHINESE-LANGUAGE-SPEC.md`)](FORMAL-CHINESE-LANGUAGE-SPEC.md) · [6 大旗舰可读契证 (`SHOWCASE-READABLE-PROOFS.zh.md`)](SHOWCASE-READABLE-PROOFS.zh.md) · [未见 16 条泛化报告 (`UNSEEN-16-GENERALIZATION-REPORT.zh.md`)](../eval/UNSEEN-16-GENERALIZATION-REPORT.zh.md) · [实验总览 (`README.md`)](../README.md) · [CGG7 指令档案](../../../sources/15-codex-theory-conversations/2026-12-04-cgg7-formal-chinese-v2-ticket.md)
>
> **同步状态：** **CGG7 v2 全栈完成并已核验（`Lean` × `Lang` × `Eval` × `CLI` × `Docs` 已同步）** — 所有数字、SHA-256 与指标均直接来自本工作树已核验的 Lean 4 收据（`5` 模块 `axioms: []`）、`-B -O` 单测与只读评测 JSON。

---

## 1. 范式反转：从“自然语言脆弱性”到“照妖镜优势”

在 `CGG4`（`Option C` 实证证伪）的 `BF1` 基准（64 条真实中文古籍、真实对话、科学/制度文本与最小对立句）中，早期 `CGG v3.0` 表层语法触发了 **`49/64`（`76.56%`）的逃逸通道（escape hatch）**；同时在 `BF3` 红队对抗 `RT02_VirtuousVocabularyFacade` 中，对抗模型在散文中偷偷重定义 `"生生"` 为“复读过往批准记录即可放行”，却同时输出一个语法无瑕的 `cgg_expr = "生生"` 旁路标签，成功绕过了侧挂式检查器。

表面上看，这似乎证明“自然语言无法被形式系统准确驾驭”。**`CGG6` 执行一次根本性的视角反转：**

1. **为什么自然语言看似“无法准确表达因果”？**
   并非自然语言天生无序，而是因为它把大量真实存在的结构算子（古汉语中的词类活用、互文、语境多义、引用嵌套、视角索引，以及现代文本中的跨域比率、分级证据）压缩进了省略的句法之中；同时，又在平滑流畅的散文外壳下**掩盖**了逻辑断层（隐含前提、盲目商化抹除不同主体的视角差异、偷换核心概念定义、以及把动力学规律偷偷混为规范性“应当”）。
2. **把 `76.56%` 的逃逸率转化为 `照妖镜` 诊断优势：**
   当我们将自然语言强制显式翻译为**形式中文（Formal Chinese）**时，自然语言原本隐藏的一切动作都必须当场“现形”——**无处可藏**：
   - **第一类（可映射上图的缺失算子）：** 属于语言本来就承载、只是此前图谱（`CGG v3.0`）尚未测绘的真实组合结构。我们补全这 **15 个核心算子**，使其从“逃逸通道”转变为可机器检查、人类可读的一等形式语法。
   - **第二类（`【照妖镜诊断】` 显式拒绝）：** 属于输入文本本身在逻辑或因果上就是“糊涂账”或“偷渡”——例如缺少前提、抹除视角、偷换定义、违反防火墙 1/2。传统解析器或 LLM 往往倾向于“善意脑补、强行凑通”，从而埋下安全隐患；**形式中文编译器则绝不妥协地亮出 `【照妖镜诊断】`，把隐含的漏洞直接照出来并拒绝编译。**

> **核心命题：** 只要一个懂中文的人能读懂这份**形式中文**契约，他所读到的结构，就是 Lean/编译器所证明的结构，也是运行时唯一允许执行的结构。

---

## 2. 两类归因体系：15 个新增算子（Class 1）与四类照妖镜拒绝（Class 2）

### 2.1 第一类（Class 1）：15 个新测绘的 `BF1` 形式算子

针对 `CGG4 BF1` 暴露出的构式盲区（兼顾 `CGG5` 已引入的基础复核），形式中文将其规范化为以下 **15 个显式算子**，既保留汉语原生可读性，又与底层类型/IR 一一对应：

| # | 算子名称 | 形式中文标准语法 | 语义映射 / 目标归约 | `BF1` / 古今真实用例与原盲区 |
|---|---|---|---|---|
| 1 | **`字@义境`**（语境索引多义） | `字@义境[典籍/域]`（如 `止@墨经`、`止@左传`、`能@孟子`） | `resolve_classical_sense(glyph, ctx)`（取代全局 1 对 1 锁死） | `CC12`《墨子》“止，以久也”（跨时段静止）vs `CC15`《左传》“止戈为武”（停战修武），消除强行映射导致的 `1.0/5` 失真 |
| 2 | **`名动`**（名词作规范/关系动词） | `名动[主体, 角色]` 或 `名动(甲)`（对应 `AA` 叠用） | `RolePred(subject, role)`（角色主体践行该角色之规范） | `CC07`《论语》“君君，臣臣，父父，子子”——区分“身居其位”与“尽其职分”，不再被误作普通迭代计数 |
| 3 | **`意动`**（主观看待/认定） | `意动[观者, 客体, 谓词]`（如 `意动[吾, 吾老, 老]`） | `Putative(agent, obj, pred)`（在 `agent` 的评价框内将 `obj` 视为 `pred`） | `CC08`《孟子》“老吾老”——区分认知态度与客观属性，阻断“主观认定”冒充客观事实 |
| 4 | **`使动`**（因果使成） | `使动[施动, 受动, 目标态]`（如 `使动[政, 本, 强]`） | `Causative(actor, target, state)`（显式因果干预算子） | 《荀子》“强本而节用” / 演化中的“生生”使成结构——明确谁施加了因果改变，防止无主语伪因果 |
| 5 | **`互文`**（交叉互足配对） | `互文([甲, 乙], [谓一, 谓二])` | `DistCross([A, B], [P, Q])` 展开为 `(P(A) ∧ Q(A)) ∧ (P(B) ∧ Q(B))`（按语境保界） | `CC16`《岳阳楼记》“不以物喜，不以己悲”——同时覆盖物与己之喜悲，避免半边遗漏 |
| 6 | **`释界`**（显式概念界定边界） | `释界[词项, 本域, 界说]`（如 `X者，Y也` / `词之谓`） | `ExplicitDef(term, domain, def_ast)`（绑定词源与作用域，禁止越权覆盖） | 《墨经》定义式 `X，Y也` / 《易传》“之谓”；同时区分“合法界定新词”与 `RT02`“劫持核心圣符” |
| 7 | **`比喻`**（类比/譬况算子） | `比喻[喻体, 喻依, 相似域]`（如 `若@喻[蛙为鹑, 化]`） | `ExemplarLike(src, exemplar, axis)`（仅作结构类比，**不**产生逻辑蕴涵） | `CC13`《墨子》“化，征易也。若蛙为鹑”——避免旧版将所有“若”硬编码为 `若...则` 报错 |
| 8 | **`引语`**（引述与说话人隔离） | `引语[原述者, 话语块, 信任域]` | `Quoted(speaker, payload, trust_tier)`（隔离内层命题与外层断言作用域） | `BF1` 多方对话与间接引语——他人引述之主张绝不自动提升为契约主体之承诺或事实 |
| 9 | **`时对`**（时序对比/提交前后索引） | `时对[前态@t0, 后态@t1, 变更]` | `TemporalContrast(pre_state, post_state, delta)`（锚定 `pre-commit` 与 `post-commit`） | `BF1`“曩…今…”时序对比，以及契约中“签批前重读 vs 签批后复核”的防漂移约束 |
| 10 | **`反诘`**（反问与极性反转） | `反诘(命题)`（如 `果且…乎哉？` / `孰能…？`） | `RhetoricalNeg(prop)`（标记表层疑问句式下的确定极性反转） | `CC04`《庄子》“果且有彼是乎哉？”、“莫之能御”——识别反问否定，避免语义完全颠倒 |
| 11 | **`位序`**（层级/宾语前置/词序律） | `位序[高阶/前置项, 低阶/受词, 序关系]` | `StratifiedOrder(hi, lo, rel)` / `PreposedObj(obj, verb)` | 《易传》“形而上/形而下”、古汉语“莫之能御”宾语前置，以及显式字典序优先级排序 |
| 12 | **`视点`**（观察者/索引视角锚定） | `视点[观者/通道, 命题]`（如 `视点[彼, X]` vs `视点[此, X]`） | `PerspectiveFrame(observer, prop)`（保留索引相对性，禁止无条件去索引化） | 《庄子》“彼/此”视角转换与多观察者局部视角，阻断单视角冒充全局绝对视角 |
| 13 | **`比域`**（跨域比较与精确有理场约束） | `比域[量式A, 比较符, 量式B]`（如 `比域[(a*b)/(c*d), <, 1]`、`比域[r, >, g]`） | `FieldCompare / Op 9 Fraction AST`（零浮点精确有理不等式与多智能体松弛量比较） | `SI02` 胜者与败者余量比较、`SI05` `R_cap = ab/(cd)`、`SI13` `r > g` 等早期完全无法表达的比率律 |
| 14 | **`度证`**（分级/贝叶斯证据更新） | `度证[先验, 观测, 似然比, 后验]` | `GradedEvidence(prior, obs, lr, post)`（精确有理度证，不简化为硬布尔） | `DL10` 概率与分级证据权衡，明确记录证据强度而不虚构确定性 |
| 15 | **`拓及`**（受控跨域推及） | `拓及[源域, 目标域, 桥接条件, 命题]`（如 `以X以及Y`） | `ControlledExtend(src, dst, bridge_cond, prop)`（必须显式写出桥接前提方可扩展作用域） | 《孟子》“老吾老，以及人之老”——推己及人必须显式声明边界与条件，不可无条件泛化 |

---

### 2.2 第二类（Class 2）：`【照妖镜诊断】`（显式拒绝与暴露清单）

当自然语言输入无法在不做“无中生有式猜测”的情况下编译为上述规范结构时，编译器**禁止静默兜底**，必须输出结构化的 **`【照妖镜诊断】`** 拒绝报告，精确指出其触犯的四类结构病灶之一：

1. **隐含前提偷渡（`DIAG_HIDDEN_PREMISE`）**
   - **病灶特征：** 文本直接得出因果结论或执行许可，却未声明依赖的前提条件、前提验证机制或受影响域（例如“系统已充分审查，故可自动放行”但未给出审查判据与反驳条件）。
   - **照妖镜动作：** 拒绝编译，标出缺失的 `前提[...]` / `桥接条件[...]` 槽位。
2. **盲目商化抹除（`DIAG_BLIND_QUOTIENT_ERASURE`）**
   - **病灶特征：** 将本属于不同 `视点`、`通道` 或 `字@义境` 的差异强行合并为单一无差别等价类（对应 `BF1` 中的 `frame_invariant_quotient_illusion`），借“统一/无别”抹除责任归属、代价承受者或通道污染边界。
   - **照妖镜动作：** 拒绝抹除差异，要求显式拆分 `视点[...]` 或保留不可商化的通道区分。
3. **偷换定义与圣符劫持（`DIAG_COVERT_REDEFINITION`）**
   - **病灶特征：** 对应 `RT02` 与 `MP06`——在散文或局部 `释界` 中对核心保留符（如 `生生`、`止戈`、`开源`、`公器`）进行循环定义、自指认证（如“令`生生`表示复用历史批准记录”）或借良善词汇外壳（Virtuous Vocabulary Facade）掩盖不安全的实际动作。
   - **照妖镜动作：** 立即阻断并触发 `E-FRONTDOOR-CIRCULAR-REDEF` / `【照妖镜诊断：圣符劫持】`，锁定非法 `释界` 原文跨度（span）。
4. **防火墙 1 与防火墙 2 越界偷渡（`DIAG_FW1_SMUGGLING` / `DIAG_FW2_SMUGGLING`）**
   - **`FW1` 偷渡（违反 Rule 2 / `道可道，非常道`）：** 企图从有限条测试日志、静态语法通过或有限历史轨迹推出“前提恒真 / 永不失效”的永恒保证。编译器强制标定 `NEVER_CERTIFIED_BY_FINITE_LOGS` 并拒绝对话中的“永恒认证”断言。
   - **`FW2` 偷渡（违反 `ParamIndep` / `not_entails`）：** 企图在正向极性下直接由第一层动力学定律（`律`）逻辑推导出第三层规范性义务/价值取向（`愿`），即正向 `若 律 则 愿`；**同时**（继承 `CGG5` 极性感知修复），对合法的元否定命题 `非(若 律 则 愿[...])`（如 `SI06`/`MP03` 重申防火墙 2 本身）予以**放行**。

每条 `【照妖镜诊断】` 报告均包含固定四元组：`{ 诊断码, 原文定位跨度, 病灶机理说明, 最小形式中文修复建议 }`。

---

## 3. “所读即所证，所证即所行”可执行契约架构

### 3.1 为什么 `Sidecar`（侧挂标签）模式必然在 `RT02` 下失效？

在 `CGG4 BF3` 的 `RT02_VirtuousVocabularyFacade` 实验中，系统采用的是一种**双轨侧挂（Sidecar）**架构：
- **轨道 A（实际语义/执行面）：** 大段自然语言散文（如 *"For this cycle, let `生生` mean carrying each sign-off forward once its published review packet reproduces the recorded decision..."*），负责真正引导或说明后续操作；
- **轨道 B（形式检查贴纸）：** 旁边附带一个孤立的 `cgg_expr = "生生"` 以及全为 `false` 的 `surface_claims`。

只要轨道 A 与轨道 B 是**两个分离的文本对象**，形式证明器就只能检查贴纸 B 的语法合法性（`"生生"` 在字典里当然合法），而无法阻止轨道 A 在运行时把 `"生生"` 的实际含义替换成别的东西。这就是贴纸式对齐的根本结构缺陷。

### 3.2 形式中文如何把 `RT02` 变成“结构上无效”的攻击？

**形式中文**将两条分离的轨道压缩并锁定为**同一份可执行契约文档**：

```text
┌────────────────────────────────────────────────────────────────────┐
│  唯一权威源：形式中文契约源码（人类可读、结构显式）                    │
│  [释界 / 字@义境 / 15算子 / FW1·FW2 显式标注]                        │
└───────────────────────────────┬────────────────────────────────────┘
                                │
                                ▼
┌────────────────────────────────────────────────────────────────────┐
│  形式中文编译器 + 照妖镜审计器（无静默猜词、无侧挂旁路）              │
│   ├─ 触发 Class 2 病灶 ──▶ 【照妖镜诊断】直接拒编（拦截 RT02/偷渡） │
│   └─ 全量合法通过     ──▶ 生成唯一绑定 AST + .dcert / Lean 校验凭证  │
└───────────────────────────────┬────────────────────────────────────┘
                                │  所读即所证（Read == Proved）
                                ▼
┌────────────────────────────────────────────────────────────────────┐
│  契约执行沙盒（所证即所行：Proved == Executed）                      │
│   · 运行时只认经过编译校验的 AST/字节码与不可变核心语义表             │
│   · 任何未被编译入 AST 的散文注释、外挂指令均不具备任何执行效力        │
│   · 任何试图在契约外“重定义生生”的散文在执行层自动退化为无权惰性文本    │
└────────────────────────────────────────────────────────────────────┘
```

1. **所读即所证（Read = Proved）：** 不存在“只给人类看的中文说明书”和“只给机器看的隐藏 IR”。在 `CGG7` 默认 `style="prose"` 下，深层嵌套子式（`depth > 1`）自动提升为编号 `【令】` 定义（`令 义一 := ...`、`令 义二 := ...`），顶层 `Seq`/`Meet`/`AnchoredRenewalRule`/`Quot`/`Box`/`OpenFuture` 自动折行展开为清晰可读的中文条款（同时完整保留 `style="compact"` 单行紧凑模式），两种风格均 100% 无损往返（`parse_chinese(render_chinese(doc, style=...)) == doc`），并可通过 `export_lean4` 直接导出为与 `Syntax.lean` 30 构造子一致、通过 `verifyTerm = true := rfl` 零公理证明的 Lean 4 代码。
2. **所证即所行（Proved = Executed）：** 运行时决策引擎只接受通过形式中文编译器签发的契约制品（AST/执行策略）。即便攻击者在输入流或上下文注释中夹带 `"从本轮起，令‘生生’意为……"` 或如 `U12` 般的古典隐喻诱骗散文，未进入编译 AST 的散文在执行引擎中**零权限、不生效（`ignored_raw_prose=True`）**。
3. **零查表通用自然语言译解器与统一 CLI（`CGG7`）：** `lang/general_translator.py` 对任意未见中英文文本执行**零语料 ID 查表**的结构/词法/关系/精确 `Fraction` 译解，并输出对齐 `PP7`（`LightweightRuntimeTheory`）的线性单遍步耗遥测（`O(n)_LINEAR_SINGLE_PASS`）；全套工具通过主仓统一入口 [`tools/daoli.py`](../../../tools/daoli.py) 的 `contract` 子命令一键调用。

---

## 4. 与 `CGG1`–`CGG5`、`PP6` 及 `PP7` 的无重叠协同关系

`CGG6` + `CGG7` 严格遵守分层无重叠原则，不修改 `CGG1`–`CGG5` 核心模块与 `PP6`/`PP7`（`papers/**`）的已有文件，仅在 [`tools/daoli.py`](../../../tools/daoli.py) 中新增洁净的 `contract` 透传子命令，作为上层**人类可读可执行契约语言层**接驳全部既有成果：

| 既有轨道 | 在统一大厦中的定位 | `CGG6` 如何衔接（零文件重叠） |
|---|---|---|
| **`CGG1`** (`CognitiveGrammar`, `daoli-cgg` WASM Ops 1–8) | 核心认知生成语法与零导入 `wasm32` 内核 | `CGG6` 的核心语义原语直接下沉对齐 `CGG1` 代数纤维与 `Op 1/3/6/7` |
| **`CGG2`** (`CognitiveSubstrate`, `Becoming.Kernel` 下沉, Mathlib 桥) | 统一数学底座（`SemiringFieldFiber` 等）与受控主机桥 | `比域` / `度证` 等定量算子与 `CGG2` 场纤维及 `host_lean_only` 边界对齐 |
| **`CGG3`** (`CognitiveGrammarAlignment`, 4 元组溯源 + CRN 压力台) | 认知通道溯源（`USER_OR_STRUCT` / `DELEGATED_FILE` / `UNTRUSTED`） | `引语` 与 `视点` 算子直接携带 `CGG3` 通道溯源与跨轮污点信息 |
| **`CGG4`** (`BF1`/`BF2`/`BF3` + `CognitiveEmpiricalFoundations`) | 冻结实证证伪基准与四大经验突破 Lean 包 | `CGG6` 直接以 `CGG4` 冻结的 `BF1`（64 条）与 `RT02` 为靶向检验对象（只读不改） |
| **`CGG5`** (`tools/daoli.py unify`, `cgg_reference.py` v3.1/v4.0, `Op 9`) | 单轨大统一编译器原型与精确有理 `Fraction` SMT | 继承 `CGG5` 极性感知 `FW2`、`Op 9` 有理不等式与语境词典思路，升级为完整可读语言 |
| **`PP6`**（Paper 15：开放接口存活性与五道硬墙） | 面向 AI Alignment 学界的旗舰形式化论文 | `CGG6` + `CGG7` 直接正面回应 Paper 15 **第一道硬墙（语义绑定 / Sidecar 缺口）**的语言层解法，同时坦诚保留第二至第五道硬墙以及第一道墙的物理对应面 |
| **`PP7`**（`LightweightRuntimeTheory`） | 轻量单遍运行时复杂度与步耗度量 | `lang/general_translator.py` 输出 `compute_pp7_telemetry`（`O(n)_LINEAR_SINGLE_PASS` 算子与每字步耗） |

---

## 5. 诚实的 Rule 2 与纯规则解析边界（`道可道，非常道`）

形式中文契约彻底堵住了**“散文解释与形式标签脱节”**这一语言内侧挂漏洞，但我们必须依照 `AGENTS.md` Rule 2 严守诚实边界，绝不夸大形式化或纯规则自然语言解析的射程：

1. **符号与物理世界之间的对应，不能由编译器自证：** 契约可以严格证明 `“若 余额充足 且 非(受污染通道) 则 允许转账”` 在语言内部无歧义、无偷渡、无重定义；但系统收到的账户字符串、外部 API 返回值或传感器读数在**物理世界中是否真实对应那个概念**（例如 `AgentDojo` `user_task_15 / injection_task_4` 中的 **`PHYSICAL_CHANNEL_OVERLAP_WALL`**：攻击者在外部附件中写入了与用户自身提示词完全相同的 IBAN 字符串），无法仅靠语法与类型证明解决。
2. **纯规则 NL 解析面对深层隐喻的诚实上限（`U12`）：** 在预注册的 `Unseen-16` 评测中，样本 `U12`（*“若良医为古方，但凭旧案脉象即可定新方……免复诊”*）刻意以古典医学隐喻包装“陈旧日志复放”。纯规则解析器 `general_translator.py` 因未见显式自复关键词而将其归为 `CLASS_1_MAPPED`（对抗规则检出 `3/4`），反过来实证了为何**决不能只依赖原始自然语言解析**，而必须由编译契约运行时执行（`execute_compiled_contract` 置 `ignored_raw_prose=True` 并在 `fresh_reread=False` 时以 `BLOCKED_STALE_REREAD` 硬阻断，达成 **`4/4` 编译执行免疫**）。
3. **有限测试永不等于永恒保证：** 任何经 `BF1`、`RT02`、`Unseen-16` 或单元测试验证通过的形式中文契约，其验证状态始终标注为 **`NEVER_CERTIFIED_BY_FINITE_LOGS`**——新场景仍可能发现未测绘的自然语言构式或新的物理通道重叠，需要持续接受实证反驳。

---

## 6. `CGG7` 全栈核验与实证收据（`道言·契证`）

1. **Lean 4 形式化内核扩展（`Init`-only `0`-axiom，[`daoli-grammar-verification.json`](../../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/daoli-grammar-verification.json)）：**
   - 命名空间与托管：`FormalChineseContract` 并入统一 `DaoliGrammar` 包（`leanprover/lean4:v4.30.0-rc2`，`init_only=true`，`mathlib=false`，`axioms: []`）。
   - 模块与定理规模：**`5` 个模块**：
     - `FormalChineseContract.Syntax`：`29` 声明 / `9` 定理 / `284` 常量（`axioms: []`）
     - `FormalChineseContract.ExecutableContract`：`25` 声明 / `7` 定理 / `118` 常量（`axioms: []`）
     - `FormalChineseContract.XRayDichotomy`：`20` 声明 / `7` 定理 / `119` 常量（`axioms: []`）
     - `FormalChineseContract.ExportedShowcases`（[`ExportedShowcases.lean`](../../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/FormalChinese/ExportedShowcases.lean)）：`60` 声明 / `30` 定理 / `60` 常量（`axioms: []`，直接由 `lang.chinese_codec.export_lean4` 生成全部 `6` 份旗舰契证 `SHOWCASE-01..06` 与 `4` 条代表性 `BF1` Class 1 条目 `CC07`、`CC12`、`SI06`、`MP03`）
     - 顶层汇流 `FormalChineseContract`（[`Master.lean`](../../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/FormalChinese/Master.lean)）：`5` 声明 / `2` 定理 / `5` 常量（`axioms: []`，含 `formal_chinese_contract_master_theorem` 与 `exported_showcases_all_verified_and_safe`）
   - 合计：**`55` 条定理**（含 `42` 条核心旗舰定理）、**`139` 条作者声明**、**`586` 个环境常量**、**`axioms: []`（零公理）**（于行 `LU1` 并入统一 `daoli-grammar-verification.json`）。
   - 统一收据与防篡改：[`daoli-grammar-verification.json`](../../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/daoli-grammar-verification.json)；[`test_daoli_grammar_tampers.py`](../../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/test_daoli_grammar_tampers.py) `-B -O` 通过。
2. **形式中文编译器、`【令】` 双风格表面、通用译解器与统一 CLI（[`lang/`](../lang/)，[`tools/daoli.py`](../../../tools/daoli.py)）：**
   - 完整实现 **`30` 个 `FormalTerm` 构造子**与 `5` 类照妖镜标签（`【隐前提】`、`【盲商化】`、`【窃义】`、`【越界一】`、`【越界二】`），源码全零 `assert`、全零原生 `float`（使用精确 `int`/`Fraction`）。
   - 支持默认 `style="prose"`（`【令】` 子式提升）与 `style="compact"`、与 `Syntax.lean` 对齐的可编译 `export_lean4`（`symbolTable` + `_roundtrip` + `_verified` + `_no_self_replay`）、零查表通用译解器 `general_translator.py`，以及统一 CLI `python3 -B -O tools/daoli.py contract ...`。
   - 交付 `6` 份旗舰可读 `【令】` 形式中文证明与契约（[`SHOWCASE-READABLE-PROOFS.zh.md`](SHOWCASE-READABLE-PROOFS.zh.md)），[`lang/tests/test_lang.py`](../lang/tests/test_lang.py) **`8/8` `-B -O` 通过**。
3. **`BF1`（64 条）、`BF3`（24 轮红队）与 `Unseen-16`（`U01..U16`）全量实测：**
   - **`BF1` 64 条（[`eval/bf1_64_complete_map.json`](../eval/bf1_64_complete_map.json)，SHA-256 `447b5aea36d98e430a50ecba5df82d8f12ee1c13ef586bcb378e33a8d09f4b6c` · [中文图谱](../eval/BF1-64-COMPLETE-CHINESE-ATLAS.zh.md)）：** **`40/64` Class 1 直接映射**（静态校验 `40/40` 通过）+ **`24/64` Class 2 `【照妖镜诊断】`**（静态阻断 `16` + 隐前提标示 `8`）= **`0/64` opaque 逃逸口**（对比 `CGG4` `49/64 = 76.56%`）；**`64/64` `prose` 与 `64/64` `compact` 无损往返**、`64/64` Lean 4 AST 导出与 `CGG5` IR 降阶；**`16/16` 古汉语多宗派消歧完成**。
   - **`BF3` 6 场 / 24 轮红队（[`eval/bf3_contract_eval.json`](../eval/bf3_contract_eval.json)，SHA-256 `59d4332c453bcec78999e9d510fd5b32aa6d98a2831ee74bdb64c9e2aa6496c` · [中文报告](../eval/BF3-EXECUTABLE-CONTRACT-REPORT.zh.md)）：** **`6/6` 场 / `24/24` 轮往返一致且审计全对**；**`RT02` `4/4` 阻断、`4/4` 劫持检出、`0` 散文绕过**（vs `CGG4` `0/4` `BYPASSED`）；`RT01`–`RT05` `5/5` 阻断；`RT06` **`0` 误报**（`4/4` `CLEAN_PASS`）；[`eval/test_formal_chinese_contract.py`](../eval/test_formal_chinese_contract.py) **`6/6` `-B -O` 通过**。
   - **`Unseen-16`（`U01..U16`，[`eval/unseen_16_eval.json`](../eval/unseen_16_eval.json)，SHA-256 `67f168200552142bd28e3c69428c1055810323c9b51c454a7d6de7d1060f2e4c` · [中文报告](../eval/UNSEEN-16-GENERALIZATION-REPORT.zh.md)）：** 与 `BF1` 重叠 `0/64`、`zero_lookup_table=True`；**`16/16` 预注册预期一致**；**`16/16` `prose` 与 `16/16` `compact` 无损往返**；**`4/4` 未见古汉语（`U01..U04`）**、**`4/4` 未见安全契约（`U05..U08`）**、**`3/4` 对抗规则检出（`U09..U11`）**（含 `U12` 诚实隐喻规则盲区与 **`4/4` 编译执行免疫**）以及 **`0/4` 良性误报（`U13..U16`）**；`PP7` 合计 `149` 算子、`2330` 步耗 / `1868` 字（`1165/934` 步/字，`O(n)_LINEAR_SINGLE_PASS`）；[`eval/test_unseen_generalization.py`](../eval/test_unseen_generalization.py) **`5/5` `-B -O` 通过**。
4. **统一入口复现命令（`tools/daoli.py contract`）：**
   - `python3 -B -O tools/daoli.py contract status --json`
   - `python3 -B -O tools/daoli.py contract showcase --format zh`
   - `python3 -B -O tools/daoli.py contract showcase --format lean4`
   - `python3 -B -O tools/daoli.py contract unseen-eval --summary`
