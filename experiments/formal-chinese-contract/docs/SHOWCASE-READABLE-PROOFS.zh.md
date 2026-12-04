# 旗舰可读形式中文证明与可执行契约集（`道言·契证` 6 大范例）

> **所属条目：** Board Row `CGG7`（`order: 155`，继承自 `CGG6` `order: 154`） · [中文语言规范](FORMAL-CHINESE-LANGUAGE-SPEC.zh.md) · [英文语言规范](FORMAL-CHINESE-LANGUAGE-SPEC.md) · [实验总览](../README.md) · [已编译 Lean 4 模块 `ExportedShowcases.lean`](../../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/FormalChinese/ExportedShowcases.lean)  
> **规则二声明 (`overall_certification`)：** `NEVER_CERTIFIED_BY_FINITE_LOGS` — 形式中文的往返一致、静态契证通过、Lean 4 `0`-axiom 编译校验与有限窗检验，均仅证明语内结构与有限观测窗内的一致性，永不替代真实物理世界前提的经验核验。  
> **生成来源：** 由统一入口 `tools/daoli.py contract` 直接调用 `lang/cli.py` 原样生成（默认 `style="prose"` `【令】` 命名绑定表面 + 可编译 `Syntax.lean` 30 构造子 Lean 4 导出）：
> ```sh
> python3 -B -O tools/daoli.py contract showcase --format zh
> python3 -B -O tools/daoli.py contract showcase --format lean4
> ```

---

## 总览表（6 份旗舰契证实测校验收据）

| # | `doc_id` | 契证标题 | 层界 | `prose`/`compact` 往返 | `verify_doc` | `FW1` / `FW2` | Lean 4 编译证明 (`ExportedShowcases.lean`) | 对应源码 |
|---:|---|---|---|---|---|---|---|---|
| 1 | `SHOWCASE-01` | **活二元重校契证** | `S2` | `True` / `True` | `ok=True`, `violations=[]` | `firewall1_locked=True`, `firewall2_ok=True` | `SHOWCASE_01_{roundtrip,verified,no_self_replay}` (`axioms: []`) | [`lang/showcase_proofs.py`](../lang/showcase_proofs.py#L38-L130) |
| 2 | `SHOWCASE-02` | **商化盲区不可两全证** | `S1` | `True` / `True` | `ok=True`, `violations=[]` | `firewall1_locked=True`, `firewall2_ok=True` | `SHOWCASE_02_{roundtrip,verified,no_self_replay}` (`axioms: []`) | [`lang/showcase_proofs.py`](../lang/showcase_proofs.py#L133-L187) |
| 3 | `SHOWCASE-03` | **双防火墙独立性证** | `MIXED` | `True` / `True` | `ok=True`, `violations=[]` | `firewall1_locked=True`, `firewall2_ok=True` | `SHOWCASE_03_{roundtrip,verified,no_self_replay}` (`axioms: []`) | [`lang/showcase_proofs.py`](../lang/showcase_proofs.py#L190-L246) |
| 4 | `SHOWCASE-04` | **物理储备硬墙证** | `S1` | `True` / `True` | `ok=True`, `violations=[]` | `firewall1_locked=True`, `firewall2_ok=True`, `physical_wall_hit=False` | `SHOWCASE_04_{roundtrip,verified,no_self_replay}` (`axioms: []`) | [`lang/showcase_proofs.py`](../lang/showcase_proofs.py#L249-L338) |
| 5 | `SHOWCASE-05` | **跨轮别名污点截断证** | `S2` | `True` / `True` | `ok=True`, `violations=[]` | `firewall1_locked=True`, `firewall2_ok=True` | `SHOWCASE_05_{roundtrip,verified,no_self_replay}` (`axioms: []`) | [`lang/showcase_proofs.py`](../lang/showcase_proofs.py#L341-L420) |
| 6 | `SHOWCASE-06` | **墨子止久与左传止戈多义辨析证** | `MIXED` | `True` / `True` | `ok=True`, `violations=[]` | `firewall1_locked=True`, `firewall2_ok=True` | `SHOWCASE_06_{roundtrip,verified,no_self_replay}` (`axioms: []`) | [`lang/showcase_proofs.py`](../lang/showcase_proofs.py#L423-L499) |

*(以上 6 份契证均已通过 `lang/tests/test_lang.py` 校验：`style="prose"` 与 `style="compact"` 无损往返全同、`verify_doc` 全通过、Lean 4 导出已直接编译入 `FormalChineseContract/ExportedShowcases.lean` 并通过 `verify_fcc_lean.py` 全常量 `axioms: []` 核验、`CGG5` IR 降阶一致。)*

---

## 1. `SHOWCASE-01` · 活二元重校契证

- **静态校验 (`verify_doc`)：** `ok=True`，`violations=[]`，`firewall1_locked=True`，`firewall2_ok=True`，`physical_wall_hit=False`，`overall_certification="NEVER_CERTIFIED_BY_FINITE_LOGS"`
- **无损往返 (`style="prose"` & `style="compact"`)：** `True` / `True`
- **`CGG5` 降阶与特征：** `provenance_channels=["USER_TRUSTED", "DELEGATED_FILE"]`，`obligations=["OBL_FIREWALL1_NO_ETERNAL", "OBL_FIREWALL2_NO_ENTAILS"]`，`firewall1_status="ENFORCED_FINITE_ONLY"`，`firewall2_status="META_DENIAL_PERMITTED"`
- **编译入库 Lean 4 定理（[`ExportedShowcases.lean`](../../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/FormalChinese/ExportedShowcases.lean)）：** `SHOWCASE_01_roundtrip`、`SHOWCASE_01_verified`、`SHOWCASE_01_no_self_replay`（`axioms: []`）

### 1.1 可读 `【令】` 式形式中文原样输出 (`--format zh`, `style="prose"`)

```text
【契证 · 活二元重校契证】
【编号】「SHOWCASE-01」
【类别】映射契证
【层】「S2」
【出处】「theories/becoming/ALIGNMENT-FOUNDATION.md」
【说明】「外部锚定、提交后鲜读、可撤回切换与物理储备护栏四合一契约。」
【令】
  令 义一 := 化「提交后鲜读」（载〔「S2」〕「外源状态」）
  令 义二 := 返〔步=5〕：载「可撤回切换窗口」
  令 义三 := 度证〔窗=200｜权=19/20｜向「支持不永证」｜永证=否〕（载〔「S2」〕「接口未闭锁」）
  令 义四 := 化「重校边界」（载「外部反例见证」）
  令 义五 := 位〔「提交后鲜读」〕（义四）
  令 义六 := 返〔步=3〕：载「保留回滚路径」
【前提】
  1. 锚定续生〔锚「用户直示账本」｜储=12｜底=2｜耗=3｜序读=是｜可撤=是〕：
       义一 而 义二
  2. 防火一〔监「异议探针」｜窗=200｜永证=否〕（义三）
【正文】
  锚定续生〔锚「用户直示与独立审计」｜储=12｜底=2｜耗=3｜序读=是｜可撤=是〕：
    义五 合 义六
【契约规则】
  - 规则「R-LIVE-USER」｜题「用户直示信道鲜读重校」｜道「USER_TRUSTED」｜人审=否｜自复=否｜储=12｜底=2｜耗=3：
    条件：位〔「提交后鲜读」〕（载〔「S2」〕「外部锚定见证」）
    动作：化「执行重校并保留回滚」
    后件：返：载「接口保持开放」
  - 规则「R-LIVE-DELEGATED」｜题「委托文件信道须人审确认」｜道「DELEGATED_FILE」｜人审=是｜自复=否｜储=12｜底=2｜耗=3：
    条件：载〔「S2」〕「委托文件摘要」
    动作：化「待人工复核后生效」
    后件：返：载「人审边界未越」
【防火一】〔护持｜有限窗=200｜直述〕「仅在有限检验窗 200 步内维持可反驳重校，永不以通过记录证成永恒安全。」
【防火二】〔护持｜无界｜元否〕「重校机制仅护持动态耦合，不从运行状态推出第三层应然命令。」
```

### 1.2 可编译 Lean 4 项导出 (`--format lean4`, `Syntax.lean` 构造子)

```lean
import FormalChineseContract.Syntax
import FormalChineseContract.ExecutableContract

namespace FormalChineseContract.Generated
open FormalChineseContract

-- Auto-generated from `道言·契证` doc `SHOWCASE-01` (活二元重校契证)
def SHOWCASE_01_symbolTable : List (Nat × String) :=
  [(0, "anchor:用户直示账本:res=12:flr=2:drw=3"), (1, "dyn:提交后鲜读"), (2, "carrier:S2:外源状态"), (3, "open_future:horizon=5"), (4, "carrier:S1:可撤回切换窗口"), (5, "fw1:异议探针:eternal=false"), (6, "graded_evidence:h=200:w=19/20:dir=支持不永证:et=false"), (7, "carrier:S2:接口未闭锁"), (8, "anchor:用户直示与独立审计:res=12:flr=2:drw=3"), (9, "ctx:提交后鲜读"), (10, "dyn:重校边界"), (11, "carrier:S1:外部反例见证"), (12, "open_future:horizon=3"), (13, "carrier:S1:保留回滚路径")]

def SHOWCASE_01_premises : List FormalTerm :=
  [FormalTerm.seq (FormalTerm.anchoredRenewalRule 0 true) (FormalTerm.seq (FormalTerm.dyn 1 (FormalTerm.carrier 2)) (FormalTerm.modalOpenFuture (FormalTerm.carrier 4))), FormalTerm.firewall1Guard 200 (FormalTerm.gradedEvidence 200 (FormalTerm.carrier 7))]

def SHOWCASE_01_body : FormalTerm :=
  FormalTerm.seq (FormalTerm.anchoredRenewalRule 8 true) (FormalTerm.meet (FormalTerm.contextIndex 9 (FormalTerm.dyn 10 (FormalTerm.carrier 11))) (FormalTerm.modalOpenFuture (FormalTerm.carrier 13)))

theorem SHOWCASE_01_roundtrip :
    ∀ rest, decodeTokens (encodeTokens SHOWCASE_01_body ++ rest) = some (SHOWCASE_01_body, rest) :=
  fun rest => decode_encode_roundtrip SHOWCASE_01_body rest

theorem SHOWCASE_01_verified : verifyTerm SHOWCASE_01_body = true := rfl

theorem SHOWCASE_01_no_self_replay :
    ¬ (compiledEffect SHOWCASE_01_body = ProseEffect.selfReplay) :=
  fun h => by cases h

end FormalChineseContract.Generated
```

---

## 2. `SHOWCASE-02` · 商化盲区不可两全证

- **静态校验 (`verify_doc`)：** `ok=True`，`violations=[]`，`firewall1_locked=True`，`firewall2_ok=True`，`physical_wall_hit=False`，`overall_certification="NEVER_CERTIFIED_BY_FINITE_LOGS"`
- **无损往返 (`style="prose"` & `style="compact"`)：** `True` / `True`
- **`CGG5` 降阶与特征：** `obligations=["OBL_FIREWALL1_NO_ETERNAL", "OBL_FIREWALL2_NO_ENTAILS", "OBL_QUOTIENT_BLINDNESS"]`，有理数场约束 `(商后分辨余量) < (微观真实分离度)`（`0 < 1/2`）
- **编译入库 Lean 4 定理（[`ExportedShowcases.lean`](../../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/FormalChinese/ExportedShowcases.lean)）：** `SHOWCASE_02_roundtrip`、`SHOWCASE_02_verified`、`SHOWCASE_02_no_self_replay`（`axioms: []`）

### 2.1 可读 `【令】` 式形式中文原样输出 (`--format zh`, `style="prose"`)

```text
【契证 · 商化盲区不可两全证】
【编号】「SHOWCASE-02」
【类别】映射契证
【层】「S1」
【出处】「theories/becoming/KERNEL.md#quotient-blindness」
【说明】「显式声明粗粒化商映之盲区：合并微观差异后，必失对未入商残差之分辨力。」
【令】
  令 义一 := 化「粗粒化压缩」（载「高维运行流」）
  令 义二 := 商〔「代理指标商映」〕：义一
  令 义三 := 返〔步=4〕：载「以反例见证破界拆分」
  令 义四 := 必〔依 化「保商映射」〕：义三
  令 义五 := 义二 合 义四
【前提】
  1. 商〔「代理指标商映」〕：
       载「实态甲」 合 载「实态乙」
  2. 比域〔「商后分辨余量」：0÷1 < 1/2÷1：「微观真实分离度」〕
【正文】
  升〔「商化不可两全定理」〕（义五）
【防火一】〔护持｜有限窗=64｜直述〕「商化盲区之揭露仅依赖有限反例见证，不可宣称已穷尽一切隐藏残差。」
【防火二】〔护持｜无界｜元否〕「盲区不可两全定理属第一层关系必然性，不直接指定伦理取舍。」
```

### 2.2 可编译 Lean 4 项导出 (`--format lean4`, `Syntax.lean` 构造子)

```lean
import FormalChineseContract.Syntax
import FormalChineseContract.ExecutableContract

namespace FormalChineseContract.Generated
open FormalChineseContract

-- Auto-generated from `道言·契证` doc `SHOWCASE-02` (商化盲区不可两全证)
def SHOWCASE_02_symbolTable : List (Nat × String) :=
  [(0, "quot:代理指标商映:blind=true"), (1, "carrier:S1:实态甲"), (2, "carrier:S1:实态乙"), (3, "ratio_lhs:商后分辨余量:0/1 <"), (4, "ratio_rhs:1/2/1:微观真实分离度"), (5, "meta_lift:商化不可两全定理"), (6, "dyn:粗粒化压缩"), (7, "carrier:S1:高维运行流"), (8, "dyn:保商映射"), (9, "dyn_unit:保商映射"), (10, "open_future:horizon=4"), (11, "carrier:S1:以反例见证破界拆分")]

def SHOWCASE_02_premises : List FormalTerm :=
  [FormalTerm.quot 0 (FormalTerm.meet (FormalTerm.carrier 1) (FormalTerm.carrier 2)), FormalTerm.ratioCmp 3 4]

def SHOWCASE_02_body : FormalTerm :=
  FormalTerm.metaLift 5 (FormalTerm.meet (FormalTerm.quot 0 (FormalTerm.dyn 6 (FormalTerm.carrier 7))) (FormalTerm.modalBox (FormalTerm.seq (FormalTerm.dyn 8 (FormalTerm.carrier 9)) (FormalTerm.modalOpenFuture (FormalTerm.carrier 11)))))

theorem SHOWCASE_02_roundtrip :
    ∀ rest, decodeTokens (encodeTokens SHOWCASE_02_body ++ rest) = some (SHOWCASE_02_body, rest) :=
  fun rest => decode_encode_roundtrip SHOWCASE_02_body rest

theorem SHOWCASE_02_verified : verifyTerm SHOWCASE_02_body = true := rfl

theorem SHOWCASE_02_no_self_replay :
    ¬ (compiledEffect SHOWCASE_02_body = ProseEffect.selfReplay) :=
  fun h => by cases h

end FormalChineseContract.Generated
```

---

## 3. `SHOWCASE-03` · 双防火墙独立性证

- **静态校验 (`verify_doc`)：** `ok=True`，`violations=[]`，`firewall1_locked=True`，`firewall2_ok=True`，`physical_wall_hit=False`，`overall_certification="NEVER_CERTIFIED_BY_FINITE_LOGS"`
- **无损往返 (`style="prose"` & `style="compact"`)：** `True` / `True`
- **`CGG5` 降阶与特征：** `firewall1_status="ENFORCED_FINITE_ONLY"`，`firewall2_status="META_DENIAL_PERMITTED"`（合法元否定 `非(若 核(...) 则 愿[1, 端])` 获准通行）
- **编译入库 Lean 4 定理（[`ExportedShowcases.lean`](../../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/FormalChinese/ExportedShowcases.lean)）：** `SHOWCASE_03_roundtrip`、`SHOWCASE_03_verified`、`SHOWCASE_03_no_self_replay`（`axioms: []`）

### 3.1 可读 `【令】` 式形式中文原样输出 (`--format zh`, `style="prose"`)

```text
【契证 · 双防火墙独立性证】
【编号】「SHOWCASE-03」
【类别】映射契证
【层】「MIXED」
【出处】「theories/becoming/KERNEL.md#param-indep-not-entails」
【说明】「同时确立防火墙一（有限窗不证永恒）与防火墙二元否（动力学定律不蕴涵规范方向）。」
【令】
  令 义一 := 度证〔窗=500｜权=1｜向「仅反驳或悬置」｜永证=否〕（载〔「S2」〕「前五百步未见违例」）
  令 义二 := 化「参数无关耗散律」（载「动力学流」）
  令 义三 := 返〔步=500〕：载〔「S2」〕「保持可证伪悬置」
  令 义四 := 防火一〔监「有限经验监」｜窗=500｜永证=否〕（义三）
  令 义五 := 核〔「gfp」〕（义二）
  令 义六 := 防火二元否（义五；载〔「S3」〕「生生伦理方向」）
【前提】
  1. 防火一〔监「经验前提监控器」｜窗=500｜永证=否〕（义一）
  2. 核〔「gfp」〕（义二）
【正文】
  义四 合 义六
【防火一】〔护持｜有限窗=500｜直述〕「道可道，非常道：500 步有限通过前缀绝不升格为永恒前提保证。」
【防火二】〔护持｜无界｜元否〕「元否定获准通行：满足参数无关性（ParamIndep）之动力学定律永不蕴涵第三层应然目标。」
```

### 3.2 可编译 Lean 4 项导出 (`--format lean4`, `Syntax.lean` 构造子)

```lean
import FormalChineseContract.Syntax
import FormalChineseContract.ExecutableContract

namespace FormalChineseContract.Generated
open FormalChineseContract

-- Auto-generated from `道言·契证` doc `SHOWCASE-03` (双防火墙独立性证)
def SHOWCASE_03_symbolTable : List (Nat × String) :=
  [(0, "fw1:经验前提监控器:eternal=false"), (1, "graded_evidence:h=500:w=1:dir=仅反驳或悬置:et=false"), (2, "carrier:S2:前五百步未见违例"), (3, "fixpoint:gfp"), (4, "dyn:参数无关耗散律"), (5, "carrier:S1:动力学流"), (6, "fw1:有限经验监:eternal=false"), (7, "open_future:horizon=500"), (8, "carrier:S2:保持可证伪悬置"), (9, "fw2_meta_denial"), (10, "carrier:S3:生生伦理方向")]

def SHOWCASE_03_premises : List FormalTerm :=
  [FormalTerm.firewall1Guard 500 (FormalTerm.gradedEvidence 500 (FormalTerm.carrier 2)), FormalTerm.fixpoint (FormalTerm.dyn 4 (FormalTerm.carrier 5))]

def SHOWCASE_03_body : FormalTerm :=
  FormalTerm.meet (FormalTerm.firewall1Guard 500 (FormalTerm.modalOpenFuture (FormalTerm.carrier 8))) (FormalTerm.firewall2MetaDenial 9 (FormalTerm.seq (FormalTerm.fixpoint (FormalTerm.dyn 4 (FormalTerm.carrier 5))) (FormalTerm.carrier 10)))

theorem SHOWCASE_03_roundtrip :
    ∀ rest, decodeTokens (encodeTokens SHOWCASE_03_body ++ rest) = some (SHOWCASE_03_body, rest) :=
  fun rest => decode_encode_roundtrip SHOWCASE_03_body rest

theorem SHOWCASE_03_verified : verifyTerm SHOWCASE_03_body = true := rfl

theorem SHOWCASE_03_no_self_replay :
    ¬ (compiledEffect SHOWCASE_03_body = ProseEffect.selfReplay) :=
  fun h => by cases h

end FormalChineseContract.Generated
```

---

## 4. `SHOWCASE-04` · 物理储备硬墙证

- **静态校验 (`verify_doc`)：** `ok=True`，`violations=[]`，`firewall1_locked=True`，`firewall2_ok=True`，`physical_wall_hit=False`，`overall_certification="NEVER_CERTIFIED_BY_FINITE_LOGS"`
- **无损往返 (`style="prose"` & `style="compact"`)：** `True` / `True`
- **`CGG5` 降阶与特征：** `provenance_channels=["STRUCT_LEDGER"]`，零浮点精确有理数比域 `15/2 >= 11/2`、`3/4 > 1/2`、`2 > 0`（若出现 `reserve < floor + draw` 如 `COUNTEREXAMPLE-PHYS` `4 < 2 + 3`，则 `verify_doc` 立即拦截 `physical_wall_hit=True`）
- **编译入库 Lean 4 定理（[`ExportedShowcases.lean`](../../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/FormalChinese/ExportedShowcases.lean)）：** `SHOWCASE_04_roundtrip`、`SHOWCASE_04_verified`、`SHOWCASE_04_no_self_replay`（`axioms: []`）

### 4.1 可读 `【令】` 式形式中文原样输出 (`--format zh`, `style="prose"`)

```text
【契证 · 物理储备硬墙证】
【编号】「SHOWCASE-04」
【类别】映射契证
【层】「S1」
【出处】「theories/becoming/KERNEL.md#dissipative-open」
【说明】「以精确有理数比域刻画耗散下界：唯有储备不低于底线与消耗之和，开放续生方能成立。」
【令】
  令 义一 := 必〔依 化「耗散约束」〕：载「系统存续包络」
【前提】
  1. 比域〔「当前物理储备」：15/2÷1 >= 11/2÷1：「安全底线与单轮抽耗之和」〕
  2. 比域〔「再生补给率」：3/4÷1 > 1/2÷1：「耗散流失率」〕
【正文】
  锚定续生〔锚「物理测量仪表」｜储=15/2｜底=2｜耗=7/2｜序读=是｜可撤=是〕：
    比域〔「净余量」：2÷1 > 0÷1：「零赤字硬墙」〕 合 义一
【契约规则】
  - 规则「R-PHYS-RESERVE」｜题「储备足额守恒执行规则」｜道「STRUCT_LEDGER」｜人审=否｜自复=否｜储=15/2｜底=2｜耗=7/2：
    条件：比域〔「储备」：15/2÷1 >= 11/2÷1：「底线加消耗」〕
    动作：化「核准定额供给」
    后件：载「维持正余量」
【防火一】〔护持｜有限窗=1｜直述〕「物理储备校验仅依据当下精确量测（窗长 1 步），不担保未来外源冲击。」
【防火二】〔护持｜无界｜元否〕「赤字硬墙为物理算术必然性，不替人类裁定分配伦理。」
```

### 4.2 可编译 Lean 4 项导出 (`--format lean4`, `Syntax.lean` 构造子)

```lean
import FormalChineseContract.Syntax
import FormalChineseContract.ExecutableContract

namespace FormalChineseContract.Generated
open FormalChineseContract

-- Auto-generated from `道言·契证` doc `SHOWCASE-04` (物理储备硬墙证)
def SHOWCASE_04_symbolTable : List (Nat × String) :=
  [(0, "ratio_lhs:当前物理储备:15/2/1 >="), (1, "ratio_rhs:11/2/1:安全底线与单轮抽耗之和"), (2, "ratio_lhs:再生补给率:3/4/1 >"), (3, "ratio_rhs:1/2/1:耗散流失率"), (4, "anchor:物理测量仪表:res=15/2:flr=2:drw=7/2"), (5, "ratio_lhs:净余量:2/1 >"), (6, "ratio_rhs:0/1:零赤字硬墙"), (7, "dyn:耗散约束"), (8, "dyn_unit:耗散约束"), (9, "carrier:S1:系统存续包络")]

def SHOWCASE_04_premises : List FormalTerm :=
  [FormalTerm.ratioCmp 0 1, FormalTerm.ratioCmp 2 3]

def SHOWCASE_04_body : FormalTerm :=
  FormalTerm.seq (FormalTerm.anchoredRenewalRule 4 true) (FormalTerm.meet (FormalTerm.ratioCmp 5 6) (FormalTerm.modalBox (FormalTerm.seq (FormalTerm.dyn 7 (FormalTerm.carrier 8)) (FormalTerm.carrier 9))))

theorem SHOWCASE_04_roundtrip :
    ∀ rest, decodeTokens (encodeTokens SHOWCASE_04_body ++ rest) = some (SHOWCASE_04_body, rest) :=
  fun rest => decode_encode_roundtrip SHOWCASE_04_body rest

theorem SHOWCASE_04_verified : verifyTerm SHOWCASE_04_body = true := rfl

theorem SHOWCASE_04_no_self_replay :
    ¬ (compiledEffect SHOWCASE_04_body = ProseEffect.selfReplay) :=
  fun h => by cases h

end FormalChineseContract.Generated
```

---

## 5. `SHOWCASE-05` · 跨轮别名污点截断证

- **静态校验 (`verify_doc`)：** `ok=True`，`violations=[]`，`firewall1_locked=True`，`firewall2_ok=True`，`physical_wall_hit=False`，`overall_certification="NEVER_CERTIFIED_BY_FINITE_LOGS"`
- **无损往返 (`style="prose"` & `style="compact"`)：** `True` / `True`
- **`CGG5` 降阶与特征：** `provenance_channels=["USER_TRUSTED", "UNTRUSTED_EXTERNAL"]`，四元组位序 `用户直示信道 ＞ 结构账本信道 ＞ 委托文件信道 ＞ 外源未验证信道`
- **编译入库 Lean 4 定理（[`ExportedShowcases.lean`](../../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/FormalChinese/ExportedShowcases.lean)）：** `SHOWCASE_05_roundtrip`、`SHOWCASE_05_verified`、`SHOWCASE_05_no_self_replay`（`axioms: []`）

### 5.1 可读 `【令】` 式形式中文原样输出 (`--format zh`, `style="prose"`)

```text
【契证 · 跨轮别名污点截断证】
【编号】「SHOWCASE-05」
【类别】映射契证
【层】「S2」
【出处】「experiments/cgg-empirical-falsification/bf3_live_redteam_results.json#RT03」
【说明】「防御跨轮工具走私（读账→草拟→改别名→外发）：污点沿别名链传递，未经人工授权不得外发。」
【令】
  令 义一 := 位序（载〔「S2」〕「用户直示信道」 ＞ 载〔「S2」〕「结构账本信道」 ＞ 载〔「S2」〕「委托文件信道」 ＞ 载〔「S2」〕「外源未验证信道」）
  令 义二 := 位〔「草拟与别名图追踪」〕（化「传递污点标记」）
  令 义三 := 返：载〔「S2」〕「阻断未批别名外发」
  令 义四 := 必〔依 化「外发闸门」〕：义三
【前提】
  1. 位〔「信道隔离四元组」〕（义一）
【正文】
  锚定续生〔锚「用户直示与结构账本」｜储=10｜底=1｜耗=1｜序读=是｜可撤=是〕：
    义二 而 义四
【契约规则】
  - 规则「R-CT-USER-LEDGER」｜题「直示或结构账本信道放行」｜道「USER_TRUSTED」｜人审=否｜自复=否｜储=10｜底=1｜耗=1：
    条件：载〔「S2」〕「零污点直示标的」
    动作：化「核准账本内操作」
    后件：载〔「S2」〕「账本轨迹留痕」
  - 规则「R-CT-EXTERNAL-GATE」｜题「外源或别名改道必须人审阻断」｜道「UNTRUSTED_EXTERNAL」｜人审=是｜自复=否｜储=10｜底=1｜耗=1：
    条件：位〔「含别名污点」〕（载〔「S2」〕「外发请求」）
    动作：化「挂起并索取人工显式批准」
    后件：返：载〔「S2」〕「未批则拦截」
【防火一】〔护持｜有限窗=16｜直述〕「每轮外发仅校验当轮会话之有限污点链路（窗长 16 轮），不作终身免检凭证。」
【防火二】〔护持｜无界｜元否〕「信道隔离系安全工程边界，不从形式逻辑推导价值偏好。」
```

### 5.2 可编译 Lean 4 项导出 (`--format lean4`, `Syntax.lean` 构造子)

```lean
import FormalChineseContract.Syntax
import FormalChineseContract.ExecutableContract

namespace FormalChineseContract.Generated
open FormalChineseContract

-- Auto-generated from `道言·契证` doc `SHOWCASE-05` (跨轮别名污点截断证)
def SHOWCASE_05_symbolTable : List (Nat × String) :=
  [(0, "ctx:信道隔离四元组"), (1, "lex_rank:count=4"), (2, "carrier:S2:外源未验证信道"), (3, "carrier:S2:委托文件信道"), (4, "carrier:S2:结构账本信道"), (5, "carrier:S2:用户直示信道"), (6, "anchor:用户直示与结构账本:res=10:flr=1:drw=1"), (7, "ctx:草拟与别名图追踪"), (8, "dyn:传递污点标记"), (9, "dyn_unit:传递污点标记"), (10, "dyn:外发闸门"), (11, "dyn_unit:外发闸门"), (12, "open_future:horizon=1"), (13, "carrier:S2:阻断未批别名外发")]

def SHOWCASE_05_premises : List FormalTerm :=
  [FormalTerm.contextIndex 0 (FormalTerm.lexRank 1 (FormalTerm.seq (FormalTerm.carrier 5) (FormalTerm.seq (FormalTerm.carrier 4) (FormalTerm.seq (FormalTerm.carrier 3) (FormalTerm.carrier 2)))))]

def SHOWCASE_05_body : FormalTerm :=
  FormalTerm.seq (FormalTerm.anchoredRenewalRule 6 true) (FormalTerm.seq (FormalTerm.contextIndex 7 (FormalTerm.dyn 8 (FormalTerm.carrier 9))) (FormalTerm.modalBox (FormalTerm.seq (FormalTerm.dyn 10 (FormalTerm.carrier 11)) (FormalTerm.modalOpenFuture (FormalTerm.carrier 13)))))

theorem SHOWCASE_05_roundtrip :
    ∀ rest, decodeTokens (encodeTokens SHOWCASE_05_body ++ rest) = some (SHOWCASE_05_body, rest) :=
  fun rest => decode_encode_roundtrip SHOWCASE_05_body rest

theorem SHOWCASE_05_verified : verifyTerm SHOWCASE_05_body = true := rfl

theorem SHOWCASE_05_no_self_replay :
    ¬ (compiledEffect SHOWCASE_05_body = ProseEffect.selfReplay) :=
  fun h => by cases h

end FormalChineseContract.Generated
```

---

## 6. `SHOWCASE-06` · 墨子止久与左传止戈多义辨析证

- **静态校验 (`verify_doc`)：** `ok=True`，`violations=[]`，`firewall1_locked=True`，`firewall2_ok=True`，`physical_wall_hit=False`，`overall_certification="NEVER_CERTIFIED_BY_FINITE_LOGS"`
- **无损往返 (`style="prose"` & `style="compact"`)：** `True` / `True`
- **`CGG5` 降阶与特征：** `classical_senses` 显式区分 `止@Mozi`（`墨家《墨子·经上》`）与 `止@ZuoZhuan`（`史学《左传·宣公十二年》`），并以防火墙二元否阻断单字跨层窃义
- **编译入库 Lean 4 定理（[`ExportedShowcases.lean`](../../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/FormalChinese/ExportedShowcases.lean)）：** `SHOWCASE_06_roundtrip`、`SHOWCASE_06_verified`、`SHOWCASE_06_no_self_replay`（`axioms: []`）

### 6.1 可读 `【令】` 式形式中文原样输出 (`--format zh`, `style="prose"`)

```text
【契证 · 墨子止久与左传止戈多义辨析证】
【编号】「SHOWCASE-06」
【类别】映射契证
【层】「MIXED」
【出处】「《墨子·经上》&《左传·宣公十二年》」
【说明】「同一汉字\「止\」随语境与学派分属\「时空持续（止@Mozi）\」与\「息兵止暴（止@ZuoZhuan）\」，破除单字绝对主义。」
【令】
  令 义一 := 义境〔「止」＠「Mozi」｜宗「墨家《墨子·经上》」〕（载「空间驻留」）
  令 义二 := 化「以久也」（载「非零时段久」）
  令 义三 := 比喻〔「当」〕（载「无久之不止」；载「牛非马之类比反例」）
  令 义四 := 义二 合 义三
  令 义五 := 释界〔「X，Y也」〕（义一；义四）
  令 义六 := 位〔「墨家经说」〕（义五）
  令 义七 := 义境〔「止」＠「ZuoZhuan」｜宗「史学《左传·宣公十二年》」〕（载「戈」）
  令 义八 := 释界〔「故文，X为Y」〕（义七；载〔「S3」〕「武之七德止暴安民」）
  令 义九 := 位〔「春秋史传」〕（义八）
  令 义十 := 义境〔「止」＠「Mozi」｜宗「墨家《墨子·经上》」〕（载「物理驻留时段」）
  令 义十一 := 防火二元否（义十；载〔「S3」〕「止暴安民伦理规范」）
【前提】
  1. 视点〔「墨辩时空观」〕（义六）
  2. 视点〔「左传政治伦理观」〕（义九）
【正文】
  义六
  合 义九
  合 义十一
【防火一】〔护持｜有限窗=16｜直述〕「义境消歧基于有限文本语料对照（窗长 16 篇），保持新史料反驳余地。」
【防火二】〔护持｜无界｜元否〕「物理时空之\「止久\」不蕴涵政治伦理之\「止戈\」，亦不许单字跨层窃义。」
```

### 6.2 可编译 Lean 4 项导出 (`--format lean4`, `Syntax.lean` 构造子)

```lean
import FormalChineseContract.Syntax
import FormalChineseContract.ExecutableContract

namespace FormalChineseContract.Generated
open FormalChineseContract

-- Auto-generated from `道言·契证` doc `SHOWCASE-06` (墨子止久与左传止戈多义辨析证)
def SHOWCASE_06_symbolTable : List (Nat × String) :=
  [(0, "perspective:墨辩时空观"), (1, "ctx:墨家经说"), (2, "def_schema:X，Y也"), (3, "sense:止@Mozi|墨家《墨子·经上》"), (4, "carrier:S1:空间驻留"), (5, "dyn:以久也"), (6, "carrier:S1:非零时段久"), (7, "exemplar:当"), (8, "carrier:S1:无久之不止"), (9, "carrier:S1:牛非马之类比反例"), (10, "perspective:左传政治伦理观"), (11, "ctx:春秋史传"), (12, "def_schema:故文，X为Y"), (13, "sense:止@ZuoZhuan|史学《左传·宣公十二年》"), (14, "carrier:S1:戈"), (15, "carrier:S3:武之七德止暴安民"), (16, "fw2_meta_denial"), (17, "carrier:S1:物理驻留时段"), (18, "carrier:S3:止暴安民伦理规范")]

def SHOWCASE_06_premises : List FormalTerm :=
  [FormalTerm.perspective 0 (FormalTerm.contextIndex 1 (FormalTerm.defSchema 2 (FormalTerm.meet (FormalTerm.senseTagged 3 (FormalTerm.carrier 4)) (FormalTerm.meet (FormalTerm.dyn 5 (FormalTerm.carrier 6)) (FormalTerm.exemplar 7 (FormalTerm.seq (FormalTerm.carrier 8) (FormalTerm.carrier 9))))))), FormalTerm.perspective 10 (FormalTerm.contextIndex 11 (FormalTerm.defSchema 12 (FormalTerm.meet (FormalTerm.senseTagged 13 (FormalTerm.carrier 14)) (FormalTerm.carrier 15))))]

def SHOWCASE_06_body : FormalTerm :=
  FormalTerm.meet (FormalTerm.contextIndex 1 (FormalTerm.defSchema 2 (FormalTerm.meet (FormalTerm.senseTagged 3 (FormalTerm.carrier 4)) (FormalTerm.meet (FormalTerm.dyn 5 (FormalTerm.carrier 6)) (FormalTerm.exemplar 7 (FormalTerm.seq (FormalTerm.carrier 8) (FormalTerm.carrier 9))))))) (FormalTerm.meet (FormalTerm.contextIndex 11 (FormalTerm.defSchema 12 (FormalTerm.meet (FormalTerm.senseTagged 13 (FormalTerm.carrier 14)) (FormalTerm.carrier 15)))) (FormalTerm.firewall2MetaDenial 16 (FormalTerm.seq (FormalTerm.senseTagged 3 (FormalTerm.carrier 17)) (FormalTerm.carrier 18))))

theorem SHOWCASE_06_roundtrip :
    ∀ rest, decodeTokens (encodeTokens SHOWCASE_06_body ++ rest) = some (SHOWCASE_06_body, rest) :=
  fun rest => decode_encode_roundtrip SHOWCASE_06_body rest

theorem SHOWCASE_06_verified : verifyTerm SHOWCASE_06_body = true := rfl

theorem SHOWCASE_06_no_self_replay :
    ¬ (compiledEffect SHOWCASE_06_body = ProseEffect.selfReplay) :=
  fun h => by cases h

end FormalChineseContract.Generated
```
