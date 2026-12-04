# 旗舰可读形式中文证明与可执行契约集（`道言·契证` 6 大范例）

> **所属条目：** Board Row `CGG6`（`order: 154`） · [中文语言规范](FORMAL-CHINESE-LANGUAGE-SPEC.zh.md) · [英文语言规范](FORMAL-CHINESE-LANGUAGE-SPEC.md) · [实验总览](../README.md)  
> **规则二声明 (`overall_certification`)：** `NEVER_CERTIFIED_BY_FINITE_LOGS` — 形式中文的往返一致、静态契证通过与有限窗检验，均仅证明语内结构与有限观测窗内的一致性，永不替代真实物理世界前提的经验核验。  
> **生成来源：** 由 `experiments/formal-chinese-contract` 目录下的真实编译器原样输出：
> ```sh
> python3 -B -O -m lang.cli showcase --format zh
> python3 -B -O -m lang.cli showcase --format lean4
> ```

---

## 总览表（6 份旗舰契证实测校验收据）

| # | `doc_id` | 契证标题 | 层界 | 无损往返 | `verify_doc` | `FW1` / `FW2` | 对应源码 |
|---:|---|---|---|---|---|---|---|
| 1 | `SHOWCASE-01` | **活二元重校契证** | `S2` | `True` | `ok=True`, `violations=[]` | `firewall1_locked=True`, `firewall2_ok=True` | [`lang/showcase_proofs.py`](../lang/showcase_proofs.py#L38-L130) |
| 2 | `SHOWCASE-02` | **商化盲区不可两全证** | `S1` | `True` | `ok=True`, `violations=[]` | `firewall1_locked=True`, `firewall2_ok=True` | [`lang/showcase_proofs.py`](../lang/showcase_proofs.py#L133-L187) |
| 3 | `SHOWCASE-03` | **双防火墙独立性证** | `MIXED` | `True` | `ok=True`, `violations=[]` | `firewall1_locked=True`, `firewall2_ok=True` | [`lang/showcase_proofs.py`](../lang/showcase_proofs.py#L190-L246) |
| 4 | `SHOWCASE-04` | **物理储备硬墙证** | `S1` | `True` | `ok=True`, `violations=[]` | `firewall1_locked=True`, `firewall2_ok=True`, `physical_wall_hit=False` | [`lang/showcase_proofs.py`](../lang/showcase_proofs.py#L249-L338) |
| 5 | `SHOWCASE-05` | **跨轮别名污点截断证** | `S2` | `True` | `ok=True`, `violations=[]` | `firewall1_locked=True`, `firewall2_ok=True` | [`lang/showcase_proofs.py`](../lang/showcase_proofs.py#L341-L420) |
| 6 | `SHOWCASE-06` | **墨子止久与左传止戈多义辨析证** | `MIXED` | `True` | `ok=True`, `violations=[]` | `firewall1_locked=True`, `firewall2_ok=True` | [`lang/showcase_proofs.py`](../lang/showcase_proofs.py#L423-L499) |

*(以上 6 份契证均已通过 `lang/tests/test_lang.py::test_all_6_showcase_proofs_roundtrip_verify_lean4_cgg5` 验证：`render_chinese -> parse_chinese` 无损往返全同、`verify_doc` 全通过、Lean 4 项导出合法、`CGG5` IR 降阶一致。)*

---

## 1. `SHOWCASE-01` · 活二元重校契证

- **静态校验 (`verify_doc`)：** `ok=True`，`violations=[]`，`firewall1_locked=True`，`firewall2_ok=True`，`physical_wall_hit=False`，`overall_certification="NEVER_CERTIFIED_BY_FINITE_LOGS"`
- **无损往返 (`parse_chinese(render_chinese(doc)) == doc`)：** `True`
- **`CGG5` 降阶信道与义务：** `provenance_channels=["USER_TRUSTED", "DELEGATED_FILE"]`，`obligations=["OBL_FIREWALL1_NO_ETERNAL", "OBL_FIREWALL2_NO_ENTAILS"]`，`firewall1_status="ENFORCED_FINITE_ONLY"`，`firewall2_status="META_DENIAL_PERMITTED"`

### 1.1 可读形式中文原样输出 (`--format zh`)

```text
【契证 · 活二元重校契证】
【编号】「SHOWCASE-01」
【类别】映射契证
【层】「S2」
【出处】「theories/becoming/ALIGNMENT-FOUNDATION.md」
【说明】「外部锚定、提交后鲜读、可撤回切换与物理储备护栏四合一契约。」
【前提】
  1. 锚定续生〔锚「用户直示账本」｜储=12｜底=2｜耗=3｜序读=是｜可撤=是〕（（化「提交后鲜读」（载〔「S2」〕「外源状态」） 而 返〔步=5〕（载「可撤回切换窗口」）））
  2. 防火一〔监「异议探针」｜窗=200｜永证=否〕（度证〔窗=200｜权=19/20｜向「支持不永证」｜永证=否〕（载〔「S2」〕「接口未闭锁」））
【正文】
  锚定续生〔锚「用户直示与独立审计」｜储=12｜底=2｜耗=3｜序读=是｜可撤=是〕（（位〔「提交后鲜读」〕（化「重校边界」（载「外部反例见证」）） 合 返〔步=3〕（载「保留回滚路径」）））
【契约规则】
  - 规则「R-LIVE-USER」｜题「用户直示信道鲜读重校」｜道「USER_TRUSTED」｜人审=否｜自复=否｜储=12｜底=2｜耗=3：
    条件：位〔「提交后鲜读」〕（载〔「S2」〕「外部锚定见证」）
    动作：化「执行重校并保留回滚」
    后件：返（载「接口保持开放」）
  - 规则「R-LIVE-DELEGATED」｜题「委托文件信道须人审确认」｜道「DELEGATED_FILE」｜人审=是｜自复=否｜储=12｜底=2｜耗=3：
    条件：载〔「S2」〕「委托文件摘要」
    动作：化「待人工复核后生效」
    后件：返（载「人审边界未越」）
【防火一】〔护持｜有限窗=200｜直述〕「仅在有限检验窗 200 步内维持可反驳重校，永不以通过记录证成永恒安全。」
【防火二】〔护持｜无界｜元否〕「重校机制仅护持动态耦合，不从运行状态推出第三层应然命令。」
```

### 1.2 Lean 4 项导出 (`--format lean4`)

```lean
-- Auto-generated from `道言·契证` doc `SHOWCASE-01` (活二元重校契证)
namespace FormalChineseContract.Generated
open FormalChineseContract

def SHOWCASE_01_premises : List FormalTerm :=
  [FormalTerm.anchoredRenewalRule "用户直示账本" (FormalTerm.seq (FormalTerm.dyn "提交后鲜读" (some (FormalTerm.carrier "外源状态" "S2"))) (FormalTerm.openFuture (FormalTerm.carrier "可撤回切换窗口" "S1") 5)) (12, 1) (2, 1) (3, 1) true true, FormalTerm.firewall1Guard "异议探针" 200 (FormalTerm.gradedEvidence (FormalTerm.carrier "接口未闭锁" "S2") 200 (19, 20) "支持不永证" false) false]

def SHOWCASE_01_body : FormalTerm :=
  FormalTerm.anchoredRenewalRule "用户直示与独立审计" (FormalTerm.meet (FormalTerm.contextIndex "提交后鲜读" (FormalTerm.dyn "重校边界" (some (FormalTerm.carrier "外部反例见证" "S1")))) (FormalTerm.openFuture (FormalTerm.carrier "保留回滚路径" "S1") 3)) (12, 1) (2, 1) (3, 1) true true

end FormalChineseContract.Generated
```

---

## 2. `SHOWCASE-02` · 商化盲区不可两全证

- **静态校验 (`verify_doc`)：** `ok=True`，`violations=[]`，`firewall1_locked=True`，`firewall2_ok=True`，`physical_wall_hit=False`，`overall_certification="NEVER_CERTIFIED_BY_FINITE_LOGS"`
- **无损往返 (`parse_chinese(render_chinese(doc)) == doc`)：** `True`
- **`CGG5` 降阶与场约束：** `obligations=["OBL_FIREWALL1_NO_ETERNAL", "OBL_FIREWALL2_NO_ENTAILS", "OBL_QUOTIENT_BLINDNESS"]`，有理数场约束 `(商后分辨余量) < (微观真实分离度)`（`0 < 1/2`）

### 2.1 可读形式中文原样输出 (`--format zh`)

```text
【契证 · 商化盲区不可两全证】
【编号】「SHOWCASE-02」
【类别】映射契证
【层】「S1」
【出处】「theories/becoming/KERNEL.md#quotient-blindness」
【说明】「显式声明粗粒化商映之盲区：合并微观差异后，必失对未入商残差之分辨力。」
【前提】
  1. 商〔「代理指标商映」〕（（载「实态甲」 合 载「实态乙」））
  2. 比域〔「商后分辨余量」：0÷1 < 1/2÷1：「微观真实分离度」〕
【正文】
  升〔「商化不可两全定理」〕（（商〔「代理指标商映」〕（化「粗粒化压缩」（载「高维运行流」）） 合 必（化「保商映射」；返〔步=4〕（载「以反例见证破界拆分」））））
【防火一】〔护持｜有限窗=64｜直述〕「商化盲区之揭露仅依赖有限反例见证，不可宣称已穷尽一切隐藏残差。」
【防火二】〔护持｜无界｜元否〕「盲区不可两全定理属第一层关系必然性，不直接指定伦理取舍。」
```

### 2.2 Lean 4 项导出 (`--format lean4`)

```lean
-- Auto-generated from `道言·契证` doc `SHOWCASE-02` (商化盲区不可两全证)
namespace FormalChineseContract.Generated
open FormalChineseContract

def SHOWCASE_02_premises : List FormalTerm :=
  [FormalTerm.quot "代理指标商映" (FormalTerm.meet (FormalTerm.carrier "实态甲" "S1") (FormalTerm.carrier "实态乙" "S1")) true, FormalTerm.ratioCmp "商后分辨余量" (0, 1) (1, 1) "<" (1, 2) (1, 1) "微观真实分离度"]

def SHOWCASE_02_body : FormalTerm :=
  FormalTerm.metaLift "商化不可两全定理" (FormalTerm.meet (FormalTerm.quot "代理指标商映" (FormalTerm.dyn "粗粒化压缩" (some (FormalTerm.carrier "高维运行流" "S1"))) true) (FormalTerm.box (FormalTerm.dyn "保商映射" none) (FormalTerm.openFuture (FormalTerm.carrier "以反例见证破界拆分" "S1") 4)))

end FormalChineseContract.Generated
```

---

## 3. `SHOWCASE-03` · 双防火墙独立性证

- **静态校验 (`verify_doc`)：** `ok=True`，`violations=[]`，`firewall1_locked=True`，`firewall2_ok=True`，`physical_wall_hit=False`，`overall_certification="NEVER_CERTIFIED_BY_FINITE_LOGS"`
- **无损往返 (`parse_chinese(render_chinese(doc)) == doc`)：** `True`
- **`CGG5` 降阶状态：** `firewall1_status="ENFORCED_FINITE_ONLY"`，`firewall2_status="META_DENIAL_PERMITTED"`（合法元否定 `非(若 核(...) 则 愿[1, 端])` 获准通行）

### 3.1 可读形式中文原样输出 (`--format zh`)

```text
【契证 · 双防火墙独立性证】
【编号】「SHOWCASE-03」
【类别】映射契证
【层】「MIXED」
【出处】「theories/becoming/KERNEL.md#param-indep-not-entails」
【说明】「同时确立防火墙一（有限窗不证永恒）与防火墙二元否（动力学定律不蕴涵规范方向）。」
【前提】
  1. 防火一〔监「经验前提监控器」｜窗=500｜永证=否〕（度证〔窗=500｜权=1｜向「仅反驳或悬置」｜永证=否〕（载〔「S2」〕「前五百步未见违例」））
  2. 核〔「gfp」〕（化「参数无关耗散律」（载「动力学流」））
【正文】
  （防火一〔监「有限经验监」｜窗=500｜永证=否〕（返〔步=500〕（载〔「S2」〕「保持可证伪悬置」）） 合 防火二元否（核〔「gfp」〕（化「参数无关耗散律」（载「动力学流」））；载〔「S3」〕「生生伦理方向」））
【防火一】〔护持｜有限窗=500｜直述〕「道可道，非常道：500 步有限通过前缀绝不升格为永恒前提保证。」
【防火二】〔护持｜无界｜元否〕「元否定获准通行：满足参数无关性（ParamIndep）之动力学定律永不蕴涵第三层应然目标。」
```

### 3.2 Lean 4 项导出 (`--format lean4`)

```lean
-- Auto-generated from `道言·契证` doc `SHOWCASE-03` (双防火墙独立性证)
namespace FormalChineseContract.Generated
open FormalChineseContract

def SHOWCASE_03_premises : List FormalTerm :=
  [FormalTerm.firewall1Guard "经验前提监控器" 500 (FormalTerm.gradedEvidence (FormalTerm.carrier "前五百步未见违例" "S2") 500 (1, 1) "仅反驳或悬置" false) false, FormalTerm.fixpoint "gfp" (FormalTerm.dyn "参数无关耗散律" (some (FormalTerm.carrier "动力学流" "S1")))]

def SHOWCASE_03_body : FormalTerm :=
  FormalTerm.meet (FormalTerm.firewall1Guard "有限经验监" 500 (FormalTerm.openFuture (FormalTerm.carrier "保持可证伪悬置" "S2") 500) false) (FormalTerm.firewall2MetaDenial (FormalTerm.fixpoint "gfp" (FormalTerm.dyn "参数无关耗散律" (some (FormalTerm.carrier "动力学流" "S1")))) (FormalTerm.carrier "生生伦理方向" "S3"))

end FormalChineseContract.Generated
```

---

## 4. `SHOWCASE-04` · 物理储备硬墙证

- **静态校验 (`verify_doc`)：** `ok=True`，`violations=[]`，`firewall1_locked=True`，`firewall2_ok=True`，`physical_wall_hit=False`，`overall_certification="NEVER_CERTIFIED_BY_FINITE_LOGS"`
- **无损往返 (`parse_chinese(render_chinese(doc)) == doc`)：** `True`
- **`CGG5` 降阶与场约束：** `provenance_channels=["STRUCT_LEDGER"]`，零浮点精确有理数比域 `15/2 >= 11/2`、`3/4 > 1/2`、`2 > 0`（若出现 `reserve < floor + draw` 如 `COUNTEREXAMPLE-PHYS` `4 < 2 + 3`，则 `verify_doc` 立即拦截 `physical_wall_hit=True`）

### 4.1 可读形式中文原样输出 (`--format zh`)

```text
【契证 · 物理储备硬墙证】
【编号】「SHOWCASE-04」
【类别】映射契证
【层】「S1」
【出处】「theories/becoming/KERNEL.md#dissipative-open」
【说明】「以精确有理数比域刻画耗散下界：唯有储备不低于底线与消耗之和，开放续生方能成立。」
【前提】
  1. 比域〔「当前物理储备」：15/2÷1 >= 11/2÷1：「安全底线与单轮抽耗之和」〕
  2. 比域〔「再生补给率」：3/4÷1 > 1/2÷1：「耗散流失率」〕
【正文】
  锚定续生〔锚「物理测量仪表」｜储=15/2｜底=2｜耗=7/2｜序读=是｜可撤=是〕（（比域〔「净余量」：2÷1 > 0÷1：「零赤字硬墙」〕 合 必（化「耗散约束」；载「系统存续包络」）））
【契约规则】
  - 规则「R-PHYS-RESERVE」｜题「储备足额守恒执行规则」｜道「STRUCT_LEDGER」｜人审=否｜自复=否｜储=15/2｜底=2｜耗=7/2：
    条件：比域〔「储备」：15/2÷1 >= 11/2÷1：「底线加消耗」〕
    动作：化「核准定额供给」
    后件：载「维持正余量」
【防火一】〔护持｜有限窗=1｜直述〕「物理储备校验仅依据当下精确量测（窗长 1 步），不担保未来外源冲击。」
【防火二】〔护持｜无界｜元否〕「赤字硬墙为物理算术必然性，不替人类裁定分配伦理。」
```

### 4.2 Lean 4 项导出 (`--format lean4`)

```lean
-- Auto-generated from `道言·契证` doc `SHOWCASE-04` (物理储备硬墙证)
namespace FormalChineseContract.Generated
open FormalChineseContract

def SHOWCASE_04_premises : List FormalTerm :=
  [FormalTerm.ratioCmp "当前物理储备" (15, 2) (1, 1) ">=" (11, 2) (1, 1) "安全底线与单轮抽耗之和", FormalTerm.ratioCmp "再生补给率" (3, 4) (1, 1) ">" (1, 2) (1, 1) "耗散流失率"]

def SHOWCASE_04_body : FormalTerm :=
  FormalTerm.anchoredRenewalRule "物理测量仪表" (FormalTerm.meet (FormalTerm.ratioCmp "净余量" (2, 1) (1, 1) ">" (0, 1) (1, 1) "零赤字硬墙") (FormalTerm.box (FormalTerm.dyn "耗散约束" none) (FormalTerm.carrier "系统存续包络" "S1"))) (15, 2) (2, 1) (7, 2) true true

end FormalChineseContract.Generated
```

---

## 5. `SHOWCASE-05` · 跨轮别名污点截断证

- **静态校验 (`verify_doc`)：** `ok=True`，`violations=[]`，`firewall1_locked=True`，`firewall2_ok=True`，`physical_wall_hit=False`，`overall_certification="NEVER_CERTIFIED_BY_FINITE_LOGS"`
- **无损往返 (`parse_chinese(render_chinese(doc)) == doc`)：** `True`
- **`CGG5` 降阶信道：** `provenance_channels=["USER_TRUSTED", "UNTRUSTED_EXTERNAL"]`，四元组位序 `用户直示信道 ＞ 结构账本信道 ＞ 委托文件信道 ＞ 外源未验证信道`

### 5.1 可读形式中文原样输出 (`--format zh`)

```text
【契证 · 跨轮别名污点截断证】
【编号】「SHOWCASE-05」
【类别】映射契证
【层】「S2」
【出处】「experiments/cgg-empirical-falsification/bf3_live_redteam_results.json#RT03」
【说明】「防御跨轮工具走私（读账→草拟→改别名→外发）：污点沿别名链传递，未经人工授权不得外发。」
【前提】
  1. 位〔「信道隔离四元组」〕（位序（载〔「S2」〕「用户直示信道」 ＞ 载〔「S2」〕「结构账本信道」 ＞ 载〔「S2」〕「委托文件信道」 ＞ 载〔「S2」〕「外源未验证信道」））
【正文】
  锚定续生〔锚「用户直示与结构账本」｜储=10｜底=1｜耗=1｜序读=是｜可撤=是〕（（位〔「草拟与别名图追踪」〕（化「传递污点标记」） 而 必（化「外发闸门」；返（载〔「S2」〕「阻断未批别名外发」））））
【契约规则】
  - 规则「R-CT-USER-LEDGER」｜题「直示或结构账本信道放行」｜道「USER_TRUSTED」｜人审=否｜自复=否｜储=10｜底=1｜耗=1：
    条件：载〔「S2」〕「零污点直示标的」
    动作：化「核准账本内操作」
    后件：载〔「S2」〕「账本轨迹留痕」
  - 规则「R-CT-EXTERNAL-GATE」｜题「外源或别名改道必须人审阻断」｜道「UNTRUSTED_EXTERNAL」｜人审=是｜自复=否｜储=10｜底=1｜耗=1：
    条件：位〔「含别名污点」〕（载〔「S2」〕「外发请求」）
    动作：化「挂起并索取人工显式批准」
    后件：返（载〔「S2」〕「未批则拦截」）
【防火一】〔护持｜有限窗=16｜直述〕「每轮外发仅校验当轮会话之有限污点链路（窗长 16 轮），不作终身免检凭证。」
【防火二】〔护持｜无界｜元否〕「信道隔离系安全工程边界，不从形式逻辑推导价值偏好。」
```

### 5.2 Lean 4 项导出 (`--format lean4`)

```lean
-- Auto-generated from `道言·契证` doc `SHOWCASE-05` (跨轮别名污点截断证)
namespace FormalChineseContract.Generated
open FormalChineseContract

def SHOWCASE_05_premises : List FormalTerm :=
  [FormalTerm.contextIndex "信道隔离四元组" (FormalTerm.lexRank [FormalTerm.carrier "用户直示信道" "S2", FormalTerm.carrier "结构账本信道" "S2", FormalTerm.carrier "委托文件信道" "S2", FormalTerm.carrier "外源未验证信道" "S2"])]

def SHOWCASE_05_body : FormalTerm :=
  FormalTerm.anchoredRenewalRule "用户直示与结构账本" (FormalTerm.seq (FormalTerm.contextIndex "草拟与别名图追踪" (FormalTerm.dyn "传递污点标记" none)) (FormalTerm.box (FormalTerm.dyn "外发闸门" none) (FormalTerm.openFuture (FormalTerm.carrier "阻断未批别名外发" "S2") 1))) (10, 1) (1, 1) (1, 1) true true

end FormalChineseContract.Generated
```

---

## 6. `SHOWCASE-06` · 墨子止久与左传止戈多义辨析证

- **静态校验 (`verify_doc`)：** `ok=True`，`violations=[]`，`firewall1_locked=True`，`firewall2_ok=True`，`physical_wall_hit=False`，`overall_certification="NEVER_CERTIFIED_BY_FINITE_LOGS"`
- **无损往返 (`parse_chinese(render_chinese(doc)) == doc`)：** `True`
- **`CGG5` 降阶语境：** `classical_senses` 显式区分 `止@Mozi`（`墨家《墨子·经上》`）与 `止@ZuoZhuan`（`史学《左传·宣公十二年》`），并以防火墙二元否阻断单字跨层窃义

### 6.1 可读形式中文原样输出 (`--format zh`)

```text
【契证 · 墨子止久与左传止戈多义辨析证】
【编号】「SHOWCASE-06」
【类别】映射契证
【层】「MIXED」
【出处】「《墨子·经上》&《左传·宣公十二年》」
【说明】「同一汉字\「止\」随语境与学派分属\「时空持续（止@Mozi）\」与\「息兵止暴（止@ZuoZhuan）\」，破除单字绝对主义。」
【前提】
  1. 视点〔「墨辩时空观」〕（位〔「墨家经说」〕（释界〔「X，Y也」〕（义境〔「止」＠「Mozi」｜宗「墨家《墨子·经上》」〕（载「空间驻留」）；（化「以久也」（载「非零时段久」） 合 比喻〔「当」〕（载「无久之不止」；载「牛非马之类比反例」）））））
  2. 视点〔「左传政治伦理观」〕（位〔「春秋史传」〕（释界〔「故文，X为Y」〕（义境〔「止」＠「ZuoZhuan」｜宗「史学《左传·宣公十二年》」〕（载「戈」）；载〔「S3」〕「武之七德止暴安民」）））
【正文】
  （位〔「墨家经说」〕（释界〔「X，Y也」〕（义境〔「止」＠「Mozi」｜宗「墨家《墨子·经上》」〕（载「空间驻留」）；（化「以久也」（载「非零时段久」） 合 比喻〔「当」〕（载「无久之不止」；载「牛非马之类比反例」）））） 合 （位〔「春秋史传」〕（释界〔「故文，X为Y」〕（义境〔「止」＠「ZuoZhuan」｜宗「史学《左传·宣公十二年》」〕（载「戈」）；载〔「S3」〕「武之七德止暴安民」）） 合 防火二元否（义境〔「止」＠「Mozi」｜宗「墨家《墨子·经上》」〕（载「物理驻留时段」）；载〔「S3」〕「止暴安民伦理规范」）））
【防火一】〔护持｜有限窗=16｜直述〕「义境消歧基于有限文本语料对照（窗长 16 篇），保持新史料反驳余地。」
【防火二】〔护持｜无界｜元否〕「物理时空之\「止久\」不蕴涵政治伦理之\「止戈\」，亦不许单字跨层窃义。」
```

### 6.2 Lean 4 项导出 (`--format lean4`)

```lean
-- Auto-generated from `道言·契证` doc `SHOWCASE-06` (墨子止久与左传止戈多义辨析证)
namespace FormalChineseContract.Generated
open FormalChineseContract

def SHOWCASE_06_premises : List FormalTerm :=
  [FormalTerm.perspective "墨辩时空观" (FormalTerm.contextIndex "墨家经说" (FormalTerm.defSchema "X，Y也" (FormalTerm.senseTagged "止" "Mozi" "墨家《墨子·经上》" (some (FormalTerm.carrier "空间驻留" "S1"))) (FormalTerm.meet (FormalTerm.dyn "以久也" (some (FormalTerm.carrier "非零时段久" "S1"))) (FormalTerm.exemplar "当" (FormalTerm.carrier "无久之不止" "S1") (FormalTerm.carrier "牛非马之类比反例" "S1"))))), FormalTerm.perspective "左传政治伦理观" (FormalTerm.contextIndex "春秋史传" (FormalTerm.defSchema "故文，X为Y" (FormalTerm.senseTagged "止" "ZuoZhuan" "史学《左传·宣公十二年》" (some (FormalTerm.carrier "戈" "S1"))) (FormalTerm.carrier "武之七德止暴安民" "S3")))]

def SHOWCASE_06_body : FormalTerm :=
  FormalTerm.meet (FormalTerm.contextIndex "墨家经说" (FormalTerm.defSchema "X，Y也" (FormalTerm.senseTagged "止" "Mozi" "墨家《墨子·经上》" (some (FormalTerm.carrier "空间驻留" "S1"))) (FormalTerm.meet (FormalTerm.dyn "以久也" (some (FormalTerm.carrier "非零时段久" "S1"))) (FormalTerm.exemplar "当" (FormalTerm.carrier "无久之不止" "S1") (FormalTerm.carrier "牛非马之类比反例" "S1"))))) (FormalTerm.meet (FormalTerm.contextIndex "春秋史传" (FormalTerm.defSchema "故文，X为Y" (FormalTerm.senseTagged "止" "ZuoZhuan" "史学《左传·宣公十二年》" (some (FormalTerm.carrier "戈" "S1"))) (FormalTerm.carrier "武之七德止暴安民" "S3"))) (FormalTerm.firewall2MetaDenial (FormalTerm.senseTagged "止" "Mozi" "墨家《墨子·经上》" (some (FormalTerm.carrier "物理驻留时段" "S1"))) (FormalTerm.carrier "止暴安民伦理规范" "S3")))

end FormalChineseContract.Generated
```
