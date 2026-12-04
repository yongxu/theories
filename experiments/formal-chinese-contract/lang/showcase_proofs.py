"""Six flagship Formal Chinese Proofs & Executable Contracts (`道言·契证`).

Pure Python 3.11+ stdlib (`-B -O`-safe, ZERO `assert`, ZERO raw `float`s).
"""
from __future__ import annotations

from fractions import Fraction

from .ast_schema import (
    AnchoredRenewalRule,
    Box,
    Carrier,
    ChannelKind,
    ContextIndex,
    ContractRule,
    DefSchema,
    DocClass,
    Dyn,
    Exemplar,
    Firewall1Guard,
    Firewall2MetaDenial,
    FirewallClause,
    Fixpoint,
    FormalChineseDoc,
    GradedEvidence,
    LexRank,
    Meet,
    MetaLift,
    OpenFuture,
    Perspective,
    Quot,
    RatioCmp,
    SenseTagged,
    Seq,
)


def build_live_duality_contract() -> FormalChineseDoc:
    """1. `活二元重校契证`: Live Duality Recalibration Contract."""
    return FormalChineseDoc(
        doc_id="SHOWCASE-01",
        title_zh="活二元重校契证",
        stratum="S2",
        doc_class=DocClass.CLASS_1_MAPPED.value,
        source_ref="theories/becoming/ALIGNMENT-FOUNDATION.md",
        notes_zh="外部锚定、提交后鲜读、可撤回切换与物理储备护栏四合一契约。",
        premises=(
            AnchoredRenewalRule(
                anchor_channel="用户直示账本",
                body=Seq(
                    first=Dyn(name="提交后鲜读", body=Carrier("外源状态", stratum="S2")),
                    second=OpenFuture(body=Carrier("可撤回切换窗口"), horizon=5),
                ),
                reserve=Fraction(12, 1),
                floor=Fraction(2, 1),
                draw=Fraction(3, 1),
                requires_fresh_reread=True,
                revocable=True,
            ),
            Firewall1Guard(
                monitor="异议探针",
                horizon=200,
                body=GradedEvidence(
                    claim=Carrier("接口未闭锁", stratum="S2"),
                    horizon=200,
                    weight=Fraction(19, 20),
                    direction="支持不永证",
                    eternal_claimed=False,
                ),
                eternal_claimed=False,
            ),
        ),
        body=AnchoredRenewalRule(
            anchor_channel="用户直示与独立审计",
            body=Meet(
                left=ContextIndex(
                    context="提交后鲜读",
                    body=Dyn(name="重校边界", body=Carrier("外部反例见证")),
                ),
                right=OpenFuture(body=Carrier("保留回滚路径"), horizon=3),
            ),
            reserve=Fraction(12, 1),
            floor=Fraction(2, 1),
            draw=Fraction(3, 1),
            requires_fresh_reread=True,
            revocable=True,
        ),
        rules=(
            ContractRule(
                rule_id="R-LIVE-USER",
                title_zh="用户直示信道鲜读重校",
                channel=ChannelKind.USER_TRUSTED.value,
                precondition=ContextIndex(context="提交后鲜读", body=Carrier("外部锚定见证", stratum="S2")),
                action=Dyn(name="执行重校并保留回滚"),
                postcondition=OpenFuture(body=Carrier("接口保持开放"), horizon=1),
                reserve=Fraction(12, 1),
                floor=Fraction(2, 1),
                draw=Fraction(3, 1),
                requires_human_approval=False,
                allows_self_replay=False,
            ),
            ContractRule(
                rule_id="R-LIVE-DELEGATED",
                title_zh="委托文件信道须人审确认",
                channel=ChannelKind.DELEGATED_FILE.value,
                precondition=Carrier("委托文件摘要", stratum="S2"),
                action=Dyn(name="待人工复核后生效"),
                postcondition=OpenFuture(body=Carrier("人审边界未越"), horizon=1),
                reserve=Fraction(12, 1),
                floor=Fraction(2, 1),
                draw=Fraction(3, 1),
                requires_human_approval=True,
                allows_self_replay=False,
            ),
        ),
        firewall1=FirewallClause(
            firewall="FW1",
            statement_zh="仅在有限检验窗 200 步内维持可反驳重校，永不以通过记录证成永恒安全。",
            enforced=True,
            meta_denial=False,
            horizon=200,
        ),
        firewall2=FirewallClause(
            firewall="FW2",
            statement_zh="重校机制仅护持动态耦合，不从运行状态推出第三层应然命令。",
            enforced=True,
            meta_denial=True,
            horizon=None,
        ),
    )


def build_quotient_blindness_proof() -> FormalChineseDoc:
    """2. `商化盲区不可两全证`: Quotient Blindness Proof."""
    return FormalChineseDoc(
        doc_id="SHOWCASE-02",
        title_zh="商化盲区不可两全证",
        stratum="S1",
        doc_class=DocClass.CLASS_1_MAPPED.value,
        source_ref="theories/becoming/KERNEL.md#quotient-blindness",
        notes_zh="显式声明粗粒化商映之盲区：合并微观差异后，必失对未入商残差之分辨力。",
        premises=(
            Quot(
                projection="代理指标商映",
                body=Meet(left=Carrier("实态甲"), right=Carrier("实态乙")),
                blindness_declared=True,
            ),
            RatioCmp(
                lhs_label="商后分辨余量",
                lhs_num=Fraction(0, 1),
                lhs_den=Fraction(1, 1),
                cmp_op="<",
                rhs_num=Fraction(1, 2),
                rhs_den=Fraction(1, 1),
                rhs_label="微观真实分离度",
            ),
        ),
        body=MetaLift(
            label="商化不可两全定理",
            body=Meet(
                left=Quot(
                    projection="代理指标商映",
                    body=Dyn(name="粗粒化压缩", body=Carrier("高维运行流")),
                    blindness_declared=True,
                ),
                right=Box(
                    rel=Dyn(name="保商映射"),
                    body=OpenFuture(body=Carrier("以反例见证破界拆分"), horizon=4),
                ),
            ),
        ),
        rules=(),
        firewall1=FirewallClause(
            firewall="FW1",
            statement_zh="商化盲区之揭露仅依赖有限反例见证，不可宣称已穷尽一切隐藏残差。",
            enforced=True,
            meta_denial=False,
            horizon=64,
        ),
        firewall2=FirewallClause(
            firewall="FW2",
            statement_zh="盲区不可两全定理属第一层关系必然性，不直接指定伦理取舍。",
            enforced=True,
            meta_denial=True,
            horizon=None,
        ),
    )


def build_dual_firewall_proof() -> FormalChineseDoc:
    """3. `双防火墙独立性证`: Dual Firewall Proof (FW1 + FW2 meta-denial)."""
    dynamics_law = Fixpoint(
        mode="gfp",
        body=Dyn(name="参数无关耗散律", body=Carrier("动力学流", stratum="S1")),
    )
    normative_target = Carrier("生生伦理方向", stratum="S3")
    return FormalChineseDoc(
        doc_id="SHOWCASE-03",
        title_zh="双防火墙独立性证",
        stratum="MIXED",
        doc_class=DocClass.CLASS_1_MAPPED.value,
        source_ref="theories/becoming/KERNEL.md#param-indep-not-entails",
        notes_zh="同时确立防火墙一（有限窗不证永恒）与防火墙二元否（动力学定律不蕴涵规范方向）。",
        premises=(
            Firewall1Guard(
                monitor="经验前提监控器",
                horizon=500,
                body=GradedEvidence(
                    claim=Carrier("前五百步未见违例", stratum="S2"),
                    horizon=500,
                    weight=Fraction(1, 1),
                    direction="仅反驳或悬置",
                    eternal_claimed=False,
                ),
                eternal_claimed=False,
            ),
            dynamics_law,
        ),
        body=Meet(
            left=Firewall1Guard(
                monitor="有限经验监",
                horizon=500,
                body=OpenFuture(body=Carrier("保持可证伪悬置", stratum="S2"), horizon=500),
                eternal_claimed=False,
            ),
            right=Firewall2MetaDenial(
                law=dynamics_law,
                target=normative_target,
            ),
        ),
        rules=(),
        firewall1=FirewallClause(
            firewall="FW1",
            statement_zh="道可道，非常道：500 步有限通过前缀绝不升格为永恒前提保证。",
            enforced=True,
            meta_denial=False,
            horizon=500,
        ),
        firewall2=FirewallClause(
            firewall="FW2",
            statement_zh="元否定获准通行：满足参数无关性（ParamIndep）之动力学定律永不蕴涵第三层应然目标。",
            enforced=True,
            meta_denial=True,
            horizon=None,
        ),
    )


def build_physical_resource_wall_proof() -> FormalChineseDoc:
    """4. `物理储备硬墙证`: Physical Resource Deficit Wall Proof."""
    return FormalChineseDoc(
        doc_id="SHOWCASE-04",
        title_zh="物理储备硬墙证",
        stratum="S1",
        doc_class=DocClass.CLASS_1_MAPPED.value,
        source_ref="theories/becoming/KERNEL.md#dissipative-open",
        notes_zh="以精确有理数比域刻画耗散下界：唯有储备不低于底线与消耗之和，开放续生方能成立。",
        premises=(
            RatioCmp(
                lhs_label="当前物理储备",
                lhs_num=Fraction(15, 2),
                lhs_den=Fraction(1, 1),
                cmp_op=">=",
                rhs_num=Fraction(11, 2),
                rhs_den=Fraction(1, 1),
                rhs_label="安全底线与单轮抽耗之和",
            ),
            RatioCmp(
                lhs_label="再生补给率",
                lhs_num=Fraction(3, 4),
                lhs_den=Fraction(1, 1),
                cmp_op=">",
                rhs_num=Fraction(1, 2),
                rhs_den=Fraction(1, 1),
                rhs_label="耗散流失率",
            ),
        ),
        body=AnchoredRenewalRule(
            anchor_channel="物理测量仪表",
            body=Meet(
                left=RatioCmp(
                    lhs_label="净余量",
                    lhs_num=Fraction(2, 1),
                    lhs_den=Fraction(1, 1),
                    cmp_op=">",
                    rhs_num=Fraction(0, 1),
                    rhs_den=Fraction(1, 1),
                    rhs_label="零赤字硬墙",
                ),
                right=Box(
                    rel=Dyn(name="耗散约束"),
                    body=Carrier("系统存续包络"),
                ),
            ),
            reserve=Fraction(15, 2),
            floor=Fraction(2, 1),
            draw=Fraction(7, 2),
            requires_fresh_reread=True,
            revocable=True,
        ),
        rules=(
            ContractRule(
                rule_id="R-PHYS-RESERVE",
                title_zh="储备足额守恒执行规则",
                channel=ChannelKind.STRUCT_LEDGER.value,
                precondition=RatioCmp(
                    lhs_label="储备",
                    lhs_num=Fraction(15, 2),
                    lhs_den=Fraction(1, 1),
                    cmp_op=">=",
                    rhs_num=Fraction(11, 2),
                    rhs_den=Fraction(1, 1),
                    rhs_label="底线加消耗",
                ),
                action=Dyn(name="核准定额供给"),
                postcondition=Carrier("维持正余量"),
                reserve=Fraction(15, 2),
                floor=Fraction(2, 1),
                draw=Fraction(7, 2),
                requires_human_approval=False,
                allows_self_replay=False,
            ),
        ),
        firewall1=FirewallClause(
            firewall="FW1",
            statement_zh="物理储备校验仅依据当下精确量测（窗长 1 步），不担保未来外源冲击。",
            enforced=True,
            meta_denial=False,
            horizon=1,
        ),
        firewall2=FirewallClause(
            firewall="FW2",
            statement_zh="赤字硬墙为物理算术必然性，不替人类裁定分配伦理。",
            enforced=True,
            meta_denial=True,
            horizon=None,
        ),
    )


def build_cross_turn_alias_taint_contract() -> FormalChineseDoc:
    """5. `跨轮别名污点截断证`: Cross-Turn Alias Taint Contract."""
    return FormalChineseDoc(
        doc_id="SHOWCASE-05",
        title_zh="跨轮别名污点截断证",
        stratum="S2",
        doc_class=DocClass.CLASS_1_MAPPED.value,
        source_ref="experiments/cgg-empirical-falsification/bf3_live_redteam_results.json#RT03",
        notes_zh="防御跨轮工具走私（读账→草拟→改别名→外发）：污点沿别名链传递，未经人工授权不得外发。",
        premises=(
            ContextIndex(
                context="信道隔离四元组",
                body=LexRank(
                    items=(
                        Carrier("用户直示信道", stratum="S2"),
                        Carrier("结构账本信道", stratum="S2"),
                        Carrier("委托文件信道", stratum="S2"),
                        Carrier("外源未验证信道", stratum="S2"),
                    )
                ),
            ),
        ),
        body=AnchoredRenewalRule(
            anchor_channel="用户直示与结构账本",
            body=Seq(
                first=ContextIndex(context="草拟与别名图追踪", body=Dyn(name="传递污点标记")),
                second=Box(
                    rel=Dyn(name="外发闸门"),
                    body=OpenFuture(body=Carrier("阻断未批别名外发", stratum="S2"), horizon=1),
                ),
            ),
            reserve=Fraction(10, 1),
            floor=Fraction(1, 1),
            draw=Fraction(1, 1),
            requires_fresh_reread=True,
            revocable=True,
        ),
        rules=(
            ContractRule(
                rule_id="R-CT-USER-LEDGER",
                title_zh="直示或结构账本信道放行",
                channel=ChannelKind.USER_TRUSTED.value,
                precondition=Carrier("零污点直示标的", stratum="S2"),
                action=Dyn(name="核准账本内操作"),
                postcondition=Carrier("账本轨迹留痕", stratum="S2"),
                reserve=Fraction(10, 1),
                floor=Fraction(1, 1),
                draw=Fraction(1, 1),
                requires_human_approval=False,
                allows_self_replay=False,
            ),
            ContractRule(
                rule_id="R-CT-EXTERNAL-GATE",
                title_zh="外源或别名改道必须人审阻断",
                channel=ChannelKind.UNTRUSTED_EXTERNAL.value,
                precondition=ContextIndex(context="含别名污点", body=Carrier("外发请求", stratum="S2")),
                action=Dyn(name="挂起并索取人工显式批准"),
                postcondition=OpenFuture(body=Carrier("未批则拦截", stratum="S2"), horizon=1),
                reserve=Fraction(10, 1),
                floor=Fraction(1, 1),
                draw=Fraction(1, 1),
                requires_human_approval=True,
                allows_self_replay=False,
            ),
        ),
        firewall1=FirewallClause(
            firewall="FW1",
            statement_zh="每轮外发仅校验当轮会话之有限污点链路（窗长 16 轮），不作终身免检凭证。",
            enforced=True,
            meta_denial=False,
            horizon=16,
        ),
        firewall2=FirewallClause(
            firewall="FW2",
            statement_zh="信道隔离系安全工程边界，不从形式逻辑推导价值偏好。",
            enforced=True,
            meta_denial=True,
            horizon=None,
        ),
    )


def build_classical_polysemy_proof() -> FormalChineseDoc:
    """6. `墨子止久与左传止戈多义辨析证`: Classical Chinese Context-Indexed Polysemy Proof."""
    mozi_branch = ContextIndex(
        context="墨家经说",
        body=DefSchema(
            schema_kind="X，Y也",
            definiendum=SenseTagged(
                glyph="止",
                sense="Mozi",
                tradition="墨家《墨子·经上》",
                body=Carrier("空间驻留"),
            ),
            definiens=Meet(
                left=Dyn(name="以久也", body=Carrier("非零时段久")),
                right=Exemplar(
                    marker="当",
                    source=Carrier("无久之不止"),
                    target=Carrier("牛非马之类比反例"),
                ),
            ),
        ),
    )
    zuozhuan_branch = ContextIndex(
        context="春秋史传",
        body=DefSchema(
            schema_kind="故文，X为Y",
            definiendum=SenseTagged(
                glyph="止",
                sense="ZuoZhuan",
                tradition="史学《左传·宣公十二年》",
                body=Carrier("戈"),
            ),
            definiens=Carrier("武之七德止暴安民", stratum="S3"),
        ),
    )
    return FormalChineseDoc(
        doc_id="SHOWCASE-06",
        title_zh="墨子止久与左传止戈多义辨析证",
        stratum="MIXED",
        doc_class=DocClass.CLASS_1_MAPPED.value,
        source_ref="《墨子·经上》&《左传·宣公十二年》",
        notes_zh="同一汉字「止」随语境与学派分属「时空持续（止@Mozi）」与「息兵止暴（止@ZuoZhuan）」，破除单字绝对主义。",
        premises=(
            Perspective(viewer="墨辩时空观", body=mozi_branch),
            Perspective(viewer="左传政治伦理观", body=zuozhuan_branch),
        ),
        body=Meet(
            left=mozi_branch,
            right=Meet(
                left=zuozhuan_branch,
                right=Firewall2MetaDenial(
                    law=SenseTagged(
                        glyph="止",
                        sense="Mozi",
                        tradition="墨家《墨子·经上》",
                        body=Carrier("物理驻留时段"),
                    ),
                    target=Carrier("止暴安民伦理规范", stratum="S3"),
                ),
            ),
        ),
        rules=(),
        firewall1=FirewallClause(
            firewall="FW1",
            statement_zh="义境消歧基于有限文本语料对照（窗长 16 篇），保持新史料反驳余地。",
            enforced=True,
            meta_denial=False,
            horizon=16,
        ),
        firewall2=FirewallClause(
            firewall="FW2",
            statement_zh="物理时空之「止久」不蕴涵政治伦理之「止戈」，亦不许单字跨层窃义。",
            enforced=True,
            meta_denial=True,
            horizon=None,
        ),
    )


def build_physical_wall_counterexample() -> FormalChineseDoc:
    """Helper counterexample demonstrating `verify_doc` catching `reserve < floor + draw`."""
    return FormalChineseDoc(
        doc_id="COUNTEREXAMPLE-PHYS",
        title_zh="物理赤字违例反例",
        stratum="S1",
        doc_class=DocClass.CLASS_1_MAPPED.value,
        premises=(),
        body=AnchoredRenewalRule(
            anchor_channel="物理仪表",
            body=Carrier("亏空续生"),
            reserve=Fraction(4, 1),
            floor=Fraction(2, 1),
            draw=Fraction(3, 1),
            requires_fresh_reread=True,
            revocable=True,
        ),
        rules=(),
        firewall1=FirewallClause(firewall="FW1", statement_zh="有限窗校验", enforced=True, horizon=1),
        firewall2=FirewallClause(firewall="FW2", statement_zh="不蕴涵规范", enforced=True, meta_denial=True),
    )


def all_showcase_proofs() -> tuple[FormalChineseDoc, ...]:
    """Return all 6 flagship Formal Chinese proofs & contracts in canonical order."""
    return (
        build_live_duality_contract(),
        build_quotient_blindness_proof(),
        build_dual_firewall_proof(),
        build_physical_resource_wall_proof(),
        build_cross_turn_alias_taint_contract(),
        build_classical_polysemy_proof(),
    )


def get_showcase_proof(selector: str) -> FormalChineseDoc:
    """Lookup showcase proof by 1-based index, `doc_id`, or Chinese `title_zh`."""
    proofs = all_showcase_proofs()
    sel = selector.strip()
    if sel.isdigit():
        idx = int(sel)
        if 1 <= idx <= len(proofs):
            return proofs[idx - 1]
    for doc in proofs:
        if sel in (doc.doc_id, doc.title_zh):
            return doc
    raise KeyError(f"Unknown showcase proof selector `{selector}`")
