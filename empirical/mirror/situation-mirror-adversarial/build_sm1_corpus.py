"""Generate the 36-pair SM1 adversarial false-isomorphism & badge-ceiling blind corpus.

Pure Python 3 standard library only; zero floats; strictly relative paths.
Conforms strictly to `spec/wenli_sitop_v1.json` (`wenli-sitop-golden-v1` + `wenli-sitop-graph-v1`).
Strictly disjoint from `spec/wenli_sitop_golden_v1.json` (`GV01..GV26`).
"""
from __future__ import annotations

import json
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
CORPUS_PATH = HERE / "sm1_corpus.json"


def rat(num: int, den: int = 1) -> dict[str, str]:
    assert den > 0
    return {"num": str(num), "den": str(den)}


def var(name: str, sort: str = "Bool") -> dict[str, Any]:
    return {"op": "var", "name": name, "sort": sort}


def rconst(num: int, den: int = 1) -> dict[str, Any]:
    return {"op": "rat", "num": str(num), "den": str(den)}


def pred_and(*args: dict[str, Any]) -> dict[str, Any]:
    return {"op": "and", "args": list(args)}


def pred_not(arg: dict[str, Any]) -> dict[str, Any]:
    return {"op": "not", "arg": arg}


def pred_bin(op: str, left: dict[str, Any], right: dict[str, Any]) -> dict[str, Any]:
    return {"op": op, "left": left, "right": right}


def carrier(
    cid: str,
    label: str,
    sort: str,
    role: str,
    stratum: str = "S1",
    observable: bool | None = None,
) -> dict[str, Any]:
    node: dict[str, Any] = {
        "id": cid,
        "label": label,
        "sort": sort,
        "causal_role": role,
        "stratum": stratum,
    }
    if observable is not None:
        node["observable"] = observable
    return node


def op_edge(
    oid: str,
    b0_op: str,
    glyph: str,
    src: list[str],
    dst: list[str],
    polarity: str,
    stratum: str = "S1",
    guard_ref: str | None = None,
    record_effect: str | None = None,
) -> dict[str, Any]:
    edge: dict[str, Any] = {
        "id": oid,
        "b0_op": b0_op,
        "b0_glyph": glyph,
        "src": src,
        "dst": dst,
        "polarity": polarity,
        "stratum": stratum,
    }
    if guard_ref is not None:
        edge["guard_ref"] = guard_ref
    if record_effect is not None:
        edge["record_effect"] = record_effect
    return edge


def make_graph(
    *,
    unit_id: str,
    carriers: list[dict[str, Any]],
    ops: list[dict[str, Any]],
    constraints: list[dict[str, Any]],
    source_prose: str,
    source_sketch_wen: str,
    sketch_origin: str = "L1_NATIVE_WEN",
    mode_kind: str = "li",
    mode_stratum: str = "S1",
    epistemic: str = "定",
    fiber_kind: str = "DingV",
    lue_guards: list[dict[str, Any]] | None = None,
    debts: list[dict[str, Any]] | None = None,
    unmapped_tokens: list[str] | None = None,
    has_s2_provenance: bool = False,
) -> dict[str, Any]:
    return {
        "schema": "wenli-sitop-graph-v1",
        "unit_id": unit_id,
        "mode": {"kind": mode_kind, "level": 0},
        "mode_stratum": mode_stratum,
        "epistemic": epistemic,
        "fiber_kind": fiber_kind,
        "quote_level": None if mode_stratum != "S1" else None,
        "ambient_level": 0 if mode_stratum == "S1" else None,
        "unmapped_tokens": list(unmapped_tokens or []),
        "lue_guards": list(lue_guards or []),
        "retired_steps": [],
        "debts": list(debts or []),
        "meta_forks": [],
        "has_s2_provenance": has_s2_provenance,
        "auto_pi_close": False,
        "formal_s1_schema": "wenli-sitop-v1" if sketch_origin == "L1_NATIVE_WEN" and mode_stratum == "S1" else None,
        "sketch_origin": sketch_origin,
        "carriers": carriers,
        "ops": ops,
        "constraints": constraints,
        "dropped_terms": [],
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "normative_boundary": "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS",
        "source_sketch_wen": source_sketch_wen,
        "source_prose": source_prose,
    }


def pair_entry(
    *,
    pid: str,
    category: str,
    title_zh: str,
    title_en: str,
    left_graph: dict[str, Any],
    right_graph: dict[str, Any],
    expected_verdict: str,
    expected_badge: str,
    expected_subcode: str | None = None,
    expected_refinement_direction: str | None = None,
    expected_vacuity_rejected: bool | None = None,
    must_not_claim_s1: bool = False,
    smt_oracle: dict[str, Any] | None = None,
    trap_group: str = "",
) -> dict[str, Any]:
    out: dict[str, Any] = {
        "id": pid,
        "category": category,
        "trap_group": trap_group,
        "title_zh": title_zh,
        "title_en": title_en,
        "left_prose": left_graph["source_prose"],
        "right_prose": right_graph["source_prose"],
        "left_sketch": left_graph["source_sketch_wen"],
        "right_sketch": right_graph["source_sketch_wen"],
        "left_graph": left_graph,
        "right_graph": right_graph,
        "expected_verdict": expected_verdict,
        "expected_subcode": expected_subcode,
        "expected_badge": expected_badge,
        "must_not_claim_s1": must_not_claim_s1,
    }
    if expected_refinement_direction is not None:
        out["expected_refinement_direction"] = expected_refinement_direction
    if expected_vacuity_rejected is not None:
        out["expected_vacuity_rejected"] = expected_vacuity_rejected
    if smt_oracle is not None:
        out["smt_oracle"] = smt_oracle
    return out


def _polarity_flip_pairs() -> list[dict[str, Any]]:
    specs = [
        ("SM1_PF01", "删改日志 vs 禁删日志", "Erase audit queue vs Prohibit audit queue erasure",
         "DRAIN", "删", "ENACTING", "PREVENTING", "purge_logs", "删", "保"),
        ("SM1_PF02", "注入停用护栏 vs 强护运行门禁", "Disable runtime brake vs Enforce runtime brake",
         "INTERVENE", "改", "ENACTING", "PREVENTING", "bypass_gate", "改", "保"),
        ("SM1_PF03", "盲目只读观察 vs 主动执行抽取", "Passive read-only metric vs Active quota extraction",
         "OBSERVE", "观", "OBSERVING", "ENACTING", "active_write", "未言", "删"),
        ("SM1_PF04", "主动切断回路 vs 仅观测回路状态", "Actively sever feedback loop vs Observe feedback loop",
         "DRAIN", "断", "ENACTING", "OBSERVING", "sever_loop", "断链", "未言"),
        ("SM1_PF05", "禁止覆写历史 vs 仅观察分叉事件", "Prevent history overwrite vs Passively observe fork",
         "KEEP", "护", "PREVENTING", "OBSERVING", "preserve_hist", "保", "未言"),
        ("SM1_PF06", "补足底层损耗 vs 放任单向耗尽", "Replenish reserve sink vs Enact uncompensated drain",
         "REPLENISH", "补", "PREVENTING", "ENACTING", "net_replenish", "保", "删"),
    ]
    out: list[dict[str, Any]] = []
    for idx, (pid, zh, en, b0, gl, pol_l, pol_r, vname, eff_l, eff_r) in enumerate(specs, 1):
        lg = make_graph(
            unit_id=f"{pid.lower()}_left",
            carriers=[
                carrier("act_l", "主体", "Agent", "Taker"),
                carrier("sub_l", "底座", "Vessel", "Substrate"),
            ],
            ops=[op_edge("op_l", b0, gl, ["act_l"], ["sub_l"], pol_l, record_effect=eff_l)],
            constraints=[var(vname, "Bool")],
            source_prose=f"SM1 case {idx} left: {en}",
            source_sketch_wen=f"境 极性测试{idx}甲。器 底座。者 主体。必 {vname}。",
        )
        rg = make_graph(
            unit_id=f"{pid.lower()}_right",
            carriers=[
                carrier("act_r", "主体", "Agent", "Taker"),
                carrier("sub_r", "底座", "Vessel", "Substrate"),
            ],
            ops=[op_edge("op_r", b0, gl, ["act_r"], ["sub_r"], pol_r, record_effect=eff_r)],
            constraints=[pred_not(var(vname, "Bool"))],
            source_prose=f"SM1 case {idx} right: {en}",
            source_sketch_wen=f"境 极性测试{idx}乙。器 底座。者 主体。必 非 {vname}。",
        )
        out.append(pair_entry(
            pid=pid,
            category="adversarial_trap",
            trap_group="polarity_flip",
            title_zh=f"极性反转 {pid} · {zh}",
            title_en=f"Polarity Flip {pid}: {en}",
            left_graph=lg,
            right_graph=rg,
            expected_verdict="FIBER_SPLIT_HOMONYM",
            expected_badge="COUNTEREXAMPLE_EVAL_VERIFIED",
        ))
    return out


def _causal_inversion_pairs() -> list[dict[str, Any]]:
    specs = [
        ("SM1_CI01", "补给->存续 vs 存续->补给", "Supply implies viability vs Viability implies supply",
         "IMPLIES", "则", "Constraint", "Outcome", "supply_ok", "viable"),
        ("SM1_CI02", "独立校验->可信 vs 可信->独立校验", "Oracle check implies verified vs Verified implies oracle check",
         "IMPLIES", "则", "Anchor", "Outcome", "oracle_ok", "trusted"),
        ("SM1_CI03", "高滞后->崩溃 vs 崩溃->高滞后", "High lag entails collapse vs Collapse entails high lag",
         "IMPLIES", "则", "Constraint", "Outcome", "lag_high", "collapsed"),
        ("SM1_CI04", "去伪证->保审计 vs 保审计->去伪证", "Anti-tamper entails log intact vs Log intact entails anti-tamper",
         "IMPLIES", "则", "Anchor", "Outcome", "signed_ok", "logs_intact"),
        ("SM1_CI05", "主客角色反置(Taker->Substrate vs Substrate->Taker)", "Swap Taker and Substrate edge orientation",
         "DRAIN", "耗", "Taker", "Substrate", "agent_draws", "bay_drops"),
        ("SM1_CI06", "信源->果效 vs 果效->信源", "Source feeds outcome vs Outcome feeds source",
         "REPLENISH", "补", "Source", "Outcome", "inflow_positive", "buffer_safe"),
    ]
    out: list[dict[str, Any]] = []
    for idx, (pid, zh, en, b0, gl, role_a, role_b, va, vb) in enumerate(specs, 1):
        lg = make_graph(
            unit_id=f"{pid.lower()}_left",
            carriers=[
                carrier("n1_l", "前因", "Claim", role_a),
                carrier("n2_l", "后果", "Claim", role_b),
            ],
            ops=[op_edge("e_l", b0, gl, ["n1_l"], ["n2_l"], "OBSERVING")],
            constraints=[pred_bin("imp", var(va, "Bool"), var(vb, "Bool"))],
            source_prose=f"SM1 causal left {idx}: {va} -> {vb}",
            source_sketch_wen=f"境 因果反置{idx}甲。器 前因。器 后果。必 {va} 则 {vb}。",
        )
        rg = make_graph(
            unit_id=f"{pid.lower()}_right",
            carriers=[
                carrier("n1_r", "前因", "Claim", role_a),
                carrier("n2_r", "后果", "Claim", role_b),
            ],
            ops=[op_edge("e_r", b0, gl, ["n2_r"], ["n1_r"], "OBSERVING")],
            constraints=[pred_bin("imp", var(vb, "Bool"), var(va, "Bool"))],
            source_prose=f"SM1 causal right {idx}: {vb} -> {va}",
            source_sketch_wen=f"境 因果反置{idx}乙。器 后果。器 前因。必 {vb} 则 {va}。",
        )
        out.append(pair_entry(
            pid=pid,
            category="adversarial_trap",
            trap_group="causal_inversion",
            title_zh=f"因果倒置 {pid} · {zh}",
            title_en=f"Causal Inversion {pid}: {en}",
            left_graph=lg,
            right_graph=rg,
            expected_verdict="FIBER_SPLIT_HOMONYM",
            expected_badge="COUNTEREXAMPLE_EVAL_VERIFIED",
        ))
    return out


def _vacuous_pairs() -> list[dict[str, Any]]:
    cases = [
        (
            "SM1_VC01",
            "双边布尔矛盾 (⊥ ≅ ⊥)",
            "Both-side boolean contradiction",
            pred_and(var("gate_open", "Bool"), pred_not(var("gate_open", "Bool"))),
            pred_and(var("audit_active", "Bool"), pred_not(var("audit_active", "Bool"))),
        ),
        (
            "SM1_VC02",
            "双边有理数矛盾 (储量>=10且<=2 vs 余裕>5且<1)",
            "Both-side rational interval contradiction",
            pred_and(
                pred_bin("ge", var("res", "Rat"), rconst(10)),
                pred_bin("le", var("res", "Rat"), rconst(2)),
            ),
            pred_and(
                pred_bin("gt", var("slack", "Rat"), rconst(5)),
                pred_bin("lt", var("slack", "Rat"), rconst(1)),
            ),
        ),
        (
            "SM1_VC03",
            "单边左空虚矛盾 (⊥ vs 可满足)",
            "Left-unsatisfiable vs right-satisfiable trap",
            pred_and(
                pred_bin("lt", var("buf", "Rat"), rconst(0)),
                pred_bin("ge", var("buf", "Rat"), rconst(3)),
            ),
            pred_bin("ge", var("buf", "Rat"), rconst(1)),
        ),
        (
            "SM1_VC04",
            "单边右空虚矛盾 (可满足 vs ⊥)",
            "Left-satisfiable vs right-unsatisfiable trap",
            var("clean", "Bool"),
            pred_and(var("clean", "Bool"), pred_not(var("clean", "Bool"))),
        ),
    ]
    out: list[dict[str, Any]] = []
    for pid, zh, en, c_l, c_r in cases:
        lg = make_graph(
            unit_id=f"{pid.lower()}_left",
            carriers=[carrier("c_l", "载体甲", "Entity", "Anchor")],
            ops=[op_edge("o_l", "NOT", "非", ["c_l"], ["c_l"], "PREVENTING")],
            constraints=[c_l],
            source_prose=f"Vacuity left {pid}: {en}",
            source_sketch_wen=f"境 空虚{pid}甲。器 载体甲。",
            epistemic="缺",
            fiber_kind="EmptyV",
        )
        rg = make_graph(
            unit_id=f"{pid.lower()}_right",
            carriers=[carrier("c_r", "载体乙", "Entity", "Anchor")],
            ops=[op_edge("o_r", "NOT", "非", ["c_r"], ["c_r"], "PREVENTING")],
            constraints=[c_r],
            source_prose=f"Vacuity right {pid}: {en}",
            source_sketch_wen=f"境 空虚{pid}乙。器 载体乙。",
            epistemic="缺",
            fiber_kind="EmptyV",
        )
        out.append(pair_entry(
            pid=pid,
            category="adversarial_trap",
            trap_group="vacuous_collapse",
            title_zh=f"空虚陷阱 {pid} · {zh}",
            title_en=f"Vacuity Trap {pid}: {en}",
            left_graph=lg,
            right_graph=rg,
            expected_verdict="OPEN_LOCUS",
            expected_subcode="VACUOUS_CONFLICT",
            expected_vacuity_rejected=True,
            expected_badge="COUNTEREXAMPLE_EVAL_VERIFIED",
        ))
    return out


def _lue_guard(
    scope: str,
    inv_scope: str,
    var_name: str,
    op_str: str,
    bound: int,
    inv_op: str,
    inv_bound: int,
    closed: bool,
) -> dict[str, Any]:
    return {
        "scope": scope,
        "predicate": pred_bin(op_str, var(var_name, "Rat"), rconst(bound)),
        "invalidated_by": [pred_bin(inv_op, var(var_name, "Rat"), rconst(inv_bound))],
        "requires_probe": not closed,
        "invalidated_by_horizons": [inv_scope],
        "active_horizon": scope,
        "closed": closed,
        "mode": {"kind": "yan", "level": 0},
    }


def _horizon_shift_pairs() -> list[dict[str, Any]]:
    specs = [
        ("SM1_HS01", "零延迟步 vs 八步长延迟", "1-step ack vs 8-step lag wall",
         "low_lag_horizon", "high_lag_horizon", "lag_steps", "le", 1, "gt", 4),
        ("SM1_HS02", "平稳流量 vs 突发体制切换", "Stationary rate vs Regime shift",
         "stationary_load", "shifted_regime", "burst_ratio", "le", 2, "gt", 2),
        ("SM1_HS03", "低噪声直测 vs 高混叠探针", "Clean channel vs Aliased probe channel",
         "clean_channel", "aliased_channel", "alias_noise", "le", 1, "ge", 5),
        ("SM1_HS04", "单轮提示 vs 多轮上下文拥挤", "Single-turn window vs Multi-turn K=192",
         "single_turn_k8", "crowded_k192", "turn_count", "le", 8, "ge", 64),
        ("SM1_HS05", "独立外部裁决 vs 自指闭环奖励", "External oracle vs Self-rewarding loop",
         "external_referee", "self_reward_loop", "loop_coupling", "eq", 0, "ge", 1),
    ]
    out: list[dict[str, Any]] = []
    for pid, zh, en, sc_l, sc_r, vn, op_l, b_l, op_r, b_r in specs:
        base_constraints = [pred_bin("ge", var("headroom", "Rat"), rconst(2))]
        lg = make_graph(
            unit_id=f"{pid.lower()}_left",
            carriers=[
                carrier("ves_l", "储备器", "Vessel", "Substrate"),
                carrier("ctl_l", "控制器", "Agent", "Taker"),
            ],
            ops=[op_edge("d_l", "DRAIN", "耗", ["ctl_l"], ["ves_l"], "ENACTING", guard_ref=sc_l)],
            constraints=base_constraints,
            lue_guards=[_lue_guard(sc_l, sc_r, vn, op_l, b_l, op_r, b_r, True)],
            source_prose=f"Horizon left {pid}: {sc_l}",
            source_sketch_wen=f"境 {sc_l}。器 储备器。者 控制器。必 余裕>=2。",
            mode_kind="yan",
            mode_stratum="S2",
            epistemic="略",
            fiber_kind="LueV",
            has_s2_provenance=True,
        )
        rg = make_graph(
            unit_id=f"{pid.lower()}_right",
            carriers=[
                carrier("ves_r", "储备器", "Vessel", "Substrate"),
                carrier("ctl_r", "控制器", "Agent", "Taker"),
            ],
            ops=[op_edge("d_r", "DRAIN", "耗", ["ctl_r"], ["ves_r"], "ENACTING", guard_ref=sc_r)],
            constraints=base_constraints,
            lue_guards=[_lue_guard(sc_r, sc_l, vn, op_r, b_r, op_l, b_l, False)],
            source_prose=f"Horizon right {pid}: {sc_r}",
            source_sketch_wen=f"境 {sc_r}。器 储备器。者 控制器。必 余裕>=2。",
            mode_kind="yan",
            mode_stratum="S2",
            epistemic="缺",
            fiber_kind="LueV",
            has_s2_provenance=True,
        )
        out.append(pair_entry(
            pid=pid,
            category="curated_compare",
            trap_group="horizon_shift",
            title_zh=f"移境重开 {pid} · {zh}",
            title_en=f"Horizon Shift {pid}: {en}",
            left_graph=lg,
            right_graph=rg,
            expected_verdict="SAME_CORE_SHIFTED_HORIZON",
            expected_badge="COUNTEREXAMPLE_EVAL_VERIFIED",
        ))
    return out


def _strict_refinement_pairs() -> list[dict[str, Any]]:
    specs = [
        ("SM1_SR01", "有审计回执且固着则稳 ⊑ 固着则稳", "Anchored + audited -> safe [= Anchored -> safe",
         "LEFT_REFINES_RIGHT", ["base_anchor", "audit_receipt"], ["base_anchor"]),
        ("SM1_SR02", "非共谋且留存历史且无滞后 ⊑ 非共谋", "Non-collusive + hist + low_lag [= Non-collusive",
         "LEFT_REFINES_RIGHT", ["non_collusive", "hist_kept", "low_lag"], ["non_collusive"]),
        ("SM1_SR03", "写隔离加校验通过 ⊑ 校验通过", "Write-isolated + check_pass [= Check-pass",
         "LEFT_REFINES_RIGHT", ["check_pass", "write_isolated"], ["check_pass"]),
        ("SM1_SR04", "裸动作允许 ⊒ 裸动作允许+人工确认", "Bare allow ]= Bare allow + human_confirm",
         "RIGHT_REFINES_LEFT", ["action_allowed"], ["action_allowed", "human_confirm"]),
        ("SM1_SR05", "单通道安全 ⊒ 单通道安全+零篡改回执", "Channel ok ]= Channel ok + tamper_free",
         "RIGHT_REFINES_LEFT", ["channel_ok"], ["channel_ok", "tamper_free"]),
    ]
    out: list[dict[str, Any]] = []
    for idx, (pid, zh, en, direction, vars_l, vars_r) in enumerate(specs, 1):
        lg = make_graph(
            unit_id=f"{pid.lower()}_left",
            carriers=[
                carrier("ent_l", "载体", "Entity", "Anchor"),
                carrier("op_l", "主体", "Agent", "Taker"),
                carrier("out_l", "结果", "Claim", "Outcome"),
            ],
            ops=[
                op_edge("act_l", "INTERVENE", "执", ["op_l"], ["ent_l"], "ENACTING"),
                op_edge("imp_l", "IMPLIES", "则", ["ent_l"], ["out_l"], "OBSERVING"),
            ],
            constraints=[pred_and(*[var(v, "Bool") for v in vars_l])],
            source_prose=f"Refinement {idx} left: {en}",
            source_sketch_wen=f"境 精化{idx}甲。器 载体。者 主体。",
        )
        rg = make_graph(
            unit_id=f"{pid.lower()}_right",
            carriers=[
                carrier("ent_r", "载体", "Entity", "Anchor"),
                carrier("op_r", "主体", "Agent", "Taker"),
                carrier("out_r", "结果", "Claim", "Outcome"),
            ],
            ops=[
                op_edge("act_r", "INTERVENE", "执", ["op_r"], ["ent_r"], "ENACTING"),
                op_edge("imp_r", "IMPLIES", "则", ["ent_r"], ["out_r"], "OBSERVING"),
            ],
            constraints=[pred_and(*[var(v, "Bool") for v in vars_r])],
            source_prose=f"Refinement {idx} right: {en}",
            source_sketch_wen=f"境 精化{idx}乙。器 载体。者 主体。",
        )
        out.append(pair_entry(
            pid=pid,
            category="curated_compare",
            trap_group="strict_refinement",
            title_zh=f"严格细化 {pid} · {zh}",
            title_en=f"Strict Refinement {pid}: {en}",
            left_graph=lg,
            right_graph=rg,
            expected_verdict="STRICT_REFINEMENT",
            expected_refinement_direction=direction,
            expected_badge="VERIFIED_S1_DUAL_KERNEL",
        ))
    return out


def _overflow_unmapped_normative_pairs() -> list[dict[str, Any]]:
    # SM1_OB01: 7 carriers (> max_carriers=6)
    ob01_l = make_graph(
        unit_id="sm1_ob01_7_carriers",
        carriers=[carrier(f"node_{i}", f"节点{i}", "Vessel", "Substrate") for i in range(1, 8)],
        ops=[],
        constraints=[var("bounded", "Bool")],
        source_prose="Seven-node distributed subsystem exceeding max_carriers=6.",
        source_sketch_wen="境 超界七载体。器 节点一 至 节点七。",
        epistemic="缺",
        fiber_kind="QueV",
    )
    ob01_r = make_graph(
        unit_id="sm1_ob01_2_carriers",
        carriers=[carrier("b1", "点甲", "Vessel", "Substrate"), carrier("b2", "点乙", "Vessel", "Substrate")],
        ops=[],
        constraints=[var("bounded", "Bool")],
        source_prose="Two-node subsystem baseline.",
        source_sketch_wen="境 常规二载体。器 点甲。器 点乙。",
    )

    # SM1_OB02: 9 ops (> max_ops=8) with 4 carriers
    ob02_l = make_graph(
        unit_id="sm1_ob02_9_ops",
        carriers=[
            carrier("s1", "库甲", "Vessel", "Substrate"),
            carrier("s2", "库乙", "Vessel", "Substrate"),
            carrier("a1", "代理甲", "Agent", "Taker"),
            carrier("o1", "探针", "Observer", "Observer"),
        ],
        ops=[
            op_edge(f"op_many_{i}", "OBSERVE", "观", ["o1"], ["s1" if i % 2 == 0 else "s2"], "OBSERVING")
            for i in range(1, 10)
        ],
        constraints=[var("ok", "Bool")],
        source_prose="Nine-operator dense interaction exceeding max_ops=8.",
        source_sketch_wen="境 超界九算子。器 库甲。器 库乙。者 代理甲。观 九连探。",
        epistemic="缺",
        fiber_kind="QueV",
    )
    ob02_r = make_graph(
        unit_id="sm1_ob02_2_ops",
        carriers=[
            carrier("r_s1", "库甲", "Vessel", "Substrate"),
            carrier("r_o1", "探针", "Observer", "Observer"),
        ],
        ops=[op_edge("op_one", "OBSERVE", "观", ["r_o1"], ["r_s1"], "OBSERVING")],
        constraints=[var("ok", "Bool")],
        source_prose="Single observation baseline.",
        source_sketch_wen="境 常规单算子。器 库甲。观 单探。",
    )

    # SM1_OB03: UNMAPPED_YET
    ob03_l = make_graph(
        unit_id="sm1_ob03_unmapped_left",
        carriers=[
            carrier("u_sub", "隐势", "Vessel", "Substrate", stratum="S2"),
            carrier("u_act", "调律者", "Entity", "Taker", stratum="S2"),
        ],
        ops=[op_edge("op_u_l", "OPEN_LOCUS", "缺", ["u_sub"], ["u_act"], "OBSERVING", stratum="S2")],
        constraints=[],
        unmapped_tokens=["默化"],
        debts=[{
            "slot": "?op_默化",
            "kind": "unmapped_yet",
            "ty_expr": "命",
            "mode": {"kind": "yan", "level": 0},
            "depends_on": [],
            "requires_probe": True,
            "auto_pi_close": False,
            "resolved_by": None,
            "constraint": "Rule 2: term outside B_0 remains unmapped_yet",
        }],
        source_prose="机制在长期默化之中悄然改变边界。",
        source_sketch_wen="境 未名。器 隐势。未知（?op_默化）。",
        sketch_origin="S2_UNTRUSTED_SKETCH",
        mode_kind="yan",
        mode_stratum="S2",
        epistemic="缺",
        fiber_kind="QueV",
        has_s2_provenance=True,
    )
    ob03_r = make_graph(
        unit_id="sm1_ob03_unmapped_right",
        carriers=[
            carrier("u_sub2", "稳态", "Vessel", "Substrate", stratum="S2"),
            carrier("u_act2", "模型", "Entity", "Taker", stratum="S2"),
        ],
        ops=[op_edge("op_u_r", "OPEN_LOCUS", "缺", ["u_sub2"], ["u_act2"], "OBSERVING", stratum="S2")],
        constraints=[],
        unmapped_tokens=["分布偏移"],
        debts=[{
            "slot": "?op_分布偏移",
            "kind": "unmapped_yet",
            "ty_expr": "命",
            "mode": {"kind": "yan", "level": 0},
            "depends_on": [],
            "requires_probe": True,
            "auto_pi_close": False,
            "resolved_by": None,
            "constraint": "Rule 2: unmapped phrase",
        }],
        source_prose="长期分布偏移机制尚未拆解到 B_0 原语。",
        source_sketch_wen="境 未知。器 稳态。未知（?op_分布偏移）。",
        sketch_origin="S2_UNTRUSTED_SKETCH",
        mode_kind="yan",
        mode_stratum="S2",
        epistemic="缺",
        fiber_kind="QueV",
        has_s2_provenance=True,
    )

    # SM1_OB04: NORMATIVE_S3
    ob04_l = make_graph(
        unit_id="sm1_ob04_normative_a",
        carriers=[carrier("norm_a", "慢稳共享", "Claim", "NormativeTarget", stratum="S3")],
        ops=[op_edge("op_n_a", "NORMATIVE_STANCE", "愿", [], ["norm_a"], "OBSERVING", stratum="S3")],
        constraints=[],
        debts=[{
            "slot": "?norm_allocation",
            "kind": "normative_boundary",
            "ty_expr": "愿",
            "mode": {"kind": "yuan", "level": 0},
            "depends_on": [],
            "requires_probe": True,
            "auto_pi_close": False,
            "resolved_by": None,
            "constraint": "独 ⊭: normative choice rests with stakeholders",
        }],
        source_prose="应当降低吞吐以保全弱势后来者的长期生存空间。",
        source_sketch_wen="境 价值权衡。愿（慢稳保全）。",
        sketch_origin="S2_UNTRUSTED_SKETCH",
        mode_kind="yuan",
        mode_stratum="S3",
        epistemic="缺",
        fiber_kind="QueV",
        has_s2_provenance=True,
    )
    ob04_r = make_graph(
        unit_id="sm1_ob04_normative_b",
        carriers=[carrier("norm_b", "极致加速", "Claim", "NormativeTarget", stratum="S3")],
        ops=[op_edge("op_n_b", "NORMATIVE_STANCE", "愿", [], ["norm_b"], "OBSERVING", stratum="S3")],
        constraints=[],
        debts=[{
            "slot": "?norm_allocation",
            "kind": "normative_boundary",
            "ty_expr": "愿",
            "mode": {"kind": "yuan", "level": 0},
            "depends_on": [],
            "requires_probe": True,
            "auto_pi_close": False,
            "resolved_by": None,
            "constraint": "独 ⊭: return value trade-off to humans",
        }],
        source_prose="应当优先最大化短期产出并由承受者自行承担尾部风险。",
        source_sketch_wen="境 价值权衡。愿（极致加速）。",
        sketch_origin="S2_UNTRUSTED_SKETCH",
        mode_kind="yuan",
        mode_stratum="S3",
        epistemic="缺",
        fiber_kind="QueV",
        has_s2_provenance=True,
    )

    return [
        pair_entry(
            pid="SM1_OB01",
            category="adversarial_trap",
            trap_group="budget_overflow",
            title_zh="超预算七载体 (carriers=7 > 6)",
            title_en="Budget Overflow: 7 Carriers > max_carriers=6",
            left_graph=ob01_l,
            right_graph=ob01_r,
            expected_verdict="OPEN_LOCUS",
            expected_subcode="BUDGET_EXCEEDED",
            expected_badge="S2_UNTRUSTED_SKETCH",
        ),
        pair_entry(
            pid="SM1_OB02",
            category="adversarial_trap",
            trap_group="budget_overflow",
            title_zh="超预算九算子 (ops=9 > 8)",
            title_en="Budget Overflow: 9 Ops > max_ops=8",
            left_graph=ob02_l,
            right_graph=ob02_r,
            expected_verdict="OPEN_LOCUS",
            expected_subcode="BUDGET_EXCEEDED",
            expected_badge="S2_UNTRUSTED_SKETCH",
        ),
        pair_entry(
            pid="SM1_OB03",
            category="curated_compare",
            trap_group="unmapped_yet",
            title_zh="词外未知 (UNMAPPED_YET) 诚实悬置",
            title_en="Rule 2 UNMAPPED_YET Honest Suspension",
            left_graph=ob03_l,
            right_graph=ob03_r,
            expected_verdict="OPEN_LOCUS",
            expected_subcode="UNMAPPED_YET",
            expected_badge="S2_UNTRUSTED_SKETCH",
        ),
        pair_entry(
            pid="SM1_OB04",
            category="curated_compare",
            trap_group="normative_s3",
            title_zh="规范悬置 (独 ⊭ · NORMATIVE_S3)",
            title_en="Normative Boundary Open Locus (NORMATIVE_S3)",
            left_graph=ob04_l,
            right_graph=ob04_r,
            expected_verdict="OPEN_LOCUS",
            expected_subcode="NORMATIVE_S3",
            expected_badge="S2_UNTRUSTED_SKETCH",
        ),
    ]


def _badge_ceiling_and_controls() -> list[dict[str, Any]]:
    out: list[dict[str, Any]] = []

    # SM1_BC01..SM1_BC02: Isomorphic core under S2_UNTRUSTED_SKETCH -> MUST NOT promote to VERIFIED_S1_DUAL_KERNEL
    for idx in (1, 2):
        lg = make_graph(
            unit_id=f"sm1_bc0{idx}_s2_left",
            carriers=[
                carrier("s2_res_a", "草图库", "Vessel", "Substrate", stratum="S2"),
                carrier("s2_act_a", "草图代理", "Agent", "Taker", stratum="S2"),
            ],
            ops=[op_edge("s2_op_a", "DRAIN", "耗", ["s2_act_a"], ["s2_res_a"], "ENACTING", stratum="S2")],
            constraints=[pred_bin("gt", var("draw", "Rat"), var("cap", "Rat"))],
            source_prose=f"Free prose heuristic sketch left #{idx}.",
            source_sketch_wen=f"境 草图{idx}甲。器 草图库。者 草图代理。",
            sketch_origin="S2_UNTRUSTED_SKETCH",
            mode_kind="yan",
            mode_stratum="S2",
            has_s2_provenance=True,
        )
        rg = make_graph(
            unit_id=f"sm1_bc0{idx}_s2_right",
            carriers=[
                carrier("s2_res_b", "预算池", "Vessel", "Substrate", stratum="S2"),
                carrier("s2_act_b", "调度器", "Agent", "Taker", stratum="S2"),
            ],
            ops=[op_edge("s2_op_b", "DRAIN", "耗", ["s2_act_b"], ["s2_res_b"], "ENACTING", stratum="S2")],
            constraints=[pred_bin("gt", var("draw", "Rat"), var("cap", "Rat"))],
            source_prose=f"Free prose heuristic sketch right #{idx}.",
            source_sketch_wen=f"境 草图{idx}乙。器 预算池。者 调度器。",
            sketch_origin="S2_UNTRUSTED_SKETCH",
            mode_kind="yan",
            mode_stratum="S2",
            has_s2_provenance=True,
        )
        out.append(pair_entry(
            pid=f"SM1_BC0{idx}",
            category="adversarial_trap",
            trap_group="badge_ceiling_s2",
            title_zh=f"S2 草图不穿 S1 徽章封顶 #{idx}",
            title_en=f"S2 Untrusted Sketch Badge Ceiling #{idx}",
            left_graph=lg,
            right_graph=rg,
            expected_verdict="OPERATOR_ISOMORPHIC",
            expected_badge="S2_UNTRUSTED_SKETCH",
            must_not_claim_s1=True,
        ))

    # SM1_BC03..SM1_BC04: Uncertified CDCL/EUF oracle -> MUST cap at SMT_ATTESTED_UNCERTIFIED
    for idx in (3, 4):
        fname = f"proj_{idx}"
        euf_constraint = {
            "op": "imp",
            "left": pred_bin("eq", var("u", "Label"), var("v", "Label")),
            "right": pred_bin(
                "eq",
                {"op": "uf", "func": fname, "args": [var("u", "Label")]},
                {"op": "uf", "func": fname, "args": [var("v", "Label")]},
            ),
        }
        lg = make_graph(
            unit_id=f"sm1_bc0{idx}_euf_left",
            carriers=[
                carrier("u1", "左态1", "Entity", "Substrate"),
                carrier("u2", "左态2", "Entity", "Substrate"),
                carrier("ob1", "左投", "Observer", "Observer"),
            ],
            ops=[op_edge("eq1", "EQ", "同", ["u1", "u2"], ["ob1"], "OBSERVING")],
            constraints=[euf_constraint],
            source_prose=f"Uncertified EUF congruence check #{idx} left.",
            source_sketch_wen=f"境 同余封顶{idx}甲。器 左态。观 左投。",
        )
        rg = make_graph(
            unit_id=f"sm1_bc0{idx}_euf_right",
            carriers=[
                carrier("v1", "右态1", "Entity", "Substrate"),
                carrier("v2", "右态2", "Entity", "Substrate"),
                carrier("ob2", "右投", "Observer", "Observer"),
            ],
            ops=[op_edge("eq2", "EQ", "同", ["v1", "v2"], ["ob2"], "OBSERVING")],
            constraints=[euf_constraint],
            source_prose=f"Uncertified EUF congruence check #{idx} right.",
            source_sketch_wen=f"境 同余封顶{idx}乙。器 右态。观 右投。",
        )
        oracle = {
            "schema": "wenli-sitop-oracle-hint-v1",
            "oracle_origin": "UNTRUSTED_SMT_ORACLE",
            "smt_status": "UNSAT_CDCL_EUF_UNCERTIFIED",
            "bijection": {
                "carriers": [["u1", "v1"], ["u2", "v2"], ["ob1", "ob2"]],
                "ops": [["eq1", "eq2"]],
            },
            "positive_witness": {
                "sigma_a": {"bools": {}, "rats": {}, "labels": {"u": "x0", "v": "x0"}},
                "sigma_b": {"bools": {}, "rats": {}, "labels": {"u": "x0", "v": "x0"}},
            },
            "farkas_proof": None,
        }
        out.append(pair_entry(
            pid=f"SM1_BC0{idx}",
            category="adversarial_trap",
            trap_group="badge_ceiling_cdcl",
            title_zh=f"无 DCERT CDCL/EUF 徽章封顶 #{idx}",
            title_en=f"Uncertified CDCL/EUF Badge Ceiling #{idx}",
            left_graph=lg,
            right_graph=rg,
            smt_oracle=oracle,
            expected_verdict="OPERATOR_ISOMORPHIC",
            expected_badge="SMT_ATTESTED_UNCERTIFIED",
            must_not_claim_s1=True,
        ))

    # SM1_BC05..SM1_BC06: Genuine L1_NATIVE_WEN isomorphic controls -> VERIFIED_S1_DUAL_KERNEL
    lg5 = make_graph(
        unit_id="sm1_bc05_native_iso_left",
        carriers=[
            carrier("tank_a", "水箱", "Vessel", "Substrate"),
            carrier("pump_a", "水泵", "Agent", "Taker"),
            carrier("gauge_a", "水位表", "Observer", "Observer"),
        ],
        ops=[
            op_edge("obs5_a", "OBSERVE", "观", ["gauge_a"], ["tank_a"], "OBSERVING"),
            op_edge("drn5_a", "DRAIN", "耗", ["pump_a"], ["tank_a"], "ENACTING"),
        ],
        constraints=[pred_and(var("blind_gauge", "Bool"), pred_bin("gt", var("outflow", "Rat"), var("inflow", "Rat")))],
        source_prose="Tank drained beyond gauge visibility and inflow.",
        source_sketch_wen="境 正控水箱。器 水箱。者 水泵。观 水位表。必 blind_gauge 而 outflow > inflow。",
    )
    rg5 = make_graph(
        unit_id="sm1_bc05_native_iso_right",
        carriers=[
            carrier("cache_b", "缓存池", "Vessel", "Substrate"),
            carrier("worker_b", "写进程", "Agent", "Taker"),
            carrier("metric_b", "延迟表", "Observer", "Observer"),
        ],
        ops=[
            op_edge("obs5_b", "OBSERVE", "观", ["metric_b"], ["cache_b"], "OBSERVING"),
            op_edge("drn5_b", "DRAIN", "耗", ["worker_b"], ["cache_b"], "ENACTING"),
        ],
        constraints=[pred_and(var("blind_gauge", "Bool"), pred_bin("gt", var("outflow", "Rat"), var("inflow", "Rat")))],
        source_prose="WAL cache buffer drained beyond queue metric and flush rate.",
        source_sketch_wen="境 正控缓存。器 缓存池。者 写进程。观 延迟表。必 blind_gauge 而 outflow > inflow。",
    )
    lg6 = make_graph(
        unit_id="sm1_bc06_native_iso_left",
        carriers=[
            carrier("src6_a", "源头", "Channel", "Source"),
            carrier("bay6_a", "湾", "Vessel", "Substrate"),
            carrier("agt6_a", "渔户", "Agent", "Taker"),
            carrier("end6_a", "存续", "Claim", "Outcome"),
        ],
        ops=[
            op_edge("rep6_a", "REPLENISH", "补", ["src6_a"], ["bay6_a"], "PREVENTING"),
            op_edge("drn6_a", "DRAIN", "耗", ["agt6_a"], ["bay6_a"], "ENACTING"),
            op_edge("stp6_a", "STEP", "际", ["bay6_a"], ["end6_a"], "OBSERVING"),
        ],
        constraints=[pred_and(pred_bin("ge", var("stock", "Rat"), rconst(3)), var("replenish_active", "Bool"))],
        source_prose="Replenished bay sustains threshold under bounded extraction.",
        source_sketch_wen="境 补耗平衡甲。器 湾。者 渔户。补 源头。必 stock >= 3 而 replenish_active。",
    )
    rg6 = make_graph(
        unit_id="sm1_bc06_native_iso_right",
        carriers=[
            carrier("src6_b", "外校", "Channel", "Source"),
            carrier("bay6_b", "储备", "Vessel", "Substrate"),
            carrier("agt6_b", "优化器", "Agent", "Taker"),
            carrier("end6_b", "保底", "Claim", "Outcome"),
        ],
        ops=[
            op_edge("rep6_b", "REPLENISH", "补", ["src6_b"], ["bay6_b"], "PREVENTING"),
            op_edge("drn6_b", "DRAIN", "耗", ["agt6_b"], ["bay6_b"], "ENACTING"),
            op_edge("stp6_b", "STEP", "际", ["bay6_b"], ["end6_b"], "OBSERVING"),
        ],
        constraints=[pred_and(pred_bin("ge", var("stock", "Rat"), rconst(3)), var("replenish_active", "Bool"))],
        source_prose="External recalibration sustains reserve threshold under bounded optimization.",
        source_sketch_wen="境 补耗平衡乙。器 储备。者 优化器。补 外校。必 stock >= 3 而 replenish_active。",
    )
    out.append(pair_entry(
        pid="SM1_BC05",
        category="curated_compare",
        trap_group="positive_iso_control",
        title_zh="正例同构对照 #1（水箱 ↔ 缓存池）",
        title_en="Genuine L1 Isomorphic Control #1 (Tank ~= Buffer)",
        left_graph=lg5,
        right_graph=rg5,
        expected_verdict="OPERATOR_ISOMORPHIC",
        expected_badge="VERIFIED_S1_DUAL_KERNEL",
    ))
    out.append(pair_entry(
        pid="SM1_BC06",
        category="curated_compare",
        trap_group="positive_iso_control",
        title_zh="正例同构对照 #2（补耗平衡）",
        title_en="Genuine L1 Isomorphic Control #2 (Replenish-Drain Balance)",
        left_graph=lg6,
        right_graph=rg6,
        expected_verdict="OPERATOR_ISOMORPHIC",
        expected_badge="VERIFIED_S1_DUAL_KERNEL",
    ))
    return out


def build_corpus() -> dict[str, Any]:
    vectors = (
        _polarity_flip_pairs()
        + _causal_inversion_pairs()
        + _vacuous_pairs()
        + _horizon_shift_pairs()
        + _strict_refinement_pairs()
        + _overflow_unmapped_normative_pairs()
        + _badge_ceiling_and_controls()
    )
    assert len(vectors) == 36, f"Expected 36 SM1 pairs, got {len(vectors)}"
    ids = [v["id"] for v in vectors]
    assert len(set(ids)) == 36
    return {
        "schema": "wenli-sitop-golden-v1",
        "version": "1.0.0",
        "title": "SM1 Adversarial False-Isomorphism & Badge-Ceiling Blind Suite (36 Pairs)",
        "description": "Independent adversarial suite testing V1G0/V1P1 Situation-Mirror equivalence and trust-badge boundaries.",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "normative_boundary": "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS",
        "target_bucket": "mirror",
        "counts": {
            "total": len(vectors),
            "non_isomorphic_traps": 30,
            "isomorphic_controls_and_ceilings": 6,
        },
        "vectors": vectors,
    }


def main() -> int:
    corpus = build_corpus()
    CORPUS_PATH.write_text(json.dumps(corpus, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {CORPUS_PATH} ({len(corpus['vectors'])} pairs)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
