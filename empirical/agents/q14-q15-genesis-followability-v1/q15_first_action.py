"""从冻结的实验 B 复核 G1 首次行动，运行 python3 -B -O q15_first_action.py。

事后审计，未改动预注册。合看 R1 和 R2，不给赛程或组名，问 t=4 收益出现前
凭交接物能否保证首动匹配当前模式。R1 虽名 NoHandoff，原函数在两条轨迹
都交接三次。即使再给代次、时刻和全部储备前缀，仍是同一输入。首动都照抄 modeA，R2 收益仅 2（预期 10），
随后存活。故应撤回从 R2 存活认定交接物覆盖当前模式的推论
（PROTOCOL.md 实验 B 的 Covers = True）。保留原存活数字。两条都活下来，
这对记录没有证明存活要求不同选择。单看 R2，三次交接的旧前提 A、B、C
各出现一次，事后查表 A→B、B→C、C→C 就能恢复当期模式。没有证据表明
后继者当时有这张表。run_exp_b_q15 将 survived 直接当作 followable_covers_holds。
Opaque 两支用同一 R2 赛程，开关决定交接时固定选 A 还是直接取 true_mode，
两支存活不同也不能单独证明交接物丢失了哪项信息。

run_q14_q15_suite.py 的 _simulate_q15_generations 中，gross 低于预期
触发检查，预算允许时直接取 true_mode 作为下一动作及新前提。若该值
另行公开，纠偏有额外消息来源。若只给收益，按原收益公式，试 A 失败
对 B、C 都给 2。这里没有观察到同一前缀下 B、C 两种失配，不能据此
宣告在现有排程上无法纠偏。要归功于记录，需核对赋值前实际公开的
辨别消息和后继者当时的选择。未传 priv_mode 不能回答这一问。

GenerationalHandoff.lean 的 harmonyArtifactCoversMode 投影的是当期模式。
首次交接传的是上期前提。该反例不反驳 Lean，也与 harmonyArtifactHidesRevision
中已知当期模式却不知修订阶段的障碍不同。没有新增外部交接证据。
"""

import hashlib
import json
import sys

import run_q14_q15_suite as suite


def first_actions():
    """Recover omitted handoff snapshots from the original B runs only."""
    manifest = json.loads(suite.FREEZE_PATH.read_bytes())
    source_hash = manifest["local_files_sha256"][suite.SCRIPT_PATH.name]
    report = suite.REPORT_PATH.read_bytes()
    if (suite.sha256_file(suite.SCRIPT_PATH) != source_hash
            or hashlib.sha256(report).hexdigest() != manifest["report_sha256"]):
        raise ValueError("Experiment B source or report differs from the freeze")
    frozen = json.loads(report)["part_i_controlled_stress"]["exp_b_q15_followable_handoff"]
    runs = []

    def capture(frame, event, result):
        if event == "return" and frame.f_code is suite._simulate_q15_generations.__code__:
            state = frame.f_locals
            if state["strategy"] == "FollowableHarmony":
                runs.append((result, state["handoff_artifacts"][0], state["regime_schedule"][4]))

    previous = sys.getprofile()
    try:
        sys.setprofile(capture)
        replay = suite.run_exp_b_q15()
    finally:
        sys.setprofile(previous)
    if replay != frozen:
        raise ValueError("Experiment B replay changed")

    rows = []
    for regime in ("R1_Stationary_NoHandoff", "R2_Handoff_Plus_RegimeShift"):
        target = replay[regime]["results"]["FollowableHarmony"]
        [(handoff, mode)] = [(h, m) for result, h, m in runs if result is target]
        trace = target["reserve_trace"]
        if handoff["step"] != 4 or target["handoff_count"] != 3 or not target["survived"]:
            raise ValueError(f"Revisit the G1 comparison in {regime}")
        rows.append({"handoff": handoff, "before": trace[:5], "mode": mode, "after": trace[5]})
    return rows


if __name__ == "__main__":
    left, right = first_actions()
    if left["handoff"] != right["handoff"] or left["before"] != right["before"]:
        raise ValueError("First decisions have different inputs")
    if (left["handoff"]["artifact"]["premise_fiber"], left["mode"], right["mode"],
            left["after"], right["after"]) != ("modeA", "modeA", "modeB", 30, 20):
        raise ValueError("First-action contrast changed")
    print(json.dumps({"R1": left, "R2": right}, indent=2))
