"""Print an empty observer sheet or read one local TSV. No participant data is saved."""

import argparse
import csv
import sys

TIMES = "生效秒 界秒 备料秒 审阅秒 留据秒".split()
OLD_COLUMNS = "组 环节 状态 初判与打算 自查出处 实际动作 核定 另一判断 交出".split() + TIMES
FIRST_USE = "首次不可逆使用秒"
COLUMNS = OLD_COLUMNS + [FIRST_USE]
KEYS = [(group, stage) for group in "ABC" for stage in ("初交", "独查", "接手")]
OPTIONS = {
    "状态": "观察 未问 退出 失联 无新例 无机会 泄题 条件异 超时".split(),
    "核定": "改对 改错 未动 未定".split(),
    "另一判断": "保留 误撤 未定".split(),
}


def template(stream):
    writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
    writer.writerow(COLUMNS)
    for key in KEYS:
        writer.writerow(list(key) + [""] * (len(COLUMNS) - 2))


def seconds(field, value):
    if not value:
        return None
    if not (value.isascii() and value.isdecimal()):
        raise ValueError(f"{field} 应为非负整数或留空")
    return int(value)


def compare_time(effect, limit, first_use):
    # Even without a known deadline, an earlier use can rule out a timely change.
    bounds = [t for t in (limit, first_use) if t is not None]
    if effect is None or not bounds:
        return "时序未定"
    bound = min(bounds)
    if effect >= bound:
        return "同秒" if effect == bound else "迟到"
    return "界前" if limit is not None else "时序未定"


def review_step(row, timing):
    if row["状态"] != "观察":
        return "本步未定"
    if row["核定"] in ("改错", "未动") or row["另一判断"] == "误撤" or timing == "迟到":
        return "本步未达"
    if row["核定"] != "改对" or row["另一判断"] != "保留" or timing != "界前":
        return "本步未定"
    if not row["初判与打算"] or (row["环节"] != "初交" and not row["自查出处"]):
        return "本步未定（缺记录）"
    return "本步待核原件"


def describe(row):
    for field, choices in OPTIONS.items():
        if row[field] and row[field] not in choices:
            raise ValueError(f"{field} 只能填 {'、'.join(choices)} 或留空")
    if row["核定"] in ("改对", "改错") and not row["实际动作"]:
        raise ValueError("改对或改错须有实际动作记录")
    effect, limit, prep, review, notes = (seconds(k, row[k]) for k in TIMES)
    first_use = seconds(FIRST_USE, row.get(FIRST_USE))
    if effect is not None:
        if row["核定"] == "未动" or not row["实际动作"]:
            raise ValueError("生效时间须对应实际动作")
        if review is not None and effect > review:
            raise ValueError("生效时间超出审阅时段")
    timing = compare_time(effect, limit, first_use)
    review_status = review_step(row, timing)
    if first_use is not None and (limit is None or first_use < limit):
        timing += "（另记首次不可逆使用，需复核界秒）"
    cost = "用时未全" if None in (prep, review, notes) else f"共 {prep + review + notes} 人秒"
    outcome = row["核定"] or "未定"
    other = row["另一判断"] or "未定"
    status = row["状态"] or "未填"
    return f"{status} · {review_status} · 填报{outcome} · 另一判断{other} · {timing} · {cost}"


def read_sheet(stream):
    rows = csv.reader(stream, delimiter="\t", strict=True)
    columns = next(rows, None)
    if columns not in (COLUMNS, OLD_COLUMNS):
        raise ValueError("表头与空表不符")
    report = {}
    for values in rows:
        key = tuple(values[:2])
        if key not in KEYS or key in report or len(values) != len(columns):
            raise ValueError(f"第 {rows.line_num} 行的组别、环节、重复项或列数有误")
        try:
            report[key] = describe(dict(zip(columns, map(str.strip, values))))
        except ValueError as exc:
            raise ValueError(f"第 {rows.line_num} 行 {exc}") from exc
    if len(report) != len(KEYS):
        raise ValueError("请保留九行，没问到的写未问")
    return [f"{group} {stage} · {report[group, stage]}" for group, stage in KEYS]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="不带参数时输出空表，给定表格时只读核对。")
    parser.add_argument("sheet", nargs="?", help="本地 UTF-8 TSV")
    args = parser.parse_args()
    if args.sheet is None:
        template(sys.stdout)
    else:
        try:
            with open(args.sheet, encoding="utf-8-sig", newline="") as source:
                print(*read_sheet(source), sep="\n")
        except (OSError, ValueError, csv.Error) as exc:
            parser.error(str(exc))
