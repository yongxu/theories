"""Synthetic records for the observer sheet, including its timing boundaries."""

import csv
from io import StringIO
import unittest

from observe import read_sheet, template


class SheetTest(unittest.TestCase):
    def setUp(self):
        buffer = StringIO()
        template(buffer)
        self.rows = list(csv.reader(StringIO(buffer.getvalue()), delimiter="\t"))

    def fill(self, index, **values):
        for column, value in values.items():
            self.rows[index][self.rows[0].index(column)] = value

    def read(self):
        buffer = StringIO()
        csv.writer(buffer, delimiter="\t").writerows(self.rows)
        return read_sheet(StringIO(buffer.getvalue()))

    def record_change(self, index=3):
        self.fill(index, 状态="观察", 初判与打算="纸一", 自查出处="纸二", 实际动作="纸三",
                  核定="改对", 另一判断="保留", 生效秒="7", 界秒="10")

    def test_all_slots_survive(self):
        self.assertEqual(len(self.read()), 9)
        for i, status in enumerate(("未问", "退出", "失联", "泄题", "条件异", "无新例", "无机会", "超时"), 1):
            self.fill(i, 状态=status)
            self.assertIn(status, self.read()[i - 1])
        self.assertIn("用时未全", self.read()[8])

    def test_outcome_alone_cannot_establish_an_unaided_change(self):
        self.record_change()
        for status in ("", "未问", "退出", "失联", "无新例", "无机会", "泄题", "条件异", "超时"):
            with self.subTest(status=status):
                self.fill(3, 状态=status)
                self.assertIn("本步未定", self.read()[2])
        self.fill(3, 状态="泄题", 核定="改错", 另一判断="误撤", 界秒="6")
        line = self.read()[2]
        for detail in ("泄题", "本步未定", "改错", "误撤", "迟到"):
            self.assertIn(detail, line)

    def test_missing_evidence_is_not_a_defeat(self):
        for index in (2, 3):
            for field in ("初判与打算", "自查出处", "核定", "另一判断", "生效秒", "界秒"):
                with self.subTest(index=index, field=field):
                    self.record_change(index)
                    self.fill(index, **{field: " "})
                    self.assertIn("本步未定", self.read()[index - 1])
        self.record_change()
        line = self.read()[2]
        self.assertIn("本步待核原件", line)
        self.assertIn("用时未全", line)
        self.assertNotIn("纸", line)

    def test_first_use_can_rule_out_but_not_establish_timeliness(self):
        self.record_change()
        for limit, use, timing, result in (
            ("10", "6", "迟到", "未达"), ("10", "7", "同秒", "未定"),
            ("7", "8", "同秒", "未定"), ("6", "8", "迟到", "未达"),
            ("8", "9", "界前", "待核原件"), ("", "8", "时序未定", "未定"),
            ("", "0", "迟到", "未达"),
        ):
            with self.subTest(limit=limit, use=use):
                self.fill(3, 界秒=limit, 首次不可逆使用秒=use)
                line = self.read()[2]
                self.assertIn(timing, line)
                self.assertIn("本步" + result, line)
        self.assertIn("需复核界秒", line)

    def test_earlier_sheet_and_failed_control(self):
        self.record_change()
        for row in self.rows:
            row.pop()
        self.assertIn("本步待核原件", self.read()[2])
        for fields in (dict(另一判断="误撤"), dict(核定="改错"), dict(核定="未动", 生效秒="")):
            with self.subTest(fields=fields):
                self.record_change()
                self.fill(3, **fields)
                self.assertIn("本步未达", self.read()[2])

    def test_strict_deadline_and_separate_control(self):
        self.fill(2, 状态="观察", 实际动作="x", 核定="改对", 另一判断="误撤", 生效秒="2",
                  备料秒="1", 审阅秒="3", 留据秒="0")
        for bound, expected in (("", "时序未定"), ("3", "界前"), ("2", "同秒"), ("1", "迟到")):
            self.fill(2, 界秒=bound)
            line = self.read()[1]
            self.assertIn(expected, line)
            self.assertIn("误撤", line)
            self.assertIn("共 4 人秒", line)

    def test_inconsistent_entries(self):
        for fields in (dict(生效秒="2"), dict(生效秒="2", 实际动作="x", 审阅秒="1"),
                       dict(生效秒="2", 实际动作="x", 核定="未动"), dict(备料秒="-1"),
                       dict(核定="改对"), dict(状态="通过"), dict(核定="是"), dict(另一判断="yes"),
                       dict(首次不可逆使用秒="-1")):
            with self.subTest(fields=fields):
                self.fill(1, **fields)
                with self.assertRaises(ValueError):
                    self.read()
                self.rows[1][2:] = self.rows[2][2:]

    def test_deleted_or_duplicated_row(self):
        self.rows.pop()
        with self.assertRaises(ValueError):
            self.read()
        self.rows.append(self.rows[1])
        with self.assertRaises(ValueError):
            self.read()
