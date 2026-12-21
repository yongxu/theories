"""TSV format and timing boundaries only."""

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

    def test_all_slots_survive(self):
        self.assertEqual(len(self.read()), 9)
        for i, status in enumerate(("未问", "退出", "失联", "泄题", "条件异", "无新例", "无机会", "超时"), 1):
            self.fill(i, 状态=status)
            self.assertIn(status, self.read()[i - 1])
        self.assertIn("用时未全", self.read()[8])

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
                       dict(核定="改对"), dict(状态="通过"), dict(核定="是"), dict(另一判断="yes")):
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
