"""Independent tuple witnesses against executable paths in take.wenz."""
from itertools import permutations
from pathlib import Path
import unittest

if __package__:
    from .discover import Inquiry, fit, tickets
    from .take_replay import WEN, assignments, check, emit, num, path, predicate, verify
    from .ticket_words import PILES, can, support
else:
    from discover import Inquiry, fit, tickets
    from take_replay import WEN, assignments, check, emit, num, path, predicate, verify
    from ticket_words import PILES, can, support


def step(pile, person, keep=False):
    test = predicate(i for i, t in enumerate(pile) if person in t)
    return f"({'数借' if keep else '数取'} {num(len(pile))} {test})"


class Inputs(unittest.TestCase):
    def test_bounds(self):
        for pile, word, keep, missing in [
            (["A"] * 4, "A", (), ()), ([""], "B", (), ()), (["D"], "B", (), ()),
            ([], "", (), ()), ([], "CBAA", (), ()), ([], "D", (), ()),
            (["AB"], "AB", (0,), ()), (["AC"], "A", (), (1,)),
        ]:
            with self.assertRaises(ValueError):
                emit(pile, word, keep, missing)


@unittest.skipUnless(Path(WEN).is_file(), "build wen_m0 to check native terms")
class Replay(unittest.TestCase):
    def test_old_questions_and_changed_consumption(self):
        trial = fit(Inquiry(3), tickets)
        eighth = trial.audit()[0]
        self.assertEqual(eighth, (7,))
        self.assertTrue(trial.predict(eighth))
        history = [*trial.log, (eighth, tickets(eighth))]
        self.assertEqual(len(history), 8)
        self.assertEqual(history[2], ((2, 5), False))
        lines = ["(子 TAKE-HISTORY"]
        for row, (menu, answer) in enumerate(history, 1):
            pile = tuple(map(support, menu))
            outcomes = []
            for borrowed in range(4):
                run = path([step(pile, c, i < borrowed) for i, c in enumerate("ABC")])
                feasible = any(assignments(pile, "ABC", range(1, borrowed + 1)))
                lines.append(check(f"问{row}借{borrowed}", f"(数可 {run} 数全堆)", feasible))
                outcomes.append(feasible)
            self.assertEqual(outcomes[0], answer)
            if row == 3:
                self.assertEqual(outcomes, [False, True, True, True])
            if row == 8:
                self.assertEqual(outcomes, [False, False, True, True])
        verify("\n".join([*lines, ")"]), "问8借2")

    def test_all_piles(self):
        # Ticket order is immaterial to existence. Assume no unusable ticket.
        self.assertEqual(len(PILES), 120)
        lines = ["(子 TAKE-PILES"]
        for i, pile in enumerate(PILES):
            a, b, c = (step(pile, who) for who in "ABC")
            shared = any("A" in t and "B" in t for t in pile)
            clash = can(pile, "A") and can(pile, "B") and not can(pile, "AB")
            for word in ("ABC", "CBA"):
                route = path([a, b, c] if word == "ABC" else [c, b, a])
                lines.append(check(f"分{word}{i}", f"(数可 {route} 数全堆)", can(pile, "ABC")))
            lines.append(check(f"争{i}", f"(数争 {a} {num(1)} {b} {num(1)} 数全堆)", clash))
            lines.append(check(f"同{i}", f"(数同票 {num(len(pile))} {a} {b} 数全堆)", shared))
        verify("\n".join([*lines, ")"]), "同119")

    def test_each_allocation_and_residual(self):
        for word in map("".join, permutations("ABC")):
            src, runs, _, _ = emit(("AB", "AC", "BC"), word)
            self.assertEqual(len(runs), 2)
            self.assertTrue(all(left == set() for left in runs.values()))
            verify(src)
        for keep, missing, expected in [
            ((), (), {(0,): {1}, (1,): {0}}),
            ((1,), (), {(0,): {0, 1}, (1,): {0, 1}}),
            ((), (1,), {(0,): set()}),
            ((1,), (0, 1), {}),
        ]:
            src, runs, _, _ = emit(("AB", "AC"), "A", keep, missing)
            self.assertEqual(runs, expected)
            verify(src)
        # A takes one of two eligible tickets. Swapping the ID in just the
        # first witness preserves feasibility and the set of final stocks.
        src, *_ = emit(("AB", "AC"), "A")
        prefix, witness = src.split("按号0", 1)
        swapped = witness.replace("(数判同 x 数零)", f"(数判同 x {num(1)})", 1)
        with self.assertRaisesRegex(RuntimeError, "按号0.*TypeMismatch"):
            verify(prefix + "按号0" + swapped)

    def test_sharing_can_outlive_conflict(self):
        for count in (1, 2):
            src, runs, clash, shared = emit(("AB",) * count, "AB")
            self.assertTrue(shared)
            self.assertEqual(clash, count == 1)
            self.assertEqual(bool(runs), count == 2)
            verify(src)
        # Keeping a borrowed ticket changes the outcome, not just the proof text.
        single, *_ = emit(("AB",), "AB")
        with self.assertRaisesRegex(RuntimeError, "整串.*TypeMismatch"):
            verify(single.replace("数取", "数借", 1))
        # For just A the answer stays true, but passing on the original
        # stock instead of its remainder must invalidate the later proof.
        one, *_ = emit(("AB",), "A")
        with self.assertRaisesRegex(RuntimeError, "余堆.*TypeMismatch"):
            verify(one.replace("数取", "数借", 1))
        borrowed, runs, *_ = emit(("AB",), "AB", (1,))
        self.assertEqual(runs, {(0, 0): set()})
        verify(borrowed)

    def test_renaming_reuse_and_misbinding(self):
        src, *_ = emit(("A", "B"), "AB")
        reuse = f"""
(子 REUSE
(出 用 透 再来 (理) () : 数路 := (数连取 这次分法 {num(2)}))
{check('再判', '(数可 再来 初堆)', False)})
"""
        whole = src + reuse
        changed = whole.replace("供A", "西馆").replace("供B", "东馆").replace("这次分法", "领书")
        original = verify(whole, "再判")
        renamed = verify(changed, "再判")
        self.assertEqual(original["root_hex"], renamed["root_hex"])
        self.assertNotEqual(original["source"]["sha256_hex"], renamed["source"]["sha256_hex"])
        with self.assertRaisesRegex(RuntimeError, "整串.*TypeMismatch"):
            verify(whole.replace("供B)", "供A)", 1))

    def test_name_sharing_without_conflict_and_reuse(self):
        # Here the search bound for a conflict is distinct from the number
        # of ticket IDs. With two AB tickets, each person can take one.
        one, two = num(1), num(2)
        source = f"""
(子 WORD
(出 用 透 共而够 (理) ([界数 : 数] [甲路 : 数路] [乙路 : 数路]) : 然否 :=
  (然合 (数同票 界数 甲路 乙路 数全堆)
        (然反 (数争 甲路 {one} 乙路 {one} 数全堆)))))
(子 APPLY
(出 用 透 供甲 (理) () : (箭 数 然否) := {predicate([0, 1])})
(出 用 透 供乙 (理) () : (箭 数 然否) := {predicate([0, 1])})
{check("一张", f"(共而够 {one} (数取 {one} 供甲) (数取 {one} 供乙))", False)}
{check("两张", f"(共而够 {two} (数取 {two} 供甲) (数取 {two} 供乙))", True)}
{check("专票", f"(共而够 {two} {step(('A', 'B'), 'A')} {step(('A', 'B'), 'B')})", False)})
"""
        renamed = source.replace("供甲", "供西").replace("供乙", "供东").replace("共而够", "共而不争")
        original = verify(source, "两张")
        other = verify(renamed, "两张")
        self.assertEqual(original["root_hex"], other["root_hex"])
        self.assertNotEqual(original["source"]["sha256_hex"], other["source"]["sha256_hex"])
        with self.assertRaisesRegex(RuntimeError, "两张.*TypeMismatch"):
            verify(source.replace(f"(共而够 {two}", f"(共而够 {one}", 1), "两张")


if __name__ == "__main__":
    unittest.main()
