"""Read the emitted definitions in the native kernel, including edited rules."""
from pathlib import Path
import unittest

if __package__:
    from .collision_native import emit, native
    from .take_replay import WEN
else:
    from collision_native import emit, native
    from take_replay import WEN


class Inputs(unittest.TestCase):
    def test_invalid_inputs(self):
        for n, rules, menus in [
            (4, (), ()), (True, (), ()), (2, (), ((),)), (2, (), ((4,),)),
            (2, (((), ()),), ()), (2, (((0, 1, 2, 3), ()),), ()),
            (2, (((-1,), ()),), ()), (2, (((True,), ()),), ()),
        ]:
            with self.subTest(n=n, rules=rules, menus=menus), self.assertRaises(ValueError):
                emit(n, rules, menus)
        for group in [(), (0,), (0, 0), (2, 1), (0, 3), (-1, 0), (0, True)]:
            with self.subTest(group=group), self.assertRaises(ValueError):
                emit(3, (((1, 2, 4), (group,)),), ())


class Kernel(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not Path(WEN).is_file():
            raise RuntimeError("build wen_m0 to check native terms")

    def read(self, source, names):
        values = native(source, names)["values"]
        return [values[key] for key in names]

    def test_group_and_selected_pair(self):
        # With 5 and 2, only the first and last slots must share a ticket.
        menus = ((7,), (7, 0), (3, 4), (5, 2), (1, 6), (0, 0, 0, 7, 7), (1, 2))
        triple = (((1, 2, 4), ((0, 1, 2),)),)
        pair = (((1, 2, 4), ((0, 2),)),)
        self.assertEqual(self.read(*emit(3, triple, menus)),
                         [False, False, True, True, True, True, False])
        source, names = emit(3, pair, menus)
        self.assertEqual(self.read(source, names),
                         [False, False, True, False, True, True, False])
        edited = source.replace("(数判同 x0 x2)", "(数判同 x0 x1)")
        self.assertEqual(self.read(edited, names),
                         [False, False, False, True, True, True, False])

    def test_alternatives(self):
        # One AB ticket plus any other, or three distinct tickets for B.
        rules = (((3, 0), ((0, 1),)), ((2, 2, 2), ((0, 1), (0, 2), (1, 2))))
        menus = ((3,), (3, 0), (1, 2), (2, 2), (2, 2, 2), (1, 1, 1))
        self.assertEqual(self.read(*emit(2, rules, menus)),
                         [False, True, False, False, True, False])

    def test_empty_disjunction_and_unconstrained_slot(self):
        self.assertEqual(self.read(*emit(1, (), ((0,), (1,)))), [False, False])
        # Reuse the same word outside the generated questions. Even a slot
        # with no requirements still needs a physical ticket.
        source, names = emit(1, (((0,), ()),), ((0,),))
        source += """(子 REUSE-TICKET
(出 用 透 无票 (理) () : 然否 := (分票新字 数零 数全堆))
(出 用 透 有票 (理) () : 然否 := (分票新字 (数继 数零) 数全堆))
)
"""
        self.assertEqual(self.read(source, [*names, "无票", "有票"]), [True, False, True])
