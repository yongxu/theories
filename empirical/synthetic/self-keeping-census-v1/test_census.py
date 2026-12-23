"""Hand-worked cases, and a plain dictionary simulation that shares none of the row arithmetic."""
import random
import unittest

import census as c

FIRE = ((c.LEFT | c.FOOD, c.HERE_BIT | c.FOOD), (0,))  # a part here or on the left, and food here


def plain(world, state, steps):
    """The same laws on sets of places."""
    rows = [{i for i in range(r.bit_length()) if r >> i & 1} for r in state]
    for _ in range(steps):
        a, off = rows[0], set().union(*rows[1:])
        near = {x + d for x in a for d in (-1, 0, 1)}

        def ok(x, need):
            return ((not need & 1 or x - 1 in a) and (not need & 2 or x in a) and (not need & 4 or x + 1 in a)
                    and (not need & 8 or ((x not in off) if world.eating else (x in off))))
        made = {x for x in near if any(ok(x, n) for n in world.needs)}
        eaten = {x for x in near if any(x + d in a for d in world.reach)}
        rows = [made, eaten] + rows[1:-1]
    low = min(set().union(*rows), default=0)
    return tuple(sum(1 << x - low for x in r) for r in rows)


class Census(unittest.TestCase):
    def test_number_of_rules(self):
        rules = c.making_rules()
        self.assertEqual(len(rules), 148)
        self.assertEqual(sum(any(n & c.FOOD for n in r) for r in rules) * 7, 903)

    def test_fire(self):
        world = c.World(*FIRE)
        pair = world.follow((1, 0))
        self.assertEqual(pair, ((((6, 3)),), 1))
        for n in range(1, 9):
            self.assertEqual(world.follow(((1 << n) - 1, 0)), pair)
        tally = c.probes(world, pair)
        self.assertTrue(c.always(tally["widened"]) and c.always(tally["worn"]))
        self.assertFalse(c.lasts_unfed(world, pair))

    def test_damage_can_make_a_second_one(self):
        world = c.World((9, 10, 12), (0,))  # both sides: a worn front sends one off the other way
        front = ((6, 3),)
        self.assertEqual(world.follow((6, 3))[0], front)
        self.assertEqual(world.follow((4, 2)), "wide")

    def test_helping_block_keeps_any_width(self):
        world = c.World((3, 5, 6), ())  # on if two of the nearest three are on
        for n in range(2, 7):
            self.assertEqual(world.follow(((1 << n) - 1, 0)), ((((1 << n) - 1, 0),), 0))
        self.assertEqual(world.follow((0b110111, 0)), (((0b111111, 0),), 0))

    def test_against_sets(self):
        rng = random.Random(1)
        rules, reaches = c.making_rules(), c.reaches()
        for _ in range(1500):
            eating = rng.random() < 0.7
            refill = rng.choice((1, 2, 3)) if eating else 1
            world = c.World(rng.choice(rules), rng.choice(reaches), eating, refill)
            state = tuple(rng.getrandbits(5) for _ in range(refill + 1))
            steps = rng.randrange(1, 9)
            row = state
            for _ in range(steps):
                row = c.settle(world.step(row))[0]
            self.assertEqual(row, plain(world, state, steps))

    def test_pieces(self):
        rows = [0b1100000110 | 1 << 31, 0b0110000011]
        self.assertEqual(sorted(c.pieces(rows, 32)), sorted([(6 << 1 | 1, 3 << 1), (6, 3)]))
        self.assertIsNone(c.pieces([(1 << 32) - 1, 0], 32))
        self.assertTrue(c.in_one_piece((0b101, 0)))
        self.assertFalse(c.in_one_piece((0b1001, 0)))

    def test_bodies_side_by_side(self):
        self.assertEqual(c.bodies((0b1100110, 0b0110011), {(6, 3)}), 2)
        self.assertIsNone(c.bodies((0b1110, 0b0111), {(6, 3)}))

    def test_soup_of_fire(self):
        world = c.World(*FIRE)
        self.assertEqual(c.soup(world, [world.follow((1, 0))], random.Random(3)), "several_own")

    def test_resting_body_that_heals_without_opposition(self):
        """Any place with two of the places at -3, -2, 0, 2, 3 filled: {0, 2, 3, 5} heals each single loss."""
        def step(a):
            return {x for x in range(-9, 15) if sum(x + d in a for d in (-3, -2, 0, 2, 3)) >= 2}
        body = {0, 2, 3, 5}
        self.assertEqual(step(body), body)
        for x in body:
            self.assertEqual(step(body - {x}), body)


if __name__ == "__main__":
    unittest.main()
