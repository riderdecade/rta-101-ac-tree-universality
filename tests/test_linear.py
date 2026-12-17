"""Executable checks of the flat-scheme Presburger decision procedure."""

import itertools
import unittest

from solver.linear import flat_cover


def _finite_endpoints(start, steps, blocks):
    """Independent enumeration, used only when no step increases total mass."""
    assert all(sum(a) >= sum(b) for a, b in steps)
    reached = {start}
    for word in blocks:
        pending = list(reached)
        while pending:
            state = pending.pop()
            for index in word:
                take, give = steps[index]
                if any(x < t for x, t in zip(state, take)):
                    break
                state = tuple(x - t + p for x, t, p in zip(state, take, give))
            else:
                if state not in reached:
                    reached.add(state)
                    pending.append(state)
    return reached


class FlatCoverTests(unittest.TestCase):
    def test_empty_dimensions_and_schemes(self):
        self.assertTrue(flat_cover((), (), (), (), ()))
        self.assertTrue(flat_cover((), ((),), (), (((), ()),), ((0,), ())))
        self.assertTrue(flat_cover((1,), ((0,),), (1,), (), ((),)))
        self.assertFalse(flat_cover((0,), (), (1,), (), ()))
        self.assertFalse(flat_cover((1,), ((1,),), (1,), (), ()))
        self.assertFalse(flat_cover((1,), (), (0,), (((0,), (1,)),), ((),)))

    def test_zero_effect_and_zero_count(self):
        steps = (((0,), (1,)), ((7,), (7,)), ((9,), (11,)))
        self.assertTrue(flat_cover((0,), ((1,),), (0,), steps, ((2,), (1,), (0,))))
        self.assertFalse(flat_cover((1,), (), (0,), steps, ((1,),)))
        self.assertTrue(flat_cover((0,), (), (0,), steps, ((2,),)))

    def test_overlapping_consumption_and_production(self):
        # A step consuming two and giving back one cannot exhaust the last token.
        down = (((2,), (1,)),)
        self.assertTrue(flat_cover((1,), (), (5,), down, ((0,),)))
        self.assertFalse(flat_cover((0,), (), (5,), down, ((0,),)))
        up = (((2,), (3,)),)
        self.assertFalse(flat_cover((1,), ((1,),), (1,), up, ((0,),)))
        self.assertTrue(flat_cover((2,), ((1,),), (2,), up, ((0,),)))

    def test_word_prefix_and_order_matter(self):
        steps = (((1,), (0,)), ((0,), (2,)))
        self.assertFalse(flat_cover((1,), (), (0,), steps, ((0, 1),)))
        self.assertTrue(flat_cover((0,), ((1,),), (0,), steps, ((1, 0),)))
        self.assertFalse(flat_cover((0,), ((1,),), (0,), steps, ((0,), (1,))))
        self.assertTrue(flat_cover((0,), ((1,),), (0,), steps, ((1,), (0,))))

    def test_projection_and_universal_periods(self):
        steps = (((0,), (2,)), ((0,), (3,)))
        scheme = ((0,), (1,))
        # Every integer >= 2 is 2*x + 3*y, with witnesses depending on the input.
        self.assertTrue(flat_cover((2,), ((1,),), (0,), steps, scheme))
        self.assertFalse(flat_cover((0,), ((1,),), (0,), steps, scheme))
        self.assertTrue(flat_cover((0,), ((2,), (3,), (0,), (2,)), (0,), steps, scheme))
        self.assertFalse(flat_cover((0,), ((2,), (3,)), (0,), steps, ((0,),)))

    def test_target_coefficients_are_independent(self):
        # A single transition increments both coordinates together.
        steps = (((0, 0), (1, 1)),)
        self.assertTrue(flat_cover((1, 1), ((3, 3),), (0, 0), steps, ((0,),)))
        self.assertFalse(flat_cover((0, 0), ((1, 0), (0, 1)), (0, 0), steps, ((0,),)))

    def test_zero_padding_and_large_integers(self):
        generator = (((0,), (1,)),)
        # For target 4*n, the witness x = 4*n needs two extra high digits.
        self.assertTrue(flat_cover((0,), ((4,),), (0,), generator, ((0,),)))
        self.assertTrue(flat_cover((2**170 + 1,), (), (0,), generator, ((0,),)))
        self.assertFalse(flat_cover((2**170 + 1,), (), (0,), (((0,), (2,)),), ((0,),)))

    def test_no_finite_sample_cutoff(self):
        # A limited stock of 100 auxiliary tokens permits exactly 0..100.
        steps = (((0, 1), (1, 0)), ((0, 1), (0, 0)))
        blocks = ((0,), (1,))
        self.assertTrue(flat_cover((100, 0), (), (0, 100), steps, blocks))
        self.assertFalse(flat_cover((0, 0), ((1, 0),), (0, 100), steps, blocks))

    def test_small_finite_nets_against_concrete_closure(self):
        steps = (((1, 0), (0, 1)), ((0, 1), (1, 0)), ((0, 2), (0, 1)))
        words = ((), (0,), (1,), (2,), (0, 2), (2, 1), (1, 0))
        for blocks in itertools.product(words, repeat=2):
            for start in ((2, 1), (0, 3)):
                endpoints = _finite_endpoints(start, steps, blocks)
                for target in itertools.product(range(4), repeat=2):
                    self.assertEqual(flat_cover(target, (), start, steps, blocks),
                                     target in endpoints, (target, start, blocks))

    def test_malformed_input(self):
        for base, periods, start, steps, blocks in (
            ((-1,), (), (0,), (), ()),
            ((0,), ((0, 1),), (0,), (), ()),
            ((0,), (), (0,), (((1,), (0, 0)),), ()),
            ((0,), (), (0,), (((0,), (1,)),), ((-1,),)),
            ((0,), (), (0,), (), ((0,),)),
        ):
            with self.assertRaises(ValueError):
                flat_cover(base, periods, start, steps, blocks)


if __name__ == "__main__":
    unittest.main()
