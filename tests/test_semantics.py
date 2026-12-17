"""Compare the solver with a direct exploration of mixed term rewriting.

Ground inputs are small. For each input we explore the full reachable graph,
including intermediate AC rearrangements, with no bound on rewrite length.
The oracle does not use the solver's atom profiles, flattening, or Petri nets.
"""

import itertools
import unittest
from collections import deque

from solver import decide, outputs, parse


def _ground(data, term):
    """Store function nodes as tuples and reserve bare strings for states."""
    if not isinstance(term, list) or not term:
        raise ValueError("expected a ground term in list form")
    symbol, *args = term
    if len(args) != data["alphabet"][symbol]:
        raise ValueError(f"wrong arity in ground input {term!r}")
    return (symbol, *(_ground(data, arg) for arg in args))


def _neighbors(data, term):
    """One AC equation in either direction or one rule at any position."""
    if isinstance(term, str):
        for rule in data["rules"]:
            if "epsilon" in rule and rule["epsilon"][0] == term:
                yield rule["epsilon"][1]
        return

    symbol, *args = term
    if symbol in data["ac"]:
        left, right = args
        yield (symbol, right, left)
        if isinstance(left, tuple) and left[0] == symbol:
            yield (symbol, left[1], (symbol, left[2], right))
        if isinstance(right, tuple) and right[0] == symbol:
            yield (symbol, (symbol, left, right[1]), right[2])

    for rule in data["rules"]:
        if rule.get("symbol") == symbol and rule["input"] == args:
            out = rule["output"]
            yield (symbol, *out) if isinstance(out, list) else out

    for i, arg in enumerate(args):
        for child in _neighbors(data, arg):
            yield (symbol, *args[:i], child, *args[i + 1:])


def _reference(data, term):
    # No operation increases the number of nodes. AC alone cannot turn a
    # non-state into a state, so explicit AC edges give exactly the same
    # state outcomes as AC equivalence before and after each rule.
    initial = _ground(data, term)
    seen = {initial}
    pending = deque([initial])
    while pending:
        node = pending.popleft()
        for nxt in _neighbors(data, node):
            if nxt not in seen:
                pending.append(nxt)
                seen.add(nxt)
    return frozenset(x for x in seen if isinstance(x, str))


def _four_states(relabel):
    rules = [
        {"symbol": "a", "input": [], "output": "p"},
        {"symbol": "f", "input": ["q", "r"], "output": "s"},
        {"epsilon": ["s", "p"]},
    ]
    if relabel:
        rules.append({"symbol": "f", "input": ["p", "p"], "output": ["q", "r"]})
    return {
        "alphabet": {"a": 0, "f": 2},
        "ac": ["f"],
        "states": ["p", "q", "r", "s"],
        "final": ["p"],
        "rules": rules,
    }


class SourceSemanticsTests(unittest.TestCase):
    def test_relabel_changes_universality(self):
        pair = ["f", ["a"], ["a"]]
        for relabel in (False, True):
            with self.subTest(relabel=relabel):
                data = _four_states(relabel)
                machine = parse(data)
                expected = frozenset({"s", "p"}) if relabel else frozenset()
                self.assertEqual(_reference(data, pair), expected)
                self.assertEqual(outputs(machine, pair), expected)
                result = decide(machine)
                self.assertIs(result["universal"], relabel)
                if not relabel:
                    witness = result["witness"]
                    self.assertTrue(_reference(data, witness).isdisjoint(data["final"]))

    def test_regrouping_before_collapse(self):
        data = {
            "alphabet": {"a": 0, "b": 0, "c": 0, "f": 2, "h": 2},
            "ac": ["f", "h"],
            "states": ["p", "q", "r", "s"],
            "final": ["p"],
            "rules": [
                {"symbol": "a", "input": [], "output": "p"},
                {"symbol": "b", "input": [], "output": "q"},
                {"symbol": "c", "input": [], "output": "r"},
                {"symbol": "f", "input": ["q", "r"], "output": "s"},
                {"symbol": "f", "input": ["p", "s"], "output": "p"},
            ],
        }
        machine = parse(data)
        # f(a,b) has no output by itself. At the outer f, b can be paired
        # with c. A different AC symbol h forms a genuine boundary.
        for term, expected in [
            (["f", ["a"], ["b"]], set()),
            (["f", ["f", ["a"], ["b"]], ["c"]], {"p"}),
            (["f", ["h", ["a"], ["b"]], ["c"]], set()),
        ]:
            with self.subTest(term=term):
                self.assertEqual(_reference(data, term), expected)
                self.assertEqual(outputs(machine, term), expected)

    def test_pair_results_alone_do_not_decide_three_atoms(self):
        # Both machines accept a and f(a,a). Collapsing p,p to q leaves
        # q,p stuck on a triple, so a left fold cannot certify universality.
        # Only the second machine can reduce p,p,p to r,r,p to r,q and
        # then to p or q. Replacing any one p by three copies of p thus
        # preserves a successful run, covering both parities from 1 and 2.
        data = {
            "alphabet": {"a": 0, "f": 2},
            "ac": ["f"],
            "states": ["p", "q", "r"],
            "final": ["p", "q"],
            "rules": [
                {"symbol": "a", "input": [], "output": "p"},
                {"symbol": "f", "input": ["p", "p"], "output": "q"},
                {"symbol": "f", "input": ["p", "r"], "output": "q"},
                {"symbol": "f", "input": ["q", "r"], "output": "p"},
                {"symbol": "f", "input": ["q", "r"], "output": "q"},
            ],
        }
        pair = ["f", ["a"], ["a"]]
        triple = ["f", pair, ["a"]]
        for enabled in (False, True):
            if enabled:
                data["rules"].append({"symbol": "f", "input": ["p", "p"], "output": ["r", "r"]})
            machine = parse(data)
            self.assertEqual(_reference(data, pair), {"q"})
            self.assertEqual(_reference(data, triple), {"p", "q"} if enabled else set())
            self.assertEqual(outputs(machine, triple), _reference(data, triple))
            result = decide(machine)
            self.assertIs(result["universal"], enabled)
            if not enabled:
                self.assertTrue(_reference(data, result["witness"]).isdisjoint(data["final"]))

    def test_all_ordered_binary_trees_through_three_leaves(self):
        # Two independent occurrences of a can become different states.
        # Epsilon and relabel cycles can appear deep inside ordinary nodes.
        data = {
            "alphabet": {"a": 0, "b": 0, "f": 2, "g": 2, "h": 2},
            "ac": ["f", "h"],
            "states": ["p", "q", "r", "s"],
            "final": ["q"],
            "rules": [
                {"symbol": "a", "input": [], "output": "p"},
                {"symbol": "a", "input": [], "output": "q"},
                {"symbol": "b", "input": [], "output": "s"},
                {"epsilon": ["s", "r"]},
                {"epsilon": ["r", "s"]},
                {"symbol": "g", "input": ["p", "r"], "output": ["q", "p"]},
                {"symbol": "g", "input": ["q", "p"], "output": "r"},
                {"symbol": "h", "input": ["q", "s"], "output": "q"},
                {"symbol": "f", "input": ["q", "p"], "output": "s"},
                {"symbol": "f", "input": ["s", "s"], "output": ["r", "p"]},
                {"symbol": "f", "input": ["r", "p"], "output": ["s", "s"]},
                {"symbol": "f", "input": ["r", "p"], "output": "q"},
            ],
        }
        machine = parse(data)
        symbols = ["f", "g", "h"]
        leaves = [["a"], ["b"]]
        pairs = [[op, x, y] for op, x, y in itertools.product(symbols, leaves, leaves)]
        terms = leaves + pairs
        for op, pair, leaf in itertools.product(symbols, pairs, leaves):
            terms.extend([[op, pair, leaf], [op, leaf, pair]])
        self.assertEqual(len(terms), 158)
        for term in terms:
            with self.subTest(term=term):
                self.assertEqual(outputs(machine, term), _reference(data, term))

    def test_ordinary_unary_nesting(self):
        data = {
            "alphabet": {"a": 0, "u": 1},
            "ac": [],
            "states": ["p", "q"],
            "final": ["p"],
            "rules": [
                {"symbol": "a", "input": [], "output": "p"},
                {"symbol": "u", "input": ["p"], "output": ["q"]},
                {"symbol": "u", "input": ["q"], "output": "p"},
            ],
        }
        machine = parse(data)
        self.assertIs(decide(machine)["universal"], True)
        term = ["a"]
        for _ in range(5):
            self.assertEqual(outputs(machine, term), _reference(data, term))
            term = ["u", term]

    def test_ordinary_arguments_remain_ordered(self):
        data = {
            "alphabet": {"a": 0, "b": 0, "c": 0, "g": 3},
            "ac": [],
            "states": ["p", "q", "r"],
            "final": ["r"],
            "rules": [
                {"symbol": "a", "input": [], "output": "p"},
                {"symbol": "b", "input": [], "output": "q"},
                {"symbol": "c", "input": [], "output": "r"},
                {"symbol": "g", "input": ["p", "q", "r"], "output": ["r", "r", "p"]},
                {"symbol": "g", "input": ["r", "r", "p"], "output": "r"},
            ],
        }
        machine = parse(data)
        for order in itertools.permutations("abc"):
            term = ["g", *([x] for x in order)]
            expected = {"r"} if order == ("a", "b", "c") else set()
            self.assertEqual(_reference(data, term), expected)
            self.assertEqual(outputs(machine, term), expected)

    def test_ground_universe_can_be_empty(self):
        data = {
            "alphabet": {"f": 2},
            "ac": ["f"],
            "states": [],
            "final": [],
            "rules": [],
        }
        self.assertIs(decide(parse(data))["universal"], True)
        data["alphabet"]["a"] = 0
        result = decide(parse(data))
        self.assertIs(result["universal"], False)
        self.assertEqual(_reference(data, result["witness"]), frozenset())


if __name__ == "__main__":
    unittest.main()
