"""End-to-end inputs and the complete fallback, including infinite covers."""

import json
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

from solver import decide, outputs, parse
from solver.containment import find_missing, linear_missing, reverse_net
from solver.linear import flat_cover

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples"


def load(name):
    return json.loads((EXAMPLES / (name + ".json")).read_text(encoding="utf-8"))


class DecisionTests(unittest.TestCase):
    def test_four_atoms(self):
        # The supplied left bracketing gets stuck unless we can regroup.
        for name, expected in (("regroup", True), ("missing-four", False)):
            a = parse(load(name))
            self.assertEqual(outputs(a, load("four.term")), {"p"} if expected else set())
            result = decide(a)
            self.assertIs(result["universal"], expected)
            if not expected:
                self.assertEqual(str(result["witness"]).count("'a'"), 4)
                self.assertFalse(outputs(a, result["witness"]))

    def test_general_coverage_uses_the_infinite_checker(self):
        # Reverse p -> s -> qr -> pp can branch indefinitely, and p -> tag
        # terminates a branch. Run the complete procedure without shortcuts.
        a = parse(load("relabel"))
        tags = (frozenset("p"),)
        bound = frozenset("qrs")
        start, periods, steps = reverse_net(a, "f", tags, bound)
        self.assertEqual(sum(start), 1)
        self.assertEqual(sum(periods[0]), 1)
        self.assertTrue(all(sum(x) <= sum(y) for x, y in steps))
        with patch("solver.containment.flat_cover", wraps=flat_cover) as cover:
            self.assertIsNone(linear_missing(a, "f", tags, bound))
            self.assertTrue(cover.called)

    def test_general_negative_search(self):
        a = parse(load("missing-four"))
        tags = (frozenset("p"),)
        self.assertEqual(linear_missing(a, "f", tags, frozenset()), (0, 0, 0, 0))
        self.assertIsNone(linear_missing(a, "f", (), frozenset()))
        self.assertEqual(find_missing(a, "f", (frozenset(),), frozenset()), (0, 0))

    def test_mixed_and_repeated_pairs(self):
        data = load("relabel")
        data["rules"] = [
            {"symbol": "f", "input": [p, p], "output": p} for p in ("p", "q")
        ]
        a = parse(data)
        tags = (frozenset("p"), frozenset("q"))
        self.assertEqual(find_missing(a, "f", tags, frozenset()), (0, 1))
        self.assertEqual(linear_missing(a, "f", tags, frozenset()), (0, 1))
        data["rules"].append({"symbol": "f", "input": ["q", "p"], "output": "p"})
        self.assertIsNone(find_missing(parse(data), "f", tags, frozenset()))

    def test_invalid_inputs(self):
        for key, value in (("ac", ["a"]), ("final", ["z"]), ("states", ["a"]),
                           ("alphabet", {"a": False}), ("rules", [{"epsilon": ["p"]}]),
                           ("rules", [{"symbol": "f", "input": ["p"], "output": "p"}])):
            with self.assertRaises(ValueError):
                parse({**load("relabel"), key: value})
        for term in (["a", ["a"]], [], ["p"], ["f", ["a"]]):
            with self.assertRaises(ValueError):
                outputs(parse(load("relabel")), term)

    def test_cli(self):
        def run(*args):
            return subprocess.run([sys.executable, "-m", "solver", *args], cwd=ROOT,
                                  capture_output=True, text=True)

        result = run("examples/without-relabel.json")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout)["witness"], ["f", ["a"], ["a"]])
        term = run("examples/regroup.json", "--term", "examples/four.term.json")
        self.assertEqual(json.loads(term.stdout), {"accepted": True, "outputs": ["p"]})
        self.assertNotEqual(run("examples/four.term.json").returncode, 0)


if __name__ == "__main__":
    unittest.main()
