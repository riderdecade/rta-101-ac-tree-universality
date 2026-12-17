"""Run from the repository root with python -m solver AUTOMATON.json."""

import argparse
import json
from pathlib import Path

from . import decide, outputs, parse


def _unique(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON key: {key}")
        result[key] = value
    return result


def main():
    parser = argparse.ArgumentParser(description="Decide monotone AC-tree universality.")
    parser.add_argument("automaton", type=Path)
    parser.add_argument("--term", type=Path, help="evaluate a single ground term from JSON")
    args = parser.parse_args()
    try:
        a = parse(json.loads(args.automaton.read_text(encoding="utf-8-sig"),
                             object_pairs_hook=_unique))
        if args.term is None:
            result = decide(a)
        else:
            states = outputs(a, json.loads(args.term.read_text(encoding="utf-8-sig")))
            result = {"accepted": not states.isdisjoint(a.final), "outputs": sorted(states)}
        print(json.dumps(result))
    except (ValueError, OSError) as e:
        parser.error(str(e))


if __name__ == "__main__":
    main()
