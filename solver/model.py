"""Finite automata and exact evaluation at one ordinary or AC root."""

from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations, product

Profile = frozenset[str]
Word = tuple[str, ...]
Output = str | Word


@dataclass(frozen=True)
class Automaton:
    alphabet: dict[str, int]
    ac: frozenset[str]
    states: tuple[str, ...]
    final: Profile
    # A string output collapses the root. A tuple preserves the symbol.
    rules: dict[str, dict[Word, tuple[Output, ...]]]
    epsilon: dict[str, Profile]


def _names(value, field: str, *, unique: bool = True) -> Word:
    if not isinstance(value, list) or any(not isinstance(x, str) or not x for x in value):
        raise ValueError(f"{field} must be a list of nonempty strings")
    if unique and len(set(value)) != len(value):
        raise ValueError(f"{field} contains duplicates")
    return tuple(value)


def parse(data: dict) -> Automaton:
    """Validate an automaton, keeping state and symbol positions distinct."""
    if not isinstance(data, dict) or set(data) != {"alphabet", "states", "final", "rules", "ac"}:
        raise ValueError("expected exactly alphabet, states, final, rules, ac")
    alphabet = data["alphabet"]
    if not isinstance(alphabet, dict) or any(
        not isinstance(f, str) or not f or type(n) is not int or n < 0
        for f, n in alphabet.items()
    ):
        raise ValueError("alphabet must map nonempty names to nonnegative integer arities")
    states = _names(data["states"], "states")
    if set(states).intersection(alphabet):
        raise ValueError("states must be disjoint from signature symbols")
    ac = frozenset(_names(data["ac"], "ac"))
    if any(alphabet.get(f) != 2 for f in ac):
        raise ValueError("each AC symbol must have arity two")
    final = frozenset(_names(data["final"], "final"))
    if not final.issubset(states):
        raise ValueError("unknown final state")
    if not isinstance(data["rules"], list):
        raise ValueError("rules must be a list")
    eps = {q: set() for q in states}
    indexed = {f: defaultdict(list) for f in alphabet}
    for i, rule in enumerate(data["rules"]):
        if not isinstance(rule, dict):
            raise ValueError(f"rule {i} must be an object")
        if set(rule) == {"epsilon"}:
            pair = _names(rule["epsilon"], f"rule {i}", unique=False)
            if len(pair) != 2 or not set(pair).issubset(states):
                raise ValueError(f"rule {i} needs two states")
            eps[pair[0]].add(pair[1])
            continue
        if set(rule) != {"symbol", "input", "output"}:
            raise ValueError(f"invalid keys in rule {i}")
        f = rule["symbol"]
        if not isinstance(f, str) or f not in alphabet:
            raise ValueError(f"unknown symbol in rule {i}")

        def arguments(value) -> Word:
            args = _names(value, f"rule {i}", unique=False)
            if len(args) != alphabet[f] or not set(args).issubset(states):
                raise ValueError(f"wrong arity or unknown state in rule {i}")
            return tuple(sorted(args)) if f in ac else args

        inputs = arguments(rule["input"])
        out = rule["output"]
        if not isinstance(out, str):
            out = arguments(out)
        elif out not in eps:
            raise ValueError(f"unknown output state in rule {i}")
        indexed[f][inputs].append(out)
    return Automaton(
        dict(alphabet), ac, states, final,
        {f: {lhs: tuple(rhs) for lhs, rhs in table.items()} for f, table in indexed.items()},
        {q: frozenset(values) for q, values in eps.items()},
    )


def epsilon_close(a: Automaton, states) -> Profile:
    reached = set(states)
    todo = list(reached)
    while todo:
        q = todo.pop()
        for p in a.epsilon[q] - reached:
            reached.add(p)
            todo.append(p)
    return frozenset(reached)


def root_outputs(a: Automaton, f: str, children: tuple[Profile, ...]) -> Profile:
    """Evaluate one root on child profiles, using *maximal* atoms at AC roots.

    The initial Cartesian product also covers constants (one empty tuple).
    For AC symbols, allocating all atom outputs first is sound: an allocation
    consumes only its own tag and no state action consumes or creates tags.
    """
    ac = f in a.ac
    rules = a.rules[f]
    seen: set[Word] = set()
    todo: list[Word] = []
    result: set[str] = set()

    def enqueue(word):
        if ac:
            word = tuple(sorted(word))
        if word not in seen:
            seen.add(word)
            todo.append(word)

    for choices in product(*children):
        enqueue(choices)
    while todo:
        word = todo.pop()
        for i, q in enumerate(word):
            for p in a.epsilon[q]:
                enqueue(word[:i] + (p,) + word[i + 1:])
        if not ac:
            for out in rules.get(word, ()):
                if isinstance(out, str):
                    result.add(out)
                else:
                    enqueue(out)
        elif len(word) == 1:
            result.add(word[0])
        else:
            for i, j in combinations(range(len(word)), 2):
                for out in rules.get((word[i], word[j]), ()):
                    rest = word[:i] + word[i + 1:j] + word[j + 1:]
                    enqueue(rest + ((out,) if isinstance(out, str) else out))
    return epsilon_close(a, result)


def outputs(a: Automaton, term: list) -> Profile:
    """Return all reachable states of a ground JSON term, modulo AC."""
    def symbol(node):
        if not isinstance(node, list) or not node or not isinstance(node[0], str):
            raise ValueError("a term must be a nonempty list starting with a symbol")
        if a.alphabet.get(node[0]) != len(node) - 1:
            raise ValueError(f"unknown symbol or wrong arity: {node[0]!r}")
        return node[0]

    # Postorder with an explicit stack. Repeated child occurrences are kept.
    stack = [(term, None)]
    values: list[Profile] = []
    while stack:
        node, arity = stack.pop()
        f = symbol(node)
        if arity is not None:
            args = tuple(values[len(values) - arity:])
            del values[len(values) - arity:]
            values.append(root_outputs(a, f, args))
            continue
        atoms = []
        pending = list(reversed(node[1:]))
        while pending:
            child = pending.pop()
            if f in a.ac and symbol(child) == f:
                pending.extend(reversed(child[1:]))
            else:
                atoms.append(child)
        stack.append((node, len(atoms)))
        stack.extend((child, None) for child in reversed(atoms))
    return values[0]
