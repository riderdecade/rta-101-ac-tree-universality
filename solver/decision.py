"""Saturate realizable upper bounds, storing witnesses for their minima."""

from itertools import combinations, combinations_with_replacement, count, product

from .containment import find_missing
from .model import Automaton, Profile, outputs, root_outputs

Table = dict[Profile, list]


def _put(table: Table, profile: Profile, term: list) -> bool:
    if any(p <= profile for p in table):
        return False
    for p in tuple(table):
        if profile < p:
            del table[p]
    table[profile] = term
    return True


def _atoms(snapshot: dict[str, Table], exclude: str | None) -> Table:
    choices: Table = {}
    for g, table in snapshot.items():
        if g != exclude:
            for profile, term in table.items():
                _put(choices, profile, term)
    return choices


def _join(f: str, terms: list) -> list:
    while len(terms) > 1:
        pairs = [[f, terms[i], terms[i + 1]] for i in range(0, len(terms) - 1, 2)]
        terms = pairs + (terms[-1:] if len(terms) % 2 else [])
    return terms[0]


def _ac_candidates(a: Automaton, f: str, choices: Table, table: Table):
    tags = tuple(choices)
    # Pairs give exact witnesses. Longer left-associated contractions
    # are only lower bounds: an AC move can cross the chosen brackets.
    lower = set()
    for p, q in combinations_with_replacement(tags, 2):
        r = root_outputs(a, f, (p, q))
        lower.add(r)
        yield r, [f, choices[p], choices[q]]
    todo = list(lower)
    while todo:
        p = todo.pop()
        for q in tags:
            r = root_outputs(a, f, (p, q))
            if r not in lower:
                lower.add(r)
                todo.append(r)
    lower = [r for r in lower if not any(p <= r for p in table)]
    if not lower:
        return
    # A negative answer to the existence of a witness bounded by S rules
    # out every subset of S. Positive answers add an actual term to table.
    ruled_out: list[Profile] = []
    for size in range(len(a.states), -1, -1):
        for names in combinations(a.states, size):
            bound = frozenset(names)
            if any(p <= bound for p in table) or any(bound <= p for p in ruled_out):
                continue
            if not any(p <= bound for p in lower):
                continue
            ids = find_missing(a, f, tags, bound)
            if ids is None:
                ruled_out.append(bound)
            else:
                args = tuple(tags[i] for i in ids)
                r = root_outputs(a, f, args)
                if not r <= bound:
                    raise ArithmeticError("invalid AC witness")
                yield r, _join(f, [choices[t] for t in args])


def _ordinary_candidates(a: Automaton, f: str, choices: Table):
    for args in product(choices, repeat=a.alphabet[f]):
        yield root_outputs(a, f, args), [f, *(choices[t] for t in args)]


def decide(a: Automaton) -> dict:
    """Decide universality. On failure include a concrete rejected term."""
    tables: dict[str, Table] = {f: {} for f in a.alphabet}
    for round_number in count(1):
        snapshot = {f: table.copy() for f, table in tables.items()}
        changed = False
        for f, table in tables.items():
            if f in a.ac:
                candidates = _ac_candidates(a, f, _atoms(snapshot, f), table)
            else:
                candidates = _ordinary_candidates(a, f, _atoms(snapshot, None))
            for profile, term in candidates:
                if profile.isdisjoint(a.final):
                    if outputs(a, term) != profile:
                        raise ArithmeticError("witness re-evaluation failed")
                    return {"universal": False, "rounds": round_number,
                            "witness": term, "outputs": sorted(profile)}
                if _put(table, profile, term):
                    changed = True
        if not changed:
            return {"universal": True, "rounds": round_number}
