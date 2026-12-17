"""Universal coverage of the AC input multisets by runs to forbidden states."""

from itertools import combinations_with_replacement, count, product

from .linear import Step, Vector, flat_cover
from .model import Automaton, Profile, root_outputs


def reverse_net(a: Automaton, f: str, tags: tuple[Profile, ...], bound: Profile):
    """One start place, one place per state, then one per atom profile."""
    idx = {q: i + 1 for i, q in enumerate(a.states)}
    offset = len(idx) + 1
    dim = offset + len(tags)

    def marking(*places):
        m = [0] * dim
        for i in places:
            m[i] += 1
        return tuple(m)

    start = marking(0)
    periods = tuple(marking(offset + i) for i in range(len(tags)))
    steps = [(start, marking(idx[q])) for q in a.states if q not in bound]
    for q in a.states:
        for p in sorted(a.epsilon[q]):
            steps.append((marking(idx[p]), marking(idx[q])))
    for args, options in a.rules[f].items():
        for out in options:
            rhs = (out,) if isinstance(out, str) else out
            steps.append((marking(*(idx[q] for q in rhs)), marking(*(idx[q] for q in args))))
    for tag, period in zip(tags, periods):
        for q in sorted(tag):
            steps.append((marking(idx[q]), period))
    return start, periods, tuple(dict.fromkeys((x, y) for x, y in steps if x != y))


def _schemes(num_steps: int, size: int):
    # Every finite nonempty list of nonempty words appears. Empty factors
    # may be dropped. The empty list cannot cover even a two-token base.
    for word in product(range(num_steps), repeat=size):
        for mask in range(1 << (size - 1)):
            blocks = []
            pos = 0
            for end in range(1, size):
                if mask & (1 << (end - 1)):
                    blocks.append(word[pos:end])
                    pos = end
            yield (*blocks, word[pos:])


def _small_endpoints(start: Vector, steps: tuple[Step, ...], blocks: tuple[Vector, ...]):
    """Filter schemes by the two-token targets, keeping every feasible prefix."""
    seen = {start}
    for word in blocks:
        todo = list(seen)
        while todo:
            m = todo.pop()
            for index in word:
                take, give = steps[index]
                if any(x < y for x, y in zip(m, take)):
                    break
                m = tuple(x - y + z for x, y, z in zip(m, take, give))
                if sum(m) > 2:  # reverse mass never decreases
                    break
            else:
                if m not in seen:
                    seen.add(m)
                    todo.append(m)
    return seen


def linear_missing(a: Automaton, f: str, tags: tuple[Profile, ...], bound: Profile):
    """Return tag indices witnessing output ⊆ bound, or None on full coverage.

    For each pair the targets are its two tokens plus arbitrary tag tokens.
    A positive coverage result must certify every such linear component.
    """
    if not tags:
        return None
    start, periods, steps = reverse_net(a, f, tags, bound)
    indices = range(len(tags))
    pending = {tuple(x + y for x, y in zip(p, q))
               for p, q in combinations_with_replacement(periods, 2)}
    for size in count(1):
        # The negative search uses exact bounded-mass evaluation for one
        # multiset at a time. It needs no general VAS reachability oracle.
        for ids in combinations_with_replacement(indices, size + 1):
            if root_outputs(a, f, tuple(tags[i] for i in ids)) <= bound:
                return ids
        # The positive search is complete by Leroux, Lemma XI.1. See docs.
        for blocks in _schemes(len(steps), size):
            for base in pending.intersection(_small_endpoints(start, steps, blocks)):
                if flat_cover(base, periods, start, steps, blocks):
                    pending.remove(base)
            if not pending:
                return None


def find_missing(a: Automaton, f: str, tags: tuple[Profile, ...], bound: Profile):
    """Try a small inductive certificate before the general two searches."""
    if not tags:
        return None
    if bound == frozenset(a.states) or any(not tag for tag in tags):
        i = next((j for j, tag in enumerate(tags) if not tag), 0)
        return (i, i)
    periods = []
    for tag in tags:
        for k in range(1, 4):
            if tag <= root_outputs(a, f, (tag,) * (k + 1)):
                periods.append(k)
                break
        else:
            return linear_missing(a, f, tags, bound)
    # One occurrence of tag i can simulate itself on k_i+1 copies. Reduce
    # counts > k_i+1 by k_i, keeping total ≥ 2, then lift runs back up.
    for counts in product(*(range(k + 2) for k in periods)):
        if sum(counts) < 2:
            continue
        ids = tuple(i for i, n in enumerate(counts) for _ in range(n))
        if root_outputs(a, f, tuple(tags[i] for i in ids)) <= bound:
            return ids
    return None
