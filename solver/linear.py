"""Decide coverage of a linear set by one flat Petri firing scheme.

For each block, a nonnegative integer x counts its repetitions. The marking
before the block is affine in earlier counts. Each coordinate of the guard
for x > 0 need only be tested on the first or last iteration, since it is
affine in the iteration number. The final marking must equal base + sum(n*p).
This gives linear equalities and guarded inequalities over natural numbers.

Read all counts in binary, least significant digit first. For a row with
constant c and coefficients a, the automaton starts with carry c. On digits
b its new carry is floor((carry + a.b)/2). For equalities, odd numerators
are forbidden. After k digits the carry is the row evaluated on the low
k bits divided by 2**k, rounded down for inequalities. Hence testing zero
or nonnegativity at the end is exact, including for negative coefficients.
A bit mask records which guarded counts are positive.

Guess the repetition digits existentially. After the target coefficient
digits end, accept whenever *some* finite continuation on zero target digits
accepts: a run can require more bits than the target. Determinize the
projected automaton on demand and check every reachable subset for acceptance,
including the empty input. This decides coverage for every tuple of n's.

Each row carry stays bounded in absolute value by max(abs(c), sum(abs(a))).
Masks, carry tuples, zero-digit searches and the subset search are therefore
finite. Python integers are exact. No resource cutoff is used as an answer.
"""

from __future__ import annotations

from functools import cache

Vector = tuple[int, ...]
Step = tuple[Vector, Vector]
State = tuple[Vector, Vector, int]  # equality carries, guard carries, positive counts


def _summaries(start: Vector, steps: tuple[Step, ...], blocks: tuple[Vector, ...]):
    """Compute each word's minimum input and net effect, in firing order."""
    zero = (0,) * len(start)
    result = []
    for word in blocks:
        need = delta = zero
        for index in word:
            if type(index) is not int or not 0 <= index < len(steps):
                raise ValueError("invalid transition index")
            take, give = steps[index]
            # The consumed tokens must exist *before* the production.
            need = tuple(max(r, t - d) for r, t, d in zip(need, take, delta))
            delta = tuple(d + g - t for d, g, t in zip(delta, give, take))
        # At a star we can skip a zero-effect word. Two adjacent identical
        # partial translations give the same star as a single copy.
        if delta != zero and (not result or result[-1] != (need, delta)):
            result.append((need, delta))
    return result


def _parity(values: Vector) -> int:
    return sum((v & 1) << i for i, v in enumerate(values))


def _digit_solver(effects: tuple[Vector, ...]):
    """Eliminate equality parities over F2 once, retaining all free choices."""
    pivots: dict[int, tuple[int, int]] = {}
    kernel = []
    for j, effect in enumerate(effects):
        col, mask = _parity(effect), 1 << j
        while col:
            pivot = col.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = col, mask
                break
            row, witness = pivots[pivot]
            col ^= row
            mask ^= witness
        else:
            # Each dependency has a distinct newest variable as its pivot.
            kernel.append(mask)

    def solutions(rhs: int):
        mask = 0
        while rhs:
            pivot = rhs.bit_length() - 1
            if pivot not in pivots:
                return
            row, witness = pivots[pivot]
            rhs ^= row
            mask ^= witness
        yield mask
        # Walk the affine space in Gray-code order.
        for i in range(1, 1 << len(kernel)):
            mask ^= kernel[(i & -i).bit_length() - 1]
            yield mask

    return solutions


def _target_digits(periods: tuple[Vector, ...], zero: Vector):
    """Collapse target digit tuples with the same contribution to all rows."""
    sums = {zero}
    for p in periods:
        sums |= {tuple(a + b for a, b in zip(v, p)) for v in sums}
    return sums


def flat_cover(
    base: tuple[int, ...],
    periods: tuple[tuple[int, ...], ...],
    start: tuple[int, ...],
    steps: tuple[tuple[tuple[int, ...], tuple[int, ...]], ...],
    blocks: tuple[tuple[int, ...], ...],
) -> bool:
    """Does word_1* ... word_m* reach every base + sum(n_i * periods[i])?

    Each step is (consume, produce); words contain zero-based step indices.
    Coordinates and coefficients are natural numbers, including zero.
    Empty words, empty schemes and dimension zero have their usual meanings.
    A malformed vector or out-of-range index raises ValueError.
    """
    dim = len(start)
    for v in (start, base, *periods, *(v for pair in steps for v in pair)):
        if len(v) != dim or any(type(x) is not int or x < 0 for x in v):
            raise ValueError("expected natural-number vectors of the same dimension")
    if any(len(pair) != 2 for pair in steps):
        raise ValueError("expected (consume, produce) pairs")
    zero = (0,) * dim
    periods = tuple(dict.fromkeys(p for p in periods if p != zero))
    words = _summaries(start, steps, blocks)
    if not words:
        return not periods and base == start

    effects = tuple(delta for _, delta in words)
    # The j-th block with nonzero count x_j needs
    # start + sum_{k<j} x_k*delta_k + (x_j-1)*min(0,delta_j) >= need_j.
    guard_constants = []
    guard_columns = [[] for _ in words]
    owners = []
    guarded = 0
    for j, (need, delta) in enumerate(words):
        for i, required in enumerate(need):
            tail = min(0, delta[i])
            if required == 0 and tail == 0:
                continue  # the previous marking is already nonnegative
            if (required + tail <= base[i]
                    and delta[i] <= 0 and all(d[i] <= 0 for d in effects[j + 1:])):
                continue  # the final marking bounds the post-block marking below
            if tail == 0 and required <= start[i] and all(d[i] >= 0 for d in effects[:j]):
                continue  # no previous block can have reduced this coordinate
            guard_constants.append(start[i] - required - tail)
            owners.append(1 << j)
            guarded |= 1 << j
            for k, d in enumerate(effects):
                guard_columns[k].append(d[i] if k < j else tail if k == j else 0)

    solve = _digit_solver(effects)

    @cache
    def contribution(mask: int) -> tuple[Vector, Vector]:
        ends = [0] * dim
        guards = [0] * len(owners)
        while mask:
            j = (mask & -mask).bit_length() - 1
            mask &= mask - 1
            for i, x in enumerate(effects[j]):
                ends[i] += x
            for i, x in enumerate(guard_columns[j]):
                guards[i] += x
        return tuple(ends), tuple(guards)

    @cache
    def advance(state: State, digit: Vector) -> frozenset[State]:
        ends, guards, positive = state
        shifted = tuple(x - d for x, d in zip(ends, digit))
        out = set()
        for bits in solve(_parity(shifted)):
            add_ends, add_guards = contribution(bits)
            out.add((
                tuple((c + a) // 2 for c, a in zip(shifted, add_ends)),
                tuple((c + a) // 2 for c, a in zip(guards, add_guards)),
                positive | (bits & guarded),
            ))
        return frozenset(out)

    good: set[State] = set()
    dead: set[State] = set()

    def accepts(states: frozenset[State]) -> bool:
        # Search the finite zero-digit graph. A failed search certifies
        # every visited state dead. On success only its witness path is good.
        parent: dict[State, State | None] = {s: None for s in states if s not in dead}
        stack = list(parent)
        while stack:
            s = stack.pop()
            end, checks, used = s
            if s in good or (end == zero and all(
                c >= 0 or not (used & owner) for c, owner in zip(checks, owners)
            )):
                while s is not None:
                    good.add(s)
                    s = parent[s]
                return True
            for nxt in advance(s, zero):
                if nxt not in parent and nxt not in dead:
                    parent[nxt] = s
                    stack.append(nxt)
        dead.update(parent)
        return False

    initial = frozenset({(
        tuple(s - b for s, b in zip(start, base)), tuple(guard_constants), 0,
    )})
    if not accepts(initial):
        return False
    if not periods:
        return True
    alphabet = _target_digits(periods, zero)
    todo = [initial]
    seen = {initial}
    while todo:
        states = todo.pop()
        for digit in alphabet:
            nxt = frozenset(t for s in states for t in advance(s, digit))
            if nxt not in seen:
                if not accepts(nxt):
                    return False
                seen.add(nxt)
                todo.append(nxt)
    return True
