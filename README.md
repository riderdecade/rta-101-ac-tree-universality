# Deciding universality for monotone AC-tree automata

[中文](README.zh-CN.md) · [Paper](paper/paper.pdf) · [Proof and code map](docs/algorithm.md) · [Verification](docs/verification.md)

**Result.** Universality is decidable for the full three-rule model in [Hitoshi Ohsaki's RTALooP problem 101, July 2002](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/101.html). Given a finite automaton, the algorithm determines whether **every** finite ground term over its signature rewrites modulo the designated AC equations to **some** final state. A negative answer includes a rejected term.

This repository contains a mathematical proof using a published theorem on vector addition systems (VAS), an executable Python decision procedure, and a Lean 4 formalization. The strongest Lean theorem has **two explicit premises**. The proof of the general VAS lemma and the verification of the fixed-scheme arithmetic checker remain outside that theorem. The manuscript is a proposed solution, with no claim of priority or peer review.

## Try it

From the repository root with Python 3.10 or newer, no packages or external solvers are needed.

```sh
python -m solver examples/relabel.json
python -m solver examples/without-relabel.json
python -m solver examples/regroup.json --term examples/four.term.json
```

```json
{"universal": true, "rounds": 3}
```

```json
{"universal": false, "rounds": 2, "witness": ["f", ["a"], ["a"]], "outputs": []}
```

```json
{"accepted": true, "outputs": ["p"]}
```

The first machine accepts every term by induction. The leaf reduces to $`p`$, and a pair of such states reduces by $`f(p,p)\to f(q,r)\to s\to p`$. Deleting only the relabeling rule makes $`f(a,a)`$ a counterexample. The third command evaluates one term whose written bracketing must be changed. [Input format and additional examples](docs/input.md).

The implementation prioritizes a transparent termination argument. The general search can cost substantial time and memory even for small automata. An interrupted run gives no verdict.

## Problem and contribution

The signature is finite and ranked. Any number of binary symbols may be associative and commutative. The state set $`Q`$ is finite and disjoint from the signature. All three rule forms act inside arbitrary contexts, allowing AC equivalence before and after a step.

```math
f(q_1,\ldots,q_n)\to q,\qquad
f(q_1,\ldots,q_n)\to f(p_1,\ldots,p_n),\qquad
q\to p.
```

[Ohsaki, Talbot, Tison and Roos (2005), Theorem 5](https://doi.org/10.1007/11591191_24) proved that inclusion between two such automata is undecidable. Universality is a separate question. [Hendrix, Ohsaki and Viswanathan (2006), Section 4](https://vmahesh.cs.illinois.edu/papers/rta06.pdf#page=7) used root symbols and exact output sets for the regular AC case and discussed the additional difficulty of pair relabelings.

The key observation here is that rejection requires only an **upper bound** on all possible outputs. A flag $`(f,S)`$ records the existence of a term with root $`f`$ whose entire output set lies in $`S`$. This avoids having to force particular outputs to occur.

1. At an ordinary root, evaluate ordered tuples of child states in a finite graph. At an AC root, flatten the maximal same-symbol region and represent its atoms by tokens. Pair relabelings are genuine two-input, two-output Petri transitions.
2. Reverse the net from a fresh initial choice of **any** state outside $`S`$. All eligible input multisets with at least two atoms form a finite union $`X`$ of linear sets. A flag has a witness exactly when some element of $`X`$ is missing from this reversed reachability set.
3. Apply [Leroux (2013), Lemma XI.1](https://hal.science/hal-00780462v2/document#page=10) to each covered linear component. It supplies finite lists of words whose repetitions cover that component. In parallel with counterexample search, the solver enumerates these lists and checks all target coefficients by finite automata. This uses the inclusion direction confirmed in [Guttenberg, Raskin and Esparza (2023), Section 1](https://doi.org/10.4230/LIPIcs.CONCUR.2023.6).
4. Saturate the finite set of flags. A flag disjoint from the final states witnesses rejection. The fixed point decides the original universal quantifier.

The [paper](paper/paper.pdf) gives the two simulation directions, termination and correctness. The [implementation note](docs/algorithm.md) covers pruning, the Petri-to-VAS correspondence and the binary arithmetic checker.

## Reproduce the checks

```sh
python -m unittest discover -s tests -v
python scripts/verify.py --cache
```

The second command also needs Git and Lean via elan. It fetches the pinned Mathlib cache, runs `lake build` and re-executes [the kernel audit](RTA101/Audit.lean). Omit `--cache` for an existing build.

| Result | Scope |
| --- | --- |
| [`universalBySearch_correct`](RTA101/TwoSearches.lean) | Two searches and saturation, assuming `LinearSubsetFlat` and `SchemeTestCorrect check` |
| [`universalViaLinearVAS_correct`](RTA101/LinearContainmentReduction.lean) | Reduction to a correct generic single-linear-set VAS inclusion test |
| [`nonuniversality_iff_search`](RTA101/NonuniversalitySearch.lean) | Unconditional equivalence between rejection and a successful finite trial |
| [`withRelabel_universal` and `withoutRelabel_rejects`](RTA101/RelabelExample.lean) | Unconditional proofs of the first two examples in the source semantics |

The Python implementation is separate from the Lean code. The [verification note](docs/verification.md) lists the exact remaining obligations. No universal cutoff is inferred from bounded tests.

## Reuse

Code and repository documentation are licensed under [Apache-2.0](LICENSE). The [paper and its LaTeX source](paper/PAPER_LICENSE.md) are licensed under CC BY 4.0. See [CITATION.cff](CITATION.cff) for software citation metadata and [CONTRIBUTING.md](CONTRIBUTING.md) for review instructions.
