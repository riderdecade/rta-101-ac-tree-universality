# Universality of monotone AC-tree automata

[中文](README.zh-CN.md) · [Paper](paper/paper.pdf) · [Lean theorem](RTA101/Decision.lean) · [Proof of the grid theorem](docs/grid-cover.md) · [Reproduce the proof](docs/verification.md)

**Universality is decidable.** Given a finite monotone AC-tree automaton, we can determine whether **every finite ground term** over its signature can reach **some final state**. The result covers all three transition forms in [Hitoshi Ohsaki’s RTALooP problem 101](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/101.html), including pair relabelings.

The [Lean 4 decision procedure](RTA101/Decision.lean) takes one automaton as input. Its correctness theorem has no additional hypotheses.

```lean
theorem decideUniversal_correct (A : SourceAutomaton) :
    decideUniversal A = true ↔
      ∀ t : GroundTerm A.signature, AcceptsModuloAC A t
```

## The question

A signature has finitely many symbols of fixed arities. Any number of its binary symbols may obey associativity and commutativity (AC). The states $`Q`$ are disjoint from the signature. Rules act inside arbitrary contexts, with AC equivalence allowed before and after each application.

```math
f(q_1,\ldots,q_n)\to q,\qquad
f(q_1,\ldots,q_n)\to f(p_1,\ldots,p_n),\qquad
q\to p.
```

A ground input contains no states. Acceptance requires a finite computation to a state in $`F\subseteq Q`$. Each term may use a different computation. See the [source semantics](RTA101/SourceSyntax.lean) and the [theorem with the rewriting quantifiers expanded](RTA101/Decision.lean).

The other question in problem 101 asks about language inclusion between **two** automata. [Ohsaki, Talbot, Tison and Roos, Theorem 5 (2005)](https://doi.org/10.1007/11591191_24) proved that problem undecidable. [Hendrix, Ohsaki and Viswanathan, Section 4 (2006)](https://vmahesh.cs.illinois.edu/papers/rta06.pdf#page=7) used root symbols and exact output sets for the regular AC case and discussed the difficulty of pair relabeling.

## Why the algorithm terminates

For a term $`t`$, let $`O(t)`$ contain all states reachable from it. Rejection requires only an **upper bound** on these outputs. A flag $`(f,S)`$ says that some term rooted at $`f`$ satisfies $`O(t)\subseteq S`$. A flag with $`S\cap F=\varnothing`$ witnesses nonuniversality.

1. **Evaluate a root.** Ordinary symbols use a finite graph of ordered state tuples. At an AC root, flatten the maximal region of the same symbol. Its remaining subterms become atoms. A Petri net tracks these occurrences and implements pair relabeling by consuming and producing two tokens.
2. **Test every size.** Reverse the net from a fresh choice of any state outside $`S`$. Eligible atom multisets of size at least two form a finite union of linear sets. A missing point in the reverse reachable set gives an input that avoids every forbidden state at once.
3. **Search for either outcome.** One search enumerates missing points. The other tests finite lists of transition words whose repetitions cover entire linear components. The grid theorem proves such a list exists for every covered component. A binary automaton checks all natural coefficients of a fixed list.
4. **Saturate.** There are at most $`|\Sigma|2^{|Q|}`$ flags. The iteration stops when it adds no new flag.

The [paper](paper/paper.pdf) gives the reduction and relates the coverage step to [Leroux’s subreachability lemma (2013)](https://doi.org/10.1109/LICS.2013.7). The [grid proof](docs/grid-cover.md) derives the required single-linear-set case directly from a covering theorem for well quasi-orders.

| Part of the proof | Lean entry point |
| --- | --- |
| Root semantics and rejection | [`SourceFlagTrue`](RTA101/FlagSemantics.lean) |
| Finite grid cover and VAS word schemes | [`gridCover` and `linearSubsetFlat_proved`](RTA101/GridCover.lean) |
| Arithmetic for a fixed scheme | [`fixedSchemeTest_correct`](RTA101/ArithmeticDecision.lean) |
| Search and termination | [`stopTrial_exists`](RTA101/TwoSearches.lean) |
| Both verdicts on the original model | [`decideUniversal_correct` and `decideUniversal_false_iff`](RTA101/Decision.lean) |

## Try a rule that changes the answer

Use Python 3.10 or newer at the repository root. The solver uses only the standard library.

```sh
python -m solver examples/relabel.json
```

```json
{"universal": true, "rounds": 3}
```

In this example $`p`$ is the only final state. A leaf reduces to $`p`$, and every pair reduces by $`f(p,p)\to f(q,r)\to s\to p`$. Induction on the input tree establishes universality. Delete the first step of that chain and the two-leaf tree is rejected.

```sh
python -m solver examples/without-relabel.json
```

```json
{"universal": false, "rounds": 2, "witness": ["f", ["a"], ["a"]], "outputs": []}
```

See the [Lean proofs of both examples](RTA101/RelabelExample.lean), [JSON input format](docs/input.md) and [implementation notes](docs/algorithm.md). The Python solver returns concrete counterexamples and is implemented separately from Lean. The general search can require substantial time and memory.

## Verify locally

With Git, Python and Lean via elan installed, run

```sh
python scripts/verify.py --cache
```

This runs the Python tests, builds with the pinned Lean and Mathlib versions, prints the axiom dependencies and replays the audited declarations in an empty Lean kernel environment. See [verification details](docs/verification.md) for the individual commands.

## Reuse

[Apache-2.0](LICENSE) covers the code and repository documentation. [CC BY 4.0](paper/PAPER_LICENSE.md) covers the [manuscript source](paper/paper.tex) and PDF. See [CITATION.cff](CITATION.cff) and [CONTRIBUTING.md](CONTRIBUTING.md).
