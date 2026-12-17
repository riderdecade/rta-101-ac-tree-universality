# Verification record and remaining proof obligations

[Overview](../README.md) · [中文](../README.zh-CN.md) · [Algorithm](algorithm.md)

## Reproduce locally

Use Python 3.10+, Git, and Lean through elan. The toolchain is [Lean 4.36.0](../lean-toolchain). [lakefile.toml](../lakefile.toml) pins Mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and [lake-manifest.json](../lake-manifest.json) locks its dependencies. No sibling project is needed.

```sh
python scripts/verify.py --cache
```

On a machine with a populated cache, omit `--cache`. The verifier sets `LEAN_NUM_THREADS` to 2 unless already set. The equivalent individual checks, apart from the source scan and the final report checks, are

```sh
python -m unittest discover -s tests -v
lake exe cache get
lake build
lake env lean RTA101/Audit.lean
```

The final command executes the audit even on a cached build. The recorded local run passed 23 Python tests and produced

```text
'RTA101.universalBySearch_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'RTA101.universalViaLinearVAS_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'RTA101.nonuniversality_iff_search' depends on axioms: [propext, Classical.choice, Quot.sound]
RTA101_KERNEL_REPLAY_SUCCESS roots=18 constants=10500
```

Counts may change with the proof or dependency versions. The pinned build emits style, deprecation and module-system warnings. [The audit](../RTA101/Audit.lean) traverses the dependency closure of its named roots, rejects unsafe or partial declarations and unexpected axioms in that closure, then replays it in an empty environment at trust level zero. Its own dependency traversal is a metaprogram outside the theorem closure. The source scan is supplementary. A clean axiom report does **not** discharge hypotheses explicitly quantified by a theorem.

## Read the strongest result

[TwoSearches.lean](../RTA101/TwoSearches.lean) proves the following statement, with namespace and argument names made explicit.

```lean
theorem universalBySearch_correct
    (check : SchemeTest) (ok : SchemeTestCorrect check)
    (flat : LinearSubsetFlat) (A : SourceAutomaton) :
    universalBySearch check ok flat A = true ↔
      ∀ t : GroundTerm A.signature, AcceptsModuloAC A t
```

- `SchemeTestCorrect check` says that, given **one fixed list of words**, the Boolean answer agrees with universal coverage of all period coefficients by the arithmetic predicate `EndpointScheme`. [FlatEndpoint.lean](../RTA101/FlatEndpoint.lean) already proves the equivalence between this predicate and the corresponding enabled runs. A verified decision algorithm for the quantified arithmetic test is still required.
- `LinearSubsetFlat` asserts that when all points of a linear set are reachable from one marking, one fixed list of words covers them with exponents that may depend on the point. The paper applies [Leroux, Lemma XI.1](https://hal.science/hal-00780462v2/document#page=10). This structural result is a proof argument in Lean. [The direction results](../RTA101/CycleDirections.lean) do not supply a full proof of this lemma.

Given these premises, the Lean procedure enumerates possibly different schemes for all eligible pairs, searches for missing multisets, proves that a successful stage exists, selects the first such stage using `Nat.find`, and saturates the finite flag space. A more abstract [reduction](../RTA101/LinearContainmentReduction.lean) takes a generic linear inclusion procedure and a proof of its correctness. The two versions are alternative entry points.

## Proof map

| Check | Entry point |
| --- | --- |
| Original terms, rules, congruence, contextual steps and acceptance | [SourceSyntax](../RTA101/SourceSyntax.lean) |
| Existence of a rejecting term expressed by an upper bound | [FlagSemantics](../RTA101/FlagSemantics.lean) |
| Ordered tuples and AC clusters | [OrdinaryRootExact](../RTA101/OrdinaryRootExact.lean), [ACRootComplete](../RTA101/ACRootComplete.lean), [ACComplete](../RTA101/ACComplete.lean) |
| Two directions for adding an AC flag | [ACFlagSoundness](../RTA101/ACFlagSoundness.lean), [ACFlagCompleteness](../RTA101/ACFlagCompleteness.lean) |
| Single start and enforcement of full consumption | [ReverseInitPetri](../RTA101/ReverseInitPetri.lean), [PetriVASControl](../RTA101/PetriVASControl.lean) |
| Eligible pairs, period coefficients and sound coverage | [FlatSemilinearCoverage](../RTA101/FlatSemilinearCoverage.lean) |
| Unconditional finite trials and completeness for rejection | [NonuniversalitySearch](../RTA101/NonuniversalitySearch.lean) |
| Rule-sensitive universality and rejection | [RelabelExample](../RTA101/RelabelExample.lean), [SearchExamples](../RTA101/SearchExamples.lean) |

## Executable checks

[Semantic tests](../tests/test_semantics.py) compare reachable states with a separate closure under contextual rewriting and the AC equations on small ground terms. [Arithmetic tests](../tests/test_linear.py) cover ordering, repeated consumption, negative effects, existential padding and agreement with concrete finite closures. [Decision tests](../tests/test_decision.py) exercise the complete fallback without the short-period optimization, witness reconstruction, input validation and the CLI.

These tests can detect implementation mistakes. The general termination and correctness arguments are in the [paper](../paper/paper.pdf) and [implementation note](algorithm.md). The Python program is an independent implementation. Even a future proof of both Lean premises would still require a refinement proof to certify this specific Python source.

## Rebuilding the manuscript

From `paper/` run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` until cross-references stabilize. The source uses Latin Modern, microtype, AMS packages, booktabs, enumitem, fancyhdr, xcolor and hyperref. The manuscript is distributed under [CC BY 4.0](../paper/PAPER_LICENSE.md).
