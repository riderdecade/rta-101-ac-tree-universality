# Reproducing the universality theorem

[Overview](../README.md) · [中文](../README.zh-CN.md) · [Algorithm](algorithm.md) · [Finite grid cover](grid-cover.md)

## Build and replay

Use Python 3.10+, Git and Lean via elan. The project selects [Lean 4.36.0](../lean-toolchain), pins Mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` in [lakefile.toml](../lakefile.toml), and locks the transitive dependencies in [lake-manifest.json](../lake-manifest.json). Run from the repository root.

```sh
python scripts/verify.py --cache
```

Omit `--cache` when the dependencies are available locally. The verifier defaults to two Lean threads. It scans Lean sources, runs tests, builds the whole project, then runs the audit again so a build cache hit cannot stand in for the kernel replay. The underlying commands are

```sh
python -m unittest discover -s tests -v
lake exe cache get
lake build
lake env lean RTA101/Audit.lean
```

The local run produced the following excerpts. Declaration counts can change with the source or dependency versions.

```text
RTA101.decideUniversal (A : SourceAutomaton) : Bool
RTA101.decideUniversal_correct (A : SourceAutomaton) :
  decideUniversal A = true ↔ ∀ (t : GroundTerm A.signature), AcceptsModuloAC A t
'RTA101.decideUniversal_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'RTA101.linearSubsetFlat_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'RTA101.fixedSchemeTest_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
RTA101_KERNEL_REPLAY_SUCCESS roots=30 constants=37203
```

[Audit.lean](../RTA101/Audit.lean) gathers the transitive dependencies of all named roots, rejects unsafe or partial declarations and any axioms outside the three shown above, and replays that closure in an initially empty kernel environment with trust level zero. The audit traversal itself is a metaprogram outside the theorem closure. The pinned build emits some style, deprecation and module-system warnings.

## Check the statement

The following standalone file type-checks after the build. The predicate on the right explicitly quantifies over all ground terms. Inside each term's acceptance test, both the final state and the rewrite sequence may depend on the term.

```lean
import RTA101.Decision

open RTA101

example (A : SourceAutomaton) :
    decideUniversal A = true ↔
      ∀ t : GroundTerm A.signature, ∃ q ∈ A.finalStates,
        Reach (StepModuloAC A) t.toMixed (.state q) :=
  decideUniversal_correct A

#print axioms RTA101.decideUniversal_correct
#print axioms RTA101.decideUniversal_false_iff
```

[Decision.lean](../RTA101/Decision.lean) supplies both proof arguments to the generic decision algorithm. No VAS oracle, arithmetic solver parameter, termination bound or assumption about the automaton occurs in the public theorem.

## Proof map

| Claim | Lean source |
| --- | --- |
| Mixed terms, ground inputs, all three rules, contextual closure and the AC congruence | [SourceSyntax](../RTA101/SourceSyntax.lean) |
| A rejecting term exists exactly when some realizable upper bound avoids all final states | [FlagSemantics](../RTA101/FlagSemantics.lean) |
| Ordered tuples and maximal AC regions | [OrdinaryRootExact](../RTA101/OrdinaryRootExact.lean), [ACRootComplete](../RTA101/ACRootComplete.lean), [ACComplete](../RTA101/ACComplete.lean) |
| Soundness and completeness of the AC flag test | [ACFlagSoundness](../RTA101/ACFlagSoundness.lean), [ACFlagCompleteness](../RTA101/ACFlagCompleteness.lean) |
| One reversed start and enforcement of full input consumption | [ReverseInitPetri](../RTA101/ReverseInitPetri.lean), [PetriVASControl](../RTA101/PetriVASControl.lean) |
| Linear target components and fixed-word endpoint arithmetic | [FlatSemilinearCoverage](../RTA101/FlatSemilinearCoverage.lean), [FlatEndpoint](../RTA101/FlatEndpoint.lean) |
| Well quasi-order on runs, simultaneous repetition of gaps in a common trace | [RunWQO](../RTA101/RunWQO.lean), [FlatCone](../RTA101/FlatCone.lean), [FlatConeFamily](../RTA101/FlatConeFamily.lean) |
| Finite cover of the coefficient grid and its application to every covered linear target | [GridCover](../RTA101/GridCover.lean), [FlatFromCover](../RTA101/FlatFromCover.lean) |
| Binary carries, Boolean operations, projection, universality and compilation of the arithmetic | [BinaryAutomata](../RTA101/BinaryAutomata.lean), [SchemeCompile](../RTA101/SchemeCompile.lean), [ArithmeticDecision](../RTA101/ArithmeticDecision.lean) |
| The two searches terminate and decide each AC transfer | [TwoSearches](../RTA101/TwoSearches.lean) |
| Complete decision procedure and both answers | [Decision](../RTA101/Decision.lean) |

The grid proof uses classical arguments to establish existence. In the executable procedure `Nat.find` searches for a successful stage. Each stage checks finite multisets and finite scheme candidates. The search never computes an ultrafilter or chooses a real basis at runtime.

## Additional checks

The [arithmetic regressions](../RTA101/ArithmeticExamples.lean) exercise successful and failed infinite coverage, including a witness that needs extra high binary digits. The [rule-sensitive examples](../RTA101/RelabelExample.lean) prove universality before deleting a relabeling rule and rejection after its removal. The audit specializes the final decision theorem to both inputs.

To replay just the decision module against its imports with the Lean checker, run

```sh
lake env leanchecker -v RTA101.Decision
```

For an export of the public statements together with their dependencies, the following commands work in a POSIX shell. The intermediate file can exceed 200 MB.

```sh
lake env leanexport RTA101.Decision -- RTA101.decideUniversal_correct RTA101.decideUniversal_false_iff RTA101.decideUniversal_rewriting > .lake/decision.export
lake env leanchecker --from-export .lake/decision.export
```

## Python and manuscript

The Python CLI is a separate implementation. The Lean theorem certifies the Lean Boolean function. The 23 Python tests include [direct contextual rewriting](../tests/test_semantics.py), [arithmetic and finite closures](../tests/test_linear.py), and [complete search, witness recovery and input validation](../tests/test_decision.py). See the [implementation note](algorithm.md) for the Python optimizations.

From `paper/` run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` until cross-references stabilize. The source uses Latin Modern, microtype, AMS packages, booktabs, enumitem, fancyhdr, xcolor and hyperref. The manuscript is distributed under [CC BY 4.0](../paper/PAPER_LICENSE.md).
