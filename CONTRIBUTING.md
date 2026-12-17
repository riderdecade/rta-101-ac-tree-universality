# Contributing

Changes to the source semantics should identify the matching rule or quantifier in [RTALooP problem 101](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/101.html). Please include a small regression example for every change to the evaluator or decision procedure.

Run `python scripts/verify.py --cache` from the repository root for a first build, or `python scripts/verify.py` with existing dependencies. [Verification notes](docs/verification.md) give the individual commands and the scope of the audit.

For a proof change, state the exact hypotheses, add or update an audited root and include its axiom report. Keep the original contextual rewriting model, including symbol-preserving relabelings. A claim of full formalization requires discharging all remaining mathematical and arithmetic premises in Lean. For a solver optimization, explain both the preserved invariant and the fallback when the optimization is inconclusive.

Keep the two READMEs consistent. For manuscript edits, regenerate the PDF and check line breaks, references and equations. Submit original code and documentation under [Apache-2.0](LICENSE) and manuscript changes under [CC BY 4.0](paper/PAPER_LICENSE.md).
