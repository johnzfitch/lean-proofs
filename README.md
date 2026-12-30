# Lean proofs for my papers

John Zachary Fitch (zack@internetuniverse.org) · ORCID [0009-0007-7953-1531](https://orcid.org/0009-0007-7953-1531)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25740527.svg)](https://doi.org/10.5281/zenodo.25740527)

**DOI:** [10.5281/zenodo.25740527](https://doi.org/10.5281/zenodo.25740527) (all versions; resolves to the latest). Release `v1.1.0` is archived as [10.5281/zenodo.25775838](https://doi.org/10.5281/zenodo.25775838).

Machine-checked proofs in Lean 4.35.0 with Mathlib v4.35.0, for results of my papers in mathematics, machine learning and mathematical physics. There are 45 libraries. Together they have 25,313 theorems, counting every lemma.

**Start with [`lean/README.md`](lean/README.md).** It has a table of the papers with the library of each one, says what the formalization found in the papers, and how to build the project. In each library,

- `README.md` lists the numbered results of the paper with their Lean names, says where the formal statement differs from the paper, and what is not formalized;
- `CORRESPONDENCE.md` prints the Lean statements next to the paper's statements.

Each paper is in its own public repository.

## Building

`elan` installs the right version of Lean.

```
cd lean
lake exe cache get          # once: download compiled Mathlib
lake build                  # all libraries
lake env lean Axioms.lean   # checks the axioms behind every theorem
```

On 29 December 2026 `lake build` built all libraries, and `Axioms.lean` reported that every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean and Mathlib.

Lean checks the proofs. It does not check that the formal statements say what the papers say. `CORRESPONDENCE.md` in each library is there so that a reader can check this.

The paper [*When is operator-valued attention more than scalar attention?*](https://github.com/johnzfitch/operator-attention-gauge) has a Lean project of its own, in its repository.

## Use of AI

The formalizations were written by Anthropic's Claude, through Claude Code, in December 2026 at my request. The exception is what was added to `CompletionMachine` on 28 and 29 December 2026: the augmentation sequence, the density and period results, the exact level of the theta series and the decay at the cusps. These were developed with OpenAI's ChatGPT and proved in Lean by Codex. Each paper says what language models did in its own text.

## License

The code (all Lean files) is under the MIT License, and the documents are licensed under CC BY 4.0. See [`LICENSE`](LICENSE).
