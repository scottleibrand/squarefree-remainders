# Maximizing price trees for equal subset sums have no repeated prices

[Paper](paper.pdf) · [Proof archive](../../docs/price-trees/price-trees-sources.zip) · [Theorem statement](Question.lean) · [Replay instructions](BUILD.md) · [Verification log](question.txt)

In [Paper I, Section 7.9](https://doi.org/10.5281/zenodo.25510714), Hoonseok Yoon asks whether finitely many unordered tree types suffice to attain the optimum for equal subset sums. The answer is **no**. For any maximizing stationary law, almost surely every vertex has a distinct price. Any fixed countable collection of trees has probability zero, even allowing arbitrary relabelling. The result leaves open the uniqueness of the maximizing law and the cost of approximating it.

The clean build compiled 542 Lean modules. A separate statement of the answer passed Nanoda with 54,382 declarations including dependencies. The proof relies on Yoon’s earlier exponent and variational principles. See [upstream credits and changes](NOTICE.md).

**Research provenance.** OpenAI Codex (GPT-6.3 Astra) identified the question, developed the mathematics, wrote the formal proofs and paper, and performed the automated reviews. Scott Leibrand directed the research program, set verification requirements and accepts responsibility. He did not develop the proofs. This preprint has not received human peer review.

29 December 2026 · [Apache License 2.0](LICENSE)

[Zenodo version 1.0](https://doi.org/10.5281/zenodo.25767733) · [Web edition](https://scottleibrand.github.io/squarefree-remainders/price-trees/)
