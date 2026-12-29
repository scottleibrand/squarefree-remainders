# Growth thresholds for power-free translates

[Paper](translates.pdf) · [LaTeX](translates.tex) · [Lean proof](PropertyQ.lean) · [Zenodo DOI 10.5281/zenodo.25403847](https://doi.org/10.5281/zenodo.25403847)

For a strictly increasing sequence of positive integers, property Q_k means that infinitely many positive integers n have n+a free of prime kth powers for every term a < n. Admissibility means that the sequence misses a residue class modulo p^k for each prime p.

For every integer k ≥ 2 the threshold for log a_j is j^(1/k) up to constants, using one-based indices.

* Every admissible sequence with log a_j ≥ 49152 k j^(1/k) infinitely often has Q_k.
* There exists an admissible sequence of k-free integers with log a_j ≥ j^(1/k)/32768 for every j ≥ 2 that fails Q_k.

For k = 2 this gives the squarefree property Q at the scale √j. See [van Doorn and Tao, Theorems 4 and 6 and §4.4](https://arxiv.org/abs/2512.01087v2) for the earlier bounds and residue covering argument. The proof truncates a sieve in a progression and groups simultaneous residue assignments deterministically.

| Statement | Identifier in namespace Translate |
|---|---|
| Term numbering starts at zero in Lean | root |
| Definition of the growing prefix | Q, SquareQ, square_equiv |
| General k, both directions | fast, slow_example |
| Ordinary squarefree predicate | square_fast, square_counterexample |
| Truncation and finite count | Sieve.bound, Sieve.count, residue_window |
| Assignment and sparse construction | lift, pack, stage, obstruction, sparse |

## Verification

With elan, Bash and Python 3 installed, run these commands from this directory. The project pins Lean and mathlib to 4.35.0.

```sh
lake update
lake exe cache get
bash replay.sh
```

The script compiles with warnings treated as errors and checks 26 axiom reports against `propext`, `Classical.choice` and `Quot.sound`. Lean checks the formal statements. The paper explains the argument and compares it with the cited literature.

Version 1.0.0 · 18 December 2026 · Argument, Lean code and exposition generated with OpenAI Codex · [Apache 2.0](LICENSE)

[Permanent version link](https://github.com/scottleibrand/squarefree-remainders/releases/tag/property-q-v1.0.0)
