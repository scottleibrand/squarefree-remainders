# Squarefree pairs in progressions with error exponent 36/65

[Paper](degree.pdf) · [LaTeX](degree.tex) · [Lean proof](DegreePairs.lean) · [Zenodo DOI 10.5281/zenodo.25403888](https://doi.org/10.5281/zenodo.25403888)

## Main result

For each fixed h > 0, the number of n in [1,x] for which both n and n+h are squarefree is

    x ∏_p (1 − ρ_h(p)/p²) + O_{h,ε}(x^(36/65+ε)),

where ρ_h(p) is one when p² divides h, and two otherwise. In fact the error holds uniformly over all h ≤ x^(1/13), and over the larger class h = b²d with b ≤ B x^(6/13), d ≤ B x^(1/13) for fixed B. It also holds on an arbitrary progression with the local densities adjusted for the progression. It is an absolute bound on the ambient scale and may exceed the main term.

[Reuss, Theorem 2](https://arxiv.org/abs/1212.3150v2) gives (26+√433)/81 ≈ 0.577885 for the error exponent. Here 36/65 ≈ 0.553846. Both estimates allow an arbitrary positive ε. The proof combines a determinant of arbitrary degree with a partition into residue classes at an auxiliary prime.

## Formal statements

The five declarations below are stated directly in mathlib notation in DegreePairs.lean. They are together at the end of the file in the section marked MeshStatement.lean.

* `SquarefreePairs.degree_fixed` gives the fixed positive shift result.
* `SquarefreePairs.degree_uniform` includes a variable endpoint Y ≤ X and all positive shifts satisfying h^13 ≤ X.
* `SquarefreePairs.degree_progressions` includes arbitrary moduli and the two shift parameters.
* `SquarefreePairs.degree_smooth` permits h = md ≤ x, with all prime factors of m at most B and d ≤ x^(1/13).
* `SquarefreePairs.degree_exponents` counts odd n in (2^j,x] for which n−2^i and n−2^j are both squarefree, assuming 1 ≤ i < j, 2^j ≤ x and (2^(j−i)−1)^13 ≤ x. This counts inputs succeeding at two selected exponents. Erdős #11 concerns existence at some exponent for every sufficiently large odd input.

A second formulation, [PairQuestion.lean](PairQuestion.lean), has only mathlib imports. It asks about a real endpoint, the square of the Möbius function, an unordered infinite product over primes with explicit convergence, and Landau notation. The proof `PairQuestion.answer` in [PairAnswer.lean](PairAnswer.lean) deduces it from `degree_fixed`. This translation checks the endpoint, normalizations, infinite product and interpretation of the error. It shares the underlying proof.

## Verification

With elan, Bash and Python 3 installed, run these commands from this directory. The project pins Lean and mathlib to 4.35.0.

```sh
lake update
lake exe cache get
bash replay.sh --kernel
```

The script compiles with warnings treated as errors and checks 258 axiom reports against `propext`, `Classical.choice` and `Quot.sound`. Lean checks the formal statements. The paper explains the argument and compares it with the cited literature.

Version 1.0.0 · 18 December 2026 · Argument, Lean code and exposition generated with OpenAI Codex · [Apache 2.0](LICENSE)

[Permanent version link](https://github.com/scottleibrand/squarefree-remainders/releases/tag/degree-pairs-v1.0.0)
