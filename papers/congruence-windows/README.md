# Short intervals and periodic coverage by congruence classes

A periodic pattern of congruence classes can have a period far longer than the interval one can search. When can the interval still stand in for a whole period?

* [Arbitrary unions](Digit-windows.md) gives discrepancy O_A(z^(−A)) on every interval of r integers for moduli at most z when log z ≤ c_A √(log r). Compare the exponent 1/3 in [Towell, Lemma 7](https://doi.org/10.5281/zenodo.25440462).
* [Conditioning on each hit](Local-windows.md) gives a smaller required interval at logarithmic accuracy. The upper estimate needs only a bound on the sum of reciprocal moduli. With a second-moment bound it works in both directions. For a fixed list with freely chosen residues the optimal residuals can be compared without a multiplicity bound.

## Consequence for Erdős problem 11

Write dₚ for the order of 2 modulo p², with p an odd prime. In [Towell’s Theorem 6](https://doi.org/10.5281/zenodo.25440462) the tail sum over dₚ > z of 1/dₚ is assumed to be o(1/(log z)³). The one-sided comparison and averaging over translations allow **o(1/(log z log log z))** instead. The result remains conditional. The required estimate for the actual prime orders is open here.

## Checks and limits

The two notes are written proofs. The seven Lean files verify the finite Walsh transfer from a supplied energy identity, the two comparison inequalities and the mixed differences and price bound. The cyclic Fourier analysis, random digit representation, [width estimate of Lecomte and Tan, Fact 6](https://arxiv.org/abs/2109.04525), and asymptotic deductions are outside Lean. The separate arithmetic test makes 31,702 exact comparisons of the restriction identity.

Run from this directory with elan and Python 3.

```sh
sha256sum -c SHA256SUMS
python3 conditional_test.py | diff -u conditional_test.txt -
lake exe cache get
lake env python3 replay.py
```

[Previous Towell comparisons](../towell/README.md) · [Lean log](Replay.txt) · [License](LICENSE)

Scott Leibrand. OpenAI Codex generated the mathematical arguments, exposition and Lean proofs.
