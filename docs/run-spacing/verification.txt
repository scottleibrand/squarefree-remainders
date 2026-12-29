# Long runs of nonsquarefree remainders in shorter intervals

[DOI 10.5281/zenodo.25460655](https://doi.org/10.5281/zenodo.25460655) · [Research catalog](../README.md)

[Read the six-page paper](runs.pdf) · [LaTeX source](runs.tex) · [Lean averaging proof](SpaceWeights.lean) · [Axiom reports](expected.txt)

How early can an odd integer n have a nonsquarefree remainder after subtracting **each** of the powers $2,4,\ldots,2^L$? For example, 29 gives 27 and 25 before the squarefree remainder 21. Let $N(L)$ be the first such n greater than $2^L$ for a run of length at least L. This question concerns the positions of runs. A limiting density by itself cannot say where the first one occurs.

## Result

Fix an integer m and a finite set of odd primes. A prime p in the set blocks e if $2^e\equiv m\pmod{p^2}$. Write $\theta$ for the infimum, over all such choices, of the fraction of exponents left unblocked in a period. For an absolute constant $\kappa>0$ the paper proves

$$
\limsup_{L\to\infty}\frac{\log N(L)}{L\log L}\le (2-\kappa)\theta .
$$

Theorem 1 also gives a lower bound on the number of examples in **every** sufficiently long interval above $2^L$. The complete-period construction gives coefficient $2\theta$. The improvement is strict if $\theta>0$, which remains unknown. This gives no numerical forecast. The tests omit exponent zero and later powers, so the result does not resolve Erdős #11.

## How it works

Assign distinct prime squares to the remaining exponents. Each permutation gives a point in one common period by the Chinese remainder theorem. Fourier analysis controls how these points are distributed. A row of the resulting matrix can lose cancellation when its prime square divides the frequency. The key step is to account for that loss only at multiples of the square.

For the same correlation exponent $\eta$, harmonic averaging gives $\kappa=\eta/2$. The alternative kernel argument gives $\kappa=\eta/5$. Both use [Bourgain’s multilinear estimate](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/j.crma.2007.01.019.pdf#page=3).

## Verification scope

| Lean source | What is proved |
|---|---|
| [SpaceSmooth](SpaceSmooth.lean) | Translation error given bounds on averaged shifts |
| [SpaceRows](SpaceRows.lean) and [SpacePermanent](SpacePermanent.lean) | Row sums, inclusion–exclusion and the permanent estimate |
| [SpaceWeights](SpaceWeights.lean) | The harmonic product inequality and an exponential bound for the weighted sum given pointwise estimates |
| [SpaceMass](SpaceMass.lean), [SpaceKernel](SpaceKernel.lean) and [SpaceAnswer](SpaceAnswer.lean) | The alternative finite spacing argument assuming phase factorization, correlation bounds, separation and size conditions |

The number-theoretic construction, applications of Bourgain and Erdős–Turán, parameter choices, interpretation as integer intervals and asymptotic conclusions are written proofs. The seven axiom reports cover the finite results listed above. Theorem 1 as a whole has not been formalized.

## Replay

With Git, elan and Python 3 installed, run the following in a fresh copy of this directory. The project selects Lean 4.35.0 and mathlib v4.35.0.

~~~sh
lake update
lake exe cache get
lake env python3 replay.py
~~~

The [replay script](replay.py) builds all seven modules in a temporary directory with warnings treated as errors, then compares the axiom reports against the saved output. To rebuild the paper, run Tectonic on runs.tex.

Written and formalized with OpenAI Codex. [Apache License 2.0](LICENSE).
