# The second moment of the Erdős–Hooley Delta-function

[Paper (PDF)](paper/hooley.pdf) · [Theorem statement](lean/Statement.lean) · [Lean proof](lean/Hooley.lean) · [Random model](lean/HooleyDistribution.lean) · [Verification log](replay.txt)

**Research disclosure.** OpenAI Codex (GPT-6.3 Astra) generated the mathematics, Lean proofs and manuscript. Scott Leibrand directed the research and takes responsibility for the work. Multiple Codex sessions identified the question, developed the arguments, implemented the formalization and conducted automated reviews. Scott initiated the project, set its objectives and verification standards, and coordinated publication. He did not develop the proofs. There has been no human peer review.

**Additional prior work, 2 January 2027.** Robin Gounder and Samuel Schmidt's [15 December 2026 preprint, Theorems 1–2](https://github.com/Kohze/erdos-hooley-delta-moments/releases/tag/v1.0.0) gives the same unit-width second moment and constant. Take $t=2$, $z=a=1$. Their retained fraction $V$ corresponds to our removed fraction $1-V$. Their Theorem 2 also treats shrinking widths $h=(\log x)^{-\delta}$ for fixed $0\le\delta<1/2$ with $a=1+\delta$. Their printed range ends at $h=1$. Our independent Lean proof treats every fixed positive width. We missed this reference in both December editions and thank Robin Gounder for bringing it to our attention. The Lean sources are unchanged.

**Prior work and correction, 29 December 2026.** Hoonseok Yoon's [Paper II, Proposition 4.5(a)](https://github.com/hoonseokyoon/math/blob/0e895310077de65d37e052cb4ad55dd9c60b5adc/preprints/concentration-of-divisors/paper-II/source/main.tex#L2754-L2777) ([22 December preprint](https://doi.org/10.5281/zenodo.25510714)) already gives the unit-width second-moment asymptotic and the same leading constant. We missed this result in the first version. His proof also adapts directly to any fixed positive width. This work supplies an independent proof in Lean, a two-frequency estimate and an explicit lower bound on the constant. We make no priority claim for the asymptotic.

## What is being measured?

Put a point at the natural logarithm of each positive divisor of an integer. Slide an interval of length $w$ along the line. Write $\Delta_w(n)$ for the largest number of points it can contain, counting the right endpoint and excluding the left.

For example, 12 has divisors 1, 2, 3, 4, 6 and 12. A window of length 1 can contain 2, 3 and 4 because their ratio from smallest to largest is less than $e$. Any four consecutive divisors have ratio at least 3, so $\Delta_1(12)=3$. The integer 12 contributes 9 to the sum. Each integer gets its own best window.

## Result

There is one finite constant $c$ such that for every fixed real $w>0$,

$$
\lim_{x\to\infty}\frac{1}{x\log x}\sum_{1\le n\le x}\Delta_w(n)^2=w^2 c,
\qquad c\ge\frac{3}{\pi^2(3/2-\log 2)}>0.37672738274.
$$

Doubling the fixed window length multiplies the leading term by four. The decimal is a **lower bound**. The paper gives a probabilistic formula for $c$ and leaves its numerical value open.

To compare the constants, take $f=1$, $z=1$ and $q=2$ in Yoon's proposition. Then $\theta=4$ and $d(q)=1$. The local factor is $(1-1/p)^4\sum_{j\ge0}(j+1)^2/p^j=1-1/p^2$, so $C_h=1/(6\zeta(2))=1/\pi^2$. Reordering the pieces of the random partition leaves the conditional subset-sum distribution unchanged.

At unit width both proofs sharpen the unweighted second-moment upper bound of [de la Bretèche and Tenenbaum, Theorem 1.4](https://arxiv.org/abs/2512.05652v2) by removing the two iterated-logarithm factors and giving a limit. The theorem concerns the sum of squares. It gives no first-moment asymptotic or rate of convergence.

## Ideas behind the proof

* **Compare two frequencies together.** At each prime the arithmetic–geometric mean inequality gives an exact squared difference. Keeping it yields extra decay when the absolute frequencies are far apart. This makes the double integral converge and allows the best window to move freely.
* **Recover the window from the prime factors.** On each bounded frequency interval, mixed moments of the logarithms of the prime factors determine the limit. An estimate for the remaining frequencies transfers it to the sharp window.
* **Recover missed divisors.** A fixed window just below $\sqrt{x}$ gives a first lower bound. When an integer has a very large prime factor, every divisor lies outside that window. On those integers we can move the window to count divisors of the remaining factor and add their contribution without double counting.
* **Interpret the coefficient.** Break off independent fractions of a shrinking unit length, each fraction having density $4(1-v)^3$ on $[0,1]$. Hold the resulting pieces fixed. Keep or discard each piece by an independent fair coin and add the kept lengths. Almost surely the conditional distribution has a continuous density. Square its maximum, average over the partitions and divide by $\pi^2$ to obtain $c$.

## Reading the formal proof

| Question | Entry point |
| --- | --- |
| What exactly is the statement? | [Statement.lean](lean/Statement.lean) imports only Mathlib and spells out the supremum, floor, sum, limit and quantifiers. |
| Is the maximum attained? | [ActualMax.lean](lean/ActualMax.lean) |
| What gives the saving at two frequencies? | [DeltaLocal.lean](lean/DeltaLocal.lean), [DeltaPair.lean](lean/DeltaPair.lean), [DeltaNormalized.lean](lean/DeltaNormalized.lean) |
| Which zeta theorem is used? | [DeltaPole.lean](lean/DeltaPole.lean) uses Mathlib's classical nonvanishing result for real part at least 1, with the pole handled separately. No Riemann hypothesis is assumed. |
| Where do the order bounds and full limit follow? | [DeltaOrderProof.lean](lean/DeltaOrderProof.lean), [FullWidth.lean](lean/FullWidth.lean), [Hooley.lean](lean/Hooley.lean) |
| Where is the lower bound proved? | [CenterLower.lean](lean/CenterLower.lean) and [CenterDecimal.lean](lean/CenterDecimal.lean) |
| How is the random formula identified? | [StickLaw.lean](lean/StickLaw.lean), [FairLaw.lean](lean/FairLaw.lean), [StickCoefficient.lean](lean/StickCoefficient.lean), [HooleyDistribution.lean](lean/HooleyDistribution.lean) |

The arithmetic theorem stands on its own. The random model is used to identify the constant after the arithmetic limit is established. Section 8 of the paper maps the principal results to named declarations.

## Reproduce the checks

Use Python 3.10 or newer and Lean 4.35.0, available through [elan](https://github.com/leanprover/elan). The Lake file pins Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Run these commands from the directory containing this README.

~~~
sha256sum -c MANIFEST.sha256
lake update
lake exe cache get
lake env python3 replay.py -j 2
~~~

The replay copies the 109 source modules into an empty temporary directory and compiles their dependency graph with warnings treated as errors. It checks every emitted axiom list against the three standard axioms `propext`, `Classical.choice` and `Quot.sound` and requires all 25 targets in [audit.txt](audit.txt) to be present. [replay.txt](replay.txt) records 164 dependency reports. Use `-j 1` for less concurrent memory use. A standard `lake build` target is also provided.

With an existing Mathlib checkout built at that revision, run `lake env python3 /absolute/path/to/hooley/replay.py` from the Mathlib directory. To verify the local source checksums alone, use `sha256sum -c lean.sha256` from this directory.

### Optional check with a second kernel

Lean 4.35.0 on x86-64 Linux supplied `leanexport` and `nanoda_bin` (Nanoda 0.4.19). For a second implementation of the type checker, run

~~~
lake env python3 replay.py --build-dir checked
lake env python3 check_kernel.py checked --print-statements
~~~

Choose a new directory for `checked`. [check_kernel.py](check_kernel.py) exports the 25 audited declarations with their dependencies, permits exactly the three axioms above and requires Nanoda to print the audited theorems. The temporary export needs about 450 MiB on this system. [kernel.txt](kernel.txt) records the check of 65,018 declarations. The digest identifies one local export. Reordered declarations or a different build environment may change it.

The two checks address the formal proof terms. Reviewing the mathematical interpretation of the definitions, the comparison with prior work and the exposition still requires separate judgment.

### Rebuild the paper

Run `bash paper/build.sh` with pdfLaTeX, Latin Modern, microtype, the AMS and other packages listed in [hooley.tex](paper/hooley.tex), and Poppler's `pdfinfo`. The script runs three passes and rejects unresolved references, LaTeX warnings and overfull boxes. PDF bytes can vary across TeX installations.

The paper, code, Lean sources and evidence are distributed under the [Apache License 2.0](LICENSE).
