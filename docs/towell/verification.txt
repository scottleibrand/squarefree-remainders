# Two bounds for waiting for a squarefree remainder

Alexander Richard Towell’s [*Waiting for a squarefree remainder in Erdős problem 11*](https://doi.org/10.5281/zenodo.25440462) asks how often an odd integer succeeds when we subtract powers of two, and how early a long run of failures can occur. Two results in this repository sharpen bounds in that paper. This note gives the reductions in his notation. The theorem numbers refer to [this version of the manuscript](https://github.com/queelius/lefttosolve-ledger/blob/3e825c7da23092e751426cf472f0b86e7913100f/evidence/erdos11-note/squarefree-waits.tex).

* For labelled prime-square observations, the error exponent in Theorem 3 decreases from $2/3$ to $28/43$ with arbitrarily small positive slack, including at the last legal power.
* For the first occurrence of a run, the upper bound after Theorem 5 decreases from $2\rho$ to $(2-\kappa)\rho$ for an absolute $\kappa>0$. The improvement is strict when $\rho>0$.

Here the first subtraction is 2. These estimates leave open whether every odd integer greater than one admits a squarefree remainder.

## 1. Keeping every prime and shift label

Take an interval I of consecutive odd integers in $[1,X]$ and $r\le C\log X$ even shifts $h_j$ with $1\le n-h_j\le X$ for every input and shift. At each odd prime p record all indices j for which $p^2$ divides $n-h_j$. For the model, replace n by an independent uniform residue modulo each odd prime square. Let F be a real score of the records with $|F|\le1$. Then for every $\varepsilon>0$,

$$
\left|\sum_{n\in I}F(n)-|I|\,\mathbb E F\right|
\ll_{C,\varepsilon} X^{28/43+\varepsilon}.
$$

The gain in the exponent over [Theorem 3](https://github.com/queelius/lefttosolve-ledger/blob/3e825c7da23092e751426cf472f0b86e7913100f/evidence/erdos11-note/squarefree-waits.tex#L327-L343) is $2/129$. The error is absolute and can exceed the main term on a short interval.

**What Lean proves.** The [statement](lean/TowellSignedStatement.lean) and [proof of `TowellSignedStatement.result`](lean/TowellSignedConclusion.lean) cover signed integer shifts of either parity, subject to the same bounds on every difference. For each $\varepsilon>0$ there is a $\gamma>1$ such that any fixed $D>0$ allows up to $D\lfloor\log_2 X\rfloor^\gamma$ distinct shifts for sufficiently large $X$. The score sees the set of all matching (odd prime, shift) pairs. The bound holds uniformly over finite sets of odd primes and for the limiting model. The cutoff $X$ captures every actual hit. Truncating the model at a positive integer $T$ changes its expectation by at most $2|H|/T$, where $H$ is the shift set.

For repeated shifts, the score can restore all indices for each matching shift. This observation and the consequence for success counts below are prose deductions. The following argument explains the even-shift case used here.

**From shifts to labels.** For a nonempty list subtract its least shift from every input and every shift. The new inputs remain odd and belong to $[1,X]$ because they are differences from that least shift. This translation preserves all hits and the uniform model. The empty list is immediate. The [record definition](https://github.com/scottleibrand/squarefree-remainders/blob/9245a02bbaad2736cbfffa978727ea153312f524/papers/exception-tests/lean/LawBase.lean#L12-L31) stores a residue when it matches any shift. The residue determines every matching label, including repetitions. A blank gives the empty list.

**From all inputs to odd inputs.** First retain an arbitrary finite set of odd primes. [Far.uniform](https://github.com/scottleibrand/squarefree-remainders/blob/9245a02bbaad2736cbfffa978727ea153312f524/papers/exception-tests/lean/FarUniform.lean#L56-L66) supplies [Compare with M = 1](https://github.com/scottleibrand/squarefree-remainders/blob/9245a02bbaad2736cbfffa978727ea153312f524/papers/exception-tests/lean/LawUniform.lean#L18-L24), allowing shifts up to X and more than logarithmically many labels. Include the prime 2 and add probes 0 and 2. At 2 these detect both even residues modulo 4. Score even inputs zero and on odd inputs read only the original odd-prime labels. Pair each odd input with its preceding even integer, setting aside at most the first two odd inputs so every probe and shift is legal. The paired interval is twice as long and independence at 2 halves the model expectation. Restoring the discarded inputs costs at most four in absolute error.

**From finitely many primes to all primes.** Retain all odd primes through $\lfloor X\rfloor$, supplying blanks above the cutoff. On actual inputs this is exact because each difference is positive and at most X. In the model a union bound gives

$$
\Pr(\text{any omitted hit})\le r\sum_{m>\lfloor X\rfloor}m^{-2}
\le r/\lfloor X\rfloor .
$$

The score changes by at most two, so the error in the sum is at most $2r$. This is absorbed by the asserted bound. The comparison constant is independent of the prime set.

### Consequence for the number of successes

Let $R(n)$ count the positive exponents k with $2^k<n$ and squarefree remainder. Let $\rho$ be the infimum of the uncovered fraction in a period when finitely many odd primes each block one exponent class modulo the order of 2 modulo $p^2$. If $\rho>0$, then for every fixed $0<\delta<\rho$,

$$
\#\{2<n\le X:n\text{ odd},\ R(n)<(\rho-\delta)\log_2 n\}
\ll_{\delta,\varepsilon} X^{28/43+\varepsilon}.
$$

On $2^r<n<2^{r+1}$ take the r shifts $2,\ldots,2^r$. For large r the event implies fewer than $(\rho-\delta/2)r$ successes. Towell’s Theorem 5 bounds the corresponding model probability by $\exp(-c_\delta r\log r)$ for some $c_\delta>0$. The comparison above applies even to the final partial block, and the errors form a geometric sum. This improves the first conditional bound in [§9](https://github.com/queelius/lefttosolve-ledger/blob/3e825c7da23092e751426cf472f0b86e7913100f/evidence/erdos11-note/squarefree-waits.tex#L547-L574). The second bound there achieves the smaller exponent $423/709$ with a smaller success threshold.

## 2. The first long run

In [the spacing paper](https://github.com/scottleibrand/squarefree-remainders/tree/d5ba8e676ae4c62c3e1f00fa80025ac5261ea693/papers/run-spacing), a common integer m blocks k at p when $m\equiv2^k\bmod p^2$. A prime hitting any power therefore blocks one exponent class modulo $\operatorname{ord}_{p^2}(2)$. Drop primes with no hits. Conversely, to realize a chosen class $a_p$ prescribe $m\equiv2^{a_p}\bmod p^2$ using a nonnegative representative. The Chinese remainder theorem realizes all prescriptions simultaneously. Thus the spacing paper’s $\theta$ equals Towell’s $\rho$.

The spacing paper requires its first example $N(r)$ to exceed $2^r$. Every such example qualifies for Towell’s $a(r)$, so $a(r)\le N(r)$. Theorem 1 of the spacing paper gives

$$
\limsup_{r\to\infty}\frac{\log a(r)}{r\log r}\le(2-\kappa)\rho .
$$

This sharpens the [first-occurrence consequence](https://github.com/queelius/lefttosolve-ledger/blob/3e825c7da23092e751426cf472f0b86e7913100f/evidence/erdos11-note/squarefree-waits.tex#L540-L545) when $\rho>0$. The density and modulus limits in Theorem 5 are unchanged. Lean verifies finite parts of the spacing argument. The asymptotic proof is written mathematics.

**Computational context.** [Towell’s Computational result 14](https://github.com/queelius/lefttosolve-ledger/blob/3e825c7da23092e751426cf472f0b86e7913100f/evidence/erdos11-note/squarefree-waits.tex#L2268-L2279) reports $a(16)>2^{64}$ from exhaustive computation. The asymptotic estimate above gives no numerical prediction for $a(16)$.

Prepared by OpenAI Codex.

## Replay the labelled comparison

From this directory in a repository checkout, run the following with Python 3, Bash, sha256sum and Lean 4.35.0 available.

```sh
build=$(mktemp -d)
python3 assemble.py "$build" && bash "$build/replay.sh"
```

The assembler checks all 270 Lean modules against the manifest, including 256 from [exception-tests](../exception-tests/lean). It copies the inputs into the empty build directory. Lake fetches Mathlib v4.35.0 and its dependencies unless you supply their absolute paths in LEAN_PATH. For the optional independent checks, use a fresh build directory and pass `--all` to the replay script with leanexport and the checkers in [kernels.py](kernels.py) on PATH. See [Audit.lean](Audit.lean) for the declarations checked. The proofs were generated with AI assistance.

The [clean replay log](replay.txt) records 53 validated axiom reports and six successful checker runs. Its first line identifies the original standalone archive. This checkout shares the unchanged dependencies with the earlier paper. The manifest pins the exact proof and checker inputs used in that run.
