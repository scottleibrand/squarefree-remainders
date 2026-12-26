# Squarefree remainders after subtracting one power of two or several

[Zenodo DOI 10.5281/zenodo.25648385](https://doi.org/10.5281/zenodo.25648385) · [Research page](https://scottleibrand.github.io/squarefree-remainders/erdos-transfer/)

Suppose we could bound how often an odd number fails the test in [Erdős problem 11](https://www.erdosproblems.com/11). What would that tell us about subtracting **exactly** two powers of two, or three, or many more?

For any fixed exponent above $5/8$, the same bound would hold even if we count every input that fails at *any* eligible number of powers. The reverse implication also holds. This comparison uses the sieve behind [the uniform squarefree pair estimate](https://doi.org/10.5281/zenodo.25646957).

## Two ways to count exceptions

A successful subtraction leaves a positive squarefree integer. Count odd inputs $n$ from 1 through $X$, writing $H=\lfloor\log_2 n\rfloor$.

* $E(X)$ counts inputs where no single power of two below $n$ succeeds. Here exponent zero is allowed, so the list starts at **1**. The count includes $n=1$ by convention.
* $A(X)$ counts inputs for which there exists an integer $k$ with $1\le k\le H-2$ such that no sum of exactly $k$ distinct powers from **2, 4, 8, …** succeeds. Only sums below $n$ qualify. An input counts once even if several values of $k$ fail. An empty range of $k$ contributes nothing.

At 29 the first test fails on 1, 2 and 4, then succeeds on 8, leaving 21. The second test requires both $k=1$ and $k=2$. For the latter, subtracting $2+4$ leaves 23. Thus 29 contributes to neither count.

## The transfer

For an absolute constant $G>0$ and every $\varepsilon>0$,

$$
E(X)\le A(X)+1,\qquad
A(X)\le G E(X)+O_\varepsilon(X^{5/8+\varepsilon}).
$$

The first inequality follows by taking $k=1$ once $H\ge3$ and checking the few smaller odd inputs. The second is the substantive direction. The sieve keeps track of which prime squares divide which candidate remainders. That information lets us compare failure events even when multiple candidates meet the same obstruction. For each prime the candidates share a single random residue in the comparison model.

For each fixed $\beta>5/8$ this gives

$$
E(X)=O(X^\beta)\quad\Longleftrightarrow\quad A(X)=O(X^\beta).
$$

Indeed take $\varepsilon=\beta-5/8$ in the upper bound. At the endpoint the equivalence holds with arbitrarily small positive slack in both estimates. For example, a bound with exponent 0.63 for either count would imply it for the other. **The transfer does not supply that initial bound.** It leaves open whether any odd input greater than one fails the original test.

## Counting within a binary interval

Let $D(t)$ be the limiting fraction of odd inputs for which all of $2,4,\ldots,2^t$ fail. The limit defining each $D(t)$ holds $t$ fixed. The following estimate allows $L$ to grow. For integers $L\ge2$ and $2^L\le Y\le X\le 2^{L+1}$ with $Y$ sufficiently large,

$$
E(X)-E(Y)=(X-Y)\frac{D(L)+D(L+1)}4+O_\varepsilon(X^{5/8+\varepsilon}).
$$

Why two terms? For $n\equiv1\pmod4$, subtracting 1 already leaves a multiple of 4. For $n\equiv3\pmod4$, an odd prime square must spoil that attempt as well. In the model, doubling residues at odd prime squares turns the list beginning at 1 into the list beginning at 2 and preserves uniformity. Each class modulo 4 contributes a quarter of the interval, whose length counts both parities.

## Relation to the earlier estimates

For bounded scores of labelled prime-square hits, the error exponent goes from $2/3$ in [Towell's Theorem 3](https://github.com/queelius/lefttosolve-ledger/blob/3e825c7da23092e751426cf472f0b86e7913100f/evidence/erdos11-note/squarefree-waits.tex#L327-L343) to $28/43$ in [the earlier comparison](https://github.com/scottleibrand/squarefree-remainders/tree/main/papers/towell) and now $5/8$, each with arbitrary positive slack. Replacing the finite waiting probabilities by a single limiting probability incurs a separate error. The same improvement does not automatically follow for Towell's Theorem 4.

The transfer requires no assumption that the one-power success threshold is positive. A separate result concerns the fraction of legal choices that succeed. Let $\theta$ be the infimum of the uncovered fraction of exponents over finite systems with one residue class per distinct odd prime $p$ modulo the order of 2 modulo $p^2$, measured over a common period. For every fixed $a<\theta$, outside $O_{a,\varepsilon}(X^{5/8+\varepsilon})$ exceptional odd inputs the success fraction is at least $a$ for every eligible $k$ simultaneously. Whether $\theta>0$ remains open here.

## Lean proof guide

The accompanying ZIP contains the standalone Lean 4.35.0 project, selected statements, clean replay log and instructions. Start with **PairEnd.Probes.result** in PairEndExceptions.lean for the transfer, **PairWaiting.intervals** for the interval count, **PairWaiting.signed_result** for the labelled comparison and **PairEnd.simultaneous** for the threshold result. The older ProbeStatement.conclusion records the earlier exponent.

OpenAI Codex generated the argument, exposition and proof code. Version 1.0.0 · Apache 2.0.

## Replaying the checks

Run `sha256sum -c SHA256SUMS` here. The first line of [the clean replay](EndClean.txt) identifies the exact [source archive](EndCounts.zip). The archive retains the development README and original build inputs. The [selected source files](statements/) are reading copies.

Unzip EndCounts.zip into a fresh directory. From EndCounts run `bash replay.sh` with Lean 4.35.0, Bash, GNU coreutils and Python 3.10 or later. Lake can fetch Mathlib v4.35.0 and its cache. Run `bash replay.sh --all` in a fresh extraction with the additional binaries listed in the project README to reproduce the export checks. The saved replay compiled 803 modules, validated 426 axiom reports and passed all six export checks.
