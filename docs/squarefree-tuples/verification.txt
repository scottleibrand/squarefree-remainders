# Squarefree tuples of growing size with error exponent 423/709

[Zenodo DOI 10.5281/zenodo.25648746](https://doi.org/10.5281/zenodo.25648746) · [Research page](https://scottleibrand.github.io/squarefree-remainders/squarefree-tuples/)

How often are several shifts of the same integer all squarefree? This includes consecutive squarefree triples, fixed r-tuples, and sets of shifts that grow with the cutoff. The error bound also applies to the joint distribution of the prime squares dividing the shifted integers.

[Lean statement](TupleQuestion.lean) · [Standalone proof](Standalone.lean#L10380) · [Uniform bound](Standalone.lean#L10223) · [Verification](#verification)

## Example

For three consecutive integers, take $H=\{0,1,2\}$. For each prime $p$, exactly three residue classes modulo $p^2$ would make one of the three integers divisible by $p^2$. For example, modulo 4 only $n\equiv 3$ survives. The predicted fraction of surviving triples is the product of the local fractions $1-3/p^2$ over all primes. The theorem bounds the difference between the actual count and the interval length times this product.

## Statement

For every $\epsilon>0$ there are an integer $M>0$ and a real $\gamma>1$ such that the following holds for each $D>0$ and all sufficiently large integer $X$. Choose a finite set $H$ of nonnegative integers with $h^M\le X$ for every $h\in H$ and $|H|\le D\lfloor\log_2 X\rfloor^\gamma$. For an interval $b\le n<b+N$ in $[1,X]$ with $b>h$ for every $h\in H$, put $\nu_p=|\{h\bmod p^2:h\in H\}|$. Then

$$
\#\{n\in[b,b+N): n-h\text{ is squarefree for every }h\in H\}
=N\prod_{p\ \mathrm{prime}}(1-\nu_p/p^2)
 +O_{\epsilon,D}(X^{423/709+\epsilon}).
$$

The estimate is uniform over $H,b,N$. The product may vanish. The error is absolute, so it can exceed the main term for short intervals or large sets of shifts. The formal statement also permits the empty set. For fixed positive shifts $n+a$ one can reverse the offsets about their maximum and translate the interval.

For the stronger version, fix any finite set of primes. At each selected prime $p$, record $(p,n\bmod p^2)$ precisely when this residue occurs among the shifts. Choose any score in $[-1,1]$ of the entire record. Replacing the residues of $n$ with independent uniform draws modulo each $p^2$ changes the **sum** over the interval by $O_{\epsilon,D}(X^{423/709+\epsilon})$. Both the score and the finite prime set may vary with $X$. Choosing the score that detects the empty record gives the counting theorem after passage to the limit.

For example, a score of 1 when exactly two selected primes appear in the record and 0 otherwise counts an event that the squarefree tuple count alone cannot distinguish. The error bound does not grow with the number of possible records.

For a separate result about pairs in arithmetic progressions, see [squarefree pairs](../squarefree-pairs/).

## Proof guide

* `PairBound.Law.approximate` expands a bounded score by adjoining prime events in decreasing prime order. It stops when the product of selected primes exceeds a threshold. This keeps the estimate independent of the number of possible records.
* On the scale $X=R^{709k}$ the two thresholds are $R^{286k}$ and $R^{423k}$. If a stopped product exceeds the larger threshold, deleting any prime leaves product at most the smaller threshold. Every selected prime exceeds $R^{137k}$, so there are at most three. An elementary estimate handles a single prime and a pair estimate handles two.
* For three primes take $t$ smallest and group the other two by the product $qr$. If $i=\lfloor\log_R t\rfloor$ and $m=\lfloor\log_R(qr)\rfloor$, then $i\le143k$ and $m\le286k$. The resulting inequality $133m+129i\le56485k$ permits a modular determinant bound on short intervals of $t$ via `PairBound.Triple.inverse_square`. The proof uses the residue at just one of $q,r$ to exclude a degenerate polynomial.
* `PairBound.Law.uniform` gives the joint record estimate. `PairBound.Law.tuples` counts squarefree tuples. `SquarefreePatterns.answer` connects the count to an independently stated formula using only mathlib definitions.

## Verification

With Lean 4.35.0 and mathlib v4.35.0 available in a Lake project, run `lake env lean -j3 -DwarningAsError=true Standalone.lean`. The [self-contained source](Standalone.lean) includes every project dependency. The [question](TupleQuestion.lean) can be read or compiled alone. The proof file already includes this declaration.

OpenAI Codex generated the argument, Lean code and exposition. Machine checking establishes the formal propositions relative to Lean and mathlib.


Check the standalone file in isolation. It bundles declarations from the [one-power-law development](../one-power-law/lean/) and includes the independent statement, so loading both copies together would duplicate names. [Apache 2.0](../../LICENSE).

[Local verification output](REPLAY.txt) lists the axioms of the final answer and four intermediate results.
