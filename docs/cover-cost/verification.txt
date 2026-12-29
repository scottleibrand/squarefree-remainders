# A power saving from the cost of partial prime-square covers

A single odd prime q can explain several failures of squarefreeness. If $n\equiv2^e\pmod{q^2}$, it also blocks every exponent congruent to e modulo $d(q)$, the multiplicative order of 2 modulo $q^2$. For example, $d(3)=6$, so prescribing $n\equiv2\pmod9$ blocks exponents 1, 7, 13 and so on.

How much could this reuse reduce the cost of explaining a long run of failures? The following test for a [power saving](README.md) allows us to ignore most large primes and charge a fixed price for each remaining gap.

## The test

Take exponents 1 through L. Use natural logs and set

$$
y=64+\lceil(\log L)^2\rceil,\qquad Q=4y^2.
$$

Choose a finite set of odd primes and one common integer n. The Chinese remainder theorem allows a residue modulo each selected prime square to be chosen independently. A prime that hits any power blocks one residue class of exponents modulo $d(q)$.

* Every odd prime $q\le Q$ is free.
* For $q>Q$, require **both** $2^{q-1}\equiv1\pmod{q^2}$ and $d(q)\log q\le L(\log L)^2$. Pay $\log q$ once for each selected large prime. The first condition defines a base-2 Wieferich prime.
* Pay $\log L$ for each exponent that no selected prime blocks.

Call the minimum total cost $F(L)$. This is a finite optimization for each L. Indeed $q^2\mid 2^{d(q)}-1$ implies $2\log q\le d(q)\log 2$, so each eligible large prime satisfies $2(\log q)^2\le(\log 2)L(\log L)^2$. This bound can still be too large for enumeration.

**Theorem.** There exists $\beta<1$ with $E(X)=O(X^\beta)$ if and only if there exists $c>0$ with $F(L)\ge cL$ for all sufficiently large L.

Equivalently, for some $c>0$ and every sufficiently large L, every admissible choice costing less than $cL$ in prime charges leaves at least $cL/\log L$ gaps, even with all the small primes available. To pass from a lower bound on total cost to this statement, halve its constant. In the other direction either the prime charges or the gap charges alone reach $cL$.

The equivalence assumes no bound on the frequency of Wieferich primes. Establishing the required linear lower bound remains open.

## Why the test works

Let $P(L)$ be the least product of distinct odd primes whose squares block all L exponents for a common n, with no eligibility restrictions. Write $V(L)=\log P(L)$. The [full-cover theorem](lean/PriceGrowth.lean) equates a power saving with eventual linear lower growth of V.

**Why exponent zero still counts.** The cover starts at 1, while E tests all nonnegative exponents. For the obstruction direction, keep the covering residues modulo the odd prime squares and impose $n\equiv1\pmod4$. This forces $n-1$ to be divisible by 4. Every positive member of the resulting progression through $2^{L+1}$ is exceptional. A subexponential covering product along a subsequence would therefore preclude a power saving. In the converse direction the [dyadic comparison](lean/PriceScale.lean) controls the actual exception count, including the zero exponent, via the density of failures of the positive powers. The [growth proof](lean/PriceGrowth.lean) relates exponential decay of that density to exponential growth of the least product.

For every fixed $\delta>0$ and all sufficiently large L, the [cost comparison](lean/CoreAnswer.lean) gives

$$
V(L)\le(1+\delta)(F(L)+\delta L),\qquad
F(L)\le(1+2\delta)V(L)+2\delta L.
$$

These bounds transfer a positive linear lower bound in either direction by choosing $\delta$ small enough.

1. **Complete a partial cover.** Keep one witness for each blocked site, using at most L distinct primes. There are eventually enough unused odd primes of log cost at most $(1+\delta)\log L$ to assign one to each gap. Impose their residues by the Chinese remainder theorem. Even paying for every free prime adds at most $Q^2=o(L)$. See [completion](lean/CoreFill.lean) and [free primes](lean/CoreFree.lean).
2. **Prune a full cover.** Drop the ineligible large primes. Removing q frees at most $L/d(q)+1$ sites. Summing the first term over ordinary primes above Q costs at most $3L/y$ sites by the [ordinary-prime estimate](lean/SurviveOrdinary.lean). For a dropped Wieferich prime, the eligibility inequality fails, so $L\log L/d(q)<\log q/\log L$. See [pruning](lean/CorePrune.lean).
3. **Pay for the extra site per dropped prime.** For r dropped primes of product D, $r!\le D$. Set $x=L^{1/(1+\delta)}$ and use $x^r/r!\le e^x$. Taking logs yields $r\log L\le(1+\delta)\log D+\delta L$ eventually. This [estimate](lean/CorePrice.lean) uses only the dropped primes, avoiding a second charge for the retained ones.

## Relation to earlier work and scope of verification

[Sun and Zhao, Theorem 6.2](https://arxiv.org/pdf/2609.13894#page=23) characterize representability of almost all odd integers by the absence of a finite system of residue classes covering every exponent. Here the desired bound is a power saving. The relevant quantity is the growth of the minimum cost for **finite initial segments**.

[CoreAnswer](lean/CoreAnswer.lean) proves the criterion for every admissible set and every representative n, the two quantified cost comparisons and the candidate bound. The minimum notation, interpretation by independent phase choices and equivalent gap formulation above are mathematical consequences of those statements. [Replay instructions](README.md)
