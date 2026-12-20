# Two tests for a power saving in Erdős’s one-power problem

Can every odd integer greater than one be written as a positive squarefree integer plus a power of two? Here powers start at **1**, so a representation with exponent zero counts. A squarefree integer has no prime square divisor.

Let $E(X)$ count positive odd integers $n\le X$ for which **every** power $2^e<n$, $e\ge0$, leaves a remainder divisible by a prime square. We count 1 by convention. Removing it changes the count by one. A *power saving* means $E(X)=O(X^\beta)$ for some fixed $\beta<1$.

Two equivalent ways to establish such a saving emerge from the same distribution estimate.

| Test | What would suffice |
|---|---|
| [One squarefree class per block](Single-class.md) | In each sufficiently large interval $(2^L,2^{L+1}]$, find one reduced class modulo 36 with at most $O(2^{\beta L})$ squarefree exceptions, uniformly for some $\beta<1$. The class can change with L. |
| [Restricted prime-square covers](Cover-cost.md) | Prove that the minimum cost of blocking L consecutive powers, with a penalty for each uncovered power, grows at least linearly in L. Only small primes and a specified set of large Wieferich primes enter the test. |

The first test also preserves each fixed exponent above $28/43$. The second identifies which prime squares can matter at the scale of a power saving. **Both results are equivalences.** Whether the conditions hold remains open. Even a power saving would allow infinitely many exceptions.

## Reading and replaying the proofs

Start with the [counting definitions](lean/FibreQuestion.lean), the [block statements](lean/LinkQuestion.lean) and the [cover criterion](lean/CoreAnswer.lean). The [bridge](lean/FibreAnswer.lean) identifies the internal exception counts with ordinary counts. [LinkPublic](lean/LinkPublic.lean) proves the block statements. The squarefree results here require no prime-distribution hypothesis.

The project uses Lean 4.35.0, mathlib v4.35.0, Git, elan and Python 3. In a clean copy of this directory run

~~~sh
lake update
lake exe cache get
lake env python3 replay.py
~~~

The cache step downloads precompiled dependencies. The [replay script](replay.py) compiles the [318 project modules](modules) in order into a temporary directory with warnings treated as errors. It then runs [Audit.lean](Audit.lean) and compares all eleven declarations with the [expected output](expected.txt). The only expected axioms are propositional extensionality, classical choice and quotient soundness.

Written and formalized with OpenAI Codex. [Apache License 2.0](LICENSE).
