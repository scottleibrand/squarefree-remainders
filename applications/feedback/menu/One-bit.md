# Two tries and one bit

27 December 2026 · [Integer checker](One-bit.js) · [Two bits and 64 available powers](README.md)

Choose an odd integer n uniformly between $2^L$ and $2^{L+1}$. A try subtracts one power among $2,4,\ldots,2^L$. It succeeds if the remainder is squarefree. Allow **two** tries. The goal is to minimize the chance that both fail.

The chooser knows L. It learns the outcome of the first try and, on failure, one message about **which primes have squares dividing the first remainder**. There is no other access to n. With one bit, the chooser can implement the following rule.

1. Subtract 2.
2. If that fails and 9 divided the remainder, subtract 4 from the original input.
3. If that fails initially but 9 missed, subtract 128 from the original input.

Here is the arithmetic behind the choice. The change from 2 to 128 is 126. Among odd primes the only square dividing it is 9. So we can keep the good news if 9 missed, or change its residue if it hit, while changing the residues at every other odd prime either way.

| Feedback on a failure | Best limiting probability both fail |
|---|---|
| None, a fixed pair | 0.02412862 to 0.02413036 |
| One bit | 0.01498852 to 0.01499051 |
| The entire set of prime witnesses | 0.00388304 to 0.00388485 |

The one-bit rule is optimal in the independent prime model for every $L\ge7$, even allowing the bit to be **any** function of the full set of witnesses. On actual integers the optimality is asymptotic. Full feedback in the last row also allows the list of available powers to grow without bound. These probabilities include the chance of reaching the second try.

For example, among the 1,048,576 odd inputs with $L=21$, subtracting 2 failed 198,633 times. Always trying 4 next left 25,323 double failures. The rule left 15,732. This illustrates the size of the effect. We do not claim that the same rule minimizes the count in this particular band.

## 1. What the first loss tells us

Use independent uniform residues for n at each odd prime square, shared by the two tries. Let $d_p$ be the order of 2 modulo $p^2$. Write S for the set of primes spoiling the first try. The set is finite almost surely by summability. The first success probability is
$$
\rho=\prod_{p>2}(1-p^{-2})=8/\pi^2,\qquad
\Pr(S=A)=\rho\prod_{p\in A}(p^2-1)^{-1}
$$
for each finite A. Throughout, products indexed by primes use only odd primes.

A gap g between exponents changes exactly the primes
$$
C(g)=\{p:d_p\nmid g\}.
$$
Every gap from 1 to $L-1$ can be used by starting with 2. No other starting power permits more choices, and the distribution of the feedback and the conditional probabilities below are independent of that starting power. A repeated try cannot improve the answer. Coins independent of the experiment give mixtures of deterministic rules.

If any prime of S stays unchanged the second try fails for certain. If all change, they cannot hit again. Every prime outside S has already missed once. If changed it hits with conditional probability $1/(p^2-1)$. Put
$$
 t_C=\prod_{p\in C}\left(1-\frac1{p^2-1}\right),\qquad
 \tau=t_{\mathrm{all}} .
$$
Then for nonempty A the joint mass of $S=A$ and success using change set C is
$$
 1_{A\subseteq C}\,\rho\,t_C\prod_{p\in A}\frac1{p^2-2}.                    \tag{1}
$$
This factors the decision into feasibility and a single number independent of the feedback. Among actions changing every prime in A choose the one with largest $t_C$.

For every allowed rule its loss is a bounded function of the labelled records of all L possible shifts. By [Towell, Theorem 3](https://github.com/queelius/lefttosolve-ledger/blob/ebb68a7e96c59458c9d3e96688241c3fcb6c0ef1/evidence/erdos11-note/squarefree-waits.tex#L328-L375) the model error for the loss on the band is $O_\epsilon(2^{-(1/3-\epsilon)L})$ uniformly over the rules. The same bound applies on taking infima, including when the message budget depends on L. Extend rules to unrealized feedback arbitrarily. This condition on the information is essential. Giving the chooser n or its residues before the first attempt changes the question.

## 2. The best one-bit question

Summing (1) over all nonempty A for a single action gives $\rho(1-t_C)$. Thus gap 1, which changes all primes, is optimal without feedback. The double failure probability is
$$
 D_1=1-\rho(2-\tau).
$$

Two messages allow two change sets C and E. Order them so $t_C\ge t_E$. Use C when possible. By (1), the extra success probability from E is
$$
 \rho\,t_E\left(\frac1{t_E}-\frac1{t_{E\cap C}}\right)
   =\rho(1-t_{E\setminus C}).
$$
Thus we can replace E by all primes. Write $x=t_C$. We need to **minimize** $x+\tau/x$. The prime 3 contributes a factor $b=7/8$. The product over every other prime exceeds b because
$$
 \prod_{p\ge5}(1-(p^2-1)^{-1})
 \ge 1-\sum_{p\ge5}(p^2-1)^{-1}
 >1-\sum_{\substack{m\ge5\\m\text{ odd}}}(m^2-1)^{-1}=7/8.
$$
The last sum telescopes. A set containing 3 has $x\le b$, and one omitting it has $x\ge\tau/b$. Since $b<\sqrt{\tau}<\tau/b$, either choice gives $x+\tau/x\ge b+\tau/b$. Gap 6 has $2^6-1=63=3^2\cdot7$. It changes all primes except 3, attaining the bound. This proves the rule and
$$
 D_2=1-\rho(3-7/8-8\tau/7).
$$
The subscript counts messages. A yes or no before a second try reduces the double failures by between 37.87% and 37.89% relative to the best fixed pair.

## 3. Full feedback and the cost of escaping

For each nonempty A, list the **maximal prime powers** in each $d_p$, $p\in A$. Select one from each list. A selection U forces the change set
$$
 C_U=\{r:\text{some }v\in U\text{ divides }d_r\}.
$$
Define
$$
 f(A)=\min_U(1-t_{C_U\setminus A}),\qquad
 D_\infty=\sum_{A\ne\varnothing}\Pr(S=A) f(A).                          \tag{2}
$$
Here $D_\infty$ allows unlimited feedback as L grows. Every gap avoiding another hit from A must omit some maximal prime power for each member. Then $C_U\subseteq C(g)$, proving the lower bound. Conversely take the lcm of $d_r$ for $r\le B$ outside $C_U$, using 1 for an empty lcm. No selected prime power can divide this lcm. Thus the resulting gap changes precisely $C_U$ through B, and the loss exceeds the optimum by at most $\sum_{p>B}1/(p^2-1)$. Each gap fits for all sufficiently large L. Bounded convergence proves (2). The choice of which powers to omit is finite for **each** feedback A. This avoids searching over arbitrarily large gaps.

There is a cost even if exactly 3 hit. Its order is 6. An odd gap changes 5, of order 20. A gap missing a factor of 3 changes 7, of order 21. One of these risks is unavoidable. Thus the total double failure probability stays positive even with full feedback. This does **not** imply that any input fails all its legal attempts.

## 4. Numerical certificate

Run `node One-bit.js` with Node 18 or later. No packages or external tables are used. The calculation takes seconds on the test engine.

* Generate odd primes by sieving. Compute each order through 50,000 and check its power and every possible single-prime reduction modulo $p^2$. For every prime power v present, store the list of affected primes. Search all unions in (2) with the primes in A prepaid, pruning once the cost already reaches a known value. Check the method by exhausting all gaps modulo 60,060 and all nonempty feedback sets for the first five odd primes. A separate computation maximizes over every two-action menu on the same five primes.
* With scale $Q=10^{15}$, store downward integer costs for $-Q\log(1-1/(p^2-1))$ from the first 20 series terms. Floors cost less than 20 units and the remaining series less than one. All partial sums are exact integers below $2^{53}$. The map $x\mapsto 1-e^{-x}$ is 1-Lipschitz on nonnegative arguments. At the lower input evaluate its alternating series through 16 terms using directed integer rounding and add 18 units for rounding and the remainder. For primes above 50,000 add the union bound through a million and then $1/(2\cdot10^6)$ by telescoping. Use $3.141592653589793<\pi<3.141592653589794$ for $\rho$.
* Sum over nonempty sets A with $\prod_{p\in A}p\le50000$. These are indexed without multiplicity by the 20,266 odd squarefree products greater than one in range. Upper bound the omitted mass by subtracting the lower bounds on the included masses and on $\rho$ from 1. For these other cases use gap 1 with loss at most $1-\tau$. The program gives an interval of 0.003883041028883 to 0.003884842204789 for (2).
* Finally count actual bands directly by marking odd multiples of prime squares. Neither these examples nor the numerical enclosure are needed for the optimal one-bit theorem.

## Scope

The comparisons use one shared input for two tests. They do not give the chooser credit for factoring n or allow unlimited queries before the decision. The theorem isolates which part of one failure matters most under an explicit information budget. No claim of computational advantage for finding a squarefree remainder of an already known integer is intended. This argument is on paper. The companion Lean file checks the finite two-bit menu arithmetic.

Scott Leibrand · OpenAI Codex generated the analysis, exposition and checks. [Apache 2.0](../../../LICENSE).
