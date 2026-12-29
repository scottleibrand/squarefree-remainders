# How many prime-square hits must a sieve remember?

[Read the paper](retention.pdf) · [Zenodo DOI 10.5281/zenodo.25665990](https://doi.org/10.5281/zenodo.25665990) · [LaTeX](retention.tex) · [Formal statements](statements/) · [Verification](Replay.md) · [License](LICENSE)

Suppose a squarefree sieve records which odd prime squares divide each of many shifted integers. For each input, keep a subset of primes whose product is at most M. Count the total weight of the shifts that lose even one label. How many inputs force a loss above a prescribed tolerance, even with the best choice of primes?

At tolerance 1/2 and height X = M³, the largest exception count over equally weighted sets of distinct shifts is asymptotic to the count for the single shift zero. It has order X/M. With arbitrary weights the worst count has order (X/M) log log M. The list is chosen before examining the input. The retained primes may depend on the input.

## Where to start

| Question | Lean statement | Proof project |
|---|---|---|
| How does the worst-case bound vary with the allowed loss? | [RosterOptimalStatement](statements/RosterOptimalStatement.lean) and [weighted upper estimate](statements/RosterSharpStatement.lean) | [RostersCounts](RostersCounts.zip) |
| Why does input height matter for weights? | [RosterHeightStatement](statements/RosterHeightStatement.lean) | [HeightCounts](HeightCounts.zip) |
| Which equal-weight sets are hardest at polynomial heights? | [RosterWorstStatement](statements/RosterWorstStatement.lean) | [HeightCounts](HeightCounts.zip) |

Read the definition of [loss](statements/WeightedRosterStatement.lean) before comparing the theorems. The unrestricted lower estimate allows a threshold for X depending on M. The equal-weight extremal result holds for fixed D with M³ ≤ X ≤ Mᴰ. The upper bounds with a separate error term cover a wider range. These are counts of difficult inputs. They give no runtime estimate.

OpenAI Codex generated the arguments, exposition and Lean proofs. The archives include the comparison with independent prime residues and build separately with Lean and Mathlib 4.35.0.
