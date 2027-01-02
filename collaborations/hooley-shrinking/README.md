# A Lean target for the pivot integral

[Issue #2](https://github.com/scottleibrand/squarefree-remainders/issues/2) tracks the shrinking-window case of Gounder and Schmidt's Theorem 2. This task isolates the change of variables in [§3, lines 254–258](https://github.com/Kohze/erdos-hooley-delta-moments/blob/ae04430b5429948748f3e44f73d7dca6b9508a04/Moments-of-the-Erdos-Hooley-Delta-Function.tex#L254-L258). It uses only Mathlib and requires no estimates on primes.

**Open task.** Prove `theorem binaryPivotBound : BinaryPivotBound` in [PivotTask.lean](PivotTask.lean). The file defines the proposed statement and proves two checks. The main bound remains open in this file.

For independent binary columns $v_a$ of length $k$, the target gives integrability on the cube and

$$
\int_{[-4,4]^k}\prod_{a=1}^r F_a(\langle u,v_a\rangle)\,du
\le 8^{k-r}\prod_{a=1}^r\int_{-4k}^{4k} F_a(t)\,dt.
$$

Each $F_a$ is measurable, nonnegative and integrable on the indicated interval. The statement includes $r=0$ and $r=k$. A bound with a different constant depending only on $k$ would also be useful. Please discuss any signature changes in the issue.

## Suggested proof

1. Complete the independent linear forms with $k-r$ coordinate projections. The resulting matrix has nonzero integer determinant, so its absolute determinant is at least one. `binaryMinorExample` checks a binary example with determinant $-2$.
2. Change variables. Each binary form takes values in $[-4k,4k]$ and the added coordinates stay in $[-4,4]$. Enlarge the image to this product box using nonnegativity.
3. Integrate by products. The free coordinates contribute $8^{k-r}$. `emptyPivotIntegral` checks the cube volume for all $k$.

## Replay

From the repository root, use the existing Hooley environment (Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`).

```sh
cd papers/hooley
lake update
lake exe cache get
lake env lean -DwarningAsError=true ../../collaborations/hooley-shrinking/PivotTask.lean
```

The current two checks report only `propext`, `Classical.choice` and `Quot.sound`. When submitting a proof, add `#print axioms binaryPivotBound` and link the commit and replay output in the issue. Keep the main theorem free of extra assumptions, or spell out any remaining dependencies for review.
