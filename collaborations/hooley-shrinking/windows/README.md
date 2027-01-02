# Shrinking logarithmic windows in Lean

[Issue #2](https://github.com/scottleibrand/squarefree-remainders/issues/2) asks for a formalization of the second-moment case of [Gounder and Schmidt, Theorem 2](https://github.com/Kohze/erdos-hooley-delta-moments/blob/ae04430b5429948748f3e44f73d7dca6b9508a04/Moments-of-the-Erdos-Hooley-Delta-Function.tex#L43-L80). Their paper gives the result for every fixed $0<\delta<1/2$ with $w=(\log x)^{-\delta}$. **The formalization here leaves every prescribed positive power open.**

We start from this repository's [fixed-width theorem](../../../papers/hooley/lean/Statement.lean). For real $x>1$, let $R=\log x$, let $\Delta_w(n)$ count the most divisors whose logarithms lie in any interval $(a,a+w]$, and put

$$
B(x,w)=\frac{1}{xR w^2}\sum_{n\le x}\Delta_w(n)^2.
$$

The fixed-width theorem gives a single positive constant $c$ such that $B(x,w)\to c$ for each fixed $w>0$. The point at which the approximation becomes good can depend on $w$.

## What the extension proves

| Lean result | Conclusion for eventually positive widths tending to zero | Extra estimate required |
| --- | --- | --- |
| [`Shrink.lower`](ShrinkCover.lean) | For every such width, $\liminf B(x,w(x))\ge c$. | None |
| [`Shrink.slow`](ShrinkSlow.lean) | There exists a positive nonincreasing $w_0\to 0$ giving convergence to $c$. Every $v\to0$ with $w_0/v\to0$ also gives convergence. The construction gives no explicit rate. | None |
| [`Shrink.power` and `Shrink.powers`](ShrinkPower.lean) | Convergence when $w R^\gamma\to\infty$, including $w=R^{-\delta}$ for $0<\delta<\gamma$. | `BandEstimate γ` |
| [`Shrink.pilot`](ShrinkWeighted.lean) | Convergence for $w=R^{-1/32}$. | **`Arithmetic (1/16)`** |

For the lower bound, cover a window of length $v$ with $\lceil v/w\rceil$ adjacent windows. Then $B(x,v)\le (1+w/v)^2 B(x,w)$. Taking $v=1$ proves the lower bound. A diagonal choice of widths gives the slow sequence. The same covering argument transfers an upper bound from a sufficiently thin window to wider ones.

## The missing estimate

The most useful next proof would supply [`Shrink.Arithmetic`](ShrinkWeighted.lean). For $T=2^i<R^{1+\gamma}$, find bounds $Z(x,i,n)$ uniform in the spatial shift $y$ with

$$
|T\,\mathrm{signal}(n,T/R,y)|\le Z(x,i,n),\qquad
\sum_{n\le x}\tau(n)^2 Z(x,i,n)^2\le xR^3 g(i)^2,
$$

where one summable sequence $g$ works for all sufficiently large $x$ and all those $i$. Here $\tau$ counts divisors. [The exact Fourier normalization](ShrinkFourier.lean) and [annular multiplier](ShrinkAnnulus.lean) matter when comparing estimates. The multiplier is a difference of flat-topped cutoffs and vanishes outside $1<|u|<4$.

* [`of_arithmetic`](ShrinkWeighted.lean) converts the weighted estimate to `BandEstimate γ`. The smoothing and oscillation arguments then give the upper bound for sharp windows.
* [`strip`](ShrinkStrip.lean) shows how to carry a uniform signal bound from $n$ to $mn$ for coprime positive $m,n$.
* The [pivot integral](../PivotTask.lean) is a separate proposed ingredient for bounding moments. This extension does not import it. A pivot proof would still need prime estimates and a uniform bound over shifts to reach `Arithmetic`.

## Replay and review

From the repository root with Python 3.10+ and the [published Lean environment](../../../papers/hooley/README.md#reproduce-the-checks), run

```sh
cd papers/hooley
lake update
lake exe cache get
lake env python3 ../../collaborations/hooley-shrinking/windows/replay.py --kernel
```

The default build uses the published replay to compile all 109 Hooley modules from source, then compiles the 13 files here in a temporary directory. Omit `--kernel` to skip the additional Nanoda check. For repeated runs, pass `--base /absolute/path/to/build` to reuse a previous `papers/hooley/replay.py --build-dir` result. This compares the 109 source files byte for byte and trusts the supplied base objects. The extension is always rebuilt.

[Recorded replay](checked.txt) uses the latter mode, with Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The runner requires 26 named axiom reports, allows only `propext`, `Classical.choice` and `Quot.sound`, and treats warnings as errors. The arithmetic hypothesis is an explicit theorem argument. It remains a mathematical obligation even when the axiom checks pass.

For independent review, please replay from source, compare the quantifiers in `Arithmetic` with the intended frequency estimate, and report the commit, commands and results in issue #2.
