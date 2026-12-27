# How many powers of two are left after a run of failures?

[Interactive 2D and 3D graph](https://scottleibrand.github.io/squarefree-remainders/spare-tries/explore.html) · [Flat preview](flat-preview.png) · [Rotation preview](rotate-preview.png) · [Data and witnesses](surface.csv)

To use the interactive copy offline, download the HTML file from [this directory](spare-tries.html) and open it in a browser. Everything needed to rotate, select points and check the examples is in that one file. Drag to rotate and tap a point to inspect it. Arrow keys also rotate the graph when it has focus. The menus can exchange the Y and Z axes. The flat view uses color for the prime count. Select **Full range** to see the upper examples. In the closer view the shading can run off the top. The finite checks can be toggled in the explanation of prime requirements.

![The reserve and the number of primes it needs](rotate-preview.png)

## A point has three numbers

1. **Failures k.** Start by subtracting 2. All of 2, 4, …, 2ᵏ must fit and fail.
2. **Spare tries r.** This many further powers still fit. Exactly k+r powers fit in all, so 2^(k+r) < n < 2^(k+r+1) for odd n.
3. **Required prime count.** This is a lower bound on how many distinct primes are needed to explain the k failures. It can count all odd primes, just those above 97, or just those above 229.

For every k take the least odd input n above 2ᵏ failing through k. This convention makes the reserve nonnegative and makes zero meaningful at every index. It agrees with the older record convention through the first exhaustion. If the minimum reserve for k is zero, an odd integer has exhausted every positive-power try. Erdős #11 also allows subtracting 1 and concerns **all sufficiently large** n. A single such event leaves both matters open.

The plotted surface gives necessary prime counts over a band of possible margins. Each cross section is an outer bound. Lines and shaded faces join discrete quantities. Only integer points have an arithmetic meaning. The colors encode lower bounds, with no probability attached.

## What controls the spare tries?

Through 15 the [reported minima](history.py) give the points. From 16 on, [Towell's search](https://github.com/queelius/lefttosolve-ledger/tree/3e825c7da23092e751426cf472f0b86e7913100f/evidence/erdos11-a377587) gives a lower bound max(0,64−k). We rely on search completeness. The red boundary loses one try per step, the fastest possible loss. It is a limit on losses and makes no prediction about where the next record will occur. The required prime count generally rises along this boundary.

The upper edge is a list of actual integers. See the [earlier bounds](https://scottleibrand.github.io/squarefree-remainders/a377587-bounds/) and [exact witnesses](surface.csv) for 16–23. For 24–257, we built examples by choosing repeating patterns for the small squares, filling holes with other primes and solving the resulting congruences. We tried several rotations of the remaining assignments. The jump after 23 reflects the change of construction. Any later example can also give an earlier upper bound if it is smaller.

[Generator](surface.py) and [CSV](surface.csv). For every entry the code verifies the size and parity of n and a square divisor of each of the k positive remainders. This directly proves the upper bound independent of how the example was obtained. The graph rechecks these modular tests on the selected example in the browser using exact integers. No claim of optimality for the new examples is made.

## What controls the prime dimension?

Through 257 tries, only 3, 5, 7, 11, 13, 17, 23 and 31 can repeat, by [the checked spacing certificate](statements/Fresh.lean). For 3, 5, 7 the periods are 6, 20, 21. Let U(k) be the maximum size of the union of one position class from each of these periods in the first k tries. The computation considers 6 × 20 × 21 choices. For k ≥ 3 we can assume all three primes are assigned at least one distinct position when maximizing reuse. More precisely if a cover omits some of them, the union contributed by the ones present has size at most U(k) minus the number missing. To extend the union simply choose a missed position for each new row. When k≥3 a set of one or two present classes always leaves that many choices, by the bound ceil(k/6)+ceil(k/20) for two and ceil(k/6) for one.

Hence a lower bound on the number of different primes in any explanation is

    k + 3 − U(k) − ∑ floor((k−1)/d),        d ∈ {110,156,136,253,155}.

Use k itself for k=1,2. Take the running maximum, since every earlier bound still applies. Call the result D(k). At most 24 of the primes are through 97 and 49 through 229, so subtracting these numbers gives the basic bounds after truncation at zero. These sharper overlap counts combine a Lean-checked spacing lemma with a finite Python calculation. [HorizonLimit.profile](statements/HorizonLimit.lean) gives a fully formal, sometimes weaker, version using the separate repeat allowances.

## Why are some counts missing?

Label each failed try with the **smallest** odd prime whose square divides its remainder. For 64 failures the number of different labels cannot be 56, 57, 58 or 63, as [proved in Lean](statements/HorizonCounts.lean). The plot makes no existence claim for the remaining counts. The smallest-prime convention matters here.

For each length through 257 the [calculation](counts.py) compares a periodic model against all 11,025 odd residues modulo 2 × 9 × 25 × 49. It assigns the primes 3, 5 and 7 in increasing order and allows for possible repeats of larger primes. See the [results](counts.txt).

## The finite checks change the shape near zero

In a band with L ≤ k+r < H, the first L positions contain at most t positions hit by the primes through 97 and at most m active primes from 101 through 229. The latter cannot hit twice. We use the previous [joint checks](screens/README.md) and the last row below.

| L | H | t | m | L−t−m |
|---:|---:|---:|---:|---:|
|64|66|38|12|14|
|66|69|38|14|14|
|69|72|39|16|14|
|72|75|39|19|14|
|75|78|40|21|14|
|78|83|42|22|14|

Use a=min(k,L). At least a−t of these first a positions need a prime above 97. At least max(a−t−m, D(a)−24−m) need one above 229. The graph takes the largest of these and the basic bounds. The change in the prime requirement does not increase the minimum spare tries without a separate upper limit on the available primes.

For the last row we extended two exact programs with different decompositions to 2^83. Among 25 primes there are three disjoint groups of seven. With 23 active, at least one of these groups must be fully active. Each program enumerates all placements in each group including overlaps, retains the odd representatives in the size interval, and tests the remaining primes. The two programs agree in all three groups and find zero passes. There were 16,269,528 group matches, possibly with repetition. See the [replay script](screens/horizon83.sh) and [outputs](screens/horizon83.txt).

For n > 2^83 the first 83 positions alone suffice. The 49 odd primes through 229 have at most 20 extra hits in these positions. That leaves 83−49−20 = 14. Thus, subject to the finite checks, **every odd n > 2^64 has at least 14 legal positions among the first 83 clear of all squares through 229²**. A complete failure would need at least 14 distinct primes above 229.

[HorizonLimit](statements/HorizonLimit.lean) and [HorizonRows](statements/HorizonRows.lean) prove the arithmetic implications in Lean with the precise search hypotheses visible. The 14-position conclusion makes no use of the search below 2^64, a Wieferich cutoff, or the higher abc result. The computed searches themselves remain external.

## Reading the Limits view

This view starts at 16 failures. A prime from 101 to 229 is active if its square divides one of the first 64 remainders. In the band with 64 or 65 available powers, the separate [simultaneous search](screens/README.md) lists 596 odd inputs with at least nine such primes. All 596 have a squarefree remainder by try five. Even counting overlaps, their small and medium primes together cover at most 27 distinct positions.

Thus, assuming completeness, a run of 64 failures in this band can use at most eight active medium primes. With at most 38 hits through 97 that leaves **at least 18 primes above 229**. The next three bands impose limits of 10, 12 and 15 active medium primes, respectively. The slider for primes above 229 lets you impose a hypothetical cap. No such cap is assumed for general inputs.

[HorizonJoint](statements/HorizonJoint.lean) gives the stronger implication through 89 positions under additional explicit search hypotheses. We use only the first four simultaneous searches in the graph and retain 14 as the general lower bound above 2^64.

## Data replay

From this directory, Python 3.10+ suffices for the generator and offline bundle. The two searches need a C++17 compiler. For the UI test use Python Playwright with Chromium at /usr/bin/chromium. It renders the bundle at three widths and exercises the angle, axis selection, clipping, example check and finite-screen switch.

    python3 counts.py | diff -u counts.txt -
    python3 surface.py
    python3 bundle.py
    python3 explorer_test.py
    bash screens/horizon83.sh | diff -u screens/horizon83.txt -

## Verification

Run in this directory with Python 3.10+, elan and the pinned Lean and Mathlib 4.35.0 project.

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake env python3 replay.py
```

[Full local sources](LeanSources.zip) · [Axiom reports](Replay.txt) · [Replay script](replay.py)

The script compiles all 371 project modules in a fresh temporary directory and compares the complete collection of axiom reports. Set LEAN_JOBS=1 for lower memory use. Reading copies under statements match the archive. Extract LeanSources.zip to browse the full dependency tree.

Scott Leibrand. OpenAI Codex generated the mathematical arguments, exposition and proof code. [Apache 2.0](LICENSE).
