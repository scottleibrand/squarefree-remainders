# Erdős #273 · Which local optima can extend?

**26 December 2026. Computational draft for review.** The weighted test excludes every placement attaining the [previous local minimum](README.md) for seven of Pérez's 19 starts, subject to the comparison hypotheses below. It eliminates **zero additional whole starts**. Afwallah's 375 exclusion is separate.

| S | Local minimum G | Necessary G in a full cover | Gain | Required outside density |
|---:|---:|---:|---:|---:|
| 356 | 8,971 | 8,991 | 20 | 16.22% |
| 365 | 8,995 | 9,019 | 24 | 16.27% |
| 371 | 9,349 | 9,421 | 72 | 16.99% |
| 381 | 9,055 | 9,061 | 6 | 16.34% |
| 382 | 8,690 | 8,692 | 2 | 15.68% |
| 390 | 8,833 | 8,845 | 12 | 15.95% |
| 405 | 8,624 | 8,627 | 3 | 15.56% |

The exact fraction in the last column is the third column divided by 55,440. Percentages are rounded. G counts the positions left by moduli dividing 55,440. Every full cover needs at least this density from the other moduli. The earlier minima remain sharp for the finite problem. The third column gives lower bounds with no claim of attainment.

## What changed

The [19-row screen](screen.csv) added the grid inequality to Afwallah's fractional assignment test after 14 rounds. The two objective columns agree to six decimals throughout. Even the nearest case by the new row, 407, had 5.827 units per thousand to spare at that solver point. The closest original objective to zero was 339. The root relaxation even leaves 375 unresolved, illustrating the value of branching. These floating-point scores are diagnostic only. The grid slack includes the same objective variable once per live region. The final column is a density estimate in units of one before applying high-stage bounds.

The useful information runs in the other direction. For 371 a layout can make a lot of local hits by assigning several classes to the same region. The weighted inequalities limit how much coverage those choices leave available elsewhere. A layout near the optimum has little freedom to change those assignments. The search below checks both constraints on the same choices.

### External hypotheses

We assume the rank comparisons, low joint price inequality, 96-cell bounds, error budget, shape and common-charge rules, and unlisted remainder estimates used in [Afwallah's root calculation](https://github.com/srfahd/erdos-273/blob/0b9ad547cadf0eeb1c2d89a1397353e89d33f663/patterns/case339/roots.py) from [Pérez's Notes 7, 8 and 16 and released tables](https://github.com/sergiopereez/erdos-273/releases/tag/notes-1-25-v1). We use only low test rows and shape rows. No high assignment-mask multipliers are needed. The data hashes and integer calculations are reproducible. The underlying comparison theorems and numerical estimates have not been independently proved here. Each result is conditional on its own start, independently of whether the list is exhaustive.

### Converting one weighted test into assignment costs

1. Fill in missing grid labels arbitrarily. This preserves coverage and can only reduce G. Take any of the canonical forms from check.cpp. The digit permutations extend to the whole proposed period by keeping higher digits unchanged, so apply the inequality **after** normalization. The costs need not be invariant under those permutations.
2. Translate by 1 minus the residue at 6. Number regions by three times parity plus residue modulo 3. A label divisible by 3 chooses one region. Another label chooses a parity, indexed by 0 or 3. The grid projection keeps this information because removing factors of 7 and 11 leaves both tests unchanged. The class at 10 has fixed parity.
3. In [prices.py](prices.py) rebuild the free set, region list, compressed profiles and price caches for each start. Afwallah's exact verifier returns a normalized margin equal to demand less all maximal payments. A cover requires a nonpositive margin. Take its negative as the budget. For each of the other 37 grid labels, sum its fees over the chosen weighted tests by region, combining the three regions for parity-only labels. Its cost for a choice is its best fee minus its fee there, divided by the same normalization. An empty region pays zero. All other labels retain their maximal payments.
4. Fixing several choices adds exactly their costs to the margin because each listed label is maximized separately in this dual bound. Hence their sum cannot exceed the budget. Scale by 100 million and floor each cost and the budget. The sum of floors is at most the floor of the sum. This weakens the necessary inequality safely. [fees.txt](fees.txt) contains a header with S and budget, then modulus and six costs, ending each block with zero. Only columns 0 and 3 are used for parity-only moduli.

### Combining the two tests

[weighted.cpp](weighted.cpp) reuses the starting data and symmetries in check.cpp. The common 720 classes and the projected 7-rows pay their costs as they are chosen. Given a partial placement, use the same optimistic hit maxima for all pending rows, columns and points as in the original search. The target is a proposed lower bound. To contradict it a placement must leave at most target minus one gaps.

The difference between that allowance and the optimistic gap count is the slack. For each pending label, compute the maximum hits in each possible region. Choosing a region uses at least the difference between the global maximum and that regional maximum. These differences add because the optimistic bound already credited all individual maxima separately. In particular future rows only decrease current column widths. Overlaps can only make the bound more conservative.

First take the cheapest cost for each label within the slack. At selected nodes use an integer dynamic program to share slack across labels. Start with zero cost for every available allowance. For each next label and allowance b, minimize over regions the price there plus the previous minimum for b minus the hit deficit. Skip negative allowances. Every label has a zero-deficit option. A minimum above the remaining budget closes the branch. The program returns OPEN if any leaf is unresolved. A PASS therefore covers all placements, including ties and all higher-gap placements below the target. OPEN by itself supplies no construction.

## A separate bound using only counting

[escape.py](escape.py) and [escape.csv](escape.csv) give lower bounds in parts per million for the density missed by **all** moduli whose prime factors are at most 11. They apply to arbitrary finite extensions of each specified start. The first numeric column uses only the earlier finite calculation. The second substitutes the new conditional thresholds. For example, at 371 the bounds are 5.4378% and 5.5676%. A cover must supply this density from classes having some prime factor at least 13.

For each eligible 11-smooth m outside the grid, take d = gcd(m,720). Among the gaps left by the initial six in 720, let h be the largest count in any one class modulo d. A phase at m can hit at most h*d/(720*m) of all integers by CRT. Subtract these capacities from G/55440. The program enumerates even smooth values through 10^11, allowing false positives from necessary primality tests, then charges every larger one in full. The total reciprocal mass before filtering is the product of p/(p−1) for 3, 5, 7 and 11, since the allowed powers of two start at 2 and have reciprocal sum one. All operations use exact fractions.

## Reproduction

Run in this directory. The following replays the finite part from the supplied prices and checks the density table.

~~~sh
set -e
c++ -O3 -std=c++17 -Wall -Wextra -pedantic weighted.cpp -o /tmp/weighted273
for pair in "356 20" "365 24" "371 72" "381 6" "382 2" "390 12" "405 3"
do
    /tmp/weighted273 $pair < fees.txt
done
python3 escape.py | diff -u escape.csv -
~~~

For the exact prices use [Afwallah at 0b9ad54](https://github.com/srfahd/erdos-273/tree/0b9ad547cadf0eeb1c2d89a1397353e89d33f663) and the [Pérez certificate ZIP](https://github.com/sergiopereez/erdos-273/releases/download/notes-1-25-v1/Erdos-273-Sergio-Perez-certificates.zip) with SHA-256 7342f9a5f0e532e1feb5aa47318dfb5e3cf185d9e1be1a2d6fb4a926de2b1dc5. Follow the [archive preparation steps](https://github.com/srfahd/erdos-273/blob/0b9ad547cadf0eeb1c2d89a1397353e89d33f663/patterns/case375/README.md#replay). Set NOTE25 to the absolute expanded/note-25 directory and AF to the absolute Afwallah repository root. Both the pure Python and accelerated price calculations matched the committed table byte for byte.

~~~sh
python3 -B prices.py "$NOTE25" "$AF/patterns" > /tmp/fees273
cmp fees.txt /tmp/fees273
python3 -B prices.py "$NOTE25" "$AF/patterns" --fast > /tmp/fees273-fast
cmp fees.txt /tmp/fees273-fast
~~~

[tests.b64](tests.b64) contains base64-encoded zlib-compressed JSON of the seven integer certificates keyed by S. The checker parses data only. The optional search below uses NumPy, highspy, paired.so and quick.so as in [Afwallah's diagnostics](https://github.com/srfahd/erdos-273/tree/0b9ad547cadf0eeb1c2d89a1397353e89d33f663/patterns/priorities). Search results vary with the solver. The witness choices in find_tests.py guide the optimizer only. The verifier releases every choice except the original start.

~~~sh
c++ -O3 -std=c++17 -fPIC -shared "$AF/patterns/priorities/quick.cpp" -o "$AF/patterns/priorities/quick.so"
python3 -Bu screen_grid.py "$NOTE25" "$AF/patterns/priorities"
python3 -Bu find_tests.py "$NOTE25" "$AF/patterns/priorities" /tmp/273-candidates
~~~

## Check of the existing 375 exclusion

I replayed [Afwallah’s existing checker](https://github.com/srfahd/erdos-273/tree/0b9ad547cadf0eeb1c2d89a1397353e89d33f663/patterns/case375) with the pinned archive. The odd22 tree passed all 386 leaves and 405 certificates. Separate contiguous runs split odd28 at 93 and 186 and both at 168 and 337. They passed all 280 and 506 leaves respectively. The minima in units of 10^-15 were 122621309, 615627742 and 243489858, matching the author's output. This reproduces the final representative calculation. The reduction to that representative still relies on Pérez through Note 25.

~~~sh
python3 -Bu "$AF/patterns/case375/check.py" "$NOTE25" --fast
~~~

## Next experiment

Retain several independent price vectors per start. At each unresolved projection, fit a new test to the surviving assignments, then recheck it against the unrestricted start. For 376 a single witness gave a positive diagnostic but allowing ties defeated the test. For 339 use [the three reduced representatives](https://github.com/srfahd/erdos-273/tree/0b9ad547cadf0eeb1c2d89a1397353e89d33f663/patterns/residual339) and recompute the free domain after fixing 36 and 72. A whole-case exclusion requires closing the higher-gap branches too.

OpenAI ChatGPT and Codex generated this research draft and replay code.
