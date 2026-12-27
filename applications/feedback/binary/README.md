# When must the second sender know the first bit?

27 December 2026 · [Original three-probe experiment](../) · [Packed policies](policies.zip)

**One bit per call suffices if the second sender learns the first bit.** Both senders need the public phase, and each sees only its own detailed failure label. There are exactly ten phases where two separately chosen one-bit encoders fail without that shared bit. We can therefore turn on that dependency on 10 of 11,025 phases. This is a statement about contexts. Those ten phases need not account for the same fraction of traffic.

Use the original odd inputs from 3 through $2^{34}-1$. The public phase is $\lfloor n/2\rfloor\bmod11025$. Subtract powers $2^e<n$, $e\ge1$, in order, skipping remainders divisible by 9, 25 or 49. Probe ranks 1 and 2 first, stopping on success. Report a failed probe by the first prime in 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47 whose square divides the remainder, else the default. The decoder must select one successful third rank after two failures. Its allowable ranks are 3 through 33, with unavailable actions forbidden on each input.

## What information buys

| What each sender can use | Phases admitting a binary signal on each call |
|---|---:|
| Phase and own label, same map for both calls | 8,627 |
| Phase and own label, different maps | 11,015 |
| As above with the first bit available to the second sender | **11,025** |

The ten exceptional phases are 941, 1064, 2024, 2321, 4148, 4242, 6704, 7421, 8901 and 9464. The rule with minimum use of that dependency has a constructed maximum rank of 28. Optimizing the worst third rank instead gives **20** with binary signals. A cap of 19 already fails at phase 6662. If both encoders can inspect only the first ten named labels, treating 47 and default alike, the optimal cap is 21. With nine named labels the guarantee fails even with all ranks. The full-data joint sender in the original test sees more information and can use a three-entry menu through rank 17.

**Separate global encoders.** Without access to the phase or the other message, allowing different encoders on the two calls reduces the minimum alphabet product to **20**. Each side requires at least four symbols, four by four fails, and four by five and five by four both work. [Check](fixed_codes.cpp) · [output](fixed_codes.txt). Up to 12-bit membership masks, in the label order above with 11 in bit zero and default in bit 11, witnesses are

| First code blocks | Second code blocks |
|---|---|
| 1, 290, 28, 3776 | 1, 2, 20, 744, 3328 |
| 1, 2, 12, 240, 3840 | 129, 322, 44, 3600 |

Each block has to work even against each opposite singleton at every phase. Only 397 first and 373 second blocks survive. Partition dynamic programming gives minimum four on each side. All 1,967 eligible first partitions into four blocks fail to extend to a four-block second partition. The dense decoder then needs 220,500 one-byte cells using four by five, compared with 275,625 under the shared five-symbol encoding. It still needs the phase.

## A reusable one-way test

At a fixed phase let $S_{uv}$ be the set of final actions successful on **every** input with detailed labels u and v. An empty cell permits all actions. Partition the first labels into two blocks A. For each such block write
$$
 R_A(v)=\bigcap_{u\in A} S_{uv}.
$$
A binary reply that may see the first bit is possible precisely when for **each** first block two actions hit all of its $R_A(v)$. Try as the first action any member of the set for the default label. All columns it misses have to share a second action. This is also sufficient. Send the second bit exactly on those misses. To merge a suffix into default, intersect that whole suffix before choosing the first action. Empty blocks are harmless.

Without the first bit, the two column partitions must be identical. List binary splits on each side, fixing default on the zero side to remove label symmetry. Eliminate row blocks failing against any singleton, and likewise column blocks. Test all four intersections for each remaining pair of splits. For a single common encoder require the same split on both axes. Constant encoders cause no exception since splitting a block can only enlarge the available action sets. This argument uses only a finite relation with possibly multiple acceptable actions. In particular it does not assume that failures are probabilistically independent.

## Evidence and reproduction

[Independent small check](bit_obstruction.js) · [output](bit_obstruction.txt). For each of four phases it reconstructs all double failures from $n=2c+1+22050s$ using prime-square progressions. At 941 there are 621 double failures. After checking all singleton constraints, 1,128 row splits and 576 column splits survive individually. Every joint pair fails. At phases 1673, 2321 and 6662 the checker rejects respectively nine named labels, ten with cap 20 and eleven with cap 19 under the one-bit protocol with feedback.

[Generator](two_bits.cpp) · [replay](two_bits.py) · [recorded counts and hashes](two_bits.txt). The replay regenerates the original 34-bit intersections at the pinned digest. It expands two policies and checks every rectangle. It then runs the independent first-failure enumerator with the rank guard extended to 33. Both policies have zero misses on 260,486,244 first failures, of which 6,828,263 also fail the second probe. This is exhaustive computation for the stated range.

Each packed record has three 11-bit masks for the first bit and the two conditional second bits, then four five-bit ranks less three in order 00, 01, 10, 11. Bits start at the low end, little endian. Padding to seven bytes gives 77,175 bytes **including the encoder masks** in a shared address space. Two separate devices could require different storage. The original phase-only four-probe control needs just 22,050 bytes. No speed claim follows from these sizes.

Run in this directory with the parent feedback directory present. The small check runs in Node. Full replay needs Python 3.10+, NumPy, little-endian C++20 and about 1.1 GiB RAM. A clean replay regenerated all masks and both binary policies from source on a separate machine. It reproduced every stored line, including both hashes and the global code checks.

```sh
node bit_obstruction.js | diff -u bit_obstruction.txt -
work=$(mktemp -d)
python3 -B two_bits.py "$work/run" | diff -u two_bits.txt -
unzip -q policies.zip -d "$work/reference"
cmp "$work/reference/few_returns.bin" "$work/run/few_returns.bin"
cmp "$work/reference/short_ranks.bin" "$work/run/short_ranks.bin"
g++ -std=c++20 -O3 fixed_codes.cpp -o "$work/fixed_codes"
"$work/fixed_codes" "$work/run/masks" | diff -u fixed_codes.txt -
```

**Practical scope.** Test only when there is a documented cost to another probe and the public context is already available to both senders. Include the cost of retaining the first bit, generating the label and fetching the table. If the labels are unreliable, the phase is hidden, or the phase-only extra probe is cheaper, stop. No application beyond the finite game has been established.

Scott Leibrand · OpenAI Codex generated the analysis, exposition and checks. [Apache 2.0](../../../LICENSE).
