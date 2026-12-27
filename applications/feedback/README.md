# How many failure codes does a guaranteed retry need?

[One bit per failure](binary/) lets the two senders use the public phase. [Two bits after one failure](menu/) studies two attempts in a probabilistic model.

For each odd integer from 3 through 2³⁴−1, can we find a squarefree remainder in three probes? We can if the first two failed probes report enough information. We determine how many messages suffice under two precise restrictions on the interface. A caller with unrestricted access to the input is outside this game. This finite experiment concerns [Erdős problem 11](../../README.md) and gives no guarantee for larger integers.

## What changed

Try subtracting each positive power of two smaller than n in increasing order. Skip remainders divisible by 9, 25 or 49. The rank counts only unskipped powers. A success is a squarefree remainder. Keep the first two probes fixed at ranks 1 and 2, stopping on success. The public context is floor(n/2) modulo 11,025. On a loss, the detailed diagnostic is the smallest p among 11,13,17,19,23,29,31,37,41,43,47 whose square divides the remainder, or “other”. No input length, full remainder or other information is sent.

After two failures there is **one attempt left**. The original policy guarantees success using both detailed labels. Here are the smallest message alphabets in two different implementations of that same guarantee.

| Encoder | Smallest alphabet | How to use it |
|---|---:|---|
| Same deterministic code for each loss, independent of phase and attempt | **5 symbols per failure** | Report the first matching group in [11], [13], [17,19], [23,29,31,37], then default. The caller keeps both codes and knows the phase. |
| Encoder sees the phase and both full diagnostics together | **3 symbols total** | Store three ranks per phase. Send the index of a rank safe for this label pair. |

In the first version the last primes 41,43,47 need never be tested for the message. The caller's dense one-byte decision table drops from 11,025 × 144 = 1,587,600 bytes to 11,025 × 25 = 275,625 bytes, an 82.6% reduction. Our grouping uses ranks through 22. A packed or sparse baseline changes this space comparison. The joint sender does more work. The receiver can store 33,075 bytes of menus but the encoder still needs to decide which entry to signal. Its highest rank is 17. Neither figure is a measured speed improvement. The scope excludes different first attempts, different encoders on each attempt, and auxiliary information.

## Transfer to arbitrary finite tests

Let c be public context, u and v the two diagnostic labels. For every instance reaching this point record its set of successful remaining actions. Let S(c,u,v) be the intersection of these sets for identical observations. An unavailable action cannot succeed. The empty family has the whole action universe as its intersection. This construction uses only a finite relation. It works for multiple acceptable outputs, and for nondeterminism if every permitted continuation is included. Unsampled states are an obstacle to extrapolation.

* **Same code on both calls.** A partition of the labels works exactly when, for every phase and ordered pair of blocks A,B, the intersection of S(c,u,v) over A × B is nonempty. A decoder must output one common action on this entire rectangle. Conversely choose any action from the intersection. Enumerate partitions by assigning each next label to an existing block or one new block. When a rectangle goes empty it remains empty on further insertions, certifying pruning. Pairwise compatibility alone is insufficient. For instance {a,b}, {b,c}, {a,c} meet pairwise but have empty common intersection.
* **One joint message.** At each phase the decoder can offer at most one action per message. The smallest alphabet equals the maximum over phases of the minimum size of a set of actions meeting every S in that phase. Necessity follows by listing the decoder's outputs. For sufficiency the encoder selects any meeting action on the list. This is a finite hitting-set problem. A message index can be reused across phases.

Intersecting bit masks costs one pass over the input records, linear in the number of machine words per action set. The subsequent searches can cost as much as enumerating set partitions or action subsets. They are small here because there are 12 labels and 31 possible follow-up ranks. The exact finite bounds follow from standard partition search and hitting set.

## Evidence and limits

We extracted all legal success intersections from the bundled [generator](policy.cpp), including rank **33**. A cap that suffices for an upper bound could invalidate a lower bound. Ranks 3 through 33 occupy bits 0 through 30. SHA-256 of the little-endian uint32 array in phase, first label, second label order is `80d0d3b52b2f7f2a3590812c917c1232107af5e5805219d5c5b73e4826b3d4c1`.

* No four-code partition works even on just the six smallest named labels and “other”. Testing all 12 gives 2,969 valid partitions into five nonempty blocks, counting each up to renaming.
* Exactly 102 of 11,025 phases defeat every two-action menu. Phase 494, i.e. n ≡ 989 modulo 22,050, suffices. A three-action menu exists in every phase.
* The [separate checker](verify_policy.cpp) enumerated first failures from the remainders. Both expanded tables had **zero misses** among 260,486,244 first failures, of which 6,828,263 also failed the second attempt. Only the checker's rank guard changed for the shared table, from 17 to 33. These are exhaustive computational checks on this range, without Lean verification or a claim about larger inputs.

A simple control is to try another rank. With phase alone, the supplied four-probe policy needs just two ranks per phase, a 22,050-byte table. Use feedback only when the extra probe matters enough to cover the cost of diagnostics. Where arbitrary private randomization and small error are allowed, also compare a random order without replacement. On a fixed collection of L positions of which k fail, the first t all fail with probability binom(k,t)/binom(L,t).

## Replay and inspect the evidence

Run from this directory. All inputs are bundled. The small proof needs only Python 3.10+ and [the 350 odd inputs](witnesses.txt). For the upper bounds the output directory must be new. The generator uses little-endian C++20, roughly 1.1 GiB RAM and Python with NumPy. No data or code is downloaded by these scripts.

~~~sh
python3 -B lower.py
python3 -B replay.py output
g++ -std=c++20 -O3 direct.cpp -o output/direct
(cd output && ./direct && sha256sum -c ../tables.sha256)
~~~

[The direct checker](lower.py) uses trial division by prime squares on 280 inputs to reject all 4⁷ label maps on the seven-symbol restriction. The other 70 inputs at phase 494 have nine distinct detailed label pairs. Each of the 465 pairs of possible follow-up ranks fails to offer a universally safe action for at least one such label pair. These certificates require no trust in the program that chose the inputs. A “safe” rank must work for every instance sharing the detailed observation.

[The full replay](replay.py) instruments only the source generator, writes both receiver tables and one joint sender table, and expands the decisions for the separate verifier. The fixed grouping uses the displayed code order numbered 0 through 4. Read byte 25×phase + 5×firstCode + secondCode from receiver5.bin for a one-based rank. For the joint encoder use byte 144×phase + 12×firstLabel + secondLabel of sender3.bin, with detailed labels in ascending order starting at zero and “other” last. Its value j selects byte 3×phase+j of receiver3.bin. The sender table trades memory for a smaller message. The verifier also rechecks the original four- and six-probe controls.


## Independent forward scan

For a shorter replay without NumPy, run the following in this directory. It checks the [bundled tables](tables.zip) directly. The partition counts and four-probe control require the full replay above.

~~~sh
mkdir scan && unzip -q tables.zip -d scan
g++ -std=c++20 -O3 direct.cpp -o scan/direct
(cd scan && sha256sum -c ../tables.sha256 && ./direct)
~~~

[direct.cpp](direct.cpp) visits all 8,589,934,591 odd inputs in order. It marks odd multiples of **every** odd square greater than one, including the three used for skipping. It derives the allowed powers separately for each public phase, checks that each selected power is smaller than the input and reads the three compressed tables directly. Both encoders succeeded on all 6,828,263 cases reaching the third probe. [Replay output](Replay.txt) · [Table checksums](tables.sha256).

The four-probe comparison uses the last two bytes per phase in the trailing section of policy.xz. The compressed three-probe checks do not depend on that control. To regenerate the original reference policy separately, compile policy.cpp with the same flags and give the executable a new output filename. Keep assertions enabled throughout.

Scott Leibrand · OpenAI Codex generated the experiment, implementation and exposition. [Apache 2.0](../../LICENSE).
