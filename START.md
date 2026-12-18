# Reading the computation

The calculation asks how many powers of two an odd number can resist before subtraction leaves a positive squarefree integer. A squarefree integer has no divisor of the form 4, 9, 25 or any other prime square.

Take 11. Subtract 2 and the remainder is 9, a failure because 3 squared divides it. Subtract 4 and the remainder is 7, a success. The larger example 218243035014578023 resists every power from 2 through 16384. Subtract 32768 and the remainder is squarefree.

Two questions have different evidence. Checking that a particular number has this property takes only a short list of divisibility checks and a factorization. Showing it is the first requires accounting for all smaller odd numbers. The second part is why the archive contains a search, coverage checks and explicit hypotheses in Lean.

The next example, 2196376850869726373, also resists 32768. Subtracting 65536 succeeds. The [extension](A15/README.md) accounts for the intervening odd integers.

## Quick check

```sh
python3 A15/verify15.py
python3 search/compare_lists.py
```

These commands use only the Python standard library. They do not repeat the full searches. See [the precise premises](lean/Finish.lean) and [the search method](METHODS.md).

For replication, the most informative experiment would be a separate sweep using different cutoffs and an independently written filter. A single missing candidate with an exact witness would already be useful.
