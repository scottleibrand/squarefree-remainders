# External proof of a positive lower proportion

This directory is an Apache-2.0 adaptation for the project's Lean 4.35.0 and Mathlib v4.35.0. See [LICENSE](LICENSE) and the original [NOTICE](NOTICE). The mathematical input is due to other projects.

* [David Martinez's non-wieferich-density](https://github.com/davidamartinez/non-wieferich-density/tree/92cab52cc817d28910149a2696a3158f805a257d), December 17, 2026, supplies the Lean modules reachable from [Check.lean](Check.lean) except for the three Mathlib backports below. The upstream author identifies Martinez as initiator and submitter, and ChatGPT via Codex as developer of the new arguments and code. The original proof files passed upstream's `PROOF-SHA256SUMS` check before adaptation. We only use the earlier bound of 10/11 minus the square root of 13/22. The stronger bound in Discount.lean is unnecessary and is omitted.
* The project builds on [Henrik Bachmann's paper](https://arxiv.org/abs/2612.09531) and [Lean project](https://github.com/henrik3141/NonWolstenholmeWieferichLean). See the original notice for the connections.
* [Mathlib revision fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), as pinned by Martinez, supplies `Mathlib/Analysis/Distribution/SchwartzSpace/CompactSupport.lean`, `Mathlib/NumberTheory/LSeries/WienerIkehara.lean`, and the extracts from `Mathlib/NumberTheory/LSeries/WeakPNT.lean` and `Mathlib/NumberTheory/Chebyshev.lean` combined in [WeakPNT.lean](WeakPNT.lean). The individual author credits are retained.

## Changes for integration

The source paths now use the PrimeInput module prefix. We added file notices, removed standalone print commands, and normalized whitespace. In SquareAudit we dropped unused simplifier arguments. Ramps includes a local proof that summing preserves a little-o estimate against a nonnegative sequence of divergent partial sums. WienerIkehara includes short local proofs of a complex exponential integral and Fourier subtraction. WeakPNT retains only the required portion of the prime number theorem and uses the earlier little-o limit lemma. The original numerical constant, prime predicate and normalization in Check are unchanged.

The application to normalized counts of squarefree remainders is developed separately in the Atom files. Its dependency on the external project is confined to the theorem in Check. No published assessment by a human referee is implied.
