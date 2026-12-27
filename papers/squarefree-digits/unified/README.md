# Squarefree binary completions with any fixed positive fraction of free digits

Version 1.1.0. [Preset.Filling.count_completions](UnifiedDigits.lean) counts squarefree completions of odd words with no external height premise. The squarefree proportion tends uniformly to 8/π². [Build.txt](Build.txt) records the fresh 994-module build. [Axioms.txt](Axioms.txt) gives all five checks and the expanded count. The build uses Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612, matching the upstream environment.

* OpenAI's [Theorem B](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Vojta/Unbounded/SharpHigherAbc.lean) and 883 dependencies are included verbatim under OpenAI-LICENSE.txt. The packing script verifies each file against the pinned Git tree.
* The local imports are from the [digit archive](https://github.com/scottleibrand/squarefree-remainders/tree/5dc36ac/papers/squarefree-digits). The adapted MewBeyond radical large sieve code retains its MIT notices under Radical-LICENSE.txt. Other project files use Apache 2.0.
* [CheckInterface.lean](CheckInterface.lean) and [Interface.txt](Interface.txt) record a separate definitional equality check. The final proof applies the upstream theorem directly.
* Scott Leibrand. OpenAI Codex generated the arguments, exposition and Lean proofs using the credited sources.

Use a fresh directory with Python 3.10+, Git, elan, unzip and sha256sum. Let Lake resolve the pinned dependencies before invoking Lean.

```sh
sha256sum -c SHA256SUMS
unzip -q Sources.zip
cmp UnifiedDigits.lean local/UnifiedDigits.lean
lake exe cache get $(cat cachemodules)
JOBS=4 lake env python3 replay.py
```

The wrapper compiles Lean source and records per-module diagnostics under reports. Use a fresh directory for an independent build. The cached hashes support resuming the same build with unchanged toolchain and Mathlib. The upstream project disables implicit variable insertion. This option is applied only to upstream modules.
