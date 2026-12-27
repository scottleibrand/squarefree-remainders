# Squarefree binary completions with any fixed positive fraction of free digits under sharp higher abc

[Paper](digits.pdf) · [LaTeX](digits.tex) · [Research page](https://scottleibrand.github.io/squarefree-remainders/squarefree-digits/)

Assuming sharp higher abc, the proportion of squarefree completions of an odd binary word tends to 8/π² whenever any fixed positive fraction of the bits remain free. The estimate is uniform in the positions and values of the prescribed bits. This gives a conditional answer to Aleksandr Tuxanidy’s Problem I on prescribing half the digits. The formal proof assumes the precise external height statement. There is no explicit threshold for finite word lengths.

[Tuxanidy’s question](https://arxiv.org/pdf/2603.02549v2#page=3) concerns a prescribed half of the digits. The theorem holds for every fixed positive fraction of free digits, however scattered. It fixes bit zero to one. Section 1 treats other endings by splitting into residue classes modulo four.

[The formal implication](statements/FillingAnswer.lean) uses [the explicit premise](statements/PackSource.lean). Read [conclusion](statements/PresetConclusion.lean) and [accepted](statements/PresetWords.lean) for the quantifiers and count. The proof handles the odd case. The parity corollaries in the paper are elementary deductions outside that statement.

The local definitions and premise were checked against [OpenAI, Theorem B](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Vojta/Unbounded/SharpHigherAbc.lean). The upstream proof is separate from this build. The replay does not discharge this premise.

## Sources and licenses

The archive includes adapted OpenAI definitions under [Apache 2.0](OpenAI-LICENSE.txt) and code ported from [MewBeyond’s radical large sieve](https://github.com/MewBeyond/radical-large-sieve/tree/f78ac9b00037c245e15ea3cd1e504ad4a819b6d6/lean/Radical) under its [MIT license](Radical-LICENSE.txt). These two notices are in this directory. Paths in the original Lean file headers refer to the development tree. The short progression argument also draws on [the square-free palindromes paper](https://doi.org/10.5281/zenodo.25664414).

## Verification

With elan and Python 3.10+ in this directory, run

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake env python3 replay.py
```

The [replay script](replay.py) compiles all 125 [project modules](LeanSources.zip) in a fresh directory with Lean and Mathlib 4.35.0. It checks the reading copies and compares all 160 [axiom reports](Replay.txt). Use LEAN_JOBS=1 to reduce peak memory.

Scott Leibrand. OpenAI Codex generated the arguments, exposition and Lean proofs. [Apache 2.0](LICENSE).
