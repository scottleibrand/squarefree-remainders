# Squarefree binary completions with any fixed positive fraction of free digits

[Paper](digits.pdf) · [LaTeX](digits.tex) · [Research page](https://scottleibrand.github.io/squarefree-remainders/squarefree-digits/) · [Zenodo DOI 10.5281/zenodo.25696011](https://doi.org/10.5281/zenodo.25696011)

The proportion of squarefree completions of an odd binary word tends to 8/π² whenever any fixed positive fraction of bits remains free. The estimate is uniform over all prescribed positions and values. This answers Aleksandr Tuxanidy’s Problem I on prescribing half the digits. The Lean build includes OpenAI’s proof of sharp higher abc. There is no explicit threshold for finite word lengths.

[Tuxanidy’s question](https://arxiv.org/pdf/2603.02549v2#page=3) concerns a prescribed half of the digits. The theorem holds for every fixed positive fraction of free digits, however scattered. It fixes bit zero to one. Section 1 treats other endings by splitting into residue classes modulo four.

[The final theorem](unified/UnifiedDigits.lean) spells out the count. Its proof applies [our digit argument](statements/FillingAnswer.lean) to [OpenAI’s Theorem B](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Vojta/Unbounded/SharpHigherAbc.lean). The height statements agree by definition. The odd-word count and half-prescribed case use only the three standard Lean axioms in the [report](unified/Axioms.txt). The paper’s other parity cases are elementary deductions outside that formal statement.

## Sources and licenses

The archive includes the upstream OpenAI proof and adapted definitions under [Apache 2.0](OpenAI-LICENSE.txt) and code ported from [MewBeyond’s radical large sieve](https://github.com/MewBeyond/radical-large-sieve/tree/f78ac9b00037c245e15ea3cd1e504ad4a819b6d6/lean/Radical) under its [MIT license](Radical-LICENSE.txt). These two notices are in this directory. Paths in the original Lean file headers refer to the development tree. The short progression argument also draws on [the square-free palindromes paper](https://doi.org/10.5281/zenodo.25664414).

## Verification

Follow the [combined replay instructions](unified/README.md) in the **unified** directory. Version 1.1.0 compiles 994 modules with Lean 4.34.1 and checks five axiom reports. The [source archive](unified/Sources.zip) includes every required upstream proof module apart from standard Lean and Mathlib dependencies.

For comparison, the [original release](https://github.com/scottleibrand/squarefree-remainders/releases/tag/squarefree-digits-v1.0.0) uses Lean 4.35.0 and takes the height theorem as an explicit hypothesis. The top-level LeanSources.zip, replay.py and Replay.txt preserve that earlier check.

Scott Leibrand. OpenAI Codex generated the arguments, exposition and Lean proofs. [Apache 2.0](LICENSE).
