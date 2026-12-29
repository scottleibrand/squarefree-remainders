# Upstream attribution and changes

The standalone build includes selected sources under lean/Rigidity from Hoonseok Yoon's P008-CP13 Lean release for [The concentration of divisors I](https://doi.org/10.5281/zenodo.25510714), version 1.0. They are distributed under the [Apache License, version 2.0](LICENSE-YOON). The upstream release has priority for the disproof of Ford–Green–Koukoulopoulos Conjecture 1, the true exponent, and the spectral and stationary principles. This work addresses the subsequent finite-support question.

The input file P008-CP13-Lean.zip has SHA-256 `5c46d839761fc286e27e7494b2b519bf3b5abf7aecd814d276460d0ab400ab05`. The build lists pre-port hashes of the included files in upstream.sha256 and all compiled sources in lean.sha256.

The upstream archive targets Lean 4.34.1. The local build uses Lean 4.35.0. In Rigidity/RatePower.lean the proof of `threshold_rate_bound` supplies `hc` directly to `(div_lt_iff₀ hn).2`. The previous rewrite by multiplication commutativity reverses an already correct expression in this build. The statement is unchanged. The file has a change notice. The replay disables specific style checks only in the upstream modules named in replay.py. Every proof still runs with the standard kernel and warnings treated as errors.

The local modules reside outside lean/Rigidity. The relevant mathematical sources, status of the checks, and any remaining proof dependencies are described in the accompanying text. OpenAI Codex (GPT-6.3 Astra) developed the mathematics, proofs and manuscript. Scott Leibrand directed the research and accepts responsibility. Independent proof-term checking by Nanoda is distinct from human peer review.

The paper and local contributions are released under the Apache License 2.0 (LICENSE). See NOTICE-YOON for the upstream attribution, including the formulations adapted from Ford, Green and Koukoulopoulos. Only the files listed in lean.sha256 are included as Lean proof sources.
