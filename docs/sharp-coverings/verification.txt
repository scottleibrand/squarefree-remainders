# Sharp growth of the j-th smallest modulus in a distinct covering system

[Paper](coverings.pdf) · [Zenodo DOI 10.5281/zenodo.25673177](https://doi.org/10.5281/zenodo.25673177) · [LaTeX](coverings.tex) · [Lean proofs](lean/) · [Axiom reports](Replay.txt) · [Apache 2.0](LICENSE)

How large can the j-th smallest modulus be in a covering of the integers in which every class is necessary and the moduli are distinct? Let Mⱼ be the largest possible value over all such covers with at least j classes. **Mⱼ / 2ʲ increases weakly to a finite positive limit.** The limit's value remains open here.

[Klein, Koukoulopoulos and Lemieux](https://arxiv.org/abs/2212.01299) obtained an upper bound exp(O(j²/log(j+1))) and exponential examples. The upper bound here matches the exponential scale. Each of h classes missing an integer can be made to miss an entire product of allowed digits by forbidding one digit value. The proof applies the [distortion method](https://arxiv.org/abs/1811.03547) to that product. Even if the first h moduli repeat, a finite completion with mutually distinct moduli must include a completing modulus below C·2ʰ for an absolute C.

If every modulus has the form p−1 for a prime p, then dⱼ = o(2ʲ) uniformly. This restricts possible covers in [Erdős problem 273](https://www.erdosproblems.com/273). Their existence and possible lengths remain open here.

## Verification

In this directory with Python 3, elan and network access for the pinned dependencies, run

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake env python3 replay.py
```

The driver builds the local imports in a fresh temporary directory with Lean and Mathlib 4.35.0 and warnings as errors. It compares the complete output with the included 39-file replay and its 48 axiom reports. To regenerate the paper use Tectonic on coverings.tex.

| Question | Formal result |
|---|---|
| How large can a completing modulus be forced to be? | [Protected.completion and Protected.jth](lean/BoxAnswer.lean) |
| What geometry survives near the bound? | [Protected.stability and Protected.sparse](lean/BoxLadder.lean) |
| Can shifted primes attain the same growth? | [Protected.shifted](lean/BoxShift.lean) |
| How do examples grow? | [Protected.double](lean/BoxDouble.lean) |
| Does the normalized maximum converge? | [Protected.attain and Protected.asymptotic](lean/BoxSharp.lean) |

Natural representatives suffice by periodicity. Lean uses h = j−1 so its limit is twice the paper's limit. The formal proof uses a different summable estimate in the prime tail. It includes a self-contained five-class seed. The stronger numerical lower bound using [Zhao and Bi](https://teorth.github.io/optimizationproblems/constants/90a.html) is an external comparison.

Scott Leibrand, version 1.0.0. OpenAI Codex generated the arguments, exposition and Lean proofs.
