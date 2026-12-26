# Number theory · Lean 4 papers

Each preprint includes a standalone proof project. The [machine-readable index](index.json) lists files, theorem names and pinned versions.

## [Two bounds for waiting for a squarefree remainder](towell/README.md)

A comparison with Towell’s Theorems 3 and 5. The [Lean proof](towell/lean/TowellSignedConclusion.lean) covers labelled prime-square observations. The first-occurrence bound follows from the spacing paper below.

## [Long runs of nonsquarefree remainders in shorter intervals](run-spacing/README.md)

A bound on the first odd integer for which subtracting each of the first L positive powers of two leaves a nonsquarefree remainder. Lean verifies the finite estimates, including the harmonic averaging step. The asymptotic theorem is proved in the paper.

[PDF](run-spacing/runs.pdf) · [Release](https://github.com/scottleibrand/squarefree-remainders/releases/tag/run-spacing-v1.0.0)

## [Growth thresholds for power-free translates](power-free-translates/README.md)

For admissible sequences the growth threshold for property Q_k is log a_j of order j^(1/k), up to constants. For squarefree translates this gives √j.

[PDF](power-free-translates/translates.pdf) · [Release](https://github.com/scottleibrand/squarefree-remainders/releases/tag/property-q-v1.0.0) · [Zenodo DOI 10.5281/zenodo.25403847](https://doi.org/10.5281/zenodo.25403847)

## [Squarefree pairs in progressions with error exponent 36/65](squarefree-pairs/README.md)

The count of squarefree pairs n and n+h has error O(x^(36/65+ε)) for fixed positive h. The paper also treats arithmetic progressions and families of shifts including powers of two.

[PDF](squarefree-pairs/degree.pdf) · [Release](https://github.com/scottleibrand/squarefree-remainders/releases/tag/degree-pairs-v1.0.0) · [Zenodo DOI 10.5281/zenodo.25403888](https://doi.org/10.5281/zenodo.25403888)

## [How often does a power of two leave a squarefree remainder?](one-power-law/README.md)

The fraction of positive powers of two leaving a squarefree remainder has a limiting distribution on odd inputs. Its mean is 8/π². A point mass can occur only at zero.

[PDF](one-power-law/one-power.pdf) · [Release](https://github.com/scottleibrand/squarefree-remainders/releases/tag/one-power-law-v1.0.0)

## [Exact odd-prime residue covering endpoints from 61 to 89](prime-coverings/README.md)

Strict and relaxed residue covering endpoints coincide at each of the seven primes from 61 through 89. At 89 both endpoints are 1373.

[PDF](prime-coverings/coverings.pdf) · [Release](https://github.com/scottleibrand/squarefree-remainders/releases/tag/prime-coverings-v1.0.0)
