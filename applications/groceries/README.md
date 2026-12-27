# Can the same grocery counts support opposite decisions about a milk rule?

**Yes.** Take 9,835 real grocery baskets. Keep every purchase of every item other than whole milk in its original basket. Keep all 169 single-category totals, all 14,196 pair counts, and all 4,960 triple counts among the 32 most frequent categories. Under these conditions, a published example of an association rule can have **any confidence from 50% through 100% in steps of 1/34**.

The question is whether customers buying **other vegetables, domestic eggs and curd** also buy whole milk. Here “confidence” means the fraction of baskets containing those three items that also contain milk. It is not a statistical confidence interval or a causal claim.

| Archive | Baskets containing all three | Also containing milk | Confidence | Passes 80% |
|---|---:|---:|---:|---|
| Actual receipts | 34 | 28 | 82.35% | Yes |
| Alternative changing milk in 38 baskets | 34 | 27 | 79.41% | No |
| Smallest feasible | 34 | 17 | 50% | No |
| Largest feasible | 34 | 34 | 100% | Yes |

The alternatives are constructed examples. Only the first row describes observed purchases. They preserve every non-milk membership, including outside the top 32, and keep all baskets nonempty. They can change basket sizes, order values and triples involving milk and a category outside the top 32. This is a result about exactly the stated archive.

## A short proof with independently checkable examples

1. There are 64 baskets with eggs and curd. Of those, 47 also have milk, and 34 also have other vegetables. Both counts are retained triples. Two subsets of 64 of sizes 47 and 34 must intersect in at least 47 + 34 − 64 = 17 elements. They can intersect in at most 34.
2. [The certificate](milk-witnesses.jsonl) gives one list of basket indices for each of the 18 integer overlaps. Toggle milk membership on those rows of the unmodified [CSV snapshot](https://github.com/stedy/Machine-Learning-with-R-datasets/blob/ff933238d9c30da179b7e3ad4b6ca938d67efc53/groceries.csv). Indices start at zero. Each list is independent.
3. [The standalone checker](verify-milk.mjs) validates the indices, basket eligibility, exact target count and all relevant margins. Adding milk contributes +1 and removing it contributes −1. Those signs must sum to zero overall, within every single other category, and within every pair of the other top categories. These are precisely the constraints involving milk. Everything else stays fixed. No search code, solver, stored summary or access to other branches is needed for verification.

Thus the elementary lower and upper bounds remain sharp **even after conditioning on the much larger archive**, with every intermediate integer realized. The inequalities themselves are standard. Without the constructions one could not conclude they are attainable under the extra constraints.

## A real decision threshold

The official [arulesCBA example](https://github.com/mhahsler/arulesCBA/blob/f90ecf8c5da6b5bcc71bd1c2c0e8f53c5b92105e/R/mineCARs.R#L114-L118) mines rules predicting milk. Its [transaction preparation](https://github.com/mhahsler/arulesCBA/blob/f90ecf8c5da6b5bcc71bd1c2c0e8f53c5b92105e/R/prepareTransactions.R#L58-L70) adds a negative class. The [defaults and class balancing](https://github.com/mhahsler/arulesCBA/blob/f90ecf8c5da6b5bcc71bd1c2c0e8f53c5b92105e/R/mineCARs.R#L135-L176) use antecedent coverage and a positive-class minimum of 0.01 × 2,513 / 7,322. At 9,835 baskets this needs **34 baskets**, rounded up from 33.7549. See the [R parameter definition](https://github.com/mhahsler/arules/blob/460dad76bd72235a38e71c17a317ec7083aab031/R/parameter.R#L92-L96), [C mapping](https://github.com/mhahsler/arules/blob/460dad76bd72235a38e71c17a317ec7083aab031/src/rapriori.c#L902-L910) and [support](https://github.com/mhahsler/arules/blob/460dad76bd72235a38e71c17a317ec7083aab031/src/istree.c#L1088-L1090) and [confidence](https://github.com/mhahsler/arules/blob/460dad76bd72235a38e71c17a317ec7083aab031/src/istree.c#L1148-L1157) tests. The true 28/34 rule is also in [previously published mining output](https://github.com/FearFighter/insofe_data_sc/blob/22363a7c7d98c0278aca5cae738e187e98c20c60/20180930/20180930_Batch_47_CSE_7305c_Lab02_AssociationRules/rules.csv#L214). The rule itself is old.

Restrict the review to **positive milk rules with exactly three predictors from the other 31 categories**. This is a subset of the documented task. [Direct counts](milk.mjs) find 4,495 candidates, 324 reaching minimum coverage and exactly one reaching both thresholds. The 38-toggle alternative has zero reaching both. The separate 18-toggle example in the checker is for the 32-category projection alone. Neither number of changes is claimed minimal.

## Who benefits and what to retain

A data team considering whether to delete or restrict transaction-level history can test whether a later decision survives that choice. With complete rows, direct counting is decisive and cheaper. If this is the only rule of interest, keep the numerator as well as its denominator. To answer future thresholds for a fixed list, keep the appropriate counts. If only today's binary decision matters, storing that decision suffices. The strongest use of the certificate is to demonstrate exactly what a proposed summary would lose before committing to it.

This is a candidate example for data mining, reproducibility and statistical disclosure-control researchers. There is no evidence the library itself loses those rows or needs a patch. Other than the documented threshold and the data, no customer retention policy was assumed to be real. The example demonstrates ambiguity. It offers no general privacy guarantee.

## Reproduce

The 38-basket example in [milk-more.txt](milk-more.txt) and the 68-basket example for q = 27 in [the full series](milk-witnesses.jsonl) are different ways to cross the same threshold. [The Python checker](crosscheck.py) independently recomputes the entire retained summary for both and for every other value. See [the recount](recount.txt).

Run from this folder with Node 18+, Python 3.10+ and a copy of the unmodified CSV. The first verification is small and uses no npm dependencies.

~~~sh
curl -fsSL https://raw.githubusercontent.com/stedy/Machine-Learning-with-R-datasets/ff933238d9c30da179b7e3ad4b6ca938d67efc53/groceries.csv -o groceries.csv
sha256sum -c dataset.sha256
node verify-milk.mjs < groceries.csv
python3 -B crosscheck.py
node milk.mjs < groceries.csv
node generate-milk.mjs < groceries.csv > replay.jsonl
cmp milk-witnesses.jsonl replay.jsonl
~~~

Expected first result, with key order immaterial

~~~json
{"population":9835,"covered":34,"together":28,"lower":17,"upper":34,"witnesses":18}
~~~

[Generation](generate-milk.mjs) first chooses changes involving the egg-curd pair. It expands each milk change on k of the 31 predictors into pair, single and empty coordinates. The coefficients are 1 on each pair, 2−k on each member and (k−1)(k−2)/2 on the empty coordinate. The [outage certificate](../reliability/) uses a related triangular change of basis. Changes involving at most two predictors are a reserve for matching these coordinates exactly. A heuristic selects larger patterns until the reserve suffices. Finally exchange milk between baskets with the same predictor set to repair all remaining category pair totals. Search failure would be inconclusive. The independent signed-count check is what establishes success.

**Prior art and limits.** Inclusion-exclusion and [fixed-margin integer moves](https://doi.org/10.1214/aos/1030563990) are classical. [Calders and Goethals](https://doi.org/10.1007/3-540-45681-3_7) cover local supports from complete proper subsets. Even with all non-milk rows fixed, an ordinary binary optimization model can use one milk indicator per basket and equalities for the retained counts. No speed claim against a tuned optimizer is made.

[Official data description](https://github.com/mhahsler/arules/blob/460dad76bd72235a38e71c17a317ec7083aab031/man/Groceries.Rd). Michael Hahsler, Kurt Hornik and Thomas Reutterer (2006), *Implications of probabilistic data modeling for mining association rules*, pp. 598–605.

Scott Leibrand · OpenAI Codex generated the analysis, exposition and checks. [Apache 2.0](../../LICENSE).
