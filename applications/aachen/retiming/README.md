# A 21-bus assignment that preserves the ends of the service day

For the 347-trip Java input, with seven hours of driving per full charge and three hours to recharge, [these 21 duties](plans/code-7h-six.csv) serve every trip. Delay lines 14, 16, 46 and 24 by ten minutes. Advance 13A and 13B by five minutes. Leave 3A and 3B untouched. This preserves the first departure at 05:00 and last arrival at 01:17 the next day. All three named transfer waits stay unchanged.

[Upstream validation](six-java.txt) accepts the assignment and all 794 eligible transfers across 31 line pairs. The best of six direct heuristic calls on these **same shifted times** uses 24 buses. The [independent check](six-verified.txt) records zero minimum layover and zero minimum remaining range, both allowed by the benchmark. The [lower bound](../charging/) rules out 20. The optimum concerns vehicle count. It does not prove six lines must change or that these shifts minimize disruption.

## A discrete strengthening of the resource test

The [virtual jobs](../charging/#a-short-proof-of-the-lower-bounds) are disjoint intervals on each bus. Seven hours of range makes the virtual duration 10d/7 for a d-minute trip. Multiply time by seven. For any **common** integer q from 0 to 9, replace every virtual instant t by floor((t+q)/10). This monotone map preserves nonoverlap and, because the scaled job lengths are multiples of ten, changes each duration to exactly d. Release and deadline become floor((7s+q)/10) and floor((7(s+d+180)+q)/10). Every feasible plan passes each of these ten integer tests. The rounded schedules may be different for each q.

The [patch](phase.patch) adds these necessary conditions to the seven-hour witness search. For each q we pick a cutoff b and sum the minimum amounts of every remaining job that must run before b. For any bus let v be the later of its current virtual time and the next release. The rounded room before b is at most max(0,b−floor((v+q)/10)). If aggregate room falls short for any phase we can reject the branch. The heuristic also uses the smallest remaining slack as a ranking term. An exhausted beam proves nothing. Only the independent checks of the resulting duties, together with the separate lower bound, certify the claimed minimum.

## Replay

Python 3.12, GNU patch and GCC 14.2. Run here with assertions on. The first command compiles a temporary search program and regenerates the CSV byte for byte. For the optional second command use the [upstream and deps directories](../charging/#reproduce) in the same scratch directory as the Java replay.

```sh
python3 -B -S replay.py | diff -u six-verified.txt -
python3 -B ../charging/java.py "$work/upstream" "$work/deps" \
  --plan plans/code-7h-six.csv --family code --hours 7 --shifts=10,10,10,10,0,0,-5,-5
```
