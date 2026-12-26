# Why the printed schedule needs at least five line changes

This argument uses only two intervals and the three transfer waits. The case is **349** trips as printed in Appendix A.1, seven hours of range and three hours to recharge. The objective is 21 buses. All trips on a line must move together by −10, −5, 0, 5 or 10 minutes. The extra Java half-headway limits are outside this claim. [Five changes suffice](plans/table-7h-paper-five.csv) and [the assignment passes the authors' checker](table-7h-paper-five-java.txt).

## Pricing a trip

If a trip starts at s and takes d minutes, give it a virtual job of length 10d/7 that starts at the later of s and the preceding virtual finish. Its finish is when the bus would be full again if left idle after the trip. Indeed the full-charge equivalent of the trip takes a further 3d/7 minutes, added to any outstanding charging time. A feasible trip leaves at most 180 minutes of charging owed on return. Thus every virtual job fits between s and s+d+180, and these jobs never overlap on one bus.

For one common integer phase q round every virtual instant t to ⌊(7t+q)/10⌋. Order is preserved and the length becomes exactly d. Write r and e for the rounded release s and rounded deadline s+d+180. At least

    max(0, d − max(0,a−r) − max(0,e−b))

units must fit inside [a,b), because the two subtractions bound the possible work outside. So the sum over all trips cannot exceed 21(b−a). We can use different phases for separate inequalities.

## Two intervals suffice

For each line, sum this amount over its trips at the original times. Then measure the reduction when every trip on that line is moved. A negative reduction hurts. The full tables are in [five.txt](five.txt). For phase 3 and interval [327,960), the original total 13,337 exceeds the capacity 13,293 by **44**.

| Move (minutes) | −10 | −5 | 0 | +5 | +10 |
|---|---:|---:|---:|---:|---:|
| 14 | −1 | 4 | 0 | 4 | 6 |
| 16 | −1 | −3 | 0 | 1 | 7 |
| 46 | −7 | −3 | 0 | 4 | 7 |
| 24 | −13 | −8 | 0 | 6 | 14 |
| 3A | 0 | 2 | 0 | 0 | 2 |
| 3B | 2 | 3 | 0 | 2 | 3 |
| 13A | 14 | 7 | 0 | −4 | −8 |
| 13B | 19 | 10 | 0 | −11 | −20 |

Let u, v and w be the moves of 14, 16 and 24. The waits 14+w−u, 7+w−v and 11+u−w, reduced modulo 30, must all lie between 5 and 15. On this grid that forces u=w and v equal to u or u−5.

* **u=0.** Line 16 cannot help. The best four other reductions sum to 19+14+7+3 = 43.
* **u≠0 and v=0.** Then u=5. The two coupled lines save 10, leaving room for two more lines that together save at most 33.
* **All three move.** Their best total is 27 at u=v=w=10. Every other triple saves at most 21. With one line left, only the best triple and 13B at −10 can reach 44.

The sole remaining case fails phase 6 and interval [327,963). The original total is 13,399 against 13,356, requiring 43. The three coupled moves now save 3+5+14 and 13B saves 20, one unit short.

This also shows some move must reach ten minutes even if every line is free to change. In the first table the eight best reductions with shifts at most five minutes sum to only 37. [five.py](five.py) regenerates both tables and independently enumerates the 3,229 transfer-compatible possibilities with at most four changes. Run `python3 -B -S five.py | diff -u five.txt -`.
