# Why 21 buses are necessary and sufficient

The [example](https://github.com/JennySegschneider/Timetabling_and_EVSP/blob/0630d9c7129d57a490b5b74945825e13189de5e0/README.md#L142-L156) uses a battery that lasts 180 driving minutes and recharges in 180 minutes. Each bus starts full. One minute at the hub restores one minute of range up to that limit. The published example reports 24 buses before retiming and 23 afterward.

## A schedule for 21

Each row of the [assignment](charging/plans/five-3h.csv) identifies a trip by line, departure and arrival in minutes after midnight. To check one bus, start with 180, add the idle minutes before each trip, cap at 180 and subtract the trip duration. The balance always stays nonnegative. The [short verifier](five.py) checks this, nonoverlap and exact coverage of the original five lines. The [authors’ feasibility routine](charging/java.txt) independently accepts the assignment.

## Why 20 cannot work

Track the time $F$ at which the bus would next be fully charged if left idle. A trip starting at $s$ and lasting $d$ minutes moves this time to $F'=\max(s,F)+2d$. One copy of $d$ accounts for driving and the other for restoring the charge consumed. At return the bus can owe at most 180 minutes of charging, so $F'\le s+d+180$.

Thus each trip occupies an accounting interval of length $2d$, starting between $s$ and $s+180-d$. These intervals are disjoint on each bus since the next interval starts no earlier than the previous finish. They need not coincide with actual driving times.

Consider the 833 minutes from 09:00 to 22:53. For each trip, the smaller overlap of its earliest and latest possible accounting intervals with this window gives a lower bound on its contribution. Sum those bounds for a whole line at a common offset, then minimize separately for each line. Each endpoint overlap is piecewise linear with integer breakpoints. Between consecutive integers the minimum of the two affine functions is concave. The sum is therefore minimized at an endpoint of that unit interval. Checking integer offsets from −30 to +30 covers even continuous shifts in that range.

| Line | 14 | 16 | 46 | 24 | 3A | Total |
|---|---:|---:|---:|---:|---:|---:|
| Required minutes | 4,717 | 2,738 | 3,288 | 2,822 | 3,695 | 17,260 |

Twenty buses can supply at most $20\times833=16{,}660$ minutes. The shortfall of 600 minutes rules them out. The same conclusion holds with tighter shift limits and transfer constraints.

This certifies the minimum under the [benchmark assumptions](README.md). It does not establish how many vehicles a transit operator would need with driver breaks, charger queues or reserve requirements.
