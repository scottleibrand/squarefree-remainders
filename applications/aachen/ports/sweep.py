"""Independent event sweep over a periodic day. Run with assertions enabled."""
from collections import defaultdict
from csv import reader
from pathlib import Path

assert __debug__
home = Path(__file__).parent
def rows(path):
    with path.open() as f:
        it = reader(f)
        next(it)
        yield from it

for path in sorted((home/'sessions').glob('*.csv')):
    trips = defaultdict(list)
    for b, _, s, t, _ in rows(home.parent/'tariffs/plans'/path.name):
        trips[int(b)].append((7*int(s), 7*int(t)))
    assert len(trips) == 21
    sessions = {}
    events = defaultdict(int)
    for row in rows(path):
        b, i, s, d = map(int, row)
        assert (b,i) not in sessions and d > 0
        sessions[b,i] = (s, s+d)
        for shift in (-10080, 0, 10080):
            l, r = max(0, s+shift), min(10080, s+d+shift)
            if l < r:
                events[l] += 1
                events[r] -= 1
    for b, route in trips.items():
        route.sort()
        debt = 0
        for i, (s,t) in enumerate(route,1):
            debt += 3*((t-s)//7)
            assert 0 <= debt <= 1260
            l, r = sessions.pop((b,i), (t,t))
            assert t <= l <= r <= (route[i][0] if i < len(route) else route[0][0]+10080)
            debt -= r-l
            assert debt >= 0
        assert debt == 0
    assert not sessions
    load = peak = 0
    for time in sorted(events):
        load += events[time]
        peak = max(peak,load)
    assert load == 0 and peak == 8
    print(path.stem, peak)
