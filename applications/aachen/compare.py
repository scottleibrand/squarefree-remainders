"""Compare matching 8-line configurations in the paper's archive and our Java replay."""

import csv
import re
import sys
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
history = Path(sys.argv[1]) / "info_all.csv"
assert (
    __debug__
    and sha256(history.read_bytes()).hexdigest()
    == "8735bce4424863defe77c7144c5510c4ecce03ac85f93f2f9bd4d6d4b8962aef"
)
with history.open() as f:
    rows = list(csv.DictReader(f, delimiter=";"))

replay = (HERE / "charging/java.txt").read_text()
print(
    "mode hours records archived_initial archived_best direct_initial verified_initial"
)
for mode in ("ELECTRIC_BUS", "ELECTRIC_BUS_RECHARGE"):
    for h in (3, 7, 16):
        same = {
            "UNIQUE_BUSTYPE": mode,
            "inputSchedule": "Aachen",
            "numberLines": "8",
            "timestepsDiscretization": "12",
            "adaptiveSteps": "-",
            "maximumDeviation": "10",
            "batteryCapacity": f"{h}.0",
            "fullChargeSpeed": "3.0",
        }
        cohort = [r for r in rows if all(r[c] == x for c, x in same.items())]
        initial, retimed = [
            min(int(r[key]) for r in cohort)
            for key in ("Start_Number_Buses", "Best_Number_Buses")
        ]
        title = (
            f"code-{h}h 8 lines, 347 trips, {mode}, range={h * 3600}s, recharge=10800s"
        )
        assert replay.count(title) == 1
        body = replay.split(title)[1].split(
            "Certificate accepted by BinPacking.test_feasability, "
        )
        controls = re.findall(r" (\d+)  checker=true", body[0])
        assert len(controls) == 6
        print(
            mode,
            h,
            len(cohort),
            initial,
            retimed,
            min(map(int, controls)),
            int(body[1].split()[0]),
        )
