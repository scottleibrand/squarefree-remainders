"""Compile the unmodified Java source and check all schedules in a scratch directory."""

import argparse
import json
import os
import subprocess
import tempfile
from hashlib import sha256
from pathlib import Path

from check import CASES, SHIFTS

HERE = Path(__file__).resolve().parent
PIN = "0630d9c7129d57a490b5b74945825e13189de5e0"


def run(args):
    app = args.checkout.resolve()
    deps = args.deps.resolve()
    sha = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=app, text=True
    ).strip()
    if sha != PIN:
        raise ValueError("checkout does not match benchmark revision")
    subprocess.run(
        ["git", "diff", "--quiet", "HEAD", "--", "src/main/java", "config.json"],
        cwd=app,
        check=True,
    )
    src = subprocess.check_output(
        ["git", "ls-files", "src/main/java/*.java"], cwd=app, text=True
    ).splitlines()
    jars = []
    for line in (HERE / "deps.sha256").read_text().splitlines():
        digest, name = line.split()
        path = deps / name
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"unexpected dependency {name}")
        jars.append(str(path))
    with tempfile.TemporaryDirectory() as tmp:
        cp = os.pathsep.join([tmp] + jars)
        subprocess.run(
            [
                "java",
                "-m",
                "jdk.compiler/com.sun.tools.javac.Main",
                "-d",
                tmp,
                "-cp",
                cp,
                *(str(app / name) for name in src),
                str(HERE / "Replay.java"),
            ],
            cwd=tmp,
            check=True,
        )
        print("Compiled upstream", sha, len(src), "Java sources", flush=True)
        base = json.loads((app / "config.json").read_text())
        jobs = [
            ("ELECTRIC_BUS_RECHARGE", HERE / "plans", label, SHIFTS.get(label, ()))
            for label in CASES
        ]
        if not args.charging_only:
            overnight = args.overnight.resolve()
            for root in ("code", "table"):
                for h in [3, 7, 16]:
                    jobs.append(("ELECTRIC_BUS", overnight, f"{root}-{h}h", ()))
            jobs.append(
                (
                    "ELECTRIC_BUS",
                    overnight,
                    "table-16h-early",
                    (0, 0, 0, 0, -5, 0, 0, 0),
                )
            )
        if args.plan is not None:
            mode = "ELECTRIC_BUS" if args.overnight_only else "ELECTRIC_BUS_RECHARGE"
            label = f"{args.family}-{args.hours}h" + (
                "-paper" if args.paper_grid else "-custom"
            )
            custom = tuple(map(int, args.shifts.split(","))) if args.shifts else ()
            jobs = [(mode, args.plan.resolve().parent, label, custom)]
        for mode, root, label, shifts in jobs:
            file = (
                args.plan.resolve()
                if args.plan is not None
                else root / (label + ".csv")
            )
            table, hours, *_suffix = label.split("-")
            cfg = dict(
                base,
                UNIQUE_BUSTYPE=mode,
                numberLines=5 if table == "five" else 8,
                batteryCapacity=3600 * int(hours.removesuffix("h")),
                fullChargeSpeed=10800,
            )
            (Path(tmp) / "config.json").write_text(json.dumps(cfg))
            cmd = ["java", "-cp", cp, "datenstructur.Replay", label, str(file)]
            if shifts:
                cmd.append(",".join(map(str, shifts)))
            subprocess.run(cmd, cwd=tmp, check=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("checkout", type=Path)
    cli.add_argument("deps", type=Path)
    cli.add_argument(
        "--overnight", type=Path, default=HERE.parent / "overnight" / "plans"
    )
    cli.add_argument("--charging-only", action="store_true")
    cli.add_argument(
        "--plan", type=Path, help="replay a single CSV instead of the bundled cases"
    )
    cli.add_argument("--family", choices=["code", "table", "five"], default="code")
    cli.add_argument("--hours", choices=[3, 7, 16], type=int, default=7)
    cli.add_argument(
        "--shifts",
        default="",
        help="comma-separated signed line shifts in minutes, in generator order",
    )
    cli.add_argument(
        "--overnight-only",
        action="store_true",
        help="with --plan, disable opportunity charging",
    )
    cli.add_argument(
        "--paper-grid",
        action="store_true",
        help="with --plan, allow shifts of ±10 even on 15-minute lines",
    )
    opt = cli.parse_args()
    if opt.plan is None and (opt.shifts or opt.overnight_only or opt.paper_grid):
        cli.error("the custom shift and mode options require --plan")
    if opt.plan is not None and opt.charging_only:
        cli.error("--charging-only selects bundled cases, use --plan on its own")
    run(opt)
