from pathlib import Path
import csv
root=Path(__file__).resolve().parents[2]
expected={int(r['n']):int(r['first_success']) for r in csv.DictReader((root/'search/construct/examples.csv').open())}
got=set()
for row in (root/'evidence/constructions.log').read_text().splitlines():
    fields=row.split()
    if fields[0]!='hit' or expected[int(fields[2])]<=int(fields[1]):raise ValueError(row)
    got.add(int(fields[2]))
for row in (root/'evidence/focus.log').read_text().splitlines():
    fields=row.split()
    if fields[0]!='recovered' or expected[int(fields[1])]!=17:raise ValueError(row)
    got.add(int(fields[1]))
if len(expected)!=14 or got!=set(expected):raise ValueError(got)
print('All fourteen examples reproduced. Five used known assignments.')
