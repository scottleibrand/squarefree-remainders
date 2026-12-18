"""Read all component names from the imported Lean list and compare exact entries."""
from pathlib import Path
import csv,ast,re
root=Path(__file__).resolve().parent.parent
for k in (7,14):
    expected=[int(r['n']) for r in csv.DictReader((root/'evidence'/f'exclusions{k}.csv').open())]
    source=(root/'lean'/f'AllRem{k}.lean').read_text()
    items=re.search(r'def entries : List ℕ := (.*)',source)[1].split(' ++ ')
    got=[]
    for index,item in enumerate(items):
        if item!=f'Rem{k}b{index}.entries': raise ValueError(item)
        text=(root/'lean'/(item.split('.')[0]+'.lean')).read_text()
        got.extend(ast.literal_eval(re.search(r'def entries : List ℕ := (.*)',text)[1]))
    if expected!=got or len(set(got))!=len(got):raise ValueError(k)
    print(k,len(got),'exclusions match the Lean list in order.')
