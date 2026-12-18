"""One verified lemma per excluded centre, then a proof of the entire list."""
from generate import File, ROOT
import csv,sys
from pathlib import Path
def generate(k):
    with (ROOT/'evidence'/f'exclusions{k}.csv').open() as file:rows=list(csv.DictReader(file))
    good='Certify.Good 14' if k==14 else 'PrimeCert.Good 11'
    names=[]
    # Limit the number of expensive recursive certificates per module.
    chunks=[];part=[];weight=0
    for r in rows:
        part.append(r)
        weight+=1 if int(r['divisor']) else 7
        if weight>=150:chunks.append(part);part=[];weight=0
    if part:chunks.append(part)
    for j,part in enumerate(chunks):
        name=f'Rem{k}b{j}';names.append(name)
        f=File(name,'Basic')
        for row in part:
            n=int(row['n']);d=int(row['divisor'])
            if d:term=f'composite {d} (by decide +kernel)'
            else:
                i=int(row['exponent'])
                proof=f.success(n,i,list(map(int,row['factors'].split())))
                start='⟨' if k==14 else 'fun _ => ⟨'
                args='by decide, ' if k==14 else ''
                term=f'{start}{i}, {args}by decide, by decide, {proof}⟩'
            f.write(f'theorem item{n} : {good} {n} :=\n  {term}')
        f.write(f'def entries : List ℕ := {[int(r["n"]) for r in part]}')
        f.write(f'theorem checked : Safe ({good}) entries :=\n  '+'\n  '.join('cons item'+r['n']+' (' for r in part)+'nil'+')'*len(part))
        f.close()
    root=f'AllRem{k}'
    with open(root+'.lean','w') as f:
        for name in names:print('import '+name,file=f)
        print(f'namespace Sieve.Residual{k}\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000',file=f)
        print('def entries : List ℕ := '+' ++ '.join(name+'.entries' for name in names),file=f)
        proof=names[0]+'.checked'
        for name in names[1:]:proof=f'join ({proof}) {name}.checked'
        print(f'theorem checked : Safe ({good}) entries :=\n  {proof}\nend Sieve.Residual{k}\n#print axioms Sieve.Residual{k}.checked',file=f)
    Path(f'parts{k}.txt').write_text('\n'.join(names+[root])+'\n')
if __name__=='__main__':generate(int(sys.argv[1]))
