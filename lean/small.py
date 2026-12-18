from pathlib import Path
p=Path('Small.lean').open('w')
def out(s):print(s,file=p)
out('import Basic\nnamespace Sieve.Small\nset_option maxRecDepth 100000\nset_option maxHeartbeats 10000000')
for j in range(64):
    out(f'theorem b{j} : batch {128*j} {128 if j<63 else 127} (List.range\' 1 14) = true := by decide +kernel')
out('theorem small14 {n : ℕ} (hn : 1 < n) (ho : n % 2 = 1) (hu : n ≤ 16384) : Certify.Good 14 n := by')
out('  let i := (n-3)/2\n  have lt : i < 8191 := by unfold i; omega\n  have e : n = 2*i+3 := by unfold i; omega\n  rw [e]')
def go(a,b,sp):
    if b-a==1:
        out(sp+f'exact within _ _ b{a} i (by omega) (by omega)')
        return
    m=(a+b)//2
    out(sp+f'by_cases h{m} : i < {128*m}')
    for l,r in [(a,m),(m,b)]:
        out(sp+'·')
        go(l,r,sp+'  ')
go(0,64,'  ')
out('end Sieve.Small\n#print axioms Sieve.Small.small14')
