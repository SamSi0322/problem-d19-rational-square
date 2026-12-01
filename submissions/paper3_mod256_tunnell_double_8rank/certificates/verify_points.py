"""Check rational points and completeness among the central-zero inputs."""
import csv
from pathlib import Path
from sys import argv
from escape import bin120, factors, sieve, tunnell
from isogeny_points import verify
def main():
    p=Path(__file__).with_name('points.csv')
    rows={int(v['n']):v['point'] for v in csv.DictReader(p.open())}
    limit=1073569
    r=bin120(limit);spf=sieve(limit)
    zeros={n for n in range(17,limit,16) if n%80 in (1,49) and factors(n,spf) and tunnell(n,r)==0}
    assert set(rows)<=zeros
    for n,pt in rows.items():assert verify(n,pt)
    assert all(n in rows for n in zeros if n<149249)
    from tables import eps
    frontier={p for p in range(17,100001,16) if spf[p]==p and eps(p)==1 and tunnell(p,r)==0}
    fp={int(z['n']):z['point'] for z in csv.DictReader(Path(__file__).with_name('frontier_points.csv').open())}
    assert set(fp)==frontier and len(fp)==119
    for n,pt in fp.items():assert verify(n,pt)
    print('119/119 non-torsion witnesses for the unrestricted 587-prime frontier.')
    print("exact points",len(rows),"of",len(zeros),"zero-coefficient inputs below",limit)
    print("earlier zero inputs covered",sum(n<149249 for n in rows))
    print("unchecked rank cases",sorted(zeros-set(rows)))
if __name__=='__main__':main()
