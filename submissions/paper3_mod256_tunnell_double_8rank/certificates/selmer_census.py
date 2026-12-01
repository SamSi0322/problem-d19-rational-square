"""PARI/GP certificate: r2 = (2-Selmer dimension) - torsion - Cassels pairing rank."""
import argparse, shutil, subprocess
from escape import sieve, factors, bin120, tunnell
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from collections import Counter

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--bound',type=int,default=100000)
    ap.add_argument('--points',action='store_true',help='include only central-zero cases for direct point search')
    ap.add_argument('--all-frontier-primes',action='store_true',help='use p=a²+64b², p=1 mod16, without the mod5 filter')
    ap.add_argument('--workers',type=int,default=4);ap.add_argument('--effort',type=int,default=0)
    ap.add_argument('--output',default='census.csv');ap.add_argument('--retry',default=None)
    opts=ap.parse_args()
    r=bin120(opts.bound); spf=sieve(opts.bound); cases=[]
    allowed=None if opts.retry is None else {int(x.split(',')[0]) for x in Path(opts.retry).read_text().splitlines()[1:] if x.split(',')[5]=='0' and x.split(',')[2]=='0'}
    for n in range(17,opts.bound+1,16):
        if opts.all_frontier_primes:
            from tables import eps
            if spf[n]!=n or eps(n)!=1:continue
        elif n%80 not in (1,49):continue
        if allowed is not None and n not in allowed:continue
        fac=factors(n,spf)
        if not fac:continue
        T=tunnell(n,r)
        if opts.points and T!=0:continue
        cases.append((n,len(fac),T))
    count=Counter()
    def work(piece):
        gp='default(parisizemax,512000000);\n'+'\n'.join('v=ellrank(ellinit([-%s^2,0]),%s); print([%s,v[1],v[2],#v[4],if(#v[4],v[4][1],[])])'%(n,opts.effort,n) for n,k,t in piece)
        proc=subprocess.run([shutil.which("gp"),"-fq"],input=gp,text=True,capture_output=True,check=True)
        lines=proc.stdout.strip().splitlines()
        if len(lines)!=len(piece):raise RuntimeError((len(lines),len(piece),proc.stderr[-1000:]))
        records=[]
        for (n,k,t),line in zip(piece,lines):
            first,lo,hi,num,point=line[1:-1].split(', ',4)
            assert int(first)==n
            records.append((n,k,t,int(lo),int(hi),int(num),point.replace(',',';')))
        return records
    with ThreadPoolExecutor(max_workers=opts.workers) as e: records=sorted(sum(e.map(work,[cases[i::opts.workers] for i in range(opts.workers)]),[]))
    with open(opts.output,'w') as f:
        print("n,omega,T,rank_lower,s4,point_count,first_point_semicolon_delimited",file=f)
        for rec in records:
            print(*rec,sep=',',file=f); n,k,t,lo,hi,num,point=rec
            if hi>=2 and t:count[k,t%64!=0,t%128!=0]+=1
    print('s4>=2 and T nonzero, by omega,64 does not divide T,128 does not divide T:',sorted(count.items()))
    print('central-zero cases without point:',[row[0] for row in records if row[2]==0 and row[5]==0])
if __name__=='__main__':main()
