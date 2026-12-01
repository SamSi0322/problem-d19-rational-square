"""Find and check exact points on E_n via its three 2-isogenous curves; CSV for retries."""
import argparse,csv,subprocess
from fractions import Fraction
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys
def verify(n,point):
    x,y=map(Fraction,point.strip('[]').split(';'))
    return bool(y and y*y==x*(x-n)*(x+n))
def run():
    ap=argparse.ArgumentParser();ap.add_argument('input');ap.add_argument('out')
    ap.add_argument('--bound',type=int,default=1073569);ap.add_argument('--effort',type=int,default=0)
    ap.add_argument('--workers',type=int,default=4);ap.add_argument('--height',type=int,default=0)
    p=ap.parse_args()
    rows=[row for row in csv.DictReader(open(p.input)) if int(row['n'])<=p.bound and int(row['T'])==0]
    missing=[int(row['n']) for row in rows if int(row['point_count'])==0]
    gpfn=r"""
findpt(n,eff,h)={my(a,b,B,E,pts,z,xf,yf,xp,yp,cs,qp,v);for(j=1,3,my(t=[0,n,-n][j]);a=3*t;b=3*t^2-n^2;B=a^2-4*b;E=ellinit([0,-2*a,0,B,0]);pts=ellrank(E,eff)[4];if(h && !#pts,cs=ell2cover(E);for(i=1,#cs,qp=hyperellratpoints(cs[i][1],h,1);if(#qp && qp[1][2]!=0,v=substvec(cs[i][2],[x,y],qp[1]);if(v[2],pts=[v];break))));for(k=1,#pts,z=pts[k];xf=z[1];yf=z[2];if(xf!=0,xp=t+(xf-2*a+B/xf)/4;yp=yf*(1-B/xf^2)/8;if(yp!=0 && yp^2==xp*(xp^2-n^2), return([xp,yp])))));return([])};
"""
    def work(chunk):
        inp='default(parisizemax,512000000);\n'+gpfn+'\n'+'\n'.join(f'print(findpt({n},{p.effort},{p.height}))' for n in chunk)
        proc=subprocess.run(['gp','-fq'],input=inp,text=True,capture_output=True)
        lines=proc.stdout.strip().splitlines() if chunk else []
        if len(lines)!=len(chunk):raise RuntimeError((proc.stderr[-1000:],len(lines),len(chunk)))
        result={}
        for n,line in zip(chunk,lines):
            if line!='[]':
                point=line.replace(',',';');assert verify(n,point)
                result[n]=point
        return result
    with ThreadPoolExecutor(max_workers=p.workers) as e:
        new={}
        for bits in e.map(work,[missing[i::p.workers] for i in range(p.workers)]):new.update(bits)
    fields=list(rows[0])
    with open(p.out,'w') as f:
        w=csv.DictWriter(f,fieldnames=fields);w.writeheader()
        for row in rows:
            n=int(row['n'])
            if n in new:row['point_count']=1;row['first_point_semicolon_delimited']=new[n]
            if row['first_point_semicolon_delimited']!='[]':assert verify(n,row['first_point_semicolon_delimited'])
            w.writerow(row)
    rem=sorted(set(missing)-set(new));print('total zero:',len(rows),'new points',len(new),'remaining:',len(rem),'earliest',rem[:12])
if __name__=='__main__':run()
