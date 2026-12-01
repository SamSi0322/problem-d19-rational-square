"""Check Paper 3 Theorem 4.1 test ranges and the two competing slice labels."""
from collections import Counter
from math import isqrt
from verify_redei import products,gp

def eps(p):
    v=next(v for v in range(2,isqrt(p//2)+1,2) if isqrt(p-2*v*v)**2==p-2*v*v)
    return 1 if v%4==0 else -1
def char77(p,q):
    v=0
    while isqrt(p+2*v*v)**2!=p+2*v*v: v+=1
    r=next(i for i in range(1,q) if i*i%q==2)
    return 1 if pow((isqrt(p+2*v*v)+v*r)%q,(q-1)//2,q)==1 else -1
items=[]
for p,q in products(120000,2,120000):
    n=p*q
    if n%8!=1: continue
    leg=pow(p,(q-1)//2,q)==1
    if p%8==7:
        if n>30000: continue
        if not leg:p,q=q,p
        s=char77(p,q); key='77'; condition=16*(p%16==15)
    else:
        key='11+' if leg else '11-'
        if leg and n>50000: continue
        e,f=eps(p),eps(q)
        s=1 if e==f else -1
        condition=16*(not (e==f==-1)) if leg else 16*(e==1)
    items.append((p,q,n,key,s,condition))
results=gp([f'print(qfbclassno(-4*{n})," ",qfbclassno(-8*{n}))' for p,q,n,k,s,c in items])
stats=Counter()
for (p,q,n,key,s,condition),line in zip(items,results):
    h,k=map(int,line.split())
    if key=='77':
        assert (h%16==0)==(s==1) and (k%16==0)==(((-1)**((q+1)//8))*s==1)
    elif key=='11-':
        assert h%16==8*(s==-1) and k%16==((n-1)+8*(s==-1))%16
    if key=='11+':
        stats[key,'all']+=1;stats[key,'kill']+=int(h%32==condition)
        continue
    if s!=1:continue
    for tag,admit in [('mod16',n%16==1),('mod80',n%80 in (1,49))]:
        if admit:
            stats[key,tag,'surv']+=1
            stats[key,tag,'kill']+=int(h%32==condition)
print(sorted(stats.items()))
