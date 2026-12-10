"""Exact local square-scale tests at primes split in Q(i), with independent formal variations."""
from collections import Counter
from itertools import product
from math import isqrt

def isprime(q):
    return q >= 2 and all(q % j for j in range(2, isqrt(q) + 1))

def table(p, n):
    roots = {v * v % p: v for v in range(p)}
    inv = [0] + [pow(v, -1, p) for v in range(1, p)]
    iota = min(roots[p-1], p-roots[p-1])
    one_half = inv[2]
    def chi(a):
        return 0 if a % p == 0 else 1 if a % p in roots else -1
    def add(P,Q):
        if P is None: return Q
        if Q is None: return P
        x,y = P
        a,b = Q
        if x == a:
            if (y+b) % p == 0: return None
            s = (3*x*x-n*n)*inv[2*y%p] % p
        else:
            s = (y-b)*inv[(x-a)%p] % p
        z = (s*s-x-a) % p
        return z, (s*(x-z)-y) % p
    group = [None]
    for x in range(p):
        y = roots.get((x**3-n*n*x) % p)
        if y is not None:
            group.extend([(x,y)] if y == 0 else [(x,y),(x,p-y)])
    two = {add(T,T) for T in group}
    four = {add(T,T) for T in two}
    ids = {}
    reps = []
    signs = [[],[]]
    for T in group:
        if T in ids: continue
        index = len(reps)
        reps.append(T)
        coset = [add(T,H) for H in four]
        for V in coset:
            assert V not in ids
            ids[V] = index
        for which, eta in enumerate([iota,-iota]):
            possible = set()
            for V in coset:
                if V is None: possible.add(chi(n))
                else:
                    value = chi(V[0]*inv[n]-eta)
                    possible.update([value] if value else [-1,1])
            signs[which].append(possible)
    assert len(ids) == len(group)
    assert tuple(map(len,[two,four])) == (len(group)//4, len(group)//len(reps))
    diag = sorted({ids[T] for T in two})
    assert len(reps) == 4 * len(diag)
    translates = [[ids[add(T,reps[d])] for d in diag] for T in reps]
    seen = set()
    possible = 0
    bad = []
    for j,k in product(range(len(reps)),repeat=2):
        if (j,k) in seen: continue
        paircoset = list(zip(translates[j],translates[k]))
        assert all(v not in seen for v in paircoset)
        seen.update(paircoset)
        if any(chi(one_half)*s*t==1 for u,v in paircoset for s in signs[0][u] for t in signs[1][v]):
            possible += 1
        else: bad.append((j,k))
    assert len(seen) == len(reps)**2
    return len(group), possible+len(bad), bad, reps

def main():
    summary = Counter()
    for p in range(5,1157,4):
        if not isprime(p): continue
        nonsquare = next(k for k in range(2,p) if pow(k,(p-1)//2,p) == p-1)
        for tag,n in [('+',1),('-',nonsquare)]:
            order, total, bad, reps = table(p,n)
            summary['p,t'] += 1
            summary['cosets'] += total
            summary['empty'] += len(bad)
            if bad:
                print(f'p={p} n_character={tag} representative_n={n} order={order} cosets={total} excluded={len(bad)}')
                print(' representatives in E(F_p)/4E(F_p):',reps)
                print(' excluded pairs of representative indices:',bad)
    print('tested prime/twist pairs:',summary['p,t'])
    print('tested cosets:',summary['cosets'])
    print('excluded cosets:',summary['empty'])

if __name__ == '__main__':
    main()
