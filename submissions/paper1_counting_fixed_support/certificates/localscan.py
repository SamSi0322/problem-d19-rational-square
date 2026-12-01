"""Finite field tests for a rational point with a prescribed signed pair sum.
At p=3 primitivity and the universal 3|q require the infinity chart.
"""
from math import isqrt

def admissible_residues(p, opposite):
    sqrt = {u: [] for u in range(p)}
    for a in range(p):
        sqrt[a*a % p].append(a)
    w = set()
    for x in range(p):
        for y in range(p):
            roots = [sqrt[((x-u)**2 + (y-v)**2) % p] for u,v in [(0,0),(1,0),(0,1),(1,1)]]
            if p != 3 and all(roots):
                w.update((a+b) % p for a in roots[0] for b in roots[3 if opposite else 1])
            if (x*x+y*y) % p == 1:
                w.add((x + (y if opposite else 0)) % p)
    return w

if __name__ == '__main__':
    primes=[n for n in range(3,200,2) if all(n%p for p in range(2,isqrt(n)+1))]
    for opp in [False,True]:
        for p in primes:
            forbidden = set(range(p))-admissible_residues(p,opp)
            if forbidden:
                print('opposite' if opp else 'adjacent',p,sorted(forbidden))

def check_p11_and_cutoffs():
    assert set(range(11))-admissible_residues(11, True)=={0,5,6}
    assert set(range(11))-admissible_residues(11, False)=={2,9}
    exceptional = {7, 17, 23, 31, 41, 47, 49, 71, 73, 79, 89}
    def split_support(n):
        return n % 2 and all(n%i or i%8 in (1,7) for i in range(2,n+1)
                              if all(i%j for j in range(2,isqrt(i)+1)))
    assert {n for n in range(2,97) if split_support(n)} == exceptional
    assert {49%11,71%11} == {5}
if __name__=='__main__':
    check_p11_and_cutoffs()
