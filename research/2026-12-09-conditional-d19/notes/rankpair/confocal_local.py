"""Exact local witnesses on three explicitly named confocal curves."""
from fractions import Fraction
from math import gcd
from sympy import factorint, primerange


def square_in_local_field(value, prime):
    """Return true only for a nonzero square in Q_p."""
    if not value:
        return False
    numerator, denominator = value.as_integer_ratio()
    valuation = 0
    while numerator % prime == 0:
        valuation += 1
        numerator //= prime
    while denominator % prime == 0:
        valuation -= 1
        denominator //= prime
    modulus = 8 if prime == 2 else prime
    residue = numerator * pow(denominator, -1, modulus) % modulus
    return valuation % 2 == 0 and (
        residue == 1 if prime == 2 else pow(residue, (prime - 1) // 2, prime) == 1
    )


def radicands(t, s):
    v_squared = 2 - 4 * s**2 / (t**2 - 2)
    return (v_squared, v_squared + t**2 + 4*s, v_squared + t**2 - 4*s)


def check_fiber(t, m):
    top, bottom = t.as_integer_ratio()
    c = t*t - 2
    assert Fraction(c/m).numerator >= 1
    from math import isqrt
    for component in (Fraction(c/m).numerator, Fraction(c/m).denominator):
        assert isqrt(component)**2 == component
    bad = {2}
    for value in (top, bottom, top**2-2*bottom**2, top**2-4*bottom**2, top**2+2*bottom**2):
        bad.update(factorint(abs(value)))
    tested = sorted(bad | set(primerange(2, 101)))
    print(f't={t}  mark={m}  bad={sorted(bad)}')
    for p in tested:
        if square_in_local_field(-1/c, p):
            print(p, 'infinity')
            continue
        candidates = [Fraction(0), t, -t, t*t, t/c, t*t/4, c/4, 1/c]
        for scale in (1, t/p, t, Fraction(1,p), p, Fraction(1,p*p), p*p):
            candidates.extend(Fraction(i)*scale for i in range(min(256,max(32,3*p))))
        witness = next((s for s in candidates
                        if all(square_in_local_field(f, p) for f in radicands(t,s))), None)
        assert witness is not None, (t,p)
        print(p, witness)
    print(f'{len(tested)} explicit places; all other finite places good and >=101')


def check_residue_lemma():
    def character(a):
        return 1 if a % 8 in (1,7) else -1
    count=0
    for u in range(1,32,2):
        for v in range(1,32,2):
            for a in range(1,16,2):
                for b in range(16):
                    top=u*(a*a+2*b*b)+4*v*a*b
                    assert character(top)==character(u)
                    if character(top)==1:
                        assert (u*u-2*v*v)%16==15
                    count+=1
    print('Dyadic norm identity instances', count)
    print('Signed sum split numerator test over inert residues')
    for p in [3,5,11,13,19,29]:
        squares={z*z%p for z in range(p)}
        assert 2 not in squares
        assert all(not {2*(s+1)**2%p,2*(s-1)**2%p}<=squares for s in range(p))


if __name__ == '__main__':
    check_residue_lemma()
    for pair in [(Fraction(23,16),17),(Fraction(47,33),31),(Fraction(17,11),47)]:
        check_fiber(*pair)
