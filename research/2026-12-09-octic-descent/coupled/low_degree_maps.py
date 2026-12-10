"""Projective local checks for the prospective cubic abscissa map."""

def forms(x, z):
    return x*x-2*x*z-z*z, x*x+2*x*z-z*z


def residue_difference(first, second, d):
    x, X = first
    y, Y = second
    a, b = forms(x,X)
    c, e = forms(y,Y)
    return 16*d*(x*x+X*X)*(y*y+Y*Y)*(x*Y-y*X)**2-(a*e-d*c*b)**2


if __name__ == "__main__":
    for prime, exponent in [(3,1), (2,5)]:
        modulus = prime**exponent
        projective = [(i,1) for i in range(modulus)]
        projective += [(1,j) for j in range(0,modulus,prime)]
        values = [residue_difference(x,y,2) % modulus for x in projective for y in projective]
        assert 0 not in values
        print(f"mod {modulus}: {len(values)} projective pairs, no zeros,"
              f" residue counts { {v:values.count(v) for v in sorted(set(values))} }")
