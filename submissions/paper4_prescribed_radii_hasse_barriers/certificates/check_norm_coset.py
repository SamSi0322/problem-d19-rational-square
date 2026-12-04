"""Verify a rank-two example in the strict norm converse. Requires SymPy."""

from sympy import QQ_I


N = 161
I = QQ_I(0, 1)
P = (QQ_I(289), QQ_I(4080))
Q = (QQ_I(368), QQ_I(6348))
W0 = (529*I, 8993*(I-1))


def add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x, y = P1
    X, Y = P2
    if x == X and y == -Y:
        return None
    if P1 == P2:
        slope = (3*x*x - N*N) / (2*y)
    else:
        slope = (Y-y) / (X-x)
    z = slope*slope - x - X
    return z, slope*(x-z)-y


def norm(z):
    return z.x*z.x + z.y*z.y


def main():
    assert 8**2 + 15**2 == 17**2 and 15**2 - 8**2 == N
    for x, y in [P, Q, W0]:
        assert y*y == x*(x*x - N*N)
    W = add(add(add(W0, (P[0], -P[1])), (Q[0], -Q[1])), (-P[0], I*P[1]))
    z, y = W
    assert y*y == z*(z*z - N*N)
    assert z == QQ_I(3096168, 1253201) / 24649
    assert norm(z-N*I)*157**2 == 2*1129*552**2
    assert 1129 % 8 == 1
    for prime in (3, 5, 7):
        assert pow(1129, (prime-1)//2, prime) == 1
    assert pow(1129, 5, 11) == 10
    point = (1+I)*z/(z-N*I)
    assert point == QQ_I(-1219)/3387 + I*9837/9032
    for c, numerator in zip([0, 1, I, 1+I], [925, 1405, 299, 1099]):
        assert norm(point-c)*24**2*1129 == numerator**2
    for prime, expected in [(3, 4), (5, 8)]:
        total = 1 + sum((y*y-x*(x*x-N*N)) % prime == 0
                        for x in range(prime) for y in range(prime))
        assert total == expected
    print("n=161, point and four squared distances verified exactly.")
    print("Fourth norm test passes at 2, 3, 5, 7 and fails at 11.")


if __name__ == "__main__":
    main()
