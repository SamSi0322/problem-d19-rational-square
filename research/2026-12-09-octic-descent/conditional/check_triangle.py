"""Check the two ordinary reductions and the rational CM comparison exactly."""
from fractions import Fraction as F


def abscissa_trace(p, root):
    assert (root * root + 1) % p == 0
    squares = [sum(v * v % p == r for v in range(p)) for r in range(p)]
    count = 1 + sum(squares[(u * (u-1) * (u-root)) % p] for u in range(p))
    return p + 1 - count


def test():
    # A rational model of j=128 is y^2=x^3-x^2+x/2.
    a2, a4 = F(-1), F(1, 2)
    b2, b4, b8 = 4*a2, 2*a4, -a4*a4
    c4 = b2*b2 - 24*b4
    delta = -b2*b2*b8 - 8*b4**3
    j = c4**3 / delta
    assert j == 128
    # Bajolet–Bilu–Matschke, arXiv:1212.0665, Table 1.
    rational_cm = {0, 54000, -12288000, 1728, 287496, -3375, 16581375, 8000,
                   -32768, -884736, -884736000, -147197952000, -262537412640768000}
    assert j not in rational_cm
    print("j =", j, "absent from all 13 rational CM invariants")
    for p, root, disc, conductor, conjugate in [(5,2,-4,2,2),(13,5,-3,4,2)]:
        t = abscissa_trace(p, root)
        tbar = abscissa_trace(p, -root)
        assert t == -2 and tbar == conjugate and t % p
        assert t*t - 4*p == disc*conductor**2
        print(f"p={p}  i={root}  traces=({t},{tbar})  Frobenius field discriminant={disc}")


if __name__ == "__main__":
    test()
