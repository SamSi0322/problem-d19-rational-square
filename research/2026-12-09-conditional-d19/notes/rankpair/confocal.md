# Opposite-pair labels modulo 16 and simultaneous marked rank jumps

Write A=(0,0), B=(1,0), C=(1,1), D=(0,1). A hypothetical four-distance point has rational coordinates (x,y), positive rational radii r_A,...,r_D and the odd, positive, pairwise coprime squarefree labels m_A,...,m_D of v24 Paper 1, Lemma 2.1. Thus after a common coordinate normalization its integral corner vectors have the form U_j=m_j w_j², Gaussian integers divided by the primitive common denominator Q to recover the plane displacements. We consider the entire plane. No vertex, diagonal, extended edge, or zero diagonal distance difference occurs, by the elementary excluded-line results in v24.

**Uniform numerical theorem.** Each of m_A m_C and m_B m_D is congruent to 1 or 15 modulo 16. Consequently their product, the canonical kernel n, is congruent to 1 or 15 modulo 16.

Take the pair B,D and put s=x+y−1. Choose either t=r_B+r_D or t=r_D−r_B (changing the overall sign is harmless), and let v be the complementary signed difference or sum. Direct subtraction yields 2(x−y)=tv. Set c=t²−2. The three remaining squared functions in this coordinate are

    v² = 2−4s²/c,
    (2r_A)² = t²+2−4s²/c+4s,
    (2r_C)² = t²+2−4s²/c−4s.

Indeed B,D have midpoint on the origin of (s,x−y) coordinates and squared separation 2. The identities follow from r_D²−r_B²=2(x−y) and r_B²+r_D²=1+s²+(x−y)². Substitute the displayed identity for x−y in t²+v²=2(1+s²+(x−y)²). Both signed choices give the same identities.

Let t=T/L be in lowest terms with L>0. For every odd prime p with (2/p)=−1, necessarily p does not divide T. If it did, t is integral and zero modulo p, and c reduces to −2. If s is integral, the last two radicands reduce to 2(s±1)², at least one of which is a nonzero nonsquare. If s has a pole, divide the first radicand by s²; its residue is 2, again impossible. This handles all original coordinate denominators, irrespective of p dividing Q. Thus all odd prime divisors of T split in the quadratic field of √2.

Put m=m_Bm_D. The Gaussian scalar product gives

    (r_B+r_D)²−2 = (4m/Q²) Re(w_B conjugate(w_D))²,
    2−(r_B−r_D)² = (4m/Q²) Im(w_B conjugate(w_D))².

These identities use the common rotation and reflection invariance of the squared real and imaginary parts. Both are nonzero since no rational difference or sum equals √2. Thus, as t runs through our two choices, the signed squarefree part of t²−2 runs through m and −m. Clearing denominators gives T²−2L²=N K² with K an integer (a rational number whose square times a squarefree integer is integral must be integral), where N is m or −m. If T were even, L would be odd and the left side would have odd 2-adic valuation one, impossible. So T is odd for both signs.

Every odd p|K also splits in Q(√2): if p|L, the norm equation forces p|T, contrary to primitivity, and otherwise (T/L)²≡2 mod p. Both T and K are odd, since T²−2L² is odd. Their absolute values are thus products of primes 1 or 7 mod 8, so T²≡K²≡1 mod 16. Since the prime factors of m split in the same field by the corner-label lemma, m≡1 or 7 mod 8. Take the signed sum with N=±m≡7 mod 8. Reduction modulo 8 forces L odd, hence 2L²≡2 mod 16. The equation now yields N≡1−2≡15 mod 16. Apply square symmetry for the other diagonal. For example, this excludes m=7 everywhere although the previously exhibited single-corner elliptic class (7,1) exists over Q. The new congruences and the necessary canonical rank-two condition are compatible in isolation: 1649=17·97 has two admissible factors and the congruent-number curve y²=x³−1649²x has rank two. This example concerns only those necessary conditions.

## A common abscissa and squareclass can survive at opposite directions

Fix rational t>√2 and write c=t²−2=m k² with rational k and odd squarefree m>1. In particular t≠2. For a rational unit direction (a,b) at a corner let σ=a+b, δ=a−b, q=δ². Its elliptic curve is E_q: Y²=(X−σ²)(X−q)(X+q). The necessary marked point of a genuine solution on the confocal ellipse r_B+r_D=t has X+q=t² and two-descent coordinates (m,1). A rational point with exactly that abscissa exists if

    σ²+δ²=2,        c h²=t²−2δ².

Indeed X=t²−q, X−σ²=c, X−q=c h² and one may take Y=t c h. The two adjacent distances on this ray are both rational at each confocal intersection. Explicitly the two radii at the base corner there are

    r_±=(t²σ±t c h)/(2(t²−δ²)).

At either such r the two signed distances are (t±2δr/t)/2, from their sum and difference. This gives the physical positive neighboring distances: each intersection lies on the real ellipse because t>√2 and the complementary difference has absolute value ≤√2. The starting radius may be signed, or the unit direction reversed.

The auxiliary cubic

    W_t : y²=x(x−4c)(x−t²c)

has H=(2c,2c²). For any point Q on it with x=2cδ², x−4c=−2cσ², x−t²c=−c²h², the two displayed equations hold. Conversely these squares give y=±2c²δσh. At H the direction is δ=σ=h=1. Among the full rational two-torsion points the first descent coordinate has only the classes 1 and m. The largest real root has gap c times a rational square from zero, and the two other roots have a negative branch gap. Thus no two-torsion point is divisible by two and H, of first descent coordinate 2m, has infinite order. The odd multiples of H have the same full descent class as H, and are all nonbranch, so they give infinitely many different δ². The corresponding E_q have rank at least two: the usual point G=(0,σq) and the marked point (t²−q,tch) have descent pairs (−1,1) and (m,1). The two-torsion classes with second coordinate one are (1,1),(−2,1); no two-torsion point is divisible by two since the largest branch gap to −q is 2 or 2q. Hence the two points are independent modulo torsion. Smoothness only excludes q=1 and δσ=0, finitely many directions.

This is simultaneous at opposite corners in actual rational plane positions. The points H+2nH are dense in the real component of H (an irrational rotation on a circle); near H the abscissa coordinate is a real local parameter since its ordinate is nonzero. Thus one can choose inward rational directions near the first axis with slope in (0,1), and by interchanging a and b choose inward rational directions near the second axis with slope greater than one. Place the former at A and the latter at C. The two rays meet at one interior rational plane point with positive rational distances from A,C by solving a nonsingular linear system over Q. The two direction curves simultaneously have the prescribed common abscissa X+q=t², squareclass m and rank at least two. One may avoid equal j-invariants by fixing the first direction and discarding finitely many cross-ratio transforms for the second. The fourth-distance condition requires the confocal intersections on the two lines to be the same plane point. The elliptic data alone do not force this. In fact for a fixed smooth first direction only finitely many points along that ray can have four rational distances by Faltings on its genus-five curve, so infinitely many of these interior intersections fail D19.

## Local checks and exact global counterexample

The smooth projective model of the three radical equations above has genus five for rational t>√2, t≠2. All finite roots of the three radicands in s are simple and disjoint over the algebraic closure. Their individual discriminants are nonzero when c and t are nonzero, the first polynomial meets one of the others only when (t²−4)²=0, and the latter two meet only when t²+2=0. Infinity is unramified. Riemann–Hurwitz for the degree-eight multiquadratic map gives 2g−2=−16+6·4=8. The same argument gives smooth geometrically integral good reduction in characteristic p away from primes dividing 2TL(T²−2L²)(T²−4L²)(T²+2L²). At good p≥101, the genus-five Hasse–Weil lower bound p+1−10√p>0 gives a smooth residue point; its local lift can be moved off the finite boundary. Real points occur on the ellipse. For bad and smaller primes, confocal_local.py checks genuine p-adic square witnesses independently in all three radicands, using their valuation parity and residue symbol (unit modulo eight at p=2). An infinity witness means that −1/c is a square, so all sufficiently large p-adic s have three square radicands by openness. These tests prove that the full curves at the following t are everywhere locally soluble:

    t=23/16, m=17;       t=47/33, m=31;       t=17/11, m=47.

At t=47/33 there is nevertheless no rational point anywhere on that projective curve. Indeed the v24 Paper 1 opposite-sum quotient, with v=r_D−r_B as above, has

    x=v², y=4v r_A r_C,
    y²=x(x²+2(3t²−4)x+(t²−4)²).

Here v=0 would require 4s²=2c=62/1089, impossible. For nonzero v the required abscissa is a positive rational square. PARI's exact two-descent upper bound is zero, and the cyclic torsion group of order four has only one nonzero abscissa, 2147/1089, which is not a square. At geometric infinity the first radical would require −4/c to be a rational square, impossible over the reals. This proves a Hasse-principle failure despite the simultaneous marked direction data. Its implication for arbitrary opposite-ray intersections is limited to the attempt with the designated t. A point elsewhere on the two lines could have a different sum. The argument holding one ray fixed above handles the independent existence of infinitely many genuine counterexamples to sufficiency.

At t=23/16 both elliptic curves used in the v24 opposite-sum rank tests have rank one, while the simultaneous direction data and all local tests also pass. A separate Mordell–Weil sieve still rules out the entire genus-five curve at this t:

* W_t(Q) has certified rank one by the accompanying PARI upper bound and the independent elementary proof that H is nontorsion. Its torsion is (Z/2)². Because the first descent character separates H from torsion, H generates the free quotient modulo two and therefore modulo four, regardless of any odd saturation index. Every actual image on W_t of either corner-direction point has the same full two-descent class as H since their abscissas are 2cδ² and their other two coordinates are −2cσ², −c²h². Thus every such point reduces modulo 4W_t(F_89) to H or 3H; no two-primary torsion term occurs. Both cosets together give just three abscissas, 5,21,57. Neither coset contains infinity.
* Independently reduce the three squared functions displayed above, for every s in P¹(F_89). The two abscissas on W_t are 2ct² v²/(4r_A²) and 2ct² v²/(4r_C²) since d=tv/2. At a zero of either denominator the numerator is nonzero by good reduction of the branch forms; the specialization is the elliptic origin. At a pole of s, v² and 4r_A² and 4r_C² all have the same leading coefficient −4/c, so both abscissas specialize to 2ct². Such a pole is possible only if −c is a square modulo 89. All zeros are included in residue square tests, potentially overcounting possibilities. Each coordinate occurs in the globally allowed set for some residue pair, but none of the 14 residue pairs lies in its Cartesian square. Thus the full fiber has no rational point, including the projective boundary. This obstruction uses the two opposite images simultaneously.

confocal_sieve.py and confocal_sieve.gp independently check the full finite enumeration. These Hasse failures do not resolve D19.
