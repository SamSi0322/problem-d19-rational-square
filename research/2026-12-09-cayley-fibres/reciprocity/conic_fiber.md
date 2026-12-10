# A simultaneous global realization of the two involution targets on an everywhere locally soluble fiber

The normalized model uses z>2, k=2/z, lambda=(z+2)/(z−2). Its radius fiber is the simultaneous square-root cover of the t-line given by the four functions

    1+t+k, 1+t−k, 1−(1−k²)/t+k, 1−(1−k²)/t−k.

On M_m with equation y²=x(x−d)(x−d(1+m)/2), d=m(1+m), the relevant full 2-descent coordinates are the classes of x and x−d. For every primitive mark (H,K,R,C), K>H>0, put

    z=2K/H,  m=(K+H)/(K−H),  r=R/(K−H).

Then r²=(m²+1)/2 and m=n(C/(K−H))². Conversely any m>1, r>0 satisfying this conic and having squareclass n supplies a mark: (h,k,rho)=((m−1)/2,(m+1)/2,r) divided by the positive square root of m/n. The point on M_m with x=m², y=m²r satisfies x−d=−m, x−d(1+m)/2=−m r². Its Kummer pair is (1,−m). Replacing (m,r) by (1/m,r/m) realizes the second target simultaneously.

For (H,K,R,C)=(6960,20449,21601,1), the two targets therefore occur at z=20449/3480, lambda=27409/13489 and n=369720001. Here 3 divides the reduced denominator of z. The kernel is squarefree: 369720001=7·41·47·27409 with 27409 prime (trial division suffices). The provided self-contained Python program checks this mark and both elliptic-curve points exactly. It also certifies local solubility of the smooth projective lifted fiber at every place, as follows.

For the real place, large positive t makes the four real functions positive. At the primes p≤331 and at every prime dividing 2PQ(P−2Q)(P+2Q) for z=P/Q, the program prints a rational t at which all four values are nonzero local squares. It checks the valuation parity and the exact unit criterion separately at p=2 and at odd primes. For every other prime p, zero, infinity and the four finite points ±1±k are distinct in the residue field. Each finite zero of a radicand other than zero is unique to that radicand, giving linear independence of the four squareclasses over the algebraic closure of the residue field. The normalization is geometrically connected and its degree-16 map to the line has six branch points with inertia 2. In odd residue characteristic, at each branch section after étale extension the normalization is obtained by adjoining the square root of a uniformizer, since units have étale square roots. Thus it is a smooth proper model with genus 9 by Riemann–Hurwitz. Hasse–Weil gives at least p+1−18√p>0 points on its special fiber. Smooth lifting gives a local point of the generic fiber; its local disk contains points outside all zeros and poles. This proves the asserted solubility.

This example does not solve the original problem. Indeed L_lambda has PARI rank interval [0,0]. The example demonstrates that a mark, everywhere local solubility and both global involution Kummer classes can hold together. Exact sources and data are conic_fiber.py and conic_fiber.out.

Two further exact fibers in conic_fiber.py satisfy every local test in this argument and the two global rational Kummer requirements:

| z | lambda | positive squarefree n |
|---|---|---|
| 37173409/12105960 | 61385329/12961489 | 795645266594881 |
| 62173225/8498076 | 79169377/45177073 | 3576640724093521 |

In the order E_n,L_lambda,L_(1/lambda),M_lambda,M_(1/lambda),N_lambda, define L_t by y²=x(x+1)(x−t) and N_t by y²=x(x+t)(x+t((t+1)/(t−1))²). confirm_ranks.gp verifies both displayed M points have infinite order. All three remaining auxiliary factors in each of the two cases return a PARI 2.17.4 ellrank interval [1,1] with zero known points. The marked E_n returns [2,2] with one known point. Supplying the M points, their intervals are [2,2] in the first case and [1,3] in the second. In these data a lower bound exceeding the number of supplied independent points is conditional on the parity comparison (entailed by finiteness of the 2-primary Tate–Shafarevich group). Specifically the PARI implementation derives that increment from parity of the difference with the descent bound;  the rank-one factors have no exhibited nontorsion point in this computation. See the PARI project source basemath/ellrank.c, instructions setting mwrank and incrementing it in the odd-difference case, and J. Cremona's correspondence to the project on 9 February 2021. Rerunning with effort 5 did not locate the missing points. Thus if the relevant 2-primary Tate–Shafarevich groups are finite, the rank filters including rank(E_n)≥2 survive these examples. Solubility everywhere locally, the mark, and the two explicit rational involution Kummer classes with infinite order are unconditional here.

Source for the parity distinction: https://pari.math.u-bordeaux.fr/archives/pari-dev-2102/msg00007.html and https://pari.math.u-bordeaux.fr/lcov-report/basemath/ellrank.c.gcov.html .

Subsequent coupled-squareclass work in this research session excludes both large z above already on their genus-17 twists: each candidate common w-class is locally obstructed somewhere. This coexists with local solubility of the genus-nine curve, which allows its local w-classes to vary independently. Subject to finite 2-primary Tate–Shafarevich groups, the first candidate realizes the full refined rank signature 2,1,1,2,2,1 while failing this coupled test. The unramified-cover family in the accompanying research goes further and supplies genuinely marked fibers surviving a fixed w-class at every place.
