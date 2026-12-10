# Exact squareclasses on the product-square surface

In primitive integer plane coordinates (X,Y,L), L>0, let U_j=X+iY−L c_j, N_j=|U_j|². Work away from vertices. The only geometric hypothesis is that R=√(∏N_j) is an integer. Put P=∏U_j, n=sf(2(R+Re P)) if the argument is positive, using the minus chart otherwise. Here sf is positive squarefree part. Write n_o for its odd part, and put

    T=X²+Y²−L(X+Y),       d=sf(gcd(L,N_A)),
    b=2^[L odd] · n_o/gcd(n_o,|T|).

Unconditionally, if s_j=sf(N_j), then

    gcd_j s_j = d,         lcm_j s_j = db,         ∏_j s_j = d⁴b².

Thus all four distances are rational precisely at d=b=1. For even L and mixed coordinate parity, n is odd, so the two remaining tests on this surface are that n divides T and gcd(L,N_A) is a perfect square. This formulation needs no distance to be known rational. If the prime factors of n are all inert in the Gaussian field, the first test is automatic. The other test is substantive even in that case.

## Proof

The chart identities (P+R)²=2(R+Re P)P and (P−R)²=−2(R−Re P)P give [P]=[n] in the Gaussian field. At odd p|L at least one prime over p sees every U_j as a unit, by primitivity. Thus p does not divide n. An inert p|L does not divide any N_j either. At a split p|L the possible nonunit valuations of the U_j at the other Gaussian prime all equal a common value <e=v_p(L), or their minimum is e and at most one is larger (the differences of distinct corners are units at odd primes). Since P has even valuation there, any excess of this last valuation over e is even. This proves that any of the four norm valuations has the parity of min(e,v_p(N_A)), exactly the p-part of d.

Away from 2L, the valuation proof of the anchored theorem in ../effective/synchronization_defect.md works without an anchor. At a split p|n the two Gaussian primes mark one corner each. Distinct marks give precisely two odd norm valuations and exactly correspond to p not dividing T; coincident marks give four even norm valuations. When p does not divide n all norm valuations are even. Inert primes have even norm valuations, and every inert p|n forces an actual corner modulo p, so that p divides T. This identifies all odd prime contributions.

If L is even and X,Y have different parity all four norms are odd, and the Gaussian dyadic unit calculation in the manuscript gives n odd. If L is even and both coordinates are odd then every N_j is 2 modulo 4, and 2 divides d. If L is odd, of the four norm vectors one is odd-odd, one is even-even, and two have opposite parities. The odd-odd vector has norm valuation one, and each mixed one has valuation zero. The product-square assumption forces the valuation for the even-even one to be odd too. Hence 2 appears in precisely two s_j's and only in b. At all primes d and b are coprime and squarefree. These three possible patterns (four, two, or zero odd valuations) establish all three formulas.

The two exact sample points are in constructive_test.py. The point with n=161 comes from a Mordell–Weil coset construction in ../rankpair/inert_cosets.md. The numerical checks in product_classes.py include odd denominators, both dyadic possibilities for even denominators, both signs of the chart, the circumcircle and points without a single rational distance.
