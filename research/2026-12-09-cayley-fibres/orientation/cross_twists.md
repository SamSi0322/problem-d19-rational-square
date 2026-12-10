# Two coupled congruent-number twists and their explicit prime orientations

Write d(x)=x⁴−6x²+1 and 0<a,b<√2−1 with a≠b. Suppose d(a)=n q_a², d(b)=n q_b² for positive rationals q_a,q_b and positive squarefree n. A physical pair must have m=s² for one of the two numbers

    4m=(1+a²)(1+b²)+εn q_a q_b,     ε∈{−1,+1}.

The previous packet proves the converse with the same open-domain hypotheses.

**Proposition.** Both positive squarefree integers obtained from 2nab and 2n(1−a²)(1−b²) must be congruent numbers. More precisely each congruent-number elliptic curve has a nontorsion rational point explicitly induced by the same scale. These twists depend on both traces.

Let x=1+a² and y=1+b². Since x²−8a²=n q_a², and similarly for b, expansion gives

    m²−4a²b² = n (x q_b+εy q_a)²/16.

The right side is positive. For the negative sign, a zero would imply a/(1+a²)=b/(1+b²), impossible since a,b are distinct in (0,1). Consequently m>2ab (m is positive). Writing T=(x q_b+εy q_a)/4, the rational point (n s²,n²sT) belongs to E_{2nab}: Y²=X³−(2nab)²X and has nonzero ordinate. Replacing a rational parameter by its positive squarefree part changes E by rational coordinate scaling. For any nonzero rational parameter D, E_D(Q)_tors=E_D[2]: rational halves of its nonzero two-torsion fail the full two-descent root-difference criterion (use the largest root for the only possibility; |D| and 2|D| cannot both be squares). For each odd prime ell use Dirichlet to choose a good p≡3 mod4, p≡1 mod ell. Pairing cubic values at X and −X gives #E_D(F_p)=p+1, prime to ell. Thus no rational odd torsion occurs. A nontorsion point on E_D is equivalent to a rational right triangle of area |D|.

For the second twist replace a,b by a'=(1−a)/(1+a), b'=(1−b)/(1+b), and s by s'=2s/((1+a)(1+b)). The symmetric scale equation is preserved, as verified by direct substitution. One has d(a')=−4d(a)/(1+a)⁴, similarly for b. The same algebra now gives a point with nonzero ordinate on E_{−2na'b'}, since the common signed squareclass is −n; a',b' are still distinct in (0,1), and the possible vanishing of T is excluded by the same argument. More explicitly, equality (1+a'²)|q'_b|=(1+b'²)|q'_a| with d(c')=−n(q'_c)² also forces a'/(1+a'²)=b'/(1+b'²). The squarefree absolute parameter is the squarefree part of 2n(1−a²)(1−b²).

**Independent exclusion.** For a=1/4, b=80/233, n=161, both reflection Jacobians from the preceding packet have exact rational rank one. The negative sign is square over both Q₂ and Q₃. The two coupled twists have parameters 375130 and 25700430, with exact algebraic ranks zero and one. Thus the first new rank condition genuinely excludes a marked pair surviving both reflection ranks and the common 2/3 sign. For a=1/4,b=8/25,n=161 the new curves have parameters 161 and 301070 with ranks two and one. Here the first curve has independent points (−63,1176) and (289,4080), and the second has (−53412436/841,1808839644612/24389). Thus universal failure of at least one new rank condition on all marked pairs is false. In every positive rank assertion the exact GP certificate checks explicit rational points by the curve equation and independence modulo two and rational torsion via full Kummer squareclasses. It uses the upper bound returned by ellrank only; it does not use a parity prediction as a lower bound. Neither example asserts that the previous full sieve left the pair open.

## Odd prime support for the descended point itself

The four positive rational quantities below have squarefree odd parts supported on n, already for rational m of either branch (no square assumption). Put A=1+a²b², B=a²+b². They are A−m, m−B, m+2ab, m−2ab. Indeed m>2ab as above, A−m>0 from m<(1+a²)(1+b²)/2<1, and (A−m)(m−B)=m²−4a²b² by expanding the scale equation. Each of the two indicated product pairs therefore has squareclass n.

Here is an exact rule for the primes in each factor. Use K=Q(√2), c=1+√2, and compare the two primes of K over each odd p|n; each p splits since d(a)≡0 mod p implies (a²+1)²≡8a² mod p with a a p-unit. At p|n, the factor c²−a² has odd valuation at exactly one of these primes. Its conjugate is separated by the unit 4√2, and the valuations in its norm d(a) have odd total. Define its type at p to be that prime, and compare the types of a and b. Then

* p divides the odd squarefree part of A−m exactly when the types differ. The part of m−B is complementary.
* Instead use type factor 1+a²+2√2 a, whose norm is again d(a). The p-types of a,b for this second choice differ exactly at the odd prime factors in the squarefree part of m+2ab. Again m−2ab gives the complementary set.

For the first statement, X=(c²−a²)(c²−b²)/c² satisfies X=3A−B+2√2(1−a²b²), N(X)=d(a)d(b)=q² with q=nq_a q_b. Thus 4(A−m)=(X−εq)²/(2X). Since 2 is square in K, the K-squareclass is exactly that of the two type factors multiplied. For the second statement, use X=(1+a²+2√2a)(1+b²+2√2b), whose real part is (1+a²)(1+b²)+8ab and norm is q². Then 4(m+2ab)=(X+εq)²/(2X). A real part means the average (X+conjugate X)/2. In both cases the norm-trace identity applies to the nonzero real numbers under consideration. At odd p not dividing n, a p-integral input has norm of even valuation, and at most one of the two conjugate factors can vanish at a given prime (for the second factor simultaneous vanishing would force 4√2a and 1+a² both zero). For nonintegral input the leading quadratic term has even valuation. Since K/Q is unramified at odd primes this proves the support claim and the stated orientation rule. Both signs give the same odd prime partitions, although factors of two may differ.

In particular off 2n these four quantities are units times squares at every prime. If m=s² and an odd p∤2n divides ab to odd valuation, the two numbers m±2ab must both be nonzero local squares. Indeed their valuations are even; comparison with v_p(s²) forces that valuation below v_p(2ab), which is odd, so their ratios to s² are in 1+pZ_p. Thus all such primes must split for both explicit squareclasses computed above. Equivalently if δ_± is the positive squarefree part of m±2ab then (δ_−,2ab) and (δ_+,−2ab) must both vanish in Br(Q), since s²−δ_± z²=∓2ab for rational z. These provide tests on actual trace pairs with moving primes, and do not force a contradiction in general.
