# Two complementary split primes obstruct all Gaussian multipliers

Let K=Q(i), E=E_n:y²=x³−n²x and t(U)=x(U)/n. Suppose a point W∈E(K) satisfies the three rational ratio tests. Write F_+(U)=N(t(U)−i)/2 and F_−(U)=N(t(U)+i)/2. Suppose there are two distinct primes p,q≡5 modulo 8 of good reduction, prime to n, with the following property. At both Gaussian places over p one has t(W)≡i, and at both Gaussian places over q one has t(W)≡−i, with i evaluated at the respective embedding.

Then **no point of Z[i]W+E[2](Q) yields a nonboundary D19 solution**. In fact the same assertion holds with W replaced by any ratio point W' having the same reductions, a condition realized by an entire mixed finite-index progression in the example.

For the proof let T be a geometric point with t=±i. The normalized duplication formula gives 2T=(0,0), which [1+i] kills. Its Gaussian annihilator is ((1+i)^3), since [2i]T≠O. The four maps ±1,±i represent the four units of Z[i]/((1+i)^3); their pairwise differences have (1+i)-valuation at most two. The same assertions hold in odd good reduction, since the displayed abscissas differ and the stated doubling formula holds there. Consequently an odd-norm β sends both pairs of abscissas to the same signed permutation of the pair {+i,−i} at every such prime. In particular β can never identify the opposite input targets at p and q. If the reduced abscissa is εi at both embeddings at a prime l, the value of the *other* scale F_(−ε) is a unit with residue N(2εi)/2=2. This is a nonsquare when l≡5 modulo 8. Between p and q both scale options of [β]W are thus locally obstructed, including for β divisible by a Gaussian prime over p or q. Rational two-torsion changes the normalized abscissa by −1/t, (t+1)/(t−1), or (1−t)/(1+t). On t=±i these maps either fix both targets or interchange them at both primes. The same two-prime argument therefore holds for every two-torsion translate.

For even-norm β=a+ib, a+b is even. The three full-two-descent characters evaluated at the rational roots and composed with the Gaussian norm are homomorphisms; the derivative convention applies at the roots. Both W and [i]W have values (1,2,2) in rational squareclasses. Rational two-torsion has trivial norm classes since its descent values are rational over K. Hence all three classes on [β]W+T are trivial, which prevents the three ratio tests at every nonboundary point.

**Exact example.** Set n=190001, a=27143, b=7, B=(nia/b,n²(1−i)sm/b²) with s²=(a²+b²)/2 and m²=ab/n. Take

    P=(368371249,7070148441600),
    Q=(−147331351503/829921,21571166695919736/756058031),
    W=[5](B−[2](P+Q+[i]P)).

The attached PARI certificate uses exact rational Gaussian coordinates to verify all three ratios and the reductions. The principal scale of W is a 2-adic square (valuation 8 and unit 1 modulo 8). At p=5 the target is −i, and at q=29 it is +i at both Gaussian places. These primes have #E(F_p)=8 and 40 respectively, so every W'∈W+[40](E(Q)+[i]E(Q)) has the same two reductions and still passes the rational ratio tests. The two-prime theorem rules out the complete Gaussian-multiple orbit of every W' in that full mixed progression. This leaves the other mixed progressions undecided.

In the companion asymmetric-contact example at n=50161, the single prime 29 already excludes both scales for every odd-square-norm Gaussian multiplier: one transported scale has odd valuation 3+v_29(Nβ), and the other has nonsquare residue 2. The two complementary orientations above remove the square-norm restriction altogether. They concern a different initial point and kernel.
