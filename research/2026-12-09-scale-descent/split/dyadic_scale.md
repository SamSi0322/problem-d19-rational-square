# The exact dyadic scale condition in the locally variable mixed group

Use v₂(2)=1 on K₂=Q₂(i). Let n>0 be odd, squarefree and congruent to ±1 modulo 8. For a rational marked seed let v²−u²=n, u²+v²=rho², k=u+v and B=(ik²,(i−1)rho k²) on E:y²=x³−n²x. For a prescribed T in E[2](Q), set H=E(Q₂)+[i]E(Q₂). The local coset under consideration is B+T+2H. For global rational shifts on a canonical admissible kernel, the signed Selmer note proves that the shifts indeed belong to such torsion-represented classes; the third dyadic class of E(Q₂)/2E(Q₂) need not be tested for them.

**Theorem.** This locally variable coset attains finite nonzero square scale N(x−ni)/2 if and only if:

- for T=O or (0,0), v₂(u)≥3;
- for T=(n,0) or (−n,0), v₂(v)≥3.

Here v₂(0)=∞. The statement does not replace the closure of the global Mordell–Weil image by a local density assumption.

**Proof.** The seed coordinates u,v are integral at 2: if either has a pole then v²−u²=n forces equal valuations, after which u²+v² has odd valuation and cannot be square. Exactly one of u,v is even, and k and rho are odd units. In the formal parameter z=−x/y at infinity one has

    2E(Q₂) = {points with z in 4Z₂},  2H = {points with z in 4Z₂[i]}.

For the inclusion in the first identity, a rational local double has abscissa (x²+n²)²/(4y²). At a pole x with v₂(x)<0, doubling lowers that valuation by two. At x of positive valuation it has v₂(x) even and v₂(y)≥1, giving v₂(x(2P))≤−4. For x an odd unit and non-torsion, y²=x(x²−n²) has valuation ≥3 and even, hence v₂(y)≥2, while v₂(x²+n²)=1. Again v₂(x(2P))≤−4. The origin and torsion cases are immediate. For the reverse inclusion use the integral formal group: [2](z)=2z+O(z³) since a₁=0. Thus [2](2s)/4=s+2g(s), with g an integral restricted power series on Z₂, a bijection by contraction. This proves the first identity. On the radius v₂(z)≥2 the formal logarithm and exponential are inverse isometries (in logarithm coefficients of degree j the denominator divides j, as they arise by integrating the integral invariant differential). The logarithm commutes with [i] via multiplication by i. Applying the logarithm to the two rational formal groups and adding gives 4Z₂+4iZ₂=4Z₂[i], proving the second identity. The isometry assertion follows also from the contraction for the logarithm minus its linear term on this disk.

Write X=x(B+T). The usual 2-torsion translation formulas give

    X−ni = 2iuk                      (T=O),
            −2inu/k                   (T=(0,0)),
            2n(1+i)vk/(ik²−n)         (T=(n,0)),
            2n(1−i)vk/(ik²+n)         (T=(−n,0)).

Both denominators in the last pair have valuation 1/2 because their common norm k⁴+n² is 2 modulo 8. Thus d=v₂(X−ni)=1+v₂(u) or 1+v₂(v), respectively. Unless infinite, d is a positive integer. In all four cases X is a unit and the cubic equation gives v₂(y(B+T))=1/2: expanding at ni leaves the constant −2in³ of valuation one, with all further terms of valuation ≥2. The same expansion gives v₂(3X²−n²)≥2.

For a nonzero small point H' in 2H let x_H,y_H be its coordinates. Since m=−v₂(x_H)≥4 and v₂(y_H)=−3m/2, the three terms of

    x(B+T+H')−X = ((3X²−n²)x_H−2y(B+T)y_H−X³−n²X)/(x_H−X)²

have valuations at least m+2, m/2+3/2 and 2m. The entire change has valuation at least 7/2. Hence if d≤3 every shifted scale has valuation 2d−1, which is odd, excluding the whole coset.

For d≥4, the two 4-torsion points of abscissa ni have ordinates ±(1−i)n sqrt(n) in K₂, since n or −n is a rational dyadic square. Write U for the one with ordinate nearest to y(B+T). Indeed the ratio of squared ordinates is 1 modulo 2^5 (expand the cubic at ni and divide by −2in³). There is a square root of this ratio in 1+2^4 Z₂[i], by Hensel, so choose the sign with v₂(y(B+T)+y(U))=3/2. When X differs from ni the line through B+T and −U has slope of valuation 3/2−d. The sum (B+T)−U then has z of valuation d−3/2≥5/2 by the addition law. Hence it belongs to 2H. For X=ni the assertion follows by selecting B+T itself. Finally prescribe x=ni+(1+i)2^M with any integer M≥4. The same Hensel and slope calculations produce a point in U+2H with that abscissa. Its scale is exactly 2^(2M). This proves sufficiency.

**Interaction with the existing mod-16 condition.** Every canonical kernel in v24 is congruent to ±1 modulo 16. For any of its rational marked seeds, scale u,v,rho to a primitive positive Pythagorean triple (absolute values, allowing interchange of the legs) with odd integer c such that its leg lengths are |cu| and |cv|. To see that c can be taken odd integral, write the legs as a common rational scale d times a primitive integral Pythagorean pair L₁,L₂. Then d²(L₂²−L₁²)=n. In lowest terms, the numerator of d must have square dividing n, so it is 1; since the primitive legs have opposite parity and n is odd the denominator c is odd. With signed legs U=cu,V=cv, put a=V+U, b=V−U. Their product nc² is positive; each has odd absolute value. Under the primitive Pythagorean parametrization their absolute values have the shapes |(r±s)²−2s²| for coprime opposite-parity r,s, up to order and overall signs. Any prime divisor of either value is prime to s, so 2 is a quadratic residue at that prime. Each of a,b,c is therefore ±1 modulo 8, whence a²,b²,c²≡1 modulo 16. Now ab=nc²≡n modulo 16. For n≡1 this yields a≡b modulo 16 and hence 8|U. For n≡−1 it yields a≡−b and hence 8|V. Thus the existing admissibility condition already forces the even leg to pass the valuation threshold. On such kernels the dyadic torsion bit from the signed Selmer note is both necessary and sufficient for the full locally variable mixed group. This classification leaves possible further restrictions from the global Mordell–Weil closure.
