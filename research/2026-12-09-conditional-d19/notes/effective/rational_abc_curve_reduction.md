# The kernel-height theorem from rational abc and weak Bombieri–Lang

Assume weak Bombieri–Lang only for the signed four-distance surface over Q, namely non-density of its rational points, and ordinary abc only for rational triples. Every physical four-distance point of canonical kernel n satisfies

    h([1:x:y]) ≤ C(1+log n)

for a single C. The constants and the finite exceptional curves are not made effective here. The curve-by-curve part, including its exact exponent below, needs only rational abc and applies to any given Q-curve in the signed surface. This strengthens the assumption for the all-locus part of kernel_height.md.

**A rational square-class function.** Work with positive signed distances r_A,r_B,r_C,r_D, the Gaussian coordinate z=x+iy and t=iz/(z−1−i). Let s denote its coefficient conjugate so s is the complex conjugate of t at rational points. Write f=t³−t, and define on the signed surface

    R=2 r_A r_B r_D/r_C³,   Δ₊=2(R+Re f),   Δ₋=2(R−Re f).

Here Re f means the rational function (f(t)+f(s))/2; function-field conjugation acts on coefficients. The four distance equations imply f·conj(f)=R². Sources and the normalization of the squarefree kernel are as in kernel_height.md. For physical points f=n(g+ih)² with g,h rational and f≠0, R>0. Hence R=n(g²+h²) and

    Δ₊=4n g²,                 Δ₋=4n h².

At least one is nonzero, and its squareclass in Q is exactly n. Over the function field we have (f+R)²=Δ₊f and (f−R)²=−Δ₋f.

**The curve cover.** Let B denote the smooth projective normalization of a geometrically integral Q-curve in the signed surface not contained in the excluded plane boundary or circumcircle, and use a chart with Δ nonzero. Outside finitely many points the chart is defined. Adjoining √Δ gives a cover C→B. Its geometric components map nonconstantly to the fixed kernel surface Y₁ after extension to the algebraic closure: the two elliptic square roots of f and its conjugate are (f+R)/√Δ and their coefficient conjugates, using i(f−R)/√Δ on the minus chart; the norm-cover coordinate is √2/r_C over this constant field. The formulas for z,w give back the original plane point, so the map's image is a curve meeting the physical open. By the v24 Paper 2 classification, its smooth projective genus is at least two. Riemann–Hurwitz gives genus ≥2 also for each geometric component of C. In particular if B has genus zero or one, the cover is geometrically connected; a split geometric cover would have components of genus equal to that of B. Let D be its reduced geometric branch divisor on B, defined over Q, and g_C the genus of the connected cover. Then

    A = K_B+D/2,       deg A = g_C−1 >0.

**Truncation.** At primes outside a fixed finite set, proper smooth models exist, the components of D are disjoint over an unramified extension, and the divisor of Δ has odd multiplicity exactly at D. More explicitly subtract D from div Δ to get twice a rational integral divisor, and spread out the equality after removing finitely many primes. For a rational b∈B outside the supports involved, m_p is its nonnegative intersection multiplicity with D. The parity of v_p(Δ(b)) is m_p modulo 2. Since Δ(b) is n times a rational square, m_p odd implies p|n. Thus 1_{m_p>0}≤m_p/2+1_{p|n}/2. Finite bad primes contribute boundedly to truncated counting. Summing with log p yields

    N¹_D(b) ≤ ½ h_D(b)+½ log n+O(1).

Indeed the sum of all nonnegative good-prime local multiplicities times log p is at most h_D(b)+O(1) since D is effective, and local heights at the omitted places are uniformly bounded below there.

**Rational abc on B.** For every ε>0 the curve consequence of ordinary Q-abc is

    h_{K_B+D}(b) ≤ N¹_D(b) + ε h_A(b) + O_ε(1).

For completeness choose a Belyi map β:B→P¹ over Q that sends D into {0,1,∞}. Such a map is constructed by composing a Q-morphism to P¹ with a Q-polynomial Belyi construction sending its branch values and the images of D to those three points. Put D'=(β*{0,1,∞})_red. Riemann–Hurwitz gives K_B+D' linearly equivalent to β*O(1), and outside finitely many primes rational evaluation identifies the truncated counting for D' with that of the three marks downstairs. Apply rational abc to β(b). Subtract the heights of D'−D and use N¹_{D'−D}≤h_{D'−D}+O(1); choose the abc epsilon small enough since h(β(b))≤c h_A(b)+O(1) by positive degree. This gives the displayed inequality. A standard reference is Machiel van Frankenhuijsen, “The ABC Conjecture Implies Vojta’s Height Inequality for Curves,” J. Number Theory 95 (2002), 289–302, https://www.sciencedirect.com/science/article/pii/S0022314X01927696 .

Combining yields (1−ε) h_A(b)≤½log n+O_ε(1). Plane height is bounded by a fixed multiple of h_A+O(1) on each connected case. For B of genus at least two, one can simply use Faltings; B(Q) is finite unconditionally. Under weak Bombieri–Lang, the physical signed points are contained in finitely many curves and points. Distinct geometric conjugate components only meet in finitely many points, and points at singularities or indeterminacy lie in finite subsets. Apply the preceding bound to their geometrically integral Q-components of genus at most one. Taking a maximum proves the claimed all-locus estimate.

**Intrinsic obstruction to a strict exponent gap.** On a fixed B with geometrically connected cover denote by d the degree of t:B→P¹. Its coefficient conjugate s has the same degree, since B is geometrically integral over Q. Assume t is nonconstant; if t or s were constant then both are and the plane projection is constant, impossible on an affine signed curve since the plane projection is finite. For each ε>0, degree comparison with A gives the sharper implication

    h(t(b)) ≤ [d/(2(g_C−1))+ε] log n + O_ε(1).

In fact for any η>0 a positive multiple of ((d/(g_C−1)+η)A−t*O(1)) has positive degree if η is rational, so its height is bounded below, and then one lets ε be prescribed. The coefficient cannot overcome the critical lower bound h(t)≥½log n on a curve B with genus g_B≤1. Here is a geometric proof independent of both conjectures.

The branch points of C→B over the algebraic closure are precisely points where f(t) has odd valuation, because Δ and f represent the same geometric squareclass (up to the constant −1 on the minus chart). Thus they lie over t=0,−1,∞,1, and the corresponding corner z=c_j has odd contact. The individual signed distance equations are (z−c_k)(w−conj(c_k))=r_k² with w=x−iy. At such a point z=c_j the function w cannot have an odd-order pole, by using any k≠j. If w has an even-order pole, or is finite and w≠conj(c_j), the j-th equation contradicts the odd contact of z−c_j. Thus w=conj(c_j), and the corresponding s-mark is exactly the same t-mark at that point. All geometric branch points are in the pullback of the diagonal t=s. Its degree is 2d and it is not identically zero, since the physical circumcircle is excluded. Therefore

    #D ≤ 2d,       g_C−1 = 2g_B−2+#D/2 ≤ d+2g_B−2.

For g_B=1 the coefficient d/(2(g_C−1)) is ≥1/2; for g_B=0 it is strictly greater. Thus even taking ε arbitrarily small in rational abc, the height estimate obtained from this specific double cover on any putative low-genus rationally populated exceptional curve is compatible with the determinant lower bound. The argument bounds this method's coefficient; it does not establish existence of even a single physical point or exclude further arithmetic constraints.

**An interior point illustrating the missing lift.** The rational point (57/200,22/25) has distances (37/40,11√17/40,29/40,3√17/40) to A,B,C,D. Both elliptic square roots and the norm coordinate occur over Q(i,√2,√561), because Δ₊=1004326884/594823321 has squareclass 561. Hence the point meets the nondegenerate plane open on the fixed kernel surface over a quadratic extension of K₀ while two distances are irrational. The prime divisors 3 and 11 of 561 violate v24’s full admissibility conditions, so this example checks only the one-way lifting implication. check_quotient_counterexample.py verifies all identities, with exact output in quotient_counterexample.out.
