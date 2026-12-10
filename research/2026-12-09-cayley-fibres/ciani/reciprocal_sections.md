# Simultaneous marked reciprocal sections at an everywhere locally soluble genus-nine fibre

For the curves
\[
 M_t:\ Y^2=X(X-D)(X-D(1+t)/2),\qquad D=t(1+t),
\]
the prescribed class in the first two coordinates of rational two-descent is \((1,-t)\) in rational squareclasses. On the conic
\[
 t^2+1=2r^2
\]
the point \((X,Y)=(t^2,t^2r)\) realizes it, because \(X-D=-t\) and \(X-D(1+t)/2=-tr^2\). On the reciprocal twist take \(t'=1/t,\ r'=r/t\); the squareclasses of \(-t'\) and \(-t\) agree. Exclude \(t=0,\pm1\) to have a nonsingular curve. The conic is rational, with \(t=(2k^2-4k+1)/(2k^2-1)\) by projection from \((1,1)\).

The physical-base relation is \(t=(z+2)/(z-2)\), so the section condition is equivalently \(z^2+4\) a square. A rational family for which the numerator of reduced \(z\) is also a square is obtained from coprime positive \(m,n\) with \(m^2-n^2\) a square, by \(z=(m^2-n^2)/(mn)\). These \(m,n\) are hypotenuse and leg in a primitive Pythagorean triple. Taking \(m=145,\ n=24\) gives
\[
 z=20449/3480,\qquad t=27409/13489,\qquad r=21601/13489 .
\]
The positive squarefree class of \(t\) is \(369720001\), represented below by \(n_0\). Both displayed points have infinite order. On the congruent number curve \(y^2=x^3-n_0^2x\) the certificate checks the infinite-order point \((466603201,6148726378080)\) and the algebraic rank upper bound two. PARI returns [2,2,2] in its first three rank fields and one explicit point. This note credits the witnessed lower bound one. The independent \(L_t\) and \(N_t\) rank conditions from the same genus-nine reduction both fail at this parameter, by exact rank-zero upper bounds.

Here is the everywhere-local assertion being certified. The genus-nine fibre over \(z\) has the affine chart where the four functions
\[
 1+u+k,\quad 1+u-k,\quad 1-(1-k^2)/u+k,\quad
 1-(1-k^2)/u-k,\qquad k=2/z
\]
must all be squares. At \(u=3\) they are positive. At every prime \(p\le331\) and every prime dividing \(2P Q(P^2-4Q^2)\), \(z=P/Q\) reduced, the Python certificate gives a rational \(u\) for which all four are nonzero \(p\)-adic squares. It checks even valuation and the residue square condition (unit \(1\bmod 8\) for \(p=2\)).

For all other primes \(p>331\) the normalized cover of the \(u\)-line has good reduction. Indeed it is the tame elementary abelian multiquadratic cover with the distinct branch sections \(0,\infty,-1-k,-1+k,1-k,1+k\); distinctness also requires verifying the two branch pairs do not collide when \(k=0,\pm1\), which the stated set of bad primes includes. Each of the four nonzero finite branch points occurs in the odd valuation support of exactly one of the four defining functions. This proves geometric connectedness and degree sixteen in both fibres. At \(0,\infty\) more than one quadratic factor ramifies, but the inertia still has order two over algebraically closed residue fields. Locally this follows by extracting unit square roots étale-locally and reducing to a single square root of a uniformizing parameter. This description gives smooth normalization over \(\mathbb Z_p\) and the six tame inertia terms give \(2g-2=-32+6\cdot 8=16\), so \(g=9\). Hasse–Weil gives at least \(p+1-18\sqrt p>0\) smooth rational points, which lift. Even if a residue point is over a branch or infinity, its smooth \(p\)-adic neighborhood contains points off these finitely many fibres.

The certificates are local_pair.py and local_pair_rank.gp, with outputs local_pair.out and local_pair_rank.out. The example simultaneously satisfies all the local conditions of this genus-nine fibre, the two designated reciprocal Mordell–Weil class conditions, and an explicit nontorsion point on the congruent number twist. The other independent failures prevent it from providing a D19 point.

## All four individual marked classes

There are also individual simultaneous rational witnesses on \(M_t,M_{1/t},L_t,L_{1/t}\), where \(L_t:y^2=x(x+1)(x-t)\) and the marked one-coordinate condition is \([x+1]=[(1+t)/2]\). Take \(t=103/7\), \(r=73/7\), hence \(z=55/24\). On \(L_t,L_{1/t}\) use, in the order stated,
\[
 (-3549456/3568321,-1937383140/6740558369),\qquad
 (-526977936/580279921,-3988733897940/13978363016969).
\]
The reciprocal-conic points give the two \(M\)-classes. All four points have infinite order and the congruent curve at \(n=721\) has rank two. The exact on-curve, infinite-order and marked square tests are in four_classes.gp and four_classes.out.

This parameter fails the local conditions at \(5,11\). In general, at an odd \(p\) with \(v_p(z)>0\) odd, write \(k=2/z\). If \(v_p(u)\ge v_p(k)\), at least one of \(1+u\pm k\) has the odd valuation \(v_p(k)\), since their difference has exactly that valuation and both summands have at least it. If \(v_p(u)<v_p(k)\), then \(v_p(1-(1-k^2)/u)>v_p(k)\), so both members of the other pair have the odd valuation \(v_p(k)\). This excludes the entire affine chart, and by density of that chart in any smooth \(p\)-adic neighborhood excludes projective points. Thus the odd part of the positive reduced numerator of \(z\) has to be a square at an everywhere locally soluble fibre. The two witnesses in this note serve different purposes. The latter's four class memberships do not prove class compatibility at a single common \(u\).

The common squareclass linking the two \(L\)-curves imposes \([Ax]=[Bx']\), \(A=z-2,B=z+2\). At \(n=721\) above, the full two-descent images each have size eight, by their rank-one upper bounds and the computed eight distinct classes; imposing the indicated \(x+1\) classes leaves \([x],[x']\in\{-1,721\}\) on both sides. Since \([AB]=[721]\), their products never have the required class. The attachment linked_L.gp verifies the full group images. The two independent congruent-curve directions at \(n=721\) are witnessed by \((847,12936),(5329,385440)\): with the rational two-torsion their two-descent classes span a group of size sixteen.

At \(t=119/41,\ z=160/39\) even this two-curve linkage succeeds: \(L_t\) has the point \((-4284/6929,-82110/90077)\) and \(L_{1/t}\) has \((-89813529/538100809,-3328747727760/12482324466373)\). Both have the prescribed \(x+1\) class and their shared \([w]=[Ax]=[Bx']\) equals \([-9282]\). The two earlier \(M\)-class sections exist, since \((1+t^2)/2=(89/41)^2\). This is another example outside the everywhere-local locus by its odd numerator valuation at \(5\). These statements do not impose the extra common-\([w]\) conditions on the \(M\)-point abscissae or on the other factors.
