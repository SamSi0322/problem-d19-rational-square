# No fixed set of places detects the norm obstruction across all kernels

Let $K=\mathbb Q(i)$ and $E_n:y^2=x^3-n^2x$. For $v^2-u^2=n$ and $u^2+v^2=\rho^2$ put

$$
W_0=(i(u+v)^2,(i-1)\rho(u+v)^2),\qquad
\Gamma_n=W_0+E_n(\mathbb Q)+[i]E_n(\mathbb Q).
$$

The v22.0.2 norm criterion reconstructs the physical plane coordinate from a point $W\in\Gamma_n$ by $\zeta=(1+i)x(W)/(x(W)-ni)$. The remaining square test is

$$
H_n(W)=N_{K/\mathbb Q}(x(W)-ni)/2\in\mathbb Q^{\times2}.
$$

**Theorem.** For every finite set $S$ of rational primes, there are infinitely many distinct squarefree integers $n>1$ such that

1. Every prime factor of $n$ is $1$ or $7\bmod8$, $n$ is $1$ or $49\bmod80$, and $n$ is a square in $\mathbb Q_p$ for every $p\in S$.
2. The prescribed basepoint $W_0$ exists and $E_n(\mathbb Q)$ has rank at least two.
3. The plane coordinates reconstructed from global points $W\in\Gamma_n$ with $H_n(W)$ a square in every $\mathbb Q_p$ for $p\in S$ but a nonsquare in $\mathbb Q$ are Euclidean-dense in $\mathbb R^2$. In particular they are dense inside the unit square.

The four positive distances at these coordinates all belong to $\sqrt d\,\mathbb Q$ for the same nonsquare class $d=[H_n(W)]$. The initial pairs $(n,d)$ can avoid any prescribed finite collections of squareclasses, with $[n]$ and $[d]$ independent. The result applies simultaneously to every relabeling of the four corners. It concerns a fixed finite set of places and leaves room for tests whose primes depend on the candidate.

## An elliptic parameter curve

Use the elliptic curve $C:w^2=s(s^2+6s-1)$, with its point at infinity as origin and $T=(0,0)$. It has positive rank: $G=(-4,6)$ has $s(2G)=289/144$. With $X=s+2$ the equation becomes $w^2=X^3-13X+18$, and the nonintegral coordinate $X(2G)=577/144$ proves that $G$ is nontorsion by Nagell–Lutz.

Write

$$
A=s^2-2s-1,\quad B=s^2+2s-1,\quad D=s^2+6s-1,\quad F=AB.
$$

On $E_F$ choose $(u,v,\rho)=(2s,s^2-1,s^2+1)$ and

$$
P_0=(\rho^2,\,2\rho uv),\qquad Q=(BD,\,4B^2w),\qquad W=W_0+2Q.
$$

Both $P_0,Q$ lie on $E_F$. Indeed $u^2+v^2=\rho^2$, $v^2-u^2=F$, and $D^2-A^2=16sB$ together with $w^2=sD$ verifies the point $Q$. All these are rational functions on $C$ or $C_K$.

**The common local parameter.** At $T$, $w$ is a local parameter and $s=-w^2+O(w^4)$. Thus $F=1+O(w^4)$, $W_0=(i+O(w^2),i-1+O(w^2))$, and $Q=(1+O(w^2),4w+O(w^3))$. The tangent slope at $Q$ is $(4w)^{-1}+O(w)$ and the uniformizer $\tau=-x(2Q)/y(2Q)$ at the identity is $4w+O(w^3)$. For a finite point $(x,y)$ on a short Weierstrass equation, addition of a point of parameter $\tau$ changes its abscissa by $2y\tau+O(\tau^2)$, by the chord formula. Consequently

$$
x(W)-iF=8(i-1)w+O(w^2),\qquad
H:=N(x(W)-iF)/2=64w^2+O(w^3).
$$

In particular $F$ and $H/w^2$ are regular at the single rational point $T$, with nonzero square values $1$ and $64$ respectively. For every prescribed $p$ there is therefore a neighborhood of $T$ in $C(\mathbb Q_p)$ on which both $F$ and $H/w^2$ are local squares. This uses openness of the squares and applies to $p=2$ as well.

## Finiteness of the exceptional squareclasses

Fix a nonzero rational squareclass $c$. The following double covers are considered on their smooth projective normalizations.

* $F$ has eight simple zeros over $\overline{\mathbb Q}$. Its four distinct roots in the $s$-line avoid $0,\infty$ and the roots of $D$, the branch set of $C\to\mathbf P^1_s$. The double cover $y^2=cF$ of $C$ has genus 5 by Riemann–Hurwitz.
* The same argument at the two roots of $A$, or at the two roots of $B$, shows that $y^2=c\,sA$ and $y^2=c\,sB$ each have at least four branch points and genus at least 3.
* Both $H$ and $H/F$ have a simple geometric zero. An exact certificate uses the good prime 29 and the square root $i=41\bmod 841$ of $-1$. At $(s,w)=(2,-1)\bmod29$, $w\ne0$, so $s$ is a local parameter and $w$ is an analytic function of $s$. All denominators used in the elliptic additions defining $H$ are units there. Two lifts give

| $s$ mod 841 | $w$ mod 841 | $x(W)-iF$ mod 841 | conjugate mod 841 | $H$ mod 841 |
|---:|---:|---:|---:|---:|
| 2 | 405 | 817 | 348 | 29 |
| 31 | 318 | 63 | 638 | 754 |

Therefore $H$ vanishes modulo 29 and $dH/ds=(754-29)/29=25\bmod29$. Hensel's lemma lifts to a simple zero over $\mathbb Q_{29}$, proving that the geometric zero divisor contains a point of odd multiplicity in characteristic zero. More explicitly, the derivative is a unit at the lifted zero, and its algebraic coordinates satisfy the equations of $C$ and the numerator of $H$. Also $F(2)=-7\bmod29$, so $H/F$ has a simple zero there as well. The covers $y^2=cH$ and $y^2=cH/F$ are geometrically connected, ramified double covers of an elliptic curve, hence have genus at least 2.

Faltings' theorem now gives finitely many rational parameters for each fixed squareclass of any of $F,sA,sB,H,H/F$. Removing any finite number of these classes therefore removes only finitely many parameters. Zeros, poles and singular specializations of the displayed nonconstant rational functions cost only finitely many more.

### Complete divisor calculation

The following exact calculation independently determines the branch divisors, including the points at infinity. Write $x(2Q)=g$, $y(2Q)=jw$, $J=sD$, and $L=B^2$. The rational functions $g,j$ are obtained by the ordinary doubling formula from $Q=(BD,4B^2w)$. Define

$$
a=-g(F+L)^2,\qquad b=(L-F)(g^2+FL),\qquad c=2\rho L j.
$$

The chord formula for $W=W_0+2Q$ then gives $H=h_0+h_1w$, where

$$
h_0=\frac{a^2+b^2+2c^2J}{2(g^2+L^2)^2},\qquad
h_1=\frac{c(a-b)}{(g^2+L^2)^2}.
$$

The certificate factors the rational polynomial norm $h_0^2-Jh_1^2$ in $\mathbb Q(s)$. Up to a nonzero constant it is $s^2B^4P_{18}Q_{18}/G_{16}^2$. The subscripts denote degrees. The certificate writes all coefficients into `divisors_verified.txt` and verifies that $G_{16},P_{18},Q_{18},s,A,B,D$ are squarefree and pairwise coprime. Both $h_0,h_1$ have reduced denominators proportional to $G_{16}^2$ and numerators divisible by $B^2$.

These identities specify every point and multiplicity. For a root of $P_{18}Q_{18}$, exactly one of the two points above it is a simple zero of $H$ and the other is regular and nonzero. The vanishing sheet is the one with $h_0+h_1w=0$. Each of the four points above $B=0$ has a zero of order 2, since both coefficients vanish to order at least 2 and their norm has order 4. The unique point $T$ above $s=0$ has order 2. At every root of $G_{16}$, some sheet has a double pole since $h_0$, half the trace, has a double pole. The norm has pole order 2, so the other sheet is regular and nonzero. Its double-pole sheet is characterized by the nonzero residue of $G_{16}^2(h_0+h_1w)$. Infinity is a single ramified point and is a pole of $H$ of order 14, the difference of the degrees of the norm's numerator and denominator. No other zeros or poles occur since both coefficients are integral away from the listed denominator roots and infinity.

Thus $H$ has 36 simple zeros, five double zeros, sixteen double poles and a pole of order 14. The function $F$ has eight simple zeros above $AB=0$ and a single pole of order 8 at infinity. In $H/F$, the four double zeros of $H$ above $B=0$ become simple zeros and the four points above $A=0$ become simple poles. The 36 original simple zeros remain. The complete branch counts for $F,H,H/F,sA,sB$ are respectively $8,36,44,4,4$. The corresponding genera, unchanged by any constant twist, are $5,19,23,3,3$.

## Specialization and independence

At $p\in S\cup\{2,5\}$ choose the neighborhoods just described, taking $s$ sufficiently close to zero to have $v_2(s)\ge2$ and $v_5(s)>0$. At the real place require $F>0$ near $T$. As each $C(\mathbb Q_p)$ is a compact group with open subgroups arbitrarily close to the identity, one can choose an integer $M>0$ for which $T+mMG$ belongs to every chosen nonarchimedean neighborhood, for every integer $m$. Take $M$ even. The multiples of $MG$ are dense in the circle $C(\mathbb R)^0$. Thus infinitely many of the parameters also lie in the prescribed real neighborhood of $T$.

Write $s=a/b$ in lowest terms and $F=n\sigma^2$ with $n$ positive and squarefree. The numerator $a^4-6a^2b^2+b^4$ is odd and $1\bmod16$. Any odd prime $r$ dividing it is prime to $ab$ and satisfies $(a^2-b^2)^2=(2ab)^2\bmod r$. The Pythagorean identity then gives $(a^2+b^2)^2=2(2ab)^2\bmod r$, so $2$ is a nonzero square modulo $r$. Every prime of the numerator is therefore $1$ or $7\bmod8$. The square of the square factor removed from that numerator is $1\bmod16$, proving $n\equiv1\bmod16$. Since $F$ is a local square unit at 5, $n$ is a nonzero square modulo 5, giving the claimed mod-80 alternatives. At $p\in S$ the equality $F=n\sigma^2$ proves that $n$ is a local square.

Scale $u,v,\rho$ by $1/\sigma$ and the elliptic coordinates by $1/\sigma^2,1/\sigma^3$ to obtain the required global points on $E_n$. The value of $H$ changes by the square $\sigma^{-4}$. Thus its global and local squareclasses are preserved. The abscissae of the scaled $P_0,Q$ have squareclasses $1$ and $[sB]$, using $w^2=sD$. The $(x,x-n)$ Kummer pair of $P_0$ is $(1,2)$ because $x(P_0)-n=2(u/\sigma)^2$. For a squarefree $n>1$ the Kummer first coordinates of the three nonzero rational two-torsion points are $-1,n,-n$. None has trivial Kummer class, hence there is no rational four-torsion. Odd torsion has zero image modulo doubling. It follows that $P_0$ is nonzero modulo $2E_n(\mathbb Q)$ and torsion. If $[sB]$ avoids $\pm1,\pm n$, then $Q$ is independent of $P_0$ modulo doubling and torsion, giving rank at least two. The four excluded squareclasses amount to $sB$ or $sA$ lying in $\{[1],[-1]\}$ because $[n]=[AB]$. Their finite exceptional sets have already been removed.

Avoiding the classes $[1]$ of $F,H,H/F$ gives nontrivial, different classes $n,d=[H]$. Each prescribed global class for $n$ or $d$ occurs only finitely often. Thus there are infinitely many distinct kernels, each with an actual $K$-rational point in its required Mordell–Weil coset satisfying every prescribed local norm condition.

## Density for each kernel

Fix one such specialization with nontrivial positive squareclass $d$. Choose an additional rational prime dividing its positive squarefree representative, so $d$ has odd valuation there. In the local groups at this prime and at $S$, restrict to neighborhoods of the specialized $W$ on which the squareclass of $H_n$ is constant. Use all places of $K$ above these rational primes when imposing closeness. Compactness and open subgroups ensure that translates of $W$ by

$$
mLP+[i]kLP,\qquad m,k\in\mathbb Z,
$$

remain in these neighborhoods for a sufficiently divisible $L$ and any fixed nontorsion $P\in E_n(\mathbb Q)$. Take $L$ even. Since $E_n(\mathbb R)^0$ is a circle, multiples of $LP$ are dense on it. Its tangent line and its image under $[i]$ are linearly independent in the complex Lie algebra. The sum of the two circles is therefore an open and closed subgroup of the connected compact group $E_n(\mathbb C)$, hence is all of $E_n(\mathbb C)$. The displayed translates are consequently dense there.

The abscissa map followed by the Möbius reconstruction is continuous and surjective on the Riemann sphere. Discarding its finite exceptional values yields plane points dense in $\mathbb R^2$. At each such point, if $z=x(W)$ and $D_0=N(z-ni)$, the four squared distances are $2N(z)/D_0$, $N(z+n)/D_0$, $N(z-n)/D_0$, and $2n^2/D_0$. The Kummer norms supplied by the coset have classes $1,2,2$ respectively. Hence all four squared distances have class $[D_0/2]$, a local square at every prescribed prime and a global nonsquare by the retained odd valuation. Permuting corners leaves this statement unchanged.

For these three Kummer norms, a rational point or an $[i]$-multiple of one has rational Kummer coordinates, whose Gaussian norms are rational squares. At $W_0$, the three norms have classes $1,2,2$, since $N(ik^2\pm n)=k^4+n^2=2\rho^2 k^2$ for $k=u+v$. Multiplicativity of the Kummer map proves the stated coset classes, with the usual replacement values for torsion. The exclusions $z=0,\pm n,ni$ remove all zeros and poles of the reconstructed distances. No choice of signs is needed for their positive real values. As a direct check, at $s=-4,w=6$ one obtains $F=161$ and

$$
\zeta=\frac{62290030279967+19930414914137i}{85490671986064},
$$

strictly inside the square.

### Reproduction

Run `python3 verify_family.py` and `python3 verify_divisors.py` with SymPy installed. The former checks the nontorsion and interior examples, the four reconstruction formulas at the example, and the independent 29-adic derivative. The latter constructs the functions from the elliptic group law, factors exact polynomials over the rationals, and checks all denominator and branch supports. The saved runs are in `family_verified.txt` and `divisors_verified.txt`.
