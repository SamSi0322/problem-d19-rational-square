# Symmetric rational scale test from the two traces

Use the marked covering and the coordinates in `rank_jump.md`. For $U=M,N$ write $x(U)=\rho_U^2$, $x(U)-n=2h_U^2$, $x(U)+n=2k_U^2$, choosing positive roots. Put $m_U=h_U/(\rho_U+k_U)$. The four points $W$ over the same ordered pair $M=W+\bar W$, $N=[i](W-\bar W)$ have exactly the following **unordered pair of scale squareclasses**, allowing repetitions:

$$
 \left[\frac{\rho_M\rho_N+n}{(\rho_M+k_M)(\rho_N+k_N)}\right],\qquad
 \left[\frac{\rho_M\rho_N-n}{(\rho_M+k_M)(\rho_N+k_N)}\right].
$$

Each is attained twice. Every pair of rational points in the marked class on the same $E_n$ occurs. Therefore at least one such class being trivial for some marked pair is necessary and sufficient for D19.

**Proof.** In the previous notation take $P=O$, $Z=-H$, and set $p=-x(Z)=x([i]H)$, $r=x(V)$. Use the functions $L(z)=z(1-z)/(1+z)$ and $e(z)=(z^2+2z-1)/(z+1)$, so $e(z)^2=D(L(z))$, $D(l)=l^2-6l+1$. Then $u=r(1+p)/(1+r)$ and

$$
 (Y/u)^2=H(p,r)=\frac{(pr-1)(p+r)}{(p+1)(r+1)}.
$$

For general $W$, the scale $f=N(x(W)/n-i)/2$ need not be a square. Work first over the moving function field and with the symbol $w^2=f$. Write $Y/u=w\,K$ with $K=l/(abu)$, using $a,b,l$ from the Legendre normalization. With $w$ held fixed under the two base automorphisms, $Y/u$ is negated by $\sigma_i$ and fixed by $\sigma_n$. Indeed $u^{\sigma_i}=u$, $u^{\sigma_n}=L(r)/u$, and $du/Y$ is negated by both (the differential here is along the $P$-curve). It follows that $iK$ is rational over the base, and $-H=f(iK)^2$. This equality of squareclasses extends to the indicated nondegenerate marked specializations: $f$ is a nonzero finite rational number. The expressions below show $-H>0$ and finite, since each $\rho_U^2>n$, $L(p),L(r)>0$. Therefore $(iK)^2=-H/f$ is a rational-function square regular and nonzero there. Equivalently one may specialize successively along the smooth univariate marked slice and then the physical $P$, since numerator and denominator on the right are nonzero units. None of $p,r$ is $0,1,-1,\infty$, as those have double $O$ on $E$ and would force trace two-torsion.

The elementary symmetric identity

$$
 -4H(p,r)=(1+L(p))(1+L(r))-e(p)e(r)
$$

follows by expanding. For $V$, $2V=T_-+[i]N$; for $[i]H$, $2[i]H=T_--[i]M$. Both parameters thus obey the trace-reconstruction calculation from `rank_jump.md`, with traces $N,-M$ respectively. In particular $L(p),L(r)$ are each either $m_U^2$ or $m_U^{-2}$, and $|e(z)|=\sqrt n(1+L(z))/\rho_U$. Using $1+m_U^2=2\rho_U/(\rho_U+k_U)$ proves that the squareclass of $f(W)$ is the displayed candidate with numerator $\rho_M\rho_N-n\operatorname{sgn}(e(p)e(r))$. Changing $W$ to $W+T_+$ preserves $M,N,H,p$ and replaces $r$ by $(r+1)/(r-1)$. This sends $L(r)$ to $1/L(r)$ and $e(r)$ to $-e(r)/L(r)$, exchanging the two signs. Translating by $T_0$ preserves the scale squareclass by the marked norm identity. The kernel of the ordered trace map consists precisely of $E_n[2]$, so these are all four possibilities.

To see realizability, for a given marked $M$ take $K=h_M+k_M$ and $B=(iK^2,(i-1)\rho_M K^2)$. Its conjugate is $[i]B$ and its trace is $(\rho_M^2,2\rho_M h_M k_M)$ by the addition law. Negate $B$ if necessary to match the ordinate of $M$. Both traces of $B$ then equal $M$. Since the full two-descent classes of $M,N$ coincide, $N-M=2S$ for some $S\in E_n(\mathbf Q)$. Now $W=B-[i]S$ realizes both ordered traces. Translation by any rational two-torsion point preserves the marked norm conditions. More generally under the imaginary rational shift above the norm squareclasses of $x(W)-e$ for $e=0,n,-n$ are unchanged, since two-descent is a homomorphism and the shifted point has rational abscissa. At $B$ these are the required three classes by the seed equations. A pole or $t=0,\pm1$ would give two-torsion traces, whereas $t=\pm i$ has zero-pair difference $W-\bar W=T_\pm$, again impossible here. Thus a positive square scale indeed produces a finite physical point by the original inverse map $z=(1+i)t/(t-i)$.

## A kernel-free quartic

Equivalently the original problem has a positive answer if and only if there exist rational $a,b,s$ with $0<a,b<\sqrt2-1$, $d(a)$ nonsquare, and

$$
 2s^4-(1+a^2)(1+b^2)s^2+a^2(1-b^2)^2+b^2(1-a^2)^2=0,
 \qquad d(a)=a^4-6a^2+1.
$$

Indeed with $a=m_M,b=m_N$ both $d(a),d(b)$ are in the squareclass of $n$. The range follows from $h_U<k_U$ and the rational circle parametrization $(h_U/\rho_U,k_U/\rho_U)=(2a/(1+a^2),(1-a^2)/(1+a^2))$. After absorbing known rational squares the two candidates above are precisely

$$
 4s^2=(1+a^2)(1+b^2)\pm\sqrt{d(a)d(b)}.
$$

Eliminating the radical gives the quartic. Conversely that quartic implies $d(a)d(b)$ is a rational square; both factors are strictly positive. Take $n$ their common positive squarefree representative, choose $q_a,q_b>0$ with $d(a)=n q_a^2$, $d(b)=n q_b^2$, and put $\rho_a=(1+a^2)/q_a$, $h_a=2a/q_a$, $k_a=(1-a^2)/q_a$ (and likewise for $b$). These produce the two marked elliptic points $(\rho^2,2\rho h k)$, and the proof above constructs an actual $W$ and a rational square scale for one torsion translate. The representative $n$ is odd: clearing a coprime denominator $a=A/B$, the integer $A^4-6A^2B^2+B^4$ is odd if $A,B$ have opposite parities and is $12\bmod16$ if both are odd. Requiring the nonsquare $d(a)$ gives $n>1$ as in the marked model. The case $a=b$ yields the two scale classes $[2]$ and is excluded. For distinct $a,b$ the quartic remains unresolved.

At the mixed pair $n=161$, $(a,b)=(8/25,80/233)$, the minus and plus formulas give the distinct squareclasses $3332338$ and $29$. Exact addition on the Gaussian elliptic curve gives four scales with classes $29,29,3332338,3332338$ in the order $O,T_0,T_+,T_-$. The script `trace_scale.gp` verifies the symbolic identities and all four values independently.
