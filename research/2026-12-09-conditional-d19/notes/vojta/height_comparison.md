# Which height enters the two kernel estimates?

Write a rational plane point as $z=a/b$ in lowest Gaussian terms and let $g=\gcd(|\Re b|,|\Im b|)$, $B=b/g$. The Gaussian projective height is $H_G=\max(|a|,|b|)$. Replacing $z$ by its fixed Gaussian Möbius transform $iz/(z-1-i)$ alters this height by at most fixed multiplicative factors. For the primitive rational plane coordinates $(X/L,Y/L)$, $L>0$, let $H_P=\max(|X|,|Y|,L)$.

**Exact comparison.** For any rational plane point,

$$X+iY=a\overline B,\qquad L=gN(B),\qquad
 2^{-1/2}|B|H_G\le H_P\le |B|H_G.$$

Indeed $(X+iY)/L=a/b$. If $p\mid g$, then $a$ is a unit at every Gaussian prime above $p$. Since $B$ is primitive as a pair of integers, $p$ does not divide $a\overline B$ as a Gaussian integer. For a prime $p$ dividing $N(B)$, primitivity means that either $p$ splits and precisely one prime $\pi$ above $p$ divides $B$, or $p=2$ and the prime $1+i$ has exponent one in $B$. In the split case $\pi$ divides neither $a$ nor $\overline B$; in the ramified case $a$ is a unit and the product has exponent exactly one. This proves primitivity of $(X,Y,L)$. The displayed bounds follow from $|X+iY|=|a||B|$, $L=|b||B|$. For each finite corner $j$, the rational integer content of $a-jb$ is also exactly $\gcd(|X-L\Re j|,|Y-L\Im j|)$. Multiplication by $\bar B$ preserves content away from $N(B)$, and a prime dividing $N(B)$ divides $L$ but cannot divide the resulting content by primitivity. It therefore could not have divided the original content either.

**Physical special case.** Rationality of just $|z|$ and $|z-1|$ forces $B$ to be a Gaussian unit times a Gaussian square. In particular $|B|$ is an integer and the squarefree parts of $L$ and $g$ coincide. To prove this, consider a split rational prime $p$ and let $u>v\ge0$ be the orders of $b$ at its two primes. For $v>0$ primitivity of $a,b$ gives $v_p(|z|^2)=-(u+v)$, which is even. For $v=0$, at the nonpole prime choose $j=0$ or $1$ with $z-j$ a unit (their residues differ by one). Then $v_p(|z-j|^2)=-u$ is even. Therefore the sole prime exponent $u-v$ left in $B$ is even. If $b$ has positive order $r$ at $1+i$, then $v_2(|z|^2)=-r$ is even, so that no such prime survives in $B$. Inert factors do not survive removing $g$. Unique factorization proves the assertion. The argument at a pole involves a nonzero norm. The possible point $z=0$ has unit $b$ in lowest terms and already satisfies the assertion. For a physical four-distance point all five Gaussian lengths $|b|$ and $|a-jb|$ are consequently integers (they are rational square roots of integers); conversely this condition implies the four rational distances directly.

**Consequence for combining estimates.** A conditional bound $n\ll H_P^{2-\delta}$ and a conditional generic bound $H_G\ll_\epsilon n^{1/2+\epsilon}$, in the domains where both hold, require a varying denominator factor. For sufficiently small $\epsilon$ they give

$$\log |B|\ \ge\left(\frac{1}{(1/2+\epsilon)(2-\delta)}-1\right)\log H_G-O_\epsilon(1).$$

This restricts the denominator on that open set. It supplies no contradiction, since $|B|$ can be as large as $H_G$. The generic assertion also comes with its own exceptional set. On the nondegenerate rational circles used in the three-distance critical-slope construction, the map from the rational parameter to the plane projective conic has degree two, whereas its map to the Gaussian $z$-line is a Möbius transformation. Consequently $H_P\asymp H_G^2$ on each such fixed circle; growth $n=H_G^{2-o(1)}$ means $n=H_P^{1-o(1)}$ there.
