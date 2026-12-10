# Exact dyadic sign for the trace-scale criterion

Let $n$ be positive odd squarefree and let $M,N$ be marked traces as in `trace_scale.md`. Write $\rho_U^2=h_U^2+k_U^2$, $k_U^2-h_U^2=n$ for $U=M,N$. The two candidate scale classes are represented by

$$
 C_\pm=\frac{\rho_M\rho_N\pm n}{(\rho_M+k_M)(\rho_N+k_N)}.
$$

Let $e_U$ denote the even leg divided by $\rho_U$, and put $l_U=v_2(e_U)$. Let $l\le L$ be the two valuations in increasing order. For a dyadic unit $x$ write $\chi_4(x)=1$ when $x\equiv1\pmod4$ and $-1$ otherwise.

**Theorem.** The sign $-\chi_4(\rho_M\rho_N/n)$ is the only candidate which can be a square in $\mathbf Q_2$. For dyadic marked data it is a square precisely when $(l,L)=(2,3)$ or $l\ge3$ and $L\ge l+2$. For two global rational marked traces on the same kernel the exceptional local pair $(2,3)$ cannot occur. Thus for global rational traces there is a dyadically square candidate if and only if $l\ge3$ and $L\ge l+2$, and its sign is explicit.

**Proof.** If $v_2(\rho_U)<0$ then $v_2(\rho_U^2-n)$ would be even, contrary to $\rho_U^2-n=2h_U^2$. If $v_2(\rho_U)>0$ the same expression would have valuation zero, again impossible. Thus $\rho_U$ is a unit and both legs are integral. Exactly one leg is even, with valuation at least two by reduction of the Pythagorean identity modulo eight. The odd leg is $k_U$ for $n\equiv1\pmod8$ and $h_U$ for $n\equiv7\pmod8$.

Set $D_U=1+k_U/\rho_U$. Its class in $\mathbf Q_2^\times/\mathbf Q_2^{\times2}$ is $c5^{[l_U=2]}$, where $c=1$ when $n\equiv7\pmod8$ and $c=2$ when $n\equiv1\pmod8$. For the first case $D_U=1+e_U$ has exactly the stated residue modulo eight. In the second case put $o=k_U/\rho_U$. Replacing $o$ by $-o$ preserves the class of $1+o$ because $(1+o)(1-o)=e_U^2$. Choose $o\equiv1\pmod4$. Since $o^2=1-e_U^2$, the valuation of $o-1$ is $2l_U-1$ (as $o+1$ has valuation one). Hence $(1+o)/2\equiv5\pmod8$ when $l_U=2$ and is $1\pmod8$ otherwise. In particular $D_M D_N$ has even valuation, with unit squareclass $5$ exactly when one of the two depths is two and the other exceeds two.

Let $B_0$ be the choice of sign of $n/(\rho_M\rho_N)$ congruent to one modulo four. One has

$$
 B_0^2=(1-2e_M^2)(1-2e_N^2)\equiv1\pmod{32}.
$$

Since $v_2(B_0+1)=1$, this implies $B_0\equiv1\pmod{16}$. The two normalized numerators are $1\pm B_0$. The plus sign has valuation one and is impossible after division by $D_M D_N$. The only possible numerator is $1-B_0$, giving precisely the sign in the theorem. Since $(1+B_0)/2$ is a square in $\mathbf Q_2$, its squareclass equals

$$
 [1-B_0]=[e_M^2+e_N^2-2e_M^2e_N^2].
$$

For equal depths the right-hand representative has valuation $2l+1$ by reduction modulo four after dividing by $2^{2l}$. For unequal depths divide by the square of the shallower normalized leg. The resulting unit is $5\pmod8$ if $L-l=1$, and $1\pmod8$ if $L-l\ge2$. Comparison with the denominator class proves the local criterion. All represented classes here are nonzero for the global positive square-scale data; the same proof covers the stated local nondegenerate cases. If desired, the exceptional $(2,3)$ is attained locally with common $n=1$ in $\mathbf Q_2^{\times}/\mathbf Q_2^{\times2}$: take $e=4,8$, choose $k/\rho=\sqrt{1-e^2}$ and $\rho=1/\sqrt{1-2e^2}$ in $\mathbf Q_2$, and then use the associated dyadic legs. Any odd rational nonsquare $n$ which is a dyadic square gives the same example by multiplying these legs by a dyadic square root of $n$.

For global rational inputs write $(h,k,\rho)=(H,K,R)/c$ in primitive integral form. Thus $H^2+K^2=R^2$, $K^2-H^2=nc^2$, and $c$ is odd. For clarity, taking $\rho=R/c$ in lowest terms gives $H,K$ integral by the marked square conditions; an odd prime dividing $H,K$ would divide $R$ and its square would divide $n c^2$, contradicting $n$ squarefree and $(R,c)=1$. For each prime $p\mid c$, $R^2\equiv2H^2\pmod p$ and $p\nmid R$, so $2$ is a square modulo $p$. Consequently $c\equiv\pm1\pmod8$ and $c^2\equiv1\pmod{16}$. In a primitive Pythagorean parametrization with coprime opposite-parity $u,v$, one has $l=1+v_2(uv)$ and

$$
 nc^2=\pm(u^4-6u^2v^2+v^4).
$$

Depth two forces $n\equiv7,9\pmod{16}$; depth at least three forces $n\equiv1,15\pmod{16}$. Thus no two global marked points on the same kernel have depths two and three. This is the mod-sixteen argument of v24, Section 4, `04_padic_logarithms.tex`.

For comparison with the independent v24 physical log-gap condition, on $E_n$ translate the marked point $U$ by $T_+$ when $h$ is even and $T_-$ when $k$ is even. The new $x$ has valuation $-2l_U$ and the formal parameter $-x/y$ equals $\pm hk/(n\rho)$ by translation on the Weierstrass equation and $y=\pm2\rho h k$. The logarithm and formal parameter have the same valuation there; adding a torsion point leaves the logarithm unchanged. Hence $v_2(\log U)=l_U$, so the physical gap $|v_2(\log M)-v_2(\log N)|\ge2$ also disposes of the exceptional local pair. The full local squareclass test above specifies which of the two scale signs is forced.

`dyadic_sign.py` verifies the residue classes independently by lifting square roots through precision $2^{60}$ for 1,568 choices of depths, unit residues and kernel classes. All highest required precisions for the valuation and odd part in this check are below the retained precision. The theorem and its global corollary use the valuation proof for arbitrary depths.
