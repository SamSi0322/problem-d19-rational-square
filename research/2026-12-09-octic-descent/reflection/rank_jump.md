# Two necessary rank jumps for a four-corner point

Use the marked covering in the scale-descent supplement. A putative four-corner point gives $W\in E_n(\mathbf Q(i))$ on the admissible marked coset, for odd squarefree $n>1$, such that $t=x(W)/n$ is finite, $t\ne i$, and $N(t-i)/2$ is a nonzero square. The three companion norm ratios have their prescribed square classes. Write $M=W+\bar W, N=[i](W-\bar W)$. For either trace $U=M,N$, its marked descent class is $(1,2,2)$: $x(U)=\rho^2, (x(U)-n)/2=h^2, (x(U)+n)/2=k^2$, with positive rational roots. This follows also by writing $W=B+P+[i]S$, where $P,S$ are rational and both traces of the canonical seed have the marked class: the two shifts change the two traces only by doubles. The marked class is different from those of the four rational two-torsion points for $n>1$ odd squarefree, and a marked trace is on the identity component.

**Theorem.** Put $m_U=h/(\rho+k)$. A necessary condition for the full square-scale point is that **both** elliptic curves
$$
 J_{n,m_U}:\qquad y^2=x(x+n)(x+nm_U^2),\qquad U=M,N,
$$
have positive Mordell–Weil rank over the rationals. These are the actual horizontal and vertical reflection Jacobians. Each has rational torsion exactly $(\mathbf Z/2)^2$. There is no assumption on the sizes of the shifts, the kernel or the coordinates. The theorem gives no contradiction when both ranks jump.

## Explicit rational descent of the Jacobian

Take the horizontal slice through $W$, with $W$ as basepoint so the physical point is at $P=O$. Use sections 1 and 3 of `generic_rank.md` with $B=W,S=O$. Over $F=\mathbf Q(i,\sqrt n)$ normalize $E_n$ to $E:y^2=x^3-x$, put $2H=T_+-W-\bar W$ with $H$ chosen over the real quadratic field, and set $Z=P-H, V=T-W-H, X=x(Z), r=x(V),v=y(V)$. The general-fiber change of variables in the following calculation can first be made with $W=B+[i]S$ varying. Let $b=-(r+1)/r, u=(X-1)/b, \lambda=r(1-r)/(1+r),\ \mu=iv/(r+1)$, so $\lambda=\mu^2$. Put $\eta=(r^2+2r-1)/(r+1)$, $D=\lambda^2-6\lambda+1=\eta^2$.

Write $\sigma_i$ for conjugation of $i$ and $\sigma_n$ for conjugation of $\sqrt n$, holding the other fixed. In normalized coordinates one obtains
$$
 \sigma_i:(Z,V)\longmapsto (Z,-V),\qquad
 \sigma_n:(Z,V)\longmapsto (-Z+T_+,-V+T_-).
$$
Indeed $T+\bar T=T_+$ and $2H=T_+-W-\bar W$. On the unnormalized curve, $\sigma_n H=H+T_+$: the three descent classes in the order $0,n,-n$ are $(n,1,n)$, so exactly the two square roots indexed by $0,-n$ change signs in the halving formula. The normalized ordinate contributes a further negation. Hence under $\sigma_i$ one has $(r,v)\mapsto(r,-v)$, and under $\sigma_n$ one has
$$
  r\mapsto(1-r)/(1+r),\quad v\mapsto 2v/(1+r)^2,\quad X\mapsto(X+1)/(X-1).
$$
In particular $\mu\in\mathbf Q, \delta=\eta/\sqrt n\in\mathbf Q$; these assertions over a moving rational parameter hold with the relevant function field in place of $\mathbf Q$.

The quotient with invariant generators $X,wl$ has $(wl)^2=c(X-1)(X-r)(X+1/r)$ by section 1 of `generic_rank.md`. For an explicit normalization use the following rational functions. Write $l=y(Z)-m(X-1)$.
$$
 h_0=(1-i+v)/(i-r),\quad t_0=h_0^2-i-r,\quad L_1=(1-i)(1+h_0),\quad
 m=\frac{-v-h_0(r-t_0)}{t_0-1},\quad a=\frac{v(t_0-i)}{r L_1}.
$$
Here $t_0=x(T-V)$, and $L_1^2=(i-1)(r-1)(t_0-1)$ by intersecting the chord with $x=1$. Then $a^2=bc$ and $Y=wl/(ab)$ gives $Y^2=u(u-1)(u-\lambda)$ over $F$. Direct substitution using $v^2=r^3-r$ gives $m^{\sigma_i}=m^{\sigma_n}=m, a^{\sigma_i}=-a, a^{\sigma_n}=a$. The exact function-field reductions are reproduced by `moving_model.gp`. The differential $du/Y=a\,dX/(wl)$ changes sign under both involutions: under $\sigma_n$ the transformed $l$ is $2l/(X-1)^2$, while $dX$ is multiplied by $-2/(X-1)^2$. Under $\sigma_i$, $X,l,w$ are unchanged. Both quotient lifts are individually rational by the marked dihedral construction, so their Jacobian is the twist of Legendre with character given by this action on the differential. More explicitly the change of $u$ is $u$ or $\lambda/u$, the latter being the abscissa of translation by $(0,0)$; translation disappears on the Jacobian. Thus its descent automorphisms are signs, equal to the differential signs just computed. The character corresponds to $-n$. Twisting the three roots $0,1,\lambda$ by $-n$ gives precisely $J_{n,\mu}$. These computations first in the generic field extend to all good specializations by uniqueness of extension of an isomorphism and its inverse of elliptic schemes over a smooth base curve. Alternatively the displayed parameter formulas apply whenever the chart is defined. The scale curve is smooth after normalization in our case: $W-\bar W=T_\pm$ forces a square midline, excluded by the preceding paper; its four branch sections are otherwise disjoint. Powers removable at poles may be cleared locally.

To identify the trace parameter, note that $2V=T_--(W-\bar W)$. Writing $N=[i](W-\bar W)$ and applying duplication and translation by $T_-$ gives
$$
 -\frac{(\lambda-1)^2}{4\lambda}=x(2V)=\frac{1+x_n(N)}{1-x_n(N)},\qquad x_n(N)=\frac{(1+\lambda)^2}{D}.
$$
This also directly excludes $\lambda=0,1,\infty$: these branch parameters correspond to $2V=O,T_0$, hence $W-\bar W=T_-,T_+$. Since $D=0$ would require irrational $\lambda=3\pm2\sqrt2$, one has $\delta\ne0$. Consequently $\rho=(1+\mu^2)/|\delta|, h=2|\mu|/|\delta|, k=|1-\mu^2|/|\delta|$. Thus $m_N=|\mu|$ or $1/|\mu|$; replacing $\mu$ by $\pm1/\mu$ gives an isomorphic rational elliptic curve by scaling the coordinates by $\mu^2,\mu^3$ and interchanging the nonzero roots. For the other trace replace $W$ by $[-i]\bar W$, which interchanges $M,N$ and preserves the scale and the three marked norm ratios up to permutation.

## The reflection quotient always has a rational origin

The genus-one quotient itself is a trivial torsor, also over the rational function field of the moving parameter. In the identification of the quotient with its Jacobian over $F$ using the branch at infinity, the descent action differs from ordinary Galois action on $J_{n,\mu}$ by a translation. Under $\sigma_i$ the branch at infinity is fixed, so the translation is zero. Under $\sigma_n$ the map on Legendre abscissae is $u\mapsto\lambda/u$ and exchanges infinity with $(0,0)$. The translation in $J_{n,\mu}$ is therefore $T=(0,0)$. The element

$$
 Q=(n\mu,\ n\sqrt n\,\mu(1+\mu))\in J_{n,\mu}(F)
$$

satisfies $2Q=T$, as follows by the duplication formula. It is fixed by $\sigma_i$, and $\sigma_n Q=-Q=Q+T$. Translation by $Q$ therefore removes the cocycle. Both quotient curves from the conjugate lifts of the positive reflection are isomorphic over the rational base to $J_{n,\mu}$. In these coordinates $\tau$ acts as $R\mapsto T-R$. These rational origins do not lift in general to the genus-three curve.

## Uniform rational torsion and exclusion of its lifts

For $\mu\in\mathbf Q^\times, \mu^2\ne1, n>1$ positive squarefree, $J_{n,\mu}$ has full rational two-torsion. None of these three nonzero points has a rational half: for the root zero this would require $n$ square, and either negative root has negative difference from zero. On the other hand, the point at zero has a *Galois-stable cyclic subgroup of order four above it*: its halves have rational abscissae $\pm n\mu$, and a fixed abscissa gives one pair $\{Q,-Q\}$. If there were rational torsion of odd prime order $p$, there would then exist a rational cyclic $8p$-isogeny. Indeed quotient by a different rational point of order two $T'$, to obtain $\phi:J\to J_1$. Compose $\phi^\vee:J_1\to J$ with the degree-four isogeny just constructed. This degree-eight composite has cyclic kernel, since $\phi^\vee(J_1[2])=\langle T'\rangle$ is not in the order-four subgroup, so its kernel does not contain $J_1[2]$. The $p$-subgroup transfers to $J_1$ and the product of the coprime cyclic kernels is cyclic. The Mazur–Kenku classification of cyclic rational isogeny degrees excludes $8p$ for every odd prime $p$ as stated in the [historical commentary on Mazur’s isogeny theorem](https://celebratio.org/Mazur_BC/article/1148/). This proves the torsion assertion for every parameter.

Let $q:C\to G'$ be the quotient above, and choose its branch point with $X=\infty$ as origin over $F$. Relative to this origin the deck transformation $\tau$ induces negation. If $Q_0\in C(\mathbf Q)$ is physical, put $A=q(Q_0)$. The differences $q(Q_0)-q(\tau Q_0)=2A$ and $q(j Q_0)-q(Q_0)$ belong to $J(\mathbf Q)$, since the maps, the two points in each difference, and the quotient torsor are defined over $\mathbf Q$. Here $j$ is the rational lifted rotation with $j^2=\tau$, acting downstairs by $Z\mapsto Z+T_0$. Assume rank zero. The torsion computation gives $4A=0$ and $q(jQ_0)-A\in J[2]$.

If $2A=0$, its Legendre abscissa is $\infty,0,1,\lambda$. The first two give $P=H,H+T_+$, impossible over $\mathbf Q$ by the nonsquare halving class. The last two give $X=-1/r,r$, the four branch points; they require zero scale or a pole, excluded for the physical point. If $2A\ne0$ let $e\in\{0,1,\lambda\}$ be its abscissa. Every half of this two-torsion point has abscissa $e\pm\sqrt{d_e}$, where $d_0=\lambda, d_1=1-\lambda, d_\lambda=\lambda(\lambda-1)$. This follows from the duplication formula. The same alternatives apply to $q(jQ_0)$, whose underlying abscissa on $E$ is $-1/X$. The two $X$-values are finite and nonzero: $X=0,\infty$ would give $P=H+T_0,H$. They are distinct because $X$ is real. They must therefore have the form $1+be\pm b\sqrt{d_e}$. Their product $-1$ forces $b^2d_e-(1+be)^2-1=0$. For $e=0,1,\lambda$ the respective expressions are
$$
 -\frac{r^2+2r-1}{r},\qquad \frac{r^2+1}{r},\qquad -\frac{r^2+1}{r}.
$$
Their vanishing forces $D=0$ or $\lambda=1$; both have already been excluded. This eliminates every possible torsion lift, proving positive rank. Replacing $W$ as above finishes the proof for both trace directions.

The companion examples match all four previously certified quotient models. Even simultaneous jumps with distinct trace parameters occur at marked points of nonsquare scale. For example at $n=161$, $W=(529i,8993(i-1))+V+[i]V$, where $V=(-63,1176)$, has distinct trace parameters $8/25$ and $80/233$, Jacobian ranks two and one, and scale $29(1360/6329)^2$. The remaining gap is the original physical lift condition on the simultaneous rank-jump locus. See `../global/simultaneous_jump.gp` and the companion output.

## Generic rank over the universal parameter

The squareclass of the twist parameter $n$ is determined by the single rational parameter $m=m_U$. Indeed $n$ is the squareclass of $D(m^2)$ by the trace reconstruction above (replacing $m$ by $1/m$ scales $D$ by $m^{-4}$). One can therefore use a single elliptic surface over the $m$-line with $d=m^4-6m^2+1$ and equation

$$
 y^2=x(x+d)(x+d m^2).
$$

**Corollary.** The universal curve has rank zero over $\mathbf Q(m)$, and rank exactly two over $\overline{\mathbf Q}(m)$. Both free directions are defined over $\mathbf Q(\sqrt2)(m)$ up to finite index.

Put $\lambda=m^2$. Over $\mathbf Q(\lambda)$ this is the $-D$ twist of the Legendre curve, so base change to the $m$-line splits its rationalized section space into the two characters for the $-D$ and $-\lambda D$ twists. The Picard-rank computation in `generic_rank.md` gives geometric rank one for each. In the model $Y^2=-D u(u-1)(u-\lambda)$ the abscissa $u=-D/8$ has ordinate $D(\lambda-3)(\lambda+1)/(16\sqrt2)$ and gives a nontorsion point. Thus the first geometric line is anti-invariant under conjugation of $\sqrt2$. For the second line replace $\lambda$ by $1/\lambda$ and the Legendre abscissa $u'$ by $\lambda u'$: the multiplier between the two right-hand sides for $-\lambda D(\lambda)$ and $-D(1/\lambda)$ is $\lambda^6$, a rational square. The second line therefore has the identical action of constant-field conjugation. This kills both rational ranks. Thus the necessary rank jumps concern genuine specializations even after the parameter $n$ is allowed to vary with the marked trace.
