# Cayley-cubic automorphisms on the symmetric scale equation

For the quartic in `trace_scale.md` put $p=a+1/a$, $q=b+1/b$ and $z=s^2/(ab)$. Division by $a^2b^2$ gives the Cayley cubic

$$
 p^2+q^2+2z^2-pqz=8.
$$

Each of its three Vieta exchanges is a natural attempt to generate another physical solution. **No infinite group of Cayley monomial transformations lifts birationally to the symmetric scale surface.** On the Cayley base the only possible lifting exponent matrices are $I,-I$ and the exchange of the two coordinates with either common sign. This concerns algebraic transformations of the entire surface. It leaves open arithmetic transformations on restricted subsets or descent by another method.

**Proof.** Extend constants to $k=\overline{\mathbf Q}$. The degree-two torus parametrization is

$$
 p=\sqrt2(U+U^{-1}),\quad q=\sqrt2(V+V^{-1}),\quad z=UV+(UV)^{-1}.
$$

The deck involution inverts $U,V$ simultaneously. This is degree two because each of $U,V$ is quadratic over its sum with its inverse, and the two choices of their relative inversion have generically different $z$. On this torus reconstruct the scale surface by adjoining $a,b,s$ successively with $a^2-pa+1=b^2-qb+1=0$ and $s^2=abz$. The branch divisors of the first two square roots are precisely $U^4=-1$ and $V^4=-1$: for example $p^2-4=2(U^4+1)/U^2$. These are disjoint as sets of prime divisors and all their zeros are simple. Thus the first two quadratic extensions are independent. The elements $a,b$ and their inverses are regular on the finite normalized cover of the torus, by their monic equations with unit constant term. Therefore the third step is ramified along each component over $(UV)^2=-1$ and has no other new branch direction. The function $z$ has simple zero there, and the first two covers are unramified at the generic points of these components. In particular the third extension is quadratic. The total ramification support downstairs on the torus is precisely the union of these three collections of prime divisors. The total degree is eight, which is also the maximal possible degree before the torus pullback. Thus the scale field and torus field over the Cayley function field are linearly disjoint. Any simultaneous lifts on the scale field and the torus extend to their compositum.

A monomial torus automorphism with exponent matrix in $\mathrm{GL}_2(\mathbf Z)$ which lifts birationally to this field must preserve the branch support. Its action permutes slope directions in the character lattice. The primitive directions $(1,0),(0,1),(1,1)$ carry respectively four, four and two prime divisors. Thus $(1,1)$ is preserved up to sign, and the coordinate directions are fixed or exchanged up to signs. Applying the same matrix to their sum proves that the two signs agree. This gives precisely the four candidate matrices stated above, which induce only the identity and the interchange of $p,q$ on the Cayley cubic. The latter transformations do lift via the identity and $a\leftrightarrow b$. Even allowing constant translations in the torus gives a finite stabilizer: the translations $(U,V)\mapsto(cU,dV)$ must have $c^4=d^4=(cd)^2=1$.

The usual three Vieta exchanges belong to the monomial group: in normalized coordinates $P=p/\sqrt2$, $Q=q/\sqrt2$, $Z=z$ they replace one variable by the product of the other two minus that variable. For instance $P\mapsto QZ-P$ is induced by $(U,V)\mapsto(UV^2,V^{-1})$ keeping $Z$ fixed, and $Z\mapsto PQ-Z$ by inverting $V$. The remaining exchange follows by symmetry.

For a direct arithmetic check, the smooth residue point $(a,b,s)=(2,3,1)$ modulo $17$ has nonzero $s$-derivative $10$. The three single exchanges on $p,q,z$ would require respectively that $(qz-p)^2-4$, $(pz-q)^2-4$, and $ab(pq/2-z)$ be squares. Their residues are $14,11,7$, all nonsquares. For the third exchange the freedom to invert either old root $a$ or $b$ changes only the square factor $ab$. Lifting the residue point by Hensel preserves these nonsquare-unit classes. The exact check in `cayley.py` includes the polynomial identity, all three residues and the finite stabilizer.
