# The conic pencil and the full four-corner content

Write a hypothetical four-distance point as \((x,y)=(X/L,Y/L)\), with \(L>0\) and \(X,Y,L\) primitive, and set \(H=\max(|X|,|Y|,L)\). Rational distances force \(x,y\) rational by subtracting squared distances. Put
\[
 U=X(X-L),\quad V=Y(Y-L),\quad G=\gcd(|U|,|V|),\quad
 d_{ij}=\gcd(|X-iL|,|Y-jL|),\quad i,j\in\{0,1\}.
\]
The extended-edge exclusion in v24 (degenerate-locus proposition and the v23 corrected edge elliptic map) gives \(UV\ne0\).

**Theorem.** For each fixed \(c>0\), there are only finitely many four-distance points in the whole plane satisfying \(G\ge cH^2\), unconditionally. Under the weak Bombieri–Lang non-density conjecture for the signed D19 surface over \(\mathbb Q\), there are absolute constants \(C,\delta>0\) such that every four-distance point satisfies \(G\le CH^{2-\delta}\). The same conditional bound follows directly from Vojta's conjecture in dimensions at most two. Both conclusions also apply with the v24 squarefree corner kernel \(n\) in place of \(G\).

**Content identity.** We have \(G=\prod_{ij}d_{ij}\). Indeed no prime dividing \(L\) divides both \(U,V\), by primitiveness. For any other prime dividing both, exactly one of \(X,X-L\) and exactly one of \(Y,Y-L\) is divisible by it. The minimum of the two valuations is precisely its contribution to the unique corresponding \(d_{ij}\). In particular all four contents are pairwise coprime, and \(G=nk^2\) for some positive integer \(k\) by the squarefree-kernel definition.

**Fibration.** Write \(t=U/V\). At \(t=1\) the conic decomposes as \((x-y)(x+y-1)=0\), the two diagonals, which force an irrational nonzero distance to a corner on the same diagonal. At \(t=-1\), \(x^2+y^2=x+y\). Put \(r=\sqrt{x^2+y^2}\) and \(a=x/r,b=y/r\). The origin and all other vertices are excluded by the diagonal of the square. Thus \(a^2+b^2=1\), \(r=a+b\), and the squared distance to \((1,0)\) is
\[
 r^2-2ar+1=2b^2.
\]
This contradicts rationality since \(b\ne0\). Off these parameters set \(s=y/x\) and \(Q=1-ts^2\). The conic equation gives \(xQ=1-ts\); if \(Q=0\) then \(ts=ts^2=1\), forcing \(t=1\). Thus
\[
 x=(1-ts)/Q,\qquad y=sx.
\]
The four distances in the order \((0,0),(1,1),(1,0),(0,1)\), squared, are respectively the following rational squares times \(f_0,f_1,f_2,f_3\):
\[
 x^2,\quad (s-1)^2/Q^2,\quad s^2/Q^2,\quad 1/Q^2,
\]
where
\[
 f_0=1+s^2,\quad f_1=1+t^2s^2,\quad
 f_2=t^2(s-1)^2+(1-ts)^2,\quad f_3=(1-ts)^2+(s-1)^2.
\]
All multipliers are nonzero because the edge and diagonal cases were excluded. Therefore the point lifts to \(v^2=\prod_i f_i(s)\). For every remaining rational \(t\), this is, after smooth completion, a geometrically integral genus-three curve. In fact the discriminants of the quadratics in \(s\) are
\(-4,-4t^2,-4t^2(t-1)^2,-4(t-1)^2\) respectively. Their leading coefficients are \(1,t^2,2t^2,t^2+1\). Let \(A=5t^2-2t+1\), \(B=t^2-2t+5\). The pairwise resultants in lexicographic order are
\[
 (t-1)^2(t+1)^2,\quad (t+1)^2A,\quad(t+1)^2B,\quad
 t^4(t+1)^2B,\quad(t+1)^2A,\quad(t-1)^6(t+1)^2.
\]
Both \(A,B\) are positive for all real \(t\). Thus precisely eight distinct finite geometric branch points yield genus three by Riemann–Hurwitz. For fixed \(t\), Faltings' theorem makes the possible \(s\) finite. Since \(\exp h(t)=\max(|U|,|V|)/G\le 2H^2/G\), any bound \(G\ge cH^2\) allows finitely many rational \(t\). This proves the unconditional assertion without a cardinality or height cutoff on those fibers.

**Weak Bombieri–Lang.** The v24 smooth projective signed surface is of general type. Non-density of its rational points puts them in finitely many curves and isolated points. On an irreducible curve meeting the affine open, the plane projection is a morphism after passing to the normalization and extending to its smooth projective completion; likewise the pencil extends to a morphism to the parameter line. Components where \(t\) is constant have finite affine rational image by the preceding Faltings argument; meeting points of non-geometrically-irreducible components and failures of lifting through normalization form finite sets. On a horizontal component the pullback of \(\mathcal O(1)\) from the parameter line is ample. The height of the projected plane point on this component is therefore bounded above by \(C_1(1+h(t))\), by height comparison on the normalization. Taking the largest positive \(C_1\) over these finitely many components and enlarging it for the finitely many exceptional points gives \(\log H\le C_1(1+h(t))\) for every four-distance point. The displayed upper bound on \(\exp h(t)\) yields \(G\le 2e\, H^{2-1/C_1}\).

**Alternative Vojta proof.** Over the open parameter line where the eight branch points are distinct and finite, the hyperelliptic completions form a smooth projective family (the double cover of the relative projective \(s\)-line branched above the eight points counted geometrically). Compactify the total space, resolve singularities over the complement, and resolve the graph of both projections, all over \(\mathbb Q\). Ih's Theorem 1.0.1 with \(d=e=1\) applies to this two-dimensional family after removal of at most finitely many parameters. Its fiberwise finiteness hypothesis over number fields holds by Faltings, and the pullback of the \(s\)-height is bounded by an ample height on the total space. Under the specified Vojta conjecture it yields \(h(s)\le C_2(1+h(t))\) on the smooth locus, with one constant for the whole family. Finitely many additionally removed smooth rational fibers can be absorbed by Faltings. For \(s=a/b,\ t=c/d\) in lowest terms one has
\[
 [X:Y:L]=[b(db-ca):a(db-ca):db^2-ca^2],
\]
so directly \(\log H\le 2h(s)+h(t)+\log2\). This yields the same power saving. Reference: Su-Ion Ih, *Height Uniformity for Algebraic Points on Curves*, Compositio Math. 134 (2002), 35–57, Theorem 1.0.1, https://doi.org/10.1023/A:1020246809487.

The constants in the conditional assertion are ineffective here. The height \(H\) is the primitive plane height. Replacing it by a signed-distance or ruling height without the denominator comparison could change the claimed exponent. Neither the upper bound nor the unconditional finiteness statement implies emptiness.
