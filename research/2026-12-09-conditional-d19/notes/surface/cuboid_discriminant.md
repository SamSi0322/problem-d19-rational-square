# A small-discriminant lift to the perfect-cuboid surface

Every assertion predicated on Vojta or on a preprint classification below specifies that assumption. The height and discriminant estimates are unconditional implications of the four distance equations. None proves existence or nonexistence.

## Primitive lift and height

Use the cyclic labels A=(0,0), B=(1,0), C=(1,1), D=(0,1). A point of the real plane with rational distances has rational coordinates by subtracting the squared distances at adjacent vertices. Put

\[
 U=x+y-1,\quad V=y-x,\quad S=(1+U^2+V^2)/2,\quad W=1-S.
\]

In the displayed order, \(S+U,S+V,S-U,S-V\) are the four squared distances at A, B, C, D. We have \(S+W=1\) and \(S^2=U^2+V^2+W^2\). Consequently \(V^2+W^2=(r_A r_C)^2\) and \(U^2+W^2=(r_B r_D)^2\). This construction allows either sign for W.

Choose \(t>0\) rational so that \((u,v,w)=t(U,V,W)\) is a primitive integral triple. Then \(c=tS=\sqrt{u^2+v^2+w^2}\) is an integer, as are the two rational complementary face lengths. The five numbers \(c+u,c-u,c+v,c-v,c+w\) are positive integers with common squareclass t. Positivity uses the exclusion of vertices, whose opposite distance is irrational. No prime can divide the squarefree representative of that class. An odd divisor would divide c,u,v,w by addition and subtraction. A factor 2 forces c,u,v,w to have the same parity. They cannot all be even by primitivity, and if all were odd then \(c^2=u^2+v^2+w^2\) would read \(1=3\pmod4\). The five numbers are therefore squares, in particular \(c+w=t\) is an integer square.

The last face length satisfies \(b^2=u^2+v^2=(c-w)(c+w)\). As U=V=0 would give the center, its square is positive. Thus \(K=\mathbb Q(b)=\mathbb Q(\sqrt d)\) for \(d=\operatorname{sf}(c-w)\), with \(d\le c-w\le 2c\). This yields a point P on the projective cuboid surface in \(\mathbb P^6\) with three edges u,v,w, the three face lengths, and the body diagonal c. The absolute logarithmic hyperplane height is exactly \(h_H(P)=\log c\). Indeed, every coordinate is integral over the integers, primitivity of the rational edges removes any common finite-place contribution, and c realizes the archimedean maximum for each embedding. When K is quadratic,

\[
 d_{\mathbb Q}(P)=\tfrac12\log|\operatorname{Disc}K|\le \tfrac12 h_H(P)+\tfrac12\log 8.
\]

When K is rational the normalized discriminant is zero. In fact K is quadratic: if (x,y)=(X/L,Y/L) in primitive common coordinates, then \(Lr_j\) are integers. Odd L lets one choose a corner for which both coordinate differences are odd, contradicting squareness mod 4. Thus L is even, X,Y have opposite parity, and both \(L U,L V\) are odd. This gives \(v_2(U^2+V^2)=1-2v_2(L)\), odd. The quadratic squarefree parameter d is even. Every face sign can be fixed reversibly; U,V are recovered projectively as \(u/(c+w),v/(c+w)\), and x,y as \(((1+U-V)/2,(1+U+V)/2)\). The map has finite fibers even with unspecified sign conventions.

## What degree-two Vojta implies here

Use the Vojta height-discriminant inequality on the smooth resolution of the projective cuboid surface, for points of degree at most 2 over \(\mathbb Q\), with empty divisor. The different number fields must be covered by a **single** exceptional closed subset and constant. The surface is a complete intersection of four quadrics in \(\mathbb P^6\) with only A1 singularities. Adjunction and crepancy give \(K_{\widetilde S}=\pi^*H\); H denotes the hyperplane class on the singular surface. See M. Stoll and D. Testa, [Curves on the surface of cuboids](https://arxiv.org/abs/1009.0388). The finitely many singular points may be put in the exceptional set. Let A be ample on the resolution. For sufficiently large fixed m, \(m\pi^*H-A\) is big, hence some positive multiple is linearly equivalent to an effective divisor. Off its support, \(h_A\le m h_H+O(1)\). For \(0<\epsilon<1/(2m)\), the assumed inequality yields

\[
 h_H(P)\le d_{\mathbb Q}(P)+\epsilon h_A(P)+O(1)
          \le (1/2+m\epsilon)h_H(P)+O(1)
\]

outside a fixed proper closed subset. Hence only finitely many four-corner lifts lie outside that subset, ranging over **all** quadratic fields. The conclusion allows points on exceptional curves and finitely many isolated points. It gives neither emptiness nor a numerical height bound. The usual weak Lang conjecture on the four-corner surface itself also gives non-density. Here the independent input is the explicit normalized discriminant saving for the cuboid lift.

On a fixed geometrically integral curve B over \(\mathbb Q\) of cuboid hyperplane degree e and geometric genus g, the same comparison on the smooth normalization gives finiteness whenever \((2g-2)/e>1/2\). Precisely, away from its finitely many singular images, the lift to the normalization has the same residue field. For any \(\delta>0\), \(h_{K_B}\ge ((2g-2)/e-\delta) h_H-O_\delta(1)\) by positivity of any rational divisor of positive degree. Choose a rational slope within this strict inequality if necessary. On the curve take the pullback of H for the ample comparison divisor. Then the assumed bounded-degree Vojta inequality has a zero-dimensional exceptional set and bounds the height. No assertion on all residual slopes follows.

## A fixed quadratic field under two additional hypotheses

Assume (i) weak Bombieri--Lang over the fixed field K and (ii) the classification of geometrically irreducible curves of genus at most one on the singular cuboid surface asserted in [Shuma Sato, Curves of Genus at Most One on the Perfect Cuboid Surface, Theorem 2](https://hexagonmath.org/pdf/2612.00964v1#page=1). The second input is a recent preprint claim. Its complete proof has not been independently verified here. The asserted list requires a zero edge, body diagonal, or face diagonal, a pair of equal edges up to sign, or an edge equal to \(\pm i c\).

The four-corner lifts avoid all those loci. An edge u or v vanishing puts the original point on a diagonal, where the distance to an endpoint is \(\sqrt2\) times a rational; the endpoints themselves fail. If w=0, then \(r_A^2+r_C^2=2\); all \(Lr_j\) are odd since X,Y have opposite parity, and multiplying by \(L^2\) contradicts reduction mod 8. Each face is positive, all entries are real, and c is positive. The equality \(u=\pm v\) puts one coordinate on the midline. After square symmetries let x=1/2 and \(s=2y-1\). Then \((4r_A r_D)^2=s^4+4\). For nonzero s this gives a rational right triangle with legs \(s^2\) and 2 whose area is the square \(s^2\), excluded by Fermat's square-area theorem. For s=0 the point is the center. Finally \(u=\pm w\) or \(v=\pm w\) gives a squared vertex distance \(S\pm U=1\) or \(S\pm V=1\); this contradicts odd \(Lr_j\) and even L.

For a fixed field K infinitude of the lifts would by (i) put infinitely many on a fixed curve. After a finite field extension if needed, normalization and Faltings' theorem force its geometric genus to be at most one. This contradicts (ii) and avoidance. Therefore each fixed d, including d=2, has finitely many configurations under these two inputs. Countably many such finiteness statements alone give no global finiteness.

## Intrinsic limit of the half-slope criterion

Consider a nonconstant putative family on the signed four-corner surface with smooth projective parameter curve C of geometric genus \(g_C\le1\), with generic projection in the affine plane. Suppose its members avoid the exceptional hyperplanes above generically, as every such family containing infinitely many physical solutions must. Work over an algebraic closure in characteristic zero. The map from C to the smooth quadric \(c^2=u^2+v^2+w^2\) given by \([U:V:W:S]\) extends as a morphism by properness. Write \(e_0>0\) for the degree of the pullback of the hyperplane line bundle. The four sections \(c\pm u,c\pm v\) divided by \(c+w\) are squares in the function field. In a locally nonvanishing trivialization of the line bundle all five sections have vanishing orders of common parity. They span the four projective coordinate sections and have no common zero. Thus their orders are all even at every point.

The missing square root amounts to adjoining \(\sqrt{(c-w)/(c+w)}\). Its geometric branch count b is the number of odd multiplicities of the zeros of \(c-w\), so \(b\le e_0\). If the double cover D is connected, Riemann--Hurwitz gives \(2g_D-2=4g_C-4+b\). The map to the cuboid surface on D is given on the affine chart by \([U:V:W:r_A r_C:r_B r_D:\sqrt{U^2+V^2}:S]\). Projection back to the quadric drops the three face coordinates, with empty center on the cuboid surface. Consequently if D maps with degree k to the normalized cuboid image B then \(k\deg_H B=2e_0\) and Riemann--Hurwitz yields

\[
 \frac{2g_B-2}{\deg_H B}\le \frac{4g_C-4+b}{2e_0}\le\frac12.
\]

For \(g_C=0\) the last comparison is strict. For a geometrically disconnected cover, use a degree-one component over C to obtain a ratio at most zero. Thus no hypothetical rational or elliptic signed family is removed by the preceding strict-slope Vojta criterion. This only diagnoses that criterion: actual discriminants along a family could conceivably admit a smaller upper bound, and the family need not exist.

Conversely, assuming the cited low-genus classification, such a C that contains infinitely many physical rational points has cuboid image of genus at least two by avoidance; hence the double cover is connected and \(4g_C-4+b\ge2\). In particular \(b\ge6\) for a rational family, and \(b\ge2\) for an elliptic family. This counterpart depends on the stated preprint hypothesis.
