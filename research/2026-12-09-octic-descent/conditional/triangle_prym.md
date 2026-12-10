# Finitely many rational curve images with a genus-two triangle cover

Write K=Q(i), E:y²=f(z)=z(z−1)(z−i), c=1+i and A=Res_{K/Q} E. The statement End_Q A=Z and Q-simplicity are proved in triangle_descent.tex. A signed family consists of a smooth projective geometrically integral curve B/Q with rational functions x,y,r_j such that r_j²=(x−x_j)²+(y−y_j)² at all four unit square vertices. Assume its image in the affine plane is nonconstant. Both z=x+iy and w=x−iy are nonconstant, as conjugation interchanges them. The following assertions apply also after square symmetries selecting any of the four omitted corners.

Let r be the number of geometric places on B at which z has odd local degree above {0,1,i,∞}. Then

* For genus zero, r≥6.
* For genus one, r≥4.
* Only finitely many images of Q-defined signed genus-zero families have r=6, regardless of degree. This finiteness is unconditional and ineffective.

A family with infinitely many parameter values can have only one image. No assertion here implies that any image with a rational point exists, or that every isolated rational point must lie on one of these curves.

## The double cover and its Jacobian

Let t be the product of the three signed distance functions for 0,1,i, so f(z)conjugate(f(z))=t². Take F=2t+f(z)+conjugate(f(z)) unless identically zero, in which case take 2t−f(z)−conjugate(f(z)). These rational functions have respective quotients (1+t/f)² and −(1−t/f)² by f=f(z); −1 is a square in K. Since t is nonzero generically at least one choice is nonzero. Let D be the normalization of B on adjoining √F. The projection D_K→E is given by (z,√f); Weil restriction yields a Q-map Φ:D→A. The deck involution acts by Φ∘ι=−Φ. All maps extend from function fields by properness. The geometric branch degree of D→B is r; the pole order of f is three times the pole order of z.

For genus B≤1 this cover must be geometrically connected. Otherwise F=a h² for a∈Q* and h∈Q(B)*: a disconnected geometric quadratic cover is split over Q or is induced by a quadratic extension of its constants. Twisting by a constant gives a Q-map B→A_a (or its inverse-parameter twist, the same squareclass). In genus zero this is impossible since abelian varieties contain no rational curves. In genus one the corresponding morphism of Jacobians has nonzero elliptic image over Q, contrary to Q-simplicity of A_a. This argument works for genus-one torsors as well.

The Q-homomorphism J_D→A from Φ has nonzero connected image, hence is surjective. It vanishes on the ι-invariant abelian part since Φ∘ι=−Φ. Thus the anti-invariant part (the Prym up to isogeny) has dimension at least two. Its dimension is g(D)−g(B)=g(B)−1+r/2 by Riemann–Hurwitz. This proves both floors.

## Finiteness in the equality case over genus zero

If r=6, then D has genus two and J_D→A is a Q-isogeny. Over every odd prime E has good reduction at all places of K by its Legendre discriminant, and K/Q is unramified there. Weil restriction therefore has good reduction at all odd primes. Good reduction is preserved by isogeny (Néron–Ogg–Shafarevich). By Faltings' Shafarevich theorem there are only finitely many Q-isomorphism classes of principally polarized abelian surfaces with this good reduction. Strong Torelli gives finitely many possibilities for D over Q. Indeed over the algebraic closure every polarized Jacobian isomorphism is ± a curve isomorphism, and in genus two the minus sign is induced by the hyperelliptic involution. The resulting curve isomorphism is unique for a specified polarized isomorphism and descends when the latter does. Since B has genus zero, ι is the unique hyperelliptic involution of D.

Fix one such D. Hom_Q(J_D,A) is free of rank one because J_D∼A and End_Q^0(A)=Q. Fix a generator ψ₀. Let κ be the canonical divisor class of D and define the Q-map Ψ(P)=ψ₀([2P−κ]). For any of the maps Φ, write its induced homomorphism as mψ₀. As P+ιP is canonical, subtract the two values of Φ to get

    [2]Φ(P) = [m]Ψ(P),       m ∈ Z outside {0}.

The irreducible curve Ψ(D) cannot be a translate of an elliptic subgroup even geometrically. If it were, its stabilizer would be a one-dimensional abelian subvariety defined over Q (its image curve is defined over Q), contradicting simplicity. Fix a symmetric ample canonical height on A. By the Bogomolov theorem for curves in abelian varieties there exists δ>0 such that Ψ(D) contains only finitely many algebraic points of height below δ. Since Ψ is nonconstant, only finitely many points of D map to that set.

Let T and −T be the two points on E above c, which is different from each branch value of the abscissa. Over the algebraic closure write Φ=(Φ₁,Φ₂) with Φ₂ taking values in conjugate(E). If Φ₁ takes value T or −T unramified at P, then z−c has valuation one. For all four j the valuation parities of z−c_j and w−conjugate(c_j) agree, since their product is r_j². At P this parity vector for z is the basis vector belonging to c. For w, a pole of odd order would give the all-ones vector, a pole of even order gives zero, and a finite value at a different corner gives either another basis vector or zero. Hence w(P)=conjugate(c), and Φ(P) belongs to the fixed four-point set {±T}×{±conjugate(T)}.

At every such P the equality of maps gives height(Ψ(P)) ≤ C/m² for the fixed maximum C of height([2]Φ(P)) on this four-point set. For sufficiently large |m|, the set of possible P is contained in the preceding finite set. On the other hand Φ₁ has degree k=m² deg(Ψ₁)/4, since [2] on E has degree four. Riemann–Hurwitz gives total ramification two for Φ₁:D→E. A fiber loses at most twice its ramification contribution when one counts only unramified preimages (e≤2(e−1) for e≥2). There are therefore at least 2k−4 distinct unramified preimages of {±T}. This number tends to infinity with |m|, a contradiction. Thus m is bounded.

For each fixed m the finitely many Φ satisfying this equation differ by constant two-torsion. Their coordinates determine z,w and therefore x,y. For each of those maps only the finitely many choices of the four signs remain. Taking the images and then the union over the finitely many D proves the assertion.

**External inputs.** G. Faltings, Endlichkeitssätze für abelsche Varietäten über Zahlkörpern, Invent. Math. 73 (1983), 349–366; the polarized form with prescribed degree and good reduction is also stated at https://math.stanford.edu/~conrad/mordellsem/Notes/L20.pdf . For the small-point theorem see S. Zhang, Equidistribution of small points on abelian varieties, Ann. of Math. 147 (1998), 159–165; the torsion-translate formulation is stated in Theorem 2.13 at https://www.kurims.kyoto-u.ac.jp/~kenkyubu/bessatsu/open/B25/pdf/B25_007.pdf . For the comparison with earlier contact bounds see the v24 monograph and Paper 2, section 5. The present r counts geometric odd-degree contacts in four marked fibers, including tangencies of odd degree; the v24 M_j count specified simple contacts.
