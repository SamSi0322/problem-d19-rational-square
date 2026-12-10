# Exact generic rank of the split-support family

Use the elliptic parameter curve C and the functions A,B,D,N of split_support.md. The Mordell–Weil group of E_N over Q(C) has rank exactly two. At the rational parameter s=29/21 the algebraic rank jumps to four.

Put t=s−1/s. Then N=(4−t²)s²; the two curves E_N and E_(4−t²) are isomorphic over Q(C). One has

    Q(C) = Q(t)(sqrt(t²+4), sqrt(−2t(3t−2))).

In fact s=(t+sqrt(t²+4))/2 for the choice sqrt(t²+4)=s+1/s, and w/s yields the second radical. The two characters are independent because their geometrically simple finite zero sets are disjoint. The four eigenspaces of the Galois group on E_(4−t²)(Q(C)) tensored with Q are the rational generic ranks of the twists E_f over Q(t), with f=(4−t²)g and g running through 1, t²+4, −2t(3t−2), and the product of the last two polynomials. This is the usual twist isomorphism (x,y)↦(g x,g sqrt(g) y), or its inverse, on each quadratic-character eigenspace.

For each such f, let C_f denote the smooth completion of z²=f(t), with Jacobian J_f. Trivializing the twist over Q(C_f) identifies sections with morphisms C_f→E_1 that intertwine the hyperelliptic involution with negation. A rational map between the smooth projective curves extends across every point. Passing to Jacobians gives a homomorphism to Hom_Q(J_f,E_1) with finite kernel: a constant map in this eigenspace takes values in the two-torsion. Consequently the generic rank contribution is at most the rank of this Hom group. The four curves have respective genera zero, one, one and two, by their squarefree equations of degrees 2,4,4,6. Each genus-one factor contributes at most one since any nonzero rational homomorphism would be an isogeny, and End_Q(E_1)=Z (the geometric endomorphism algebra Q(i) has fixed field Q under conjugation).

For the genus-two factor z²=(16−t⁴)(−2t(3t−2)), reduction at 7 is good. Its Jacobian has Frobenius characteristic polynomial x⁴−2x³−2x²−14x+49, coprime to x²+7 for E_1. A nonzero rational homomorphism would give a surjection of rational ℓ-adic Tate modules for any prime ℓ≠7 and force divisibility of the two characteristic polynomials at 7. Thus this factor contributes zero. This proves rank at most two. The sections P=(ρ²,2ρuv), Q=(BD,B²w) are independent by the good rational specialization at s=29/21: the two Kummer maps and torsion cosets checked in split_support.gp distinguish their classes independently there. A generic integral relation modulo torsion would specialize to such a relation in the good fiber. This proves rank exactly two and accounts for both known sections up to finite index and torsion.

Run generic_rank.gp with PARI/GP, then compare stdout with generic_rank.out. The separate split_support.gp verifies the specialization rank.
