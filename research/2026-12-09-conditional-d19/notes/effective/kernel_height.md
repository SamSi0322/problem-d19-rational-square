# A conditional height bound depending on the canonical kernel alone

Assume the bounded-degree, discriminant-coefficient-one Vojta conjecture for smooth projective varieties over number fields, with empty boundary. For a divisor A that is big, this gives

    h_K(T) ≤ d(T) + ε h_A(T) + O(1)

outside a proper closed set for algebraic points of a prescribed maximum degree. Here d(T) denotes the logarithm of the absolute root discriminant of the residue field; passage to a larger field only increases the root discriminant. Fixed base-field constants in the relative formulation can be absorbed. We use this conjecture in dimensions one and two. The following statements are conditional on this precise hypothesis.

Use physical coordinates (x,y)=(X/L,Y/L) in lowest common denominator, L positive. Attach corners A=0,B=1,C=1+i,D=i in Gaussian coordinates. Use v24 Paper 1's labeling convention, interchanging axes if needed, so that U_j=X+iY−Lc_j=m_j w_j², the m_j are positive, pairwise coprime odd squarefree integers, and n=∏m_j. Let H denote the absolute multiplicative projective Weil height. Put

    t = i U_A/U_C,       K0=Q(i,√2),       F=K0(√n).

**Theorem.** There is a constant c independent of every admissible radius, L, and n such that each rational four-distance point satisfies

    log H([1:x:y]) ≤ c(1+log n).

More precisely, for any ε>0 outside a fixed proper closed subset of the physical plane (including finitely many algebraic curves), its point satisfies

    √n ≤ H(t) ≤ c_ε n^(1/2+ε).

The exceptional subset and c_ε can depend on ε. The lower bound holds everywhere on the physical locus. The upper bound for arbitrary points in the first assertion allows a larger, unspecified coefficient. Neither estimate gives an upper bound for n by itself.

**Fixed surface and field.** Let E have equation v²=t³−t. The identities

    t³−t = (1−i)² U_A U_B U_D / U_C³,
    (t−i)(conjugate(t)+i) = 2L²/|U_C|²

follow by expansion. In the first, the factor U_A U_B U_D / U_C³ is n times the square of w_A w_B w_D/(m_C² w_C³). In the second, |U_C|=L times the rational distance to C, and is a nonzero integer. Hence t gives a point W of E(F), its complex conjugate gives a second, and the displayed norm has a square root in F. Over K0 this realizes the numerical point on one *fixed* double cover of E×E,

    Z²=(t1−i)(t2+i),       (t1,t2)=(t,conjugate(t)).

Its resolved projective model is the canonical-kernel surface Y₁ of v24 Paper 2, §3, after the fixed change of constants. The normalization in this function field is what the displayed affine equation specifies. Any convention for the factor 2 in the norm square becomes the same over K0. This construction maps numerical points into Y₁(F) individually and requires no global map from the varying surface back to the signed distance surface. The morphisms to the two x-coordinate lines recover the plane birationally after the finite projection: z=x+iy=(1+i)t1/(t1−i), w=x−iy=(1−i)t2/(t2+i), then x=(z+w)/2 and y=(z−w)/(2i). The height inequality for forms of fixed bidegree (1,1) gives

    h([1:x:y]) ≤ h(t1)+h(t2)+O(1) = 2h(t)+O(1).

The four-distance point avoids vertices, extended edges, midlines and diagonals by the v24 exclusions. Its lift belongs to the physical open of Y₁ used in the low-genus classification. A fixed proper closed subset upstairs projects into a proper closed subset of the plane: its dimension is at most one. The representation with permuted axes, if used, adds at most its reflected image to this subset.

**Canonical height comparison.** Write B=(t1=i)+(t2=−i) on E×E. Each fiber here consists of two reduced points on its elliptic factor, giving four smooth components in all. The only intersections between different families are four ordinary transverse nodes. The poles of the product defining the cover have even order, so the reduced branch divisor of the normalized double cover is precisely B. The canonical divisor formula for a finite flat double cover, along with the triviality of the abelian-surface canonical divisor, gives 2K=π*B up to linear equivalence. At a branch crossing the normal-cover equation is locally z²=uv, an A₁ rational double point, whose resolution is crepant. The same formula holds on the resolution, with π the composite to E×E. In particular K is big, since B is the sum of pullbacks of positive-degree divisors from both factors and π is generically finite. By the height machine,

    h_K(T) = ½[h(t1)+h(t2)]+O(1).

Here h_K denotes an ordinary Weil height of a canonical divisor. The error constant is independent of F. The normalized logarithmic discriminant d(F) is at most ½log n+log 8. Indeed the root discriminant of a compositum is at most the product of the factors' root discriminants. K0=Q(ζ₈) has root discriminant 4, and Q(√n) has discriminant at most 4n. The same bound holds for subfields by the discriminant tower formula.

**Outside and inside the exceptional set.** Apply the stated bounded-degree conjecture over K0 with A=K and maximum relative degree two. Off the proper closed exceptional locus this gives

    (1−η)h(t) ≤ ½ log n + O_η(1).

Choose η sufficiently small for each prescribed ε. One may also use root-discriminant bounds over a fixed absolute field, changing only the additive constant. To include the exceptional locus, consider each geometrically integral curve C in it that meets the physical open. By v24 Paper 2's fixed-kernel low-genus classification, its smooth projective normalization has genus at least two. Define C and its normalization over a fixed number field M containing K0. Apart from finitely many singular points an F-point on C lifts to its normalization over FM. Its degree over M is bounded and d(FM)≤d(F)+d(M). Apply the curve case of Vojta with empty boundary and A=K_C. It gives h_{K_C}≪1+log n off finitely many points of this fixed curve. For each t_j nonconstant on C, since K_C is ample, some mK_C−t_j^*O(1) has positive degree; a height for that divisor is bounded below. Consequently h(t_j)≤m h_{K_C}+O_C(1). A constant t_j is already bounded. The finitely many excluded/singular/zero-dimensional points have fixed height. Taking a maximum over this finite list proves the whole-locus assertion.

**An effective version.** Instead assume (H) an effective Bombieri–Lang height inequality on the *fixed* surface with an exceptional set of computably bounded presentation over integers independent of the varying field F, and off it a computable height bound c(1+log|D_F|) at bounded degree, and (M) an effective Mordell inequality on each fixed genus-at-least-two curve linear in 1+log|D_F|, uniformly for bounded degree. The whole-locus c is then computable. These are stronger explicit hypotheses, of the types in statements 25(b) and 16(c) in the Waterloo notes on the announced archive. For clarity, in (H) "bounded presentation" means computably bounded number, degrees and integer coefficients of equations in a specified projective chart, or in a fixed computable number field with computably bounded coefficient heights. If (H) gives a finite list of permissible equations without identifying which define the exceptional set, enumerate all nonidentically vanishing equations in that list. Their union contains the true proper exceptional set. Choose a fixed projective model and treat a finite chart cover (or add the omitted chart curves). Absolute irreducible decomposition and normalization give all its curve components. A genus-at-least-two component has an effective birational plane presentation. Apply (M) over the compositum with its field of definition; converting the height back uses fixed rational maps at nonsingular points, with computable bounded-degree and coefficient constants, and a finite algebraic exceptional locus. For genus-zero and genus-one components use the v24 classification; there are no physical lifts on them. Zero-dimensional loci and singular points are handled directly by elimination. This argument does not make the sharp exceptional-set bound effective unless the particular coefficient-one Vojta statement and associated comparison constants are effective. It provides a finite procedure for each bounded range of n. No numerical value for this global c or verification through its bound is claimed.

**Critical lower determinant.** Write t=a/b with Gaussian coprime a,b obtained by dividing iU_A,U_C by their Gaussian gcd γ. For an odd p|n, p does not divide L. No prime of Z[i] above p divides γ, since γ divides (1+i)L. At all primes above p simultaneously the value [a:b] is the same rational projective residue 0, −1, ∞ or 1 according to the label A,B,C,D that p divides. This also follows directly over Z[i]/(p), including when p splits. Thus every such p divides Im(a·conjugate(b)). Its absolute value J is independent of the unit used to normalize γ and equals

    J = |X²+Y²−L(X+Y)|/Norm(γ).

Vanishing would be the excluded circumcircle. Hence J≥n. Since Z[i] has class number one and a,b are coprime, H(t)=max(|a|,|b|). Thus n≤J≤H(t)². Combining with the sharp generic upper bound gives 1≤J/n≪_ε n^ε, renaming ε. This comparison explains the unresolved sharp boundary. The necessary inequalities admit growing n with bounded or slowly growing J/n.

**Sources.** v24 Paper 2, §3 on the canonical kernel norm cover, its plane coordinates, and its low-genus curves. The form of bounded-degree Vojta, with normalized discriminant coefficient one, is recorded in the source audit. All statements using Vojta, (H), or (M) above are conditional.
