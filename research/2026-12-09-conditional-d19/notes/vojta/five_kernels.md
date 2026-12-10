# Five uniform squarefree-kernel height bounds

Write a physical four-distance point as (X/L,Y/L), in primitive integers with L positive. Its height is H=max(|X|,|Y|,L). Write m_j for the positive squarefree part of gcd(|X−L x_j|,|Y−L y_j|) at corner j, n=∏m_j and ℓ=sf(L). All heights below are absolute logarithmic heights except for this multiplicative H.

**Theorem.** Assume rational abc and weak Bombieri–Lang for the one smooth projective signed-distance surface X of the unit square. There is a constant C≥1, depending only on the square, such that every point anywhere in the plane with four rational distances satisfies

    H ≤ C (min{n, ℓn/m_A, ℓn/m_B, ℓn/m_C, ℓn/m_D})^C.

On a fixed nondegenerate signed curve the same conclusion, with a constant depending on the curve, follows from rational abc alone. For any such fixed curve and any one of the five quantities, the points where that quantity is bounded form an unconditionally finite set. The last assertion globally follows from weak Bombieri–Lang alone. The exponent and multiplicative constant in the global inequality are ineffective here. In particular it does not bound H by an absolute numerical cutoff. Each quantity on the right can vary with the point.

Only weak non-density on the signed surface over Q is assumed in the geometric step. The arithmetic step uses abc for triples of rational integers. No uniformity in number fields or twists, and no Vojta statement for algebraic points of varying degree, is required. The geometric input is v24 Paper 2, §5, the universal corner-incidence theorem for maps of smooth curves to the signed surface. An independent proof of the four-fiber implication needed here is in §5 of that paper.

## Five rational functions

Label the corners c_A,c_B,c_C,c_D=0,1,1+i,i and set z=x+iy and w=x−iy. Put T={0,1,1+i,i,∞}. If necessary exchange the two coordinate axes of the original square to make X odd and Y even. The labels for B,D are exchanged under this operation, and the list in the theorem is invariant. This splits the analysis of a fixed curve into itself and its reflected curve. All six pairwise corner-joining lines are already excluded for a rational solution by v24 or the direct edge and diagonal arguments in the earlier packet.

The v24 primitive Gaussian calculation gives

    L(z−c_j) = m_j u_j²,     u_j ∈ Z[i],

and the m_j are odd, pairwise coprime, and prime to L. This follows by separating the contents of the Pythagorean legs at each vertex and using the odd-real-leg primitive Pythagorean parametrization. A common prime in two contents divides their difference and L and hence contradicts primitivity. Equivalently n=sf(gcd(|X(X−L)|,|Y(Y−L)|)). At p not dividing L and dividing this gcd, only one of each pair X,X−L and Y,Y−L can vanish mod p, making the gcd valuation exactly that of the content at the unique common corner. At primes of L the gcd valuation is zero.

Fix one t₀∈T and let S=T minus {t₀}. Set J=S minus {∞}. Fix the positive real signs of the four distance coordinates and let

    f = ∏_{c_j∈J}(z−c_j),        T_J=∏_{c_j∈J} r_j.
    F_+ = 2T_J+f+f̄,             F_−=2T_J−f−f̄.

The involution denoted by the bar conjugates i, interchanges z,w and sends each c_j to its complex conjugate. The signed equations give f f̄=T_J². Thus F_+,F_− are rational functions defined over Q, and over Q(i) the two identities are F_+/f=(1+T_J/f)² and F_−/f=−(1−T_J/f)². Both are nonnegative at a physical point. At least one is positive because T_J>0. For every positive value its rational squareclass is respectively d_{t₀}=n if t₀=∞ and d_{t₀}=ℓ n/m_{t₀} otherwise. Indeed the Gaussian class of f is ∏_{j∈J}m_j times L to the power |J| modulo squares. A positive rational which is a Gaussian-rational square is a rational square. The sign in F_−/f is itself a Gaussian square. Each d_{t₀} displayed is squarefree since the factors are coprime.

## Why each double cover is hyperbolic above any nondegenerate curve

Let C/Q be a smooth projective normalization of a geometrically integral curve in the signed surface that meets the nondegenerate locus in a physical point and varies in the plane. Smooth points of the original curve lift to rational points of C. Singularities contribute only finitely many plane points. Both Gaussian projections are nonconstant: on a real curve their degrees agree and simultaneous constancy would make the plane image a point. Let g be the genus of C. On each C choose F=F_+ unless it is identically zero, in which case take F=F_−. Omit its finite set of zeros and poles. For each k∈T let B_k be the reduced set of preimages of k under z having odd local degree, and b_k its cardinality over the algebraic closure. The five sets are disjoint. The signed equations show that at such a point w hits the conjugate value with odd local degree. Indeed the four valuation parities of (z−c_j) are either one of the four basis vectors, the all-ones vector at an odd pole, or zero. They agree with the corresponding valuation parities for w. This also gives Galois stability of B_k over Q: the conjugation fixing the real coordinates interchanges the matching z,w conditions.

The quadratic cover adjoining √F has reduced branch divisor R=Σ_{k∈S} B_k on C. This follows from F/f being square over the geometric constant field, including the place ∞ when deg f as a polynomial in z is odd. At every point on every normalized component of this cover above a k∈S, the local degree of z is even. An odd degree on C acquires ramification index two, and degrees already even remain even. The same holds for w at the conjugate values. Consequently the simple-contact counts M_k of v24 Paper 2 §5 all vanish on this component for k∈S. The component maps nontrivially to the signed surface. The corner-incidence theorem forbids genus zero or one whenever the sum of the M_k over any four of T is zero and the image is nondegenerate. Thus every geometric component has genus ≥2. This argument also handles any constant multiple of F.

In particular when g≤1 the cover is geometrically connected: splitting would give a component birational to C. Riemann–Hurwitz yields

    4g−4+deg R = 2g(cover)−2 > 0.

For each fixed d, rational points of C with F in d times a rational square lift to the twist y²=F/d. The twist is also geometrically connected and of genus ≥2. Faltings proves finiteness. For g≥2 use Faltings on C itself.

## Height inequality and rational abc

Write D for the pullback of a plane line to C and e=deg D>0, so h_D=log H+O(1) on physical points. For a reduced Q-divisor R on C, the rational abc conjecture gives, at rational points outside R, the truncated inequality

    h_{K_C+R}(P) ≤ N_R^(1)(P) + ε h_D(P) + O_{C,R,D,ε}(1).

Here N_R^(1) counts log p once when P specializes into R at p, outside a fixed finite set of bad primes. For clarity choose a Q-defined Belyi map b:C→P¹, with R contained in the reduced inverse image T' of {0,1,∞}. Then K_C+T' is linearly equivalent to b*O(1), by Riemann–Hurwitz. Apply ordinary rational abc to b(P), compare finite good-prime intersections with T', and bound the additional truncated divisor T'−R by h_{T'−R}+O(1). The coefficient multiplying the height of b(P) can be made arbitrarily small relative to h_D. This also proves the displayed form when some points of R are nonrational, since only P and b must be rational. The finitely many exceptional fibers and bad primes are absorbed. References are Machiel van Frankenhuijsen, “ABC implies the radicalized Vojta height inequality for curves,” J. Number Theory 127 (2007), 292–300, and his AWS notes, Theorem 6.1 on marked Belyi maps. https://www.sciencedirect.com/science/article/pii/S0022314X07000753 and https://swc-math.github.io/aws/1998/98Frankenhuysen.pdf

For a fixed C, spread out the curve, the parity divisor div F=R+2E for some integral divisor E, and the branch points at all primes outside a finite set so that R is étale there. An integral section P meets at most one geometric point of R in good reduction. Let k_p be its intersection multiplicity with R. Then ord_p F(P)≡k_p mod 2. In our physical specializations this is the parity of ord_p d_{t₀}. The integer inequality 2·1_{k_p>0}≤k_p+1_{k_p odd} proves

    2 N_R^(1)(P) ≤ h_R(P)+log d_{t₀}+O(1).

Here nonnegative archimedean local heights can be arranged up to bounded constants because R is effective. The finite exceptional primes contribute only bounded amounts to a truncated count. Combining the inequalities gives

    h_{2K_C+R}(P) ≤ log d_{t₀} + 2ε h_D(P) + O(1).

For g≤1 the divisor on the left has positive degree by the four-fiber argument. For every η>0, a direct comparison of heights of divisors on a curve gives

    log H(P) ≤ ( e/(4g−4+Σ_{k≠t₀}b_k) + η ) log d_{t₀} + O_{C,η}(1).

Indeed a divisor with strictly positive degree is ample, so its height is bounded from below. Apply that observation to the difference between 2K_C+R and any rational multiple of D of smaller degree, and then take ε small. Apply this construction to each of the five t₀ on the fixed curve. Weak Bombieri–Lang on the smooth signed surface leaves finitely many curves and points. Any geometric irreducible component not defined over Q meets each distinct conjugate in finitely many points and thus contributes finitely many rational points. After applying Faltings to curves of genus ≥2, take the maximum of the remaining constants. This proves the theorem.

## Sharp form on any surviving elliptic curve

Suppose a nondegenerate Q-defined genus-one C has infinitely many physical points. Set w_∞=ℓ and w_j=m_j for the four finite corners. In a coordinate orientation with X odd, as the height of such points tends to infinity on C,

    log w_k / log H → b_k/e,     k∈T.

For the opposite parity orientation apply the same assertion to the reflected curve and exchange B,D. The b_k and e are unchanged under this reflection up to this permutation, since z transforms to i times its conjugate and signed parity interchanges matched z,w fibers.

For each t₀, away from the fixed bad primes, p|d_{t₀} forces an intersection with R, giving the reverse bound log d_{t₀}≤N_R^(1)(P)+O(1)≤h_R(P)+O(1). Since the canonical divisor on a genus-one curve has degree zero, the lower and upper inequalities yield log d_{t₀}/log H→(Σ_{k≠t₀} b_k)/e. This uses h_R/h_D→deg R/e, another application of comparison by positive-degree divisors. Now log d_{t₀}=Σ_{k≠t₀}log w_k. The five by five matrix with diagonal zero and all other entries one is invertible, giving the individual limits. Moreover when b_k=0, w_k comes from a finite set on C. Indeed at all good primes the five reduced sets B_s stay disjoint. The pattern of membership of p among the five squarefree d_t, for p|w_k, requires the specialization of P to lie in B_k, by the parity and disjointness just proved. The omitted finitely many points are harmless.

The height restriction and these asymptotics constrain the squarefree data in any infinite family. A single exceptional rational point with a particular n satisfies no contradiction of this type. Proving the hypotheses of the theorem would not settle the existence of that point.

## Uniform cardinality using weak Bombieri–Lang only for surfaces

Assume the ordinary weak Bombieri–Lang conjecture for smooth projective surfaces of general type over Q. There is an absolute B such that each of the five individual kernels d_t takes each fixed value at at most B physical points in the entire plane. Consequently the same assertion for min_t d_t holds with 5B. In particular this strengthens the conditional hypothesis for the canonical-kernel cardinality in v24 C2. The conjecture here is non-density in dimension two. No uniform conjecture, no abc inequality and no effective bound is needed for this implication.

Indeed take the finite list of normalized Q-curves left by weak BL on X. For each curve C of genus ≤1 and one t, take the geometrically connected hyperbolic curve D→C above, with deck involution ι. The quotient (D×D)/⟨(ι,ι)⟩ has a smooth projective general-type resolution. The quotient is étale in codimension one since the nonidentity automorphism on a smooth curve has finitely many fixed points. At a fixed point pair its local action is simultaneous negation of parameters, so the quotient singularity is a canonical ordinary double point. The product of genus ≥2 curves has ample canonical divisor; the finite pullback of the canonical divisor on the quotient agrees with it. The resolution is crepant and has big canonical divisor. Apply weak BL to this single surface. The images in C×C of all rational points on its smooth locus belong to a fixed proper closed Z, since the resolution maps to C×C and a subvariety of dimension ≤1 has image of dimension ≤1. Add the finite singular images to Z.

For each squarefree d, let S_d consist of points P∈C(Q) in the considered open with F(P) in d times the rational squares. For P,Q∈S_d choose ordinates a√d,b√d on D with a,b rational. Their pair is invariant modulo the simultaneous involution, thus projects to a rational point of the quotient. In particular S_d×S_d⊂Z for every d. Of the components of Z, only finitely many are full vertical fibers. The sum k of their number and the number of isolated points is a uniform finite bound if S_d is supported over those first coordinates. For any other first coordinate in S_d, the full fiber of the nonvertical curve components contains at most the sum e' of their generic degrees over the first factor, counted after normalization. Zero-dimensional pieces add at most their total cardinality. Hence |S_d| is bounded independently of d. The finitely many omitted points in the original curves and their singularities can also be absorbed into the same uniform bound. Genus ≥2 base curves already contribute finitely many rational points. Summing over the BL list, five characters and both coordinate orientations proves the assertion.

The same argument proves v24 C3 for the joint twists of Y₂,₂ from ordinary weak Bombieri–Lang for surfaces over Q. To check component descent explicitly, over Q adjoin the two square roots defining Y₂,₂ to the generic point of C and normalize the resulting possibly disconnected multicover. The constant group G=(Z/2)² acts on its smooth geometric curve components transitively. Each component mapping through the physical locus has genus ≥2 by v24 Paper 2 §4: its morphism to Y₂,₂ has nonconstant plane image and normalizations of curves in that open have genus ≥2. In the componentwise product, take the union of Dᵢ×Dᵢ with the two factors on the same geometric component. It is defined over Q. Its diagonal G-quotient is geometrically integral because G permutes those diagonal component pairs transitively. Over the algebraic closure it is (Dᵢ×Dᵢ)/H for the stabilizer H of Dᵢ. The H-action on Dᵢ is faithful since the original generic G-action on a square-root fiber is free. At a fixed curve point the stabilizer is cyclic and acts faithfully on a local parameter in characteristic zero; here it is trivial or generated by one involution, so the product quotient again has at most A1 singularities and is of general type.

Given two base points realizing the same two squareclasses, choose their ordered radical lifts by multiplying rational numbers by fixed choices of √d₁ and √d₂. Every Galois automorphism acts on both lifts by the same deck element. Change either lift by a deck element to arrange that the two lifts belong to one geometric component. The Galois relation is preserved because G is constant abelian. Their simultaneous orbit is a rational point of the Q-defined quotient just described. The grid bound applies and counts base points. Each base point has at most four lifts on the fixed twist in the physical open. This gives an absolute uniform cardinality bound across all twists. The proof concerns the varying arithmetic genus of the restrictions and does not turn uniform boundedness into emptiness.
