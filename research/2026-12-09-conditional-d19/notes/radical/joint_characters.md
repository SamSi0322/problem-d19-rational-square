# Specialization of all the Kummer characters on a hypothetical exceptional curve

This lemma examines a proposed way to eliminate a fixed exceptional curve on the signed square surface: impose bounded-degree Vojta height inequalities on several different sign covers and combine their coefficients. The lemma applies to every collection of the five Gaussian characters once their functions and base curve are defined over a fixed number field. It also applies to higher abelian Kummer exponents.

Let B be a smooth projective geometrically integral curve over a number field K, with an ample divisor A. Fix m≥2, enlarge K once to contain the mth roots of unity if needed, and take a finite family of nonzero functions f_j on B. Suppose the chosen connected component of the normalized simultaneous radical cover is geometrically integral over K. Fixed extensions of constants and fixed multipliers in the functions may be included in K. Let π:C→B be any such Kummer cover, including one formed from any chosen subgroup of the characters. At every geometric branch value x write e_x for its geometric ramification index. Let D be the reduced branch divisor, and Δ the Q-divisor with coefficient 1−1/e_x at x. Values of P where radicals vanish or have poles may be omitted, as there are finitely many. The residue field of a lifted point is L_P=K(f_j(P)^(1/m) for the chosen generators), with roots compatible with the component. The field is independent of which lift is chosen, since μ_m⊂K. Write d(L_P) for the logarithm of its absolute root discriminant. Heights and finite counting functions are normalized over Q.

**Lemma.** Assume the ordinary fixed-number-field abc conjecture for K. For K-rational P on B and every ε>0,

    h_(K_B)(P)+h_Δ(P)−ε h_A(P)−O_ε(1) ≤ d(L_P) ≤ h_Δ(P)+O(1).

In particular, when B has genus one and P has unbounded height,

    d(L_P) = h_Δ(P)+o(h_A(P)),
    h_(K_C)(P') = h_Δ(P)+O(1)       for every lift P'.

These conclusions hold simultaneously for all finitely many quotient covers, even as different specializations have different Galois groups. In genus zero the lower estimate already gives the bounded-degree canonical Vojta inequality upstairs along these lifted rational base points. The inequalities on this finite family of covers bring no new leading-order incompatibility on a rational or positive-rank elliptic parameter curve under the fixed-field abc hypothesis.

**Proof.** Outside a fixed finite set of primes the supports of the zeros and poles have individually good reduction and are mutually disjoint. The functions have no vertical divisors, and the residue characteristic is prime to m. A rational section meeting a marked value with intersection multiplicity I specializes each valuation to I times the corresponding vanishing/pole order a_j. These statements follow locally by writing f_j as a uniformizer to power a_j times a unit, after an unramified extension if necessary. Away from all marked values all valuations vanish. Locally adjoining mth roots of units is unramified at these good primes, since it becomes solvable over the maximal unramified extension by Hensel lifting. Thus if e=m/gcd(m,a_1,...,a_k), the specialized tame inertia has order e/gcd(e,I); e=1 makes no contribution. This remains valid when some characters become dependent in the specialization. For the same reason the geometric cover has inertia index e at that value. Since the extensions are Galois, the normalized discriminant contribution at a prime over this contact is

    (1−gcd(e,I)/e) log N(p) / [K:Q].

Bad primes have a uniformly bounded contribution: the local groups K_p^×/K_p^(×m) are finite, so each completion lies in one fixed finite local compositum. The contribution of the base discriminant is constant.

For I≥1 the difference (1−1/e)I−(1−gcd(e,I)/e) lies between 0 and I−1. At archimedean and bad places effective divisor heights are bounded below up to constants depending only on the models. Consequently

    −O(1) ≤ h_Δ(P)−d(L_P) ≤ h_D(P)−N_D^(1)(P)+O(1).

For every D, including the empty divisor, the curve consequence of abc gives

    N_D^(1)(P) ≥ h_(K_B)(P)+h_D(P)−εh_A(P)−O_ε(1).

For clarity, choose a K-defined Belyi function F on B mapping D into {0,1,∞}; this follows by applying Belyi's polynomial construction to the branch values and the images of D for an initial rational function. For the reduced full inverse image Z of the three values, Riemann–Hurwitz gives F*(∞) linearly equivalent to K_B+Z. Apply abc_K to F(P), subtract N_(Z−D)^(1)≤h_(Z−D)+O(1), and use h_F≪h_A+1 to absorb the ε loss. This proves the two-sided estimate. Finally K_C is Q-linearly equivalent to π*(K_B+Δ) by Riemann–Hurwitz; the canonical class on a genus-one base is trivial. The proof is identical for each subgroup after choosing its generators. There are finitely many, so the asymptotic statements hold along the same sequences.

For m=2 this states in elementary terms that the odd-valuation conductor of each character or subgroup captures the entire leading height of its reduced branch divisor on an elliptic base. Summing the discriminants of five different characters while charging their common branch values only once on the other side would miscount the same contact. The lemma concerns the normalized curve covers and their valid canonical inequalities. It does not classify which exceptional curves on the surface exist, or prevent additional global information from its arithmetic or its embedding in the surface.
