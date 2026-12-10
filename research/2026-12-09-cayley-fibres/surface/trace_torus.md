# Independence in the quadratic trace torus

Let a physical mixed point have ordered traces M,N on E_n, with n>1 odd squarefree, all prime divisors ±1 modulo 8. At U=M,N let h,k,ρ>0 be the rational marked data ρ²=h²+k², k²−h²=n. Denote the even leg by e and the odd leg by o, meaning their 2-adic valuations are positive and zero respectively. The dyadic lemmas of the octic-descent supplement prove that ρ is a unit and that a physical pair has distinct even-leg depths. Set D=n if n≡7 mod 8, D=−n if n≡1 mod 8. Then D≡7 mod 8, ρ²+D=2e², ρ²−D=2o². The field K=Q(√D) has only the roots of unity ±1: it is quadratic and |D|=n is odd, squarefree and coprime to 3.

**Theorem.** The two elements L_M,L_N in the norm-one torus K¹, defined by

    L_U = (ρ_U+√D)/(ρ_U−√D),

are multiplicatively independent modulo roots of unity. This holds for every rational marked pair of distinct even-leg depths, whether or not the scale is rational. The selected Cayley chart is the chart with D≡7 mod 8. The statement need not be applied to the other sign chart.

**Proof.** Strict positivity of the legs makes the denominators nonzero. L_U is the class of 2 in K*/K*² because L_U=(ρ_U+√D)²/(2o_U²). Neither 2 nor −2 is a square in K: otherwise K would be Q(√2) or Q(√−2), impossible here. Thus L_U is not a square times a root of unity. Its trace equals 2e_U²/o_U², nonzero with valuation 1+2v₂(e_U). In particular L_U is neither 1 nor −1, whose rational traces have valuation one, so the subgroup already has positive rank.

If L_M,L_N generate rank one modulo {±1}, write L_U=±T^{j_U} with T a generator modulo torsion chosen in the group they generate together with −1. In particular N(T)=1 and both j_U are odd. There is exactly one place over 2 since D≡7 mod 8 and K₂=Q₂(i), so norm one implies T is a unit there. The residue field is F₂. Thus t=T+T^{-1} is rational, 2-integral and reduces to zero; in particular v₂(t)≥1, and t≠0 since T is nontorsion.

For any odd integer j, the trace polynomial C_|j|(X) defined by C_0=2, C_1=X, C_{j+2}=XC_{j+1}−C_j satisfies C_|j|(t)=T^j+T^{−j} and

    C_{2m+1}(X) = (−1)^m (2m+1)X + X³ Z[X].

This follows by induction from the recurrence (or use the identity C'_j(2cos θ)=j sin(jθ)/sin θ at θ=π/2). Hence v₂(C_|j|(t))=v₂(t) for all odd j. Both rational traces L_M+L_M^{-1} and L_N+L_N^{-1} must then have the same valuation, contradicting the displayed marked trace expression. This completes the proof for both signs of n at 2.

**Connection to attempted construction.** With the marked half-angle parameter a=h/(ρ+k) for D=n, the torus coordinate X=(ρ+√D)/(√2 h) satisfies X+1/X=(a+1/a)/√2, X²=L_U. For D=−n swap the roles of h,k and replace a by (1−a)/(1+a). The same identities hold over K(√2). A nonzero monomial relation X_M^r X_N^s=ζ, with ζ a root of unity, contradicts the theorem upon squaring and taking a power to remove torsion. Thus no one-dimensional subtorus, or torsion translate of one, in the selected Cayley torus can supply a physical point. General translates can contain points and multiplicative independence itself does not settle D19.

**Additional support consequence.** If n≡1 mod 8, K is imaginary. On K¹ the map sending an element to its finite-prime valuations has torsion kernel, since an algebraic unit of norm 1 in an imaginary quadratic field is a root of unity. At every inert or ramified prime valuations vanish. The valuations of L_M,L_N therefore have rank two on split prime pairs. Explicitly at odd p the rational trace 2(e/o)² has negative valuation exactly when the primitive odd leg has p in its numerator after writing e/o in lowest terms. In that case the two split valuations are opposite, with magnitude 2 times the denominator valuation of e/o. If the rational trace is integral, L_U and L_U^{-1} are integral since they satisfy the same monic quadratic. Hence at least two distinct odd split primes divide these two denominators, and the two signed valuation rows have nonzero determinant for some prime pair. For n≡7 mod 8 the corresponding imaginary-unit deduction does not apply.
