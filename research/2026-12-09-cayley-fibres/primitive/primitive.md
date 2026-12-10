# Primitive integer test and moving-prime constraints

For positive squarefree odd n>1 write each marked triangle as (h_i,k_i,rho_i)=(H_i,K_i,R_i)/D_i, i=1,2, with K_i²−H_i²=nD_i² and H_i²+K_i²=R_i². All quantities are strictly positive. The numerators form a primitive Pythagorean triple. Indeed first use the primitive H,K,R up to a rational factor c/D in lowest terms; then c² divides n, giving c=1. The odd leg and odd hypotenuse imply nD_i² is odd, so D_i is odd. No prime dividing R_i divides nD_i: the Pythagorean and difference formulas force any such odd prime to divide both legs. All primes of R_i are 1 modulo 4. Every odd prime of nD_i admits a square root of 2, since modulo that prime H_i,K_i are nonzero with K_i²=H_i² and R_i²=2H_i².

Put A=R₁R₂ and B=nD₁D₂. The integer-square question for the ordered pair is exactly

    A + εB = z²,       ε = −χ₄(B),      z a positive even integer.

Indeed in the prior trace formula the denominator becomes (R₁+K₁)(R₂+K₂). If K_i is odd then R_i+K_i is twice a square, by primitive Pythagorean parametrization; if K_i is even it is a square. Parity of K_i is common to the two triangles: reduction modulo 8 with the even leg divisible by 4 gives n≡+1 when K is odd, n≡−1 when K is even. Thus the denominator is always a nonzero integer square, and a rational square integer is an integer square. A≡1 modulo 4, since each primitive hypotenuse has only 1-mod-4 factors. As B is odd, the even z requires ε=−χ₄(B). For each trace R_i>√n D_i, hence both real candidates are positive. Conversely, the earlier proved reconstruction from a marked pair gives an actual plane point for such an integer square.

For every odd p|A with p∤B one must have (2D₁D₂/p)=1, even if the exponent of p in A is even. In fact p|R_i implies p≡1 modulo 4 and nD_i²≡2K_i² modulo p, so reduction of z² gives (εB/p)=(2D₁D₂/p). At every odd p|B with p∤A one must have (R₁R₂/p)=1, with no exception for even exponents. The global quaternion (A,B) is split: the conic x²=A y²+εB w² has rational point (z,1,1), and (A,−1) is split since A is a sum of two squares. These conditions involve moving primes of the trace numerators and denominators. The quadratic residue checks can be stronger than vanishing of the quaternion alone. Any common divisor of A and B is supported on primes 1 modulo 8, as R_i is coprime to nD_i and p|D_j splits the field Q(√2).

## A second prime-support test using the actual scale

For a non-diagonal rational solution of the symmetric equation
F=2s⁴−(1+a²)(1+b²)s²+a²(1−b²)²+b²(1−a²)²=0, with the usual strict parameter range, set Z=s²/(ab). Write Z=P/Q in lowest terms. Every odd prime factor of P−2Q and P+2Q is 1 or 7 modulo 8. The same assertion holds for Z′=4s²/((1−a²)(1−b²)). These integers are nonzero in the open physical range: after setting s²=±2ab, the two identities below would require a=±b or ab=±1, which is impossible (the diagonal gives squareclass 2). Transforming both coordinates by (1−a)/(1+a) preserves positivity, avoids ±1 and sends the diagonal only to the diagonal; the same argument applies to Z′.

Fix an odd p with (2/p)=−1. Inverting a and dividing s by a preserves F=0 and Z, and similarly for b. Thus assume a,b are p-integral. Since F is monic in s up to the p-unit 2, s is also integral. If a,b are units then s²≡2ab or −2ab modulo p would force (a−b)(1−ab)≡0 or (a+b)(1+ab)≡0, respectively, by

    F|s²= 2ab = (a−b)²(1−ab)²,
    F|s²=−2ab = (a+b)²(1+ab)².

Each alternative requires 2 to be square in the residue field (e.g. s²=2a² or 2). If exactly one parameter is a nonunit, s≡0 would force the other parameter to vanish by reducing F, so s²±2ab are both units. If both are nonunits then s has positive valuation: the other reduction possibility 2s²=1 is impossible. The equation gives

    s² ((1+a²)(1+b²)−2s²) = a²(1−b²)²+b²(1−a²)².

The parenthesized left factor is a unit congruent to 1. If the valuations of a,b differ, v_p(s²)=2 min(v_p(a),v_p(b))<v_p(ab), so v_p(s²+2ab)=v_p(s²−2ab). If their common valuation is j, then v_p(s)≥j by the same equation. After division by p^(2j), vanishing of either s²±2ab to order >2j would imply the scaled residues of a,b agree up to sign, and the square (s/p^j)² would be twice the square of a unit, impossible. Consequently the two valuations agree. Since gcd(P−2Q,P+2Q) divides 4, equality of the valuations of their ratio implies p divides neither. The simultaneous change (a,b,s)→((1−a)/(1+a),(1−b)/(1+b),2s/((1+a)(1+b))) replaces Z by Z′, giving the second statement.

In primitive coordinates let T=A+εB. The same two quantities are Z=T/(H₁H₂) and Z′=T/(K₁K₂), since 2a/(1+a²)=h₁/rho₁, (1−a²)/(1+a²)=k₁/rho₁ and similarly at the second trace. They satisfy the two Pell-type identities

    T²−4(H₁H₂)² = n(R₁D₂+εR₂D₁)²,
    4(K₁K₂)²−T² = n(R₁D₂−εR₂D₁)².

The two identities alone control valuation parity at odd primes inert in Q(√2). The local proof excludes inert divisors even to even multiplicity after reducing Z and Z′.

## Reciprocity and a conductor-16 restriction

For any odd prime p dividing nD of a primitive marked triangle one has

    (R/p)=χ₁₆(p),

where χ₁₆ on the residue classes ±1, ±7 modulo 16 is +1 on ±1 and −1 on ±7. This is a multiplicative character on the subgroup {±1,±7}. To see this, write R=u²+v² in primitive Pythagorean parameters of opposite parity. Up to sign, nD²=u⁴−6u²v²+v⁴. At p|nD neither u nor v vanishes. Writing j=u/v mod p gives (j²−1)²=4j², so j=±1±√2 in the residue field and R/v²=4±2√2. The prime p splits 2, as already proved. The two choices 2±√2 have the same squareclass since their product is 2. Thus the character of R equals that of 2+√2. The latter is a square precisely when p≡±1 modulo 16. Indeed in an algebraic closure choose a primitive sixteenth root ζ. The elements ζ+ζ⁻¹ and ζ³+ζ⁻³ square to 2±√2, respectively, with a compatible choice of √2. Such an element belongs to the prime field precisely when Frobenius fixes ζ up to inversion. This follows because a given sum determines the pair {ζ,ζ⁻¹} through its quadratic equation. Equivalently p≡±1 modulo 16, proving the claim.

It follows that (D/R)=(R/D)=χ₁₆(D), where the symbols are Jacobi symbols (value 1 for denominator 1). Indeed all prime factors of R are 1 modulo 4, and D is odd. In particular at every p|n, (R₁R₂/p)=1 automatically. Also (2/R)=χ₁₆(n), since (n/p)=(2/p) at each p|R, by the primitive triangle equations, and (n/R)=(R/n).

If A+εB is a square, then the following necessary condition holds:

    (D₁/R₁)(D₂/R₂) = (2/R₁) = (2/R₂).

Here is a proof that includes primes shared across the two triangles. Set a=R₁, b=R₂, d=D₁ and e=D₂. For each p|ae put α=v_p(a), δ=v_p(e), a₀=a/p^α, e₀=e/p^δ. The following local identity omits all factors with exponent zero (so no Legendre symbols of zero are needed):

    (d/p)^α (b/p)^δ = (2/p)^α (e₀/p)^α (a₀/p)^δ.

When δ=0, reduce the integer square mod p as above to get (2de/p)=1. When α=0 one obtains (ab/p)=1. In the remaining case p divides both a and e, hence p≡1 modulo 8 and p∤nbd. The symbol of n is (2/p)=1 by the first marked triangle, and ε and −1 are also squares mod p. If α<δ, reduction of ab+εnde after division by p^α forces α even and (a₀b/p)=1. If α>δ the same argument forces δ even and (de₀/p)=1. If α=δ even, every exponent in the displayed identity is even. If α=δ odd then the residues of the two leading terms must cancel, forcing (a₀b/p)=(de₀/p). These cases prove the local equality.

Multiply over p|ae. In the terms involving a₀,e₀ every unordered cross pairing of distinct primes p|a and q|e yields (p/q)(q/p) to the same multiplicity. Each product is 1 by quadratic reciprocity since p≡1 modulo 4. Thus (d/a)(b/e)=(2/a). Again by quadratic reciprocity (b/e)=(e/b). Exchanging the two triangles proves the second equality.

Consequently physical pairs with even primitive legs divisible by 8 obey D₁≡±D₂ modulo 16. Indeed the even leg is 2uv, so its divisibility by 8 makes one Pythagorean parameter divisible by 4. Hence R=u²+v²≡1 modulo 8 and (2/R)=1. Injecting χ₁₆(D) into the reciprocity identity above proves χ₁₆(D₁)=χ₁₆(D₂); on the residue classes allowed for D this means congruence up to sign. We have not established that this restriction separates physical from nonphysical pairs on a fixed kernel. In all cases it is only a necessary condition.
