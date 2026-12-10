# A direct fixed-field abc inequality for the entire four-distance surface

Let a hypothetical point be (X/L,Y/L) with primitive integers, L positive. Reflect in the diagonal if necessary to arrange X odd and Y even. The four integer hypotenuses imply L is even, and all four Gaussian displacements U_j=X+iY−Lc_j, with c_j=0,1,1+i,i, are nonzero. A vertex already has an irrational diagonal distance. Use the factorization U_j=m_j w_j² with m_j the squarefree part of gcd(Re U_j, Im U_j). It follows from the primitive Pythagorean parametrization with odd first leg. The m_j are positive, odd, pairwise coprime and coprime to L. Put n=∏m_j, and let d be the product of odd primes dividing L to odd order (not the radical of L).

Put u=(2(X+iY)/L−(1+i))/(1+i), so the four targets for u are precisely 1,−1,i,−i. Write u=A/B with coprime Gaussian integers; any simultaneous rotation by a unit gives the same expressions below. The cases A=0 or A⁴=B⁴ would put the point at the center or a vertex, both impossible. Define H=max(|A|,|B|). For a nonzero Gaussian integer E write

    Rad(E) = ∏_{π | E} N(π)^(1/2),       O(E) = ∏_{vπ(E) odd} N(π)^(1/2).

These use prime ideals of Z[i] once each. Thus Rad(E) ≤ (|E| O(E))^(1/2).

**Exact conductor identities.** The odd-order ideals of B are precisely the unique prime above 2 and the primes above d. The odd-order ideals of A−ζ_j B are precisely the primes above m_j, for the corner ζ_j=2c_j/(1+i)−1. In particular

    O(B)=√2 d,       O(A⁴−B⁴)=n,       O(B(A⁴−B⁴))=√2 dn.

To see this, first take an odd prime ideal above p. One has u−ζ_j=(1−i)m_j w_j²/L. If p does not divide L, u is integral and the four targets have pairwise distinct reductions. The parity of the valuation at target j is exactly v_p(m_j) mod 2, at every prime ideal above p. If p divides L, all four target differences have the same valuation parity e=v_p(L) mod 2, since no m_j is divisible by p. When e is odd, u cannot be integral: otherwise at most one of the four differences has positive valuation and at least three have zero valuation. Thus u has a pole of odd order, and no numerator A−ζ_j B is divisible here. When e is even, all positive orders of contact or pole have even valuation. At π=1+i the raw numerator X+Y−L+i(Y−X) has odd real and imaginary parts and valuation exactly one; the raw denominator L has valuation 2v₂(L)≥2. Therefore u has a pole of odd order there. No numerator vanishes modulo π. The four numerators A−ζB are pairwise coprime: a common prime would either divide B and A, or lie above 2 because ζ−η is a 2-unit. The dyadic numerator is a unit.

**Conditional inequality.** Assume the fixed-field abc inequality over K=Q(i), normalized as

    log H(t) ≤ (1+ε) R_K(t) + C_K(ε),    t ∈ K minus {0,1},

where H(t)=max(|a|,|b|) for t=a/b in coprime Gaussian integers and R_K(t)=log Rad(ab(a−b)). No uniformity in the number field is needed. Then for 0<ε<1/7 every four-distance point obeys

    H^((1−7ε)/(1+ε)) ≤ exp(2C_K(ε)/(1+ε)) · √2 dn · Φ(u)
    Φ(u)= |u|² |u⁴−1| / max(1,|u|)^7 ≤ 2.

Indeed t=u⁴ is admissible, H(t)=H⁴ and R_K(t)=log Rad(AB(A⁴−B⁴)). The three factors are pairwise coprime. Hence the exact identities give

    2 R_K(t) ≤ 2log|A| + log|B(A⁴−B⁴)| + log(√2 dn).

Inserting this in the assumed inequality and using |A|² |B| |A⁴−B⁴|=H⁷ Φ(u) proves the result. The function Φ tends to zero toward the center, the four corners and infinity. Constants in other abc normalizations must be transferred explicitly. A projective triple height dominating log H(t) may be used on the left with its own constant.

For any η>0 the height H is consequently O_η((nd)^(1+η)). An effective input C_K(ε) gives an effective exhaustive Gaussian numerator/denominator bound for fixed n,d or for bounded nd. In the primitive *coordinate* normalization, if g=gcd(X+Y−L+i(Y−X),L), then |g|²≤2L: away from 2, a prime cannot divide both the real and imaginary parts and L. A split p^e exactly dividing L contributes at most p^e to N(g); an inert odd prime contributes nothing, and the dyadic contribution is 2. Thus L≤2H². This deduction covers unbounded points of the Euclidean plane. The canonical values n and d can vary. The displayed inequality gives no numerical exclusion across their unbounded range. In particular ordinary fixed-field abc does not remove the variable kernel from this argument.

**Unconditional arithmetic cost for fixed data.** Fix n and d, hence finitely many ordered tuples m_j and at most two squareclasses of L (parity of v₂(L)). Write e=sf(L). The signed square roots of (u−ζ_j)/((1−i)m_j/e) are K-rational at every physical point with these labels, since eL is an integer square. Over the algebraic closure the four independent root classes give a degree-16 cover of the u-line, ramified with index two over precisely the four roots of unity and infinity. At infinity the diagonal inertia has order two. Riemann–Hurwitz gives 2g−2=−32+5·8=8, or g=5. Faltings gives finiteness for fixed n,d even without abc. The fixed-field abc deduction above supplies the explicit dependence on varying n,d and does not require computing rational points on these twists individually.

**Conductor comparison.** This single fixed-field argument does not use the ordinary abc conjecture over Q alone. Nor does it use the full bounded-degree Vojta conjecture. A standard reference for the number-field and truncated-counting conventions is P. Vojta, “Diophantine approximation and Nevanlinna theory”, https://math.berkeley.edu/~vojta/cime/cime.pdf, §22.
