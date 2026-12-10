# Exact dyadic gluing for an ordered pair of global descent classes

The v24 monograph, Section 4, already proves the marked logarithm valuation formula, the minimum-valuation obstruction and the dyadic gap of at least two. The assertion below determines the local image for each *ordered pair* of prescribed rational descent classes. Its sufficiency uses the closure of the actual rational group.

Let n>1 be an admissible squarefree kernel with n=±1 mod16 and take a rational marked seed v²−u²=n, u²+v²=ρ². In E:y²=x³−n²x put

    B=(i(u+v)²,(i−1)ρ(u+v)²),     Q=(ρ²,2uvρ)=(1+i)B.

Indeed [i]B=conj(B) and the joining line has slope ρ. Write Λ=closure of log₂ E(Q)=2^h Z₂. This is a nonzero additive lattice: Q is nontorsion by the marked two-descent class on the admissible curve (or assume positive rank), the rational group is finitely generated, and the logarithm has torsion kernel. For a rational point P put λ(P)=log₂(P)/2^h mod2, and write k=v₂(log₂ Q). Then k≥h, h≥2 by the v24 dyadic image bound, and k=v₂(u) for n≡1 mod8, k=v₂(v) for n≡7. Moreover k≥3 since n≡±1 mod16, by v24 Pythagorean locking.

For two **prescribed** rational classes of R₀,S₀ in E(Q)/2E(Q), let e₂ be their summed T_n bit from the signed gluing note, and put ε=0 or 1 as n≡1 or 7 mod8. There exist R∈R₀+2E(Q), S∈S₀+2E(Q) with W=B+R+[i]S away from the boundary and N(x(W)−ni)/2 a nonzero square in Q₂ if and only if

1. e₂=ε;
2. k>h;
3. writing η=2^(−h−1)log₂ Q modulo 2, the following product is zero in F₂:

       (λ(R₀)+η)(λ(S₀)+η)=0.

Here η=1 exactly when k=h+1. Removing the prescriptions on R₀,S₀, all four rational torsion shifts are available and λ is onto F₂, so k>h is also sufficient for this dyadic condition without prescriptions. The last displayed test excludes one of the four ordered pairs of λ-bits. Its projection onto the single bit λ(R₀+S₀) is surjective. Its interaction with a second place therefore needs information on the two classes separately.

**Proof.** Over Q₂ every rational R has the form T_R+U_R with T_R rational two-torsion and U_R in the formal group at depth at least two. This is the dyadic torsion representative of signed_gluing.md: R−T_R is a local double, and every nonzero local double has abscissa of valuation at most −4 by duplication. The same applies to S. The formal logarithm is an isometry and an isomorphism on this depth-two subgroup (use, for example, the integral series in Section 4 of v24). The sum U_R+[i]U_S lies in the corresponding depth-two Gaussian subgroup. Put T=T_R+[i]T_S. Its T_n coefficient e₂ is constant modulo global doubles.

For V=B+T, the formulas for rational two-torsion translations show

    v₂(x(V)−ni)=1+v₂(u) for T=O,T₀,
    v₂(x(V)−ni)=1+v₂(v) for T=T_n,T_{−n}.

Indeed before either of the first two translations the differences are 2i u(u+v) and −2inu/(u+v). For the latter two the expressions up to a unit sign are 2n(1±i)v(u+v)/(i(u+v)²∓n), and both Gaussian factors outside 2v have valuation 1/2 in numerator and denominator. Valuation is normalized by v₂(2)=1. The case e₂≠ε gives valuation one, which persists under the formal shifts by the dyadic invariance modulo 4 in the signed gluing proof. The norm divided by 2 then has odd valuation.

For e₂=ε the difference δ=x(V)−ni has v₂(δ)=1+k≥4. Let S_i be one of the two local four-torsion points with x=ni and y₀²=−2in³; it exists as n is square in Q₂(i). Since y(V)²−y₀²=δ(−4n²+3niδ+δ²), the ratio y(V)²/y₀² differs from 1 by a quantity of valuation at least five. Choose the sign so v₂(y(V)+y₀)=3/2: of y(V)/y₀±1, the smaller valuation is exactly one, as their difference is two and their product has valuation at least five. The slope formula for V−S_i then gives v₂(−x(V−S_i)/y(V−S_i))=v₂(δ)−3/2≥5/2. Hence W−S_i is in the depth-two formal group after adding both formal shifts. This verifies the radius hypothesis needed for the exact v24 formal-group identity even for the globally shifted points here, for which square scale has not been assumed:

    N(x(W)−ni)/2 = N(log₂ W)  modulo Q₂^{×2}.

In this identity one treats W=S_i separately; such a zero is not sought. Explicitly, in formal parameter z, the x-translation expansion has nonsquareclass-relevant factor 2y₀z: the factor 1−2n²z/y₀ has norm 1 mod8 for v₂(z)≥2, the factor −z³y is 1 mod 2⁸, and the denominator factor is a square. N(2y₀)/2 is a square and log₂(W−S_i)/z is 1 mod 2⁸, giving the identity.

Now log₂ W=A+iC with A=log₂ Q/2+log₂ R, C=−log₂ Q/2+log₂ S. If k=h, both A,C have valuation h−1, and their squared sum cannot be a square. If k>h then A,C independently range densely over two additive cosets of 2Λ. Their prescribed bits after division by 2^h are λ(R₀)+η and λ(S₀)+η. If both bits are one then their valuations agree. Otherwise choose nonzero A,C in those open residue classes with valuations differing by at least two: a forced odd entry can be paired with an entry divisible by four, and for two even entries choose valuations one and three after division by 2^h. Density gives actual rational representatives. For two nonzero 2-adic numbers the sum of their squares is a square exactly when their valuations differ by at least two. This follows by reduction modulo 8 after division by the smaller power squared. The open sets just used permit avoiding the finite boundary. This proves both directions, allowing valuation +∞ for vanishing coordinates when needed.

At n=50161 the marked Q has k=3. A globally exhibited rational point of formal depth two proves h=2, hence η=1. Choosing the formal depth-two point G as in dyadic.gp, the four ordered global classes R₀=rG,S₀=sG, r,s∈{0,1}, have e₂=ε=0 and λ-bits r,s. The class (0,0) is excluded, while the other three are attained over Q₂ by the explicit integer multipliers of G in dyadic.out. This eliminates full mixed shift classes on a surviving kernel. It leaves three dyadically viable classes already in this example.
