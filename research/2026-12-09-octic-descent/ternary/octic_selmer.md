# The exact octic ray-class character space for the 3-Selmer group

Let n be positive squarefree and coprime to 6, E=E_n:y²=x³−n²x, V=E[3], and d=−3n. All groups of characters below have values in the additive group F₃. Write E_d:y²=x³−d²x. Choose ζ a primitive cube root of unity and s=√−3=1+2ζ, and let φ:E→E_d over Q(s) send (x,y) to (−3x,−3sy). For nonzero T' on E_d[3] put

    λ(T')(S) = log_ζ e₃(S,φ⁻¹T'),      S∈V,

where log_ζ(ζ^a)=a∈F₃. This identifies E_d[3] with the F₃-linear dual V*, with its contragredient Galois action. Indeed both conjugation of ζ and conjugation of φ multiply exponents by the same quadratic character, and their product is trivial.

## The fields and finite compatibility test

Fix T'_0≠O, put J=Q(T'_0), and M=J(i). Write J=Q(π), where θ=3π has equation

    θ⁸−216d²θ⁴−3888d⁴=0,       π⁸−24n²π⁴−48n⁴=0.

In fact π=y(T'_0)/d. With v=π²/d and u=x(T'_0)/d the 3-division polynomial gives 3(u²−1)²=4, v=u(u²−1), and u=v/(3v²/4−1). These identities both prove the equations and recover T'_0. The π-polynomial is Eisenstein at 3. Thus the nonzero torsion points form a transitive Galois set, 3 has a unique prime q in J, and J_q/Q₃ is totally ramified of degree eight with uniformizer π. The map [i]:(x,y)↦(−x,iy) is defined on E_d over Q(i). The pair T'_0,[i]T'_0 is an F₃-basis because −1 is not a square in F₃. Hence M contains all of E_d[3]. Conversely the full 3-torsion field contains i by comparing their nonzero ordinates. The Weil pairing then gives μ₃⊂M, so M also trivializes E[3]. Conversely E[3] generates the same field (its Weil pairing yields μ₃, then use φ). Q₃(i) is unramified quadratic. Since J_q is totally ramified, M is Galois of degree sixteen, its unique prime above 3 completes to J_q(i), and M/J is unramified at q. The involution τ∈Aut(J/Q) sending π↦−π sends T'_0 to −T'_0.

For a ray character χ of J of conductor dividing q² and geometry indexed by λ≠0, define a character C_λ of G_M=Gal(Qbar/M) as follows. Write λ_0=λ(T'_0). Choose g∈G_Q with gλ_0=λ and set C_λ(h)=χ(g⁻¹hg) for h∈G_M; χ is read on G_J by reciprocity. This is independent of the choice of g because G_J stabilizes λ_0 and is mapped to an abelian group by χ. Set C_0=0. The compatibility condition is

    C_{λ+μ}=C_λ+C_μ       for all λ,μ∈V*.

These are finite character equalities: the restrictions factor through Cl_{q_M²}(M). Equivalently on ideals prime to 3 apply χ to N_{M/J}(g⁻¹ I) for each index g. Here q_M is the unique prime above q. The norm sends a principal generator congruent to one modulo q_M² to one modulo q² by unramifiedness at q. At other primes the restricted characters are unramified. It suffices to test a proven generating set of that ray group modulo cubes. Testing only at selected primes gives necessary conditions.

**Theorem.** The group Sel₃(E/Q) is isomorphic to the subspace of Hom(Cl_{q²}(J),F₃) consisting of characters which vanish on every prime ideal over 2n and satisfy the compatibility equations. There is no further condition at 3. The ray modulus has no infinite component because odd-order characters are trivial on real signs. In particular the ordinary class group quotient

    Cl(J) / ⟨ [p] : p a prime ideal of J above 6n ⟩

has F₃-rank at least dim_F₃ Sel₃(E/Q)−1, hence at least rank E(Q)−1. A D19 kernel satisfying the established lower bound rank E_n(Q)≥2 must therefore give nontrivial 3-primary part of this ordinary quotient.

## Proof of global compatibility

For a class in H¹(Q,V) evaluate a representative cocycle on G_J against λ_0. This is a character since G_J fixes λ_0. Evaluation kills a coboundary. Its restrictions C_λ are pairings against λ of the common restricted cocycle on G_M: conjugating a cocycle introduces a coboundary, which vanishes on G_M where V is constant. Hence the equations are necessary.

Conversely, given compatible χ, the assignment λ↦C_λ(h) is linear on V*, so it is evaluation at a unique vector k(h)∈V. This defines a homomorphism k:G_M→V. It is Galois-equivariant: C_{gλ}(ghg⁻¹)=C_λ(h). Since |Gal(M/Q)|=16 is prime to 3, H¹(Gal(M/Q),V)=H²(Gal(M/Q),V)=0 by restriction-corestriction. Inflation-restriction now extends k uniquely as a cohomology class in H¹(Q,V). Its λ_0 character and χ agree on G_M, hence on G_J because [M:J]=2. This proves the isomorphism between compatible characters and the corresponding global cohomology classes, before imposing local Selmer conditions.

## Good and bad primes away from 3

For p∤6n, the curve is smooth over Z_p, its 3-torsion is unramified and therefore M is unramified. The local Kummer image E(Q_p)/3 equals the unramified cohomology subgroup: multiplication by three is étale on the good model, so division over the maximal unramified extension is possible, and E(Q_p)/3 ≅ E(F_p)/3 has the same order as V/(Frob_p−1)V. Thus a Kummer class gives unramified characters. Conversely unramifiedness of χ at all primes above p gives unramifiedness for all its conjugates, and all C_λ vanish on inertia, forcing k to vanish on inertia.

At p|n, p≥5, the curve is the ramified quadratic twist of its good-reduction untwisted model at p. Its minimal equation has type I₀*, with component order dividing four and additive identity component; the formal group is pro-p. Hence multiplication by 3 is an automorphism of E(Q_p). At p=2 the 3-division polynomial would force 3(x²−n²)²=4n⁴ for a rational 3-torsion abscissa, which would put √3 in Q₂. Thus E(Q₂)[3]=0 and E(Q₂)/3=0 as well: use an open pro-2 subgroup and then the equality of kernel and cokernel cardinalities on the finite quotient. At these bad primes the local Selmer condition is zero, so the corresponding χ's are unramified and trivial on each prime's Frobenius. Conversely splitting at all primes above p forces the restrictions of all conjugate characters in M to vanish on a local decomposition group. Thus the reconstructed k restricts locally to zero over M, and over Q_p as well by restriction-corestriction since every local extension degree in M divides sixteen.

## Sharp local conductor and sufficiency at 3

The reduction of E at 3 is supersingular: y²=x³−x has four points over F₃ and trace zero. In the formal parameter t=−x/y, the multiplication series [3](t) has linear term 3t, all coefficients in degrees two through eight divisible by 3, and a unit coefficient of t⁹ (the formal group has height two). The group E(Q₃)/3 has dimension one: reduction has order four and the formal logarithm identifies the formal points with 3Z₃. A formal point R with t(R)=3 represents a generator. The logarithm has leading term t, and on 3Z₃ its higher terms at t=3 have valuation at least two.

Work over F=M_{q_M} and choose V₀ with [3]V₀=R. All 3-divisions of R and all 3-torsion reduce to zero since the supersingular special fiber has no nonzero geometric 3-torsion. Normalize v₃(3)=1. For all nonzero 3-torsion T we have v₃(t(T))=1/8: outside this value either 3t or the t⁹ term uniquely minimizes the valuation in [3](t). If v₃(t(V₀))≥1/8 then all terms of [3](t(V₀)) have valuation at least 9/8, contradictory to t(R)=3. Below 1/8 the ninth term is uniquely minimal, so v₃(t(V₀))=1/9.

As F has absolute ramification index 8 and contains E[3], F'=F(V₀) is Galois with group a subgroup of translations by E[3]. Its ramification index is divisible by 9 since v_F(t(V₀))=8/9. Thus [F':F]=9, it is totally ramified, and the translation map to E[3] is onto. For the normalized valuation v' of F', v'(π)=9, v'(t(V₀))=8 and v'(t(T))=9. Then s₀=π/t(V₀) is a uniformizer. If σV₀=V₀+T with T≠0, the integral formal group law gives v'(σ t(V₀)−t(V₀))=9: its difference from t(T) consists only of mixed terms divisible by both formal parameters. Consequently

    v'(σ s₀−s₀)=9+9−8−8=2

for every nonidentity σ. Its single lower and upper ramification break is one, so every nontrivial constituent character has conductor exponent two. Over F evaluation against nonzero λ_0 is such a nontrivial character because the translation map is onto. Unramified extension F/J_q preserves the positive conductor exponents. Every local Kummer point is a multiple of R modulo 3, proving the bound q² and its sharpness at the local generator.

For the converse observe that the local representation gives an injective evaluation H¹(Q₃,V)→H¹(J_q,F₃). Indeed the local splitting extension F/Q₃ has the full degree sixteen, the orbit of λ_0 is all nonzero covectors, and the global compatibility proof gives this injection verbatim locally. Characters coming from a cohomology class are anti-invariant under τ, since τ sends λ_0 to −λ_0 and evaluation is linear; the assertion on J_q follows from its restriction to F by injectivity for the degree-two extension. Local reciprocity is functorial under τ. In particular χ(π)=0: τπ=−π has the same character value as π since −1 is 2-torsion, whereas anti-invariance negates that value. Among characters of J_q^× of conductor exponent ≤2 that vanish on π, the available space has dimension one: the residue group F₃^× has order two and (1+q)/(1+q²)≅F₃. The nonzero Kummer image just constructed fills this line. A compatible global character meeting the stated ray bound therefore reconstructs a class in the precise local Selmer image. The real local cohomology group in degree one is zero by its group order two. This proves the theorem.

Finally the restriction at 3 of the resulting Selmer space has dimension ≤1, so the kernel has dimension at least dim Sel₃−1. Its characters split at q, are unramified everywhere finite, and split at all primes over 2n. They therefore factor through the ordinary class group quotient displayed above, proving the rank bound. The injective Mordell–Weil Kummer map gives dim Sel₃≥rank E(Q).

## Audit of the finite-prime certificates

At a good rational p, use one common decomposition embedding over p to interpret all degree-one primes of J as all Frobenius-fixed nonzero λ. Evaluation at the prime corresponding to λ is λ(Frob_p V_p−V_p), where 3V_p is the reduction of the test point. Changing V_p changes this value by λ((Frob_p−1)S)=0. Conjugating global choices produces the same conclusion. Consequently these evaluations form a linear function on the Frobenius-fixed dual subspace. Using geometric instead of arithmetic Frobenius changes all signs simultaneously. These evaluations together detect the entire local unramified class: the Frobenius-fixed covectors form the full dual of V/(Frob_p−1)V. The group law is transported by λ from E_d[3]. The explicit checked ideal identities in ray_certificate.gp give a valid upper bound on the dimension of the joint *tested local evaluation image*. Such identities alone do not identify the global Selmer dimension, but the preceding exact theorem describes the additional conditions needed for a full computation.

For the general relationship between 3-descent and the algebra of nonzero torsion points, see E. Schaefer and M. Stoll, “How to do a p-descent on an elliptic curve”, Trans. Amer. Math. Soc. 356 (2004), 1209–1231, https://www.mathe2.uni-bayreuth.de/stoll/papers/p-descent-long.pdf . The sharp local ramification calculation and its use with the anti-involution are given explicitly above.

## Multiplicity in the splitting-field class group

Let B_M be the ordinary ideal class group of M modulo the classes of the primes above 6n and modulo cubes. If k=max(0,dim Sel₃(E/Q)−1), the F₃[Gal(M/Q)]-module B_M admits a quotient isomorphic to at least k copies of V. The preceding locally trivial-at-3 Selmer subspace restricts injectively to Hom_G(B_M,V). Its maps are unramified everywhere over M and split at all primes above 6n by the same local analysis. The group G has order sixteen and acts faithfully on V. Transitivity on the nonzero covectors implies irreducibility. Its centralizer in End_F₃(V) is F₃: a larger division ring would be F₉ and make the faithful action F₉-linear on a one-dimensional F₉-space, contrary to 16>8. Maschke's theorem now identifies dim Hom_G(B_M,V) with the multiplicity of V. In particular B_M has F₃-rank ≥2k. This is a necessary class-group condition, including when the rank bound is supplied by a hypothetical four-distance point.

More precisely, Hom_G(B_M,V) equals the kernel of localization of Sel₃ at 3. For the reverse inclusion in the preceding injection, start with any such homomorphism and reconstruct its global cohomology class by inflation-restriction. It is unramified at all good primes and locally zero over Q at 2,3,n by local restriction-corestriction from M. Hence it belongs to that Selmer kernel. Thus dim Sel₃ equals the multiplicity of V in B_M plus either zero or one.

There is also an exact single-field reconstruction without testing index-by-index additivity. Write B_M' for the ray class group Cl_{q_M²}(M) modulo cubes and classes of primes above 2n. Then Sel₃(E/Q)=Hom_G(B_M',V) naturally. A Selmer class yields such a homomorphism by the established local ramification bounds. Conversely an equivariant homomorphism from B_M' reconstructs a global class, unramified at good primes and zero at 2n as above. Its evaluation at λ₀ over J_q has conductor at most two, since its restriction to the unramified quadratic extension M_{q_M} does. It satisfies anti-invariance by global cohomological compatibility, hence the exact local Kummer condition by the proof at 3. This proves the equality. It gives a different choice of field size and linear-algebra cost from the octic formulation.

**One operator suffices in the octic formulation.** Let ρ be the element of Gal(M/Q(i)) acting as [1+i] on E_d[3]. This element exists because the faithful order-eight subgroup acts F₉-linearly (it commutes with [i]) and therefore gives all F₉^× on the two-dimensional F₃ space. The element 1+i has order eight and satisfies (1+i)²=1−(1+i) in F₉. In particular T'_0,ρT'_0 are a basis, and the eight nonzero labels are ρ^jλ₀. Give characters of G_M the action (ρC)(h)=C(ρ⁻¹hρ). The full compatibility criterion on χ_M=χ|G_M amounts to the single equation

    (ρ²+ρ−1)χ_M = 0.

Indeed compatibility implies this equation by the stated relation on E_d[3]. Conversely prescribe the linear function on the basis λ₀,ρλ₀ by χ_M,ρχ_M at each h. Successively applying ρ to the single character relation gives the same recurrence for all eight conjugate values as for their labels. Consequently evaluating that linear function at every ρ^jλ₀ yields precisely C_{ρ^jλ₀}, and full additivity follows.

**Exact computation on generators of the octic class group alone.** Let h generate Gal(M/J). It acts nontrivially on i, so hρh⁻¹ acts as [1−i]=ρ³ on E_d[3]. The central element ρ⁴ acts as minus the identity and restricts to τ on J. Define an endomorphism on the octic ideal group by

    T(I) = N_{M/J}(ρ⁻¹(I O_M)).

It preserves ray equivalence modulo q² because q extends unramified to the unique prime of M above 3, and it preserves the subgroup generated by primes over 2n. Thus T acts on the corresponding finite octic ray quotient and, by precomposition, T* acts on its characters. Restriction of T*χ to M is (ρ+ρ³)χ_M. Indeed for an ideal P of M prime to 3, (N_{M/J}P)O_M=P·h(P). Applying ρ⁻¹ and the norm, then χ, gives the contributions χ_M(ρ⁻¹P) and χ_M(ρ⁻¹hP)=χ_M(ρ⁻³P), by h-invariance. The same identity follows on the character spaces by Artin reciprocity.

Consequently, on the F₃-character space of the octic ray quotient by the primes over 2n, the exact Selmer space is the simultaneous eigenspace

    τ*χ=−χ,       T*χ=−χ.

Necessity follows from linearity, ρ⁴=−1 on labels and ρ+ρ³ having scalar trace −1 on labels. Conversely on the τ-anti-invariant subspace one has ρ³χ_M=−ρ⁻¹χ_M. The second equation after restriction and multiplication by ρ becomes (ρ²+ρ−1)χ_M=0, which is sufficient by the one-operator argument. Because restriction from J to M is injective, these equivalences work in both directions. This version only requires generators of the octic ray quotient to test exact equality. The degree-sixteen field enters only through ideal extension, automorphism, and relative norm, with no need to generate its class group. With the ordinary octic class group and all primes above 6n killed, the same two eigenspaces identify exactly the kernel of Selmer localization at 3.

An explicit formula for implementing the ideal correspondence uses (X,Y)=T'_0 and π=Y/d. For ρ=[1+i], let l=(1−i)Y/(2X); the addition law on T'_0+[i]T'_0 gives ρ(π)=(l(X−l²)−Y)/d. Its inverse is [i−1] modulo three. Adding −T'_0 and [i]T'_0 gives ρ⁻¹(π)=(l'(X−l'²)+Y)/d with l'=−(1+i)Y/(2X). Both automorphisms fix i. The independent PARI/GP check hecke_action.gp verifies the octic polynomial, conjugation relation, order and inverse formula exactly on n=1,161,50161; the preceding group-law calculation proves the formulas for all n under the hypotheses.

**Both localization possibilities occur.** In localization_examples.gp, separate unconditional PARI class-group certification by bnfcertify gives ordinary and q²-ray cyclic factors [6] and [6] for n=31, and [6] and [6,3] for n=41. The program verifies one independent rational point and two independent rational points, respectively. Independence uses the two rational 2-descent coordinates x and x−n modulo squares and the four known torsion classes. All rational torsion is already in E[2]: reduction at 3 bounds the prime-to-3 torsion by four and no rational 3-torsion is possible by the place 2 argument above. Thus the lower bounds from the exhibited points match the 3-ranks of the two octic ray groups, giving exact Selmer dimensions one and two. At n=31 the entire ray class group maps isomorphically onto the ordinary group by equality of orders, so the local image at 3 is zero by anti-invariance. At n=41 the ordinary class group's 3-rank is only one, hence the local image has dimension exactly one. This checks sharpness without assuming BSD or GRH and exhibits why always dropping, or always adding, the local dimension would be incorrect.
