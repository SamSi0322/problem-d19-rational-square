# Everywhere local solubility for two rational fibers

**Theorem.** Let z be either 7225/948 or 841/60, put k=2/z, and let X_z be the curve with function field obtained by adjoining to Q(t) the four square roots of

    1+t+k,  1+t−k,  1−(1−k²)/t+k,  1−(1−k²)/t−k.

At every place of Q there is an affine point with finite nonzero t and with all four radicands nonzero. In particular, local emptiness of these four-radical fibers cannot give a uniform obstruction.

**Proof.** For the real place choose t=4. Write z=P/Q in lowest terms. For a prime p not dividing 2PQ(P−2Q)(P+2Q), k and 1±k are units. Over the algebraic closure of the residue field the radicands may be written

    t+(1+k),  t+(1−k),  (1+k)(t−(1−k))/t,  (1−k)(t−(1+k))/t.

The six branch points are 0, infinity, ±(1+k), ±(1−k). These six are distinct and all rational over the residue field. Every one of the four finite nonzero branch points has odd valuation in precisely its own radicand. This proves independence in the squareclass group even over the algebraic closure. The smooth projective normalization is geometrically connected of degree 16 over the t-line. At any branch point its geometric inertia has order 2, since the ground field there is algebraically closed and the ramification is tame. Thus each branch fiber has eight geometric points. Riemann–Hurwitz gives

    2g−2 = −2·16 + 6·8 = 16,

so g=9. By the Hasse–Weil bound the number of residue-field points is at least p+1−18√p. For p≥419 this exceeds 48, the total number of geometric points above the six branch points. Indeed (p−47)²−324p=p²−418p+2209 is positive at 419 and increasing thereafter. Thus there exists a residue-field point in the unramified affine locus. Choose an integral lift of its finite nonzero t and lift each nonzero square root by Hensel's lemma; the derivatives are p-units. This constructs a p-adic point in the asserted affine open.

For the remaining finite primes (all p<419, and all primes dividing the displayed product), fibre_local.py and fibre_local.out give exact rational parameters t. The algorithm separately checks the rational numerator and denominator of each of the four nonzero radicands. In Q_p a nonzero element is a square exactly when its valuation is even and its remaining unit is a quadratic residue for odd p, or is 1 modulo 8 for p=2. This criterion follows from Hensel's lemma; at 2 an odd x with x≡1 modulo 8 satisfies v₂(1−x)≥3>2v₂(2). Each tested t is already a rational perturbation off all branch locations, including at primes where a regular residue-class test fails. Thus no singular residue solution is assumed to lift. The bad-prime sets are {2,3,5,7,17,73,79,1303} and {2,3,5,7,29,31,103}, respectively. This proves the assertion at every place.

The root variables are p-adic coordinates and may vary with p. Solubility of these fibers at every place does not furnish a rational point. For reproduction run python3 fibre_local.py and compare its full output to fibre_local.out.
