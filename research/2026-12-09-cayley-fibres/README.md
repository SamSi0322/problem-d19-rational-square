# Genus-nine fibres and a uniform two-descent test for D19

The four-corner rational distance problem remains unresolved. The manuscript gives proofs, an exact return map to the four Euclidean distances, an infinite family surviving a complete local descent test, and an explicitly conditional theorem on the parameters that could carry solutions.

## Main results

* An ordinary point forces the class (1, −λ) on two reciprocal elliptic quotients. After 3-adic normalization each repeated quotient must have at least two independent rational points modulo torsion. The nine-factor Jacobian must have rank at least 15.
* At z = 7225/948 the genus-nine curve is locally soluble everywhere and every elliptic factor has positive rank. Eight rational points verify Jacobian rank at least 13, independently of parity. A specified nonzero element of Sha[2] of a rank-one quotient proves that the smooth projective curve is globally empty.
* A rational one-parameter construction gives infinitely many pairwise coprime, genuinely marked kernels. Both specified elliptic classes are globally realized, and one fixed choice of the fifth squareclass at each parameter gives a genus-17 lift which is locally soluble at every place. The local parameters can depend on the completion.
* The arithmetic index over Q(z) is exactly four. Every multisection defined over Q has degree divisible by four, and every finite odd-degree base change preserves index four. The proof uses the dyadic Gauss valuation and an explicit factorization over F4. See torus/gauss_index.tex and its independent executable identity checks. The same index theorem holds over K(z) for any number field K with a dyadic place of odd ramification index. Section torus/gauss_odd_dyadic.tex gives a second proof based on Artin–Schreier equations. The gonality is four both arithmetically and geometrically, with infinitely many ordinary biquadratic degree-four points over Q(z).
* The minimum extension degree for a point of the generic genus-nine fibre is exactly four over Q(z) and over its algebraic-constant extension. All quadratic extensions are excluded. An ordinary degree-four point is explicit. Its particular quartic multisection has no nondegenerate rational specialization. The trace proof applies over algebraically closed constants. It uses three elliptic translation tables and the forced ramification at z = 0. Alternative checks are included.
* The eight-line model of the total surface has canonical self-intersection 8, geometric genus 5 and irregularity 0. Assuming weak Bombieri–Lang for this surface, successful parameters are thin. Integral Hilbert irreducibility then gives infinitely many globally empty members of the stronger family. Vojta for this surface with empty boundary suffices for this conditional statement. A single rational point on any ordinary fibre would still answer D19 affirmatively.

Yuan Si's earlier paper already contains the four-root genus-nine pencil, the nine elliptic factors and the fifth-square descent. In the notation of that paper, the base parameter is τ = 2/z and the common coordinate is ℓ = w/z. Positive real distance and signed-distance charts need to be distinguished. The present supplement includes the exact chart comparison and credits the earlier results. See [the earlier paper](https://doi.org/10.5281/zenodo.24212887) and [the preceding trace-scale supplement](https://github.com/SamSi0322/problem-d19-rational-square/commit/4ae0f5535e5385bab0bbb4e497561a96fdae4501).

## Contents

| Directory | Subject |
|---|---|
| core | Symbolic identities for the whole-plane return and both infinite families, an explicitly witnessed generic-rank jump, and the Hasse failure at 841/60. |
| torus | Elliptic character decomposition, the normalized rank bound, full Kummer images, rational rank witnesses, and exhaustive elementary descent on the genus-17 lifts. |
| surface | Eight-line compactification, character audit, finite-field checks, function-field restrictions and the marked-trace results for rational families. |
| local | Exact local points at every exceptional prime for the two smaller genus-nine examples, together with the good-prime proof. |
| primitive and reciprocity | Primitive integer descent, cyclotomic character identities, prime support of the fifth squareclass, and further everywhere-local examples. |
| orientation | Two coupled congruent-number twists, a Cassels pairing, generic rank exactly one on the first base-changed family, and a good-reduction test for quadratic base changes. |
| ciani | Explicit arithmetic on the Ciani quartic, height estimates, reciprocal elliptic classes and their dependence on a common coordinate. Conditional results state their extra hypotheses individually. |

## Reproduction

From this directory run `python3 -B verify_all.py` with Python 3, SymPy and PARI/GP on the path. The driver compares exact stdout with the packaged transcripts, rejects nonempty stderr, and checks exit codes. Use `tectonic research.tex` to typeset the manuscript. File digests are in SHA256SUMS. The proof of an infinite family, the Hasse–Weil bound, Hilbert irreducibility and the geometric arguments are mathematical parts of the manuscript. Finite tests do not certify these theorems by sampling.

The rank upper bounds use full split two-descent and, where applicable, the Cassels pairing. Positive rational rank in the main examples is supported by explicit independent points. In particular, for n = 369720001 there is one witnessed direction and an upper bound of two. The first entry of PARI/GP 2.17.4 ellrank can increase the number of witnessed directions on parity grounds. The packet does not credit a second rational point in that example. See primitive/pari_rank_bounds.md. RUNTIME.md records the designated Linux runner failure on Darwin and the separate Magma service failure. All credited arithmetic here was executed with Python or PARI/GP.
