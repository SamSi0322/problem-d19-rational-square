# What has and has not been checked

## Denominators and exceptional fibres

The point need not lie inside the square. Coordinate rationality follows from adjacent distance differences. The denominator proof allows negative displacements and both signs of C. It uses neither a primality assumption on the kernel nor pairwise coprimality of the four distances. The primitive polynomial has content G^4, which cannot simply be dropped. The Jacobi calculation covers equal and unequal shared valuations. The independent proof instead checks the local Hilbert factors, including reductions to corner points and common Gaussian content.

The reduced denominator B of a physical distance can be smaller than L. Their 2-adic valuations agree because the integral distances are odd. Also 3 divides B since 3 divides L and cannot divide an integral distance by primitivity and anisotropy. In the opposite-corner test every prime of the content of the far vertex is coprime to L. This is why the reduction uses A squared minus twice B squared, even when some primes cancelled from A_0/L.

The two uses of a genus-17 lift concern distinct curves. A real radius is fixed in Sections 3–5. The other parameter z is twice the reciprocal of a signed sum of products. Local points depend on the place. A local point at a simple branch is deformed to an ordinary point before using open square conditions. In the actual-radius model all four binary forms are positive definite for the radii under consideration. On the signed pencil the projective boundary requires separate square tests.

## Moving parameters

The fixed ideal modulus in the Mitsui application may be enlarged for each new finite list of requirements. It is held fixed during the limiting argument. The affine slope parametrization covers any requested positive real interval. Pairwise coprimality concerns numerators within the constructed sequence. No assertion about arbitrary simultaneous residue classes at every prime is made.

The explicit tangent obstruction on the signed pencil is evaluated in two ways. The direct Jacobi test uses 37 and 61. In the moving Cassels-pairing proof the product at primes dividing b is positive at the base point. The negative sign comes from the scaling correction involving 1301. Dropping this correction would destroy the proof. Only the stated lift and its involute are excluded by the moving argument. The base point has a separate proof that all remaining lift classes are eliminated.

The rank-one isometry only gives uniqueness under a rank hypothesis. The rank-difference identity does not establish a rank upper bound. For families, a generic index of four controls degrees of covers of the parameter line, with no implication that specialization preserves the same index. Even under the non-density hypothesis, isolated rational points remain uncontrolled. To resolve D19 negatively one must exclude every surviving ordinary rational specialization, or establish another implication ruling them out. None of these calculations supplies that implication.

## Literature checks

Li Song, A Complete Proof of the Rational Distance Problem for the Unit Square, page 4, https://vixra.org/pdf/2605.0013v1.pdf . The factorization at that step gives two differences whose sum is the side length. The next step equates them. For side 44 and coordinates 35,12 the bottom two distances are 37 and 15. The factor pairs (9,1) and (3,3) have product 9 each and yield differences 35 and 9. This falsifies that inference from the two displayed triangle relations. This is not an example with four rational distances. See audit.py.

The announcement material on abc and Vojta was checked at https://www.alphaxiv.org/abs/2612.abc-vojta-announced-results and https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/ . The statements there do not serve as proofs here. Neither conjecture is assumed in the denominator, dense counterexample, or reciprocity theorems. The conditional applications use only the expressly named non-density hypothesis.

## Computation provenance

The earlier runtime check is recorded at the exact prior commit in research/2026-12-09-cayley-fibres/RUNTIME.md. The direct bundle on the Darwin host failed at the Linux precondition. Both --check and --smoke exited 1 with empty stdout and stderr "run-linux: this direct runner requires Linux". The separate Magma service returned "McpServerError: MCP SSE probe returned 429 from openai.org". No Magma arithmetic is credited. No runtime or private credential is included.
