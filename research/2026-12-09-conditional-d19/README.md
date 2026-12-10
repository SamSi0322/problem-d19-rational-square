# Arithmetic on the four-distance surface after v24.0.0

Base commit `1c431c8ecc9e2f61fdf6c208221250271c51ad7e` corresponds to the 8 December 2026 release v24.0.0 and DOI [10.5281/zenodo.24987945](https://doi.org/10.5281/zenodo.24987945). The research question concerns the entire Euclidean plane. The work here establishes neither a four-rational-distance point nor an unconditional or conjecture-dependent proof of emptiness.

## Main conclusions

1. On the surface where just the product of the four distances is rational, two explicit integer tests are necessary and sufficient for all four distances to be rational. At a primitive point with even denominator and mixed coordinate parity, the tests are that the Gaussian squareclass divides the circumcircle polynomial and that the gcd of the denominator with one integer squared distance is a square. They identify separately the squareclass shared by every distance and the primes at which two individual distances fail. The points (57/200,176/200) and (−9752/27096,−2415/27096) fail different tests. See Sections 1–2 of [the manuscript](research.pdf), [the full product-square proof](notes/split/product_square.md), [the anchored version](notes/effective/synchronization_defect.md) and [the three marked gcds](notes/split/marked_gcd.md).

   The [inert-kernel construction](notes/rankpair/inert_cosets.md) supplies positive-rank families of rational distance ratios. In the tested part of five such families neither possible scale class was a rational square. The bound on that test is recorded in its output.
2. Both opposite products of the v24 Gaussian labels are ±1 modulo 16. When both labels on one diagonal and at least one label on the other are nontrivial, a signed confocal elliptic curve of generic rank one must specialize to rank at least three. At the positive opposite-distance sum 23/16, both older rank tests and every local test succeed, yet a two-image Mordell–Weil sieve at 89 excludes the whole genus-five fiber. See [the confocal proofs](notes/rankpair/README.md).
3. Rational abc and weak Bombieri–Lang for the signed surface imply an ineffective height bound depending only on the smallest of five squarefree integers, over all radii. Weak Bombieri–Lang for general-type surfaces over the rationals also gives a uniform bound on the number of points for each value of each individual integer. The [five-character proof](notes/vojta/five_kernels.md) specifies the exact assumptions. In particular an unbounded set of kernels remains permissible.
4. A family of three-distance points shows how close a construction can come to the critical Gaussian height exponent. It can satisfy any fixed finite list of local fourth-distance tests and have denominator squareclass 3. The existence of these three-distance sequences is unconditional. Their limiting exponent uses rational abc. A separate two-distance version achieves the critical exponent unconditionally. See [the construction](notes/radical/critical_slope.md). The [family analysis](notes/vojta/opposite_pair_and_inert_families.md) explains why prescribing a generic linear kernel on a rational family cannot remove a persistent nonsquare constant by prime specialization.

## Other proofs and scope

- [Full corner contents and the conic pencil](notes/amplify/kernel_height.md) derives unconditional finiteness when the product of the four contents is at least a fixed positive multiple of the squared plane height. Weak Bombieri–Lang on the signed surface gives a power saving in that **plane height**. Its comparison with Gaussian height is in [height_comparison.md](notes/vojta/height_comparison.md).
- [Quadratic discriminants and the fixed norm surface](notes/effective/kernel_height.md), [the blow-up](notes/effective/ramified_blowup.md) and [exceptional curves](notes/effective/rational_abc_curve_reduction.md) state the precise bounded-degree Vojta hypothesis. The generic inequality permits exceptional curves. [Joint Kummer characters](notes/radical/joint_characters.md) explains how several character inequalities can simultaneously have the critical coefficient. [Fixed-field abc](notes/radical/gaussian_abc.md) gives a direct inequality with an additional denominator parameter.
- [Triple-cover Pryms](notes/surface/prym_contacts.md) constrain low-genus curves over the rationals. The [cuboid discriminant comparison](notes/surface/cuboid_discriminant.md) treats the general-type height inequality and its exceptional curves. Any use of the recent cuboid preprint is separately identified there.
- [Maps from fixed covers](notes/amplify/kernel_canonical_transfer.md) and [other correspondences](notes/amplify/symmetric_correspondences.md) examine the possibility of generating more points from a single solution. These results concern specified maps and families.
- The addenda [for Paper 1](notes/vojta/five_kernels_patch.tex) and [for Paper 2](notes/surface/paper2_prym_patch.tex) are drop-in LaTeX subsections. Extended proofs retain their local notation, in particular the distinction between a distance, its square and an integer squared norm. The notation for a pencil parameter is local to its note.

## Reproduce the calculations

Use Python 3.10 or later, SymPy, and PARI/GP with `gp` on PATH. From the directory containing this file run

```sh
python3 verify.py
tectonic research.tex
```

The verifier discovers every certificate in `notes/`, checks its process exit code, requires an empty stderr and compares stdout byte for byte with its checked-in output. The finite-field sieve at 89 has independent implementations in PARI/GP and Python. Symbolic checks and bounded examples support explicitly designated steps. The valuation, height and geometric theorems also require the written proofs. The analytic and conditional arguments are not computer-certified proofs.

The recorded run used Python 3.14.7, SymPy 1.14.0 and PARI/GP 2.17.4. `verification/replay.stdout` lists the individual checks. We also replayed the unchanged upstream `submissions/paper2_complex_geometry_hyperbolicity_topology/certificates/y22_complete_hyperbolicity.py` on the base checkout, including its characteristic-zero degree bound and the modular degree checks at 1009 and 1013. Its output is in `verification/v24_y22.stdout`. For that check, run the upstream program in a clone at the recorded base commit.

The uploaded Linux runtime's recorded size, SHA-256 and encrypted payload hash matched the supplied ones. Its direct check and smoke test on the macOS execution host both had empty stdout, stderr `run-linux: this direct runner requires Linux` and exit 1. The separate Magma compute endpoint returned HTTP 429 before giving an arithmetic result. The installed Mac wrapper was also invoked and exited 1 when its VM directory could not be created in this execution environment. The mathematical outputs in this packet come from Python and PARI/GP. The December announcement and hypotheses are documented in [source_audit.md](notes/effective/source_audit.md).

## Outstanding question

On the explicit product-square surface, is there any primitive point of even denominator and mixed parity for which **both** gcd criteria in Section 2 hold? A positive answer supplies the original configuration. A negative answer requires excluding simultaneous success over the full surface. The conditional heights allow growing squareclasses, and the counts on fixed twists allow isolated points. Neither bound settles this final question.
