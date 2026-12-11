# Guy D19 • Specialization and the four-corner problem • 2026-12-11

The original existence question remains open in this work. Read research.pdf. Its source is research.tex and the included section files. All stated unconditional results are proof claims in a research supplement. The programs check the specified identities and finite certificates. They do not constitute a formal verification of the manuscript.

## Primary results

- Sections 1 and 2 give independent arguments for 48 dividing the primitive common denominator L everywhere in the plane. The corner-bearing proof needs only the part of Section 1 through (R).
- Sections 3–5 treat an actual fixed distance c=A/B. For every k at least 4, failures of the Hasse principle are dense among positive real radii even at fixed v2(B)=k. The chosen genus-17 lift has d=1 and is everywhere locally soluble, while the genus-9 quotient is globally empty. The proof permits any finite prescribed pattern of denominator valuations compatible with 48 dividing B. This is unconditional. The statement in Section 3 about the separate family with A a perfect square uses weak Bombieri–Lang for its emptiness conclusion.
- Sections 6 and 7 recover a corner label and the class of L/B, relate the two projections, and give an unconditional dense family on the auxiliary pencil passing both earlier elliptic tests. For a physical solution its two signed parameters determine the square of the common content of the four integral distances.
- Sections 8–13 concern a different genus-17 cover, over the auxiliary signed product parameter z. They include a rank lower bound of 22, a failed Kummer class detected by a tangent product, an infinite family with a Cassels pairing obstruction for the specified lift, a rank-one 3-adic rigidity argument, a single rank difference over a multiquadratic field, and explicit halving. The moving obstruction permits any chosen finite list of local tests. Only the base example is asserted to pass every local test on the specified lift in that construction.
- Sections 14–17 concern signed half-sums and low-degree families. The geometric results use the cited v24 theorems and the preceding supplements, including their canonical-kernel independence and generic arithmetic index calculations. Section 18 is conditional on weak Bombieri–Lang.
- The algebraic sections are modular LaTeX inputs. For a short v24 addendum use elementary.tex, then circle_reciprocity.tex, radius_lift.tex, dense_unconditional.tex, dense_all_depths.tex, dense_approximation.tex and dense_zero.tex. For single_radius.tex also include bridge.tex and the cited midline argument. The vertex_test.tex and vertex_positive.tex inputs give explicit illustrations. In particular, 113/720 passes the common local test and admits nontorsion points on both elliptic quotients.

## Reproduction

Run from the unpacked directory on an installation with Python 3, SymPy, and PARI/GP (gp on PATH). This run used Python 3.14, SymPy 1.14 and GP 2.17. Tectonic is needed only to regenerate the PDF. The command for the manifest on Linux may be replaced by sha256sum -c SHA256SUMS.

    shasum -a 256 -c SHA256SUMS
    python3 -B verify_all.py
    tectonic research.tex

The verification driver creates clean temporary directories, checks the exit status and stderr of each program, and compares stdout byte for byte with its companion .out file. It prints hashes in verification.txt order. The genus-four polynomial census is checked independently by Python point counts and by GP hyperellcharpoly. The remaining Python certificates include exact symbolic computations, finite-field witnesses, Legendre symbols, local calculations and numerical cross-checks of stated identities. The text distinguishes mathematical proofs from these finite cross-checks. Compiled PDFs may have different embedded timestamps.

## Sources and scope

The base repository is SamSi0322/problem-d19-rational-square, research branch at the following prior commit.

https://github.com/SamSi0322/problem-d19-rational-square/tree/beb6d5671ad3d12289228c11c13379bdd2f9be66

The inputs are the v24 papers under submissions, the scale supplement under research/2026-12-09-scale-descent and the genus-nine supplement under research/2026-12-09-cayley-fibres. Source locations and external theorems are given in the manuscript. See REVIEW.md for adverse tests and the unresolved logical step.
