# Rational Distances to the Unit Square (Problem D19)

[![Verify](https://github.com/SamSi0322/problem-d19-rational-square/actions/workflows/verify.yml/badge.svg)](https://github.com/SamSi0322/problem-d19-rational-square/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24410303.svg)](https://doi.org/10.5281/zenodo.24410303)

Papers, computational verification scripts (Python, PARI/GP, C++17, Magma), and a standalone Lean 4 formalization for Guy's Problem D19: whether there exists a point $(x,y) \in \mathbb{Q}^2$ at positive rational Euclidean distances from all four vertices of the unit square $[0,1]^2$.

**Author:** Yuan Si (`y3si@uwaterloo.ca`, University of Waterloo)  
**Zenodo Archive:** [10.5281/zenodo.24410303](https://doi.org/10.5281/zenodo.24410303) (Version `24.0.0`)  
**GitHub Repository:** [SamSi0322/problem-d19-rational-square](https://github.com/SamSi0322/problem-d19-rational-square)

---

## Papers

The repository contains four self-contained papers (with LaTeX source, compiled PDFs, and runnable verification code) together with a longer background monograph:

1. **Rational Distances to the Unit Square: Curvewise $S$-Integral Finiteness, Gaussian Subspace Bounds, Whole-Plane Counting, and Denominator Obstructions** (38 pp.)  
   [PDF](./submissions/paper1_counting_fixed_support/main.pdf) · [Source](./submissions/paper1_counting_fixed_support/) · [Verification Guide](./submissions/paper1_counting_fixed_support/COMPANION_VERIFICATION.md)  
   *Summary:* Curvewise $S$-integral finiteness on every plane algebraic curve over $\mathbb{Q}$ (via the singular rational sextic $D$ and Hecke $(2,4,\infty)$ classification); universal Hecke $(2,4,\infty)$ Belyi rigidity ($d \le \frac{3}{2}(2g+h-2)$ for zero-slack curves with any equal pole order), complete classification of all real genus-$0$ curves of Gaussian degree $d \le 4$ across all $h_\infty$, and exclusion of all real $(g=0, h_\infty=3)$ curves of degree $d \le 6$ (forcing even $d \ge 6$, $h_\infty \ge 3$, and $d \ge 8$ when $h_\infty = 3$ over $\mathbb{Q}$); whole-plane fixed-$S$ Subspace Theorem finiteness for $\delta < 2/7$ and $\kappa < (7+\sqrt{33})/32$; whole-plane denominator bound $N_{\mathrm{den}}(Q) \ll Q^{3/4}(\log 2Q)^C$ and natural density zero for witnessing signed half-sum parameters; universal $24 \mid q$, balanced three-distance mod-$3$ exclusion, unramified Brauer class $\alpha = (2, (x+y)/(x+y-1))$, $\mathbb{Q}(\sqrt{2})$-norm density zero for $r_0 \pm r_1$, and unrestricted integer pair-sum lower bounds $N_{\mathrm{opp}} \ge 97$ and $N_{\mathrm{adj}} \ge 225$, giving $\omega(q) \ge 4$ for $g=1$ on the closed disk of radius $\sqrt{17/2}$; and unconditional rational-point finiteness on singular genus-$1$ plane curves with $h_\infty(B)=1$ (arbitrary degree and singularities), complex $(g=1, d \le 4)$ equal-pole curves, and every smooth or singular polynomial parabola and polynomial cubic over $\mathbb{Q}$.

2. **Low-Genus Curves, Galois Cohomology, Affine Topology, and Symmetric Differentials on Covers of the Four-Distance Surface** (35 pp.)  
   [PDF](./submissions/paper2_complex_geometry_hyperbolicity_topology/main.pdf) · [Source](./submissions/paper2_complex_geometry_hyperbolicity_topology/) · [Verification Guide](./submissions/paper2_complex_geometry_hyperbolicity_topology/COMPANION_VERIFICATION.md)  
   *Summary:* Exact vanishing $h^0(\widetilde{\mathcal{S}}, \operatorname{Sym}^m\Omega^1) = 0$ ($1 \le m \le 20$) and second-order jet vanishing $h^0(\widetilde{\mathcal{S}}, E^{\mathrm{GG}}_{2,m}\Omega^1) = 0$ ($1 \le m \le 4$); classification of complex genus-$0$ and genus-$1$ curves on every fixed-kernel surface $\widetilde{Y}_{n,\mathbb{C}}$; Galois–Picard ranks $(27, 28, 47, 48)$ of $\widetilde{\mathcal{S}}$; canonical rigidity showing $\operatorname{DomRat}_{\mathbb{C}}(\widetilde{\mathcal{S}},\widetilde{\mathcal{S}}) = \operatorname{Aut}_{\mathbb{Q}}(\widetilde{\mathcal{S}}) = (\mathbb{Z}/2\mathbb{Z})^4 \rtimes D_4$ (order $128$); smooth bidouble cover $Y_{2,2}$ ($c_1^2 = 736 > 704 = c_2$), $\dim_{\mathbb{C}} H^0(Y_{2,2}, \operatorname{Sym}^2\Omega^1) = 1$, and **complete strong Green–Griffiths–Lang hyperbolicity** of $Y_{2,2,\mathbb{C}}$ (exact characteristic-$0$ equality $115 \le \deg G \le 115$ from three contact-determinant resultants, showing zero non-degenerate rational, elliptic, or entire holomorphic curves on $Y_{2,2,\mathbb{C}}$); corner-incidence lower bounds on $\widetilde{\mathcal{S}}_{\mathbb{C}}$; $\pi_1(X^{\mathrm{aff}}_{\mathbb{C}}) = 1$, $H_1(X^\circ, \mathbb{Z}) \cong (\mathbb{Z}/2\mathbb{Z})^{10}$, and the sharp $24$-node threshold for irregular finite covers of $X^\circ$.

3. **Tunnell Coefficients, Weight-$3/2$ Modular Congruences Modulo $256$, and the $8$-Ranks of Paired Quadratic Class Groups** (27 pp.)  
   [PDF](./submissions/paper3_mod256_tunnell_double_8rank/main.pdf) · [Source](./submissions/paper3_mod256_tunnell_double_8rank/) · [Verification Guide](./submissions/paper3_mod256_tunnell_double_8rank/COMPANION_VERIFICATION.md)  
   *Summary:* Weight-$3/2$ Sturm congruences modulo $64, 128, 256$ on $\Gamma_H(256/512/2048)$ for Tunnell coefficients; arbitrary-corank $c \times c$ Rédei $8$-rank matrix comparison $(R_+ + R_-)_{ij} = [d(w_i), 2, m_j]$ between $\mathrm{Cl}(-4n)$ and $\mathrm{Cl}(-8n)$; complete UFD classification of the binary-theta terms modulo $256$; full census of algebraic rank-$0$ curves in $\mathcal{A}_{1,80}(100{,}000)$ ($817/817$ detected by $2T(n) \bmod 256$, with explicit nontorsion points on the $174$ complementary curves); first escapes $149249$ ($T = -128$, $\Sha[2^\infty] \cong (\mathbb{Z}/32\mathbb{Z})^2$) and $1073569$ ($T = -256$, rank $0$); and unconditional fixed-factor lower detection proportions $1/2, 1/8, 1/16$.

4. **Prescribed Distances, Hasse-Principle Failures, Finite-Place Barriers, and Infinite Canonical-Kernel Exclusions in the Rational-Distance Square Problem** (11 pp.)  
   [PDF](./submissions/paper4_prescribed_radii_hasse_barriers/main.pdf) · [Source](./submissions/paper4_prescribed_radii_hasse_barriers/) · [Verification Guide](./submissions/paper4_prescribed_radii_hasse_barriers/COMPANION_VERIFICATION.md)  
   *Summary:* Density in $\mathbb{R}_{>0}$ of rational radii $c$ whose smooth genus-$9$ fiber $C_c$ violates the Hasse principle ($c = 71/120$ via $4$-class descent, unramified Brauer class $(-23, t^2+1)$, and Green–Tao complexity-$2$ prime tuples; plus rank-$0$ $257/360$); locally soluble genus-$17$ common-squareclass covers failing globally at $c = 223/840$ (rank $0$) and $c = 3871/3960$ (two rank-$2$ elliptic quotients resolved by a coupled mod-$4$ Mordell–Weil sieve); sharp lower density $1/4$ for local failure of two prescribed adjacent distances (witnessed by $(3/4, 5/4)$) and exact two-distance cyclotomic Brauer equivalence; real-dense three-distance points passing arbitrary finite local square tests on $r_3^2$ outside any finite set of global squareclasses; and an arbitrary-rank two-prime obstruction excluding $n = 7p$ ($p \equiv 23 \pmod{6160}$) and canonical kernels with arbitrarily many prime factors.

5. **Background Monograph** (221 pp.): [PDF](./paper/main.pdf) · [LaTeX Source](./paper/)  
   Combined archive of the Gaussian-field reduction, $p$-adic logarithm laws, Mordell–Weil sieve exclusions up to $n \le 25{,}000$, and companion material.

Downloadable release bundles and PDFs are also attached to [Releases (`v24.0.0`)](https://github.com/SamSi0322/problem-d19-rational-square/releases).

---

## Repository Structure

```text
.
├── submissions/
│   ├── paper1_counting_fixed_support/                     # Paper 1 (LaTeX, PDF, 11 scripts)
│   ├── paper2_complex_geometry_hyperbolicity_topology/    # Paper 2 (LaTeX, PDF, 21 scripts/data)
│   ├── paper3_mod256_tunnell_double_8rank/                # Paper 3 (LaTeX, PDF, 17 scripts/data)
│   └── paper4_prescribed_radii_hasse_barriers/            # Paper 4 (LaTeX, PDF, 17 scripts)
├── lean/                                                  # Lean 4.33.1 formalization (29 modules, no Mathlib)
├── paper/                                                 # Monograph LaTeX source and PDF
├── magma/                                                 # Magma verification scripts (no GRH)
├── .github/workflows/verify.yml                           # CI running Lean 4 and all standalone scripts
├── CITATION.cff
├── LICENSE
└── LICENSES.md
```

---

## Running the Verification Code

All standalone scripts and the Lean 4 build are tested in [`.github/workflows/verify.yml`](./.github/workflows/verify.yml).

### Lean 4 (no external dependencies)

The Lean 4 modules verify polynomial, matrix, congruence, and combinatorial identities used in the papers (29 modules, 246 checked theorems, 14,477 lines, zero `sorry`, zero `native_decide`, standard axioms only).

```bash
cd lean
lake build
lake env lean FourCornerV2/Audit.lean
```

### Paper 1 (Python 3, SymPy, PARI/GP)

```bash
cd submissions/paper1_counting_fixed_support/certificates
python3 maps_and_pairs.py
python3 check_p1a.py
python3 check_cubic_support.py
python3 check_smooth_cubic.py
python3 localscan.py
gp -q -f < edge_midline.gp
gp -q -f < pairs.gp
gp -fq -s 2G analytic.gp
gp -q -f < adjacent_ranks.gp
python3 adjacent_sieve.py
python3 theorem_f_obstructions_v24.py
```

### Paper 2 (Python 3, SymPy, PARI/GP, C++17)

```bash
cd submissions/paper2_complex_geometry_hyperbolicity_topology/certificates
python3 arrangement.py
python3 check_geometry.py
python3 verify_group.py
python3 check_sym.py
python3 higher_symmetric.py --first 7 --last 20 --prime 113 | diff -u higher_symmetric_113.txt -
python3 higher_symmetric.py --first 2 --last 20 --prime 257 | diff -u higher_symmetric_257.txt -
python3 checks.py
python3 projective_fiber.py
python3 contact_certificate.py
python3 contact_line.py | gp -q -f | diff -u contact_line_3_7.txt -
python3 y22_complete_hyperbolicity.py
python3 quartic_resultant.py | gp -q -f
python3 check_sextic_charts.py --quadratic | gp -q -f
python3 check_sextic_charts.py quartics_integer.txt | gp -q -f
python3 check_sextic_charts.py sections_integer.txt | gp -q -f
g++ -O3 -std=c++17 sym2_full.cpp -o /tmp/sym2_full && /tmp/sym2_full | diff -u sym2_ranks.txt -
```

### Paper 3 (Python 3, PARI/GP, C++17)

```bash
cd submissions/paper3_mod256_tunnell_double_8rank/certificates
python3 sturm_check.py
python3 mod512.py
python3 escape.py
python3 verify_points.py
python3 verify_binary.py
python3 verify_matrix.py
python3 verify_semiprime.py
python3 verify_triples.py
python3 check_density.py
python3 selmer_census.py
python3 verify_redei.py
```

### Paper 4 (Python 3, SymPy, PARI/GP)

```bash
cd submissions/paper4_prescribed_radii_hasse_barriers/certificates
python3 radius_descent.py
python3 verify_radius_examples.py
python3 check_fixed_radius.py 71 120
python3 check_fixed_radius.py 257 360
gp -q -f < check_rank.gp
gp -q -f < fixed_radius_rank.gp
python3 fixed_radius_sieve.py
python3 full_descent_223.py
gp -q -f < full_descent_223_rank.gp
python3 full_descent_3871.py
gp -q -f < full_descent_3871_ranks.gp
python3 full_descent_3871_sieve.py
python3 maps_and_pairs.py
python3 verify_finite_place_barrier.py
python3 check_norm_coset.py
python3 verify_kernel_161.py
python3 verify_semiprime_family.py
```

### Magma (optional, for the monograph)

The `magma/` directory contains 22 GRH-free Magma scripts (`verify_*.m` and `certify_kernels_*.m`) corresponding to the sections and $n \le 25{,}000$ kernel census of `paper/main.pdf`. Each script can be run with `magma -b magma/<script>.m`.

---

## Citation

```bibtex
@misc{si2026problemd19,
  author       = {Yuan Si},
  title        = {Rational Distances to the Unit Square (Problem D19):
                  Papers, Verification Scripts, and Lean 4 Formalization},
  year         = {2026},
  month        = dec,
  version      = {24.0.0},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.24410303},
  url          = {https://doi.org/10.5281/zenodo.24410303}
}
```

## Licensing

- Manuscripts, PDFs, and LaTeX sources: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
- Verification scripts and Lean 4 / Magma code: [Apache-2.0](./LICENSE).

See [`LICENSES.md`](./LICENSES.md) for details.
