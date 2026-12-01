# Standalone Papers

This directory contains three self-contained papers on Guy's Problem D19 and related arithmetic-geometric topics, together with their LaTeX sources, compiled PDFs, theorem-by-theorem verification maps (`COMPANION_VERIFICATION.md`), and executable verification scripts (`certificates/`).

| # | Directory | Title | Pages | Verification Files |
| :---: | :--- | :--- | :---: | :--- |
| **1** | [`paper1_counting_fixed_support/`](./paper1_counting_fixed_support/) | *Rational Distances to the Unit Square: Curvewise $S$-Integral Finiteness, Gaussian Subspace Bounds, Whole-Plane Counting, and Denominator Obstructions* | 31 | 7 scripts (`check_p1a.py`, `check_cubic_support.py`, `check_smooth_cubic.py`, `localscan.py`, `edge_midline.gp`, `pairs.gp`, `analytic.gp`) |
| **2** | [`paper2_complex_geometry_hyperbolicity_topology/`](./paper2_complex_geometry_hyperbolicity_topology/) | *Low-Genus Curves, Galois Cohomology, Affine Topology, and Symmetric Differentials on Covers of the Four-Distance Surface* | 31 | 13 files (`arrangement.py`, `check_geometry.py`, `check_sym.py`, `checks.py`, `projective_fiber.py`, `quartic_resultant.py`, `check_sextic_charts.py`, `reconstruct_sections.py`, `sym2_full.cpp`, `projective_fiber.cpp`, `quartics_integer.txt`, `sections_integer.txt`, `sym2_ranks.txt`) |
| **3** | [`paper3_mod256_tunnell_double_8rank/`](./paper3_mod256_tunnell_double_8rank/) | *Tunnell Coefficients, Weight-$3/2$ Modular Congruences Modulo $256$, and the $8$-Ranks of Paired Quadratic Class Groups* | 27 | 17 files (`sturm_check.py`, `mod512.py`, `escape.py`, `verify_points.py`, `verify_binary.py`, `verify_matrix.py`, `verify_semiprime.py`, `verify_triples.py`, `check_density.py`, `isogeny_points.py`, `tables.py`, `verify_redei.py`, `selmer_census.py`, `escape_fast.cpp`, `census100k.csv`, `points.csv`, `frontier_points.csv`) |

## Building Each Paper

```bash
cd submissions/paper1_counting_fixed_support && pdflatex main.tex && pdflatex main.tex && pdflatex main.tex
cd submissions/paper2_complex_geometry_hyperbolicity_topology && pdflatex main.tex && pdflatex main.tex && pdflatex main.tex
cd submissions/paper3_mod256_tunnell_double_8rank && pdflatex main.tex && pdflatex main.tex && pdflatex main.tex
```

See each paper's `COMPANION_VERIFICATION.md` for theorem-to-script cross-references and reproduction commands.
