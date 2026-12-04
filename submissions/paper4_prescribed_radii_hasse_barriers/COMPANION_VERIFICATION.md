# Companion Verification Guide for Paper 4

**Title:** *Prescribed Distances, Hasse-Principle Failures, Finite-Place Barriers, and Infinite Canonical-Kernel Exclusions in the Rational-Distance Square Problem*  
**Author:** Yuan Si (`y3si@uwaterloo.ca`, University of Waterloo)  
**Companion Archive:** `doi:10.5281/zenodo.24410303` (companion Lean 4 / Magma repository `fourcorner_v2/`)

This paper ships with standalone executable **Python and PARI/GP certificates** inside `certificates/` (all independently executed with zero failures), complementing the pure core **Lean 4** arithmetic identity modules (`lean/FourCornerV2/`, zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`) in the companion archive.

---

## Theorem-by-Theorem Verification Map

| Paper 4 Result | Standalone Certificates (`certificates/`) | Companion Lean 4 (`fourcorner_v2/`) |
| :--- | :--- | :--- |
| **Lemma 2.1** & **Theorem 2.2** (`thm:dense-hasse`): Dense Hasse-principle failures ($c=71/120$ base example, $4$-class descent mod $23, 125$, unramified Brauer class $(-23,t^2+1)$, independent mod-$4$ sieve) | `radius_descent.py`, `verify_radius_examples.py` ($71/120$ small-prime witnesses $p\le 500$ and mod $23,125$ tables), `check_fixed_radius.py 71 120`, `fixed_radius_rank.gp`, `fixed_radius_sieve.py` (independent rank-$1$ mod-$4$ sieve at $p=11,13$) | `Adjacent225Deg38SelfMapsRadiusV23.lean` |
| **Remark 2.3** (`rem:257-360`): Rank-$0$ Hasse failure at $c=257/360$ | `check_fixed_radius.py 257 360`, `check_rank.gp` (minimal Jacobian rank~$0$ and torsion $\mathbf Z/2\mathbf Z\times\mathbf Z/2\mathbf Z$) | — |
| **Theorem 2.4** (`thm:genus17-hasse`): Locally soluble genus-$17$ common-squareclass covers failing globally ($c=223/840$ rank~$0$; $c=3871/3960$ two rank-$2$ quotients + mod-$4$ sieve) | `full_descent_223.py`, `full_descent_223_rank.gp`, `full_descent_3871.py`, `full_descent_3871_ranks.gp`, `full_descent_3871_sieve.py` (uses `adjacent_sieve.py` and `fixed_radius_sieve.py`) | `Adjacent225Deg38SelfMapsRadiusV23.lean` |
| **Theorem 3.1** (`thm:two-radii-quarter`) & **Prop. 3.2**: Sharp quarter-density detection for two adjacent distances and cyclotomic Brauer equivalence | `maps_and_pairs.py` (certifies $(3/4,5/4)$ sharp witness with independent squareclasses $17,65$) | `Adjacent225Deg38SelfMapsRadiusV23.lean` |
| **Theorem 4.1** (`thm:finite-place-barrier`): Real-dense three-distance points passing arbitrary finite local square tests on $r_3^2$ | `verify_finite_place_barrier.py` (certifies $\#E(\mathbf F_{11})=8$, $\#E(\mathbf F_{13})=20$, and nontorsion rank $\ge 1$) | — |
| **Theorem 5.1** (`thm:kernel-family`): Rank-independent two-prime canonical-kernel obstruction for unbounded $\omega(n)$ | `check_norm_coset.py`, `verify_kernel_161.py`, `verify_semiprime_family.py` (all $216$ mod-$11$ cases over $\mathbf F_{121}$ and dyadic $2$-torsion shifts) | — |

---

## Reproducing the Standalone Certificates

From `paper4_prescribed_radii_hasse_barriers/certificates/`:

```bash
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
