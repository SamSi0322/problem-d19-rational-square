# Companion Verification Guide for Paper 3

**Title:** *Tunnell Coefficients, Weight-$3/2$ Modular Congruences Modulo $256$, and the $8$-Ranks of Paired Quadratic Class Groups*  
**Author:** Yuan Si (`y3si@uwaterloo.ca`, University of Waterloo)  
**Companion Archive:** `doi:10.5281/zenodo.24410303` (companion Lean 4 / Magma repository `fourcorner_v2/`)

This paper ships with standalone executable **Python / PARI/GP certificates** inside `certificates/` (all independently executed with zero failures), alongside pure core **Lean 4** arithmetic identity modules (`lean/FourCornerV2/`, zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`) and **GRH-free Magma** scripts (`magma/`) in the companion archive.

> **Scope note:** Each Lean 4 module verifies the exact polynomial, matrix, parity, and numerical identities stated in its formal signature; analytic theorems (Shimura transformation, Sturm bound, Tunnell, Coates--Wiles/Rubin, Burungale--Flach, Burungale--Tian, Stevenhagen, Milovi\'c, Wang) are proved or cited in the manuscript text, and finite numerical censuses are certified directly by the standalone scripts in `certificates/`.

---

## Theorem-by-Theorem Verification Map

| Paper 3 Result | Standalone Certificates (`certificates/`) | Companion Lean 4 & Magma (`fourcorner_v2/`) |
| :--- | :--- | :--- |
| **Theorem 2.1** (`thm:selmer-redei`): Transpose identity, $2$-Selmer direct-sum splitting, $s_2(E_n/\Q)$ on $\mathcal A_7,\mathcal A_1$ | — (algebraic proof) | `KernelObstructions.lean`, `AsymptoticAndGeometryV8.lean`; `verify_kernel_obstructions_v4.m` Check 1 ($662/662$ in $\mathcal A_7(15\text{k})$), `verify_v8.m` Check 1 ($46/46$ in $\mathcal A_1(1\text{k})$) |
| **Theorem 2.2** (`thm:jacobi-tunnell`) & **Corollary 2.4** (`cor:divisor-sum-mod2k`): Jacobi--Tunnell mod-$32$ & exact divisor-sum formula mod $2^k$ | `mod512.py` (exact check at $149249$ & $1073569$) | `KernelObstructions.lean`; `verify_kernel_obstructions_v4.m` Check 4 |
| **Proposition 2.5** (`prop:tunnell-valuation-depth`) & **Corollaries 2.6--2.7**: $v_2(T(n))$ descent depth, $\Sha[2^\infty] \cong (\Z/2^e\Z)^2$, $\omega=3$ criterion | — (follows from Burungale--Flach & Burungale--Tian + Cassels--Tate) | — |
| **Lemma 3.1** (`lem:levels-sturm`), **Theorems 3.2, 3.3, 3.4**: Mod-$64$/$128$/$256$ Sturm congruences on $\Gamma_H(256/512/2048)$ & $B_{\mathrm{pure}}\bmod 128$ | `sturm_check.py` (exact $\Z[[q]]$ expansion of $F_{64}, F_{128}, F_{256}$ through $q^{2048}$ + exact three-square alternative), `mod512.py` | `QuadraticChabautyModularTunnellV12.lean`, `CoveringCollectionsS8TunnellGenus3QCV13.lean`, `Mod256SturmGGLHyperbolicityV16.lean`; `verify_v12.m` Check 3, `verify_v13.m` Check 2, `verify_v16.m` Check 1 |
| **Proposition 3.6** (`prop:A180-rank0-calibration`, Table 2): Prime calibration on $\mathcal A_{1,80}(50\text{k})$ & four $\Sha\cong(\Z/16\Z)^2$ primes | `escape.py`, `verify_points.py`, `points.csv`, `frontier_points.csv` | `ShiftedSelfQCAllLinearPencilsConcentricV14.lean`; `verify_v14.m` Check 4 |
| **Lemma 4.1** & **Theorem 4.2** (`thm:redei-matrix-comparison`): Arbitrary-corank $c\times c$ R\'edei matrix comparison $(R_++R_-)_{ij} = [d(w_i),2,m_j]$ | `verify_matrix.py` ($260$ matrix entries across $40$ examples in coranks $2,3$ + $229$ dyadic fourth-power comparisons) | — |
| **Corollary 4.4** (`cor:double8-corank1`, Table 3) & **Remark 4.5**: Corank-$1$ Double $8$-Rank Law & $67609$ counterexample to unconditioned $t=3$ vanishing | `verify_triples.py` ($67609$ and $50881$ exact $h(-4n),h(-8n),B_{\mathrm{pure}},B_{256},T$) | `Mod256SturmGGLHyperbolicityV16.lean`, `PostAuditUpgradesV22.lean`; `verify_v16.m` Check 2 ($1{,}458/1{,}458$ across $t=1\dots 5$) |
| **Theorem 4.6** (`thm:double-8rank-semiprimes`): Semiprime Double $8$-Rank Laws & mod-16 / mod-80 calibrations | `verify_semiprime.py` ($303/303$, $245/245$, mod-16 $32/68, 38/69$, mod-80 $19/35, 14/32$) | `GlobalGeometryBridgesDouble8RankV15.lean`; `verify_v15.m` Check 5 |
| **Theorem 5.1** (`thm:arbitrary-corank-floors`, Table 4): Arbitrary-corank $2$-adic floors & complete semiprime single-class-number Mod-$64$ reduction | `verify_semiprime.py` ($101/101$ $(1,1)_+$ checks, $58/101$ kills) | `CornerIncidenceVertexRayEstarMod256V17.lean`; `verify_v17.m` Checks 4a--4b ($1{,}724/1{,}724$) |
| **Theorem 5.2** (`thm:ufd-mod256-classification`): Complete UFD classification of $B_{\mathrm{pure}}, B_{256}\bmod 256$ (including $t=1,2$ table) | `verify_binary.py` (UFD sign-composition tests across $\omega = 1\dots 7$ + $155$ direct small-integer crosschecks) | `CornerIncidenceVertexRayEstarMod256V17.lean`; `verify_v17.m` Check 4c |
| **Theorem 5.3** (`thm:mod256-completeness-100k`, Table 5) & **Corollary 5.4** (`cor:first-escapes`): Full $817/817$ census on $\mathcal A_{1,80}(100\text{k})$, $468/468$ primes, and first escapes $149249$ & $1073569$ | `escape.py`, `verify_points.py`, `census100k.csv`, `points.csv`, `frontier_points.csv`, `mod512.py` | `PostAuditUpgradesV22.lean`; `verify_v17.m` Check 4d ($313/313$ in $s_4\ge 2$ stratum) |
| **Propositions 5.5--5.6** (`prop:fixed-omega-A1`, `prop:fixed-omega-A180`): Fixed-factor lower detection proportions $1/2, 1/8, 1/16$ | `check_density.py` (counts up to $160{,}000$ in the three certified subclasses) | — |

---

## Reproducing the Standalone Certificates

From `paper3_mod256_tunnell_double_8rank/certificates/` (includes helper modules `isogeny_points.py`, `tables.py`, `verify_redei.py`, `selmer_census.py`, and optional C++ helper `escape_fast.cpp`):

```bash
python3 sturm_check.py
python3 mod512.py
python3 escape.py
python3 verify_points.py
python3 verify_binary.py
python3 verify_matrix.py
python3 verify_semiprime.py
python3 verify_triples.py
python3 check_density.py
```
