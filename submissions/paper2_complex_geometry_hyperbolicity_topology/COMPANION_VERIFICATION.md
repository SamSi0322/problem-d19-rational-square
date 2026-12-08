# Companion Verification Guide for Paper 2

**Title:** *Low-Genus Curves, Galois Cohomology, Affine Topology, and Symmetric Differentials on Covers of the Four-Distance Surface*  
**Author:** Yuan Si (`y3si@uwaterloo.ca`, University of Waterloo)  
**Companion Archive:** `doi:10.5281/zenodo.24410303` (companion Lean 4 / Magma repository `fourcorner_v2/`)

This paper ships with standalone executable **Python, PARI/GP, and C++17 certificates** inside `certificates/` (all independently executed with zero failures), alongside pure core **Lean 4** arithmetic identity modules (`lean/FourCornerV2/`, zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`) and **GRH-free Magma** scripts (`magma/`) in the companion archive.

> **Scope note:** Each Lean 4 module verifies the exact polynomial, matrix, parity, and numerical identities stated in its formal signature; algebraic-geometric, analytic, and topological theorems (Harari, Noguchi--Winkelmann--Yamanoi, Tate, Bogomolov, McQuillan, Faltings, Schmid, Ru--Vojta, Siegel) are proved or cited in the manuscript text, and all characteristic-zero symmetric tensors, chart regularities, $64$-character $\operatorname{Sym}^2$ ranks, projective first-jet minors, resultant factorizations, and nodal double-cover counts are certified directly by the standalone scripts in `certificates/`.
>
> **Important revision note (withdrawn monograph claims):** Earlier draft versions of the monograph claimed that the quaternion algebra $(-1,2(u^2-4))$ was unramified on the smooth Enriques surface $\mathcal E_{\mathrm{D19}}$, that $\widetilde{\mathcal S}/\langle g\rangle$ was a Campedelli surface, that $\mathcal K_{\mathrm{all}}\cong_{\mathbf Q}\operatorname{Kum}(E_1\times E_1)$ over $\mathbf Q$, and that $5$ (rather than $4$) double covers branched along $24$ nodes attained $q_{\mathrm{irr}}=2$. All four assertions have been corrected or withdrawn in this manuscript (see Theorem 2.6, Theorem 3.4, Proposition 3.6, and Theorem 6.2) and verified by `certificates/check_geometry.py` and `certificates/checks.py`.

---

## Theorem-by-Theorem Verification Map

| Paper 2 Result | Standalone Certificates (`certificates/`) | Companion Lean 4 & Magma (`fourcorner_v2/`) |
| :--- | :--- | :--- |
| **Theorem 2.1** (`thm:surface-curves`): Surface invariants of $\widetilde{\mathcal S}$ ($K^2=8, e=64, \chi=6, p_g=5, q=0, \rho=48$, Bogomolov $-31<0$), finite-subgroup Brauer compatibility, circumcircle $\mathbf P^1_{\mathbf Q(\sqrt 2)}$, confocal genus-$1$ curve $\mathcal E_{\mathrm{conf}}$ | — (elementary + Harari) | `RouteBCBreakthrough.lean`; `verify_routeBC_v6.m` Block `[1]` |
| **Theorem 2.3** (`thm:symdiff-vanishing-log-chern`) & **Prop. 2.4**: Regular symmetric differential vanishing $h^0(\widetilde{\mathcal S},\operatorname{Sym}^m\Omega^1)=0$ ($1\le m\le 20$), second-order Green--Griffiths jet vanishing $h^0(\widetilde{\mathcal S},E^{\mathrm{GG}}_{2,m}\Omega^1)=0$ ($1\le m\le 4$), adjunction table, $(\bar c_1^2,\bar c_2)=(288,144)$, boundary-contact bound for $D_{\mathrm{fib}}$ | `check_sym.py` ($2\le m\le 6$), `higher_symmetric.py`, `higher_symmetric_113.txt`, `higher_symmetric_257.txt` (exact sparse character-separated pole-cancellation ranks at $p=113,257$ through $m=20$, ambient dimension and rank $4{,}712$) | `FrontierABC.lean`; `verify_frontier_v7.m` Part 3 |
| **Theorem 2.6** (`thm:kummer-collapse`): Canonical map $\phi_{\|K\|}$, shifted-inversion Kummer K3 $\mathcal K_{\mathrm{all}}$ ($\rho_{\mathbf Q}=11$ vs.\ $19$), naked $3$-equation system, universal GCD law | `check_geometry.py` (shifted Kummer fixed-point Galois orbits & $\rho_{\mathbf Q}=11$) | `AsymptoticAndGeometryV8.lean`; `verify_v8.m` Check 3 |
| **Theorem 3.1** (`thm:product-surface-Xn`): Char-$0$ product-surface identity, $C_{\mathrm{D19}}/\mathbf Q$, two-layer separation ($\widetilde Y_n$ vs.\ $\widetilde{\mathcal X}_n$), shifted coset $W_0$, strict converse, orbifold Bogomolov $+2,+8>0$ | — (algebraic + Chabauty) | `ProductMotiveAndSlicesV9.lean`, `CenterRayChabautyHilbertV10.lean`; `verify_v9.m` Check 1, `verify_v10.m` Check 1 |
| **Theorem 3.2** (`thm:Yn-complete-genus01`): Complete classification of complex genus-$0/1$ curves on $\widetilde Y_{n,\mathbf C}$ ($4$ rational + $14$ elliptic; extended edges exact genus $3$) | `check_geometry.py` (extended-edge genus $3$ & exact curve count) | `GlobalGeometryBridgesDouble8RankV15.lean`; `verify_v15.m` Check 1 |
| **Theorem 3.3** (`thm:motive-S-tilde`): Pure representation-theoretic $H^2_{\mathrm{\acute et}}(\widetilde{\mathcal S})$, modularity, Tate conjecture, and Galois--Picard ranks $(27,28,47,48)$ | `check_geometry.py` (character decomposition of $H^2_{\mathrm{\acute et}}$ and $\rho$ over $\mathbf Q, \mathbf Q(i), \mathbf Q(\sqrt 2), \mathbf Q(\zeta_8)$) | `ProductMotiveAndSlicesV9.lean`; `verify_v9.m` Check 2 |
| **Theorem 3.4** (`thm:quotient-atlas-enriques-Kdiag`), **Theorem 3.5** (`thm:dominant-self-maps`) & **Prop. 3.6** (`prop:enriques-ramification-coupling`): Order-$128$ quotient atlas, $\operatorname{DomRat}_{\mathbf C}(\widetilde{\mathcal S},\widetilde{\mathcal S})=\operatorname{Aut}_{\mathbf Q}(\widetilde{\mathcal S})=(\mathbf Z/2\mathbf Z)^4\rtimes D_4$, smooth $\mathbf Q$-Enriques $\mathcal E_{\mathrm{D19}}\sim\widetilde{\mathcal S}/\langle g\rangle$, $14$-nodal $\mathcal K_{\mathrm{diag}}$, explicit nodal ramification of $(-1,2(u^2-4))$ at $(2,2\sqrt 2,\sqrt 2,0)$, and $\mathbf Q(i)$-coupling curve | `check_geometry.py` (quotient action, $\mathcal E_{\mathrm{D19}}$ node $(2,2\sqrt 2,\sqrt 2,0)$ residue $[-1]\ne 1$, $\mathcal K_{\mathrm{diag}}$ $14$ nodes), `verify_group.py` (order $128$, $10$ involution classes, $p_g^+=1$ sizes $1,4,4$) | `ProductMotiveAndSlicesV9.lean`, `QuadraticChabautyModularTunnellV12.lean`, `PostAuditUpgradesV22.lean`, `Adjacent225Deg38SelfMapsRadiusV23.lean`; `verify_v9.m` Check 3, `verify_v12.m` Check 4B--C |
| **Theorem 3.7** (`thm:unique-omega2-incircle`): Unique orbifold quadratic differential $\omega_2$ (with corrected sign $-4P_{1c}$) and exact $\mathbf Q$-discriminant extracting $C_{\mathrm{in}}$ | `check_sextic_charts.py --quadratic \| gp -q -f` (exact $\mathbf Q(i)(h)(t)$ verification across all $13$ chart families) | `ProductMotiveAndSlicesV9.lean`; `verify_v9.m` Check 4 |
| **Theorem 4.1** (`thm:bogomolov-Y22`): Char-$0$ arrangement proof for $Y_{2,2}\to\widetilde{\mathcal S}$ ($c_1^2=736>704=c_2$, $\chi=120$, $192$ $(-2)$-curves) | `arrangement.py` (complete char-$0$ incidence, blowup count $112$, $c_1^2,c_2,\chi$, and $192$ $(-2)$-curves) | `AsymptoticAndGeometryV8.lean`; `verify_v8.m` Check 5 |
| **Lemma 4.3** (`lem:chart-coverage`) & **Lemma 4.4** (`lem:quadratic-dim-full`): Exhaustive SNC chart coverage and full $64$-character proof of $\dim_{\mathbf C} H^0(Y_{2,2},\operatorname{Sym}^2\Omega^1)=1$ | `sym2_full.cpp` & `sym2_ranks.txt` (exact ranks over $\mathbf F_{1009}$ for all $64$ characters including odd mixed-pole terms) | `Mod256SturmGGLHyperbolicityV16.lean`; `verify_v16.m` Check 3a |
| **Theorem 4.5** (`thm:Y22-effective-bogomolov`): Char-$0$ quartic tensors (`quartics_integer.txt`), exact $\mathbf Q$-resultant quotients $1048576, 8305770496$, self-contained $g(S_6)=4$, zero non-degenerate rational curves on $Y_{2,2,\mathbf C}$ | `check_sextic_charts.py quartics_integer.txt \| gp -q -f`, `quartic_resultant.py \| gp -q -f`, `quartics_integer.txt` | `GlobalGeometryBridgesDouble8RankV15.lean`; `verify_v15.m` Check 2 |
| **Theorem 4.6** (`thm:strong-ggl-hyperbolicity`): $7$-dim char-$0$ $\operatorname{Sym}^6$ system (`sections_integer.txt`), three contact-determinant resultants yielding exact char-$0$ equality $115\le\deg G\le 115$, proving complete Strong GGL hyperbolicity of $Y_{2,2,\mathbf C}$ (zero non-degenerate rational, elliptic, or entire holomorphic curves) | `y22_complete_hyperbolicity.py` (exact char-$0$ circumcircle ideals, char-$0$ Newton polygons along $u=0$ and $L_\infty$, and two-line mod-$1009$/mod-$1013$ upper bound $\deg G\le 115$), `check_sextic_charts.py sections_integer.txt \| gp -q -f`, `projective_fiber.py`, `contact_certificate.py`, `contact_line.py \| gp -q -f` (matching `contact_line_3_7.txt`), `sections_integer.txt` | `Mod256SturmGGLHyperbolicityV16.lean`, `Adjacent225Deg38SelfMapsRadiusV23.lean`, `CompleteHyperbolicityHeckeTheoremFV24.lean`; `verify_v16.m` Check 3b--c |
| **Theorem 4.8** (`thm:rational-sextic-Y22-reconciliation`): Hidden singular sextic $D$, $16$ rational lifts on $\widetilde{\mathcal S}_{\mathbf Q(\sqrt 2)}$, exact pullback genus $g(D_{Y_{2,2}})=17$ | — (exact algebraic factorizations) | `SingularSexticTriangleOrbifoldFixedSupportV20.lean`; `verify_v20.m` Checks 1--3 |
| **Prop. 5.1**, **Lemma 5.2**, **Theorem 5.3** (`thm:corner-incidence-complex-curves`): Degree-sensitive corner contacts, four-fibre \'etale elliptic lifting, universal corner-incidence floors directly on $\widetilde{\mathcal S}_{\mathbf C}$ | `checks.py` (exact non-CM $j=128$ curve, $v_5(a(4Q_0))=-2$, contact floor checks) | `CornerIncidenceVertexRayEstarMod256V17.lean`; `verify_v17.m` Check 1 |
| **Theorem 6.1**, **Theorem 6.2**, **Prop. 6.3**: $\pi_1=1$, Schmid rigidity, $H_1(X^\circ,\mathbf Z)\cong(\mathbf Z/2\mathbf Z)^{10}$, exact nodal double-cover counts ($4$ at $24$ nodes, $1$ at $32$ nodes), unbounded $q_{\mathrm{irr}}\ge 1+2m^2$, exact Ru--Vojta $\beta$ formula & $2$-dim pseudoeffective cone | `checks.py` (exact count of $1{,}023$ double covers, $4$ at $24$ nodes, $1$ at $32$ nodes, Ru--Vojta $\beta$ inequalities, split-prime local tests) | `Counting712Topology24DivQOrbitsV21.lean`, `PostAuditUpgradesV22.lean`; `verify_v21.m` Check 3 |

---

## Reproducing the Standalone Certificates

From `paper2_complex_geometry_hyperbolicity_topology/certificates/` (requires Python 3 with SymPy, PARI/GP, and a C++17 compiler):

```bash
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

Optional historical modular reconstruction of `quartics_integer.txt` and `sections_integer.txt` from scratch over $25$ split primes $p\ge 1009$ can also be reproduced using `projective_fiber.cpp` and `reconstruct_sections.py`.
