# Companion Verification Guide for Paper 1

**Title:** *Rational Distances to the Unit Square: Curvewise $S$-Integral Finiteness, Gaussian Subspace Bounds, Whole-Plane Counting, and Denominator Obstructions*  
**Author:** Yuan Si (`y3si@uwaterloo.ca`, University of Waterloo)  
**Companion Archive:** `doi:10.5281/zenodo.24410303` (companion Lean 4 / Magma repository `fourcorner_v2/`)

This paper ships with standalone executable **Python and PARI/GP certificates** inside `certificates/` (all independently executed with zero failures), alongside pure core **Lean 4** arithmetic identity modules (`lean/FourCornerV2/`, zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`) and **GRH-free Magma** scripts (`magma/`) in the companion archive.

> **Scope note:** Each Lean 4 module verifies the exact polynomial, matrix, parity, and numerical identities stated in its formal signature; geometric, analytic, and Diophantine theorems (Siegel, Faltings, Corvaja--Zannier Subspace, Salberger, Binyamini--Cluckers--Novikov, Gao--Ge--K\"uhne, Dimitrov--Gao--Habegger, modularity + Gross--Zagier--Kolyvagin) are proved or cited in the manuscript text, and all finite eliminations, ideal-membership ranks, $2$-descents, and central $L$-value interval enclosures are certified directly by the standalone scripts in `certificates/`.

---

## Theorem-by-Theorem Verification Map

| Paper 1 Result | Standalone Certificates (`certificates/`) | Companion Lean 4 & Magma (`fourcorner_v2/`) |
| :--- | :--- | :--- |
| **Prop. 2.1** (`prop:degenerate`): Degenerate loci (vertices, extended edges, midlines, diagonals) | `maps_and_pairs.py` (exact birational identities for $C_{\mathrm{mid}}\to E_1$ and $C_{\mathrm{edge}}\to E_{\mathrm{edge}}$), `edge_midline.gp` (exact `ellrank=[0,0]` and torsion $\Z/2\Z\times\Z/2\Z$ for $E_1:Y^2=X^3-X$ and $E_{\mathrm{edge}}:Y^2=X^3-7X-6$) | `DegenerateLoci.lean`, `Adjacent225Deg38SelfMapsRadiusV23.lean`; `verify_formal_and_local.m` |
| **Lemma 2.2** (`lem:dyadic-mod3-normalization`): Dyadic ($4\mid q$), mod-$3$ ($3\mid q$), Gaussian normalization ($U_j=m_jw_j^2$) | — (elementary proof) | `Basic.lean`, `DenominatorBoundCorrectedRichelotSmoothCubicsV19.lean` |
| **Thm. 2.3** (`thm:projective-height-parity`): Projective-height bound $N(B)\ll_\varepsilon B^{3/4+\varepsilon}$ and curve-degree parity | — (Salberger + Castelnuovo) | `SignedHalfSumRichelotCountingV18.lean` |
| **Lemma 2.4** & **Thm. 2.5** (`thm:least-degree-four-gonality`): Least closed-point degree $4$ and geometric gonality $4$ on $U_t/\Q(t)$ | `check_cubic_support.py` (all 16 cubic-support eliminations over $\Q(t)$ + irreducibility of $z^3-2z^2-t^2z+1$) | `SignedHalfSumRichelotCountingV18.lean`, `DenominatorBoundCorrectedRichelotSmoothCubicsV19.lean`; `verify_v18.m` Check 1 ($E_t(\Q(t)), J_H(\Q(t))$), `verify_v19.m` Check 5 |
| **Thm. 2.6** (`thm:three-prime-denom`): Sign-matrix rank $4$, $|r_i-r_j|\notin\Z_{>0}$, and $\omega(q)\ge 3$ | `edge_midline.gp` ($F:y^2=x(x^2+2x+9)$ rank $0$, torsion order $2$), `check_p1a.py` (all $128$ normalized sign-row subsets) | `DenominatorBoundCorrectedRichelotSmoothCubicsV19.lean`; `verify_v19.m` Check 6 |
| **Thm. 2.7** (`thm:all-smooth-plane-curves`): Unconditional finiteness on every smooth plane curve over $\Q$ (rational lines/circles/conics; all smooth complex cubics $g\ge 3$) | `check_smooth_cubic.py` (exact $\Q$-Macaulay matrices: rank $44$ at deg $3$ for $(c-f)^3$, rank $244$ at deg $5$ for $a^5,b^5,d^5,e^5$) | `DenominatorBoundCorrectedRichelotSmoothCubicsV19.lean`; `verify_v19.m` Check 6 |
| **Thm. 3.1** (`thm:rational-sextic`): Hidden rational sextic $D$, $M:a^2+b^2=3d^2$, nodes/cusps, $\F_p$-counts, complex half-sum fibre genera | `check_p1a.py` (sextic resultants & exact projective $\F_p$-counts through $p\le 97$) | `SingularSexticTriangleOrbifoldFixedSupportV20.lean`; `verify_v20.m` Checks 1 & 3 |
| **Prop. 3.3** & **Thm. 3.4** (`thm:curvewise-S-integral`): Hecke $(2,4,\infty)$ triangle-orbifold classification and curvewise $S$-integral finiteness on every plane curve over $\Q$ | — (analytic/algebraic proof + Siegel) | `SingularSexticTriangleOrbifoldFixedSupportV20.lean`; `verify_v20.m` Check 4 (all $36$ odd prime powers $p^e\le 125$) |
| **Thm. 3.5** (`thm:hecke-universal-rigidity`) & **Thm. 3.6** (`thm:real-g0-deg4`): Universal Hecke $(2,4,\infty)$ rigidity ($d\le\frac32(2g+h-2)$), exclusion of all real $(g=0,h_\infty=3,d\le 6)$, and complete classification of all real genus-$0$ curves of degree $d\le 4$ | `theorem_f_obstructions_v24.py` (exact $\Gamma_0(2)^+\bmod p^2$ ratios, all $d\le 4$ real genus-$0$ branches over $\Q,\Q(\sqrt 2),\Q(d)$, and all $d\in\{5,6\}, h_\infty=3$ Laurent ODEs) | `CompleteHyperbolicityHeckeTheoremFV24.lean` |
| **Prop. 4.1**, **Lemma 4.2** & **Thm. 4.3** (`thm:fixed-S-whole-plane`): Degree-$7$ baseline ($\delta<127/5070$) and Gaussian bidegree-$(N,N)$ bounds ($\delta<2/7$, improved $\kappa<(7+\sqrt{33})/32$, $g^3\mid q$, $p=37$ local witness) | `check_p1a.py` (weighted row cap integer surplus $572{,}678{,}639{,}200$ at $\lambda=2035/10000, N=10{,}000$) | `DenominatorBoundCorrectedRichelotSmoothCubicsV19.lean`, `SingularSexticTriangleOrbifoldFixedSupportV20.lean`, `PostAuditUpgradesV22.lean`; `verify_v20.m` Checks 5--6 |
| **Thm. 5.1** (`thm:whole-plane-3-4`): Whole-plane denominator bound $N_{\mathrm{den}}(Q)\ll Q^{3/4}(\log(2Q))^C$ | — (weighted initial ideal + Salberger + Binyamini--Cluckers--Novikov) | `DenominatorBoundCorrectedRichelotSmoothCubicsV19.lean`; `verify_v19.m` Check 1 |
| **Thm. 5.2** (`thm:intrinsic-counts-halfsums`): Intrinsic counts $N_r(B), N_\Delta(B)$ and signed parameter density zero $O(B^{3/2}(\log 2B)^C)$ | `check_p1a.py` (British-flag quartic identity) | `Counting712Topology24DivQOrbitsV21.lean`; `verify_v21.m` Check 2 |
| **Thm. 5.4** (`thm:uniform-mordell-lang-labels`): Uniform Mordell--Lang incidence for one or two Gaussian corner labels | — (Gao--Ge--K\"uhne + Dimitrov--Gao--Habegger) | `SignedHalfSumRichelotCountingV18.lean`; `verify_v18.m` Check 5 |
| **Prop. 6.1** & **Prop. 6.2** (`prop:brauer-alpha`): Universal $24\mid q$, balanced three-distance mod-$3$ exclusion, $\Q(\sqrt 2)$-splitting, and all-valuations unramified Brauer class $\alpha=(2,(x+y)/(x+y-1))$ | `pairs.gp` ($K_2$ local-square tests and norm Hilbert symbols $-1,+1$ at $-(1+i)/4, -1/4$) | `SecondSupplement.lean`, `Counting712Topology24DivQOrbitsV21.lean`, `Adjacent225Deg38SelfMapsRadiusV23.lean`; `verify_v21.m` Check 4 |
| **Prop. 6.3** (`prop:pairsums97`) & **Cor. 6.4** (`cor:omega4-compact`): Unrestricted pair sums $N_{\mathrm{opp}}\ge 97$, $\Q(\sqrt 2)$-norm law & density zero ($O(H/\log H)$ integers, $O(H^2/\log H)$ rationals) for $t=r_0\pm r_1$, $N_{\mathrm{adj}}\ge 225$, and $g=1, \sum r_j < 12 \implies \omega(q)\ge 4$ (closed radius-$\sqrt{17/2}$ disk) | `localscan.py` (two-chart mod-$11$ exclusions), `pairs.gp` (exact $E_A(N)$ rank $0$ for $N\in\{5,7,17,31,41,73,79,89\}$ & $t=3$ half-sum Jacobian rank $0$), `analytic.gp` (outward integer-interval proofs of $L(B_{23},1)>1.26$ and $L(B_{47},1)>0.55$), `adjacent_ranks.gp` (unconditional `ellrank` upper bounds and torsion for $E_N$ at $N\in\{48,72,120,168,192\}$), `adjacent_sieve.py` (elementary filter + saturation + mod-$M$ Mordell--Weil sieve proving $N_{\mathrm{adj}}\ge 225$) | `Counting712Topology24DivQOrbitsV21.lean`, `PostAuditUpgradesV22.lean`, `Adjacent225Deg38SelfMapsRadiusV23.lean`; `verify_v21.m` Check 4 |
| **Thm. 6.5** (`thm:singular-elliptic-rational-images`): Gaussian degree parity and singular elliptic / unibranch rational plane-image finiteness | — (Kummer corestriction + CM automorphism lift) | `Counting712Topology24DivQOrbitsV21.lean` |
| **Thm. 6.6** (`thm:h1-elliptic-g1-d4-poly-cubics`): Unconditional finiteness on $h_\infty(B)=1$ singular elliptic curves, complex $(g=1,d\le 4)$ equal-pole curves, and all smooth or singular polynomial parabolas and cubics | `theorem_f_obstructions_v24.py` (exact characteristic-$0$ $q$-series, resultant, Sturm, and $P_{10}$ certificates for $m\in\{2,3\}$) | `CompleteHyperbolicityHeckeTheoremFV24.lean` |

---

## Reproducing the Standalone Certificates

From `paper1_counting_fixed_support/certificates/`:

```bash
python3 maps_and_pairs.py
python3 check_p1a.py
python3 check_cubic_support.py
python3 check_smooth_cubic.py
gp -q -f < edge_midline.gp
python3 localscan.py
gp -q -f < pairs.gp
gp -fq -s 2G analytic.gp
gp -q -f < adjacent_ranks.gp
python3 adjacent_sieve.py
python3 theorem_f_obstructions_v24.py
```
