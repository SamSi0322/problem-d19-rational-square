# A third signed descent row and the complete range of good inert obstructions modulo double shifts

Fix an odd squarefree kernel n whose primes are 1 or 7 modulo 8. Write E for y²=x³−n²x, t=x/n, L=Q_p(i) at a good inert rational prime p, and H_p=E(Q_p)+[i]E(Q_p), where [i](x,y)=(−x,iy). The condition tested on E(L) is the existence of a nonboundary point with N(t−i)/2 a square in Q_p. Boundary means t in {0,1,−1,i,−i,∞}. All statements about local cosets allow arbitrary local shifts in 2H_p. Global rational shifts may occupy a smaller subgroup.

**Theorem.** Every coset of 2H_p in E(L) meets this square-scale condition for p≥19. For p=3,7,11 the numbers of empty cosets are 8,2,2 respectively, out of 16 in each case. For every p≥43 with p≡3 mod4, the same solubility holds for each finer coset modulo 4E(L).

**Marked signed row at 7.** In the notation of the companion signed gluing note, suppose 7∤n. Write h_7=([q/7]) for q|n, where square gives bit zero. The same normalized rational point and vectors β,γ used in the 3 and 11 conditions must satisfy

* h_7·γ=0 if (n/7)=+1;
* h_7·β=0 if (n/7)=−1.

In particular if n≡1 mod8, (n/3)=(n/7)=−1 and (q/3)=(q/7) for every q|n, n is excluded everywhere in the plane. More generally one may replace 3 by 11 in this criterion. Also, if n≡7 mod8, both n symbols are +1 and the corresponding rows agree, the two γ conditions are incompatible. These contradictions use no rank hypothesis.

For example n=3,458,321=1471·2351, with 1 mod80 and 1 mod16, passes the earlier 3/11 rows. Indeed the 3 and 7 rows are both (0,1) whereas the 11 row is (1,1), and n is a square at 11. At the two support primes A has rows (0,0),(1,1) respectively, and A+D has rows (1,0),(1,0). The pair β=(0,1), γ=0 passes the 3/11 conditions, whereas the 7 condition requires β₂=0. All its primes are 7 mod8. The Gaussian radical cover for labels (n,1,1,1) passes the simultaneous local criterion: at 5 its signs are uniform and a single possibly nontrivial corner sign cannot alternate at 13 or 37. The two opposite-label products are 1 mod16. The curve has exact algebraic rank two and a marked rational seed u=440,v=1911,ρ=1961 with v²−u²=n and u²+v²=ρ². See row7.gp. The incompatibility persists for infinitely many such squarefree kernels, for example replace 2351 by any prime congruent to 2351 modulo 80·3·7·11·1471. Dirichlet's theorem applies because the residue is coprime to this modulus. Adjoining any number of new distinct primes that are 1 modulo 16·3·7·11·5 also preserves (n/3)=(n/7)=−1 and h_3=h_7. The rank and marked seed are certified for the stated example, not for all of these progressions.

## Completing the local test

For p odd of good reduction the subgroup of E(L) reducing to the identity is uniquely divisible by 2. If U is in this subgroup then U+conj(U) is rational, and −[i](U−conj(U)) is rational. Dividing them formally by 4 expresses U in 2H_p. The same subgroup is also contained in 4E(L). Reduction is surjective. Thus one tests the indicated finite coset in G=E(F_(p²)) and may move arbitrarily within each of its residue disks.

By scaling x=c²x', y=c³y' with n=s c² for s=±1, one obtains E_1:y'²=x'³−x'. For s=−1, conjugation reduces the anchor test to s=+1 because N(−x'−i)=N(conj(x')−i). At a point with t away from all six boundary values, a nonzero finite-field square suffices and is necessary. At reductions t=±1 the value is 1. At t=0 its value is 1/2, and at t=−i it is 2. In the disk of infinity x is a formal parameter to order −2 with leading coefficient 1 in the parameter −x/y. Consequently adjoining the square root of the norm in that disk asks whether 2 is a residue. Finally, at t=i the map t is étale since the cubic value is nonzero, hence t−i can assume every sufficiently small value in L. A unit of norm 2 exists in the quadratic residue extension; scaling by a sufficiently high power of p gives the required local square. Finite residue-square units lift since p is odd. This accounts for all six boundary disks and shows the finite calculation is exact.

In inert.cpp, enumerate the finite curve and its rational subgroup R=E(F_p), form B=2R+[i]2R and partition G by translations of B. For each point evaluate its norm and apply the preceding six cases. This gives the exact counts in inert.out; in particular (p=19,23,31) all admit affine nonboundary witnesses in every coset. Formal group lifting handles the local passage from these group operations to E(L).

For every inert p≥43 there is a uniform argument. Fix W in G, and choose a nonzero a in F_(p²) whose quadratic character is (2/p). On E over F_(p²), take the smooth double cover

    Y²=a(t(W+[4]P)−i).

The two points with t=i are simple zeros; the pole at infinity has order two. Translation and the étale degree-16 multiplication by 4 give 32 simple geometric branch points. The cover is geometrically connected, and Riemann–Hurwitz gives genus 17. Its rational points over F_(p²) number at least p²+1−34p by Hasse–Weil. The map to the t-line has degree 2·16·2=64, so at most 384 geometric points lie above the six excluded values. At 43 the lower bound is 388 and it increases thereafter. A remaining point satisfies χ_(p²)(t−i)=(2/p), which is precisely χ_p(N(t−i)/2)=1 since χ_(p²)(u)=χ_p(N(u)). This provides a nonboundary witness in every W+4G. For each Z in G, 2Z=(Z+conj(Z))+(Z−conj(Z)) lies in R+[i]R, so 4G⊂2R+[i]2R. This proves the theorem.

## The marked shift and its descent character

The v24 shifted-coset implication writes W=W₀+R+[i]S with rational R,S and with W₀=(i k²,(i−1)ρ k²), k=u+v, v²−u²=n, u²+v²=ρ². After the scaling above and division of k and ρ by c the seed equations become

    2ρ²=k²+1/k².

At a good inert p, a positive valuation of k forces reduction of W₀ to (0,0), and a negative valuation forces infinity. Either polar alternative requires 2 to be a square in the residue field F_p, and if it is, both alternatives occur by choosing k sufficiently small or large and using Hensel. When k is a unit, all residue seeds occur by the displayed equation, and ρ is a unit since k⁴=−1 has no solution. Thus the enumeration includes every possible global seed, as well as describing the local seeds themselves.

Represent the two classical root characters on R or S by bits a=[x], b=[x−s] at p, using the derivative at a two-torsion root and 1 at infinity as usual. Here the brackets are the quadratic character of the p-adic squareclass's unit part. At good odd p constancy on reduction disks and the rational full two-torsion identify the four classes modulo doubles with all four ordered bit pairs. Equivalently this follows from the usual x−root characters of the full two-descent and the formal divisibility just used; the direct enumeration also verifies that all four distinct pairs occur. Index a row (or column) by 2a+b=0,1,2,3. Put bit j in row r if taking S of class j, R of class r, and the indicated seed leads to a locally admissible coset. At p=7 all four seed reductions give precisely the same rows. When s=+1 the four row masks are (9,6,6,9), and when s=−1 they are (5,10,5,10). Thus Q=R+S must have a(Q)+b(Q)=0 in the first case, and b(Q)=0 in the second. The rows for p=3,11 are independently computed by the same program.

The global normalization in the signed gluing note differs from Q by εT_n and possibly T₀. At 7 the pairs for T_n and T₀ are ([n/7],0) and (1,1+[n/7]) because 2 is a square and −1 is a nonsquare modulo 7. In either sign branch the new test is invariant under both translations. The normalized bits of d₂ and d₁d₂ are precisely h_7·β and h_7·γ, which proves the claimed compatibility and contrasts with the ε shift at 3 and 11.

The test addresses the specific local image modulo rational and CM double shifts. It places no conclusion on the topological closures of the global Mordell–Weil groups at p, on simultaneous constraints at split primes, or on the existence of a single global point satisfying all local tests.
