# Exact mixed-shift square-scale obstruction at all good split primes

Let p be an odd prime congruent to 1 modulo 4 and not dividing the positive odd squarefree kernel n. Write E for y²=x³−n²x, A=E(F_p), and choose a root iota²=−1 in F_p. At the two places of Q(i) above p, a Gaussian point has reductions (U,V) in A². The scale to test for being a square in Q_p is

    (x(U)/n−iota) (x(V)/n+iota) / 2.

In this formula for the exact local equation, lift U and V to p-adic points and lift iota to a square root of −1. A locally variable mixed shift R+[i]S with R,S rational over Q_p acts on the two coordinates through (R+I S,R−I S), where I(x,y)=(−x,iota y). Prescribing R and S modulo their doubles makes the allowed reduction a coset of

    2H = {(2R+2IS,2R−2IS): R,S in A}.

We test whether such a coset contains any local lifts with nonzero finite square scale. All statements concern the local mixed group. The reduction of the global Mordell–Weil group can be smaller.

**Theorem.** For every good split prime, every coset passes except for the following rows. An absent twist or prime has no exclusions. The script gives explicit representatives for each excluded coset.

| p | (n/p) | Number of cosets | Number excluded |
|---|---:|---:|---:|
| 5 | +1 | 32 | 6 |
| 5 | −1 | 16 | 10 |
| 13 | +1 | 32 | 6 |
| 17 | +1 | 64 | 6 |
| 37 | +1 | 32 | 2 |
| 41 | +1 | 64 | 2 |

**Proof.** The formal reduction kernel E_1(Q_p) is uniquely divisible by two and by four, by the formal group law at a good odd prime. Since the mixed-shift matrix is invertible after inverting two, both formal directions vary independently even with the two mod-doubles classes prescribed. Explicitly a pair of formal increments (a,b) is obtained with increments (a+b)/4 and I^{-1}(a−b)/4 in R,S for the doubled mixed action. The usual smooth model reduction map is onto. It is therefore enough to determine exactly the possible local unit-square signs in a pair of residue disks.

For x finite and x/n unequal to the selected ±iota, the local character of x/n∓iota is fixed and its valuation is zero. At the selected zero, y is nonzero since (niota)³−n²(niota)=−2n³iota. Thus x−n iota is a local coordinate and both unit characters (of elements with even valuation) are attainable, for example by prescribing x−n iota of valuation two. The same holds for the opposite sign. At infinity, x has even pole order and leading coefficient one in the parameter −x/y, so the local squareclass of x/n∓iota is n. These rules are necessary and sufficient for the product: in particular no excluded case can be rescued by two odd valuations since odd valuations can occur only at one of the selected zeros, where both signs of even-valuation values already occur. Avoiding finitely many exceptional affine coordinates costs nothing within a nonempty p-adic residue disk.

The subgroup 2H contains 4A × 4A. Its image in (A/4A)² is the diagonal copy of 2A/4A, since 2R+2IS and 2R−2IS are congruent modulo 4A, and (2R,2R) lies in the image. In the direct enumeration compute the attainable characters in each 4A coset, translate both indices by the same element of 2A/4A, and test the two signs with the character of 2. Multiplying n by a square of a unit rescales x by that square and preserves x/n. The program split_cosets.py uses both squareclass representatives for all 93 split primes up to 1156. Its 5840 cosets leave precisely the 32 exceptions displayed above.

For p>1156 the result follows without computation. For a residue representative T and chosen sign s in F_p^*, the smooth projective model of

    v²=s(x(T+[4]P)/n−iota)

is a geometrically connected double cover of E with exactly 32 simple geometric branch points. Indeed x/n−iota has two simple geometric zeros and even pole order, and [4] is étale of degree 16. Riemann–Hurwitz gives genus 17. The Hasse–Weil lower bound p+1−34√p is positive. A rational point away from the zeros and poles realizes the desired character in T+4A. A rational branch point realizes either character by the residue-disk argument. A rational point above a pole requires s/n to be square, as the leading coefficient differs from s/n only by the square of a nonzero coordinate-change scalar. This realizes the needed sign near the pole as well, with [4] an isomorphism on formal neighborhoods. Thus either sign is possible in the first coordinate with the second chosen independently; the assertion follows.

**Marked seeds.** For the v24 marked quartic take k=u+v and h=k rho. Its projective equation is 2h²=k⁴+n². At a finite k the first component of the seed is U=(iota k²,(iota−1)hk) and its second is I U. At the two geometric points at infinity this map extends to U=O; these points have rational residue exactly when 2 is a square. The quartic has smooth good reduction here (the finite roots are simple in odd characteristic, and the two geometric points at infinity are smooth in coordinates 1/k and h/k²). Thus this enumeration includes, and lifts, every projective residue of a local seed, including k=0 and infinity when rational. Specializations to these boundary residues can be perturbed to nonzero finite k with the same residue for the images.

For R in E(F_p), let c(R)=2[x(R)/p]+[(x(R)−n)/p] in {0,1,2,3} using 0 for a square and 1 for a nonsquare. Use the derivative of the cubic at the relevant 2-torsion point and the squareclass 1 at infinity. This is the standard ordered pair of full 2-descent coordinates and its kernel is 2A. The second script independently enumerates all shifts and all seed images at the five exceptional primes. If only the two shift codes are prescribed and the seed can vary locally, it proves the following exact version:

- If p=5 and (n/5)=−1, every code pair is impossible.
- If p=5 or 13 and (n/p)=+1, the forbidden code pairs are (0,2),(1,3),(2,0),(3,1).
- Otherwise, every pair of codes can occur for some local marked seed. The complete list for individual seeds, whose restrictions can be stronger, appears in marked_split.out. Individual seeds yield forbidden mixed classes at 17, 37 and 41.

The four forbidden pairs say precisely that δ₂(R+S) square implies δ₁(R+S) square. In the notation of the signed Selmer note, Q=R+S is normalized by ε T_n and a multiple of T_0. At split p=5,13 with n square there, T_0 has Kummer coordinates (−1,−n), both local squares, and T_n has (n,2), with the second entry a nonsquare. Writing α=β+γ and h_p=([q/p]) indexed by the primes q|n gives

    h_p·(β+γ)=1 implies h_p·β=1+ε   in F_2.

This condition constrains joint Kummer images. By itself it yields no extra exclusion of kernels after projecting the formal independent β,γ conditions at 2,3,11: one may take γ=0 when ε=0 or β=0 when ε=1. This local completeness theorem neither describes the actual global Mordell–Weil image nor establishes a global point.

## All odd primes dividing the kernel

**Proposition.** Suppose p divides n and all prime factors of n are ±1 modulo 8. At p the marked square-scale condition holds for every mixed shift W=B+R+[i]S where the expression is defined and nonzero, with R,S in E(Q_p). In particular the exceptional good-prime list above requires no analog at odd ramified kernel primes. This assertion is about the final scale after the marked descent; it does not eliminate the kernel-prime tests in the preceding Gaussian label descent.

**Proof.** Let L=Q_p(i) at an inert p and let L=Q_p in each factor at a split p. In either case n has L-valuation one. Over the ramified quadratic extension L(sqrt(n)) use coordinates X=x/n, Y=y/(n sqrt(n)) on the good curve Y²=X³−X. The inertia generator sends an L-rational point to its negative in these coordinates and acts trivially on the residue field. Reduction is a homomorphism, so the image in the good special fiber is a 2-torsion point. The four possibilities are O, (0,0), (1,0), (−1,0).

At an inert kernel prime the selected factor X−i is a unit at the three finite residues. Its norm divided by 2 has residue 1/2 at 0 and 1 at ±1, all nonzero squares since (2/p)=+1. If the residue is O, one has v_L(x)<1. Then x²−n²=x²(1−n²/x²) is a square and the equation y²=x(x²−n²) shows that x is a square. Similarly 1−ni/x is a square. Thus X−i has squareclass 1/n in L, whose norm is the square 1/n². The factor 2 is a square in Q_p.

At a split kernel prime a marked seed has normalized abscissas ±iota k²/n, both of odd valuation for nonzero finite k, hence both reductions are O or both (0,0). Boundary seed values give the same matching reductions. The shifts R+IS and R−IS have equal 2-torsion reduction because negation on this reduction is the identity. Thus the two reductions of W match. If both are finite with X congruent to a in {0,1,−1}, the product of the selected factors divided by 2 has residue (a²+1)/2, a nonzero square. At two poles both factors have squareclass 1/n by the same pole calculation. Removing points where a rational function is undefined still leaves p-adic points in every mixed residue class, by formal variation.
