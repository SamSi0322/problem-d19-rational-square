# A ray modulus of norm nine for the D19 descent

Research supplement to the v24.0.0 monograph and the December 9 scale-descent packet. No physical four-distance point or proof of its nonexistence was obtained. research.pdf and research.tex give the main result. The directory proofs and exact tests provide the details for the accompanying results.

| Directory | Contents |
|---|---|
| ternary | Exact cubic Selmer character space at a modulus of norm 9, its ordinary class group subspace, and a 33-prime-ideal proof of the joint reduction bound for n=50161. A further principal-ideal identity includes inertia at 3. Four good-prime scale tests then suffice with the trace-digit condition. |
| reflection | Exact geometric and arithmetic generic ranks, rational descent of the two reflection Jacobians, both actual trace signs, and the converse for the symmetric quartic. |
| global | A mixed counterexample with distinct parameters to sufficiency of simultaneous rank jumps, an infinite same-trace family, and infinitely many genuinely marked kernels supported on primes 1 mod 8 passing simultaneous tests at any fixed finite set. |
| coupled | Infinitely many genuinely marked kernels excluded by contradictory rows at 3 and 7, and the simultaneous local square witnesses that limit fixed-modulus arguments in a different family. |
| brauer | Brauer and finite descent on the proper signed and marked surfaces, with precise scope for the adelic results. |
| conditional | Correction of the v24 triangle endomorphism ring, unconditional bounded-contact geometry, and results whose extra Bombieri–Lang or truncated Vojta assumptions are stated separately. |
| alternative | The unconditional restrictions on corner bearings of a hypothetical physical point. |

## Reproduction

Use Python 3 with SymPy, and PARI/GP. From the unpacked directory run `python3 verify_all.py`. The verifier runs each certificate in a fresh directory, rejects any nonempty stderr (GP can continue after an error), and compares raw stdout with the recorded output. SHA256SUMS records the delivered files. The compact ray witnesses are regenerated with deterministic GP random seed; the verified output does not require a GRH-certified class group. The optional triangle Magma source has no credited output. The designated bundle passed the size/hash checks on the Mac; its Linux-only runner returned exit 1 with empty stdout and stderr `run-linux: this direct runner requires Linux`. The separate connector returned HTTP 429. No Magma arithmetic or proprietary binaries are included. See the runtime provenance note for exact details.

The original v24 release and preceding supplement are used for their marked covering, the exact local logarithm law and the whole-plane reduction. The prior supplement is in the sibling repository directory research/2026-12-09-scale-descent. Run `tectonic research.tex` to typeset the main manuscript. The .tex patches in subdirectories are formatted for insertion in the existing papers. In the repository the narrow endomorphism correction was also applied to the actual monograph source on the research branch.

## Audit and unresolved question

The norm-nine theorem determines the compatible ray space, and the simultaneous reduction certificate bounds just a projection of this space. Large Selmer groups or unramified cubic extensions may occur. The two trace directions admit simultaneous rank jumps. Even a proof of non-density on the physical surface would allow isolated points. None of these arguments excludes a square scale on every admissible kernel. The local witnesses in statements quantified over places may vary with the place, except where a single global point is explicitly constructed to work on a prescribed finite set. The conditional height arguments have the exceptional sets and field-of-definition hypotheses specified in their notes.

Prior literature includes Schaefer–Stoll (elliptic descent), De–Majumdar–Mondal (relative class groups and CM twists), and Corvaja–Turchet–Zannier (general type for the four-point problem). The packet makes no historical-priority claim for those connections.

An adversarial check of a different publicly posted April 2026 proof is in alternative/alignment_check.md. Two explicit right triangles with common leg 24 refute the inference used to force a median. This example tests that one inference.

Independent substitutions checked both trace signs on 400 exact scales, with four torsion translates for each of 25 ordered pairs at each of four kernels. This finite check supplements the general argument in trace_scale.md. The diagonal of the symmetric quartic is impossible because both scales have class [2]. Neither the general rank conditions nor the local tests decide the off-diagonal locus.

For the proper mixed surface X_n at every admissible n>1, the Brauer notes show that twice every Brauer class lies in the sum of the algebraic ambient pullbacks and the pullbacks from the signed surface. The factor two leaves room for a nonzero obstruction. In the simultaneous adelic statements the level is fixed first, and the marked kernels may depend on it.

The note alternative/scale_prime_support.md gives a further necessary condition directly on the two rational parameters. In lowest terms let P/Q=a(1−b²)/(b(1−a²)). Every odd prime dividing P−Q or P+Q must split in Q(√2), even if it occurs to an even exponent. Its proof includes the local intersection cases at the common cusps.

One geometric limitation follows immediately from the computed geometric fundamental group of the smooth proper mixed surface, which is abelian. There is no nonconstant rational map from this surface to a fixed smooth projective curve of genus at least two. Resolve the rational map and take its Stein factorization. Blowups at points preserve the fundamental group; the connected-fiber morphism surjects on the fundamental group of the intermediate curve, whose genus is at least two by Riemann–Hurwitz. This would give a nonabelian quotient of an abelian group. Fibers over an elliptic base or curves on a ramified cover are still available.

The two signs in the trace formula can be distinguished before any search. For rational marked pairs the dyadic place always rejects one of them; reflection/dyadic_sign.md gives the exact criterion, including the local pair of valuations (2,3) which cannot occur for two global marked traces on the same kernel.

## Compatibility of the sign at two different primes

The uniquely viable sign at 2 must also be the uniquely viable sign at 3. In fact c=ρ_Mρ_N/n is a unit at both places. Write χ₄ for the character of odd units modulo 4 and χ₃ for the quadratic character modulo 3. Every physical ordered trace pair must satisfy χ₄(c)=χ₃(c). For the ternary assertion, each marked triangle has 3-integral legs (equal negative valuations would make the sum of their squares nonsquare), of which precisely one is divisible by 3. Its hypotenuse ρ is a unit. Both traces have the same choice of divisible leg by k²−h²=n. Write e_i for this leg divided by ρ_i. The product (1+k_M/ρ_M)(1+k_N/ρ_N) is a ternary square: when k is divisible by 3 both factors are 1 modulo 3; otherwise one may choose the sign of each k/ρ to be 1 modulo 3, since (1+k/ρ)(1−k/ρ) is itself a square, and each chosen factor is then 2 modulo 3. Put B=±1/c with B≡1 modulo 3. Of the two normalized numerators 1+B and 1−B, the former is a nonsquare unit. Since B²=(1−2e₁²)(1−2e₂²), the latter has squareclass [e₁²+e₂²−2e₁²e₂²]. It is square precisely when the valuations of e₁,e₂ differ. The only viable numerator sign at 3 is consequently −χ₃(c), as asserted. The analogous unique viable sign at 2 is proved in reflection/dyadic_sign.md. The two place-specific depth tests alone do not compare these signs.

The sign equality says c≡1 or 11 modulo 12. In the exact example reflection/cross_sign.gp at n=161 the marked hypotenuses are 30255268049/2121059071 and 60689/2369. Their c is 7 modulo 12. The positive numerator passes at 2, the negative numerator passes at 3, and neither passes at both. This shows directly that testing for the existence of a possibly different sign at each place loses an actual obstruction.
