# An exact determinant formula for the irrational distances on the norm surface

This result is unconditional. In the order A=0, B=1, C=1+i, D=i let

    U_j=X+iY−Lc_j,      S_j=U_j·conj(U_j),     T=X²+Y²−L(X+Y),

where X,Y,L are integers, L>0 and gcd(X,Y,L)=1. Exclude the four corners, so S_j>0. The distances in the unit square are √S_j/L. Assume only that S_C and S_A S_B S_D are integer squares. Equivalently, the C distance and the product of the A,B,D distances are rational. These two conditions put the point on the norm quotient; the individual A,B,D distances are still at issue.

Define

    P=U_A U_B U_C U_D,         R=√(S_A S_B S_C S_D)>0.

Write sf(m) for the positive squarefree part of a positive integer. Compute n=sf(2(R+Re P)); if R+Re P=0 use n=sf(2(R−Re P)) instead. Write n_o=n/gcd(n,2). Then

    lcm(sf(S_A), sf(S_B), sf(S_D))
          = 2^[L odd] · n_o/gcd(n_o,T).                         (1)

The gcd is positive, including gcd(n_o,0)=n_o. For even L, n is odd and coprime to L. Consequently a point on the norm quotient has all four rational distances if and only if L is even and n divides T. In particular, for even L this is automatic if n has no prime factor that splits in Q(i), i.e. each odd prime divisor is 3 modulo 4. This is an exact sufficiency criterion. It does not construct a nondegenerate point satisfying it.

**Gaussian squareclass.** We have (P+R)²=2(R+Re P)P and (P−R)²=−2(R−Re P)P. Since −1 is a square in Q(i), P=n times a square in Q(i). Uniqueness of the positive squarefree n follows since a positive rational that is a square in Q(i) is already a square in Q. The identity for t=iU_A/U_C gives t³−t=(1−i)²P/U_C⁴, so n is the same squareclass as on the elliptic model.

**Odd primes dividing L.** For an odd inert p every S_j already has even p-adic valuation. Moreover if p|L, primitivity gives p∤U_j for every j, so p∤n. For split p|L take a Gaussian prime 𝔭 above p. At least one of the two conjugate primes sees U_A as a unit, by primitivity, and then sees all the U_j as units. Hence p∤n. At the other Gaussian prime, write k=v_𝔭(L). If v_𝔭(U_A)<k, all four valuations are equal. Otherwise they all equal k, with at most one larger: U_j/L differ by c_k−c_j, all units at odd primes. The valuation of P at this prime is even, since p∤n, hence in the latter case all four valuations have the same parity too. As S_C is square and the other conjugate sees units, they are all even. Thus no odd divisor of L appears in the left side of (1).

**Odd primes away from L.** An inert p contributes even valuations to every S_j. If it divides n then v_p(P) is odd, and the pairwise differences U_j−U_k=L(c_k−c_j) are p-adic units. Exactly one U_j is divisible by p, forcing (X,Y) to be that square vertex modulo p, so p|T.

Now let p split as 𝔭 times its conjugate and p∤2L. Each Gaussian prime divides at most one of the four U_j. If p∤n, the parity of v_𝔭(P) and of v_conj(𝔭)(P) is even, hence all four S_j have even p-adic valuation. If p|n then both valuations are odd. Write j and k for the labels carrying the odd valuations at 𝔭 and its conjugate. Exactly when j≠k the prime appears in sf(S_j) and sf(S_k), and nowhere else. The square S_C implies neither member of a mismatched pair can be C.

To identify j=k by one integer, reduce at 𝔭 and write z=(X+iY)/L and w=(X−iY)/L in the residue field. Then z=c_j and w=conj(c_k), and

    2T/L² = (2z−1−i) w − (1−i) z.

For each of the four c_j, the coefficient 2c_j−1−i has norm 2. The unique w killing the right side is conj(c_j), since each actual square vertex lies on the circumcircle T=0. The four corner values remain distinct modulo every odd Gaussian prime. Therefore p|T if and only if j=k. This proves the odd-prime part of (1), including the assertions about inert factors.

**The prime 2.** If L is even, primitivity and S_C square force X,Y to have opposite parity: if both were odd then S_C≡2 modulo 4. All S_j are then odd and the four U_j are congruent modulo (2) to the same one of 1,i. Hence P≡1 modulo (2). If n were even, in the Gaussian local ring at π=1+i, remove the square π² from n=2n_o, leaving the unit −i n_o. Because P is a π-unit and is n times a Gaussian square, P would be −i n_o times a local unit square. All local unit squares reduce to 1 modulo π²=(2), and n_o also reduces to 1, contradicting P≡1 mod (2). Thus n is odd. If L is odd, the four corners realize all four ordered coordinate parities. One of the four S_j is a sum of two odd squares and has 2-adic valuation exactly one; two are odd; the remaining valuation must be odd since the product of the four is a square. This forces a factor of 2 in the lcm, supported on two non-anchor labels. This completes the proof.

**Exact individual defects.** For even L, assign each p|n, p∤T to the unordered pair {j,k} of its mismatched labels. Form the three pairwise coprime products d_AB, d_AD, d_BD (an empty product is 1). Then

    sf(S_A)=d_AB d_AD,   sf(S_B)=d_AB d_BD,   sf(S_D)=d_AD d_BD,
    d_AB d_AD d_BD=n/gcd(n,T).

For odd L apply the same prescription to odd p|n and additionally assign 2 to the pair with odd 2-adic norm valuation. Equivalently, each d_jk is gcd(sf(S_j),sf(S_k)). In particular sf(S_A)sf(S_B)sf(S_D) is the square of the right side of (1). These are necessary and sufficient arithmetic data. for the individual missing distances.

**Exact examples.** At (57/200,22/25), the four distances are (37/40,11√17/40,29/40,3√17/40); n=561, T=−12375 and gcd(n,T)=33. Only d_BD=17 is nontrivial. This point is inside the square off the geometric exclusions. At (−8/25,−31/25) the distances are (√41/5,√82/5,13/5,8√2/5); n=41, T=2000, and the total defect is 82. Its kernel prime is 1 modulo 8, and the elliptic curve y²=x³−41²x has rank two as certified by PARI's ellrank, but the prime 41 is mismatched, and the odd L contributes the additional defect 2. The latter example does not claim all v24 admissibility conditions.

The executable check_synchronization_defect.py independently computes the integer factors in (1), the defect pairs in both examples, and checks admissible inputs of a small exact box, including T=0 and both squareclass charts. This finite validation is separate from the general proof.
