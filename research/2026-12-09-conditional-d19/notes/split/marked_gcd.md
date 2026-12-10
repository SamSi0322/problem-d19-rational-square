# Three integer gcds identify each defective distance

Use the anchored product assumptions, notation and proof of the synchronization theorem in ../effective/synchronization_defect.md. Assume the primitive denominator L is even. Without factoring n or the three squared norms, define

    a = gcd(n, 2X−L),     b = gcd(n, 2Y−L),     c = gcd(n, T+L²).

Then a,b,c are pairwise coprime. The three individual positive squarefree parts of the integer squared distances at A,B,D are respectively ab, ac, bc. Moreover gcd(n,T)·abc=n. Hence at a rational point of the anchored product locus the entire individual failure at each corner is recoverable from the single squareclass n and three gcds. In particular n divides T precisely when all three gcds are one. This is independent of a choice of a prime over a split prime.

Proof. If p divides the odd squarefree n, then p does not divide L. In the matched case (including every inert p) the point reduces to an actual corner. Then 2X−L and 2Y−L reduce to ±L, while T+L² reduces to L², so none of the three gcds contains p. In the mismatched case fix one of the primes over p and write i for the corresponding square root of −1; in the residue field let x=X/L, y=Y/L. Only three unordered pairs of corners are possible since C has square norm. The residues of (x,y) in the three cases are:

| pair | x | y | T/L² |
| --- | --- | --- | --- |
| A,B | 1/2 | ±i/2 | (−1±i)/2 |
| A,D | ±i/2 | 1/2 | (−1±i)/2 |
| B,D | (1±i)/2 | (1±i)/2 with identical sign | −1 |

Indeed z=x+iy specializes to one of the pair and its conjugate variable to the conjugate of the other. The sign in the T column need not be identified with the one in the coordinate column. Since i is neither 0 nor ±1 at an odd prime, exactly one of 2x−1, 2y−1, T/L²+1 vanishes and the table identifies the pair. A mismatched prime contributes to exactly the two endpoint squarefree parts by the valuation proof. Multiplication over p gives the result.

The audit script checks these three identities for both roots of −1 and every allowed ordered corner pair at every split prime below 1000, followed by integer evaluations on distinct nonvertex quotient examples whose missing pairs need not be the same. Positive squarefree parts and primitive denominators are required. The test makes no assertion of a four-distance point.
