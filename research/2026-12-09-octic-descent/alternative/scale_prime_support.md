# Prime support of the ratio of the two trace slopes

Suppose that rational \(a,b,s\) satisfy the two-trace scale equation
\[
 F(a,b,s)=2s^4-(1+a^2)(1+b^2)s^2+a^2(1-b^2)^2+b^2(1-a^2)^2=0,
 \qquad 0<a,b<\sqrt{2}-1.
\]
Here \(a\ne b\), since
\[
 F(a,a,s)=(s^2-2a^2)(2s^2-(1-a^2)^2)
\]
has no rational root in this interval. Write, in lowest positive terms,
\[
 U=\frac{a(1-b^2)}{b(1-a^2)}=\frac{P}{Q}.
\]

**Theorem.** Every odd prime divisor of either nonzero integer \(P-Q\) or \(P+Q\) is congruent to 1 or 7 modulo 8. This includes primes of even valuation.

**Proof.** Let \(p\equiv3,5\bmod8\), so 2 is a nonsquare in its residue field. Set
\[
 T=\frac{U-1}{U+1}=\frac{(a-b)(1+ab)}{(a+b)(1-ab)} .
\]
We prove \(v_p(T)=0\). Each of the following rational changes preserves the equation, with the indicated new scale. Interchanging \(a\) and \(b\) is also allowed:
\[
 (a,b,s)\longmapsto(a,-b,s),\quad
 (1/a,b,s/a),\quad
 \left(\frac{1-a}{1+a},\frac{1-b}{1+b},
                  \frac{2s}{(1+a)(1+b)}\right).
\]
The first two changes send \(T\) to \(1/T\), and the last sends \(T\) to \(-T\). Interchanging \(a\) and \(b\) also negates \(T\). Thus the assertion that \(T\) is a unit is preserved. All parameters before the last change stay away from the rational values \(0,\pm1,\infty\), since the original pair avoids them; likewise \(T\) stays nonzero and finite.

Use inversions to make both coordinates integral at \(p\). The leading coefficient 2 in the quartic equation for \(s\) is a unit, so \(s\in\mathbb Z_p\). If all four factors of \(T\) are units, there is nothing to prove. Otherwise the reductions of \(a\) and \(b\) agree after negating or inverting one coordinate as needed. If the relevant vanishing factor is \(1\pm ab\), both coordinates are units, so this inversion preserves integrality. Write \(c\) for their common residue. If \(c\notin\{0,1,-1\}\), reducing the diagonal factorization gives \(s^2=2c^2\) or \(2s^2=(1-c^2)^2\), both impossible. If \(c=-1\), negate both coordinates to move it to 1. For \(c=1\) the simultaneous fractional change moves both residues to zero with unit denominators.

It remains to consider \(a,b\in p\mathbb Z_p\). The scale equation modulo \(p\) gives \(s^2(2s^2-1)=0\), so \(s\in p\mathbb Z_p\). Since \(1\pm ab\) are units, we need \(v_p(a-b)=v_p(a+b)\). Unequal valuations of \(a\) and \(b\) give this immediately. If their common valuation is \(k>0\) and the valuations of their sum and difference differ, then \(a/p^k\equiv\pm b/p^k\ne0\bmod p\). But
\[
 s^2\big((1+a^2)(1+b^2)-2s^2\big)
       =a^2(1-b^2)^2+b^2(1-a^2)^2 .
\]
The factor multiplying \(s^2\) is 1 modulo \(p\). Dividing the right side by \(p^{2k}\) leaves twice a nonzero square modulo \(p\). Its valuation is \(2k\), forcing \(v_p(s)=k\) and then a contradiction on reduction. This proves the unit assertion in every chart. Finally \(T=(P-Q)/(P+Q)\), and coprimality of \(P\) and \(Q\) implies \(\gcd(P-Q,P+Q)\mid2\). Thus an odd inert prime divides neither integer. The ranges make \(P=Q\) equivalent to \(a=b\), already excluded.

The restriction applies to every pair representing a four-corner solution by the two-trace equivalence. It does not determine whether such a pair exists. The companion exact symbolic check verifies the identities and coordinate changes used in the proof.
