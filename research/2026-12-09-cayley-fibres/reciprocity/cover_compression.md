# Uniform support and local squareclasses for the unramified double cover

Let z>2, k=2/z, A=z−2, B=z+2, and let n be the positive squarefree representative of AB. Suppose n is odd and greater than 1. The four functions required to be squares are

    (w+A)/z, (w+B)/z, B(w−A)/(zw), A(w−B)/(zw).

With u=w/z they are 1+u±k and 1−(1−k²)/u±k. Assume a nonbranch rational point exists and set d=[u]. The same conclusions below apply to a rational class d whose five-radical twist has local points everywhere; a boundary point at any given place can be perturbed into the regular open by smoothness. Write z=P/Q in lowest terms, P,Q positive. Every prime occurring in P has even exponent. The complete necessary support bound, in a chart with v₃(z)<0 and v₃(u)>0, is

    d = (−1)^s 2^j product_{p|n} p^e_p,    j=[v₂(z)>0].

Moreover s is uniquely determined by (d/3)=−1, with d the signed squarefree representative. There are at most 2^omega(n) classes to examine, irrespective of the numerator, denominator, and square divisors of P±2Q.

**Numerator of z.** At odd p|P put m=v_p(k)<0. If m is odd, for g±k both to be squares one needs v_p(g)<m: when v_p(g)>=m at least one of the residues divided by p^m is a unit. Both g=1+u and h=1−(1−k²)/u must strictly dominate k. This is impossible because then (g−1)(h−1)=k²−1 would have valuation less than 2m. At p=2, v₂(z)=1 is impossible. In that case k is odd; for u even, the even pair 1+u±k contains a term of valuation 1; for u odd the two odd terms differ by 2k, preventing both from being squares; for u nonintegral, 1−(1−k²)/u is odd and its even pair with ±k has a term of valuation 1. If v₂(z) is odd and greater than 1 then m<0 is even. For g±k square, equality v₂(g)=m forces one valuation m+1 odd, while v₂(g)>m gives odd normalized units whose difference has valuation 1, incompatible with both being squares. Again both g,h must strictly dominate k, impossible.

**Odd numerator primes have a unique squareclass.** For p|P, at v_p(w)<0 the two last functions give the local classes of 2/z and −2/z, and the first force [w]=[z]; at v_p(w)>0 the first two give [±2/z]=1 and the last give [zw]=1. Thus in either case −1 is square, [z]=[2] and [w]=[2]. If w is a unit reducing away from ±2, divide the third function by the second and the fourth by the first: their leading residues are 2/w and −2/w, so again −1 is square and [w]=[2]. At w=±2 modulo p one has [w]=[±2] and the noncancelling first or second function has class [±1/z], hence that [±1]=[z]. Altogether

    [d]_p = [2z]_p  for p=1 mod 4,    and   [d]_p=[2]_p  for p=3 mod 4.

All these classes have even valuation.

**Odd denominator primes.** For p|Q one has v_p(k)>0. When v_p(u)<0 the first two functions have class [u]. When v_p(u)>0 the last two have class [−1/u]. Thus v_p(u) is even, and if v_p(u)>0 then [d]_p=[−1]. This gives the stated sign at p=3 in the normalized chart. At all odd primes outside 2PQAB the same leading-term argument using nonzero units shows v_p(u) even.

**Odd branch primes.** At p|A, z is a unit, B/z=2 modulo p. If v_p(w)≤0, (w+A)/z forces [w]=[z]. If v_p(w)>0, A(w−B)/(zw) forces [w]=[−AB/z]. At p|B interchange A and B. Hence

    [d]_p is either 1 or [−n]_p  at every odd branch prime.

In particular the even-order branch primes do not enlarge the support.

**Dyadic parity.** If v₂(z)≤0 then v₂(k)>0 and v₂(1−k²)=0. For v₂(u)<0 the first two functions have valuation v₂(u); for v₂(u)>0 the last two have valuation −v₂(u). Hence v₂(u) is even. If v₂(z)>0 it must be even, and m=v₂(k)=1−v₂(z) is a negative odd number. When v₂(u)>m the first two functions have valuation m; when v₂(u)<m the last two have valuation m. Thus v₂(u)=m exactly and its parity is odd. This completes the support bound.

**Explicit linear equations over F₂.** At p|n, all such p split 2 for a marked kernel. For a candidate d set m=product_{q|n}q^e_q. Because v_p(n) is odd, the branch-prime dichotomy determines the one permissible class depending on e_p: it is 1 if e_p=0 and −n if e_p=1. The single Legendre equation is equivalently

    ((−1)/p)^(s+e_p)  product_{q|n,q≠p}(q/p)^(e_q+e_p) = 1.

At odd p|P, put h=v_p(P), Q fixed, and recall that P is a square. For p=1 mod 4 the row is (d/p)=(2Q/p), and for p=3 mod 4 it is (d/p)=(2/p); both symbols on d are units since p does not divide it. At odd branch primes of even valuation, [d]=1 or [−n] so if −n is a local square then d must be a local square. At all odd p outside n the quaternion (d,n) is unramified and trivial because both entries have even valuation; at n the two possibilities give (d,n)=1 since (−n,n)=1. At infinity n>0, so Hilbert reciprocity gives triviality at 2 as well. Thus d is a norm from Q(sqrt(n)). The explicit rows generally contain more information than this single quaternion identity.
