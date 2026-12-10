# An explicit specialization of the proposed all-fields Mordell bound

In this note only, assume the following precise height hypothesis. If an absolutely irreducible affine plane equation of total degree at most δ over Q has geometric genus at least two and the ordinary logarithmic height of each coefficient is at most H, then each affine rational solution (t,s) satisfies

    h(t) ≤ δ^(2^420) (1+H).

This is the [F:Q]=1 specialization of item 16(c) of the Waterloo account cited in source_audit.md. No such explicit height bound is assumed unconditionally.

Write a four-distance point as (x,y)=r(a,b), with rational r>0 and a²+b²=1. Use coprime common-denominator data (a,b)=(A/D,B/D), D>0. The three remaining squared distances, in the order (1,0),(0,1),(1,1), are

    q1(t)=t²−2a t+1,    q2(t)=t²−2b t+1,
    q3(t)=t²−2(a+b)t+2

at t=r. By the edge exclusions, a and b are both nonzero. Thus |a|,|b|<1. Also |a+b|<√2 since equality would require rational a=b with a²=1/2. Every quadratic has two distinct nonreal roots. The first two have roots of modulus 1, the last of modulus √2. The first two are mutually coprime since a≠b and their difference is a nonzero multiple of t. Hence

    F(T) = D ⋅ (D q1(T))(D q2(T))(D q3(T))

is squarefree of degree 6 over Q. Its curve S²=F(T) is absolutely irreducible; the smooth model has six geometric branch points on the T-line and genus two. Taking S=D² times the product of the three rational distances gives an affine rational point at T=r. The coefficient l1 norms of Dq1,Dq2,Dq3 are at most 4D,4D,6D, respectively, since 3+2√2<6. The largest coefficient of F has absolute value at most 96D⁴. The hypothesis gives

    h(r) ≤ 6^(2^420) (1+log(96D⁴)),
    h([1:x:y]) ≤ h(r)+log D.

The last inequality follows by inserting integer homogeneous coordinates [vD:uA:uB] when r=u/v is reduced. The argument applies separately after translation and rotation at each corner, giving four bounds with the same constants. This provides an explicit finite exhaustive procedure when at least one reduced direction denominator is bounded, without a separate exceptional-locus calculation. It supplies no upper bound on the four direction denominators.

check_direction_height.py independently constructs these covers and computes degrees, exact coefficient bounds, discriminants' nonvanishing and symbolic cover identities for named directions.
