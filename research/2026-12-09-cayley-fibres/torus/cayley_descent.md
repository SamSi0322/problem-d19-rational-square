# A genus-nine pencil and a uniform elliptic two-descent

Write F(a,b,s)=2s⁴−(1+a²)(1+b²)s²+a²(1−b²)²+b²(1−a²)². The previously established trace-scale criterion identifies D19 with a rational zero in 0<a,b<√2−1 (s can have either sign). Here we give a necessary global descent that applies to all nondegenerate parameters. The final implication from these conditions to a uniform contradiction stays open.

## The pencil

For s a b nonzero put z=s²/(ab), g=a/b+b/a, h=ab+1/(ab), w=g−z, A=z−2, B=z+2, t=B/A. Dividing F by a²b² gives 2z²−z(g+h)+gh−4=0, equivalently (g−z)(h−z)=−AB. Assume z≠0,±2. Write w'=−AB/w. The regular affine part of the fibre C_z is given by requiring each of
$$
 (w+A)/z,\quad (w+B)/z,\quad B(w-A)/(zw),\quad A(w-B)/(zw)
$$
to be a square, with specified square roots. The last two radicands correspond, respectively, to (h+2)/z and (h−2)/z. This cover retains the original scale. Indeed T=a/s and U=s/z give a/b=zT², ab=zU². The radicals (g±2)/z are (T±1/(zT))²; the same expressions with U give (h±2)/z. Conversely half the sum of the chosen roots of (g±2)/z returns a nonzero T, since their squares differ by 4/z. The corresponding sum returns U. Then s=zU, a=zUT, b=U/T recover the original equations, including the squareclass defining z. Thus interchanging T,U, equivalently b↦1/b, induces the involution w↦w'. The degenerate z=±2 would force g or h to equal ±2 and hence a=±b or ab=±1. In the physical interval only a=b is possible; z=2 would then require s²=2a², impossible for nonzero rational a. At z=−2 the scale identity would give s²<0.

Over any field of characteristic zero, the squareclasses of the first two radicands have branch set {-A,−B,∞}, those of the last two have {A,B,0}. The two branch triples are disjoint and each pair of radicals is independent over the algebraic closure of constants. Hence the smooth projective completion C_z is geometrically connected, has degree 16 over the w-line, and has six branch values of inertia order two. Riemann–Hurwitz gives 2g−2=−32+6·8=16, so g=9. When z²−4 is nonsquare in Q there are no rational points over w=0,∞. At such a point one of g,h equals z, and the product of its two finite square roots yields z²−4 square. When w=−A,−B,A,B one of the other coordinate g,h equals 2z+2 or 2z−2, giving a required radical whose square is 2. More explicitly w=−A gives h=z+B and (h−2)/z=2, w=−B gives h=z+A and (h+2)/z=2; w=A,B reduce to these by the involution. Thus these four branch fibres have no rational point for any rational z.

## Elliptic factors

Put L_t:Y²=X(X+1)(X−t); M_t:Y²=X(X−D)(X−Dr), where D=t(1+t) and r=(1+t)/2; J_t the quadratic twist by −t of y²=x(x−1)(x−k²), k=(t+1)/(t−1); and E_d:Y²=X³−d²X. Then over Q,
$$
\operatorname{Jac}(C_z)\sim E_{AB}^2\times L_t\times L_{1/t}\times M_t^2\times M_{1/t}^2\times J_t .
$$
Here is the quotient calculation. Label the first two radicals f₁,f₂ and their product f₃, and the second pair g₁,g₂ and their product g₃, using the displayed order. Every nontrivial character of the degree-16 elementary abelian group selects either one of the six fᵢ,gⱼ, or one of the nine products fᵢgⱼ. Each individual character in the first list has two branch values, hence genus zero. Each character in the second list has four branch values and genus one. The independent character summands of holomorphic differentials exhaust dimension nine; pulling back the nine Jacobians gives the isogeny. Modulo squares the six quantities needed are
$$
 f_1=(w+A)/z, f_2=(w+B)/z, f_3=(w+A)(w+B),
 g_1=Bw(w-A)/z, g_2=Aw(w-B)/z, g_3=AB(w-A)(w-B).
$$
The characters (11),(22) give X³−(AB)²X via X=Bw and X=Aw. For (12), X=w/A gives L_t; (21) exchanges A,B. For (13), u=(w+A)/(2A) has branch values 0,1,r,∞ and gives the twist D of y²=u(u−1)(u−r). In Weierstrass coordinates X=Du. Indeed f₁g₃=(AB/z)(2A)³ u(u−1)(u−r), and its constant divided by D is (2A³/z)². For (23), interchange A,B to get M_{1/t}. Exchanging w and w' permutes the two triples (with a reversal of the first two labels), giving the two further copies. Finally (33) gives t(x²−1)(x²−t²) square for x=w/A. Put u=(x−1)(t+1)/((x+1)(t−1)); direct division gives u(u−1)(u−k²)/((x²−1)(x²−t²))=−4k²/((t−1)²(x+1)⁴). This yields J_t.

## A parameter-only necessary Kummer class

On M_t take the full two-descent Kummer map δ(P)=([X],[X−D]) for a regular point, with values in (Q*/Q*²)². At a two-torsion root one replaces its zero factor by the product of the other two differences. These are the standard coordinate functions with divisors twice (T)−(O); the full two-descent theorem makes their pair an injective homomorphism from M_t(Q)/2M_t(Q).

At any regular C_z point, the projection to M_t has
$$
 \delta(P)=([t],[Aw]).
$$
Indeed (w+A)/z and B(w−A)/(zw) are squares, and X=D(w+A)/(2A), X−D=D(w−A)/(2A). Substitution of z/A=(1+t)/2 gives the two classes shown. The projection of its involution has δ(P')=([t],[Aw']). The group law now forces
$$
 ([1],[-t])=\delta(P'-P)\quad\hbox{on } M_t.
$$
The same argument with A,B exchanged forces ([1],[-1/t]) on M_{1/t}, with the same squareclass. The calculation works over every completion of Q. A point at a branch value over a completion can be displaced to a nonbranch point by smoothness, since local points on a smooth curve over R or Q_p have open analytic disks. This is a necessary test uniform over all rational z≠0,±2 and independent of auxiliary choices.

## A high-rank Hasse counterexample

At z=7225/948 one has t=9121/5329 and sf(AB)=9121. The marking data are (ρ,u,v)=(7369,2040,7081)/71, with v²−u²=9121 and u²+v²=ρ². The independent all-place certificate supplied alongside this note proves C_z has local points everywhere. Nonetheless its rational locus is empty.

For M_{1/t} the exact rank bounds from the included PARI/GP ellrank replay are [1,1]. For t' = 1/t in the M model, take the three torsion roots and the rational point
$$
 V=(8356331709738169369/6801911221023632196,
79748640359452082748284123/185748455347387908483589704).
$$
Their full Kummer span has exactly 8 elements, using signed squarefree integers as class representatives. They are
$$
 (1,-18242),(1,1),(2,-237),(2,4323354),(9121,-2),(9121,9121),
 (18242,-2161677),(18242,474).
$$
The Mordell–Weil quotient has size 2^(rank+2)=8 (the rational two-torsion has order four, independently of higher torsion). Hence this span is the entire global image. It omits (1,−9121), as required for the involution. The preceding boundary argument applies because AB has nontrivial squareclass 9121. Consequently C_z(Q) is empty including the projective boundary. By the everywhere local result its required class is in the full 2-Selmer group of M_{1/t}. By the two-descent exact sequence its image is a specified nonzero element of Sha(M_{1/t})[2]. No conjectural identification of analytic and algebraic ranks enters this conclusion.

The six factors E_{9121}, L_t,L_{1/t},M_t,M_{1/t},J_t have algebraic rank lower bounds respectively 2,1,1,2,1,1. With the multiplicities above, the Jacobian has rank at least 13. Thus a rank-zero quotient is not available at this everywhere locally soluble fibre. All these lower bounds have rational infinite-order witnesses in witnesses.gp. For each rank-two assertion, two witnesses together with rational torsion span 16 classes modulo doubling, proving independence. For each rank-one lower bound the certificate verifies the supplied point has infinite order. The only upper bound needed to prove the high-rank Hasse failure is rank at most one on M_{1/t}, obtained by algebraic descent.

## Limitation of the necessary class

For any t with (1+t²)/2=q², the point (t²,t²q) on M_t has δ=(1,−t). The same applies at 1/t with q/t. This follows immediately from X−D=−t and X−Dr=−t(1+t²)/2. In the z variable this locus is z²+4 square. For example t=103/7, z=55/24 satisfies the 3-normalization v₃(z)<0 and lies over the marked squareclass 721, as 103²+7²=2·73². The separate all-place certificate at z=20449/3480 supplies an example where the necessary simultaneous pair of global classes and all local C_z tests coexist. A common rational w on the full four-square cover remains to be settled uniformly.
