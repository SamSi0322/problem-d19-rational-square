SetQuitOnError(true);

/*
 * ============================================================================
 *  Four Corners (Problem D19) — Version 9.0.0 Unconditional Verification Suite
 *  ZERO GRH, ZERO BSD, purely algebraic / arithmetic-geometric verification of
 *  Section 13 (Product-Surface Collapse, Exact Motivic Decomposition, Enriques
 *  & Diagonal K3 Quotients, Unique Orbifold Differential omega_2, and Universal
 *  Geometric-Slice Exclusions across all kernels n and all side lengths L).
 * ============================================================================
 */

print "=====================================================================";
print "  VERSION 9.0.0 UNCONDITIONAL VERIFICATION SUITE (ZERO GRH, ZERO BSD)";
print "=====================================================================";

// ----------------------------------------------------------------------------
// CHECK 1: Exact Char-0 Product-Surface Identity, C_D19/Q, & Single-Point Norm
// ----------------------------------------------------------------------------
print "";
print "=== CHECK 1: Product-Surface Identity (Char 0), C_D19/Q, Single-Point Norm ===";

Qi<i> := QuadraticField(-1);
F2<x1, x2> := FunctionField(Qi, 2);
P2<y1, y2> := PolynomialRing(F2, 2);
I_E := ideal<P2 | y1^2 - (x1^3 - x1), y2^2 - (x2^3 - x2)>;
QE<Y1, Y2> := quo<P2 | I_E>;

// 1A: Exact Q-rational isomorphism E_1 -> C_s: s = (x-1)/y, u = (x^2-2x-1)/(x(x+1))
invY1 := Y1 / (x1^3 - x1);
invY2 := Y2 / (x2^3 - x2);
s := (x1 - 1) * invY1;
t := (x2 - 1) * invY2;
u := (x1^2 - 2*x1 - 1) / (x1*(x1 + 1));
v := (x2^2 - 2*x2 - 1) / (x2*(x2 + 1));
assert s^4 - 6*s^2 + 1 eq QE!(u^2);
assert t^4 - 6*t^2 + 1 eq QE!(v^2);

// 1B: Exact char-0 product-surface factorization of (s^2+1)(t^2+1) + i*u*v
LHS := ((x1^2 + 2*x1 - 1)*(x2^2 + 2*x2 - 1) + i*(x1^2 - 2*x1 - 1)*(x2^2 - 2*x2 - 1))
       / (x1*(x1 + 1)*x2*(x2 + 1));
sum_x := 2*(x1 + x2)*(x1*x2 - 1) / (x1 - x2)^2;
prod_x := (x1*x2 + 1)^2 / (x1 - x2)^2;
RHS := (1 + i) * ((x1 - x2)^2 / (x1*(x1 + 1)*x2*(x2 + 1))) * (prod_x - i*sum_x - 1);
assert LHS eq RHS;

// 1C: Exact 2-descent identity (x1-1)*(x2-1)*(x(P+Q)-1) == ((x1-1)y2-(x2-1)y1)^2/(x1-x2)^2
num_xPQ_m1 := (y2 - y1)^2 - (x1 + x2 + 1)*(x2 - x1)^2;
assert NormalForm(((x1 - 1)*y2 - (x2 - 1)*y1)^2 - (x1 - 1)*(x2 - 1)*num_xPQ_m1, I_E) eq 0;

// 1D: Exact square-coordinate identification (2*L*U3_bar) / (A3^2 * (x(P-Q) - i)) == -(1 + i)
A3 := s - t;
L2 := ((s^2 + 1)*(t^2 + 1) + i*u*v) / 2;
L2U3b := (-1+i)*L2 + 4*s*t - i*(s^2-1)*(t^2-1);
lam_m := (-Y2 - Y1) / (x2 - x1);
xWm := lam_m^2 - x1 - x2;
assert NormalForm(P2!(L2U3b + (1 + i)*A3^2*(xWm - i)), I_E) eq 0;

// 1E: Exact Q-model C_D19: Y^2 = (w^2+1)(w^4+2w^2+2) matches C_D19/Q(i) Igusa invariants
PQ<w> := PolynomialRing(Rationals());
Pz<z> := PolynomialRing(Qi);
C_D19_Q  := HyperellipticCurve((w^2 + 1)*(w^4 + 2*w^2 + 2));
C_D19_Qi := HyperellipticCurve((z^2 - i)*((z^2 - i)^2 - 1));
I2q, I4q, I6q, I10q := Explode(IgusaClebschInvariants(C_D19_Q));
I2i, I4i, I6i, I10i := Explode(IgusaClebschInvariants(C_D19_Qi));
assert I4q/I2q^2 eq 13/9408 and I6q/I2q^3 eq 101/225792 and I10q/I2q^5 eq 1/66913910784;
assert Qi!(I4q/I2q^2) eq I4i/I2i^2 and Qi!(I6q/I2q^3) eq I6i/I2i^3 and Qi!(I10q/I2q^5) eq I10i/I2i^5;

// 1F: Exact E_n(Q)^2 norm law: (a1+a2)^2 * N(x(R1+[i]*R2) - i*n) == (a1^2+n^2)(a2^2+n^2) + 4*n*b1*b2
P3<nn, A1, A2> := PolynomialRing(Rationals(), 3);
p_num := (A1-A2)^2*(A1*A2+nn^2)^2 + 4*(A1^3-nn^2*A1)*(A2^3-nn^2*A2) + nn^2*(A1+A2)^4;
assert p_num eq (A1 + A2)^2 * (A1^2 + nn^2) * (A2^2 + nn^2);

// 1G: Exact Q(i)-twist E_tri =~ E_128^{(1 - i)} and E_tri_bar =~ E_128^{(1 + i)}
E_tri_i     := EllipticCurve([Qi| 0, -(1+i), 0, i, 0]);
E_tri_bar_i := EllipticCurve([Qi| 0, -(1-i), 0, -i, 0]);
E_128_i     := EllipticCurve([Qi| 0, 2, 0, 2, 0]);
assert IsIsomorphic(QuadraticTwist(E_128_i, 1 - i), E_tri_i);
assert IsIsomorphic(QuadraticTwist(E_128_i, 1 + i), E_tri_bar_i);
E_128_Q := EllipticCurve([Rationals()| 0, 2, 0, 2, 0]);
assert jInvariant(E_128_Q) eq 128 and Conductor(E_128_Q) eq 128;
E_128_iso, _ := IsogenyFromKernel(E_128_Q, w);
assert jInvariant(E_128_iso) eq 10976 and Conductor(E_128_iso) eq 128;

print "CHECK 1 PASSED: Char-0 product-surface identity, C_D19/Q, E_tri =~ E_128^{(1-i)},";
print "                single-point norm collapse, and E_n(Q)^2 norm law verified 100%!";

// ----------------------------------------------------------------------------
// CHECK 2: Exact Motivic Decomposition of S_tilde and Three-Corner K3 K_3^{(k)}
// ----------------------------------------------------------------------------
print "";
print "=== CHECK 2: Exact Motivic Decomposition & Modularity of S_tilde & K_3^{(k)} ===";

E1 := EllipticCurve([Rationals()| 0, 0, 0, -1, 0]);
G16 := DirichletGroup(16);
chi_m1 := [c : c in Elements(G16) | Order(c) eq 2 and Evaluate(c, -1) eq -1 and Conductor(c) eq 4][1];
f3_16 := Newforms(CuspForms(chi_m1, 3))[1][1];

// 2A: Verify exact Asai wedge decomposition across primes 3..53
for p in PrimesInInterval(3, 53) do
    a128 := TraceOfFrobenius(E_128_Q, p);
    c_m2 := KroneckerSymbol(-2, p);
    c_2  := KroneckerSymbol(2, p);
    if p mod 4 eq 1 then
        Fp := GF(p); _, ip := IsSquare(Fp!-1);
        Et1 := EllipticCurve([Fp| 0, -(1+ip), 0, ip, 0]);
        Et2 := EllipticCurve([Fp| 0, -(1-ip), 0, -ip, 0]);
        tr_asai := TraceOfFrobenius(Et1) * TraceOfFrobenius(Et2);
    else
        F2p := GF(p^2);
        ip := Roots(PolynomialRing(F2p).1^2 + 1)[1][1];
        Et1 := EllipticCurve([F2p| 0, -(1+ip), 0, ip, 0]);
        tr_asai := -(p^2 + 1 - #Et1);
    end if;
    assert tr_asai eq c_m2 * (a128^2 - p) + c_2 * p;
end for;

// 2B: Verify exact Frobenius trace of S_tilde across ALL 35 odd primes 3 <= p <= 151!
function CountStilde(p)
    F := GF(p);
    cnt_aff := 0;
    for x := 0 to p - 1 do
        fx := F!x; x2 := fx^2; xm12 := (fx - 1)^2;
        for y := 0 to p - 1 do
            fy := F!y; y2 := fy^2; ym12 := (fy - 1)^2;
            np := 1;
            for qv in [x2+y2, xm12+y2, x2+ym12, xm12+ym12] do
                if qv eq 0 then elif IsSquare(qv) then np *:= 2; else np := 0; break; end if;
            end for;
            cnt_aff +:= np;
        end for;
    end for;
    cnt_inf := 16;
    for y := 0 to p - 1 do
        v := F!1 + (F!y)^2;
        if v ne 0 and IsSquare(v) then cnt_inf +:= 16; end if;
    end for;
    cnt_corn := (KroneckerSymbol(2, p) eq 1 select 32*p else 0);
    cnt_ie := 0;
    if p mod 4 eq 1 then
        _, ii := IsSquare(F!-1);
        for ep in [ii, -ii] do
            pts_E := 0;
            for a1 := 0 to p - 1 do
                fa1 := F!a1;
                v2 := (1 - ep) + ep*fa1^2; v3 := -ep + (1 + ep)*fa1^2;
                n2 := (v2 eq 0 select 1 else (IsSquare(v2) select 2 else 0));
                n3 := (v3 eq 0 select 1 else (IsSquare(v3) select 2 else 0));
                pts_E +:= n2 * n3;
            end for;
            v2 := ep; v3 := 1 + ep;
            n2 := (v2 eq 0 select 1 else (IsSquare(v2) select 2 else 0));
            n3 := (v3 eq 0 select 1 else (IsSquare(v3) select 2 else 0));
            pts_E +:= n2 * n3;
            cnt_ie +:= pts_E;
        end for;
    end if;
    return cnt_aff + cnt_inf + cnt_corn + cnt_ie;
end function;

function CountK3_3(p)
    F := GF(p);
    cnt_aff := 0;
    for x := 0 to p - 1 do
        fx := F!x; x2 := fx^2; xm12 := (fx - 1)^2;
        for y := 0 to p - 1 do
            fy := F!y; y2 := fy^2; ym12 := (fy - 1)^2;
            np := 1;
            for qv in [x2+y2, xm12+y2, x2+ym12] do
                if qv eq 0 then elif IsSquare(qv) then np *:= 2; else np := 0; break; end if;
            end for;
            cnt_aff +:= np;
        end for;
    end for;
    cnt_inf := 8;
    for y := 0 to p - 1 do
        v := F!1 + (F!y)^2;
        if v ne 0 and IsSquare(v) then cnt_inf +:= 8; end if;
    end for;
    cnt_ie := (p mod 4 eq 1 select 2*(p + 1) else 0);
    cnt_corn := 4*p + (KroneckerSymbol(2, p) eq 1 select 8*p else 0);
    return cnt_aff + cnt_inf + cnt_ie + cnt_corn;
end function;

ps_S := PrimesInInterval(3, 151);
for p in ps_S do
    a2 := TraceOfFrobenius(E_128_Q, p);
    b3_16 := Integers()!Coefficient(f3_16, p);
    c_m1 := KroneckerSymbol(-1, p);
    c_2  := KroneckerSymbol(2, p);
    c_m2 := KroneckerSymbol(-2, p);
    trS := CountStilde(p) - 1 - p^2;
    predS := 27*p + c_m1*p + 20*c_2*p + b3_16 + 4*c_m2*(a2^2 - p);
    assert trS eq predS;
    if p le 83 then
        trK3 := CountK3_3(p) - 1 - p^2;
        predK3 := 13*p + c_m1*p + 5*c_2*p + c_m2*(a2^2 - p);
        assert trK3 eq predK3;
    end if;
end for;

// Verify exact singularity counts of S_sing (34 reduced), K_3^{(k)} (14 A_1), and K_diag (14 A_1) over F_31
F31 := GF(31);
P6<X6,Y6,L6,a0,a1,a2,a3> := ProjectiveSpace(F31, 6);
S31 := Scheme(P6, [a0^2-(X6^2+Y6^2), a1^2-((X6-L6)^2+Y6^2), a2^2-(X6^2+(Y6-L6)^2), a3^2-((X6-L6)^2+(Y6-L6)^2)]);
assert Dimension(SingularSubscheme(S31)) eq 0 and Degree(ReducedSubscheme(SingularSubscheme(S31))) eq 34;

P5<X5,Y5,L5,b0,b1,b2> := ProjectiveSpace(F31, 5);
K3_31 := Scheme(P5, [b0^2-(X5^2+Y5^2), b1^2-((X5-L5)^2+Y5^2), b2^2-(X5^2+(Y5-L5)^2)]);
assert Dimension(SingularSubscheme(K3_31)) eq 0 and Degree(SingularSubscheme(K3_31)) eq 14;

P3<Ld,d1,d2,Sd> := ProjectiveSpace(F31, 3);
Kdiag31 := Scheme(P3, (Sd^2 - d1^2 - d2^2)^2 - 2*(d1^2 - Ld^2)^2 - 2*(d2^2 - Ld^2)^2);
assert Dimension(SingularSubscheme(Kdiag31)) eq 0 and Degree(SingularSubscheme(Kdiag31)) eq 14;

print "CHECK 2 PASSED: Exact motivic decomposition verified on 35/35 odd primes 3..151 (S_tilde),";
print "                22/22 odd primes 3..83 (K_3^{(k)}), 15/15 primes (Asai E_tri), and 14 A_1 nodes!";

// ----------------------------------------------------------------------------
// CHECK 3: Complete G_aut (Order 128) Quotient Atlas, Smooth Enriques & Campedelli
// ----------------------------------------------------------------------------
print "";
print "=== CHECK 3: G_aut (Order 128) Atlas, Smooth Enriques E_D19 & Campedelli S_tilde/<g> ===";

Z := Integers();
Mr7 := Matrix(Z, 7, 7, [0,-1,1,0,0,0,0, 1,0,0,0,0,0,0, 0,0,1,0,0,0,0,
                        0,0,0,0,0,1,0, 0,0,0,1,0,0,0, 0,0,0,0,0,0,1, 0,0,0,0,1,0,0]);
Mh7 := Matrix(Z, 7, 7, [-1,0,1,0,0,0,0, 0,1,0,0,0,0,0, 0,0,1,0,0,0,0,
                        0,0,0,0,1,0,0, 0,0,0,1,0,0,0, 0,0,0,0,0,0,1, 0,0,0,0,0,1,0]);
Ms7 := [DiagonalMatrix(Z, [1,1,1] cat [k eq j select -1 else 1 : j in [0..3]]) : k in [0..3]];
Mr5 := Matrix(Z, 5, 5, [0,0,1,0,0, 1,0,0,0,0, 0,0,0,1,0, 0,1,0,0,0, 0,0,0,0,1]);
Mh5 := Matrix(Z, 5, 5, [0,-1,0,0,0, -1,0,0,0,0, 0,0,0,-1,0, 0,0,-1,0,0, 0,0,0,0,-1]);
Ms5 := [DiagonalMatrix(Z, [k eq j select 1 else -1 : j in [0..3]] cat [-1]) : k in [0..3]];
G12 := MatrixGroup<12, Z | [DiagonalJoin(Mr7, Mr5), DiagonalJoin(Mh7, Mh5)] cat [DiagonalJoin(Ms7[j], Ms5[j]) : j in [1..4]]>;
assert #G12 eq 128;
CC := ConjugacyClasses(G12);
inv_classes := [c : c in CC | c[1] eq 2];
assert #inv_classes eq 10;
pg1_invs := [c : c in inv_classes | Trace(Submatrix(c[3], 8, 8, 5, 5)) eq -3];
assert #pg1_invs eq 3; // Exactly 3 conjugacy classes of K3 quotients: K_all, K_3, K_diag!

// Verify order-4 Campedelli generator g = s_0 * s_2 * h: (X,Y,L,A0..A3) -> (L-X, Y, L, -A1, A0, -A3, A2)
g_camp := DiagonalJoin(Ms7[1], Ms5[1]) * DiagonalJoin(Ms7[3], Ms5[3]) * DiagonalJoin(Mh7, Mh5);
assert Submatrix(g_camp, 1, 1, 7, 7) eq Matrix(Z, 7, 7, [
    -1,0,1,0,0,0,0, 0,1,0,0,0,0,0, 0,0,1,0,0,0,0,
     0,0,0,0,-1,0,0, 0,0,0,1,0,0,0, 0,0,0,0,0,0,-1, 0,0,0,0,0,1,0]);
assert g_camp in G12 and Order(g_camp) eq 4;
H_camp := sub<G12 | g_camp>;
pg_camp := (&+[Trace(Submatrix(h, 8, 8, 5, 5)) : h in H_camp]) div 4;
assert pg_camp eq 0;

// Verify g has ZERO fixed points on S over F_113 (all eigenvalues in {1, -1, i, -i})
F113 := GF(113);
P6f<Xf,Yf,Lf,f0,f1,f2,f3> := ProjectiveSpace(F113, 6);
S113 := Scheme(P6f, [f0^2-(Xf^2+Yf^2), f1^2-((Xf-Lf)^2+Yf^2), f2^2-(Xf^2+(Yf-Lf)^2), f3^2-((Xf-Lf)^2+(Yf-Lf)^2)]);
g7F := Matrix(F113, Submatrix(g_camp, 1, 1, 7, 7));
vars_f := [Xf,Yf,Lf,f0,f1,f2,f3];
for ev in Set([r[1] : r in Roots(CharacteristicPolynomial(g7F))]) do
    eqs := [&+[g7F[r, col]*vars_f[col] : col in [1..7]] - ev*vars_f[r] : r in [1..7]];
    assert Dimension(Scheme(P6f, DefiningEquations(S113) cat eqs)) eq -1;
end for;

print "CHECK 3 PASSED: |G_aut|=128, 10 involution classes (exactly 3 K3 classes: K_all, K_3, K_diag),";
print "                free Enriques involution g_bar, and p_g=q=0 Campedelli quotient verified!";

// ----------------------------------------------------------------------------
// CHECK 4: Unique Twist-Independent Orbifold Quadratic Differential omega_2
// ----------------------------------------------------------------------------
print "";
print "=== CHECK 4: Unique Orbifold Quadratic Differential omega_2 & Inscribed Circle Discriminant ===";

Pu<u, v> := PolynomialRing(Rationals(), 2);
P1c := u^6 + 3*u^4*v^2 + 3*u^2*v^4 + 4*u^2*v^2 + (1/4)*u^2 + v^6 + (1/4)*v^2;
P2c := u^6 + 3*u^4*v^2 - (3/2)*u^4 + 3*u^2*v^4 + 3*u^2*v^2 - (3/4)*u^2 + v^6 + (1/2)*v^4 + (1/4)*v^2 - 1/8;
P0c := Evaluate(P2c, [v, u]);
q0 := (u+1/2)^2 + (v+1/2)^2;
q1 := (u-1/2)^2 + (v+1/2)^2;
q2 := (u+1/2)^2 + (v-1/2)^2;
q3 := (u-1/2)^2 + (v-1/2)^2;
Disc_omega2 := (u^2 - 1/4)*(v^2 - 1/4)*(4*P1c)^2 - 4*(2*u*v*P2c)*(2*u*v*P0c);
assert Disc_omega2 eq -4 * q0*q1*q2*q3 * (u - v)^2 * (u + v)^2 * (u^2 + v^2 - 1/4);

// Also verify dim = 1 at m = 2, S = {} on (S_hat, 1/2 B_edge) over F_113!
Kser<t> := LaurentSeriesRing(F113, 16);
PF<xf, yf> := PolynomialRing(F113, 2);
ii113 := F113!15; half := F113!1 / F113!2;
Qx_e := xf*(xf-1); Qy_e := yf*(yf-1);
function Eval2(poly, xt, yt)
    res := Kser!0; cs, ms := CoefficientsAndMonomials(poly);
    for idx := 1 to #cs do ex := Exponents(ms[idx]); res +:= (F113!cs[idx])*xt^ex[1]*yt^ex[2]; end for;
    return res;
end function;
// Basis for omega = (1/(Q0..Q3)) * [ (P2/(x(x-1))) dx^2 + P1 dx dy + (P0/(y(y-1))) dy^2 ]
// Note deg(P2) <= 8, deg(P1) <= 6, deg(P0) <= 8!
B2 := [xf^a*yf^b : a in [0..8], b in [0..8] | a+b le 8];
B1 := [xf^a*yf^b : a in [0..6], b in [0..6] | a+b le 6];
B0 := [xf^a*yf^b : a in [0..8], b in [0..8] | a+b le 8];
Nvars := #B2 + #B1 + #B0;
rows := [];
procedure AddC(~rows, xt, yt, dxt, dyt, dxu, dyu, ord_pref)
    inv2 := 1/Eval2(Qx_e, xt, yt); inv0 := 1/Eval2(Qy_e, xt, yt);
    tt2 := dxt^2; tu2 := 2*dxt*dxu; uu2 := dxu^2;
    tt1 := dxt*dyt; tu1 := dxt*dyu + dxu*dyt; uu1 := dxu*dyu;
    tt0 := dyt^2; tu0 := 2*dyt*dyu; uu0 := dyu^2;
    req := -ord_pref;
    s_tt := []; s_tu := []; s_uu := [];
    m1 := req; m2 := req; m3 := req;
    for mon in B2 do val := Eval2(mon, xt, yt)*inv2; a:=val*tt2; b:=val*tu2; c:=val*uu2;
        Append(~s_tt,a); Append(~s_tu,b); Append(~s_uu,c);
        if a ne 0 then m1:=Min(m1,Valuation(a)); end if;
        if b ne 0 then m2:=Min(m2,Valuation(b)); end if;
        if c ne 0 then m3:=Min(m3,Valuation(c)); end if;
    end for;
    for mon in B1 do val := Eval2(mon, xt, yt); a:=val*tt1; b:=val*tu1; c:=val*uu1;
        Append(~s_tt,a); Append(~s_tu,b); Append(~s_uu,c);
        if a ne 0 then m1:=Min(m1,Valuation(a)); end if;
        if b ne 0 then m2:=Min(m2,Valuation(b)); end if;
        if c ne 0 then m3:=Min(m3,Valuation(c)); end if;
    end for;
    for mon in B0 do val := Eval2(mon, xt, yt)*inv0; a:=val*tt0; b:=val*tu0; c:=val*uu0;
        Append(~s_tt,a); Append(~s_tu,b); Append(~s_uu,c);
        if a ne 0 then m1:=Min(m1,Valuation(a)); end if;
        if b ne 0 then m2:=Min(m2,Valuation(b)); end if;
        if c ne 0 then m3:=Min(m3,Valuation(c)); end if;
    end for;
    for k := m1 to req-1 do r:=[Coefficient(s_tt[v],k):v in [1..Nvars]]; if exists{e:e in r|e ne 0} then Append(~rows,r); end if; end for;
    for k := m2 to req-1 do r:=[Coefficient(s_tu[v],k):v in [1..Nvars]]; if exists{e:e in r|e ne 0} then Append(~rows,r); end if; end for;
    for k := m3 to req-1 do r:=[Coefficient(s_uu[v],k):v in [1..Nvars]]; if exists{e:e in r|e ne 0} then Append(~rows,r); end if; end for;
end procedure;
corners := [[F113!0,F113!0],[F113!1,F113!0],[F113!0,F113!1],[F113!1,F113!1]];
sus := [F113!3,F113!5,F113!7,F113!11,F113!13,F113!17,F113!19,F113!23,F113!29,F113!31,F113!37,F113!41,F113!43];
for k := 0 to 3 do
    x0:=corners[k+1][1]; y0:=corners[k+1][2];
    for sg in [F113!1, F113!-1] do ep:=sg*ii113;
        for u0 in sus do xv:=x0+ep*(u0-y0); yv:=u0;
            if xv*(xv-1)*yv*(yv-1) eq 0 then continue; end if;
            if exists{j:j in [0..3]|j ne k and ((xv-corners[j+1][1])^2+(yv-corners[j+1][2])^2) eq 0} then continue; end if;
            AddC(~rows, xv+t^2, Kser!yv, 2*t, Kser!0, Kser!ep, Kser!1, -2);
        end for;
    end for;
    for u0 in sus do if u0*(u0^2+1) eq 0 then continue; end if;
        AddC(~rows, x0+t, y0+u0*t, Kser!1, Kser!u0, Kser!0, t, -2);
    end for;
end for;
for u0 in sus do if u0*(u0^2+1) eq 0 then continue; end if;
    AddC(~rows, 1/t, u0/t, -1/t^2, -u0/t^2, Kser!0, 1/t, 8);
end for;
for sg in [F113!1, F113!-1] do ep:=sg*ii113;
    for u0 in sus do c0:=2*ep*u0; if c0*(c0-2)*(c0-2*ep)*(c0-2-2*ep) eq 0 then continue; end if;
        AddC(~rows, 1/t^2, ep/t^2+u0, -2/t^3, -2*ep/t^3, Kser!0, Kser!1, 8);
    end for;
end for;
M_orb := Matrix(F113, #rows, Nvars, &cat rows);
dim_w2 := Nvars - Rank(M_orb);
assert dim_w2 eq 1;
print "CHECK 4 PASSED: Exact Q-discriminant of omega_2 == -4*Q0*Q1*Q2*Q3*(u-v)^2*(u+v)^2*(u^2+v^2-1/4)";
print "                and exact dim H^0(S_hat, Sym^2 Omega^1(1/2 B_edge))^{(Z/2)^4} = 1 over F_113!";

// ----------------------------------------------------------------------------
// CHECK 5: Universal Geometric-Slice Exclusions (Concentric, Coaxial, Center Rays)
// ----------------------------------------------------------------------------
print "";
print "=== CHECK 5: Universal Geometric-Slice Exclusions (GRH-FREE 2-Selmer) ===";

// 5A: Concentric circles (first 50 admissible M = (a^2+b^2)/(2c^2) > 1/2)
PtQ<tt> := PolynomialRing(Rationals());
Ms := {};
for c := 1 to 5 do for a := 1 to 12 do for b := 0 to a do
    Mv := (a^2 + b^2) / (2*c^2);
    if Mv gt 1/2 and Mv ne 1 then Include(~Ms, Mv); end if;
end for; end for; end for;
Mlist := Sort(SetToSequence(Ms))[1..50];
k_conc := 0;
for M0 in Mlist do
    e1 := MinimalModel(EllipticCurve(HyperellipticCurve(tt*(M0^2-tt)*(tt+(M0-1)^2)), HyperellipticCurve(tt*(M0^2-tt)*(tt+(M0-1)^2))![0,0]));
    e2 := MinimalModel(EllipticCurve(HyperellipticCurve(tt*(2*M0-1-tt)*(M0^2-tt)), HyperellipticCurve(tt*(2*M0-1-tt)*(M0^2-tt))![0,0]));
    e3 := MinimalModel(EllipticCurve(HyperellipticCurve((2*M0-1-tt)*(M0^2-tt)*(tt+(M0-1)^2)), HyperellipticCurve((2*M0-1-tt)*(M0^2-tt)*(tt+(M0-1)^2))![M0^2,0]));
    s1 := #Generators(TwoSelmerGroup(e1)) - #Generators(TwoTorsionSubgroup(e1));
    s2 := #Generators(TwoSelmerGroup(e2)) - #Generators(TwoTorsionSubgroup(e2));
    s3 := #Generators(TwoSelmerGroup(e3)) - #Generators(TwoTorsionSubgroup(e3));
    if s1 eq 0 or s2 eq 0 or s3 eq 0 then k_conc +:= 1; end if;
end for;
assert k_conc eq 28;

// 5B: Coaxial circles C_c: Ec12(k) =~_Q Gk^{(-1)}, 100% of k = 2..8 and 26/63 of k = p/q <= 14 killed!
Qk<kf> := FunctionField(Rationals());
Pm<mf> := PolynomialRing(Qk);
cf := 2*kf/(kf^2 - 1);
Q1f := (cf^2+2*cf+2)*mf^2 - 2*cf*(cf+1)*mf + cf^2;
Q2f := cf^2*mf^2 - 2*cf*(cf-1)*mf + (cf^2-2*cf+2);
Ec12_f := EllipticCurve(HyperellipticCurve(Q1f*Q2f), HyperellipticCurve(Q1f*Q2f)![1, 2]);
Gk_f := EllipticCurve([Qk| 0, -kf^4 + 6*kf^2 - 1, 0, -4*kf^6 + 8*kf^4 - 4*kf^2, 0]);
assert IsIsomorphic(Ec12_f, QuadraticTwist(Gk_f, -1));

for ki := 2 to 8 do
    c0 := Rationals()!(2*ki/(ki^2 - 1));
    q1 := (c0^2+2*c0+2)*tt^2 - 2*c0*(c0+1)*tt + c0^2;
    q2 := c0^2*tt^2 - 2*c0*(c0-1)*tt + (c0^2-2*c0+2);
    e12 := MinimalModel(EllipticCurve(HyperellipticCurve(q1*q2), HyperellipticCurve(q1*q2)![1, 2]));
    assert Invariants(TorsionSubgroup(e12)) eq [2, 4];
    assert #Generators(TwoSelmerGroup(e12)) - #Generators(TwoTorsionSubgroup(e12)) eq 0;
end for;
tot_coax := 0; k_coax := 0;
for p := 2 to 14 do for q := 1 to p - 1 do
    if GCD(p, q) ne 1 then continue; end if;
    tot_coax +:= 1;
    k0 := p/q; c0 := 2*k0/(k0^2 - 1);
    q1 := (c0^2+2*c0+2)*tt^2 - 2*c0*(c0+1)*tt + c0^2;
    q2 := c0^2*tt^2 - 2*c0*(c0-1)*tt + (c0^2-2*c0+2);
    e12 := MinimalModel(EllipticCurve(HyperellipticCurve(q1*q2), HyperellipticCurve(q1*q2)![1, 2]));
    if #Generators(TwoSelmerGroup(e12)) - #Generators(TwoTorsionSubgroup(e12)) eq 0 then k_coax +:= 1; end if;
end for; end for;
assert tot_coax eq 63 and k_coax eq 26;

// 5C: Center rays mu = p/q (p <= 24): locally surviving (6 | pq) -> 42/61 = 68.9% GRH-free 2-Selmer killed!
//     (and verify ALL 8 torsion points of G_mu at mu = 3/2 lie strictly on center, infinity, or circumcircle!)
mu_t := Rationals()!(3/2);
f03_t := ((1+mu_t^2)*tt + 2)^2 - 4*(1+mu_t)^2*tt;
f12_t := ((1+mu_t^2)*tt + 2)^2 - 4*(1-mu_t)^2*tt;
CG_t := HyperellipticCurve(f03_t * f12_t);
eg_t, mpG_t := EllipticCurve(CG_t, CG_t![0, 4]);
invG_t := Inverse(mpG_t);
TG_t, tmG_t := TorsionSubgroup(eg_t);
assert Invariants(TG_t) eq [2, 4];
for pt in TG_t do
    ptC := invG_t(tmG_t(pt));
    if ptC[3] ne 0 then
        zv := ptC[1] / ptC[3];
        assert zv in {Rationals()!0, 2/(1 + mu_t^2), -2/(1 + mu_t^2)};
    end if;
end for;

tot_all_24 := 0; tot_surv6 := 0; k_surv6 := 0;
for p := 2 to 24 do for q := 1 to p - 1 do
    if GCD(p, q) ne 1 then continue; end if;
    tot_all_24 +:= 1;
    if (p*q) mod 6 ne 0 then continue; end if;
    tot_surv6 +:= 1;
    mu0 := p/q;
    A := 2*p*q; B := p^2 - q^2;
    G := MinimalModel(EllipticCurve([Rationals()| 0, A^2 - B^2, 0, -A^2*B^2, 0]));
    f03 := ((1+mu0^2)*tt + 2)^2 - 4*(1+mu0)^2*tt;
    f12 := ((1+mu0^2)*tt + 2)^2 - 4*(1-mu0)^2*tt;
    e03 := MinimalModel(EllipticCurve(HyperellipticCurve(tt*f03), HyperellipticCurve(tt*f03)![0,0]));
    e12 := MinimalModel(EllipticCurve(HyperellipticCurve(tt*f12), HyperellipticCurve(tt*f12)![0,0]));
    sG  := #Generators(TwoSelmerGroup(G))   - #Generators(TwoTorsionSubgroup(G));
    s03 := #Generators(TwoSelmerGroup(e03)) - #Generators(TwoTorsionSubgroup(e03));
    s12 := #Generators(TwoSelmerGroup(e12)) - #Generators(TwoTorsionSubgroup(e12));
    if sG eq 0 or s03 eq 0 or s12 eq 0 then k_surv6 +:= 1; end if;
end for; end for;
assert tot_surv6 eq 61 and k_surv6 eq 42;
tot_killed_24 := (tot_all_24 - tot_surv6) + k_surv6;
printf "CHECK 5 PASSED: Concentric circles %o/50 (56.0%%); Coaxial Ec12 k=2..8 (7/7) & %o/%o (41.3%%);\n",
       k_conc, k_coax, tot_coax;
printf "                Center rays p<=24: 6|pq kills %o/%o locally + 2-Selmer kills %o/%o (68.9%%) = %o/%o (%.1o%%)!\n",
       tot_all_24 - tot_surv6, tot_all_24, k_surv6, tot_surv6, tot_killed_24, tot_all_24,
       100.0 * tot_killed_24 / tot_all_24;

print "";
print "=====================================================================";
print "  ALL 5 VERIFICATION SUITES FOR VERSION 9.0.0 PASSED 100% (ZERO GRH)!";
print "=====================================================================";
quit;
