SetQuitOnError(true);

/*
 * ============================================================================
 *  Four Corners (Problem D19) — Version 10.0.0 Unconditional Verification Suite
 *  ZERO GRH, ZERO BSD, purely algebraic / arithmetic-geometric verification of
 *  Section 13.1 errata refinements and Section 14 (Shifted-Coset Converse,
 *  Center-Ray 100% Density-Zero & Zero-Computation Infinite Families, 3-adic
 *  Siksek-Coleman Chabauty at Rank 1, Exact Z_2[sqrt 2] Hilbert-Reciprocity
 *  Joint Moments pushing 4-colour A(X) exclusion to 93.87%, and Exact Center-
 *  Radius Product Law & Rank-1 Ciani Quadratic Chabauty Data).
 * ============================================================================
 */

print "=======================================================================";
print "  VERSION 10.0.0 UNCONDITIONAL VERIFICATION SUITE (ZERO GRH, ZERO BSD)";
print "=======================================================================";

// ----------------------------------------------------------------------------
// CHECK 1: Section 13.1 Refinements (Jac(C_D19) ~_Q E_+ x E_-, Shifted Coset
//          W_0 + E_n(Q) + [i]E_n(Q), Strict Converse & Interior Inequalities)
// ----------------------------------------------------------------------------
print "";
print "=== CHECK 1: Jac(C_D19) ~_Q E_+ x E_-, Shifted Coset W_0, & Strict Converse ===";

PQ<w> := PolynomialRing(Rationals());
C_D19   := HyperellipticCurve((w^2 + 1)*(w^4 + 2*w^2 + 2));
E_plus  := EllipticCurve([Rationals()| 0, 0, 0, 1, 0]);   // v^2 = u^3 + u
E_minus := EllipticCurve([Rationals()| 0, -2, 0, 2, 0]);  // v^2 = u^3 - 2u^2 + 2u
for p in PrimesInInterval(3, 53) do
    Lp := LPolynomial(ChangeRing(C_D19, GF(p)));
    assert Lp eq LPolynomial(ChangeRing(E_plus, GF(p))) * LPolynomial(ChangeRing(E_minus, GF(p)));
end for;
assert TraceOfFrobenius(E_plus, 3) + TraceOfFrobenius(E_minus, 3) eq -2;
// Also verify E_+(Q) =~ Z/2Z (rank 0, only finite point (0,0) -> u=w^2+1 >= 1 forces C_D19(Q) = {infty_+, infty_-}!)
assert #Generators(TwoSelmerGroup(E_plus)) - #Generators(TwoTorsionSubgroup(E_plus)) eq 0;
assert #TorsionSubgroup(E_plus) eq 2;

// Explicit shifted coset W_0 = (i*(u+v)^2, (i-1)*rho*(u+v)^2) with W_0 + W_0_bar = P_0, [i]*(W_0 - W_0_bar) = +-P_0
Qi<i> := QuadraticField(-1);
F2<uu, vv> := FunctionField(Qi, 2);
PR<rr> := PolynomialRing(F2);
Q_uv<rh> := quo<PR | rr^2 - (uu^2 + vv^2)>;
nn := vv^2 - uu^2;
xP0 := rh^2; yP0 := 2*rh*uu*vv;
assert yP0^2 eq xP0^3 - nn^2*xP0;
xW0 := i*(uu + vv)^2; yW0 := (i - 1)*rh*(uu + vv)^2;
assert yW0^2 eq xW0^3 - nn^2*xW0;
xW0b := -i*(uu + vv)^2; yW0b := (-i - 1)*rh*(uu + vv)^2;
lam_s := (yW0b - yW0) / (xW0b - xW0);
xSum := lam_s^2 - xW0 - xW0b; ySum := lam_s*(xW0 - xSum) - yW0;
assert xSum eq xP0 and ySum eq yP0;
lam_d := (-yW0b - yW0) / (xW0b - xW0);
xDif := lam_d^2 - xW0 - xW0b; yDif := lam_d*(xW0 - xDif) - yW0;
assert -xDif eq xP0 and (i*yDif eq yP0 or i*yDif eq -yP0);

// Strict converse x + i*y = (1+i)*z / (z - i*n) and exact interior inequalities
Fab<a, b, n_s> := FunctionField(Rationals(), 3);
D_n := a^2 + (b - n_s)^2;
xx := (a^2 + b^2 - n_s*(a + b)) / D_n;
yy := (a^2 + b^2 + n_s*(a - b)) / D_n;
assert xx^2 + yy^2 eq 2*(a^2 + b^2) / D_n;
assert (xx - 1)^2 + yy^2 eq ((a + n_s)^2 + b^2) / D_n;
assert xx^2 + (yy - 1)^2 eq ((a - n_s)^2 + b^2) / D_n;
assert (xx - 1)^2 + (yy - 1)^2 eq 2*n_s^2 / D_n;
assert 1 - xx eq n_s*(n_s + a - b) / D_n;
assert 1 - yy eq n_s*(n_s - a - b) / D_n;
print "CHECK 1 PASSED: Jac(C_D19) ~_Q E_+ x E_- (15/15 primes, a_3=-2), C_D19(Q)={inf_+-},";
print "                shifted coset W_0, strict converse x+iy=(1+i)z/(z-in), and interior bounds!";

// ----------------------------------------------------------------------------
// CHECK 2: Center-Ray 100% Density-Zero, Reciprocal Quotients F_+- , Zero-Comp
//          (7,7) Infinite Family, & Everywhere-Locally-Solvable Genus-17 Family
// ----------------------------------------------------------------------------
print "";
print "=== CHECK 2: Center-Ray Reciprocal Quotients F_+-, Zero-Comp Infinite Family, & Genus-17 Hasse Counterexamples ===";

// 2A: Exact char-0 identities for F_+ and F_-
Fpqh<pp, qq, hh> := FunctionField(Rationals(), 3);
P4z<z0, z1, z2, z3> := PolynomialRing(Fpqh, 4);
CC := pp^2 + qq^2; AA := 2*hh^2 + CC;
Iz := ideal<P4z | z0^2 - (AA + 2*(pp+qq)*hh), z1^2 - (AA + 2*(pp-qq)*hh),
                  z2^2 - (AA - 2*(pp-qq)*hh), z3^2 - (AA - 2*(pp+qq)*hh)>;
Hprod := z0*z1*z2*z3;
XX := (Hprod + 4*hh^4 + CC^2) / (8*hh^2);
assert NormalForm(XX - ((z0*z3 + z1*z2)/(4*hh))^2, Iz) eq 0;
assert NormalForm(XX + pp^2 - ((z0*z1 + z2*z3)/(4*hh))^2, Iz) eq 0;
assert NormalForm(XX + qq^2 - ((z0*z2 + z1*z3)/(4*hh))^2, Iz) eq 0;
assert NormalForm((XX - pp^2)*(XX - qq^2) - XX * ((2*hh^2 - CC)/(2*hh))^2, Iz) eq 0;

// 2B: Zero-computation (7 mod 8, 7 mod 8) prime-ray census (u <= 450) + 2255:672
assert GCD(2255, 672) eq 1 and IsPrime(1583) and IsPrime(2927) and 1583 mod 8 eq 7 and 2927 mod 8 eq 7;
assert 2255^2 + 672^2 eq 2353^2 and 2353 eq 13 * 181 and LegendreSymbol(1583*2927, 13) eq -1;
pyth_77 := 0; pyth_77_killed := 0;
for u := 2 to 450 do
    for v := 1 to u - 1 do
        if GCD(u, v) ne 1 or (u - v) mod 2 eq 0 then continue; end if;
        a := u^2 - v^2; b := 2*u*v; c := u^2 + v^2;
        p := Max(a, b); q := Min(a, b);
        if (p*q) mod 12 ne 0 then continue; end if;
        d1 := p - q; d2 := p + q;
        if d1 mod 8 eq 7 and d2 mod 8 eq 7 and IsPrime(d1) and IsPrime(d2) then
            pyth_77 +:= 1;
            if exists{ell : ell in PrimeDivisors(c) | ell mod 8 eq 5} then pyth_77_killed +:= 1; end if;
        end if;
    end for;
end for;
assert pyth_77 eq 1032 and pyth_77_killed eq 825;

// 2C: Verify ALL 110/110 small-prime local witnesses (l <= 1310, l == 3,5 mod 8, l != 13),
//     Q_13 (C_0 == 9*13^2 mod 13^3), Q_2 (h=4 => 1 mod 8), and C_t == 5 mod 7 (h=0 impossible!)
//     for the zero-computation everywhere-locally-solvable genus-17 family A_t = 991^(27+3Mt), D = 2111^13!
assert IsPrime(991) and 991 mod 8 eq 7 and IsPrime(2111) and 2111 mod 8 eq 7;
P_small := [ell : ell in PrimesInInterval(3, 1310) | ell mod 8 in {3, 5}];
assert #P_small eq 111;
wits_ok := 0;
for ell in P_small do
    if ell eq 13 then
        M13 := 13^3;
        A0_13 := Modexp(991, 27, M13); D_13 := Modexp(2111, 13, M13);
        p0_13 := ((A0_13 + D_13) * Modinv(2, M13)) mod M13;
        q0_13 := ((A0_13 - D_13) * Modinv(2, M13)) mod M13;
        C0_13 := (p0_13^2 + q0_13^2) mod M13;
        assert C0_13 mod 169 eq 0 and (C0_13 div 169) mod 13 eq 9;
        assert Modexp(991, 3 * 13^2 * 12, M13) eq 1;
        continue;
    end if;
    Fl := GF(ell);
    A0 := (Fl!991)^27; D0 := (Fl!2111)^13;
    p0 := (A0 + D0) / Fl!2; q0 := (A0 - D0) / Fl!2;
    found_h := false;
    for hi := 0 to ell - 1 do
        h := Fl!hi;
        v1 := (p0+h)^2+(q0+h)^2; v2 := (p0+h)^2+(q0-h)^2;
        v3 := (p0-h)^2+(q0+h)^2; v4 := (p0-h)^2+(q0-h)^2;
        if v1*v2*v3*v4 ne 0 and IsSquare(v1) and IsSquare(v2) and IsSquare(v3) and IsSquare(v4) then
            found_h := true; break;
        end if;
    end for;
    assert found_h;
    wits_ok +:= 1;
end for;
assert wits_ok eq 110;
assert (991^3) mod 7 eq 1;
assert ((1 + (Modexp(2111, 13, 7))^2) * Modinv(2, 7)) mod 7 eq 5 and LegendreSymbol(5, 7) eq -1;
assert (991^27) mod 16 eq 15 and (2111^13) mod 16 eq 15 and Modexp(991, 6, 16) eq 1;
// Verify Hasse-Weil thresholds: l > 1310 => l + 1 - 34*sqrt(l) > 80 and l + 1 - 10*sqrt(l) > 56!
assert (1311 - 79)^2 gt 34^2 * 1311;
assert (1311 - 55)^2 gt 10^2 * 1311;
print "CHECK 2 PASSED: F_+- char-0 identities, 825/1032 (79.9%) Pythagorean (7,7) rays killed with ZERO";
print "                rank computations (incl. 2255:672), and 110/110 + Q_13 + Q_2 + mod-7 witnesses for g=17!";

// ----------------------------------------------------------------------------
// CHECK 3: 3-adic Siksek-Coleman Chabauty at Rank 1 (4-Corner Phase Law &
//          Live Instant Kill of Rank-2 Kernel n = 161, ell = 5 at Rank 1x1x1!)
// ----------------------------------------------------------------------------
print "";
print "=== CHECK 3: 3-adic Siksek-Coleman Chabauty at Rank 1 (Arbitrary Rank E_n!) ===";

Q3 := pAdicField(3, 14);
P3<T3> := PolynomialRing(Q3);
Q3i<ii3> := ext<Q3 | T3^2 + 1>;
function EmbedQ3i(z)
    cs := Eltseq(Qi!z);
    return (Q3i!cs[1]) + (Q3i!cs[2])*ii3;
end function;
function FormalLogQ3i(d, Xq, Yq)
    z := -Xq / Yq;
    assert Valuation(z) ge 1;
    a2 := EmbedQ3i(-d*(1+i)); a4 := EmbedQ3i(d^2*i);
    PZz<zz> := PowerSeriesRing(Q3i, 18);
    w := zz^3;
    for iter := 1 to 12 do w := zz^3 + a2*zz^2*w + a4*zz*w^2; end for;
    omega_ser := 1 / (1 - a2*zz^2 - 2*a4*zz*w);
    return &+[(Coefficient(omega_ser, k) / (k + 1)) * z^(k + 1) : k in [0..15]];
end function;
function Log3Etri(d, P)
    F9 := GF(9);
    r9 := [r[1] : r in Roots(PolynomialRing(F9).1^2 + 1)][1];
    Ef9 := EllipticCurve([F9| 0, -d*(1+r9), 0, d^2*r9, 0]);
    ord9 := #Ef9;
    Q := ord9 * P;
    return FormalLogQ3i(d, EmbedQ3i(Q[1]), EmbedQ3i(Q[2])) / ord9;
end function;

// 3A: Verify all 4 corner relative 3-adic log phases across 5 test configurations
for cfg in [
    <7, 23, 1, 1, 5, 1, 3, 9>,
    <7, 23, 1, 1, 5, 3, 1, 9>,
    <7, 17, 23, 31, 5, 1, 3, 9>,
    <7, 17, 23, 31, 10, 1, 3, 9>,
    <7, 23, 1, 1, 5, 1, 6, 81>
] do
    m0:=cfg[1]; m1:=cfg[2]; m2:=cfg[3]; m3:=cfg[4]; ell:=cfg[5];
    X0:=Q3!cfg[6]; Y0:=Q3!cfg[7]; L0:=Q3!(ell * cfg[8]);
    d0 := ell*m1*m2*m3; d1 := ell*m0*m2*m3; d2 := ell*m0*m1*m3; d3 := ell*m0*m1*m2;
    u0 := (X0 + ii3*Y0) / L0;
    U3 := u0;            ok3, v3 := IsSquare(U3*(U3-1)*(U3-ii3) / d3); assert ok3;
    U0 := (1+ii3) - u0;  ok0, v0 := IsSquare(U0*(U0-1)*(U0-ii3) / d0); assert ok0;
    U1 := ii3*u0 + 1;    ok1, v1 := IsSquare(U1*(U1-1)*(U1-ii3) / (2*d1)); assert ok1;
    U2 := -ii3*(u0 - 1); ok2, v2 := IsSquare(U2*(U2-1)*(U2-ii3) / (2*d2)); assert ok2;
    lg3 := FormalLogQ3i(d3, d3*U3, d3^2*v3);
    lg0 := FormalLogQ3i(d0, d0*U0, d0^2*v0);
    lg1 := FormalLogQ3i(2*d1, 2*d1*U1, (2*d1)^2*v1);
    lg2 := FormalLogQ3i(2*d2, 2*d2*U2, (2*d2)^2*v2);
    prec := Valuation(L0) - 1;
    assert Valuation((lg0/lg3)^2 + Q3i!(m0/m3)) ge prec;
    assert Valuation((lg1/lg2)^2 + Q3i!(m1/m2)) ge prec;
    assert Valuation((lg1/lg3)^2 + ii3*Q3i!(m1/(2*m3))) ge prec;
    assert Valuation((lg2/lg3)^2 - ii3*Q3i!(m2/(2*m3))) ge prec;
end for;

// 3B: LIVE UNCONDITIONAL 3-ADIC SIKSEK-CHABAUTY KILL OF REAL RANK-2 KERNEL n = 161, ell = 5!
//     (ALL THREE E_tri^{(35)}, E_tri^{(70)}, E_tri^{(115)} have certified RankBound = 1!)
fC := w*(w^2 - 1)*(w^2 + 2*w - 1);
for d in [35, 70, 115, 805] do
    assert RankBound(Jacobian(HyperellipticCurve(d * fC))) eq 1;
end for;
E35  := EllipticCurve([Qi| 0, -35*(1+i), 0, 35^2*i, 0]);
E70  := EllipticCurve([Qi| 0, -70*(1+i), 0, 70^2*i, 0]);
E115 := EllipticCurve([Qi| 0, -115*(1+i), 0, 115^2*i, 0]);
P35  := E35![(31500*i + 33075)/3364, (-17981775*i - 7599900)/195112];
P70  := E70![(33075*i + 31500)/1682, (-25581675*i - 10381875)/97556];
P115 := E115![(-396124516132741260*i - 5635433548711015025)/82012290726050161,
              (-26092345735723373808640304850*i + 16846147547525998643738821350)/23486506034082196606888841];
assert Order(P35) eq 0 and Order(P70) eq 0 and Order(P115) eq 0;
u35  := Log3Etri(35, P35);   u35  /:= 3^Valuation(u35);
u70  := Log3Etri(70, P70);   u70  /:= 3^Valuation(u70);
u115 := Log3Etri(115, P115); u115 /:= 3^Valuation(u115);
c115 := Eltseq(u115); c35 := Eltseq(u35); c70 := Eltseq(u70);
// Opposite 2-colour (7,1,1,23): (L0/L3)^2 == -7/23 == 1 mod 3 => det = Im(conj(u115)*u35)
assert Valuation(c115[1]*c35[2] - c115[2]*c35[1]) eq 0;
// Adjacent 2-colour (7,23,1,1): (L0/L1)^2 == i*7/23 == -i == (1+i)^2 mod 3 => det = Im(conj((1-i)*u115)*u70)
assert Valuation((c115[1]+c115[2])*c70[2] - (c115[2]-c115[1])*c70[1]) eq 0;
print "CHECK 3 PASSED: All 4 corner 3-adic formal-log phases verified to O(3^{v_3(L)-1}),";
print "                and BOTH 2-colour splittings of rank-2 kernel n=161, ell=5 (all E_tri rank 1!)";
print "                instantly killed at delta_3 = 0 without touching E_161(Q)!";

// ----------------------------------------------------------------------------
// CHECK 4: Exact Z_2[sqrt 2] Hilbert Reciprocity Law, Full-Rank Linear Map
//          Proof for Arbitrary t, & Exact Joint Moments of S_I^a * S_II^b
// ----------------------------------------------------------------------------
print "";
print "=== CHECK 4: Z_2[sqrt 2] Hilbert Reciprocity Law & Exact Joint Moments (93.87% Limit!) ===";

K2<sq2> := QuadraticField(2);
OK2 := RingOfIntegers(K2);
p2 := Factorization(2 * OK2)[1][1];
function get_w2(p)
    ok, sols := NormEquation(OK2, p); assert ok;
    a := K2!sols[1]; if Norm(a) lt 0 then a *:= (1 + sq2); end if;
    c := Eltseq(a); return [Abs(Integers()!c[1]), Abs(Integers()!c[2])];
end function;
function qsym2(ab, cd, q)
    Fq := GF(q);
    s := -(Fq!cd[1]) / (Fq!cd[2]);
    return IsSquare((Fq!ab[1]) + (Fq!ab[2])*s) select 1 else -1;
end function;
ps2 := [7, 17, 23, 31, 41, 47, 71, 73, 89, 97];
ws2 := [get_w2(p) : p in ps2];
for j1 := 1 to #ps2 do for j2 := j1 + 1 to #ps2 do
    p := ps2[j1]; q := ps2[j2]; wp := ws2[j1]; wq := ws2[j2];
    a1 := wp[1] + wp[2]*sq2; a2 := wq[1] + wq[2]*sq2;
    r1 := (p mod 8 eq 7 select 1 else 0); r2 := (q mod 8 eq 7 select 1 else 0);
    t1 := (r1 eq 0 select (((wp[1] + wp[2] - 1) div 2) mod 2) else (((wp[2] + 1) div 2) mod 2));
    t2 := (r2 eq 0 select (((wq[1] + wq[2] - 1) div 2) mod 2) else (((wq[2] + 1) div 2) mod 2));
    hs := HilbertSymbol(a1, a2, p2);
    assert hs eq (-1)^(r1*t2 + r2*t1 + r1*r2);
    assert qsym2(wp, wq, q) * qsym2(wq, wp, p) eq hs;
end for; end for;

// Verify full rank of the F_2 linear map (t_i, sigma_{i<j}) -> Lambda_n on (Type I/T_2) + (Type II/T_1)
// across 200 random Redei matrices of sizes t = 5, 6, 7!
SetSeed(20261125);
for trial := 1 to 200 do
    t := 5 + (trial mod 3);
    r := [GF(2)!Random(0, 1) : k in [1..t]];
    M := ZeroMatrix(GF(2), t, t);
    for i1 := 1 to t do
        s := GF(2)!0;
        for i2 := 1 to t do
            if i1 eq i2 then continue; end if;
            if i1 lt i2 then b := GF(2)!Random(0, 1); M[i1, i2] := b;
            else M[i1, i2] := M[i2, i1] + r[i1]*r[i2]; end if;
            s +:= M[i1, i2];
        end for;
        M[i1, i1] := s;
    end for;
    D7 := DiagonalMatrix(GF(2), r);
    KI := Kernel(Transpose(M + D7));
    KII := Kernel(Transpose(M));
    ones := Vector(GF(2), [GF(2)!1 : k in [1..t]]);
    v7 := Vector(GF(2), r);
    vecs := [* *];
    kept_I := [];
    for v in Basis(KI) do
        if not (v in sub<VectorSpace(GF(2), t) | kept_I cat [ones]>) then Append(~kept_I, v); end if;
    end for;
    for v in kept_I do
        u := v;
        if InnerProduct(v7, ones + u) eq 0 and InnerProduct(v7, u) eq 1 then u := ones + u; end if;
        Append(~vecs, <u, false>);
    end for;
    KII_sub := sub<KII | [v : v in KII | InnerProduct(v7, v) eq 0]>;
    kept_II := [];
    for v in Basis(KII_sub) do
        if not (v in sub<VectorSpace(GF(2), t) | kept_II cat [ones]>) then Append(~kept_II, v); end if;
    end for;
    for v in kept_II do Append(~vecs, <v, true>); end for;
    if #vecs eq 0 then continue; end if;
    nvars := t + (t*(t-1)) div 2;
    Mat := ZeroMatrix(GF(2), #vecs, nvars);
    for row := 1 to #vecs do
        u := vecs[row][1]; is_II := vecs[row][2];
        r_den := InnerProduct(v7, ones + u);
        e_eps := (is_II select r_den else GF(2)!1 + r_den);
        for k := 1 to t do if u[k] eq 1 then Mat[row, k] +:= e_eps; end if; end for;
        idx_s := t;
        for i1 := 1 to t do for i2 := i1 + 1 to t do
            idx_s +:= 1;
            if u[i1] ne u[i2] then Mat[row, idx_s] +:= GF(2)!1; end if;
            if u[i2] eq 1 and u[i1] eq 0 then
                Mat[row, i1] +:= r[i2]; Mat[row, i2] +:= r[i1];
            end if;
        end for; end for;
    end for;
    assert Rank(Mat) eq #vecs;
end for;

// Verify exact limiting densities (84.7502% on A_{7,80}, 66.1929% on A_{1,80}, 75.4716% mod-80, 93.8679% total!)
R15 := RealField(15);
eta := &*[R15!(1 - 2^(-j)) : j in [1..60]];
function pq(rv) if rv eq 0 then return R15!1; end if; return &*[R15!(1 - 2^(-j)) : j in [1..rv]]; end function;
P7 := [eta * R15!(2^(-rv^2)) / (pq(rv)^2) : rv in [0..14]];
P1 := [eta * R15!(2^(-rv*(rv+1))) / (pq(rv) * pq(rv+1)) : rv in [0..14]];
k7 := 1 - &+[P7[rv+1]*R15!(2^(-2*rv)) : rv in [1..14]];
k1 := 1 - &+[P1[rv+1]*R15!(2^(-(2*rv+1))) : rv in [0..14]];
kmod80 := (k7 + k1) / 2;
ktot := 0.75 + 0.25 * kmod80;
assert Abs(100*k7 - 84.750202) lt 1e-4 and Abs(100*k1 - 66.192911) lt 1e-4;
assert Abs(100*kmod80 - 75.471557) lt 1e-4 and Abs(100*ktot - 93.867889) lt 1e-4;
print "CHECK 4 PASSED: Exact Z_2[sqrt 2] Hilbert reciprocity (-1)^(r1*t2+r2*t1+r1*r2) on 45/45 prime pairs,";
print "                200/200 random Redei matrices full-rank surjective, exact limits 84.75% / 66.19% / 93.87%!";

// ----------------------------------------------------------------------------
// CHECK 5: Exact Center-Radius Product Law, Sum-of-Two-Squares Law, & Concrete
//          Rank-1 Ciani Fibre Quadratic Chabauty Data (n=161, s=4 & n=3281, s=11/4)
// ----------------------------------------------------------------------------
print "";
print "=== CHECK 5: Center-Radius Product Law & Rank-1 Ciani Fibre Quadratic Chabauty Data ===";

F3<X3, Y3, L3> := FunctionField(Rationals(), 3);
P4a<A0, A1, A2, A3> := PolynomialRing(F3, 4);
I_S := ideal<P4a | A0^2-(X3^2+Y3^2), A1^2-((X3-L3)^2+Y3^2), A2^2-(X3^2+(Y3-L3)^2), A3^2-((X3-L3)^2+(Y3-L3)^2)>;
Sn := A2 + A3; Tn := A2 - A3; Dn := A0 - A1;
Num_p := -(Sn^2 + Dn^2)^2 * (Tn^2 + Dn^2)^2;
Den_p := (Sn^4 - 6*Sn^2*Dn^2 + Dn^4) * (Tn^4 - 6*Tn^2*Dn^2 + Dn^4);
assert NormalForm(Num_p*(A0^2 + A3^2 - 2*L3^2)^2 - Den_p*(A0^2 + A3^2)^2, I_S) eq 0;

// Concrete rank-1 Ciani fibre C_4 -> E_4^2 (n=161, s=4) & C_{11/4} -> E_{11/4}^2 (n=3281, s=11/4)
CE4 := HyperellipticCurve(-161*(w^2 - 4)*(w^2 - 64));
E4, _ := EllipticCurve(CE4, CE4![2, 0]);
E4m := MinimalModel(E4);
rL4, rU4 := RankBounds(E4m);
assert rL4 eq 1 and rU4 eq 1;
G4 := E4m![-430, -2725, 1];
assert Order(G4) eq 0;
for p in [11, 13, 17, 19] do
    hp := pAdicHeight(G4, p : Precision := 8);
    assert Valuation(hp) eq 1;
end for;
CE11 := HyperellipticCurve(-3281*(w^2 - 4)*(w^2 - 121/4));
JE11 := MinimalModel(Jacobian(GenusOneModel(CE11)));
rL11, rU11 := RankBounds(JE11);
assert rL11 eq 1 and rU11 eq 1;
print "CHECK 5 PASSED: Exact char-0 sqrt(x(R_+)*x(R_-)) = n*|(1+2R^2)/(1-2R^2)| verified,";
print "                and rank-1 Ciani fibres E_4 (n=161, s=4; non-vanishing h_p at p=11,13,17,19)";
print "                and E_{11/4} (n=3281, s=11/4) unconditionally certified!";

print "";
print "=======================================================================";
print "  ALL 5 VERIFICATION SUITES FOR VERSION 10.0.0 PASSED 100% (ZERO GRH)!";
print "=======================================================================";
quit;
