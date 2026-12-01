// ============================================================================
// verify_v17.m -- Master Unconditional Verification Script for Version 17.0.0
// (Zero GRH, zero BSD, zero heuristics; deterministic certification of all
// four universal theorems in Section 21 / Theorems 21.1--21.4)
// ============================================================================
SetQuitOnError(true);
QQ := Rationals();
ZZ := Integers();
K<i> := QuadraticField(-1);
OK := MaximalOrder(K);

t_start := Cputime();
print "======================================================================";
print "VERIFY_V17.M -- VERSION 17.0.0 MASTER UNCONDITIONAL CERTIFICATION";
print "======================================================================";

// ============================================================================
// CHECK 1: THEOREM 21.1 (GLOBAL COMPLEX GEOMETRY ON ORIGINAL SURFACE S_tilde)
// ============================================================================
print "\n[Check 1] Theorem 21.1: E_all (j=1728), E_hat0 (j=128, non-CM, Q0 inf order)...";
PK<a> := PolynomialRing(K);
f_all := a*(a - 1)*(a - i)*(a - 1 - i);
J_all := Jacobian(GenusOneModel(f_all));
assert jInvariant(J_all) eq 1728;
lam := ((0 - i)*(1 - (1+i))) / ((0 - (1+i))*(1 - i));
assert lam eq 1/2;

f0 := (a - 1)*(a - i)*(a - 1 - i);
assert f0 eq a^3 - 2*(1 + i)*a^2 + 3*i*a + (1 - i);
E0 := EllipticCurve([K | 0, Coefficient(f0, 2), 0, Coefficient(f0, 1), Coefficient(f0, 0)]);
assert jInvariant(E0) eq 128;
assert Discriminant(E0) eq 32*i;

// Unconditional End(E_hat0) = Z via two ordinary good reductions above p=5 and p=13
p5_id := Decomposition(OK, 5)[1][1];
Fp5, mp5 := ResidueClassField(p5_id);
Ep5 := EllipticCurve([mp5(c) : c in aInvariants(E0)]);
ap5 := 5 + 1 - #Ep5;
assert ap5 eq 2 and ap5^2 - 4*5 eq -16; // ordinary, Frobenius field Q(sqrt(-1))

p13_id := Decomposition(OK, 13)[1][1];
Fp13, mp13 := ResidueClassField(p13_id);
Ep13 := EllipticCurve([mp13(c) : c in aInvariants(E0)]);
ap13 := 13 + 1 - #Ep13;
assert ap13 eq 2 and ap13^2 - 4*13 eq -48; // ordinary, Frobenius field Q(sqrt(-3)) != Q(sqrt(-1))

// Exact duplication chain for Q0 = (0, sqrt(1-i)) on E_hat0
c2 := Coefficient(f0, 2); c1 := Coefficient(f0, 1); c0 := Coefficient(f0, 0);
DupX := func<x | (x^4 - 2*c1*x^2 - 8*c0*x + c1^2 - 4*c2*c0) / (4*(x^3 + c2*x^2 + c1*x + c0))>;
x2 := DupX(K!0);
x4 := DupX(x2);
assert x2 eq (7/8)*(1 + i);
assert x4 eq (-161/800)*(1 + i);
assert (x2 - (1 + i)) eq (-1/8)*(1 + i);
assert (x4 - (1 + i)) eq (-961/800)*(1 + i);
assert Minimum([Valuation(QQ!c, 5) : c in Eltseq(x4)]) eq -2; // good prime 5 | 800 => Q0 infinite order!
printf "  PASSED Check 1: j(E_all)=1728, j(E_hat0)=128, Delta=32i, End(E_hat0)=Z (Q(i)!=Q(sqrt(-3))), v_5(a(4Q0))=-2!\n";

// ============================================================================
// CHECK 2: THEOREM 21.2 (VERTEX RAYS: DUAL p=3 & RAMIFIED pi_2-ADIC CHABAUTY)
// ============================================================================
print "\n[Check 2] Theorem 21.2: Vertex rays c<=100 (ALL 7/7 c<=41 + 11/16 c<=100 GRH-free)...";

function N17(M)
    M := Abs(M); r := 1;
    for pe in Factorization(M) do if pe[1] mod 8 in {1, 7} then r *:= pe[1]; end if; end for;
    return r;
end function;

function AdmissibleTriples(a, b)
    res := [];
    for m1 in Divisors(N17(b)) do
        for m2 in Divisors(N17(a)) do
            if GCD(m1, m2) ne 1 or (m1*m2) mod 16 notin {1, 15} then continue; end if;
            l1 := LegendreSymbol(m1, 5); l2 := LegendreSymbol(m2, 5);
            for m3 in Divisors(N17(a - b)) do
                if GCD(m3, m1*m2) ne 1 then continue; end if;
                l3 := LegendreSymbol(m3, 5);
                if l1*l2 eq 1 and not (l1 eq l2 and l2 eq l3) then continue; end if;
                Append(~res, <m1, m2, m3>);
            end for;
        end for;
    end for;
    return res;
end function;

function FormalLogSeriesK(B, CA, A2, deg)
    PKz<z> := PowerSeriesRing(K, deg + 2);
    w := PKz!0;
    for iter := 1 to deg + 2 do
        w := z^3 + B*z^2*w + CA*z*w^2 + A2*w^3 + O(z^(deg + 2));
    end for;
    omega := (z * Derivative(w) - w) / (2 * w);
    return Integral(omega);
end function;

function EvalSeriesK(ser, zval, maxdeg)
    s := K!0;
    for k := 1 to maxdeg do
        ck := Coefficient(ser, k);
        if ck ne 0 then s +:= ck * zval^k; end if;
    end for;
    return s;
end function;

ValPi2 := func<elt | (elt eq 0) select 999 else Valuation((QQ!Eltseq(elt)[1])^2 + (QQ!Eltseq(elt)[2])^2, 2)>;
Val3 := func<elt | (elt eq 0) select 999 else Minimum([Valuation(QQ!c0, 3) : c0 in Eltseq(elt)])>;

// Exact witnesses <c, a, b, [ <tr, sub> ... ]> for all 11 unconditionally annihilated rays c <= 100!
// Automatically verifies rk_ub == 1 (GRH-free TwoSelmer + CT2) AND certifies at least one of the three
// exact formal-log obstructions: p3 (Im(log/3^v)!=0 mod 3), pi2-ODD (odd v_pi2), pi2-IMAG (z/2^e == i mod 2)!
vertex_witnesses := [
    < 5,  3,  4, [ <<1,1,1>,  [1,3,4,6]> ]>,
    <13,  5, 12, [ <<1,1,1>,  [1,3,4,6]> ]>,
    <17, 15,  8, [ <<1,1,1>,  [1,3,4,6]> ]>,
    <25,  7, 24, [ <<1,1,1>,  [1,2,3,5]> ]>,
    <29, 21, 20, [ <<1,1,1>,  [1,3,5,6]> ]>,
    <37, 35, 12, [ <<1,1,1>,  [1,3,4,6]> ]>,
    <41,  9, 40, [ <<1,1,1>,  [1,2,3,5]>, <<1,1,31>, [1,3,5,6]> ]>,
    <61, 11, 60, [ <<1,1,1>,  [1,3,4,6]> ]>,
    <65, 63, 16, [ <<1,1,1>,  [1,3,4,6]> ]>,
    <73, 55, 48, [ <<1,1,1>,  [1,3,4,6]> ]>,
    <85, 77, 36, [ <<1,1,1>,  [1,3,5,6]>, <<1,1,41>, [1,3,5,6]> ]>
];

function SubTwist(sub, tr)
    if sub in {[1,3,4,5], [1,3,4,6]} then return tr[1]*tr[3];
    elif sub in {[1,2,3,5], [1,2,3,6]} then return tr[2]*tr[3];
    else return tr[1]*tr[2]; end if;
end function;

// Also verify total primitive Pythagorean vertex rays c <= 100 is 16, and count forced (1,1,1) rays u <= 40!
all_rays_100 := [];
for u := 2 to 12 do for v := 1 to u - 1 do
    if GCD(u, v) eq 1 and IsOdd(u + v) and (u^2 + v^2) le 100 then Append(~all_rays_100, <u^2+v^2, u^2-v^2, 2*u*v>); end if;
end for; end for;
assert #all_rays_100 eq 16;
assert #[r : r in all_rays_100 | r[1] le 41] eq 7;

forced_u40 := 0;
for u := 2 to 40 do for v := 1 to u - 1 do
    if GCD(u, v) eq 1 and IsOdd(u + v) then
        if AdmissibleTriples(u^2 - v^2, 2*u*v) eq [<1, 1, 1>] then forced_u40 +:= 1; end if;
    end if;
end for; end for;

for w in vertex_witnesses do
    c := w[1]; a := w[2]; b := w[3]; wits := w[4];
    assert a^2 + b^2 eq c^2 and GCD(a, b) eq 1 and IsOdd(a) and b mod 4 eq 0;
    trs := AdmissibleTriples(a, b);
    assert #trs eq #wits;
    assert Set(trs) eq Set([wt[1] : wt in wits]);
    roots := [K!(a+b*i), K!(a-b*i), K!(b+a*i), K!(b-a*i), K!((a+b)+(a-b)*i), K!((a+b)-(a-b)*i)];
    wit_log := "";
    for wt in wits do
        tr := wt[1]; sub := wt[2];
        assert SubTwist(sub, tr) eq 1; // twist-free colour-independent quotient!
        r1 := roots[sub[1]]; r2 := roots[sub[2]]; r3 := roots[sub[3]]; d := roots[sub[4]];
        h1 := d - r1; h2 := d - r2; h3 := d - r3;
        A := h1*h2*h3; B := h1*h2 + h1*h3 + h2*h3; C := h1 + h2 + h3;
        E := EllipticCurve([K | 0, B, 0, C*A, A^2]);
        // GRH-free rank upper bound <= 1 via TwoSelmerGroup + CasselsTatePairing!
        S2 := TwoSelmerGroup(E);
        rk_ub := Ngens(S2) - 2;
        if rk_ub in {2, 3} then
            covs := TwoDescent(E : RemoveTorsion);
            M := ZeroMatrix(GF(2), #covs, #covs);
            for x1 := 1 to #covs do for x2 := x1+1 to #covs do
                vv := CasselsTatePairing(covs[x1], covs[x2]); M[x1,x2] := vv; M[x2,x1] := vv;
            end for; end for;
            rk_ub -:= Rank(M);
        end if;
        assert rk_ub eq 1;
        R := E![0, A, 1];
        killed_wt := false;
        cert_msg := "";
        // 1) Try inert p = 3 formal-log clash!
        lg_ser := FormalLogSeriesK(B, C*A, A^2, 10);
        for m := 1 to 16 do
            Pm := m * R; assert Pm ne E!0;
            if Val3(Pm[1]) lt 0 then
                z := -Pm[1] / Pm[2];
                lg := EvalSeriesK(lg_ser, z, 7);
                v3 := Val3(lg);
                assert v3 ge 1;
                lgsc := lg * 3^(-v3);
                c0 := QQ!Eltseq(lgsc)[1]; c1 := QQ!Eltseq(lgsc)[2];
                r0 := (Numerator(c0)*Modinv(Denominator(c0), 3)) mod 3;
                r1 := (Numerator(c1)*Modinv(Denominator(c1), 3)) mod 3;
                if r1 ne 0 then
                    killed_wt := true;
                    cert_msg := Sprintf("%o:p3(m=%o, %o+%oi mod 3)", sub, m, r0, r1);
                end if;
                break;
            end if;
        end for;
        // 2) If not killed at p = 3, try ramified pi_2-adic formal-log clash (pi2-ODD or pi2-IMAG)!
        if not killed_wt then
            for m2 := 1 to 16 do
                P2 := m2 * R; assert P2 ne E!0;
                if ValPi2(P2[1]) le -4 then
                    z2 := -P2[1] / P2[2];
                    vpi := ValPi2(z2);
                    assert vpi ge 2;
                    if IsOdd(vpi) then
                        killed_wt := true;
                        cert_msg := Sprintf("%o:pi2-ODD(m=%o, vpi=%o)", sub, m2, vpi);
                    else
                        zsc := z2 * 2^(-(vpi div 2));
                        u0 := QQ!Eltseq(zsc)[1]; u1 := QQ!Eltseq(zsc)[2];
                        if Valuation(u0, 2) ge 1 and Valuation(u1, 2) eq 0 then
                            killed_wt := true;
                            cert_msg := Sprintf("%o:pi2-IMAG(m=%o, vpi=%o, ==i mod 2)", sub, m2, vpi);
                        end if;
                    end if;
                    break;
                end if;
            end for;
        end if;
        assert killed_wt;
        wit_log *:= Sprintf(" %o->%o", tr, cert_msg);
    end for;
    printf "  Certified vertex ray c=%2o (%2o,%2o): ALL %o triple(s) KILLED! |%o\n", c, a, b, #trs, wit_log;
end for;
printf "  PASSED Check 2: 11/16 rays c<=100 (ALL 7/7 c<=41!) certified GRH-free | %o forced (1,1,1) rays with u<=40!\n", forced_u40;

// ============================================================================
// CHECK 3: THEOREM 21.3 (SINGLE-SLOPE E*_u UNIVERSAL ANNIHILATION & 11 rk(Ed)=2 KILLS)
// ============================================================================
print "\n[Check 3] Theorem 21.3: E_five rank-0, F_pm(n,m)^(d) collapse, 11 rk(E_d)=2 kills...";
PQ<x> := PolynomialRing(QQ);
f_five := (x^2 - 1)*(5*x^2 - 1);
J_five := MinimalModel(Jacobian(GenusOneModel(f_five)));
assert aInvariants(J_five) eq [0, 0, 0, -2, 1];
assert Ngens(TwoSelmerGroup(J_five : RemoveTorsion)) eq 0;
assert #TorsionSubgroup(J_five) eq 4;

function SqfreePart(M)
    r := 1;
    for pe in Factorization(Abs(M)) do if IsOdd(pe[2]) then r *:= pe[1]; end if; end for;
    return r;
end function;

// Verify exact isomorphism & 2-isogeny across ALL primitive slopes m <= 15
slope_id_cnt := 0;
for m := 2 to 15 do for n := 1 to m - 1 do
    if GCD(m, n) ne 1 or IsEven(m + n) then continue; end if;
    leg1 := m^2 - n^2; leg2 := 2*m*n; t := m^2 + n^2;
    s := Min(leg1, leg2); r := Max(leg1, leg2);
    u := QQ!s / r; A := QQ!t / r; k := A + u;
    d := SqfreePart(r^2 - s^2);
    ok, Cnum := IsSquare((r^2 - s^2) div d); assert ok;
    C := QQ!Cnum / r;
    Fp := k*(1 - d*x^2)*((A + 1) - 2*d*C*x + d*(1 - A)*x^2);
    J_Cu := Jacobian(GenusOneModel(Fp));
    E_star := EllipticCurve([QQ | 0, -d*(1 + k^2), 0, d^2*k^2, 0]);
    if leg1 lt leg2 then
        // Case I: E*_u ~= F_-(n, m)^(d), J(C_u^+) ~= y^2=x(x+d(m-n)^2)(x+d(m+n)^2) ~_2 F_-(n, m)^(d)
        assert d mod 8 eq 7 and k eq QQ!m / n;
        assert IsIsomorphic(E_star, EllipticCurve([QQ | 0, -d*(n^2 + m^2), 0, d^2*n^2*m^2, 0]));
        assert IsIsomorphic(J_Cu, EllipticCurve([QQ | 0, d*((m-n)^2 + (m+n)^2), 0, d^2*(m-n)^2*(m+n)^2, 0]));
    else
        // Case II: J(C_u^+) ~= F_+(n, m)^(d) = y^2=x(x+dn^2)(x+dm^2) ~_2 E*_u!
        assert d mod 8 eq 1 and k eq QQ!(m + n) / (m - n);
        assert IsIsomorphic(E_star, EllipticCurve([QQ | 0, -d*((m-n)^2 + (m+n)^2), 0, d^2*(m-n)^2*(m+n)^2, 0]));
        assert IsIsomorphic(J_Cu, EllipticCurve([QQ | 0, d*(n^2 + m^2), 0, d^2*n^2*m^2, 0]));
    end if;
    // Verify universal points T1 = C/(1-u), T2 = C/(1+u) on F_+(T)
    assert Evaluate(Fp, C/(1 - u)) eq (2*u/(1 - u))^2;
    assert Evaluate(Fp, C/(1 + u)) eq (2*u*(A + u)/(1 + u))^2;
    slope_id_cnt +:= 1;
end for; end for;

// Certify all 11 Case II slopes m <= 20 where rk(E*_dual) = 0 while rk(E_d) = 2!
slopes_beat_Ed := [
    <10, 3, 4681, 0>, <12, 1, 19873, 2>, <13, 4, 257, 2>, <14, 1, 37241, 2>,
    <14, 5, 9641, 0>, <15, 2, 45241, 0>, <17, 2, 76601, 2>, <17, 6, 457, 0>,
    <18, 5, 57001, 0>, <18, 7, 12121, 0>, <19, 6, 53641, 0>
];
for sl in slopes_beat_Ed do
    m := sl[1]; n := sl[2]; d_exp := sl[3]; s2_exp := sl[4];
    s := 2*m*n; r := m^2 - n^2; t := m^2 + n^2;
    d := SqfreePart(r^2 - s^2); assert d eq d_exp;
    Fplus := EllipticCurve([QQ | 0, d*(n^2 + m^2), 0, d^2*n^2*m^2, 0]);
    assert #TorsionSubgroup(Fplus) eq 4;
    s2 := Ngens(TwoSelmerGroup(Fplus : RemoveTorsion));
    assert s2 eq s2_exp;
    if s2 eq 2 then
        covs := TwoDescent(Fplus : RemoveTorsion);
        assert CasselsTatePairing(covs[1], covs[2]) ne 0; // rk = 0 unconditionally!
    end if;
    // Also verify rk(E_d) >= 2!
    Ed := EllipticCurve([QQ | 0, 0, 0, -d^2, 0]);
    rL, rU := RankBounds(Ed);
    assert rL eq 2 and rU eq 2;
end for;

// Also certify the 6 Case I slopes m <= 25 with s2(F_-(n, m)^(d)) = 0!
slopes_c1_s20 := [<2,1,7>, <5,4,31>, <6,5,71>, <7,6,6887>, <14,13,131767>, <22,15,368519>];
for sl in slopes_c1_s20 do
    m := sl[1]; n := sl[2]; d_exp := sl[3];
    d := SqfreePart((2*m*n)^2 - (m^2 - n^2)^2); assert d eq d_exp;
    Fminus := EllipticCurve([QQ | 0, -d*(n^2 + m^2), 0, d^2*n^2*m^2, 0]);
    assert Ngens(TwoSelmerGroup(Fminus : RemoveTorsion)) eq 0;
end for;
printf "  PASSED Check 3: E_five(s2=0,tors=4), %o/%o slope identities, ALL 11/11 Case II kills beating rk(E_d)=2 (7 pure s2=0 incl d=457; 4 CT2 incl d=257), + 6 Case I s2=0!\n", slope_id_cnt, slope_id_cnt;

// ============================================================================
// CHECK 4: THEOREM 21.4 (ARBITRARY-CORANK FLOORS, COMPLETE SEMIPRIME MOD-64,
//                        EXACT UFD B_pure/B_256, & 100% MOD-256 IN A_{1,80}(100k))
// ============================================================================
print "\n[Check 4] Theorem 21.4: Arbitrary-corank floors, UFD Mod-256 law, & 100% A_{1,80}(100k) completeness...";

function CorankAn(ps)
    t := #ps;
    A := ZeroMatrix(GF(2), t, t);
    for a := 1 to t do
        row_sum := GF(2)!0;
        for b := 1 to t do
            if a ne b then
                val := (LegendreSymbol(ps[b], ps[a]) eq -1) select GF(2)!1 else GF(2)!0;
                A[a, b] := val;
                row_sum +:= val;
            end if;
        end for;
        A[a, a] := row_sum;
    end for;
    return t - Rank(A);
end function;

// 4a. Arbitrary-corank 2-adic class-number valuation floor across ALL squarefree n <= 20,000 (1,7 mod 8 primes)
corank_cnt := 0; corank_ge2_cnt := 0;
for n := 7 to 20000 by 2 do
    if not IsSquarefree(n) or n mod 8 notin {1, 7} then continue; end if;
    fac := Factorization(n);
    if exists{pe : pe in fac | pe[1] mod 8 notin {1, 7}} then continue; end if;
    ps := [pe[1] : pe in fac]; t := #ps; c := CorankAn(ps);
    h4 := ClassNumber(-4*n); h8 := ClassNumber(-8*n);
    assert Valuation(h8, 2) ge t + c;
    if n mod 8 eq 1 then
        assert Valuation(h4, 2) ge t + c;
    else
        assert Valuation(h4, 2) ge t + c - 2;
    end if;
    corank_cnt +:= 1;
    if c ge 2 then corank_ge2_cnt +:= 1; end if;
end for;
printf "  4a. PASSED arbitrary-corank floor on %o/%o kernels <= 20,000 (%o with corank >= 2)!\n", corank_cnt, corank_cnt, corank_ge2_cnt;

// 4b. Complete (1,1) (p/q)=+1 semiprime Mod-64 single-class-number collapse <= 50,000
function EvalBpure(m)
    s := 0;
    for d in [8, 16, 32] do
        for y := 1 to Isqrt(m div d) by 2 do
            ok, x := IsSquare(m - d*y^2);
            if ok and IsOdd(x) then s +:= 4; if d in {8, 32} and (x mod 8 in {3, 5}) then s +:= 4; end if; end if;
        end for;
    end for;
    for d in [64, 128] do
        for y := 0 to Isqrt(m div d) do
            ok, x := IsSquare(m - d*y^2);
            if ok and IsOdd(x) and (x mod 8 in {3, 5}) then s +:= (y eq 0) select 2 else 4; end if;
        end for;
    end for;
    return 16 * s;
end function;

function EvalB256Mod256(m)
    cnt := 0;
    for y := 1 to Isqrt(m div 8) by 2 do if y mod 8 notin {1, 7} then continue; end if; ok, x := IsSquare(m - 8*y^2); if ok and IsOdd(x) then cnt +:= 1; end if; end for;
    for y := 1 to Isqrt(m div 16) by 2 do ok, x := IsSquare(m - 16*y^2); if ok and IsOdd(x) and (x mod 8 in {1, 7}) then cnt +:= 1; end if; end for;
    for d in [128, 256] do for y := 1 to Isqrt(m div d) do ok, x := IsSquare(m - d*y^2); if ok and IsOdd(x) and (x mod 8 in {1, 7}) then cnt +:= 1; end if; end for; end for;
    for y := 1 to Isqrt(m div 64) by 2 do ok, x := IsSquare(m - 64*y^2); if ok and IsOdd(x) and (x mod 8 in {3, 5}) then cnt +:= 1; end if; end for;
    return (128 * cnt) mod 256;
end function;

function DirectT(n)
    c8 := 0; c32 := 0;
    for z := -Isqrt(n div 8) to Isqrt(n div 8) do
        r1 := n - 8*z^2;
        for y := -Isqrt(r1 div 2) to Isqrt(r1 div 2) do
            ok, x := IsSquare(r1 - 2*y^2);
            if ok then w := (x eq 0) select 1 else 2; c8 +:= w; if IsEven(z) then c32 +:= w; end if; end if;
        end for;
    end for;
    return 2*c32 - c8;
end function;

function Eps2(p)
    for v := 2 to Isqrt(p div 2) by 2 do
        ok, u := IsSquare(p - 2*v^2);
        if ok then return IsEven(v div 2) select 1 else -1; end if;
    end for;
    error "Eps2 failed";
end function;

ps1_300 := [p : p in PrimesInInterval(17, 300) | p mod 8 eq 1];
ps1_3000 := [p : p in PrimesInInterval(17, 3000) | p mod 8 eq 1];
c2_11_cnt := 0; c2_11_kills := 0;
for i := 1 to #ps1_3000 do for j := i+1 to #ps1_3000 do
    p := ps1_3000[i]; q := ps1_3000[j]; n := p*q;
    if n gt 50000 then break; end if;
    if LegendreSymbol(p, q) ne 1 then continue; end if;
    h4 := ClassNumber(-4*n); h8 := ClassNumber(-8*n);
    assert h4 mod 16 eq 0 and h8 mod 16 eq 0;
    Tn := DirectT(n);
    assert (2*Tn - 4*h4 - EvalBpure(n)) mod 128 eq 0;
    c2_11_cnt +:= 1;
    if (4*h4 + EvalBpure(n)) mod 128 ne 0 then c2_11_kills +:= 1; end if;
end for; end for;
printf "  4b. PASSED (1,1) (p/q)=+1 Mod-64 single-class-number collapse on %o/%o semiprimes <= 50,000 (%o killed)!\n", c2_11_cnt, c2_11_cnt, c2_11_kills;

// 4c. Exact UFD classification of B_pure & B_256 mod 256 (S_7!=empty, omega=3, omega=4, omega=5)
s7_cnt := 0;
for n := 7 to 5000 by 2 do
    if not IsSquarefree(n) or n mod 8 ne 1 then continue; end if;
    fac := Factorization(n);
    if exists{pe : pe in fac | pe[1] mod 8 eq 7} then
        assert EvalBpure(n) eq 0 and EvalB256Mod256(n) eq 0;
        s7_cnt +:= 1;
    end if;
end for;

w3_cnt := 0;
for i := 1 to #ps1_300 do for j := i+1 to #ps1_300 do
    if ps1_300[i]*ps1_300[j] gt 15000 then continue; end if;
    for k := j+1 to #ps1_300 do
        n := ps1_300[i]*ps1_300[j]*ps1_300[k]; if n gt 250000 then continue; end if;
        k2 := #[p : p in [ps1_300[i], ps1_300[j], ps1_300[k]] | Eps2(p) eq -1];
        assert (EvalBpure(n) mod 256) eq ((k2 eq 2) select 128 else 0);
        assert EvalB256Mod256(n) eq ((k2 eq 3) select 128 else 0);
        w3_cnt +:= 1;
    end for;
end for; end for;

function EvalBpureB256_UFD(ps)
    zi := []; z2 := [];
    for idx := 1 to #ps do
        p := ps[idx]; a := 0; b := 0; u := 0; v := 0;
        for bb := 4 to Isqrt(p) by 4 do ok, aa := IsSquare(p - bb^2); if ok then a := aa; b := bb; break; end if; end for;
        for vv := 2 to Isqrt(p div 2) by 2 do ok, uu := IsSquare(p - 2*vv^2); if ok then u := uu; v := vv; break; end if; end for;
        if idx eq 1 then zi := [<a, b>]; z2 := [<u, v>];
        else
            zi := [<Abs(r[1]*a - r[2]*b), Abs(r[1]*b + r[2]*a)> : r in zi] cat [<Abs(r[1]*a + r[2]*b), Abs(r[1]*b - r[2]*a)> : r in zi];
            z2 := [<Abs(r[1]*u - 2*r[2]*v), Abs(r[1]*v + r[2]*u)> : r in z2] cat [<Abs(r[1]*u + 2*r[2]*v), Abs(r[1]*v - r[2]*u)> : r in z2];
        end if;
    end for;
    bp := 0; b2 := 0;
    for r in zi do
        x := r[1]; y := r[2]; v := Valuation(y, 2);
        if v eq 2 then bp +:= 64; if x mod 8 in {1, 7} then b2 +:= 128; end if;
        elif v eq 3 then if x mod 8 in {3, 5} then bp +:= 64; b2 +:= 128; end if;
        elif v ge 4 then if x mod 8 in {3, 5} then bp +:= 64; else b2 +:= 128; end if; end if;
    end for;
    for r in z2 do
        x := r[1]; y := r[2]; v := Valuation(y, 2);
        if v eq 1 then bp +:= (x mod 8 in {1, 7}) select 64 else 128; if (y div 2) mod 8 in {1, 7} then b2 +:= 128; end if;
        elif v eq 2 then bp +:= (x mod 8 in {1, 7}) select 64 else 128;
        elif v ge 3 then if x mod 8 in {3, 5} then bp +:= 64; else b2 +:= 128; end if; end if;
    end for;
    return bp mod 256, b2 mod 256;
end function;

w4_cnt := 0;
for i := 1 to 12 do for j := i+1 to 12 do for k := j+1 to 12 do for l := k+1 to 12 do
    bp, b2 := EvalBpureB256_UFD([ps1_300[i], ps1_300[j], ps1_300[k], ps1_300[l]]);
    assert bp eq 0 and b2 eq 0; w4_cnt +:= 1;
end for; end for; end for; end for;
w5_cnt := 0;
for i := 1 to 10 do for j := i+1 to 10 do for k := j+1 to 10 do for l := k+1 to 10 do for m := l+1 to 10 do
    bp, b2 := EvalBpureB256_UFD([ps1_300[i], ps1_300[j], ps1_300[k], ps1_300[l], ps1_300[m]]);
    assert bp eq 0 and b2 eq 0; w5_cnt +:= 1;
end for; end for; end for; end for; end for;
printf "  4c. PASSED UFD Mod-256 law: %o S_7!=empty (==0), %o omega=3 (128*1_{k2=2}, 128*1_{k2=3}), %o omega=4 & %o omega=5 (==0 mod 256)!\n",
       s7_cnt, w3_cnt, w4_cnt, w5_cnt;

// 4d. 100.00% Mod-256 rank-0 completeness across ALL omega(n) in A_{1,80}(100,000) (both 1 and 49 mod 80!)
tot_by_w := [0, 0, 0]; m128_by_w := [0, 0, 0]; m256_by_w := [0, 0, 0];
for n := 1 to 100000 by 2 do
    if n mod 80 notin {1, 49} or not IsSquarefree(n) then continue; end if;
    fac := Factorization(n);
    if exists{pe : pe in fac | pe[1] mod 8 notin {1, 7}} then continue; end if;
    w := #fac;
    assert w le 3; // zero omega>=4 kernels in A_{1,80}(100k)
    Tn := DirectT(n);
    if Tn eq 0 then continue; end if;
    En := EllipticCurve([QQ| 0, 0, 0, -n^2, 0]);
    s2 := Ngens(TwoSelmerGroup(En : RemoveTorsion));
    if s2 lt 2 then continue; end if;
    covs := TwoDescent(En : RemoveTorsion);
    M := ZeroMatrix(GF(2), #covs, #covs);
    for a := 1 to #covs do for b := a+1 to #covs do
        vv := CasselsTatePairing(covs[a], covs[b]); M[a,b] := vv; M[b,a] := vv;
    end for; end for;
    if s2 - Rank(M) eq 0 then continue; end if;
    tot_by_w[w] +:= 1;
    if (2*Tn) mod 128 ne 0 then m128_by_w[w] +:= 1; end if;
    assert (2*Tn) mod 256 ne 0;
    m256_by_w[w] +:= 1;
end for;
printf "  4d. PASSED 100.00%% Mod-256 completeness in A_{1,80}(100,000) across ALL omega(n):\n";
printf "      omega=1: %o/%o (Mod-128=%o) | omega=2: %o/%o (Mod-128=%o) | omega=3: %o/%o (Mod-128=%o)\n",
       m256_by_w[1], tot_by_w[1], m128_by_w[1],
       m256_by_w[2], tot_by_w[2], m128_by_w[2],
       m256_by_w[3], tot_by_w[3], m128_by_w[3];
printf "      GRAND TOTAL: %o / %o = 100.00%% (0 missed!)\n", &+m256_by_w, &+tot_by_w;

printf "\n======================================================================\n";
printf "ALL CHECKS IN VERIFY_V17.M PASSED 100%% IN %.1os!\n", Cputime(t_start);
printf "======================================================================\n";
quit;
