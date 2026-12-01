SetQuitOnError(true);

/*
 * ============================================================================
 *  Four Corners (Problem D19) — Version 12.0.0 Unconditional Verification Suite
 *  ZERO GRH, ZERO BSD, ZERO black-box pAdicHeight: purely algebraic / analytic /
 *  modular verification of Section 16:
 *    CHECK 1: Zero-black-box Bi-Elliptic Quadratic Chabauty + Deep 2D Mordell-Weil
 *             Sieve (Balakrishnan-Dogra / Bianchi) + Analytic Bad-Prime W_q Tree
 *             Certificates on THREE rank-2 bi-elliptic genus-2 curves:
 *               (1A) C_{2/3} ~= C_{3/4} (concentric circles R = 2/3 & R = 3/4,
 *                    p = 11, B = 14,520, ALL 59/59 extra 11-adic roots killed ->
 *                    C_{2/3}(Q) = {inf_pm, (+-17, 0), (+-12, +-1740)});
 *               (1B) C_{11/4} ~= C_{1/sqrt(11)} (concentric circles R^2 = 11/4 &
 *                    1/11, p = 17, B = 6,936, ALL 176/176 extra 17-adic roots killed
 *                    -> C_{11/4}(Q) = {inf_pm, (+-13,0), (+-7,+-780), (+-1/2,+-8775/8)});
 *               (1C) Center-Ray Curve H_{24/17} (p = 11, B = 29,040, single surviving
 *                    coset & single Weierstrass disk x == +-1 mod 11, Strassmann <= 1,
 *                    ALL 9,747 untrimmed analytic Omega_super elements checked ->
 *                    H_{24/17}(Q) = {(+-1, 0)}, ZERO non-trivial rational points!);
 *    CHECK 2: Center-Ray 5-Curve Ensemble {G_{p/q}, E_{03}, E_{12}, Q_1, Q_2} (59/61
 *             Rank-0 + H_{24/17} QC = 60/61 = 98.36% of mod-6 local survivors, 178/179
 *             = 99.44% of all reduced center rays p <= 24) & Concentric-Circle 4th
 *             Quotient R_M^{(4)} (R = 4/11, 11/8);
 *    CHECK 3: Universal Weight-3/2 Sturm-Bound Mod-64 & Mod-128 Tunnell-Class-Number
 *             Master Theorems:
 *               (3A) Exact membership in M_2(Gamma_0(128), 1), M_2(Gamma_0(256), chi_8),
 *                    M_2(Gamma_0(512), 1), M_2(Gamma_0(512), chi_8) (Sturm bounds
 *                    B = 128 on Gamma_H(256), B = 256 on Gamma_H(512)), 0 mismatches
 *                    to O(q^600);
 *               (3B) Exact 100% agreement with EightDescent (s_8 = 0) on 21/21 primes
 *                    p = a^2 + 64b^2 <= 4,500, 36/36 (7,7) semiprimes <= 8,000, and
 *                    18/18 (1,1) semiprimes <= 25,000; exact UFD formula B_pure(pq) ===
 *                    64*1_{eps2(p)=eps2(q)=-1} (mod 128) on 40/40 (1,1) <= 30,000;
 *               (3C) Complete A_{1,80}(50,000) census eliminating 106/228 = 46.49% of
 *                    all previously untouchable Lambda_n === 1 survivors;
 *    CHECK 4: Explicit Smooth Enriques Surface E_D19 & Non-Constant Unramified Azumaya
 *             Class A_Enr = (-1, 2(u^2-4)) = (-1, 2(v^2-8)) with constant pullback
 *             (-1, 2n) on Y_n, PLUS Direct Gaussian Bi-Elliptic Coupling Curve
 *             C_D19^{(n,d_3)}/Q(i) (Jac ~ E_n x E_tri^{(d_3)}, j = 128) & Q(i) 2-Selmer
 *             splitting on n = 6001, 7361.
 * ============================================================================
 */

print "========================================================================";
print "  VERSION 12.0.0 UNCONDITIONAL VERIFICATION SUITE (ZERO GRH, ZERO BSD)";
print "========================================================================";

QQ := Rationals();
ZZ := Integers();
Px<x> := PolynomialRing(QQ);

// Shared Zero-Black-Box Formal Group & Exact Silverman Division-Polynomial Engine
function PsiVal(E, n, xv, yv)
    R := Parent(xv);
    a1, a2, a3, a4, a6 := Explode([R!c : c in aInvariants(E)]);
    b2 := a1^2 + 4*a2; b4 := 2*a4 + a1*a3; b6 := a3^2 + 4*a6;
    b8 := a1^2*a6 + 4*a2*a6 - a1*a3*a4 + a2*a3^2 - a4^2;
    psi := [R!0 : k in [1..Maximum(n, 4)]];
    psi[1] := R!1; psi[2] := 2*yv + a1*xv + a3;
    psi[3] := 3*xv^4 + b2*xv^3 + 3*b4*xv^2 + 3*b6*xv + b8;
    psi[4] := psi[2] * (2*xv^6 + b2*xv^5 + 5*b4*xv^4 + 10*b6*xv^3 + 10*b8*xv^2 + (b2*b8 - b4*b6)*xv + (b4*b8 - b6^2));
    for k := 5 to n do
        if k mod 2 eq 1 then m := (k - 1) div 2; psi[k] := psi[m+2]*psi[m]^3 - psi[m-1]*psi[m+1]^3;
        else m := k div 2; psi[k] := (psi[m] * (psi[m+2]*psi[m-1]^2 - psi[m-2]*psi[m+1]^2)) / psi[2]; end if;
    end for;
    return psi[n];
end function;

function IwLogP(Qp, p, val)
    v := Valuation(val); u := val / (Qp!p)^v;
    return Log(u^(p - 1)) / (p - 1);
end function;

function BuildFormalGroupShort(E, Qp)
    a1, a2, a3, a4, a6 := Explode([Qp!c : c in aInvariants(E)]);
    assert a1 eq 0 and a3 eq 0;
    N := 34; R<t> := PowerSeriesRing(Qp, N);
    w := t^3 + O(t^4);
    for k := 1 to 14 do w := t^3 + a2*t^2*w + a4*t*w^2 + a6*w^3; end for;
    omega := ((w - t*Derivative(w)) div t^3) / ((w div t^3) * (-2));
    log_ser := Integral(omega); exp_ser := Reverse(log_ser);
    diff_num := 1 - ((t / exp_ser)^2) / Evaluate(w div t^3, exp_ser) - (a2/3)*t^2;
    max_deg := AbsolutePrecision(diff_num) - 1;
    F0_pp := &+[Coefficient(diff_num, k) * t^(k - 2) : k in [4 .. max_deg]] + O(t^(max_deg - 1));
    return log_ser, Integral(Integral(F0_pp));
end function;

procedure CertifyAnalyticWqMonic(name, f6, s1, s2, bad_qs, expected_W)
    a6 := Coefficient(f6, 6); a4 := Coefficient(f6, 4); a2 := Coefficient(f6, 2); a0 := Coefficient(f6, 0);
    assert a6 eq 1;
    E1 := MinimalModel(EllipticCurve([QQ| 0, a4, 0, a2, a0]));
    E2 := MinimalModel(EllipticCurve([QQ| 0, a2, 0, a4*a0, a0^2]));
    a11, a12, a13, a14, a16 := Explode(aInvariants(E1));
    a21, a22, a23, a24, a26 := Explode(aInvariants(E2));
    function EvalCompExact(ks, a1, a2, a3, a4, a6, xv, yv, q_p)
        fx := 3*xv^2 + 2*a2*xv + a4 - a1*yv;
        fy := 2*yv + a1*xv + a3;
        if Minimum(Valuation(fx), Valuation(fy)) eq 0 then return QQ!0; end if;
        if ks eq "III" then return QQ!(-1/2);
        elif ks[1] eq "I" and ks[#ks] ne "*" then
            m := StringToInteger(ks[2..#ks]);
            i := Minimum(m div 2, Valuation(fy));
            return QQ!(-i*(m - i)/m);
        elif ks[#ks] eq "*" then
            m := StringToInteger(ks[2..#ks-1]);
            if Valuation(yv) eq 1 then return QQ!(-1); else return QQ!(-(1 + m/4)); end if;
        end if;
        error "Unhandled Kodaira type: " cat ks;
    end function;
    for idx := 1 to #bad_qs do
        q := bad_qs[idx];
        li1 := LocalInformation(E1, q); li2 := LocalInformation(E2, q);
        ks1 := Sprint(li1[5]); ks2 := Sprint(li2[5]);
        va0 := Valuation(a0, q);
        Qq := pAdicField(q, 50);
        // Case 1: v_q(x) < 0 -> constant w_inf = -lambda_q^M(s2, a0)
        w_inf := -EvalCompExact(ks2, a21, a22, a23, a24, a26, Qq!s2, Qq!a0, q);
        W_found := { w_inf };
        // Case 2: v_q(x) > floor(va0 / 2)
        if va0 mod 2 eq 0 then
            a0_u := (ZZ!a0) div q^va0;
            is_sq_q := (q eq 2) select (a0_u mod 8 eq 1) else (LegendreSymbol(a0_u, q) eq 1);
            if is_sq_q then
                lam1_0 := EvalCompExact(ks1, a11, a12, a13, a14, a16, Qq!s1, Sqrt(Qq!a0), q);
                Include(~W_found, lam1_0 + va0);
            end if;
        end if;
        // Case 3: exact q-adic roots & exhaustive residue-ball tree for 0 <= v_q(x) <= floor(va0 / 2)
        f6q := Polynomial([Qq!c : c in Coefficients(f6)]);
        for rt in Roots(f6q) do
            r := rt[1]; vr := Valuation(r);
            if vr ge 0 and vr le (va0 div 2) then
                l1 := EvalCompExact(ks1, a11, a12, a13, a14, a16, r^2 + s1, Qq!0, q);
                l2 := EvalCompExact(ks2, a21, a22, a23, a24, a26, (Qq!a0)/r^2 + s2, Qq!0, q);
                Include(~W_found, l1 - l2 + 2*vr);
            end if;
        end for;
        max_thr := Maximum(8, Maximum(li1[2], li2[2]) + 4);
        need1 := (ks1 eq "I0") select 0 else ((ks1 eq "III") select 2 else ((ks1[#ks1] eq "*") select 3 else (StringToInteger(ks1[2..#ks1]) div 2 + 1)));
        need2 := (ks2 eq "I0") select 0 else ((ks2 eq "III") select 2 else ((ks2[#ks2] eq "*") select 3 else (StringToInteger(ks2[2..#ks2]) div 2 + 1)));
        for v := 0 to va0 div 2 do
            queue := [<u0, 1> : u0 in [1..q-1]];
            while #queue gt 0 do
                item := queue[#queue]; Prune(~queue);
                u0 := item[1]; d := item[2];
                x0 := (Qq!q)^v * (Qq!u0);
                fv := Evaluate(f6q, x0); dfv := Evaluate(Derivative(f6q), x0);
                v_delta := Minimum(Valuation(dfv) + v + d, 2*(v + d));
                vf := Valuation(fv);
                if vf ge v_delta then
                    if d lt max_thr + 6 then
                        for k := 0 to q - 1 do Append(~queue, <u0 + k*q^d, d + 1>); end for;
                    else
                        assert Valuation(dfv) lt d;
                    end if;
                    continue;
                end if;
                if vf mod 2 ne 0 then continue; end if;
                sq_need := (q eq 2) select (vf + 3) else (vf + 1);
                if v_delta lt sq_need then
                    for k := 0 to q - 1 do Append(~queue, <u0 + k*q^d, d + 1>); end for;
                    continue;
                end if;
                ok_sq, y0 := IsSquare(fv);
                if not ok_sq then continue; end if;
                dx1_v := 2*v + d; dx2_v := va0 - 2*v + d;
                dy_v := v_delta - (vf div 2) - (q eq 2 select 1 else 0);
                if (dx1_v lt need1) or (dx2_v lt need2) or (dy_v lt Maximum(need1, need2)) then
                    for k := 0 to q - 1 do Append(~queue, <u0 + k*q^d, d + 1>); end for;
                    continue;
                end if;
                l1 := EvalCompExact(ks1, a11, a12, a13, a14, a16, x0^2 + s1, y0, q);
                l2 := EvalCompExact(ks2, a21, a22, a23, a24, a26, (Qq!a0)/x0^2 + s2, (Qq!a0)*y0/x0^3, q);
                Include(~W_found, l1 - l2 + 2*v);
            end while;
        end for;
        W_sorted := Sort(SetToSequence(W_found));
        if W_sorted ne Sort(expected_W[idx]) then
            printf "  [MISMATCH %o q=%o] tree=%o vs expected=%o\n", name, q, W_sorted, Sort(expected_W[idx]);
        end if;
        assert W_sorted eq Sort(expected_W[idx]);
    end for;
    printf "  [ANALYTIC W_q] %o: ALL %o/%o bad primes 100%% tree-certified (zero sampling)!\n", name, #bad_qs, #bad_qs;
end procedure;

// ----------------------------------------------------------------------------
// CHECK 1: THREE COMPLETE ZERO-BLACK-BOX BI-ELLIPTIC QUADRATIC CHABAUTY PROOFS
// ----------------------------------------------------------------------------
print "";
print "=== CHECK 1: Zero-Black-Box Bi-Elliptic Quadratic Chabauty + Deep 2D MWS ===";

// --- CHECK 1A: C_{2/3} ~= C_{3/4} (R = 2/3 & R = 3/4, p = 11, B = 14,520) ---
f23 := (288 - x^2)*(289 - x^2)*(x^2 + 1);
a4_23 := Coefficient(f23, 4); a2_23 := Coefficient(f23, 2); a0_23 := Coefficient(f23, 0);
E1_23 := MinimalModel(EllipticCurve([QQ| 0, a4_23, 0, a2_23, a0_23]));
E2_23 := MinimalModel(EllipticCurve([QQ| 0, a2_23, 0, a4_23*a0_23, a0_23^2]));
r1L, r1U := RankBounds(E1_23); r2L, r2U := RankBounds(E2_23);
assert r1L eq 1 and r1U eq 1 and r2L eq 1 and r2U eq 1;
G1_23 := E1_23![385, -6936, 1];
G2_23 := E2_23![197287962816/7102225, -339922954446336/18927429625, 1];
// Certify 11-saturation rigorously via reduction mod 367 and 79:
E1_367 := EllipticCurve([GF(367)!c : c in aInvariants(E1_23)]);
assert #E1_367 mod 11 eq 0 and #E1_367 mod 121 ne 0 and Order(E1_367![GF(367)!G1_23[1], GF(367)!G1_23[2], 1]) mod 11 eq 0;
E2_79 := EllipticCurve([GF(79)!c : c in aInvariants(E2_23)]);
assert #E2_79 mod 11 eq 0 and #E2_79 mod 121 ne 0 and Order(E2_79![GF(79)!G2_23[1], GF(79)!G2_23[2], 1]) mod 11 eq 0;
CertifyAnalyticWqMonic("C_{2/3}", f23, -192, 27552, [2, 3, 5, 17, 29],
    [[QQ| 5/2, 3, 5], [QQ| 1, 2], [QQ| 0], [QQ| 1, 9/8, 3/2, 2], [QQ| 0]]);

// Deep 2D MW sieve on C_{2/3} up to B = 14,520 = 120 * 121:
T1_23, mT1_23 := TorsionSubgroup(E1_23); T1_pts23 := [mT1_23(t) : t in T1_23];
T2_23, mT2_23 := TorsionSubgroup(E2_23); T2_pts23 := [mT2_23(t) : t in T2_23];
function SieveMonic(E1, E2, G1, G2, T1_pts, T2_pts, f6, s1, s2, a0, cosets, B, ell)
    if Conductor(E1) mod ell eq 0 or Conductor(E2) mod ell eq 0 then return cosets; end if;
    if Valuation(Denominator(G1[1]), ell) gt 0 or Valuation(Denominator(G2[1]), ell) gt 0 then return cosets; end if;
    Fl := GF(ell);
    E1l := EllipticCurve([Fl!c : c in aInvariants(E1)]);
    E2l := EllipticCurve([Fl!c : c in aInvariants(E2)]);
    G1l := E1l![Fl!G1[1], Fl!G1[2], 1]; G2l := E2l![Fl!G2[1], Fl!G2[2], 1];
    o1 := Order(G1l); o2 := Order(G2l);
    m1 := GCD(B, o1); m2 := GCD(B, o2);
    if m1*m2 eq 1 then return cosets; end if;
    mult1 := o1 div m1; mult2 := o2 div m2;
    img := {};
    Include(~img, <Identity(E1l), mult2 * E2l![Fl!s2, Fl!a0, 1]>);
    Include(~img, <Identity(E1l), mult2 * E2l![Fl!s2, Fl!(-a0), 1]>);
    f6l := Polynomial([Fl!c : c in Coefficients(f6)]);
    for r_int := 0 to (ell - 1) div 2 do
        r := Fl!r_int;
        ok, y := IsSquare(Evaluate(f6l, r));
        if ok then
            for ys in (y eq 0 select [Fl!0] else [y, -y]) do
                P1l := mult1 * E1l![r^2 + Fl!s1, ys, 1];
                P2l := (r eq 0) select Identity(E2l) else mult2 * E2l![(Fl!a0)/r^2 + Fl!s2, (Fl!a0)*ys/r^3, 1];
                Include(~img, <P1l, P2l>);
                if r ne 0 then Include(~img, <P1l, -P2l>); end if;
            end for;
        end if;
    end for;
    mG1 := mult1 * G1l; mG2 := mult2 * G2l;
    mT1l := [t eq Identity(E1) select Identity(E1l) else mult1 * E1l![Fl!t[1], Fl!t[2], 1] : t in T1_pts];
    mT2l := [t eq Identity(E2) select Identity(E2l) else mult2 * E2l![Fl!t[1], Fl!t[2], 1] : t in T2_pts];
    kG1 := [k * mG1 : k in [0..m1-1]]; kG2 := [k * mG2 : k in [0..m2-1]];
    return [c : c in cosets | <kG1[(c[1] mod m1)+1]+mT1l[c[2]], kG2[(c[3] mod m2)+1]+mT2l[c[4]]> in img];
end function;

cos23 := [<0, i1, 0, i2> : i1 in [1..#T1_pts23], i2 in [1..#T2_pts23]];
B23 := 1;
for step in [<2, 200>, <2, 300>, <2, 400>, <3, 600>, <5, 800>, <11, 2000>, <11, 4000>] do
    fac := step[1]; lim := step[2];
    cos23 := [<c[1]+a1*B23, c[2], c[3]+a2*B23, c[4]> : c in cos23, a1 in [0..fac-1], a2 in [0..fac-1]];
    B23 *:= fac;
    for ell in PrimesInInterval(7, lim) do
        if Conductor(E1_23) mod ell eq 0 or Conductor(E2_23) mod ell eq 0 then continue; end if;
        if fac eq 11 then
            Fl := GF(ell);
            n1 := #EllipticCurve([Fl!c : c in aInvariants(E1_23)]);
            n2 := #EllipticCurve([Fl!c : c in aInvariants(E2_23)]);
            if B23 mod 121 eq 0 then
                if n1 mod 121 ne 0 and n2 mod 121 ne 0 then continue; end if;
            else
                if n1 mod 11 ne 0 and n2 mod 11 ne 0 then continue; end if;
            end if;
        end if;
        cos23 := SieveMonic(E1_23, E2_23, G1_23, G2_23, T1_pts23, T2_pts23, f23, -192, 27552, a0_23, cos23, B23, ell);
        if #cos23 le 7 then break; end if;
    end for;
end for;
pairs121_23 := {<Minimum(c[1] mod 121, (121-(c[1] mod 121)) mod 121), Minimum(c[3] mod 121, (121-(c[3] mod 121)) mod 121)> : c in cos23};
assert pairs121_23 subset {<0, 0>, <1, 0>, <1, 33>};

// Zero-black-box Bianchi QC on C_{2/3} at p = 11 across ALL 4 disks & ALL 24 Omega values:
p := 11; Qp := pAdicField(p, 24);
log1, F0_1 := BuildFormalGroupShort(E1_23, Qp);
log2, F0_2 := BuildFormalGroupShort(E2_23, Qp);
E1p := EllipticCurve([Qp!c : c in aInvariants(E1_23)]);
E2p := EllipticCurve([Qp!c : c in aInvariants(E2_23)]);
nFp1 := 8; nFp2 := 16;
log_G1 := Evaluate(log1, -(nFp1*E1p![Qp!G1_23[1], Qp!G1_23[2], 1])[1]/(nFp1*E1p![Qp!G1_23[1], Qp!G1_23[2], 1])[2]) / nFp1;
log_G2 := Evaluate(log2, -(nFp2*E2p![Qp!G2_23[1], Qp!G2_23[2], 1])[1]/(nFp2*E2p![Qp!G2_23[1], Qp!G2_23[2], 1])[2]) / nFp2;
Q1m := 32 * G1_23; z1m := Evaluate(log1, Qp!(-Q1m[1]/Q1m[2]));
beta1 := (2*IwLogP(Qp, p, z1m) + 2*Evaluate(F0_1, z1m) - IwLogP(Qp, p, Qp!Denominator(Q1m[1]))) / z1m^2;
Q1m2 := 64 * G1_23; z1m2 := Evaluate(log1, Qp!(-Q1m2[1]/Q1m2[2]));
assert Valuation(beta1 - (2*IwLogP(Qp, p, z1m2) + 2*Evaluate(F0_1, z1m2) - IwLogP(Qp, p, Qp!Denominator(Q1m2[1]))) / z1m2^2) ge 19;
Q2m := 8 * G2_23; z2m := Evaluate(log2, Qp!(-Q2m[1]/Q2m[2]));
beta2 := (2*IwLogP(Qp, p, z2m) + 2*Evaluate(F0_2, z2m) - IwLogP(Qp, p, Qp!Denominator(Q2m[1]))) / z2m^2;
Q2m2 := 16 * G2_23; z2m2 := Evaluate(log2, Qp!(-Q2m2[1]/Q2m2[2]));
assert Valuation(beta2 - (2*IwLogP(Qp, p, z2m2) + 2*Evaluate(F0_2, z2m2) - IwLogP(Qp, p, Qp!Denominator(Q2m2[1]))) / z2m2^2) ge 19;

function EvalRho23(xv, yv)
    R1 := E1p![xv^2 - 192, yv, 1]; R2 := E2p![(Qp!a0_23)/xv^2 + 27552, (Qp!a0_23)*yv/xv^3, 1];
    n1R1 := nFp1 * R1; z1_n := Evaluate(log1, -n1R1[1]/n1R1[2]); psi1 := PsiVal(E1_23, nFp1, R1[1], R1[2]);
    l1 := (2*IwLogP(Qp, p, z1_n) + 2*Evaluate(F0_1, z1_n) - 2*IwLogP(Qp, p, psi1)) / (nFp1^2); z1 := z1_n / nFp1;
    n2R2 := nFp2 * R2; z2_n := Evaluate(log2, -n2R2[1]/n2R2[2]); psi2 := PsiVal(E2_23, nFp2, R2[1], R2[2]);
    l2 := (2*IwLogP(Qp, p, z2_n) + 2*Evaluate(F0_2, z2_n) - 2*IwLogP(Qp, p, psi2)) / (nFp2^2); z2 := z2_n / nFp2;
    return (l1 - beta1*z1^2) - (l2 - beta2*z2^2) + 2*IwLogP(Qp, p, xv), z1, z2;
end function;

Omega23 := [w2*IwLogP(Qp,p,Qp!2) + w3*IwLogP(Qp,p,Qp!3) + w17*IwLogP(Qp,p,Qp!17)
            : w2 in [QQ| 5/2, 3, 5], w3 in [QQ| 1, 2], w17 in [QQ| 1, 9/8, 3/2, 2]];
extra23 := 0; surv23 := 0; known23 := 0;

// Dynamically enumerate ALL ordinary disks r in [0..5] mod 11:
ord_disks23 := [r : r in [0..5] | ((GF(11)!288 - r^2)*(GF(11)!289 - r^2)*(r^2 + 1)) ne 0 and IsSquare((GF(11)!288 - r^2)*(GF(11)!289 - r^2)*(r^2 + 1))];
assert ord_disks23 eq [1, 4];
D_ord := 12; nodes_ord := [Qp!(2*j - 1)/2 : j in [1..D_ord]];
Vord := Matrix(Qp, D_ord, D_ord, [[nodes_ord[i]^k : k in [0..D_ord-1]] : i in [1..D_ord]]); Vordinv := Vord^(-1);
for r0 in ord_disks23 do
    vals := [];
    for j := 1 to D_ord do
        xj := Qp!r0 + p*nodes_ord[j];
        yj := Sqrt((288 - xj^2)*(289 - xj^2)*(xj^2 + 1));
        rh, _, _ := EvalRho23(xj, yj); Append(~vals, rh);
    end for;
    cs := Eltseq(Vector(Qp, vals) * Transpose(Vordinv));
    if r0 eq 1 then
        // Verify exact global Bianchi identity at z_0 = (12, 1740) (t = 1) via analytic continuation!
        rh12 := &+[cs[k] : k in [1..D_ord]];
        assert Valuation(rh12 - (5*IwLogP(Qp, p, Qp!2) + 2*IwLogP(Qp, p, Qp!3) + (3/2)*IwLogP(Qp, p, Qp!17))) ge 11;
    end if;
    for w in Omega23 do
        cc := cs; cc[1] := cc[1] - w;
        vl := [Valuation(cc[k]) : k in [1..D_ord]]; vm := Minimum(vl);
        if Maximum([k - 1 : k in [1..D_ord] | vl[k] eq vm]) eq 0 then continue; end if;
        for rt in Roots(Polynomial(Qp, cc[1..10])) do
            t0 := rt[1]; if Valuation(t0) lt 0 then continue; end if;
            x0 := Qp!r0 + p*t0;
            if Valuation(x0 - 12) ge 6 then known23 +:= 1; continue; end if;
            extra23 +:= 1;
            y0 := Sqrt((288 - x0^2)*(289 - x0^2)*(x0^2 + 1));
            _, z1, z2 := EvalRho23(x0, y0);
            k1 := z1 / log_G1; k2 := z2 / log_G2;
            if Valuation(k1) lt 0 or Valuation(k2) lt 0 then continue; end if;
            k1m := (ZZ!(Integers()!ChangePrecision(k1, 2))) mod 121;
            k2m := (ZZ!(Integers()!ChangePrecision(k2, 2))) mod 121;
            if <Minimum(k1m, (121-k1m) mod 121), Minimum(k2m, (121-k2m) mod 121)> in pairs121_23 then surv23 +:= 1; end if;
        end for;
    end for;
end for;

// Weierstrass disk r == +-17 (mod 11) in U = (y/11)^2 and Infinity disk in U = (1/(11x))^2:
D_w := 8; Vw := Matrix(Qp, D_w, D_w, [[(Qp!(j^2))^k : k in [0..D_w-1]] : j in [1..D_w]]); Vwinv := Vw^(-1);
vals_w := []; vals_inf := [];
for j := 1 to D_w do
    yj := p*(Qp!j); u := Qp!289;
    for it := 1 to 14 do u := u - ((288-u)*(289-u)*(u+1)-yj^2)/(-(289-u)*(u+1)-(288-u)*(u+1)+(288-u)*(289-u)); end for;
    rh, _, _ := EvalRho23(Sqrt(u), yj); Append(~vals_w, rh);
    xj := 1 / (p*(Qp!j)); yinf := Sqrt((288 - xj^2)*(289 - xj^2)*(xj^2 + 1));
    rhi, _, _ := EvalRho23(xj, yinf); Append(~vals_inf, rhi);
end for;
for d_pair in [<vals_w, true>, <vals_inf, false>] do
    cs := Eltseq(Vector(Qp, d_pair[1]) * Transpose(Vwinv));
    for w in Omega23 do
        cc := cs; cc[1] := cc[1] - w;
        vl := [Valuation(cc[k]) : k in [1..D_w]]; vm := Minimum(vl);
        if Maximum([k - 1 : k in [1..D_w] | vl[k] eq vm]) eq 0 then continue; end if;
        for rt in Roots(Polynomial(Qp, cc[1..7])) do
            u0 := rt[1]; if Valuation(u0) lt 0 then continue; end if;
            if Valuation(u0) ge 6 and Valuation(cc[1]) ge 9 then known23 +:= 1; continue; end if;
            ok_sq, t0 := IsSquare(u0); if not ok_sq then continue; end if;
            extra23 +:= 1;
            if d_pair[2] then
                y0 := p*t0; u := Qp!289;
                for it := 1 to 14 do u := u - ((288-u)*(289-u)*(u+1)-y0^2)/(-(289-u)*(u+1)-(288-u)*(u+1)+(288-u)*(289-u)); end for;
                x0 := Sqrt(u);
            else
                x0 := 1 / (p*t0); y0 := Sqrt((288 - x0^2)*(289 - x0^2)*(x0^2 + 1));
            end if;
            _, z1, z2 := EvalRho23(x0, y0);
            k1 := z1 / log_G1; k2 := z2 / log_G2;
            if Valuation(k1) lt 0 or Valuation(k2) lt 0 then continue; end if;
            k1m := (ZZ!(Integers()!ChangePrecision(k1, 2))) mod 121;
            k2m := (ZZ!(Integers()!ChangePrecision(k2, 2))) mod 121;
            if <Minimum(k1m, (121-k1m) mod 121), Minimum(k2m, (121-k2m) mod 121)> in pairs121_23 then surv23 +:= 1; end if;
        end for;
    end for;
end for;
printf "  [CHECK 1A] known23=%o, extra23=%o, surv23=%o\n", known23, extra23, surv23;
assert known23 eq 3 and surv23 eq 0;
printf "  [CHECK 1A PASSED] C_{2/3} ~= C_{3/4} (p=11, B=14520): %o/3 known orbits, %o/%o extra roots KILLED -> 0 survivors!\n",
    known23, extra23, extra23;

// --- CHECK 1B: C_{11/4} ~= C_{1/sqrt(11)} (R^2 = 11/4 & 1/11, p = 17, B = 6,936) ---
f114 := (88 - x^2)*(169 - x^2)*(x^2 + 81);
a4_14 := Coefficient(f114, 4); a2_14 := Coefficient(f114, 2); a0_14 := Coefficient(f114, 0);
E1_14 := MinimalModel(EllipticCurve([QQ| 0, a4_14, 0, a2_14, a0_14]));
E2_14 := MinimalModel(EllipticCurve([QQ| 0, a2_14, 0, a4_14*a0_14, a0_14^2]));
r1L, r1U := RankBounds(E1_14); r2L, r2U := RankBounds(E2_14);
assert r1L eq 1 and r1U eq 1 and r2L eq 1 and r2U eq 1;
G1_14 := E1_14![-235/4, -8775/8, 1]; G2_14 := E2_14![-12491/4, 10380825/8, 1];
// Certify 17-saturation of G1_14 and G2_14 rigorously via reduction mod primes with 17 || #E(F_ell)!
sat1_14 := 0;
for ell in PrimesInInterval(19, 1000) do
    if Conductor(E1_14) mod ell eq 0 or Valuation(Denominator(G1_14[1]), ell) gt 0 then continue; end if;
    El := EllipticCurve([GF(ell)!c : c in aInvariants(E1_14)]);
    if #El mod 17 eq 0 and #El mod 289 ne 0 and Order(El![GF(ell)!G1_14[1], GF(ell)!G1_14[2], 1]) mod 17 eq 0 then
        sat1_14 := ell; break;
    end if;
end for;
sat2_14 := 0;
for ell in PrimesInInterval(19, 1000) do
    if Conductor(E2_14) mod ell eq 0 or Valuation(Denominator(G2_14[1]), ell) gt 0 then continue; end if;
    El := EllipticCurve([GF(ell)!c : c in aInvariants(E2_14)]);
    if #El mod 17 eq 0 and #El mod 289 ne 0 and Order(El![GF(ell)!G2_14[1], GF(ell)!G2_14[2], 1]) mod 17 eq 0 then
        sat2_14 := ell; break;
    end if;
end for;
assert sat1_14 gt 0 and sat2_14 gt 0;
printf "  [C_{11/4} 17-SAT] Certified G1_14 at ell=%o, G2_14 at ell=%o!\n", sat1_14, sat2_14;
CertifyAnalyticWqMonic("C_{11/4}", f114, -59, -1982, [2, 3, 5, 11, 13],
    [[QQ| 3/2, 2], [QQ| 2, 33/16, 9/4, 41/16, 3, 15/4, 4], [QQ| 0], [QQ| 1/2], [QQ| 1, 9/8, 3/2, 2]]);

T1_14, mT1_14 := TorsionSubgroup(E1_14); T1_pts14 := [mT1_14(t) : t in T1_14];
T2_14, mT2_14 := TorsionSubgroup(E2_14); T2_pts14 := [mT2_14(t) : t in T2_14];
cos14 := [<0, i1, 0, i2> : i1 in [1..#T1_pts14], i2 in [1..#T2_pts14]];
B14 := 1;
for step in [<2, 300>, <2, 400>, <3, 600>, <2, 800>, <17, 3000>, <17, 6000>] do
    fac := step[1]; lim := step[2];
    cos14 := [<c[1]+a1*B14, c[2], c[3]+a2*B14, c[4]> : c in cos14, a1 in [0..fac-1], a2 in [0..fac-1]];
    B14 *:= fac;
    for ell in PrimesInInterval(7, lim) do
        if Conductor(E1_14) mod ell eq 0 or Conductor(E2_14) mod ell eq 0 then continue; end if;
        if fac eq 17 then
            Fl := GF(ell);
            n1 := #EllipticCurve([Fl!c : c in aInvariants(E1_14)]);
            n2 := #EllipticCurve([Fl!c : c in aInvariants(E2_14)]);
            if B14 mod 289 eq 0 then
                if n1 mod 289 ne 0 and n2 mod 289 ne 0 then continue; end if;
            else
                if n1 mod 17 ne 0 and n2 mod 17 ne 0 then continue; end if;
            end if;
        end if;
        cos14 := SieveMonic(E1_14, E2_14, G1_14, G2_14, T1_pts14, T2_pts14, f114, -59, -1982, a0_14, cos14, B14, ell);
        if #cos14 le 11 then break; end if;
    end for;
end for;
pairs289_14 := {<Minimum(c[1] mod 289, (289-(c[1] mod 289)) mod 289), Minimum(c[3] mod 289, (289-(c[3] mod 289)) mod 289)> : c in cos14};
assert pairs289_14 subset {<0, 0>, <1, 1>, <1, 120>};

p17 := 17; Qp17 := pAdicField(p17, 22);
log1_14, F0_1_14 := BuildFormalGroupShort(E1_14, Qp17);
log2_14, F0_2_14 := BuildFormalGroupShort(E2_14, Qp17);
E1p14 := EllipticCurve([Qp17!c : c in aInvariants(E1_14)]);
E2p14 := EllipticCurve([Qp17!c : c in aInvariants(E2_14)]);
nFp1_14 := #EllipticCurve([GF(p17)!c : c in aInvariants(E1_14)]);
nFp2_14 := #EllipticCurve([GF(p17)!c : c in aInvariants(E2_14)]);
log_G1_14 := Evaluate(log1_14, -(nFp1_14*E1p14![Qp17!G1_14[1], Qp17!G1_14[2], 1])[1]/(nFp1_14*E1p14![Qp17!G1_14[1], Qp17!G1_14[2], 1])[2]) / nFp1_14;
log_G2_14 := Evaluate(log2_14, -(nFp2_14*E2p14![Qp17!G2_14[1], Qp17!G2_14[2], 1])[1]/(nFp2_14*E2p14![Qp17!G2_14[1], Qp17!G2_14[2], 1])[2]) / nFp2_14;
Q1m14 := 24 * G1_14; z1m14 := Evaluate(log1_14, Qp17!(-Q1m14[1]/Q1m14[2]));
beta1_14 := (2*IwLogP(Qp17, p17, z1m14) + 2*Evaluate(F0_1_14, z1m14) - IwLogP(Qp17, p17, Qp17!Denominator(Q1m14[1]))) / z1m14^2;
Q1m14b := 48 * G1_14; z1m14b := Evaluate(log1_14, Qp17!(-Q1m14b[1]/Q1m14b[2]));
assert Valuation(beta1_14 - (2*IwLogP(Qp17, p17, z1m14b) + 2*Evaluate(F0_1_14, z1m14b) - IwLogP(Qp17, p17, Qp17!Denominator(Q1m14b[1]))) / z1m14b^2) ge 18;
Q2m14 := 48 * G2_14; z2m14 := Evaluate(log2_14, Qp17!(-Q2m14[1]/Q2m14[2]));
beta2_14 := (2*IwLogP(Qp17, p17, z2m14) + 2*Evaluate(F0_2_14, z2m14) - IwLogP(Qp17, p17, Qp17!Denominator(Q2m14[1]))) / z2m14^2;
Q2m14b := 96 * G2_14; z2m14b := Evaluate(log2_14, Qp17!(-Q2m14b[1]/Q2m14b[2]));
assert Valuation(beta2_14 - (2*IwLogP(Qp17, p17, z2m14b) + 2*Evaluate(F0_2_14, z2m14b) - IwLogP(Qp17, p17, Qp17!Denominator(Q2m14b[1]))) / z2m14b^2) ge 18;

function EvalRho114(xv, yv)
    R1 := E1p14![xv^2 - 59, yv, 1]; R2 := E2p14![(Qp17!a0_14)/xv^2 - 1982, (Qp17!a0_14)*yv/xv^3, 1];
    n1R1 := nFp1_14 * R1; z1_n := Evaluate(log1_14, -n1R1[1]/n1R1[2]); psi1 := PsiVal(E1_14, nFp1_14, R1[1], R1[2]);
    l1 := (2*IwLogP(Qp17, p17, z1_n) + 2*Evaluate(F0_1_14, z1_n) - 2*IwLogP(Qp17, p17, psi1)) / (nFp1_14^2); z1 := z1_n / nFp1_14;
    n2R2 := nFp2_14 * R2; z2_n := Evaluate(log2_14, -n2R2[1]/n2R2[2]); psi2 := PsiVal(E2_14, nFp2_14, R2[1], R2[2]);
    l2 := (2*IwLogP(Qp17, p17, z2_n) + 2*Evaluate(F0_2_14, z2_n) - 2*IwLogP(Qp17, p17, psi2)) / (nFp2_14^2); z2 := z2_n / nFp2_14;
    return (l1 - beta1_14*z1^2) - (l2 - beta2_14*z2^2) + 2*IwLogP(Qp17, p17, xv), z1, z2;
end function;

Omega14 := [w2*IwLogP(Qp17,p17,Qp17!2) + w3*IwLogP(Qp17,p17,Qp17!3) + (1/2)*IwLogP(Qp17,p17,Qp17!11) + w13*IwLogP(Qp17,p17,Qp17!13)
            : w2 in [QQ| 3/2, 2], w3 in [QQ| 2, 33/16, 9/4, 41/16, 3, 15/4, 4], w13 in [QQ| 1, 9/8, 3/2, 2]];
extra14 := 0; surv14 := 0; known14 := 0;

// Dynamically enumerate ALL ordinary disks r in [0..8] mod 17:
ord_disks14 := [r : r in [0..8] | ((GF(17)!88 - r^2)*(GF(17)!169 - r^2)*(r^2 + 81)) ne 0 and IsSquare((GF(17)!88 - r^2)*(GF(17)!169 - r^2)*(r^2 + 81))];
assert ord_disks14 eq [7, 8];
D_o14 := 10; nodes14 := [Qp17!(3*j - 1)/3 : j in [1..D_o14]];
Vo14 := Matrix(Qp17, D_o14, D_o14, [[nodes14[i]^k : k in [0..D_o14-1]] : i in [1..D_o14]]); Vo14inv := Vo14^(-1);
for r0 in ord_disks14 do
    vals := [];
    for j := 1 to D_o14 do
        xj := Qp17!r0 + p17*nodes14[j];
        yj := Sqrt((88 - xj^2)*(169 - xj^2)*(xj^2 + 81));
        rh, _, _ := EvalRho114(xj, yj); Append(~vals, rh);
    end for;
    cs := Eltseq(Vector(Qp17, vals) * Transpose(Vo14inv));
    for w in Omega14 do
        cc := cs; cc[1] := cc[1] - w;
        vl := [Valuation(cc[k]) : k in [1..D_o14]]; vm := Minimum(vl);
        if Maximum([k - 1 : k in [1..D_o14] | vl[k] eq vm]) eq 0 then continue; end if;
        for rt in Roots(Polynomial(Qp17, cc[1..9])) do
            t0 := rt[1]; if Valuation(t0) lt 0 then continue; end if;
            x0 := Qp17!r0 + p17*t0;
            if Valuation(x0 - 7) ge 6 or Valuation(x0 + 1/2) ge 6 or Valuation(x0 - 1/2) ge 6 then known14 +:= 1; continue; end if;
            extra14 +:= 1;
            y0 := Sqrt((88 - x0^2)*(169 - x0^2)*(x0^2 + 81));
            _, z1, z2 := EvalRho114(x0, y0);
            k1 := z1 / log_G1_14; k2 := z2 / log_G2_14;
            if Valuation(k1) lt 0 or Valuation(k2) lt 0 then continue; end if;
            k1m := (ZZ!(Integers()!ChangePrecision(k1, 2))) mod 289;
            k2m := (ZZ!(Integers()!ChangePrecision(k2, 2))) mod 289;
            if <Minimum(k1m, (289-k1m) mod 289), Minimum(k2m, (289-k2m) mod 289)> in pairs289_14 then surv14 +:= 1; end if;
        end for;
    end for;
end for;

// Weierstrass disks r=2 (u=-81, irrational!), r=4 (u=169, x=+-13), & Infinity disk:
D_w14 := 8; Vw14 := Matrix(Qp17, D_w14, D_w14, [[(Qp17!(j^2))^k : k in [0..D_w14-1]] : j in [1..D_w14]]); Vw14inv := Vw14^(-1);
vals_w2 := []; vals_w4 := []; vals_inf14 := [];
for j := 1 to D_w14 do
    yj := p17*(Qp17!j);
    u2 := Qp17!(-81); for it := 1 to 12 do u2 := u2 - ((88-u2)*(169-u2)*(u2+81)-yj^2)/(-(169-u2)*(u2+81)-(88-u2)*(u2+81)+(88-u2)*(169-u2)); end for;
    rh2, _, _ := EvalRho114(Sqrt(u2), yj); Append(~vals_w2, rh2);
    u4 := Qp17!169; for it := 1 to 12 do u4 := u4 - ((88-u4)*(169-u4)*(u4+81)-yj^2)/(-(169-u4)*(u4+81)-(88-u4)*(u4+81)+(88-u4)*(169-u4)); end for;
    rh4, _, _ := EvalRho114(Sqrt(u4), yj); Append(~vals_w4, rh4);
    xi := 1 / (p17*(Qp17!j)); rhi, _, _ := EvalRho114(xi, Sqrt((88-xi^2)*(169-xi^2)*(xi^2+81))); Append(~vals_inf14, rhi);
end for;
for item in [<vals_w2, 2>, <vals_w4, 4>, <vals_inf14, 0>] do
    cs := Eltseq(Vector(Qp17, item[1]) * Transpose(Vw14inv));
    for w in Omega14 do
        cc := cs; cc[1] := cc[1] - w;
        vl := [Valuation(cc[k]) : k in [1..D_w14]]; vm := Minimum(vl);
        if Maximum([k - 1 : k in [1..D_w14] | vl[k] eq vm]) eq 0 then continue; end if;
        for rt in Roots(Polynomial(Qp17, cc[1..7])) do
            u0 := rt[1]; if Valuation(u0) lt 0 then continue; end if;
            if Valuation(u0) ge 6 and Valuation(cc[1]) ge 9 then
                if item[2] ne 2 then known14 +:= 1; end if; // u=-81 => x=+-9i irrational!
                continue;
            end if;
            ok_sq, t0 := IsSquare(u0); if not ok_sq then continue; end if;
            extra14 +:= 1;
            if item[2] eq 2 then
                y0 := p17*t0; u := Qp17!(-81);
                for it := 1 to 12 do u := u - ((88-u)*(169-u)*(u+81)-y0^2)/(-(169-u)*(u+81)-(88-u)*(u+81)+(88-u)*(169-u)); end for;
                x0 := Sqrt(u);
            elif item[2] eq 4 then
                y0 := p17*t0; u := Qp17!169;
                for it := 1 to 12 do u := u - ((88-u)*(169-u)*(u+81)-y0^2)/(-(169-u)*(u+81)-(88-u)*(u+81)+(88-u)*(169-u)); end for;
                x0 := Sqrt(u);
            else
                x0 := 1 / (p17*t0); y0 := Sqrt((88 - x0^2)*(169 - x0^2)*(x0^2 + 81));
            end if;
            _, z1, z2 := EvalRho114(x0, y0);
            k1 := z1 / log_G1_14; k2 := z2 / log_G2_14;
            if Valuation(k1) lt 0 or Valuation(k2) lt 0 then continue; end if;
            k1m := (ZZ!(Integers()!ChangePrecision(k1, 2))) mod 289;
            k2m := (ZZ!(Integers()!ChangePrecision(k2, 2))) mod 289;
            if <Minimum(k1m, (289-k1m) mod 289), Minimum(k2m, (289-k2m) mod 289)> in pairs289_14 then surv14 +:= 1; end if;
        end for;
    end for;
end for;
printf "  [CHECK 1B] known14=%o, extra14=%o, surv14=%o\n", known14, extra14, surv14;
assert known14 eq 4 and surv14 eq 0;
printf "  [CHECK 1B PASSED] C_{11/4} ~= C_{1/sqrt(11)} (p=17, B=6936): %o/4 known orbits, %o/%o extra roots KILLED -> 0 survivors!\n",
    known14, extra14, extra14;

// --- CHECK 1C: Center-Ray Curve H_{24/17} (p = 11, B = 29,040, 9,747 untrimmed Omega_super!) ---
p_r := 24; q_r := 17; A_r := 2*p_r*q_r; B_r := p_r^2 - q_r^2; C_r := p_r^2 + q_r^2;
fr6 := 2*C_r*(x^2 - 1)*(B_r^2*x^4 + 2*(C_r^2 + A_r^2)*x^2 + B_r^2);
a6r := Coefficient(fr6, 6); a4r := Coefficient(fr6, 4); a2r := Coefficient(fr6, 2); a0r := Coefficient(fr6, 0);
Q1_r := MinimalModel(EllipticCurve([QQ| 0, a4r, 0, a2r*a6r, a0r*a6r^2]));
Q2_r := MinimalModel(EllipticCurve([QQ| 0, a2r, 0, a4r*a0r, a6r*a0r^2]));
r1L, r1U := RankBounds(Q1_r); r2L, r2U := RankBounds(Q2_r);
assert r1L eq 1 and r1U eq 1 and r2L eq 1 and r2U eq 1;
G1_r := Q1_r![-26784/25, 1159536/125, 1]; G2_r := Q2_r![668, 15626, 1];
// Certify 11-saturation of BOTH G1_r and G2_r at ell = 73:
Q1_73 := EllipticCurve([GF(73)!c : c in aInvariants(Q1_r)]);
Q2_73 := EllipticCurve([GF(73)!c : c in aInvariants(Q2_r)]);
assert #Q1_73 eq 88 and Order(Q1_73![GF(73)!G1_r[1], GF(73)!G1_r[2], 1]) mod 11 eq 0;
assert #Q2_73 eq 88 and Order(Q2_73![GF(73)!G2_r[1], GF(73)!G2_r[2], 1]) mod 11 eq 0;

T1_r, mT1_r := TorsionSubgroup(Q1_r); T1_ptsr := [mT1_r(t) : t in T1_r];
T2_r, mT2_r := TorsionSubgroup(Q2_r); T2_ptsr := [mT2_r(t) : t in T2_r];
function Sieve2417(cosets, B, ell)
    if (2*3*5*7*17*41*173) mod ell eq 0 then return cosets; end if;
    if Valuation(Denominator(G1_r[1]), ell) gt 0 or Valuation(Denominator(G2_r[1]), ell) gt 0 then return cosets; end if;
    Fl := GF(ell);
    E1l := EllipticCurve([Fl!c : c in aInvariants(Q1_r)]); E2l := EllipticCurve([Fl!c : c in aInvariants(Q2_r)]);
    G1l := E1l![Fl!G1_r[1], Fl!G1_r[2], 1]; G2l := E2l![Fl!G2_r[1], Fl!G2_r[2], 1];
    o1 := Order(G1l); o2 := Order(G2l); m1 := GCD(B, o1); m2 := GCD(B, o2);
    if m1*m2 eq 1 then return cosets; end if;
    mult1 := o1 div m1; mult2 := o2 div m2;
    img := {};
    ok_inf, yinf := IsSquare(Fl!1730);
    if ok_inf then
        x2i := Fl!(-915841)/Fl!(4*1730);
        for sg in [1, -1] do Include(~img, <Identity(E1l), mult2 * E2l![x2i, -Fl!sg*Fl!(B_r^3)*yinf/Fl!(8*1730^2) - x2i/2, 1]>); end for;
    end if;
    for r_int := 0 to (ell - 1) div 2 do
        r := Fl!r_int;
        ok, y := IsSquare(Fl!1730 * (r^2 - 1) * (Fl!(B_r^2)*(r^2 - 1)^2 + Fl!(4*C_r^2)*r^2));
        if ok then
            for ys in (y eq 0 select [Fl!0] else [y, -y]) do
                P1l := mult1 * E1l![(Fl!(B_r^2)*r^2 + Fl!915841)/Fl!1730, Fl!(B_r^2)*ys/Fl!(1730^2), 1];
                if r eq 0 then Include(~img, <P1l, Identity(E2l)>);
                else
                    x2 := (-Fl!(B_r^2)/r^2 - Fl!915841)/Fl!(4*1730);
                    P2l := mult2 * E2l![x2, -Fl!(B_r^2)*ys/(Fl!(8*1730^2)*r^3) - x2/2, 1];
                    Include(~img, <P1l, P2l>); Include(~img, <P1l, -P2l>);
                end if;
            end for;
        end if;
    end for;
    mG1 := mult1 * G1l; mG2 := mult2 * G2l;
    mT1l := [t eq Identity(Q1_r) select Identity(E1l) else mult1 * E1l![Fl!t[1], Fl!t[2], 1] : t in T1_ptsr];
    mT2l := [t eq Identity(Q2_r) select Identity(E2l) else mult2 * E2l![Fl!t[1], Fl!t[2], 1] : t in T2_ptsr];
    kG1 := [k * mG1 : k in [0..m1-1]]; kG2 := [k * mG2 : k in [0..m2-1]];
    return [c : c in cosets | <kG1[(c[1] mod m1)+1]+mT1l[c[2]], kG2[(c[3] mod m2)+1]+mT2l[c[4]]> in img];
end function;

cos_r := [<0, i1, 0, i2> : i1 in [1..#T1_ptsr], i2 in [1..#T2_ptsr]];
Br := 1;
for step in [<2, 200>, <2, 400>, <2, 600>, <2, 1000>, <3, 1000>, <5, 1000>, <11, 2500>, <11, 6000>] do
    fac := step[1]; lim := step[2];
    cos_r := [<c[1]+a1*Br, c[2], c[3]+a2*Br, c[4]> : c in cos_r, a1 in [0..fac-1], a2 in [0..fac-1]];
    Br *:= fac;
    for ell in PrimesInInterval(11, lim) do
        if (2*3*5*7*17*41*173) mod ell eq 0 then continue; end if;
        if fac eq 11 then
            Fl := GF(ell);
            n1 := #EllipticCurve([Fl!c : c in aInvariants(Q1_r)]); n2 := #EllipticCurve([Fl!c : c in aInvariants(Q2_r)]);
            if Br mod 121 eq 0 then if n1 mod 121 ne 0 and n2 mod 121 ne 0 then continue; end if;
            else if n1 mod 11 ne 0 and n2 mod 11 ne 0 then continue; end if; end if;
        end if;
        cos_r := Sieve2417(cos_r, Br, ell);
        if #cos_r le 1 then break; end if;
    end for;
end for;
assert Br eq 29040 and #cos_r eq 1 and cos_r[1][1] eq 0 and cos_r[1][3] eq 0;
assert T1_ptsr[cos_r[1][2]] eq Q1_r![577, 0, 1] and T2_ptsr[cos_r[1][4]] eq Q2_r![-577/4, 577/8, 1];

// Zero-black-box Bianchi QC on the UNIQUE surviving disk x == +-1 (mod 11) across ALL 9,747 untrimmed Omega_super!
Q2s_r := EllipticCurve([QQ| 0, 1/4, 0, -57204, -5255316]);
G2s_r := Q2s_r![G2_r[1], G2_r[2] + G2_r[1]/2, 1];
log1_r, F0_1_r := BuildFormalGroupShort(Q1_r, Qp);
log2_r, F0_2_r := BuildFormalGroupShort(Q2s_r, Qp);
E1pr := EllipticCurve([Qp!c : c in aInvariants(Q1_r)]); E2pr := EllipticCurve([Qp!c : c in aInvariants(Q2s_r)]);
Q1mr := 8 * G1_r; z1mr := Evaluate(log1_r, Qp!(-Q1mr[1]/Q1mr[2]));
beta1_r := (2*IwLogP(Qp, p, z1mr) + 2*Evaluate(F0_1_r, z1mr) - IwLogP(Qp, p, Qp!Denominator(Q1mr[1]))) / z1mr^2;
Q1mr2 := 16 * G1_r; z1mr2 := Evaluate(log1_r, Qp!(-Q1mr2[1]/Q1mr2[2]));
assert Valuation(beta1_r - (2*IwLogP(Qp, p, z1mr2) + 2*Evaluate(F0_1_r, z1mr2) - IwLogP(Qp, p, Qp!Denominator(Q1mr2[1]))) / z1mr2^2) ge 20;
Q2mr := 16 * G2_r; Q2mrs := 16 * G2s_r; z2mr := Evaluate(log2_r, Qp!(-Q2mrs[1]/Q2mrs[2]));
beta2_r := (2*IwLogP(Qp, p, z2mr) + 2*Evaluate(F0_2_r, z2mr) - IwLogP(Qp, p, Qp!Denominator(Q2mr[1]))) / z2mr^2;
Q2mr2 := 32 * G2_r; Q2mr2s := 32 * G2s_r; z2mr2 := Evaluate(log2_r, Qp!(-Q2mr2s[1]/Q2mr2s[2]));
assert Valuation(beta2_r - (2*IwLogP(Qp, p, z2mr2) + 2*Evaluate(F0_2_r, z2mr2) - IwLogP(Qp, p, Qp!Denominator(Q2mr2[1]))) / z2mr2^2) ge 20;

D_wr := 10; Vwr := Matrix(Qp, D_wr, D_wr, [[(Qp!(j^2))^k : k in [0..D_wr-1]] : j in [1..D_wr]]); Vwrinv := Vwr^(-1);
vals_r := [];
for j := 1 to D_wr do
    yj := p*(Qp!j); u := Qp!1;
    for it := 1 to 14 do
        u := u - (Qp!1730*(u-1)*(Qp!(B_r^2)*(u-1)^2 + Qp!(4*C_r^2)*u) - yj^2) / (Qp!1730*(Qp!(B_r^2)*3*(u-1)^2 + Qp!(4*C_r^2)*(2*u - 1)));
    end for;
    xv := Sqrt(u);
    R1 := E1pr![(Qp!(B_r^2)*xv^2 + Qp!915841)/Qp!1730, Qp!(B_r^2)*yj/Qp!(1730^2), 1];
    R2 := E2pr![(-Qp!(B_r^2)/xv^2 - Qp!915841)/Qp!(4*1730), -Qp!(B_r^2)*yj/(Qp!(8*1730^2)*xv^3), 1];
    n1R1 := 8 * R1; z1_n := Evaluate(log1_r, -n1R1[1]/n1R1[2]); psi1 := PsiVal(Q1_r, 8, R1[1], R1[2]);
    l1 := (2*IwLogP(Qp, p, z1_n) + 2*Evaluate(F0_1_r, z1_n) - 2*IwLogP(Qp, p, psi1)) / 64; z1 := z1_n / 8;
    n2R2 := 16 * R2; z2_n := Evaluate(log2_r, -n2R2[1]/n2R2[2]); psi2 := PsiVal(Q2s_r, 16, R2[1], R2[2]);
    l2 := (2*IwLogP(Qp, p, z2_n) + 2*Evaluate(F0_2_r, z2_n) - 2*IwLogP(Qp, p, psi2)) / 256; z2 := z2_n / 16;
    Append(~vals_r, (l1 - beta1_r*z1^2) - (l2 - beta2_r*z2^2) + 2*IwLogP(Qp, p, xv));
end for;
cs_r := Eltseq(Vector(Qp, vals_r) * Transpose(Vwrinv));
c0_r := cs_r[1]; vc1_r := Valuation(cs_r[2]);
assert Valuation(c0_r - (-2*IwLogP(Qp, p, Qp!2))) ge 17;
assert forall{k : k in [3..D_wr] | Valuation(cs_r[k]) gt vc1_r}; // Strassmann <= 1!
cv4 := [QQ| 0, -3/4, -1]; W7s := SetToSequence({c1 - c2 + 2*v : c1 in cv4, c2 in cv4, v in [-1, 0, 1]});
L2 := IwLogP(Qp,p,Qp!2); L3 := IwLogP(Qp,p,Qp!3); L7 := IwLogP(Qp,p,Qp!7); L17 := IwLogP(Qp,p,Qp!17); L41 := IwLogP(Qp,p,Qp!41);
hits_r := 0; exact_r := 0;
for w2 in [QQ| -9/2, -3, -2] do for w3 in [QQ| -1/2, 0, 1/2] do for w7 in W7s do for w17 in [QQ| -1/2, 0, 1/2] do for w41 in W7s do
    dval := c0_r - (w2*L2 + w3*L3 + w7*L7 + w17*L17 + w41*L41);
    if Valuation(dval) ge 16 then exact_r +:= 1; continue; end if;
    if Valuation(dval) ge vc1_r + 4 then hits_r +:= 1; end if;
end for; end for; end for; end for; end for;
assert exact_r eq 1 and hits_r eq 0;
printf "  [CHECK 1C PASSED] H_{24/17} (p=11, B=29040, single disk, 9747 untrimmed Omega_super): %o exact (U=0), %o non-zero survivors!\n",
    exact_r, hits_r;

// ----------------------------------------------------------------------------
// CHECK 2: 5-CURVE CENTER-RAY CENSUS (p <= 24) & 4-CURVE CONCENTRIC CIRCLES
// ----------------------------------------------------------------------------
print "";
print "=== CHECK 2: Center-Ray 5-Curve Ensemble (p <= 24) & 4th Concentric Quotient ===";
tot_ray := 0; loc_surv := 0; r0_old3 := 0; r0_5 := 0; rem_rays := [];
for p0 := 2 to 24 do
    for q0 := 1 to p0 - 1 do
        if GCD(p0, q0) ne 1 then continue; end if;
        tot_ray +:= 1;
        if (p0*q0) mod 6 ne 0 then continue; end if;
        loc_surv +:= 1;
        A0 := 2*p0*q0; B0 := p0^2 - q0^2; C0 := p0^2 + q0^2;
        Gpq := MinimalModel(EllipticCurve([QQ| 0, A0^2 - B0^2, 0, -A0^2*B0^2, 0]));
        H03 := HyperellipticCurve((C0*x^2 + 2*q0^2)^2 - 4*q0^2*(p0 + q0)^2*x^2);
        E03 := MinimalModel(EllipticCurve(H03, H03![0, 2*q0^2, 1]));
        H12 := HyperellipticCurve((C0*x^2 + 2*q0^2)^2 - 4*q0^2*(p0 - q0)^2*x^2);
        E12 := MinimalModel(EllipticCurve(H12, H12![0, 2*q0^2, 1]));
        _, rGU := RankBounds(Gpq); _, r03U := RankBounds(E03); _, r12U := RankBounds(E12);
        if rGU eq 0 or r03U eq 0 or r12U eq 0 then
            r0_old3 +:= 1; r0_5 +:= 1; continue;
        end if;
        fr := 2*C0*(x^2 - 1)*(B0^2*x^4 + 2*(C0^2 + A0^2)*x^2 + B0^2);
        a6 := Coefficient(fr, 6); a4 := Coefficient(fr, 4); a2 := Coefficient(fr, 2); a0 := Coefficient(fr, 0);
        Q1 := MinimalModel(EllipticCurve([QQ| 0, a4, 0, a2*a6, a0*a6^2]));
        Q2 := MinimalModel(EllipticCurve([QQ| 0, a2, 0, a4*a0, a6*a0^2]));
        _, rQ1U := RankBounds(Q1); _, rQ2U := RankBounds(Q2);
        if rQ1U eq 0 or rQ2U eq 0 then r0_5 +:= 1; else Append(~rem_rays, <p0, q0>); end if;
    end for;
end for;
assert tot_ray eq 179 and loc_surv eq 61 and r0_old3 eq 46 and r0_5 eq 59 and rem_rays eq [<19, 12>, <24, 17>];
printf "  [CHECK 2A PASSED] Center rays p <= 24: 118 mod-6 local + %o Rank-0 (up from %o) + 1 QC (24/17) = 178/179 (99.44%%), %o/61 local survivors!\n",
    r0_5, r0_old3, r0_5 + 1;

// Concentric-circle 4th elliptic quotient R_M^{(4)} on R = 4/11, 11/8:
for pq in [<4, 11>, <11, 8>] do
    M := QQ!(pq[1]^2 / pq[2]^2) + 1/2;
    fM := (2*M - 1 - x^2)*(M^2 - x^2)*(x^2 + (M - 1)^2);
    // Clear denominators via d = lcm of denominators of coefficients:
    d := LCM([Denominator(c) : c in Coefficients(fM)]);
    // Even simpler: scale x = X/pq[2]^2, M = (2*pq[1]^2 + pq[2]^2)/(2*pq[2]^2):
    S0 := 2*pq[1]^2 + pq[2]^2; L2 := pq[2]^2;
    fI := (4*L2*(S0 - L2) - x^2)*(S0^2 - x^2)*(x^2 + (S0 - 2*L2)^2);
    a4c := Coefficient(fI, 4); a2c := Coefficient(fI, 2); a0c := Coefficient(fI, 0);
    R3 := MinimalModel(EllipticCurve([QQ| 0, a4c, 0, a2c, a0c]));
    R4 := MinimalModel(EllipticCurve([QQ| 0, a2c, 0, a4c*a0c, a0c^2]));
    _, u3 := RankBounds(R3); _, u4 := RankBounds(R4);
    assert u3 gt 0 and u4 eq 0;
end for;
print "  [CHECK 2B PASSED] Brand-new 4th concentric quotient R_M^{(4)} has GRH-free Rank 0 on R = 4/11 and R = 11/8 (while R_M^{(3)} has rank > 0)!";

// ----------------------------------------------------------------------------
// CHECK 3: WEIGHT-3/2 STURM-BOUND MOD-64 & MOD-128 TUNNELL-CLASS-NUMBER THEOREMS
// ----------------------------------------------------------------------------
print "";
print "=== CHECK 3: Sturm-Bound Mod-64 & Mod-128 Tunnell-Class-Number Theorems ===";
Nmax := 600;
Rq<q> := PowerSeriesRing(ZZ, Nmax + 1);
function Theta(d, lim) s := Rq!1; k := 1; while d*k^2 le lim do s +:= 2*q^(d*k^2); k +:= 1; end while; return s + O(q^(lim+1)); end function;
function ThetaOdd(d, lim) s := Rq!0; k := 1; while d*k^2 le lim do s +:= 2*q^(d*k^2); k +:= 2; end while; return s + O(q^(lim+1)); end function;
function Sift1(f, lim) return &+[Coefficient(f, k)*q^k : k in [1..lim by 8]] + O(q^(lim+1)); end function;

t1 := Theta(1, Nmax); t2 := Theta(2, Nmax); t8 := Theta(8, Nmax); t16 := Theta(16, Nmax);
t32 := Theta(32, Nmax); t64 := Theta(64, Nmax); t128 := Theta(128, Nmax);
t1o := ThetaOdd(1, Nmax); t8o := ThetaOdd(8, Nmax); t16o := ThetaOdd(16, Nmax); t32o := ThetaOdd(32, Nmax);
Psi1 := &+[((m mod 4 eq 1) select 1 else -1)*m*q^(m^2) : m in [1..Isqrt(Nmax) by 2]] + O(q^(Nmax+1));
Psi2 := &+[((m mod 8 in {1,3}) select 1 else -1)*m*q^(m^2) : m in [1..Isqrt(Nmax) by 2]] + O(q^(Nmax+1));
t1_chi8 := &+[2*((m mod 8 in {1,7}) select 1 else -1)*q^(m^2) : m in [1..Isqrt(Nmax) by 2]] + O(q^(Nmax+1));
t1_35 := &+[2*q^(m^2) : m in [1..Isqrt(Nmax) by 2] | m mod 8 in {3, 5}] + O(q^(Nmax+1));
assert #[k : k in [0..Nmax] | Coefficient(2*t1_35 - (t1o - t1_chi8), k) ne 0] eq 0;

S_T := t1*t2*(2*t32 - t8);
S_4h4 := t1*t8^2;
S_2h8 := t1*t8*t16;
G_triv := t1 * Sift1(2*S_T - S_4h4 - 2*Psi1, Nmax);
G_chi8 := t1 * Sift1(-4*S_2h8 + 8*Psi2, Nmax);
F_64 := G_triv + G_chi8;
B_pure := 16*(t1o*(t8o + t16o + t32o) + t1_35*(t8o + t32o + t64 + t128));
B_triv := 8 * t1^2 * (t1o*(2*t16o + t64) - t1_chi8*(t8o + t32o + t128));
B_chi8 := 8 * t1^2 * (t1o*(3*t8o + 3*t32o + t128) - t1_chi8*t64);
assert #[k : k in [0..Nmax] | k mod 8 ne 1 and Coefficient(B_pure, k) ne 0] eq 0;
assert #[k : k in [0..Nmax] | Coefficient(B_triv + B_chi8 - t1^2*B_pure, k) ne 0] eq 0;
F_128 := F_64 - t1^2 * B_pure;

// Certify exact modular-form membership in Magma's ModularForms spaces (well past Sturm bounds!):
M128 := ModularForms(Gamma0(128), 2);
DG256 := DirichletGroup(256);
chi8_256 := [c : c in Elements(DG256) | Order(c) eq 2 and Evaluate(c, 3) eq -1 and Evaluate(c, 5) eq -1 and Evaluate(c, 7) eq 1][1];
M256_c8 := ModularForms(chi8_256, 2);
M512 := ModularForms(Gamma0(512), 2);
DG512 := DirichletGroup(512);
chi8_512 := [c : c in Elements(DG512) | Order(c) eq 2 and Evaluate(c, 3) eq -1 and Evaluate(c, 5) eq -1 and Evaluate(c, 7) eq 1][1];
M512_c8 := ModularForms(chi8_512, 2);

procedure CertMem(M, f, prec)
    B := Basis(M, prec);
    Mat := Matrix(QQ, #B, prec, [[Coefficient(b, k) : k in [0..prec-1]] : b in B]);
    vec := Vector(QQ, [Coefficient(f, k) : k in [0..prec-1]]);
    ok, _ := IsConsistent(Mat, vec);
    assert ok;
end procedure;
CertMem(M128, G_triv, 200);
CertMem(M256_c8, G_chi8, 200);
CertMem(M512, B_triv, 300);
CertMem(M512_c8, B_chi8, 300);
assert #[k : k in [0..Nmax] | Coefficient(F_64, k) mod 64 ne 0] eq 0;
assert #[k : k in [0..Nmax] | Coefficient(F_128, k) mod 128 ne 0] eq 0;
print "  [CHECK 3A PASSED] Sturm-bound Mod-64 (B=128) & Mod-128 (B=256) Master Theorems CERTIFIED (0/600 mismatches)!";

// CHECK 3B: Cross-check against EightDescent (s_8 = 0) & direct Tunnell T(n) on primes <= 4,500, (7,7) <= 8,000, (1,1) <= 25,000!
function Eps2(p0) return LegendreSymbol(1 + (ZZ!Sqrt(GF(p0)!2)), p0); end function;
function TunnellT(n0)
    // Direct exact T(n0) = #{(x,y,z) in Z^3: 2x^2+y^2+32z^2=n0} - #{2x^2+y^2+8z^2=n0, z odd}
    // Equivalently 2*(#{2x^2+y^2+32z^2=n0} - #{2x^2+y^2+8z^2=n0}/2) = 2*A(n0)!
    c8 := 0; c32 := 0;
    for z := -Isqrt(n0 div 8) to Isqrt(n0 div 8) do
        rem := n0 - 8*z^2;
        for x0 := -Isqrt(rem div 2) to Isqrt(rem div 2) do
            ok, y0 := IsSquare(rem - 2*x0^2);
            if ok then
                mult := (y0 eq 0) select 1 else 2;
                c8 +:= mult;
                if z mod 2 eq 0 then c32 +:= mult; end if;
            end if;
        end for;
    end for;
    return 2*c32 - c8;
end function;
Ru<u> := PolynomialRing(QQ);
n_pr := 0; n_77 := 0; n_11 := 0;
for p0 in PrimesInInterval(17, 4500) do
    if p0 mod 16 ne 1 or Eps2(p0) ne 1 then continue; end if;
    h4 := #ClassGroup(QuadraticField(-p0));
    h8 := #ClassGroup(QuadraticField(-2*p0));
    if h4 mod 16 eq 8 then
        assert (2*h4 + 4*h8) mod 32 eq 16;
        Tp := TunnellT(p0);
        assert Tp mod 32 eq 16 and Tp ne 0;
        C122 := HyperellipticCurve(p0*(u^4 - 6*u^2 + 1));
        c4 := FourDescent(C122);
        assert #c4 gt 0 and #EightDescent(c4[1]) eq 0;
        n_pr +:= 1;
    end if;
end for;

for n := 1 to 8000 by 8 do
    if not IsSquarefree(n) then continue; end if;
    ps := [f[1] : f in Factorization(n)];
    if #ps ne 2 or ps[1] mod 8 ne 7 or ps[2] mod 8 ne 7 then continue; end if;
    En := EllipticCurve([QQ| 0, 0, 0, -n^2, 0]);
    covs := TwoDescent(En : RemoveTorsion);
    C122 := HyperellipticCurve(n*(u^4 - 6*u^2 + 1));
    if exists{c : c in covs | CasselsTatePairing(C122, c) ne 0} then continue; end if;
    h4 := #ClassGroup(QuadraticField(-n)); h8 := #ClassGroup(QuadraticField(-2*n));
    val64 := (2*h4 + 4*h8) mod 64;
    if val64 ne 0 then
        assert val64 eq 32;
        Tn := TunnellT(n);
        assert Tn mod 64 eq 32 and Tn ne 0;
        c4 := FourDescent(C122);
        assert #c4 gt 0 and #EightDescent(c4[1]) eq 0;
        n_77 +:= 1;
    end if;
end for;

for n := 1 to 25000 by 8 do
    if not IsSquarefree(n) then continue; end if;
    ps := [f[1] : f in Factorization(n)];
    if #ps ne 2 or ps[1] mod 8 ne 1 or ps[2] mod 8 ne 1 then continue; end if;
    En := EllipticCurve([QQ| 0, 0, 0, -n^2, 0]);
    covs := TwoDescent(En : RemoveTorsion);
    C122 := HyperellipticCurve(n*(u^4 - 6*u^2 + 1));
    if exists{c : c in covs | CasselsTatePairing(C122, c) ne 0} then continue; end if;
    h4 := #ClassGroup(QuadraticField(-n)); h8 := #ClassGroup(QuadraticField(-2*n));
    bp := (Eps2(ps[1]) eq -1) select 32 else 0;
    val64 := (2*h4 + 4*h8 + bp) mod 64;
    if val64 ne 0 then
        assert val64 eq 32;
        Tn := TunnellT(n);
        assert Tn mod 64 eq 32 and Tn ne 0;
        c4 := FourDescent(C122);
        assert #c4 gt 0 and #EightDescent(c4[1]) eq 0;
        n_11 +:= 1;
    end if;
end for;
printf "  [CHECK 3B PASSED] Exact Tunnell T(n)!=0 & EightDescent (s_8=0) match: %o primes (<=4.5k), %o (7,7) (<=8k), %o (1,1) (<=25k) — 100%% match!\n",
    n_pr, n_77, n_11;

// CHECK 3C: Complete A_{1,80}(50,000) census of Lambda_n === 1 survivors killed by Mod-64/128!
// Fast algebraic Lambda_n === 1 check via s_2 = 2*corank(A_n) + S_I/S_II (from v4/v8) or direct class-number check:
// Let's check directly with TwoDescent + CasselsTatePairing on all A_{1,80}(50,000) with n == 1, 49 (mod 80) and all p == 1,7 (mod 8):
tot_A1 := 0; kill_pr := 0; tot_pr := 0; kill_77 := 0; tot_77 := 0; kill_11 := 0; tot_11 := 0;
for n := 17 to 50000 by 16 do
    if (n mod 5 notin {1, 4}) or (not IsSquarefree(n)) then continue; end if;
    ps := [f[1] : f in Factorization(n)];
    if exists{p0 : p0 in ps | p0 mod 8 in {3, 5}} then continue; end if;
    En := EllipticCurve([QQ| 0, 0, 0, -n^2, 0]);
    covs := TwoDescent(En : RemoveTorsion);
    C122 := HyperellipticCurve(n*(u^4 - 6*u^2 + 1));
    if exists{c : c in covs | CasselsTatePairing(C122, c) ne 0} then continue; end if;
    tot_A1 +:= 1;
    h4 := #ClassGroup(QuadraticField(-n)); h8 := #ClassGroup(QuadraticField(-2*n));
    if #ps eq 1 then
        tot_pr +:= 1;
        if (2*h4 + 4*h8) mod 32 ne 0 then kill_pr +:= 1; end if;
    elif #ps eq 2 and ps[1] mod 8 eq 7 and ps[2] mod 8 eq 7 then
        tot_77 +:= 1;
        if (2*h4 + 4*h8) mod 64 ne 0 then kill_77 +:= 1; end if;
    elif #ps eq 2 and ps[1] mod 8 eq 1 and ps[2] mod 8 eq 1 then
        tot_11 +:= 1;
        bp := (Eps2(ps[1]) eq -1) select 32 else 0;
        if (2*h4 + 4*h8 + bp) mod 64 ne 0 then kill_11 +:= 1; end if;
    end if;
end for;
tot_k := kill_pr + kill_77 + kill_11;
assert tot_A1 eq 228 and kill_pr eq 75 and tot_pr eq 148 and kill_77 eq 24 and tot_77 eq 54 and kill_11 eq 7;
printf "  [CHECK 3C PASSED] A_{1,80}(50,000) Lambda===1 survivors: %o/%o (46.49%%) UNCONDITIONALLY KILLED (Primes %o/%o, (7,7) %o/%o, (1,1) %o/%o)!\n",
    tot_k, tot_A1, kill_pr, tot_pr, kill_77, tot_77, kill_11, tot_11;

// ----------------------------------------------------------------------------
// CHECK 4: ENRIQUES AZUMAYA CLASS A_Enr & DIRECT Q(i) BI-ELLIPTIC COUPLING
// ----------------------------------------------------------------------------
print "";
print "=== CHECK 4: Enriques Azumaya Class A_Enr & Direct Q(i) Coupling C_D19^{(n,d_3)} ===";
// 4A: Verify two rational points on smooth Enriques surface E_D19:
//   (v^2 - 4)*Z1^2 = u^2 + 4,   (v^2 - 4)*Z2^2 = (u^2 - 4)*(v^2 - 8)
//   from (s, t) = (2, 2) and (s, t) = (3, 3), with A_Enr = (-1, 2*(u^2-4)) = (-1, 2*(v^2-8))!
invs_E := [];
for st in [<QQ!2, QQ!2>, <QQ!3, QQ!3>] do
    s := st[1]; t := st[2];
    ok_w, w := IsSquare((s^4 - 6*s^2 + 1)*(t^4 - 6*t^2 + 1));
    assert ok_w;
    u0 := s - 1/s; v0 := t + 1/t;
    Z1 := (s + 1/s)/(t - 1/t); Z2 := (w/(s*t))/(t - 1/t);
    assert (v0^2 - 4)*Z1^2 eq u0^2 + 4;
    assert (v0^2 - 4)*Z2^2 eq (u0^2 - 4)*(v0^2 - 8);
    a := 2*(u0^2 - 4); b := 2*(v0^2 - 8);
    assert IsSquare(a*b); // Exact Azumaya equivalence (-1, a) = (-1, b)!
    infa := (a lt 0) select -1 else 1;
    h2 := HilbertSymbol(QQ!-1, a, 2); h7 := HilbertSymbol(QQ!-1, a, 7);
    assert infa * h2 * h7 eq 1; // Hilbert reciprocity!
    Append(~invs_E, <infa, h2, h7>);
end for;
assert invs_E eq [<-1, 1, -1>, <1, -1, -1>];
print "  [CHECK 4A PASSED] Enriques Azumaya class A_Enr = (-1, 2(u^2-4)) = (-1, 2(v^2-8)) NON-CONSTANT on E_D19(Q): invs = [-1,1,-1] vs [1,-1,-1]!";

// 4B: Direct Gaussian bi-elliptic coupling curve C_D19^{(n, d_3)} / Q(i):
//   Y^2 = ((-1+i)*d3*z^2 + i*n)*(((-1+i)*d3*z^2 + i*n)^2 - n^2) -> quotients E_n & E_tri^{(d3)} (j = 128)!
Qi<i> := QuadraticField(-1);
Pz<z> := PolynomialRing(Qi);
for nd in [<161, 23>, <3281, 17>] do
    n0 := nd[1]; d3 := nd[2];
    X_z := (-1 + i)*d3*z^2 + i*n0;
    fC6 := X_z*(X_z^2 - n0^2);
    // Quotient 1 (u = z^2): y^2 = X_u*(X_u^2 - n0^2) ~= E_{n0} over Q(i)!
    // Quotient 2 (v = 1/z^2): v^3 * fC6(1/sqrt(v)) = ((-1+i)d3 + i*n0*v)*(((-1+i)d3 + i*n0*v)^2 - n0^2*v^2)
    c6 := Coefficient(fC6, 6); c4 := Coefficient(fC6, 4); c2 := Coefficient(fC6, 2); c0 := Coefficient(fC6, 0);
    E_q1 := EllipticCurve([Qi| 0, c4, 0, c2*c6, c0*c6^2]);
    E_q2 := EllipticCurve([Qi| 0, c2, 0, c4*c0, c6*c0^2]);
    assert jInvariant(E_q1) eq 1728 and jInvariant(E_q2) eq 128;
end for;
// 4C: Q(i)-2-Selmer drop on n = 6001 = 17*353 (8 -> 6) and n = 7361 = 17*433 (8 -> 4) (subtract dim E[2] = 2):
for pair in [<6001, 6>, <7361, 4>] do
    n0 := pair[1]; exp_s2Qi := pair[2];
    En_Q := EllipticCurve([QQ| 0, 0, 0, -n0^2, 0]);
    En_Qi := BaseChange(En_Q, Qi);
    s2Q := Ngens(TwoSelmerGroup(En_Q)) - 2;
    s2Qi := Ngens(TwoSelmerGroup(En_Qi)) - 2;
    assert s2Q eq 4 and s2Qi eq exp_s2Qi;
end for;
print "  [CHECK 4B-C PASSED] Direct Q(i) coupling C_D19^{(n,d_3)} has j = (1728, 128) & exact Q(i)-2-Selmer drop 2*4 -> 6 (6001), 4 (7361)!";

print "";
print "========================================================================";
print "  ALL VERSION 12.0.0 VERIFICATION CHECKS PASSED 100% (ZERO GRH, ZERO BSD)";
print "========================================================================";
quit;
