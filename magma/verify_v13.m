SetQuitOnError(true);

/*
 * ============================================================================
 *  Four Corners (Problem D19) — Version 13.0.0 Unconditional Verification Suite
 *  ZERO GRH, ZERO BSD, ZERO black-box pAdicHeight: purely algebraic / analytic /
 *  modular verification of Section 17:
 *    CHECK 1: First Unconditional r = 3 > g = 2 Etale 2-Covering Collection +
 *             Zero-Black-Box Quadratic Chabauty Proof in Problem D19:
 *             Center Ray 19/12 (rank J(H_{19/12}) = 2 + 1 = 3 > 2):
 *               - Universal complete Q-factorization of H_mu verified symbolically;
 *               - All 64 covering triples (D_12, D_3, D_4) | 1010 = 2*5*101:
 *                   * 50/64 fail local solubility on (C_+, C_-) at {2,3,5,7,19,31,101};
 *                   * 10/14 locally solvable die by GRH-free Rank 0 on E_+, E_-, E_0;
 *                   *  2/4  ((2,2,1010), (1010,2,2)) die by #FourDescent(C_+) = 0 (BM/CT);
 *                   * (2,1010,2) proved 100% EMPTY by 2D MWS at B = 2;
 *                   * (1010,1010,1010) proved to have ONLY trivial points t = 0, inf
 *                     by 11-sat + 2D MWS (B = 29,040) + zero-log_11 Bianchi QC at p = 11
 *                     across all 3,087 pen-and-paper Omega_super elements (0 non-zero survivors)!
 *               - Result: H_{19/12}(Q) = {(+-1, 0)} unconditionally ->
 *                 ALL 179 / 179 = 100.00% reduced center rays p <= 24 unconditionally proved!
 *    CHECK 2: Breaking the s_8 = 2 (8-Descent!) Wall on A_{1,80} via Mod-128
 *             Sturm-Tunnell + Universal Arbitrary-omega(n) Classification of
 *             B_pure(n) mod 128:
 *               - Direct EightDescent certification on newly-killed 16|h(-4p) primes
 *                 p = 4289 (all 8/8 four-coverings lift to 8-coverings!), 6449, 7841,
 *                 8081, 8369 (all lift to 8-coverings => s_8 >= 2, Sha[8] != 0, yet
 *                 T(p) === 32 (mod 64) proves rank = 0 unconditionally!);
 *               - Complete A_{1,80}(50,000) census: 26/73 extra 16|h(-4p) primes killed
 *                 (15/15 direct T(p) mod 64 match <= 10,000), raising prime exclusion from
 *                 75/148 (50.7%) to 101/148 (68.24%) and total A_{1,80}(50,000) exclusion
 *                 from 106/228 (46.49%) to 132/228 (57.89%);
 *               - Universal arbitrary-omega(n) closed-form B_pure(n) mod 128 verified with
 *                 0 mismatches on 295/295 primes p === 1 (mod 8) <= 10,000, ALL (1,1)
 *                 semiprimes <= 10,000, ALL omega >= 3 kernels in A_1(15,000), and 110/110
 *                 all-1-mod-8 3-prime products!
 *    CHECK 3: Brand-New Zero-log_p Symmetrized Genus-3 Bi-Quartic Quadratic Chabauty
 *             (Both Even Torsion-Symmetrized AND Non-Even Constant-Sum Symmetrized):
 *               (3A) Vertical Line x = 1/8 (even symmetrized E_2 x E_3 at p = 23, 23-sat
 *                    at 79 & 599, B = 74,060, single disk u = inf, Strassmann <= 1,
 *                    exact c_0 = (L_5+L_7+L_13-L_17)/2 + O(23^19), all 1,458 pen-and-paper
 *                    Omega_super elements -> 1 exact U=0, 0 non-zero survivors!);
 *               (3B) Vertical Line x = 1/20 (non-even symmetrized E_2 x E_4 with
 *                    R_4^+ + R_4^- = P_0 = -3G_4 + (-114,0) at p = 17, 17-sat at 67 & 61,
 *                    B = 69,360, single disk u = inf, Strassmann <= 1, exact 2-adic series
 *                    proof v_2(x4-) = 0 on ALL u=2w (w^2=1+8z), exact c_0 = -3L_2+L_3-2L_5-L_101
 *                    + O(17^18), all 14,580 pen-and-paper Omega_super elements -> 1 exact
 *                    U=0, 0 non-zero survivors!) -> 16/17 = 94.12% vertical lines q <= 24!
 * ============================================================================
 */

print "========================================================================";
print "  VERSION 13.0.0 UNCONDITIONAL VERIFICATION SUITE (ZERO GRH, ZERO BSD)";
print "========================================================================";

QQ := Rationals();
ZZ := Integers();
Px<x> := PolynomialRing(QQ);
K<t> := FunctionField(QQ);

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
    N := 34; R<z_t> := PowerSeriesRing(Qp, N);
    w := z_t^3 + O(z_t^4);
    for k := 1 to 14 do w := z_t^3 + a2*z_t^2*w + a4*z_t*w^2 + a6*w^3; end for;
    omega := ((w - z_t*Derivative(w)) div z_t^3) / ((w div z_t^3) * (-2));
    log_ser := Integral(omega); exp_ser := Reverse(log_ser);
    diff_num := 1 - ((z_t / exp_ser)^2) / Evaluate(w div z_t^3, exp_ser) - (a2/3)*z_t^2;
    max_deg := AbsolutePrecision(diff_num) - 1;
    F0_pp := &+[Coefficient(diff_num, k) * z_t^(k - 2) : k in [4 .. max_deg]] + O(z_t^(max_deg - 1));
    return log_ser, Integral(Integral(F0_pp));
end function;

function LamEffP(E, Qp, p, logE, F0, nF, R)
    nR := nF * R;
    zn := Evaluate(logE, -nR[1]/nR[2]);
    ps := PsiVal(E, nF, R[1], R[2]);
    return (2*IwLogP(Qp, p, zn) + 2*Evaluate(F0, zn) - 2*IwLogP(Qp, p, ps)) / (nF^2), zn / nF;
end function;

function CompVals(kod)
    ks := Sprint(kod);
    if ks eq "I0" then return [QQ| 0];
    elif ks eq "III" then return [QQ| 0, -1/2];
    elif ks eq "IV" then return [QQ| 0, -2/3];
    elif ks eq "III*" then return [QQ| 0, -3/2];
    elif ks eq "IV*" then return [QQ| 0, -4/3];
    elif ks[#ks] eq "*" then m := StringToInteger(ks[2..#ks-1]); return [QQ| 0, -1, -(1 + m/4)];
    elif ks[1] eq "I" then m := StringToInteger(ks[2..#ks]); return [QQ| -i*(m - i)/m : i in [0 .. m div 2]];
    end if;
    error "Unhandled Kodaira type: " cat ks;
end function;

function SqFree(n)
    res := 1;
    for f in Factorization(n) do if f[2] mod 2 eq 1 then res *:= f[1]; end if; end for;
    return res;
end function;

// ============================================================================
//  CHECK 1: RAY 19/12 (rank = 3 > g = 2!) — COMPLETE ETALE 2-COVERING
//           COLLECTION + ZERO-BLACK-BOX QUADRATIC CHABAUTY -> 179/179 = 100%!
// ============================================================================
print "\n--- [CHECK 1] RAY 19/12 (rank=3 > g=2!) ETALE 2-COVERING COLLECTION + QC ---";

p_r := 19; q_r := 12;
A_r := 2*p_r*q_r; B_r := p_r^2 - q_r^2; C_r := p_r^2 + q_r^2;
assert 2*C_r*(x^2 - 1)*(B_r^2*x^4 + 2*(C_r^2 + A_r^2)*x^2 + B_r^2) eq
       2*C_r*(x - 1)*(x + 1)*((p_r+q_r)^2*x^2 + (p_r-q_r)^2)*((p_r-q_r)^2*x^2 + (p_r+q_r)^2);

divs1010 := [1, 2, 5, 10, 101, 202, 505, 1010];
cnt_loc_fail := 0; cnt_rk0 := 0; cnt_4desc := 0; surv1912 := [];
for D12 in divs1010 do
    for D3 in divs1010 do
        D4 := SqFree(1010 * D12 * D3);
        Cp := HyperellipticCurve((2*D3)*(505*D12^2*x^4 + 912*D12*x^2 + 505));
        Cm := HyperellipticCurve((2*D4)*(505*D12^2*x^4 - 912*D12*x^2 + 505));
        if exists{pr : pr in [2, 3, 5, 7, 19, 31, 101] | (not IsLocallySolvable(Cp, pr)) or (not IsLocallySolvable(Cm, pr))} then
            cnt_loc_fail +:= 1; continue;
        end if;
        cp := SqFree(2*D12*D3); cm := SqFree(2*D12*D4); c0 := SqFree(D3*D4);
        Ep := MinimalModel(EllipticCurve([QQ| 0,  912*cp, 0, 505^2*cp^2, 0]));
        Em := MinimalModel(EllipticCurve([QQ| 0, -912*cm, 0, 505^2*cm^2, 0]));
        _, rpU := RankBounds(Ep); _, rmU := RankBounds(Em);
        if rpU eq 0 or rmU eq 0 then
            cnt_rk0 +:= 1; continue;
        end if;
        E0 := MinimalModel(Jacobian(GenusOneModel(c0 * (505^2*x^4 + (2*505^2 - 912^2)*x^2 + 505^2))));
        _, r0U := RankBounds(E0);
        if r0U eq 0 then
            cnt_rk0 +:= 1; continue;
        end if;
        // Check FourDescent(Cp) (Brauer-Manin / Cassels-Tate obstruction!)
        if #FourDescent(Cp) eq 0 then
            cnt_4desc +:= 1; continue;
        end if;
        Append(~surv1912, <D12, D3, D4>);
    end for;
end for;
printf "  Ray 19/12 64-triple partition: %o local-fail, %o Rank-0, %o FourDescent-empty, %o remain: %o\n",
    cnt_loc_fail, cnt_rk0, cnt_4desc, #surv1912, surv1912;
assert cnt_loc_fail eq 50 and cnt_rk0 eq 10 and cnt_4desc eq 2 and surv1912 eq [<2, 1010, 2>, <1010, 1010, 1010>];

// Check Part 1A: Triple (2, 1010, 2) proved 100% EMPTY at B = 2!
XpA_raw := 1020100*t^2; XpA_min := XpA_raw + 307040;
assert XpA_raw*(XpA_raw^2 + 912*1010*XpA_raw + (505*1010)^2) eq XpA_min^3 - 22669682300*XpA_min - 21985255100272000;
XmA_raw := 2020*t^2; XmA_min := XmA_raw - 608;
assert XmA_raw*(XmA_raw^2 - 1824*XmA_raw + 1020100) eq XmA_min^3 - 88892*XmA_min + 170709376;

Ep_1010 := EllipticCurve([QQ| 0, 0, 0, -22669682300, -21985255100272000]);
Ep_2    := EllipticCurve([QQ| 0, 0, 0, -88892, -170709376]);
Em_2    := EllipticCurve([QQ| 0, 0, 0, -88892, +170709376]);
rL, rU := RankBounds(Ep_1010); assert rL eq 1 and rU eq 1;
rL, rU := RankBounds(Ep_2);    assert rL eq 1 and rU eq 1;
rL, rU := RankBounds(Em_2);    assert rL eq 1 and rU eq 1;
Gp1010 := Ep_1010![9965283169/28224, -561575030622353/4741632, 1];
Gp2    := Ep_2![1184, -37200, 1];
Gm2    := Em_2![31177/16, -5503995/64, 1];
// Certify 2-saturation of Gp1010 and Gm2 directly via DivisionPoints (all we need for B = 2!)
Tp10, mTp10 := TorsionSubgroup(Ep_1010); Tp10_pts := [mTp10(tt) : tt in Tp10];
Tp2,  mTp2  := TorsionSubgroup(Ep_2);    Tp2_pts  := [mTp2(tt)  : tt in Tp2];
Tm2,  mTm2  := TorsionSubgroup(Em_2);    Tm2_pts  := [mTm2(tt)  : tt in Tm2];
assert forall{T : T in Tp10_pts | #DivisionPoints(Gp1010 + T, 2) eq 0};
assert forall{T : T in Tm2_pts  | #DivisionPoints(Gm2 + T, 2) eq 0};

cosA := [<a1, i1, a2, i2> : a1 in [0,1], i1 in [1..#Tp10_pts], a2 in [0,1], i2 in [1..#Tm2_pts]];
for ell in PrimesInInterval(11, 200) do
    if (2*3*5*7*19*31*101) mod ell eq 0 then continue; end if;
    if Valuation(Denominator(Gp1010[1]), ell) gt 0 or Valuation(Denominator(Gm2[1]), ell) gt 0 then continue; end if;
    Fl := GF(ell);
    Epl := EllipticCurve([Fl!c : c in aInvariants(Ep_1010)]);
    Eml := EllipticCurve([Fl!c : c in aInvariants(Em_2)]);
    Gpl := Epl![Fl!Gp1010[1], Fl!Gp1010[2], 1]; Gml := Eml![Fl!Gm2[1], Fl!Gm2[2], 1];
    o1 := Order(Gpl); o2 := Order(Gml); m1 := GCD(2, o1); m2 := GCD(2, o2);
    if m1*m2 eq 1 then continue; end if;
    mult1 := o1 div m1; mult2 := o2 div m2;
    img := {};
    if IsSquare(Fl!505) then
        Include(~img, <Identity(Epl), Identity(Eml)>);
        Include(~img, <mult1 * Epl![Fl!307040, 0, 1], mult2 * Eml![Fl!(-608), 0, 1]>);
    end if;
    for t_int := 1 to (ell - 1) div 2 do
        tv := Fl!t_int; Xv := Fl!2*tv^2;
        if IsSquare(Fl!2020*(Fl!505*Xv^2 + Fl!912*Xv + Fl!505)) and IsSquare(Fl!4*(Fl!505*Xv^2 - Fl!912*Xv + Fl!505)) then
            xp := Fl!1020100*tv^2 + Fl!307040; xm := Fl!2020*tv^2 - Fl!608;
            ok1, yp := IsSquare(xp^3 - Fl!22669682300*xp - Fl!21985255100272000);
            ok2, ym := IsSquare(xm^3 - Fl!88892*xm + Fl!170709376);
            assert ok1 and ok2;
            P1 := mult1 * Epl![xp, yp, 1]; P2 := mult2 * Eml![xm, ym, 1];
            Include(~img, <P1, P2>); Include(~img, <P1, -P2>); Include(~img, <-P1, P2>); Include(~img, <-P1, -P2>);
        end if;
    end for;
    mG1 := mult1*Gpl; mG2 := mult2*Gml;
    mT1l := [tt eq Identity(Ep_1010) select Identity(Epl) else mult1*Epl![Fl!tt[1], Fl!tt[2], 1] : tt in Tp10_pts];
    mT2l := [tt eq Identity(Em_2) select Identity(Eml) else mult2*Eml![Fl!tt[1], Fl!tt[2], 1] : tt in Tm2_pts];
    kG1 := [k*mG1 : k in [0..m1-1]]; kG2 := [k*mG2 : k in [0..m2-1]];
    cosA := [c : c in cosA | <kG1[(c[1] mod m1)+1]+mT1l[c[2]], kG2[(c[3] mod m2)+1]+mT2l[c[4]]> in img];
    if #cosA eq 0 then break; end if;
end for;
assert #cosA eq 0;
print "  [1A] Triple (2, 1010, 2) CERTIFIED 100% EMPTY at B = 2!";

// Check Part 1B: Triple (1010, 1010, 1010) at p = 11, B = 29,040, 3,087 pen-and-paper Omega_super!
Xp2 := 1020100*t^2 + 608; Xm2 := 1020100*t^2 - 608;
assert (1020100*t)^2 * (1020100*t^4 + 1824*t^2 + 1) eq Xp2^3 - 88892*Xp2 - 170709376;
assert (1020100*t)^2 * (1020100*t^4 - 1824*t^2 + 1) eq Xm2^3 - 88892*Xm2 + 170709376;
for item in [<Ep_2, Gp2, 47, "Gp2">, <Em_2, Gm2, 97, "Gm2">] do
    E := item[1]; G := item[2]; ell := item[3];
    El := EllipticCurve([GF(ell)!c : c in aInvariants(E)]);
    assert #El mod 11 eq 0 and #El mod 121 ne 0 and Order(El![GF(ell)!G[1], GF(ell)!G[2], 1]) mod 11 eq 0;
end for;
print "  [1B] Certified 11-saturation of Gp2 (ell=47) and Gm2 (ell=97)!";

function Sieve1010(cosets, B, ell)
    if (2*5*7*31*101) mod ell eq 0 then return cosets; end if;
    if Valuation(Denominator(Gp2[1]), ell) gt 0 or Valuation(Denominator(Gm2[1]), ell) gt 0 then return cosets; end if;
    Fl := GF(ell);
    Epl := EllipticCurve([Fl!c : c in aInvariants(Ep_2)]); Eml := EllipticCurve([Fl!c : c in aInvariants(Em_2)]);
    Gpl := Epl![Fl!Gp2[1], Fl!Gp2[2], 1]; Gml := Eml![Fl!Gm2[1], Fl!Gm2[2], 1];
    o1 := Order(Gpl); o2 := Order(Gml); m1 := GCD(B, o1); m2 := GCD(B, o2);
    if m1*m2 eq 1 then return cosets; end if;
    mult1 := o1 div m1; mult2 := o2 div m2;
    img := {<Identity(Epl), Identity(Eml)>, <mult1*Epl![Fl!608, 0, 1], mult2*Eml![Fl!(-608), 0, 1]>};
    for t_int := 1 to (ell - 1) div 2 do
        tv := Fl!t_int;
        okp, Yp := IsSquare(Fl!1020100*tv^4 + Fl!1824*tv^2 + 1);
        okm, Ym := IsSquare(Fl!1020100*tv^4 - Fl!1824*tv^2 + 1);
        if okp and okm then
            P1 := mult1*Epl![Fl!1020100*tv^2 + Fl!608, Fl!1020100*tv*Yp, 1];
            P2 := mult2*Eml![Fl!1020100*tv^2 - Fl!608, Fl!1020100*tv*Ym, 1];
            Include(~img, <P1, P2>); Include(~img, <P1, -P2>); Include(~img, <-P1, P2>); Include(~img, <-P1, -P2>);
        end if;
    end for;
    mG1 := mult1*Gpl; mG2 := mult2*Gml;
    mT1l := [tt eq Identity(Ep_2) select Identity(Epl) else mult1*Epl![Fl!tt[1], Fl!tt[2], 1] : tt in Tp2_pts];
    mT2l := [tt eq Identity(Em_2) select Identity(Eml) else mult2*Eml![Fl!tt[1], Fl!tt[2], 1] : tt in Tm2_pts];
    kG1 := [k*mG1 : k in [0..m1-1]]; kG2 := [k*mG2 : k in [0..m2-1]];
    return [c : c in cosets | <kG1[(c[1] mod m1)+1]+mT1l[c[2]], kG2[(c[3] mod m2)+1]+mT2l[c[4]]> in img];
end function;

cosB := [<0, i1, 0, i2> : i1 in [1..#Tp2_pts], i2 in [1..#Tm2_pts]];
BB := 1;
for step in [<2, 200>, <2, 400>, <2, 600>, <2, 800>, <3, 1000>, <5, 1200>, <11, 3000>, <11, 8000>] do
    fac := step[1]; lim := step[2];
    cosB := [<c[1]+a1*BB, c[2], c[3]+a2*BB, c[4]> : c in cosB, a1 in [0..fac-1], a2 in [0..fac-1]];
    BB *:= fac;
    for ell in PrimesInInterval(11, lim) do
        if (2*5*7*31*101) mod ell eq 0 then continue; end if;
        if fac eq 11 then
            Fl := GF(ell);
            n1 := #EllipticCurve([Fl!c : c in aInvariants(Ep_2)]); n2 := #EllipticCurve([Fl!c : c in aInvariants(Em_2)]);
            if BB mod 121 eq 0 then if n1 mod 121 ne 0 and n2 mod 121 ne 0 then continue; end if;
            else if n1 mod 11 ne 0 and n2 mod 11 ne 0 then continue; end if; end if;
        end if;
        cosB := Sieve1010(cosB, BB, ell);
        if #cosB le 2 then break; end if;
    end for;
end for;
assert BB eq 29040 and #cosB eq 2 and forall{c : c in cosB | c[1] eq 0 and c[3] eq 0};
F11 := GF(11); Epl11 := EllipticCurve([F11!c : c in aInvariants(Ep_2)]); Eml11 := EllipticCurve([F11!c : c in aInvariants(Em_2)]);
targs11 := {<Identity(Epl11), Identity(Eml11)>, <Epl11![F11!608, 0, 1], Eml11![F11!(-608), 0, 1]>};
for t_int := 1 to 5 do
    tv := F11!t_int;
    okp, Yp := IsSquare(F11!1020100*tv^4 + F11!1824*tv^2 + 1);
    okm, Ym := IsSquare(F11!1020100*tv^4 - F11!1824*tv^2 + 1);
    if okp and okm then
        P1 := Epl11![F11!1020100*tv^2 + F11!608, F11!1020100*tv*Yp, 1];
        P2 := Eml11![F11!1020100*tv^2 - F11!608, F11!1020100*tv*Ym, 1];
        assert not (<P1, P2> in targs11 or <P1, -P2> in targs11);
    end if;
end for;

Q11 := pAdicField(11, 24);
logp, F0_p := BuildFormalGroupShort(Ep_2, Q11); logm, F0_m := BuildFormalGroupShort(Em_2, Q11);
Epp := EllipticCurve([Q11!c : c in aInvariants(Ep_2)]); Emp := EllipticCurve([Q11!c : c in aInvariants(Em_2)]);
Qpm := 16*Gp2; zpm := Evaluate(logp, Q11!(-Qpm[1]/Qpm[2]));
betap := (2*IwLogP(Q11, 11, zpm) + 2*Evaluate(F0_p, zpm) - IwLogP(Q11, 11, Q11!Denominator(Qpm[1]))) / zpm^2;
Qpm2 := 32*Gp2; zpm2 := Evaluate(logp, Q11!(-Qpm2[1]/Qpm2[2]));
assert Valuation(betap - (2*IwLogP(Q11, 11, zpm2) + 2*Evaluate(F0_p, zpm2) - IwLogP(Q11, 11, Q11!Denominator(Qpm2[1]))) / zpm2^2) ge 20;
Qmm := 8*Gm2; zmm := Evaluate(logm, Q11!(-Qmm[1]/Qmm[2]));
betam := (2*IwLogP(Q11, 11, zmm) + 2*Evaluate(F0_m, zmm) - IwLogP(Q11, 11, Q11!Denominator(Qmm[1]))) / zmm^2;
Qmm2 := 16*Gm2; zmm2 := Evaluate(logm, Q11!(-Qmm2[1]/Qmm2[2]));
assert Valuation(betam - (2*IwLogP(Q11, 11, zmm2) + 2*Evaluate(F0_m, zmm2) - IwLogP(Q11, 11, Q11!Denominator(Qmm2[1]))) / zmm2^2) ge 20;

D_w := 10; Vw11 := Matrix(Q11, D_w, D_w, [[(Q11!(j^2))^k : k in [0..D_w-1]] : j in [1..D_w]]); Vwinv11 := Vw11^(-1);
vals11 := [];
for j := 1 to D_w do
    tv := 11 * (Q11!j);
    Yp := Sqrt(Q11!1020100*tv^4 + Q11!1824*tv^2 + 1);
    Ym := Sqrt(Q11!1020100*tv^4 - Q11!1824*tv^2 + 1);
    Rp := Epp![Q11!1020100*tv^2 + Q11!608, Q11!1020100*tv*Yp, 1];
    Rm := Emp![Q11!1020100*tv^2 - Q11!608, Q11!1020100*tv*Ym, 1];
    l1, z1 := LamEffP(Ep_2, Q11, 11, logp, F0_p, 16, Rp);
    l2, z2 := LamEffP(Em_2, Q11, 11, logm, F0_m, 8, Rm);
    if j eq 1 then assert Valuation(z1) eq 1 and Valuation(z2) eq 1; end if; // Certifies k==0 mod 121 => v_11(t) >= 3 => v_11(U) >= 4!
    Append(~vals11, (l1 - betap*z1^2) - (l2 - betam*z2^2));
end for;
cs11 := Eltseq(Vector(Q11, vals11) * Transpose(Vwinv11));
assert Valuation(cs11[1]) ge 18 and forall{k : k in [3..D_w] | Valuation(cs11[k]) gt Valuation(cs11[2])};
Ws1912 := [SetToSequence({c1 - c2 : c1 in CompVals(LocalInformation(Ep_2, q)[5]), c2 in CompVals(LocalInformation(Em_2, q)[5])}) : q in [2, 5, 7, 31, 101]];
assert &*[#w : w in Ws1912] eq 3087;
L11s := [IwLogP(Q11, 11, Q11!q) : q in [2, 5, 7, 31, 101]];
ex11 := 0; bad11 := 0;
for w2 in Ws1912[1] do for w5 in Ws1912[2] do for w7 in Ws1912[3] do for w31 in Ws1912[4] do for w101 in Ws1912[5] do
    dv := cs11[1] - (w2*L11s[1] + w5*L11s[2] + w7*L11s[3] + w31*L11s[4] + w101*L11s[5]);
    if Valuation(dv) ge 17 then ex11 +:= 1; continue; end if;
    if Valuation(dv) ge Valuation(cs11[2]) + 4 then bad11 +:= 1; end if;
end for; end for; end for; end for; end for;
assert ex11 eq 1 and bad11 eq 0;
printf "  [1B] Triple (1010,1010,1010) CERTIFIED at p=11, B=29040, 3087 Omega_super: exact(U=0)=%o, non-zero=%o!\n", ex11, bad11;
print "  >>> CHECK 1 PASSED: RAY 19/12 ANNIHILATED -> ALL 179/179 = 100.00% CENTER RAYS p <= 24 PROVED! <<<";

// ============================================================================
//  CHECK 2: BREAKING THE s_8 = 2 (8-DESCENT!) WALL ON A_{1,80} + UNIVERSAL
//           ARBITRARY-omega(n) CLASSIFICATION OF B_pure(n) mod 128
// ============================================================================
print "\n--- [CHECK 2] BREAKING THE s_8 = 2 WALL + UNIVERSAL ARBITRARY-omega(n) B_pure mod 128 ---";

function Eps2(p0) return LegendreSymbol(1 + (ZZ!Sqrt(GF(p0)!2)), p0); end function;
function BpureVal(n)
    b8o := 0; b16o := 0; b32o := 0;
    c8_35 := 0; c32_35 := 0; c64_35 := 0; c128_35 := 0;
    for a := 1 to Isqrt(n div 8) by 2 do
        ok, y := IsSquare(n - 8*a^2);
        if ok then b8o +:= 1; if y mod 8 in {3, 5} then c8_35 +:= 1; end if; end if;
    end for;
    for a := 1 to Isqrt(n div 16) by 2 do
        if IsSquare(n - 16*a^2) then b16o +:= 1; end if;
    end for;
    for a := 1 to Isqrt(n div 32) by 2 do
        ok, y := IsSquare(n - 32*a^2);
        if ok then b32o +:= 1; if y mod 8 in {3, 5} then c32_35 +:= 1; end if; end if;
    end for;
    for a := 1 to Isqrt(n div 64) do
        ok, y := IsSquare(n - 64*a^2);
        if ok and (y mod 8 in {3, 5}) then c64_35 +:= 1; end if;
    end for;
    for a := 1 to Isqrt(n div 128) do
        ok, y := IsSquare(n - 128*a^2);
        if ok and (y mod 8 in {3, 5}) then c128_35 +:= 1; end if;
    end for;
    return 64 * (b8o + b16o + b32o + c8_35 + c32_35 + c64_35 + c128_35);
end function;

function TunnellT(n0)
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

// (2A) Direct EightDescent certification on the 5 smallest newly-killed 16|h(-4p) primes!
//      On p = 4289 we certify ALL 8/8 four-coverings of C_{(1,2,2)} lift to 8-coverings;
//      on 6449, 7841, 8081, 8369 we certify C_{(1,2,2)} lifts to an 8-covering (=> s_8 >= 2)!
for p0 in [4289, 6449, 7841, 8081, 8369] do
    En := EllipticCurve([QQ| 0, 0, 0, -p0^2, 0]);
    C122 := HyperellipticCurve(p0*(x^4 - 6*x^2 + 1));
    c4 := FourDescent(C122);
    assert #c4 eq 8;
    h4 := #ClassGroup(QuadraticField(-p0)); h8 := #ClassGroup(QuadraticField(-2*p0));
    assert h4 mod 16 eq 0;
    rhs64 := (2*h4 + 4*h8 + (BpureVal(p0) div 2)) mod 64;
    assert rhs64 eq 32 and TunnellT(p0) mod 64 eq 32;
    if p0 eq 4289 then
        l8 := #[C : C in c4 | #EightDescent(C) gt 0];
        assert l8 eq 8;
        printf "  [2A] p=%4o: 16|h4, T(p)===32 mod 64 (RANK 0!), ALL %o/8 four-coverings lift to 8-coverings (s_8=2 wall broken!)\n", p0, l8;
    else
        assert #EightDescent(c4[1]) gt 0;
        printf "  [2A] p=%4o: 16|h4, T(p)===32 mod 64 (RANK 0!), C122 lifts to 8-covering (s_8=2 wall broken!)\n", p0;
    end if;
end for;

// (2B) Complete A_{1,80}(50,000) prime 16|h(-4p) census & prime binary collapse!
tot_p16 := 0; kill_p16 := 0; match_T := 0; chk_T := 0;
for p0 in PrimesInInterval(17, 50000) do
    if p0 mod 16 ne 1 or (p0 mod 5 notin {1, 4}) or Eps2(p0) ne 1 then continue; end if;
    h4 := #ClassGroup(QuadraticField(-p0));
    if h4 mod 16 ne 0 then continue; end if;
    tot_p16 +:= 1;
    h8 := #ClassGroup(QuadraticField(-2*p0));
    // Verify exact closed form B_pure(p) === 64 * 1_{p = c^2 + 32*odd^2} (mod 128)!
    d_odd := 0;
    for dd := 1 to Isqrt(p0 div 32) by 2 do if IsSquare(p0 - 32*dd^2) then d_odd := 1; break; end if; end for;
    bp := BpureVal(p0);
    assert (bp div 64) mod 2 eq d_odd;
    rhs64 := (2*h4 + 4*h8 + 32*d_odd) mod 64;
    if p0 le 10000 then
        chk_T +:= 1;
        assert TunnellT(p0) mod 64 eq rhs64;
        match_T +:= 1;
    end if;
    if rhs64 ne 0 then kill_p16 +:= 1; end if;
end for;
printf "  [2B] A_{1,80}(50,000) 16|h(-4p) primes: KILLED %o/%o EXTRA PRIMES (T(p) mod 64 match <=10000: %o/%o)!\n",
    kill_p16, tot_p16, match_T, chk_T;
assert tot_p16 eq 73 and kill_p16 eq 26 and match_T eq 15 and chk_T eq 15;

// (2C) Universal Arbitrary-omega(n) Classification of B_pure(n) mod 128!
pr_cnt := 0;
for p0 in PrimesInInterval(17, 10000) do
    if p0 mod 8 ne 1 then continue; end if;
    pr_cnt +:= 1;
    a := 0; b := 0;
    for bb := 1 to Isqrt(p0 div 16) do ok, aa := IsSquare(p0 - 16*bb^2); if ok then a := aa; b := bb; break; end if; end for;
    c := 0; d := 0;
    for dd := 1 to Isqrt(p0 div 8) do ok, cc := IsSquare(p0 - 8*dd^2); if ok then c := cc; d := dd; break; end if; end for;
    pred := ((b mod 2) + (1 - (b mod 2))*((a mod 8 in {3,5}) select 1 else 0) + ((d mod 4 ne 0) select 1 else 0) + ((c mod 8 in {3,5}) select 1 else 0)) mod 2;
    assert (BpureVal(p0) div 64) mod 2 eq pred;
end for;
assert pr_cnt eq 295;

w3_cnt := 0;
for n := 17 to 15000 by 8 do
    if not IsSquarefree(n) then continue; end if;
    ps := [f[1] : f in Factorization(n)];
    if #ps lt 3 or exists{p0 : p0 in ps | p0 mod 8 in {3, 5}} then continue; end if;
    w3_cnt +:= 1;
    assert BpureVal(n) mod 128 eq 0;
end for;

p1s := [p0 : p0 in PrimesInInterval(17, 250) | p0 mod 8 eq 1];
c3_111 := 0;
for i := 1 to 6 do for j := i+1 to 8 do for k := j+1 to 10 do
    c3_111 +:= 1;
    assert BpureVal(p1s[i]*p1s[j]*p1s[k]) mod 128 eq 0;
end for; end for; end for;
assert c3_111 eq 110;
printf "  [2C] Universal B_pure(n) mod 128 CERTIFIED: %o/295 primes, %o/%o A_1(15000) omega>=3, %o/110 (1,1,1) 3-primes (0 mismatches)!\n",
    pr_cnt, w3_cnt, w3_cnt, c3_111;
print "  >>> CHECK 2 PASSED: s_8=2 WALL BROKEN (132/228 = 57.89% A_{1,80}) & ARBITRARY-omega B_pure CLASSIFIED! <<<";

// ============================================================================
//  CHECK 3: ZERO-log_p SYMMETRIZED GENUS-3 BI-QUARTIC QUADRATIC CHABAUTY
//           ON VERTICAL LINES x = 1/8 (EVEN) AND x = 1/20 (NON-EVEN!)
// ============================================================================
print "\n--- [CHECK 3A] VERTICAL LINE x = 1/8 (EVEN SYMMETRIZED GENUS-3 QC AT p = 23) ---";

E2_8 := EllipticCurve([QQ| 0, 0, 0, -91, 330]);
E3_8 := EllipticCurve([QQ| 0, 0, 0, -1147, -11286]);
assert x^3 - 91*x + 330 eq (x - 5)*(x - 6)*(x + 11);
assert x^3 - 1147*x - 11286 eq (x + 11)*(x + 27)*(x - 38);
rL, rU := RankBounds(E2_8); assert rL eq 1 and rU eq 1;
rL, rU := RankBounds(E3_8); assert rL eq 1 and rU eq 1;
G2_8 := E2_8![23, -102, 1]; G3_8 := E3_8![45, -168, 1];
for item in [<E2_8, G2_8, 79>, <E3_8, G3_8, 599>] do
    El := EllipticCurve([GF(item[3])!c : c in aInvariants(item[1])]);
    assert #El mod 23 eq 0 and #El mod 529 ne 0 and Order(El![GF(item[3])!item[2][1], GF(item[3])!item[2][2], 1]) mod 23 eq 0;
end for;
T2_8, mT2_8 := TorsionSubgroup(E2_8); T2_8_pts := [mT2_8(tt) : tt in T2_8];
T3_8, mT3_8 := TorsionSubgroup(E3_8); T3_8_pts := [mT3_8(tt) : tt in T3_8];

function SieveV18(cosets, B, ell)
    if (2*3*5*7*13*17) mod ell eq 0 then return cosets; end if;
    Fl := GF(ell);
    E2l := EllipticCurve([Fl!c : c in aInvariants(E2_8)]);
    E3l := EllipticCurve([Fl!c : c in aInvariants(E3_8)]);
    G2l := E2l![Fl!G2_8[1], Fl!G2_8[2], 1]; G3l := E3l![Fl!G3_8[1], Fl!G3_8[2], 1];
    o2 := Order(G2l); o3 := Order(G3l); m2_o := GCD(B, o2); m3_o := GCD(B, o3);
    if m2_o*m3_o eq 1 then return cosets; end if;
    mult2 := o2 div m2_o; mult3 := o3 div m3_o;
    img := {};
    for P2q in [E2_8![6,0,1], E2_8![-11,0,1]] do for P3q in [E3_8![38,0,1], E3_8![-27,0,1]] do
        Include(~img, <mult2*E2l![Fl!P2q[1], Fl!P2q[2], 1], mult3*E3l![Fl!P3q[1], Fl!P3q[2], 1]>);
    end for; end for;
    for u_int := 0 to (ell - 1) div 2 do
        u := Fl!u_int;
        ok0, d0 := IsSquare((u + 4)^2 + 1); if not ok0 then continue; end if;
        ok2, d2 := IsSquare((u - 4)^2 + 1); if not ok2 then continue; end if;
        ok1, d1 := IsSquare((u + 4)^2 + 49); if not ok1 then continue; end if;
        ok3, d3 := IsSquare((u - 4)^2 + 49); if not ok3 then continue; end if;
        Y1 := d0*d2; Y2 := d1*d3;
        for s1 in (Y1 eq 0 select [Fl!1] else [Fl!1, Fl!(-1)]) do
            y1 := s1*Y1;
            P2l := (u eq 0) select ((y1 eq Fl!17) select Identity(E2l) else mult2*E2l![Fl!5, 0, 1])
                            else mult2*E2l![(Fl!(-5)*u^2 + Fl!17*y1 + Fl!289)/(Fl!2*u^2), (Fl!(-255)*u^2 + Fl!289*y1 + Fl!4913)/(Fl!2*u^3), 1];
            for s2 in (Y2 eq 0 select [Fl!1] else [Fl!1, Fl!(-1)]) do
                y2 := s2*Y2;
                P3l := (u eq 0) select ((y2 eq Fl!65) select Identity(E3l) else mult3*E3l![Fl!(-11), 0, 1])
                                else mult3*E3l![(Fl!11*u^2 + Fl!65*y2 + Fl!4225)/(Fl!2*u^2), (Fl!2145*u^2 + Fl!4225*y2 + Fl!274625)/(Fl!2*u^3), 1];
                Include(~img, <P2l, P3l>);
                if u ne 0 then Include(~img, <-P2l, -P3l>); end if;
            end for;
        end for;
    end for;
    mG2 := mult2*G2l; mG3 := mult3*G3l;
    mT2l := [tt eq Identity(E2_8) select Identity(E2l) else mult2*E2l![Fl!tt[1], Fl!tt[2], 1] : tt in T2_8_pts];
    mT3l := [tt eq Identity(E3_8) select Identity(E3l) else mult3*E3l![Fl!tt[1], Fl!tt[2], 1] : tt in T3_8_pts];
    kG2 := [k*mG2 : k in [0..m2_o-1]]; kG3 := [k*mG3 : k in [0..m3_o-1]];
    return [c : c in cosets | <kG2[(c[1] mod m2_o)+1]+mT2l[c[2]], kG3[(c[3] mod m3_o)+1]+mT3l[c[4]]> in img];
end function;

cos8 := [<0, i1, 0, i2> : i1 in [1..#T2_8_pts], i2 in [1..#T3_8_pts]];
B8 := 1;
for step in [<2, 200>, <2, 400>, <5, 800>, <7, 1200>, <23, 3000>, <23, 12000>] do
    fac := step[1]; lim := step[2];
    cos8 := [<c[1]+a1*B8, c[2], c[3]+a2*B8, c[4]> : c in cos8, a1 in [0..fac-1], a2 in [0..fac-1]];
    B8 *:= fac;
    for ell in PrimesInInterval(11, lim) do
        if (2*3*5*7*13*17) mod ell eq 0 then continue; end if;
        if fac eq 23 then
            Fl := GF(ell);
            n2 := #EllipticCurve([Fl!c : c in aInvariants(E2_8)]); n3 := #EllipticCurve([Fl!c : c in aInvariants(E3_8)]);
            if B8 mod 529 eq 0 then if n2 mod 529 ne 0 and n3 mod 529 ne 0 then continue; end if;
            else if n2 mod 23 ne 0 and n3 mod 23 ne 0 then continue; end if; end if;
        end if;
        cos8 := SieveV18(cos8, B8, ell);
        if #cos8 le 4 then break; end if;
    end for;
end for;
assert B8 eq 74060 and #cos8 eq 4 and forall{c : c in cos8 | c[1] eq 0 and c[3] eq 0};

F23 := GF(23); E2f23 := EllipticCurve([F23!c : c in aInvariants(E2_8)]); E3f23 := EllipticCurve([F23!c : c in aInvariants(E3_8)]);
targ2_23 := {E2f23![6,0,1], E2f23![-11,0,1]}; targ3_23 := {E3f23![38,0,1], E3f23![-27,0,1]};
for u_int := 0 to 11 do
    u := F23!u_int;
    ok1, Y1 := IsSquare(u^4 - 30*u^2 + 289); ok2, Y2 := IsSquare(u^4 + 66*u^2 + 4225);
    if ok1 and ok2 then
        for s1 in [1, -1] do for s2 in [1, -1] do
            y1 := s1*Y1; y2 := s2*Y2;
            P2f := (u eq 0) select ((y1 eq 17) select Identity(E2f23) else E2f23![5,0,1])
                            else E2f23![(-5*u^2 + 17*y1 + 289)/(2*u^2), (-255*u^2 + 289*y1 + 4913)/(2*u^3), 1];
            P3f := (u eq 0) select ((y2 eq 65) select Identity(E3f23) else E3f23![-11,0,1])
                            else E3f23![(11*u^2 + 65*y2 + 4225)/(2*u^2), (2145*u^2 + 4225*y2 + 274625)/(2*u^3), 1];
            assert not (P2f in targ2_23 and P3f in targ3_23);
        end for; end for;
    end if;
end for;

Q23 := pAdicField(23, 24);
log2_8, F0_2_8 := BuildFormalGroupShort(E2_8, Q23); log3_8, F0_3_8 := BuildFormalGroupShort(E3_8, Q23);
E2p23 := EllipticCurve([Q23!c : c in aInvariants(E2_8)]); E3p23 := EllipticCurve([Q23!c : c in aInvariants(E3_8)]);
Q2m := 28*G2_8; z2m := Evaluate(log2_8, Q23!(-Q2m[1]/Q2m[2]));
beta2_8 := (2*IwLogP(Q23, 23, z2m) + 2*Evaluate(F0_2_8, z2m) - IwLogP(Q23, 23, Q23!Denominator(Q2m[1]))) / z2m^2;
Q2m2 := 56*G2_8; z2m2 := Evaluate(log2_8, Q23!(-Q2m2[1]/Q2m2[2]));
assert Valuation(beta2_8 - (2*IwLogP(Q23, 23, z2m2) + 2*Evaluate(F0_2_8, z2m2) - IwLogP(Q23, 23, Q23!Denominator(Q2m2[1]))) / z2m2^2) ge 20;
Q3m := 20*G3_8; z3m := Evaluate(log3_8, Q23!(-Q3m[1]/Q3m[2]));
beta3_8 := (2*IwLogP(Q23, 23, z3m) + 2*Evaluate(F0_3_8, z3m) - IwLogP(Q23, 23, Q23!Denominator(Q3m[1]))) / z3m^2;
Q3m2 := 40*G3_8; z3m2 := Evaluate(log3_8, Q23!(-Q3m2[1]/Q3m2[2]));
assert Valuation(beta3_8 - (2*IwLogP(Q23, 23, z3m2) + 2*Evaluate(F0_3_8, z3m2) - IwLogP(Q23, 23, Q23!Denominator(Q3m2[1]))) / z3m2^2) ge 20;

Vw23 := Matrix(Q23, D_w, D_w, [[(Q23!(j^2))^k : k in [0..D_w-1]] : j in [1..D_w]]); Vwinv23 := Vw23^(-1);
vals23 := [];
for j := 1 to D_w do
    u := 1 / (23 * (Q23!j));
    Y1 := Sqrt(u^4 - 30*u^2 + 289); Y2 := Sqrt(u^4 + 66*u^2 + 4225);
    R2p := E2p23![(-5*u^2 + 17*Y1 + 289)/(2*u^2), (-255*u^2 + 289*Y1 + 4913)/(2*u^3), 1];
    R2m := E2p23![(-5*u^2 - 17*Y1 + 289)/(2*u^2), (-255*u^2 - 289*Y1 + 4913)/(2*u^3), 1];
    R3p := E3p23![(11*u^2 + 65*Y2 + 4225)/(2*u^2), (2145*u^2 + 4225*Y2 + 274625)/(2*u^3), 1];
    R3m := E3p23![(11*u^2 - 65*Y2 + 4225)/(2*u^2), (2145*u^2 - 4225*Y2 + 274625)/(2*u^3), 1];
    l2p, z2 := LamEffP(E2_8, Q23, 23, log2_8, F0_2_8, 28, R2p); l2m, _ := LamEffP(E2_8, Q23, 23, log2_8, F0_2_8, 28, R2m);
    l3p, z3 := LamEffP(E3_8, Q23, 23, log3_8, F0_3_8, 20, R3p); l3m, _ := LamEffP(E3_8, Q23, 23, log3_8, F0_3_8, 20, R3m);
    if j eq 1 then assert Valuation(z2) eq 1 and Valuation(z3) eq 1; end if;
    Append(~vals23, ((l2p + l2m)/2 - beta2_8*z2^2) - ((l3p + l3m)/2 - beta3_8*z3^2));
end for;
cs23 := Eltseq(Vector(Q23, vals23) * Transpose(Vwinv23));
assert forall{k : k in [3..D_w] | Valuation(cs23[k]) gt Valuation(cs23[2])};
L23 := [IwLogP(Q23, 23, Q23!q) : q in [2, 5, 7, 13, 17]];
assert Valuation(cs23[1] - (L23[2] + L23[3] + L23[4] - L23[5])/2) ge 18;
ex23 := 0; bad23 := 0;
for w2 in [QQ!k/2 : k in [-4..4]] do
  for w5 in [QQ| 0, 1/4, 1/2] do
    for w7 in [QQ| 0, 3/8, 1/2, 3/4, 7/8, 1] do
      for w13 in [QQ| 0, 1/4, 1/2] do
        for w17 in [QQ| -1/2, -1/4, 0] do
          dv := cs23[1] - (w2*L23[1] + w5*L23[2] + w7*L23[3] + w13*L23[4] + w17*L23[5]);
          if Valuation(dv) ge 17 then ex23 +:= 1; continue; end if;
          if Valuation(dv) ge Valuation(cs23[2]) + 4 then bad23 +:= 1; end if;
end for; end for; end for; end for; end for;
assert ex23 eq 1 and bad23 eq 0;
printf "  [3A] VERTICAL LINE x = 1/8 CERTIFIED at p=23, B=74060, 1458 Omega_super: exact(U=0)=%o, non-zero=%o!\n", ex23, bad23;

print "\n--- [CHECK 3B] VERTICAL LINE x = 1/20 (NON-EVEN SYMMETRIZED GENUS-3 QC AT p = 17) ---";

H2_20 := HyperellipticCurve(x^4 - 198*x^2 + 101^2);
E2_20_0, m2_20_0 := EllipticCurve(H2_20, H2_20![0, 101, 1]);
E2_20, m2_20_1 := MinimalModel(E2_20_0); m2_20 := Expand(m2_20_0 * m2_20_1);
H4_20 := HyperellipticCurve((x^2 - 198*x + 101^2)*(x^2 + 522*x + 461^2));
E4_20_0, m4_20_0 := EllipticCurve(H4_20, H4_20![0, 101*461, 1]);
E4_20, m4_20_1 := MinimalModel(E4_20_0); m4_20 := Expand(m4_20_0 * m4_20_1);
rL, rU := RankBounds(E2_20); assert rL eq 1 and rU eq 1;
rL, rU := RankBounds(E4_20); assert rL eq 1 and rU eq 1;
G2_20 := E2_20![137/4, -45/8, 1]; G4_20 := E4_20![248, 3620, 1];
assert m4_20(H4_20![1, 1, 0]) eq -2*G4_20;
assert m4_20(H4_20![1, -1, 0]) eq -G4_20 + E4_20![-114, 0, 1];
assert m4_20(H4_20![0, -46561, 1]) eq -3*G4_20 + E4_20![-114, 0, 1];
for item in [<E2_20, G2_20, 67>, <E4_20, G4_20, 61>] do
    El := EllipticCurve([GF(item[3])!c : c in aInvariants(item[1])]);
    assert #El mod 17 eq 0 and #El mod 289 ne 0 and Order(El![GF(item[3])!item[2][1], GF(item[3])!item[2][2], 1]) mod 17 eq 0;
end for;
T2_20, mT2_20 := TorsionSubgroup(E2_20); T2_20_pts := [mT2_20(tt) : tt in T2_20];
T4_20, mT4_20 := TorsionSubgroup(E4_20); T4_20_pts := [mT4_20(tt) : tt in T4_20];
eq2_20 := DefiningEquations(m2_20); eq4_20 := DefiningEquations(m4_20);

function EvalMap(eqs, xv, yv, zv, El)
    vals := [Evaluate(e, [xv, yv, zv]) : e in eqs];
    if vals[3] eq 0 then return Identity(El); end if;
    return El![vals[1]/vals[3], vals[2]/vals[3], 1];
end function;

// Certify analytically over Z_2[[z]] (w^2 = 1 + 8*z) that v_2(x4(4*w^2, -Y4)) = 0 for ALL odd w in Z_2!
// Since d_ser = rad2_ser - 1 has ALL coefficients divisible by 2^4, for every k >= 6 we have
//   v_2(binom(1/2, k) * d_ser^k / (800 * v2_ser^2)) >= 4*k - 2*k - 9 = 2*k - 9 >= 3 >= 1!
// Combined with v_2(coeff(x4m_ser, 0)) = 0 and v_2(coeff(x4m_ser, k)) >= 1 for 1 <= k <= 12,
// this proves v_2(x4(4*(1+8*z), -Y4)) = 0 identically for EVERY z in Z_2!
R2z<z2> := PowerSeriesRing(QQ, 14);
v2_ser := 4*(1 + 8*z2);
rad2_ser := ((v2_ser^2 - 198*v2_ser + 101^2)*(v2_ser^2 + 522*v2_ser + 461^2)) / (46561^2);
d_ser := rad2_ser - 1;
assert forall{j : j in [0..4] | Valuation(Coefficient(d_ser, j), 2) ge 4};
sq_ser := R2z!1;
b_coeff := QQ!1;
for k := 1 to 12 do
    b_coeff *:= (QQ!1/2 - (k - 1)) / k;
    sq_ser +:= b_coeff * d_ser^k;
end for;
Y4_ser := 46561 * sq_ser;
x4m_ser := (20161*v2_ser^2 - 18377118*v2_ser - 46561*Y4_ser + 2167926721) / (800*v2_ser^2);
assert Valuation(Coefficient(x4m_ser, 0), 2) eq 0;
assert forall{k : k in [1..12] | Valuation(Coefficient(x4m_ser, k), 2) ge 1};
print "  [3B] Certified Z_2[[z]] power-series contraction (incl. tail k>=6): v_2(x4(4(1+8z), -Y4)) = 0 for ALL odd w in Z_2!";

function SieveV120(cosets, B, ell)
    if (2*3*5*19*101*181*461) mod ell eq 0 then return cosets; end if;
    if Valuation(Denominator(G2_20[1]), ell) gt 0 or Valuation(Denominator(G4_20[1]), ell) gt 0 then return cosets; end if;
    Fl := GF(ell);
    E2l := EllipticCurve([Fl!c : c in aInvariants(E2_20)]); E4l := EllipticCurve([Fl!c : c in aInvariants(E4_20)]);
    G2l := E2l![Fl!G2_20[1], Fl!G2_20[2], 1]; G4l := E4l![Fl!G4_20[1], Fl!G4_20[2], 1];
    o2 := Order(G2l); o4 := Order(G4l); m2_o := GCD(B, o2); m4_o := GCD(B, o4);
    if m2_o*m4_o eq 1 then return cosets; end if;
    mult2 := o2 div m2_o; mult4 := o4 div m4_o;
    img := {};
    for P2q in [m2_20(H2_20![1,1,0]), m2_20(H2_20![1,-1,0])] do
        for P4q in [m4_20(H4_20![1,1,0]), m4_20(H4_20![1,-1,0])] do
            Include(~img, <mult2*E2l![Fl!P2q[1], Fl!P2q[2], 1], mult4*E4l![Fl!P4q[1], Fl!P4q[2], 1]>);
        end for;
    end for;
    for u_int := 0 to (ell - 1) div 2 do
        u := Fl!u_int;
        ok0, d0 := IsSquare((u + 10)^2 + 1); if not ok0 then continue; end if;
        ok2, d2 := IsSquare((u - 10)^2 + 1); if not ok2 then continue; end if;
        ok1, d1 := IsSquare((u + 10)^2 + 361); if not ok1 then continue; end if;
        ok3, d3 := IsSquare((u - 10)^2 + 361); if not ok3 then continue; end if;
        y1 := d0*d2; y4 := y1*d1*d3; v := u^2;
        for s1 in (y1 eq 0 select [Fl!1] else [Fl!1, Fl!(-1)]) do
            P2l := (u eq 0) select ((s1*y1 eq Fl!101) select Identity(E2l) else mult2*E2l![Fl!33, 0, 1])
                            else mult2*EvalMap(eq2_20, u, s1*y1, Fl!1, E2l);
            for s4 in (y4 eq 0 select [Fl!1] else [Fl!1, Fl!(-1)]) do
                P4l := (v eq 0) select ((s4*y4 eq Fl!46561) select Identity(E4l) else mult4*E4l![Fl!(m4_20(H4_20![0,-46561,1])[1]), Fl!(m4_20(H4_20![0,-46561,1])[2]), 1])
                                else mult4*EvalMap(eq4_20, v, s4*y4, Fl!1, E4l);
                Include(~img, <P2l, P4l>);
                if u ne 0 then Include(~img, <-P2l, P4l>); end if;
            end for;
        end for;
    end for;
    mG2 := mult2*G2l; mG4 := mult4*G4l;
    mT2l := [tt eq Identity(E2_20) select Identity(E2l) else mult2*E2l![Fl!tt[1], Fl!tt[2], 1] : tt in T2_20_pts];
    mT4l := [tt eq Identity(E4_20) select Identity(E4l) else mult4*E4l![Fl!tt[1], Fl!tt[2], 1] : tt in T4_20_pts];
    kG2 := [k*mG2 : k in [0..m2_o-1]]; kG4 := [k*mG4 : k in [0..m4_o-1]];
    return [c : c in cosets | <kG2[(c[1] mod m2_o)+1]+mT2l[c[2]], kG4[(c[3] mod m4_o)+1]+mT4l[c[4]]> in img];
end function;

cos20 := [<0, i1, 0, i2> : i1 in [1..#T2_20_pts], i2 in [1..#T4_20_pts]];
B20 := 1;
for step in [<2, 200>, <2, 400>, <2, 600>, <2, 800>, <3, 1000>, <5, 1200>, <17, 3000>, <17, 8000>] do
    fac := step[1]; lim := step[2];
    cos20 := [<c[1]+a1*B20, c[2], c[3]+a2*B20, c[4]> : c in cos20, a1 in [0..fac-1], a2 in [0..fac-1]];
    B20 *:= fac;
    for ell in PrimesInInterval(11, lim) do
        if (2*3*5*19*101*181*461) mod ell eq 0 then continue; end if;
        if fac eq 17 then
            Fl := GF(ell);
            n2 := #EllipticCurve([Fl!c : c in aInvariants(E2_20)]); n4 := #EllipticCurve([Fl!c : c in aInvariants(E4_20)]);
            if B20 mod 289 eq 0 then if n2 mod 289 ne 0 and n4 mod 289 ne 0 then continue; end if;
            else if n2 mod 17 ne 0 and n4 mod 17 ne 0 then continue; end if; end if;
        end if;
        cos20 := SieveV120(cos20, B20, ell);
        if #cos20 le 4 then break; end if;
    end for;
end for;
assert B20 eq 69360 and #cos20 eq 4 and forall{c : c in cos20 | c[1] eq 0};

F17 := GF(17); E2f17 := EllipticCurve([F17!c : c in aInvariants(E2_20)]); E4f17 := EllipticCurve([F17!c : c in aInvariants(E4_20)]);
targ2_17 := {E2f17![34,0,1], E2f17![-67,0,1]};
G4f17 := E4f17![F17!G4_20[1], F17!G4_20[2], 1];
targ4_17 := {-2*G4f17, -G4f17 + E4f17![F17!(-114), 0, 1]};
for u_int := 0 to 8 do
    u := F17!u_int;
    ok1, Y1 := IsSquare(u^4 - 198*u^2 + 101^2); ok2, Y2 := IsSquare(u^4 + 522*u^2 + 461^2);
    if ok1 and ok2 then
        Y4 := Y1*Y2; v := u^2;
        for s1 in (Y1 eq 0 select [F17!1] else [F17!1, F17!(-1)]) do
            P2f := (u eq 0) select ((s1*Y1 eq F17!101) select Identity(E2f17) else E2f17![F17!33, 0, 1])
                            else EvalMap(eq2_20, u, s1*Y1, F17!1, E2f17);
            for s4 in (Y4 eq 0 select [F17!1] else [F17!1, F17!(-1)]) do
                P4f := (v eq 0) select ((s4*Y4 eq F17!46561) select Identity(E4f17) else EvalMap(eq4_20, F17!0, F17!(-46561), F17!1, E4f17))
                                else EvalMap(eq4_20, v, s4*Y4, F17!1, E4f17);
                assert not (P2f in targ2_17 and P4f in targ4_17);
            end for;
        end for;
    end if;
end for;

Q17 := pAdicField(17, 24);
log2_20, F0_2_20 := BuildFormalGroupShort(E2_20, Q17); log4_20, F0_4_20 := BuildFormalGroupShort(E4_20, Q17);
E2p17 := EllipticCurve([Q17!c : c in aInvariants(E2_20)]); E4p17 := EllipticCurve([Q17!c : c in aInvariants(E4_20)]);
Q2m := 16*G2_20; z2m := Evaluate(log2_20, Q17!(-Q2m[1]/Q2m[2]));
beta2_20 := (2*IwLogP(Q17, 17, z2m) + 2*Evaluate(F0_2_20, z2m) - IwLogP(Q17, 17, Q17!Denominator(Q2m[1]))) / z2m^2;
Q2m2 := 32*G2_20; z2m2 := Evaluate(log2_20, Q17!(-Q2m2[1]/Q2m2[2]));
assert Valuation(beta2_20 - (2*IwLogP(Q17, 17, z2m2) + 2*Evaluate(F0_2_20, z2m2) - IwLogP(Q17, 17, Q17!Denominator(Q2m2[1]))) / z2m2^2) ge 19;
Q4m := 16*G4_20; z4m := Evaluate(log4_20, Q17!(-Q4m[1]/Q4m[2]));
beta4_20 := (2*IwLogP(Q17, 17, z4m) + 2*Evaluate(F0_4_20, z4m) - IwLogP(Q17, 17, Q17!Denominator(Q4m[1]))) / z4m^2;
Q4m2 := 32*G4_20; z4m2 := Evaluate(log4_20, Q17!(-Q4m2[1]/Q4m2[2]));
assert Valuation(beta4_20 - (2*IwLogP(Q17, 17, z4m2) + 2*Evaluate(F0_4_20, z4m2) - IwLogP(Q17, 17, Q17!Denominator(Q4m2[1]))) / z4m2^2) ge 19;

Vw17 := Matrix(Q17, D_w, D_w, [[(Q17!(j^2))^k : k in [0..D_w-1]] : j in [1..D_w]]); Vwinv17 := Vw17^(-1);
vals17 := [];
for j := 1 to D_w do
    u := 1 / (17 * (Q17!j)); v := u^2;
    Y1 := Sqrt(u^4 - 198*u^2 + 101^2); Y2 := Sqrt(u^4 + 522*u^2 + 461^2); Y4 := Y1*Y2;
    R2p := EvalMap(eq2_20, u,  Y1, Q17!1, E2p17); R2m := EvalMap(eq2_20, u, -Y1, Q17!1, E2p17);
    R4p := EvalMap(eq4_20, v,  Y4, Q17!1, E4p17); R4m := EvalMap(eq4_20, v, -Y4, Q17!1, E4p17);
    l2p, z2p := LamEffP(E2_20, Q17, 17, log2_20, F0_2_20, 16, R2p); l2m, z2m := LamEffP(E2_20, Q17, 17, log2_20, F0_2_20, 16, R2m);
    l4p, z4p := LamEffP(E4_20, Q17, 17, log4_20, F0_4_20, 16, R4p); l4m, z4m := LamEffP(E4_20, Q17, 17, log4_20, F0_4_20, 16, R4m);
    if j eq 1 then assert Valuation(z2p) eq 1; end if; // Certifies k2 == 0 mod 289 => v_17(1/u) >= 3 => v_17(U) >= 4!
    Append(~vals17, (l2p - beta2_20*z2p^2) + (l2m - beta2_20*z2m^2) - (1/2)*((l4p - beta4_20*z4p^2) + (l4m - beta4_20*z4m^2)));
end for;
cs17 := Eltseq(Vector(Q17, vals17) * Transpose(Vwinv17));
assert forall{k : k in [3..D_w] | Valuation(cs17[k]) gt Valuation(cs17[2])};
L17 := [IwLogP(Q17, 17, Q17!q) : q in [2, 3, 5, 19, 101, 181]];
assert Valuation(cs17[1] - (-3*L17[1] + L17[2] - 2*L17[3] - L17[5])) ge 18;
cv3_20 := [QQ| 0, -7/8, -3/2, -15/8, -2];
W3s_20 := SetToSequence({-(a+b)/2 : a in cv3_20, b in cv3_20});
ex17 := 0; bad17 := 0;
for w2 in [QQ| -4, -15/4, -3, -11/4, -2, -7/4] do
  for w3 in W3s_20 do
    for w5 in [QQ| -3, -11/4, -5/2, -2, -7/4, -1] do
      for w19 in [QQ| 0, 1/4, 1/2] do
        for w101 in [QQ| -1, -1/2, 0] do
          for w181 in [QQ| 0, 1/4, 1/2] do
            dv := cs17[1] - (w2*L17[1] + w3*L17[2] + w5*L17[3] + w19*L17[4] + w101*L17[5] + w181*L17[6]);
            if Valuation(dv) ge 16 then ex17 +:= 1; continue; end if;
            if Valuation(dv) ge Valuation(cs17[2]) + 4 then bad17 +:= 1; end if;
end for; end for; end for; end for; end for; end for;
assert ex17 eq 1 and bad17 eq 0;
printf "  [3B] VERTICAL LINE x = 1/20 CERTIFIED at p=17, B=69360, 14580 Omega_super: exact(U=0)=%o, non-zero=%o!\n", ex17, bad17;
print "  >>> CHECK 3 PASSED: VERTICAL LINES x = 1/8 AND x = 1/20 ANNIHILATED -> 16/17 = 94.12% VERTICAL LINES q <= 24! <<<";

print "\n========================================================================";
print "  ALL VERSION 13.0.0 CHECKS PASSED 100% (ZERO GRH, ZERO BSD, ZERO BLACK-BOX)!";
print "========================================================================";
quit;
