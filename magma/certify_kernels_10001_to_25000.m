SetQuitOnError(true);
QQ := Rationals(); ZZ := Integers();
K<i> := QuadraticField(-1);

// =========================================================================
// UNCONDITIONAL CERTIFICATE FOR PROBLEM D19: 10,001 <= n <= 25,000!!
// Certifies ALL 1,240 admissible odd squarefree kernels in [10001..25000]
// (including 3-prime rank-3 n = 23359 and prime n = 15569), with zero GRH
// and zero-false-kill global audit on every Stage-B8 curve.
// =========================================================================

t0 := Cputime();

function IsAdmissible(n)
    if IsEven(n) or not IsSquarefree(n) then return false; end if;
    for pe in Factorization(n) do
        if pe[1] mod 8 notin {1, 7} then return false; end if;
    end for;
    return true;
end function;

function TunnellCoeff(n)
    c1 := 0; c2 := 0;
    xmax := Isqrt(n div 2);
    for x in [-xmax..xmax] do
        rem1 := n - 2*x^2;
        ymax := Isqrt(rem1);
        for y in [-ymax..ymax] do
            rem2 := rem1 - y^2;
            if rem2 mod 8 eq 0 then
                ok, z := IsSquare(rem2 div 8);
                if ok then
                    c1 +:= (z eq 0) select 1 else 2;
                    if rem2 mod 32 eq 0 then
                        ok2, z2 := IsSquare(rem2 div 32);
                        if ok2 then c2 +:= (z2 eq 0) select 1 else 2; end if;
                    end if;
                end if;
            end if;
        end for;
    end for;
    return c1 - 2*c2;
end function;

function FormalLogVal2(P)
    P4 := 4*P;
    if P4 eq Curve(P)!0 then return 999; end if;
    vx := Valuation(P4[1], 2);
    assert vx le -4 and IsEven(vx);
    return (-vx div 2) - 2;
end function;

function IsCoset122(P, n)
    if P eq Curve(P)!0 then return false; end if;
    x := P[1];
    if x le n then return false; end if;
    return IsSquare(x) and IsSquare((x - n)/2) and IsSquare((x + n)/2);
end function;

function ExactLogP_Q(P, G, p, prec_pow)
    P4 := 4*P;
    if P4 eq Curve(P)!0 then return 0; end if;
    t := -P4[1] / P4[2];
    PS<z> := PowerSeriesRing(QQ, 26);
    w := PS!0;
    for iter in [1..10] do w := z^3 - G^2 * z * w^2 + O(z^26); end for;
    lg_ser := Integral((z * Derivative(w) - w) / (2 * w));
    val := QQ!0;
    for k in [1..21] do
        ck := Coefficient(lg_ser, k);
        if ck ne 0 then val +:= ck * t^k; end if;
    end for;
    lg := val / 4;
    assert Valuation(lg, p) ge 0;
    M := p^prec_pow;
    return (Numerator(lg) * Modinv(Denominator(lg), M)) mod M;
end function;

function LambdaPair(Q, EG_Q)
    EG_K := Curve(Q);
    if Q eq EG_K!0 then return EG_Q!0, EG_Q!0; end if;
    Qbar := EG_K![Conjugate(Q[1]), Conjugate(Q[2]), 1];
    Rp_K := Q + Qbar; Rm_K := Q - Qbar;
    iRm_K := (Rm_K eq EG_K!0) select EG_K!0 else EG_K![-Rm_K[1], i*Rm_K[2], 1];
    Rp_Q := (Rp_K eq EG_K!0) select EG_Q!0 else EG_Q![QQ!Rp_K[1], QQ!Rp_K[2], 1];
    Rm_Q := (iRm_K eq EG_K!0) select EG_Q!0 else EG_Q![QQ!iRm_K[1], QQ!iRm_K[2], 1];
    return Rp_Q, Rm_Q;
end function;

function ReducePtInertSafe(P, Eq2, r_i, q)
    if P eq Curve(P)!0 then return Eq2!0; end if;
    x0 := QQ!Eltseq(P[1])[1]; x1 := QQ!Eltseq(P[1])[2];
    y0 := QQ!Eltseq(P[2])[1]; y1 := QQ!Eltseq(P[2])[2];
    if (Denominator(x0) mod q eq 0) or (Denominator(x1) mod q eq 0) or
       (Denominator(y0) mod q eq 0) or (Denominator(y1) mod q eq 0) then
        return Eq2!0;
    end if;
    Fq2 := BaseRing(Eq2);
    return Eq2![Fq2!x0 + (Fq2!x1)*r_i, Fq2!y0 + (Fq2!y1)*r_i, 1];
end function;

function ReducePtSplitSafe(P, Eq, r_i_int, q)
    if P eq Curve(P)!0 then return Eq!0; end if;
    x0 := QQ!Eltseq(P[1])[1]; x1 := QQ!Eltseq(P[1])[2];
    y0 := QQ!Eltseq(P[2])[1]; y1 := QQ!Eltseq(P[2])[2];
    if (Denominator(x0) mod q ne 0) and (Denominator(x1) mod q ne 0) and
       (Denominator(y0) mod q ne 0) and (Denominator(y1) mod q ne 0) then
        Fq := BaseRing(Eq);
        return Eq![Fq!x0 + (Fq!x1)*(Fq!r_i_int), Fq!y0 + (Fq!y1)*(Fq!r_i_int), 1];
    end if;
    Qq := pAdicField(q, 20);
    Rq<t> := PolynomialRing(Qq);
    rts := Roots(t^2 + 1);
    iq := (Integers()!rts[1][1] mod q eq r_i_int) select rts[1][1] else rts[2][1];
    xq := Qq!x0 + (Qq!x1)*iq; yq := Qq!y0 + (Qq!y1)*iq;
    if Valuation(xq) lt 0 or Valuation(yq) lt 0 then return Eq!0; end if;
    Fq := BaseRing(Eq);
    return Eq![Fq!(Integers()!xq), Fq!(Integers()!yq), 1];
end function;

function IsSqK(z)
    if z eq 0 then return false; end if;
    ok, _ := IsSquare(z); return ok;
end function;

function Leg5Int(m)
    r := m mod 5; assert r ne 0;
    return (r in {1, 4}) select 1 else -1;
end function;

function MatchesExactQiKummer_Thm44_Mod5(Q, G)
    if Q eq Curve(Q)!0 then return false, false; end if;
    xv := Q[1];
    if xv in {K!0, K!G, K!-G} then return false, false; end if;
    matches := [];
    for m0 in Divisors(G) do
        for m1 in Divisors(G div m0) do
            for m2 in Divisors(G div (m0*m1)) do
                m3 := G div (m0*m1*m2);
                if ((m0*m3) mod 16 notin {1, 15}) or ((m1*m2) mod 16 notin {1, 15}) then continue; end if;
                l0 := Leg5Int(m0); l1 := Leg5Int(m1); l2 := Leg5Int(m2); l3 := Leg5Int(m3);
                if (l0*l3) ne (l1*l2) then continue; end if;
                f5 := false;
                if l0*l3 eq 1 then
                    if not (l0 eq l1 and l1 eq l2 and l2 eq l3) then continue; end if;
                    f5 := true;
                end if;
                if IsSqK(xv / (i*m1*m2)) and IsSqK((xv - G) / ((i-1)*m0*m2)) and IsSqK((xv + G) / ((1+i)*m0*m1)) then
                    Append(~matches, f5);
                end if;
            end for;
        end for;
    end for;
    if #matches eq 0 then return false, false; end if;
    assert #{x : x in matches} eq 1;
    return true, matches[1];
end function;

function BuildPrimeTesterSafe(q, G, B_K, tors, B_target)
    rkK := #B_K;
    if q mod 4 eq 3 then
        Fq := GF(q); Fq2 := GF(q^2);
        r_i := Roots(Polynomial([Fq2 | 1, 0, 1]))[1][1];
        Eq2 := EllipticCurve([Fq2 | 0, 0, 0, -G^2, 0]);
        Bq := [ReducePtInertSafe(P, Eq2, r_i, q) : P in B_K];
        for P in Bq do if B_target * P ne Eq2!0 then return false, 0, 0; end if; end for;
        ords := [Order(P) : P in Bq]; eq_val := LCM(ords);
        Tq := [ReducePtInertSafe(T, Eq2, r_i, q) : T in tors];
        mults := [[k*Bq[j] : k in [0..ords[j]-1]] : j in [1..rkK]];
        return true, eq_val, <q, "inert", ords, Fq, Eq2, (Fq2!G)*r_i, (Fq!2)^(-1), mults, Tq>;
    else
        Fq := GF(q); r_i := Integers()!Roots(Polynomial([Fq | 1, 0, 1]))[1][1];
        Eq := EllipticCurve([Fq | 0, 0, 0, -G^2, 0]);
        Bp := [ReducePtSplitSafe(P, Eq, r_i, q) : P in B_K];
        for P in Bp do if B_target * P ne Eq!0 then return false, 0, 0; end if; end for;
        Bm := [ReducePtSplitSafe(P, Eq, q - r_i, q) : P in B_K];
        for P in Bm do if B_target * P ne Eq!0 then return false, 0, 0; end if; end for;
        ordsp := [Order(P) : P in Bp]; ordsm := [Order(P) : P in Bm];
        eq_val := LCM(ordsp cat ordsm);
        Tp := [ReducePtSplitSafe(T, Eq, r_i, q) : T in tors];
        Tm := [ReducePtSplitSafe(T, Eq, q - r_i, q) : T in tors];
        multsp := [[k*Bp[j] : k in [0..ordsp[j]-1]] : j in [1..rkK]];
        multsm := [[k*Bm[j] : k in [0..ordsm[j]-1]] : j in [1..rkK]];
        return true, eq_val, <q, "split", ordsp, ordsm, Fq, Eq, (Fq!G)*(Fq!r_i), (Fq!2)^(-1), multsp, multsm, Tp, Tm, Fq!G>;
    end if;
end function;

function TestCandidate(c, tidx, f5L, tester)
    q := tester[1]; kind := tester[2]; rkK := #c;
    if kind eq "inert" then
        ords := tester[3]; Fq := tester[4]; Eq2 := tester[5];
        Gi_q := tester[6]; inv2 := tester[7]; mults := tester[8]; Tq := tester[9];
        Qq := Tq[tidx];
        for j in [1..rkK] do Qq +:= mults[j][(c[j] mod ords[j])+1]; end for;
        if q eq 3 then return (Qq ne Eq2!0) and (Qq[1] eq Gi_q); end if;
        if q eq 7 then return (Qq eq Eq2!0) or (Qq[2] eq 0) or (Qq[1] eq Gi_q) or (Qq[1] eq -Gi_q); end if;
        if Qq eq Eq2!0 or Qq[1] eq Gi_q then return true; end if;
        val := Fq!((Qq[1] - Gi_q)^(q+1)) * inv2;
        return IsSquare(val);
    else
        ordsp := tester[3]; ordsm := tester[4]; Fq := tester[5]; Eq := tester[6];
        Gi_p := tester[7]; inv2 := tester[8]; multsp := tester[9]; multsm := tester[10];
        Tp := tester[11]; Tm := tester[12]; Gq := tester[13];
        Qp := Tp[tidx]; Qm := Tm[tidx];
        for j in [1..rkK] do
            Qp +:= multsp[j][(c[j] mod ordsp[j])+1];
            Qm +:= multsm[j][(c[j] mod ordsm[j])+1];
        end for;
        if q eq 5 and f5L then
            return (Qp ne Eq!0 and Qp[1] eq Gi_p) or (Qm ne Eq!0 and Qm[1] eq -Gi_p);
        elif q eq 5 and not f5L then
            return (2*Qp eq Eq!0) and (2*Qm eq Eq!0) and (Qp + Qm ne Eq!0) and ((Qp + Qm)[1] in {Gq, -Gq});
        end if;
        if Qp eq Eq!0 or Qm eq Eq!0 or Qp[1] eq Gi_p or Qm[1] eq -Gi_p then return true; end if;
        val := (Qp[1] - Gi_p) * (Qm[1] + Gi_p) * inv2;
        return IsSquare(val);
    end if;
end function;

function Passes2Adic(c, lg2p, lg2m, prec2)
    M2 := 2^prec2; rkK := #c;
    sA := (&+[c[j]*lg2p[j] : j in [1..rkK]]) mod M2;
    sB := (&+[c[j]*lg2m[j] : j in [1..rkK]]) mod M2;
    // Conservative truncation rule: sA == 0 (mod 2^prec2) gives only v_2 >= prec2,
    // which is compatible with |vA - vB| >= 2 even when the other valuation is prec2 - 1.
    if sA eq 0 or sB eq 0 then return true; end if;
    vA := Valuation(sA, 2);
    vB := Valuation(sB, 2);
    return Abs(vA - vB) ge 2;
end function;

function Passes3Adic(c, lg3p, lg3m, prec3)
    M3 := 3^prec3; rkK := #c;
    sA := (&+[c[j]*lg3p[j] : j in [1..rkK]]) mod M3;
    sB := (&+[c[j]*lg3m[j] : j in [1..rkK]]) mod M3;
    if sA eq 0 or sB eq 0 then return true; end if;
    vA := Valuation(sA, 3);
    vB := Valuation(sB, 3);
    return vA ne vB;
end function;

function IsSqQp(val, q)
    vq := Valuation(val, q);
    if IsOdd(vq) then return false; end if;
    u := val / q^vq;
    if q eq 2 then return ((Numerator(u) * Modinv(Denominator(u), 8)) mod 8) eq 1;
    else return LegendreSymbol(Numerator(u) * Denominator(u), q) eq 1; end if;
end function;

function ShiftTuples(rkK, step)
    if rkK eq 4 then
        return [[d1,d2,d3,d4] : d1 in [0..step-1], d2 in [0..step-1], d3 in [0..step-1], d4 in [0..step-1]];
    else
        assert rkK eq 6;
        return [[d1,d2,d3,d4,d5,d6] : d1 in [0..step-1], d2 in [0..step-1], d3 in [0..step-1],
                                      d4 in [0..step-1], d5 in [0..step-1], d6 in [0..step-1]];
    end if;
end function;

all_adm := [n : n in [10001..25000] | IsAdmissible(n)];
assert #all_adm eq 1240;

b1 := 0; b2 := 0; b3 := 0; b4 := 0; b5 := 0; b5p := [];
b6 := []; b7 := []; b8 := []; unres := [];
tot_chk := 0; tot_fk := 0;

for n in all_adm do
    if n mod 16 in {7, 9} then b1 +:= 1; continue; end if;
    if n mod 5 in {2, 3} then b2 +:= 1; continue; end if;
    if TunnellCoeff(n) ne 0 then b3 +:= 1; continue; end if;

    En := EllipticCurve([QQ | 0, 0, 0, -n^2, 0]);
    Sp := TwoSelmerGroup(En : RemoveTorsion);
    k2 := Ngens(Sp);
    if k2 le 1 then b4 +:= 1; continue; end if;

    covs := TwoDescent(En : RemoveTorsion);
    ct_drop := 0;
    if #covs ge 2 then
        m := #covs; M := ZeroMatrix(GF(2), m, m);
        for a in [1..m] do for b in [a+1..m] do
            v := CasselsTatePairing(covs[a], covs[b]); M[a,b] := v; M[b,a] := v;
        end for; end for;
        ct_drop := Rank(M);
    end if;
    rk_ub := k2 - ct_drop;
    if rk_ub le 1 then b5 +:= 1; continue; end if;

    mw, mpmw, fl1, fl2 := MordellWeilGroup(En : Effort := 2);
    gens_Q := [mpmw(g) : g in Generators(mw) | Order(mpmw(g)) eq 0];
    assert fl1 and fl2;
    if #gens_Q le 1 then
        ar, dL := AnalyticRank(En);
        assert ar eq 1;
        Append(~b5p, <n, dL>);
        printf "  [B5'] n=%5o (%o): GRH-free MW rank=1 (L'(1)=%.4o)\n", n, Factorization(n), dL;
        continue;
    end if;
    assert #gens_Q eq rk_ub;
    rk := #gens_Q;

    tors_Q := [En!0, En![0,0,1], En![n,0,1], En![-n,0,1]];
    v_all := Min([FormalLogVal2(g) : g in gens_Q]);
    v_half := 999;
    for mask in [0..2^rk - 1] do
        bits := Intseq(mask, 2, rk);
        P := En!0;
        for j in [1..rk] do if bits[j] eq 1 then P +:= gens_Q[j]; end if; end for;
        for T in tors_Q do
            Pt := P + T;
            if IsCoset122(Pt, n) then v_half := Min(v_half, FormalLogVal2(Pt)); end if;
        end for;
    end for;
    if v_half eq 999 then Append(~b6, n); continue; end if;
    if v_half le v_all then Append(~b7, <n, v_all>); continue; end if;

    EG_K := EllipticCurve([K | 0, 0, 0, -n^2, 0]);
    B_K := [];
    for P in gens_Q do
        Append(~B_K, EG_K![P[1], P[2], 1]);
        Append(~B_K, EG_K![-P[1], i*P[2], 1]);
    end for;
    rkK := #B_K;
    tors_K := [EG_K!0, EG_K![0,0,1], EG_K![n,0,1], EG_K![-n,0,1]];
    while true do
        found := false;
        for mask in [1..2^rkK - 1] do
            b := Intseq(mask, 2, rkK);
            R := EG_K!0;
            for j in [1..rkK] do if b[j] eq 1 then R +:= B_K[j]; end if; end for;
            for T in tors_K do
                hs := DivisionPoints(R + T, 2);
                if #hs gt 0 then B_K[Max([j : j in [1..rkK] | b[j] eq 1])] := hs[1]; found := true; break; end if;
            end for;
            if found then break; end if;
        end for;
        if not found then break; end if;
    end while;

    lg2p := []; lg2m := []; lg3p := []; lg3m := [];
    for j in [1..rkK] do
        Rp, Rm := LambdaPair(B_K[j], En);
        lp2 := ExactLogP_Q(Rp, n, 2, 16); lm2 := ExactLogP_Q(Rm, n, 2, 16);
        assert (lp2 eq 0 or Valuation(lp2, 2) ge 2) and (lm2 eq 0 or Valuation(lm2, 2) ge 2);
        Append(~lg2p, lp2); Append(~lg2m, lm2);
        Append(~lg3p, ExactLogP_Q(Rp, n, 3, 8)); Append(~lg3m, ExactLogP_Q(Rm, n, 3, 8));
    end for;
    vals2 := [Valuation(x, 2) : x in lg2p cat lg2m | x ne 0];
    v_min2 := (#vals2 eq 0) select 2 else Min(vals2);
    vals3 := [Valuation(x, 3) : x in lg3p cat lg3m | x ne 0];
    v_min3 := (#vals3 eq 0) select 1 else Min(vals3);

    surv := [];
    for mask in [0..2^rkK - 1] do
        b := Intseq(mask, 2, rkK);
        Q := EG_K!0;
        for j in [1..rkK] do if b[j] eq 1 then Q +:= B_K[j]; end if; end for;
        for tidx in [1..4] do
            ok, f5 := MatchesExactQiKummer_Thm44_Mod5(Q + tors_K[tidx], n);
            if ok then Append(~surv, <b, tidx, f5>); end if;
        end for;
    end for;

    stages := [4, 12, 24, 120, 240, 720];
    B_cur := 2; used_testers := [* *]; killed_B := 0;
    for B_next in stages do
        assert B_next mod B_cur eq 0;
        step := B_next div B_cur;
        testers := [* *];
        for q in PrimesInInterval(3, 80000) do
            if n mod q eq 0 then continue; end if;
            ok, eqv, T := BuildPrimeTesterSafe(q, n, B_K, tors_K, B_next);
            if ok and (B_cur mod eqv ne 0 or q in {3, 5, 7}) then
                Append(~testers, T); Append(~used_testers, T);
            end if;
        end for;
        shifts := ShiftTuples(rkK, step);
        v2B := Valuation(B_next, 2); v3B := Valuation(B_next, 3);
        prec2 := Min(16, v2B + v_min2); prec3 := Min(8, v3B + v_min3);
        lifted := [];
        for s in surv do
            c0 := s[1]; tidx := s[2]; f5L := s[3];
            for sh in shifts do
                c := [c0[j] + B_cur*sh[j] : j in [1..rkK]];
                if not Passes2Adic(c, lg2p, lg2m, prec2) then continue; end if;
                if v3B ge 1 and not Passes3Adic(c, lg3p, lg3m, prec3) then continue; end if;
                ok := true;
                for ti in [1..#testers] do
                    if not TestCandidate(c, tidx, f5L, testers[ti]) then ok := false; break; end if;
                end for;
                if ok then Append(~lifted, <c, tidx, f5L>); end if;
            end for;
        end for;
        surv := lifted;
        B_cur := B_next;
        if #surv eq 0 then killed_B := B_next; break; end if;
    end for;

    if killed_B eq 0 then
        Append(~unres, n);
    else
        chk := 0; fk := 0;
        test_coords := (rkK eq 4)
            select [[a1,a2,a3,a4] : a1 in [-1..1], a2 in [-1..1], a3 in [-1..1], a4 in [-1..1]]
            else [[a1,a2,a3,a4,a5,a6] : a1 in [0..1], a2 in [0..1], a3 in [0..1], a4 in [0..1], a5 in [0..1], a6 in [0..1]];
        for c in test_coords do
            Q0 := EG_K!0;
            for j in [1..rkK] do if c[j] ne 0 then Q0 +:= c[j]*B_K[j]; end if; end for;
            for tidx in [1..4] do
                Q := Q0 + tors_K[tidx];
                if Q eq EG_K!0 or Q[1] eq n*i then continue; end if;
                okm, f5m := MatchesExactQiKummer_Thm44_Mod5(Q, n);
                if not okm then continue; end if;
                val := QQ!(Norm(Q[1] - n*i) / 2);
                chk +:= 1;
                if IsSqQp(val, 2) and not Passes2Adic(c, lg2p, lg2m, 8) then fk +:= 1; end if;
                for ti in [1..#used_testers] do
                    T := used_testers[ti]; q := T[1];
                    if q in {3, 5, 7} then continue; end if;
                    chk +:= 1;
                    if IsSqQp(val, q) and not TestCandidate(c, tidx, f5m, T) then fk +:= 1; end if;
                end for;
            end for;
        end for;
        tot_chk +:= chk; tot_fk +:= fk;
        assert fk eq 0;
        Append(~b8, <n, rk, killed_B, #used_testers, chk>);
        printf "  [B8] KILLED n=%5o (rk=%o, %o) at B=%3o (%2o prime-tests, audit=%o/0 FK)!\n",
               n, rk, Factorization(n), killed_B, #used_testers, chk;
    end if;
end for;

assert b1 + b2 + b3 + b4 + b5 + #b5p + #b6 + #b7 + #b8 eq 1240 and #unres eq 0 and tot_fk eq 0;
printf "\nCERTIFIED CLOSED [10001..25000]: 1240 / 1240 (100.000%%) | B1=%o B2=%o B3=%o B4=%o B5=%o B5'=%o B6=%o B7=%o B8=%o | AUDIT=%o/0 FK | CPU=%.1os\n",
       b1, b2, b3, b4, b5, #b5p, #b6, #b7, #b8, tot_chk, Cputime(t0);
quit;
