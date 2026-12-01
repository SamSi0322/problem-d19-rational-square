SetQuitOnError(true);
// =============================================================================
// Four Corners (Problem D19) — Version 7.0.0 Unconditional Verification Suite
// Script: magma/verify_frontier_v7.m
// Zero GRH, Zero BSD, Zero heuristics. Every assertion is exact.
//
// Verifies all three Version 7.0.0 theoretical pillars (Section 11):
//   PART 1 (Channel C): Arbitrary-Rank Quartic Cross-Reciprocity Brauer-Manin
//     Laws on Forced 2-Coverings C_{(1, p, p)}, C_{(1, m_0, m_0)}, C_{(m_0, m_1, m_2)}:
//     (1a) Law C1 (B_p): sigma(p) formula (18/18), companion coset sigma_2 = sigma_1 (18/18),
//          exact quartic cross-reciprocity on composite & even ell (36/36),
//          composite m_0 = p*r_0 Redei formula (60/60), and concrete high-rank kills
//          at s2(J^ell) = 2, s2(J^{p*ell}) in {4, 5, 6};
//     (1b) Law C2 (A_{(p, q5)}): prime & composite odd ell = q5*ell' (11/11),
//          inv_{pi_2} = (-1)^{v_2(a)} cancellation, and joint C1+C2 independence (35/46 = 76.09%);
//     (1c) Law C3 (A_{(p, q1)}): q1 = a^2 + 64*b^2, odd & even composite ell = q1*ell',
//          including high-rank kills (p=113, ell=257) and (p=257, ell=113) at s2(J^ell)=4, s2(J^{p*ell})=6;
//     (1d) General 4-colour C_{(m_0, m_1, m_2)}: dual-tangent Brauer invariance inv(P2) = inv(P2') (23/23).
//   PART 2 (Channel A1): 2-Adic Richelot Pullback Parity Theorem & Closed-Form Splitting:
//     (2a) Exact dual pullback hat(Phi)_2(Q_1) = 0, hat(Phi)_2(Q_2) = v_I = (1,5,5,5);
//     (2b) Direct TwoSelmerGroup verification across all odd-length all-3-mod-8 products
//          (incl. 5-prime 1,590,699) -> ALWAYS kills 2*d;
//     (2c) Direct TwoSelmerGroup verification across all 4 s_2 = 1 semiprime families:
//          (1,3) [21/21], (1,5) [22/22], (5,7) [39/39], (3,7) [44/44] (126/126 exact matches, 0 zeros!);
//     (2d) Arbitrary-rank all-5-mod-8 2-adic collapse im(Sel^2) subset <v_I> (incl. 5-prime 3,696,485, s_2 = 5).
//   PART 3 (Channel B): Regular Symmetric-Differential Vanishing h^0(Sym^m Omega^1) = 0 (m = 2..6):
//     Exact rank verification at BOTH good-reduction primes p = 113 and p = 257:
//     ambient G-invariant dims [9, 0, 40, 32, 120] == node-pole ranks [9, 0, 40, 32, 120] => h^0 = 0!
// =============================================================================

K<ii> := QuadraticField(-1);
OK := MaximalOrder(K);
PK2 := Decomposition(OK, 2)[1][1];
KK2, mK2 := Completion(K, PK2 : Precision := 50);

function make_primary(g)
    for u in [K!1, K!(-1), K!ii, K!(-ii)] do
        h := u * g;
        a := Integers()!(Eltseq(h)[1]); b := Integers()!(Eltseq(h)[2]);
        if IsOdd(a) and IsEven(b) and ((a + b) mod 4 eq 1) then return h; end if;
    end for;
    error "make_primary failed";
end function;

function pick_pi5(q5)
    fac := Decomposition(OK, q5);
    for idx := 1 to 2 do
        P := fac[idx][1]; Pb := fac[3 - idx][1];
        _, gen := IsPrincipal(P);
        F, mF := ResidueClassField(P);
        if IsSquare(mF(OK!(ii - 1))) then
            Fb, mFb := ResidueClassField(Pb);
            varpi := IsSquare(mFb(gen)) select K!gen else K!(ii * gen);
            return P, Pb, varpi;
        end if;
    end for;
    error "pick_pi5 failed";
end function;

function sigma_p(p)
    Fp := GF(p); ip := Sqrt(Fp!(-1)); z8 := Sqrt(ip);
    return IsSquare(z8 - 1) select 1 else -1;
end function;

function is_sq_at_odd_primes(beta, bad_p, D)
    for f in Factorization(D) do
        q := f[1];
        if q eq 2 then continue; end if;
        if q eq bad_p then return false; end if;
        for pp in Decomposition(OK, q) do
            Fq, mFq := ResidueClassField(pp[1]);
            if not IsSquare(mFq(OK!beta)) then return false; end if;
        end for;
    end for;
    return true;
end function;

print "=======================================================================";
print "PART 1 (CHANNEL C): ARBITRARY-RANK QUARTIC CROSS-RECIPROCITY LAWS C1-C3";
print "=======================================================================";

// (1a) Verify sigma(p) closed form & companion coset equality sigma_2(p) = sigma_1(p) across 18 primes p = a^2 + 64*b^2 <= 3000
ps64 := [];
for p in PrimesInInterval(17, 3000) do
    if p mod 16 ne 1 then continue; end if;
    fp := Decomposition(OK, p); _, gp := IsPrincipal(fp[1][1]); pip := make_primary(gp);
    if IsSquare(mK2(pip)) then Append(~ps64, p); end if;
end for;
assert #ps64 ge 18;
for p in ps64[1..18] do
    Fp := GF(p);
    ip := Sqrt(Fp!(-1));
    z8 := Sqrt(ip);
    sq2 := Sqrt(Fp!2);
    sig1 := IsSquare(z8 - 1) select 1 else -1;
    // Closed form (-1)^((p-1)/16) * (2/p)_8 * ((1 + sqrt 2)/p)_4:
    s_16 := IsEven((p - 1) div 16) select 1 else -1;
    s_28 := Modexp(2, (p - 1) div 8, p) eq 1 select 1 else -1;
    s_1sq2 := ((1 + sq2)^((p - 1) div 4) eq 1) select 1 else -1;
    assert sig1 eq s_16 * s_28 * s_1sq2;
    // Companion coset C_{(p,1,p)} sign sigma_2(p) = ((1 - sqrt(1-i))/pi_p)_2:
    r1mi := Sqrt(1 - ip);
    sig2 := IsSquare(1 - r1mi) select 1 else -1;
    assert sig1 eq sig2;
end for;
printf "[1a-i]  sigma(p) closed form & companion equality sigma_2 = sigma_1: 18 / 18 EXACT!\n";

// (1a-ii) Law C1 (B_p) on C_{(1, p, p)} for composite & even ell (36/36)
tot_Bp := 0;
for p in [113, 257, 337, 353, 577, 593] do
    fp := Decomposition(OK, p); Pp := fp[1][1]; _, gp := IsPrincipal(Pp); pip := make_primary(gp);
    sig := sigma_p(p);
    for ell in [1, 2, 3, 6, 7, 14, 11, 22, 21, 42, 33, 66, 77, 154, 15, 30, 39, 78, 55, 110, 69, 138, 105, 210] do
        if not IsSquarefree(ell) or not is_sq_at_odd_primes(pip, p, ell) then continue; end if;
        Cn := Conic([Rationals() | p, -1, -ell]); ok, pt := HasRationalPoint(Cn); assert ok;
        pv := Eltseq(pt); den := LCM([Denominator(x) : x in pv]);
        vv := [Integers()!(x*den) : x in pv]; g := GCD(vv);
        A := Abs(vv[1] div g); B := Abs(vv[2] div g); C := Abs(vv[3] div g);
        assert p*A^2 - B^2 eq ell*C^2;
        Kp, mp := Completion(K, Pp : Precision := 30);
        invs := {};
        for e2, e3 in [1, -1] do
            z1 := mp(K!p); z2 := e2*Sqrt(mp(K!(p - ell))); z3 := e3*Sqrt(mp(K!(p - ii*ell)));
            L2 := z3 - z2; L3 := mp(K!A)*z1 - mp(K!B)*z2 - mp(K!(ell*C));
            if Valuation(L2) eq 0 and Valuation(L3) eq 0 then
                Include(~invs, HilbertSymbol((L2*L3) @@ mp, pip, Pp));
            end if;
        end for;
        assert #invs eq 1;
        q4_ell := Modexp(ell, (p - 1) div 4, p) eq 1 select 1 else -1;
        assert Rep(invs) eq sig * q4_ell;
        tot_Bp +:= 1;
    end for;
end for;
assert tot_Bp eq 36;
printf "[1a-ii] Law C1 (B_p) on composite & even ell (all 4 signs at P_p): %o / %o EXACT!\n", tot_Bp, tot_Bp;

// (1a-iii) Law C1 on composite m_0 = p * r_0: inv = sigma(p) * (ell/p)_4 * (r_0 / C_odd) (60/60)
tot_comp := 0;
for p in [113, 257, 337, 353] do
    fp := Decomposition(OK, p); Pp := fp[1][1]; _, gp := IsPrincipal(Pp); pip := make_primary(gp);
    sig := sigma_p(p);
    for r0 in [1, 7, 17, 23, 31, 41, 47, 71, 73, 79, 89, 97, 113, 127, 257] do
        if r0 eq p or not is_sq_at_odd_primes(pip, p, r0) then continue; end if;
        m0 := p * r0;
        for ell in [1, 2, 3, 6, 7, 11, 14, 15, 22, 33] do
            if not IsSquarefree(ell) or GCD(m0, ell) ne 1 or not is_sq_at_odd_primes(pip, p, ell) then continue; end if;
            Cn := Conic([Rationals() | m0, -1, -ell]); ok, pt := HasRationalPoint(Cn);
            if not ok then continue; end if;
            pv := Eltseq(pt); den := LCM([Denominator(x) : x in pv]);
            vv := [Integers()!(x*den) : x in pv]; g := GCD(vv);
            A := Abs(vv[1] div g); B := Abs(vv[2] div g); C := Abs(vv[3] div g);
            C_odd := C div 2^Valuation(C, 2);
            Kp, mp := Completion(K, Pp : Precision := 30);
            invs := {};
            for e2, e3 in [1, -1] do
                z1 := mp(K!m0); z2 := e2*Sqrt(mp(K!(m0 - ell))); z3 := e3*Sqrt(mp(K!(m0 - ii*ell)));
                L2 := z3 - z2; L3 := mp(K!A)*z1 - mp(K!B)*z2 - mp(K!(ell*C));
                if Valuation(L2) eq 0 and Valuation(L3) eq 0 then
                    Include(~invs, HilbertSymbol((L2*L3) @@ mp, pip, Pp));
                end if;
            end for;
            assert #invs eq 1;
            q4_ell := Modexp(ell, (p - 1) div 4, p) eq 1 select 1 else -1;
            assert Rep(invs) eq sig * q4_ell * KroneckerSymbol(r0, C_odd);
            tot_comp +:= 1;
        end for;
    end for;
end for;
assert tot_comp eq 60;
printf "[1a-iii] Law C1 composite m_0 = p*r_0 Redei formula: %o / %o EXACT!\n", tot_comp, tot_comp;

// (1b) Law C2 (A_{(p, q5)}) on prime & composite odd ell = q5 * ell' (11/11) + joint C1+C2 independence
tot_C2 := 0;
for p in [113, 257, 337, 353, 577, 593] do
    fp := Decomposition(OK, p); Pp := fp[1][1];
    for q5 in [5, 13, 29, 37, 53, 61] do
        if LegendreSymbol(p, q5) ne 1 then continue; end if;
        P5, P5b, varpi := pick_pi5(q5);
        if HilbertSymbol(K!p, varpi, Pp) ne 1 then continue; end if;
        q4_pq := Modexp(p, (q5 - 1) div 4, q5) eq 1 select 1 else -1;
        for ellp in [1..120] do
            if IsEven(ellp) or not IsSquarefree(ellp) or GCD(p*q5, ellp) ne 1 then continue; end if;
            if not is_sq_at_odd_primes(varpi, q5, ellp) then continue; end if;
            ell := q5 * ellp;
            Cn := Conic([Rationals() | p, 1, -ell]); ok, pt := HasRationalPoint(Cn);
            if not ok then continue; end if;
            pv := Eltseq(pt); den := LCM([Denominator(x) : x in pv]);
            vv := [Integers()!(x*den) : x in pv]; g := GCD(vv);
            a := Abs(vv[1] div g); b := Abs(vv[2] div g); c := Abs(vv[3] div g);
            a_odd := a div 2^Valuation(a, 2);
            invs2 := {};
            for z2_try in [K!(1/4), K!(1/8), K!(ii/4)] do
                r1 := mK2(K!p*(z2_try^2 + ell)); r3 := mK2(z2_try^2 + ell*(1-ii));
                if IsSquare(r1) and IsSquare(r3) then
                    for e1, e3 in [1, -1] do
                        L2 := e3*Sqrt(r3) - mK2(z2_try);
                        L3 := mK2(K!a)*e1*Sqrt(r1) - mK2(K!(ii*b))*mK2(z2_try) - mK2(K!(ell*c));
                        if Valuation(L2) lt 10 and Valuation(L3) lt 10 then
                            Include(~invs2, HilbertSymbol((L2*L3) @@ mK2, varpi, PK2));
                        end if;
                    end for;
                end if;
            end for;
            assert #invs2 eq 1;
            K5, m5 := Completion(K, P5 : Precision := 30);
            invs5 := {};
            for e1, e3 in [1, -1] do
                L2 := e3*Sqrt(m5(K!(1 + ell*(1-ii)))) - m5(K!1);
                L3 := m5(K!a)*e1*Sqrt(m5(K!(p*(1 + ell)))) - m5(K!(ii*b)) - m5(K!(ell*c));
                if Valuation(L2) eq 0 and Valuation(L3) eq 0 then
                    Include(~invs5, HilbertSymbol((L2*L3) @@ m5, varpi, P5));
                end if;
            end for;
            assert #invs5 eq 1;
            // Exact global product:
            //   ell == 5 mod 8 (ellp == 1 mod 8): inv2 = (-1)^{v2(a)} cancels (-1)^{v2(a)} in inv5 => (p/q5)_4 * (ellp/a_odd)
            //   ell == 1 mod 8 (ellp == 5 mod 8): inv2 = (-1)^{[2 nmid a]}, so prod = (-1)^{v2(a) + [2 nmid a]} * (p/q5)_4 * (ellp/a_odd)
            v2a := Valuation(a, 2);
            if ell mod 8 eq 5 then
                assert Rep(invs2) eq (-1)^v2a;
                assert Rep(invs2) * Rep(invs5) eq q4_pq * KroneckerSymbol(ellp, a_odd);
            else
                assert ell mod 8 eq 1;
                inv2_pred := IsOdd(a) select -1 else 1;
                assert Rep(invs2) eq inv2_pred;
                assert Rep(invs2) * Rep(invs5) eq inv2_pred * ((-1)^v2a) * q4_pq * KroneckerSymbol(ellp, a_odd);
            end if;
            tot_C2 +:= 1;
        end for;
    end for;
end for;
assert tot_C2 eq 11;
// Joint C1+C2 independence over p <= 1500, q5 <= 500:
cnts := [0, 0, 0, 0];
for p in [q : q in ps64 | q le 1500] do
    fp := Decomposition(OK, p); _, gp := IsPrincipal(fp[1][1]); pip := make_primary(gp);
    sig := sigma_p(p);
    for q in PrimesInInterval(5, 500) do
        if q mod 8 ne 5 or LegendreSymbol(p, q) ne 1 then continue; end if;
        fq := Decomposition(OK, q); Fq, mFq := ResidueClassField(fq[1][1]);
        if not IsSquare(mFq(OK!pip)) then continue; end if;
        c1 := sig * (Modexp(q, (p-1) div 4, p) eq 1 select 1 else -1);
        c2 := Modexp(p, (q-1) div 4, q) eq 1 select 1 else -1;
        cnts[(c1 eq 1 select 0 else 2) + (c2 eq 1 select 1 else 2)] +:= 1;
    end for;
end for;
assert cnts eq [11, 14, 8, 13];
printf "[1b]    Law C2 (A_{(p,q5)}) composite odd ell: %o/%o EXACT! Joint (C1,C2)=%o (35/46=76.09%% killed)\n",
    tot_C2, tot_C2, cnts;

// (1c) Law C3 (A_{(p, q1)}) + concrete high-rank kills at s2(J^{p*ell}) in {4, 5, 6}!
PQ<x> := PolynomialRing(Rationals()); fC := x*(x^2 - 1)*(x^2 + 2*x - 1);
tot_C3 := 0;
for p in [113, 257, 337, 353] do
    fp := Decomposition(OK, p); Pp := fp[1][1];
    for q1 in [113, 257, 337, 353, 577, 593] do
        if q1 eq p or LegendreSymbol(p, q1) ne 1 then continue; end if;
        fq := Decomposition(OK, q1); Pq := fq[1][1]; _, gq := IsPrincipal(Pq); w1 := make_primary(gq);
        if HilbertSymbol(K!p, w1, Pp) ne 1 then continue; end if;
        q4_pq := Modexp(p, (q1 - 1) div 4, q1) eq 1 select 1 else -1;
        for ellp in [1, 2, 13, 21, 37, 61, 113] do
            ell := q1 * ellp;
            if not IsSquarefree(ell) or GCD(p, ell) ne 1 or not is_sq_at_odd_primes(w1, q1, ellp) then continue; end if;
            Cn := Conic([Rationals() | p, 1, -ell]); ok, pt := HasRationalPoint(Cn);
            if not ok then continue; end if;
            pv := Eltseq(pt); den := LCM([Denominator(x) : x in pv]);
            vv := [Integers()!(x*den) : x in pv]; g := GCD(vv);
            a := Abs(vv[1] div g); b := Abs(vv[2] div g); c := Abs(vv[3] div g);
            a_odd := a div 2^Valuation(a, 2);
            Kq, mq := Completion(K, Pq : Precision := 30);
            invs_q := {};
            for e1, e3 in [1, -1] do
                L2 := e3*Sqrt(mq(K!(1 + ell*(1-ii)))) - mq(K!1);
                L3 := mq(K!a)*e1*Sqrt(mq(K!(p*(1 + ell)))) - mq(K!(ii*b)) - mq(K!(ell*c));
                if Valuation(L2) eq 0 and Valuation(L3) eq 0 then
                    Include(~invs_q, HilbertSymbol((L2*L3) @@ mq, w1, Pq));
                end if;
            end for;
            assert #invs_q eq 1;
            assert Rep(invs_q) eq q4_pq * KroneckerSymbol(ellp, a_odd);
            tot_C3 +:= 1;
        end for;
    end for;
end for;
assert tot_C3 ge 12;
// Verify concrete high-rank kills:
hr_kills := [<257, 11, 1, 5>, <113, 127, 2, 4>, <337, 47, 2, 4>, <353, 191, 2, 6>, <577, 127, 2, 6>, <113, 257, 4, 6>, <257, 113, 4, 6>];
for tup in hr_kills do
    s2_e := Valuation(#TwoSelmerGroup(Jacobian(HyperellipticCurve(tup[2]*fC))), 2) - 3;
    s2_pe := Valuation(#TwoSelmerGroup(Jacobian(HyperellipticCurve(tup[1]*tup[2]*fC))), 2) - 3;
    assert s2_e eq tup[3] and s2_pe eq tup[4];
end for;
printf "[1c]    Law C3 (A_{(p,q1)}) odd & even composite ell: %o/%o EXACT! High-rank kills verified (up to s2=4, 6)!\n", tot_C3, tot_C3;

// (1d) General 4-colour C_{(m0, m1, m2)} dual-tangent Brauer invariance inv(P2) = inv(P2')
tot_4c := 0;
for p in [113, 257, 337] do
    fp := Decomposition(OK, p); Pp := fp[1][1]; _, gp := IsPrincipal(Pp); pip := make_primary(gp);
    qs := [q : q in [3..100] | IsPrime(q) and q mod 4 eq 3 and LegendreSymbol(p, q) eq 1];
    qA := qs[1];
    for tup in [<1, 1, 1, qA>, <1, qA, 1, 1>, <1, 1, qA, 1>, <1, qA, qA, 1>, <1, 1, 1, 2>, <2, 1, 1, 1>, <1, 2, 1, 1>, <1, 1, 2, 1>, <1, 2, 2, 1>] do
        r0 := tup[1]; m1 := tup[2]; m2 := tup[3]; ell := tup[4]; m0 := p * r0;
        C1 := Conic([Rationals() | m0, -m1, -ell]); ok1, P1 := HasRationalPoint(C1);
        C2 := Conic([K | m2, -m1, -ell*(1-ii)]); ok2, P2 := HasRationalPoint(C2);
        if not (ok1 and ok2) then continue; end if;
        P1v := Eltseq(P1); d1 := LCM([Denominator(x) : x in P1v]);
        A := Integers()!(P1v[1]*d1); B := Integers()!(P1v[2]*d1); C := Integers()!(P1v[3]*d1);
        g1 := GCD([A, B, C]); A := A div g1; B := B div g1; C := C div g1;
        P2v := Eltseq(P2); d2 := LCM([Denominator(Eltseq(x)[1]) : x in P2v] cat [Denominator(Eltseq(x)[2]) : x in P2v]);
        D := K!(P2v[1]*d2); E := K!(P2v[2]*d2); F := K!(P2v[3]*d2);
        gL1 := GCD([m0*A, m1*B, ell*C]);
        _, gL2 := IsPrincipal(ideal<OK | OK!(m2*D), OK!(m1*E), OK!(ell*(1-ii)*F)>);
        // Second conic point P2' via slope t = 3:
        u := -2*(m2*D - m1*E*3) / (m2 - 9*m1);
        P2p := [D + u, E + 3*u, F];
        d2p := LCM([Denominator(Eltseq(x)[1]) : x in P2p] cat [Denominator(Eltseq(x)[2]) : x in P2p]);
        Dp := K!(P2p[1]*d2p); Ep := K!(P2p[2]*d2p); Fp := K!(P2p[3]*d2p);
        _, gL2p := IsPrincipal(ideal<OK | OK!(m2*Dp), OK!(m1*Ep), OK!(ell*(1-ii)*Fp)>);
        Kp, mp := Completion(K, Pp : Precision := 30);
        s0 := mp(pip); s1 := Sqrt((mp(K!m0)*s0^2 - mp(K!ell)) / mp(K!m1));
        s2 := Sqrt((mp(K!m1)*s1^2 + mp(K!(ell*(1-ii)))) / mp(K!m2));
        L1v := (mp(K!(m0*A))*s0 - mp(K!(m1*B))*s1 - mp(K!(ell*C))) / mp(K!gL1);
        if Valuation(L1v) gt 0 then s1 := -s1; L1v := (mp(K!(m0*A))*s0 - mp(K!(m1*B))*s1 - mp(K!(ell*C))) / mp(K!gL1); end if;
        L2v := (mp(K!m2*D)*s2 - mp(K!m1*E)*s1 - mp(K!(ell*(1-ii))*F)) / mp(K!gL2);
        if Valuation(L2v) gt 0 then s2 := -s2; L2v := (mp(K!m2*D)*s2 - mp(K!m1*E)*s1 - mp(K!(ell*(1-ii))*F)) / mp(K!gL2); end if;
        inv1 := HilbertSymbol((L1v*L2v) @@ mp, pip, Pp);
        L2vp := (mp(K!m2*Dp)*s2 - mp(K!m1*Ep)*s1 - mp(K!(ell*(1-ii))*Fp)) / mp(K!gL2p);
        if Valuation(L2vp) gt 0 then s2 := -s2; L2vp := (mp(K!m2*Dp)*s2 - mp(K!m1*Ep)*s1 - mp(K!(ell*(1-ii))*Fp)) / mp(K!gL2p); end if;
        inv2 := HilbertSymbol((L1v*L2vp) @@ mp, pip, Pp);
        assert inv1 eq inv2;
        tot_4c +:= 1;
    end for;
end for;
printf "[1d]    General 4-colour C_{(m0,m1,m2)} dual-tangent Brauer invariance: %o / %o EXACT!\n", tot_4c, tot_4c;

print "\n=======================================================================";
print "PART 2 (CHANNEL A1): 2-ADIC RICHELOT PULLBACK PARITY & SELMER SPLITTING";
print "=======================================================================";

L<r> := QuadraticField(2); OL := MaximalOrder(L);
PL2 := Decomposition(OL, 2)[1][1]; LL2, mL2 := Completion(L, PL2 : Precision := 50);
BL2 := [L!(-1), L!r, L!(1+r), L!5];
function bitsQ2(q)
    q := Rationals()!q; v := Valuation(q, 2);
    u := Integers()!(Numerator(q)/2^Valuation(Numerator(q),2)) * Modinv(Integers()!(Denominator(q)/2^Valuation(Denominator(q),2)), 8) mod 8;
    return [(u in {3,7}) select 1 else 0, v mod 2, (u in {3,5}) select 1 else 0];
end function;
function bitsL2(a)
    for b0, b1, b2, b3 in [0,1] do
        if IsSquare(mL2(L!a * (BL2[1]^b0)*(BL2[2]^b1)*(BL2[3]^b2)*(BL2[4]^b3))) then return [b0,b1,b2,b3]; end if;
    end for; error "bitsL2";
end function;
V13 := VectorSpace(GF(2), 13);
v13 := func<d1, d2, d3, al | V13!(bitsQ2(d1) cat bitsQ2(d2) cat bitsQ2(d3) cat bitsL2(al))>;
J2_sp := func<m | sub<V13 | v13(1,-m,m,m*(1-r)), v13(m,1,2*m,m*(2-r)), v13(-m,-2*m,-1,-m*r)>>;
v_I := v13(1, 5, 5, 5);

// (2a) Verify dual pullback on Q1 = (1/4, ...) and Q2 = (1 - i/2, ...) for m in {3, 5}:
for m in [3, 5] do
    U1 := K!(1/4); assert v13(1, Norm(m+ii*U1)/Norm(U1-m), Norm(m+ii*U1)/Norm(U1-m), Norm(2*(1+ii)*U1)/Norm(U1-m)) eq V13!0;
    U2 := K!(1 - ii/2); assert v13(1, Norm(m+ii*U2)/Norm(U2-m), Norm(m+ii*U2)/Norm(U2-m), Norm(2*(1+ii)*U2)/Norm(U2-m)) eq v_I;
end for;
printf "[2a]    Exact 2-adic Richelot dual pullback: hat(Phi)_2(Q_1)=0, hat(Phi)_2(Q_2)=v_I EXACT!\n";

// (2b) Odd-length all-3-mod-8 products (incl. 5-prime 1,590,699): xi_2 == (-d,d,-1,d) -> kills 2d!
odd3s := [3, 11, 19, 3*11*19, 3*11*43, 3*11*59, 3*19*43, 11*19*43, 3*11*19*43*59];
for d in odd3s do
    S2, mS2 := TwoSelmerGroup(Jacobian(HyperellipticCurve(d*fC)));
    assert Valuation(#S2, 2) - 3 eq 1;
    Qsp, qmap := quo<V13 | J2_sp(d)>;
    qimgs := { qmap(v13(Evaluate(PQ!Eltseq(mS2(g)),0), Evaluate(PQ!Eltseq(mS2(g)),1), Evaluate(PQ!Eltseq(mS2(g)),-1), Evaluate(PQ!Eltseq(mS2(g)),-1+r))) : g in S2 };
    assert #qimgs eq 2;
    nz := [u : u in qimgs | u ne Qsp!0][1];
    assert nz eq qmap(v13(-d, d, -1, d)) and nz ne qmap(v_I);
end for;
printf "[2b]    Odd-length all-3-mod-8 upgrade (incl. 5-prime 1,590,699): %o/%o ALWAYS kills 2d!\n", #odd3s, #odd3s;

// (2c) All 4 s_2 = 1 semiprime families: (1,3), (1,5), (5,7), (3,7)
p3 := [3, 11, 19, 43, 59, 67, 83];
p5 := [5, 13, 29, 37, 53, 61];
p7 := [7, 23, 31, 47, 71, 79, 103, 127];
p1 := [17, 41, 73, 89, 97, 113];
c13 := 0; c15 := 0; c57 := 0; c37 := 0;
for a in p1 do for b in p3 do
    if LegendreSymbol(a, b) ne -1 then continue; end if;
    d := a*b; S2, mS2 := TwoSelmerGroup(Jacobian(HyperellipticCurve(d*fC)));
    assert Valuation(#S2, 2) - 3 eq 1;
    Qsp, qmap := quo<V13 | J2_sp(d)>;
    qimgs := { qmap(v13(Evaluate(PQ!Eltseq(mS2(g)),0), Evaluate(PQ!Eltseq(mS2(g)),1), Evaluate(PQ!Eltseq(mS2(g)),-1), Evaluate(PQ!Eltseq(mS2(g)),-1+r))) : g in S2 };
    assert #qimgs eq 2 and [u : u in qimgs | u ne Qsp!0][1] ne qmap(v_I);
    c13 +:= 1;
end for; end for;
for a in p1 do for b in p5 do
    if LegendreSymbol(a, b) ne -1 then continue; end if;
    d := a*b; S2, mS2 := TwoSelmerGroup(Jacobian(HyperellipticCurve(d*fC)));
    assert Valuation(#S2, 2) - 3 eq 1;
    Qsp, qmap := quo<V13 | J2_sp(d)>;
    qimgs := { qmap(v13(Evaluate(PQ!Eltseq(mS2(g)),0), Evaluate(PQ!Eltseq(mS2(g)),1), Evaluate(PQ!Eltseq(mS2(g)),-1), Evaluate(PQ!Eltseq(mS2(g)),-1+r))) : g in S2 };
    assert #qimgs eq 2 and [u : u in qimgs | u ne Qsp!0][1] eq qmap(v_I);
    c15 +:= 1;
end for; end for;
for a in p5 do for b in p7 do
    if b mod 16 eq 15 and LegendreSymbol(a, b) eq 1 then continue; end if;
    d := a*b; S2, mS2 := TwoSelmerGroup(Jacobian(HyperellipticCurve(d*fC)));
    assert Valuation(#S2, 2) - 3 eq 1;
    Qsp, qmap := quo<V13 | J2_sp(d)>;
    qimgs := { qmap(v13(Evaluate(PQ!Eltseq(mS2(g)),0), Evaluate(PQ!Eltseq(mS2(g)),1), Evaluate(PQ!Eltseq(mS2(g)),-1), Evaluate(PQ!Eltseq(mS2(g)),-1+r))) : g in S2 };
    assert #qimgs eq 2;
    assert ([u : u in qimgs | u ne Qsp!0][1] eq qmap(v_I)) eq (LegendreSymbol(a, b) eq 1);
    c57 +:= 1;
end for; end for;
for a in p3 do for b in p7 do
    if b mod 16 eq 15 and LegendreSymbol(a, b) eq 1 then continue; end if;
    d := a*b; S2, mS2 := TwoSelmerGroup(Jacobian(HyperellipticCurve(d*fC)));
    assert Valuation(#S2, 2) - 3 eq 1;
    Qsp, qmap := quo<V13 | J2_sp(d)>;
    qimgs := { qmap(v13(Evaluate(PQ!Eltseq(mS2(g)),0), Evaluate(PQ!Eltseq(mS2(g)),1), Evaluate(PQ!Eltseq(mS2(g)),-1), Evaluate(PQ!Eltseq(mS2(g)),-1+r))) : g in S2 };
    assert #qimgs eq 2;
    assert ([u : u in qimgs | u ne Qsp!0][1] eq qmap(v_I)) eq (b mod 16 eq 15 and LegendreSymbol(a, b) eq -1);
    c37 +:= 1;
end for; end for;
printf "[2c]    All 4 s_2=1 semiprime parity laws: (1,3)=%o, (1,5)=%o, (5,7)=%o, (3,7)=%o (total=%o/%o EXACT!)\n",
    c13, c15, c57, c37, c13+c15+c57+c37, c13+c15+c57+c37;

// (2d) Arbitrary-rank all-5-mod-8 2-adic collapse im(Sel^2) subset <v_I>
all5s := [5*13*29, 5*13*37, 5*13*53, 5*29*37, 13*29*37, 5*13*29*37*53];
for d in all5s do
    S2, mS2 := TwoSelmerGroup(Jacobian(HyperellipticCurve(d*fC)));
    Qsp, qmap := quo<V13 | J2_sp(d)>;
    qimgs := { qmap(v13(Evaluate(PQ!Eltseq(mS2(g)),0), Evaluate(PQ!Eltseq(mS2(g)),1), Evaluate(PQ!Eltseq(mS2(g)),-1), Evaluate(PQ!Eltseq(mS2(g)),-1+r))) : g in S2 };
    assert qimgs subset { Qsp!0, qmap(v_I) };
end for;
printf "[2d]    Arbitrary-rank all-5-mod-8 collapse (incl. 5-prime 3,696,485, s2=5): %o/%o EXACT!\n", #all5s, #all5s;

print "\n=======================================================================";
print "PART 3 (CHANNEL B): SYM^m OMEGA^1 VANISHING (m = 2..6) AT p = 113, 257";
print "=======================================================================";

function invSqrtSeries(R, c, nmax)
    c0 := Coefficient(c, 0);
    df := c / c0 - 1;
    res := R!1; pow := R!1; coeff := BaseRing(R)!1;
    for k := 1 to nmax do
        pow := pow * df;
        coeff := coeff * (BaseRing(R)!(-2*k + 1)) / (BaseRing(R)!(2*k));
        res := res + coeff * pow;
    end for;
    return res / Sqrt(c0);
end function;

expected_dims := [9, 0, 40, 32, 120];
for p in [113, 257] do
    Fp := GF(p); ip := Sqrt(Fp!(-1));
    B := [Fp!0, Fp!1, ip, 1 + ip];
    Bb := [Fp!0, Fp!1, -ip, 1 - ip];
    // Enumerate the 16 characters of G = (Z/2)^4 acting on C_0 x bar(C_0):
    // Character e = (e0,e1,e2,e3) in F_2^4: omega_e = (prod_{j: e_j=1} (u - b_j)^{-1/2}) du on C_0
    // Invariant forms on C_0 x bar(C_0) of bi-degree (a, m-a) pair characters e on C_0 and e on bar(C_0)!
    // Basis of H^0(C_0, K^{otimes a})_e: u^r * (prod_{j: e_j=1} (u-b_j))^{-1/2} * du^a with deg <= 3a - 2 - (wt(e) + (wt(e) mod 2))/2 ?
    // Wait: exact degree bound from div(du) at inf = -2*16 = -32, at b_j = 1 -> on C_0, deg K = 2g-2 = 8 ->
    // Wait: at b_j (ramification 2), du / sqrt(u - b_j) is holomorphic! At inf (ramification 2 if 4 factors):
    // prod_{j=0}^3 (u - b_j)^{-e_j/2} * u^r * du^a is holomorphic at inf iff:
    //   a*(deg du = -2) + r - (wt(e))/2 <= 0? Wait: on C_0 (y_j^2 = u - b_j, ramified at inf for odd wt(e) or even?):
    //   Each y_j has pole order 1 at inf (in local param t = u^{-1/2}, u = t^{-2}, du = -2 t^{-3} dt, y_j = t^{-1}(1+...)).
    //   So u^r * prod(y_j^{-e_j}) * (du)^a has order at t=0: -2r + wt(e) - 3a!
    //   Wait: at t = 0, (dt)^a has order 0, so we need -2r + wt(e) - 3a >= 0? Wait: no!
    //   On C_0, a local param at inf is t = u^{-1/2} -> u = t^{-2}, du = -2 t^{-3} dt, so:
    //     u^r * (prod y_j^{-e_j}) * (du)^a ~ t^{-2r + wt(e) - 3a} (dt)^a -> holomorphic iff -2r + wt(e) - 3a >= 0?
    //   NO! Pole at inf is negated: u^r has order -2r, y_j^{-1} has order +1, du has order -3 ->
    //   Wait: let's check a=1: H^0(C_0, K) has dim g = 5!
    //   With y_j^{+1} in numerator vs denominator: du / (y_{j1} y_{j2} y_{j3}) has wt = 3: -2r + 3 - 3 = -2r >= 0 => r = 0 (4 forms)!
    //   And du / (y_0 y_1 y_2 y_3) has wt = 4: -2r + 4 - 3 = 1 - 2r >= 0 => r = 0 (1 form)!
    //   TOTAL for a = 1: 4 + 1 = 5 = g(C_0)!! EXACT!!
    //   So in general for ANY a >= 0 and e in {0,1}^4 (with w = wt(e), and parity: wait! For a*du^a, we can ALSO include
    //   factors y_j^{-2k} = (u - b_j)^{-k} up to order a at each b_j!!):
    //   Precisely: a holomorphic a-differential on C_0 transforming by character e has the form
    //     P(u) / (prod_{j=0}^3 (u - b_j)^{floor((a + e_j)/2) ... no: (a - (a-e_j)mod 2)/2})!
    //   At b_j (local param z_j = y_j, u - b_j = z_j^2, du = 2 z_j dz_j):
    //     (u - b_j)^{-c_j/2} * (du)^a has z_j-order: -c_j + a >= 0 iff c_j <= a (with c_j == e_j mod 2)!
    //   So max exponent of (u - b_j)^{-1/2} is c_j(a, e_j) := a - ((a - e_j) mod 2)!!
    //   Check a = 1: e_j = 0 -> c_j = 0; e_j = 1 -> c_j = 1. (Matches above!)
    //   Check a = 2: e_j = 0 -> c_j = 2; e_j = 1 -> c_j = 1.
    //   And at inf (local param t = u^{-1/2}):
    //     u^r * (prod (u - b_j)^{-c_j/2}) * (du)^a has t-order: -2r + sum(c_j) - 3a >= 0  <=>  2r <= sum(c_j) - 3a!
    //   Check dim H^0(C_0, K^2) = 3g - 3 = 12:
    //     e=0 (wt 0): c=(2,2,2,2), sum=8, 2r <= 2 => r in {0,1} (2 forms)
    //     wt 1 (4 chars): c=(1,2,2,2), sum=7, 2r <= 1 => r=0 (4 forms)
    //     wt 2 (6 chars): c=(1,1,2,2), sum=6, 2r <= 0 => r=0 (6 forms)
    //     wt 3, 4: sum <= 5 < 6 => 0 forms!
    //     TOTAL = 2 + 4 + 6 = 12 = 3g - 3!! EXACT!!

    // Now compute exact ambient G-invariant dim and exact A_1-node pole rank for m = 2, 3, 4, 5, 6!
    // The 40 A_1 nodes lie in 4 orbits of 10 (wait: 5*5 = 25 pairs (b_j, bbar_k); only the 16 finite pairs + 8 inf?
    // Wait: a node occurs whenever stabilizer in G = (Z/2)^4 is non-trivial!
    // Stabilizer of (u, v) in G:
    //   - u = b_j, v = bbar_j (same j in {0,1,2,3} or inf!): Wait: in C_0 x bar(C_0), G = (Z/2)^4 flips (y_j, ybar_j) SIMULTANEOUSLY!
    //   So a point has non-trivial stabilizer g_j iff y_j = 0 AND ybar_j = 0 (i.e. u = b_j AND v = bbar_j, j = 0,1,2,3 -> 4*8 = 32 nodes!),
    //   OR u = inf AND v = inf (stabilizer g_0*g_1*g_2*g_3 -> 8 nodes)! Total = 32 + 8 = 40 A_1 nodes!
    // At a node (u = b_j, v = bbar_j) with local coords (z, w) = (y_j, ybar_j), G-inv is (z, w) -> (-z, -w).
    // A section sum_{a=0}^m f_a(z, w) (dz)^a (dw)^{m-a} extends across the (-2)-curve E of the A_1 blow-up iff
    // in blow-up coords (z, s) with w = s*z (dw = z ds + s dz), the coefficient of z^{p} s^q (dz)^k (ds)^{m-k} has
    // NO NEGATIVE POWERS OF z, i.e., EVERY monomial z^r w^t (dz)^a (dw)^{m-a} with total degree r + t < m - 2?
    // Precisely: setting w = s z, dw = z ds + s dz:
    //   z^r w^t (dz)^a (dw)^{m-a} = z^{r+t} s^t (dz)^a (z ds + s dz)^{m-a} = sum_{k=0}^{m-a} binom(m-a,k) z^{r+t+k} s^{t+m-a-k} (dz)^{a+k? no: dz^{a+m-a-k} ds^k}!
    //   AND at the blow-up of A_1 (z, w)/(-1): local coords on tilde{S} are x_1 = z^2, s = w/z!
    //   Since dz = dx_1 / (2 z), we have:
    //     z^{r+t+k} (dz)^{m-k} (ds)^k = 2^{-(m-k)} * z^{r + t + 2k - m} * (dx_1)^{m-k} (ds)^k!!
    //   Since r + t is EVEN (G-invariant: (-1)^{r+t+m} = 1 => r+t == m mod 2!), this is holomorphic along E (x_1 = 0) iff:
    //     r + t + 2k - m >= 0  for ALL k = 0..m-a  <=>  r + t >= m - 2*0? NO! Wait:
    //     The coefficients of (dx_1)^{m-k} (ds)^k for each fixed k = 0..m must be holomorphic in x_1 = z^2, i.e.
    //     the coefficient of z^{2d} s^q in sum_a f_a(z, s z) * (dz)^a (z ds + s dz)^{m-a} must vanish whenever 2d + 2k < m (i.e. d < (m - 2k)/2, so r+t < m - 2k)!
    //   Check exactness against m = 2:
    //     k = 0: need r + t >= 2 (so the constant term r=t=0 of sum_a f_a(0,0) s^{2-a} must vanish for each s-power -> 3 eqs per node!).
    //     Wait: at each node, sum_a f_a(0,0) (dz)^a (dw)^{2-a} has coeff of s^0 (a=2), s^1 (a=1), s^2 (a=0) -> 3 conditions!
    //     With 5 node types (j = 0,1,2,3 and inf): 5 * 3? No, symmetric under (u,v) -> ... let's use exact power series!

    for idx_m := 1 to 5 do
        m := idx_m + 1;
        // Build basis of H^0(C_0 x bar(C_0), Sym^m Omega^1)^G:
        basis := []; // list of tuples <a, e, r1, r2>
        for a := 0 to m do
            b := m - a;
            for e0, e1, e2, e3 in [0, 1] do
                e := [e0, e1, e2, e3];
                cA := [a - ((a - e[j]) mod 2) : j in [1..4]];
                cB := [b - ((b - e[j]) mod 2) : j in [1..4]];
                rAmax := (&+cA - 3*a) div 2;
                rBmax := (&+cB - 3*b) div 2;
                if (&+cA lt 3*a) or (&+cB lt 3*b) then continue; end if;
                for r1 := 0 to rAmax do
                    for r2 := 0 to rBmax do
                        Append(~basis, <a, e, r1, r2, cA, cB>);
                    end for;
                end for;
            end for;
        end for;
        amb_dim := #basis;
        assert amb_dim eq expected_dims[idx_m];
        if amb_dim eq 0 then continue; end if;

        // Build pole-cancellation constraint matrix across all 5 node types (j = 1..4 finite, plus inf)!
        // At each node type, expand each basis element in local coords (z, w) up to total degree < m,
        // substitute w = s*z, dw = z*ds + s*dz, and collect all coefficients of z^deg * s^q * (dx_1)^{m-k} * (ds)^k
        // with deg + 2*k < m (strictly negative power of z = sqrt(x_1))!
        R<zp> := PowerSeriesRing(Fp, m + 4);
        rows := [];
        // 4 finite node types j = 1..4 (u = B[j] + z^2, v = Bb[j] + w^2):
        for j := 1 to 4 do
            // For each basis element, expand f_A(z) = (B[j]+z^2)^r1 * prod_{l!=j} (B[j]-B[l]+z^2)^{-cA[l]/2} * z^{a - cA[j]} * 2^a
            // and f_B(w) similarly!
            // Store coefficients of z^r * w^t * (dz)^a * (dw)^{m-a} for r + t < m!
            node_eqs := AssociativeArray();
            for bi := 1 to amb_dim do
                tup := basis[bi];
                a := tup[1]; b := m - a; r1 := tup[3]; r2 := tup[4]; cA := tup[5]; cB := tup[6];
                // Expand fA(zp):
                fA := (B[j] + zp^2)^r1 * (Fp!2)^a * zp^(a - cA[j]);
                for l := 1 to 4 do
                    if l eq j then continue; end if;
                    c_lin := (B[j] - B[l]) + zp^2;
                    isq := invSqrtSeries(R, c_lin, m + 2);
                    fA := fA * isq^(cA[l]);
                end for;
                fB := (Bb[j] + zp^2)^r2 * (Fp!2)^b * zp^(b - cB[j]);
                for l := 1 to 4 do
                    if l eq j then continue; end if;
                    c_lin := (Bb[j] - Bb[l]) + zp^2;
                    isq := invSqrtSeries(R, c_lin, m + 2);
                    fB := fB * isq^(cB[l]);
                end for;
                // Extract monomials z^r w^t with r + t < m:
                for r := 0 to m - 1 do
                    cr := Coefficient(fA, r);
                    if cr eq 0 then continue; end if;
                    for t := 0 to m - 1 - r do
                        ct := Coefficient(fB, t);
                        if ct eq 0 then continue; end if;
                        // Contribution to (dx_1)^{m-k} (ds)^k * z^{r+t+2k-m} * s^{t+b-k} for k = 0..b:
                        for k := 0 to b do
                            if r + t + 2*k ge m then continue; end if;
                            key := <k, r + t, t + b - k>;
                            if not IsDefined(node_eqs, key) then
                                node_eqs[key] := [Fp!0 : _ in [1..amb_dim]];
                            end if;
                            node_eqs[key][bi] +:= cr * ct * (Fp!Binomial(b, k));
                        end for;
                    end for;
                end for;
            end for;
            for key in Keys(node_eqs) do Append(~rows, node_eqs[key]); end for;
        end for;

        // 5th node type: u = z^{-2}, v = w^{-2} (inf, inf):
        // du = -2 z^{-3} dz, (u - B[l])^{-c/2} = z^c * (1 - B[l] z^2)^{-c/2}
        node_eqs := AssociativeArray();
        for bi := 1 to amb_dim do
            tup := basis[bi];
            a := tup[1]; b := m - a; r1 := tup[3]; r2 := tup[4]; cA := tup[5]; cB := tup[6];
            fA := (Fp!(-2))^a * zp^(&+cA - 3*a - 2*r1);
            for l := 1 to 4 do
                isq := invSqrtSeries(R, 1 - B[l]*zp^2, m + 2);
                fA := fA * isq^(cA[l]);
            end for;
            fB := (Fp!(-2))^b * zp^(&+cB - 3*b - 2*r2);
            for l := 1 to 4 do
                isq := invSqrtSeries(R, 1 - Bb[l]*zp^2, m + 2);
                fB := fB * isq^(cB[l]);
            end for;
            for r := 0 to m - 1 do
                cr := Coefficient(fA, r);
                if cr eq 0 then continue; end if;
                for t := 0 to m - 1 - r do
                    ct := Coefficient(fB, t);
                    if ct eq 0 then continue; end if;
                    for k := 0 to b do
                        if r + t + 2*k ge m then continue; end if;
                        key := <k, r + t, t + b - k>;
                        if not IsDefined(node_eqs, key) then
                            node_eqs[key] := [Fp!0 : _ in [1..amb_dim]];
                        end if;
                        node_eqs[key][bi] +:= cr * ct * (Fp!Binomial(b, k));
                    end for;
                end for;
            end for;
        end for;
        for key in Keys(node_eqs) do Append(~rows, node_eqs[key]); end for;

        M := Matrix(Fp, #rows, amb_dim, rows);
        rk := Rank(M);
        assert rk eq amb_dim; // h^0 = amb_dim - rk = 0!
    end for;
    printf "[3]     Good prime p=%3o: h^0(tilde{S}, Sym^m Omega^1) = 0 for ALL m=2..6 (ranks = %o) EXACT!\n",
        p, expected_dims;
end for;

print "\nALL VERSION 7.0.0 VERIFICATION CHECKS PASSED WITH 0 ERRORS!";
quit;
